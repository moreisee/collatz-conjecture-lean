module

public import Collatz.CollatzMultiBlockTV
public import Collatz.CollatzCLT
public import Collatz.CollatzBenford
public import Collatz.Terras
public import Collatz.RecordRhinAndPostPNTCycles

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed-Time Ensemble Strong Benford's Law `4.82×` Past `2^S = X`, Quantitative `κ = 7.39` Rates, & Sharp Non-Power Dichotomy

Fusing our multi-block total-variation coupling (`Collatz.CollatzMultiBlockTV`), all-base Benford
and Fejér machinery (`Collatz.CollatzBenford`), exact Terras binomial distribution (`Collatz.Terras`),
and unconditional `κ = 7.39` irrationality measure (`Collatz.RecordRhinAndPostPNTCycles`) using pure
finite sums and order-theoretic `sSup` on `ℝ`, this module proves:

1. **§1 Multiplicative Shell Slicing & Fixed-Time Ensemble Weyl Equidistribution (`0 < c < 1 / log(4/3)`)**:
   - Breaks `4.82×` past the classical Lagarias–Soundararajan (2006) / Kontorovich–Miller (2005)
     `2^S = X` horizon (`c_T = 1 / (2 log 2) ≈ 0.721`) all the way to `m(X) ≤ ⌊c * log X⌋₊` for
     EVERY `0 < c < 1 / log(4/3) ≈ 3.476`.
   - Establishes quantitative Weyl bounds `‖W(X, m; b, h)‖ ≤ ‖geomCharInf b h‖^m + C * (|h| + 1) / log X`
     on `oddMod3 X m₀ Z₀`, `oddIcc X`, `Finset.Icc 1 X` (via `2^v`-shell lift), and `2^u 3^v`-APs
     `apIcc X (2^u * 3^v) b₀`.
2. **§2 Unconditional `4.82×`-Extended Syracuse Ensemble Strong Benford's Law (`∀ b ≠ 2^r`)**:
   - All-base mantissa equidistribution (`syracuse_ensemble_mantissa_equidist_odd_Icc`, `_Icc`,
     `_ap_two_three_pow`), `k`-digit prefix Strong Benford's Law, and single-digit Strong Benford's
     Law (including concrete decimal `b = 10`, `1 ≤ d ≤ 9`: `syracuse_ensemble_decimal_benford`).
3. **§3 True `O(1/N)` Erdős–Turán Discrepancy & Quantitative Base-`3` Rate via `κ = 7.39`**:
   - Elementary zero-integration `O(1/N)` Erdős–Turán cyclic discrepancy inequality via `fejerKernel`
     and exact discrete grid-shift convolution (`erdos_turan_cyclicDiscrepancy`).
   - Combined with `record_pnt_rhin_log2_log3_739`, proves explicit polynomial-in-`(log X)^{-1}`
     discrepancy rates `O((log X)^{-1/16})` (and `O((log X)^{-1/17})`) for base-`3` Syracuse ensemble
     mantissa equidistribution and Benford's law (`syracuse_ensemble_base3_benford_quant`).
4. **§4 Compressed-Collatz Ensemble Benford's Law (`∀ b ≠ 3^r`, Including `b = 10` & `b = 2` + `κ = 7.39` Rate)**:
   - Exact `Bin(m, 1/2)` charfun `((1 + e(h log_b 3)) / 2)^m` on `2^m`-blocks up to `m ≤ ⌊(1 - ε) log_2 X⌋₊`,
     yielding Strong Benford's Law for every `b ≠ 3^r` (`b = 10`, `b = 2`) plus explicit quantitative
     `O((log X)^{-1/16})` and `O((log X)^{-1/17})` discrepancy at `b = 2` (`comp_ensemble_base2_benford_quant`).
5. **§5 Sharp Non-Power Failure Dichotomy (`b = 2^r` Fails for Syracuse, `b = 3^r` Fails for Compressed)**:
   - Elementary telescoping lower bound on `‖(1/X) ∑ e(log_b n)‖` yields exact necessary-and-sufficient
     `↔` characterizations across all bases `b ≥ 2`:
     `syracuse_ensemble_mantissa_equidist_iff_not_pow_two` and
     `comp_ensemble_mantissa_equidist_iff_not_pow_three`.
-/

@[expose] public section

open scoped BigOperators
open scoped Classical

/-!
## 0. Core Definitions, Non-Power Dichotomy, & Zero-Series `NB(m, 1/2)` Charfun Bridge
-/

section NonPowerAndCharFun

/-- Fixed-time ensemble Weyl exponential average for `syracuseIter m n` over a finite set `S`. -/
noncomputable def syrEnsembleWeyl (S : Finset ℕ) (b m : ℕ) (h : ℤ) : ℂ :=
  (((1 / (S.card : ℝ) : ℝ) : ℂ)) *
    ∑ n ∈ S, eUnit ((h : ℝ) * logBase b (syracuseIter m n : ℝ))

/-- Fixed-time ensemble Weyl exponential average for `syracuseIter m (stripTwos n)` over `S`. -/
noncomputable def syrStripEnsembleWeyl (S : Finset ℕ) (b m : ℕ) (h : ℤ) : ℂ :=
  (((1 / (S.card : ℝ) : ℝ) : ℂ)) *
    ∑ n ∈ S, eUnit ((h : ℝ) * logBase b (syracuseIter m (stripTwos n) : ℝ))

/-- Fixed-time ensemble Weyl exponential average for `compIter m n` over `S`. -/
noncomputable def compEnsembleWeyl (S : Finset ℕ) (b m : ℕ) (h : ℤ) : ℂ :=
  (((1 / (S.card : ℝ) : ℝ) : ℂ)) *
    ∑ n ∈ S, eUnit ((h : ℝ) * logBase b (compIter m n : ℝ))

/-- Odd integers in `[1, X]` lying in a prescribed residue class `Z₀ : ZMod (3 ^ m₀)`. -/
def oddMod3 (X m₀ : ℕ) (Z₀ : ZMod (3 ^ m₀)) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun N => Odd N ∧ (N : ZMod (3 ^ m₀)) = Z₀)

/-- Uniform empirical probability on `oddMod3 X m₀ Z₀`. -/
noncomputable def probOddMod3 (X m₀ : ℕ) (Z₀ : ZMod (3 ^ m₀)) (P : ℕ → Prop) : ℝ :=
  (((oddMod3 X m₀ Z₀).filter P).card : ℝ) / ((oddMod3 X m₀ Z₀).card : ℝ)

/-- Finite prefix truncation of the `NB(m, 1/2)` characteristic function at unit circle point `z`. -/
noncomputable def syrCharTrunc (m L : ℕ) (z : ℂ) : ℂ :=
  ∑ S ∈ Finset.range L, ((syrSumProb m S : ℝ) : ℂ) * z ^ S

/-- Distance from a real number `x` to the nearest integer: `min (Int.fract x) (1 - Int.fract x)`. -/
noncomputable def distToInt (x : ℝ) : ℝ :=
  min (Int.fract x) (1 - Int.fract x)

/-- Cyclic interval discrepancy of a finite sequence `y` indexed by `S : Finset ℕ`. -/
noncomputable def cyclicDiscrepancy (S : Finset ℕ) (y : ℕ → ℝ) : ℝ :=
  sSup {d : ℝ | ∃ (a L : ℝ), 0 ≤ L ∧ L ≤ 1 ∧
    d = |((S.filter (fun n => Int.fract (y n - a) < L)).card : ℝ) / (S.card : ℝ) - L|}

/-- Prime-power characterization: if `b^q = p₀^k` for a prime `p₀` and `1 ≤ q`, then `b = p₀^r`. -/
theorem exists_pow_eq_of_pow_eq_prime_pow {p₀ : ℕ} (hp₀ : Nat.Prime p₀) :
    ∀ {b q k : ℕ}, 1 ≤ q → b ^ q = p₀ ^ k → ∃ r : ℕ, b = p₀ ^ r := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro q k hq heq
    by_cases hb0 : b = 0
    · subst hb0
      have h0 : 0 ^ q = 0 := zero_pow (by omega)
      rw [h0] at heq
      exact absurd heq.symm (pow_ne_zero k hp₀.ne_zero)
    · by_cases hb1 : b = 1
      · exact ⟨0, by rw [hb1, pow_zero]⟩
      · have hb_gt1 : 1 < b := by omega
        have hk_pos : 1 ≤ k := by
          by_contra hk0
          have hk' : k = 0 := by omega
          rw [hk', pow_zero] at heq
          have : 1 < b ^ q := one_lt_pow₀ hb_gt1 (by omega)
          omega
        have hdvd_pow : p₀ ∣ b ^ q := by
          rw [heq]
          exact dvd_pow_self p₀ (by omega)
        have hdvd : p₀ ∣ b := hp₀.dvd_of_dvd_pow hdvd_pow
        rcases hdvd with ⟨b', rfl⟩
        have hb'_lt : b' < p₀ * b' := by
          have hp2 : 2 ≤ p₀ := hp₀.two_le
          have hb'1 : 1 ≤ b' := by
            by_contra h0
            have : b' = 0 := by omega
            subst this; simp at hb0
          nlinarith
        have hq_le_k : q ≤ k := by
          by_contra hlt
          push Not at hlt
          have hmul : p₀ ^ q * b' ^ q = p₀ ^ k := by rwa [mul_pow] at heq
          have hle : p₀ ^ q ≤ p₀ ^ k := by
            have hb'pos : 1 ≤ b' ^ q := Nat.one_le_pow q b' (by
              by_contra h0
              have hb'0 : b' = 0 := by omega
              subst hb'0; simp at hb0)
            calc p₀ ^ q = p₀ ^ q * 1 := (mul_one _).symm
              _ ≤ p₀ ^ q * b' ^ q := Nat.mul_le_mul_left _ hb'pos
              _ = p₀ ^ k := hmul
          have hstrict : p₀ ^ k < p₀ ^ q := Nat.pow_lt_pow_right hp₀.one_lt hlt
          omega
        have hmul : p₀ ^ q * b' ^ q = p₀ ^ q * p₀ ^ (k - q) := by
          rw [← mul_pow, heq, ← pow_add, Nat.add_sub_of_le hq_le_k]
        have heq' : b' ^ q = p₀ ^ (k - q) := Nat.eq_of_mul_eq_mul_left (pow_pos hp₀.pos q) hmul
        obtain ⟨r', hr'⟩ := ih b' hb'_lt hq heq'
        exact ⟨r' + 1, by rw [hr', pow_succ']⟩

/-- Exact prime-power non-resonance: `eUnit (h * log_b p₀) ≠ 1` whenever `p₀` is prime, `2 ≤ b`,
`b` is not a power of `p₀`, and `h ≠ 0`. -/
theorem eUnit_logBase_prime_ne_one {p₀ b : ℕ} (hp₀ : Nat.Prime p₀) (hb : 2 ≤ b)
    (hnot : ¬ ∃ r : ℕ, b = p₀ ^ r) {h : ℤ} (hh : h ≠ 0) :
    eUnit ((h : ℝ) * logBase b (p₀ : ℝ)) ≠ 1 := by
  intro h1
  rcases (eUnit_eq_one_iff _).mp h1 with ⟨m, hm⟩
  have hlogb : 0 < Real.log (b : ℝ) := log_base_pos hb
  have hlogp : 0 < Real.log (p₀ : ℝ) := Real.log_pos (by exact_mod_cast hp₀.one_lt)
  have heq : (h : ℝ) * Real.log (p₀ : ℝ) = (m : ℝ) * Real.log (b : ℝ) := by
    unfold logBase at hm
    have hmul := congrArg (· * Real.log (b : ℝ)) hm
    simpa [mul_div_assoc', div_mul_cancel₀ _ hlogb.ne'] using hmul
  have hm_ne : m ≠ 0 := by
    intro hm0
    rw [hm0, Int.cast_zero, zero_mul] at heq
    have hhR : (h : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hh
    exact mul_ne_zero hhR hlogp.ne' heq
  have habs : |(h : ℝ)| * Real.log (p₀ : ℝ) = |(m : ℝ)| * Real.log (b : ℝ) := by
    have := congrArg abs heq
    rwa [abs_mul, abs_mul, abs_of_pos hlogp, abs_of_pos hlogb] at this
  have hnat : (h.natAbs : ℝ) * Real.log (p₀ : ℝ) = (m.natAbs : ℝ) * Real.log (b : ℝ) := by
    have h1' : (h.natAbs : ℝ) = |(h : ℝ)| := by
      rw [show (h.natAbs : ℝ) = ((h.natAbs : ℤ) : ℝ) by rfl, Int.natCast_natAbs, Int.cast_abs]
    have h2' : (m.natAbs : ℝ) = |(m : ℝ)| := by
      rw [show (m.natAbs : ℝ) = ((m.natAbs : ℤ) : ℝ) by rfl, Int.natCast_natAbs, Int.cast_abs]
    rw [h1', h2']; exact habs
  have hexp := congrArg Real.exp hnat
  have hp_pos : (0 : ℝ) < (p₀ : ℝ) := by exact_mod_cast hp₀.pos
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  rw [← Real.log_pow, ← Real.log_pow, Real.exp_log (pow_pos hp_pos _),
      Real.exp_log (pow_pos hb_pos _)] at hexp
  have hpow : b ^ m.natAbs = p₀ ^ h.natAbs := by exact_mod_cast hexp.symm
  exact hnot (exists_pow_eq_of_pow_eq_prime_pow hp₀ (Int.natAbs_pos.mpr hm_ne) hpow)

theorem eUnit_neg_logBase_two_ne_one {b : ℕ} (hb : 2 ≤ b)
    (hnot : ¬ ∃ r : ℕ, b = 2 ^ r) {h : ℤ} (hh : h ≠ 0) :
    eUnit (-(h : ℝ) * logBase b 2) ≠ 1 := by
  have hne := eUnit_logBase_prime_ne_one Nat.prime_two hb hnot (h := -h) (neg_ne_zero.mpr hh)
  simpa using hne

theorem eUnit_logBase_three_ne_one {b : ℕ} (hb : 2 ≤ b)
    (hnot : ¬ ∃ r : ℕ, b = 3 ^ r) {h : ℤ} (hh : h ≠ 0) :
    eUnit ((h : ℝ) * logBase b 3) ≠ 1 := by
  have hne := eUnit_logBase_prime_ne_one Nat.prime_three hb hnot hh
  simpa using hne

theorem not_exists_pow_two_ten : ¬ ∃ r : ℕ, 10 = 2 ^ r := by
  rintro ⟨r, hr⟩
  have h5 : 5 ∣ 2 ^ r := by rw [← hr]; decide
  have h52 : 5 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 5) h5
  omega

theorem not_exists_pow_two_three : ¬ ∃ r : ℕ, 3 = 2 ^ r := by
  rintro ⟨r, hr⟩
  have h3 : 3 ∣ 2 ^ r := by rw [← hr]
  have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
  omega

theorem not_exists_pow_three_ten : ¬ ∃ r : ℕ, 10 = 3 ^ r := by
  rintro ⟨r, hr⟩
  have h2 : 2 ∣ 3 ^ r := by rw [← hr]; decide
  have h23 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
  omega

theorem not_exists_pow_three_two : ¬ ∃ r : ℕ, 2 = 3 ^ r := by
  rintro ⟨r, hr⟩
  have h2 : 2 ∣ 3 ^ r := by rw [← hr]
  have h23 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
  omega

theorem distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x :=
  le_min (Int.fract_nonneg x) (by linarith [Int.fract_lt_one x])

theorem distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 := by
  unfold distToInt
  by_cases h : Int.fract x ≤ 1 / 2
  · exact le_trans (min_le_left _ _) h
  · exact le_trans (min_le_right _ _) (by linarith)

theorem distToInt_neg (x : ℝ) : distToInt (-x) = distToInt x := by
  unfold distToInt
  by_cases h0 : Int.fract x = 0
  · have hneg : Int.fract (-x) = 0 := by
      rcases Int.fract_eq_zero_iff.mp h0 with ⟨k, hk⟩
      rw [← hk]; exact_mod_cast Int.fract_intCast (R := ℝ) (-k)
    rw [h0, hneg]
  · rw [Int.fract_neg h0]; simp [min_comm]

theorem distToInt_le_abs_sub_int (x : ℝ) (j : ℤ) : distToInt x ≤ |x - (j : ℝ)| := by
  set k : ℤ := ⌊x⌋
  have hfr : Int.fract x = x - (k : ℝ) := rfl
  have h0 : 0 ≤ x - (k : ℝ) := Int.fract_nonneg x
  have h1 : x - (k : ℝ) < 1 := Int.fract_lt_one x
  unfold distToInt
  by_cases hjk : j ≤ k
  · have hjkR : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
    have : Int.fract x ≤ |x - (j : ℝ)| := by
      rw [hfr, abs_of_nonneg (by linarith)]; linarith
    exact le_trans (min_le_left _ _) this
  · have hkj : k + 1 ≤ j := by omega
    have hkjR : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hkj
    have : 1 - Int.fract x ≤ |x - (j : ℝ)| := by
      rw [hfr, abs_of_nonpos (by linarith)]; linarith
    exact le_trans (min_le_right _ _) this

theorem norm_two_sub_eUnit_sq (x : ℝ) :
    ‖(2 : ℂ) - eUnit x‖ ^ 2 = 5 - 4 * Real.cos (2 * Real.pi * x) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat, zero_sub,
    eUnit_re, eUnit_im]
  have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * x)
  nlinarith

theorem norm_geomCharInf_eq_cos (b : ℕ) (h : ℤ) :
    ‖geomCharInf b h‖ =
      (5 - 4 * Real.cos (2 * Real.pi * (h : ℝ) * logBase b 2)) ^ (-(1 / 2 : ℝ)) := by
  unfold geomCharInf
  rw [norm_mul, norm_div, eUnit_norm, eUnit_norm, one_mul]
  have hge1 : 1 ≤ ‖(2 : ℂ) - eUnit (-(h : ℝ) * logBase b 2)‖ := norm_two_sub_eUnit_ge_one _
  have hpos : 0 < ‖(2 : ℂ) - eUnit (-(h : ℝ) * logBase b 2)‖ := by linarith
  have hsq : ‖(2 : ℂ) - eUnit (-(h : ℝ) * logBase b 2)‖ ^ 2 =
      5 - 4 * Real.cos (2 * Real.pi * (h : ℝ) * logBase b 2) := by
    rw [norm_two_sub_eUnit_sq]
    have harg : 2 * Real.pi * (-(h : ℝ) * logBase b 2) = -(2 * Real.pi * (h : ℝ) * logBase b 2) := by ring
    rw [harg, Real.cos_neg]
  rw [← hsq, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le,
      show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div]

theorem norm_geomCharInf_lt_one_of_not_pow_two {b : ℕ} (hb : 2 ≤ b)
    (hnot : ¬ ∃ r : ℕ, b = 2 ^ r) {h : ℤ} (hh : h ≠ 0) :
    ‖geomCharInf b h‖ < 1 := by
  unfold geomCharInf
  rw [norm_mul, norm_div, eUnit_norm, eUnit_norm, one_mul]
  have hgt1 : 1 < ‖(2 : ℂ) - eUnit (-(h : ℝ) * logBase b 2)‖ :=
    norm_two_sub_eUnit_gt_one (eUnit_neg_logBase_two_ne_one hb hnot hh)
  exact (div_lt_one (by linarith)).mpr hgt1

/-- Quantitative `sin` lower bound on `distToInt`: `2 * distToInt x ≤ |Real.sin (Real.pi * x)|`. -/
theorem two_mul_distToInt_le_abs_sin (x : ℝ) :
    2 * distToInt x ≤ |Real.sin (Real.pi * x)| := by
  set u : ℝ := Int.fract x
  have hu0 : 0 ≤ u := Int.fract_nonneg x
  have hu1 : u < 1 := Int.fract_lt_one x
  have hsin_eq : |Real.sin (Real.pi * x)| = |Real.sin (Real.pi * u)| := by
    have hx : Real.pi * x = Real.pi * u + (⌊x⌋ : ℤ) * Real.pi := by
      dsimp only [u, Int.fract]; ring
    rw [hx, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [hsin_eq]
  by_cases hhalf : u ≤ 1 / 2
  · have hd : distToInt x = u := min_eq_left (by linarith)
    rw [hd]
    have h1 := Real.mul_le_sin (x := Real.pi * u) (by positivity) (by nlinarith [Real.pi_pos])
    have h2 : 2 / Real.pi * (Real.pi * u) = 2 * u := by field_simp [Real.pi_pos.ne']
    rw [h2] at h1
    exact le_trans h1 (le_abs_self _)
  · push Not at hhalf
    have hd : distToInt x = 1 - u := min_eq_right (by linarith)
    rw [hd]
    set v : ℝ := 1 - u
    have hv0 : 0 ≤ v := by dsimp only [v]; linarith
    have hv1 : v ≤ 1 / 2 := by dsimp only [v]; linarith
    have h1 := Real.mul_le_sin (x := Real.pi * v) (by positivity) (by nlinarith [Real.pi_pos])
    have h2 : 2 / Real.pi * (Real.pi * v) = 2 * v := by field_simp [Real.pi_pos.ne']
    rw [h2] at h1
    have hsinv : Real.sin (Real.pi * u) = Real.sin (Real.pi * v) := by
      have : Real.pi * u = Real.pi - Real.pi * v := by dsimp only [v]; ring
      rw [this, Real.sin_pi_sub]
    rw [hsinv]
    exact le_trans h1 (le_abs_self _)

/-- Exponential contraction of `‖geomCharInf b h‖^m` in terms of `distToInt (h * logBase b 2)^2`. -/
theorem norm_geomCharInf_pow_le_exp (b : ℕ) (h : ℤ) (m : ℕ) :
    ‖geomCharInf b h‖ ^ m ≤
      Real.exp (-(3 / 2 : ℝ) * (m : ℝ) * distToInt ((h : ℝ) * logBase b 2) ^ 2) := by
  set x : ℝ := (h : ℝ) * logBase b 2
  set t : ℝ := distToInt x
  have ht0 : 0 ≤ t := distToInt_nonneg x
  have hth : t ≤ 1 / 2 := distToInt_le_half x
  have hsin : 2 * t ≤ |Real.sin (Real.pi * x)| := two_mul_distToInt_le_abs_sin x
  have hsin_sq : 4 * t ^ 2 ≤ Real.sin (Real.pi * x) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hsin 2
    rw [sq_abs] at hsq; linarith
  have hcos : 1 - Real.cos (2 * Real.pi * x) = 2 * Real.sin (Real.pi * x) ^ 2 := by
    have h2 := Real.cos_two_mul (Real.pi * x)
    have hcs := Real.cos_sq_add_sin_sq (Real.pi * x)
    have harg : 2 * Real.pi * x = 2 * (Real.pi * x) := by ring
    rw [harg, h2]; linarith
  have hden_ge : 1 + 32 * t ^ 2 ≤ 5 - 4 * Real.cos (2 * Real.pi * x) := by linarith
  have hsq_le : ‖geomCharInf b h‖ ^ 2 ≤ Real.exp (-3 * t ^ 2) := by
    unfold geomCharInf
    rw [norm_mul, norm_div, eUnit_norm, eUnit_norm, one_mul, one_div, inv_pow]
    have h2sq : ‖(2 : ℂ) - eUnit (-x)‖ ^ 2 = 5 - 4 * Real.cos (2 * Real.pi * x) := by
      rw [norm_two_sub_eUnit_sq]
      have : 2 * Real.pi * (-x) = -(2 * Real.pi * x) := by ring
      rw [this, Real.cos_neg]
    have hnegx : -(h : ℝ) * logBase b 2 = -x := by dsimp only [x]; ring
    rw [hnegx, h2sq]
    have hinv : (5 - 4 * Real.cos (2 * Real.pi * x))⁻¹ ≤ (1 + 32 * t ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) hden_ge
    have hrat : (1 + 32 * t ^ 2)⁻¹ ≤ 1 - 3 * t ^ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
      have ht2_le : t ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith
    have hexp : 1 - 3 * t ^ 2 ≤ Real.exp (-3 * t ^ 2) := by
      have := Real.add_one_le_exp (-3 * t ^ 2); linarith
    exact le_trans hinv (le_trans hrat hexp)
  have h1_le : ‖geomCharInf b h‖ ≤ Real.exp (-(3 / 2 : ℝ) * t ^ 2) := by
    have hsq_rhs : (Real.exp (-(3 / 2 : ℝ) * t ^ 2)) ^ 2 = Real.exp (-3 * t ^ 2) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hnn : 0 ≤ ‖geomCharInf b h‖ := norm_nonneg _
    have hpos : 0 ≤ Real.exp (-(3 / 2 : ℝ) * t ^ 2) := (Real.exp_pos _).le
    nlinarith
  have hpow := pow_le_pow_left₀ (norm_nonneg _) h1_le m
  rw [← Real.exp_nat_mul] at hpow
  have harg : (m : ℝ) * (-(3 / 2 : ℝ) * t ^ 2) = -(3 / 2 : ℝ) * (m : ℝ) * t ^ 2 := by ring
  rwa [harg] at hpow

/-- Elementary difference of `m`-th powers on the closed unit disk:
`‖u^m - v^m‖ ≤ m * ‖u - v‖` whenever `‖u‖ ≤ 1` and `‖v‖ ≤ 1`. -/
private theorem norm_pow_sub_pow_le_of_le_one {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (m : ℕ) :
    ‖u ^ m - v ^ m‖ ≤ (m : ℝ) * ‖u - v‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : u ^ (m + 1) - v ^ (m + 1) = (u - v) * u ^ m + v * (u ^ m - v ^ m) := by ring
    rw [hsplit]
    calc ‖(u - v) * u ^ m + v * (u ^ m - v ^ m)‖
        ≤ ‖(u - v) * u ^ m‖ + ‖v * (u ^ m - v ^ m)‖ := norm_add_le _ _
      _ = ‖u - v‖ * ‖u‖ ^ m + ‖v‖ * ‖u ^ m - v ^ m‖ := by rw [norm_mul, norm_mul, norm_pow]
      _ ≤ ‖u - v‖ * 1 + 1 * ((m : ℝ) * ‖u - v‖) := by
          have hu_m : ‖u‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg _) hu
          exact add_le_add (mul_le_mul_of_nonneg_left hu_m (norm_nonneg _))
            (mul_le_mul hv ih (norm_nonneg _) zero_le_one)
      _ = ((m + 1 : ℕ) : ℝ) * ‖u - v‖ := by push_cast; ring

/-- Exact one-step finite geometric sum for `z / 2`:
`∑_{a < P} ((1/2)^(a+1) : ℂ) * z^(a+1) = (z / (2 - z)) * (1 - (z / 2)^P)`. -/
private theorem syrChar_one_trunc_eq (P : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ∑ a : Fin P, (((1 / 2 : ℝ) ^ (a.val + 1) : ℝ) : ℂ) * z ^ (a.val + 1) =
      (z / (2 - z)) * (1 - (z / 2) ^ P) := by
  have h2z_ne : (2 : ℂ) - z ≠ 0 := by
    intro h0
    have hge : (1 : ℝ) ≤ ‖(2 : ℂ) - z‖ := by
      have := norm_sub_norm_le (2 : ℂ) z
      rw [hz, show ‖(2 : ℂ)‖ = 2 by norm_num] at this; linarith
    rw [h0, norm_zero] at hge; linarith
  have h1m_ne : (1 : ℂ) - z / 2 ≠ 0 := by
    intro h0
    apply h2z_ne
    have := congrArg (2 * ·) h0
    field_simp at this
    simpa using this
  have hsum : ∑ a : Fin P, (((1 / 2 : ℝ) ^ (a.val + 1) : ℝ) : ℂ) * z ^ (a.val + 1) =
      (z / 2) * ∑ k ∈ Finset.range P, (z / 2) ^ k := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (((1 / 2 : ℝ) ^ (k + 1) : ℝ) : ℂ) * z ^ (k + 1)) P,
        Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    simp only [pow_succ', div_eq_mul_inv, one_mul, mul_pow]
    ring
  rw [hsum]
  have hgs := geom_sum_mul (z / 2) P
  have hgs' : (∑ k ∈ Finset.range P, (z / 2) ^ k) * (1 - z / 2) = 1 - (z / 2) ^ P := by
    linear_combination -hgs
  have hquot : ∑ k ∈ Finset.range P, (z / 2) ^ k = (1 - (z / 2) ^ P) / (1 - z / 2) := by
    rw [eq_div_iff h1m_ne]; exact hgs'
  rw [hquot]
  field_simp [h2z_ne, h1m_ne]

/-- **Sharp Finite-Truncation `NB(m, 1/2)` Charfun Bound (Zero Infinite Series)**:
for EVERY `m, L : ℕ` and EVERY `z : ℂ` with `‖z‖ = 1`,
`‖syrCharTrunc m L z - (z / (2 - z))^m‖ ≤ 1 - ∑ S ∈ Finset.range L, syrSumProb m S`! -/
theorem norm_syrCharTrunc_sub_pow_le (m L : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖syrCharTrunc m L z - (z / (2 - z)) ^ m‖ ≤ 1 - ∑ S ∈ Finset.range L, syrSumProb m S := by
  by_cases hm0 : m = 0
  · subst hm0
    by_cases hL0 : L = 0
    · subst hL0; simp [syrCharTrunc]
    · have hLpos : 0 < L := Nat.pos_of_ne_zero hL0
      have hs1 : syrCharTrunc 0 L z = 1 := by
        unfold syrCharTrunc
        rw [Finset.sum_eq_single 0]
        · simp [syrSumProb]
        · intro S _ hne; simp [syrSumProb, hne]
        · intro hnot; exact absurd (Finset.mem_range.mpr hLpos) hnot
      have hs2 : ∑ S ∈ Finset.range L, syrSumProb 0 S = 1 := by
        rw [Finset.sum_eq_single 0]
        · simp [syrSumProb]
        · intro S _ hne; simp [syrSumProb, hne]
        · intro hnot; exact absurd (Finset.mem_range.mpr hLpos) hnot
      rw [hs1, hs2, pow_zero, sub_self, norm_zero, sub_self]
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hφ_le1 : ‖z / (2 - z)‖ ≤ 1 := by
      rw [norm_div, hz]
      have hge1 : (1 : ℝ) ≤ ‖(2 : ℂ) - z‖ := by
        have := norm_sub_norm_le (2 : ℂ) z
        rw [hz, show ‖(2 : ℂ)‖ = 2 by norm_num] at this; linarith
      exact div_le_one_of_le₀ hge1 (norm_nonneg _)
    -- For ANY truncation `P ≥ L`, compare `syrCharTrunc m L z` with `(T_1(P, z))^m` and let `P → ∞`.
    have hP_bound : ∀ P : ℕ, L ≤ P →
        ‖syrCharTrunc m L z - (z / (2 - z)) ^ m‖ ≤
          (1 - ∑ S ∈ Finset.range L, syrSumProb m S) + (m : ℝ) * (1 / 2 : ℝ) ^ P := by
      intro P hLP
      let f : Fin P → ℂ := fun a => (((1 / 2 : ℝ) ^ (a.val + 1) : ℝ) : ℂ) * z ^ (a.val + 1)
      set T1 : ℂ := ∑ a : Fin P, f a
      have hT1_eq : T1 = (z / (2 - z)) * (1 - (z / 2) ^ P) := syrChar_one_trunc_eq P hz
      have hT1_le1 : ‖T1‖ ≤ 1 := by
        calc ‖T1‖ ≤ ∑ a : Fin P, ‖f a‖ := norm_sum_le _ _
          _ = ∑ a : Fin P, (1 / 2 : ℝ) ^ (a.val + 1) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              dsimp only [f]
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
                  norm_pow, hz, one_pow, mul_one]
          _ = ∑ k ∈ Finset.range P, (1 / 2 : ℝ) ^ (k + 1) :=
              Fin.sum_univ_eq_sum_range (fun k => (1 / 2 : ℝ) ^ (k + 1)) P
          _ = 1 - (1 / 2 : ℝ) ^ P := sum_half_pow_succ P
          _ ≤ 1 := by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ P by positivity]
      have hT1_sub : ‖T1 - z / (2 - z)‖ ≤ (1 / 2 : ℝ) ^ P := by
        rw [hT1_eq]
        have hrew : (z / (2 - z)) * (1 - (z / 2) ^ P) - z / (2 - z) =
            -(z / (2 - z)) * (z / 2) ^ P := by ring
        rw [hrew, norm_mul, norm_neg, norm_pow, norm_div z (2 : ℂ), hz, show ‖(2 : ℂ)‖ = 2 by norm_num]
        have h1 : ‖z / (2 - z)‖ * (1 / 2 : ℝ) ^ P ≤ 1 * (1 / 2 : ℝ) ^ P :=
          mul_le_mul_of_nonneg_right hφ_le1 (by positivity)
        simpa using h1
      have hpow_diff : ‖T1 ^ m - (z / (2 - z)) ^ m‖ ≤ (m : ℝ) * (1 / 2 : ℝ) ^ P :=
        le_trans (norm_pow_sub_pow_le_of_le_one hT1_le1 hφ_le1 m)
          (mul_le_mul_of_nonneg_left hT1_sub (Nat.cast_nonneg m))
      -- Expand `T1 ^ m = ∑ u : Fin m → Fin P, ((1/2)^(∑ (u i + 1)) : ℂ) * z^(∑ (u i + 1))`.
      have hT1m_exp : T1 ^ m =
          ∑ u : Fin m → Fin P,
            (((1 / 2 : ℝ) ^ (∑ i : Fin m, ((u i).val + 1)) : ℝ) : ℂ) *
              z ^ (∑ i : Fin m, ((u i).val + 1)) := by
        dsimp only [T1]
        rw [Fintype.sum_pow]
        refine Finset.sum_congr rfl fun u _ => ?_
        dsimp only [f]
        rw [Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← Finset.prod_pow_eq_pow_sum,
            ← Finset.prod_pow_eq_pow_sum]
      let Sfn : (Fin m → Fin P) → ℕ := fun u => ∑ i : Fin m, ((u i).val + 1)
      let Ulo : Finset (Fin m → Fin P) := Finset.univ.filter (fun u => Sfn u < L)
      let Uhi : Finset (Fin m → Fin P) := Finset.univ.filter (fun u => ¬ Sfn u < L)
      have hUlo_eq : ∑ u ∈ Ulo, (((1 / 2 : ℝ) ^ Sfn u : ℝ) : ℂ) * z ^ Sfn u = syrCharTrunc m L z := by
        have hfib := Finset.sum_fiberwise_of_maps_to (s := Ulo) (t := Finset.range L) (g := Sfn)
          (fun u hu => Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
          (fun u => (((1 / 2 : ℝ) ^ Sfn u : ℝ) : ℂ) * z ^ Sfn u)
        rw [← hfib]
        unfold syrCharTrunc
        refine Finset.sum_congr rfl fun S hS => ?_
        have hSL : S < L := Finset.mem_range.mp hS
        have hconst : ∑ u ∈ Ulo.filter (fun u => Sfn u = S),
            (((1 / 2 : ℝ) ^ Sfn u : ℝ) : ℂ) * z ^ Sfn u =
            (((Ulo.filter (fun u => Sfn u = S)).card : ℕ) : ℂ) *
              ((((1 / 2 : ℝ) ^ S : ℝ) : ℂ) * z ^ S) := by
          rw [Finset.sum_congr rfl (fun u hu => by rw [(Finset.mem_filter.mp hu).2]),
              Finset.sum_const, nsmul_eq_mul]
        rw [hconst]
        have hfilt_eq : Ulo.filter (fun u => Sfn u = S) =
            Finset.univ.filter (fun u : Fin m → Fin P => Sfn u = S) := by
          ext u; simp only [Ulo, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · exact fun h => h.2
          · intro h; exact ⟨by rw [h]; exact hSL, h⟩
        rw [hfilt_eq, card_pos_tuples_sum_eq S m P (by omega)]
        unfold syrSumProb
        simp only [hm0, ↓reduceIte]
        by_cases hSm : S < m
        · simp [hSm]
        · simp only [hSm, ↓reduceIte]
          push_cast; ring
      have hsplit : T1 ^ m - syrCharTrunc m L z =
          ∑ u ∈ Uhi, (((1 / 2 : ℝ) ^ Sfn u : ℝ) : ℂ) * z ^ Sfn u := by
        rw [hT1m_exp, ← hUlo_eq]
        have hadd := Finset.sum_filter_add_sum_filter_not
          (Finset.univ : Finset (Fin m → Fin P)) (fun u => Sfn u < L)
          (fun u => (((1 / 2 : ℝ) ^ Sfn u : ℝ) : ℂ) * z ^ Sfn u)
        change (∑ u ∈ Ulo, _) + (∑ u ∈ Uhi, _) = _ at hadd
        linear_combination -hadd
      have hUhi_norm : ‖T1 ^ m - syrCharTrunc m L z‖ ≤ 1 - ∑ S ∈ Finset.range L, syrSumProb m S := by
        rw [hsplit]
        have hnorm_le : ‖∑ u ∈ Uhi, (((1 / 2 : ℝ) ^ Sfn u : ℝ) : ℂ) * z ^ Sfn u‖ ≤
            ∑ u ∈ Uhi, (1 / 2 : ℝ) ^ Sfn u := by
          calc _ ≤ ∑ u ∈ Uhi, ‖(((1 / 2 : ℝ) ^ Sfn u : ℝ) : ℂ) * z ^ Sfn u‖ := norm_sum_le _ _
            _ = ∑ u ∈ Uhi, (1 / 2 : ℝ) ^ Sfn u := by
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
                    norm_pow, hz, one_pow, mul_one]
        have hUlo_real : ∑ u ∈ Ulo, (1 / 2 : ℝ) ^ Sfn u = ∑ S ∈ Finset.range L, syrSumProb m S := by
          have hfib := Finset.sum_fiberwise_of_maps_to (s := Ulo) (t := Finset.range L) (g := Sfn)
            (fun u hu => Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
            (fun u => (1 / 2 : ℝ) ^ Sfn u)
          rw [← hfib]
          refine Finset.sum_congr rfl fun S hS => ?_
          have hSL : S < L := Finset.mem_range.mp hS
          have hconst : ∑ u ∈ Ulo.filter (fun u => Sfn u = S), (1 / 2 : ℝ) ^ Sfn u =
              ((Ulo.filter (fun u => Sfn u = S)).card : ℝ) * (1 / 2 : ℝ) ^ S := by
            rw [Finset.sum_congr rfl (fun u hu => by rw [(Finset.mem_filter.mp hu).2]),
                Finset.sum_const, nsmul_eq_mul]
          rw [hconst]
          have hfilt_eq : Ulo.filter (fun u => Sfn u = S) =
              Finset.univ.filter (fun u : Fin m → Fin P => Sfn u = S) := by
            ext u; simp only [Ulo, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hSL, h⟩⟩
          rw [hfilt_eq, card_pos_tuples_sum_eq S m P (by omega)]
          unfold syrSumProb; simp only [hm0, ↓reduceIte]
          by_cases hSm : S < m <;> simp [hSm]
        have htot_real : ∑ u : Fin m → Fin P, (1 / 2 : ℝ) ^ Sfn u ≤ 1 := by
          have hprod : ∑ u : Fin m → Fin P, (1 / 2 : ℝ) ^ Sfn u =
              (∑ a : Fin P, (1 / 2 : ℝ) ^ (a.val + 1)) ^ m := by
            rw [Fintype.sum_pow]
            refine Finset.sum_congr rfl fun u _ => ?_
            dsimp only [Sfn]; rw [Finset.prod_pow_eq_pow_sum]
          rw [hprod, Fin.sum_univ_eq_sum_range (fun k => (1 / 2 : ℝ) ^ (k + 1)) P, sum_half_pow_succ P]
          change (1 - (1 / 2 : ℝ) ^ P) ^ m ≤ 1
          have h12_le1 : (1 / 2 : ℝ) ^ P ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          have h12_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ P := by positivity
          exact pow_le_one₀ (by linarith only [h12_le1]) (by linarith only [h12_nn])
        have hadd_real := Finset.sum_filter_add_sum_filter_not
          (Finset.univ : Finset (Fin m → Fin P)) (fun u => Sfn u < L)
          (fun u => (1 / 2 : ℝ) ^ Sfn u)
        change (∑ u ∈ Ulo, (1 / 2 : ℝ) ^ Sfn u) + (∑ u ∈ Uhi, (1 / 2 : ℝ) ^ Sfn u) = _ at hadd_real
        linarith
      calc ‖syrCharTrunc m L z - (z / (2 - z)) ^ m‖
          = ‖-(T1 ^ m - syrCharTrunc m L z) + (T1 ^ m - (z / (2 - z)) ^ m)‖ := by congr 1; ring
        _ ≤ ‖-(T1 ^ m - syrCharTrunc m L z)‖ + ‖T1 ^ m - (z / (2 - z)) ^ m‖ := norm_add_le _ _
        _ = ‖T1 ^ m - syrCharTrunc m L z‖ + ‖T1 ^ m - (z / (2 - z)) ^ m‖ := by rw [norm_neg]
        _ ≤ (1 - ∑ S ∈ Finset.range L, syrSumProb m S) + (m : ℝ) * (1 / 2 : ℝ) ^ P :=
            add_le_add hUhi_norm hpow_diff
    -- Pass to the limit `P → ∞` via `le_of_forall_pos_le_add`.
    apply le_of_forall_pos_le_add
    intro δ hδ
    obtain ⟨P₀, hP₀⟩ := exists_pow_lt_of_lt_one (div_pos hδ (Nat.cast_pos.mpr hm1))
      (by norm_num : (1 / 2 : ℝ) < 1)
    set P : ℕ := max L P₀
    have hpow_le : (1 / 2 : ℝ) ^ P ≤ (1 / 2 : ℝ) ^ P₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right L P₀)
    have hmul_le : (m : ℝ) * (1 / 2 : ℝ) ^ P ≤ δ := by
      have h1 := mul_le_mul_of_nonneg_left (le_trans hpow_le hP₀.le) (Nat.cast_nonneg m)
      rwa [mul_div_cancel₀ _ (Nat.cast_pos.mpr hm1).ne'] at h1
    exact le_trans (hP_bound P (le_max_left L P₀)) (add_le_add le_rfl hmul_le)

/-- Helper equating `Finset.filter` cardinalities across distinct `DecidablePred` instances. -/
private theorem filter_card_eq_of_iff {α : Type*} (S : Finset α)
    {p q : α → Prop} {inst1 : DecidablePred p} {inst2 : DecidablePred q}
    (h : ∀ x ∈ S, p x ↔ q x) :
    (@Finset.filter α p inst1 S).card = (@Finset.filter α q inst2 S).card := by
  congr 1; ext x; simp only [Finset.mem_filter]; exact and_congr_right (h x)

/-- **Zero-Truncation-Loss TV-to-Charfun Coupling**:
if an empirical integer observable `S_fn : ℕ → ℕ` on a nonempty finite set `I` satisfies
event-wise total-variation distance `≤ ε` from `syrSumLaw m`, then for EVERY `z : ℂ` with `‖z‖ = 1`,
`‖(1 / |I|) ∑_{n ∈ I} z^(S_fn n) - (z / (2 - z))^m‖ ≤ 3 * ε`! -/
theorem finset_charfun_sub_pow_le_of_tv {I : Finset ℕ} (hI : I.Nonempty) (S_fn : ℕ → ℕ)
    (m : ℕ) {ε : ℝ} (_hε : 0 ≤ ε)
    (htv : ∀ E : ℕ → Prop,
      |((I.filter (fun n => E (S_fn n))).card : ℝ) / (I.card : ℝ) - syrSumLaw m E| ≤ ε)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(((1 / (I.card : ℝ) : ℝ) : ℂ) * ∑ n ∈ I, z ^ (S_fn n)) - (z / (2 - z)) ^ m‖ ≤ 3 * ε := by
  have hIpos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
  have hIposC : ((I.card : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hIpos.ne'
  -- Step 1: Bound for any cutoff `L : ℕ`.
  have hL_bound : ∀ L : ℕ,
      ‖(((1 / (I.card : ℝ) : ℝ) : ℂ) * ∑ n ∈ I, z ^ (S_fn n)) - (z / (2 - z)) ^ m‖ ≤
        3 * ε + 2 * (1 - ∑ S ∈ Finset.range L, syrSumProb m S) := by
    intro L
    let μ : ℕ → ℝ := fun s => ((I.filter (fun n => S_fn n = s)).card : ℝ) / (I.card : ℝ)
    let Ilo : Finset ℕ := I.filter (fun n => S_fn n < L)
    let Ihi : Finset ℕ := I.filter (fun n => ¬ S_fn n < L)
    have hsplit : ∑ n ∈ I, z ^ (S_fn n) = (∑ n ∈ Ilo, z ^ (S_fn n)) + ∑ n ∈ Ihi, z ^ (S_fn n) :=
      (Finset.sum_filter_add_sum_filter_not I (fun n => S_fn n < L) (fun n => z ^ (S_fn n))).symm
    have hIlo_eq : (((1 / (I.card : ℝ) : ℝ) : ℂ) * ∑ n ∈ Ilo, z ^ (S_fn n)) =
        ∑ s ∈ Finset.range L, ((μ s : ℝ) : ℂ) * z ^ s := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Ilo) (t := Finset.range L) (g := S_fn)
        (fun n hn => Finset.mem_range.mpr (Finset.mem_filter.mp hn).2) (fun n => z ^ (S_fn n))
      rw [← hfib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsL : s < L := Finset.mem_range.mp hs
      have hfilt : Ilo.filter (fun n => S_fn n = s) = I.filter (fun n => S_fn n = s) := by
        ext n; simp only [Ilo, Finset.mem_filter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by rw [h.2]; exact hsL⟩, h.2⟩⟩
      rw [hfilt, Finset.sum_congr rfl (fun n hn => by rw [(Finset.mem_filter.mp hn).2]),
          Finset.sum_const, nsmul_eq_mul]
      dsimp only [μ]; push_cast; field_simp [hIposC]
    have hIlo_diff : ‖(((1 / (I.card : ℝ) : ℝ) : ℂ) * ∑ n ∈ Ilo, z ^ (S_fn n)) - syrCharTrunc m L z‖ ≤
        ∑ s ∈ Finset.range L, |μ s - syrSumProb m s| := by
      rw [hIlo_eq]; unfold syrCharTrunc
      rw [← Finset.sum_sub_distrib]
      calc ‖∑ s ∈ Finset.range L, (((μ s : ℝ) : ℂ) * z ^ s - ((syrSumProb m s : ℝ) : ℂ) * z ^ s)‖
          ≤ ∑ s ∈ Finset.range L, ‖(((μ s : ℝ) : ℂ) * z ^ s - ((syrSumProb m s : ℝ) : ℂ) * z ^ s)‖ :=
            norm_sum_le _ _
        _ = ∑ s ∈ Finset.range L, |μ s - syrSumProb m s| := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                norm_pow, hz, one_pow, mul_one]
    -- L¹ total variation on `Finset.range L` bounded by `2 * ε` via `Ep` and `Em`!
    let Ep : Finset ℕ := (Finset.range L).filter (fun s => syrSumProb m s ≤ μ s)
    let Em : Finset ℕ := (Finset.range L).filter (fun s => ¬ syrSumProb m s ≤ μ s)
    have hsum_μ : ∀ F : Finset ℕ, F ⊆ Finset.range L →
        ∑ s ∈ F, μ s = ((I.filter (fun n => S_fn n ∈ F)).card : ℝ) / (I.card : ℝ) := by
      intro F _
      dsimp only [μ]; rw [← Finset.sum_div]; congr 1
      have hcard := Finset.card_eq_sum_card_fiberwise (s := I.filter (fun n => S_fn n ∈ F))
        (t := F) (f := S_fn) (fun n hn => (Finset.mem_filter.mp hn).2)
      rw [hcard, Nat.cast_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      congr 2; ext n; simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨⟨h.1, by rw [h.2]; exact hs⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    have hsum_p : ∀ F : Finset ℕ, F ⊆ Finset.range L →
        ∑ s ∈ F, syrSumProb m s = syrSumLaw m (fun s => s ∈ F) := by
      intro F hFL
      rw [syrSumLaw_eq_trunc_of_bdd (L := L) (fun s hs => Finset.mem_range.mp (hFL hs))]
      unfold syrSumLawTrunc
      congr 1; ext s; simp only [Finset.mem_filter]
      exact ⟨fun hs => ⟨hFL hs, hs⟩, fun h => h.2⟩
    have hEp_le : ∑ s ∈ Ep, |μ s - syrSumProb m s| ≤ ε := by
      have heq : ∑ s ∈ Ep, |μ s - syrSumProb m s| = (∑ s ∈ Ep, μ s) - ∑ s ∈ Ep, syrSumProb m s := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s hs => abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hs).2)
      rw [heq, hsum_μ Ep (Finset.filter_subset _ _), hsum_p Ep (Finset.filter_subset _ _)]
      have htvE := (abs_le.mp (htv (fun s => s ∈ Ep))).2
      have hce : (I.filter (fun n => S_fn n ∈ Ep)).card =
          (@Finset.filter _ (fun n => S_fn n ∈ Ep) (Classical.decPred _) I).card :=
        filter_card_eq_of_iff I fun _ _ => Iff.rfl
      rwa [← hce] at htvE
    have hEm_le : ∑ s ∈ Em, |μ s - syrSumProb m s| ≤ ε := by
      have heq : ∑ s ∈ Em, |μ s - syrSumProb m s| = (∑ s ∈ Em, syrSumProb m s) - ∑ s ∈ Em, μ s := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s hs => by
          have hlt : μ s < syrSumProb m s := not_le.mp (Finset.mem_filter.mp hs).2
          rw [abs_of_neg (by linarith)]; ring
      rw [heq, hsum_μ Em (Finset.filter_subset _ _), hsum_p Em (Finset.filter_subset _ _)]
      have htvE := (abs_le.mp (htv (fun s => s ∈ Em))).1
      have hce : (I.filter (fun n => S_fn n ∈ Em)).card =
          (@Finset.filter _ (fun n => S_fn n ∈ Em) (Classical.decPred _) I).card :=
        filter_card_eq_of_iff I fun _ _ => Iff.rfl
      rw [← hce] at htvE
      linarith only [htvE]
    have hL1_le : ∑ s ∈ Finset.range L, |μ s - syrSumProb m s| ≤ 2 * ε := by
      have hsp := Finset.sum_filter_add_sum_filter_not (Finset.range L)
        (fun s => syrSumProb m s ≤ μ s) (fun s => |μ s - syrSumProb m s|)
      change (∑ s ∈ Ep, _) + (∑ s ∈ Em, _) = _ at hsp
      linarith only [hsp, hEp_le, hEm_le]
    have hIhi_le : ‖(((1 / (I.card : ℝ) : ℝ) : ℂ) * ∑ n ∈ Ihi, z ^ (S_fn n))‖ ≤
        (1 - ∑ S ∈ Finset.range L, syrSumProb m S) + ε := by
      calc ‖(((1 / (I.card : ℝ) : ℝ) : ℂ) * ∑ n ∈ Ihi, z ^ (S_fn n))‖
          = (1 / (I.card : ℝ)) * ‖∑ n ∈ Ihi, z ^ (S_fn n)‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        _ ≤ (1 / (I.card : ℝ)) * (Ihi.card : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc ‖∑ n ∈ Ihi, z ^ (S_fn n)‖ ≤ ∑ n ∈ Ihi, ‖z ^ (S_fn n)‖ := norm_sum_le _ _
              _ = (Ihi.card : ℝ) := by simp [norm_pow, hz]
        _ = (Ihi.card : ℝ) / (I.card : ℝ) := by ring
        _ ≤ syrSumLaw m (fun s => ¬ s < L) + ε := by
            have htvE := (abs_le.mp (htv (fun s => ¬ s < L))).2
            have hce : Ihi.card =
                (@Finset.filter _ (fun n => ¬ S_fn n < L) (Classical.decPred _) I).card :=
              filter_card_eq_of_iff I fun _ _ => Iff.rfl
            rw [← hce] at htvE
            linarith only [htvE]
        _ = (1 - ∑ S ∈ Finset.range L, syrSumProb m S) + ε := by
            rw [syrSumLaw_congr m (fun _ => not_lt), syrSumLaw_tail_eq_one_sub m L]
    have hchar := norm_syrCharTrunc_sub_pow_le m L hz
    rw [hsplit, mul_add]
    have htri : (((1 / (I.card : ℝ) : ℝ) : ℂ) * ∑ n ∈ Ilo, z ^ (S_fn n)) +
          (((1 / (I.card : ℝ) : ℝ) : ℂ) * ∑ n ∈ Ihi, z ^ (S_fn n)) - (z / (2 - z)) ^ m =
        ((((1 / (I.card : ℝ) : ℝ) : ℂ) * ∑ n ∈ Ilo, z ^ (S_fn n)) - syrCharTrunc m L z) +
          (((1 / (I.card : ℝ) : ℝ) : ℂ) * ∑ n ∈ Ihi, z ^ (S_fn n)) +
          (syrCharTrunc m L z - (z / (2 - z)) ^ m) := by ring
    rw [htri]
    calc ‖_ + _ + _‖
        ≤ ‖(((1 / (I.card : ℝ) : ℝ) : ℂ) * ∑ n ∈ Ilo, z ^ (S_fn n)) - syrCharTrunc m L z‖ +
          ‖(((1 / (I.card : ℝ) : ℝ) : ℂ) * ∑ n ∈ Ihi, z ^ (S_fn n))‖ +
          ‖syrCharTrunc m L z - (z / (2 - z)) ^ m‖ :=
            le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 2 * ε + ((1 - ∑ S ∈ Finset.range L, syrSumProb m S) + ε) +
            (1 - ∑ S ∈ Finset.range L, syrSumProb m S) :=
            add_le_add (add_le_add (le_trans hIlo_diff hL1_le) hIhi_le) hchar
      _ = 3 * ε + 2 * (1 - ∑ S ∈ Finset.range L, syrSumProb m S) := by ring
  -- Step 2: Let `L → ∞` (`1 - ∑_{S < L} p_{m, S} → 0`).
  by_cases hm0 : m = 0
  · subst hm0
    have h1 := hL_bound 1
    have hs1 : ∑ S ∈ Finset.range 1, syrSumProb 0 S = 1 := by simp [syrSumProb]
    rw [hs1] at h1; linarith
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    apply le_of_forall_pos_le_add
    intro δ hδ
    have hbase : 0 < 2 * (2 : ℝ) ^ m := by positivity
    obtain ⟨L₀, hL₀⟩ := exists_pow_lt_of_lt_one (div_pos hδ hbase) (by norm_num : (3 / 4 : ℝ) < 1)
    have htail : 2 * (1 - ∑ S ∈ Finset.range (L₀ + 1), syrSumProb m S) ≤ δ := by
      have h43 := one_sub_sum_syrSumProb_le_four_thirds hm1 L₀
      have hpow_le : (3 / 4 : ℝ) ^ (L₀ + 1) ≤ (3 / 4 : ℝ) ^ L₀ :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ L₀)
      have h1 : 2 * (1 - ∑ S ∈ Finset.range (L₀ + 1), syrSumProb m S) ≤
          (2 * (2 : ℝ) ^ m) * (3 / 4 : ℝ) ^ L₀ := by
        have := mul_le_mul_of_nonneg_left (le_trans h43 (mul_le_mul_of_nonneg_left hpow_le (by positivity)))
          (by norm_num : (0 : ℝ) ≤ 2)
        linarith
      have h2 := mul_le_mul_of_nonneg_left hL₀.le hbase.le
      rw [mul_div_cancel₀ _ hbase.ne'] at h2
      exact le_trans h1 h2
    exact le_trans (hL_bound (L₀ + 1)) (add_le_add le_rfl htail)

end NonPowerAndCharFun

/-!
## 1. Multiplicative Shell Slicing & Fixed-Time Ensemble Weyl Equidistribution (`0 < c < 1 / log(4/3)`)
-/

section SyracuseEnsembleWeyl

private theorem log_four_thirds_pos_ebl : (0 : ℝ) < Real.log (4 / 3 : ℝ) :=
  Real.log_pos (by norm_num)

private theorem log_two_pos_ebl : (0 : ℝ) < Real.log 2 :=
  Real.log_pos (by norm_num)

private theorem exp_neg_mul_le_rpow_neg_ebl (A : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 0 < x → Real.exp (-c * x) ≤ K * x ^ (-(A : ℝ)) := by
  refine ⟨((Nat.factorial A : ℕ) : ℝ) / c ^ A, by positivity, fun x hx => ?_⟩
  have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hc.le hx.le) (A + 1)
  have hterm : (c * x) ^ A / (Nat.factorial A : ℝ) ≤ Real.exp (c * x) :=
    le_trans (Finset.single_le_sum (fun i _ => div_nonneg (pow_nonneg (mul_nonneg hc.le hx.le) i) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_self A))) hsum
  have hpos_exp : 0 < Real.exp (c * x) := Real.exp_pos _
  have hneg : Real.exp (-c * x) = (Real.exp (c * x))⁻¹ := by rw [← Real.exp_neg]; ring_nf
  rw [hneg, Real.rpow_neg hx.le, Real.rpow_natCast]
  have hfac_pos : (0 : ℝ) < (Nat.factorial A : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos A)
  have h1 : (Real.exp (c * x))⁻¹ ≤ ((c * x) ^ A / (Nat.factorial A : ℝ))⁻¹ :=
    inv_anti₀ (by positivity) hterm
  have h2 : ((c * x) ^ A / (Nat.factorial A : ℝ))⁻¹ = ((Nat.factorial A : ℕ) : ℝ) / c ^ A * (x ^ A)⁻¹ := by
    rw [mul_pow]; field_simp [hfac_pos.ne', (pow_pos hc A).ne', (pow_pos hx A).ne']
  linarith

/-- Explicit residue class realizing `oddMod3 X m₀ Z₀ = apIcc X (2 * 3 ^ m₀) r₀`. -/
private def oddMod3Rep (m₀ : ℕ) (Z₀ : ZMod (3 ^ m₀)) : ℕ :=
  if Z₀.val % 2 = 1 then Z₀.val else Z₀.val + 3 ^ m₀

private theorem oddMod3_eq_apIcc (X m₀ : ℕ) (Z₀ : ZMod (3 ^ m₀)) :
    oddMod3 X m₀ Z₀ = apIcc X (2 * 3 ^ m₀) (oddMod3Rep m₀ Z₀) := by
  have h3pos : 0 < 3 ^ m₀ := Nat.pow_pos (by decide)
  have h3odd : 3 ^ m₀ % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
  have hZlt : Z₀.val < 3 ^ m₀ := Z₀.val_lt
  have hrep_lt : oddMod3Rep m₀ Z₀ < 2 * 3 ^ m₀ := by
    unfold oddMod3Rep; split_ifs <;> omega
  have hrep_odd : oddMod3Rep m₀ Z₀ % 2 = 1 := by
    unfold oddMod3Rep; split_ifs with h <;> omega
  have hrep_mod3 : oddMod3Rep m₀ Z₀ % 3 ^ m₀ = Z₀.val := by
    unfold oddMod3Rep; split_ifs
    · exact Nat.mod_eq_of_lt hZlt
    · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hZlt]
  ext N
  simp only [oddMod3, apIcc, Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  rw [Nat.mod_eq_of_lt hrep_lt]
  constructor
  · rintro ⟨hNodd, hNZ⟩
    have hN2 : N % 2 = 1 := Nat.odd_iff.mp hNodd
    have hN3 : N % 3 ^ m₀ = Z₀.val := by
      have h1 : (N : ZMod (3 ^ m₀)).val = Z₀.val := congrArg ZMod.val hNZ
      rwa [ZMod.val_natCast] at h1
    have hcop : Nat.Coprime 2 (3 ^ m₀) := Nat.Coprime.pow_right m₀ (by decide)
    have hmeq2 : Nat.ModEq 2 N (oddMod3Rep m₀ Z₀) := by
      change N % 2 = oddMod3Rep m₀ Z₀ % 2; rw [hN2, hrep_odd]
    have hmeq3 : Nat.ModEq (3 ^ m₀) N (oddMod3Rep m₀ Z₀) := by
      change N % 3 ^ m₀ = oddMod3Rep m₀ Z₀ % 3 ^ m₀; rw [hN3, hrep_mod3]
    have hmeq := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmeq2, hmeq3⟩
    change N % (2 * 3 ^ m₀) = oddMod3Rep m₀ Z₀ % (2 * 3 ^ m₀) at hmeq
    rwa [Nat.mod_eq_of_lt hrep_lt] at hmeq
  · intro hNmod
    constructor
    · have h2 : N % 2 = (N % (2 * 3 ^ m₀)) % 2 := (Nat.mod_mul_right_mod N 2 (3 ^ m₀)).symm
      rw [hNmod, hrep_odd] at h2
      exact Nat.odd_iff.mpr h2
    · have h3 : N % 3 ^ m₀ = (N % (2 * 3 ^ m₀)) % 3 ^ m₀ := (Nat.mod_mul_left_mod N 2 (3 ^ m₀)).symm
      rw [hNmod, hrep_mod3] at h3
      apply ZMod.val_injective
      rw [ZMod.val_natCast, h3]

private theorem card_oddMod3_bounds (X m₀ : ℕ) (Z₀ : ZMod (3 ^ m₀)) :
    (X : ℝ) / ((2 * 3 ^ m₀ : ℕ) : ℝ) - 1 ≤ ((oddMod3 X m₀ Z₀).card : ℝ) ∧
    ((oddMod3 X m₀ Z₀).card : ℝ) ≤ (X : ℝ) / ((2 * 3 ^ m₀ : ℕ) : ℝ) + 1 := by
  rw [oddMod3_eq_apIcc]
  exact card_apIcc_bounds (a := 2 * 3 ^ m₀) (Nat.one_le_iff_ne_zero.mpr (by positivity)) X (oddMod3Rep m₀ Z₀)

private theorem oddMod3_card_le_add_one (X m₀ : ℕ) (Z₀ : ZMod (3 ^ m₀)) :
    ((oddMod3 X m₀ Z₀).card : ℝ) ≤ (X : ℝ) / ((2 * 3 ^ m₀ : ℕ) : ℝ) + 1 :=
  (card_oddMod3_bounds X m₀ Z₀).2

/-- Dyadic decomposition of `oddMod3 X m₀ Z₀` into `K` dyadic shells plus a core `oddMod3 (X / 2^K)`. -/
private theorem probOddMod3_sub_le_of_dyadic {X K m₀ : ℕ} (Z₀ : ZMod (3 ^ m₀))
    (hX : 4 * 3 ^ m₀ ≤ X) (P : ℕ → Prop) {p ε : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 ≤ ε)
    (hdy : ∀ j < K, |probDyadicOddMod3 (X / 2 ^ j) m₀ Z₀ P - p| ≤ ε) :
    |probOddMod3 X m₀ Z₀ P - p| ≤
      ε + ((oddMod3 (X / 2 ^ K) m₀ Z₀).card : ℝ) / ((oddMod3 X m₀ Z₀).card : ℝ) := by
  have hcard_ge : (1 : ℝ) ≤ ((oddMod3 X m₀ Z₀).card : ℝ) := by
    have hlo := (card_oddMod3_bounds X m₀ Z₀).1
    have hX4 : 4 * ((3 ^ m₀ : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have h2 : (2 : ℝ) ≤ (X : ℝ) / ((2 * 3 ^ m₀ : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by positivity)]; push_cast at hX4 ⊢; linarith
    linarith
  have hcard_pos : (0 : ℝ) < ((oddMod3 X m₀ Z₀).card : ℝ) := by linarith
  -- Induction on `K` for the raw count deviation `|#(oddMod3 X ∩ P) - p * #oddMod3 X|`.
  have hcount : ∀ n : ℕ, (∀ j < n, |probDyadicOddMod3 (X / 2 ^ j) m₀ Z₀ P - p| ≤ ε) →
      |(((oddMod3 X m₀ Z₀).filter P).card : ℝ) - p * ((oddMod3 X m₀ Z₀).card : ℝ)| ≤
        ε * ((oddMod3 X m₀ Z₀).card : ℝ) + ((oddMod3 (X / 2 ^ n) m₀ Z₀).card : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [pow_zero, Nat.div_one]
      have h1 : (((oddMod3 X m₀ Z₀).filter P).card : ℝ) ≤ ((oddMod3 X m₀ Z₀).card : ℝ) := by
        exact_mod_cast Finset.card_filter_le _ _
      have h2 : 0 ≤ (((oddMod3 X m₀ Z₀).filter P).card : ℝ) := Nat.cast_nonneg _
      have h3 : 0 ≤ p * ((oddMod3 X m₀ Z₀).card : ℝ) := mul_nonneg hp0 (Nat.cast_nonneg _)
      have h4 : p * ((oddMod3 X m₀ Z₀).card : ℝ) ≤ ((oddMod3 X m₀ Z₀).card : ℝ) := by nlinarith
      have h5 : 0 ≤ ε * ((oddMod3 X m₀ Z₀).card : ℝ) := mul_nonneg hε (Nat.cast_nonneg _)
      rw [abs_le]; constructor <;> linarith
    | succ n ih =>
      intro hdy_s
      -- Prove the exact partition `oddMod3 X = oddMod3 (X / 2^(n+1)) ⊔ ⋃_{j < n+1} dyadicOddMod3 (X / 2^j)` directly!
      have hstep_part : ∀ Y : ℕ,
          oddMod3 Y m₀ Z₀ = oddMod3 (Y / 2) m₀ Z₀ ∪ dyadicOddMod3 Y m₀ Z₀ ∧
          Disjoint (oddMod3 (Y / 2) m₀ Z₀) (dyadicOddMod3 Y m₀ Z₀) := by
        intro Y
        constructor
        · ext N; simp only [oddMod3, dyadicOddMod3, Finset.mem_union, Finset.mem_filter,
            Finset.mem_Icc, Finset.mem_Ioc]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩
            by_cases hle : N ≤ Y / 2
            · exact Or.inl ⟨⟨h1, hle⟩, h3⟩
            · exact Or.inr ⟨⟨by omega, h2⟩, h3⟩
          · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
            · exact ⟨⟨h1, by omega⟩, h3⟩
            · exact ⟨⟨by omega, h2⟩, h3⟩
        · rw [Finset.disjoint_left]; intro N h1 h2
          simp only [oddMod3, dyadicOddMod3, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
          omega
      -- Better: prove inductively the exact count error on `oddMod3 X \ oddMod3 (X / 2^n)`!
      have hdiff_bound : ∀ k : ℕ, (∀ j < k, |probDyadicOddMod3 (X / 2 ^ j) m₀ Z₀ P - p| ≤ ε) →
          |((((oddMod3 X m₀ Z₀).filter P).card : ℝ) - p * ((oddMod3 X m₀ Z₀).card : ℝ)) -
           ((((oddMod3 (X / 2 ^ k) m₀ Z₀).filter P).card : ℝ) -
             p * ((oddMod3 (X / 2 ^ k) m₀ Z₀).card : ℝ))| ≤
            ε * (((oddMod3 X m₀ Z₀).card : ℝ) - ((oddMod3 (X / 2 ^ k) m₀ Z₀).card : ℝ)) := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ihk =>
          intro hdk
          have hprev := ihk (fun j hj => hdk j (Nat.lt_succ_of_lt hj))
          set Y : ℕ := X / 2 ^ k
          have hY2 : Y / 2 = X / 2 ^ (k + 1) := by
            dsimp only [Y]; rw [Nat.div_div_eq_div_mul, pow_succ]
          rcases hstep_part Y with ⟨hun, hdisj⟩
          have hcard_Y : ((oddMod3 Y m₀ Z₀).card : ℝ) =
              ((oddMod3 (Y / 2) m₀ Z₀).card : ℝ) + ((dyadicOddMod3 Y m₀ Z₀).card : ℝ) := by
            rw [hun, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
          have hcard_YP : (((oddMod3 Y m₀ Z₀).filter P).card : ℝ) =
              (((oddMod3 (Y / 2) m₀ Z₀).filter P).card : ℝ) +
              (((dyadicOddMod3 Y m₀ Z₀).filter P).card : ℝ) := by
            rw [hun, Finset.filter_union,
                Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj), Nat.cast_add]
          have hdy_k : |(((dyadicOddMod3 Y m₀ Z₀).filter P).card : ℝ) -
              p * ((dyadicOddMod3 Y m₀ Z₀).card : ℝ)| ≤ ε * ((dyadicOddMod3 Y m₀ Z₀).card : ℝ) := by
            by_cases hD0 : (dyadicOddMod3 Y m₀ Z₀).card = 0
            · have hE0 : ((dyadicOddMod3 Y m₀ Z₀).filter P).card = 0 :=
                Nat.eq_zero_of_le_zero (by rw [← hD0]; exact Finset.card_filter_le _ _)
              simp [hD0, hE0]
            · have hDpos : (0 : ℝ) < ((dyadicOddMod3 Y m₀ Z₀).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD0)
              have hprob : |probDyadicOddMod3 Y m₀ Z₀ P - p| ≤ ε := hdk k (Nat.lt_succ_self k)
              unfold probDyadicOddMod3 at hprob
              have hmul := mul_le_mul_of_nonneg_right hprob hDpos.le
              have hmul' : |((((dyadicOddMod3 Y m₀ Z₀).filter P).card : ℝ) / ((dyadicOddMod3 Y m₀ Z₀).card : ℝ) - p) *
                  ((dyadicOddMod3 Y m₀ Z₀).card : ℝ)| ≤ ε * ((dyadicOddMod3 Y m₀ Z₀).card : ℝ) := by
                rw [abs_mul, abs_of_pos hDpos]; exact hmul
              rwa [sub_mul, div_mul_cancel₀ _ hDpos.ne'] at hmul'
          rw [← hY2]
          have hprev' : |((((oddMod3 X m₀ Z₀).filter P).card : ℝ) - p * ((oddMod3 X m₀ Z₀).card : ℝ)) -
              ((((oddMod3 Y m₀ Z₀).filter P).card : ℝ) - p * ((oddMod3 Y m₀ Z₀).card : ℝ))| ≤
              ε * (((oddMod3 X m₀ Z₀).card : ℝ) - ((oddMod3 Y m₀ Z₀).card : ℝ)) := hprev
          have hstep_eq : ((((oddMod3 X m₀ Z₀).filter P).card : ℝ) - p * ((oddMod3 X m₀ Z₀).card : ℝ)) -
              ((((oddMod3 (Y / 2) m₀ Z₀).filter P).card : ℝ) - p * ((oddMod3 (Y / 2) m₀ Z₀).card : ℝ)) =
              (((((oddMod3 X m₀ Z₀).filter P).card : ℝ) - p * ((oddMod3 X m₀ Z₀).card : ℝ)) -
               ((((oddMod3 Y m₀ Z₀).filter P).card : ℝ) - p * ((oddMod3 Y m₀ Z₀).card : ℝ))) +
              ((((dyadicOddMod3 Y m₀ Z₀).filter P).card : ℝ) - p * ((dyadicOddMod3 Y m₀ Z₀).card : ℝ)) := by
            rw [hcard_Y, hcard_YP]; ring
          rw [hstep_eq]
          calc |(_ + _)| ≤ |_ - _| + |_ - _| := abs_add_le _ _
            _ ≤ ε * (((oddMod3 X m₀ Z₀).card : ℝ) - ((oddMod3 Y m₀ Z₀).card : ℝ)) +
                ε * ((dyadicOddMod3 Y m₀ Z₀).card : ℝ) := add_le_add hprev' hdy_k
            _ = ε * (((oddMod3 X m₀ Z₀).card : ℝ) - ((oddMod3 (Y / 2) m₀ Z₀).card : ℝ)) := by
                rw [hcard_Y]; ring
      have hd := hdiff_bound (n + 1) hdy_s
      have hcore : |(((oddMod3 (X / 2 ^ (n + 1)) m₀ Z₀).filter P).card : ℝ) -
          p * ((oddMod3 (X / 2 ^ (n + 1)) m₀ Z₀).card : ℝ)| ≤
          ((oddMod3 (X / 2 ^ (n + 1)) m₀ Z₀).card : ℝ) := by
        have h1 : (((oddMod3 (X / 2 ^ (n + 1)) m₀ Z₀).filter P).card : ℝ) ≤
            ((oddMod3 (X / 2 ^ (n + 1)) m₀ Z₀).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
        have h2 : 0 ≤ (((oddMod3 (X / 2 ^ (n + 1)) m₀ Z₀).filter P).card : ℝ) := Nat.cast_nonneg _
        have h3 : 0 ≤ p * ((oddMod3 (X / 2 ^ (n + 1)) m₀ Z₀).card : ℝ) := mul_nonneg hp0 (Nat.cast_nonneg _)
        have h4 : p * ((oddMod3 (X / 2 ^ (n + 1)) m₀ Z₀).card : ℝ) ≤
            ((oddMod3 (X / 2 ^ (n + 1)) m₀ Z₀).card : ℝ) := by nlinarith
        rw [abs_le]; constructor <;> linarith
      have hcore_nn : 0 ≤ ε * ((oddMod3 (X / 2 ^ (n + 1)) m₀ Z₀).card : ℝ) :=
        mul_nonneg hε (Nat.cast_nonneg _)
      have htri := abs_add_le
        (((((oddMod3 X m₀ Z₀).filter P).card : ℝ) - p * ((oddMod3 X m₀ Z₀).card : ℝ)) -
         ((((oddMod3 (X / 2 ^ (n + 1)) m₀ Z₀).filter P).card : ℝ) -
           p * ((oddMod3 (X / 2 ^ (n + 1)) m₀ Z₀).card : ℝ)))
        ((((oddMod3 (X / 2 ^ (n + 1)) m₀ Z₀).filter P).card : ℝ) -
          p * ((oddMod3 (X / 2 ^ (n + 1)) m₀ Z₀).card : ℝ))
      have hsimp : ((((oddMod3 X m₀ Z₀).filter P).card : ℝ) - p * ((oddMod3 X m₀ Z₀).card : ℝ)) -
          ((((oddMod3 (X / 2 ^ (n + 1)) m₀ Z₀).filter P).card : ℝ) -
            p * ((oddMod3 (X / 2 ^ (n + 1)) m₀ Z₀).card : ℝ)) +
          ((((oddMod3 (X / 2 ^ (n + 1)) m₀ Z₀).filter P).card : ℝ) -
            p * ((oddMod3 (X / 2 ^ (n + 1)) m₀ Z₀).card : ℝ)) =
          (((oddMod3 X m₀ Z₀).filter P).card : ℝ) - p * ((oddMod3 X m₀ Z₀).card : ℝ) := by ring
      rw [hsimp] at htri
      linarith
  have hc := hcount K hdy
  unfold probOddMod3
  rw [show (((oddMod3 X m₀ Z₀).filter P).card : ℝ) / ((oddMod3 X m₀ Z₀).card : ℝ) - p =
      ((((oddMod3 X m₀ Z₀).filter P).card : ℝ) - p * ((oddMod3 X m₀ Z₀).card : ℝ)) /
        ((oddMod3 X m₀ Z₀).card : ℝ) by field_simp [hcard_pos.ne']]
  rw [abs_div, abs_of_pos hcard_pos, div_le_iff₀ hcard_pos]
  have hrhs : (ε + ((oddMod3 (X / 2 ^ K) m₀ Z₀).card : ℝ) / ((oddMod3 X m₀ Z₀).card : ℝ)) *
      ((oddMod3 X m₀ Z₀).card : ℝ) =
      ε * ((oddMod3 X m₀ Z₀).card : ℝ) + ((oddMod3 (X / 2 ^ K) m₀ Z₀).card : ℝ) := by
    field_simp [hcard_pos.ne']
  linarith

/-- Helper for `tv_fixed_horizon_oddMod3`: dyadic shell decomposition in the large-`X` regime. -/
private theorem tv_fixed_horizon_oddMod3_large {A m₀ : ℕ} (hA : 1 ≤ A)
    {c c' η K_dy : ℝ} (hc0 : 0 < c) (hc'_gt : c < c') (hc'_pos : 0 < c')
    (hη_eq : η = 1 - c / c') (hη_pos : 0 < η) (hη_lt1 : η < 1) (hK_dy_pos : 0 < K_dy)
    (hdy : ∀ {X m m₀ : ℕ}, 2 ≤ X → m ≤ ⌊c' * Real.log (X : ℝ)⌋₊ → m₀ ≤ ⌊Real.sqrt (Real.log (X : ℝ))⌋₊ →
      ∀ (Z₀ : ZMod (3 ^ m₀)) (E : ℕ → Prop),
        |probDyadicOddMod3 X m₀ Z₀ (fun N => E (syracuseVals m N).sum) - syrSumLaw m E| ≤
          K_dy * (Real.log (X : ℝ)) ^ (-(A : ℝ)))
    {X m : ℕ} (Z₀ : ZMod (3 ^ m₀)) (hX2 : 2 ≤ X) (hm : m ≤ ⌊c * Real.log (X : ℝ)⌋₊)
    (hL400 : 400 ≤ Real.log (X : ℝ))
    (hLη : (16 * (A : ℝ) / η) ^ (4 : ℕ) ≤ Real.log (X : ℝ))
    (hLm₀ : 2 * ((m₀ : ℝ) + 1) ^ 2 ≤ Real.log (X : ℝ))
    (hL3 : 2 * Real.log ((8 * 3 ^ m₀ : ℕ) : ℝ) + 10 ≤ Real.log (X : ℝ))
    (E : ℕ → Prop) :
    |probOddMod3 X m₀ Z₀ (fun N => E (syracuseVals m N).sum) - syrSumLaw m E| ≤
      (K_dy * (1 - η / 2) ^ (-(A : ℝ)) + 8) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have h1mη_pos : 0 < 1 - η / 2 := by linarith only [hη_lt1]
  set K_sh : ℕ := ⌊(A : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2⌋₊ + 1
  have hKsh_log2_ge : (A : ℝ) * Real.log (Real.log (X : ℝ)) ≤ (K_sh : ℝ) * Real.log 2 := by
    have hfl := Nat.lt_floor_add_one ((A : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2)
    have h1 : (A : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2 ≤ (K_sh : ℝ) := by
      dsimp only [K_sh]; push_cast; linarith only [hfl]
    exact (div_le_iff₀ log_two_pos_ebl).mp h1
  have hKsh_log2_le : (K_sh : ℝ) * Real.log 2 + 2 ≤ (η / 2) * Real.log (X : ℝ) := by
    have hloglog : Real.log (Real.log (X : ℝ)) ≤ 4 * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
      have h1 : Real.log ((Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) ≤ (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_rpow hlogX_pos] at h1; linarith only [h1]
    have hq : 16 * (A : ℝ) / η ≤ (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) hLη (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h
      exact h
    have h16A : 16 * (A : ℝ) ≤ η * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
      have := (div_le_iff₀ hη_pos).mp hq; linarith only [this]
    have hA_term : (A : ℝ) * Real.log (Real.log (X : ℝ)) ≤ (η / 4) * Real.log (X : ℝ) := by
      have h1 : (A : ℝ) * Real.log (Real.log (X : ℝ)) ≤
          (1 / 4 : ℝ) * (16 * (A : ℝ)) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
        have := mul_le_mul_of_nonneg_left hloglog (Nat.cast_nonneg A); linarith only [this]
      have h2 : (1 / 4 : ℝ) * (16 * (A : ℝ)) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) ≤
          (1 / 4 : ℝ) * (η * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h16A (by norm_num : (0 : ℝ) ≤ 1 / 4)) (by positivity)
      have hsq : (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) ≤ Real.log (X : ℝ) := by
        rw [← Real.rpow_add hlogX_pos, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num]
        calc (Real.log (X : ℝ)) ^ (1 / 2 : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [hL400]) (by norm_num)
          _ = Real.log (X : ℝ) := Real.rpow_one _
      have h3 : (1 / 4 : ℝ) * (η * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) ≤
          (η / 4) * Real.log (X : ℝ) := by
        have hm' := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ η / 4)
        linarith only [hm', show (1 / 4 : ℝ) * (η * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) =
          (η / 4) * ((Real.log (X : ℝ)) ^ (1 / 4 : ℝ) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) by ring]
      linarith only [h1, h2, h3]
    have hK_fl : (K_sh : ℝ) * Real.log 2 ≤ (A : ℝ) * Real.log (Real.log (X : ℝ)) + Real.log 2 := by
      have hfl : (⌊(A : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2⌋₊ : ℝ) ≤
          (A : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2 :=
        Nat.floor_le (by have : 0 ≤ Real.log (Real.log (X : ℝ)) := Real.log_nonneg (by linarith only [hL400]); positivity)
      have h1 : (K_sh : ℝ) ≤ (A : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2 + 1 := by
        dsimp only [K_sh]; push_cast; linarith only [hfl]
      have h2 := mul_le_mul_of_nonneg_right h1 log_two_pos_ebl.le
      rwa [add_mul, div_mul_cancel₀ _ log_two_pos_ebl.ne', one_mul] at h2
    have hηX : 16 ≤ η * Real.log (X : ℝ) := by
      have h2 : (16 : ℝ) ≤ η * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
        have : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
        linarith only [h16A, this]
      have h3 : (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) ≤ Real.log (X : ℝ) := by
        calc (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [hL400]) (by norm_num)
          _ = Real.log (X : ℝ) := Real.rpow_one _
      exact le_trans h2 (mul_le_mul_of_nonneg_left h3 hη_pos.le)
    have hlog2_lt1 : Real.log 2 < 1 := by
      have h2e : (2 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      have := Real.log_lt_log (by norm_num) h2e; rwa [Real.log_exp] at this
    linarith only [hA_term, hK_fl, hηX, hlog2_lt1]
  have h2K_ge : (Real.log (X : ℝ)) ^ (A : ℝ) ≤ ((2 ^ K_sh : ℕ) : ℝ) := by
    have h1 : Real.log ((Real.log (X : ℝ)) ^ (A : ℝ)) ≤ Real.log (((2 ^ K_sh : ℕ) : ℝ)) := by
      rw [Real.log_rpow hlogX_pos, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      exact hKsh_log2_ge
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp h1
  have hX_ge_83 : 8 * 3 ^ m₀ ≤ X := by
    have h1 : Real.log ((8 * 3 ^ m₀ : ℕ) : ℝ) ≤ Real.log (X : ℝ) := by
      have : 0 ≤ Real.log ((8 * 3 ^ m₀ : ℕ) : ℝ) := Real.log_nonneg (by
        have : 1 ≤ 8 * 3 ^ m₀ := Nat.one_le_iff_ne_zero.mpr (by positivity)
        exact_mod_cast this)
      linarith only [hL3, this]
    exact_mod_cast (Real.log_le_log_iff (by positivity) hX_pos).mp h1
  have hX_div_ge : 8 * ((3 ^ m₀ : ℕ) : ℝ) ≤ (X : ℝ) / ((2 ^ K_sh : ℕ) : ℝ) := by
    have hlog_div : Real.log ((8 * 3 ^ m₀ : ℕ) : ℝ) ≤ Real.log ((X : ℝ) / ((2 ^ K_sh : ℕ) : ℝ)) := by
      rw [Real.log_div hX_pos.ne' (by positivity), Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      have hhalf : (η / 2) * Real.log (X : ℝ) ≤ (1 / 2 : ℝ) * Real.log (X : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hη_lt1]) hlogX_pos.le
      linarith only [hL3, hKsh_log2_le, hhalf]
    have hR := (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_div
    rwa [Nat.cast_mul, Nat.cast_ofNat] at hR
  have hε_dy : ∀ j < K_sh,
      |probDyadicOddMod3 (X / 2 ^ j) m₀ Z₀ (fun N => E (syracuseVals m N).sum) - syrSumLaw m E| ≤
        K_dy * (1 - η / 2) ^ (-(A : ℝ)) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
    intro j hj
    set Y : ℕ := X / 2 ^ j
    have h2j_le : ((2 ^ j : ℕ) : ℝ) ≤ ((2 ^ K_sh : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) (le_of_lt hj))
    have hY_lo : (X : ℝ) / (2 * ((2 ^ K_sh : ℕ) : ℝ)) ≤ (Y : ℝ) := by
      have h1 : (X : ℝ) / ((2 ^ j : ℕ) : ℝ) - 1 ≤ (Y : ℝ) := by
        have hnat : X < 2 ^ j * (Y + 1) := by
          dsimp only [Y]; have := Nat.div_add_mod X (2 ^ j); have := Nat.mod_lt X (Nat.two_pow_pos j); nlinarith
        have hR : (X : ℝ) < ((2 ^ j : ℕ) : ℝ) * ((Y : ℝ) + 1) := by exact_mod_cast hnat
        rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith only [hR]
      have h2 : (X : ℝ) / ((2 ^ K_sh : ℕ) : ℝ) ≤ (X : ℝ) / ((2 ^ j : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left hX_pos.le (by positivity) h2j_le
      have h3 : (8 : ℝ) ≤ (X : ℝ) / ((2 ^ K_sh : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ ((3 ^ m₀ : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow m₀ 3 (by decide)
        linarith only [hX_div_ge, this]
      have h4 : (X : ℝ) / (2 * ((2 ^ K_sh : ℕ) : ℝ)) = ((X : ℝ) / ((2 ^ K_sh : ℕ) : ℝ)) / 2 := by ring
      linarith only [h1, h2, h3, h4]
    have hY2 : 2 ≤ Y := by
      have h3 : (8 : ℝ) ≤ (X : ℝ) / ((2 ^ K_sh : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ ((3 ^ m₀ : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow m₀ 3 (by decide)
        linarith only [hX_div_ge, this]
      have h4 : (X : ℝ) / (2 * ((2 ^ K_sh : ℕ) : ℝ)) = ((X : ℝ) / ((2 ^ K_sh : ℕ) : ℝ)) / 2 := by ring
      exact_mod_cast (show (2 : ℝ) ≤ (Y : ℝ) by linarith only [hY_lo, h3, h4])
    have hlogY_ge : (1 - η / 2) * Real.log (X : ℝ) ≤ Real.log (Y : ℝ) := by
      have hlog := Real.log_le_log (by positivity) hY_lo
      rw [Real.log_div hX_pos.ne' (by positivity), Real.log_mul (by norm_num) (by positivity),
          Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
      have hlog2_lt2 : Real.log 2 < 2 := by
        have h2e : (2 : ℝ) < Real.exp 2 := by linarith only [Real.add_one_le_exp (2 : ℝ)]
        have := Real.log_lt_log (by norm_num) h2e; rwa [Real.log_exp] at this
      linarith only [hlog, hKsh_log2_le, hlog2_lt2]
    have hm_fl : m ≤ ⌊c' * Real.log (Y : ℝ)⌋₊ := by
      apply Nat.le_floor
      have hmR : (m : ℝ) ≤ c * Real.log (X : ℝ) :=
        le_trans (Nat.cast_le.mpr hm) (Nat.floor_le (by positivity))
      have h1 : c ≤ c' * (1 - η / 2) := by
        rw [hη_eq]
        have hrew : c' * (1 - (1 - c / c') / 2) = (c' + c) / 2 := by field_simp [hc'_pos.ne']; ring
        linarith only [hrew, hc'_gt]
      calc (m : ℝ) ≤ c * Real.log (X : ℝ) := hmR
        _ ≤ (c' * (1 - η / 2)) * Real.log (X : ℝ) := mul_le_mul_of_nonneg_right h1 hlogX_pos.le
        _ = c' * ((1 - η / 2) * Real.log (X : ℝ)) := by ring
        _ ≤ c' * Real.log (Y : ℝ) := mul_le_mul_of_nonneg_left hlogY_ge hc'_pos.le
    have hm₀_fl : m₀ ≤ ⌊Real.sqrt (Real.log (Y : ℝ))⌋₊ := by
      apply Nat.le_floor
      have hhalf : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log (Y : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_right (by linarith only [hη_lt1]) hlogX_pos.le) hlogY_ge
      have hsq : (m₀ : ℝ) ^ 2 ≤ Real.log (Y : ℝ) := by
        have h1 : (m₀ : ℝ) ^ 2 ≤ ((m₀ : ℝ) + 1) ^ 2 := by nlinarith only [Nat.cast_nonneg (α := ℝ) m₀]
        linarith only [h1, hLm₀, hhalf]
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at hrt
    have hres := hdy hY2 hm_fl hm₀_fl Z₀ E
    have hrpow : (Real.log (Y : ℝ)) ^ (-(A : ℝ)) ≤
        (1 - η / 2) ^ (-(A : ℝ)) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      have h := Real.rpow_le_rpow_of_nonpos (z := -(A : ℝ)) (mul_pos h1mη_pos hlogX_pos) hlogY_ge
        (by linarith only [Nat.cast_nonneg (α := ℝ) A])
      rwa [Real.mul_rpow h1mη_pos.le hlogX_pos.le] at h
    calc |probDyadicOddMod3 Y m₀ Z₀ (fun N => E (syracuseVals m N).sum) - syrSumLaw m E|
        ≤ K_dy * (Real.log (Y : ℝ)) ^ (-(A : ℝ)) := hres
      _ ≤ K_dy * ((1 - η / 2) ^ (-(A : ℝ)) * (Real.log (X : ℝ)) ^ (-(A : ℝ))) :=
          mul_le_mul_of_nonneg_left hrpow hK_dy_pos.le
      _ = K_dy * (1 - η / 2) ^ (-(A : ℝ)) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by ring
  have hdy_comb := probOddMod3_sub_le_of_dyadic (K := K_sh) Z₀ (by omega)
    (fun N => E (syracuseVals m N).sum) (syrSumLaw_nonneg m E) (syrSumLaw_le_one m E)
    (by positivity) hε_dy
  have hcore_ratio : ((oddMod3 (X / 2 ^ K_sh) m₀ Z₀).card : ℝ) / ((oddMod3 X m₀ Z₀).card : ℝ) ≤
      8 * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
    have hnum_le : ((oddMod3 (X / 2 ^ K_sh) m₀ Z₀).card : ℝ) ≤
        2 * ((X : ℝ) / ((2 ^ K_sh : ℕ) : ℝ) / ((2 * 3 ^ m₀ : ℕ) : ℝ)) := by
      have h1 := oddMod3_card_le_add_one (X / 2 ^ K_sh) m₀ Z₀
      have hdiv : ((X / 2 ^ K_sh : ℕ) : ℝ) ≤ (X : ℝ) / ((2 ^ K_sh : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self X (2 ^ K_sh)
      have h2 : ((X / 2 ^ K_sh : ℕ) : ℝ) / ((2 * 3 ^ m₀ : ℕ) : ℝ) ≤
          (X : ℝ) / ((2 ^ K_sh : ℕ) : ℝ) / ((2 * 3 ^ m₀ : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hdiv (by positivity)
      have hge1 : (1 : ℝ) ≤ (X : ℝ) / ((2 ^ K_sh : ℕ) : ℝ) / ((2 * 3 ^ m₀ : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by positivity), one_mul, Nat.cast_mul, Nat.cast_ofNat]
        linarith only [hX_div_ge]
      linarith only [h1, h2, hge1]
    have hden_ge : (X : ℝ) / ((2 * 3 ^ m₀ : ℕ) : ℝ) / 2 ≤ ((oddMod3 X m₀ Z₀).card : ℝ) := by
      have h1 := (card_oddMod3_bounds X m₀ Z₀).1
      have h2 : (2 : ℝ) ≤ (X : ℝ) / ((2 * 3 ^ m₀ : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by positivity), Nat.cast_mul, Nat.cast_ofNat]
        have hX8R : (8 : ℝ) * ((3 ^ m₀ : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_ge_83
        linarith only [hX8R]
      linarith only [h1, h2]
    have hden_pos : (0 : ℝ) < ((oddMod3 X m₀ Z₀).card : ℝ) := lt_of_lt_of_le (by positivity) hden_ge
    rw [div_le_iff₀ hden_pos]
    have hinv2K : ((2 ^ K_sh : ℕ) : ℝ)⁻¹ ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      rw [Real.rpow_neg hlogX_pos.le]
      exact inv_anti₀ (by positivity) h2K_ge
    have hmul : 2 * ((X : ℝ) / ((2 ^ K_sh : ℕ) : ℝ) / ((2 * 3 ^ m₀ : ℕ) : ℝ)) =
        4 * ((2 ^ K_sh : ℕ) : ℝ)⁻¹ * ((X : ℝ) / ((2 * 3 ^ m₀ : ℕ) : ℝ) / 2) := by ring
    have h1 := mul_le_mul hinv2K hden_ge (by positivity) (by positivity)
    have h4 : 4 * (((2 ^ K_sh : ℕ) : ℝ)⁻¹ * ((X : ℝ) / ((2 * 3 ^ m₀ : ℕ) : ℝ) / 2)) ≤
        4 * ((Real.log (X : ℝ)) ^ (-(A : ℝ)) * ((oddMod3 X m₀ Z₀).card : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    have hnn : 0 ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)) * ((oddMod3 X m₀ Z₀).card : ℝ) := by positivity
    linarith only [hnum_le, hmul, h4, hnn]
  linarith only [hdy_comb, hcore_ratio,
    show (K_dy * (1 - η / 2) ^ (-(A : ℝ)) + 8) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) =
      K_dy * (1 - η / 2) ^ (-(A : ℝ)) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) +
        8 * (Real.log (X : ℝ)) ^ (-(A : ℝ)) by ring]

/-- Fixed-horizon TV coupling lifted from `dyadicOddMod3` to full `oddMod3 X m₀ Z₀`
(for any fixed `m₀ : ℕ` and `0 < c < 1 / log(4/3)`). -/
private theorem tv_fixed_horizon_oddMod3 (A m₀ : ℕ) (hA : 1 ≤ A) {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X m : ℕ} (Z₀ : ZMod (3 ^ m₀)), 2 ≤ X → m ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        ∀ E : ℕ → Prop,
          |probOddMod3 X m₀ Z₀ (fun N => E (syracuseVals m N).sum) - syrSumLaw m E| ≤
            K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  set c' : ℝ := (c + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hc'_gt : c < c' := by dsimp only [c']; linarith only [hclt]
  have hc'_pos : 0 < c' := lt_trans hc0 hc'_gt
  have hc'_lt : c' < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c']; linarith only [hclt]
  set η : ℝ := 1 - c / c'
  have hη_pos : 0 < η := by dsimp only [η]; rw [sub_pos, div_lt_one hc'_pos]; exact hc'_gt
  have hη_lt1 : η < 1 := by dsimp only [η]; have : 0 < c / c' := div_pos hc0 hc'_pos; linarith only [this]
  obtain ⟨K_dy, hK_dy_pos, hdy⟩ := tv_fixed_horizon_dyadicOddMod3 A hA hc'_pos hc'_lt
  set L_sh : ℝ := max 400 (max ((16 * (A : ℝ) / η) ^ (4 : ℕ))
    (max (2 * ((m₀ : ℝ) + 1) ^ 2) (2 * Real.log ((8 * 3 ^ m₀ : ℕ) : ℝ) + 10)))
  have hL_sh_pos : 0 < L_sh := by have : 400 ≤ L_sh := le_max_left _ _; linarith only [this]
  set K : ℝ := max (L_sh ^ (A : ℝ)) (K_dy * (1 - η / 2) ^ (-(A : ℝ)) + 8)
  have hK_pos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hL_sh_pos _) (le_max_left _ _)
  refine ⟨K, hK_pos, fun {X m} Z₀ hX2 hm E => ?_⟩
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  by_cases hlarge : L_sh ≤ Real.log (X : ℝ)
  · have hres := tv_fixed_horizon_oddMod3_large hA hc0 hc'_gt hc'_pos rfl hη_pos hη_lt1 hK_dy_pos
      hdy Z₀ hX2 hm (le_trans (le_max_left _ _) hlarge)
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlarge)
      (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hlarge)
      (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hlarge) E
    have hmul_K := mul_le_mul_of_nonneg_right
      (show K_dy * (1 - η / 2) ^ (-(A : ℝ)) + 8 ≤ K from le_max_right _ _)
      (show 0 ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)) by positivity)
    exact le_trans hres hmul_K
  · have hlt : Real.log (X : ℝ) < L_sh := not_le.mp hlarge
    have hp0 : 0 ≤ probOddMod3 X m₀ Z₀ (fun N => E (syracuseVals m N).sum) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hp1 : probOddMod3 X m₀ Z₀ (fun N => E (syracuseVals m N).sum) ≤ 1 := by
      unfold probOddMod3
      by_cases h0 : (oddMod3 X m₀ Z₀).card = 0
      · simp [h0]
      · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
        exact_mod_cast Finset.card_filter_le _ _
    have hdiff1 : |probOddMod3 X m₀ Z₀ (fun N => E (syracuseVals m N).sum) - syrSumLaw m E| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith only [hp0, hp1, syrSumLaw_nonneg m E, syrSumLaw_le_one m E]
    have hone_le : (1 : ℝ) ≤ L_sh ^ (A : ℝ) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      have hpow := Real.rpow_le_rpow hlogX_pos.le hlt.le (Nat.cast_nonneg A)
      have hmul := mul_le_mul_of_nonneg_right hpow (show 0 ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)) by positivity)
      rwa [← Real.rpow_add hlogX_pos, add_neg_cancel, Real.rpow_zero] at hmul
    have hK_le := mul_le_mul_of_nonneg_right
      (show L_sh ^ (A : ℝ) ≤ K from le_max_left _ _)
      (show 0 ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)) by positivity)
    linarith only [hdiff1, hone_le, hK_le]

/-- Log-orbit linearization lifted to `oddMod3 X m₀ Z₀` (via `probOddMod3_eq_apIcc` + `probApIcc_log_orbit_approx`!). -/
private theorem probOddMod3_log_orbit_approx (A m₀ : ℕ) (hA : 1 ≤ A) {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X m : ℕ} (Z₀ : ZMod (3 ^ m₀)), 2 ≤ X → m ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        probOddMod3 X m₀ Z₀
            (fun N => ∃ j ≤ m,
              (X : ℝ) ^ (-((1 - c * Real.log (4 / 3 : ℝ)) / 4)) <
                Real.log (syracuseIter j N : ℝ) -
                  (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) ≤
          K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  obtain ⟨K_odd, hK_odd_pos, hodd⟩ := probOddIcc_log_orbit_approx A hA hc0 hclt
  set a : ℕ := 2 * 3 ^ m₀
  have ha1 : 1 ≤ a := by dsimp only [a]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h2a : 2 ∣ a := dvd_mul_right 2 (3 ^ m₀)
  set L_thr : ℝ := max 4 (Real.log ((4 * a : ℕ) : ℝ) + 1)
  have hL_pos : 0 < L_thr := by have : 4 ≤ L_thr := le_max_left _ _; linarith
  set K : ℝ := max (L_thr ^ (A : ℝ)) (2 * (a : ℝ) * K_odd)
  refine ⟨K, lt_of_lt_of_le (Real.rpow_pos_of_pos hL_pos _) (le_max_left _ _), fun {X m} Z₀ hX2 hm => ?_⟩
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  by_cases hlarge : L_thr ≤ Real.log (X : ℝ)
  · have hX_ge : 4 * a ≤ X := by
      have h1 : Real.log ((4 * a : ℕ) : ℝ) ≤ Real.log (X : ℝ) := by
        have := le_trans (le_max_right _ _) hlarge; linarith
      exact_mod_cast (Real.log_le_log_iff (by positivity) (by exact_mod_cast (show 0 < X by omega))).mp h1
    have hrep_odd : Odd (oddMod3Rep m₀ Z₀) := by
      unfold oddMod3Rep
      have h3odd : 3 ^ m₀ % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
      exact Nat.odd_iff.mpr (by split_ifs with h <;> omega)
    have heq_prob : probOddMod3 X m₀ Z₀
        (fun N => ∃ j ≤ m, (X : ℝ) ^ (-((1 - c * Real.log (4 / 3 : ℝ)) / 4)) <
          Real.log (syracuseIter j N : ℝ) -
            (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) =
        probApIcc X a (oddMod3Rep m₀ Z₀)
          (fun N => ∃ j ≤ m, (X : ℝ) ^ (-((1 - c * Real.log (4 / 3 : ℝ)) / 4)) <
            Real.log (syracuseIter j N : ℝ) -
              (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) := by
      unfold probOddMod3 probApIcc; rw [oddMod3_eq_apIcc]
    rw [heq_prob]
    have hdom := probApIcc_le_of_probOddIcc ha1 h2a hrep_odd hX_ge
      (fun N => ∃ j ≤ m, (X : ℝ) ^ (-((1 - c * Real.log (4 / 3 : ℝ)) / 4)) <
        Real.log (syracuseIter j N : ℝ) -
          (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2))
    have h1 := mul_le_mul_of_nonneg_left (hodd hX2 hm) (show (0 : ℝ) ≤ 2 * (a : ℝ) by positivity)
    have h2 : 2 * (a : ℝ) * (K_odd * (Real.log (X : ℝ)) ^ (-(A : ℝ))) ≤ K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    linarith
  · have hlt : Real.log (X : ℝ) < L_thr := not_le.mp hlarge
    have hp1 : ∀ P : ℕ → Prop, probOddMod3 X m₀ Z₀ P ≤ 1 := fun P => by
      unfold probOddMod3
      by_cases h0 : (oddMod3 X m₀ Z₀).card = 0
      · simp [h0]
      · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
        exact_mod_cast Finset.card_filter_le _ _
    have hone_le : (1 : ℝ) ≤ L_thr ^ (A : ℝ) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      have hpow := Real.rpow_le_rpow hlogX_pos.le hlt.le (Nat.cast_nonneg A)
      have hmul := mul_le_mul_of_nonneg_right hpow (show 0 ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)) by positivity)
      rwa [← Real.rpow_add hlogX_pos, add_neg_cancel, Real.rpow_zero] at hmul
    have hK_le := mul_le_mul_of_nonneg_right
      (show L_thr ^ (A : ℝ) ≤ K from le_max_left _ _)
      (show 0 ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)) by positivity)
    linarith only [hp1 (fun N => ∃ j ≤ m, (X : ℝ) ^ (-((1 - c * Real.log (4 / 3 : ℝ)) / 4)) <
      Real.log (syracuseIter j N : ℝ) -
        (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)),
      hone_le, hK_le]

/-- Per-shell Weyl bound on `oddMod3 Y1 m₀ Z₀ \ oddMod3 Y0 m₀ Z₀` (extracted helper to keep
heartbeat usage tiny). -/
private theorem syracuse_oddMod3_shell_bound {b m₀ X m : ℕ} (hb : 2 ≤ b)
    (Z₀ : ZMod (3 ^ m₀)) (h : ℤ) (hh : h ≠ 0)
    {Y0 Y1 : ℕ} (hY02 : 2 ≤ Y0) (hY01 : Y0 ≤ Y1) (hY1X : Y1 ≤ X)
    (hlogX_pos : 0 < Real.log (X : ℝ))
    (hwidth : ((Y1 : ℝ) - (Y0 : ℝ)) / (Y0 : ℝ) ≤ 16 / Real.log (X : ℝ))
    {ε_tv : ℝ} (hε_tv_nn : 0 ≤ ε_tv)
    (htv0 : ∀ E : ℕ → Prop,
      |probOddMod3 Y0 m₀ Z₀ (fun N => E (syracuseVals m N).sum) - syrSumLaw m E| ≤ ε_tv)
    (htv1 : ∀ E : ℕ → Prop,
      |probOddMod3 Y1 m₀ Z₀ (fun N => E (syracuseVals m N).sum) - syrSumLaw m E| ≤ ε_tv) :
    ‖∑ n ∈ oddMod3 Y1 m₀ Z₀ \ oddMod3 Y0 m₀ Z₀,
        eUnit ((h : ℝ) * (logBase b (n : ℝ) + (m : ℝ) * logBase b 3 -
          ((syracuseVals m n).sum : ℝ) * logBase b 2))‖ ≤
      ((oddMod3 Y1 m₀ Z₀ \ oddMod3 Y0 m₀ Z₀).card : ℝ) * (‖geomCharInf b h‖ ^ m +
        (2 * Real.pi / Real.log (b : ℝ)) * 16 * (|h| : ℝ) / Real.log (X : ℝ)) +
      6 * ((oddMod3 X m₀ Z₀).card : ℝ) * ε_tv := by
  have hlogb_pos : 0 < Real.log (b : ℝ) := log_base_pos hb
  set S_all : Finset ℕ := oddMod3 X m₀ Z₀
  set Sh : Finset ℕ := oddMod3 Y1 m₀ Z₀ \ oddMod3 Y0 m₀ Z₀
  let linArg : ℕ → ℝ := fun n =>
    logBase b (n : ℝ) + (m : ℝ) * logBase b 3 - ((syracuseVals m n).sum : ℝ) * logBase b 2
  by_cases hSh0 : Sh.card = 0
  · have hemp : Sh = ∅ := Finset.card_eq_zero.mp hSh0
    rw [hemp, Finset.sum_empty, norm_zero]; positivity
  · have hSh_ne : Sh.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hSh0)
    have hSh_pos : (0 : ℝ) < (Sh.card : ℝ) := Nat.cast_pos.mpr hSh_ne.card_pos
    have hY0_pos : (0 : ℝ) < (Y0 : ℝ) := by exact_mod_cast (show 0 < Y0 by omega)
    have hsub_01 : oddMod3 Y0 m₀ Z₀ ⊆ oddMod3 Y1 m₀ Z₀ := fun N hN => by
      simp only [oddMod3, Finset.mem_filter, Finset.mem_Icc] at hN ⊢
      exact ⟨⟨hN.1.1, le_trans hN.1.2 hY01⟩, hN.2⟩
    have hsub_1X : oddMod3 Y1 m₀ Z₀ ⊆ S_all := fun N hN => by
      simp only [S_all, oddMod3, Finset.mem_filter, Finset.mem_Icc] at hN ⊢
      exact ⟨⟨hN.1.1, le_trans hN.1.2 hY1X⟩, hN.2⟩
    have hsub_0X : oddMod3 Y0 m₀ Z₀ ⊆ S_all := Finset.Subset.trans hsub_01 hsub_1X
    have hfreeze : ‖∑ n ∈ Sh, eUnit ((h : ℝ) * linArg n) -
        eUnit ((h : ℝ) * (logBase b (Y0 : ℝ) + (m : ℝ) * logBase b 3)) *
          ∑ n ∈ Sh, (eUnit (-(h : ℝ) * logBase b 2)) ^ (syracuseVals m n).sum‖ ≤
        (Sh.card : ℝ) * ((2 * Real.pi / Real.log (b : ℝ)) * 16 * (|h| : ℝ) / Real.log (X : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      calc ‖∑ n ∈ Sh, _‖ ≤ ∑ n ∈ Sh, ‖_‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Sh, ((2 * Real.pi / Real.log (b : ℝ)) * 16 * (|h| : ℝ) / Real.log (X : ℝ)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn_mem := Finset.mem_sdiff.mp hn
            have hn_le : n ≤ Y1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn_mem.1).1).2
            have hn_gt : Y0 < n := by
              by_contra hle; push Not at hle
              have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn_mem.1).1).1
              have h2 := (Finset.mem_filter.mp hn_mem.1).2
              exact hn_mem.2 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, hle⟩, h2⟩)
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
            have hlog_diff : |logBase b (n : ℝ) - logBase b (Y0 : ℝ)| ≤
                (16 / Real.log (X : ℝ)) / Real.log (b : ℝ) := by
              unfold logBase
              rw [← sub_div, abs_div, abs_of_pos hlogb_pos,
                  ← Real.log_div hn_pos.ne' hY0_pos.ne']
              have hge1 : 1 ≤ (n : ℝ) / (Y0 : ℝ) := (one_le_div hY0_pos).mpr (by exact_mod_cast le_of_lt hn_gt)
              rw [abs_of_nonneg (Real.log_nonneg hge1)]
              have hle_sub : Real.log ((n : ℝ) / (Y0 : ℝ)) ≤ (n : ℝ) / (Y0 : ℝ) - 1 :=
                Real.log_le_sub_one_of_pos (by positivity)
              have hfrac : (n : ℝ) / (Y0 : ℝ) - 1 ≤ ((Y1 : ℝ) - (Y0 : ℝ)) / (Y0 : ℝ) := by
                rw [sub_div, div_self hY0_pos.ne']
                exact sub_le_sub_right (div_le_div_of_nonneg_right (by exact_mod_cast hn_le) hY0_pos.le) 1
              exact div_le_div_of_nonneg_right (le_trans hle_sub (le_trans hfrac hwidth)) hlogb_pos.le
            have hprod_eq : eUnit ((h : ℝ) * (logBase b (Y0 : ℝ) + (m : ℝ) * logBase b 3)) *
                (eUnit (-(h : ℝ) * logBase b 2)) ^ (syracuseVals m n).sum =
                eUnit ((h : ℝ) * (logBase b (Y0 : ℝ) + (m : ℝ) * logBase b 3 -
                  ((syracuseVals m n).sum : ℝ) * logBase b 2)) := by
              rw [← eUnit_nat_mul, ← eUnit_add]; congr 1; ring
            rw [hprod_eq]
            have hsub_arg : (h : ℝ) * linArg n - (h : ℝ) * (logBase b (Y0 : ℝ) + (m : ℝ) * logBase b 3 -
                ((syracuseVals m n).sum : ℝ) * logBase b 2) =
                (h : ℝ) * (logBase b (n : ℝ) - logBase b (Y0 : ℝ)) := by
              dsimp only [linArg]; ring
            calc ‖eUnit ((h : ℝ) * linArg n) - eUnit _‖
                ≤ 2 * Real.pi * |(h : ℝ) * linArg n - (h : ℝ) * (logBase b (Y0 : ℝ) + (m : ℝ) * logBase b 3 -
                    ((syracuseVals m n).sum : ℝ) * logBase b 2)| := norm_eUnit_sub_eUnit_le _ _
              _ = 2 * Real.pi * |(h : ℝ)| * |logBase b (n : ℝ) - logBase b (Y0 : ℝ)| := by
                  rw [hsub_arg, abs_mul]; ring
              _ ≤ 2 * Real.pi * (|h| : ℝ) * ((16 / Real.log (X : ℝ)) / Real.log (b : ℝ)) :=
                  mul_le_mul_of_nonneg_left hlog_diff (by positivity)
              _ = (2 * Real.pi / Real.log (b : ℝ)) * 16 * (|h| : ℝ) / Real.log (X : ℝ) := by ring
        _ = (Sh.card : ℝ) * ((2 * Real.pi / Real.log (b : ℝ)) * 16 * (|h| : ℝ) / Real.log (X : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have htv_sh : ∀ E : ℕ → Prop,
        |((Sh.filter (fun n => E (syracuseVals m n).sum)).card : ℝ) / (Sh.card : ℝ) -
          syrSumLaw m E| ≤ 2 * (S_all.card : ℝ) * ε_tv / (Sh.card : ℝ) := by
      intro E
      have hcard_sh : (Sh.card : ℝ) = ((oddMod3 Y1 m₀ Z₀).card : ℝ) - ((oddMod3 Y0 m₀ Z₀).card : ℝ) := by
        have hR : (Sh.card : ℝ) + ((oddMod3 Y0 m₀ Z₀).card : ℝ) = ((oddMod3 Y1 m₀ Z₀).card : ℝ) := by
          exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub_01
        linarith only [hR]
      have hcard_shE : ((Sh.filter (fun n => E (syracuseVals m n).sum)).card : ℝ) =
          (((oddMod3 Y1 m₀ Z₀).filter (fun n => E (syracuseVals m n).sum)).card : ℝ) -
          (((oddMod3 Y0 m₀ Z₀).filter (fun n => E (syracuseVals m n).sum)).card : ℝ) := by
        have hfilt : Sh.filter (fun n => E (syracuseVals m n).sum) =
            ((oddMod3 Y1 m₀ Z₀).filter (fun n => E (syracuseVals m n).sum)) \
            ((oddMod3 Y0 m₀ Z₀).filter (fun n => E (syracuseVals m n).sum)) := by
          ext n; simp only [Sh, Finset.mem_filter, Finset.mem_sdiff]; tauto
        have hsubE := Finset.filter_subset_filter (fun n => E (syracuseVals m n).sum) hsub_01
        rw [hfilt]
        have hR : ((((oddMod3 Y1 m₀ Z₀).filter (fun n => E (syracuseVals m n).sum)) \
            ((oddMod3 Y0 m₀ Z₀).filter (fun n => E (syracuseVals m n).sum))).card : ℝ) +
            (((oddMod3 Y0 m₀ Z₀).filter (fun n => E (syracuseVals m n).sum)).card : ℝ) =
            (((oddMod3 Y1 m₀ Z₀).filter (fun n => E (syracuseVals m n).sum)).card : ℝ) := by
          exact_mod_cast Finset.card_sdiff_add_card_eq_card hsubE
        linarith only [hR]
      have hcnt_of : ∀ (Y : ℕ), oddMod3 Y m₀ Z₀ ⊆ S_all →
          |probOddMod3 Y m₀ Z₀ (fun N => E (syracuseVals m N).sum) - syrSumLaw m E| ≤ ε_tv →
          |(((oddMod3 Y m₀ Z₀).filter (fun n => E (syracuseVals m n).sum)).card : ℝ) -
            syrSumLaw m E * ((oddMod3 Y m₀ Z₀).card : ℝ)| ≤ (S_all.card : ℝ) * ε_tv := by
        intro Y hsubY hprob
        by_cases h0 : (oddMod3 Y m₀ Z₀).card = 0
        · have hE0 : ((oddMod3 Y m₀ Z₀).filter (fun n => E (syracuseVals m n).sum)).card = 0 :=
            Nat.eq_zero_of_le_zero (by rw [← h0]; exact Finset.card_filter_le _ _)
          simp [h0, hE0]; positivity
        · have hkp : (0 : ℝ) < ((oddMod3 Y m₀ Z₀).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
          unfold probOddMod3 at hprob
          have hmul := mul_le_mul_of_nonneg_right hprob hkp.le
          have hmul' : |((((oddMod3 Y m₀ Z₀).filter (fun n => E (syracuseVals m n).sum)).card : ℝ) /
              ((oddMod3 Y m₀ Z₀).card : ℝ) - syrSumLaw m E) * ((oddMod3 Y m₀ Z₀).card : ℝ)| ≤
              ε_tv * ((oddMod3 Y m₀ Z₀).card : ℝ) := by
            rw [abs_mul, abs_of_pos hkp]; exact hmul
          rw [sub_mul, div_mul_cancel₀ _ hkp.ne'] at hmul'
          have hleS : ((oddMod3 Y m₀ Z₀).card : ℝ) ≤ (S_all.card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsubY
          have h2 := mul_le_mul_of_nonneg_left hleS hε_tv_nn
          linarith only [hmul', h2]
      have hdiff_cnt : |((Sh.filter (fun n => E (syracuseVals m n).sum)).card : ℝ) -
          syrSumLaw m E * (Sh.card : ℝ)| ≤ 2 * (S_all.card : ℝ) * ε_tv := by
        have hrew : ((Sh.filter (fun n => E (syracuseVals m n).sum)).card : ℝ) -
            syrSumLaw m E * (Sh.card : ℝ) =
            ((((oddMod3 Y1 m₀ Z₀).filter (fun n => E (syracuseVals m n).sum)).card : ℝ) -
              syrSumLaw m E * ((oddMod3 Y1 m₀ Z₀).card : ℝ)) -
            ((((oddMod3 Y0 m₀ Z₀).filter (fun n => E (syracuseVals m n).sum)).card : ℝ) -
              syrSumLaw m E * ((oddMod3 Y0 m₀ Z₀).card : ℝ)) := by
          rw [hcard_sh, hcard_shE]; ring
        rw [hrew]
        calc |(_ - _)| ≤ |_| + |_| := abs_sub _ _
          _ ≤ (S_all.card : ℝ) * ε_tv + (S_all.card : ℝ) * ε_tv :=
              add_le_add (hcnt_of Y1 hsub_1X (htv1 E)) (hcnt_of Y0 hsub_0X (htv0 E))
          _ = 2 * (S_all.card : ℝ) * ε_tv := by ring
      rw [show ((Sh.filter (fun n => E (syracuseVals m n).sum)).card : ℝ) / (Sh.card : ℝ) - syrSumLaw m E =
          (((Sh.filter (fun n => E (syracuseVals m n).sum)).card : ℝ) -
            syrSumLaw m E * (Sh.card : ℝ)) / (Sh.card : ℝ) by field_simp [hSh_pos.ne'],
          abs_div, abs_of_pos hSh_pos]
      exact div_le_div_of_nonneg_right hdiff_cnt hSh_pos.le
    let z : ℂ := eUnit (-(h : ℝ) * logBase b 2)
    have hchar_sh := finset_charfun_sub_pow_le_of_tv hSh_ne (fun n => (syracuseVals m n).sum) m
      (by positivity) htv_sh (z := z) (eUnit_norm _)
    have hnorm_phi : ‖z / (2 - z)‖ = ‖geomCharInf b h‖ := by
      unfold geomCharInf; rw [norm_mul, eUnit_norm, one_mul]
    have hmain_sh : ‖eUnit ((h : ℝ) * (logBase b (Y0 : ℝ) + (m : ℝ) * logBase b 3)) *
        ∑ n ∈ Sh, z ^ (syracuseVals m n).sum‖ ≤
        (Sh.card : ℝ) * ‖geomCharInf b h‖ ^ m + 6 * (S_all.card : ℝ) * ε_tv := by
      rw [norm_mul, eUnit_norm, one_mul]
      have hscale : ‖∑ n ∈ Sh, z ^ (syracuseVals m n).sum‖ =
          (Sh.card : ℝ) * ‖(((1 / (Sh.card : ℝ) : ℝ) : ℂ) * ∑ n ∈ Sh, z ^ (syracuseVals m n).sum)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← mul_assoc,
            mul_one_div_cancel hSh_pos.ne', one_mul]
      rw [hscale]
      have htri : ‖(((1 / (Sh.card : ℝ) : ℝ) : ℂ) * ∑ n ∈ Sh, z ^ (syracuseVals m n).sum)‖ ≤
          ‖(z / (2 - z)) ^ m‖ + 3 * (2 * (S_all.card : ℝ) * ε_tv / (Sh.card : ℝ)) := by
        have h1 := norm_add_le
          ((((1 / (Sh.card : ℝ) : ℝ) : ℂ) * ∑ n ∈ Sh, z ^ (syracuseVals m n).sum) - (z / (2 - z)) ^ m)
          ((z / (2 - z)) ^ m)
        rw [sub_add_cancel] at h1; linarith only [h1, hchar_sh]
      rw [norm_pow, hnorm_phi] at htri
      have hmul := mul_le_mul_of_nonneg_left htri hSh_pos.le
      have hrhs : (Sh.card : ℝ) * (‖geomCharInf b h‖ ^ m +
          3 * (2 * (S_all.card : ℝ) * ε_tv / (Sh.card : ℝ))) =
          (Sh.card : ℝ) * ‖geomCharInf b h‖ ^ m + 6 * (S_all.card : ℝ) * ε_tv := by
        field_simp [hSh_pos.ne']; ring
      linarith only [hmul, hrhs]
    have htri_sh := norm_add_le
      (∑ n ∈ Sh, eUnit ((h : ℝ) * linArg n) -
        eUnit ((h : ℝ) * (logBase b (Y0 : ℝ) + (m : ℝ) * logBase b 3)) *
          ∑ n ∈ Sh, z ^ (syracuseVals m n).sum)
      (eUnit ((h : ℝ) * (logBase b (Y0 : ℝ) + (m : ℝ) * logBase b 3)) *
        ∑ n ∈ Sh, z ^ (syracuseVals m n).sum)
    rw [sub_add_cancel] at htri_sh
    linarith only [htri_sh, hfreeze, hmain_sh,
      show (Sh.card : ℝ) * (‖geomCharInf b h‖ ^ m +
          (2 * Real.pi / Real.log (b : ℝ)) * 16 * (|h| : ℝ) / Real.log (X : ℝ)) =
        (Sh.card : ℝ) * ‖geomCharInf b h‖ ^ m +
        (Sh.card : ℝ) * ((2 * Real.pi / Real.log (b : ℝ)) * 16 * (|h| : ℝ) / Real.log (X : ℝ)) by ring]

/-- Linearization error helper for `syracuse_ensemble_weyl_oddMod3`. -/
private theorem syracuse_oddMod3_lin_err {b m₀ X m : ℕ} (hb : 2 ≤ b)
    (Z₀ : ZMod (3 ^ m₀)) (hX2 : 2 ≤ X) (hL400 : 400 ≤ Real.log (X : ℝ))
    {ε_lin K_lin K_exp : ℝ} (hK_lin_pos : 0 < K_lin) (hK_exp_pos : 0 < K_exp)
    (hS_pos : (0 : ℝ) < ((oddMod3 X m₀ Z₀).card : ℝ))
    (hlin : probOddMod3 X m₀ Z₀ (fun N => ∃ j ≤ m, (X : ℝ) ^ (-ε_lin) <
      Real.log (syracuseIter j N : ℝ) -
        (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) ≤
      K_lin * (Real.log (X : ℝ)) ^ (-((2 : ℕ) : ℝ)))
    (hexp_dec : ∀ x : ℝ, 0 < x → Real.exp (-ε_lin * x) ≤ K_exp * x ^ (-((1 : ℕ) : ℝ)))
    (h : ℤ) :
    ‖syrEnsembleWeyl (oddMod3 X m₀ Z₀) b m h -
      (((1 / ((oddMod3 X m₀ Z₀).card : ℝ) : ℝ) : ℂ) *
        ∑ n ∈ oddMod3 X m₀ Z₀, eUnit ((h : ℝ) * (logBase b (n : ℝ) + (m : ℝ) * logBase b 3 -
          ((syracuseVals m n).sum : ℝ) * logBase b 2)))‖ ≤
      (2 * Real.pi / Real.log (b : ℝ)) * K_exp * (|h| : ℝ) / Real.log (X : ℝ) +
        2 * K_lin / Real.log (X : ℝ) := by
  have hlogb_pos : 0 < Real.log (b : ℝ) := log_base_pos hb
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  set S_all : Finset ℕ := oddMod3 X m₀ Z₀
  let linArg : ℕ → ℝ := fun n =>
    logBase b (n : ℝ) + (m : ℝ) * logBase b 3 - ((syracuseVals m n).sum : ℝ) * logBase b 2
  let Bad : Finset ℕ := S_all.filter (fun N => ∃ j ≤ m,
    (X : ℝ) ^ (-ε_lin) < Real.log (syracuseIter j N : ℝ) -
      (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2))
  unfold syrEnsembleWeyl
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hsum_le : ‖∑ n ∈ S_all, (eUnit ((h : ℝ) * logBase b (syracuseIter m n : ℝ)) -
        eUnit ((h : ℝ) * linArg n))‖ ≤
      (S_all.card : ℝ) * ((2 * Real.pi / Real.log (b : ℝ)) * K_exp * (|h| : ℝ) / Real.log (X : ℝ)) +
      2 * (Bad.card : ℝ) := by
    have hpt : ∀ n ∈ S_all,
        ‖eUnit ((h : ℝ) * logBase b (syracuseIter m n : ℝ)) - eUnit ((h : ℝ) * linArg n)‖ ≤
          (if n ∈ Bad then (2 : ℝ) else
            (2 * Real.pi / Real.log (b : ℝ)) * K_exp * (|h| : ℝ) / Real.log (X : ℝ)) := by
      intro n hn
      by_cases hnb : n ∈ Bad
      · simp only [hnb, ↓reduceIte]
        calc ‖eUnit _ - eUnit _‖ ≤ ‖eUnit _‖ + ‖eUnit _‖ := norm_sub_le _ _
          _ = 2 := by rw [eUnit_norm, eUnit_norm]; norm_num
      · simp only [hnb, ↓reduceIte]
        have hodd : Odd n := (Finset.mem_filter.mp hn).2.1
        have hge := log_syracuseIter_ge_linear (k := m) hodd
        have hnot_bad : Real.log (syracuseIter m n : ℝ) -
            (Real.log (n : ℝ) + (m : ℝ) * Real.log 3 - ((syracuseVals m n).sum : ℝ) * Real.log 2) ≤
            (X : ℝ) ^ (-ε_lin) := by
          by_contra hgt; push Not at hgt
          exact hnb (Finset.mem_filter.mpr ⟨hn, m, le_rfl, hgt⟩)
        have hdiff_log : |logBase b (syracuseIter m n : ℝ) - linArg n| ≤
            (X : ℝ) ^ (-ε_lin) / Real.log (b : ℝ) := by
          unfold linArg logBase
          have hrew : Real.log (syracuseIter m n : ℝ) / Real.log (b : ℝ) -
              (Real.log (n : ℝ) / Real.log (b : ℝ) + (m : ℝ) * (Real.log 3 / Real.log (b : ℝ)) -
                ((syracuseVals m n).sum : ℝ) * (Real.log 2 / Real.log (b : ℝ))) =
              (Real.log (syracuseIter m n : ℝ) -
                (Real.log (n : ℝ) + (m : ℝ) * Real.log 3 - ((syracuseVals m n).sum : ℝ) * Real.log 2)) /
                Real.log (b : ℝ) := by ring
          rw [hrew, abs_div, abs_of_pos hlogb_pos, abs_of_nonneg (by linarith only [hge])]
          exact div_le_div_of_nonneg_right hnot_bad hlogb_pos.le
        have hX_dec : (X : ℝ) ^ (-ε_lin) ≤ K_exp / Real.log (X : ℝ) := by
          rw [Real.rpow_def_of_pos hX_pos, mul_comm (Real.log (X : ℝ))]
          have h1 := hexp_dec (Real.log (X : ℝ)) hlogX_pos
          rw [Nat.cast_one, Real.rpow_neg_one, ← div_eq_mul_inv] at h1
          exact le_trans (le_of_eq (by ring_nf)) h1
        calc ‖eUnit ((h : ℝ) * logBase b (syracuseIter m n : ℝ)) - eUnit ((h : ℝ) * linArg n)‖
            ≤ 2 * Real.pi * |(h : ℝ) * logBase b (syracuseIter m n : ℝ) - (h : ℝ) * linArg n| :=
              norm_eUnit_sub_eUnit_le _ _
          _ = 2 * Real.pi * |(h : ℝ)| * |logBase b (syracuseIter m n : ℝ) - linArg n| := by
              rw [← mul_sub, abs_mul]; ring
          _ ≤ 2 * Real.pi * (|h| : ℝ) * ((X : ℝ) ^ (-ε_lin) / Real.log (b : ℝ)) :=
              mul_le_mul_of_nonneg_left hdiff_log (by positivity)
          _ ≤ 2 * Real.pi * (|h| : ℝ) * ((K_exp / Real.log (X : ℝ)) / Real.log (b : ℝ)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hX_dec hlogb_pos.le) (by positivity)
          _ = (2 * Real.pi / Real.log (b : ℝ)) * K_exp * (|h| : ℝ) / Real.log (X : ℝ) := by ring
    calc ‖∑ n ∈ S_all, _‖ ≤ ∑ n ∈ S_all, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ S_all, (if n ∈ Bad then (2 : ℝ) else
            (2 * Real.pi / Real.log (b : ℝ)) * K_exp * (|h| : ℝ) / Real.log (X : ℝ)) :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ n ∈ S_all, ((2 * Real.pi / Real.log (b : ℝ)) * K_exp * (|h| : ℝ) / Real.log (X : ℝ) +
            if n ∈ Bad then (2 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun n _ => ?_
          have hnn : 0 ≤ (2 * Real.pi / Real.log (b : ℝ)) * K_exp * (|h| : ℝ) / Real.log (X : ℝ) := by positivity
          split_ifs <;> linarith only [hnn]
      _ = (S_all.card : ℝ) * ((2 * Real.pi / Real.log (b : ℝ)) * K_exp * (|h| : ℝ) / Real.log (X : ℝ)) +
            2 * (Bad.card : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
              Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
              Finset.sum_const, nsmul_eq_mul]; ring
  have hbad_prob : (Bad.card : ℝ) / (S_all.card : ℝ) ≤ K_lin / Real.log (X : ℝ) := by
    unfold probOddMod3 at hlin
    have hce : Bad.card =
        (@Finset.filter _ (fun N => ∃ j ≤ m, (X : ℝ) ^ (-ε_lin) <
          Real.log (syracuseIter j N : ℝ) -
            (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2))
          (Classical.decPred _) S_all).card :=
      filter_card_eq_of_iff S_all fun _ _ => Iff.rfl
    have h1 : (Bad.card : ℝ) / (S_all.card : ℝ) ≤ K_lin * (Real.log (X : ℝ)) ^ (-((2 : ℕ) : ℝ)) := by
      rw [hce]; exact hlin
    have hpow_le : (Real.log (X : ℝ)) ^ (-((2 : ℕ) : ℝ)) ≤ (Real.log (X : ℝ))⁻¹ := by
      rw [Real.rpow_neg hlogX_pos.le, Real.rpow_natCast]
      exact inv_anti₀ hlogX_pos (by nlinarith only [hL400] : Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ 2)
    have h2 := mul_le_mul_of_nonneg_left hpow_le hK_lin_pos.le
    rw [← div_eq_mul_inv] at h2
    exact le_trans h1 h2
  calc (1 / (S_all.card : ℝ)) * ‖∑ n ∈ S_all, _‖
      ≤ (1 / (S_all.card : ℝ)) *
          ((S_all.card : ℝ) * ((2 * Real.pi / Real.log (b : ℝ)) * K_exp * (|h| : ℝ) / Real.log (X : ℝ)) +
            2 * (Bad.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (2 * Real.pi / Real.log (b : ℝ)) * K_exp * (|h| : ℝ) / Real.log (X : ℝ) +
          2 * ((Bad.card : ℝ) / (S_all.card : ℝ)) := by field_simp [hS_pos.ne']
    _ ≤ (2 * Real.pi / Real.log (b : ℝ)) * K_exp * (|h| : ℝ) / Real.log (X : ℝ) +
          2 * K_lin / Real.log (X : ℝ) := by
        linarith only [hbad_prob, show 2 * (K_lin / Real.log (X : ℝ)) = 2 * K_lin / Real.log (X : ℝ) by ring]

/-- **Theorem 1.1 (Master Quantitative Shell-Slicing Weyl Bound on `oddMod3 X m₀ Z₀`)**:
For EVERY base `b ≥ 2`, horizon `0 < c < 1 / log(4/3)`, and fixed modulus depth `m₀ : ℕ`, there
exists `C > 0` such that for ALL `X ≥ 2`, `m ≤ ⌊c * log X⌋₊`, `Z₀ : ZMod (3^m₀)`, and `h ≠ 0`:
`‖syrEnsembleWeyl (oddMod3 X m₀ Z₀) b m h‖ ≤ ‖geomCharInf b h‖^m + C * (|h| + 1) / log X`! -/
theorem syracuse_ensemble_weyl_oddMod3 {b : ℕ} (hb : 2 ≤ b) {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) (m₀ : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {X m : ℕ} (Z₀ : ZMod (3 ^ m₀)), 2 ≤ X → m ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        ∀ h : ℤ, h ≠ 0 →
          ‖syrEnsembleWeyl (oddMod3 X m₀ Z₀) b m h‖ ≤
            ‖geomCharInf b h‖ ^ m + C * ((|h| : ℝ) + 1) / Real.log (X : ℝ) := by
  have hlogb_pos : 0 < Real.log (b : ℝ) := log_base_pos hb
  set c' : ℝ := (c + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hc'_gt : c < c' := by dsimp only [c']; linarith only [hclt]
  have hc'_pos : 0 < c' := lt_trans hc0 hc'_gt
  have hc'_lt : c' < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c']; linarith only [hclt]
  set η : ℝ := 1 - c / c'
  have hη_pos : 0 < η := by dsimp only [η]; rw [sub_pos, div_lt_one hc'_pos]; exact hc'_gt
  have hη_lt1 : η < 1 := by dsimp only [η]; have : 0 < c / c' := div_pos hc0 hc'_pos; linarith only [this]
  have h1mη_pos : 0 < 1 - η / 2 := by linarith only [hη_lt1]
  set ε_lin : ℝ := (1 - c * Real.log (4 / 3 : ℝ)) / 4
  have hε_lin_pos : 0 < ε_lin := by
    dsimp only [ε_lin]; have := (lt_div_iff₀ log_four_thirds_pos_ebl).mp hclt; linarith only [this]
  obtain ⟨K_tv, hK_tv_pos, htv⟩ := tv_fixed_horizon_oddMod3 4 m₀ (by omega) hc'_pos hc'_lt
  obtain ⟨K_lin, hK_lin_pos, hlin⟩ := probOddMod3_log_orbit_approx 2 m₀ (by omega) hc0 hclt
  obtain ⟨K_exp, hK_exp_pos, hexp_dec⟩ := exp_neg_mul_le_rpow_neg_ebl 1 hε_lin_pos
  set a3 : ℕ := 2 * 3 ^ m₀
  have ha3_pos : (0 : ℝ) < (a3 : ℝ) := by dsimp only [a3]; positivity
  set L_thr : ℝ := max 400 (max ((16 / η) ^ (2 : ℕ)) (2 * Real.log ((16 * a3 : ℕ) : ℝ) + 16))
  have hL_thr_pos : 0 < L_thr := by have : 400 ≤ L_thr := le_max_left _ _; linarith only [this]
  set C_main : ℝ :=
    2 * Real.pi / Real.log (b : ℝ) * K_exp + 2 * K_lin + 16 +
    2 * Real.pi / Real.log (b : ℝ) * 16 +
    48 * K_tv * (1 - η / 2) ^ (-(4 : ℝ))
  set C : ℝ := max L_thr C_main
  have hC_pos : 0 < C := lt_of_lt_of_le hL_thr_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun {X m} Z₀ hX2 hm h hh => ?_⟩
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have habs_h_ge1 : (1 : ℝ) ≤ (|h| : ℝ) := by exact_mod_cast Int.one_le_abs hh
  by_cases hlarge : L_thr ≤ Real.log (X : ℝ)
  · have hL400 : 400 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlarge
    have hLη : (16 / η) ^ (2 : ℕ) ≤ Real.log (X : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlarge
    have hLa3 : 2 * Real.log ((16 * a3 : ℕ) : ℝ) + 16 ≤ Real.log (X : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlarge
    set S_all : Finset ℕ := oddMod3 X m₀ Z₀
    have hX_ge_16a3 : 16 * a3 ≤ X := by
      have h1 : Real.log ((16 * a3 : ℕ) : ℝ) ≤ Real.log (X : ℝ) := by
        have : 0 ≤ Real.log ((16 * a3 : ℕ) : ℝ) := Real.log_nonneg (by
          have : 1 ≤ 16 * a3 := by dsimp only [a3]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
          exact_mod_cast this)
        linarith only [hLa3, this]
      exact_mod_cast (Real.log_le_log_iff (by positivity) hX_pos).mp h1
    have hS_lo : (X : ℝ) / (2 * (a3 : ℝ)) ≤ (S_all.card : ℝ) := by
      have h1 := (card_oddMod3_bounds X m₀ Z₀).1
      have h2 : (2 : ℝ) ≤ (X : ℝ) / (a3 : ℝ) := by
        rw [le_div_iff₀ ha3_pos]
        have h16 : (16 : ℝ) * (a3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_ge_16a3
        linarith only [h16, ha3_pos]
      have h3 : (X : ℝ) / (2 * (a3 : ℝ)) = ((X : ℝ) / (a3 : ℝ)) / 2 := by ring
      linarith only [h1, h2, h3]
    have hS_pos : (0 : ℝ) < (S_all.card : ℝ) := lt_of_lt_of_le (by positivity) hS_lo
    let linArg : ℕ → ℝ := fun n =>
      logBase b (n : ℝ) + (m : ℝ) * logBase b 3 - ((syracuseVals m n).sum : ℝ) * logBase b 2
    have hlin_err := syracuse_oddMod3_lin_err hb Z₀ hX2 hL400 hK_lin_pos hK_exp_pos hS_pos
      (hlin Z₀ hX2 hm) hexp_dec h
    set M_cut : ℕ := ⌊Real.log (X : ℝ)⌋₊
    have hM_ge400 : 400 ≤ M_cut := Nat.le_floor (by push_cast; linarith only [hL400])
    have hM_le_log : (M_cut : ℝ) ≤ Real.log (X : ℝ) := Nat.floor_le hlogX_pos.le
    have hM_ge_half : Real.log (X : ℝ) / 2 ≤ (M_cut : ℝ) := by
      have := Nat.lt_floor_add_one (Real.log (X : ℝ)); linarith only [this, hL400]
    set X₀ : ℕ := X / M_cut
    set J : ℕ := ⌈(Real.log (X : ℝ)) ^ 2⌉₊
    have hJ_pos : 1 ≤ J := by
      have : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith only [hL400]
      exact_mod_cast le_trans this (Nat.le_ceil _)
    have hJ_le : (J : ℝ) ≤ 2 * (Real.log (X : ℝ)) ^ 2 := by
      have h1 : (J : ℝ) < (Real.log (X : ℝ)) ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
      nlinarith only [h1, hL400]
    let Y : ℕ → ℕ := fun j => X₀ + ((X - X₀) * j) / J
    have hY0 : Y 0 = X₀ := by simp [Y]
    have hYJ : Y J = X := by
      dsimp only [Y]; rw [Nat.mul_div_cancel _ (by omega : 0 < J)]
      have hX₀_le : X₀ ≤ X := Nat.div_le_self X M_cut
      omega
    have hY_mono : ∀ j₁ j₂, j₁ ≤ j₂ → Y j₁ ≤ Y j₂ := fun j₁ j₂ hle => by
      dsimp only [Y]
      exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_left _ hle)) X₀
    have hX_ge_4log : 4 * Real.log (X : ℝ) ≤ (X : ℝ) := by
      have hsq := Real.sum_le_exp_of_nonneg hlogX_pos.le 3
      rw [Real.exp_log hX_pos] at hsq
      simp [Finset.sum_range_succ, Nat.factorial] at hsq
      have hquad : 4 * Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 / 2 := by nlinarith only [hL400]
      linarith only [hsq, hquad, hlogX_pos]
    have hX₀_ge : (X : ℝ) / (2 * Real.log (X : ℝ)) ≤ (X₀ : ℝ) := by
      have h1 : (X : ℝ) / (M_cut : ℝ) - 1 ≤ (X₀ : ℝ) := by
        have hnat : X < M_cut * (X₀ + 1) := by
          dsimp only [X₀]; have := Nat.div_add_mod X M_cut; have := Nat.mod_lt X (by omega : 0 < M_cut); nlinarith
        have hR : (X : ℝ) < (M_cut : ℝ) * ((X₀ : ℝ) + 1) := by exact_mod_cast hnat
        rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith only [hR]
      have h2 : (X : ℝ) / Real.log (X : ℝ) ≤ (X : ℝ) / (M_cut : ℝ) :=
        div_le_div_of_nonneg_left hX_pos.le (by positivity) hM_le_log
      have h3 : (4 : ℝ) ≤ (X : ℝ) / Real.log (X : ℝ) := (le_div_iff₀ hlogX_pos).mpr hX_ge_4log
      have h4 : (X : ℝ) / (2 * Real.log (X : ℝ)) = ((X : ℝ) / Real.log (X : ℝ)) / 2 := by ring
      linarith only [h1, h2, h3, h4]
    have hlogX₀_ge : (1 - η / 2) * Real.log (X : ℝ) ≤ Real.log (X₀ : ℝ) := by
      have hlog := Real.log_le_log (by positivity) hX₀_ge
      rw [Real.log_div hX_pos.ne' (by positivity), Real.log_mul (by norm_num) hlogX_pos.ne'] at hlog
      have hsqrt : Real.log (Real.log (X : ℝ)) ≤ 2 * Real.sqrt (Real.log (X : ℝ)) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hlogX_pos)
        rw [Real.log_sqrt hlogX_pos.le] at h1; linarith only [h1]
      have hηrt : 16 / η ≤ Real.sqrt (Real.log (X : ℝ)) := by
        have h1 := Real.sqrt_le_sqrt hLη
        rwa [Real.sqrt_sq (by positivity)] at h1
      have hηX : 16 * Real.sqrt (Real.log (X : ℝ)) ≤ η * Real.log (X : ℝ) := by
        have h1 : 16 ≤ η * Real.sqrt (Real.log (X : ℝ)) := by
          have := (div_le_iff₀ hη_pos).mp hηrt; linarith only [this]
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (Real.log (X : ℝ)))
        rwa [mul_assoc, Real.mul_self_sqrt hlogX_pos.le] at h2
      have hlog2_lt1 : Real.log 2 < 1 := by
        have h2e : (2 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        have := Real.log_lt_log (by norm_num) h2e; rwa [Real.log_exp] at this
      have hrt_ge20 : 20 ≤ Real.sqrt (Real.log (X : ℝ)) := by
        have := Real.sqrt_le_sqrt hL400
        rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this; exact this
      linarith only [hlog, hsqrt, hηX, hlog2_lt1, hrt_ge20]
    have hX₀_ge2 : 2 ≤ X₀ := by
      have h1 : (2 : ℝ) ≤ (X₀ : ℝ) := by
        have h2 : (4 : ℝ) ≤ (X : ℝ) / Real.log (X : ℝ) := (le_div_iff₀ hlogX_pos).mpr hX_ge_4log
        have h3 : (X : ℝ) / (2 * Real.log (X : ℝ)) = ((X : ℝ) / Real.log (X : ℝ)) / 2 := by ring
        linarith only [h2, h3, hX₀_ge]
      exact_mod_cast h1
    set ε_tv : ℝ := K_tv * (1 - η / 2) ^ (-(4 : ℝ)) * (Real.log (X : ℝ)) ^ (-(4 : ℝ))
    have hε_tv_nn : 0 ≤ ε_tv := by dsimp only [ε_tv]; positivity
    have htv_Y : ∀ j ≤ J, ∀ E : ℕ → Prop,
        |probOddMod3 (Y j) m₀ Z₀ (fun N => E (syracuseVals m N).sum) - syrSumLaw m E| ≤ ε_tv := by
      intro j _ E
      have hYj_ge : X₀ ≤ Y j := by rw [← hY0]; exact hY_mono 0 j (Nat.zero_le j)
      have hYj2 : 2 ≤ Y j := le_trans hX₀_ge2 hYj_ge
      have hlogYj : (1 - η / 2) * Real.log (X : ℝ) ≤ Real.log (Y j : ℝ) :=
        le_trans hlogX₀_ge (Real.log_le_log (by exact_mod_cast (show 0 < X₀ by omega)) (by exact_mod_cast hYj_ge))
      have hm_fl : m ≤ ⌊c' * Real.log (Y j : ℝ)⌋₊ := by
        apply Nat.le_floor
        have hmR : (m : ℝ) ≤ c * Real.log (X : ℝ) :=
          le_trans (Nat.cast_le.mpr hm) (Nat.floor_le (by positivity))
        have h1 : c ≤ c' * (1 - η / 2) := by
          dsimp only [η]; have hrew : c' * (1 - (1 - c / c') / 2) = (c' + c) / 2 := by field_simp [hc'_pos.ne']; ring
          linarith only [hrew, hc'_gt]
        calc (m : ℝ) ≤ c * Real.log (X : ℝ) := hmR
          _ ≤ (c' * (1 - η / 2)) * Real.log (X : ℝ) := mul_le_mul_of_nonneg_right h1 hlogX_pos.le
          _ = c' * ((1 - η / 2) * Real.log (X : ℝ)) := by ring
          _ ≤ c' * Real.log (Y j : ℝ) := mul_le_mul_of_nonneg_left hlogYj hc'_pos.le
      have hres := htv Z₀ hYj2 hm_fl E
      have hrpow : (Real.log (Y j : ℝ)) ^ (-((4 : ℕ) : ℝ)) ≤
          (1 - η / 2) ^ (-(4 : ℝ)) * (Real.log (X : ℝ)) ^ (-(4 : ℝ)) := by
        have h := Real.rpow_le_rpow_of_nonpos (z := -(4 : ℝ)) (mul_pos h1mη_pos hlogX_pos) hlogYj (by norm_num)
        rw [Real.mul_rpow h1mη_pos.le hlogX_pos.le] at h
        simpa using h
      calc |probOddMod3 (Y j) m₀ Z₀ (fun N => E (syracuseVals m N).sum) - syrSumLaw m E|
          ≤ K_tv * (Real.log (Y j : ℝ)) ^ (-((4 : ℕ) : ℝ)) := hres
        _ ≤ K_tv * ((1 - η / 2) ^ (-(4 : ℝ)) * (Real.log (X : ℝ)) ^ (-(4 : ℝ))) :=
            mul_le_mul_of_nonneg_left hrpow hK_tv_pos.le
        _ = ε_tv := by dsimp only [ε_tv]; ring
    let Sh : ℕ → Finset ℕ := fun j => oddMod3 (Y (j + 1)) m₀ Z₀ \ oddMod3 (Y j) m₀ Z₀
    have hsub_mono : ∀ j₁ j₂, j₁ ≤ j₂ → oddMod3 (Y j₁) m₀ Z₀ ⊆ oddMod3 (Y j₂) m₀ Z₀ := by
      intro j₁ j₂ hle N hN
      simp only [oddMod3, Finset.mem_filter, Finset.mem_Icc] at hN ⊢
      exact ⟨⟨hN.1.1, le_trans hN.1.2 (hY_mono j₁ j₂ hle)⟩, hN.2⟩
    have hsum_shells : ∀ (g : ℕ → ℂ),
        ∑ n ∈ S_all, g n = (∑ n ∈ oddMod3 X₀ m₀ Z₀, g n) +
          ∑ j ∈ Finset.range J, ∑ n ∈ Sh j, g n := by
      intro g
      have hind : ∀ k : ℕ, ∑ n ∈ oddMod3 (Y k) m₀ Z₀, g n =
          (∑ n ∈ oddMod3 (Y 0) m₀ Z₀, g n) + ∑ j ∈ Finset.range k, ∑ n ∈ Sh j, g n := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ← add_assoc, ← ih]
          have hsd := Finset.sum_sdiff (hsub_mono k (k + 1) (Nat.le_succ k)) (f := g)
          dsimp only [Sh]; linear_combination -hsd
      have hJ := hind J; rw [hYJ, hY0] at hJ; exact hJ
    have hshell_bound : ∀ j < J,
        ‖∑ n ∈ Sh j, eUnit ((h : ℝ) * linArg n)‖ ≤
          ((Sh j).card : ℝ) * (‖geomCharInf b h‖ ^ m +
            (2 * Real.pi / Real.log (b : ℝ)) * 16 * (|h| : ℝ) / Real.log (X : ℝ)) +
          6 * (S_all.card : ℝ) * ε_tv := by
      intro j hj
      have hYj_geX0 : X₀ ≤ Y j := by rw [← hY0]; exact hY_mono 0 j (Nat.zero_le j)
      have hY1_leX : Y (j + 1) ≤ X := by rw [← hYJ]; exact hY_mono (j + 1) J (by omega)
      have hwidth : ((Y (j + 1) : ℝ) - (Y j : ℝ)) / (Y j : ℝ) ≤ 16 / Real.log (X : ℝ) := by
        have hYj_ge : (X : ℝ) / (2 * Real.log (X : ℝ)) ≤ (Y j : ℝ) :=
          le_trans hX₀_ge (by exact_mod_cast hYj_geX0)
        have hdiff_nat : Y (j + 1) - Y j ≤ (X - X₀) / J + 1 := by
          dsimp only [Y]
          have hJpos : 0 < J := by omega
          have h1 : (X - X₀) * (j + 1) = (X - X₀) * j + (X - X₀) := by ring
          have h2 : ((X - X₀) * j + (X - X₀)) / J ≤ ((X - X₀) * j) / J + (X - X₀) / J + 1 := by
            have hq1 := Nat.div_add_mod ((X - X₀) * j) J
            have hq2 := Nat.div_add_mod (X - X₀) J
            have hr1 := Nat.mod_lt ((X - X₀) * j) hJpos
            have hr2 := Nat.mod_lt (X - X₀) hJpos
            have hlt : (X - X₀) * j + (X - X₀) < (((X - X₀) * j) / J + (X - X₀) / J + 2) * J := by
              nlinarith only [hq1, hq2, hr1, hr2]
            have hdiv_lt := (Nat.div_lt_iff_lt_mul hJpos).mpr hlt
            omega
          rw [h1, Nat.add_sub_add_left]
          exact Nat.sub_le_iff_le_add.mpr (by omega)
        have hdiff_R : (Y (j + 1) : ℝ) - (Y j : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 + 1 := by
          have hsub : ((Y (j + 1) - Y j : ℕ) : ℝ) = (Y (j + 1) : ℝ) - (Y j : ℝ) :=
            Nat.cast_sub (hY_mono j (j + 1) (Nat.le_succ j))
          have h1 : (Y (j + 1) : ℝ) - (Y j : ℝ) ≤ (((X - X₀) / J : ℕ) : ℝ) + 1 := by
            rw [← hsub]; exact_mod_cast hdiff_nat
          have h2 : (((X - X₀) / J : ℕ) : ℝ) ≤ (X : ℝ) / (J : ℝ) := by
            rw [le_div_iff₀ (by positivity)]
            exact_mod_cast le_trans (Nat.div_mul_le_self (X - X₀) J) (Nat.sub_le X X₀)
          have h3 : (X : ℝ) / (J : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
            div_le_div_of_nonneg_left hX_pos.le (by positivity) (Nat.le_ceil _)
          linarith only [h1, h2, h3]
        have h1_le : (1 : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          have hcu := Real.sum_le_exp_of_nonneg hlogX_pos.le 4
          rw [Real.exp_log hX_pos] at hcu
          simp [Finset.sum_range_succ, Nat.factorial] at hcu
          have hcub : (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (X : ℝ)) ^ 3 / 6 := by nlinarith only [hL400]
          have hnn1 : 0 ≤ (Real.log (X : ℝ)) ^ 2 / 2 := by positivity
          linarith only [hcu, hcub, hlogX_pos, hnn1]
        rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hYj_ge)]
        have hnum : (Y (j + 1) : ℝ) - (Y j : ℝ) ≤ 2 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
          linarith only [hdiff_R, h1_le]
        have hrhs : (16 / Real.log (X : ℝ)) * ((X : ℝ) / (2 * Real.log (X : ℝ))) =
            8 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by ring
        have hmul := mul_le_mul_of_nonneg_left hYj_ge (show 0 ≤ 16 / Real.log (X : ℝ) by positivity)
        have hnn : 0 ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by positivity
        linarith only [hnum, hrhs, hmul, hnn]
      exact syracuse_oddMod3_shell_bound hb Z₀ h hh (le_trans hX₀_ge2 hYj_geX0)
        (hY_mono j (j + 1) (Nat.le_succ j)) hY1_leX hlogX_pos hwidth hε_tv_nn
        (htv_Y j (le_of_lt hj)) (htv_Y (j + 1) (by omega))
    have hcore_card : ((oddMod3 X₀ m₀ Z₀).card : ℝ) / (S_all.card : ℝ) ≤ 16 / Real.log (X : ℝ) := by
      have hnum : ((oddMod3 X₀ m₀ Z₀).card : ℝ) ≤ (X : ℝ) / ((M_cut : ℝ) * (a3 : ℝ)) + 1 := by
        have h1 := oddMod3_card_le_add_one X₀ m₀ Z₀
        have hX₀_le : (X₀ : ℝ) ≤ (X : ℝ) / (M_cut : ℝ) := by
          rw [le_div_iff₀ (by positivity)]
          exact_mod_cast Nat.div_mul_le_self X M_cut
        have h2 := div_le_div_of_nonneg_right hX₀_le ha3_pos.le
        rw [div_div] at h2; linarith only [h1, h2]
      have h1_le : (1 : ℝ) ≤ (X : ℝ) / ((M_cut : ℝ) * (a3 : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have hlog_le : Real.log ((16 * a3 : ℕ) : ℝ) + Real.log (Real.log (X : ℝ)) ≤ Real.log (X : ℝ) := by
          have hll : Real.log (Real.log (X : ℝ)) ≤ Real.log (X : ℝ) / 2 := by
            have := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.log (X : ℝ) / 2)
            rw [Real.log_div hlogX_pos.ne' (by norm_num)] at this
            have hlog2_lt1 : Real.log 2 < 1 := by
              have h2e : (2 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
              have := Real.log_lt_log (by norm_num) h2e; rwa [Real.log_exp] at this
            linarith only [this, hlog2_lt1]
          have ha3_nn : 0 ≤ Real.log ((16 * a3 : ℕ) : ℝ) := Real.log_nonneg (by
            have : 1 ≤ 16 * a3 := by dsimp only [a3]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
            exact_mod_cast this)
          linarith only [hLa3, hll, ha3_nn]
        have hprod_le : ((16 * a3 : ℕ) : ℝ) * Real.log (X : ℝ) ≤ (X : ℝ) :=
          (Real.log_le_log_iff (by positivity) hX_pos).mp
            (by rwa [← Real.log_mul (by positivity) hlogX_pos.ne'] at hlog_le)
        rw [Nat.cast_mul, Nat.cast_ofNat] at hprod_le
        have hM_le : (M_cut : ℝ) * (a3 : ℝ) ≤ Real.log (X : ℝ) * (a3 : ℝ) :=
          mul_le_mul_of_nonneg_right hM_le_log ha3_pos.le
        have hnn : 0 ≤ Real.log (X : ℝ) * (a3 : ℝ) := by positivity
        linarith only [hprod_le, hM_le, hnn]
      rw [div_le_iff₀ hS_pos]
      have hnum2 : ((oddMod3 X₀ m₀ Z₀).card : ℝ) ≤ 4 * ((X : ℝ) / (Real.log (X : ℝ) * (a3 : ℝ))) := by
        have h1 : (X : ℝ) / ((M_cut : ℝ) * (a3 : ℝ)) ≤ 2 * ((X : ℝ) / (Real.log (X : ℝ) * (a3 : ℝ))) := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          have h2M : Real.log (X : ℝ) ≤ 2 * (M_cut : ℝ) := by linarith only [hM_ge_half]
          have hmul := mul_le_mul_of_nonneg_left h2M (by positivity : 0 ≤ (X : ℝ) * (a3 : ℝ))
          linarith only [hmul,
            show (X : ℝ) * (Real.log (X : ℝ) * (a3 : ℝ)) = (X : ℝ) * (a3 : ℝ) * Real.log (X : ℝ) by ring,
            show 2 * (X : ℝ) * ((M_cut : ℝ) * (a3 : ℝ)) = (X : ℝ) * (a3 : ℝ) * (2 * (M_cut : ℝ)) by ring]
        linarith only [hnum, h1_le, h1]
      have hrhs : (16 / Real.log (X : ℝ)) * ((X : ℝ) / (2 * (a3 : ℝ))) =
          8 * ((X : ℝ) / (Real.log (X : ℝ) * (a3 : ℝ))) := by ring
      have hmul := mul_le_mul_of_nonneg_left hS_lo (show 0 ≤ 16 / Real.log (X : ℝ) by positivity)
      have hnn : 0 ≤ (X : ℝ) / (Real.log (X : ℝ) * (a3 : ℝ)) := by positivity
      linarith only [hnum2, hrhs, hmul, hnn]
    have hcard_shells_le : ∑ j ∈ Finset.range J, ((Sh j).card : ℝ) ≤ (S_all.card : ℝ) := by
      have h1 := hsum_shells (fun _ => (1 : ℂ))
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
      have hre := congrArg Complex.re h1
      simp only [Complex.add_re, Complex.re_sum, Complex.natCast_re] at hre
      have hnn : (0 : ℝ) ≤ ((oddMod3 X₀ m₀ Z₀).card : ℝ) := Nat.cast_nonneg _
      linarith only [hre, hnn]
    have hlin_avg_le : ‖(((1 / (S_all.card : ℝ) : ℝ) : ℂ) * ∑ n ∈ S_all, eUnit ((h : ℝ) * linArg n))‖ ≤
        ‖geomCharInf b h‖ ^ m +
          16 / Real.log (X : ℝ) +
          (2 * Real.pi / Real.log (b : ℝ)) * 16 * (|h| : ℝ) / Real.log (X : ℝ) +
          12 * K_tv * (1 - η / 2) ^ (-(4 : ℝ)) / Real.log (X : ℝ) := by
      rw [hsum_shells, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hcore_norm : ‖∑ n ∈ oddMod3 X₀ m₀ Z₀, eUnit ((h : ℝ) * linArg n)‖ ≤ ((oddMod3 X₀ m₀ Z₀).card : ℝ) := by
        calc _ ≤ ∑ n ∈ oddMod3 X₀ m₀ Z₀, ‖eUnit ((h : ℝ) * linArg n)‖ := norm_sum_le _ _
          _ = ((oddMod3 X₀ m₀ Z₀).card : ℝ) := by simp [eUnit_norm]
      have hsh_sum : ‖∑ j ∈ Finset.range J, ∑ n ∈ Sh j, eUnit ((h : ℝ) * linArg n)‖ ≤
          (S_all.card : ℝ) * (‖geomCharInf b h‖ ^ m +
            (2 * Real.pi / Real.log (b : ℝ)) * 16 * (|h| : ℝ) / Real.log (X : ℝ)) +
          (J : ℝ) * (6 * (S_all.card : ℝ) * ε_tv) := by
        calc _ ≤ ∑ j ∈ Finset.range J, ‖∑ n ∈ Sh j, eUnit ((h : ℝ) * linArg n)‖ := norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.range J, (((Sh j).card : ℝ) * (‖geomCharInf b h‖ ^ m +
                (2 * Real.pi / Real.log (b : ℝ)) * 16 * (|h| : ℝ) / Real.log (X : ℝ)) +
                6 * (S_all.card : ℝ) * ε_tv) :=
              Finset.sum_le_sum fun j hj => hshell_bound j (Finset.mem_range.mp hj)
          _ = (∑ j ∈ Finset.range J, ((Sh j).card : ℝ)) * (‖geomCharInf b h‖ ^ m +
                (2 * Real.pi / Real.log (b : ℝ)) * 16 * (|h| : ℝ) / Real.log (X : ℝ)) +
                (J : ℝ) * (6 * (S_all.card : ℝ) * ε_tv) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hcard_shells_le (by positivity)) le_rfl
      have hJε_le : (J : ℝ) * (6 * ε_tv) ≤ 12 * K_tv * (1 - η / 2) ^ (-(4 : ℝ)) / Real.log (X : ℝ) := by
        dsimp only [ε_tv]
        have hpow_simp : (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ (-(4 : ℝ)) ≤ (Real.log (X : ℝ))⁻¹ := by
          rw [← Real.rpow_natCast (Real.log (X : ℝ)) 2, ← Real.rpow_add hlogX_pos,
              show ((2 : ℕ) : ℝ) + -(4 : ℝ) = -2 by norm_num,
              Real.rpow_neg hlogX_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact inv_anti₀ hlogX_pos (by nlinarith only [hL400])
        calc (J : ℝ) * (6 * (K_tv * (1 - η / 2) ^ (-(4 : ℝ)) * (Real.log (X : ℝ)) ^ (-(4 : ℝ))))
            ≤ (2 * (Real.log (X : ℝ)) ^ 2) * (6 * (K_tv * (1 - η / 2) ^ (-(4 : ℝ)) * (Real.log (X : ℝ)) ^ (-(4 : ℝ)))) :=
              mul_le_mul_of_nonneg_right hJ_le (by positivity)
          _ = 12 * K_tv * (1 - η / 2) ^ (-(4 : ℝ)) * ((Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ (-(4 : ℝ))) := by ring
          _ ≤ 12 * K_tv * (1 - η / 2) ^ (-(4 : ℝ)) * (Real.log (X : ℝ))⁻¹ :=
              mul_le_mul_of_nonneg_left hpow_simp (by positivity)
          _ = 12 * K_tv * (1 - η / 2) ^ (-(4 : ℝ)) / Real.log (X : ℝ) := by rw [← div_eq_mul_inv]
      have htot := le_trans (norm_add_le _ _) (add_le_add hcore_norm hsh_sum)
      have hmul := mul_le_mul_of_nonneg_left htot (show 0 ≤ 1 / (S_all.card : ℝ) by positivity)
      have hsimp : (1 / (S_all.card : ℝ)) * (((oddMod3 X₀ m₀ Z₀).card : ℝ) +
          ((S_all.card : ℝ) * (‖geomCharInf b h‖ ^ m +
            (2 * Real.pi / Real.log (b : ℝ)) * 16 * (|h| : ℝ) / Real.log (X : ℝ)) +
            (J : ℝ) * (6 * (S_all.card : ℝ) * ε_tv))) =
          ((oddMod3 X₀ m₀ Z₀).card : ℝ) / (S_all.card : ℝ) +
          ‖geomCharInf b h‖ ^ m +
          (2 * Real.pi / Real.log (b : ℝ)) * 16 * (|h| : ℝ) / Real.log (X : ℝ) +
          (J : ℝ) * (6 * ε_tv) := by field_simp [hS_pos.ne']; ring
      linarith only [hmul, hsimp, hcore_card, hJε_le]
    have htri := norm_add_le
      (syrEnsembleWeyl S_all b m h - (((1 / (S_all.card : ℝ) : ℝ) : ℂ) * ∑ n ∈ S_all, eUnit ((h : ℝ) * linArg n)))
      ((((1 / (S_all.card : ℝ) : ℝ) : ℂ) * ∑ n ∈ S_all, eUnit ((h : ℝ) * linArg n)))
    rw [sub_add_cancel] at htri
    have hC_ge : C_main ≤ C := le_max_right _ _
    have hcomb : (2 * Real.pi / Real.log (b : ℝ)) * K_exp * (|h| : ℝ) / Real.log (X : ℝ) +
        2 * K_lin / Real.log (X : ℝ) + 16 / Real.log (X : ℝ) +
        (2 * Real.pi / Real.log (b : ℝ)) * 16 * (|h| : ℝ) / Real.log (X : ℝ) +
        12 * K_tv * (1 - η / 2) ^ (-(4 : ℝ)) / Real.log (X : ℝ) ≤
        C * ((|h| : ℝ) + 1) / Real.log (X : ℝ) := by
      have h1 : (2 * Real.pi / Real.log (b : ℝ)) * K_exp * (|h| : ℝ) +
          2 * K_lin + 16 + (2 * Real.pi / Real.log (b : ℝ)) * 16 * (|h| : ℝ) +
          12 * K_tv * (1 - η / 2) ^ (-(4 : ℝ)) ≤ C_main * ((|h| : ℝ) + 1) := by
        dsimp only [C_main]
        have hpos1 : 0 ≤ 2 * Real.pi / Real.log (b : ℝ) * K_exp := by positivity
        have hpos2 : 0 ≤ 2 * Real.pi / Real.log (b : ℝ) * 16 := by positivity
        have hpos3 : 0 ≤ 2 * K_lin + 16 + 12 * K_tv * (1 - η / 2) ^ (-(4 : ℝ)) := by positivity
        have hpos4 : 0 ≤ 36 * K_tv * (1 - η / 2) ^ (-(4 : ℝ)) := by positivity
        nlinarith only [habs_h_ge1, hpos1, hpos2, hpos3, hpos4]
      have h2 : C_main * ((|h| : ℝ) + 1) ≤ C * ((|h| : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hC_ge (by positivity)
      have hdiv := div_le_div_of_nonneg_right (le_trans h1 h2) hlogX_pos.le
      have hrew : ((2 * Real.pi / Real.log (b : ℝ)) * K_exp * (|h| : ℝ) +
          2 * K_lin + 16 + (2 * Real.pi / Real.log (b : ℝ)) * 16 * (|h| : ℝ) +
          12 * K_tv * (1 - η / 2) ^ (-(4 : ℝ))) / Real.log (X : ℝ) =
          (2 * Real.pi / Real.log (b : ℝ)) * K_exp * (|h| : ℝ) / Real.log (X : ℝ) +
          2 * K_lin / Real.log (X : ℝ) + 16 / Real.log (X : ℝ) +
          (2 * Real.pi / Real.log (b : ℝ)) * 16 * (|h| : ℝ) / Real.log (X : ℝ) +
          12 * K_tv * (1 - η / 2) ^ (-(4 : ℝ)) / Real.log (X : ℝ) := by ring
      linarith only [hdiv, hrew]
    linarith only [htri, hlin_err, hlin_avg_le, hcomb]
  · have hlt : Real.log (X : ℝ) < L_thr := not_le.mp hlarge
    have hW_le1 : ‖syrEnsembleWeyl (oddMod3 X m₀ Z₀) b m h‖ ≤ 1 := by
      unfold syrEnsembleWeyl
      by_cases h0 : (oddMod3 X m₀ Z₀).card = 0
      · simp [h0]
      · have hp : (0 : ℝ) < ((oddMod3 X m₀ Z₀).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        calc (1 / ((oddMod3 X m₀ Z₀).card : ℝ)) * ‖∑ n ∈ oddMod3 X m₀ Z₀, _‖
            ≤ (1 / ((oddMod3 X m₀ Z₀).card : ℝ)) * ((oddMod3 X m₀ Z₀).card : ℝ) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              calc _ ≤ ∑ n ∈ oddMod3 X m₀ Z₀, ‖eUnit _‖ := norm_sum_le _ _
                _ = ((oddMod3 X m₀ Z₀).card : ℝ) := by simp [eUnit_norm]
          _ = 1 := one_div_mul_cancel hp.ne'
    have h1_le : (1 : ℝ) ≤ C * ((|h| : ℝ) + 1) / Real.log (X : ℝ) := by
      rw [le_div_iff₀ hlogX_pos, one_mul]
      have hC_ge : L_thr ≤ C := le_max_left _ _
      nlinarith only [hlt, hC_ge, habs_h_ge1, hL_thr_pos]
    have hnn : 0 ≤ ‖geomCharInf b h‖ ^ m := by positivity
    linarith only [hW_le1, h1_le, hnn]

/-- **Corollary 1.2 (Quantitative & Asymptotic Fixed-Time Ensemble Weyl on `oddIcc X`)**:
direct `m₀ = 0, Z₀ = 0` specialization of Theorem 1.1! -/
theorem syracuse_ensemble_weyl_odd_Icc_quant {b : ℕ} (hb : 2 ≤ b) {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {X m : ℕ}, 2 ≤ X → m ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        ∀ h : ℤ, h ≠ 0 →
          ‖syrEnsembleWeyl (oddIcc X) b m h‖ ≤
            ‖geomCharInf b h‖ ^ m + C * ((|h| : ℝ) + 1) / Real.log (X : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := syracuse_ensemble_weyl_oddMod3 hb hc0 hclt 0
  refine ⟨C, hC, fun {X m} hX2 hm h hh => ?_⟩
  have heq : oddMod3 X 0 (0 : ZMod (3 ^ 0)) = oddIcc X := by
    ext N; simp only [oddMod3, oddIcc, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, by change (N : ZMod 1) = (0 : ZMod 1); exact Subsingleton.elim _ _⟩⟩
  rw [← heq]
  exact hbound 0 hX2 hm h hh

theorem syracuse_ensemble_weyl_odd_Icc {b : ℕ} (hb : 2 ≤ b)
    (hnot : ¬ ∃ r : ℕ, b = 2 ^ r) {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ))
    {h : ℤ} (hh : h ≠ 0) {m : ℕ → ℕ}
    (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hm_le : ∀ᶠ X : ℕ in Filter.atTop, m X ≤ ⌊c * Real.log (X : ℝ)⌋₊) :
    Filter.Tendsto (fun X => syrEnsembleWeyl (oddIcc X) b (m X) h) Filter.atTop (nhds 0) := by
  obtain ⟨C, hC, hq⟩ := syracuse_ensemble_weyl_odd_Icc_quant hb hc0 hclt
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hρ_lt1 : ‖geomCharInf b h‖ < 1 := norm_geomCharInf_lt_one_of_not_pow_two hb hnot hh
  obtain ⟨M₀, hM₀⟩ := exists_pow_lt_of_lt_one (half_pos hε) hρ_lt1
  have hm_ev := (Filter.tendsto_atTop.mp hm_top) M₀
  rcases Filter.eventually_atTop.mp (hm_ev.and hm_le) with ⟨X₁, hX₁⟩
  set X₂ : ℕ := max (max X₁ 2) (⌈Real.exp (2 * C * ((|h| : ℝ) + 1) / ε)⌉₊ + 1)
  refine ⟨X₂, fun X hX => ?_⟩
  have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX2 : 2 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXexp : Real.exp (2 * C * ((|h| : ℝ) + 1) / ε) < (X : ℝ) := by
    have h1 : ⌈Real.exp (2 * C * ((|h| : ℝ) + 1) / ε)⌉₊ + 1 ≤ X := le_trans (le_max_right _ _) hX
    have h2 : Real.exp (2 * C * ((|h| : ℝ) + 1) / ε) ≤ (⌈Real.exp (2 * C * ((|h| : ℝ) + 1) / ε)⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h3 : (⌈Real.exp (2 * C * ((|h| : ℝ) + 1) / ε)⌉₊ : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast h1
    linarith
  have hlogX_gt : 2 * C * ((|h| : ℝ) + 1) / ε < Real.log (X : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos _) hXexp; rwa [Real.log_exp] at this
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hterm1 : ‖geomCharInf b h‖ ^ m X < ε / 2 :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (norm_nonneg _) hρ_lt1.le (hX₁ X hX1).1) hM₀
  have hterm2 : C * ((|h| : ℝ) + 1) / Real.log (X : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hlogX_pos]
    have h1 := (div_lt_iff₀ hε).mp hlogX_gt
    linarith
  rw [dist_zero_right]
  exact lt_of_le_of_lt (hq hX2 (hX₁ X hX1).2 h hh) (by linarith)

/-- **Theorem 1.3 (`2^v`-Shell Lift to ALL `Finset.Icc 1 X` for `syracuseIter m (stripTwos n)`)**:
preserves the EXACT same quantitative rate `‖geomCharInf b h‖^m + C * (|h| + 1) / log X`! -/
theorem syracuse_ensemble_weyl_Icc_quant {b : ℕ} (hb : 2 ≤ b) {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {X m : ℕ}, 2 ≤ X → m ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        ∀ h : ℤ, h ≠ 0 →
          ‖syrStripEnsembleWeyl (Finset.Icc 1 X) b m h‖ ≤
            ‖geomCharInf b h‖ ^ m + C * ((|h| : ℝ) + 1) / Real.log (X : ℝ) := by
  set c' : ℝ := (c + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hc'_gt : c < c' := by dsimp only [c']; linarith
  have hc'_pos : 0 < c' := lt_trans hc0 hc'_gt
  have hc'_lt : c' < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c']; linarith
  set η : ℝ := 1 - c / c'
  have hη_pos : 0 < η := by dsimp only [η]; rw [sub_pos, div_lt_one hc'_pos]; exact hc'_gt
  have hη_lt1 : η < 1 := by dsimp only [η]; have : 0 < c / c' := div_pos hc0 hc'_pos; linarith
  obtain ⟨C_odd, hC_odd_pos, hodd⟩ := syracuse_ensemble_weyl_odd_Icc_quant hb hc'_pos hc'_lt
  set L_thr : ℝ := max 400 ((16 / η) ^ (2 : ℕ))
  have hL_pos : 0 < L_thr := by have : 400 ≤ L_thr := le_max_left _ _; linarith
  set C : ℝ := max L_thr (C_odd / (1 - η / 2) + 2)
  refine ⟨C, lt_of_lt_of_le hL_pos (le_max_left _ _), fun {X m} hX2 hm h hh => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have habs_h_ge1 : (1 : ℝ) ≤ (|h| : ℝ) := by exact_mod_cast Int.one_le_abs hh
  by_cases hlarge : L_thr ≤ Real.log (X : ℝ)
  · have hL400 : 400 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlarge
    have hLη : (16 / η) ^ (2 : ℕ) ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) hlarge
    set V : ℕ := ⌊Real.log (Real.log (X : ℝ)) / Real.log 2⌋₊ + 1
    have h2V_ge : Real.log (X : ℝ) ≤ ((2 ^ V : ℕ) : ℝ) := by
      have hfl := Nat.lt_floor_add_one (Real.log (Real.log (X : ℝ)) / Real.log 2)
      have h1 : Real.log (Real.log (X : ℝ)) ≤ (V : ℝ) * Real.log 2 := by
        have hV : Real.log (Real.log (X : ℝ)) / Real.log 2 ≤ (V : ℝ) := by dsimp only [V]; push_cast; linarith
        exact (div_le_iff₀ log_two_pos_ebl).mp hV
      rw [← Real.log_pow] at h1
      have := (Real.log_le_log_iff hlogX_pos (by positivity)).mp h1
      simpa using this
    have h2V_le : ((2 ^ V : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      have hfl : (⌊Real.log (Real.log (X : ℝ)) / Real.log 2⌋₊ : ℝ) ≤
          Real.log (Real.log (X : ℝ)) / Real.log 2 :=
        Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) log_two_pos_ebl.le)
      have h1 : (V : ℝ) * Real.log 2 ≤ Real.log (Real.log (X : ℝ)) + Real.log 2 := by
        have hV : (V : ℝ) ≤ Real.log (Real.log (X : ℝ)) / Real.log 2 + 1 := by dsimp only [V]; push_cast; linarith
        have := mul_le_mul_of_nonneg_right hV log_two_pos_ebl.le
        rwa [add_mul, div_mul_cancel₀ _ log_two_pos_ebl.ne', one_mul] at this
      rw [← Real.log_pow, ← Real.log_mul hlogX_pos.ne' (by norm_num)] at h1
      have := (Real.log_le_log_iff (by positivity) (by positivity)).mp h1
      push_cast; linarith
    -- Partition `Icc 1 X` by `twoVal n < V` (`n = 2^v * q`, `q ∈ oddIcc (X / 2^v)`) vs `V ≤ twoVal n`.
    let S_lo : Finset ℕ := (Finset.Icc 1 X).filter (fun n => twoVal n < V)
    let S_hi : Finset ℕ := (Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V)
    have hcard_hi : (S_hi.card : ℝ) ≤ (X : ℝ) / Real.log (X : ℝ) := by
      have hsub : S_hi ⊆ (Finset.Icc 1 (X / 2 ^ V)).image (fun t => 2 ^ V * t) := by
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnIcc, hVle⟩
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnIcc).1
        have hnX : n ≤ X := (Finset.mem_Icc.mp hnIcc).2
        have hgeV : V ≤ twoVal n := by omega
        have hdvd : 2 ^ V ∣ n := by
          have h1 := twoVal_mul_stripTwos n
          refine ⟨2 ^ (twoVal n - V) * stripTwos n, ?_⟩
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hgeV, h1]
        rcases hdvd with ⟨t, rfl⟩
        refine Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
        · by_contra ht0
          have ht : t = 0 := by omega
          subst ht; simp at hn1
        · exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos V)).mpr (by rw [mul_comm]; exact hnX)
      have hcardN : S_hi.card ≤ X / 2 ^ V := by
        calc S_hi.card ≤ ((Finset.Icc 1 (X / 2 ^ V)).image _).card := Finset.card_le_card hsub
          _ ≤ (Finset.Icc 1 (X / 2 ^ V)).card := Finset.card_image_le
          _ = X / 2 ^ V := by simp
      have h1 : (S_hi.card : ℝ) ≤ (X : ℝ) / ((2 ^ V : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast le_trans (Nat.mul_le_mul_right _ hcardN) (Nat.div_mul_le_self X (2 ^ V))
      exact le_trans h1 (div_le_div_of_nonneg_left hX_pos.le hlogX_pos h2V_ge)
    -- Fiberwise identity on `S_lo`: `∑_{n ∈ S_lo} f(stripTwos n) = ∑_{v < V} ∑_{q ∈ oddIcc (X / 2^v)} f q`!
    have hSlo_sum : ∀ (g : ℕ → ℂ),
        ∑ n ∈ S_lo, g (stripTwos n) = ∑ v ∈ Finset.range V, ∑ q ∈ oddIcc (X / 2 ^ v), g q := by
      intro g
      have hfib := Finset.sum_fiberwise_of_maps_to (s := S_lo) (t := Finset.range V) (g := twoVal)
        (fun n hn => Finset.mem_range.mpr (Finset.mem_filter.mp hn).2) (fun n => g (stripTwos n))
      rw [← hfib]
      refine Finset.sum_congr rfl fun v hv => ?_
      refine Finset.sum_nbij stripTwos ?_ ?_ ?_ (fun _ _ => rfl)
      · intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnlo, hv_eq⟩
        have hnIcc := (Finset.mem_filter.mp hnlo).1
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnIcc).1
        have hnX : n ≤ X := (Finset.mem_Icc.mp hnIcc).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨stripTwos_pos (by omega), ?_⟩,
          Nat.odd_iff.mpr (stripTwos_mod_two (by omega))⟩
        have hmul := twoVal_mul_stripTwos n; rw [hv_eq] at hmul
        exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos v)).mpr (by rw [mul_comm, hmul]; exact hnX)
      · intro n₁ hn₁ n₂ hn₂ heq
        have hv₁ := (Finset.mem_filter.mp hn₁).2
        have hv₂ := (Finset.mem_filter.mp hn₂).2
        calc n₁ = 2 ^ twoVal n₁ * stripTwos n₁ := (twoVal_mul_stripTwos n₁).symm
          _ = 2 ^ v * stripTwos n₂ := by rw [hv₁, heq]
          _ = 2 ^ twoVal n₂ * stripTwos n₂ := by rw [hv₂]
          _ = n₂ := twoVal_mul_stripTwos n₂
      · intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hqIcc, hqodd⟩
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqIcc).1
        have hqdiv : q ≤ X / 2 ^ v := (Finset.mem_Icc.mp hqIcc).2
        have hqmod : q % 2 = 1 := Nat.odd_iff.mp hqodd
        have hmul_le : 2 ^ v * q ≤ X := by
          have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos v)).mp hqdiv; linarith
        have h2v_val : twoVal (2 ^ v * q) = v := by
          have hfact := twoVal_eq_factorization (2 ^ v * q)
          rw [hfact, Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
              Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
              Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ q), add_zero]
        have hstrip : stripTwos (2 ^ v * q) = q := by
          have h1 := twoVal_mul_stripTwos (2 ^ v * q); rw [h2v_val] at h1
          exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos v) h1
        refine ⟨2 ^ v * q, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, hmul_le⟩,
          by rw [h2v_val]; exact Finset.mem_range.mp hv⟩, h2v_val⟩, hstrip⟩
        exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    -- Apply `hodd` to each `oddIcc (X / 2^v)` (`v < V`)!
    have hv_bound : ∀ v < V,
        ‖∑ q ∈ oddIcc (X / 2 ^ v), eUnit ((h : ℝ) * logBase b (syracuseIter m q : ℝ))‖ ≤
          ((oddIcc (X / 2 ^ v)).card : ℝ) *
            (‖geomCharInf b h‖ ^ m + (C_odd / (1 - η / 2)) * ((|h| : ℝ) + 1) / Real.log (X : ℝ)) := by
      intro v hv
      set Y : ℕ := X / 2 ^ v
      have hY_lo : (X : ℝ) / (4 * Real.log (X : ℝ)) ≤ (Y : ℝ) := by
        have h2v_le : ((2 ^ v : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) :=
          le_trans (by exact_mod_cast Nat.pow_le_pow_right (by decide) (le_of_lt hv)) h2V_le
        have h1 : (X : ℝ) / (2 * Real.log (X : ℝ)) ≤ (X : ℝ) / ((2 ^ v : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left hX_pos.le (by positivity) h2v_le
        have h2 : (X : ℝ) / ((2 ^ v : ℕ) : ℝ) - 1 ≤ (Y : ℝ) := by
          have hnat : X < 2 ^ v * (Y + 1) := by
            dsimp only [Y]; have := Nat.div_add_mod X (2 ^ v); have := Nat.mod_lt X (Nat.two_pow_pos v); nlinarith
          have hR : (X : ℝ) < ((2 ^ v : ℕ) : ℝ) * ((Y : ℝ) + 1) := by exact_mod_cast hnat
          rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith
        have h3 : (4 : ℝ) ≤ (X : ℝ) / (2 * Real.log (X : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          have hsq := Real.sum_le_exp_of_nonneg hlogX_pos.le 3
          rw [Real.exp_log hX_pos] at hsq
          simp [Finset.sum_range_succ, Nat.factorial] at hsq; nlinarith
        have h4 : (X : ℝ) / (4 * Real.log (X : ℝ)) = ((X : ℝ) / (2 * Real.log (X : ℝ))) / 2 := by ring
        linarith
      have hY2 : 2 ≤ Y := by
        have h3 : (2 : ℝ) ≤ (X : ℝ) / (4 * Real.log (X : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          have hsq := Real.sum_le_exp_of_nonneg hlogX_pos.le 3
          rw [Real.exp_log hX_pos] at hsq
          simp [Finset.sum_range_succ, Nat.factorial] at hsq; nlinarith
        exact_mod_cast le_trans h3 hY_lo
      have hlogY_ge : (1 - η / 2) * Real.log (X : ℝ) ≤ Real.log (Y : ℝ) := by
        have hlog := Real.log_le_log (by positivity) hY_lo
        rw [Real.log_div hX_pos.ne' (by positivity), Real.log_mul (by norm_num) hlogX_pos.ne'] at hlog
        have hsqrt : Real.log (Real.log (X : ℝ)) ≤ 2 * Real.sqrt (Real.log (X : ℝ)) := by
          have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hlogX_pos)
          rw [Real.log_sqrt hlogX_pos.le] at h1; linarith
        have hηrt : 16 / η ≤ Real.sqrt (Real.log (X : ℝ)) := by
          have h1 := Real.sqrt_le_sqrt hLη
          rwa [Real.sqrt_sq (by positivity)] at h1
        have hηX : 16 * Real.sqrt (Real.log (X : ℝ)) ≤ η * Real.log (X : ℝ) := by
          have h1 : 16 ≤ η * Real.sqrt (Real.log (X : ℝ)) := by
            have := (div_le_iff₀ hη_pos).mp hηrt; linarith only [this]
          have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (Real.log (X : ℝ)))
          rwa [mul_assoc, Real.mul_self_sqrt hlogX_pos.le] at h2
        have hlog4 : Real.log 4 < 2 := by
          have h4e : (4 : ℝ) < Real.exp 2 := by
            have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
            simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
          have := Real.log_lt_log (by norm_num) h4e; rwa [Real.log_exp] at this
        have hrt20 : 20 ≤ Real.sqrt (Real.log (X : ℝ)) := by
          have := Real.sqrt_le_sqrt hL400
          rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this; exact this
        linarith only [hlog, hsqrt, hηX, hlog4, hrt20]
      have hm_fl : m ≤ ⌊c' * Real.log (Y : ℝ)⌋₊ := by
        apply Nat.le_floor
        have hmR : (m : ℝ) ≤ c * Real.log (X : ℝ) :=
          le_trans (Nat.cast_le.mpr hm) (Nat.floor_le (by positivity))
        have h1 : c ≤ c' * (1 - η / 2) := by
          dsimp only [η]; have hrew : c' * (1 - (1 - c / c') / 2) = (c' + c) / 2 := by field_simp [hc'_pos.ne']; ring
          linarith only [hrew, hc'_gt]
        calc (m : ℝ) ≤ c * Real.log (X : ℝ) := hmR
          _ ≤ (c' * (1 - η / 2)) * Real.log (X : ℝ) := mul_le_mul_of_nonneg_right h1 hlogX_pos.le
          _ = c' * ((1 - η / 2) * Real.log (X : ℝ)) := by ring
          _ ≤ c' * Real.log (Y : ℝ) := mul_le_mul_of_nonneg_left hlogY_ge hc'_pos.le
      have hw := hodd hY2 hm_fl h hh
      unfold syrEnsembleWeyl at hw
      have hcard_pos : (0 : ℝ) < ((oddIcc Y).card : ℝ) := by
        rw [oddIcc_card_eq]; exact Nat.cast_pos.mpr (by omega)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hw
      have hmul := mul_le_mul_of_nonneg_left hw hcard_pos.le
      rw [← mul_assoc, mul_one_div_cancel hcard_pos.ne', one_mul] at hmul
      have h1mη_pos : 0 < 1 - η / 2 := by linarith only [hη_lt1]
      have hinv : C_odd * ((|h| : ℝ) + 1) / Real.log (Y : ℝ) ≤
          (C_odd / (1 - η / 2)) * ((|h| : ℝ) + 1) / Real.log (X : ℝ) := by
        have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ C_odd * ((|h| : ℝ) + 1))
          (mul_pos h1mη_pos hlogX_pos) hlogY_ge
        have hrew : C_odd * ((|h| : ℝ) + 1) / ((1 - η / 2) * Real.log (X : ℝ)) =
            (C_odd / (1 - η / 2)) * ((|h| : ℝ) + 1) / Real.log (X : ℝ) := by
          field_simp [h1mη_pos.ne', hlogX_pos.ne']
        linarith only [h1, hrew]
      exact le_trans hmul (mul_le_mul_of_nonneg_left (add_le_add le_rfl hinv) hcard_pos.le)
    -- Combine `S_lo` + `S_hi`!
    have h1mη_pos : 0 < 1 - η / 2 := by linarith only [hη_lt1]
    have hcard_lo_sum : ∑ v ∈ Finset.range V, ((oddIcc (X / 2 ^ v)).card : ℝ) = (S_lo.card : ℝ) := by
      have h1 := hSlo_sum (fun _ => (1 : ℂ))
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
      have hre := congrArg Complex.re h1
      simp only [Complex.re_sum, Complex.natCast_re] at hre
      exact hre.symm
    have hSlo_leX : (S_lo.card : ℝ) ≤ (X : ℝ) := by
      have : S_lo.card ≤ (Finset.Icc 1 X).card := Finset.card_filter_le _ _
      simp only [Nat.card_Icc, Nat.add_sub_cancel] at this; exact_mod_cast this
    unfold syrStripEnsembleWeyl
    have hcardIcc : ((Finset.Icc 1 X).card : ℝ) = (X : ℝ) := by simp
    rw [hcardIcc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hsplit_sum : ∑ n ∈ Finset.Icc 1 X, eUnit ((h : ℝ) * logBase b (syracuseIter m (stripTwos n) : ℝ)) =
        (∑ n ∈ S_lo, eUnit ((h : ℝ) * logBase b (syracuseIter m (stripTwos n) : ℝ))) +
        (∑ n ∈ S_hi, eUnit ((h : ℝ) * logBase b (syracuseIter m (stripTwos n) : ℝ))) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit_sum]
    have hnorm_lo : ‖∑ n ∈ S_lo, eUnit ((h : ℝ) * logBase b (syracuseIter m (stripTwos n) : ℝ))‖ ≤
        (X : ℝ) * (‖geomCharInf b h‖ ^ m + (C_odd / (1 - η / 2)) * ((|h| : ℝ) + 1) / Real.log (X : ℝ)) := by
      rw [hSlo_sum (fun q => eUnit ((h : ℝ) * logBase b (syracuseIter m q : ℝ)))]
      calc _ ≤ ∑ v ∈ Finset.range V, ‖∑ q ∈ oddIcc (X / 2 ^ v), _‖ := norm_sum_le _ _
        _ ≤ ∑ v ∈ Finset.range V, ((oddIcc (X / 2 ^ v)).card : ℝ) *
              (‖geomCharInf b h‖ ^ m + (C_odd / (1 - η / 2)) * ((|h| : ℝ) + 1) / Real.log (X : ℝ)) :=
            Finset.sum_le_sum fun v hv => hv_bound v (Finset.mem_range.mp hv)
        _ = (S_lo.card : ℝ) * (‖geomCharInf b h‖ ^ m + (C_odd / (1 - η / 2)) * ((|h| : ℝ) + 1) / Real.log (X : ℝ)) := by
            rw [← Finset.sum_mul, hcard_lo_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_right hSlo_leX (by positivity)
    have hnorm_hi : ‖∑ n ∈ S_hi, eUnit ((h : ℝ) * logBase b (syracuseIter m (stripTwos n) : ℝ))‖ ≤
        (X : ℝ) / Real.log (X : ℝ) := by
      calc _ ≤ ∑ n ∈ S_hi, ‖eUnit _‖ := norm_sum_le _ _
        _ = (S_hi.card : ℝ) := by simp [eUnit_norm]
        _ ≤ (X : ℝ) / Real.log (X : ℝ) := hcard_hi
    have htot := le_trans (norm_add_le _ _) (add_le_add hnorm_lo hnorm_hi)
    have hmul := mul_le_mul_of_nonneg_left htot (show 0 ≤ 1 / (X : ℝ) by positivity)
    have hsimp : (1 / (X : ℝ)) * ((X : ℝ) * (‖geomCharInf b h‖ ^ m +
        (C_odd / (1 - η / 2)) * ((|h| : ℝ) + 1) / Real.log (X : ℝ)) + (X : ℝ) / Real.log (X : ℝ)) =
        ‖geomCharInf b h‖ ^ m + (C_odd / (1 - η / 2)) * ((|h| : ℝ) + 1) / Real.log (X : ℝ) +
        1 / Real.log (X : ℝ) := by
      field_simp [hX_pos.ne']
    have hC_ge : C_odd / (1 - η / 2) + 2 ≤ C := le_max_right _ _
    have hfin : (C_odd / (1 - η / 2)) * ((|h| : ℝ) + 1) / Real.log (X : ℝ) + 1 / Real.log (X : ℝ) ≤
        C * ((|h| : ℝ) + 1) / Real.log (X : ℝ) := by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ hlogX_pos.le
      nlinarith
    linarith
  · have hlt : Real.log (X : ℝ) < L_thr := not_le.mp hlarge
    have hW_le1 : ‖syrStripEnsembleWeyl (Finset.Icc 1 X) b m h‖ ≤ 1 := by
      unfold syrStripEnsembleWeyl
      have hcard : ((Finset.Icc 1 X).card : ℝ) = (X : ℝ) := by simp
      rw [hcard, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc (1 / (X : ℝ)) * ‖∑ n ∈ Finset.Icc 1 X, _‖
          ≤ (1 / (X : ℝ)) * (X : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc _ ≤ ∑ n ∈ Finset.Icc 1 X, ‖eUnit _‖ := norm_sum_le _ _
              _ = (X : ℝ) := by simp [eUnit_norm]
        _ = 1 := one_div_mul_cancel hX_pos.ne'
    have h1_le : (1 : ℝ) ≤ C * ((|h| : ℝ) + 1) / Real.log (X : ℝ) := by
      rw [le_div_iff₀ hlogX_pos, one_mul]
      have hC_ge : L_thr ≤ C := le_max_left _ _
      nlinarith
    linarith [show 0 ≤ ‖geomCharInf b h‖ ^ m by positivity]

theorem syracuse_ensemble_weyl_Icc {b : ℕ} (hb : 2 ≤ b)
    (hnot : ¬ ∃ r : ℕ, b = 2 ^ r) {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ))
    {h : ℤ} (hh : h ≠ 0) {m : ℕ → ℕ}
    (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hm_le : ∀ᶠ X : ℕ in Filter.atTop, m X ≤ ⌊c * Real.log (X : ℝ)⌋₊) :
    Filter.Tendsto (fun X => syrStripEnsembleWeyl (Finset.Icc 1 X) b (m X) h) Filter.atTop (nhds 0) := by
  obtain ⟨C, hC, hq⟩ := syracuse_ensemble_weyl_Icc_quant hb hc0 hclt
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hρ_lt1 : ‖geomCharInf b h‖ < 1 := norm_geomCharInf_lt_one_of_not_pow_two hb hnot hh
  obtain ⟨M₀, hM₀⟩ := exists_pow_lt_of_lt_one (half_pos hε) hρ_lt1
  have hm_ev := (Filter.tendsto_atTop.mp hm_top) M₀
  rcases Filter.eventually_atTop.mp (hm_ev.and hm_le) with ⟨X₁, hX₁⟩
  set X₂ : ℕ := max (max X₁ 2) (⌈Real.exp (2 * C * ((|h| : ℝ) + 1) / ε)⌉₊ + 1)
  refine ⟨X₂, fun X hX => ?_⟩
  have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX2 : 2 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXexp : Real.exp (2 * C * ((|h| : ℝ) + 1) / ε) < (X : ℝ) := by
    have h1 : ⌈Real.exp (2 * C * ((|h| : ℝ) + 1) / ε)⌉₊ + 1 ≤ X := le_trans (le_max_right _ _) hX
    have h2 : Real.exp (2 * C * ((|h| : ℝ) + 1) / ε) ≤ (⌈Real.exp (2 * C * ((|h| : ℝ) + 1) / ε)⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h3 : (⌈Real.exp (2 * C * ((|h| : ℝ) + 1) / ε)⌉₊ : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast h1
    linarith
  have hlogX_gt : 2 * C * ((|h| : ℝ) + 1) / ε < Real.log (X : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos _) hXexp; rwa [Real.log_exp] at this
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hterm1 : ‖geomCharInf b h‖ ^ m X < ε / 2 :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (norm_nonneg _) hρ_lt1.le (hX₁ X hX1).1) hM₀
  have hterm2 : C * ((|h| : ℝ) + 1) / Real.log (X : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hlogX_pos]
    have h1 := (div_lt_iff₀ hε).mp hlogX_gt
    linarith
  rw [dist_zero_right]
  exact lt_of_le_of_lt (hq hX2 (hX₁ X hX1).2 h hh) (by linarith)

/-- Finite set of positive length-`u` valuation tuples with sum `≤ S_cap`. -/
private def valTuplesLeEbl (u S_cap : ℕ) : Finset (List ℕ) :=
  ((Finset.univ : Finset (Fin u → Fin (S_cap + 1))).image
    (fun t => List.ofFn (fun i : Fin u => (t i).val + 1))).filter (fun as => as.sum ≤ S_cap)

private theorem card_valTuplesLeEbl (u S_cap : ℕ) : (valTuplesLeEbl u S_cap).card ≤ (S_cap + 1) ^ u := by
  calc (valTuplesLeEbl u S_cap).card
      ≤ ((Finset.univ : Finset (Fin u → Fin (S_cap + 1))).image _).card := Finset.card_filter_le _ _
    _ ≤ (Finset.univ : Finset (Fin u → Fin (S_cap + 1))).card := Finset.card_image_le
    _ = (S_cap + 1) ^ u := by simp

/-- Exact bijection of a nonempty `u`-step valuation fiber in `apIcc X (2^u * 3^v) b₀`
onto `oddMod3 M_X (u + v) Z_as \ oddMod3 M_0 (u + v) Z_as` under `N ↦ syracuseIter u N`! -/
private theorem ap_fiber_sum_eq_oddMod3_diff {X u v b₀ : ℕ} (hu : 1 ≤ u) (hb₀ : Odd b₀)
    {as : List ℕ} (hlen : as.length = u) (hpos : ∀ a ∈ as, 1 ≤ a)
    (hne : ((apIcc X (2 ^ u * 3 ^ v) b₀).filter (fun N => syracuseVals u N = as)).Nonempty)
    (g : ℕ → ℂ) :
    let S₀ := as.sum
    let C := syrAffineConst as
    let M₀ := (3 ^ u + C - 1) / 2 ^ S₀
    let MX := (3 ^ u * X + C) / 2 ^ S₀
    let Z' : ZMod (3 ^ (u + v)) :=
      ((2 : ZMod (3 ^ (u + v))) ^ S₀)⁻¹ *
        (((3 ^ u * (b₀ % 3 ^ v) : ℕ) : ZMod (3 ^ (u + v))) + (C : ZMod (3 ^ (u + v))))
    M₀ ≤ 2 * 3 ^ u ∧ M₀ ≤ MX ∧
      ∑ N ∈ (apIcc X (2 ^ u * 3 ^ v) b₀).filter (fun N => syracuseVals u N = as), g (syracuseIter u N) =
        ∑ M ∈ oddMod3 MX (u + v) Z' \ oddMod3 M₀ (u + v) Z', g M := by
  intro S₀ C M₀ MX Z'
  rcases hne with ⟨N₀, hN₀⟩
  have hN₀_ap := (Finset.mem_filter.mp hN₀).1
  have hN₀_vals : syracuseVals u N₀ = as := (Finset.mem_filter.mp hN₀).2
  have hN₀_Icc := (Finset.mem_filter.mp hN₀_ap).1
  have hN₀_mod := (Finset.mem_filter.mp hN₀_ap).2
  have hX1 : 1 ≤ X := le_trans (Finset.mem_Icc.mp hN₀_Icc).1 (Finset.mem_Icc.mp hN₀_Icc).2
  have hS₀_ge_u : u ≤ S₀ := by
    have h1 : as.length ≤ as.sum := by
      clear hlen hN₀ hN₀_ap hN₀_vals hN₀_Icc hN₀_mod hX1
      induction as with
      | nil => simp
      | cons a tl ih =>
        have ha : 1 ≤ a := hpos a List.mem_cons_self
        have htl := ih (fun x hx => hpos x (List.mem_cons_of_mem a hx))
        simp only [List.length_cons, List.sum_cons]; omega
    omega
  have hC_lt : C < 3 ^ u * 2 ^ S₀ := by
    have h := syrAffineConst_lt as; rwa [hlen] at h
  have hC_odd : C % 2 = 1 := syrAffineConst_odd (by intro h; rw [h] at hlen; simp at hlen; omega) hpos
  have hM₀_le : M₀ ≤ 2 * 3 ^ u := by
    dsimp only [M₀]
    have hlt : 3 ^ u + C - 1 < (2 * 3 ^ u) * 2 ^ S₀ := by
      have h2pos : 1 ≤ 2 ^ S₀ := Nat.one_le_pow _ _ (by decide)
      have h3le : 3 ^ u ≤ 3 ^ u * 2 ^ S₀ := Nat.le_mul_of_pos_right _ h2pos
      have h2mul : (2 * 3 ^ u) * 2 ^ S₀ = 3 ^ u * 2 ^ S₀ + 3 ^ u * 2 ^ S₀ := by ring
      omega
    have := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S₀)).mpr hlt
    omega
  have hM₀_le_MX : M₀ ≤ MX := Nat.div_le_div_right (by
    have h3pos : 1 ≤ 3 ^ u := Nat.one_le_pow _ _ (by decide)
    have : 3 ^ u ≤ 3 ^ u * X := Nat.le_mul_of_pos_right _ (by omega)
    omega)
  refine ⟨hM₀_le, hM₀_le_MX, ?_⟩
  have h2_unit : IsUnit ((2 : ZMod (3 ^ (u + v))) ^ S₀) :=
    IsUnit.pow S₀ ((ZMod.isUnit_iff_coprime 2 (3 ^ (u + v))).mpr (Nat.Coprime.pow_right _ (by decide)))
  have h2cancel : (2 : ZMod (3 ^ (u + v))) ^ S₀ * ((2 : ZMod (3 ^ (u + v))) ^ S₀)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ h2_unit
  have hap_odd : ∀ N ∈ apIcc X (2 ^ u * 3 ^ v) b₀, Odd N := by
    intro N hN
    have hm := (Finset.mem_filter.mp hN).2
    have h2 : 2 ∣ 2 ^ u * 3 ^ v := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
    rcases h2 with ⟨k, hk⟩
    have hN2 : N % 2 = b₀ % 2 := by
      rw [hk] at hm
      calc N % 2 = (N % (2 * k)) % 2 := (Nat.mod_mul_right_mod N 2 k).symm
        _ = (b₀ % (2 * k)) % 2 := by rw [hm]
        _ = b₀ % 2 := Nat.mod_mul_right_mod b₀ 2 k
    exact Nat.odd_iff.mpr (by rw [hN2]; exact Nat.odd_iff.mp hb₀)
  have hN₀_odd : Odd N₀ := hap_odd N₀ hN₀_ap
  have hN₀_aff : 2 ^ S₀ * syracuseIter u N₀ = 3 ^ u * N₀ + C := by
    have h := (syracuseVals_eq_iff_affine hN₀_odd (syracuseIter_odd hN₀_odd u) as hpos).mp
      ⟨by rwa [hlen], by rw [hlen]⟩
    simpa [S₀, C, hlen] using h
  refine Finset.sum_nbij (syracuseIter u) ?_ ?_ ?_ (fun _ _ => rfl)
  · -- Maps into `oddMod3 MX (u + v) Z' \ oddMod3 M₀ (u + v) Z'`.
    intro N hN
    have hNap := (Finset.mem_filter.mp hN).1
    have hNvals : syracuseVals u N = as := (Finset.mem_filter.mp hN).2
    have hNodd : Odd N := hap_odd N hNap
    have hN1 : 1 ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hNap).1).1
    have hNX : N ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hNap).1).2
    have hNmod := (Finset.mem_filter.mp hNap).2
    have hModd : Odd (syracuseIter u N) := syracuseIter_odd hNodd u
    have haff : 2 ^ S₀ * syracuseIter u N = 3 ^ u * N + C := by
      have h := (syracuseVals_eq_iff_affine hNodd hModd as hpos).mp ⟨by rwa [hlen], by rw [hlen]⟩
      simpa [S₀, C, hlen] using h
    have hM_le : syracuseIter u N ≤ MX := by
      dsimp only [MX]
      refine (Nat.le_div_iff_mul_le (Nat.two_pow_pos S₀)).mpr ?_
      rw [mul_comm, haff]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hNX) C
    have hM_gt : M₀ < syracuseIter u N := by
      dsimp only [M₀]
      have h31 : 3 ^ u + C ≤ 2 ^ S₀ * syracuseIter u N := by
        rw [haff]; exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by omega)) C
      have h3pos : 1 ≤ 3 ^ u := Nat.one_le_pow _ _ (by decide)
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S₀)).mpr (by rw [mul_comm]; omega)
    have hM_mod3 : (syracuseIter u N : ZMod (3 ^ (u + v))) = Z' := by
      have hNmod3 : N % 3 ^ v = b₀ % 3 ^ v := by
        calc N % 3 ^ v = (N % (2 ^ u * 3 ^ v)) % 3 ^ v := (Nat.mod_mul_left_mod N (2 ^ u) (3 ^ v)).symm
          _ = (b₀ % (2 ^ u * 3 ^ v)) % 3 ^ v := by rw [hNmod]
          _ = b₀ % 3 ^ v := Nat.mod_mul_left_mod b₀ (2 ^ u) (3 ^ v)
      have h3uN : ((3 ^ u * N : ℕ) : ZMod (3 ^ (u + v))) = ((3 ^ u * (b₀ % 3 ^ v) : ℕ) : ZMod (3 ^ (u + v))) := by
        rw [ZMod.natCast_eq_natCast_iff']
        have hdiv := Nat.div_add_mod N (3 ^ v)
        have h1 : 3 ^ u * N = 3 ^ (u + v) * (N / 3 ^ v) + 3 ^ u * (N % 3 ^ v) := by
          rw [pow_add]
          calc 3 ^ u * N = 3 ^ u * (3 ^ v * (N / 3 ^ v) + N % 3 ^ v) := by rw [hdiv]
            _ = 3 ^ u * 3 ^ v * (N / 3 ^ v) + 3 ^ u * (N % 3 ^ v) := by ring
        rw [h1, Nat.mul_add_mod, hNmod3]
      have hcast : ((2 ^ S₀ * syracuseIter u N : ℕ) : ZMod (3 ^ (u + v))) =
          ((3 ^ u * N + C : ℕ) : ZMod (3 ^ (u + v))) := by rw [haff]
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, h3uN] at hcast
      have hmul := congrArg (((2 : ZMod (3 ^ (u + v))) ^ S₀)⁻¹ * ·) hcast
      rw [← mul_assoc, mul_comm (((2 : ZMod (3 ^ (u + v))) ^ S₀)⁻¹), h2cancel, one_mul] at hmul
      exact hmul
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨syracuseIter_pos_of_odd hNodd, hM_le⟩, hModd, hM_mod3⟩, ?_⟩
    intro hmem0
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem0).1).2
    omega
  · -- Injectivity of `syracuseIter u` on the fiber.
    intro N₁ hN₁ N₂ hN₂ heq
    have haff₁ : 2 ^ S₀ * syracuseIter u N₁ = 3 ^ u * N₁ + C := by
      have hodd₁ := hap_odd N₁ (Finset.mem_filter.mp hN₁).1
      have h := (syracuseVals_eq_iff_affine hodd₁ (syracuseIter_odd hodd₁ u) as hpos).mp
        ⟨by rw [hlen]; exact (Finset.mem_filter.mp hN₁).2, by rw [hlen]⟩
      simpa [S₀, C, hlen] using h
    have haff₂ : 2 ^ S₀ * syracuseIter u N₂ = 3 ^ u * N₂ + C := by
      have hodd₂ := hap_odd N₂ (Finset.mem_filter.mp hN₂).1
      have h := (syracuseVals_eq_iff_affine hodd₂ (syracuseIter_odd hodd₂ u) as hpos).mp
        ⟨by rw [hlen]; exact (Finset.mem_filter.mp hN₂).2, by rw [hlen]⟩
      simpa [S₀, C, hlen] using h
    rw [heq] at haff₁
    have h3 : 3 ^ u * N₁ = 3 ^ u * N₂ := by omega
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) h3
  · -- Surjectivity onto `oddMod3 MX (u + v) Z' \ oddMod3 M₀ (u + v) Z'`.
    intro M hM
    rcases Finset.mem_sdiff.mp hM with ⟨hMin, hMout⟩
    rcases Finset.mem_filter.mp hMin with ⟨hMIcc, hModd, hMmod3⟩
    have hM1 : 1 ≤ M := (Finset.mem_Icc.mp hMIcc).1
    have hMMX : M ≤ MX := (Finset.mem_Icc.mp hMIcc).2
    have hMM₀ : M₀ < M := by
      by_contra hle; push Not at hle
      exact hMout (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hM1, hle⟩, hModd, hMmod3⟩)
    have hmul_lo : 3 ^ u + C ≤ 2 ^ S₀ * M := by
      have h1 : M₀ + 1 ≤ M := hMM₀
      have h2 := Nat.mul_le_mul_left (2 ^ S₀) h1
      have h3 : 3 ^ u + C - 1 < 2 ^ S₀ * (M₀ + 1) := by
        dsimp only [M₀]; have := Nat.div_add_mod (3 ^ u + C - 1) (2 ^ S₀)
        have := Nat.mod_lt (3 ^ u + C - 1) (Nat.two_pow_pos S₀); nlinarith
      omega
    have hmul_hi : 2 ^ S₀ * M ≤ 3 ^ u * X + C := by
      have h1 := Nat.mul_le_mul_left (2 ^ S₀) hMMX
      have h2 : 2 ^ S₀ * MX ≤ 3 ^ u * X + C := Nat.mul_div_le _ _
      exact le_trans h1 h2
    set D := 2 ^ S₀ * M - C
    have hD_add : D + C = 2 ^ S₀ * M := Nat.sub_add_cancel (le_trans (Nat.le_add_left C (3 ^ u)) hmul_lo)
    have hD_mod : (D : ZMod (3 ^ (u + v))) = ((3 ^ u * (b₀ % 3 ^ v) : ℕ) : ZMod (3 ^ (u + v))) := by
      have h2M : (2 : ZMod (3 ^ (u + v))) ^ S₀ * (M : ZMod (3 ^ (u + v))) =
          ((3 ^ u * (b₀ % 3 ^ v) : ℕ) : ZMod (3 ^ (u + v))) + (C : ZMod (3 ^ (u + v))) := by
        rw [hMmod3]; dsimp only [Z']; rw [← mul_assoc, h2cancel, one_mul]
      have hcast : ((D + C : ℕ) : ZMod (3 ^ (u + v))) = ((2 ^ S₀ * M : ℕ) : ZMod (3 ^ (u + v))) := by
        rw [hD_add]
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, h2M] at hcast
      linear_combination hcast
    have hprod_lt : 3 ^ u * (b₀ % 3 ^ v) < 3 ^ (u + v) := by
      rw [pow_add]; exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt b₀ (by positivity)) (by positivity)
    have hD_rem : D % 3 ^ (u + v) = 3 ^ u * (b₀ % 3 ^ v) := by
      have h := (ZMod.natCast_eq_natCast_iff' D (3 ^ u * (b₀ % 3 ^ v)) (3 ^ (u + v))).mp hD_mod
      rwa [Nat.mod_eq_of_lt hprod_lt] at h
    have h3u_dvd : 3 ^ u ∣ D := by
      have hdiv := Nat.div_add_mod D (3 ^ (u + v))
      rw [hD_rem] at hdiv
      refine ⟨3 ^ v * (D / 3 ^ (u + v)) + b₀ % 3 ^ v, ?_⟩
      calc D = 3 ^ (u + v) * (D / 3 ^ (u + v)) + 3 ^ u * (b₀ % 3 ^ v) := hdiv.symm
        _ = (3 ^ u * 3 ^ v) * (D / 3 ^ (u + v)) + 3 ^ u * (b₀ % 3 ^ v) := by rw [pow_add]
        _ = 3 ^ u * (3 ^ v * (D / 3 ^ (u + v)) + b₀ % 3 ^ v) := by ring
    set N := D / 3 ^ u
    have haff_N : 2 ^ S₀ * M = 3 ^ u * N + C := by
      dsimp only [N]; rw [Nat.mul_div_cancel' h3u_dvd]; omega
    have hN1 : 1 ≤ N := by
      have : 3 ^ u * 1 ≤ 3 ^ u * N := by omega
      exact Nat.le_of_mul_le_mul_left this (Nat.pow_pos (by decide))
    have hNX : N ≤ X := by
      have : 3 ^ u * N ≤ 3 ^ u * X := by omega
      exact Nat.le_of_mul_le_mul_left this (Nat.pow_pos (by decide))
    have hN_odd : Odd N := by
      have h2ev : (2 ^ S₀ * M) % 2 = 0 := by
        rcases dvd_pow_self 2 (by omega : S₀ ≠ 0) with ⟨t, ht⟩
        rw [ht, mul_assoc]; exact Nat.mul_mod_right 2 _
      have h3odd : 3 ^ u % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
      have hm : (3 ^ u * N + C) % 2 = 0 := by rw [← haff_N]; exact h2ev
      rw [Nat.add_mod, Nat.mul_mod, h3odd, hC_odd] at hm
      exact Nat.odd_iff.mpr (by omega)
    have hN_mod2 : Nat.ModEq (2 ^ u) N b₀ := by
      have h2u_dvd_S : 2 ^ u ∣ 2 ^ S₀ := Nat.pow_dvd_pow 2 hS₀_ge_u
      have h1 : (3 ^ u * N + C) % 2 ^ u = 0 := by
        rw [← haff_N]; exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h2u_dvd_S M)
      have h2 : (3 ^ u * N₀ + C) % 2 ^ u = 0 := by
        rw [← hN₀_aff]; exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h2u_dvd_S _)
      have hmod_sum : Nat.ModEq (2 ^ u) (3 ^ u * N + C) (3 ^ u * N₀ + C) := by
        change (3 ^ u * N + C) % 2 ^ u = (3 ^ u * N₀ + C) % 2 ^ u; rw [h1, h2]
      have hmod_mul := Nat.ModEq.add_right_cancel' C hmod_sum
      have hcop : Nat.Coprime (3 ^ u) (2 ^ u) := (by decide : Nat.Coprime 3 2).pow u u
      have hN_N₀ : Nat.ModEq (2 ^ u) N N₀ := Nat.ModEq.cancel_left_of_coprime hcop.symm hmod_mul
      have hN₀_b : Nat.ModEq (2 ^ u) N₀ b₀ := by
        change N₀ % 2 ^ u = b₀ % 2 ^ u
        calc N₀ % 2 ^ u = (N₀ % (2 ^ u * 3 ^ v)) % 2 ^ u := (Nat.mod_mul_right_mod N₀ (2 ^ u) (3 ^ v)).symm
          _ = (b₀ % (2 ^ u * 3 ^ v)) % 2 ^ u := by rw [hN₀_mod]
          _ = b₀ % 2 ^ u := Nat.mod_mul_right_mod b₀ (2 ^ u) (3 ^ v)
      exact hN_N₀.trans hN₀_b
    have hN_mod3 : Nat.ModEq (3 ^ v) N b₀ := by
      change N % 3 ^ v = b₀ % 3 ^ v
      have hdiv := Nat.div_add_mod D (3 ^ (u + v))
      rw [hD_rem] at hdiv
      have hN_eq : N = 3 ^ v * (D / 3 ^ (u + v)) + b₀ % 3 ^ v := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide) : 0 < 3 ^ u)
        calc 3 ^ u * N = D := by dsimp only [N]; exact Nat.mul_div_cancel' h3u_dvd
          _ = 3 ^ (u + v) * (D / 3 ^ (u + v)) + 3 ^ u * (b₀ % 3 ^ v) := hdiv.symm
          _ = 3 ^ u * (3 ^ v * (D / 3 ^ (u + v)) + b₀ % 3 ^ v) := by rw [pow_add]; ring
      rw [hN_eq, Nat.mul_add_mod, Nat.mod_mod]
    have hcop23 : Nat.Coprime (2 ^ u) (3 ^ v) := (by decide : Nat.Coprime 2 3).pow u v
    have hN_mod : N % (2 ^ u * 3 ^ v) = b₀ % (2 ^ u * 3 ^ v) :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop23).mp ⟨hN_mod2, hN_mod3⟩
    have hsyr := (syracuseVals_eq_iff_affine hN_odd hModd as hpos).mpr (by rwa [hlen])
    rw [hlen] at hsyr
    exact ⟨N, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hN1, hNX⟩, hN_mod⟩, hsyr.1⟩, hsyr.2⟩

/-- Per-fiber bound for `syracuse_ensemble_weyl_ap_two_three_pow_quant` (extracted helper to keep
heartbeat usage tiny). -/
private theorem ap_two_three_pow_fiber_bound {b u v b₀ X m S_cap : ℕ}
    (hu : 1 ≤ u) (hb₀ : Odd b₀) (hX2 : 2 ≤ X) (hum : u ≤ m)
    {c c' η C_mod C_u : ℝ} (hc0 : 0 < c) (hc'_gt : c < c') (hc'_pos : 0 < c')
    (hη_eq : η = 1 - c / c') (hη_pos : 0 < η) (hη_lt1 : η < 1)
    (hC_mod_pos : 0 < C_mod) (hC_u_pos : 0 < C_u)
    (hm : m ≤ ⌊c * Real.log (X : ℝ)⌋₊)
    (hL400 : 400 ≤ Real.log (X : ℝ))
    (hLη : (16 * C_u * Real.log 2 / η) ^ (2 : ℕ) ≤ Real.log (X : ℝ))
    (hL16η : 16 / η ≤ Real.log (X : ℝ))
    (hS_cap : S_cap = ⌊C_u * Real.log (Real.log (X : ℝ))⌋₊)
    (hmod : ∀ {Y k : ℕ} (Z₀ : ZMod (3 ^ (u + v))), 2 ≤ Y → k ≤ ⌊c' * Real.log (Y : ℝ)⌋₊ →
      ∀ h : ℤ, h ≠ 0 →
        ‖syrEnsembleWeyl (oddMod3 Y (u + v) Z₀) b k h‖ ≤
          ‖geomCharInf b h‖ ^ k + C_mod * ((|h| : ℝ) + 1) / Real.log (Y : ℝ))
    (h : ℤ) (hh : h ≠ 0) (as : List ℕ) (has : as ∈ valTuplesLeEbl u S_cap) :
    ‖∑ N ∈ (apIcc X (2 ^ u * 3 ^ v) b₀).filter (fun N => syracuseVals u N = as),
        eUnit ((h : ℝ) * logBase b (syracuseIter m N : ℝ))‖ ≤
      (((apIcc X (2 ^ u * 3 ^ v) b₀).filter (fun N => syracuseVals u N = as)).card : ℝ) *
        (‖geomCharInf b h‖ ^ (m - u) + (C_mod / (1 - η / 2)) * ((|h| : ℝ) + 1) / Real.log (X : ℝ)) +
      4 * ((3 ^ u : ℕ) : ℝ) * (1 + (‖geomCharInf b h‖ ^ (m - u) +
        (C_mod / (1 - η / 2)) * ((|h| : ℝ) + 1) / Real.log (X : ℝ))) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have h1mη_pos : 0 < 1 - η / 2 := by linarith only [hη_lt1]
  set E_rate : ℝ := ‖geomCharInf b h‖ ^ (m - u) +
    (C_mod / (1 - η / 2)) * ((|h| : ℝ) + 1) / Real.log (X : ℝ)
  have hE_nn : 0 ≤ E_rate := by dsimp only [E_rate]; positivity
  set Fib := (apIcc X (2 ^ u * 3 ^ v) b₀).filter (fun N => syracuseVals u N = as)
  by_cases hne : Fib.Nonempty
  · rcases Finset.mem_filter.mp has with ⟨himg, hsum_le⟩
    rcases Finset.mem_image.mp himg with ⟨t, _, rfl⟩
    have hlen : (List.ofFn (fun i : Fin u => (t i).val + 1)).length = u := List.length_ofFn
    have hpos_as : ∀ x ∈ List.ofFn (fun i : Fin u => (t i).val + 1), 1 ≤ x := by
      intro x hx; rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩; omega
    set as' := List.ofFn (fun i : Fin u => (t i).val + 1)
    have hsyr_rew : ∀ N, syracuseIter m N = syracuseIter (m - u) (syracuseIter u N) := fun N => by
      rw [← syracuseIter_add, Nat.sub_add_cancel hum]
    have hsum_eq := ap_fiber_sum_eq_oddMod3_diff hu hb₀ hlen hpos_as hne
      (fun M => eUnit ((h : ℝ) * logBase b (syracuseIter (m - u) M : ℝ)))
    have hcard_eq := ap_fiber_sum_eq_oddMod3_diff hu hb₀ hlen hpos_as hne (fun _ => (1 : ℂ))
    dsimp only at hsum_eq hcard_eq
    rcases hsum_eq with ⟨hM₀_le, hM₀_MX, hsum_bij⟩
    rcases hcard_eq with ⟨_, _, hcard_bij⟩
    set S₀ := as'.sum
    set C_as := syrAffineConst as'
    set M₀ := (3 ^ u + C_as - 1) / 2 ^ S₀
    set MX := (3 ^ u * X + C_as) / 2 ^ S₀
    set Z' : ZMod (3 ^ (u + v)) :=
      ((2 : ZMod (3 ^ (u + v))) ^ S₀)⁻¹ *
        (((3 ^ u * (b₀ % 3 ^ v) : ℕ) : ZMod (3 ^ (u + v))) + (C_as : ZMod (3 ^ (u + v))))
    have hsubM : oddMod3 M₀ (u + v) Z' ⊆ oddMod3 MX (u + v) Z' := fun M hM => by
      simp only [oddMod3, Finset.mem_filter, Finset.mem_Icc] at hM ⊢
      exact ⟨⟨hM.1.1, le_trans hM.1.2 hM₀_MX⟩, hM.2⟩
    have hcardM₀ : ((oddMod3 M₀ (u + v) Z').card : ℝ) ≤ 2 * ((3 ^ u : ℕ) : ℝ) := by
      have h1 : (oddMod3 M₀ (u + v) Z').card ≤ M₀ :=
        le_trans (Finset.card_filter_le _ _) (by simp)
      have hR : ((oddMod3 M₀ (u + v) Z').card : ℝ) ≤ ((2 * 3 ^ u : ℕ) : ℝ) :=
        Nat.cast_le.mpr (le_trans h1 hM₀_le)
      rwa [Nat.cast_mul, Nat.cast_ofNat] at hR
    have hcardMX_le : ((oddMod3 MX (u + v) Z').card : ℝ) ≤ (Fib.card : ℝ) + 2 * ((3 ^ u : ℕ) : ℝ) := by
      have hre := congrArg Complex.re hcard_bij
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Complex.natCast_re] at hre
      have hR : ((oddMod3 MX (u + v) Z' \ oddMod3 M₀ (u + v) Z').card : ℝ) +
          ((oddMod3 M₀ (u + v) Z').card : ℝ) = ((oddMod3 MX (u + v) Z').card : ℝ) := by
        exact_mod_cast Finset.card_sdiff_add_card_eq_card hsubM
      linarith only [hre, hR, hcardM₀]
    have hS₀_log2 : (S₀ : ℝ) * Real.log 2 ≤ (η / 4) * Real.log (X : ℝ) := by
      have h1 : (S₀ : ℝ) ≤ C_u * Real.log (Real.log (X : ℝ)) := by
        rw [hS_cap] at hsum_le
        exact le_trans (by exact_mod_cast hsum_le)
          (Nat.floor_le (mul_nonneg hC_u_pos.le (Real.log_nonneg (by linarith only [hL400]))))
      have hsqrt : Real.log (Real.log (X : ℝ)) ≤ 2 * Real.sqrt (Real.log (X : ℝ)) := by
        have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hlogX_pos)
        rw [Real.log_sqrt hlogX_pos.le] at this; linarith only [this]
      have hηrt : 16 * C_u * Real.log 2 / η ≤ Real.sqrt (Real.log (X : ℝ)) := by
        have := Real.sqrt_le_sqrt hLη; rwa [Real.sqrt_sq (by positivity)] at this
      have h16 : 16 * C_u * Real.log 2 * Real.sqrt (Real.log (X : ℝ)) ≤ η * Real.log (X : ℝ) := by
        have h1' : 16 * C_u * Real.log 2 ≤ η * Real.sqrt (Real.log (X : ℝ)) := by
          have := (div_le_iff₀ hη_pos).mp hηrt; linarith only [this]
        have h2 := mul_le_mul_of_nonneg_right h1' (Real.sqrt_nonneg (Real.log (X : ℝ)))
        rwa [mul_assoc η, Real.mul_self_sqrt hlogX_pos.le] at h2
      have hmul := mul_le_mul_of_nonneg_right (le_trans h1 (mul_le_mul_of_nonneg_left hsqrt hC_u_pos.le))
        log_two_pos_ebl.le
      have hrew : C_u * (2 * Real.sqrt (Real.log (X : ℝ))) * Real.log 2 =
          (1 / 8 : ℝ) * (16 * C_u * Real.log 2 * Real.sqrt (Real.log (X : ℝ))) := by ring
      have hnn : 0 ≤ η * Real.log (X : ℝ) := by positivity
      linarith only [hmul, hrew, h16, hnn]
    have hMX_lo : (X : ℝ) / (2 * ((2 ^ S₀ : ℕ) : ℝ)) ≤ (MX : ℝ) := by
      have h1 : (X : ℝ) / ((2 ^ S₀ : ℕ) : ℝ) - 1 ≤ (MX : ℝ) := by
        have hnat : X < 2 ^ S₀ * (MX + 1) := by
          have h3pos : 1 ≤ 3 ^ u := Nat.one_le_pow _ _ (by decide)
          have hle : X ≤ 3 ^ u * X + C_as := le_trans (Nat.le_mul_of_pos_left X h3pos) (Nat.le_add_right _ _)
          dsimp only [MX]
          have hdm := Nat.div_add_mod (3 ^ u * X + C_as) (2 ^ S₀)
          have hml := Nat.mod_lt (3 ^ u * X + C_as) (Nat.two_pow_pos S₀)
          nlinarith only [hle, hdm, hml]
        have hR : (X : ℝ) < ((2 ^ S₀ : ℕ) : ℝ) * ((MX : ℝ) + 1) := by exact_mod_cast hnat
        rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith only [hR]
      have h2 : (2 : ℝ) ≤ (X : ℝ) / ((2 ^ S₀ : ℕ) : ℝ) := by
        have hlog : Real.log 2 ≤ Real.log ((X : ℝ) / ((2 ^ S₀ : ℕ) : ℝ)) := by
          rw [Real.log_div hX_pos.ne' (by positivity), Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
          have hlog2_lt1 : Real.log 2 < 1 := by
            have h2e : (2 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
            have := Real.log_lt_log (by norm_num) h2e; rwa [Real.log_exp] at this
          have hη4 : (η / 4) * Real.log (X : ℝ) ≤ (1 / 4 : ℝ) * Real.log (X : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith only [hη_lt1]) hlogX_pos.le
          linarith only [hS₀_log2, hlog2_lt1, hη4, hL400]
        exact (Real.log_le_log_iff (by norm_num) (by positivity)).mp hlog
      have h3 : (X : ℝ) / (2 * ((2 ^ S₀ : ℕ) : ℝ)) = ((X : ℝ) / ((2 ^ S₀ : ℕ) : ℝ)) / 2 := by ring
      linarith only [h1, h2, h3]
    have hlogMX_ge : (1 - η / 2) * Real.log (X : ℝ) ≤ Real.log (MX : ℝ) := by
      have hlog := Real.log_le_log (by positivity) hMX_lo
      rw [Real.log_div hX_pos.ne' (by positivity), Real.log_mul (by norm_num) (by positivity),
          Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
      have hlog2_lt1 : Real.log 2 < 1 := by
        have h2e : (2 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        have := Real.log_lt_log (by norm_num) h2e; rwa [Real.log_exp] at this
      have hη4 : 1 ≤ (η / 4) * Real.log (X : ℝ) := by
        have := (div_le_iff₀ hη_pos).mp hL16η; linarith only [this]
      linarith only [hlog, hS₀_log2, hlog2_lt1, hη4]
    have hMX2 : 2 ≤ MX := by
      have h1 : Real.log 2 ≤ Real.log (MX : ℝ) := by
        have hlog2_lt1 : Real.log 2 < 1 := by
          have h2e : (2 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
          have := Real.log_lt_log (by norm_num) h2e; rwa [Real.log_exp] at this
        have hhalf : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ (1 - η / 2) * Real.log (X : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith only [hη_lt1]) hlogX_pos.le
        linarith only [hlogMX_ge, hlog2_lt1, hhalf, hL400]
      have hMXpos : (0 : ℝ) < (MX : ℝ) := lt_of_lt_of_le (by positivity) hMX_lo
      exact_mod_cast (Real.log_le_log_iff (by norm_num) hMXpos).mp h1
    have hmu_fl : m - u ≤ ⌊c' * Real.log (MX : ℝ)⌋₊ := by
      apply Nat.le_floor
      have hmR : ((m - u : ℕ) : ℝ) ≤ c * Real.log (X : ℝ) :=
        le_trans (Nat.cast_le.mpr (le_trans (Nat.sub_le m u) hm)) (Nat.floor_le (by positivity))
      have h1 : c ≤ c' * (1 - η / 2) := by
        rw [hη_eq]; have hrew : c' * (1 - (1 - c / c') / 2) = (c' + c) / 2 := by field_simp [hc'_pos.ne']; ring
        linarith only [hrew, hc'_gt]
      calc ((m - u : ℕ) : ℝ) ≤ c * Real.log (X : ℝ) := hmR
        _ ≤ (c' * (1 - η / 2)) * Real.log (X : ℝ) := mul_le_mul_of_nonneg_right h1 hlogX_pos.le
        _ = c' * ((1 - η / 2) * Real.log (X : ℝ)) := by ring
        _ ≤ c' * Real.log (MX : ℝ) := mul_le_mul_of_nonneg_left hlogMX_ge hc'_pos.le
    have hmod_res := hmod Z' hMX2 hmu_fl h hh
    have hMX_sum_le : ‖∑ M ∈ oddMod3 MX (u + v) Z',
        eUnit ((h : ℝ) * logBase b (syracuseIter (m - u) M : ℝ))‖ ≤
        ((oddMod3 MX (u + v) Z').card : ℝ) * E_rate := by
      by_cases h0 : (oddMod3 MX (u + v) Z').card = 0
      · rw [Finset.card_eq_zero.mp h0]; simp
      · have hp : (0 : ℝ) < ((oddMod3 MX (u + v) Z').card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        unfold syrEnsembleWeyl at hmod_res
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hmod_res
        have hmul := mul_le_mul_of_nonneg_left hmod_res hp.le
        rw [← mul_assoc, mul_one_div_cancel hp.ne', one_mul] at hmul
        have hinv : C_mod * ((|h| : ℝ) + 1) / Real.log (MX : ℝ) ≤
            (C_mod / (1 - η / 2)) * ((|h| : ℝ) + 1) / Real.log (X : ℝ) := by
          have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ C_mod * ((|h| : ℝ) + 1))
            (mul_pos h1mη_pos hlogX_pos) hlogMX_ge
          have hrew : C_mod * ((|h| : ℝ) + 1) / ((1 - η / 2) * Real.log (X : ℝ)) =
              (C_mod / (1 - η / 2)) * ((|h| : ℝ) + 1) / Real.log (X : ℝ) := by
            field_simp [h1mη_pos.ne', hlogX_pos.ne']
          linarith only [h1, hrew]
        exact le_trans hmul (mul_le_mul_of_nonneg_left (add_le_add le_rfl hinv) hp.le)
    have hM₀_sum_le : ‖∑ M ∈ oddMod3 M₀ (u + v) Z',
        eUnit ((h : ℝ) * logBase b (syracuseIter (m - u) M : ℝ))‖ ≤ 2 * ((3 ^ u : ℕ) : ℝ) := by
      calc _ ≤ ∑ M ∈ oddMod3 M₀ (u + v) Z', ‖eUnit _‖ := norm_sum_le _ _
        _ = ((oddMod3 M₀ (u + v) Z').card : ℝ) := by simp [eUnit_norm]
        _ ≤ 2 * ((3 ^ u : ℕ) : ℝ) := hcardM₀
    have hfib_rew : ∑ N ∈ Fib, eUnit ((h : ℝ) * logBase b (syracuseIter m N : ℝ)) =
        (∑ M ∈ oddMod3 MX (u + v) Z', eUnit ((h : ℝ) * logBase b (syracuseIter (m - u) M : ℝ))) -
        (∑ M ∈ oddMod3 M₀ (u + v) Z', eUnit ((h : ℝ) * logBase b (syracuseIter (m - u) M : ℝ))) := by
      rw [Finset.sum_congr rfl (fun N _ => by rw [hsyr_rew N]), hsum_bij]
      have hsd := Finset.sum_sdiff hsubM (f := fun M => eUnit ((h : ℝ) * logBase b (syracuseIter (m - u) M : ℝ)))
      linear_combination hsd
    rw [hfib_rew]
    calc ‖_ - _‖ ≤ ‖∑ M ∈ oddMod3 MX (u + v) Z', _‖ + ‖∑ M ∈ oddMod3 M₀ (u + v) Z', _‖ := norm_sub_le _ _
      _ ≤ ((oddMod3 MX (u + v) Z').card : ℝ) * E_rate + 2 * ((3 ^ u : ℕ) : ℝ) := add_le_add hMX_sum_le hM₀_sum_le
      _ ≤ ((Fib.card : ℝ) + 2 * ((3 ^ u : ℕ) : ℝ)) * E_rate + 2 * ((3 ^ u : ℕ) : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_right hcardMX_le hE_nn) le_rfl
      _ ≤ (Fib.card : ℝ) * E_rate + 4 * ((3 ^ u : ℕ) : ℝ) * (1 + E_rate) := by
          have h3nn : (0 : ℝ) ≤ ((3 ^ u : ℕ) : ℝ) := by positivity
          nlinarith only [h3nn, hE_nn]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]; positivity

/-- **Theorem 1.4 (Fixed-Time Ensemble Weyl Equidistribution on `2^u 3^v`-APs)**:
for EVERY `u ≥ 1`, `v, b₀ : ℕ` (`Odd b₀`), base `b ≥ 2`, and horizon `0 < c < 1 / log(4/3)`,
`‖syrEnsembleWeyl (apIcc X (2^u * 3^v) b₀) b m h‖ ≤ ‖geomCharInf b h‖^(m - u) + C * (|h| + 1) / log X`! -/
theorem syracuse_ensemble_weyl_ap_two_three_pow_quant {b : ℕ} (hb : 2 ≤ b)
    (u v b₀ : ℕ) (hu : 1 ≤ u) (hb₀ : Odd b₀) {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {X m : ℕ}, 2 ≤ X → u ≤ m → m ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        ∀ h : ℤ, h ≠ 0 →
          ‖syrEnsembleWeyl (apIcc X (2 ^ u * 3 ^ v) b₀) b m h‖ ≤
            ‖geomCharInf b h‖ ^ (m - u) + C * ((|h| : ℝ) + 1) / Real.log (X : ℝ) := by
  set a : ℕ := 2 ^ u * 3 ^ v
  have ha1 : 1 ≤ a := by dsimp only [a]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h2a : 2 ∣ a := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  set c' : ℝ := (c + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hc'_gt : c < c' := by dsimp only [c']; linarith only [hclt]
  have hc'_pos : 0 < c' := lt_trans hc0 hc'_gt
  have hc'_lt : c' < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c']; linarith only [hclt]
  set η : ℝ := 1 - c / c'
  have hη_pos : 0 < η := by dsimp only [η]; rw [sub_pos, div_lt_one hc'_pos]; exact hc'_gt
  have hη_lt1 : η < 1 := by dsimp only [η]; have : 0 < c / c' := div_pos hc0 hc'_pos; linarith only [this]
  have h1mη_pos : 0 < 1 - η / 2 := by linarith only [hη_lt1]
  obtain ⟨C_mod, hC_mod_pos, hmod⟩ := syracuse_ensemble_weyl_oddMod3 hb hc'_pos hc'_lt (u + v)
  obtain ⟨C_u, K_tail, hC_u_pos, hK_tail_pos, htail⟩ := probApIcc_syrVals_u_tail 2 u (by omega) ha1 h2a hb₀
  obtain ⟨K_dec, hK_dec_pos, hdec⟩ := exp_neg_mul_le_rpow_neg_ebl (u + 2) (c := 1 / 2) (by norm_num)
  set L_thr : ℝ := max 400 (max (Real.log ((8 * a : ℕ) : ℝ) + 10)
    (max ((16 * C_u * Real.log 2 / η) ^ (2 : ℕ)) (16 / η)))
  have hL_pos : 0 < L_thr := by have : 400 ≤ L_thr := le_max_left _ _; linarith only [this]
  set C_main : ℝ := C_mod / (1 - η / 2) + K_tail +
    8 * (a : ℝ) * ((3 ^ u : ℕ) : ℝ) * (C_u + 2) ^ u * (2 + C_mod / (1 - η / 2)) * K_dec + 1
  set C : ℝ := max L_thr C_main
  refine ⟨C, lt_of_lt_of_le hL_pos (le_max_left _ _), fun {X m} hX2 hum hm h hh => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have habs_h_ge1 : (1 : ℝ) ≤ (|h| : ℝ) := by exact_mod_cast Int.one_le_abs hh
  by_cases hlarge : L_thr ≤ Real.log (X : ℝ)
  · have hL400 : 400 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlarge
    have hL8a : Real.log ((8 * a : ℕ) : ℝ) + 10 ≤ Real.log (X : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlarge
    have hLη : (16 * C_u * Real.log 2 / η) ^ (2 : ℕ) ≤ Real.log (X : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hlarge
    have hL16η : 16 / η ≤ Real.log (X : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hlarge
    have hX3 : 3 ≤ X := by
      have h3e : (3 : ℝ) < Real.exp 400 := by linarith only [Real.add_one_le_exp (400 : ℝ)]
      have h3X : (3 : ℝ) < (X : ℝ) := lt_of_lt_of_le h3e (by
        have := Real.exp_le_exp.mpr hL400; rwa [Real.exp_log hX_pos] at this)
      exact_mod_cast h3X.le
    have hX_ge_8a : 8 * a ≤ X := by
      have h1 : Real.log ((8 * a : ℕ) : ℝ) ≤ Real.log (X : ℝ) := by linarith only [hL8a]
      exact_mod_cast (Real.log_le_log_iff (by positivity) hX_pos).mp h1
    set D_ap : Finset ℕ := apIcc X a b₀
    have hD_lo : (X : ℝ) / (2 * (a : ℝ)) ≤ (D_ap.card : ℝ) := by
      have h1 := (card_apIcc_bounds ha1 X b₀).1
      have h8R : 8 * (a : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_ge_8a
      have h2 : (4 : ℝ) ≤ (X : ℝ) / (a : ℝ) := by rw [le_div_iff₀ (by positivity)]; linarith only [h8R, show (0 : ℝ) ≤ (a : ℝ) by positivity]
      have h3 : (X : ℝ) / (2 * (a : ℝ)) = ((X : ℝ) / (a : ℝ)) / 2 := by ring
      linarith only [h1, h2, h3]
    have hD_pos : (0 : ℝ) < (D_ap.card : ℝ) := lt_of_lt_of_le (by positivity) hD_lo
    set S_cap : ℕ := ⌊C_u * Real.log (Real.log (X : ℝ))⌋₊
    let D_good : Finset ℕ := D_ap.filter (fun N => (syracuseVals u N).sum ≤ S_cap)
    let D_tail : Finset ℕ := D_ap.filter (fun N => ¬ (syracuseVals u N).sum ≤ S_cap)
    have htail_card : (D_tail.card : ℝ) / (D_ap.card : ℝ) ≤ K_tail / Real.log (X : ℝ) := by
      have hsub : D_tail ⊆ D_ap.filter (fun N => C_u * Real.log (Real.log (X : ℝ)) < ((syracuseVals u N).sum : ℝ)) := by
        intro N hN
        rcases Finset.mem_filter.mp hN with ⟨hNap, hgt⟩
        refine Finset.mem_filter.mpr ⟨hNap, ?_⟩
        have hS1 : S_cap + 1 ≤ (syracuseVals u N).sum := by omega
        have hfl := Nat.lt_floor_add_one (C_u * Real.log (Real.log (X : ℝ)))
        have hR : (S_cap : ℝ) + 1 ≤ ((syracuseVals u N).sum : ℝ) := by exact_mod_cast hS1
        linarith only [hfl, hR]
      have hce : (D_ap.filter (fun N => C_u * Real.log (Real.log (X : ℝ)) < ((syracuseVals u N).sum : ℝ))).card =
          (@Finset.filter _ (fun N => C_u * Real.log (Real.log (X : ℝ)) < ((syracuseVals u N).sum : ℝ))
            (Classical.decPred _) D_ap).card := filter_card_eq_of_iff D_ap fun _ _ => Iff.rfl
      have h1 : (D_tail.card : ℝ) / (D_ap.card : ℝ) ≤
          probApIcc X a b₀ (fun N => C_u * Real.log (Real.log (X : ℝ)) < ((syracuseVals u N).sum : ℝ)) := by
        unfold probApIcc; rw [← hce]
        exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hD_pos.le
      have h2 := htail hX3
      have hpow_le : (Real.log (X : ℝ)) ^ (-((2 : ℕ) : ℝ)) ≤ (Real.log (X : ℝ))⁻¹ := by
        rw [Real.rpow_neg hlogX_pos.le, Real.rpow_natCast]
        exact inv_anti₀ hlogX_pos (by nlinarith only [hL400] : Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ 2)
      have h3 := mul_le_mul_of_nonneg_left hpow_le hK_tail_pos.le
      rw [← div_eq_mul_inv] at h3
      exact le_trans h1 (le_trans h2 h3)
    have hap_odd : ∀ N ∈ D_ap, Odd N := by
      intro N hN
      have hm_eq := (Finset.mem_filter.mp hN).2
      rcases h2a with ⟨k, hk⟩
      have h2m : N % 2 = b₀ % 2 := by
        rw [hk] at hm_eq
        calc N % 2 = (N % (2 * k)) % 2 := (Nat.mod_mul_right_mod N 2 k).symm
          _ = (b₀ % (2 * k)) % 2 := by rw [hm_eq]
          _ = b₀ % 2 := Nat.mod_mul_right_mod b₀ 2 k
      exact Nat.odd_iff.mpr (by rw [h2m]; exact Nat.odd_iff.mp hb₀)
    have hmem_tup : ∀ N ∈ D_good, syracuseVals u N ∈ valTuplesLeEbl u S_cap := by
      intro N hN
      rcases Finset.mem_filter.mp hN with ⟨hNap, hle⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ?_, hle⟩
      have hlen : (syracuseVals u N).length = u := syracuseVals_length u N
      have hpos_v : ∀ x ∈ syracuseVals u N, 1 ≤ x := syracuseVals_pos_of_odd (hap_odd N hNap)
      have hlt : ∀ i : Fin u, (syracuseVals u N)[i.val]'(by rw [hlen]; exact i.isLt) - 1 < S_cap + 1 := fun i => by
        have hle_sum : (syracuseVals u N)[i.val]'(by rw [hlen]; exact i.isLt) ≤ (syracuseVals u N).sum :=
          List.le_sum_of_mem (List.getElem_mem _)
        omega
      refine ⟨fun i : Fin u => ⟨(syracuseVals u N)[i.val]'(by rw [hlen]; exact i.isLt) - 1, hlt i⟩,
        Finset.mem_univ _, ?_⟩
      refine List.ext_getElem (by rw [List.length_ofFn, hlen]) fun i hi1 hi2 => ?_
      rw [List.getElem_ofFn]; dsimp only
      have h1 : 1 ≤ (syracuseVals u N)[i]'hi2 := hpos_v _ (List.getElem_mem hi2)
      omega
    set E_rate : ℝ := ‖geomCharInf b h‖ ^ (m - u) +
      (C_mod / (1 - η / 2)) * ((|h| : ℝ) + 1) / Real.log (X : ℝ)
    have hE_nn : 0 ≤ E_rate := by dsimp only [E_rate]; positivity
    have hfiber_bound : ∀ as ∈ valTuplesLeEbl u S_cap,
        ‖∑ N ∈ D_ap.filter (fun N => syracuseVals u N = as),
            eUnit ((h : ℝ) * logBase b (syracuseIter m N : ℝ))‖ ≤
          ((D_ap.filter (fun N => syracuseVals u N = as)).card : ℝ) * E_rate +
            4 * ((3 ^ u : ℕ) : ℝ) * (1 + E_rate) := fun as has =>
      ap_two_three_pow_fiber_bound hu hb₀ hX2 hum hc0 hc'_gt hc'_pos rfl hη_pos hη_lt1
        hC_mod_pos hC_u_pos hm hL400 hLη hL16η rfl hmod h hh as has
    have hDgood_sum : ∑ N ∈ D_good, eUnit ((h : ℝ) * logBase b (syracuseIter m N : ℝ)) =
        ∑ as ∈ valTuplesLeEbl u S_cap, ∑ N ∈ D_ap.filter (fun N => syracuseVals u N = as),
          eUnit ((h : ℝ) * logBase b (syracuseIter m N : ℝ)) := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := D_good) (t := valTuplesLeEbl u S_cap)
        (g := syracuseVals u) hmem_tup (fun N => eUnit ((h : ℝ) * logBase b (syracuseIter m N : ℝ)))
      rw [← hfib]
      refine Finset.sum_congr rfl fun as has => ?_
      have hle_as : as.sum ≤ S_cap := (Finset.mem_filter.mp has).2
      congr 1; ext N; simp only [D_good, Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by rw [h.2]; exact hle_as⟩, h.2⟩⟩
    have hDgood_card : ∑ as ∈ valTuplesLeEbl u S_cap,
        ((D_ap.filter (fun N => syracuseVals u N = as)).card : ℝ) = (D_good.card : ℝ) := by
      have hfib := Finset.card_eq_sum_card_fiberwise (s := D_good) (t := valTuplesLeEbl u S_cap)
        (f := syracuseVals u) hmem_tup
      rw [hfib, Nat.cast_sum]
      refine Finset.sum_congr rfl fun as has => ?_
      have hle_as : as.sum ≤ S_cap := (Finset.mem_filter.mp has).2
      congr 2; ext N; simp only [D_good, Finset.mem_filter]
      exact ⟨fun h => ⟨⟨h.1, by rw [h.2]; exact hle_as⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    have hDgood_le : (D_good.card : ℝ) ≤ (D_ap.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
    have hS_cap_le : ((S_cap + 1 : ℕ) : ℝ) ≤ (C_u + 2) * Real.log (X : ℝ) := by
      have hfl : (S_cap : ℝ) ≤ C_u * Real.log (Real.log (X : ℝ)) :=
        Nat.floor_le (mul_nonneg hC_u_pos.le (Real.log_nonneg (by linarith only [hL400])))
      have hll : Real.log (Real.log (X : ℝ)) ≤ Real.log (X : ℝ) := by
        have := Real.log_le_sub_one_of_pos hlogX_pos; linarith only [this]
      push_cast; nlinarith only [hfl, hll, hC_u_pos, hL400]
    have hsmall_err : ((valTuplesLeEbl u S_cap).card : ℝ) * (4 * ((3 ^ u : ℕ) : ℝ) * (1 + E_rate)) / (D_ap.card : ℝ) ≤
        (8 * (a : ℝ) * ((3 ^ u : ℕ) : ℝ) * (C_u + 2) ^ u * (2 + C_mod / (1 - η / 2)) * K_dec) *
          ((|h| : ℝ) + 1) / Real.log (X : ℝ) := by
      have hcard_t : ((valTuplesLeEbl u S_cap).card : ℝ) ≤ ((C_u + 2) * Real.log (X : ℝ)) ^ u :=
        le_trans (by exact_mod_cast card_valTuplesLeEbl u S_cap)
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hS_cap_le u)
      have h1E_le : 1 + E_rate ≤ (2 + C_mod / (1 - η / 2)) * ((|h| : ℝ) + 1) := by
        dsimp only [E_rate]
        have hρ1 : ‖geomCharInf b h‖ ^ (m - u) ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_geomCharInf_le_one b h)
        have hdiv : (C_mod / (1 - η / 2)) * ((|h| : ℝ) + 1) / Real.log (X : ℝ) ≤
            (C_mod / (1 - η / 2)) * ((|h| : ℝ) + 1) :=
          div_le_self (by positivity) (by linarith only [hL400])
        nlinarith only [hρ1, hdiv, habs_h_ge1]
      have hinvX : (Real.log (X : ℝ)) ^ u / (X : ℝ) ≤ K_dec / Real.log (X : ℝ) := by
        have h1 : (X : ℝ)⁻¹ ≤ Real.exp (-(1 / 2 : ℝ) * Real.log (X : ℝ)) := by
          conv_lhs => rw [← Real.exp_log hX_pos, ← Real.exp_neg]
          exact Real.exp_le_exp.mpr (by linarith only [hlogX_pos])
        have h2 := le_trans h1 (hdec (Real.log (X : ℝ)) hlogX_pos)
        have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (Real.log (X : ℝ)) ^ u by positivity)
        rw [← div_eq_mul_inv] at h3
        have hrhs : (Real.log (X : ℝ)) ^ u * (K_dec * (Real.log (X : ℝ)) ^ (-((u + 2 : ℕ) : ℝ))) =
            K_dec * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
          have hpow : (Real.log (X : ℝ)) ^ u * (Real.log (X : ℝ)) ^ (-((u + 2 : ℕ) : ℝ)) =
              (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
            rw [← Real.rpow_natCast (Real.log (X : ℝ)) u, ← Real.rpow_add hlogX_pos]
            congr 1; push_cast; ring
          calc (Real.log (X : ℝ)) ^ u * (K_dec * (Real.log (X : ℝ)) ^ (-((u + 2 : ℕ) : ℝ)))
              = K_dec * ((Real.log (X : ℝ)) ^ u * (Real.log (X : ℝ)) ^ (-((u + 2 : ℕ) : ℝ))) := by ring
            _ = K_dec * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by rw [hpow]
        have hsq_le : (Real.log (X : ℝ)) ^ (-(2 : ℝ)) ≤ (Real.log (X : ℝ))⁻¹ := by
          rw [Real.rpow_neg hlogX_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact inv_anti₀ hlogX_pos (by nlinarith only [hL400])
        calc (Real.log (X : ℝ)) ^ u / (X : ℝ) ≤ K_dec * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by linarith only [h3, hrhs]
          _ ≤ K_dec * (Real.log (X : ℝ))⁻¹ := mul_le_mul_of_nonneg_left hsq_le hK_dec_pos.le
          _ = K_dec / Real.log (X : ℝ) := by rw [div_eq_mul_inv]
      have hdiv_D : 1 / (D_ap.card : ℝ) ≤ 2 * (a : ℝ) / (X : ℝ) := by
        rw [div_le_div_iff₀ hD_pos hX_pos, one_mul]
        have hD_lo' := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (a : ℝ))).mp hD_lo
        linarith only [hD_lo']
      have hnum : ((valTuplesLeEbl u S_cap).card : ℝ) * (4 * ((3 ^ u : ℕ) : ℝ) * (1 + E_rate)) ≤
          (4 * ((3 ^ u : ℕ) : ℝ) * (C_u + 2) ^ u * (2 + C_mod / (1 - η / 2)) * ((|h| : ℝ) + 1)) *
            (Real.log (X : ℝ)) ^ u := by
        have h1 : ((valTuplesLeEbl u S_cap).card : ℝ) ≤ (C_u + 2) ^ u * (Real.log (X : ℝ)) ^ u := by
          rwa [mul_pow] at hcard_t
        have h2 := mul_le_mul h1 (mul_le_mul_of_nonneg_left h1E_le (by positivity : 0 ≤ 4 * ((3 ^ u : ℕ) : ℝ)))
          (by positivity) (by positivity)
        have hrew : (C_u + 2) ^ u * (Real.log (X : ℝ)) ^ u * (4 * ((3 ^ u : ℕ) : ℝ) * ((2 + C_mod / (1 - η / 2)) * ((|h| : ℝ) + 1))) =
            (4 * ((3 ^ u : ℕ) : ℝ) * (C_u + 2) ^ u * (2 + C_mod / (1 - η / 2)) * ((|h| : ℝ) + 1)) *
              (Real.log (X : ℝ)) ^ u := by ring
        linarith only [h2, hrew]
      have hfac_nn : 0 ≤ 8 * (a : ℝ) * ((3 ^ u : ℕ) : ℝ) * (C_u + 2) ^ u * (2 + C_mod / (1 - η / 2)) * ((|h| : ℝ) + 1) := by
        positivity
      calc ((valTuplesLeEbl u S_cap).card : ℝ) * (4 * ((3 ^ u : ℕ) : ℝ) * (1 + E_rate)) / (D_ap.card : ℝ)
          = ((valTuplesLeEbl u S_cap).card : ℝ) * (4 * ((3 ^ u : ℕ) : ℝ) * (1 + E_rate)) * (1 / (D_ap.card : ℝ)) := by ring
        _ ≤ ((4 * ((3 ^ u : ℕ) : ℝ) * (C_u + 2) ^ u * (2 + C_mod / (1 - η / 2)) * ((|h| : ℝ) + 1)) *
              (Real.log (X : ℝ)) ^ u) * (2 * (a : ℝ) / (X : ℝ)) :=
            mul_le_mul hnum hdiv_D (by positivity) (by positivity)
        _ = (8 * (a : ℝ) * ((3 ^ u : ℕ) : ℝ) * (C_u + 2) ^ u * (2 + C_mod / (1 - η / 2)) * ((|h| : ℝ) + 1)) *
              ((Real.log (X : ℝ)) ^ u / (X : ℝ)) := by ring
        _ ≤ (8 * (a : ℝ) * ((3 ^ u : ℕ) : ℝ) * (C_u + 2) ^ u * (2 + C_mod / (1 - η / 2)) * ((|h| : ℝ) + 1)) *
              (K_dec / Real.log (X : ℝ)) :=
            mul_le_mul_of_nonneg_left hinvX hfac_nn
        _ = (8 * (a : ℝ) * ((3 ^ u : ℕ) : ℝ) * (C_u + 2) ^ u * (2 + C_mod / (1 - η / 2)) * K_dec) *
              ((|h| : ℝ) + 1) / Real.log (X : ℝ) := by ring
    unfold syrEnsembleWeyl
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hsplit : ∑ N ∈ D_ap, eUnit ((h : ℝ) * logBase b (syracuseIter m N : ℝ)) =
        (∑ N ∈ D_good, eUnit ((h : ℝ) * logBase b (syracuseIter m N : ℝ))) +
        (∑ N ∈ D_tail, eUnit ((h : ℝ) * logBase b (syracuseIter m N : ℝ))) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit]
    have hgood_norm : ‖∑ N ∈ D_good, eUnit ((h : ℝ) * logBase b (syracuseIter m N : ℝ))‖ ≤
        (D_ap.card : ℝ) * E_rate +
        ((valTuplesLeEbl u S_cap).card : ℝ) * (4 * ((3 ^ u : ℕ) : ℝ) * (1 + E_rate)) := by
      rw [hDgood_sum]
      calc _ ≤ ∑ as ∈ valTuplesLeEbl u S_cap,
            ‖∑ N ∈ D_ap.filter (fun N => syracuseVals u N = as),
              eUnit ((h : ℝ) * logBase b (syracuseIter m N : ℝ))‖ := norm_sum_le _ _
        _ ≤ ∑ as ∈ valTuplesLeEbl u S_cap,
            (((D_ap.filter (fun N => syracuseVals u N = as)).card : ℝ) * E_rate +
              4 * ((3 ^ u : ℕ) : ℝ) * (1 + E_rate)) := Finset.sum_le_sum hfiber_bound
        _ = (D_good.card : ℝ) * E_rate +
            ((valTuplesLeEbl u S_cap).card : ℝ) * (4 * ((3 ^ u : ℕ) : ℝ) * (1 + E_rate)) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, hDgood_card, Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hDgood_le hE_nn) le_rfl
    have htail_norm : ‖∑ N ∈ D_tail, eUnit ((h : ℝ) * logBase b (syracuseIter m N : ℝ))‖ ≤ (D_tail.card : ℝ) := by
      calc _ ≤ ∑ N ∈ D_tail, ‖eUnit _‖ := norm_sum_le _ _
        _ = (D_tail.card : ℝ) := by simp [eUnit_norm]
    have htot := le_trans (norm_add_le _ _) (add_le_add hgood_norm htail_norm)
    have hmul := mul_le_mul_of_nonneg_left htot (show 0 ≤ 1 / (D_ap.card : ℝ) by positivity)
    have hsimp : (1 / (D_ap.card : ℝ)) * ((D_ap.card : ℝ) * E_rate +
        ((valTuplesLeEbl u S_cap).card : ℝ) * (4 * ((3 ^ u : ℕ) : ℝ) * (1 + E_rate)) + (D_tail.card : ℝ)) =
        E_rate +
        ((valTuplesLeEbl u S_cap).card : ℝ) * (4 * ((3 ^ u : ℕ) : ℝ) * (1 + E_rate)) / (D_ap.card : ℝ) +
        (D_tail.card : ℝ) / (D_ap.card : ℝ) := by
      field_simp [hD_pos.ne']
    have hC_ge : C_main ≤ C := le_max_right _ _
    have hcomb : (C_mod / (1 - η / 2)) * ((|h| : ℝ) + 1) / Real.log (X : ℝ) +
        (8 * (a : ℝ) * ((3 ^ u : ℕ) : ℝ) * (C_u + 2) ^ u * (2 + C_mod / (1 - η / 2)) * K_dec) *
          ((|h| : ℝ) + 1) / Real.log (X : ℝ) +
        K_tail / Real.log (X : ℝ) ≤ C * ((|h| : ℝ) + 1) / Real.log (X : ℝ) := by
      have h1 : (C_mod / (1 - η / 2)) * ((|h| : ℝ) + 1) +
          (8 * (a : ℝ) * ((3 ^ u : ℕ) : ℝ) * (C_u + 2) ^ u * (2 + C_mod / (1 - η / 2)) * K_dec) *
            ((|h| : ℝ) + 1) + K_tail ≤ C_main * ((|h| : ℝ) + 1) := by
        dsimp only [C_main]; nlinarith only [habs_h_ge1, hK_tail_pos]
      have h2 := div_le_div_of_nonneg_right
        (le_trans h1 (mul_le_mul_of_nonneg_right hC_ge (by positivity))) hlogX_pos.le
      have hrew : ((C_mod / (1 - η / 2)) * ((|h| : ℝ) + 1) +
          (8 * (a : ℝ) * ((3 ^ u : ℕ) : ℝ) * (C_u + 2) ^ u * (2 + C_mod / (1 - η / 2)) * K_dec) *
            ((|h| : ℝ) + 1) + K_tail) / Real.log (X : ℝ) =
          (C_mod / (1 - η / 2)) * ((|h| : ℝ) + 1) / Real.log (X : ℝ) +
          (8 * (a : ℝ) * ((3 ^ u : ℕ) : ℝ) * (C_u + 2) ^ u * (2 + C_mod / (1 - η / 2)) * K_dec) *
            ((|h| : ℝ) + 1) / Real.log (X : ℝ) + K_tail / Real.log (X : ℝ) := by ring
      linarith only [h2, hrew]
    dsimp only [E_rate] at hsimp hmul
    linarith only [hmul, hsimp, hsmall_err, htail_card, hcomb]
  · have hlt : Real.log (X : ℝ) < L_thr := not_le.mp hlarge
    have hW_le1 : ‖syrEnsembleWeyl (apIcc X a b₀) b m h‖ ≤ 1 := by
      unfold syrEnsembleWeyl
      by_cases h0 : (apIcc X a b₀).card = 0
      · simp [h0]
      · have hp : (0 : ℝ) < ((apIcc X a b₀).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        calc (1 / ((apIcc X a b₀).card : ℝ)) * ‖∑ n ∈ apIcc X a b₀, _‖
            ≤ (1 / ((apIcc X a b₀).card : ℝ)) * ((apIcc X a b₀).card : ℝ) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              calc _ ≤ ∑ n ∈ apIcc X a b₀, ‖eUnit _‖ := norm_sum_le _ _
                _ = ((apIcc X a b₀).card : ℝ) := by simp [eUnit_norm]
          _ = 1 := one_div_mul_cancel hp.ne'
    have h1_le : (1 : ℝ) ≤ C * ((|h| : ℝ) + 1) / Real.log (X : ℝ) := by
      rw [le_div_iff₀ hlogX_pos, one_mul]
      have hC_ge : L_thr ≤ C := le_max_left _ _
      nlinarith only [hlt, hC_ge, habs_h_ge1, hL_pos]
    linarith only [hW_le1, h1_le, show 0 ≤ ‖geomCharInf b h‖ ^ (m - u) by positivity]

theorem syracuse_ensemble_weyl_ap_two_three_pow {b : ℕ} (hb : 2 ≤ b)
    (hnot : ¬ ∃ r : ℕ, b = 2 ^ r) (u v b₀ : ℕ) (hu : 1 ≤ u) (hb₀ : Odd b₀) {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ))
    {h : ℤ} (hh : h ≠ 0) {m : ℕ → ℕ}
    (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hm_le : ∀ᶠ X : ℕ in Filter.atTop, m X ≤ ⌊c * Real.log (X : ℝ)⌋₊) :
    Filter.Tendsto (fun X => syrEnsembleWeyl (apIcc X (2 ^ u * 3 ^ v) b₀) b (m X) h)
      Filter.atTop (nhds 0) := by
  obtain ⟨C, hC, hq⟩ := syracuse_ensemble_weyl_ap_two_three_pow_quant hb u v b₀ hu hb₀ hc0 hclt
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hρ_lt1 : ‖geomCharInf b h‖ < 1 := norm_geomCharInf_lt_one_of_not_pow_two hb hnot hh
  obtain ⟨M₀, hM₀⟩ := exists_pow_lt_of_lt_one (half_pos hε) hρ_lt1
  have hm_ev := (Filter.tendsto_atTop.mp hm_top) (M₀ + u)
  rcases Filter.eventually_atTop.mp (hm_ev.and hm_le) with ⟨X₁, hX₁⟩
  set X₂ : ℕ := max (max X₁ 2) (⌈Real.exp (2 * C * ((|h| : ℝ) + 1) / ε)⌉₊ + 1)
  refine ⟨X₂, fun X hX => ?_⟩
  have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX2 : 2 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXexp : Real.exp (2 * C * ((|h| : ℝ) + 1) / ε) < (X : ℝ) := by
    have h1 : ⌈Real.exp (2 * C * ((|h| : ℝ) + 1) / ε)⌉₊ + 1 ≤ X := le_trans (le_max_right _ _) hX
    have h2 : Real.exp (2 * C * ((|h| : ℝ) + 1) / ε) ≤ (⌈Real.exp (2 * C * ((|h| : ℝ) + 1) / ε)⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h3 : (⌈Real.exp (2 * C * ((|h| : ℝ) + 1) / ε)⌉₊ : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast h1
    linarith
  have hlogX_gt : 2 * C * ((|h| : ℝ) + 1) / ε < Real.log (X : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos _) hXexp; rwa [Real.log_exp] at this
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hm_ge : M₀ + u ≤ m X := (hX₁ X hX1).1
  have hterm1 : ‖geomCharInf b h‖ ^ (m X - u) < ε / 2 :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (norm_nonneg _) hρ_lt1.le (by omega : M₀ ≤ m X - u)) hM₀
  have hterm2 : C * ((|h| : ℝ) + 1) / Real.log (X : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hlogX_pos]
    have h1 := (div_lt_iff₀ hε).mp hlogX_gt
    linarith
  rw [dist_zero_right]
  exact lt_of_le_of_lt (hq hX2 (by omega) (hX₁ X hX1).2 h hh) (by linarith)

end SyracuseEnsembleWeyl


/-!
## 2. Unconditional `4.82×`-Extended Syracuse Ensemble Strong Benford's Law (`∀ b ≠ 2^r`)
-/

section SyracuseEnsembleBenford

/-- **General Nonempty-Finset Weyl-to-Interval-Frequency Bridge** (lifting
`CollatzBenford.exists_trigPoly_interval_approx` from `Finset.range T` to ANY nonempty `S : Finset ℕ`). -/
theorem finset_interval_freq_error_of_weyl {α β δ : ℝ}
    (hα0 : 0 ≤ α) (hαβ : α < β) (hβ1 : β ≤ 1) (hδ : 0 < δ) :
    ∃ (N : ℕ) (η : ℝ), 1 ≤ N ∧ 0 < η ∧
      ∀ (S : Finset ℕ) (y : ℕ → ℝ), S.Nonempty →
        (∀ h ∈ (Finset.Ioo (-(N : ℤ)) (N : ℤ)).erase 0,
          ‖(((1 / (S.card : ℝ) : ℝ) : ℂ) * ∑ n ∈ S, eUnit ((h : ℝ) * y n))‖ < η) →
        |((S.filter (fun n => α ≤ Int.fract (y n) ∧ Int.fract (y n) < β)).card : ℝ) /
            (S.card : ℝ) - (β - α)| < δ := by
  obtain ⟨N, cPos, cNeg, hN1, hpos_ge, hneg_le, hcpos0, hcneg0⟩ :=
    exists_trigPoly_interval_approx hα0 hαβ hβ1 (half_pos hδ)
  set H : Finset ℤ := Finset.Ioo (-(N : ℤ)) (N : ℤ)
  set H0 : Finset ℤ := H.erase 0
  have h0_mem : (0 : ℤ) ∈ H := by dsimp only [H]; rw [Finset.mem_Ioo]; omega
  set S_coef : ℝ := 1 + ∑ h ∈ H0, (‖cPos h‖ + ‖cNeg h‖)
  have hS_pos : 0 < S_coef := by
    have hnn : 0 ≤ ∑ h ∈ H0, (‖cPos h‖ + ‖cNeg h‖) := Finset.sum_nonneg fun _ _ => by positivity
    linarith
  set η : ℝ := (δ / 2) / S_coef
  refine ⟨N, η, hN1, by positivity, fun S y hS hweyl => ?_⟩
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hSneC : ((S.card : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hSpos.ne'
  let W : ℤ → ℂ := fun h => (((1 / (S.card : ℝ) : ℝ) : ℂ) * ∑ n ∈ S, eUnit ((h : ℝ) * y n))
  have hW0 : W 0 = 1 := by
    dsimp only [W]
    simp only [Int.cast_zero, zero_mul, eUnit_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    push_cast
    exact one_div_mul_cancel hSneC
  have havg_trig : ∀ (c : ℤ → ℂ),
      (1 / (S.card : ℝ)) * ∑ n ∈ S, (∑ h ∈ H, c h * eUnit ((h : ℝ) * y n)).re =
      (c 0).re + (∑ h ∈ H0, c h * W h).re := by
    intro c
    have h1 : (1 / (S.card : ℝ)) * ∑ n ∈ S, (∑ h ∈ H, c h * eUnit ((h : ℝ) * y n)).re =
        ((((1 / (S.card : ℝ) : ℝ) : ℂ) * ∑ n ∈ S, ∑ h ∈ H, c h * eUnit ((h : ℝ) * y n))).re := by
      rw [Complex.re_ofReal_mul, Complex.re_sum]
    rw [h1, Finset.sum_comm, Finset.mul_sum]
    have h2 : ∑ h ∈ H, (((1 / (S.card : ℝ) : ℝ) : ℂ) * ∑ n ∈ S, c h * eUnit ((h : ℝ) * y n)) =
        ∑ h ∈ H, c h * W h := by
      refine Finset.sum_congr rfl fun h _ => ?_
      dsimp only [W]; rw [← Finset.mul_sum]; ring
    rw [h2, ← Finset.add_sum_erase H (fun h => c h * W h) h0_mem, hW0, mul_one, Complex.add_re]
  have hfreq_eq : ((S.filter (fun n => α ≤ Int.fract (y n) ∧ Int.fract (y n) < β)).card : ℝ) / (S.card : ℝ) =
      (1 / (S.card : ℝ)) * ∑ n ∈ S, (if α ≤ Int.fract (y n) ∧ Int.fract (y n) < β then (1 : ℝ) else 0) := by
    rw [Finset.sum_boole]; ring
  have hre_pos : |(∑ h ∈ H0, cPos h * W h).re| < δ / 2 := by
    calc |(∑ h ∈ H0, cPos h * W h).re| ≤ ‖∑ h ∈ H0, cPos h * W h‖ := Complex.abs_re_le_norm _
      _ ≤ ∑ h ∈ H0, ‖cPos h * W h‖ := norm_sum_le _ _
      _ = ∑ h ∈ H0, ‖cPos h‖ * ‖W h‖ := Finset.sum_congr rfl fun _ _ => norm_mul _ _
      _ ≤ ∑ h ∈ H0, (‖cPos h‖ + ‖cNeg h‖) * η := Finset.sum_le_sum fun h hh => by
          have hle : ‖cPos h‖ ≤ ‖cPos h‖ + ‖cNeg h‖ := le_add_of_nonneg_right (norm_nonneg _)
          exact mul_le_mul hle (hweyl h hh).le (norm_nonneg _) (by positivity)
      _ = (∑ h ∈ H0, (‖cPos h‖ + ‖cNeg h‖)) * η := (Finset.sum_mul _ _ _).symm
      _ < S_coef * η := mul_lt_mul_of_pos_right (by dsimp only [S_coef]; linarith) (by positivity)
      _ = δ / 2 := by dsimp only [η]; field_simp [hS_pos.ne']
  have hre_neg : |(∑ h ∈ H0, cNeg h * W h).re| < δ / 2 := by
    calc |(∑ h ∈ H0, cNeg h * W h).re| ≤ ‖∑ h ∈ H0, cNeg h * W h‖ := Complex.abs_re_le_norm _
      _ ≤ ∑ h ∈ H0, ‖cNeg h * W h‖ := norm_sum_le _ _
      _ = ∑ h ∈ H0, ‖cNeg h‖ * ‖W h‖ := Finset.sum_congr rfl fun _ _ => norm_mul _ _
      _ ≤ ∑ h ∈ H0, (‖cPos h‖ + ‖cNeg h‖) * η := Finset.sum_le_sum fun h hh => by
          have hle : ‖cNeg h‖ ≤ ‖cPos h‖ + ‖cNeg h‖ := le_add_of_nonneg_left (norm_nonneg _)
          exact mul_le_mul hle (hweyl h hh).le (norm_nonneg _) (by positivity)
      _ = (∑ h ∈ H0, (‖cPos h‖ + ‖cNeg h‖)) * η := (Finset.sum_mul _ _ _).symm
      _ < S_coef * η := mul_lt_mul_of_pos_right (by dsimp only [S_coef]; linarith) (by positivity)
      _ = δ / 2 := by dsimp only [η]; field_simp [hS_pos.ne']
  have hup : ((S.filter (fun n => α ≤ Int.fract (y n) ∧ Int.fract (y n) < β)).card : ℝ) / (S.card : ℝ) ≤
      (cPos 0).re + (∑ h ∈ H0, cPos h * W h).re := by
    rw [hfreq_eq, ← havg_trig cPos]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => hpos_ge (y n)) (by positivity)
  have hlo : (cNeg 0).re + (∑ h ∈ H0, cNeg h * W h).re ≤
      ((S.filter (fun n => α ≤ Int.fract (y n) ∧ Int.fract (y n) < β)).card : ℝ) / (S.card : ℝ) := by
    rw [hfreq_eq, ← havg_trig cNeg]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => hneg_le (y n)) (by positivity)
  rw [abs_lt]
  have h1 := (abs_lt.mp hre_pos).2
  have h2 := (abs_lt.mp hre_neg).1
  constructor <;> linarith

/-- Helper: if a family of Weyl averages `W X h → 0` for every nonzero `h`, then interval frequencies
on `S X` converge to `β - α`. -/
private theorem tendsto_interval_freq_of_tendsto_weyl {S : ℕ → Finset ℕ} {y : ℕ → ℕ → ℝ}
    (hSne : ∀ᶠ X in Filter.atTop, (S X).Nonempty)
    (hweyl : ∀ h : ℤ, h ≠ 0 →
      Filter.Tendsto (fun X => (((1 / ((S X).card : ℝ) : ℝ) : ℂ) *
        ∑ n ∈ S X, eUnit ((h : ℝ) * y X n))) Filter.atTop (nhds 0))
    {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α < β) (hβ1 : β ≤ 1) :
    Filter.Tendsto (fun X =>
      (((S X).filter (fun n => α ≤ Int.fract (y X n) ∧ Int.fract (y X n) < β)).card : ℝ) /
        ((S X).card : ℝ)) Filter.atTop (nhds (β - α)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N, η, _, hη, hbridge⟩ := finset_interval_freq_error_of_weyl hα0 hαβ hβ1 hδ
  set H0 : Finset ℤ := (Finset.Ioo (-(N : ℤ)) (N : ℤ)).erase 0
  have hev_all : ∀ᶠ X in Filter.atTop, ∀ h ∈ H0,
      ‖(((1 / ((S X).card : ℝ) : ℝ) : ℂ) * ∑ n ∈ S X, eUnit ((h : ℝ) * y X n))‖ < η := by
    rw [Filter.eventually_all_finset]
    intro h hh
    have hne : h ≠ 0 := (Finset.mem_erase.mp hh).1
    have hlim := Metric.tendsto_atTop.mp (hweyl h hne) η hη
    rcases hlim with ⟨X₀, hX₀⟩
    exact Filter.eventually_atTop.mpr ⟨X₀, fun X hX => by simpa [dist_zero_right] using hX₀ X hX⟩
  rcases Filter.eventually_atTop.mp (hSne.and hev_all) with ⟨X₀, hX₀⟩
  refine ⟨X₀, fun X hX => ?_⟩
  rw [Real.dist_eq]
  exact hbridge (S X) (y X) (hX₀ X hX).1 (hX₀ X hX).2

/-- **Theorem 2.1(a) — `4.82×`-Extended Syracuse Ensemble Mantissa Equidistribution on `oddIcc X` (`∀ b ≠ 2^r`)**. -/
theorem syracuse_ensemble_mantissa_equidist_odd_Icc {b : ℕ} (hb : 2 ≤ b)
    (hnot : ¬ ∃ r : ℕ, b = 2 ^ r) {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ))
    {m : ℕ → ℕ} (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hm_le : ∀ᶠ X : ℕ in Filter.atTop, m X ≤ ⌊c * Real.log (X : ℝ)⌋₊)
    {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α < β) (hβ1 : β ≤ 1) :
    Filter.Tendsto (fun X =>
      probOddIcc X (fun n => α ≤ mantissa b (syracuseIter (m X) n) ∧
        mantissa b (syracuseIter (m X) n) < β)) Filter.atTop (nhds (β - α)) := by
  have hne : ∀ᶠ X in Filter.atTop, (oddIcc X).Nonempty :=
    Filter.eventually_atTop.mpr ⟨1, fun X hX => ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hX⟩, by decide⟩⟩⟩
  have hlim := tendsto_interval_freq_of_tendsto_weyl
    (S := oddIcc) (y := fun X n => logBase b (syracuseIter (m X) n : ℝ))
    hne (fun h hh => syracuse_ensemble_weyl_odd_Icc hb hnot hc0 hclt hh hm_top hm_le) hα0 hαβ hβ1
  refine hlim.congr fun X => ?_
  unfold probOddIcc
  congr 1; exact congrArg Nat.cast (filter_card_eq_of_iff (oddIcc X) fun _ _ => Iff.rfl)

/-- **Theorem 2.1(b) — `4.82×`-Extended Syracuse Ensemble Mantissa Equidistribution on `Finset.Icc 1 X` (`∀ b ≠ 2^r`)**. -/
theorem syracuse_ensemble_mantissa_equidist_Icc {b : ℕ} (hb : 2 ≤ b)
    (hnot : ¬ ∃ r : ℕ, b = 2 ^ r) {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ))
    {m : ℕ → ℕ} (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hm_le : ∀ᶠ X : ℕ in Filter.atTop, m X ≤ ⌊c * Real.log (X : ℝ)⌋₊)
    {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α < β) (hβ1 : β ≤ 1) :
    Filter.Tendsto (fun X =>
      probIcc X (fun n => α ≤ mantissa b (syracuseIter (m X) (stripTwos n)) ∧
        mantissa b (syracuseIter (m X) (stripTwos n)) < β)) Filter.atTop (nhds (β - α)) := by
  have hne : ∀ᶠ X in Filter.atTop, (Finset.Icc 1 X).Nonempty :=
    Filter.eventually_atTop.mpr ⟨1, fun X hX => ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hX⟩⟩⟩
  have hlim := tendsto_interval_freq_of_tendsto_weyl
    (S := fun X => Finset.Icc 1 X) (y := fun X n => logBase b (syracuseIter (m X) (stripTwos n) : ℝ))
    hne (fun h hh => syracuse_ensemble_weyl_Icc hb hnot hc0 hclt hh hm_top hm_le) hα0 hαβ hβ1
  refine hlim.congr fun X => ?_
  unfold probIcc
  simp only [Nat.card_Icc, Nat.add_sub_cancel]
  congr 1; exact congrArg Nat.cast (filter_card_eq_of_iff (Finset.Icc 1 X) fun _ _ => Iff.rfl)

/-- **Theorem 2.1(c) — `4.82×`-Extended Syracuse Ensemble Mantissa Equidistribution on `2^u 3^v`-APs (`∀ b ≠ 2^r`)**. -/
theorem syracuse_ensemble_mantissa_equidist_ap_two_three_pow {b : ℕ} (hb : 2 ≤ b)
    (hnot : ¬ ∃ r : ℕ, b = 2 ^ r) (u v b₀ : ℕ) (hu : 1 ≤ u) (hb₀ : Odd b₀) {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ))
    {m : ℕ → ℕ} (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hm_le : ∀ᶠ X : ℕ in Filter.atTop, m X ≤ ⌊c * Real.log (X : ℝ)⌋₊)
    {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α < β) (hβ1 : β ≤ 1) :
    Filter.Tendsto (fun X =>
      probApIcc X (2 ^ u * 3 ^ v) b₀ (fun n => α ≤ mantissa b (syracuseIter (m X) n) ∧
        mantissa b (syracuseIter (m X) n) < β)) Filter.atTop (nhds (β - α)) := by
  set a : ℕ := 2 ^ u * 3 ^ v
  have ha1 : 1 ≤ a := by dsimp only [a]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hne : ∀ᶠ X in Filter.atTop, (apIcc X a b₀).Nonempty := by
    refine Filter.eventually_atTop.mpr ⟨2 * a, fun X hX => ?_⟩
    have hlo := (card_apIcc_bounds ha1 X b₀).1
    have h2 : (2 : ℝ) ≤ (X : ℝ) / (a : ℝ) := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast hX
    have hpos : (0 : ℝ) < ((apIcc X a b₀).card : ℝ) := by linarith
    exact Finset.card_pos.mp (by exact_mod_cast hpos)
  have hlim := tendsto_interval_freq_of_tendsto_weyl
    (S := fun X => apIcc X a b₀) (y := fun X n => logBase b (syracuseIter (m X) n : ℝ))
    hne (fun h hh => syracuse_ensemble_weyl_ap_two_three_pow hb hnot u v b₀ hu hb₀ hc0 hclt hh hm_top hm_le)
    hα0 hαβ hβ1
  refine hlim.congr fun X => ?_
  unfold probApIcc
  congr 1; exact congrArg Nat.cast (filter_card_eq_of_iff (apIcc X a b₀) fun _ _ => Iff.rfl)

/-- **Theorem 2.2(a) — All-Base `k`-Digit Prefix Strong Benford's Law on `oddIcc X` (`∀ b ≠ 2^r`)**. -/
theorem syracuse_ensemble_strong_benford_prefix_odd_Icc {b k D : ℕ} (hb : 2 ≤ b)
    (hnot : ¬ ∃ r : ℕ, b = 2 ^ r) (hk : 1 ≤ k) (hD_lo : b ^ (k - 1) ≤ D) (hD_hi : D < b ^ k)
    {c : ℝ} (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ))
    {m : ℕ → ℕ} (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hm_le : ∀ᶠ X : ℕ in Filter.atTop, m X ≤ ⌊c * Real.log (X : ℝ)⌋₊) :
    Filter.Tendsto (fun X => probOddIcc X (fun n => leadingPrefix b k (syracuseIter (m X) n) = D))
      Filter.atTop (nhds (logBase b (((D + 1 : ℕ) : ℝ) / (D : ℝ)))) := by
  have hlogb : 0 < Real.log (b : ℝ) := log_base_pos hb
  have hD_pos : 0 < D := lt_of_lt_of_le (Nat.pow_pos (by omega)) hD_lo
  set α : ℝ := logBase b (D : ℝ) - ((k - 1 : ℕ) : ℝ)
  set β : ℝ := logBase b ((D + 1 : ℕ) : ℝ) - ((k - 1 : ℕ) : ℝ)
  have hα0 : 0 ≤ α := by
    dsimp only [α, logBase]; rw [sub_nonneg, le_div_iff₀ hlogb]
    have h1 : ((b ^ (k - 1) : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_lo
    have hlog := Real.log_le_log (by positivity) h1
    rw [Nat.cast_pow, Real.log_pow] at hlog; exact hlog
  have hαβ : α < β := by
    dsimp only [α, β, logBase]
    have hlt : (D : ℝ) < ((D + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hlog := Real.log_lt_log (by positivity) hlt
    linarith [div_lt_div_of_pos_right hlog hlogb]
  have hβ1 : β ≤ 1 := by
    dsimp only [β, logBase]; rw [sub_le_iff_le_add, div_le_iff₀ hlogb]
    have h1 : ((D + 1 : ℕ) : ℝ) ≤ ((b ^ k : ℕ) : ℝ) := by exact_mod_cast hD_hi
    have hlog := Real.log_le_log (by positivity) h1
    rw [Nat.cast_pow, Real.log_pow] at hlog
    have hk_eq : (k : ℝ) = 1 + ((k - 1 : ℕ) : ℝ) := by
      have : k = 1 + (k - 1) := by omega
      exact_mod_cast this
    rw [hk_eq] at hlog; exact hlog
  have hba_eq : β - α = logBase b (((D + 1 : ℕ) : ℝ) / (D : ℝ)) := by
    dsimp only [α, β, logBase]
    rw [Real.log_div (by positivity) (by positivity)]; ring
  have hmant := syracuse_ensemble_mantissa_equidist_odd_Icc hb hnot hc0 hclt hm_top hm_le hα0 hαβ hβ1
  rw [hba_eq] at hmant
  -- On `oddIcc X`, `syracuseIter (m X) n ≥ b^(k-1)` outside density `O((log X)^(-1))` via `probOddIcc_min_orbit_ge`!
  obtain ⟨K_min, hK_min_pos, hmin⟩ := probOddIcc_min_orbit_ge 1 (by omega) hc0 hclt
  set ε_orb : ℝ := (1 - c * Real.log (4 / 3 : ℝ)) / 3
  have hε_orb_pos : 0 < ε_orb := by
    dsimp only [ε_orb]; have := (lt_div_iff₀ log_four_thirds_pos_ebl).mp hclt; linarith
  have hdiff_zero : Filter.Tendsto (fun X =>
      probOddIcc X (fun n => leadingPrefix b k (syracuseIter (m X) n) = D) -
      probOddIcc X (fun n => α ≤ mantissa b (syracuseIter (m X) n) ∧
        mantissa b (syracuseIter (m X) n) < β)) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    set X_cut : ℕ := max 2 (max (⌈((b ^ (k - 1) : ℕ) : ℝ) ^ (1 / ε_orb)⌉₊ + 1)
      (⌈Real.exp (K_min / δ)⌉₊ + 1))
    rcases Filter.eventually_atTop.mp hm_le with ⟨X₁, hX₁⟩
    refine ⟨max X₁ X_cut, fun X hX => ?_⟩
    have hX1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
    have hXc : X_cut ≤ X := le_trans (le_max_right _ _) hX
    have hX2 : 2 ≤ X := le_trans (le_max_left _ _) hXc
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    have hbk_le : ((b ^ (k - 1) : ℕ) : ℝ) ≤ (X : ℝ) ^ ε_orb := by
      have h1 : ((b ^ (k - 1) : ℕ) : ℝ) ^ (1 / ε_orb) ≤ (X : ℝ) := by
        have h2 : ⌈((b ^ (k - 1) : ℕ) : ℝ) ^ (1 / ε_orb)⌉₊ + 1 ≤ X :=
          le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hXc
        have h3 := Nat.le_ceil (((b ^ (k - 1) : ℕ) : ℝ) ^ (1 / ε_orb))
        have h4 : (⌈((b ^ (k - 1) : ℕ) : ℝ) ^ (1 / ε_orb)⌉₊ : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast h2
        linarith
      have hpow := Real.rpow_le_rpow (by positivity) h1 hε_orb_pos.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hε_orb_pos.ne', Real.rpow_one] at hpow
      exact hpow
    have hprob_diff : |probOddIcc X (fun n => leadingPrefix b k (syracuseIter (m X) n) = D) -
        probOddIcc X (fun n => α ≤ mantissa b (syracuseIter (m X) n) ∧
          mantissa b (syracuseIter (m X) n) < β)| ≤
        probOddIcc X (fun n => ∃ j ≤ m X, (syracuseIter j n : ℝ) < (X : ℝ) ^ ε_orb) := by
      set S := oddIcc X
      set P1 : ℕ → Prop := fun n => leadingPrefix b k (syracuseIter (m X) n) = D
      set P2 : ℕ → Prop := fun n => α ≤ mantissa b (syracuseIter (m X) n) ∧ mantissa b (syracuseIter (m X) n) < β
      set BadP : ℕ → Prop := fun n => ∃ j ≤ m X, (syracuseIter j n : ℝ) < (X : ℝ) ^ ε_orb
      have hiff : ∀ n ∈ S, ¬ BadP n → (P1 n ↔ P2 n) := by
        intro n _ hnb
        have hge : (X : ℝ) ^ ε_orb ≤ (syracuseIter (m X) n : ℝ) := by
          by_contra hlt; push Not at hlt; exact hnb ⟨m X, le_rfl, hlt⟩
        have hgeN : b ^ (k - 1) ≤ syracuseIter (m X) n := by exact_mod_cast le_trans hbk_le hge
        exact leadingPrefix_eq_iff_mantissa_mem hb hk hD_lo hgeN
      have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by rw [oddIcc_card_eq]; exact Nat.cast_pos.mpr (by omega)
      have h1 : ((S.filter P1).card : ℝ) ≤ ((S.filter P2).card : ℝ) + ((S.filter BadP).card : ℝ) := by
        have hsub : S.filter P1 ⊆ (S.filter P2) ∪ (S.filter BadP) := by
          intro n hn; rcases Finset.mem_filter.mp hn with ⟨hnS, hP1⟩
          by_cases hB : BadP n
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnS, hB⟩)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnS, (hiff n hnS hB).mp hP1⟩)
        exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have h2 : ((S.filter P2).card : ℝ) ≤ ((S.filter P1).card : ℝ) + ((S.filter BadP).card : ℝ) := by
        have hsub : S.filter P2 ⊆ (S.filter P1) ∪ (S.filter BadP) := by
          intro n hn; rcases Finset.mem_filter.mp hn with ⟨hnS, hP2⟩
          by_cases hB : BadP n
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnS, hB⟩)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnS, (hiff n hnS hB).mpr hP2⟩)
        exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      unfold probOddIcc
      dsimp only [S] at h1 h2 hcard_pos
      have hc1 : (@Finset.filter _ P1 (Classical.decPred _) (oddIcc X)).card = (Finset.filter P1 (oddIcc X)).card :=
        filter_card_eq_of_iff (oddIcc X) fun _ _ => Iff.rfl
      have hc2 : (@Finset.filter _ P2 (Classical.decPred _) (oddIcc X)).card = (Finset.filter P2 (oddIcc X)).card :=
        filter_card_eq_of_iff (oddIcc X) fun _ _ => Iff.rfl
      have hcB : (@Finset.filter _ BadP (Classical.decPred _) (oddIcc X)).card = (Finset.filter BadP (oddIcc X)).card :=
        filter_card_eq_of_iff (oddIcc X) fun _ _ => Iff.rfl
      rw [← sub_div, abs_div, abs_of_pos hcard_pos, div_le_div_iff_of_pos_right hcard_pos, abs_le]
      change -((@Finset.filter _ BadP (Classical.decPred _) (oddIcc X)).card : ℝ) ≤
          ((@Finset.filter _ P1 (Classical.decPred _) (oddIcc X)).card : ℝ) -
          ((@Finset.filter _ P2 (Classical.decPred _) (oddIcc X)).card : ℝ) ∧
        ((@Finset.filter _ P1 (Classical.decPred _) (oddIcc X)).card : ℝ) -
          ((@Finset.filter _ P2 (Classical.decPred _) (oddIcc X)).card : ℝ) ≤
          ((@Finset.filter _ BadP (Classical.decPred _) (oddIcc X)).card : ℝ)
      rw [hc1, hc2, hcB]
      constructor <;> linarith only [h1, h2]
    have hK_lt : K_min * (Real.log (X : ℝ)) ^ (-((1 : ℕ) : ℝ)) < δ := by
      have hXexp : Real.exp (K_min / δ) < (X : ℝ) := by
        have h2 : ⌈Real.exp (K_min / δ)⌉₊ + 1 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hXc
        have h3 := Nat.le_ceil (Real.exp (K_min / δ))
        have h4 : (⌈Real.exp (K_min / δ)⌉₊ : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast h2
        linarith
      have hlog_gt : K_min / δ < Real.log (X : ℝ) := by
        have := Real.log_lt_log (Real.exp_pos _) hXexp; rwa [Real.log_exp] at this
      rw [Nat.cast_one, Real.rpow_neg_one, ← div_eq_mul_inv, div_lt_iff₀ hlogX_pos]
      have := (div_lt_iff₀ hδ).mp hlog_gt; linarith
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (le_trans hprob_diff (hmin hX2 (hX₁ X hX1))) hK_lt
  have hadd := hdiff_zero.add hmant
  simpa using hadd

/-- **Theorem 2.2(b) — All-Base Single Leading-Digit Strong Benford's Law on `oddIcc X` (`∀ b ≠ 2^r`)**. -/
theorem syracuse_ensemble_strong_benford_odd_Icc {b d : ℕ} (hb : 2 ≤ b)
    (hnot : ¬ ∃ r : ℕ, b = 2 ^ r) (hd1 : 1 ≤ d) (hdb : d < b)
    {c : ℝ} (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ))
    {m : ℕ → ℕ} (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hm_le : ∀ᶠ X : ℕ in Filter.atTop, m X ≤ ⌊c * Real.log (X : ℝ)⌋₊) :
    Filter.Tendsto (fun X => probOddIcc X (fun n => leadingDigit b (syracuseIter (m X) n) = d))
      Filter.atTop (nhds (logBase b (((d + 1 : ℕ) : ℝ) / (d : ℝ)))) := by
  have h := syracuse_ensemble_strong_benford_prefix_odd_Icc hb hnot (k := 1) le_rfl
    (by simpa using hd1) (by simpa using hdb) hc0 hclt hm_top hm_le
  simpa [leadingPrefix_one] using h

/-- **Theorem 2.2(c) — All-Base Single Leading-Digit Strong Benford's Law on `Finset.Icc 1 X` (`∀ b ≠ 2^r`)**. -/
theorem syracuse_ensemble_strong_benford {b d : ℕ} (hb : 2 ≤ b)
    (hnot : ¬ ∃ r : ℕ, b = 2 ^ r) (hd1 : 1 ≤ d) (hdb : d < b)
    {c : ℝ} (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ))
    {m : ℕ → ℕ} (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hm_le : ∀ᶠ X : ℕ in Filter.atTop, m X ≤ ⌊c * Real.log (X : ℝ)⌋₊) :
    Filter.Tendsto (fun X => probIcc X (fun n => leadingDigit b (syracuseIter (m X) (stripTwos n)) = d))
      Filter.atTop (nhds (logBase b (((d + 1 : ℕ) : ℝ) / (d : ℝ)))) := by
  have hlogb : 0 < Real.log (b : ℝ) := log_base_pos hb
  set α : ℝ := logBase b (d : ℝ)
  set β : ℝ := logBase b ((d + 1 : ℕ) : ℝ)
  have hα0 : 0 ≤ α := div_nonneg (Real.log_nonneg (by exact_mod_cast hd1)) hlogb.le
  have hαβ : α < β := div_lt_div_of_pos_right (Real.log_lt_log (by positivity) (by push_cast; linarith)) hlogb
  have hβ1 : β ≤ 1 := by
    dsimp only [β, logBase]; rw [div_le_one hlogb]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hdb)
  have hba : β - α = logBase b (((d + 1 : ℕ) : ℝ) / (d : ℝ)) := by
    dsimp only [α, β, logBase]; rw [Real.log_div (by positivity) (by positivity), sub_div]
  have hmant := syracuse_ensemble_mantissa_equidist_Icc hb hnot hc0 hclt hm_top hm_le hα0 hαβ hβ1
  rw [hba] at hmant
  refine hmant.congr fun X => ?_
  unfold probIcc
  congr 1; exact congrArg Nat.cast (filter_card_eq_of_iff (Finset.Icc 1 X) fun n hn => by
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hpos : 1 ≤ syracuseIter (m X) (stripTwos n) :=
      syracuseIter_pos_of_odd (Nat.odd_iff.mpr (stripTwos_mod_two (by omega)))
    exact (leadingDigit_eq_iff_mantissa_mem hb hd1 hpos).symm)

/-- **Theorem 2.2(d) — All-Base Single Leading-Digit Strong Benford's Law on `2^u 3^v`-APs (`∀ b ≠ 2^r`)**. -/
theorem syracuse_ensemble_strong_benford_ap_two_three_pow {b d : ℕ} (hb : 2 ≤ b)
    (hnot : ¬ ∃ r : ℕ, b = 2 ^ r) (hd1 : 1 ≤ d) (hdb : d < b)
    (u v b₀ : ℕ) (hu : 1 ≤ u) (hb₀ : Odd b₀)
    {c : ℝ} (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ))
    {m : ℕ → ℕ} (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hm_le : ∀ᶠ X : ℕ in Filter.atTop, m X ≤ ⌊c * Real.log (X : ℝ)⌋₊) :
    Filter.Tendsto (fun X => probApIcc X (2 ^ u * 3 ^ v) b₀ (fun n => leadingDigit b (syracuseIter (m X) n) = d))
      Filter.atTop (nhds (logBase b (((d + 1 : ℕ) : ℝ) / (d : ℝ)))) := by
  have hlogb : 0 < Real.log (b : ℝ) := log_base_pos hb
  set α : ℝ := logBase b (d : ℝ)
  set β : ℝ := logBase b ((d + 1 : ℕ) : ℝ)
  have hα0 : 0 ≤ α := div_nonneg (Real.log_nonneg (by exact_mod_cast hd1)) hlogb.le
  have hαβ : α < β := div_lt_div_of_pos_right (Real.log_lt_log (by positivity) (by push_cast; linarith)) hlogb
  have hβ1 : β ≤ 1 := by
    dsimp only [β, logBase]; rw [div_le_one hlogb]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hdb)
  have hba : β - α = logBase b (((d + 1 : ℕ) : ℝ) / (d : ℝ)) := by
    dsimp only [α, β, logBase]; rw [Real.log_div (by positivity) (by positivity), sub_div]
  have hmant := syracuse_ensemble_mantissa_equidist_ap_two_three_pow hb hnot u v b₀ hu hb₀ hc0 hclt hm_top hm_le hα0 hαβ hβ1
  rw [hba] at hmant
  refine hmant.congr fun X => ?_
  unfold probApIcc
  congr 1; exact congrArg Nat.cast (filter_card_eq_of_iff (apIcc X (2 ^ u * 3 ^ v) b₀) fun n hn => by
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hpos : 1 ≤ syracuseIter (m X) n := syracuseIter_pos (by omega) _
    exact (leadingDigit_eq_iff_mantissa_mem hb hd1 hpos).symm)

/-- **Corollary 2.3 — Concrete Decimal (`b = 10`, `1 ≤ d ≤ 9`) Fixed-Time Ensemble Strong Benford's Law
`4.82×` Past the `2^S = X` Barrier (on `Finset.Icc 1 X`, `oddIcc X`, and `2^u 3^v`-APs)**! -/
theorem syracuse_ensemble_decimal_benford {d : ℕ} (hd1 : 1 ≤ d) (hd9 : d ≤ 9)
    {c : ℝ} (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ))
    {m : ℕ → ℕ} (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hm_le : ∀ᶠ X : ℕ in Filter.atTop, m X ≤ ⌊c * Real.log (X : ℝ)⌋₊) :
    Filter.Tendsto (fun X => probIcc X (fun n => leadingDigit 10 (syracuseIter (m X) (stripTwos n)) = d))
      Filter.atTop (nhds (logBase 10 (((d + 1 : ℕ) : ℝ) / (d : ℝ)))) :=
  syracuse_ensemble_strong_benford (b := 10) (by decide) not_exists_pow_two_ten hd1 (by omega)
    hc0 hclt hm_top hm_le

theorem syracuse_ensemble_decimal_benford_odd_Icc {d : ℕ} (hd1 : 1 ≤ d) (hd9 : d ≤ 9)
    {c : ℝ} (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ))
    {m : ℕ → ℕ} (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hm_le : ∀ᶠ X : ℕ in Filter.atTop, m X ≤ ⌊c * Real.log (X : ℝ)⌋₊) :
    Filter.Tendsto (fun X => probOddIcc X (fun n => leadingDigit 10 (syracuseIter (m X) n) = d))
      Filter.atTop (nhds (logBase 10 (((d + 1 : ℕ) : ℝ) / (d : ℝ)))) :=
  syracuse_ensemble_strong_benford_odd_Icc (b := 10) (by decide) not_exists_pow_two_ten hd1 (by omega)
    hc0 hclt hm_top hm_le

theorem syracuse_ensemble_decimal_benford_ap_two_three_pow {d : ℕ} (hd1 : 1 ≤ d) (hd9 : d ≤ 9)
    (u v b₀ : ℕ) (hu : 1 ≤ u) (hb₀ : Odd b₀)
    {c : ℝ} (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ))
    {m : ℕ → ℕ} (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hm_le : ∀ᶠ X : ℕ in Filter.atTop, m X ≤ ⌊c * Real.log (X : ℝ)⌋₊) :
    Filter.Tendsto (fun X => probApIcc X (2 ^ u * 3 ^ v) b₀ (fun n => leadingDigit 10 (syracuseIter (m X) n) = d))
      Filter.atTop (nhds (logBase 10 (((d + 1 : ℕ) : ℝ) / (d : ℝ)))) :=
  syracuse_ensemble_strong_benford_ap_two_three_pow (b := 10) (by decide) not_exists_pow_two_ten hd1 (by omega)
    u v b₀ hu hb₀ hc0 hclt hm_top hm_le

end SyracuseEnsembleBenford


/-!
## 3. True `O(1/N)` Zero-Integration Erdős–Turán Discrepancy & Quantitative Base-`3` Rate via `κ = 7.39`
-/

section QuantitativeBase3Discrepancy

/-- Empirical cyclic-arc frequency `μ_S([a, a + L) mod 1)`. -/
noncomputable def arcFreq (S : Finset ℕ) (y : ℕ → ℝ) (a L : ℝ) : ℝ :=
  ((S.filter (fun n => Int.fract (y n - a) < L)).card : ℝ) / (S.card : ℝ)

private theorem arcFreq_nonneg (S : Finset ℕ) (y : ℕ → ℝ) (a L : ℝ) :
    0 ≤ arcFreq S y a L :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem arcFreq_le_one (S : Finset ℕ) (y : ℕ → ℝ) (a L : ℝ) :
    arcFreq S y a L ≤ 1 := by
  unfold arcFreq
  by_cases h0 : S.card = 0
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
    exact_mod_cast Finset.card_filter_le _ _

private theorem fract_sub_lt_complement {x a L : ℝ} (hL0 : 0 < L) (hL1 : L < 1) :
    ¬ (Int.fract (x - a) < L) ↔ Int.fract (x - (a + L)) < 1 - L := by
  set u : ℝ := Int.fract (x - a)
  have hu0 : 0 ≤ u := Int.fract_nonneg (x - a)
  have hu1 : u < 1 := Int.fract_lt_one (x - a)
  have hshift : x - (a + L) = (u - L) + (⌊x - a⌋ : ℤ) := by
    dsimp only [u, Int.fract]; ring
  have hfr_eq : Int.fract (x - (a + L)) = Int.fract (u - L) := by
    rw [hshift, Int.fract_add_intCast]
  rw [hfr_eq]
  constructor
  · intro hge
    push Not at hge
    have hfl : ⌊u - L⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith only [hge], by linarith only [hu1, hL0]⟩
    have hval : Int.fract (u - L) = u - L := by unfold Int.fract; rw [hfl]; simp
    rw [hval]; linarith only [hu1]
  · intro hlt hcontra
    have hfl : ⌊u - L⌋ = -1 := by
      rw [Int.floor_eq_iff]; push_cast
      exact ⟨by linarith only [hu0, hL1], by linarith only [hcontra]⟩
    have hval : Int.fract (u - L) = u - L + 1 := by unfold Int.fract; rw [hfl]; push_cast; ring
    rw [hval] at hlt
    linarith only [hlt, hu0]

private theorem arcFreq_add_complement {S : Finset ℕ} (hS : S.Nonempty) (y : ℕ → ℝ)
    {a L : ℝ} (hL0 : 0 < L) (hL1 : L < 1) :
    arcFreq S y a L + arcFreq S y (a + L) (1 - L) = 1 := by
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  unfold arcFreq
  rw [← add_div, div_eq_one_iff_eq hSpos.ne']
  have hce : (S.filter (fun n => Int.fract (y n - (a + L)) < 1 - L)).card =
      (S.filter (fun n => ¬ Int.fract (y n - a) < L)).card :=
    filter_card_eq_of_iff S fun n _ => (fract_sub_lt_complement hL0 hL1).symm
  rw [hce]
  exact_mod_cast Finset.card_filter_add_card_filter_not (s := S) (p := fun n => Int.fract (y n - a) < L)

private theorem cyclicDiscrepancy_bddAbove (S : Finset ℕ) (y : ℕ → ℝ) :
    BddAbove {d : ℝ | ∃ (a L : ℝ), 0 ≤ L ∧ L ≤ 1 ∧
      d = |((S.filter (fun n => Int.fract (y n - a) < L)).card : ℝ) / (S.card : ℝ) - L|} := by
  refine ⟨1, ?_⟩
  rintro d ⟨a, L, hL0, hL1, rfl⟩
  have h0 : 0 ≤ arcFreq S y a L := arcFreq_nonneg S y a L
  have h1 : arcFreq S y a L ≤ 1 := arcFreq_le_one S y a L
  change |arcFreq S y a L - L| ≤ 1
  rw [abs_le]; constructor <;> linarith only [h0, h1, hL0, hL1]

theorem cyclicDiscrepancy_nonneg (S : Finset ℕ) (y : ℕ → ℝ) :
    0 ≤ cyclicDiscrepancy S y := by
  unfold cyclicDiscrepancy
  have hmem : |((S.filter (fun n => Int.fract (y n - 0) < 0)).card : ℝ) / (S.card : ℝ) - 0| ∈
      {d : ℝ | ∃ (a L : ℝ), 0 ≤ L ∧ L ≤ 1 ∧
        d = |((S.filter (fun n => Int.fract (y n - a) < L)).card : ℝ) / (S.card : ℝ) - L|} :=
    ⟨0, 0, le_rfl, zero_le_one, rfl⟩
  exact le_trans (abs_nonneg _) (le_csSup (cyclicDiscrepancy_bddAbove S y) hmem)

theorem cyclicDiscrepancy_le_one (S : Finset ℕ) (y : ℕ → ℝ) :
    cyclicDiscrepancy S y ≤ 1 := by
  unfold cyclicDiscrepancy
  refine csSup_le ⟨_, ⟨0, 0, le_rfl, zero_le_one, rfl⟩⟩ ?_
  rintro d ⟨a, L, hL0, hL1, rfl⟩
  have h0 : 0 ≤ arcFreq S y a L := arcFreq_nonneg S y a L
  have h1 : arcFreq S y a L ≤ 1 := arcFreq_le_one S y a L
  change |arcFreq S y a L - L| ≤ 1
  rw [abs_le]; constructor <;> linarith only [h0, h1, hL0, hL1]

theorem abs_arcFreq_sub_le_cyclicDiscrepancy (S : Finset ℕ) (y : ℕ → ℝ)
    {a L : ℝ} (hL0 : 0 ≤ L) (hL1 : L ≤ 1) :
    |arcFreq S y a L - L| ≤ cyclicDiscrepancy S y := by
  unfold cyclicDiscrepancy arcFreq
  exact le_csSup (cyclicDiscrepancy_bddAbove S y) ⟨a, L, hL0, hL1, rfl⟩

/-- **Interval-to-Cyclic Discrepancy Comparison**: for EVERY `0 ≤ α < β ≤ 1`,
`|μ_S([α, β)) - (β - α)| ≤ cyclicDiscrepancy S y`. -/
theorem cyclicDiscrepancy_ge_interval (S : Finset ℕ) (y : ℕ → ℝ)
    {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α < β) (hβ1 : β ≤ 1) :
    |((S.filter (fun n => α ≤ Int.fract (y n) ∧ Int.fract (y n) < β)).card : ℝ) / (S.card : ℝ) -
        (β - α)| ≤ cyclicDiscrepancy S y := by
  have hiff : ∀ x : ℝ, (α ≤ Int.fract x ∧ Int.fract x < β) ↔ Int.fract (x - α) < β - α := by
    intro x
    set u : ℝ := Int.fract x
    have hu0 : 0 ≤ u := Int.fract_nonneg x
    have hu1 : u < 1 := Int.fract_lt_one x
    have hsh : x - α = (u - α) + (⌊x⌋ : ℤ) := by dsimp only [u, Int.fract]; ring
    have hfr : Int.fract (x - α) = Int.fract (u - α) := by rw [hsh, Int.fract_add_intCast]
    rw [hfr]
    by_cases hle : α ≤ u
    · have hfl : ⌊u - α⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith only [hle], by linarith only [hu1, hα0]⟩
      have hval : Int.fract (u - α) = u - α := by unfold Int.fract; rw [hfl]; simp
      rw [hval]; constructor
      · intro h; linarith only [h.2]
      · intro h; exact ⟨hle, by linarith only [h]⟩
    · push Not at hle
      have hfl : ⌊u - α⌋ = -1 := by
        rw [Int.floor_eq_iff]; push_cast
        exact ⟨by linarith only [hu0, hαβ, hβ1], by linarith only [hle]⟩
      have hval : Int.fract (u - α) = u - α + 1 := by unfold Int.fract; rw [hfl]; push_cast; ring
      rw [hval]; constructor
      · intro h; linarith only [h.1, hle]
      · intro h; linarith only [h, hu0, hβ1]
  have hce : (S.filter (fun n => α ≤ Int.fract (y n) ∧ Int.fract (y n) < β)).card =
      (S.filter (fun n => Int.fract (y n - α) < β - α)).card :=
    filter_card_eq_of_iff S fun n _ => hiff (y n)
  rw [hce]
  exact abs_arcFreq_sub_le_cyclicDiscrepancy S y (by linarith only [hαβ]) (by linarith only [hα0, hβ1])

private theorem cyclicDiscrepancy_le_of_arcFreq_sub_le {S : Finset ℕ} (hS : S.Nonempty)
    (y : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hup : ∀ (a L : ℝ), 0 < L → L < 1 → arcFreq S y a L - L ≤ B) :
    cyclicDiscrepancy S y ≤ B := by
  unfold cyclicDiscrepancy
  refine csSup_le ⟨_, ⟨0, 0, le_rfl, zero_le_one, rfl⟩⟩ ?_
  rintro d ⟨a, L, hL0, hL1, rfl⟩
  change |arcFreq S y a L - L| ≤ B
  by_cases h0 : L = 0
  · subst h0
    have hfilt : S.filter (fun n => Int.fract (y n - a) < 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro n _; exact not_lt.mpr (Int.fract_nonneg _)
    have hzero : arcFreq S y a 0 = 0 := by unfold arcFreq; rw [hfilt]; simp
    rw [hzero, sub_zero, abs_zero]; exact hB
  · by_cases h1 : L = 1
    · subst h1
      have hfilt : S.filter (fun n => Int.fract (y n - a) < 1) = S :=
        Finset.filter_true_of_mem fun n _ => Int.fract_lt_one _
      have hone : arcFreq S y a 1 = 1 := by
        unfold arcFreq; rw [hfilt]; exact div_self (Nat.cast_pos.mpr hS.card_pos).ne'
      rw [hone, sub_self, abs_zero]; exact hB
    · have hLpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm h0)
      have hLlt1 : L < 1 := lt_of_le_of_ne hL1 h1
      have hhi := hup a L hLpos hLlt1
      have hcomp := hup (a + L) (1 - L) (by linarith only [hLlt1]) (by linarith only [hLpos])
      have hsum := arcFreq_add_complement hS y (a := a) hLpos hLlt1
      rw [abs_le]; constructor <;> linarith only [hhi, hcomp, hsum]

private theorem fejerKernel_add_int (N : ℕ) (x : ℝ) (k : ℤ) :
    fejerKernel N (x + (k : ℝ)) = fejerKernel N x := by
  unfold fejerKernel
  have hsum : ∑ j ∈ Finset.range N, eUnit ((j : ℝ) * (x + (k : ℝ))) =
      ∑ j ∈ Finset.range N, eUnit ((j : ℝ) * x) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_add, eUnit_add, show (j : ℝ) * (k : ℝ) = (((j : ℤ) * k : ℤ) : ℝ) by push_cast; ring,
        eUnit_int, mul_one]
  rw [hsum]

private theorem fejerKernel_lipschitz {N : ℕ} (hN : 1 ≤ N) (x y : ℝ) :
    |fejerKernel N x - fejerKernel N y| ≤ 4 * Real.pi * (N : ℝ) ^ 2 * |x - y| := by
  have h1 : (((fejerKernel N x - fejerKernel N y : ℝ) : ℂ)) =
      ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
        (((1 - |(h : ℝ)| / (N : ℝ)) : ℝ) : ℂ) * (eUnit ((h : ℝ) * x) - eUnit ((h : ℝ) * y)) := by
    rw [Complex.ofReal_sub, fejerKernel_eq_trigSum hN x, fejerKernel_eq_trigSum hN y,
        ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun h _ => by ring
  have hnorm : |fejerKernel N x - fejerKernel N y| =
      ‖∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
        (((1 - |(h : ℝ)| / (N : ℝ)) : ℝ) : ℂ) * (eUnit ((h : ℝ) * x) - eUnit ((h : ℝ) * y))‖ := by
    rw [← h1, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  have hcard : ((Finset.Ioo (-(N : ℤ)) (N : ℤ)).card : ℝ) ≤ 2 * (N : ℝ) := by
    have hc : (Finset.Ioo (-(N : ℤ)) (N : ℤ)).card = 2 * N - 1 := by
      rw [Int.card_Ioo]; omega
    have hle : 2 * N - 1 ≤ 2 * N := Nat.sub_le _ _
    have hR : ((2 * N - 1 : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast hle
    rw [hc]; rwa [Nat.cast_mul, Nat.cast_ofNat] at hR
  calc ‖∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), _‖
      ≤ ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
          ‖(((1 - |(h : ℝ)| / (N : ℝ)) : ℝ) : ℂ) * (eUnit ((h : ℝ) * x) - eUnit ((h : ℝ) * y))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), (2 * Real.pi * (N : ℝ) * |x - y|) := by
        refine Finset.sum_le_sum fun h hh => ?_
        have hhb := Finset.mem_Ioo.mp hh
        have habs_le : |(h : ℝ)| ≤ (N : ℝ) := by
          rw [abs_le]; exact ⟨by exact_mod_cast hhb.1.le, by exact_mod_cast hhb.2.le⟩
        have hcoef : |1 - |(h : ℝ)| / (N : ℝ)| ≤ 1 := by
          have hdiv0 : 0 ≤ |(h : ℝ)| / (N : ℝ) := by positivity
          have hdiv1 : |(h : ℝ)| / (N : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr habs_le
          rw [abs_of_nonneg (by linarith only [hdiv1])]; linarith only [hdiv0]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |1 - |(h : ℝ)| / (N : ℝ)| * ‖eUnit ((h : ℝ) * x) - eUnit ((h : ℝ) * y)‖
            ≤ 1 * (2 * Real.pi * |(h : ℝ) * x - (h : ℝ) * y|) :=
              mul_le_mul hcoef (norm_eUnit_sub_eUnit_le _ _) (norm_nonneg _) zero_le_one
          _ = 2 * Real.pi * |(h : ℝ)| * |x - y| := by rw [one_mul, ← mul_sub, abs_mul]; ring
          _ ≤ 2 * Real.pi * (N : ℝ) * |x - y| :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs_le (by positivity)) (abs_nonneg _)
    _ = ((Finset.Ioo (-(N : ℤ)) (N : ℤ)).card : ℝ) * (2 * Real.pi * (N : ℝ) * |x - y|) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (N : ℝ)) * (2 * Real.pi * (N : ℝ) * |x - y|) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 4 * Real.pi * (N : ℝ) ^ 2 * |x - y| := by ring

/-- Elementary telescoping bound `∑_{j=a}^{b} 1 / j² ≤ 1 / (a - 1)` for `2 ≤ a`. -/
private theorem sum_inv_sq_Icc_le {a : ℕ} (ha : 2 ≤ a) (b : ℕ) :
    ∑ j ∈ Finset.Icc a b, (1 : ℝ) / ((j : ℝ) ^ 2) ≤ 1 / ((a : ℝ) - 1) := by
  have ha1 : (0 : ℝ) < (a : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    linarith only [this]
  have hstrong : ∀ m : ℕ, ∑ j ∈ Finset.Icc a (a + m), (1 : ℝ) / ((j : ℝ) ^ 2) ≤
      1 / ((a : ℝ) - 1) - 1 / ((a + m : ℕ) : ℝ) := by
    intro m
    induction m with
    | zero =>
      simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
      have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
      have hrew : 1 / ((a : ℝ) - 1) - 1 / (a : ℝ) = 1 / (((a : ℝ) - 1) * (a : ℝ)) := by
        field_simp [ha1.ne', ha_pos.ne']; ring
      rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [ha_pos]
    | succ m ih =>
      have hsub : Finset.Icc a (a + (m + 1)) = insert (a + (m + 1)) (Finset.Icc a (a + m)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : a + (m + 1) ∉ Finset.Icc a (a + m) := by simp only [Finset.mem_Icc]; omega
      rw [hsub, Finset.sum_insert hnot]
      have hpos1 : (0 : ℝ) < ((a + m : ℕ) : ℝ) := by exact_mod_cast (show 0 < a + m by omega)
      have hpos2 : (0 : ℝ) < ((a + (m + 1) : ℕ) : ℝ) := by exact_mod_cast (show 0 < a + (m + 1) by omega)
      have hstep : (1 : ℝ) / (((a + (m + 1) : ℕ) : ℝ) ^ 2) ≤
          1 / ((a + m : ℕ) : ℝ) - 1 / ((a + (m + 1) : ℕ) : ℝ) := by
        have hrew : 1 / ((a + m : ℕ) : ℝ) - 1 / ((a + (m + 1) : ℕ) : ℝ) =
            1 / (((a + m : ℕ) : ℝ) * ((a + (m + 1) : ℕ) : ℝ)) := by
          field_simp [hpos1.ne', hpos2.ne']; push_cast; ring
        rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
        have hlt : ((a + m : ℕ) : ℝ) ≤ ((a + (m + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : a + m ≤ a + (m + 1))
        nlinarith only [hlt, hpos2]
      linarith only [ih, hstep]
  by_cases hba : b < a
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · push Not at hba
    have hb_eq : b = a + (b - a) := by omega
    rw [hb_eq]
    have h1 := hstrong (b - a)
    have hnn : (0 : ℝ) ≤ 1 / ((a + (b - a) : ℕ) : ℝ) := by positivity
    linarith only [h1, hnn]

/-- Exact quantization-to-cyclic-arc equivalence (zero endpoint error!): for `r, s < M` and
`q := ⌊M * Int.fract x⌋₊`, `(q + M - r) % M < s ↔ Int.fract (x - r / M) < s / M`. -/
private theorem quant_cyclic_arc_iff {M r s : ℕ} (hr : r < M) (hs : s < M) (x : ℝ) :
    (⌊(M : ℝ) * Int.fract x⌋₊ + M - r) % M < s ↔
      Int.fract (x - (r : ℝ) / (M : ℝ)) < (s : ℝ) / (M : ℝ) := by
  have hMpos : 0 < M := by omega
  have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  set u : ℝ := Int.fract x
  have hu0 : 0 ≤ u := Int.fract_nonneg x
  have hu1 : u < 1 := Int.fract_lt_one x
  set q : ℕ := ⌊(M : ℝ) * u⌋₊
  have hq_lt : q < M := (Nat.floor_lt (mul_nonneg hMposR.le hu0)).mpr (by nlinarith only [hu1, hMposR])
  have hq_lo : (q : ℝ) ≤ (M : ℝ) * u := Nat.floor_le (mul_nonneg hMposR.le hu0)
  have hq_hi : (M : ℝ) * u < (q : ℝ) + 1 := Nat.lt_floor_add_one ((M : ℝ) * u)
  have hsh : x - (r : ℝ) / (M : ℝ) = (u - (r : ℝ) / (M : ℝ)) + (⌊x⌋ : ℤ) := by
    dsimp only [u, Int.fract]; ring
  have hfr : Int.fract (x - (r : ℝ) / (M : ℝ)) = Int.fract (u - (r : ℝ) / (M : ℝ)) := by
    rw [hsh, Int.fract_add_intCast]
  rw [hfr]
  by_cases hrq : r ≤ q
  · have hmod : (q + M - r) % M = q - r := by
      have h1 : q + M - r = (q - r) + M := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have hlo : (r : ℝ) / (M : ℝ) ≤ u := by
      rw [div_le_iff₀ hMposR]
      have : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hrq
      linarith only [this, hq_lo]
    have hfl : ⌊u - (r : ℝ) / (M : ℝ)⌋ = 0 := Int.floor_eq_zero_iff.mpr
      ⟨by linarith only [hlo], by
        have hnn : (0 : ℝ) ≤ (r : ℝ) / (M : ℝ) := by positivity
        linarith only [hu1, hnn]⟩
    have hval : Int.fract (u - (r : ℝ) / (M : ℝ)) = u - (r : ℝ) / (M : ℝ) := by
      unfold Int.fract; rw [hfl]; simp
    rw [hval]
    constructor
    · intro hlt
      have h1 : q + 1 ≤ r + s := by omega
      have h1R : (q : ℝ) + 1 ≤ (r : ℝ) + (s : ℝ) := by exact_mod_cast h1
      have hMu : (M : ℝ) * u < (r : ℝ) + (s : ℝ) := by linarith only [hq_hi, h1R]
      have hdiv : u < ((r : ℝ) + (s : ℝ)) / (M : ℝ) := (lt_div_iff₀ hMposR).mpr (by linarith only [hMu])
      rw [add_div] at hdiv; linarith only [hdiv]
    · intro hlt
      have hdiv : u < ((r : ℝ) + (s : ℝ)) / (M : ℝ) := by rw [add_div]; linarith only [hlt]
      have hMu : (M : ℝ) * u < (r : ℝ) + (s : ℝ) := by
        have := (lt_div_iff₀ hMposR).mp hdiv; linarith only [this]
      have hqlt : (q : ℝ) < (r : ℝ) + (s : ℝ) := lt_of_le_of_lt hq_lo hMu
      have hqN : q < r + s := by exact_mod_cast hqlt
      omega
  · push Not at hrq
    have hmod : (q + M - r) % M = q + M - r := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have hhi : u < (r : ℝ) / (M : ℝ) := by
      rw [lt_div_iff₀ hMposR]
      have h1 : q + 1 ≤ r := hrq
      have h1R : (q : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast h1
      linarith only [hq_hi, h1R]
    have hfl : ⌊u - (r : ℝ) / (M : ℝ)⌋ = -1 := by
      rw [Int.floor_eq_iff]; push_cast
      have hr1 : (r : ℝ) / (M : ℝ) < 1 := (div_lt_one hMposR).mpr (by exact_mod_cast hr)
      exact ⟨by linarith only [hu0, hr1], by linarith only [hhi]⟩
    have hval : Int.fract (u - (r : ℝ) / (M : ℝ)) = u - (r : ℝ) / (M : ℝ) + 1 := by
      unfold Int.fract; rw [hfl]; push_cast; ring
    rw [hval]
    constructor
    · intro hlt
      have h1 : q + 1 + M ≤ r + s := by omega
      have h1R : (q : ℝ) + 1 + (M : ℝ) ≤ (r : ℝ) + (s : ℝ) := by exact_mod_cast h1
      have hMu : (M : ℝ) * u + (M : ℝ) < (r : ℝ) + (s : ℝ) := by linarith only [hq_hi, h1R]
      have hdiv : ((M : ℝ) * u + (M : ℝ)) / (M : ℝ) < ((r : ℝ) + (s : ℝ)) / (M : ℝ) :=
        div_lt_div_of_pos_right hMu hMposR
      rw [add_div, mul_div_cancel_left₀ u hMposR.ne', div_self hMposR.ne', add_div] at hdiv
      linarith only [hdiv]
    · intro hlt
      have hdiv : u + 1 < ((r : ℝ) + (s : ℝ)) / (M : ℝ) := by rw [add_div]; linarith only [hlt]
      have hMu : (M : ℝ) * u + (M : ℝ) < (r : ℝ) + (s : ℝ) := by
        have := (lt_div_iff₀ hMposR).mp hdiv; linarith only [this]
      have hqlt : (q : ℝ) + (M : ℝ) < (r : ℝ) + (s : ℝ) := by linarith only [hq_lo, hMu]
      have hqN : q + M < r + s := by exact_mod_cast hqlt
      omega

/-- Core Fejér far-tail mass bound: for `24 ≤ N`, `η = 6 / N`, `M = ⌈40 π N³⌉₊ + 1`, the
discrete Fejér weight on `{k : Fin M | η < k/M < 1 - η}` is at most `1 / 6`. -/
private theorem fejerKernel_far_tail_le_one_sixth {N : ℕ} (hN24 : 24 ≤ N) :
    let η : ℝ := 6 / (N : ℝ)
    let M : ℕ := ⌈40 * Real.pi * (N : ℝ) ^ 3⌉₊ + 1
    (1 / (M : ℝ)) *
      ∑ k ∈ (Finset.univ : Finset (Fin M)).filter
        (fun k => η < (k.val : ℝ) / (M : ℝ) ∧ (k.val : ℝ) / (M : ℝ) < 1 - η),
        fejerKernel N ((k.val : ℝ) / (M : ℝ)) ≤ 1 / 6 := by
  intro η M
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN24R : (24 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN24
  have hηpos : 0 < η := by dsimp only [η]; positivity
  have hM_ge : 40 * Real.pi * (N : ℝ) ^ 3 ≤ (M : ℝ) := by
    have h1 := Nat.le_ceil (40 * Real.pi * (N : ℝ) ^ 3)
    dsimp only [M]; push_cast; linarith only [h1]
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hM_ge
  have hMη_ge : 200 ≤ (M : ℝ) * η := by
    have hpi : (3 : ℝ) < Real.pi := by linarith only [Real.pi_gt_d2]
    have h1 : 40 * Real.pi * (N : ℝ) ^ 3 * (6 / (N : ℝ)) = 240 * Real.pi * (N : ℝ) ^ 2 := by
      field_simp [hNpos.ne']; ring
    have h2 : 40 * Real.pi * (N : ℝ) ^ 3 * η ≤ (M : ℝ) * η := mul_le_mul_of_nonneg_right hM_ge hηpos.le
    dsimp only [η] at h2
    have h3 : (200 : ℝ) ≤ 240 * Real.pi * (N : ℝ) ^ 2 := by nlinarith only [hpi, hN24R]
    linarith only [h1, h2, h3]
  set k_min : ℕ := ⌊(M : ℝ) * η⌋₊ + 1
  have hk_min_ge2 : 2 ≤ k_min := by
    have : 2 ≤ ⌊(M : ℝ) * η⌋₊ := Nat.le_floor (by push_cast; linarith only [hMη_ge])
    omega
  have hk_min_sub : (M : ℝ) * η / 2 ≤ ((k_min : ℝ) - 1) := by
    have hfl := Nat.lt_floor_add_one ((M : ℝ) * η)
    have h1 : (k_min : ℝ) - 1 = (⌊(M : ℝ) * η⌋₊ : ℝ) := by dsimp only [k_min]; push_cast; ring
    linarith only [hfl, h1, hMη_ge]
  set Far := (Finset.univ : Finset (Fin M)).filter
    (fun k => η < (k.val : ℝ) / (M : ℝ) ∧ (k.val : ℝ) / (M : ℝ) < 1 - η)
  set FarL := Far.filter (fun k => k.val ≤ M / 2)
  set FarR := Far.filter (fun k => ¬ k.val ≤ M / 2)
  have hsplit : ∑ k ∈ Far, fejerKernel N ((k.val : ℝ) / (M : ℝ)) =
      (∑ k ∈ FarL, fejerKernel N ((k.val : ℝ) / (M : ℝ))) +
      (∑ k ∈ FarR, fejerKernel N ((k.val : ℝ) / (M : ℝ))) :=
    (Finset.sum_filter_add_sum_filter_not Far (fun k => k.val ≤ M / 2) _).symm
  have hL_le : ∑ k ∈ FarL, fejerKernel N ((k.val : ℝ) / (M : ℝ)) ≤
      (M : ℝ) ^ 2 / (4 * (N : ℝ)) * (1 / ((k_min : ℝ) - 1)) := by
    have hpt : ∀ k ∈ FarL, fejerKernel N ((k.val : ℝ) / (M : ℝ)) ≤
        (M : ℝ) ^ 2 / (4 * (N : ℝ)) * (1 / ((k.val : ℝ) ^ 2)) := by
      intro k hk
      have hkFar := (Finset.mem_filter.mp hk).1
      have hkhalf : k.val ≤ M / 2 := (Finset.mem_filter.mp hk).2
      have hk_gt : η < (k.val : ℝ) / (M : ℝ) := (Finset.mem_filter.mp hkFar).2.1
      have hk_pos : (0 : ℝ) < (k.val : ℝ) / (M : ℝ) := lt_trans hηpos hk_gt
      have hk_lt1 : (k.val : ℝ) / (M : ℝ) < 1 := (div_lt_one hM_pos).mpr (by exact_mod_cast k.isLt)
      have hfr : Int.fract ((k.val : ℝ) / (M : ℝ)) = (k.val : ℝ) / (M : ℝ) :=
        Int.fract_eq_self.mpr ⟨hk_pos.le, hk_lt1⟩
      have hhi : (k.val : ℝ) / (M : ℝ) ≤ 1 - (k.val : ℝ) / (M : ℝ) := by
        have h2k : 2 * k.val ≤ M := by omega
        have h2kR : 2 * (k.val : ℝ) ≤ (M : ℝ) := by exact_mod_cast h2k
        have hdiv : (k.val : ℝ) / (M : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hM_pos (by norm_num)]; linarith only [h2kR]
        linarith only [hdiv]
      have hfj := fejerKernel_le_of_fract_bounds (show 1 ≤ N by omega) hk_pos (by rw [hfr]) (by rw [hfr]; exact hhi)
      have hrew : 1 / (4 * (N : ℝ) * ((k.val : ℝ) / (M : ℝ)) ^ 2) =
          (M : ℝ) ^ 2 / (4 * (N : ℝ)) * (1 / ((k.val : ℝ) ^ 2)) := by
        have hkR_ne : (k.val : ℝ) ≠ 0 := by
          intro h0; rw [h0, zero_div] at hk_pos; exact lt_irrefl _ hk_pos
        field_simp [hNpos.ne', hM_pos.ne', hkR_ne]
      linarith only [hfj, hrew]
    calc ∑ k ∈ FarL, fejerKernel N ((k.val : ℝ) / (M : ℝ))
        ≤ ∑ k ∈ FarL, ((M : ℝ) ^ 2 / (4 * (N : ℝ)) * (1 / ((k.val : ℝ) ^ 2))) := Finset.sum_le_sum hpt
      _ = (M : ℝ) ^ 2 / (4 * (N : ℝ)) * ∑ k ∈ FarL, (1 : ℝ) / ((k.val : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
      _ ≤ (M : ℝ) ^ 2 / (4 * (N : ℝ)) * ∑ j ∈ Finset.Icc k_min M, (1 : ℝ) / ((j : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hmap : ∑ k ∈ FarL, (1 : ℝ) / ((k.val : ℝ) ^ 2) =
              ∑ j ∈ FarL.image Fin.val, (1 : ℝ) / ((j : ℝ) ^ 2) :=
            (Finset.sum_image (f := fun j : ℕ => (1 : ℝ) / ((j : ℝ) ^ 2)) (g := Fin.val)
              fun _ _ _ _ h => Fin.ext h).symm
          rw [hmap]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro j hj
          rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
          have hkFar := (Finset.mem_filter.mp hk).1
          have hk_gt : η < (k.val : ℝ) / (M : ℝ) := (Finset.mem_filter.mp hkFar).2.1
          have hMη_lt : (M : ℝ) * η < (k.val : ℝ) := by
            have := (lt_div_iff₀ hM_pos).mp hk_gt; linarith only [this]
          have hk_ge : k_min ≤ k.val := by
            have hfl : ⌊(M : ℝ) * η⌋₊ < k.val := (Nat.floor_lt (by positivity)).mpr hMη_lt
            omega
          exact Finset.mem_Icc.mpr ⟨hk_ge, le_of_lt k.isLt⟩
      _ ≤ (M : ℝ) ^ 2 / (4 * (N : ℝ)) * (1 / ((k_min : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le hk_min_ge2 M) (by positivity)
  have hR_le : ∑ k ∈ FarR, fejerKernel N ((k.val : ℝ) / (M : ℝ)) ≤
      (M : ℝ) ^ 2 / (4 * (N : ℝ)) * (1 / ((k_min : ℝ) - 1)) := by
    have hpt : ∀ k ∈ FarR, fejerKernel N ((k.val : ℝ) / (M : ℝ)) ≤
        (M : ℝ) ^ 2 / (4 * (N : ℝ)) * (1 / (((M - k.val : ℕ) : ℝ) ^ 2)) := by
      intro k hk
      have hkFar := (Finset.mem_filter.mp hk).1
      have hkhalf : M / 2 < k.val := not_le.mp (Finset.mem_filter.mp hk).2
      have hk_lt : (k.val : ℝ) / (M : ℝ) < 1 - η := (Finset.mem_filter.mp hkFar).2.2
      set j : ℕ := M - k.val
      have hj_eq : (j : ℝ) / (M : ℝ) = 1 - (k.val : ℝ) / (M : ℝ) := by
        dsimp only [j]; rw [Nat.cast_sub (le_of_lt k.isLt), sub_div, div_self hM_pos.ne']
      have hj_pos : (0 : ℝ) < (j : ℝ) / (M : ℝ) := by linarith only [hj_eq, hk_lt, hηpos]
      have hk_nn : (0 : ℝ) ≤ (k.val : ℝ) / (M : ℝ) := by positivity
      have hk_lt1 : (k.val : ℝ) / (M : ℝ) < 1 := (div_lt_one hM_pos).mpr (by exact_mod_cast k.isLt)
      have hfr : Int.fract ((k.val : ℝ) / (M : ℝ)) = (k.val : ℝ) / (M : ℝ) :=
        Int.fract_eq_self.mpr ⟨hk_nn, hk_lt1⟩
      have hlo : (j : ℝ) / (M : ℝ) ≤ (k.val : ℝ) / (M : ℝ) := by
        have h2j : j ≤ k.val := by omega
        exact div_le_div_of_nonneg_right (by exact_mod_cast h2j) hM_pos.le
      have hhi : (k.val : ℝ) / (M : ℝ) ≤ 1 - (j : ℝ) / (M : ℝ) := by linarith only [hj_eq]
      have hfj := fejerKernel_le_of_fract_bounds (show 1 ≤ N by omega) hj_pos (by rw [hfr]; exact hlo) (by rw [hfr]; exact hhi)
      have hrew : 1 / (4 * (N : ℝ) * ((j : ℝ) / (M : ℝ)) ^ 2) =
          (M : ℝ) ^ 2 / (4 * (N : ℝ)) * (1 / ((j : ℝ) ^ 2)) := by
        have hjR_ne : (j : ℝ) ≠ 0 := by
          intro h0; rw [h0, zero_div] at hj_pos; exact lt_irrefl _ hj_pos
        field_simp [hNpos.ne', hM_pos.ne', hjR_ne]
      linarith only [hfj, hrew]
    calc ∑ k ∈ FarR, fejerKernel N ((k.val : ℝ) / (M : ℝ))
        ≤ ∑ k ∈ FarR, ((M : ℝ) ^ 2 / (4 * (N : ℝ)) * (1 / (((M - k.val : ℕ) : ℝ) ^ 2))) := Finset.sum_le_sum hpt
      _ = (M : ℝ) ^ 2 / (4 * (N : ℝ)) * ∑ k ∈ FarR, (1 : ℝ) / (((M - k.val : ℕ) : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
      _ ≤ (M : ℝ) ^ 2 / (4 * (N : ℝ)) * ∑ j ∈ Finset.Icc k_min M, (1 : ℝ) / ((j : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hmap : ∑ k ∈ FarR, (1 : ℝ) / (((M - k.val : ℕ) : ℝ) ^ 2) =
              ∑ j ∈ FarR.image (fun k : Fin M => M - k.val), (1 : ℝ) / ((j : ℝ) ^ 2) :=
            (Finset.sum_image (f := fun j : ℕ => (1 : ℝ) / ((j : ℝ) ^ 2))
              (g := fun k : Fin M => M - k.val) fun k₁ _ k₂ _ heq => by
                dsimp only at heq
                exact Fin.ext (by have := k₁.isLt; have := k₂.isLt; omega)).symm
          rw [hmap]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro j hj
          rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
          have hkFar := (Finset.mem_filter.mp hk).1
          have hk_lt : (k.val : ℝ) / (M : ℝ) < 1 - η := (Finset.mem_filter.mp hkFar).2.2
          have hj_eq : ((M - k.val : ℕ) : ℝ) / (M : ℝ) = 1 - (k.val : ℝ) / (M : ℝ) := by
            rw [Nat.cast_sub (le_of_lt k.isLt), sub_div, div_self hM_pos.ne']
          have hMη_lt : (M : ℝ) * η < ((M - k.val : ℕ) : ℝ) := by
            have h1 : η < ((M - k.val : ℕ) : ℝ) / (M : ℝ) := by linarith only [hk_lt, hj_eq]
            have := (lt_div_iff₀ hM_pos).mp h1; linarith only [this]
          have hj_ge : k_min ≤ M - k.val := by
            have hfl : ⌊(M : ℝ) * η⌋₊ < M - k.val := (Nat.floor_lt (by positivity)).mpr hMη_lt
            omega
          exact Finset.mem_Icc.mpr ⟨hj_ge, Nat.sub_le M k.val⟩
      _ ≤ (M : ℝ) ^ 2 / (4 * (N : ℝ)) * (1 / ((k_min : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le hk_min_ge2 M) (by positivity)
  have htot : (1 / (M : ℝ)) * ∑ k ∈ Far, fejerKernel N ((k.val : ℝ) / (M : ℝ)) ≤
      (M : ℝ) / (2 * (N : ℝ) * ((k_min : ℝ) - 1)) := by
    rw [hsplit]
    have hsum := add_le_add hL_le hR_le
    have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 1 / (M : ℝ) by positivity)
    have hrew : (1 / (M : ℝ)) * ((M : ℝ) ^ 2 / (4 * (N : ℝ)) * (1 / ((k_min : ℝ) - 1)) +
        (M : ℝ) ^ 2 / (4 * (N : ℝ)) * (1 / ((k_min : ℝ) - 1))) =
        (M : ℝ) / (2 * (N : ℝ) * ((k_min : ℝ) - 1)) := by
      have hk1_pos : (0 : ℝ) < (k_min : ℝ) - 1 := by linarith only [hk_min_sub, hMη_ge]
      field_simp [hM_pos.ne', hNpos.ne', hk1_pos.ne']; ring
    linarith only [hmul, hrew]
  have hfinal : (M : ℝ) / (2 * (N : ℝ) * ((k_min : ℝ) - 1)) ≤ 1 / 6 := by
    have hk1_pos : (0 : ℝ) < (k_min : ℝ) - 1 := by linarith only [hk_min_sub, hMη_ge]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hNη : (N : ℝ) * η = 6 := by dsimp only [η]; field_simp [hNpos.ne']
    have h2Nk : 2 * (N : ℝ) * ((M : ℝ) * η / 2) = 6 * (M : ℝ) := by
      calc 2 * (N : ℝ) * ((M : ℝ) * η / 2) = (N : ℝ) * η * (M : ℝ) := by ring
        _ = 6 * (M : ℝ) := by rw [hNη]
    have hmul := mul_le_mul_of_nonneg_left hk_min_sub (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ))
    linarith only [h2Nk, hmul]
  exact le_trans htot hfinal

/-- Core per-arc upper bound for the zero-integration Erdős–Turán inequality (`24 ≤ N`). -/
private theorem erdos_turan_arc_upper {S : Finset ℕ} (hS : S.Nonempty) (y : ℕ → ℝ)
    {N : ℕ} (hN24 : 24 ≤ N) {a L : ℝ} (hL0 : 0 < L) (_hL1 : L < 1) :
    arcFreq S y a L - L ≤
      (6 / 5 : ℝ) *
        (∑ h ∈ (Finset.Ioo (-(N : ℤ)) (N : ℤ)).erase 0,
          ‖(((1 / (S.card : ℝ) : ℝ) : ℂ) * ∑ n ∈ S, eUnit ((h : ℝ) * y n))‖) +
      18 / (N : ℝ) + (1 / 5 : ℝ) * cyclicDiscrepancy S y := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN24R : (24 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN24
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  set η : ℝ := 6 / (N : ℝ)
  have hηpos : 0 < η := by dsimp only [η]; positivity
  set W_sum : ℝ := ∑ h ∈ (Finset.Ioo (-(N : ℤ)) (N : ℤ)).erase 0,
    ‖(((1 / (S.card : ℝ) : ℝ) : ℂ) * ∑ n ∈ S, eUnit ((h : ℝ) * y n))‖
  have hW_nn : 0 ≤ W_sum := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hD_nn : 0 ≤ cyclicDiscrepancy S y := cyclicDiscrepancy_nonneg S y
  by_cases hLbig : 1 - 3 * η ≤ L
  · have h1 : arcFreq S y a L - L ≤ 18 / (N : ℝ) := by
      have hle1 := arcFreq_le_one S y a L
      have h3η : 3 * η = 18 / (N : ℝ) := by dsimp only [η]; ring
      linarith only [hle1, hLbig, h3η]
    linarith only [h1, hW_nn, hD_nn]
  · push Not at hLbig
    set M : ℕ := ⌈40 * Real.pi * (N : ℝ) ^ 3⌉₊ + 1
    have hM_ge : 40 * Real.pi * (N : ℝ) ^ 3 ≤ (M : ℝ) := by
      have h1 := Nat.le_ceil (40 * Real.pi * (N : ℝ) ^ 3)
      dsimp only [M]; push_cast; linarith only [h1]
    have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hM_ge
    have hM_posN : 0 < M := by exact_mod_cast hM_pos
    have hNM : N ≤ M := by
      have hpi : (3 : ℝ) < Real.pi := by linarith only [Real.pi_gt_d2]
      have hNsq : (24 : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by nlinarith only [hN24R]
      have hNcu : (N : ℝ) ≤ (N : ℝ) ^ 3 := by nlinarith only [hN24R, hNsq]
      have h1 : (N : ℝ) ≤ (M : ℝ) := by nlinarith only [hM_ge, hpi, hNcu, hNpos]
      exact_mod_cast h1
    set a' : ℝ := Int.fract (a - η)
    set r₀ : ℕ := ⌊(M : ℝ) * a'⌋₊
    have hr₀_lt : r₀ < M := (Nat.floor_lt (mul_nonneg hM_pos.le (Int.fract_nonneg _))).mpr
      (by nlinarith only [Int.fract_lt_one (a - η), hM_pos])
    set s : ℕ := ⌈(M : ℝ) * (L + 2 * η)⌉₊ + 2
    have hMη_ge : 200 ≤ (M : ℝ) * η := by
      have hpi : (3 : ℝ) < Real.pi := by linarith only [Real.pi_gt_d2]
      have h1 : 40 * Real.pi * (N : ℝ) ^ 3 * (6 / (N : ℝ)) = 240 * Real.pi * (N : ℝ) ^ 2 := by
        field_simp [hNpos.ne']; ring
      have h2 := mul_le_mul_of_nonneg_right hM_ge hηpos.le
      dsimp only [η] at h2
      have h3 : (200 : ℝ) ≤ 240 * Real.pi * (N : ℝ) ^ 2 := by nlinarith only [hpi, hN24R]
      linarith only [h1, h2, h3]
    have hs_lt : s < M := by
      have hceil : (⌈(M : ℝ) * (L + 2 * η)⌉₊ : ℝ) < (M : ℝ) * (L + 2 * η) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hsR : (s : ℝ) < (M : ℝ) := by
        dsimp only [s]; push_cast
        have h1 : (M : ℝ) * (L + 2 * η) < (M : ℝ) * (1 - η) :=
          mul_lt_mul_of_pos_left (by linarith only [hLbig]) hM_pos
        linarith only [hceil, h1, hMη_ge]
      exact_mod_cast hsR
    have hs_lo : L + 2 * η + 2 / (M : ℝ) ≤ (s : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ hM_pos]
      have hceil := Nat.le_ceil ((M : ℝ) * (L + 2 * η))
      have hrew : (L + 2 * η + 2 / (M : ℝ)) * (M : ℝ) = (M : ℝ) * (L + 2 * η) + 2 := by
        field_simp [hM_pos.ne']
      dsimp only [s]; push_cast; linarith only [hceil, hrew]
    have hs_hi : (s : ℝ) / (M : ℝ) ≤ L + 2 * η + 3 / (M : ℝ) := by
      rw [div_le_iff₀ hM_pos]
      have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ (M : ℝ) * (L + 2 * η))
      have hrew : (L + 2 * η + 3 / (M : ℝ)) * (M : ℝ) = (M : ℝ) * (L + 2 * η) + 3 := by
        field_simp [hM_pos.ne']
      dsimp only [s]; push_cast; linarith only [hceil, hrew]
    let S_grid : Finset (Fin M) := Finset.univ.filter (fun m : Fin M => (m.val + M - r₀) % M < s)
    have hSgrid_card : S_grid.card = s := by
      have hbij : S_grid.card = (Finset.univ : Finset (Fin s)).card := by
        refine Finset.card_bij (fun m hm => ⟨(m.val + M - r₀) % M, (Finset.mem_filter.mp hm).2⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro m₁ _ m₂ _ heq
          have hv : (m₁.val + M - r₀) % M = (m₂.val + M - r₀) % M := congrArg Fin.val heq
          refine Fin.ext ?_
          by_cases h1 : r₀ ≤ m₁.val <;> by_cases h2 : r₀ ≤ m₂.val
          · have e1 : (m₁.val + M - r₀) % M = m₁.val - r₀ := by
              rw [show m₁.val + M - r₀ = (m₁.val - r₀) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have e2 : (m₂.val + M - r₀) % M = m₂.val - r₀ := by
              rw [show m₂.val + M - r₀ = (m₂.val - r₀) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
          · have e1 : (m₁.val + M - r₀) % M = m₁.val - r₀ := by
              rw [show m₁.val + M - r₀ = (m₁.val - r₀) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have e2 : (m₂.val + M - r₀) % M = m₂.val + M - r₀ := Nat.mod_eq_of_lt (by omega)
            omega
          · have e1 : (m₁.val + M - r₀) % M = m₁.val + M - r₀ := Nat.mod_eq_of_lt (by omega)
            have e2 : (m₂.val + M - r₀) % M = m₂.val - r₀ := by
              rw [show m₂.val + M - r₀ = (m₂.val - r₀) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
          · have e1 : (m₁.val + M - r₀) % M = m₁.val + M - r₀ := Nat.mod_eq_of_lt (by omega)
            have e2 : (m₂.val + M - r₀) % M = m₂.val + M - r₀ := Nat.mod_eq_of_lt (by omega)
            omega
        · intro j _
          have hmod_j : ((r₀ + j.val) % M + M - r₀) % M = j.val := by
            by_cases hlt : r₀ + j.val < M
            · rw [Nat.mod_eq_of_lt hlt, show r₀ + j.val + M - r₀ = j.val + M by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (lt_trans j.isLt hs_lt)]
            · have hsub : (r₀ + j.val) % M = r₀ + j.val - M := by
                have hlt2 : r₀ + j.val - M < M := by omega
                conv_lhs => rw [show r₀ + j.val = (r₀ + j.val - M) + M by omega]
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
              rw [hsub, show r₀ + j.val - M + M - r₀ = j.val by omega, Nat.mod_eq_of_lt (lt_trans j.isLt hs_lt)]
          exact ⟨⟨(r₀ + j.val) % M, Nat.mod_lt _ hM_posN⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hmod_j]; exact j.isLt⟩, Fin.ext hmod_j⟩
      simpa using hbij
    let F : ℝ → ℝ := fun x => (1 / (M : ℝ)) * ∑ m ∈ S_grid, fejerKernel N (x - (m.val : ℝ) / (M : ℝ))
    let q : ℕ → Fin M := fun n =>
      ⟨⌊(M : ℝ) * Int.fract (y n)⌋₊,
        (Nat.floor_lt (mul_nonneg hM_pos.le (Int.fract_nonneg _))).mpr
          (by nlinarith only [Int.fract_lt_one (y n), hM_pos])⟩
    let F_disc : ℕ → ℝ := fun n =>
      (1 / (M : ℝ)) * ∑ m ∈ S_grid, fejerKernel N ((((q n).val : ℝ) - (m.val : ℝ)) / (M : ℝ))
    -- 1. Fourier upper bound: `(1/|S|) ∑_{n ∈ S} F(y n) - s/M ≤ W_sum`.
    have hFourier : (1 / (S.card : ℝ)) * (∑ n ∈ S, F (y n)) - (s : ℝ) / (M : ℝ) ≤ W_sum := by
      set H : Finset ℤ := Finset.Ioo (-(N : ℤ)) (N : ℤ)
      have h0H : (0 : ℤ) ∈ H := by dsimp only [H]; rw [Finset.mem_Ioo]; omega
      let c_hat : ℤ → ℂ := fun h =>
        (((1 - |(h : ℝ)| / (N : ℝ)) : ℝ) : ℂ) *
          ((((1 / (M : ℝ) : ℝ) : ℂ)) * ∑ m ∈ S_grid, eUnit (-(h : ℝ) * ((m.val : ℝ) / (M : ℝ))))
      have hF_exp : ∀ x : ℝ, ((F x : ℝ) : ℂ) = ∑ h ∈ H, c_hat h * eUnit ((h : ℝ) * x) := by
        intro x
        dsimp only [F]; push_cast
        have hrew : ∑ m ∈ S_grid, ((fejerKernel N (x - (m.val : ℝ) / (M : ℝ)) : ℝ) : ℂ) =
            ∑ m ∈ S_grid, ∑ h ∈ H, (((1 - |(h : ℝ)| / (N : ℝ)) : ℝ) : ℂ) *
              eUnit ((h : ℝ) * (x - (m.val : ℝ) / (M : ℝ))) :=
          Finset.sum_congr rfl fun m _ => fejerKernel_eq_trigSum (show 1 ≤ N by omega) _
        rw [hrew, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        dsimp only [c_hat]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        have he : eUnit ((h : ℝ) * (x - (m.val : ℝ) / (M : ℝ))) =
            eUnit (-(h : ℝ) * ((m.val : ℝ) / (M : ℝ))) * eUnit ((h : ℝ) * x) := by
          rw [← eUnit_add]; congr 1; ring
        rw [he]; push_cast; ring
      have hc0 : c_hat 0 = (((s : ℝ) / (M : ℝ) : ℝ) : ℂ) := by
        dsimp only [c_hat]
        simp only [Int.cast_zero, abs_zero, zero_div, sub_zero, neg_zero, zero_mul, eUnit_zero,
            Finset.sum_const, nsmul_eq_mul, mul_one, hSgrid_card]
        push_cast; ring
      have havgC : (((1 / (S.card : ℝ)) * (∑ n ∈ S, F (y n)) - (s : ℝ) / (M : ℝ) : ℝ) : ℂ) =
          ∑ h ∈ H.erase 0, c_hat h * ((((1 / (S.card : ℝ) : ℝ) : ℂ)) * ∑ n ∈ S, eUnit ((h : ℝ) * y n)) := by
        push_cast
        have hsum_F : ∑ n ∈ S, ((F (y n) : ℝ) : ℂ) =
            ∑ h ∈ H, c_hat h * ∑ n ∈ S, eUnit ((h : ℝ) * y n) := by
          calc ∑ n ∈ S, ((F (y n) : ℝ) : ℂ)
              = ∑ n ∈ S, ∑ h ∈ H, c_hat h * eUnit ((h : ℝ) * y n) := Finset.sum_congr rfl fun n _ => hF_exp (y n)
            _ = ∑ h ∈ H, ∑ n ∈ S, c_hat h * eUnit ((h : ℝ) * y n) := Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun h _ => (Finset.mul_sum _ _ _).symm
        rw [hsum_F, ← Finset.add_sum_erase _ _ h0H, mul_add, hc0]
        simp only [Int.cast_zero, zero_mul, eUnit_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
            Complex.ofReal_div, Complex.ofReal_natCast]
        have hS_neC : ((S.card : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hSpos.ne'
        have h0_simp : (1 : ℂ) / (S.card : ℂ) * ((s : ℂ) / (M : ℂ) * (S.card : ℂ)) = (s : ℂ) / (M : ℂ) := by
          field_simp [hS_neC]
        rw [h0_simp, add_sub_cancel_left, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => by ring
      have hre := congrArg Complex.re havgC
      rw [Complex.ofReal_re] at hre
      rw [hre]
      calc (∑ h ∈ H.erase 0, c_hat h * ((((1 / (S.card : ℝ) : ℝ) : ℂ)) * ∑ n ∈ S, eUnit ((h : ℝ) * y n))).re
          ≤ ‖∑ h ∈ H.erase 0, c_hat h * ((((1 / (S.card : ℝ) : ℝ) : ℂ)) * ∑ n ∈ S, eUnit ((h : ℝ) * y n))‖ :=
            Complex.re_le_norm _
        _ ≤ ∑ h ∈ H.erase 0, ‖c_hat h * ((((1 / (S.card : ℝ) : ℝ) : ℂ)) * ∑ n ∈ S, eUnit ((h : ℝ) * y n))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ h ∈ H.erase 0, ‖(((1 / (S.card : ℝ) : ℝ) : ℂ)) * ∑ n ∈ S, eUnit ((h : ℝ) * y n)‖ := by
            refine Finset.sum_le_sum fun h hh => ?_
            rw [norm_mul]
            have hchat_le1 : ‖c_hat h‖ ≤ 1 := by
              dsimp only [c_hat]
              have hhb := Finset.mem_Ioo.mp (Finset.mem_erase.mp hh).2
              have habs_le : |(h : ℝ)| ≤ (N : ℝ) := by
                rw [abs_le]; exact ⟨by exact_mod_cast hhb.1.le, by exact_mod_cast hhb.2.le⟩
              have h1 : |1 - |(h : ℝ)| / (N : ℝ)| ≤ 1 := by
                have hdiv0 : 0 ≤ |(h : ℝ)| / (N : ℝ) := by positivity
                have hdiv1 : |(h : ℝ)| / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr habs_le
                rw [abs_of_nonneg (by linarith only [hdiv1])]; linarith only [hdiv0]
              have h2 : ‖((((1 / (M : ℝ) : ℝ) : ℂ)) * ∑ m ∈ S_grid, eUnit (-(h : ℝ) * ((m.val : ℝ) / (M : ℝ))))‖ ≤ 1 := by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
                calc (1 / (M : ℝ)) * ‖∑ m ∈ S_grid, eUnit _‖
                    ≤ (1 / (M : ℝ)) * (S_grid.card : ℝ) := by
                      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                      calc _ ≤ ∑ m ∈ S_grid, ‖eUnit _‖ := norm_sum_le _ _
                        _ = (S_grid.card : ℝ) := by simp [eUnit_norm]
                  _ ≤ 1 := by rw [hSgrid_card, one_div_mul_eq_div, div_le_one hM_pos]; exact_mod_cast le_of_lt hs_lt
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact le_trans (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one) (by norm_num)
            exact le_trans (mul_le_mul_of_nonneg_right hchat_le1 (norm_nonneg _)) (le_of_eq (one_mul _))
    -- 2. Discretization error `|F (y n) - F_disc n| ≤ 1 / (10 * N)`.
    have hdisc_err : ∀ n ∈ S, |F (y n) - F_disc n| ≤ 1 / (10 * (N : ℝ)) := by
      intro n _
      dsimp only [F, F_disc]
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (M : ℝ))]
      have hdiff_q : |Int.fract (y n) - ((q n).val : ℝ) / (M : ℝ)| ≤ 1 / (M : ℝ) := by
        have hlo : ((q n).val : ℝ) ≤ (M : ℝ) * Int.fract (y n) :=
          Nat.floor_le (mul_nonneg hM_pos.le (Int.fract_nonneg _))
        have hhi : (M : ℝ) * Int.fract (y n) < ((q n).val : ℝ) + 1 := Nat.lt_floor_add_one _
        have h1 : ((q n).val : ℝ) / (M : ℝ) ≤ Int.fract (y n) := (div_le_iff₀ hM_pos).mpr (by linarith only [hlo])
        have h2 : Int.fract (y n) - ((q n).val : ℝ) / (M : ℝ) < 1 / (M : ℝ) := by
          rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hM_pos]; linarith only [hhi]
        rw [abs_of_nonneg (by linarith only [h1])]; exact h2.le
      have hpt : ∀ m ∈ S_grid,
          |fejerKernel N (y n - (m.val : ℝ) / (M : ℝ)) - fejerKernel N ((((q n).val : ℝ) - (m.val : ℝ)) / (M : ℝ))| ≤
            4 * Real.pi * (N : ℝ) ^ 2 / (M : ℝ) := by
        intro m _
        have hper : fejerKernel N (y n - (m.val : ℝ) / (M : ℝ)) =
            fejerKernel N (Int.fract (y n) - (m.val : ℝ) / (M : ℝ)) := by
          have hrew : y n - (m.val : ℝ) / (M : ℝ) = (Int.fract (y n) - (m.val : ℝ) / (M : ℝ)) + (⌊y n⌋ : ℤ) := by
            unfold Int.fract; ring
          rw [hrew, fejerKernel_add_int]
        rw [hper]
        have hlip := fejerKernel_lipschitz (show 1 ≤ N by omega)
          (Int.fract (y n) - (m.val : ℝ) / (M : ℝ)) ((((q n).val : ℝ) - (m.val : ℝ)) / (M : ℝ))
        have hsub : Int.fract (y n) - (m.val : ℝ) / (M : ℝ) - (((q n).val : ℝ) - (m.val : ℝ)) / (M : ℝ) =
            Int.fract (y n) - ((q n).val : ℝ) / (M : ℝ) := by rw [sub_div]; ring
        rw [hsub] at hlip
        have h1 := le_trans hlip (mul_le_mul_of_nonneg_left hdiff_q (by positivity))
        rwa [mul_one_div] at h1
      calc (1 / (M : ℝ)) * |∑ m ∈ S_grid, _|
          ≤ (1 / (M : ℝ)) * ∑ m ∈ S_grid, |fejerKernel N (y n - (m.val : ℝ) / (M : ℝ)) -
              fejerKernel N ((((q n).val : ℝ) - (m.val : ℝ)) / (M : ℝ))| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / (M : ℝ)) * ∑ _m ∈ S_grid, (4 * Real.pi * (N : ℝ) ^ 2 / (M : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
        _ = ((S_grid.card : ℝ) / (M : ℝ)) * (4 * Real.pi * (N : ℝ) ^ 2 / (M : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 1 * (4 * Real.pi * (N : ℝ) ^ 2 / (M : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [hSgrid_card, div_le_one hM_pos]; exact_mod_cast le_of_lt hs_lt
        _ ≤ 1 / (10 * (N : ℝ)) := by
            rw [one_mul, div_le_div_iff₀ hM_pos (by positivity)]
            linarith only [hM_ge, show 4 * Real.pi * (N : ℝ) ^ 2 * (10 * (N : ℝ)) = 40 * Real.pi * (N : ℝ) ^ 3 by ring]
    have hdisc_avg : (1 / (S.card : ℝ)) * (∑ n ∈ S, F_disc n) - (s : ℝ) / (M : ℝ) ≤ W_sum + 1 / (10 * (N : ℝ)) := by
      have hdiff : |(1 / (S.card : ℝ)) * (∑ n ∈ S, F (y n)) - (1 / (S.card : ℝ)) * (∑ n ∈ S, F_disc n)| ≤
          1 / (10 * (N : ℝ)) := by
        rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (S.card : ℝ))]
        calc (1 / (S.card : ℝ)) * |∑ n ∈ S, (F (y n) - F_disc n)|
            ≤ (1 / (S.card : ℝ)) * ∑ n ∈ S, |F (y n) - F_disc n| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ (1 / (S.card : ℝ)) * ∑ _n ∈ S, (1 / (10 * (N : ℝ))) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hdisc_err) (by positivity)
          _ = 1 / (10 * (N : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hSpos.ne']
      linarith only [hFourier, (abs_le.mp hdiff).1]
    -- 3. Exact discrete shift identity via `Fin M` reindexing + `quant_cyclic_arc_iff`!
    have hgrid1 : (1 / (M : ℝ)) * ∑ k : Fin M, fejerKernel N ((k.val : ℝ) / (M : ℝ)) = 1 := by
      have hg := fejerKernel_grid_avg_eq_one (show 1 ≤ N by omega) hNM 0
      rw [Fin.sum_univ_eq_sum_range (fun k => fejerKernel N ((k : ℝ) / (M : ℝ))) M]
      have hneg_eq : ∑ k ∈ Finset.range M, fejerKernel N (0 - (k : ℝ) / (M : ℝ)) =
          ∑ k ∈ Finset.range M, fejerKernel N ((k : ℝ) / (M : ℝ)) := by
        refine Finset.sum_bij (fun k _ => (M - k) % M)
          (fun k _ => Finset.mem_range.mpr (Nat.mod_lt _ hM_posN)) ?_ ?_ ?_
        · intro k₁ hk₁ k₂ hk₂ heq
          have h1 := Finset.mem_range.mp hk₁; have h2 := Finset.mem_range.mp hk₂
          by_cases z1 : k₁ = 0 <;> by_cases z2 : k₂ = 0
          · omega
          · rw [z1, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
          · rw [z2, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
        · intro j hj
          have hj' := Finset.mem_range.mp hj
          refine ⟨(M - j) % M, Finset.mem_range.mpr (Nat.mod_lt _ hM_posN), ?_⟩
          by_cases z : j = 0
          · subst z; simp
          · have hm1 : (M - j) % M = M - j := Nat.mod_eq_of_lt (by omega)
            rw [hm1, show M - (M - j) = j by omega, Nat.mod_eq_of_lt hj']
        · intro k hk
          have hk' := Finset.mem_range.mp hk
          by_cases z : k = 0
          · subst z; simp
          · rw [Nat.mod_eq_of_lt (by omega), Nat.cast_sub (le_of_lt hk'), sub_div, div_self hM_pos.ne']
            have hrew : 0 - (k : ℝ) / (M : ℝ) = (1 - (k : ℝ) / (M : ℝ)) + ((-1 : ℤ) : ℝ) := by push_cast; ring
            rw [hrew, fejerKernel_add_int]
      rwa [hneg_eq] at hg
    have hshift_id : (1 / (S.card : ℝ)) * (∑ n ∈ S, F_disc n) - (s : ℝ) / (M : ℝ) =
        (1 / (M : ℝ)) * ∑ k : Fin M, fejerKernel N ((k.val : ℝ) / (M : ℝ)) *
          (arcFreq S y (((r₀ + k.val) % M : ℕ) / (M : ℝ)) ((s : ℝ) / (M : ℝ)) - (s : ℝ) / (M : ℝ)) := by
      have hF_rew : ∀ n : ℕ, F_disc n = (1 / (M : ℝ)) * ∑ k : Fin M,
          fejerKernel N ((k.val : ℝ) / (M : ℝ)) *
            (if Int.fract (y n - (((r₀ + k.val) % M : ℕ) : ℝ) / (M : ℝ)) < (s : ℝ) / (M : ℝ) then (1 : ℝ) else 0) := by
        intro n
        dsimp only [F_disc]; congr 1
        have hite_rew : ∑ k : Fin M, fejerKernel N ((k.val : ℝ) / (M : ℝ)) *
            (if Int.fract (y n - (((r₀ + k.val) % M : ℕ) : ℝ) / (M : ℝ)) < (s : ℝ) / (M : ℝ) then (1 : ℝ) else 0) =
            ∑ k : Fin M, if Int.fract (y n - (((r₀ + k.val) % M : ℕ) : ℝ) / (M : ℝ)) < (s : ℝ) / (M : ℝ)
              then fejerKernel N ((k.val : ℝ) / (M : ℝ)) else 0 :=
          Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
        rw [hite_rew, ← Finset.sum_filter]
        refine Finset.sum_bij (fun m _ => ⟨((q n).val + M - m.val) % M, Nat.mod_lt _ hM_posN⟩) ?_ ?_ ?_ ?_
        · intro m hm
          have hms : (m.val + M - r₀) % M < s := (Finset.mem_filter.mp hm).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [← quant_cyclic_arc_iff (Nat.mod_lt _ hM_posN) hs_lt (y n)]
          have hmod_eq : ((q n).val + M - (r₀ + ((q n).val + M - m.val) % M) % M) % M = (m.val + M - r₀) % M := by
            have : NeZero M := ⟨hM_posN.ne'⟩
            have h1 : ((((q n).val + M - (r₀ + ((q n).val + M - m.val) % M) % M) % M : ℕ) : ZMod M) =
                (((q n).val + M - (r₀ + ((q n).val + M - m.val) % M) % M : ℕ) : ZMod M) := by
              rw [ZMod.natCast_mod]
            have h2 : (((m.val + M - r₀) % M : ℕ) : ZMod M) = (((m.val + M - r₀ : ℕ) : ZMod M)) := by
              rw [ZMod.natCast_mod]
            have hmle1 : (r₀ + ((q n).val + M - m.val) % M) % M ≤ (q n).val + M :=
              le_trans (le_of_lt (Nat.mod_lt _ hM_posN)) (Nat.le_add_left M _)
            have hmle2 : r₀ ≤ m.val + M := le_trans (le_of_lt hr₀_lt) (Nat.le_add_left M _)
            have hmle3 : m.val ≤ (q n).val + M := le_trans (le_of_lt m.isLt) (Nat.le_add_left M _)
            have hZ : ((((q n).val + M - (r₀ + ((q n).val + M - m.val) % M) % M) % M : ℕ) : ZMod M) =
                (((m.val + M - r₀) % M : ℕ) : ZMod M) := by
              have hMZ : (M : ZMod M) = 0 := ZMod.natCast_self M
              rw [h1, h2, Nat.cast_sub hmle1, Nat.cast_sub hmle2, ZMod.natCast_mod,
                  Nat.cast_add r₀ _, ZMod.natCast_mod, Nat.cast_sub hmle3,
                  Nat.cast_add (q n).val M, Nat.cast_add m.val M, hMZ]
              ring
            simpa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hM_posN)] using congrArg ZMod.val hZ
          rwa [hmod_eq]
        · intro m₁ _ m₂ _ heq
          have hv : ((q n).val + M - m₁.val) % M = ((q n).val + M - m₂.val) % M := congrArg Fin.val heq
          have : NeZero M := ⟨hM_posN.ne'⟩
          have hZ : ((m₁.val : ℕ) : ZMod M) = ((m₂.val : ℕ) : ZMod M) := by
            have h1 : ((((q n).val + M - m₁.val) % M : ℕ) : ZMod M) =
                ((((q n).val + M - m₂.val) % M : ℕ) : ZMod M) := by rw [hv]
            rw [ZMod.natCast_mod, ZMod.natCast_mod,
                Nat.cast_sub (le_trans (le_of_lt m₁.isLt) (Nat.le_add_left M _)),
                Nat.cast_sub (le_trans (le_of_lt m₂.isLt) (Nat.le_add_left M _))] at h1
            linear_combination -h1
          exact Fin.ext (by simpa [ZMod.val_natCast_of_lt m₁.isLt, ZMod.val_natCast_of_lt m₂.isLt] using congrArg ZMod.val hZ)
        · intro k hk
          have hk' : ((q n).val + M - (r₀ + k.val) % M) % M < s :=
            (quant_cyclic_arc_iff (Nat.mod_lt _ hM_posN) hs_lt (y n)).mpr (Finset.mem_filter.mp hk).2
          set m_val := ((q n).val + M - k.val) % M
          have hm_lt : m_val < M := Nat.mod_lt _ hM_posN
          have : NeZero M := ⟨hM_posN.ne'⟩
          have hMZ : (M : ZMod M) = 0 := ZMod.natCast_self M
          have hm_Z : ((m_val : ℕ) : ZMod M) = ((q n).val : ZMod M) - (k.val : ZMod M) := by
            dsimp only [m_val]
            rw [ZMod.natCast_mod, Nat.cast_sub (le_trans (le_of_lt k.isLt) (Nat.le_add_left M _)),
                Nat.cast_add (q n).val M, hMZ]
            ring
          have hmod1 : (m_val + M - r₀) % M = ((q n).val + M - (r₀ + k.val) % M) % M := by
            have hZ : (((m_val + M - r₀) % M : ℕ) : ZMod M) =
                ((((q n).val + M - (r₀ + k.val) % M) % M : ℕ) : ZMod M) := by
              rw [ZMod.natCast_mod, ZMod.natCast_mod,
                  Nat.cast_sub (le_trans (le_of_lt hr₀_lt) (Nat.le_add_left M _)),
                  Nat.cast_sub (le_trans (le_of_lt (Nat.mod_lt _ hM_posN)) (Nat.le_add_left M _)),
                  ZMod.natCast_mod, Nat.cast_add m_val M, Nat.cast_add (q n).val M,
                  Nat.cast_add r₀ k.val, hMZ, hm_Z]
              ring
            simpa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hM_posN)] using congrArg ZMod.val hZ
          have hmod2 : ((q n).val + M - m_val) % M = k.val := by
            have hZ : ((((q n).val + M - m_val) % M : ℕ) : ZMod M) = (k.val : ZMod M) := by
              rw [ZMod.natCast_mod, Nat.cast_sub (le_trans (le_of_lt hm_lt) (Nat.le_add_left M _)),
                  Nat.cast_add (q n).val M, hMZ, hm_Z]
              ring
            simpa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hM_posN), ZMod.val_natCast_of_lt k.isLt] using congrArg ZMod.val hZ
          exact ⟨⟨m_val, hm_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hmod1]⟩, Fin.ext hmod2⟩
        · intro m _
          by_cases hle : m.val ≤ (q n).val
          · have hmod : ((q n).val + M - m.val) % M = (q n).val - m.val := by
              rw [show (q n).val + M - m.val = ((q n).val - m.val) + M by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            simp only [hmod, Nat.cast_sub hle]
          · push Not at hle
            have hmod : ((q n).val + M - m.val) % M = (q n).val + M - m.val := Nat.mod_eq_of_lt (by omega)
            simp only [hmod]
            have hcast : (((q n).val + M - m.val : ℕ) : ℝ) / (M : ℝ) =
                ((((q n).val : ℝ) - (m.val : ℝ)) / (M : ℝ)) + ((1 : ℤ) : ℝ) := by
              rw [Nat.cast_sub (by omega : m.val ≤ (q n).val + M), Nat.cast_add]
              push_cast; field_simp [hM_pos.ne']; ring
            rw [hcast, fejerKernel_add_int]
      calc (1 / (S.card : ℝ)) * (∑ n ∈ S, F_disc n) - (s : ℝ) / (M : ℝ)
          = (1 / (S.card : ℝ)) * (∑ n ∈ S, (1 / (M : ℝ)) * ∑ k : Fin M,
              fejerKernel N ((k.val : ℝ) / (M : ℝ)) *
                (if Int.fract (y n - (((r₀ + k.val) % M : ℕ) : ℝ) / (M : ℝ)) < (s : ℝ) / (M : ℝ) then (1 : ℝ) else 0)) -
            ((1 / (M : ℝ)) * ∑ k : Fin M, fejerKernel N ((k.val : ℝ) / (M : ℝ))) * ((s : ℝ) / (M : ℝ)) := by
            rw [hgrid1, one_mul, Finset.sum_congr rfl fun n _ => hF_rew n]
        _ = (1 / (M : ℝ)) * ∑ k : Fin M, fejerKernel N ((k.val : ℝ) / (M : ℝ)) *
              (arcFreq S y (((r₀ + k.val) % M : ℕ) / (M : ℝ)) ((s : ℝ) / (M : ℝ)) - (s : ℝ) / (M : ℝ)) := by
            rw [← Finset.mul_sum, Finset.sum_comm,
                mul_left_comm (1 / (S.card : ℝ)) (1 / (M : ℝ)), mul_assoc (1 / (M : ℝ)),
                ← mul_sub]
            congr 1
            rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / (S.card : ℝ)) (fejerKernel N ((k.val : ℝ) / (M : ℝ))),
                mul_assoc, ← mul_sub]
            congr 1
            unfold arcFreq
            rw [Finset.sum_boole, one_div_mul_eq_div]
    -- 4. Split `Fin M` into `Near` and `Far` and solve!
    set Far : Finset (Fin M) := Finset.univ.filter
      (fun k => η < (k.val : ℝ) / (M : ℝ) ∧ (k.val : ℝ) / (M : ℝ) < 1 - η)
    set Near : Finset (Fin M) := Finset.univ.filter
      (fun k => ¬ (η < (k.val : ℝ) / (M : ℝ) ∧ (k.val : ℝ) / (M : ℝ) < 1 - η))
    set τ : ℝ := (1 / (M : ℝ)) * ∑ k ∈ Far, fejerKernel N ((k.val : ℝ) / (M : ℝ))
    have hτ_le : τ ≤ 1 / 6 := fejerKernel_far_tail_le_one_sixth hN24
    have hτ_nn : 0 ≤ τ := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => fejerKernel_nonneg _ _)
    have hNear_wt : (1 / (M : ℝ)) * ∑ k ∈ Near, fejerKernel N ((k.val : ℝ) / (M : ℝ)) = 1 - τ := by
      have hsp := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin M))
        (fun k => η < (k.val : ℝ) / (M : ℝ) ∧ (k.val : ℝ) / (M : ℝ) < 1 - η)
        (fun k => fejerKernel N ((k.val : ℝ) / (M : ℝ)))
      change (∑ k ∈ Far, _) + (∑ k ∈ Near, _) = _ at hsp
      have hmul := congrArg ((1 / (M : ℝ)) * ·) hsp
      rw [mul_add, hgrid1] at hmul
      linarith only [hmul]
    -- On `Near`, every arc `inArc ((r₀ + k) % M / M) (s / M)` contains `inArc a L`!
    have hNear_ge : ∀ k ∈ Near, arcFreq S y a L ≤
        arcFreq S y (((r₀ + k.val) % M : ℕ) / (M : ℝ)) ((s : ℝ) / (M : ℝ)) := by
      intro k hk
      unfold arcFreq
      refine div_le_div_of_nonneg_right ?_ hSpos.le
      have hsub : S.filter (fun n => Int.fract (y n - a) < L) ⊆
          S.filter (fun n => Int.fract (y n - (((r₀ + k.val) % M : ℕ) : ℝ) / (M : ℝ)) < (s : ℝ) / (M : ℝ)) := by
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnS, hnL⟩
        refine Finset.mem_filter.mpr ⟨hnS, ?_⟩
        have hnot_far := (Finset.mem_filter.mp hk).2
        have hnear_or : (k.val : ℝ) / (M : ℝ) ≤ η ∨ 1 - η ≤ (k.val : ℝ) / (M : ℝ) := by
          by_contra hcon; push Not at hcon; exact hnot_far hcon
        set ε₀ : ℝ := a' - (r₀ : ℝ) / (M : ℝ)
        have hε₀_nn : 0 ≤ ε₀ := by
          dsimp only [ε₀]; rw [sub_nonneg, div_le_iff₀ hM_pos]
          have := Nat.floor_le (mul_nonneg hM_pos.le (Int.fract_nonneg (a - η)))
          linarith only [this]
        have hε₀_lt : ε₀ < 1 / (M : ℝ) := by
          dsimp only [ε₀]; rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hM_pos]
          have := Nat.lt_floor_add_one ((M : ℝ) * a')
          linarith only [this]
        set t_k : ℝ := if (k.val : ℝ) / (M : ℝ) ≤ η then (k.val : ℝ) / (M : ℝ) else (k.val : ℝ) / (M : ℝ) - 1
        have htk_lo : -η ≤ t_k := by
          dsimp only [t_k]; split_ifs with hle
          · have : (0 : ℝ) ≤ (k.val : ℝ) / (M : ℝ) := by positivity
            linarith only [this, hηpos]
          · rcases hnear_or with h1 | h2
            · exact absurd h1 hle
            · linarith only [h2]
        have htk_hi : t_k ≤ η := by
          dsimp only [t_k]; split_ifs with hle
          · exact hle
          · have hlt1 : (k.val : ℝ) / (M : ℝ) < 1 := (div_lt_one hM_pos).mpr (by exact_mod_cast k.isLt)
            linarith only [hlt1, hηpos]
        set q_rk : ℕ := (r₀ + k.val) / M
        have hshift_mod : ∃ mZ : ℤ,
            (y n - (((r₀ + k.val) % M : ℕ) : ℝ) / (M : ℝ)) =
              (Int.fract (y n - a) + (η - t_k + ε₀)) + (mZ : ℝ) := by
          have hqM : ((((r₀ + k.val) % M : ℕ) : ℝ)) / (M : ℝ) =
              ((r₀ : ℝ) + (k.val : ℝ)) / (M : ℝ) - (q_rk : ℝ) := by
            have hdm : M * q_rk + (r₀ + k.val) % M = r₀ + k.val := Nat.div_add_mod _ _
            have hR : (M : ℝ) * (q_rk : ℝ) + (((r₀ + k.val) % M : ℕ) : ℝ) =
                (r₀ : ℝ) + (k.val : ℝ) := by exact_mod_cast hdm
            field_simp [hM_pos.ne']; linarith only [hR]
          have htk_Z : ∃ jZ : ℤ, (k.val : ℝ) / (M : ℝ) = t_k + (jZ : ℝ) := by
            dsimp only [t_k]; split_ifs
            · exact ⟨0, by simp⟩
            · exact ⟨1, by push_cast; ring⟩
          rcases htk_Z with ⟨jZ, hjZ⟩
          refine ⟨⌊y n - a⌋ + ⌊a - η⌋ + (q_rk : ℤ) - jZ, ?_⟩
          rw [hqM, add_div, hjZ]
          dsimp only [ε₀, a', Int.fract]
          simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast]; ring
        rcases hshift_mod with ⟨mZ, hmZ⟩
        rw [hmZ, Int.fract_add_intCast]
        have hval_nn : 0 ≤ Int.fract (y n - a) + (η - t_k + ε₀) := by
          linarith only [Int.fract_nonneg (y n - a), htk_hi, hε₀_nn]
        have hval_lt_s : Int.fract (y n - a) + (η - t_k + ε₀) < (s : ℝ) / (M : ℝ) := by
          have h12M : 1 / (M : ℝ) ≤ 2 / (M : ℝ) := div_le_div_of_nonneg_right (by norm_num) hM_pos.le
          linarith only [hnL, htk_lo, hε₀_lt, hs_lo, h12M]
        have hval_lt1 : Int.fract (y n - a) + (η - t_k + ε₀) < 1 :=
          lt_trans hval_lt_s ((div_lt_one hM_pos).mpr (by exact_mod_cast hs_lt))
        rwa [Int.fract_eq_self.mpr ⟨hval_nn, hval_lt1⟩]
      exact_mod_cast Finset.card_le_card hsub
    -- Lower bound the `Near` and `Far` sums!
    have hNear_sum : (1 - τ) * ((arcFreq S y a L - L) - (2 * η + 3 / (M : ℝ))) ≤
        (1 / (M : ℝ)) * ∑ k ∈ Near, fejerKernel N ((k.val : ℝ) / (M : ℝ)) *
          (arcFreq S y (((r₀ + k.val) % M : ℕ) / (M : ℝ)) ((s : ℝ) / (M : ℝ)) - (s : ℝ) / (M : ℝ)) := by
      rw [← hNear_wt, mul_assoc, Finset.sum_mul]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_) (by positivity)
      refine mul_le_mul_of_nonneg_left ?_ (fejerKernel_nonneg _ _)
      linarith only [hNear_ge k hk, hs_hi]
    have hFar_sum : -(τ * cyclicDiscrepancy S y) ≤
        (1 / (M : ℝ)) * ∑ k ∈ Far, fejerKernel N ((k.val : ℝ) / (M : ℝ)) *
          (arcFreq S y (((r₀ + k.val) % M : ℕ) / (M : ℝ)) ((s : ℝ) / (M : ℝ)) - (s : ℝ) / (M : ℝ)) := by
      have hrew : -(τ * cyclicDiscrepancy S y) =
          (1 / (M : ℝ)) * ∑ k ∈ Far, fejerKernel N ((k.val : ℝ) / (M : ℝ)) * (-cyclicDiscrepancy S y) := by
        dsimp only [τ]; rw [← Finset.sum_mul]; ring
      rw [hrew]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
      refine mul_le_mul_of_nonneg_left ?_ (fejerKernel_nonneg _ _)
      have habs := abs_arcFreq_sub_le_cyclicDiscrepancy S y
        (a := (((r₀ + k.val) % M : ℕ) : ℝ) / (M : ℝ)) (L := (s : ℝ) / (M : ℝ))
        (by positivity) (by rw [div_le_one hM_pos]; exact_mod_cast le_of_lt hs_lt)
      exact (abs_le.mp habs).1
    have hsp_tot : (1 / (M : ℝ)) * ∑ k : Fin M, fejerKernel N ((k.val : ℝ) / (M : ℝ)) *
          (arcFreq S y (((r₀ + k.val) % M : ℕ) / (M : ℝ)) ((s : ℝ) / (M : ℝ)) - (s : ℝ) / (M : ℝ)) =
        ((1 / (M : ℝ)) * ∑ k ∈ Far, fejerKernel N ((k.val : ℝ) / (M : ℝ)) *
          (arcFreq S y (((r₀ + k.val) % M : ℕ) / (M : ℝ)) ((s : ℝ) / (M : ℝ)) - (s : ℝ) / (M : ℝ))) +
        ((1 / (M : ℝ)) * ∑ k ∈ Near, fejerKernel N ((k.val : ℝ) / (M : ℝ)) *
          (arcFreq S y (((r₀ + k.val) % M : ℕ) / (M : ℝ)) ((s : ℝ) / (M : ℝ)) - (s : ℝ) / (M : ℝ))) := by
      rw [← mul_add]
      congr 1
      exact (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin M)) _ _).symm
    have hcomb : (1 - τ) * ((arcFreq S y a L - L) - (2 * η + 3 / (M : ℝ))) - τ * cyclicDiscrepancy S y ≤
        W_sum + 1 / (10 * (N : ℝ)) := by
      linarith only [hdisc_avg, hshift_id, hsp_tot, hNear_sum, hFar_sum]
    have h3M_le : 3 / (M : ℝ) ≤ 1 / (10 * (N : ℝ)) := by
      rw [div_le_div_iff₀ hM_pos (by positivity)]
      have hpi : (3 : ℝ) < Real.pi := by linarith only [Real.pi_gt_d2]
      have hNsq : (24 : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by nlinarith only [hN24R]
      have hNcu : (N : ℝ) ≤ (N : ℝ) ^ 3 := by nlinarith only [hN24R, hNsq]
      nlinarith only [hM_ge, hpi, hNcu, hNpos]
    have h1mτ_ge : (5 / 6 : ℝ) ≤ 1 - τ := by linarith only [hτ_le]
    have h1mτ_le1 : 1 - τ ≤ 1 := by linarith only [hτ_nn]
    have herr_nn : 0 ≤ 2 * η + 3 / (M : ℝ) := by positivity
    have h1mτ_err : (1 - τ) * (2 * η + 3 / (M : ℝ)) ≤ 2 * η + 3 / (M : ℝ) := by
      have := mul_le_mul_of_nonneg_right h1mτ_le1 herr_nn; linarith only [this]
    have hτD : τ * cyclicDiscrepancy S y ≤ (1 / 6 : ℝ) * cyclicDiscrepancy S y :=
      mul_le_mul_of_nonneg_right hτ_le hD_nn
    have h2η_eq : 2 * η = 12 / (N : ℝ) := by dsimp only [η]; ring
    have hA_le_rhs : (1 - τ) * (arcFreq S y a L - L) ≤
        W_sum + 13 / (N : ℝ) + (1 / 6 : ℝ) * cyclicDiscrepancy S y := by
      have h10 : 1 / (10 * (N : ℝ)) + 1 / (10 * (N : ℝ)) ≤ 1 / (N : ℝ) := by
        rw [← add_div, div_le_div_iff₀ (by positivity) hNpos]; linarith only [hNpos]
      have h121 : 12 / (N : ℝ) + 1 / (N : ℝ) = 13 / (N : ℝ) := by ring
      have hdist : (1 - τ) * ((arcFreq S y a L - L) - (2 * η + 3 / (M : ℝ))) =
          (1 - τ) * (arcFreq S y a L - L) - (1 - τ) * (2 * η + 3 / (M : ℝ)) := by ring
      linarith only [hcomb, hdist, h1mτ_err, hτD, h3M_le, h2η_eq, h10, h121]
    by_cases hA_pos : 0 ≤ arcFreq S y a L - L
    · have h56 : (5 / 6 : ℝ) * (arcFreq S y a L - L) ≤ (1 - τ) * (arcFreq S y a L - L) :=
        mul_le_mul_of_nonneg_right h1mτ_ge hA_pos
      have h13 : (6 / 5 : ℝ) * (13 / (N : ℝ)) ≤ 18 / (N : ℝ) := by
        have hrew : (6 / 5 : ℝ) * (13 / (N : ℝ)) = (78 / 5 : ℝ) / (N : ℝ) := by ring
        rw [hrew]; exact div_le_div_of_nonneg_right (by norm_num) hNpos.le
      linarith only [h56, hA_le_rhs, h13]
    · push Not at hA_pos
      have h18 : (0 : ℝ) ≤ 18 / (N : ℝ) := by positivity
      linarith only [hA_pos, hW_nn, h18, hD_nn]

/-- **Theorem 3.1 (True `O(1/N)` Zero-Integration Erdős–Turán Cyclic Discrepancy Inequality)**:
for EVERY nonempty `S : Finset ℕ`, `y : ℕ → ℝ`, and EVERY cutoff `N ≥ 1`,
`cyclicDiscrepancy S y ≤ 24 / N + 2 * ∑_{0 < |h| < N} ‖(1/|S|) ∑_{n ∈ S} e(h * y n)‖`. -/
theorem erdos_turan_cyclicDiscrepancy {S : Finset ℕ} (hS : S.Nonempty) (y : ℕ → ℝ)
    {N : ℕ} (hN : 1 ≤ N) :
    cyclicDiscrepancy S y ≤
      (24 : ℝ) / (N : ℝ) +
        2 * ∑ h ∈ (Finset.Ioo (-(N : ℤ)) (N : ℤ)).erase 0,
          ‖(((1 / (S.card : ℝ) : ℝ) : ℂ) * ∑ n ∈ S, eUnit ((h : ℝ) * y n))‖ := by
  set W_sum : ℝ := ∑ h ∈ (Finset.Ioo (-(N : ℤ)) (N : ℤ)).erase 0,
    ‖(((1 / (S.card : ℝ) : ℝ) : ℂ) * ∑ n ∈ S, eUnit ((h : ℝ) * y n))‖
  have hW_nn : 0 ≤ W_sum := Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases hN24 : 24 ≤ N
  · have hB_nn : 0 ≤ (6 / 5 : ℝ) * W_sum + 18 / (N : ℝ) + (1 / 5 : ℝ) * cyclicDiscrepancy S y := by
      have hD_nn := cyclicDiscrepancy_nonneg S y
      positivity
    have hD_le := cyclicDiscrepancy_le_of_arcFreq_sub_le hS y hB_nn
      (fun a L hL0 hL1 => erdos_turan_arc_upper hS y hN24 hL0 hL1)
    have h45 : (4 / 5 : ℝ) * cyclicDiscrepancy S y ≤ (6 / 5 : ℝ) * W_sum + 18 / (N : ℝ) := by
      linarith only [hD_le]
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have h225 : (45 / 2 : ℝ) / (N : ℝ) ≤ 24 / (N : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) hNpos.le
    linarith only [h45, hW_nn, h225, show (5 / 4 : ℝ) * (18 / (N : ℝ)) = (45 / 2 : ℝ) / (N : ℝ) by ring]
  · push Not at hN24
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have h1_le : (1 : ℝ) ≤ 24 / (N : ℝ) := by
      rw [le_div_iff₀ hNpos, one_mul]; exact_mod_cast (show N ≤ 24 by omega)
    linarith only [cyclicDiscrepancy_le_one S y, h1_le, hW_nn]

/-- **Corollary 3.2(a) — Unconditional `κ = 7.39` Diophantine Lower Bound on `‖h log₃ 2‖`**:
extracted from `record_pnt_rhin_log2_log3_739`. -/
theorem distToInt_logBase3_two_lower_739 :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ h : ℤ, h ≠ 0 →
        c₀ * ((|h| : ℝ)) ^ (-(739 / 100 : ℝ)) ≤ distToInt ((h : ℝ) * logBase 3 2) := by
  obtain ⟨c_r, hc_r_pos, hrhin⟩ := record_pnt_rhin_log2_log3_739
  have hlog2_pos : 0 < Real.log 2 := log_two_pos_ebl
  have hlog3_pos : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  set c₀ : ℝ := min (c_r / Real.log 3) (Real.log 2 / Real.log 3)
  refine ⟨c₀, lt_min (div_pos hc_r_pos hlog3_pos) (div_pos hlog2_pos hlog3_pos), fun h hh => ?_⟩
  set S : ℕ := h.natAbs
  have hS1 : 1 ≤ S := Int.natAbs_pos.mpr hh
  have hSR : (S : ℝ) = |(h : ℝ)| := by
    dsimp only [S]; rw [show (h.natAbs : ℝ) = ((h.natAbs : ℤ) : ℝ) by rfl, Int.natCast_natAbs, Int.cast_abs]
  have hdist_eq : distToInt ((h : ℝ) * logBase 3 2) = distToInt ((S : ℝ) * logBase 3 2) := by
    rcases le_or_gt 0 h with hge | hlt
    · have : (h : ℝ) = (S : ℝ) := by rw [hSR, abs_of_nonneg (by exact_mod_cast hge)]
      rw [this]
    · have : (h : ℝ) = -(S : ℝ) := by
        have habs : |(h : ℝ)| = -(h : ℝ) := abs_of_neg (by exact_mod_cast hlt)
        linarith only [hSR, habs]
      rw [this, neg_mul, distToInt_neg]
  rw [hdist_eq, ← hSR]
  have hbound_int : ∀ j : ℤ, c₀ * (S : ℝ) ^ (-(739 / 100 : ℝ)) ≤ |(S : ℝ) * logBase 3 2 - (j : ℝ)| := by
    intro j
    have hlog23_lt1 : logBase 3 2 < 1 := by
      unfold logBase; rw [Nat.cast_ofNat, div_lt_one hlog3_pos]; exact Real.log_lt_log (by norm_num) (by norm_num)
    have hpow_le1 : (S : ℝ) ^ (-(739 / 100 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hS1) (by norm_num)
    by_cases hj : 1 ≤ j
    · by_cases hjS : j ≤ (S : ℤ)
      · set k : ℕ := j.toNat
        have hk1 : 1 ≤ k := by omega
        have hk_le_S : k ≤ S := by omega
        have hkZ : (k : ℝ) = (j : ℝ) := by
          have : (k : ℤ) = j := Int.toNat_of_nonneg (by omega)
          exact_mod_cast this
        have hr := hrhin k S hk1 hS1
        have hpow_mono : (S : ℝ) ^ (-(739 / 100 : ℝ)) ≤ (k : ℝ) ^ (-(739 / 100 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hk1) (by exact_mod_cast hk_le_S) (by norm_num)
        have hrew : |(S : ℝ) * logBase 3 2 - (j : ℝ)| =
            |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| / Real.log 3 := by
          unfold logBase; rw [Nat.cast_ofNat, ← hkZ]
          rw [show (S : ℝ) * (Real.log 2 / Real.log 3) - (k : ℝ) =
              ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) / Real.log 3 by field_simp [hlog3_pos.ne']]
          rw [abs_div, abs_of_pos hlog3_pos]
        rw [hrew]
        calc c₀ * (S : ℝ) ^ (-(739 / 100 : ℝ))
            ≤ (c_r / Real.log 3) * (k : ℝ) ^ (-(739 / 100 : ℝ)) :=
              mul_le_mul (min_le_left _ _) hpow_mono (by positivity) (by positivity)
          _ = (c_r * (k : ℝ) ^ (-(739 / 100 : ℝ))) / Real.log 3 := by ring
          _ ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| / Real.log 3 :=
              div_le_div_of_nonneg_right hr hlog3_pos.le
      · push Not at hjS
        have hj_ge : (S : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (show (S : ℤ) + 1 ≤ j by omega)
        have hSlog_lt : (S : ℝ) * logBase 3 2 < (S : ℝ) := by
          have := mul_lt_mul_of_pos_left hlog23_lt1 (by exact_mod_cast hS1 : (0 : ℝ) < (S : ℝ))
          linarith only [this]
        have habs_ge1 : (1 : ℝ) ≤ |(S : ℝ) * logBase 3 2 - (j : ℝ)| := by
          rw [abs_of_neg (by linarith only [hj_ge, hSlog_lt])]; linarith only [hj_ge, hSlog_lt]
        have hc₀_le1 : c₀ ≤ 1 := le_trans (min_le_right _ _)
          (show Real.log 2 / Real.log 3 ≤ 1 by unfold logBase at hlog23_lt1; rw [Nat.cast_ofNat] at hlog23_lt1; exact hlog23_lt1.le)
        calc c₀ * (S : ℝ) ^ (-(739 / 100 : ℝ)) ≤ 1 * 1 :=
              mul_le_mul hc₀_le1 hpow_le1 (by positivity) zero_le_one
          _ ≤ |(S : ℝ) * logBase 3 2 - (j : ℝ)| := by linarith only [habs_ge1]
    · push Not at hj
      have hj0 : (j : ℝ) ≤ 0 := by exact_mod_cast (show j ≤ 0 by omega)
      have hSlog_ge : Real.log 2 / Real.log 3 ≤ (S : ℝ) * logBase 3 2 := by
        unfold logBase; rw [Nat.cast_ofNat]
        have := mul_le_mul_of_nonneg_right (by exact_mod_cast hS1 : (1 : ℝ) ≤ (S : ℝ)) (div_nonneg hlog2_pos.le hlog3_pos.le)
        linarith only [this]
      have habs_ge : Real.log 2 / Real.log 3 ≤ |(S : ℝ) * logBase 3 2 - (j : ℝ)| := by
        rw [abs_of_nonneg (by linarith only [hSlog_ge, hj0, div_pos hlog2_pos hlog3_pos])]
        linarith only [hSlog_ge, hj0]
      calc c₀ * (S : ℝ) ^ (-(739 / 100 : ℝ)) ≤ (Real.log 2 / Real.log 3) * 1 :=
            mul_le_mul (min_le_right _ _) hpow_le1 (by positivity) (by positivity)
        _ ≤ |(S : ℝ) * logBase 3 2 - (j : ℝ)| := by linarith only [habs_ge]
  unfold distToInt
  refine le_min ?_ ?_
  · have h1 := hbound_int ⌊(S : ℝ) * logBase 3 2⌋
    rwa [show Int.fract ((S : ℝ) * logBase 3 2) = |(S : ℝ) * logBase 3 2 - (⌊(S : ℝ) * logBase 3 2⌋ : ℝ)| from
      (abs_of_nonneg (Int.fract_nonneg _)).symm]
  · have h2 := hbound_int (⌊(S : ℝ) * logBase 3 2⌋ + 1)
    have hrew : 1 - Int.fract ((S : ℝ) * logBase 3 2) =
        |(S : ℝ) * logBase 3 2 - ((⌊(S : ℝ) * logBase 3 2⌋ + 1 : ℤ) : ℝ)| := by
      have hneg : (S : ℝ) * logBase 3 2 - ((⌊(S : ℝ) * logBase 3 2⌋ + 1 : ℤ) : ℝ) < 0 := by
        push_cast; linarith only [Int.fract_lt_one ((S : ℝ) * logBase 3 2), show Int.fract ((S : ℝ) * logBase 3 2) =
          (S : ℝ) * logBase 3 2 - (⌊(S : ℝ) * logBase 3 2⌋ : ℝ) from rfl]
      rw [abs_of_neg hneg]; unfold Int.fract; push_cast; ring
    rwa [hrew]

/-- **Corollary 3.2(b) — Unconditional `κ = 7.39` Diophantine Lower Bound on `‖h log₂ 3‖`**
(used in §4 for quantitative base-`2` Compressed-Collatz Benford discrepancy!). -/
theorem distToInt_logBase2_three_lower_739 :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ h : ℤ, h ≠ 0 →
        c₀ * ((|h| : ℝ)) ^ (-(739 / 100 : ℝ)) ≤ distToInt ((h : ℝ) * logBase 2 3) := by
  obtain ⟨c_r, hc_r_pos, hrhin⟩ := record_pnt_rhin_log2_log3_739
  have hlog2_pos : 0 < Real.log 2 := log_two_pos_ebl
  have hlog3_pos : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  set c₀ : ℝ := min (c_r / Real.log 2) (Real.log 3 / Real.log 2)
  refine ⟨c₀, lt_min (div_pos hc_r_pos hlog2_pos) (div_pos hlog3_pos hlog2_pos), fun h hh => ?_⟩
  set k : ℕ := h.natAbs
  have hk1 : 1 ≤ k := Int.natAbs_pos.mpr hh
  have hkR : (k : ℝ) = |(h : ℝ)| := by
    dsimp only [k]; rw [show (h.natAbs : ℝ) = ((h.natAbs : ℤ) : ℝ) by rfl, Int.natCast_natAbs, Int.cast_abs]
  have hdist_eq : distToInt ((h : ℝ) * logBase 2 3) = distToInt ((k : ℝ) * logBase 2 3) := by
    rcases le_or_gt 0 h with hge | hlt
    · have : (h : ℝ) = (k : ℝ) := by rw [hkR, abs_of_nonneg (by exact_mod_cast hge)]
      rw [this]
    · have : (h : ℝ) = -(k : ℝ) := by
        have habs : |(h : ℝ)| = -(h : ℝ) := abs_of_neg (by exact_mod_cast hlt)
        linarith only [hkR, habs]
      rw [this, neg_mul, distToInt_neg]
  rw [hdist_eq, ← hkR]
  have hbound_int : ∀ j : ℤ, c₀ * (k : ℝ) ^ (-(739 / 100 : ℝ)) ≤ |(k : ℝ) * logBase 2 3 - (j : ℝ)| := by
    intro j
    have hpow_le1 : (k : ℝ) ^ (-(739 / 100 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hk1) (by norm_num)
    by_cases hj : 1 ≤ j
    · set S : ℕ := j.toNat
      have hS1 : 1 ≤ S := by omega
      have hSZ : (S : ℝ) = (j : ℝ) := by
        have : (S : ℤ) = j := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      have hr := hrhin k S hk1 hS1
      have hrew : |(k : ℝ) * logBase 2 3 - (j : ℝ)| =
          |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| / Real.log 2 := by
        unfold logBase; rw [Nat.cast_ofNat, ← hSZ, abs_sub_comm]
        rw [show (S : ℝ) - (k : ℝ) * (Real.log 3 / Real.log 2) =
            ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) / Real.log 2 by field_simp [hlog2_pos.ne']]
        rw [abs_div, abs_of_pos hlog2_pos]
      rw [hrew]
      calc c₀ * (k : ℝ) ^ (-(739 / 100 : ℝ))
          ≤ (c_r / Real.log 2) * (k : ℝ) ^ (-(739 / 100 : ℝ)) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ = (c_r * (k : ℝ) ^ (-(739 / 100 : ℝ))) / Real.log 2 := by ring
        _ ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| / Real.log 2 :=
            div_le_div_of_nonneg_right hr hlog2_pos.le
    · push Not at hj
      have hj0 : (j : ℝ) ≤ 0 := by exact_mod_cast (show j ≤ 0 by omega)
      have hklog_ge : Real.log 3 / Real.log 2 ≤ (k : ℝ) * logBase 2 3 := by
        unfold logBase; rw [Nat.cast_ofNat]
        have := mul_le_mul_of_nonneg_right (by exact_mod_cast hk1 : (1 : ℝ) ≤ (k : ℝ)) (div_nonneg hlog3_pos.le hlog2_pos.le)
        linarith only [this]
      have habs_ge : Real.log 3 / Real.log 2 ≤ |(k : ℝ) * logBase 2 3 - (j : ℝ)| := by
        rw [abs_of_nonneg (by linarith only [hklog_ge, hj0, div_pos hlog3_pos hlog2_pos])]
        linarith only [hklog_ge, hj0]
      calc c₀ * (k : ℝ) ^ (-(739 / 100 : ℝ)) ≤ (Real.log 3 / Real.log 2) * 1 :=
            mul_le_mul (min_le_right _ _) hpow_le1 (by positivity) (by positivity)
        _ ≤ |(k : ℝ) * logBase 2 3 - (j : ℝ)| := by linarith only [habs_ge]
  unfold distToInt
  refine le_min ?_ ?_
  · have h1 := hbound_int ⌊(k : ℝ) * logBase 2 3⌋
    rwa [show Int.fract ((k : ℝ) * logBase 2 3) = |(k : ℝ) * logBase 2 3 - (⌊(k : ℝ) * logBase 2 3⌋ : ℝ)| from
      (abs_of_nonneg (Int.fract_nonneg _)).symm]
  · have h2 := hbound_int (⌊(k : ℝ) * logBase 2 3⌋ + 1)
    have hrew : 1 - Int.fract ((k : ℝ) * logBase 2 3) =
        |(k : ℝ) * logBase 2 3 - ((⌊(k : ℝ) * logBase 2 3⌋ + 1 : ℤ) : ℝ)| := by
      have hneg : (k : ℝ) * logBase 2 3 - ((⌊(k : ℝ) * logBase 2 3⌋ + 1 : ℤ) : ℝ) < 0 := by
        push_cast; linarith only [Int.fract_lt_one ((k : ℝ) * logBase 2 3), show Int.fract ((k : ℝ) * logBase 2 3) =
          (k : ℝ) * logBase 2 3 - (⌊(k : ℝ) * logBase 2 3⌋ : ℝ) from rfl]
      rw [abs_of_neg hneg]; unfold Int.fract; push_cast; ring
    rwa [hrew]

/-- **Unified `κ = 7.39` Quantitative Discrepancy Engine (`O((log X)^{-1/16})`)**:
given ANY family `S`, `y` whose nonzero Weyl averages satisfy
`‖W_h‖ ≤ exp(-c_exp * m * distToInt(h * θ)^2) + C_w * (|h| + 1) / log X` with
`distToInt(h * θ) ≥ c₀ * |h|^{-739/100}` and `c_lo * log X ≤ m`, the cyclic discrepancy obeys
`cyclicDiscrepancy S y ≤ max (Real.exp 2) (48 + 4 * K_exp + 16 * C_w) * (Real.log X)^(-1/16)`! -/
private theorem cyclicDiscrepancy_le_rpow_inv16_of_weyl {c_exp c₀ c_lo C_w K_exp : ℝ}
    (hc_exp : 0 < c_exp) (hc₀ : 0 < c₀) (_hc_lo : 0 < c_lo) (hCw : 0 < C_w) (hK_exp : 0 < K_exp)
    (θ : ℝ) (hdioph : ∀ h : ℤ, h ≠ 0 → c₀ * (|h| : ℝ) ^ (-(739 / 100 : ℝ)) ≤ distToInt ((h : ℝ) * θ))
    (hexp : ∀ x : ℝ, 0 < x → Real.exp (-(c_exp * c_lo * c₀ ^ 2) * x) ≤ K_exp * x ^ (-((2 : ℕ) : ℝ)))
    {X m : ℕ} (hX2 : 2 ≤ X) (hm_lo : c_lo * Real.log (X : ℝ) ≤ (m : ℝ))
    {S : Finset ℕ} (hS : S.Nonempty) (y : ℕ → ℝ)
    (hweyl : ∀ h : ℤ, h ≠ 0 →
      ‖(((1 / (S.card : ℝ) : ℝ) : ℂ) * ∑ n ∈ S, eUnit ((h : ℝ) * y n))‖ ≤
        Real.exp (-c_exp * (m : ℝ) * distToInt ((h : ℝ) * θ) ^ 2) +
          C_w * ((|h| : ℝ) + 1) / Real.log (X : ℝ)) :
    cyclicDiscrepancy S y ≤
      (max (Real.exp 2) (48 + 4 * K_exp + 16 * C_w)) * (Real.log (X : ℝ)) ^ (-(1 / 16 : ℝ)) := by
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  set K : ℝ := max (Real.exp 2) (48 + 4 * K_exp + 16 * C_w)
  by_cases hlog_ge : (2 : ℝ) ^ (16 : ℕ) ≤ Real.log (X : ℝ)
  · have hlog_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by linarith only [hlog_ge, show (1 : ℝ) ≤ (2 : ℝ) ^ (16 : ℕ) by norm_num]
    set L16 : ℝ := (Real.log (X : ℝ)) ^ (1 / 16 : ℝ)
    have hL16_ge2 : 2 ≤ L16 := by
      have h1 := Real.rpow_le_rpow (by positivity) hlog_ge (by norm_num : (0 : ℝ) ≤ 1 / 16)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          show ((16 : ℕ) : ℝ) * (1 / 16 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
      exact h1
    set N : ℕ := ⌊L16⌋₊
    have hN1 : 1 ≤ N := Nat.le_floor (by push_cast; linarith only [hL16_ge2])
    have hN_le : (N : ℝ) ≤ L16 := Nat.floor_le (by linarith only [hL16_ge2])
    have hN_ge : L16 / 2 ≤ (N : ℝ) := by have := Nat.lt_floor_add_one L16; linarith only [this, hL16_ge2]
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have het := erdos_turan_cyclicDiscrepancy hS y hN1
    have hT1 : (24 : ℝ) / (N : ℝ) ≤ 48 * (Real.log (X : ℝ)) ^ (-(1 / 16 : ℝ)) := by
      rw [Real.rpow_neg hlogX_pos.le, ← div_eq_mul_inv, div_le_div_iff₀ hN_pos (by linarith only [hL16_ge2])]
      linarith only [hN_ge]
    set H0 := (Finset.Ioo (-(N : ℤ)) (N : ℤ)).erase 0
    have hcardL : (H0.card : ℝ) ≤ 2 * L16 := by
      have hsub : H0.card ≤ 2 * N := le_trans (Finset.card_le_card (Finset.erase_subset _ _))
        (by rw [Int.card_Ioo]; omega)
      have hR : (H0.card : ℝ) ≤ 2 * (N : ℝ) := by
        have := Nat.cast_le (α := ℝ).mpr hsub; rwa [Nat.cast_mul, Nat.cast_ofNat] at this
      linarith only [hR, hN_le]
    have hpt_exp : ∀ h ∈ H0,
        Real.exp (-c_exp * (m : ℝ) * distToInt ((h : ℝ) * θ) ^ 2) ≤
          K_exp * (Real.log (X : ℝ)) ^ (-(122 / 800 : ℝ)) := by
      intro h hh
      have hh_ne : h ≠ 0 := (Finset.mem_erase.mp hh).1
      have hhb := Finset.mem_Ioo.mp (Finset.mem_erase.mp hh).2
      have habs_le : (|h| : ℝ) ≤ L16 := le_trans (by exact_mod_cast abs_le.mpr ⟨hhb.1.le, hhb.2.le⟩) hN_le
      have habs_pos : (0 : ℝ) < (|h| : ℝ) := abs_pos.mpr (Int.cast_ne_zero.mpr hh_ne)
      have hd_ge : c₀ * L16 ^ (-(739 / 100 : ℝ)) ≤ distToInt ((h : ℝ) * θ) :=
        le_trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos habs_pos habs_le (by norm_num)) hc₀.le) (hdioph h hh_ne)
      have hd_sq : c₀ ^ 2 * (Real.log (X : ℝ)) ^ (-(1478 / 1600 : ℝ)) ≤ distToInt ((h : ℝ) * θ) ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hd_ge 2
        rw [mul_pow, ← Real.rpow_natCast (L16 ^ _) 2, ← Real.rpow_mul (by linarith only [hL16_ge2]),
            ← Real.rpow_mul hlogX_pos.le] at hsq
        rwa [show (1 / 16 : ℝ) * (-(739 / 100 : ℝ) * ((2 : ℕ) : ℝ)) = -(1478 / 1600 : ℝ) by norm_num] at hsq
      have hprod : (Real.log (X : ℝ)) * (Real.log (X : ℝ)) ^ (-(1478 / 1600 : ℝ)) =
          (Real.log (X : ℝ)) ^ (61 / 800 : ℝ) := by
        have h1 : Real.log (X : ℝ) = (Real.log (X : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
        conv_lhs => arg 1; rw [h1]
        rw [← Real.rpow_add hlogX_pos]; congr 1; norm_num
      have harg_ge : (c_exp * c_lo * c₀ ^ 2) * (Real.log (X : ℝ)) ^ (61 / 800 : ℝ) ≤
          c_exp * (m : ℝ) * distToInt ((h : ℝ) * θ) ^ 2 := by
        calc (c_exp * c_lo * c₀ ^ 2) * (Real.log (X : ℝ)) ^ (61 / 800 : ℝ)
            = c_exp * (c_lo * Real.log (X : ℝ)) * (c₀ ^ 2 * (Real.log (X : ℝ)) ^ (-(1478 / 1600 : ℝ))) := by
              rw [← hprod]; ring
          _ ≤ c_exp * (m : ℝ) * distToInt ((h : ℝ) * θ) ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hm_lo hc_exp.le) hd_sq (by positivity) (by positivity)
      have h1 : Real.exp (-c_exp * (m : ℝ) * distToInt ((h : ℝ) * θ) ^ 2) ≤
          Real.exp (-(c_exp * c_lo * c₀ ^ 2) * (Real.log (X : ℝ)) ^ (61 / 800 : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith only [harg_ge])
      have h2 := hexp ((Real.log (X : ℝ)) ^ (61 / 800 : ℝ)) (Real.rpow_pos_of_pos hlogX_pos _)
      rw [← Real.rpow_mul hlogX_pos.le,
          show (61 / 800 : ℝ) * -((2 : ℕ) : ℝ) = -(122 / 800 : ℝ) by norm_num] at h2
      exact le_trans h1 h2
    have hsum_exp : 2 * ∑ h ∈ H0, Real.exp (-c_exp * (m : ℝ) * distToInt ((h : ℝ) * θ) ^ 2) ≤
        4 * K_exp * (Real.log (X : ℝ)) ^ (-(1 / 16 : ℝ)) := by
      calc _ ≤ 2 * ((H0.card : ℝ) * (K_exp * (Real.log (X : ℝ)) ^ (-(122 / 800 : ℝ)))) := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]; exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt_exp) (by norm_num)
        _ ≤ 2 * ((2 * L16) * (K_exp * (Real.log (X : ℝ)) ^ (-(122 / 800 : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcardL (by positivity)) (by norm_num)
        _ = 4 * K_exp * ((Real.log (X : ℝ)) ^ (1 / 16 : ℝ) * (Real.log (X : ℝ)) ^ (-(122 / 800 : ℝ))) := by ring
        _ = 4 * K_exp * (Real.log (X : ℝ)) ^ (-(72 / 800 : ℝ)) := by rw [← Real.rpow_add hlogX_pos]; congr 2; norm_num
        _ ≤ 4 * K_exp * (Real.log (X : ℝ)) ^ (-(1 / 16 : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by norm_num)) (by positivity)
    have hsum_w : 2 * ∑ h ∈ H0, (C_w * ((|h| : ℝ) + 1) / Real.log (X : ℝ)) ≤
        16 * C_w * (Real.log (X : ℝ)) ^ (-(1 / 16 : ℝ)) := by
      have hpt_w : ∀ h ∈ H0, C_w * ((|h| : ℝ) + 1) / Real.log (X : ℝ) ≤ 2 * C_w * L16 / Real.log (X : ℝ) := by
        intro h hh
        have hhb := Finset.mem_Ioo.mp (Finset.mem_erase.mp hh).2
        have habs_le : (|h| : ℝ) ≤ L16 := le_trans (by exact_mod_cast abs_le.mpr ⟨hhb.1.le, hhb.2.le⟩) hN_le
        exact div_le_div_of_nonneg_right (by nlinarith only [habs_le, hL16_ge2, hCw]) hlogX_pos.le
      calc _ ≤ 2 * ((H0.card : ℝ) * (2 * C_w * L16 / Real.log (X : ℝ))) := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]; exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt_w) (by norm_num)
        _ ≤ 2 * ((2 * L16) * (2 * C_w * L16 / Real.log (X : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcardL (by positivity)) (by norm_num)
        _ = 8 * C_w * ((L16 * L16) / Real.log (X : ℝ)) := by ring
        _ = 8 * C_w * (Real.log (X : ℝ)) ^ (-(7 / 8 : ℝ)) := by
            dsimp only [L16]
            rw [← Real.rpow_add hlogX_pos, div_eq_mul_inv, ← Real.rpow_neg_one (Real.log (X : ℝ)),
                ← Real.rpow_add hlogX_pos]; congr 2; norm_num
        _ ≤ 16 * C_w * (Real.log (X : ℝ)) ^ (-(1 / 16 : ℝ)) := by
            have hrp := Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by norm_num : -(7 / 8 : ℝ) ≤ -(1 / 16 : ℝ))
            have h1 := mul_le_mul_of_nonneg_left hrp (by positivity : 0 ≤ 8 * C_w)
            have hnn : 0 ≤ 8 * C_w * (Real.log (X : ℝ)) ^ (-(1 / 16 : ℝ)) := by positivity
            linarith only [h1, hnn]
    have hW_tot : 2 * ∑ h ∈ H0, ‖(((1 / (S.card : ℝ) : ℝ) : ℂ) * ∑ n ∈ S, eUnit ((h : ℝ) * y n))‖ ≤
        (4 * K_exp + 16 * C_w) * (Real.log (X : ℝ)) ^ (-(1 / 16 : ℝ)) := by
      have h1 := Finset.sum_le_sum (s := H0) fun h hh => hweyl h (Finset.mem_erase.mp hh).1
      rw [Finset.sum_add_distrib] at h1
      linarith only [h1, hsum_exp, hsum_w]
    have hK_mul := mul_le_mul_of_nonneg_right (show 48 + 4 * K_exp + 16 * C_w ≤ K from le_max_right _ _)
      (show 0 ≤ (Real.log (X : ℝ)) ^ (-(1 / 16 : ℝ)) by positivity)
    linarith only [het, hT1, hW_tot, hK_mul]
  · push Not at hlog_ge
    have hpow : (Real.log (X : ℝ)) ^ (1 / 16 : ℝ) ≤ 2 := by
      have h1 := Real.rpow_le_rpow hlogX_pos.le hlog_ge.le (by norm_num : (0 : ℝ) ≤ 1 / 16)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          show ((16 : ℕ) : ℝ) * (1 / 16 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
      exact h1
    have hK_ge2 : (2 : ℝ) ≤ K := le_trans (by linarith only [Real.add_one_le_exp (2 : ℝ)]) (le_max_left _ _)
    have h1_le : (1 : ℝ) ≤ K * (Real.log (X : ℝ)) ^ (-(1 / 16 : ℝ)) := by
      rw [Real.rpow_neg hlogX_pos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hlogX_pos _)]
      exact le_trans hpow hK_ge2
    linarith only [cyclicDiscrepancy_le_one S y, h1_le]

/-- **Theorem 3.3(a) — Unconditional Quantitative Base-`3` Syracuse Ensemble Mantissa Discrepancy
(`O((log X)^{-1/16})`) via `κ = 7.39`** (on `oddIcc X`):
for EVERY `0 < c_lo ≤ c_hi < 1 / log(4/3)`, there exists `K > 0` such that for ALL `X ≥ 2`,
`c_lo * log X ≤ m ≤ ⌊c_hi * log X⌋₊`, and EVERY `[α, β) ⊆ [0, 1]`,
`|probOddIcc X (mantissa 3 (syracuseIter m n) ∈ [α, β)) - (β - α)| ≤ K * (log X)^(-1/16)`! -/
theorem syracuse_ensemble_base3_mantissa_quant_odd_Icc {c_lo c_hi : ℝ}
    (hlo : 0 < c_lo) (hhi : c_hi < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X m : ℕ}, 2 ≤ X → c_lo * Real.log (X : ℝ) ≤ (m : ℝ) → m ≤ ⌊c_hi * Real.log (X : ℝ)⌋₊ →
        ∀ {α β : ℝ}, 0 ≤ α → α < β → β ≤ 1 →
          |probOddIcc X (fun n => α ≤ mantissa 3 (syracuseIter m n) ∧
            mantissa 3 (syracuseIter m n) < β) - (β - α)| ≤
            K * (Real.log (X : ℝ)) ^ (-(1 / 16 : ℝ)) := by
  by_cases hle_c : c_lo ≤ c_hi
  · have hc_hi_pos : 0 < c_hi := lt_of_lt_of_le hlo hle_c
    obtain ⟨C_w, hCw, hweyl⟩ := syracuse_ensemble_weyl_odd_Icc_quant (b := 3) (by decide) hc_hi_pos hhi
    obtain ⟨c₀, hc₀, hdioph⟩ := distToInt_logBase3_two_lower_739
    obtain ⟨K_exp, hK_exp_pos, hexp⟩ :=
      exp_neg_mul_le_rpow_neg_ebl 2 (c := (3 / 2 : ℝ) * c_lo * c₀ ^ 2) (by positivity)
    set K : ℝ := max (Real.exp 2) (48 + 4 * K_exp + 16 * C_w)
    refine ⟨K, lt_of_lt_of_le (Real.exp_pos 2) (le_max_left _ _), fun {X m} hX2 hm_lo hm_hi {α β} hα0 hαβ hβ1 => ?_⟩
    have hS : (oddIcc X).Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by decide⟩⟩
    have hdisc := cyclicDiscrepancy_le_rpow_inv16_of_weyl (c_exp := 3 / 2) (by norm_num) hc₀ hlo hCw
      hK_exp_pos (logBase 3 2) hdioph hexp hX2 hm_lo hS
      (fun n => logBase 3 (syracuseIter m n : ℝ))
      (fun h hh => le_trans (hweyl hX2 hm_hi h hh) (add_le_add (norm_geomCharInf_pow_le_exp 3 h m) le_rfl))
    have hge := cyclicDiscrepancy_ge_interval (oddIcc X) (fun n => logBase 3 (syracuseIter m n : ℝ)) hα0 hαβ hβ1
    have hce : (@Finset.filter _ (fun n => α ≤ mantissa 3 (syracuseIter m n) ∧ mantissa 3 (syracuseIter m n) < β)
        (Classical.decPred _) (oddIcc X)).card =
        ((oddIcc X).filter (fun n => α ≤ Int.fract (logBase 3 (syracuseIter m n : ℝ)) ∧
          Int.fract (logBase 3 (syracuseIter m n : ℝ)) < β)).card :=
      filter_card_eq_of_iff (oddIcc X) fun _ _ => Iff.rfl
    unfold probOddIcc; rw [hce]
    exact le_trans hge hdisc
  · push Not at hle_c
    refine ⟨1, one_pos, fun {X m} hX2 hm_lo hm_hi => ?_⟩
    exfalso
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    by_cases h0 : 0 ≤ c_hi
    · have h1 : (m : ℝ) ≤ c_hi * Real.log (X : ℝ) :=
        le_trans (Nat.cast_le.mpr hm_hi) (Nat.floor_le (mul_nonneg h0 hlogX_pos.le))
      have : c_hi * Real.log (X : ℝ) < c_lo * Real.log (X : ℝ) := mul_lt_mul_of_pos_right hle_c hlogX_pos
      linarith only [hm_lo, h1, this]
    · push Not at h0
      have hfl0 : ⌊c_hi * Real.log (X : ℝ)⌋₊ = 0 :=
        Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h0.le hlogX_pos.le)
      have hm0 : m = 0 := by rw [hfl0] at hm_hi; omega
      subst hm0; simp only [Nat.cast_zero] at hm_lo
      linarith only [hm_lo, mul_pos hlo hlogX_pos]

/-- **Theorem 3.3(b) — Unconditional Quantitative Base-`3` Syracuse Ensemble Mantissa Discrepancy
on `Finset.Icc 1 X` (`O((log X)^{-1/16})`) via `κ = 7.39`**. -/
theorem syracuse_ensemble_base3_mantissa_quant {c_lo c_hi : ℝ}
    (hlo : 0 < c_lo) (hhi : c_hi < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X m : ℕ}, 2 ≤ X → c_lo * Real.log (X : ℝ) ≤ (m : ℝ) → m ≤ ⌊c_hi * Real.log (X : ℝ)⌋₊ →
        ∀ {α β : ℝ}, 0 ≤ α → α < β → β ≤ 1 →
          |probIcc X (fun n => α ≤ mantissa 3 (syracuseIter m (stripTwos n)) ∧
            mantissa 3 (syracuseIter m (stripTwos n)) < β) - (β - α)| ≤
            K * (Real.log (X : ℝ)) ^ (-(1 / 16 : ℝ)) := by
  by_cases hle_c : c_lo ≤ c_hi
  · have hc_hi_pos : 0 < c_hi := lt_of_lt_of_le hlo hle_c
    obtain ⟨C_w, hCw, hweyl⟩ := syracuse_ensemble_weyl_Icc_quant (b := 3) (by decide) hc_hi_pos hhi
    obtain ⟨c₀, hc₀, hdioph⟩ := distToInt_logBase3_two_lower_739
    obtain ⟨K_exp, hK_exp_pos, hexp⟩ :=
      exp_neg_mul_le_rpow_neg_ebl 2 (c := (3 / 2 : ℝ) * c_lo * c₀ ^ 2) (by positivity)
    set K : ℝ := max (Real.exp 2) (48 + 4 * K_exp + 16 * C_w)
    refine ⟨K, lt_of_lt_of_le (Real.exp_pos 2) (le_max_left _ _), fun {X m} hX2 hm_lo hm_hi {α β} hα0 hαβ hβ1 => ?_⟩
    have hS : (Finset.Icc 1 X).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    have hdisc := cyclicDiscrepancy_le_rpow_inv16_of_weyl (c_exp := 3 / 2) (by norm_num) hc₀ hlo hCw
      hK_exp_pos (logBase 3 2) hdioph hexp hX2 hm_lo hS
      (fun n => logBase 3 (syracuseIter m (stripTwos n) : ℝ))
      (fun h hh => le_trans (hweyl hX2 hm_hi h hh) (add_le_add (norm_geomCharInf_pow_le_exp 3 h m) le_rfl))
    have hge := cyclicDiscrepancy_ge_interval (Finset.Icc 1 X)
      (fun n => logBase 3 (syracuseIter m (stripTwos n) : ℝ)) hα0 hαβ hβ1
    have hce : (@Finset.filter _ (fun n => α ≤ mantissa 3 (syracuseIter m (stripTwos n)) ∧
        mantissa 3 (syracuseIter m (stripTwos n)) < β) (Classical.decPred _) (Finset.Icc 1 X)).card =
        ((Finset.Icc 1 X).filter (fun n => α ≤ Int.fract (logBase 3 (syracuseIter m (stripTwos n) : ℝ)) ∧
          Int.fract (logBase 3 (syracuseIter m (stripTwos n) : ℝ)) < β)).card :=
      filter_card_eq_of_iff (Finset.Icc 1 X) fun _ _ => Iff.rfl
    unfold probIcc; rw [hce]
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at hge
    exact le_trans hge hdisc
  · push Not at hle_c
    refine ⟨1, one_pos, fun {X m} hX2 hm_lo hm_hi => ?_⟩
    exfalso
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    by_cases h0 : 0 ≤ c_hi
    · have h1 : (m : ℝ) ≤ c_hi * Real.log (X : ℝ) :=
        le_trans (Nat.cast_le.mpr hm_hi) (Nat.floor_le (mul_nonneg h0 hlogX_pos.le))
      have : c_hi * Real.log (X : ℝ) < c_lo * Real.log (X : ℝ) := mul_lt_mul_of_pos_right hle_c hlogX_pos
      linarith only [hm_lo, h1, this]
    · push Not at h0
      have hfl0 : ⌊c_hi * Real.log (X : ℝ)⌋₊ = 0 :=
        Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h0.le hlogX_pos.le)
      have hm0 : m = 0 := by rw [hfl0] at hm_hi; omega
      subst hm0; simp only [Nat.cast_zero] at hm_lo
      linarith only [hm_lo, mul_pos hlo hlogX_pos]

/-- **Theorem 3.4 — Unconditional Quantitative Base-`3` Syracuse Ensemble Benford's Law
(`O((log X)^{-1/16})` and `O((log X)^{-1/17})`) via `κ = 7.39`** (for every `d ∈ {1, 2}`). -/
theorem syracuse_ensemble_base3_benford_quant_inv16 {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d < 3)
    {c_lo c_hi : ℝ} (hlo : 0 < c_lo) (hhi : c_hi < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X m : ℕ}, 2 ≤ X → c_lo * Real.log (X : ℝ) ≤ (m : ℝ) → m ≤ ⌊c_hi * Real.log (X : ℝ)⌋₊ →
        |probIcc X (fun n => leadingDigit 3 (syracuseIter m (stripTwos n)) = d) -
          logBase 3 (((d + 1 : ℕ) : ℝ) / (d : ℝ))| ≤ K * (Real.log (X : ℝ)) ^ (-(1 / 16 : ℝ)) := by
  obtain ⟨K, hK, hq⟩ := syracuse_ensemble_base3_mantissa_quant hlo hhi
  refine ⟨K, hK, fun {X m} hX2 hm_lo hm_hi => ?_⟩
  have hlog3 : 0 < Real.log ((3 : ℕ) : ℝ) := log_base_pos (by decide)
  set α : ℝ := logBase 3 (d : ℝ)
  set β : ℝ := logBase 3 ((d + 1 : ℕ) : ℝ)
  have hα0 : 0 ≤ α := div_nonneg (Real.log_nonneg (by exact_mod_cast hd1)) hlog3.le
  have hαβ : α < β := div_lt_div_of_pos_right (Real.log_lt_log (by positivity) (by push_cast; linarith)) hlog3
  have hβ1 : β ≤ 1 := by
    dsimp only [β, logBase]; rw [div_le_one hlog3]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hd3)
  have hba : β - α = logBase 3 (((d + 1 : ℕ) : ℝ) / (d : ℝ)) := by
    dsimp only [α, β, logBase]; rw [Real.log_div (by positivity) (by positivity), sub_div]
  have hres := hq hX2 hm_lo hm_hi hα0 hαβ hβ1
  rw [hba] at hres
  have hce : (@Finset.filter _ (fun n => leadingDigit 3 (syracuseIter m (stripTwos n)) = d)
      (Classical.decPred _) (Finset.Icc 1 X)).card =
      (@Finset.filter _ (fun n => α ≤ mantissa 3 (syracuseIter m (stripTwos n)) ∧
        mantissa 3 (syracuseIter m (stripTwos n)) < β) (Classical.decPred _) (Finset.Icc 1 X)).card :=
    filter_card_eq_of_iff (Finset.Icc 1 X) fun n hn => by
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      exact leadingDigit_eq_iff_mantissa_mem (by decide) hd1
        (syracuseIter_pos_of_odd (Nat.odd_iff.mpr (stripTwos_mod_two (by omega))))
  unfold probIcc at hres ⊢
  rwa [hce]

/-- `O((log X)^{-1/17})` quantitative base-`3` Syracuse ensemble Benford's law (`d ∈ {1, 2}`). -/
theorem syracuse_ensemble_base3_benford_quant {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d < 3)
    {c_lo c_hi : ℝ} (hlo : 0 < c_lo) (hhi : c_hi < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X m : ℕ}, 3 ≤ X → c_lo * Real.log (X : ℝ) ≤ (m : ℝ) → m ≤ ⌊c_hi * Real.log (X : ℝ)⌋₊ →
        |probIcc X (fun n => leadingDigit 3 (syracuseIter m (stripTwos n)) = d) -
          logBase 3 (((d + 1 : ℕ) : ℝ) / (d : ℝ))| ≤ K * (Real.log (X : ℝ)) ^ (-(1 / 17 : ℝ)) := by
  obtain ⟨K, hK, hq⟩ := syracuse_ensemble_base3_benford_quant_inv16 hd1 hd3 hlo hhi
  refine ⟨K, hK, fun {X m} hX3 hm_lo hm_hi => ?_⟩
  have hlog_ge1 : 1 ≤ Real.log (X : ℝ) := by
    have h3e : Real.exp 1 < (3 : ℝ) := by linarith only [Real.exp_one_lt_d9]
    have h3X : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
    have := Real.log_le_log (Real.exp_pos 1) (le_trans h3e.le h3X)
    rwa [Real.log_exp] at this
  have hpow : (Real.log (X : ℝ)) ^ (-(1 / 16 : ℝ)) ≤ (Real.log (X : ℝ)) ^ (-(1 / 17 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by norm_num)
  exact le_trans (hq (by omega) hm_lo hm_hi) (mul_le_mul_of_nonneg_left hpow hK.le)

theorem syracuse_ensemble_base3_benford_quant_odd_Icc {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d < 3)
    {c_lo c_hi : ℝ} (hlo : 0 < c_lo) (hhi : c_hi < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X m : ℕ}, 3 ≤ X → c_lo * Real.log (X : ℝ) ≤ (m : ℝ) → m ≤ ⌊c_hi * Real.log (X : ℝ)⌋₊ →
        |probOddIcc X (fun n => leadingDigit 3 (syracuseIter m n) = d) -
          logBase 3 (((d + 1 : ℕ) : ℝ) / (d : ℝ))| ≤ K * (Real.log (X : ℝ)) ^ (-(1 / 17 : ℝ)) := by
  obtain ⟨K, hK, hq⟩ := syracuse_ensemble_base3_mantissa_quant_odd_Icc hlo hhi
  refine ⟨K, hK, fun {X m} hX3 hm_lo hm_hi => ?_⟩
  have hlog3 : 0 < Real.log ((3 : ℕ) : ℝ) := log_base_pos (by decide)
  set α : ℝ := logBase 3 (d : ℝ)
  set β : ℝ := logBase 3 ((d + 1 : ℕ) : ℝ)
  have hα0 : 0 ≤ α := div_nonneg (Real.log_nonneg (by exact_mod_cast hd1)) hlog3.le
  have hαβ : α < β := div_lt_div_of_pos_right (Real.log_lt_log (by positivity) (by push_cast; linarith)) hlog3
  have hβ1 : β ≤ 1 := by
    dsimp only [β, logBase]; rw [div_le_one hlog3]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hd3)
  have hba : β - α = logBase 3 (((d + 1 : ℕ) : ℝ) / (d : ℝ)) := by
    dsimp only [α, β, logBase]; rw [Real.log_div (by positivity) (by positivity), sub_div]
  have hres := hq (by omega) hm_lo hm_hi hα0 hαβ hβ1
  rw [hba] at hres
  have hce : (@Finset.filter _ (fun n => leadingDigit 3 (syracuseIter m n) = d)
      (Classical.decPred _) (oddIcc X)).card =
      (@Finset.filter _ (fun n => α ≤ mantissa 3 (syracuseIter m n) ∧
        mantissa 3 (syracuseIter m n) < β) (Classical.decPred _) (oddIcc X)).card :=
    filter_card_eq_of_iff (oddIcc X) fun n hn =>
      leadingDigit_eq_iff_mantissa_mem (by decide) hd1 (syracuseIter_pos_of_odd (Finset.mem_filter.mp hn).2)
  have hlog_ge1 : 1 ≤ Real.log (X : ℝ) := by
    have h3e : Real.exp 1 < (3 : ℝ) := by linarith only [Real.exp_one_lt_d9]
    have h3X : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
    have := Real.log_le_log (Real.exp_pos 1) (le_trans h3e.le h3X)
    rwa [Real.log_exp] at this
  have hpow : (Real.log (X : ℝ)) ^ (-(1 / 16 : ℝ)) ≤ (Real.log (X : ℝ)) ^ (-(1 / 17 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by norm_num)
  unfold probOddIcc at hres ⊢
  rw [hce]
  exact le_trans hres (mul_le_mul_of_nonneg_left hpow hK.le)

end QuantitativeBase3Discrepancy



/-!
## 4. Compressed-Collatz Ensemble Strong Benford's Law (`∀ b ≠ 3^r`, `b = 10`, `b = 2` + `κ = 7.39` Rate)
-/

section CompressedCollatzEnsembleBenford

/-- Exact deterministic upper bound on the Terras affine constant `compConst m n`:
`compConst m n < 2^m * 3^(compOddCount m n)` for all `m, n : ℕ`. -/
theorem compConst_lt_pow_two_mul_pow_three (m n : ℕ) :
    compConst m n < 2 ^ m * 3 ^ compOddCount m n := by
  induction m generalizing n with
  | zero => simp [compConst, compOddCount]
  | succ m ih =>
    have hih := ih (compStep n)
    simp only [compConst, compOddCount]
    by_cases he : n % 2 = 0
    · simp only [he, ↓reduceIte, zero_add]
      calc 2 * compConst m (compStep n)
          < 2 * (2 ^ m * 3 ^ compOddCount m (compStep n)) := Nat.mul_lt_mul_of_pos_left hih (by decide)
        _ = 2 ^ (m + 1) * 3 ^ compOddCount m (compStep n) := by ring
    · simp only [he, ↓reduceIte]
      have h2pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      have h3pos : 0 < 3 ^ compOddCount m (compStep n) := pow_pos (by decide) _
      calc 3 ^ compOddCount m (compStep n) + 2 * compConst m (compStep n)
          < 3 ^ compOddCount m (compStep n) + 2 * (2 ^ m * 3 ^ compOddCount m (compStep n)) :=
            Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hih (by decide)) _
        _ = (1 + 2 * 2 ^ m) * 3 ^ compOddCount m (compStep n) := by ring
        _ ≤ (3 * 2 * 2 ^ m) * 3 ^ compOddCount m (compStep n) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = 2 ^ (m + 1) * 3 ^ (1 + compOddCount m (compStep n)) := by
            rw [pow_succ, pow_add, pow_one]; ring

/-- Deterministic lower bound `n ≤ 2^m * compIter m n` for every `m, n : ℕ`. -/
theorem compIter_ge_div_pow_two (m n : ℕ) : n ≤ 2 ^ m * compIter m n := by
  have haff : 2 ^ m * compIter m n = 3 ^ compOddCount m n * n + compConst m n := comp_affine m n
  have h3 : 1 ≤ 3 ^ compOddCount m n := Nat.one_le_pow _ 3 (by decide)
  nlinarith only [haff, h3]

/-- Deterministic logarithmic linearization of `compIter m n`:
`0 ≤ log(compIter m n) - (log n + compOddCount m n * log 3 - m * log 2) ≤ 2^m / n`. -/
theorem log_compIter_approx {m n : ℕ} (hn : 1 ≤ n) :
    0 ≤ Real.log (compIter m n : ℝ) -
        (Real.log (n : ℝ) + (compOddCount m n : ℝ) * Real.log 3 - (m : ℝ) * Real.log 2) ∧
    Real.log (compIter m n : ℝ) -
        (Real.log (n : ℝ) + (compOddCount m n : ℝ) * Real.log 3 - (m : ℝ) * Real.log 2) ≤
      (2 ^ m : ℝ) / (n : ℝ) := by
  set k : ℕ := compOddCount m n
  have haff : ((2 ^ m : ℕ) : ℝ) * (compIter m n : ℝ) =
      ((3 ^ k : ℕ) : ℝ) * (n : ℝ) + (compConst m n : ℝ) := by
    exact_mod_cast comp_affine m n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hci_pos : (0 : ℝ) < (compIter m n : ℝ) := by
    exact_mod_cast compIter_pos (show 0 < n by omega) m
  have h2m_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  have h3k_pos : (0 : ℝ) < ((3 ^ k : ℕ) : ℝ) := by positivity
  set u : ℝ := (compConst m n : ℝ) / (((3 ^ k : ℕ) : ℝ) * (n : ℝ))
  have hu_nn : 0 ≤ u := by dsimp only [u]; positivity
  have hu_le : u ≤ (2 ^ m : ℝ) / (n : ℝ) := by
    have hlt : (compConst m n : ℝ) ≤ (2 ^ m : ℝ) * (3 ^ k : ℝ) := by
      have h1 : (compConst m n : ℝ) ≤ ((2 ^ m * 3 ^ k : ℕ) : ℝ) :=
        by exact_mod_cast le_of_lt (compConst_lt_pow_two_mul_pow_three m n)
      push_cast at h1; exact h1
    dsimp only [u]
    rw [div_le_div_iff₀ (by positivity) hn_pos]
    push_cast
    nlinarith only [hlt, hn_pos]
  have hratio : (((2 ^ m : ℕ) : ℝ) * (compIter m n : ℝ)) / (((3 ^ k : ℕ) : ℝ) * (n : ℝ)) = 1 + u := by
    rw [haff, add_div, div_self (by positivity)]
  have hlog_eq : Real.log (1 + u) =
      Real.log (compIter m n : ℝ) - (Real.log (n : ℝ) + (k : ℝ) * Real.log 3 - (m : ℝ) * Real.log 2) := by
    rw [← hratio, Real.log_div (by positivity) (by positivity),
        Real.log_mul h2m_pos.ne' hci_pos.ne', Real.log_mul h3k_pos.ne' hn_pos.ne',
        Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [← hlog_eq]
  refine ⟨Real.log_nonneg (by linarith only [hu_nn]), ?_⟩
  have h1 := Real.log_le_sub_one_of_pos (by linarith only [hu_nn] : 0 < 1 + u)
  linarith only [h1, hu_le]

private theorem compOddCount_mod_pow_two (m n : ℕ) :
    compOddCount m (n % 2 ^ m) = compOddCount m n := by
  conv_rhs => rw [← Nat.mod_add_div n (2 ^ m)]
  exact (compOddCount_add_pow_two m (n % 2 ^ m) (n / 2 ^ m)).symm

/-- Exact binomial characteristic function over every complete `2^m`-block `Ioc (j * 2^m) ((j + 1) * 2^m)`:
`∑ n ∈ Ioc (j * 2^m) ((j + 1) * 2^m), z^(compOddCount m n) = (1 + z)^m`. -/
theorem comp_block_charfun_eq (j m : ℕ) (z : ℂ) :
    ∑ n ∈ Finset.Ioc (j * 2 ^ m) ((j + 1) * 2 ^ m), z ^ compOddCount m n = (1 + z) ^ m := by
  have h2m_pos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hbij : ∑ n ∈ Finset.Ioc (j * 2 ^ m) ((j + 1) * 2 ^ m), z ^ compOddCount m n =
      ∑ r : Fin (2 ^ m), z ^ compOddCount m r.1 := by
    refine Finset.sum_bij (fun n _ => ⟨n % 2 ^ m, Nat.mod_lt _ h2m_pos⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro n₁ hn₁ n₂ hn₂ heq
      have hmod : n₁ % 2 ^ m = n₂ % 2 ^ m := congrArg Fin.val heq
      rcases Finset.mem_Ioc.mp hn₁ with ⟨h1lo, h1hi⟩
      rcases Finset.mem_Ioc.mp hn₂ with ⟨h2lo, h2hi⟩
      have hdm1 := Nat.div_add_mod n₁ (2 ^ m)
      have hdm2 := Nat.div_add_mod n₂ (2 ^ m)
      have hlt1 := Nat.mod_lt n₁ h2m_pos
      have hlt2 := Nat.mod_lt n₂ h2m_pos
      by_cases h0 : n₁ % 2 ^ m = 0
      · have h0' : n₂ % 2 ^ m = 0 := by omega
        have hq1 : n₁ / 2 ^ m = j + 1 := by nlinarith only [hdm1, h0, h1lo, h1hi, h2m_pos]
        have hq2 : n₂ / 2 ^ m = j + 1 := by nlinarith only [hdm2, h0', h2lo, h2hi, h2m_pos]
        nlinarith only [hdm1, hdm2, h0, h0', hq1, hq2]
      · have hpos1 : 1 ≤ n₁ % 2 ^ m := by omega
        have hpos2 : 1 ≤ n₂ % 2 ^ m := by omega
        have hq1 : n₁ / 2 ^ m = j := by nlinarith only [hdm1, hpos1, hlt1, h1lo, h1hi, h2m_pos]
        have hq2 : n₂ / 2 ^ m = j := by nlinarith only [hdm2, hpos2, hlt2, h2lo, h2hi, h2m_pos]
        rw [hq1] at hdm1; rw [hq2] at hdm2; omega
    · intro r _
      by_cases hr0 : r.val = 0
      · refine ⟨(j + 1) * 2 ^ m, Finset.mem_Ioc.mpr ⟨by nlinarith only [h2m_pos], le_rfl⟩, ?_⟩
        exact Fin.ext (by dsimp only; rw [Nat.mul_mod_left, hr0])
      · refine ⟨j * 2 ^ m + r.val, Finset.mem_Ioc.mpr ⟨by omega, by nlinarith only [r.isLt]⟩, ?_⟩
        exact Fin.ext (by dsimp only; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.isLt])
    · intro n _
      dsimp only
      rw [compOddCount_mod_pow_two]
  rw [hbij]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin (2 ^ m))))
    (t := Finset.range (m + 1))
    (g := fun r : Fin (2 ^ m) => compOddCount m r.1)
    (fun r _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (compOddCount_le m r.1)))
    (fun r : Fin (2 ^ m) => z ^ compOddCount m r.1)
  rw [← hfib]
  have hterm : ∑ k ∈ Finset.range (m + 1),
      ∑ r ∈ (Finset.univ : Finset (Fin (2 ^ m))).filter (fun r => compOddCount m r.1 = k),
        z ^ compOddCount m r.1 =
      ∑ k ∈ Finset.range (m + 1), z ^ k * (1 : ℂ) ^ (m - k) * ((Nat.choose m k : ℕ) : ℂ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcongr : ∑ r ∈ (Finset.univ : Finset (Fin (2 ^ m))).filter (fun r => compOddCount m r.1 = k),
        z ^ compOddCount m r.1 =
        ∑ _r ∈ (Finset.univ : Finset (Fin (2 ^ m))).filter (fun r => compOddCount m r.1 = k), z ^ k :=
      Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_compOddCount_eq m k, one_pow, mul_one, mul_comm]
  rw [hterm, ← add_pow, add_comm]

theorem norm_half_one_add_eUnit_eq_abs_cos (x : ℝ) :
    ‖((1 : ℂ) + eUnit x) / 2‖ = |Real.cos (Real.pi * x)| := by
  have hsq : ‖((1 : ℂ) + eUnit x) / 2‖ ^ 2 = |Real.cos (Real.pi * x)| ^ 2 := by
    rw [norm_div, Complex.norm_ofNat, div_pow, Complex.sq_norm, Complex.normSq_apply, sq_abs]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, eUnit_re, eUnit_im, zero_add]
    have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * x)
    have h2 : Real.cos (2 * Real.pi * x) = 2 * Real.cos (Real.pi * x) ^ 2 - 1 := by
      have harg : 2 * Real.pi * x = 2 * (Real.pi * x) := by ring
      rw [harg, Real.cos_two_mul]
    nlinarith only [hcs, h2]
  have hnn1 : 0 ≤ ‖((1 : ℂ) + eUnit x) / 2‖ := norm_nonneg _
  have hnn2 : 0 ≤ |Real.cos (Real.pi * x)| := abs_nonneg _
  nlinarith only [hsq, hnn1, hnn2]

theorem abs_cos_pi_logBase_three_lt_one {b : ℕ} (hb : 2 ≤ b)
    (hnot : ¬ ∃ r : ℕ, b = 3 ^ r) {h : ℤ} (hh : h ≠ 0) :
    |Real.cos (Real.pi * ((h : ℝ) * logBase b 3))| < 1 := by
  set x : ℝ := (h : ℝ) * logBase b 3
  have hle1 : |Real.cos (Real.pi * x)| ≤ 1 := Real.abs_cos_le_one _
  refine lt_of_le_of_ne hle1 fun heq => ?_
  have hcos_sq : Real.cos (Real.pi * x) ^ 2 = 1 := by
    have := congrArg (· ^ 2) heq; rwa [sq_abs, one_pow] at this
  have hcos2 : Real.cos (2 * Real.pi * x) = 1 := by
    have harg : 2 * Real.pi * x = 2 * (Real.pi * x) := by ring
    rw [harg, Real.cos_two_mul, hcos_sq]; ring
  have hsin2 : Real.sin (2 * Real.pi * x) = 0 := by
    have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * x)
    rw [hcos2] at hcs
    nlinarith only [hcs]
  have he1 : eUnit x = 1 := by
    apply Complex.ext
    · rw [eUnit_re, Complex.one_re, hcos2]
    · rw [eUnit_im, Complex.one_im, hsin2]
  exact eUnit_logBase_three_ne_one hb hnot hh he1

theorem abs_cos_pi_pow_le_exp (x : ℝ) (m : ℕ) :
    |Real.cos (Real.pi * x)| ^ m ≤ Real.exp (-2 * (m : ℝ) * distToInt x ^ 2) := by
  have hsin : 2 * distToInt x ≤ |Real.sin (Real.pi * x)| := two_mul_distToInt_le_abs_sin x
  have hsin_sq : 4 * distToInt x ^ 2 ≤ Real.sin (Real.pi * x) ^ 2 := by
    have hsq := pow_le_pow_left₀ (mul_nonneg (by norm_num) (distToInt_nonneg x)) hsin 2
    rw [sq_abs] at hsq; linarith only [hsq]
  have hcs := Real.cos_sq_add_sin_sq (Real.pi * x)
  have hcos_sq : |Real.cos (Real.pi * x)| ^ 2 ≤ Real.exp (-4 * distToInt x ^ 2) := by
    rw [sq_abs]
    have h1 : Real.cos (Real.pi * x) ^ 2 ≤ 1 - 4 * distToInt x ^ 2 := by linarith only [hcs, hsin_sq]
    have h2 := Real.add_one_le_exp (-4 * distToInt x ^ 2)
    linarith only [h1, h2]
  have hbase : |Real.cos (Real.pi * x)| ≤ Real.exp (-2 * distToInt x ^ 2) := by
    have hexp_sq : Real.exp (-2 * distToInt x ^ 2) ^ 2 = Real.exp (-4 * distToInt x ^ 2) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hnn1 : 0 ≤ |Real.cos (Real.pi * x)| := abs_nonneg _
    have hnn2 : 0 ≤ Real.exp (-2 * distToInt x ^ 2) := (Real.exp_pos _).le
    nlinarith only [hcos_sq, hexp_sq, hnn1, hnn2]
  calc |Real.cos (Real.pi * x)| ^ m
      ≤ Real.exp (-2 * distToInt x ^ 2) ^ m := pow_le_pow_left₀ (abs_nonneg _) hbase m
    _ = Real.exp (-2 * (m : ℝ) * distToInt x ^ 2) := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- Helper: partition of `Finset.Icc 1 X` into prefix `Icc 1 (j_start * B)`, complete `B`-blocks
`Ioc (j * B) ((j + 1) * B)` for `j ∈ Ico j_start K`, and tail `Ioc (K * B) X`. -/
private theorem sum_Icc_block_decomp {B j_start K X : ℕ}
    (hjk : j_start ≤ K) (hKX : K * B ≤ X) (f : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 X, f n =
      (∑ n ∈ Finset.Icc 1 (j_start * B), f n) +
      (∑ j ∈ Finset.Ico j_start K, ∑ n ∈ Finset.Ioc (j * B) ((j + 1) * B), f n) +
      (∑ n ∈ Finset.Ioc (K * B) X, f n) := by
  have h1 : Finset.Icc 1 X =
      Finset.Icc 1 (j_start * B) ∪ Finset.Ioc (j_start * B) (K * B) ∪ Finset.Ioc (K * B) X := by
    ext n
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    have hle : j_start * B ≤ K * B := Nat.mul_le_mul_right B hjk
    omega
  have hd1 : Disjoint (Finset.Icc 1 (j_start * B)) (Finset.Ioc (j_start * B) (K * B)) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  have hd2 : Disjoint (Finset.Icc 1 (j_start * B) ∪ Finset.Ioc (j_start * B) (K * B))
      (Finset.Ioc (K * B) X) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    have hle : j_start * B ≤ K * B := Nat.mul_le_mul_right B hjk
    omega
  rw [h1, Finset.sum_union hd2, Finset.sum_union hd1]
  congr 1; congr 1
  have hmid : Finset.Ioc (j_start * B) (K * B) =
      (Finset.Ico j_start K).biUnion (fun j => Finset.Ioc (j * B) ((j + 1) * B)) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_biUnion, Finset.mem_Ico]
    constructor
    · rintro ⟨hlo, hhi⟩
      have hBpos : 0 < B := by
        by_contra h0; push Not at h0
        have hB0 : B = 0 := by omega
        subst hB0; simp at hlo hhi; omega
      refine ⟨(n - 1) / B, ⟨?_, ?_⟩, ?_, ?_⟩
      · have : j_start * B ≤ n - 1 := by omega
        exact (Nat.le_div_iff_mul_le hBpos).mpr this
      · exact (Nat.div_lt_iff_lt_mul hBpos).mpr (by omega)
      · have hdm := Nat.div_add_mod (n - 1) B
        have hlt := Nat.mod_lt (n - 1) hBpos
        have hcm : B * ((n - 1) / B) = (n - 1) / B * B := mul_comm _ _
        omega
      · have hdm := Nat.div_add_mod (n - 1) B
        have hlt := Nat.mod_lt (n - 1) hBpos
        have hcm : B * ((n - 1) / B) = (n - 1) / B * B := mul_comm _ _
        have hsub : n - 1 + 1 = n := by omega
        nlinarith only [hdm, hlt, hcm, hsub]
    · rintro ⟨j, ⟨hj1, hj2⟩, hn1, hn2⟩
      exact ⟨le_trans (Nat.mul_le_mul_right B hj1) (le_of_lt hn1) |> fun h => lt_of_le_of_lt (Nat.mul_le_mul_right B hj1) hn1,
        le_trans hn2 (Nat.mul_le_mul_right B (by omega))⟩
  rw [hmid, Finset.sum_biUnion]
  intro j₁ _ j₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro n hn₁ hn₂
  rcases Finset.mem_Ioc.mp hn₁ with ⟨h1lo, h1hi⟩
  rcases Finset.mem_Ioc.mp hn₂ with ⟨h2lo, h2hi⟩
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have : (j₁ + 1) * B ≤ j₂ * B := Nat.mul_le_mul_right B (by omega)
    omega
  · have : (j₂ + 1) * B ≤ j₁ * B := Nat.mul_le_mul_right B (by omega)
    omega

/-- **Theorem 4.1 — Quantitative Compressed-Collatz Ensemble Weyl Bound on `Finset.Icc 1 X`**:
for EVERY base `b ≥ 2`, `0 < ε < 1`, ALL `2 ≤ X`, ALL `m ≤ ⌊(1 - ε) * logBase 2 X⌋₊`, and ALL `h ≠ 0`:
`‖compEnsembleWeyl (Finset.Icc 1 X) b m h‖ ≤ |cos(π * h * logBase b 3)|^m + C * (|h| + 1) / log X`! -/
theorem comp_ensemble_weyl_Icc_quant {b : ℕ} (hb : 2 ≤ b) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {X m : ℕ}, 2 ≤ X → m ≤ ⌊(1 - ε) * logBase 2 (X : ℝ)⌋₊ →
        ∀ h : ℤ, h ≠ 0 →
          ‖compEnsembleWeyl (Finset.Icc 1 X) b m h‖ ≤
            |Real.cos (Real.pi * ((h : ℝ) * logBase b 3))| ^ m +
              C * ((|h| : ℝ) + 1) / Real.log (X : ℝ) := by
  have hlogb_pos : 0 < Real.log (b : ℝ) := log_base_pos hb
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨K_ε, hKε_pos, hdec⟩ := exp_neg_mul_le_rpow_neg_ebl 2 (c := ε) hε0
  set C : ℝ := max 1 (1 + 2 * K_ε + 4 * Real.pi / Real.log (b : ℝ) * K_ε)
  refine ⟨C, lt_of_lt_of_le one_pos (le_max_left _ _), fun {X m} hX2 hm h hh => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have habs_h_ge1 : (1 : ℝ) ≤ (|h| : ℝ) := by exact_mod_cast Int.one_le_abs hh
  by_cases hX3 : 3 ≤ X
  · have hlogX_ge1 : 1 ≤ Real.log (X : ℝ) := by
      have h3e : Real.exp 1 < (3 : ℝ) := by linarith only [Real.exp_one_lt_d9]
      have h3X : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
      have := Real.log_le_log (Real.exp_pos 1) (le_trans h3e.le h3X)
      rwa [Real.log_exp] at this
    -- Step 1: Bound `2^m / X ≤ K_ε / (log X)^2`.
    have h2m_div : ((2 ^ m : ℕ) : ℝ) / (X : ℝ) ≤ K_ε / (Real.log (X : ℝ)) ^ 2 := by
      have hm_le : (m : ℝ) ≤ (1 - ε) * (Real.log (X : ℝ) / Real.log 2) := by
        have hfl := Nat.floor_le (mul_nonneg (show (0 : ℝ) ≤ 1 - ε by linarith only [hε1]) (div_nonneg hlogX_pos.le hlog2_pos.le))
        have h1 : (m : ℝ) ≤ (⌊(1 - ε) * logBase 2 (X : ℝ)⌋₊ : ℝ) := by exact_mod_cast hm
        unfold logBase at h1; rw [Nat.cast_ofNat] at h1
        exact le_trans h1 hfl
      have hmlog2 : (m : ℝ) * Real.log 2 ≤ (1 - ε) * Real.log (X : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right hm_le hlog2_pos.le
        rwa [mul_div_assoc', div_mul_cancel₀ _ hlog2_pos.ne'] at h1
      have h2m_eq : ((2 ^ m : ℕ) : ℝ) = Real.exp ((m : ℝ) * Real.log 2) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.log_pow, Real.exp_log (by positivity)]
      have hX_eq : (X : ℝ) = Real.exp (Real.log (X : ℝ)) := (Real.exp_log hX_pos).symm
      have h1 : ((2 ^ m : ℕ) : ℝ) / (X : ℝ) ≤ Real.exp (-ε * Real.log (X : ℝ)) := by
        conv_lhs => rw [h2m_eq, hX_eq, ← Real.exp_sub]
        exact Real.exp_le_exp.mpr (by linarith only [hmlog2])
      have h2 := hdec (Real.log (X : ℝ)) hlogX_pos
      rw [Real.rpow_neg hlogX_pos.le, Real.rpow_natCast, ← div_eq_mul_inv] at h2
      exact le_trans h1 h2
    have h2m_div1 : ((2 ^ m : ℕ) : ℝ) / (X : ℝ) ≤ K_ε / Real.log (X : ℝ) :=
      le_trans h2m_div (div_le_div_of_nonneg_left hKε_pos.le hlogX_pos (by nlinarith only [hlogX_ge1]))
    have hlog_2m_div : Real.log (X : ℝ) * (((2 ^ m : ℕ) : ℝ) / (X : ℝ)) ≤ K_ε / Real.log (X : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left h2m_div hlogX_pos.le
      have hrew : Real.log (X : ℝ) * (K_ε / (Real.log (X : ℝ)) ^ 2) = K_ε / Real.log (X : ℝ) := by
        field_simp [hlogX_pos.ne']
      linarith only [h1, hrew]
    -- Step 2: Partition `Finset.Icc 1 X` into prefix, complete `2^m`-blocks, and tail.
    set B : ℕ := 2 ^ m
    have hB_pos : 0 < B := Nat.two_pow_pos m
    have hB_posR : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB_pos
    set K_blk : ℕ := X / B
    set j₀ : ℕ := ⌈(X : ℝ) / (Real.log (X : ℝ) * (B : ℝ))⌉₊
    set j_start : ℕ := min j₀ K_blk
    have hjk : j_start ≤ K_blk := min_le_right _ _
    have hKX : K_blk * B ≤ X := by rw [mul_comm]; exact Nat.mul_div_le X B
    have hdecomp := sum_Icc_block_decomp hjk hKX
      (fun n => eUnit ((h : ℝ) * logBase b (compIter m n : ℝ)))
    -- Prefix + Tail card bound: `j_start * B + (X - K_blk * B) ≤ X / log X + 2 * B`.
    have hpref_card : (j_start * B : ℝ) ≤ (X : ℝ) / Real.log (X : ℝ) + (B : ℝ) := by
      have hj_le : (j_start : ℝ) ≤ (j₀ : ℝ) := by exact_mod_cast min_le_left j₀ K_blk
      have hceil : (j₀ : ℝ) < (X : ℝ) / (Real.log (X : ℝ) * (B : ℝ)) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hmul := mul_le_mul_of_nonneg_right (le_trans hj_le hceil.le) hB_posR.le
      have hrew : ((X : ℝ) / (Real.log (X : ℝ) * (B : ℝ)) + 1) * (B : ℝ) =
          (X : ℝ) / Real.log (X : ℝ) + (B : ℝ) := by
        field_simp [hlogX_pos.ne', hB_posR.ne']
      linarith only [hmul, hrew]
    have htail_card : ((Finset.Ioc (K_blk * B) X).card : ℝ) ≤ (B : ℝ) := by
      have hcard : (Finset.Ioc (K_blk * B) X).card = X - K_blk * B := Nat.card_Ioc _ _
      have hrem : X - K_blk * B < B := by
        have hdm := Nat.div_add_mod X B
        have hlt := Nat.mod_lt X hB_pos
        have hcm : B * (X / B) = X / B * B := mul_comm _ _
        dsimp only [K_blk]; omega
      rw [hcard]; exact_mod_cast le_of_lt hrem
    -- Step 3: On each complete block `j ∈ Ico j_start K_blk`, linearize & evaluate `(1 + z)^m`!
    set z : ℂ := eUnit ((h : ℝ) * logBase b 3)
    have hblk_bound : ∀ j ∈ Finset.Ico j_start K_blk,
        ‖∑ n ∈ Finset.Ioc (j * B) ((j + 1) * B),
            eUnit ((h : ℝ) * logBase b (compIter m n : ℝ))‖ ≤
          (B : ℝ) * |Real.cos (Real.pi * ((h : ℝ) * logBase b 3))| ^ m +
          (B : ℝ) * (4 * Real.pi / Real.log (b : ℝ) * (|h| : ℝ) * (K_ε / Real.log (X : ℝ))) := by
      intro j hj
      rcases Finset.mem_Ico.mp hj with ⟨hj_ge, hj_lt⟩
      have hj_ge_j0 : j₀ ≤ j := by
        have hlt_min : j_start < K_blk := lt_of_le_of_lt hj_ge hj_lt
        have heq : j_start = j₀ := by dsimp only [j_start] at hlt_min ⊢; omega
        omega
      set n_j : ℕ := j * B + 1
      have hnj_pos : (0 : ℝ) < (n_j : ℝ) := by positivity
      have hnj_ge : (X : ℝ) / Real.log (X : ℝ) ≤ (n_j : ℝ) := by
        have h1 : (X : ℝ) / (Real.log (X : ℝ) * (B : ℝ)) ≤ (j₀ : ℝ) := Nat.le_ceil _
        have h2 : (j₀ : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_ge_j0
        have hmul := mul_le_mul_of_nonneg_right (le_trans h1 h2) hB_posR.le
        have hrew : (X : ℝ) / (Real.log (X : ℝ) * (B : ℝ)) * (B : ℝ) = (X : ℝ) / Real.log (X : ℝ) := by
          field_simp [hlogX_pos.ne', hB_posR.ne']
        have hnj_eq : (n_j : ℝ) = (j : ℝ) * (B : ℝ) + 1 := by dsimp only [n_j]; push_cast; ring
        linarith only [hmul, hrew, hnj_eq]
      set φ_j : ℝ := (h : ℝ) * logBase b (n_j : ℝ) - (h : ℝ) * (m : ℝ) * logBase b 2
      have hpt_err : ∀ n ∈ Finset.Ioc (j * B) ((j + 1) * B),
          ‖eUnit ((h : ℝ) * logBase b (compIter m n : ℝ)) -
            eUnit φ_j * z ^ compOddCount m n‖ ≤
          4 * Real.pi / Real.log (b : ℝ) * (|h| : ℝ) * (K_ε / Real.log (X : ℝ)) := by
        intro n hn
        rcases Finset.mem_Ioc.mp hn with ⟨hn_lo, hn_hi⟩
        have hn1 : 1 ≤ n := by omega
        have hnj_le_n : n_j ≤ n := by dsimp only [n_j]; omega
        have hn_ge_cut : (X : ℝ) / Real.log (X : ℝ) ≤ (n : ℝ) :=
          le_trans hnj_ge (by exact_mod_cast hnj_le_n)
        have hlog_ci := log_compIter_approx (m := m) hn1
        have hlog_n : 0 ≤ Real.log (n : ℝ) - Real.log (n_j : ℝ) ∧
            Real.log (n : ℝ) - Real.log (n_j : ℝ) ≤ (B : ℝ) / (n_j : ℝ) := by
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
          have hsub : Real.log (n : ℝ) - Real.log (n_j : ℝ) = Real.log ((n : ℝ) / (n_j : ℝ)) :=
            (Real.log_div hn_pos.ne' hnj_pos.ne').symm
          rw [hsub]
          refine ⟨Real.log_nonneg ((one_le_div hnj_pos).mpr (by exact_mod_cast hnj_le_n)), ?_⟩
          have h1 := Real.log_le_sub_one_of_pos (div_pos hn_pos hnj_pos)
          have h2 : (n : ℝ) / (n_j : ℝ) - 1 = ((n : ℝ) - (n_j : ℝ)) / (n_j : ℝ) := by
            field_simp [hnj_pos.ne']
          have h3 : (n : ℝ) - (n_j : ℝ) ≤ (B : ℝ) := by
            have : n ≤ n_j + B := by dsimp only [n_j]; linarith only [hn_hi]
            have hR : (n : ℝ) ≤ (n_j : ℝ) + (B : ℝ) := by exact_mod_cast this
            linarith only [hR]
          exact le_trans (by linarith only [h1, h2]) (div_le_div_of_nonneg_right h3 hnj_pos.le)
        have hB_div_nj : (B : ℝ) / (n_j : ℝ) ≤ K_ε / Real.log (X : ℝ) := by
          have h1 : (B : ℝ) / (n_j : ℝ) ≤ (B : ℝ) / ((X : ℝ) / Real.log (X : ℝ)) :=
            div_le_div_of_nonneg_left hB_posR.le (div_pos hX_pos hlogX_pos) hnj_ge
          have h2 : (B : ℝ) / ((X : ℝ) / Real.log (X : ℝ)) = Real.log (X : ℝ) * (((2 ^ m : ℕ) : ℝ) / (X : ℝ)) := by
            dsimp only [B]; field_simp [hX_pos.ne', hlogX_pos.ne']
          linarith only [h1, h2, hlog_2m_div]
        have hB_div_n : (2 ^ m : ℝ) / (n : ℝ) ≤ K_ε / Real.log (X : ℝ) := by
          have h1 : (2 ^ m : ℝ) / (n : ℝ) ≤ (2 ^ m : ℝ) / ((X : ℝ) / Real.log (X : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (div_pos hX_pos hlogX_pos) hn_ge_cut
          have h2 : (2 ^ m : ℝ) / ((X : ℝ) / Real.log (X : ℝ)) = Real.log (X : ℝ) * (((2 ^ m : ℕ) : ℝ) / (X : ℝ)) := by
            push_cast; field_simp [hX_pos.ne', hlogX_pos.ne']
          linarith only [h1, h2, hlog_2m_div]
        have hlog_tot : |Real.log (compIter m n : ℝ) -
            (Real.log (n_j : ℝ) - (m : ℝ) * Real.log 2 + (compOddCount m n : ℝ) * Real.log 3)| ≤
            2 * (K_ε / Real.log (X : ℝ)) := by
          have hsplit : Real.log (compIter m n : ℝ) -
              (Real.log (n_j : ℝ) - (m : ℝ) * Real.log 2 + (compOddCount m n : ℝ) * Real.log 3) =
              (Real.log (compIter m n : ℝ) - (Real.log (n : ℝ) + (compOddCount m n : ℝ) * Real.log 3 - (m : ℝ) * Real.log 2)) +
              (Real.log (n : ℝ) - Real.log (n_j : ℝ)) := by ring
          rw [hsplit, abs_of_nonneg (by linarith only [hlog_ci.1, hlog_n.1])]
          linarith only [hlog_ci.2, hlog_n.2, hB_div_nj, hB_div_n]
        have heprod : eUnit φ_j * z ^ compOddCount m n =
            eUnit (φ_j + (compOddCount m n : ℝ) * ((h : ℝ) * logBase b 3)) := by
          dsimp only [z]; rw [← eUnit_nat_mul, ← eUnit_add]
        rw [heprod]
        have hphase : (h : ℝ) * logBase b (compIter m n : ℝ) -
            (φ_j + (compOddCount m n : ℝ) * ((h : ℝ) * logBase b 3)) =
            (h : ℝ) / Real.log (b : ℝ) *
              (Real.log (compIter m n : ℝ) -
                (Real.log (n_j : ℝ) - (m : ℝ) * Real.log 2 + (compOddCount m n : ℝ) * Real.log 3)) := by
          dsimp only [φ_j, logBase]; ring
        calc ‖eUnit ((h : ℝ) * logBase b (compIter m n : ℝ)) -
              eUnit (φ_j + (compOddCount m n : ℝ) * ((h : ℝ) * logBase b 3))‖
            ≤ 2 * Real.pi * |(h : ℝ) * logBase b (compIter m n : ℝ) -
                (φ_j + (compOddCount m n : ℝ) * ((h : ℝ) * logBase b 3))| := norm_eUnit_sub_eUnit_le _ _
          _ = 2 * Real.pi * ((|h| : ℝ) / Real.log (b : ℝ) *
                |Real.log (compIter m n : ℝ) -
                  (Real.log (n_j : ℝ) - (m : ℝ) * Real.log 2 + (compOddCount m n : ℝ) * Real.log 3)|) := by
              rw [hphase, abs_mul, abs_div, abs_of_pos hlogb_pos]
          _ ≤ 2 * Real.pi * ((|h| : ℝ) / Real.log (b : ℝ) * (2 * (K_ε / Real.log (X : ℝ)))) := by
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hlog_tot (by positivity)) (by positivity)
          _ = 4 * Real.pi / Real.log (b : ℝ) * (|h| : ℝ) * (K_ε / Real.log (X : ℝ)) := by ring
      have hmain : ‖∑ n ∈ Finset.Ioc (j * B) ((j + 1) * B), eUnit φ_j * z ^ compOddCount m n‖ =
          (B : ℝ) * |Real.cos (Real.pi * ((h : ℝ) * logBase b 3))| ^ m := by
        rw [← Finset.mul_sum, comp_block_charfun_eq j m z, norm_mul, eUnit_norm, one_mul, norm_pow]
        have h1z : (1 : ℂ) + z = 2 * (((1 : ℂ) + z) / 2) := by ring
        rw [h1z, norm_mul, Complex.norm_ofNat, norm_half_one_add_eUnit_eq_abs_cos, mul_pow]
        dsimp only [B]; push_cast; rfl
      have herr_sum : ‖(∑ n ∈ Finset.Ioc (j * B) ((j + 1) * B),
            eUnit ((h : ℝ) * logBase b (compIter m n : ℝ))) -
          (∑ n ∈ Finset.Ioc (j * B) ((j + 1) * B), eUnit φ_j * z ^ compOddCount m n)‖ ≤
          (B : ℝ) * (4 * Real.pi / Real.log (b : ℝ) * (|h| : ℝ) * (K_ε / Real.log (X : ℝ))) := by
        rw [← Finset.sum_sub_distrib]
        calc _ ≤ ∑ n ∈ Finset.Ioc (j * B) ((j + 1) * B),
              ‖eUnit ((h : ℝ) * logBase b (compIter m n : ℝ)) - eUnit φ_j * z ^ compOddCount m n‖ :=
            norm_sum_le _ _
          _ ≤ ∑ _n ∈ Finset.Ioc (j * B) ((j + 1) * B),
              (4 * Real.pi / Real.log (b : ℝ) * (|h| : ℝ) * (K_ε / Real.log (X : ℝ))) :=
            Finset.sum_le_sum hpt_err
          _ = (B : ℝ) * (4 * Real.pi / Real.log (b : ℝ) * (|h| : ℝ) * (K_ε / Real.log (X : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
            have hsub : (j + 1) * B - j * B = B := by rw [add_mul, one_mul, Nat.add_sub_cancel_left]
            rw [hsub]
      have htri := norm_add_le
        (∑ n ∈ Finset.Ioc (j * B) ((j + 1) * B), eUnit φ_j * z ^ compOddCount m n)
        ((∑ n ∈ Finset.Ioc (j * B) ((j + 1) * B), eUnit ((h : ℝ) * logBase b (compIter m n : ℝ))) -
         (∑ n ∈ Finset.Ioc (j * B) ((j + 1) * B), eUnit φ_j * z ^ compOddCount m n))
      rw [add_sub_cancel] at htri
      linarith only [htri, hmain, herr_sum]
    -- Step 4: Combine prefix, middle blocks, and tail!
    have hpref_norm : ‖∑ n ∈ Finset.Icc 1 (j_start * B),
        eUnit ((h : ℝ) * logBase b (compIter m n : ℝ))‖ ≤ (j_start * B : ℝ) := by
      calc _ ≤ ∑ n ∈ Finset.Icc 1 (j_start * B), ‖eUnit _‖ := norm_sum_le _ _
        _ = ((Finset.Icc 1 (j_start * B)).card : ℝ) := by simp [eUnit_norm]
        _ = (j_start * B : ℝ) := by rw [Nat.card_Icc, Nat.add_sub_cancel]; push_cast; rfl
    have htail_norm : ‖∑ n ∈ Finset.Ioc (K_blk * B) X,
        eUnit ((h : ℝ) * logBase b (compIter m n : ℝ))‖ ≤ (B : ℝ) := by
      calc _ ≤ ∑ n ∈ Finset.Ioc (K_blk * B) X, ‖eUnit _‖ := norm_sum_le _ _
        _ = ((Finset.Ioc (K_blk * B) X).card : ℝ) := by simp [eUnit_norm]
        _ ≤ (B : ℝ) := htail_card
    have hmid_norm : ‖∑ j ∈ Finset.Ico j_start K_blk,
          ∑ n ∈ Finset.Ioc (j * B) ((j + 1) * B),
            eUnit ((h : ℝ) * logBase b (compIter m n : ℝ))‖ ≤
        (X : ℝ) * (|Real.cos (Real.pi * ((h : ℝ) * logBase b 3))| ^ m +
          4 * Real.pi / Real.log (b : ℝ) * (|h| : ℝ) * (K_ε / Real.log (X : ℝ))) := by
      have hcard_mul : ((Finset.Ico j_start K_blk).card : ℝ) * (B : ℝ) ≤ (X : ℝ) := by
        rw [Nat.card_Ico]
        have h1 : (K_blk - j_start) * B ≤ K_blk * B := Nat.mul_le_mul_right B (Nat.sub_le _ _)
        exact_mod_cast le_trans h1 hKX
      calc _ ≤ ∑ j ∈ Finset.Ico j_start K_blk,
            ‖∑ n ∈ Finset.Ioc (j * B) ((j + 1) * B),
              eUnit ((h : ℝ) * logBase b (compIter m n : ℝ))‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.Ico j_start K_blk,
            ((B : ℝ) * (|Real.cos (Real.pi * ((h : ℝ) * logBase b 3))| ^ m +
              4 * Real.pi / Real.log (b : ℝ) * (|h| : ℝ) * (K_ε / Real.log (X : ℝ)))) :=
            Finset.sum_le_sum fun j hj => by linarith only [hblk_bound j hj]
        _ = (((Finset.Ico j_start K_blk).card : ℝ) * (B : ℝ)) *
            (|Real.cos (Real.pi * ((h : ℝ) * logBase b 3))| ^ m +
              4 * Real.pi / Real.log (b : ℝ) * (|h| : ℝ) * (K_ε / Real.log (X : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (X : ℝ) * (|Real.cos (Real.pi * ((h : ℝ) * logBase b 3))| ^ m +
              4 * Real.pi / Real.log (b : ℝ) * (|h| : ℝ) * (K_ε / Real.log (X : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_mul (by positivity)
    unfold compEnsembleWeyl
    rw [Nat.card_Icc, Nat.add_sub_cancel, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), hdecomp]
    have htot : ‖(∑ n ∈ Finset.Icc 1 (j_start * B), eUnit ((h : ℝ) * logBase b (compIter m n : ℝ))) +
        (∑ j ∈ Finset.Ico j_start K_blk, ∑ n ∈ Finset.Ioc (j * B) ((j + 1) * B),
          eUnit ((h : ℝ) * logBase b (compIter m n : ℝ))) +
        (∑ n ∈ Finset.Ioc (K_blk * B) X, eUnit ((h : ℝ) * logBase b (compIter m n : ℝ)))‖ ≤
        (j_start * B : ℝ) +
        (X : ℝ) * (|Real.cos (Real.pi * ((h : ℝ) * logBase b 3))| ^ m +
          4 * Real.pi / Real.log (b : ℝ) * (|h| : ℝ) * (K_ε / Real.log (X : ℝ))) + (B : ℝ) :=
      le_trans (norm_add_le _ _) (add_le_add (le_trans (norm_add_le _ _) (add_le_add hpref_norm hmid_norm)) htail_norm)
    have hmul := mul_le_mul_of_nonneg_left htot (show 0 ≤ 1 / (X : ℝ) by positivity)
    have hpt_comb : (1 / (X : ℝ)) * ((j_start * B : ℝ) +
        (X : ℝ) * (|Real.cos (Real.pi * ((h : ℝ) * logBase b 3))| ^ m +
          4 * Real.pi / Real.log (b : ℝ) * (|h| : ℝ) * (K_ε / Real.log (X : ℝ))) + (B : ℝ)) ≤
        |Real.cos (Real.pi * ((h : ℝ) * logBase b 3))| ^ m +
          (1 + 2 * K_ε + 4 * Real.pi / Real.log (b : ℝ) * K_ε) * ((|h| : ℝ) + 1) / Real.log (X : ℝ) := by
      have h1 : (1 / (X : ℝ)) * ((j_start * B : ℝ) + (B : ℝ)) ≤
          1 / Real.log (X : ℝ) + 2 * (K_ε / Real.log (X : ℝ)) := by
        have hsum : (j_start * B : ℝ) + (B : ℝ) ≤ (X : ℝ) / Real.log (X : ℝ) + 2 * (B : ℝ) := by
          linarith only [hpref_card]
        have hm := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 1 / (X : ℝ) by positivity)
        have hrew : (1 / (X : ℝ)) * ((X : ℝ) / Real.log (X : ℝ) + 2 * (B : ℝ)) =
            1 / Real.log (X : ℝ) + 2 * (((2 ^ m : ℕ) : ℝ) / (X : ℝ)) := by
          dsimp only [B]; field_simp [hX_pos.ne', hlogX_pos.ne']
        linarith only [hm, hrew, h2m_div1]
      have h2 : (1 / (X : ℝ)) * ((j_start * B : ℝ) +
          (X : ℝ) * (|Real.cos (Real.pi * ((h : ℝ) * logBase b 3))| ^ m +
            4 * Real.pi / Real.log (b : ℝ) * (|h| : ℝ) * (K_ε / Real.log (X : ℝ))) + (B : ℝ)) =
          |Real.cos (Real.pi * ((h : ℝ) * logBase b 3))| ^ m +
          (1 / (X : ℝ)) * ((j_start * B : ℝ) + (B : ℝ)) +
          4 * Real.pi / Real.log (b : ℝ) * (|h| : ℝ) * (K_ε / Real.log (X : ℝ)) := by
        field_simp [hX_pos.ne']; ring
      have h3 : 1 / Real.log (X : ℝ) + 2 * (K_ε / Real.log (X : ℝ)) +
          4 * Real.pi / Real.log (b : ℝ) * (|h| : ℝ) * (K_ε / Real.log (X : ℝ)) ≤
          (1 + 2 * K_ε + 4 * Real.pi / Real.log (b : ℝ) * K_ε) * ((|h| : ℝ) + 1) / Real.log (X : ℝ) := by
        have hnum : (1 + 2 * K_ε) + 4 * Real.pi / Real.log (b : ℝ) * K_ε * (|h| : ℝ) ≤
            (1 + 2 * K_ε + 4 * Real.pi / Real.log (b : ℝ) * K_ε) * ((|h| : ℝ) + 1) := by
          have hpos_coeff : 0 ≤ 4 * Real.pi / Real.log (b : ℝ) * K_ε := by positivity
          nlinarith only [habs_h_ge1, hKε_pos, hpos_coeff]
        have hd := div_le_div_of_nonneg_right hnum hlogX_pos.le
        have hlhs : ((1 + 2 * K_ε) + 4 * Real.pi / Real.log (b : ℝ) * K_ε * (|h| : ℝ)) / Real.log (X : ℝ) =
            1 / Real.log (X : ℝ) + 2 * (K_ε / Real.log (X : ℝ)) +
            4 * Real.pi / Real.log (b : ℝ) * (|h| : ℝ) * (K_ε / Real.log (X : ℝ)) := by ring
        linarith only [hd, hlhs]
      linarith only [h1, h2, h3]
    have hC_ge : 1 + 2 * K_ε + 4 * Real.pi / Real.log (b : ℝ) * K_ε ≤ C := le_max_right _ _
    have hC_div := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge (by positivity : 0 ≤ (|h| : ℝ) + 1)) hlogX_pos.le
    linarith only [hmul, hpt_comb, hC_div]
  · have hX_eq2 : X = 2 := by omega
    subst hX_eq2
    have hW_le1 : ‖compEnsembleWeyl (Finset.Icc 1 2) b m h‖ ≤ 1 := by
      unfold compEnsembleWeyl
      rw [Nat.card_Icc, Nat.add_sub_cancel, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      calc (1 / ((2 : ℕ) : ℝ)) * ‖∑ n ∈ Finset.Icc 1 2, _‖
          ≤ (1 / ((2 : ℕ) : ℝ)) * ((Finset.Icc 1 2).card : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc _ ≤ ∑ n ∈ Finset.Icc 1 2, ‖eUnit _‖ := norm_sum_le _ _
              _ = ((Finset.Icc 1 2).card : ℝ) := by simp [eUnit_norm]
        _ = 1 := by simp
    have h1_le : (1 : ℝ) ≤ C * ((|h| : ℝ) + 1) / Real.log ((2 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hlogX_pos, one_mul, Nat.cast_ofNat]
      have hlog2_lt1 : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
      have hC_ge1 : 1 ≤ C := le_max_left _ _
      nlinarith only [hlog2_lt1, hC_ge1, habs_h_ge1]
    linarith only [hW_le1, h1_le, show 0 ≤ |Real.cos (Real.pi * ((h : ℝ) * logBase b 3))| ^ m by positivity]

/-- **Theorem 4.2 — Compressed-Collatz Ensemble Weyl Equidistribution (`∀ b ≠ 3^r`)**. -/
theorem comp_ensemble_weyl_Icc {b : ℕ} (hb : 2 ≤ b)
    (hnot : ¬ ∃ r : ℕ, b = 3 ^ r) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {h : ℤ} (hh : h ≠ 0) {m : ℕ → ℕ}
    (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hm_le : ∀ᶠ X : ℕ in Filter.atTop, m X ≤ ⌊(1 - ε) * logBase 2 (X : ℝ)⌋₊) :
    Filter.Tendsto (fun X => compEnsembleWeyl (Finset.Icc 1 X) b (m X) h)
      Filter.atTop (nhds 0) := by
  obtain ⟨C, hC, hq⟩ := comp_ensemble_weyl_Icc_quant hb hε0 hε1
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hρ_lt1 : |Real.cos (Real.pi * ((h : ℝ) * logBase b 3))| < 1 :=
    abs_cos_pi_logBase_three_lt_one hb hnot hh
  obtain ⟨M₀, hM₀⟩ := exists_pow_lt_of_lt_one (half_pos hδ) hρ_lt1
  have hm_ev := (Filter.tendsto_atTop.mp hm_top) M₀
  rcases Filter.eventually_atTop.mp (hm_ev.and hm_le) with ⟨X₁, hX₁⟩
  set X₂ : ℕ := max (max X₁ 2) (⌈Real.exp (2 * C * ((|h| : ℝ) + 1) / δ)⌉₊ + 1)
  refine ⟨X₂, fun X hX => ?_⟩
  have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX2 : 2 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXexp : Real.exp (2 * C * ((|h| : ℝ) + 1) / δ) < (X : ℝ) := by
    have h1 : ⌈Real.exp (2 * C * ((|h| : ℝ) + 1) / δ)⌉₊ + 1 ≤ X := le_trans (le_max_right _ _) hX
    have h2 := Nat.le_ceil (Real.exp (2 * C * ((|h| : ℝ) + 1) / δ))
    have h3 : (⌈Real.exp (2 * C * ((|h| : ℝ) + 1) / δ)⌉₊ : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast h1
    linarith only [h2, h3]
  have hlogX_gt : 2 * C * ((|h| : ℝ) + 1) / δ < Real.log (X : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos _) hXexp; rwa [Real.log_exp] at this
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hterm1 : |Real.cos (Real.pi * ((h : ℝ) * logBase b 3))| ^ m X < δ / 2 :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (abs_nonneg _) hρ_lt1.le (hX₁ X hX1).1) hM₀
  have hterm2 : C * ((|h| : ℝ) + 1) / Real.log (X : ℝ) < δ / 2 := by
    rw [div_lt_iff₀ hlogX_pos]
    have h1 := (div_lt_iff₀ hδ).mp hlogX_gt
    linarith only [h1]
  rw [dist_zero_right]
  exact lt_of_le_of_lt (hq hX2 (hX₁ X hX1).2 h hh) (by linarith only [hterm1, hterm2])

/-- **Theorem 4.3 — Compressed-Collatz Ensemble Mantissa Equidistribution (`∀ b ≠ 3^r`)**. -/
theorem comp_ensemble_mantissa_equidist_Icc {b : ℕ} (hb : 2 ≤ b)
    (hnot : ¬ ∃ r : ℕ, b = 3 ^ r) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {m : ℕ → ℕ} (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hm_le : ∀ᶠ X : ℕ in Filter.atTop, m X ≤ ⌊(1 - ε) * logBase 2 (X : ℝ)⌋₊)
    {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α < β) (hβ1 : β ≤ 1) :
    Filter.Tendsto (fun X =>
      probIcc X (fun n => α ≤ mantissa b (compIter (m X) n) ∧
        mantissa b (compIter (m X) n) < β)) Filter.atTop (nhds (β - α)) := by
  have hne : ∀ᶠ X in Filter.atTop, (Finset.Icc 1 X).Nonempty :=
    Filter.eventually_atTop.mpr ⟨1, fun X hX => ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hX⟩⟩⟩
  have hlim := tendsto_interval_freq_of_tendsto_weyl
    (S := fun X => Finset.Icc 1 X) (y := fun X n => logBase b (compIter (m X) n : ℝ))
    hne (fun h hh => comp_ensemble_weyl_Icc hb hnot hε0 hε1 hh hm_top hm_le) hα0 hαβ hβ1
  refine hlim.congr fun X => ?_
  unfold probIcc
  simp only [Nat.card_Icc, Nat.add_sub_cancel]
  congr 1; exact congrArg Nat.cast (filter_card_eq_of_iff (Finset.Icc 1 X) fun _ _ => Iff.rfl)

/-- Deterministic small-iterate exception bound for `compIter m n < B`:
`probIcc X (fun n => compIter m n < B) ≤ B * (2^m / X)`. -/
private theorem probIcc_compIter_lt_le {X m B : ℕ} (hX : 1 ≤ X) :
    probIcc X (fun n => compIter m n < B) ≤ (B : ℝ) * (((2 ^ m : ℕ) : ℝ) / (X : ℝ)) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hsub : (Finset.Icc 1 X).filter (fun n => compIter m n < B) ⊆ Finset.Icc 1 (B * 2 ^ m) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnIcc, hlt⟩
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnIcc).1
    have hge := compIter_ge_div_pow_two m n
    have hle : n ≤ B * 2 ^ m := by
      calc n ≤ 2 ^ m * compIter m n := hge
        _ ≤ 2 ^ m * B := Nat.mul_le_mul_left _ (le_of_lt hlt)
        _ = B * 2 ^ m := mul_comm _ _
    exact Finset.mem_Icc.mpr ⟨hn1, hle⟩
  have hcard : ((Finset.Icc 1 X).filter (fun n => compIter m n < B)).card ≤ B * 2 ^ m := by
    have h1 := Finset.card_le_card hsub
    rwa [Nat.card_Icc, Nat.add_sub_cancel] at h1
  unfold probIcc
  have hce : (@Finset.filter _ (fun n => compIter m n < B) (Classical.decPred _) (Finset.Icc 1 X)).card =
      ((Finset.Icc 1 X).filter (fun n => compIter m n < B)).card :=
    filter_card_eq_of_iff (Finset.Icc 1 X) fun _ _ => Iff.rfl
  rw [hce, mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ hX_pos.le
  exact_mod_cast hcard

/-- **Theorem 4.4 — Compressed-Collatz Ensemble `k`-Digit Prefix Strong Benford's Law (`∀ b ≠ 3^r`)**. -/
theorem comp_ensemble_strong_benford_prefix {b k D : ℕ} (hb : 2 ≤ b)
    (hnot : ¬ ∃ r : ℕ, b = 3 ^ r) (hk : 1 ≤ k) (hD_lo : b ^ (k - 1) ≤ D) (hD_hi : D < b ^ k)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {m : ℕ → ℕ} (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hm_le : ∀ᶠ X : ℕ in Filter.atTop, m X ≤ ⌊(1 - ε) * logBase 2 (X : ℝ)⌋₊) :
    Filter.Tendsto (fun X => probIcc X (fun n => leadingPrefix b k (compIter (m X) n) = D))
      Filter.atTop (nhds (logBase b (((D + 1 : ℕ) : ℝ) / (D : ℝ)))) := by
  have hlogb : 0 < Real.log (b : ℝ) := log_base_pos hb
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD_pos : 0 < D := lt_of_lt_of_le (Nat.pow_pos (by omega)) hD_lo
  set α : ℝ := logBase b (D : ℝ) - ((k - 1 : ℕ) : ℝ)
  set β : ℝ := logBase b ((D + 1 : ℕ) : ℝ) - ((k - 1 : ℕ) : ℝ)
  have hα0 : 0 ≤ α := by
    dsimp only [α, logBase]; rw [sub_nonneg, le_div_iff₀ hlogb]
    have h1 : ((b ^ (k - 1) : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_lo
    have hlog := Real.log_le_log (by positivity) h1
    rw [Nat.cast_pow, Real.log_pow] at hlog; exact hlog
  have hαβ : α < β := by
    dsimp only [α, β, logBase]
    have hlt : (D : ℝ) < ((D + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hlog := Real.log_lt_log (by positivity) hlt
    linarith [div_lt_div_of_pos_right hlog hlogb]
  have hβ1 : β ≤ 1 := by
    dsimp only [β, logBase]; rw [sub_le_iff_le_add, div_le_iff₀ hlogb]
    have h1 : ((D + 1 : ℕ) : ℝ) ≤ ((b ^ k : ℕ) : ℝ) := by exact_mod_cast hD_hi
    have hlog := Real.log_le_log (by positivity) h1
    rw [Nat.cast_pow, Real.log_pow] at hlog
    have hk_eq : (k : ℝ) = 1 + ((k - 1 : ℕ) : ℝ) := by
      have : k = 1 + (k - 1) := by omega
      exact_mod_cast this
    rw [hk_eq] at hlog; exact hlog
  have hba_eq : β - α = logBase b (((D + 1 : ℕ) : ℝ) / (D : ℝ)) := by
    dsimp only [α, β, logBase]
    rw [Real.log_div (by positivity) (by positivity)]; ring
  have hmant := comp_ensemble_mantissa_equidist_Icc hb hnot hε0 hε1 hm_top hm_le hα0 hαβ hβ1
  rw [hba_eq] at hmant
  obtain ⟨K_ε, hKε_pos, hdec⟩ := exp_neg_mul_le_rpow_neg_ebl 1 (c := ε) hε0
  have hdiff_zero : Filter.Tendsto (fun X =>
      probIcc X (fun n => leadingPrefix b k (compIter (m X) n) = D) -
      probIcc X (fun n => α ≤ mantissa b (compIter (m X) n) ∧
        mantissa b (compIter (m X) n) < β)) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    rcases Filter.eventually_atTop.mp hm_le with ⟨X₁, hX₁⟩
    set X₂ : ℕ := max (max X₁ 2) (⌈Real.exp (((b ^ (k - 1) : ℕ) : ℝ) * K_ε / δ)⌉₊ + 1)
    refine ⟨X₂, fun X hX => ?_⟩
    have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
    have hX2 : 2 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    have hprob_diff : |probIcc X (fun n => leadingPrefix b k (compIter (m X) n) = D) -
        probIcc X (fun n => α ≤ mantissa b (compIter (m X) n) ∧
          mantissa b (compIter (m X) n) < β)| ≤
        probIcc X (fun n => compIter (m X) n < b ^ (k - 1)) := by
      set S := Finset.Icc 1 X
      set P1 : ℕ → Prop := fun n => leadingPrefix b k (compIter (m X) n) = D
      set P2 : ℕ → Prop := fun n => α ≤ mantissa b (compIter (m X) n) ∧ mantissa b (compIter (m X) n) < β
      set BadP : ℕ → Prop := fun n => compIter (m X) n < b ^ (k - 1)
      have hiff : ∀ n ∈ S, ¬ BadP n → (P1 n ↔ P2 n) := fun n _ hnb =>
        leadingPrefix_eq_iff_mantissa_mem hb hk hD_lo (not_lt.mp hnb)
      have h1 : ((S.filter P1).card : ℝ) ≤ ((S.filter P2).card : ℝ) + ((S.filter BadP).card : ℝ) := by
        have hsub : S.filter P1 ⊆ (S.filter P2) ∪ (S.filter BadP) := by
          intro n hn; rcases Finset.mem_filter.mp hn with ⟨hnS, hP1⟩
          by_cases hB : BadP n
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnS, hB⟩)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnS, (hiff n hnS hB).mp hP1⟩)
        exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have h2 : ((S.filter P2).card : ℝ) ≤ ((S.filter P1).card : ℝ) + ((S.filter BadP).card : ℝ) := by
        have hsub : S.filter P2 ⊆ (S.filter P1) ∪ (S.filter BadP) := by
          intro n hn; rcases Finset.mem_filter.mp hn with ⟨hnS, hP2⟩
          by_cases hB : BadP n
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnS, hB⟩)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnS, (hiff n hnS hB).mpr hP2⟩)
        exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      unfold probIcc
      have hc1 : (@Finset.filter _ P1 (Classical.decPred _) S).card = (S.filter P1).card :=
        filter_card_eq_of_iff S fun _ _ => Iff.rfl
      have hc2 : (@Finset.filter _ P2 (Classical.decPred _) S).card = (S.filter P2).card :=
        filter_card_eq_of_iff S fun _ _ => Iff.rfl
      have hcB : (@Finset.filter _ BadP (Classical.decPred _) S).card = (S.filter BadP).card :=
        filter_card_eq_of_iff S fun _ _ => Iff.rfl
      rw [← sub_div, abs_div, abs_of_pos hX_pos, div_le_div_iff_of_pos_right hX_pos, abs_le]
      change -((@Finset.filter _ BadP (Classical.decPred _) S).card : ℝ) ≤
          ((@Finset.filter _ P1 (Classical.decPred _) S).card : ℝ) -
          ((@Finset.filter _ P2 (Classical.decPred _) S).card : ℝ) ∧
        ((@Finset.filter _ P1 (Classical.decPred _) S).card : ℝ) -
          ((@Finset.filter _ P2 (Classical.decPred _) S).card : ℝ) ≤
          ((@Finset.filter _ BadP (Classical.decPred _) S).card : ℝ)
      rw [hc1, hc2, hcB]
      constructor <;> linarith only [h1, h2]
    have h2m_div : ((2 ^ m X : ℕ) : ℝ) / (X : ℝ) ≤ K_ε / Real.log (X : ℝ) := by
      have hm_leX : (m X : ℝ) ≤ (1 - ε) * (Real.log (X : ℝ) / Real.log 2) := by
        have hfl := Nat.floor_le (mul_nonneg (show (0 : ℝ) ≤ 1 - ε by linarith only [hε1]) (div_nonneg hlogX_pos.le hlog2_pos.le))
        have h1 : (m X : ℝ) ≤ (⌊(1 - ε) * logBase 2 (X : ℝ)⌋₊ : ℝ) := by exact_mod_cast hX₁ X hX1
        unfold logBase at h1; rw [Nat.cast_ofNat] at h1
        exact le_trans h1 hfl
      have hmlog2 : (m X : ℝ) * Real.log 2 ≤ (1 - ε) * Real.log (X : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right hm_leX hlog2_pos.le
        rwa [mul_div_assoc', div_mul_cancel₀ _ hlog2_pos.ne'] at h1
      have h2m_eq : ((2 ^ m X : ℕ) : ℝ) = Real.exp ((m X : ℝ) * Real.log 2) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.log_pow, Real.exp_log (by positivity)]
      have hX_eq : (X : ℝ) = Real.exp (Real.log (X : ℝ)) := (Real.exp_log hX_pos).symm
      have h1 : ((2 ^ m X : ℕ) : ℝ) / (X : ℝ) ≤ Real.exp (-ε * Real.log (X : ℝ)) := by
        conv_lhs => rw [h2m_eq, hX_eq, ← Real.exp_sub]
        exact Real.exp_le_exp.mpr (by linarith only [hmlog2])
      have h2 := hdec (Real.log (X : ℝ)) hlogX_pos
      rw [Nat.cast_one, Real.rpow_neg_one, ← div_eq_mul_inv] at h2
      exact le_trans h1 h2
    have hXexp : Real.exp (((b ^ (k - 1) : ℕ) : ℝ) * K_ε / δ) < (X : ℝ) := by
      have h1 : ⌈Real.exp (((b ^ (k - 1) : ℕ) : ℝ) * K_ε / δ)⌉₊ + 1 ≤ X := le_trans (le_max_right _ _) hX
      have h2 := Nat.le_ceil (Real.exp (((b ^ (k - 1) : ℕ) : ℝ) * K_ε / δ))
      have h3 : (⌈Real.exp (((b ^ (k - 1) : ℕ) : ℝ) * K_ε / δ)⌉₊ : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast h1
      linarith only [h2, h3]
    have hlog_gt : ((b ^ (k - 1) : ℕ) : ℝ) * K_ε / δ < Real.log (X : ℝ) := by
      have := Real.log_lt_log (Real.exp_pos _) hXexp; rwa [Real.log_exp] at this
    have hlt_δ : ((b ^ (k - 1) : ℕ) : ℝ) * (K_ε / Real.log (X : ℝ)) < δ := by
      rw [mul_div_assoc', div_lt_iff₀ hlogX_pos]
      have := (div_lt_iff₀ hδ).mp hlog_gt; linarith only [this]
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (le_trans hprob_diff
      (le_trans (probIcc_compIter_lt_le (by omega))
        (mul_le_mul_of_nonneg_left h2m_div (by positivity)))) hlt_δ
  have hadd := hdiff_zero.add hmant
  simpa using hadd

/-- **Theorem 4.5 — Compressed-Collatz Ensemble Single Leading-Digit Strong Benford's Law (`∀ b ≠ 3^r`)**. -/
theorem comp_ensemble_strong_benford {b d : ℕ} (hb : 2 ≤ b)
    (hnot : ¬ ∃ r : ℕ, b = 3 ^ r) (hd1 : 1 ≤ d) (hdb : d < b)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {m : ℕ → ℕ} (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hm_le : ∀ᶠ X : ℕ in Filter.atTop, m X ≤ ⌊(1 - ε) * logBase 2 (X : ℝ)⌋₊) :
    Filter.Tendsto (fun X => probIcc X (fun n => leadingDigit b (compIter (m X) n) = d))
      Filter.atTop (nhds (logBase b (((d + 1 : ℕ) : ℝ) / (d : ℝ)))) := by
  have h := comp_ensemble_strong_benford_prefix hb hnot (k := 1) le_rfl
    (by simpa using hd1) (by simpa using hdb) hε0 hε1 hm_top hm_le
  simpa [leadingPrefix_one] using h

/-- **Theorem 4.6 — Concrete Decimal (`b = 10`, `1 ≤ d ≤ 9`) Compressed-Collatz Ensemble Benford's Law**. -/
theorem comp_ensemble_decimal_benford {d : ℕ} (hd1 : 1 ≤ d) (hd9 : d ≤ 9)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {m : ℕ → ℕ} (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hm_le : ∀ᶠ X : ℕ in Filter.atTop, m X ≤ ⌊(1 - ε) * logBase 2 (X : ℝ)⌋₊) :
    Filter.Tendsto (fun X => probIcc X (fun n => leadingDigit 10 (compIter (m X) n) = d))
      Filter.atTop (nhds (logBase 10 (((d + 1 : ℕ) : ℝ) / (d : ℝ)))) :=
  comp_ensemble_strong_benford (by decide) not_exists_pow_three_ten hd1 (by omega) hε0 hε1 hm_top hm_le

/-- **Theorem 4.7 — Concrete Binary (`b = 2`) `k`-Digit Prefix Compressed-Collatz Ensemble Benford's Law**. -/
theorem comp_ensemble_binary_prefix_benford {k D : ℕ} (hk : 1 ≤ k)
    (hD_lo : 2 ^ (k - 1) ≤ D) (hD_hi : D < 2 ^ k)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {m : ℕ → ℕ} (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hm_le : ∀ᶠ X : ℕ in Filter.atTop, m X ≤ ⌊(1 - ε) * logBase 2 (X : ℝ)⌋₊) :
    Filter.Tendsto (fun X => probIcc X (fun n => leadingPrefix 2 k (compIter (m X) n) = D))
      Filter.atTop (nhds (logBase 2 (((D + 1 : ℕ) : ℝ) / (D : ℝ)))) :=
  comp_ensemble_strong_benford_prefix (by decide) not_exists_pow_three_two hk hD_lo hD_hi
    hε0 hε1 hm_top hm_le

/-- **Theorem 4.8 — Unconditional Quantitative Base-`2` Compressed-Collatz Ensemble Mantissa
Discrepancy (`O((log X)^{-1/16})`) via `κ = 7.39`**:
for EVERY `0 < c_lo` and `0 < ε < 1`, there exists `K > 0` such that for ALL `X ≥ 2`,
`c_lo * log X ≤ m ≤ ⌊(1 - ε) * logBase 2 X⌋₊`, and EVERY `[α, β) ⊆ [0, 1]`,
`|probIcc X (mantissa 2 (compIter m n) ∈ [α, β)) - (β - α)| ≤ K * (log X)^(-1/16)`! -/
theorem comp_ensemble_base2_mantissa_quant {c_lo ε : ℝ}
    (hlo : 0 < c_lo) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X m : ℕ}, 2 ≤ X → c_lo * Real.log (X : ℝ) ≤ (m : ℝ) →
        m ≤ ⌊(1 - ε) * logBase 2 (X : ℝ)⌋₊ →
        ∀ {α β : ℝ}, 0 ≤ α → α < β → β ≤ 1 →
          |probIcc X (fun n => α ≤ mantissa 2 (compIter m n) ∧
            mantissa 2 (compIter m n) < β) - (β - α)| ≤
            K * (Real.log (X : ℝ)) ^ (-(1 / 16 : ℝ)) := by
  obtain ⟨C_w, hCw, hweyl⟩ := comp_ensemble_weyl_Icc_quant (b := 2) (by decide) hε0 hε1
  obtain ⟨c₀, hc₀, hdioph⟩ := distToInt_logBase2_three_lower_739
  obtain ⟨K_exp, hK_exp_pos, hexp⟩ :=
    exp_neg_mul_le_rpow_neg_ebl 2 (c := 2 * c_lo * c₀ ^ 2) (by positivity)
  set K : ℝ := max (Real.exp 2) (48 + 4 * K_exp + 16 * C_w)
  refine ⟨K, lt_of_lt_of_le (Real.exp_pos 2) (le_max_left _ _), fun {X m} hX2 hm_lo hm_hi {α β} hα0 hαβ hβ1 => ?_⟩
  have hS : (Finset.Icc 1 X).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hdisc := cyclicDiscrepancy_le_rpow_inv16_of_weyl (c_exp := 2) (by norm_num) hc₀ hlo hCw
    hK_exp_pos (logBase 2 3) hdioph hexp hX2 hm_lo hS
    (fun n => logBase 2 (compIter m n : ℝ))
    (fun h hh => le_trans (hweyl hX2 hm_hi h hh)
      (add_le_add (abs_cos_pi_pow_le_exp ((h : ℝ) * logBase 2 3) m) le_rfl))
  have hge := cyclicDiscrepancy_ge_interval (Finset.Icc 1 X)
    (fun n => logBase 2 (compIter m n : ℝ)) hα0 hαβ hβ1
  have hce : (@Finset.filter _ (fun n => α ≤ mantissa 2 (compIter m n) ∧
      mantissa 2 (compIter m n) < β) (Classical.decPred _) (Finset.Icc 1 X)).card =
      ((Finset.Icc 1 X).filter (fun n => α ≤ Int.fract (logBase 2 (compIter m n : ℝ)) ∧
        Int.fract (logBase 2 (compIter m n : ℝ)) < β)).card :=
    filter_card_eq_of_iff (Finset.Icc 1 X) fun _ _ => Iff.rfl
  unfold probIcc; rw [hce]
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at hge
  exact le_trans hge hdisc

/-- **Theorem 4.9(a) — Quantitative Base-`2` `k`-Digit Prefix Compressed-Collatz Benford's Law
(`O((log X)^{-1/16})`) via `κ = 7.39`**. -/
theorem comp_ensemble_base2_benford_quant_inv16 {k D : ℕ} (hk : 1 ≤ k)
    (hD_lo : 2 ^ (k - 1) ≤ D) (hD_hi : D < 2 ^ k)
    {c_lo ε : ℝ} (hlo : 0 < c_lo) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X m : ℕ}, 3 ≤ X → c_lo * Real.log (X : ℝ) ≤ (m : ℝ) →
        m ≤ ⌊(1 - ε) * logBase 2 (X : ℝ)⌋₊ →
        |probIcc X (fun n => leadingPrefix 2 k (compIter m n) = D) -
          logBase 2 (((D + 1 : ℕ) : ℝ) / (D : ℝ))| ≤
          K * (Real.log (X : ℝ)) ^ (-(1 / 16 : ℝ)) := by
  obtain ⟨K_m, hKm, hq⟩ := comp_ensemble_base2_mantissa_quant hlo hε0 hε1
  obtain ⟨K_ε, hKε, hdec⟩ := exp_neg_mul_le_rpow_neg_ebl 1 (c := ε) hε0
  set K : ℝ := K_m + ((2 ^ (k - 1) : ℕ) : ℝ) * K_ε
  refine ⟨K, by positivity, fun {X m} hX3 hm_lo hm_hi => ?_⟩
  have hlog2 : 0 < Real.log ((2 : ℕ) : ℝ) := log_base_pos (by decide)
  have hlog2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hlogX_ge1 : 1 ≤ Real.log (X : ℝ) := by
    have h3e : Real.exp 1 < (3 : ℝ) := by linarith only [Real.exp_one_lt_d9]
    have h3X : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
    have := Real.log_le_log (Real.exp_pos 1) (le_trans h3e.le h3X)
    rwa [Real.log_exp] at this
  have hD_pos : 0 < D := lt_of_lt_of_le (Nat.pow_pos (by decide)) hD_lo
  set α : ℝ := logBase 2 (D : ℝ) - ((k - 1 : ℕ) : ℝ)
  set β : ℝ := logBase 2 ((D + 1 : ℕ) : ℝ) - ((k - 1 : ℕ) : ℝ)
  have hα0 : 0 ≤ α := by
    dsimp only [α, logBase]; rw [sub_nonneg, le_div_iff₀ hlog2]
    have h1 : ((2 ^ (k - 1) : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_lo
    have hlog := Real.log_le_log (by positivity) h1
    rw [Nat.cast_pow, Real.log_pow] at hlog; exact hlog
  have hαβ : α < β := by
    dsimp only [α, β, logBase]
    have hlt : (D : ℝ) < ((D + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hlog := Real.log_lt_log (by positivity) hlt
    linarith [div_lt_div_of_pos_right hlog hlog2]
  have hβ1 : β ≤ 1 := by
    dsimp only [β, logBase]; rw [sub_le_iff_le_add, div_le_iff₀ hlog2]
    have h1 : ((D + 1 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hD_hi
    have hlog := Real.log_le_log (by positivity) h1
    rw [Nat.cast_pow, Real.log_pow] at hlog
    have hk_eq : (k : ℝ) = 1 + ((k - 1 : ℕ) : ℝ) := by
      have : k = 1 + (k - 1) := by omega
      exact_mod_cast this
    rw [hk_eq] at hlog; exact hlog
  have hba_eq : β - α = logBase 2 (((D + 1 : ℕ) : ℝ) / (D : ℝ)) := by
    dsimp only [α, β, logBase]; rw [Real.log_div (by positivity) (by positivity)]; ring
  have hres := hq (by omega) hm_lo hm_hi hα0 hαβ hβ1
  rw [hba_eq] at hres
  have hprob_diff : |probIcc X (fun n => leadingPrefix 2 k (compIter m n) = D) -
      probIcc X (fun n => α ≤ mantissa 2 (compIter m n) ∧ mantissa 2 (compIter m n) < β)| ≤
      probIcc X (fun n => compIter m n < 2 ^ (k - 1)) := by
    set S := Finset.Icc 1 X
    set P1 : ℕ → Prop := fun n => leadingPrefix 2 k (compIter m n) = D
    set P2 : ℕ → Prop := fun n => α ≤ mantissa 2 (compIter m n) ∧ mantissa 2 (compIter m n) < β
    set BadP : ℕ → Prop := fun n => compIter m n < 2 ^ (k - 1)
    have hiff : ∀ n ∈ S, ¬ BadP n → (P1 n ↔ P2 n) := fun n _ hnb =>
      leadingPrefix_eq_iff_mantissa_mem (by decide) hk hD_lo (not_lt.mp hnb)
    have h1 : ((S.filter P1).card : ℝ) ≤ ((S.filter P2).card : ℝ) + ((S.filter BadP).card : ℝ) := by
      have hsub : S.filter P1 ⊆ (S.filter P2) ∪ (S.filter BadP) := by
        intro n hn; rcases Finset.mem_filter.mp hn with ⟨hnS, hP1⟩
        by_cases hB : BadP n
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnS, hB⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnS, (hiff n hnS hB).mp hP1⟩)
      exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have h2 : ((S.filter P2).card : ℝ) ≤ ((S.filter P1).card : ℝ) + ((S.filter BadP).card : ℝ) := by
      have hsub : S.filter P2 ⊆ (S.filter P1) ∪ (S.filter BadP) := by
        intro n hn; rcases Finset.mem_filter.mp hn with ⟨hnS, hP2⟩
        by_cases hB : BadP n
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnS, hB⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnS, (hiff n hnS hB).mpr hP2⟩)
      exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    unfold probIcc
    have hc1 : (@Finset.filter _ P1 (Classical.decPred _) S).card = (S.filter P1).card :=
      filter_card_eq_of_iff S fun _ _ => Iff.rfl
    have hc2 : (@Finset.filter _ P2 (Classical.decPred _) S).card = (S.filter P2).card :=
      filter_card_eq_of_iff S fun _ _ => Iff.rfl
    have hcB : (@Finset.filter _ BadP (Classical.decPred _) S).card = (S.filter BadP).card :=
      filter_card_eq_of_iff S fun _ _ => Iff.rfl
    rw [← sub_div, abs_div, abs_of_pos hX_pos, div_le_div_iff_of_pos_right hX_pos, abs_le]
    change -((@Finset.filter _ BadP (Classical.decPred _) S).card : ℝ) ≤
        ((@Finset.filter _ P1 (Classical.decPred _) S).card : ℝ) -
        ((@Finset.filter _ P2 (Classical.decPred _) S).card : ℝ) ∧
      ((@Finset.filter _ P1 (Classical.decPred _) S).card : ℝ) -
        ((@Finset.filter _ P2 (Classical.decPred _) S).card : ℝ) ≤
        ((@Finset.filter _ BadP (Classical.decPred _) S).card : ℝ)
    rw [hc1, hc2, hcB]
    constructor <;> linarith only [h1, h2]
  have h2m_div : ((2 ^ m : ℕ) : ℝ) / (X : ℝ) ≤ K_ε * (Real.log (X : ℝ)) ^ (-(1 / 16 : ℝ)) := by
    have hm_leX : (m : ℝ) ≤ (1 - ε) * (Real.log (X : ℝ) / Real.log 2) := by
      have hfl := Nat.floor_le (mul_nonneg (show (0 : ℝ) ≤ 1 - ε by linarith only [hε1]) (div_nonneg hlogX_pos.le hlog2'.le))
      have h1 : (m : ℝ) ≤ (⌊(1 - ε) * logBase 2 (X : ℝ)⌋₊ : ℝ) := by exact_mod_cast hm_hi
      unfold logBase at h1; rw [Nat.cast_ofNat] at h1
      exact le_trans h1 hfl
    have hmlog2 : (m : ℝ) * Real.log 2 ≤ (1 - ε) * Real.log (X : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hm_leX hlog2'.le
      rwa [mul_div_assoc', div_mul_cancel₀ _ hlog2'.ne'] at h1
    have h2m_eq : ((2 ^ m : ℕ) : ℝ) = Real.exp ((m : ℝ) * Real.log 2) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.log_pow, Real.exp_log (by positivity)]
    have hX_eq : (X : ℝ) = Real.exp (Real.log (X : ℝ)) := (Real.exp_log hX_pos).symm
    have h1 : ((2 ^ m : ℕ) : ℝ) / (X : ℝ) ≤ Real.exp (-ε * Real.log (X : ℝ)) := by
      conv_lhs => rw [h2m_eq, hX_eq, ← Real.exp_sub]
      exact Real.exp_le_exp.mpr (by linarith only [hmlog2])
    have h2 := hdec (Real.log (X : ℝ)) hlogX_pos
    rw [Nat.cast_one] at h2
    have h3 : (Real.log (X : ℝ)) ^ (-(1 : ℝ)) ≤ (Real.log (X : ℝ)) ^ (-(1 / 16 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (by norm_num)
    exact le_trans (le_trans h1 h2) (mul_le_mul_of_nonneg_left h3 hKε.le)
  have hbad_le : probIcc X (fun n => compIter m n < 2 ^ (k - 1)) ≤
      ((2 ^ (k - 1) : ℕ) : ℝ) * K_ε * (Real.log (X : ℝ)) ^ (-(1 / 16 : ℝ)) := by
    have h1 := probIcc_compIter_lt_le (X := X) (m := m) (B := 2 ^ (k - 1)) (by omega)
    have h2 := mul_le_mul_of_nonneg_left h2m_div (show 0 ≤ ((2 ^ (k - 1) : ℕ) : ℝ) by positivity)
    linarith only [h1, h2]
  have htri : |probIcc X (fun n => leadingPrefix 2 k (compIter m n) = D) -
      logBase 2 (((D + 1 : ℕ) : ℝ) / (D : ℝ))| ≤
      |probIcc X (fun n => leadingPrefix 2 k (compIter m n) = D) -
        probIcc X (fun n => α ≤ mantissa 2 (compIter m n) ∧ mantissa 2 (compIter m n) < β)| +
      |probIcc X (fun n => α ≤ mantissa 2 (compIter m n) ∧ mantissa 2 (compIter m n) < β) -
        logBase 2 (((D + 1 : ℕ) : ℝ) / (D : ℝ))| := abs_sub_le _ _ _
  have hK_eq : K * (Real.log (X : ℝ)) ^ (-(1 / 16 : ℝ)) =
      K_m * (Real.log (X : ℝ)) ^ (-(1 / 16 : ℝ)) +
      ((2 ^ (k - 1) : ℕ) : ℝ) * K_ε * (Real.log (X : ℝ)) ^ (-(1 / 16 : ℝ)) := by
    dsimp only [K]; ring
  linarith only [htri, hprob_diff, hbad_le, hres, hK_eq]

/-- **Theorem 4.9(b) — `O((log X)^{-1/17})` Quantitative Base-`2` `k`-Digit Prefix Compressed-Collatz
Benford's Law via `κ = 7.39`**. -/
theorem comp_ensemble_base2_benford_quant {k D : ℕ} (hk : 1 ≤ k)
    (hD_lo : 2 ^ (k - 1) ≤ D) (hD_hi : D < 2 ^ k)
    {c_lo ε : ℝ} (hlo : 0 < c_lo) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X m : ℕ}, 3 ≤ X → c_lo * Real.log (X : ℝ) ≤ (m : ℝ) →
        m ≤ ⌊(1 - ε) * logBase 2 (X : ℝ)⌋₊ →
        |probIcc X (fun n => leadingPrefix 2 k (compIter m n) = D) -
          logBase 2 (((D + 1 : ℕ) : ℝ) / (D : ℝ))| ≤
          K * (Real.log (X : ℝ)) ^ (-(1 / 17 : ℝ)) := by
  obtain ⟨K, hK, hq⟩ := comp_ensemble_base2_benford_quant_inv16 hk hD_lo hD_hi hlo hε0 hε1
  refine ⟨K, hK, fun {X m} hX3 hm_lo hm_hi => ?_⟩
  have hlog_ge1 : 1 ≤ Real.log (X : ℝ) := by
    have h3e : Real.exp 1 < (3 : ℝ) := by linarith only [Real.exp_one_lt_d9]
    have h3X : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
    have := Real.log_le_log (Real.exp_pos 1) (le_trans h3e.le h3X)
    rwa [Real.log_exp] at this
  have hpow : (Real.log (X : ℝ)) ^ (-(1 / 16 : ℝ)) ≤ (Real.log (X : ℝ)) ^ (-(1 / 17 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by norm_num)
  exact le_trans (hq hX3 hm_lo hm_hi) (mul_le_mul_of_nonneg_left hpow hK.le)

end CompressedCollatzEnsembleBenford



/-!
## 5. Sharp Non-Power Failure Dichotomy (`b = 2^r` Fails for Syracuse, `b = 3^r` Fails for Compressed)
-/

section SharpNonPowerDichotomy

/-- Elementary quadratic remainder bound for `exp(i θ)` at `θ ≥ 0`:
`‖Complex.exp (Complex.I * θ) - (1 + Complex.I * θ)‖ ≤ 3 * θ^2`. -/
private theorem norm_exp_I_sub_one_add_le {θ : ℝ} (hθ : 0 ≤ θ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - (1 + Complex.I * (θ : ℂ))‖ ≤ 3 * θ ^ 2 := by
  set z : ℂ := Complex.exp (Complex.I * (θ : ℂ)) - (1 + Complex.I * (θ : ℂ))
  have hre_eq : z.re = Real.cos θ - 1 := by
    dsimp only [z]
    rw [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.I_mul_re, Complex.ofReal_im,
        neg_zero, add_zero, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  have him_eq : z.im = Real.sin θ - θ := by
    dsimp only [z]
    rw [Complex.sub_im, Complex.add_im, Complex.one_im, Complex.I_mul_im, Complex.ofReal_re,
        zero_add, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
  have hre_abs : |z.re| ≤ θ ^ 2 / 2 := by
    rw [hre_eq]
    have hcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      have h2 : Real.cos θ = Real.cos (2 * (θ / 2)) := by ring_nf
      rw [h2, Real.cos_two_mul]
      have hcs := Real.cos_sq_add_sin_sq (θ / 2)
      linarith only [hcs]
    have hsin_le : |Real.sin (θ / 2)| ≤ θ / 2 := by
      have h1 := Real.abs_sin_le_abs (x := θ / 2)
      have h2 : |θ / 2| = θ / 2 := abs_of_nonneg (by linarith only [hθ])
      linarith only [h1, h2]
    have hsin_sq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
      rwa [sq_abs] at hsq
    rw [abs_sub_comm, abs_of_nonneg (by linarith only [Real.cos_le_one θ])]
    nlinarith only [hcos, hsin_sq]
  have him_abs : |z.im| ≤ 2 * θ ^ 2 := by
    rw [him_eq]
    by_cases h0 : θ = 0
    · subst h0; simp
    · have hpos : 0 < θ := lt_of_le_of_ne hθ (Ne.symm h0)
      by_cases hle1 : θ ≤ 1
      · have h1 := Real.sin_le hθ
        have h2 := Real.sin_gt_sub_cube hpos
        rw [abs_sub_comm, abs_of_nonneg (by linarith only [h1])]
        have hcu : θ ^ 3 ≤ θ ^ 2 := by nlinarith only [hθ, hle1]
        linarith only [h2, hcu, sq_nonneg θ]
      · push Not at hle1
        have h1 : |Real.sin θ - θ| ≤ |Real.sin θ| + |θ| := abs_sub _ _
        have h2 : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
        have h3 : |θ| = θ := abs_of_nonneg hθ
        nlinarith only [h1, h2, h3, hle1]
  have hsq : ‖z‖ ^ 2 ≤ (3 * θ ^ 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hr2 : z.re * z.re ≤ (θ ^ 2 / 2) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hre_abs 2
      rw [sq_abs, sq] at this; exact this
    have hi2 : z.im * z.im ≤ (2 * θ ^ 2) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) him_abs 2
      rw [sq_abs, sq] at this; exact this
    nlinarith only [hr2, hi2]
  have hnn1 : 0 ≤ ‖z‖ := norm_nonneg z
  have hnn2 : 0 ≤ 3 * θ ^ 2 := by positivity
  nlinarith only [hsq, hnn1, hnn2]

/-- Elementary harmonic-sum upper bound `∑_{n=1}^X (1 / n) ≤ 1 + log X` for all `X ≥ 1`. -/
private theorem sum_inv_Icc_le_one_add_log :
    ∀ {X : ℕ}, 1 ≤ X → ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (X : ℝ) := by
  intro X
  induction X with
  | zero => intro h; omega
  | succ X ih =>
    intro _
    by_cases hX0 : X = 0
    · subst hX0; simp
    · have hX1 : 1 ≤ X := by omega
      have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
      have hX1_pos : (0 : ℝ) < ((X + 1 : ℕ) : ℝ) := by positivity
      have hsplit : Finset.Icc 1 (X + 1) = insert (X + 1) (Finset.Icc 1 X) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : X + 1 ∉ Finset.Icc 1 X := by simp
      rw [hsplit, Finset.sum_insert hnotmem]
      have hih := ih hX1
      have hstep : (1 : ℝ) / ((X + 1 : ℕ) : ℝ) ≤ Real.log ((X + 1 : ℕ) : ℝ) - Real.log (X : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hX_pos hX1_pos)
        rw [Real.log_div hX_pos.ne' hX1_pos.ne'] at h1
        have h2 : (X : ℝ) / ((X + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((X + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [hX1_pos.ne']; ring
        linarith only [h1, h2]
      linarith only [hih, hstep]

private theorem sum_Icc_telescope (f : ℕ → ℂ) :
    ∀ X : ℕ, ∑ n ∈ Finset.Icc 1 X, (f (n + 1) - f n) = f (X + 1) - f 1 := by
  intro X
  induction X with
  | zero => simp
  | succ X ih =>
    have hsplit : Finset.Icc 1 (X + 1) = insert (X + 1) (Finset.Icc 1 X) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : X + 1 ∉ Finset.Icc 1 X := by simp
    rw [hsplit, Finset.sum_insert hnotmem, ih]; ring

private theorem sum_range_telescope (f : ℕ → ℂ) :
    ∀ M : ℕ, ∑ k ∈ Finset.range M, (f (k + 1) - f k) = f M - f 0 := by
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]; ring

/-- **Theorem 5.1(a) — Elementary Telescoping Lower Bound on `‖(1/X) ∑_{n=1}^X eUnit(logBase b n)‖`**:
for every base `b ≥ 2` and every `X ≥ 1`, letting `ω = 2π / log b`,
`1 / √(1 + ω^2) - (6 * ω^2 + 2 * ω) * (1 + log X) / X ≤ ‖(1/X) ∑_{n=1}^X eUnit (logBase b n)‖`! -/
theorem weyl_logBase_Icc_lower {b : ℕ} (hb : 2 ≤ b) {X : ℕ} (hX : 1 ≤ X) :
    1 / Real.sqrt (1 + (2 * Real.pi / Real.log (b : ℝ)) ^ 2) -
      (6 * (2 * Real.pi / Real.log (b : ℝ)) ^ 2 + 2 * (2 * Real.pi / Real.log (b : ℝ))) *
        (1 + Real.log (X : ℝ)) / (X : ℝ) ≤
      ‖(((1 / (X : ℝ) : ℝ) : ℂ) * ∑ n ∈ Finset.Icc 1 X, eUnit (logBase b (n : ℝ)))‖ := by
  have hlogb : 0 < Real.log (b : ℝ) := log_base_pos hb
  set ω : ℝ := 2 * Real.pi / Real.log (b : ℝ)
  have hω_pos : 0 < ω := by dsimp only [ω]; positivity
  set f : ℕ → ℂ := fun n => (n : ℂ) * eUnit (logBase b (n : ℝ))
  have htele : ∑ n ∈ Finset.Icc 1 X, (f (n + 1) - f n) = f (X + 1) - f 1 := sum_Icc_telescope f X
  have htele_norm : (X : ℝ) ≤ ‖f (X + 1) - f 1‖ := by
    have h1 : ‖f (X + 1)‖ - ‖f 1‖ ≤ ‖f (X + 1) - f 1‖ := norm_sub_norm_le _ _
    have hfX : ‖f (X + 1)‖ = (X : ℝ) + 1 := by
      dsimp only [f]; rw [norm_mul, eUnit_norm, mul_one, Complex.norm_natCast]; push_cast; ring
    have hf1 : ‖f 1‖ = 1 := by
      dsimp only [f]; rw [norm_mul, eUnit_norm, mul_one, Nat.cast_one, norm_one]
    linarith only [h1, hfX, hf1]
  have hstep_err : ∀ n ∈ Finset.Icc 1 X,
      ‖(f (n + 1) - f n) - ((1 : ℂ) + Complex.I * (ω : ℂ)) * eUnit (logBase b (n : ℝ))‖ ≤
        (6 * ω ^ 2 + 2 * ω) * ((1 : ℝ) / (n : ℝ)) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    set δ : ℝ := Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ))
    have hδ_nn : 0 ≤ δ := Real.log_nonneg ((one_le_div hn_pos).mpr (by push_cast; linarith only [hn_pos]))
    have hδ_le : δ ≤ 1 / (n : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
      have h2 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by push_cast; field_simp [hn_pos.ne']; ring
      linarith only [h1, h2]
    have hδ_ge : 1 / ((n + 1 : ℕ) : ℝ) ≤ δ := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
      rw [Real.log_div hn_pos.ne' hn1_pos.ne'] at h1
      have h2 : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -(1 / ((n + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hn1_pos.ne']; ring
      have hδ_eq : δ = Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := Real.log_div hn1_pos.ne' hn_pos.ne'
      linarith only [h1, h2, hδ_eq]
    have hδ_diff : |δ - 1 / (n : ℝ)| ≤ 1 / (n : ℝ) ^ 2 := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith only [hδ_le])]
      have h1 : 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) = 1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hn_pos.ne', hn1_pos.ne']; ring
      have h2 : 1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) ≤ 1 / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by push_cast; nlinarith only [hn_pos])
      linarith only [hδ_ge, h1, h2]
    have he_next : eUnit (logBase b ((n + 1 : ℕ) : ℝ)) =
        eUnit (logBase b (n : ℝ)) * Complex.exp (Complex.I * ((ω * δ : ℝ) : ℂ)) := by
      unfold eUnit logBase
      rw [← Complex.exp_add]
      congr 1
      have hlog_add : Real.log ((n + 1 : ℕ) : ℝ) = Real.log (n : ℝ) + δ := by
        dsimp only [δ]; rw [Real.log_div hn1_pos.ne' hn_pos.ne']; ring
      rw [hlog_add]
      dsimp only [ω]; push_cast; field_simp [hlogb.ne']
    have hdiff_id : (f (n + 1) - f n) - ((1 : ℂ) + Complex.I * (ω : ℂ)) * eUnit (logBase b (n : ℝ)) =
        eUnit (logBase b (n : ℝ)) *
          ((((n + 1 : ℕ) : ℂ) * (Complex.exp (Complex.I * ((ω * δ : ℝ) : ℂ)) - (1 + Complex.I * ((ω * δ : ℝ) : ℂ)))) +
           ((n : ℂ) * Complex.I * (ω : ℂ) * ((δ - 1 / (n : ℝ) : ℝ) : ℂ)) +
           (Complex.I * (ω : ℂ) * (δ : ℂ))) := by
      dsimp only [f]; rw [he_next]
      have hnr : ((n : ℂ) : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
      push_cast; field_simp [hnr]; ring
    rw [hdiff_id, norm_mul, eUnit_norm, one_mul]
    have hT1 : ‖((n + 1 : ℕ) : ℂ) *
        (Complex.exp (Complex.I * ((ω * δ : ℝ) : ℂ)) - (1 + Complex.I * ((ω * δ : ℝ) : ℂ)))‖ ≤
        6 * ω ^ 2 * ((1 : ℝ) / (n : ℝ)) := by
      rw [norm_mul, Complex.norm_natCast]
      have h1 := norm_exp_I_sub_one_add_le (mul_nonneg hω_pos.le hδ_nn)
      have h2 : 3 * (ω * δ) ^ 2 ≤ 3 * ω ^ 2 * (1 / (n : ℝ) ^ 2) := by
        have hsq := pow_le_pow_left₀ hδ_nn hδ_le 2
        rw [div_pow, one_pow] at hsq
        rw [mul_pow]
        nlinarith only [hsq, hω_pos]
      have h3 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
        have : n + 1 ≤ 2 * n := by omega
        exact_mod_cast this
      have h4 : ((n + 1 : ℕ) : ℝ) * (3 * ω ^ 2 * (1 / (n : ℝ) ^ 2)) ≤ 6 * ω ^ 2 * (1 / (n : ℝ)) := by
        have h5 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 3 * ω ^ 2 * (1 / (n : ℝ) ^ 2))
        have hrew : 2 * (n : ℝ) * (3 * ω ^ 2 * (1 / (n : ℝ) ^ 2)) = 6 * ω ^ 2 * (1 / (n : ℝ)) := by
          field_simp [hn_pos.ne']; ring
        linarith only [h5, hrew]
      exact le_trans (mul_le_mul_of_nonneg_left (le_trans h1 h2) (by positivity)) h4
    have hT2 : ‖(n : ℂ) * Complex.I * (ω : ℂ) * ((δ - 1 / (n : ℝ) : ℝ) : ℂ)‖ ≤ ω * ((1 : ℝ) / (n : ℝ)) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg hω_pos.le, Complex.norm_real, Real.norm_eq_abs]
      have h1 := mul_le_mul_of_nonneg_left hδ_diff (by positivity : 0 ≤ (n : ℝ) * ω)
      have hrew : (n : ℝ) * ω * (1 / (n : ℝ) ^ 2) = ω * (1 / (n : ℝ)) := by field_simp [hn_pos.ne']
      linarith only [h1, hrew]
    have hT3 : ‖Complex.I * (ω : ℂ) * (δ : ℂ)‖ ≤ ω * ((1 : ℝ) / (n : ℝ)) := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hω_pos.le, Complex.norm_real, Real.norm_of_nonneg hδ_nn]
      exact mul_le_mul_of_nonneg_left hδ_le hω_pos.le
    calc ‖(((n + 1 : ℕ) : ℂ) * (Complex.exp (Complex.I * ((ω * δ : ℝ) : ℂ)) - (1 + Complex.I * ((ω * δ : ℝ) : ℂ)))) +
          ((n : ℂ) * Complex.I * (ω : ℂ) * ((δ - 1 / (n : ℝ) : ℝ) : ℂ)) +
          (Complex.I * (ω : ℂ) * (δ : ℂ))‖
        ≤ ‖(((n + 1 : ℕ) : ℂ) * (Complex.exp (Complex.I * ((ω * δ : ℝ) : ℂ)) - (1 + Complex.I * ((ω * δ : ℝ) : ℂ)))) +
            ((n : ℂ) * Complex.I * (ω : ℂ) * ((δ - 1 / (n : ℝ) : ℝ) : ℂ))‖ +
          ‖Complex.I * (ω : ℂ) * (δ : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖((n + 1 : ℕ) : ℂ) * (Complex.exp (Complex.I * ((ω * δ : ℝ) : ℂ)) - (1 + Complex.I * ((ω * δ : ℝ) : ℂ)))‖ +
          ‖(n : ℂ) * Complex.I * (ω : ℂ) * ((δ - 1 / (n : ℝ) : ℝ) : ℂ)‖ +
          ‖Complex.I * (ω : ℂ) * (δ : ℂ)‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (6 * ω ^ 2 + 2 * ω) * ((1 : ℝ) / (n : ℝ)) := by linarith only [hT1, hT2, hT3]
  have herr_tot : ‖(f (X + 1) - f 1) -
      ((1 : ℂ) + Complex.I * (ω : ℂ)) * ∑ n ∈ Finset.Icc 1 X, eUnit (logBase b (n : ℝ))‖ ≤
      (6 * ω ^ 2 + 2 * ω) * (1 + Real.log (X : ℝ)) := by
    rw [← htele, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ n ∈ Finset.Icc 1 X,
          ‖(f (n + 1) - f n) - ((1 : ℂ) + Complex.I * (ω : ℂ)) * eUnit (logBase b (n : ℝ))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 X, ((6 * ω ^ 2 + 2 * ω) * ((1 : ℝ) / (n : ℝ))) :=
        Finset.sum_le_sum hstep_err
      _ = (6 * ω ^ 2 + 2 * ω) * ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (6 * ω ^ 2 + 2 * ω) * (1 + Real.log (X : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_Icc_le_one_add_log hX) (by positivity)
  have h1iω_norm : ‖(1 : ℂ) + Complex.I * (ω : ℂ)‖ = Real.sqrt (1 + ω ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.I_mul_re, Complex.I_mul_im, Complex.ofReal_re, Complex.ofReal_im,
      neg_zero, add_zero, zero_add]
    congr 1; ring
  have hsqrt_ge1 : 1 ≤ Real.sqrt (1 + ω ^ 2) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + ω ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hω_pos])
  have hsqrt_pos : 0 < Real.sqrt (1 + ω ^ 2) := by linarith only [hsqrt_ge1]
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hrev := norm_sub_norm_le (f (X + 1) - f 1)
    (((1 : ℂ) + Complex.I * (ω : ℂ)) * ∑ n ∈ Finset.Icc 1 X, eUnit (logBase b (n : ℝ)))
  rw [norm_mul, h1iω_norm] at hrev
  have hsum_lo : (X : ℝ) - (6 * ω ^ 2 + 2 * ω) * (1 + Real.log (X : ℝ)) ≤
      Real.sqrt (1 + ω ^ 2) * ‖∑ n ∈ Finset.Icc 1 X, eUnit (logBase b (n : ℝ))‖ := by
    linarith only [htele_norm, herr_tot, hrev]
  have hdiv := div_le_div_of_nonneg_right hsum_lo (mul_pos hX_pos hsqrt_pos).le
  have hrhs_eq : (Real.sqrt (1 + ω ^ 2) * ‖∑ n ∈ Finset.Icc 1 X, eUnit (logBase b (n : ℝ))‖) /
      ((X : ℝ) * Real.sqrt (1 + ω ^ 2)) =
      ‖(((1 / (X : ℝ) : ℝ) : ℂ) * ∑ n ∈ Finset.Icc 1 X, eUnit (logBase b (n : ℝ)))‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp [hX_pos.ne', hsqrt_pos.ne']
  have hlhs_ge : 1 / Real.sqrt (1 + ω ^ 2) - (6 * ω ^ 2 + 2 * ω) * (1 + Real.log (X : ℝ)) / (X : ℝ) ≤
      ((X : ℝ) - (6 * ω ^ 2 + 2 * ω) * (1 + Real.log (X : ℝ))) / ((X : ℝ) * Real.sqrt (1 + ω ^ 2)) := by
    rw [sub_div]
    have h1 : (X : ℝ) / ((X : ℝ) * Real.sqrt (1 + ω ^ 2)) = 1 / Real.sqrt (1 + ω ^ 2) := by
      field_simp [hX_pos.ne', hsqrt_pos.ne']
    have h2 : (6 * ω ^ 2 + 2 * ω) * (1 + Real.log (X : ℝ)) / ((X : ℝ) * Real.sqrt (1 + ω ^ 2)) ≤
        (6 * ω ^ 2 + 2 * ω) * (1 + Real.log (X : ℝ)) / (X : ℝ) := by
      have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
      exact div_le_div_of_nonneg_left (by positivity) hX_pos
        (by nlinarith only [hX_pos, hsqrt_ge1])
    linarith only [h1, h2]
  linarith only [hdiv, hrhs_eq, hlhs_ge]

/-- **Theorem 5.1(b) — Elementary Telescoping Lower Bound on `oddIcc X`**:
for every base `b ≥ 2` and every `X ≥ 1`, letting `ω = 2π / log b`,
`1 / √(1 + ω^2) - (18 * ω^2 + 4 * ω) * (1 + log X) / (oddIcc X).card ≤ ‖(1/|oddIcc X|) ∑_{n ∈ oddIcc X} eUnit (logBase b n)‖`! -/
theorem weyl_logBase_oddIcc_lower {b : ℕ} (hb : 2 ≤ b) {X : ℕ} (hX : 1 ≤ X) :
    1 / Real.sqrt (1 + (2 * Real.pi / Real.log (b : ℝ)) ^ 2) -
      (18 * (2 * Real.pi / Real.log (b : ℝ)) ^ 2 + 4 * (2 * Real.pi / Real.log (b : ℝ))) *
        (1 + Real.log (X : ℝ)) / ((oddIcc X).card : ℝ) ≤
      ‖(((1 / ((oddIcc X).card : ℝ) : ℝ) : ℂ) * ∑ n ∈ oddIcc X, eUnit (logBase b (n : ℝ)))‖ := by
  have hlogb : 0 < Real.log (b : ℝ) := log_base_pos hb
  set ω : ℝ := 2 * Real.pi / Real.log (b : ℝ)
  have hω_pos : 0 < ω := by dsimp only [ω]; positivity
  set M : ℕ := (X + 1) / 2
  have hM_card : (oddIcc X).card = M := oddIcc_card_eq X
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hodd_sum : ∑ n ∈ oddIcc X, eUnit (logBase b (n : ℝ)) =
      ∑ k ∈ Finset.range M, eUnit (logBase b ((2 * k + 1 : ℕ) : ℝ)) := by
    refine (Finset.sum_nbij (fun k => 2 * k + 1) ?_ ?_ ?_ (fun _ _ => rfl)).symm
    · intro k hk
      have hkM : k < M := Finset.mem_range.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by dsimp only [M] at hkM; omega⟩,
        ⟨k, rfl⟩⟩
    · intro k₁ _ k₂ _ heq; dsimp only at heq; omega
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnIcc, ⟨k, rfl⟩⟩
      have hnX : 2 * k + 1 ≤ X := (Finset.mem_Icc.mp hnIcc).2
      exact ⟨k, Finset.mem_range.mpr (by dsimp only [M]; omega), rfl⟩
  set g : ℕ → ℂ := fun k => ((2 * k + 1 : ℕ) : ℂ) * eUnit (logBase b ((2 * k + 1 : ℕ) : ℝ))
  have htele : ∑ k ∈ Finset.range M, (g (k + 1) - g k) = g M - g 0 := sum_range_telescope g M
  have htele_norm : 2 * (M : ℝ) ≤ ‖g M - g 0‖ := by
    have h1 := norm_sub_norm_le (g M) (g 0)
    have hgM : ‖g M‖ = 2 * (M : ℝ) + 1 := by
      dsimp only [g]; rw [norm_mul, eUnit_norm, mul_one, Complex.norm_natCast]; push_cast; ring
    have hg0 : ‖g 0‖ = 1 := by
      dsimp only [g]; rw [norm_mul, eUnit_norm, mul_one, Complex.norm_natCast]; norm_num
    linarith only [h1, hgM, hg0]
  have hstep_err : ∀ k ∈ Finset.range M,
      ‖(g (k + 1) - g k) - (2 : ℂ) * ((1 : ℂ) + Complex.I * (ω : ℂ)) *
          eUnit (logBase b ((2 * k + 1 : ℕ) : ℝ))‖ ≤
        (36 * ω ^ 2 + 8 * ω) * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
    intro k _
    set n : ℕ := 2 * k + 1
    have hn1 : 1 ≤ n := by dsimp only [n]; omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn2_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hk1_le_n : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      have : k + 1 ≤ n := by dsimp only [n]; omega
      exact_mod_cast this
    set δ : ℝ := Real.log (((n + 2 : ℕ) : ℝ) / (n : ℝ))
    have hδ_nn : 0 ≤ δ := Real.log_nonneg ((one_le_div hn_pos).mpr (by push_cast; linarith only [hn_pos]))
    have hδ_le : δ ≤ 2 / (n : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hn2_pos hn_pos)
      have h2 : ((n + 2 : ℕ) : ℝ) / (n : ℝ) - 1 = 2 / (n : ℝ) := by push_cast; field_simp [hn_pos.ne']; ring
      linarith only [h1, h2]
    have hδ_ge : 2 / ((n + 2 : ℕ) : ℝ) ≤ δ := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hn_pos hn2_pos)
      rw [Real.log_div hn_pos.ne' hn2_pos.ne'] at h1
      have h2 : (n : ℝ) / ((n + 2 : ℕ) : ℝ) - 1 = -(2 / ((n + 2 : ℕ) : ℝ)) := by
        push_cast; field_simp [hn2_pos.ne']; ring
      have hδ_eq : δ = Real.log ((n + 2 : ℕ) : ℝ) - Real.log (n : ℝ) := Real.log_div hn2_pos.ne' hn_pos.ne'
      linarith only [h1, h2, hδ_eq]
    have hδ_diff : |δ - 2 / (n : ℝ)| ≤ 4 / (n : ℝ) ^ 2 := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith only [hδ_le])]
      have h1 : 2 / (n : ℝ) - 2 / ((n + 2 : ℕ) : ℝ) = 4 / ((n : ℝ) * ((n + 2 : ℕ) : ℝ)) := by
        push_cast; field_simp [hn_pos.ne', hn2_pos.ne']; ring
      have h2 : 4 / ((n : ℝ) * ((n + 2 : ℕ) : ℝ)) ≤ 4 / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by push_cast; nlinarith only [hn_pos])
      linarith only [hδ_ge, h1, h2]
    have he_next : eUnit (logBase b ((2 * (k + 1) + 1 : ℕ) : ℝ)) =
        eUnit (logBase b (n : ℝ)) * Complex.exp (Complex.I * ((ω * δ : ℝ) : ℂ)) := by
      have h2k : 2 * (k + 1) + 1 = n + 2 := by dsimp only [n]; omega
      rw [h2k]
      unfold eUnit logBase
      rw [← Complex.exp_add]
      congr 1
      have hlog_add : Real.log ((n + 2 : ℕ) : ℝ) = Real.log (n : ℝ) + δ := by
        dsimp only [δ]; rw [Real.log_div hn2_pos.ne' hn_pos.ne']; ring
      rw [hlog_add]
      dsimp only [ω]; push_cast; field_simp [hlogb.ne']
    have hdiff_id : (g (k + 1) - g k) - (2 : ℂ) * ((1 : ℂ) + Complex.I * (ω : ℂ)) *
        eUnit (logBase b (n : ℝ)) =
        eUnit (logBase b (n : ℝ)) *
          ((((n + 2 : ℕ) : ℂ) * (Complex.exp (Complex.I * ((ω * δ : ℝ) : ℂ)) - (1 + Complex.I * ((ω * δ : ℝ) : ℂ)))) +
           ((n : ℂ) * Complex.I * (ω : ℂ) * ((δ - 2 / (n : ℝ) : ℝ) : ℂ)) +
           ((2 : ℂ) * Complex.I * (ω : ℂ) * (δ : ℂ))) := by
      dsimp only [g]; rw [he_next]
      have h2k : (2 * (k + 1) + 1 : ℕ) = n + 2 := by dsimp only [n]; omega
      have h2k0 : (2 * k + 1 : ℕ) = n := rfl
      rw [h2k, h2k0]
      have hnr : ((n : ℂ) : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
      push_cast; field_simp [hnr]; ring
    change ‖(g (k + 1) - g k) - (2 : ℂ) * ((1 : ℂ) + Complex.I * (ω : ℂ)) *
        eUnit (logBase b (n : ℝ))‖ ≤ _
    rw [hdiff_id, norm_mul, eUnit_norm, one_mul]
    have hT1 : ‖((n + 2 : ℕ) : ℂ) *
        (Complex.exp (Complex.I * ((ω * δ : ℝ) : ℂ)) - (1 + Complex.I * ((ω * δ : ℝ) : ℂ)))‖ ≤
        36 * ω ^ 2 * ((1 : ℝ) / (n : ℝ)) := by
      rw [norm_mul, Complex.norm_natCast]
      have h1 := norm_exp_I_sub_one_add_le (mul_nonneg hω_pos.le hδ_nn)
      have h2 : 3 * (ω * δ) ^ 2 ≤ 12 * ω ^ 2 * (1 / (n : ℝ) ^ 2) := by
        have hsq := pow_le_pow_left₀ hδ_nn hδ_le 2
        rw [div_pow] at hsq
        have hsq' : δ ^ 2 ≤ 4 * (1 / (n : ℝ) ^ 2) := by
          have hrew : (2 : ℝ) ^ 2 / (n : ℝ) ^ 2 = 4 * (1 / (n : ℝ) ^ 2) := by ring
          linarith only [hsq, hrew]
        rw [mul_pow]
        nlinarith only [hsq', hω_pos]
      have h3 : ((n + 2 : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by
        have : n + 2 ≤ 3 * n := by omega
        exact_mod_cast this
      have h4 : ((n + 2 : ℕ) : ℝ) * (12 * ω ^ 2 * (1 / (n : ℝ) ^ 2)) ≤ 36 * ω ^ 2 * (1 / (n : ℝ)) := by
        have h5 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 12 * ω ^ 2 * (1 / (n : ℝ) ^ 2))
        have hrew : 3 * (n : ℝ) * (12 * ω ^ 2 * (1 / (n : ℝ) ^ 2)) = 36 * ω ^ 2 * (1 / (n : ℝ)) := by
          field_simp [hn_pos.ne']; ring
        linarith only [h5, hrew]
      exact le_trans (mul_le_mul_of_nonneg_left (le_trans h1 h2) (by positivity)) h4
    have hT2 : ‖(n : ℂ) * Complex.I * (ω : ℂ) * ((δ - 2 / (n : ℝ) : ℝ) : ℂ)‖ ≤ 4 * ω * ((1 : ℝ) / (n : ℝ)) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg hω_pos.le, Complex.norm_real, Real.norm_eq_abs]
      have h1 := mul_le_mul_of_nonneg_left hδ_diff (by positivity : 0 ≤ (n : ℝ) * ω)
      have hrew : (n : ℝ) * ω * (4 / (n : ℝ) ^ 2) = 4 * ω * (1 / (n : ℝ)) := by field_simp [hn_pos.ne']
      linarith only [h1, hrew]
    have hT3 : ‖(2 : ℂ) * Complex.I * (ω : ℂ) * (δ : ℂ)‖ ≤ 4 * ω * ((1 : ℝ) / (n : ℝ)) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg hω_pos.le, Complex.norm_real, Real.norm_of_nonneg hδ_nn]
      have h1 := mul_le_mul_of_nonneg_left hδ_le (by positivity : 0 ≤ 2 * ω)
      have hrew : 2 * ω * (2 / (n : ℝ)) = 4 * ω * (1 / (n : ℝ)) := by ring
      linarith only [h1, hrew]
    have hinv_le : (1 : ℝ) / (n : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) hk1_le_n
    have hmul_le := mul_le_mul_of_nonneg_left hinv_le (by positivity : 0 ≤ 36 * ω ^ 2 + 8 * ω)
    calc ‖(((n + 2 : ℕ) : ℂ) * (Complex.exp (Complex.I * ((ω * δ : ℝ) : ℂ)) - (1 + Complex.I * ((ω * δ : ℝ) : ℂ)))) +
          ((n : ℂ) * Complex.I * (ω : ℂ) * ((δ - 2 / (n : ℝ) : ℝ) : ℂ)) +
          ((2 : ℂ) * Complex.I * (ω : ℂ) * (δ : ℂ))‖
        ≤ ‖(((n + 2 : ℕ) : ℂ) * (Complex.exp (Complex.I * ((ω * δ : ℝ) : ℂ)) - (1 + Complex.I * ((ω * δ : ℝ) : ℂ)))) +
            ((n : ℂ) * Complex.I * (ω : ℂ) * ((δ - 2 / (n : ℝ) : ℝ) : ℂ))‖ +
          ‖(2 : ℂ) * Complex.I * (ω : ℂ) * (δ : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖((n + 2 : ℕ) : ℂ) * (Complex.exp (Complex.I * ((ω * δ : ℝ) : ℂ)) - (1 + Complex.I * ((ω * δ : ℝ) : ℂ)))‖ +
          ‖(n : ℂ) * Complex.I * (ω : ℂ) * ((δ - 2 / (n : ℝ) : ℝ) : ℂ)‖ +
          ‖(2 : ℂ) * Complex.I * (ω : ℂ) * (δ : ℂ)‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (36 * ω ^ 2 + 8 * ω) * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by linarith only [hT1, hT2, hT3, hmul_le]
  have hsum_inv_range : ∑ k ∈ Finset.range M, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 + Real.log (X : ℝ) := by
    have heq : ∑ k ∈ Finset.range M, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) =
        ∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (j : ℝ) := by
      refine Finset.sum_nbij (fun k => k + 1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro k hk; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩
      · intro k₁ _ k₂ _ heq; dsimp only at heq; omega
      · intro j hj; rcases Finset.mem_Icc.mp hj with ⟨hj1, hjM⟩
        exact ⟨j - 1, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
    rw [heq]
    have hMX : (M : ℝ) ≤ (X : ℝ) := by
      have : M ≤ X := by dsimp only [M]; omega
      exact_mod_cast this
    have hlog_le : Real.log (M : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log hM_pos hMX
    linarith only [sum_inv_Icc_le_one_add_log hM1, hlog_le]
  have herr_tot : ‖(g M - g 0) - (2 : ℂ) * ((1 : ℂ) + Complex.I * (ω : ℂ)) *
      ∑ n ∈ oddIcc X, eUnit (logBase b (n : ℝ))‖ ≤
      (36 * ω ^ 2 + 8 * ω) * (1 + Real.log (X : ℝ)) := by
    rw [hodd_sum, ← htele, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ k ∈ Finset.range M,
          ‖(g (k + 1) - g k) - (2 : ℂ) * ((1 : ℂ) + Complex.I * (ω : ℂ)) *
            eUnit (logBase b ((2 * k + 1 : ℕ) : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range M, ((36 * ω ^ 2 + 8 * ω) * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))) :=
        Finset.sum_le_sum hstep_err
      _ = (36 * ω ^ 2 + 8 * ω) * ∑ k ∈ Finset.range M, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ (36 * ω ^ 2 + 8 * ω) * (1 + Real.log (X : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_inv_range (by positivity)
  have h1iω_norm : ‖(1 : ℂ) + Complex.I * (ω : ℂ)‖ = Real.sqrt (1 + ω ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.I_mul_re, Complex.I_mul_im, Complex.ofReal_re, Complex.ofReal_im,
      neg_zero, add_zero, zero_add]
    congr 1; ring
  have hsqrt_ge1 : 1 ≤ Real.sqrt (1 + ω ^ 2) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + ω ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hω_pos])
  have hsqrt_pos : 0 < Real.sqrt (1 + ω ^ 2) := by linarith only [hsqrt_ge1]
  have hrev := norm_sub_norm_le (g M - g 0)
    ((2 : ℂ) * ((1 : ℂ) + Complex.I * (ω : ℂ)) * ∑ n ∈ oddIcc X, eUnit (logBase b (n : ℝ)))
  rw [norm_mul, norm_mul, Complex.norm_ofNat, h1iω_norm] at hrev
  have hsum_lo : 2 * (M : ℝ) - (36 * ω ^ 2 + 8 * ω) * (1 + Real.log (X : ℝ)) ≤
      2 * Real.sqrt (1 + ω ^ 2) * ‖∑ n ∈ oddIcc X, eUnit (logBase b (n : ℝ))‖ := by
    linarith only [htele_norm, herr_tot, hrev]
  have hdiv := div_le_div_of_nonneg_right hsum_lo (by positivity : 0 ≤ 2 * (M : ℝ) * Real.sqrt (1 + ω ^ 2))
  rw [hM_card]
  have hrhs_eq : (2 * Real.sqrt (1 + ω ^ 2) * ‖∑ n ∈ oddIcc X, eUnit (logBase b (n : ℝ))‖) /
      (2 * (M : ℝ) * Real.sqrt (1 + ω ^ 2)) =
      ‖(((1 / (M : ℝ) : ℝ) : ℂ) * ∑ n ∈ oddIcc X, eUnit (logBase b (n : ℝ)))‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp [hM_pos.ne', hsqrt_pos.ne']
  have hlhs_ge : 1 / Real.sqrt (1 + ω ^ 2) - (18 * ω ^ 2 + 4 * ω) * (1 + Real.log (X : ℝ)) / (M : ℝ) ≤
      (2 * (M : ℝ) - (36 * ω ^ 2 + 8 * ω) * (1 + Real.log (X : ℝ))) / (2 * (M : ℝ) * Real.sqrt (1 + ω ^ 2)) := by
    rw [sub_div]
    have h1 : 2 * (M : ℝ) / (2 * (M : ℝ) * Real.sqrt (1 + ω ^ 2)) = 1 / Real.sqrt (1 + ω ^ 2) := by
      field_simp [hM_pos.ne', hsqrt_pos.ne']
    have h2 : (36 * ω ^ 2 + 8 * ω) * (1 + Real.log (X : ℝ)) / (2 * (M : ℝ) * Real.sqrt (1 + ω ^ 2)) =
        (18 * ω ^ 2 + 4 * ω) * (1 + Real.log (X : ℝ)) / ((M : ℝ) * Real.sqrt (1 + ω ^ 2)) := by
      field_simp [hM_pos.ne', hsqrt_pos.ne']; ring
    have h3 : (18 * ω ^ 2 + 4 * ω) * (1 + Real.log (X : ℝ)) / ((M : ℝ) * Real.sqrt (1 + ω ^ 2)) ≤
        (18 * ω ^ 2 + 4 * ω) * (1 + Real.log (X : ℝ)) / (M : ℝ) := by
      have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
      exact div_le_div_of_nonneg_left (by positivity) hM_pos (by nlinarith only [hM_pos, hsqrt_ge1])
    linarith only [h1, h2, h3]
  linarith only [hdiv, hrhs_eq, hlhs_ge]

/-- **Converse Weyl Criterion (Step-Function Obstruction)**: if a nonzero harmonic `h ≠ 0` stays
bounded away from `0` (`∀ᶠ X, c₀ ≤ ‖W(X, h)‖` with `c₀ > 0`), then mantissa interval equidistribution
on `[0, 1]` FAILS! -/
theorem not_mantissa_equidist_of_weyl_lower {S : ℕ → Finset ℕ} {y : ℕ → ℕ → ℝ}
    (hSne : ∀ᶠ X in Filter.atTop, (S X).Nonempty)
    {h : ℤ} (hh : h ≠ 0) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hlow : ∀ᶠ X in Filter.atTop,
      c₀ ≤ ‖(((1 / ((S X).card : ℝ) : ℝ) : ℂ) * ∑ n ∈ S X, eUnit ((h : ℝ) * y X n))‖) :
    ¬ (∀ α β : ℝ, 0 ≤ α → α < β → β ≤ 1 →
        Filter.Tendsto (fun X =>
          (((S X).filter (fun n => α ≤ Int.fract (y X n) ∧ Int.fract (y X n) < β)).card : ℝ) /
            ((S X).card : ℝ)) Filter.atTop (nhds (β - α))) := by
  intro hequi
  have habs_h_pos : (0 : ℝ) < (|h| : ℝ) := abs_pos.mpr (Int.cast_ne_zero.mpr hh)
  set M : ℕ := max (h.natAbs + 1) (⌈8 * Real.pi * (|h| : ℝ) / c₀⌉₊ + 1)
  have hM_gt_h : h.natAbs < M := by
    have : h.natAbs + 1 ≤ M := le_max_left _ _; omega
  have hM_posN : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hM_gt_h
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_posN
  have hmesh_err : 2 * Real.pi * (|h| : ℝ) / (M : ℝ) ≤ c₀ / 4 := by
    have h1 : 8 * Real.pi * (|h| : ℝ) / c₀ ≤ (M : ℝ) := by
      have h2 := Nat.le_ceil (8 * Real.pi * (|h| : ℝ) / c₀)
      have h3 : ⌈8 * Real.pi * (|h| : ℝ) / c₀⌉₊ + 1 ≤ M := le_max_right _ _
      have h4 : (⌈8 * Real.pi * (|h| : ℝ) / c₀⌉₊ : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast h3
      linarith only [h2, h4]
    rw [div_le_iff₀ hM_pos]
    have h2 := (div_le_iff₀ hc₀).mp h1
    linarith only [h2]
  -- Exact zero Riemann sum: `∑_{j < M} (1/M) * eUnit(h * j / M) = 0`.
  have hzero_riemann : ∑ j ∈ Finset.range M, (((1 / (M : ℝ) : ℝ) : ℂ) *
      eUnit ((h : ℝ) * ((j : ℝ) / (M : ℝ)))) = 0 := by
    set ζ : ℂ := eUnit ((h : ℝ) / (M : ℝ))
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      rcases (eUnit_eq_one_iff _).mp h1 with ⟨k, hk⟩
      have hR : (h : ℝ) = (k : ℝ) * (M : ℝ) := by
        have := congrArg (· * (M : ℝ)) hk
        rwa [div_mul_cancel₀ _ hM_pos.ne'] at this
      have hZ : h = k * (M : ℤ) := by exact_mod_cast hR
      have hnat : h.natAbs = k.natAbs * M := by
        have := congrArg Int.natAbs hZ
        simpa [Int.natAbs_mul] using this
      have hk1 : 1 ≤ k.natAbs := by
        by_contra hk0
        have : k.natAbs = 0 := by omega
        rw [this, zero_mul] at hnat
        exact hh (Int.natAbs_eq_zero.mp hnat)
      have hle : M ≤ h.natAbs := by nlinarith only [hnat, hk1]
      omega
    have hζM : ζ ^ M = 1 := by
      dsimp only [ζ]; rw [← eUnit_nat_mul]
      have harg : (M : ℝ) * ((h : ℝ) / (M : ℝ)) = (h : ℝ) := mul_div_cancel₀ _ hM_pos.ne'
      rw [harg, eUnit_int]
    have hsum0 : ∑ j ∈ Finset.range M, ζ ^ j = 0 := by
      have hgm := geom_sum_mul ζ M
      rw [hζM, sub_self] at hgm
      exact (mul_eq_zero.mp hgm).resolve_right (sub_ne_zero.mpr hζ_ne1)
    rw [← Finset.mul_sum]
    have heq_sum : ∑ j ∈ Finset.range M, eUnit ((h : ℝ) * ((j : ℝ) / (M : ℝ))) =
        ∑ j ∈ Finset.range M, ζ ^ j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [ζ]; rw [← eUnit_nat_mul]; congr 1; ring
    rw [heq_sum, hsum0, mul_zero]
  -- By equidistribution on `[j/M, (j+1)/M)`, eventually every bucket frequency is within `c₀ / (4 * M)` of `1/M`.
  have hev_buckets : ∀ᶠ X in Filter.atTop, ∀ j ∈ Finset.range M,
      |(((S X).filter (fun n => (j : ℝ) / (M : ℝ) ≤ Int.fract (y X n) ∧
          Int.fract (y X n) < ((j + 1 : ℕ) : ℝ) / (M : ℝ))).card : ℝ) / ((S X).card : ℝ) -
        1 / (M : ℝ)| < c₀ / (4 * (M : ℝ)) := by
    rw [Filter.eventually_all_finset]
    intro j hj
    have hjM : j < M := Finset.mem_range.mp hj
    have hα0 : 0 ≤ (j : ℝ) / (M : ℝ) := by positivity
    have hαβ : (j : ℝ) / (M : ℝ) < ((j + 1 : ℕ) : ℝ) / (M : ℝ) :=
      div_lt_div_of_pos_right (by push_cast; linarith) hM_pos
    have hβ1 : ((j + 1 : ℕ) : ℝ) / (M : ℝ) ≤ 1 := by
      rw [div_le_one hM_pos]; exact_mod_cast hjM
    have hlim := hequi ((j : ℝ) / (M : ℝ)) (((j + 1 : ℕ) : ℝ) / (M : ℝ)) hα0 hαβ hβ1
    have hdiff_eq : ((j + 1 : ℕ) : ℝ) / (M : ℝ) - (j : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by
      push_cast; rw [← sub_div]; ring
    rw [hdiff_eq] at hlim
    obtain ⟨X₀, hX₀⟩ := Metric.tendsto_atTop.mp hlim (c₀ / (4 * (M : ℝ))) (by positivity)
    exact Filter.eventually_atTop.mpr ⟨X₀, fun X hX => by simpa [Real.dist_eq] using hX₀ X hX⟩
  obtain ⟨X, hXne, hXlow, hXbuck⟩ := (hSne.and (hlow.and hev_buckets)).exists
  have hSpos : (0 : ℝ) < ((S X).card : ℝ) := Nat.cast_pos.mpr hXne.card_pos
  -- Partition `S X` by `j(n) = ⌊M * Int.fract (y X n)⌋₊ ∈ range M`.
  let buck : ℕ → Finset ℕ := fun j =>
    (S X).filter (fun n => (j : ℝ) / (M : ℝ) ≤ Int.fract (y X n) ∧
      Int.fract (y X n) < ((j + 1 : ℕ) : ℝ) / (M : ℝ))
  have hfib_sum : ∑ n ∈ S X, eUnit ((h : ℝ) * y X n) =
      ∑ j ∈ Finset.range M, ∑ n ∈ buck j, eUnit ((h : ℝ) * y X n) := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := S X) (t := Finset.range M)
      (g := fun n => ⌊(M : ℝ) * Int.fract (y X n)⌋₊)
      (fun n _ => Finset.mem_range.mpr ((Nat.floor_lt (mul_nonneg hM_pos.le (Int.fract_nonneg _))).mpr
        (by nlinarith only [Int.fract_lt_one (y X n), hM_pos])))
      (fun n => eUnit ((h : ℝ) * y X n))
    rw [← hfib]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; ext n; simp only [buck, Finset.mem_filter]
    refine ⟨fun ⟨hnS, hfl⟩ => ⟨hnS, ?_, ?_⟩, fun ⟨hnS, hlo, hhi⟩ => ⟨hnS, ?_⟩⟩
    · rw [div_le_iff₀ hM_pos, ← hfl]
      linarith only [Nat.floor_le (mul_nonneg hM_pos.le (Int.fract_nonneg (y X n)))]
    · rw [lt_div_iff₀ hM_pos, ← hfl]; push_cast
      have := Nat.lt_floor_add_one ((M : ℝ) * Int.fract (y X n))
      linarith only [this]
    · exact Nat.floor_eq_iff (mul_nonneg hM_pos.le (Int.fract_nonneg _)) |>.mpr
        ⟨by have := (div_le_iff₀ hM_pos).mp hlo; linarith only [this],
         by have := (lt_div_iff₀ hM_pos).mp hhi; push_cast at this; linarith only [this]⟩
  have hstep_approx : ‖(((1 / ((S X).card : ℝ) : ℝ) : ℂ) * ∑ n ∈ S X, eUnit ((h : ℝ) * y X n)) -
      ∑ j ∈ Finset.range M, ((((buck j).card : ℝ) / ((S X).card : ℝ) : ℝ) : ℂ) *
        eUnit ((h : ℝ) * ((j : ℝ) / (M : ℝ)))‖ ≤ c₀ / 4 := by
    have hrhs_eq : ∑ j ∈ Finset.range M, ((((buck j).card : ℝ) / ((S X).card : ℝ) : ℝ) : ℂ) *
        eUnit ((h : ℝ) * ((j : ℝ) / (M : ℝ))) =
        (((1 / ((S X).card : ℝ) : ℝ) : ℂ)) *
          ∑ j ∈ Finset.range M, ∑ _n ∈ buck j, eUnit ((h : ℝ) * ((j : ℝ) / (M : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]; push_cast; ring
    rw [hrhs_eq, hfib_sum, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hsum_err : ‖∑ j ∈ Finset.range M,
          ((∑ n ∈ buck j, eUnit ((h : ℝ) * y X n)) -
           (∑ _n ∈ buck j, eUnit ((h : ℝ) * ((j : ℝ) / (M : ℝ)))))‖ ≤
        ((S X).card : ℝ) * (c₀ / 4) := by
      have hcard_sum : ∑ j ∈ Finset.range M, ((buck j).card : ℝ) = ((S X).card : ℝ) := by
        have hfib := Finset.card_eq_sum_card_fiberwise (s := S X) (t := Finset.range M)
          (f := fun n => ⌊(M : ℝ) * Int.fract (y X n)⌋₊)
          (fun n _ => Finset.mem_range.mpr ((Nat.floor_lt (mul_nonneg hM_pos.le (Int.fract_nonneg _))).mpr
            (by nlinarith only [Int.fract_lt_one (y X n), hM_pos])))
        rw [hfib, Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1; apply congrArg Finset.card; ext n; simp only [buck, Finset.mem_filter]
        refine ⟨fun ⟨hnS, hlo, hhi⟩ => ⟨hnS, ?_⟩, fun ⟨hnS, hfl⟩ => ⟨hnS, ?_, ?_⟩⟩
        · exact Nat.floor_eq_iff (mul_nonneg hM_pos.le (Int.fract_nonneg _)) |>.mpr
            ⟨by have := (div_le_iff₀ hM_pos).mp hlo; linarith only [this],
             by have := (lt_div_iff₀ hM_pos).mp hhi; push_cast at this; linarith only [this]⟩
        · rw [div_le_iff₀ hM_pos, ← hfl]
          linarith only [Nat.floor_le (mul_nonneg hM_pos.le (Int.fract_nonneg (y X n)))]
        · rw [lt_div_iff₀ hM_pos, ← hfl]; push_cast
          have := Nat.lt_floor_add_one ((M : ℝ) * Int.fract (y X n)); linarith only [this]
      calc _ ≤ ∑ j ∈ Finset.range M,
            ‖(∑ n ∈ buck j, eUnit ((h : ℝ) * y X n)) -
             (∑ _n ∈ buck j, eUnit ((h : ℝ) * ((j : ℝ) / (M : ℝ))))‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range M, (((buck j).card : ℝ) * (c₀ / 4)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [← Finset.sum_sub_distrib]
            calc _ ≤ ∑ n ∈ buck j, ‖eUnit ((h : ℝ) * y X n) - eUnit ((h : ℝ) * ((j : ℝ) / (M : ℝ)))‖ :=
                norm_sum_le _ _
              _ ≤ ∑ _n ∈ buck j, (c₀ / 4) := Finset.sum_le_sum fun n hn => by
                  rcases (Finset.mem_filter.mp hn).2 with ⟨hlo, hhi⟩
                  have he_fr : eUnit ((h : ℝ) * y X n) = eUnit ((h : ℝ) * Int.fract (y X n)) := by
                    have hy : (h : ℝ) * y X n = (h : ℝ) * Int.fract (y X n) + ((h * ⌊y X n⌋ : ℤ) : ℝ) := by
                      unfold Int.fract; push_cast; ring
                    rw [hy, eUnit_add_int]
                  rw [he_fr]
                  have habs_fr : |Int.fract (y X n) - (j : ℝ) / (M : ℝ)| ≤ 1 / (M : ℝ) := by
                    rw [abs_of_nonneg (by linarith only [hlo])]
                    have hsub : ((j + 1 : ℕ) : ℝ) / (M : ℝ) - (j : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by
                      push_cast; rw [← sub_div]; ring
                    linarith only [hhi, hsub]
                  calc ‖eUnit ((h : ℝ) * Int.fract (y X n)) - eUnit ((h : ℝ) * ((j : ℝ) / (M : ℝ)))‖
                      ≤ 2 * Real.pi * |(h : ℝ) * Int.fract (y X n) - (h : ℝ) * ((j : ℝ) / (M : ℝ))| :=
                        norm_eUnit_sub_eUnit_le _ _
                    _ = 2 * Real.pi * (|h| : ℝ) * |Int.fract (y X n) - (j : ℝ) / (M : ℝ)| := by
                        rw [← mul_sub, abs_mul]; ring
                    _ ≤ 2 * Real.pi * (|h| : ℝ) * (1 / (M : ℝ)) :=
                        mul_le_mul_of_nonneg_left habs_fr (by positivity)
                    _ = 2 * Real.pi * (|h| : ℝ) / (M : ℝ) := by ring
                    _ ≤ c₀ / 4 := hmesh_err
              _ = ((buck j).card : ℝ) * (c₀ / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (∑ j ∈ Finset.range M, ((buck j).card : ℝ)) * (c₀ / 4) := (Finset.sum_mul _ _ _).symm
        _ = ((S X).card : ℝ) * (c₀ / 4) := by rw [hcard_sum]
    have hm := mul_le_mul_of_nonneg_left hsum_err (show 0 ≤ 1 / ((S X).card : ℝ) by positivity)
    have hrew : (1 / ((S X).card : ℝ)) * (((S X).card : ℝ) * (c₀ / 4)) = c₀ / 4 := by
      field_simp [hSpos.ne']
    linarith only [hm, hrew]
  have hriem_small : ‖∑ j ∈ Finset.range M, ((((buck j).card : ℝ) / ((S X).card : ℝ) : ℝ) : ℂ) *
      eUnit ((h : ℝ) * ((j : ℝ) / (M : ℝ)))‖ < c₀ / 4 := by
    have hsub0 : ∑ j ∈ Finset.range M, ((((buck j).card : ℝ) / ((S X).card : ℝ) : ℝ) : ℂ) *
        eUnit ((h : ℝ) * ((j : ℝ) / (M : ℝ))) =
        ∑ j ∈ Finset.range M, (((((buck j).card : ℝ) / ((S X).card : ℝ) - 1 / (M : ℝ) : ℝ) : ℂ) *
          eUnit ((h : ℝ) * ((j : ℝ) / (M : ℝ)))) := by
      rw [← sub_zero (∑ j ∈ Finset.range M, _), ← hzero_riemann, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_; push_cast; ring
    rw [hsub0]
    calc _ ≤ ∑ j ∈ Finset.range M,
          ‖(((((buck j).card : ℝ) / ((S X).card : ℝ) - 1 / (M : ℝ) : ℝ) : ℂ) *
            eUnit ((h : ℝ) * ((j : ℝ) / (M : ℝ))))‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.range M, |((buck j).card : ℝ) / ((S X).card : ℝ) - 1 / (M : ℝ)| := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, eUnit_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
      _ < ∑ _j ∈ Finset.range M, (c₀ / (4 * (M : ℝ))) :=
          Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hM_posN.ne')
            fun j hj => hXbuck j hj
      _ = c₀ / 4 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hM_pos.ne']
  have htri := norm_add_le
    ((((1 / ((S X).card : ℝ) : ℝ) : ℂ) * ∑ n ∈ S X, eUnit ((h : ℝ) * y X n)) -
     ∑ j ∈ Finset.range M, ((((buck j).card : ℝ) / ((S X).card : ℝ) : ℝ) : ℂ) *
       eUnit ((h : ℝ) * ((j : ℝ) / (M : ℝ))))
    (∑ j ∈ Finset.range M, ((((buck j).card : ℝ) / ((S X).card : ℝ) : ℝ) : ℂ) *
      eUnit ((h : ℝ) * ((j : ℝ) / (M : ℝ))))
  rw [sub_add_cancel] at htri
  linarith only [hXlow, htri, hstep_approx, hriem_small, hc₀]

private theorem r_mul_logBase_pow (p r : ℕ) (hp : 2 ≤ p) (hr : 1 ≤ r) (x : ℝ) :
    (r : ℝ) * logBase (p ^ r) x = logBase p x := by
  have hlogp : 0 < Real.log (p : ℝ) := log_base_pos hp
  have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  unfold logBase
  rw [Nat.cast_pow, Real.log_pow]
  field_simp [hr_ne, hlogp.ne']

private theorem eUnit_logBase2_stripTwos {n : ℕ} (hn : 1 ≤ n) :
    eUnit (logBase 2 (stripTwos n : ℝ)) = eUnit (logBase 2 (n : ℝ)) := by
  have hst : 1 ≤ stripTwos n := stripTwos_pos (by omega)
  have hmul : ((2 ^ twoVal n : ℕ) : ℝ) * (stripTwos n : ℝ) = (n : ℝ) := by
    exact_mod_cast twoVal_mul_stripTwos n
  have hlog2 : 0 < Real.log ((2 : ℕ) : ℝ) := log_base_pos (by decide)
  have harg : logBase 2 (n : ℝ) = logBase 2 (stripTwos n : ℝ) + ((twoVal n : ℤ) : ℝ) := by
    unfold logBase
    rw [← hmul, Real.log_mul (by positivity) (by positivity), Nat.cast_pow, Real.log_pow]
    push_cast; field_simp [hlog2.ne']; ring
  rw [harg, eUnit_add_int]

private theorem inv_sqrt_base2_gt_one_tenth :
    (1 / 10 : ℝ) < 1 / Real.sqrt (1 + (2 * Real.pi / Real.log ((2 : ℕ) : ℝ)) ^ 2) := by
  have hlog2_gt : (69 / 100 : ℝ) < Real.log ((2 : ℕ) : ℝ) := by
    rw [Nat.cast_ofNat]; linarith only [Real.log_two_gt_d9]
  have hlog2_pos : (0 : ℝ) < Real.log ((2 : ℕ) : ℝ) := lt_trans (by norm_num) hlog2_gt
  have hpi_lt : Real.pi < 315 / 100 := by linarith only [Real.pi_lt_d2]
  have hω_lt : 2 * Real.pi / Real.log ((2 : ℕ) : ℝ) < 92 / 10 := by
    rw [div_lt_iff₀ hlog2_pos]
    have h2pi : 2 * Real.pi < 63 / 10 := by linarith only [hpi_lt]
    have h92 : (63 / 10 : ℝ) < 92 / 10 * Real.log ((2 : ℕ) : ℝ) := by nlinarith only [hlog2_gt]
    linarith only [h2pi, h92]
  have hω_nn : 0 ≤ 2 * Real.pi / Real.log ((2 : ℕ) : ℝ) := by positivity
  have hsq : 1 + (2 * Real.pi / Real.log ((2 : ℕ) : ℝ)) ^ 2 < 100 := by
    nlinarith only [hω_lt, hω_nn]
  have hsqrt : Real.sqrt (1 + (2 * Real.pi / Real.log ((2 : ℕ) : ℝ)) ^ 2) < 10 := by
    have h10 : (10 : ℝ) = Real.sqrt 100 := by
      rw [show (100 : ℝ) = (10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h10]
    exact Real.sqrt_lt_sqrt (by positivity) hsq
  exact one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by positivity)) hsqrt

private theorem inv_sqrt_base3_gt_one_seventh :
    (1 / 7 : ℝ) < 1 / Real.sqrt (1 + (2 * Real.pi / Real.log ((3 : ℕ) : ℝ)) ^ 2) := by
  have hlog3_gt1 : (1 : ℝ) < Real.log ((3 : ℕ) : ℝ) := by
    have h3e : Real.exp 1 < ((3 : ℕ) : ℝ) := by push_cast; linarith only [Real.exp_one_lt_d9]
    have := Real.log_lt_log (Real.exp_pos 1) h3e
    rwa [Real.log_exp] at this
  have hlog3_pos : (0 : ℝ) < Real.log ((3 : ℕ) : ℝ) := lt_trans zero_lt_one hlog3_gt1
  have hpi_lt : Real.pi < 315 / 100 := by linarith only [Real.pi_lt_d2]
  have hω_lt : 2 * Real.pi / Real.log ((3 : ℕ) : ℝ) < 63 / 10 := by
    rw [div_lt_iff₀ hlog3_pos]
    have h2pi : 2 * Real.pi < 63 / 10 := by linarith only [hpi_lt]
    have h63 : (63 / 10 : ℝ) < 63 / 10 * Real.log ((3 : ℕ) : ℝ) := by
      simpa using mul_lt_mul_of_pos_left hlog3_gt1 (by norm_num : (0 : ℝ) < 63 / 10)
    linarith only [h2pi, h63]
  have hω_nn : 0 ≤ 2 * Real.pi / Real.log ((3 : ℕ) : ℝ) := by positivity
  have hsq : 1 + (2 * Real.pi / Real.log ((3 : ℕ) : ℝ)) ^ 2 < 49 := by
    nlinarith only [hω_lt, hω_nn]
  have hsqrt : Real.sqrt (1 + (2 * Real.pi / Real.log ((3 : ℕ) : ℝ)) ^ 2) < 7 := by
    have h7 : (7 : ℝ) = Real.sqrt 49 := by
      rw [show (49 : ℝ) = (7 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h7]
    exact Real.sqrt_lt_sqrt (by positivity) hsq
  exact one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by positivity)) hsqrt

/-- Helper: on `oddIcc X`, the base-`2` Syracuse exponential average tracks
`eUnit (m * logBase 2 3) * (1/|oddIcc X|) ∑_{q ∈ oddIcc X} eUnit (logBase 2 q)` up to `O(1 / log X)`. -/
private theorem syracuse_base2_phase_diff_oddIcc {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X m : ℕ}, 2 ≤ X → m ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        ‖∑ q ∈ oddIcc X, (eUnit (logBase 2 (syracuseIter m q : ℝ)) -
            eUnit ((m : ℝ) * logBase 2 3) * eUnit (logBase 2 (q : ℝ)))‖ ≤
          ((oddIcc X).card : ℝ) * (K / Real.log (X : ℝ)) := by
  have hlog2 : 0 < Real.log ((2 : ℕ) : ℝ) := log_base_pos (by decide)
  set ε_lin : ℝ := (1 - c * Real.log (4 / 3 : ℝ)) / 4
  have hε_pos : 0 < ε_lin := by
    dsimp only [ε_lin]; have := (lt_div_iff₀ log_four_thirds_pos_ebl).mp hclt; linarith only [this]
  obtain ⟨K_odd, hK_odd, hodd⟩ := probOddIcc_log_orbit_approx 1 (by omega) hc0 hclt
  obtain ⟨K_exp, hK_exp, hexp⟩ := exp_neg_mul_le_rpow_neg_ebl 1 (c := ε_lin) hε_pos
  set K : ℝ := 2 * Real.pi / Real.log ((2 : ℕ) : ℝ) * K_exp + 2 * K_odd
  refine ⟨K, by positivity, fun {X m} hX2 hm => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hcard_pos : (0 : ℝ) < ((oddIcc X).card : ℝ) := by
    rw [oddIcc_card_eq]; exact Nat.cast_pos.mpr (by omega)
  set Bad : Finset ℕ := (oddIcc X).filter (fun q => ∃ j ≤ m,
    (X : ℝ) ^ (-ε_lin) < Real.log (syracuseIter j q : ℝ) -
      (Real.log (q : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j q).sum : ℝ) * Real.log 2))
  have hbad_card : (Bad.card : ℝ) ≤ ((oddIcc X).card : ℝ) * (K_odd / Real.log (X : ℝ)) := by
    have h1 := hodd hX2 hm
    unfold probOddIcc at h1
    rw [Nat.cast_one, Real.rpow_neg_one, ← div_eq_mul_inv] at h1
    have hce : (Bad.card : ℝ) = ((@Finset.filter _ (fun N => ∃ j ≤ m,
        (X : ℝ) ^ (-((1 - c * Real.log (4 / 3 : ℝ)) / 4)) < Real.log (syracuseIter j N : ℝ) -
          (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2))
        (Classical.decPred _) (oddIcc X)).card : ℝ) :=
      congrArg Nat.cast (filter_card_eq_of_iff (oddIcc X) fun _ _ => Iff.rfl)
    rw [← hce, div_le_iff₀ hcard_pos] at h1
    linarith only [h1]
  have hpt : ∀ q ∈ oddIcc X,
      ‖eUnit (logBase 2 (syracuseIter m q : ℝ)) -
        eUnit ((m : ℝ) * logBase 2 3) * eUnit (logBase 2 (q : ℝ))‖ ≤
        if q ∈ Bad then (2 : ℝ) else 2 * Real.pi / Real.log ((2 : ℕ) : ℝ) * K_exp / Real.log (X : ℝ) := by
    intro q hq
    by_cases hqb : q ∈ Bad
    · simp only [hqb, ↓reduceIte]
      calc ‖eUnit _ - _‖ ≤ ‖eUnit _‖ + ‖eUnit _ * eUnit _‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_mul, eUnit_norm, eUnit_norm, eUnit_norm]; norm_num
    · simp only [hqb, ↓reduceIte]
      have hq_odd : Odd q := (Finset.mem_filter.mp hq).2
      have hge := log_syracuseIter_ge_linear (k := m) hq_odd
      have hle : Real.log (syracuseIter m q : ℝ) -
          (Real.log (q : ℝ) + (m : ℝ) * Real.log 3 - ((syracuseVals m q).sum : ℝ) * Real.log 2) ≤
          (X : ℝ) ^ (-ε_lin) := by
        by_contra hgt; push Not at hgt
        exact hqb (Finset.mem_filter.mpr ⟨hq, m, le_rfl, hgt⟩)
      have he_eq : eUnit ((m : ℝ) * logBase 2 3) * eUnit (logBase 2 (q : ℝ)) =
          eUnit (logBase 2 (q : ℝ) + (m : ℝ) * logBase 2 3 - ((syracuseVals m q).sum : ℝ)) := by
        rw [← eUnit_add, show logBase 2 (q : ℝ) + (m : ℝ) * logBase 2 3 - ((syracuseVals m q).sum : ℝ) =
            ((m : ℝ) * logBase 2 3 + logBase 2 (q : ℝ)) + (((-((syracuseVals m q).sum : ℤ)) : ℤ) : ℝ) by
              simp only [Int.cast_neg, Int.cast_natCast]; ring,
            eUnit_add_int]
      rw [he_eq]
      have hphase : logBase 2 (syracuseIter m q : ℝ) -
          (logBase 2 (q : ℝ) + (m : ℝ) * logBase 2 3 - ((syracuseVals m q).sum : ℝ)) =
          (Real.log (syracuseIter m q : ℝ) -
            (Real.log (q : ℝ) + (m : ℝ) * Real.log 3 - ((syracuseVals m q).sum : ℝ) * Real.log 2)) /
            Real.log ((2 : ℕ) : ℝ) := by
        unfold logBase; rw [Nat.cast_ofNat]; field_simp [(show (Real.log 2) ≠ 0 by exact (Real.log_pos (by norm_num)).ne')]
      have hX_dec : (X : ℝ) ^ (-ε_lin) ≤ K_exp / Real.log (X : ℝ) := by
        rw [Real.rpow_def_of_pos hX_pos, mul_comm (Real.log (X : ℝ))]
        have h1 := hexp (Real.log (X : ℝ)) hlogX_pos
        rw [Nat.cast_one, Real.rpow_neg_one, ← div_eq_mul_inv] at h1
        exact h1
      calc ‖eUnit (logBase 2 (syracuseIter m q : ℝ)) -
            eUnit (logBase 2 (q : ℝ) + (m : ℝ) * logBase 2 3 - ((syracuseVals m q).sum : ℝ))‖
          ≤ 2 * Real.pi * |logBase 2 (syracuseIter m q : ℝ) -
              (logBase 2 (q : ℝ) + (m : ℝ) * logBase 2 3 - ((syracuseVals m q).sum : ℝ))| :=
            norm_eUnit_sub_eUnit_le _ _
        _ = 2 * Real.pi / Real.log ((2 : ℕ) : ℝ) *
              (Real.log (syracuseIter m q : ℝ) -
                (Real.log (q : ℝ) + (m : ℝ) * Real.log 3 - ((syracuseVals m q).sum : ℝ) * Real.log 2)) := by
            rw [hphase, abs_div, abs_of_pos hlog2, abs_of_nonneg (by linarith only [hge])]; ring
        _ ≤ 2 * Real.pi / Real.log ((2 : ℕ) : ℝ) * (K_exp / Real.log (X : ℝ)) :=
            mul_le_mul_of_nonneg_left (le_trans hle hX_dec) (by positivity)
        _ = 2 * Real.pi / Real.log ((2 : ℕ) : ℝ) * K_exp / Real.log (X : ℝ) := by ring
  calc ‖∑ q ∈ oddIcc X, (eUnit (logBase 2 (syracuseIter m q : ℝ)) -
          eUnit ((m : ℝ) * logBase 2 3) * eUnit (logBase 2 (q : ℝ)))‖
      ≤ ∑ q ∈ oddIcc X, ‖eUnit (logBase 2 (syracuseIter m q : ℝ)) -
          eUnit ((m : ℝ) * logBase 2 3) * eUnit (logBase 2 (q : ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ oddIcc X, (if q ∈ Bad then (2 : ℝ) else
          2 * Real.pi / Real.log ((2 : ℕ) : ℝ) * K_exp / Real.log (X : ℝ)) := Finset.sum_le_sum hpt
    _ ≤ ∑ q ∈ oddIcc X, ((if q ∈ Bad then (2 : ℝ) else 0) +
          2 * Real.pi / Real.log ((2 : ℕ) : ℝ) * K_exp / Real.log (X : ℝ)) := by
        refine Finset.sum_le_sum fun q _ => ?_
        have hnn : 0 ≤ 2 * Real.pi / Real.log ((2 : ℕ) : ℝ) * K_exp / Real.log (X : ℝ) := by positivity
        split_ifs <;> linarith only [hnn]
    _ = 2 * (Bad.card : ℝ) + ((oddIcc X).card : ℝ) * (2 * Real.pi / Real.log ((2 : ℕ) : ℝ) * K_exp / Real.log (X : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_mem,
            Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ((oddIcc X).card : ℝ) * (K / Real.log (X : ℝ)) := by
        have hrew : ((oddIcc X).card : ℝ) * (K / Real.log (X : ℝ)) =
            2 * (((oddIcc X).card : ℝ) * (K_odd / Real.log (X : ℝ))) +
            ((oddIcc X).card : ℝ) * (2 * Real.pi / Real.log ((2 : ℕ) : ℝ) * K_exp / Real.log (X : ℝ)) := by
          dsimp only [K]; ring
        linarith only [hbad_card, hrew]

/-- **Theorem 5.2(a) — Syracuse Ensemble Weyl Lower Bound at `b = 2^r` (`r ≥ 1`) on `oddIcc X`**:
harmonic `h = r` NEVER decays (`‖W(X, m X; 2^r, r)‖ ≥ 1/12` eventually)! -/
theorem syracuse_ensemble_pow2_weyl_lower_odd_Icc {r : ℕ} (hr : 1 ≤ r) {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) {m : ℕ → ℕ}
    (hm_le : ∀ᶠ X : ℕ in Filter.atTop, m X ≤ ⌊c * Real.log (X : ℝ)⌋₊) :
    ∀ᶠ X : ℕ in Filter.atTop,
      (1 / 12 : ℝ) ≤ ‖syrEnsembleWeyl (oddIcc X) (2 ^ r) (m X) (r : ℤ)‖ := by
  obtain ⟨K, hK, hdiff⟩ := syracuse_base2_phase_diff_oddIcc hc0 hclt
  set ω : ℝ := 2 * Real.pi / Real.log ((2 : ℕ) : ℝ)
  set C₁ : ℝ := 18 * ω ^ 2 + 4 * ω
  have hgap : (0 : ℝ) < 1 / Real.sqrt (1 + ω ^ 2) - 1 / 10 := by
    dsimp only [ω]; linarith only [inv_sqrt_base2_gt_one_tenth]
  rcases Filter.eventually_atTop.mp hm_le with ⟨X₁, hX₁⟩
  -- For `X` large: `K / log X ≤ 1/120` AND `C₁ * (1 + log X) / ((X + 1)/2) ≤ 1/120`.
  obtain ⟨K_x, hKx_pos, hKx⟩ := exp_neg_mul_le_rpow_neg_ebl 2 (c := 1 / 2) (by norm_num)
  set X_cut : ℕ := max (max X₁ 4)
    (max (⌈Real.exp (120 * K)⌉₊ + 1) (⌈Real.exp (480 * C₁ * K_x + 4)⌉₊ + 1))
  refine Filter.eventually_atTop.mpr ⟨X_cut, fun X hX => ?_⟩
  have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX4 : 4 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hcard_pos : (0 : ℝ) < ((oddIcc X).card : ℝ) := by
    rw [oddIcc_card_eq]; exact Nat.cast_pos.mpr (by omega)
  have hlog_K : 120 * K < Real.log (X : ℝ) := by
    have h1 : ⌈Real.exp (120 * K)⌉₊ + 1 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
    have h2 : Real.exp (120 * K) < (X : ℝ) := by
      have := Nat.le_ceil (Real.exp (120 * K))
      have hR : (⌈Real.exp (120 * K)⌉₊ : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast h1
      linarith only [this, hR]
    have := Real.log_lt_log (Real.exp_pos _) h2; rwa [Real.log_exp] at this
  have hlog_C1 : 480 * C₁ * K_x + 4 < Real.log (X : ℝ) := by
    have h1 : ⌈Real.exp (480 * C₁ * K_x + 4)⌉₊ + 1 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
    have h2 : Real.exp (480 * C₁ * K_x + 4) < (X : ℝ) := by
      have := Nat.le_ceil (Real.exp (480 * C₁ * K_x + 4))
      have hR : (⌈Real.exp (480 * C₁ * K_x + 4)⌉₊ : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast h1
      linarith only [this, hR]
    have := Real.log_lt_log (Real.exp_pos _) h2; rwa [Real.log_exp] at this
  have hErr1 : K / Real.log (X : ℝ) ≤ 1 / 120 := by
    rw [div_le_div_iff₀ hlogX_pos (by norm_num)]; linarith only [hlog_K]
  have hErr2 : C₁ * (1 + Real.log (X : ℝ)) / ((oddIcc X).card : ℝ) ≤ 1 / 120 := by
    have hcard_ge : (X : ℝ) / 2 ≤ ((oddIcc X).card : ℝ) := by
      rw [oddIcc_card_eq, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      have : X ≤ ((X + 1) / 2) * 2 := by omega
      exact_mod_cast this
    have hinvX : (X : ℝ)⁻¹ ≤ K_x / (Real.log (X : ℝ)) ^ 2 := by
      have h1 : (X : ℝ)⁻¹ ≤ Real.exp (-(1 / 2 : ℝ) * Real.log (X : ℝ)) := by
        conv_lhs => rw [← Real.exp_log hX_pos, ← Real.exp_neg]
        exact Real.exp_le_exp.mpr (by linarith only [hlogX_pos])
      have h2 := le_trans h1 (hKx (Real.log (X : ℝ)) hlogX_pos)
      rwa [Real.rpow_neg hlogX_pos.le, Real.rpow_natCast, ← div_eq_mul_inv] at h2
    have h1log : 1 + Real.log (X : ℝ) ≤ 2 * Real.log (X : ℝ) := by linarith only [hlog_C1, show 0 ≤ 480 * C₁ * K_x by positivity]
    calc C₁ * (1 + Real.log (X : ℝ)) / ((oddIcc X).card : ℝ)
        ≤ C₁ * (2 * Real.log (X : ℝ)) / ((X : ℝ) / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h1log (by positivity)) (by positivity) hcard_ge
      _ = 4 * C₁ * Real.log (X : ℝ) * (X : ℝ)⁻¹ := by ring
      _ ≤ 4 * C₁ * Real.log (X : ℝ) * (K_x / (Real.log (X : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hinvX (by positivity)
      _ = 4 * C₁ * K_x / Real.log (X : ℝ) := by field_simp [hlogX_pos.ne']
      _ ≤ 1 / 120 := by
          rw [div_le_div_iff₀ hlogX_pos (by norm_num)]
          linarith only [hlog_C1]
  -- Re-express `syrEnsembleWeyl (oddIcc X) (2^r) (m X) r` as base `2`!
  have hw_eq : syrEnsembleWeyl (oddIcc X) (2 ^ r) (m X) (r : ℤ) =
      (((1 / ((oddIcc X).card : ℝ) : ℝ) : ℂ)) *
        ∑ q ∈ oddIcc X, eUnit (logBase 2 (syracuseIter (m X) q : ℝ)) := by
    unfold syrEnsembleWeyl
    congr 1; refine Finset.sum_congr rfl fun q _ => ?_
    rw [Int.cast_natCast, r_mul_logBase_pow 2 r (by decide) hr]
  rw [hw_eq]
  have hmain_lo := weyl_logBase_oddIcc_lower (b := 2) (by decide) (show 1 ≤ X by omega)
  have hphase_norm : ‖(((1 / ((oddIcc X).card : ℝ) : ℝ) : ℂ)) *
      ∑ q ∈ oddIcc X, eUnit ((m X : ℝ) * logBase 2 3) * eUnit (logBase 2 (q : ℝ))‖ =
      ‖(((1 / ((oddIcc X).card : ℝ) : ℝ) : ℂ)) *
        ∑ q ∈ oddIcc X, eUnit (logBase 2 (q : ℝ))‖ := by
    rw [← Finset.mul_sum, mul_left_comm, norm_mul, eUnit_norm, one_mul]
  have hdiff_avg : ‖(((1 / ((oddIcc X).card : ℝ) : ℝ) : ℂ)) *
        ∑ q ∈ oddIcc X, eUnit (logBase 2 (syracuseIter (m X) q : ℝ)) -
      (((1 / ((oddIcc X).card : ℝ) : ℝ) : ℂ)) *
        ∑ q ∈ oddIcc X, eUnit ((m X : ℝ) * logBase 2 3) * eUnit (logBase 2 (q : ℝ))‖ ≤
      K / Real.log (X : ℝ) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have hd := hdiff (by omega) (hX₁ X hX1)
    have hm := mul_le_mul_of_nonneg_left hd (show 0 ≤ 1 / ((oddIcc X).card : ℝ) by positivity)
    have hrew : (1 / ((oddIcc X).card : ℝ)) * (((oddIcc X).card : ℝ) * (K / Real.log (X : ℝ))) =
        K / Real.log (X : ℝ) := by field_simp [hcard_pos.ne']
    linarith only [hm, hrew]
  have hrev := norm_sub_norm_le
    ((((1 / ((oddIcc X).card : ℝ) : ℝ) : ℂ)) *
      ∑ q ∈ oddIcc X, eUnit ((m X : ℝ) * logBase 2 3) * eUnit (logBase 2 (q : ℝ)))
    ((((1 / ((oddIcc X).card : ℝ) : ℝ) : ℂ)) *
      ∑ q ∈ oddIcc X, eUnit (logBase 2 (syracuseIter (m X) q : ℝ)))
  rw [norm_sub_rev, hphase_norm] at hrev
  dsimp only [ω, C₁] at hgap hErr2
  linarith only [hrev, hdiff_avg, hmain_lo, hgap, hErr1, hErr2]

/-- **Theorem 5.2(b) — Syracuse Ensemble Weyl Lower Bound at `b = 2^r` (`r ≥ 1`) on `Finset.Icc 1 X`**
(via `2^v`-shell lift of `syracuse_base2_phase_diff_oddIcc`): `‖W_strip(Icc 1 X, m X; 2^r, r)‖ ≥ 1/12` eventually! -/
theorem syracuse_ensemble_pow2_weyl_lower_Icc {r : ℕ} (hr : 1 ≤ r) {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) {m : ℕ → ℕ}
    (hm_le : ∀ᶠ X : ℕ in Filter.atTop, m X ≤ ⌊c * Real.log (X : ℝ)⌋₊) :
    ∀ᶠ X : ℕ in Filter.atTop,
      (1 / 12 : ℝ) ≤ ‖syrStripEnsembleWeyl (Finset.Icc 1 X) (2 ^ r) (m X) (r : ℤ)‖ := by
  set c' : ℝ := (c + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hc'_gt : c < c' := by dsimp only [c']; linarith only [hclt]
  have hc'_pos : 0 < c' := lt_trans hc0 hc'_gt
  have hc'_lt : c' < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c']; linarith only [hclt]
  set η : ℝ := 1 - c / c'
  have hη_pos : 0 < η := by dsimp only [η]; rw [sub_pos, div_lt_one hc'_pos]; exact hc'_gt
  have hη_lt1 : η < 1 := by dsimp only [η]; have : 0 < c / c' := div_pos hc0 hc'_pos; linarith only [this]
  obtain ⟨K, hK, hdiff⟩ := syracuse_base2_phase_diff_oddIcc hc'_pos hc'_lt
  set ω : ℝ := 2 * Real.pi / Real.log ((2 : ℕ) : ℝ)
  set C₁ : ℝ := 6 * ω ^ 2 + 2 * ω
  have hgap : (0 : ℝ) < 1 / Real.sqrt (1 + ω ^ 2) - 1 / 10 := by
    dsimp only [ω]; linarith only [inv_sqrt_base2_gt_one_tenth]
  obtain ⟨K_x, hKx_pos, hKx⟩ := exp_neg_mul_le_rpow_neg_ebl 2 (c := 1 / 2) (by norm_num)
  rcases Filter.eventually_atTop.mp hm_le with ⟨X₁, hX₁⟩
  set L_thr : ℝ := max (max 100 (64 / η ^ 2)) (max (120 * (2 + K / (1 - η / 2))) (240 * C₁ * K_x + 4))
  set X_cut : ℕ := max (max X₁ 4) (⌈Real.exp L_thr⌉₊ + 1)
  refine Filter.eventually_atTop.mpr ⟨X_cut, fun X hX => ?_⟩
  have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX4 : 4 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hlog_gt : L_thr < Real.log (X : ℝ) := by
    have h1 : ⌈Real.exp L_thr⌉₊ + 1 ≤ X := le_trans (le_max_right _ _) hX
    have h2 : Real.exp L_thr < (X : ℝ) := by
      have := Nat.le_ceil (Real.exp L_thr)
      have hR : (⌈Real.exp L_thr⌉₊ : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast h1
      linarith only [this, hR]
    have := Real.log_lt_log (Real.exp_pos _) h2; rwa [Real.log_exp] at this
  have hL100 : 100 ≤ Real.log (X : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlog_gt.le
  have hLη : 64 / η ^ 2 ≤ Real.log (X : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlog_gt.le
  have hLK : 120 * (2 + K / (1 - η / 2)) < Real.log (X : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hlog_gt
  have hLC1 : 240 * C₁ * K_x + 4 < Real.log (X : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hlog_gt
  -- Partition `Icc 1 X` by `twoVal n < V` with `2^V ≈ log X`.
  set V : ℕ := ⌈Real.log (Real.log (X : ℝ)) / Real.log 2⌉₊
  have h2V_ge : Real.log (X : ℝ) ≤ ((2 ^ V : ℕ) : ℝ) := by
    have hV := Nat.le_ceil (Real.log (Real.log (X : ℝ)) / Real.log 2)
    have h1 : Real.log (Real.log (X : ℝ)) ≤ (V : ℝ) * Real.log 2 := by
      have := mul_le_mul_of_nonneg_right hV log_two_pos_ebl.le
      rwa [div_mul_cancel₀ _ log_two_pos_ebl.ne'] at this
    rw [← Real.log_pow] at h1
    exact_mod_cast (Real.log_le_log_iff hlogX_pos (by positivity)).mp h1
  have h2V_le : ((2 ^ V : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) := by
    have hV : (V : ℝ) ≤ Real.log (Real.log (X : ℝ)) / Real.log 2 + 1 :=
      (Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by linarith only [hL100])) log_two_pos_ebl.le)).le
    have h1 : (V : ℝ) * Real.log 2 ≤ Real.log (Real.log (X : ℝ)) + Real.log 2 := by
      have := mul_le_mul_of_nonneg_right hV log_two_pos_ebl.le
      rwa [add_mul, div_mul_cancel₀ _ log_two_pos_ebl.ne', one_mul] at this
    rw [← Real.log_pow, ← Real.log_mul hlogX_pos.ne' (by norm_num)] at h1
    have := (Real.log_le_log_iff (by positivity) (by positivity)).mp h1
    push_cast; linarith only [this]
  let S_lo : Finset ℕ := (Finset.Icc 1 X).filter (fun n => twoVal n < V)
  let S_hi : Finset ℕ := (Finset.Icc 1 X).filter (fun n => ¬ twoVal n < V)
  have hcard_hi : (S_hi.card : ℝ) ≤ (X : ℝ) / Real.log (X : ℝ) := by
    have hsub : S_hi ⊆ (Finset.Icc 1 (X / 2 ^ V)).image (fun t => 2 ^ V * t) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnIcc, hVle⟩
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnIcc).1
      have hnX : n ≤ X := (Finset.mem_Icc.mp hnIcc).2
      have hgeV : V ≤ twoVal n := by omega
      have hdvd : 2 ^ V ∣ n := ⟨2 ^ (twoVal n - V) * stripTwos n, by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hgeV, twoVal_mul_stripTwos n]⟩
      rcases hdvd with ⟨t, rfl⟩
      refine Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · by_contra ht0
        have ht : t = 0 := by omega
        subst ht; simp at hn1
      · exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos V)).mpr (by rw [mul_comm]; exact hnX)
    have hcardN : S_hi.card ≤ X / 2 ^ V :=
      le_trans (le_trans (Finset.card_le_card hsub) Finset.card_image_le) (by simp)
    have h1 : (S_hi.card : ℝ) ≤ (X : ℝ) / ((2 ^ V : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast le_trans (Nat.mul_le_mul_right _ hcardN) (Nat.div_mul_le_self X (2 ^ V))
    exact le_trans h1 (div_le_div_of_nonneg_left hX_pos.le hlogX_pos h2V_ge)
  -- Fiberwise sum on `S_lo`.
  have hSlo_sum : ∀ (g : ℕ → ℂ),
      ∑ n ∈ S_lo, g (stripTwos n) = ∑ v ∈ Finset.range V, ∑ q ∈ oddIcc (X / 2 ^ v), g q := by
    intro g
    have hfib := Finset.sum_fiberwise_of_maps_to (s := S_lo) (t := Finset.range V) (g := twoVal)
      (fun n hn => Finset.mem_range.mpr (Finset.mem_filter.mp hn).2) (fun n => g (stripTwos n))
    rw [← hfib]
    refine Finset.sum_congr rfl fun v hv => ?_
    refine Finset.sum_nbij stripTwos ?_ ?_ ?_ (fun _ _ => rfl)
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnlo, hv_eq⟩
      have hnIcc := (Finset.mem_filter.mp hnlo).1
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnIcc).1
      have hnX : n ≤ X := (Finset.mem_Icc.mp hnIcc).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨stripTwos_pos (by omega), ?_⟩,
        Nat.odd_iff.mpr (stripTwos_mod_two (by omega))⟩
      have hmul := twoVal_mul_stripTwos n; rw [hv_eq] at hmul
      exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos v)).mpr (by rw [mul_comm, hmul]; exact hnX)
    · intro n₁ hn₁ n₂ hn₂ heq
      have hv₁ := (Finset.mem_filter.mp hn₁).2
      have hv₂ := (Finset.mem_filter.mp hn₂).2
      calc n₁ = 2 ^ twoVal n₁ * stripTwos n₁ := (twoVal_mul_stripTwos n₁).symm
        _ = 2 ^ v * stripTwos n₂ := by rw [hv₁, heq]
        _ = 2 ^ twoVal n₂ * stripTwos n₂ := by rw [hv₂]
        _ = n₂ := twoVal_mul_stripTwos n₂
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqIcc, hqodd⟩
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqIcc).1
      have hqdiv : q ≤ X / 2 ^ v := (Finset.mem_Icc.mp hqIcc).2
      have hqmod : q % 2 = 1 := Nat.odd_iff.mp hqodd
      have hmul_le : 2 ^ v * q ≤ X := by
        have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos v)).mp hqdiv; linarith only [this]
      have h2v_val : twoVal (2 ^ v * q) = v := by
        have hfact := twoVal_eq_factorization (2 ^ v * q)
        rw [hfact, Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ q), add_zero]
      have hstrip : stripTwos (2 ^ v * q) = q := by
        have h1 := twoVal_mul_stripTwos (2 ^ v * q); rw [h2v_val] at h1
        exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos v) h1
      refine ⟨2 ^ v * q, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, hmul_le⟩,
        by rw [h2v_val]; exact Finset.mem_range.mp hv⟩, h2v_val⟩, hstrip⟩
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hcard_shells : ∑ v ∈ Finset.range V, ((oddIcc (X / 2 ^ v)).card : ℝ) ≤ (X : ℝ) := by
    have h1 := congrArg Complex.re (hSlo_sum (fun _ => (1 : ℂ)))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Complex.natCast_re, Complex.re_sum] at h1
    have hle : (S_lo.card : ℝ) ≤ (X : ℝ) := by
      have : S_lo.card ≤ (Finset.Icc 1 X).card := Finset.card_filter_le _ _
      rw [Nat.card_Icc, Nat.add_sub_cancel] at this; exact_mod_cast this
    linarith only [h1, hle]
  -- Apply `hdiff` to each shell `v < V`!
  have hv_bound : ∀ v < V,
      ‖∑ q ∈ oddIcc (X / 2 ^ v), (eUnit (logBase 2 (syracuseIter (m X) q : ℝ)) -
          eUnit ((m X : ℝ) * logBase 2 3) * eUnit (logBase 2 (q : ℝ)))‖ ≤
        ((oddIcc (X / 2 ^ v)).card : ℝ) * (K / (1 - η / 2) / Real.log (X : ℝ)) := by
    intro v hv
    set Y : ℕ := X / 2 ^ v
    have hY_lo : (X : ℝ) / (4 * Real.log (X : ℝ)) ≤ (Y : ℝ) := by
      have h2v_le : ((2 ^ v : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) :=
        le_trans (by exact_mod_cast Nat.pow_le_pow_right (by decide) (le_of_lt hv)) h2V_le
      have h1 : (X : ℝ) / (2 * Real.log (X : ℝ)) ≤ (X : ℝ) / ((2 ^ v : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left hX_pos.le (by positivity) h2v_le
      have h2 : (X : ℝ) / ((2 ^ v : ℕ) : ℝ) - 1 ≤ (Y : ℝ) := by
        have hnat : X < 2 ^ v * (Y + 1) := by
          dsimp only [Y]; have := Nat.div_add_mod X (2 ^ v); have := Nat.mod_lt X (Nat.two_pow_pos v); nlinarith
        have hR : (X : ℝ) < ((2 ^ v : ℕ) : ℝ) * ((Y : ℝ) + 1) := by exact_mod_cast hnat
        rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith only [hR]
      have h3 : (4 : ℝ) ≤ (X : ℝ) / (2 * Real.log (X : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have hsq := Real.sum_le_exp_of_nonneg hlogX_pos.le 3
        rw [Real.exp_log hX_pos] at hsq
        simp [Finset.sum_range_succ, Nat.factorial] at hsq
        nlinarith only [hsq, hL100]
      have h4 : (X : ℝ) / (4 * Real.log (X : ℝ)) = ((X : ℝ) / (2 * Real.log (X : ℝ))) / 2 := by ring
      linarith only [h1, h2, h3, h4]
    have hlogY_lo : (1 - η / 2) * Real.log (X : ℝ) ≤ Real.log (Y : ℝ) := by
      have hY_pos : (0 : ℝ) < (Y : ℝ) := lt_of_lt_of_le (by positivity) hY_lo
      have hlog_div : Real.log (X : ℝ) - Real.log (4 * Real.log (X : ℝ)) ≤ Real.log (Y : ℝ) := by
        have := Real.log_le_log (by positivity) hY_lo
        rwa [Real.log_div hX_pos.ne' (by positivity)] at this
      have h4log : Real.log (4 * Real.log (X : ℝ)) ≤ (η / 2) * Real.log (X : ℝ) := by
        have h1 : Real.log (4 * Real.log (X : ℝ)) ≤ 4 * Real.sqrt (Real.log (X : ℝ)) := by
          have ha := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt (Real.log (X : ℝ)) by positivity)
          have hb : Real.log (Real.log (X : ℝ)) = 2 * Real.log (Real.sqrt (Real.log (X : ℝ))) := by
            rw [Real.log_sqrt hlogX_pos.le]; ring
          have hc : Real.log 4 ≤ 2 := by
            have h4e : (4 : ℝ) < Real.exp 2 := by
              have h1 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num) 3
              simp [Finset.sum_range_succ, Nat.factorial] at h1; linarith only [h1]
            have hlt := Real.log_lt_log (by norm_num) h4e
            rw [Real.log_exp] at hlt; exact hlt.le
          rw [Real.log_mul (by norm_num) hlogX_pos.ne']
          have hsqrt10 : 10 ≤ Real.sqrt (Real.log (X : ℝ)) := by
            have h10 : (10 : ℝ) = Real.sqrt 100 := by
              rw [show (100 : ℝ) = (10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            rw [h10]; exact Real.sqrt_le_sqrt hL100
          linarith only [ha, hb, hc, hsqrt10]
        have h2 : 4 * Real.sqrt (Real.log (X : ℝ)) ≤ (η / 2) * Real.log (X : ℝ) := by
          have hsq : Real.sqrt (Real.log (X : ℝ)) * Real.sqrt (Real.log (X : ℝ)) = Real.log (X : ℝ) :=
            Real.mul_self_sqrt hlogX_pos.le
          have h64 : 64 ≤ Real.log (X : ℝ) * η ^ 2 := (div_le_iff₀ (sq_pos_of_pos hη_pos)).mp hLη
          have hsqrt_ge : 8 ≤ η * Real.sqrt (Real.log (X : ℝ)) := by
            have hprod : (η * Real.sqrt (Real.log (X : ℝ))) ^ 2 = Real.log (X : ℝ) * η ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hlogX_pos.le]; ring
            have hnn : 0 ≤ η * Real.sqrt (Real.log (X : ℝ)) := by positivity
            nlinarith only [h64, hprod, hnn]
          have hmul := mul_le_mul_of_nonneg_right hsqrt_ge (Real.sqrt_nonneg (Real.log (X : ℝ)))
          rw [mul_assoc, hsq] at hmul
          linarith only [hmul]
        linarith only [h1, h2]
      linarith only [hlog_div, h4log]
    have hY2 : 2 ≤ Y := by
      have h1 : Real.log 2 < Real.log (Y : ℝ) := by
        have h1m : 1 / 2 ≤ 1 - η / 2 := by linarith only [hη_lt1]
        have h2 : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
        nlinarith only [hlogY_lo, h1m, hL100, h2]
      have hY_pos : (0 : ℝ) < (Y : ℝ) := lt_of_lt_of_le (by positivity) hY_lo
      have h2Y : (2 : ℝ) < (Y : ℝ) := (Real.log_lt_log_iff (by norm_num) hY_pos).mp h1
      exact_mod_cast h2Y.le
    have hm_le_Y : m X ≤ ⌊c' * Real.log (Y : ℝ)⌋₊ := by
      have h1 : (m X : ℝ) ≤ c * Real.log (X : ℝ) :=
        le_trans (Nat.cast_le.mpr (hX₁ X hX1)) (Nat.floor_le (mul_nonneg hc0.le hlogX_pos.le))
      have h2 : c * Real.log (X : ℝ) ≤ c' * ((1 - η / 2) * Real.log (X : ℝ)) := by
        have hcc' : c = c' * (1 - η) := by dsimp only [η]; field_simp [hc'_pos.ne']; ring
        have hη_le : 1 - η ≤ 1 - η / 2 := by linarith only [hη_pos]
        rw [hcc', mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hη_le hlogX_pos.le) hc'_pos.le
      have h3 : (m X : ℝ) ≤ c' * Real.log (Y : ℝ) :=
        le_trans (le_trans h1 h2) (mul_le_mul_of_nonneg_left hlogY_lo hc'_pos.le)
      exact Nat.le_floor h3
    have hd := hdiff hY2 hm_le_Y
    have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
    have hdiv_le : K / Real.log (Y : ℝ) ≤ K / (1 - η / 2) / Real.log (X : ℝ) := by
      rw [div_div]
      exact div_le_div_of_nonneg_left hK.le (mul_pos (by linarith only [hη_lt1]) hlogX_pos) hlogY_lo
    exact le_trans hd (mul_le_mul_of_nonneg_left hdiv_le (Nat.cast_nonneg _))
  -- Combine `S_lo` + `S_hi`!
  have hdiff_Icc : ‖(((1 / (X : ℝ) : ℝ) : ℂ)) *
        ∑ n ∈ Finset.Icc 1 X, eUnit (logBase 2 (syracuseIter (m X) (stripTwos n) : ℝ)) -
      (((1 / (X : ℝ) : ℝ) : ℂ)) *
        ∑ n ∈ Finset.Icc 1 X, eUnit ((m X : ℝ) * logBase 2 3) * eUnit (logBase 2 (n : ℝ))‖ ≤
      (2 + K / (1 - η / 2)) / Real.log (X : ℝ) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have hsplit : ∑ n ∈ Finset.Icc 1 X, (eUnit (logBase 2 (syracuseIter (m X) (stripTwos n) : ℝ)) -
          eUnit ((m X : ℝ) * logBase 2 3) * eUnit (logBase 2 (n : ℝ))) =
        (∑ n ∈ S_lo, (eUnit (logBase 2 (syracuseIter (m X) (stripTwos n) : ℝ)) -
          eUnit ((m X : ℝ) * logBase 2 3) * eUnit (logBase 2 (stripTwos n : ℝ)))) +
        (∑ n ∈ S_hi, (eUnit (logBase 2 (syracuseIter (m X) (stripTwos n) : ℝ)) -
          eUnit ((m X : ℝ) * logBase 2 3) * eUnit (logBase 2 (n : ℝ)))) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X) (fun n => twoVal n < V)]
      congr 1
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      rw [eUnit_logBase2_stripTwos hn1]
    rw [hsplit]
    have hlo_norm : ‖∑ n ∈ S_lo, (eUnit (logBase 2 (syracuseIter (m X) (stripTwos n) : ℝ)) -
          eUnit ((m X : ℝ) * logBase 2 3) * eUnit (logBase 2 (stripTwos n : ℝ)))‖ ≤
        (X : ℝ) * (K / (1 - η / 2) / Real.log (X : ℝ)) := by
      rw [hSlo_sum (fun q => eUnit (logBase 2 (syracuseIter (m X) q : ℝ)) -
        eUnit ((m X : ℝ) * logBase 2 3) * eUnit (logBase 2 (q : ℝ)))]
      calc _ ≤ ∑ v ∈ Finset.range V,
            ‖∑ q ∈ oddIcc (X / 2 ^ v), (eUnit (logBase 2 (syracuseIter (m X) q : ℝ)) -
              eUnit ((m X : ℝ) * logBase 2 3) * eUnit (logBase 2 (q : ℝ)))‖ := norm_sum_le _ _
        _ ≤ ∑ v ∈ Finset.range V, ((oddIcc (X / 2 ^ v)).card : ℝ) * (K / (1 - η / 2) / Real.log (X : ℝ)) :=
            Finset.sum_le_sum fun v hv => hv_bound v (Finset.mem_range.mp hv)
        _ = (∑ v ∈ Finset.range V, ((oddIcc (X / 2 ^ v)).card : ℝ)) * (K / (1 - η / 2) / Real.log (X : ℝ)) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (X : ℝ) * (K / (1 - η / 2) / Real.log (X : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_shells (by
              have h1m : 0 < 1 - η / 2 := by linarith only [hη_lt1]
              positivity)
    have hhi_norm : ‖∑ n ∈ S_hi, (eUnit (logBase 2 (syracuseIter (m X) (stripTwos n) : ℝ)) -
          eUnit ((m X : ℝ) * logBase 2 3) * eUnit (logBase 2 (n : ℝ)))‖ ≤
        2 * ((X : ℝ) / Real.log (X : ℝ)) := by
      calc _ ≤ ∑ n ∈ S_hi, ‖eUnit (logBase 2 (syracuseIter (m X) (stripTwos n) : ℝ)) -
            eUnit ((m X : ℝ) * logBase 2 3) * eUnit (logBase 2 (n : ℝ))‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ S_hi, (2 : ℝ) := Finset.sum_le_sum fun _ _ => by
            calc _ ≤ ‖eUnit _‖ + ‖eUnit _ * eUnit _‖ := norm_sub_le _ _
              _ = 2 := by rw [norm_mul, eUnit_norm, eUnit_norm, eUnit_norm]; norm_num
        _ = 2 * (S_hi.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ 2 * ((X : ℝ) / Real.log (X : ℝ)) := mul_le_mul_of_nonneg_left hcard_hi (by norm_num)
    have htot := le_trans (norm_add_le _ _) (add_le_add hlo_norm hhi_norm)
    have hm := mul_le_mul_of_nonneg_left htot (show 0 ≤ 1 / (X : ℝ) by positivity)
    have hrew : (1 / (X : ℝ)) * ((X : ℝ) * (K / (1 - η / 2) / Real.log (X : ℝ)) +
        2 * ((X : ℝ) / Real.log (X : ℝ))) = (2 + K / (1 - η / 2)) / Real.log (X : ℝ) := by
      field_simp [hX_pos.ne', hlogX_pos.ne']; ring
    linarith only [hm, hrew]
  have hw_eq : syrStripEnsembleWeyl (Finset.Icc 1 X) (2 ^ r) (m X) (r : ℤ) =
      (((1 / (X : ℝ) : ℝ) : ℂ)) *
        ∑ n ∈ Finset.Icc 1 X, eUnit (logBase 2 (syracuseIter (m X) (stripTwos n) : ℝ)) := by
    unfold syrStripEnsembleWeyl
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    congr 1; refine Finset.sum_congr rfl fun n _ => ?_
    rw [Int.cast_natCast, r_mul_logBase_pow 2 r (by decide) hr]
  rw [hw_eq]
  have hmain_lo := weyl_logBase_Icc_lower (b := 2) (by decide) (show 1 ≤ X by omega)
  have hErr1 : (2 + K / (1 - η / 2)) / Real.log (X : ℝ) ≤ 1 / 120 := by
    rw [div_le_div_iff₀ hlogX_pos (by norm_num)]; linarith only [hLK]
  have hErr2 : C₁ * (1 + Real.log (X : ℝ)) / (X : ℝ) ≤ 1 / 120 := by
    have hinvX : (X : ℝ)⁻¹ ≤ K_x / (Real.log (X : ℝ)) ^ 2 := by
      have h1 : (X : ℝ)⁻¹ ≤ Real.exp (-(1 / 2 : ℝ) * Real.log (X : ℝ)) := by
        conv_lhs => rw [← Real.exp_log hX_pos, ← Real.exp_neg]
        exact Real.exp_le_exp.mpr (by linarith only [hlogX_pos])
      have h2 := le_trans h1 (hKx (Real.log (X : ℝ)) hlogX_pos)
      rwa [Real.rpow_neg hlogX_pos.le, Real.rpow_natCast, ← div_eq_mul_inv] at h2
    have h1log : 1 + Real.log (X : ℝ) ≤ 2 * Real.log (X : ℝ) := by linarith only [hL100]
    calc C₁ * (1 + Real.log (X : ℝ)) / (X : ℝ)
        ≤ C₁ * (2 * Real.log (X : ℝ)) * (X : ℝ)⁻¹ := by
          rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1log (by positivity)) (by positivity)
      _ ≤ C₁ * (2 * Real.log (X : ℝ)) * (K_x / (Real.log (X : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hinvX (by positivity)
      _ = 2 * C₁ * K_x / Real.log (X : ℝ) := by field_simp [hlogX_pos.ne']
      _ ≤ 1 / 120 := by
          rw [div_le_div_iff₀ hlogX_pos (by norm_num)]; linarith only [hLC1]
  have hphase_norm : ‖(((1 / (X : ℝ) : ℝ) : ℂ)) *
      ∑ n ∈ Finset.Icc 1 X, eUnit ((m X : ℝ) * logBase 2 3) * eUnit (logBase 2 (n : ℝ))‖ =
      ‖(((1 / (X : ℝ) : ℝ) : ℂ)) * ∑ n ∈ Finset.Icc 1 X, eUnit (logBase 2 (n : ℝ))‖ := by
    rw [← Finset.mul_sum, mul_left_comm, norm_mul, eUnit_norm, one_mul]
  have hrev := norm_sub_norm_le
    ((((1 / (X : ℝ) : ℝ) : ℂ)) *
      ∑ n ∈ Finset.Icc 1 X, eUnit ((m X : ℝ) * logBase 2 3) * eUnit (logBase 2 (n : ℝ)))
    ((((1 / (X : ℝ) : ℝ) : ℂ)) *
      ∑ n ∈ Finset.Icc 1 X, eUnit (logBase 2 (syracuseIter (m X) (stripTwos n) : ℝ)))
  rw [norm_sub_rev, hphase_norm] at hrev
  dsimp only [ω, C₁] at hgap hErr2
  linarith only [hrev, hdiff_Icc, hmain_lo, hgap, hErr1, hErr2]

/-- Explicit `b = 2` Syracuse Weyl non-decay (`‖W(X, m X; 2, 1)‖ ≥ 1/12` eventually). -/
theorem syracuse_ensemble_base2_weyl_lower {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) {m : ℕ → ℕ}
    (hm_le : ∀ᶠ X : ℕ in Filter.atTop, m X ≤ ⌊c * Real.log (X : ℝ)⌋₊) :
    ∀ᶠ X : ℕ in Filter.atTop,
      (1 / 12 : ℝ) ≤ ‖syrStripEnsembleWeyl (Finset.Icc 1 X) 2 (m X) 1‖ := by
  simpa using syracuse_ensemble_pow2_weyl_lower_Icc (r := 1) le_rfl hc0 hclt hm_le

/-- **Theorem 5.2(c) — Mantissa Equidistribution FAILS for Syracuse at EVERY `b = 2^r` (`r ≥ 1`)** (on `oddIcc X`). -/
theorem syracuse_ensemble_pow2_mantissa_fails_odd_Icc {r : ℕ} (hr : 1 ≤ r) {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) {m : ℕ → ℕ}
    (hm_le : ∀ᶠ X : ℕ in Filter.atTop, m X ≤ ⌊c * Real.log (X : ℝ)⌋₊) :
    ¬ (∀ α β : ℝ, 0 ≤ α → α < β → β ≤ 1 →
        Filter.Tendsto (fun X =>
          probOddIcc X (fun n => α ≤ mantissa (2 ^ r) (syracuseIter (m X) n) ∧
            mantissa (2 ^ r) (syracuseIter (m X) n) < β)) Filter.atTop (nhds (β - α))) := by
  intro hequi
  have hne : ∀ᶠ X in Filter.atTop, (oddIcc X).Nonempty :=
    Filter.eventually_atTop.mpr ⟨1, fun X hX => ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hX⟩, by decide⟩⟩⟩
  have hlow := syracuse_ensemble_pow2_weyl_lower_odd_Icc hr hc0 hclt hm_le
  have hnot := not_mantissa_equidist_of_weyl_lower
    (S := oddIcc) (y := fun X n => logBase (2 ^ r) (syracuseIter (m X) n : ℝ))
    hne (h := (r : ℤ)) (by exact_mod_cast (show r ≠ 0 by omega)) (c₀ := 1 / 12) (by norm_num) hlow
  apply hnot
  intro α β hα0 hαβ hβ1
  refine (hequi α β hα0 hαβ hβ1).congr fun X => ?_
  unfold probOddIcc
  congr 1; exact congrArg Nat.cast (filter_card_eq_of_iff (oddIcc X) fun _ _ => Iff.rfl)

/-- **Theorem 5.2(d) — Mantissa Equidistribution FAILS for Syracuse at EVERY `b = 2^r` (`r ≥ 1`)** (on `Finset.Icc 1 X`). -/
theorem syracuse_ensemble_pow2_mantissa_fails {r : ℕ} (hr : 1 ≤ r) {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) {m : ℕ → ℕ}
    (hm_le : ∀ᶠ X : ℕ in Filter.atTop, m X ≤ ⌊c * Real.log (X : ℝ)⌋₊) :
    ¬ (∀ α β : ℝ, 0 ≤ α → α < β → β ≤ 1 →
        Filter.Tendsto (fun X =>
          probIcc X (fun n => α ≤ mantissa (2 ^ r) (syracuseIter (m X) (stripTwos n)) ∧
            mantissa (2 ^ r) (syracuseIter (m X) (stripTwos n)) < β)) Filter.atTop (nhds (β - α))) := by
  intro hequi
  have hne : ∀ᶠ X in Filter.atTop, (Finset.Icc 1 X).Nonempty :=
    Filter.eventually_atTop.mpr ⟨1, fun X hX => ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hX⟩⟩⟩
  have hlow := syracuse_ensemble_pow2_weyl_lower_Icc hr hc0 hclt hm_le
  have hnot := not_mantissa_equidist_of_weyl_lower
    (S := fun X => Finset.Icc 1 X) (y := fun X n => logBase (2 ^ r) (syracuseIter (m X) (stripTwos n) : ℝ))
    hne (h := (r : ℤ)) (by exact_mod_cast (show r ≠ 0 by omega)) (c₀ := 1 / 12) (by norm_num) hlow
  apply hnot
  intro α β hα0 hαβ hβ1
  refine (hequi α β hα0 hαβ hβ1).congr fun X => ?_
  unfold probIcc
  simp only [Nat.card_Icc, Nat.add_sub_cancel]
  congr 1; exact congrArg Nat.cast (filter_card_eq_of_iff (Finset.Icc 1 X) fun _ _ => Iff.rfl)

/-- Explicit `b = 2` Syracuse mantissa equidistribution failure theorem. -/
theorem syracuse_ensemble_base2_mantissa_fails {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) {m : ℕ → ℕ}
    (hm_le : ∀ᶠ X : ℕ in Filter.atTop, m X ≤ ⌊c * Real.log (X : ℝ)⌋₊) :
    ¬ (∀ α β : ℝ, 0 ≤ α → α < β → β ≤ 1 →
        Filter.Tendsto (fun X =>
          probIcc X (fun n => α ≤ mantissa 2 (syracuseIter (m X) (stripTwos n)) ∧
            mantissa 2 (syracuseIter (m X) (stripTwos n)) < β)) Filter.atTop (nhds (β - α))) := by
  simpa using syracuse_ensemble_pow2_mantissa_fails (r := 1) le_rfl hc0 hclt hm_le

/-- **Theorem 5.3(a) — Exact Necessary-and-Sufficient Non-Power-of-2 Characterization for Syracuse
Ensemble Mantissa Equidistribution (on `oddIcc X`)**:
for EVERY base `b ≥ 2`, `0 < c < 1 / log(4/3)`, and `m X → ∞` with `m X ≤ ⌊c * log X⌋₊`,
Syracuse ensemble mantissas are equidistributed in base `b` IF AND ONLY IF `¬ ∃ r : ℕ, b = 2 ^ r`! -/
theorem syracuse_ensemble_mantissa_equidist_iff_not_pow_two_odd_Icc {b : ℕ} (hb : 2 ≤ b)
    {c : ℝ} (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ))
    {m : ℕ → ℕ} (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hm_le : ∀ᶠ X : ℕ in Filter.atTop, m X ≤ ⌊c * Real.log (X : ℝ)⌋₊) :
    (∀ α β : ℝ, 0 ≤ α → α < β → β ≤ 1 →
        Filter.Tendsto (fun X =>
          probOddIcc X (fun n => α ≤ mantissa b (syracuseIter (m X) n) ∧
            mantissa b (syracuseIter (m X) n) < β)) Filter.atTop (nhds (β - α))) ↔
      ¬ ∃ r : ℕ, b = 2 ^ r := by
  constructor
  · intro hequi ⟨r, hr_eq⟩
    have hr1 : 1 ≤ r := by
      by_contra hr0
      have hr' : r = 0 := by omega
      rw [hr', pow_zero] at hr_eq; omega
    subst hr_eq
    exact syracuse_ensemble_pow2_mantissa_fails_odd_Icc hr1 hc0 hclt hm_le hequi
  · intro hnot α β hα0 hαβ hβ1
    exact syracuse_ensemble_mantissa_equidist_odd_Icc hb hnot hc0 hclt hm_top hm_le hα0 hαβ hβ1

/-- **Theorem 5.3(b) — Exact Necessary-and-Sufficient Non-Power-of-2 Characterization for Syracuse
Ensemble Mantissa Equidistribution (on `Finset.Icc 1 X`)**:
for EVERY base `b ≥ 2`, `0 < c < 1 / log(4/3)`, and `m X → ∞` with `m X ≤ ⌊c * log X⌋₊`,
Syracuse ensemble mantissas are equidistributed in base `b` IF AND ONLY IF `¬ ∃ r : ℕ, b = 2 ^ r`! -/
theorem syracuse_ensemble_mantissa_equidist_iff_not_pow_two {b : ℕ} (hb : 2 ≤ b)
    {c : ℝ} (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ))
    {m : ℕ → ℕ} (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hm_le : ∀ᶠ X : ℕ in Filter.atTop, m X ≤ ⌊c * Real.log (X : ℝ)⌋₊) :
    (∀ α β : ℝ, 0 ≤ α → α < β → β ≤ 1 →
        Filter.Tendsto (fun X =>
          probIcc X (fun n => α ≤ mantissa b (syracuseIter (m X) (stripTwos n)) ∧
            mantissa b (syracuseIter (m X) (stripTwos n)) < β)) Filter.atTop (nhds (β - α))) ↔
      ¬ ∃ r : ℕ, b = 2 ^ r := by
  constructor
  · intro hequi ⟨r, hr_eq⟩
    have hr1 : 1 ≤ r := by
      by_contra hr0
      have hr' : r = 0 := by omega
      rw [hr', pow_zero] at hr_eq; omega
    subst hr_eq
    exact syracuse_ensemble_pow2_mantissa_fails hr1 hc0 hclt hm_le hequi
  · intro hnot α β hα0 hαβ hβ1
    exact syracuse_ensemble_mantissa_equidist_Icc hb hnot hc0 hclt hm_top hm_le hα0 hαβ hβ1

/-- **Theorem 5.4(a) — Compressed-Collatz Ensemble Weyl Lower Bound at `b = 3^r` (`r ≥ 1`)**:
harmonic `h = r` NEVER decays (`‖W_comp(Icc 1 X, m X; 3^r, r)‖ ≥ 1/8` eventually)! -/
theorem comp_ensemble_pow3_weyl_lower {r : ℕ} (hr : 1 ≤ r) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) {m : ℕ → ℕ}
    (hm_le : ∀ᶠ X : ℕ in Filter.atTop, m X ≤ ⌊(1 - ε) * logBase 2 (X : ℝ)⌋₊) :
    ∀ᶠ X : ℕ in Filter.atTop,
      (1 / 8 : ℝ) ≤ ‖compEnsembleWeyl (Finset.Icc 1 X) (3 ^ r) (m X) (r : ℤ)‖ := by
  have hlog3 : 0 < Real.log ((3 : ℕ) : ℝ) := log_base_pos (by decide)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨K_ε, hKε_pos, hdec⟩ := exp_neg_mul_le_rpow_neg_ebl 2 (c := ε) hε0
  obtain ⟨K_x, hKx_pos, hKx⟩ := exp_neg_mul_le_rpow_neg_ebl 2 (c := 1 / 2) (by norm_num)
  set ω : ℝ := 2 * Real.pi / Real.log ((3 : ℕ) : ℝ)
  set C₁ : ℝ := 6 * ω ^ 2 + 2 * ω
  set K_d : ℝ := 2 + 2 * Real.pi / Real.log ((3 : ℕ) : ℝ) * K_ε
  have hgap : (0 : ℝ) < 1 / Real.sqrt (1 + ω ^ 2) - 1 / 7 := by
    dsimp only [ω]; linarith only [inv_sqrt_base3_gt_one_seventh]
  rcases Filter.eventually_atTop.mp hm_le with ⟨X₁, hX₁⟩
  -- Margin `1/7 - 1/8 = 1/56`, split as `1/112 + 1/112`!
  set L_thr : ℝ := max 4 (max (112 * K_d) (224 * C₁ * K_x + 4))
  set X_cut : ℕ := max (max X₁ 4) (⌈Real.exp L_thr⌉₊ + 1)
  refine Filter.eventually_atTop.mpr ⟨X_cut, fun X hX => ?_⟩
  have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX4 : 4 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hlog_gt : L_thr < Real.log (X : ℝ) := by
    have h1 : ⌈Real.exp L_thr⌉₊ + 1 ≤ X := le_trans (le_max_right _ _) hX
    have h2 : Real.exp L_thr < (X : ℝ) := by
      have := Nat.le_ceil (Real.exp L_thr)
      have hR : (⌈Real.exp L_thr⌉₊ : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast h1
      linarith only [this, hR]
    have := Real.log_lt_log (Real.exp_pos _) h2; rwa [Real.log_exp] at this
  have hL4 : 4 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlog_gt.le
  have hLKd : 112 * K_d < Real.log (X : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hlog_gt
  have hLC1 : 224 * C₁ * K_x + 4 < Real.log (X : ℝ) := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hlog_gt
  have h2m_div : ((2 ^ m X : ℕ) : ℝ) / (X : ℝ) ≤ K_ε / (Real.log (X : ℝ)) ^ 2 := by
    have hm_leX : (m X : ℝ) ≤ (1 - ε) * (Real.log (X : ℝ) / Real.log 2) := by
      have hfl := Nat.floor_le (mul_nonneg (show (0 : ℝ) ≤ 1 - ε by linarith only [hε1]) (div_nonneg hlogX_pos.le hlog2.le))
      have h1 : (m X : ℝ) ≤ (⌊(1 - ε) * logBase 2 (X : ℝ)⌋₊ : ℝ) := by exact_mod_cast hX₁ X hX1
      unfold logBase at h1; rw [Nat.cast_ofNat] at h1
      exact le_trans h1 hfl
    have hmlog2 : (m X : ℝ) * Real.log 2 ≤ (1 - ε) * Real.log (X : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hm_leX hlog2.le
      rwa [mul_div_assoc', div_mul_cancel₀ _ hlog2.ne'] at h1
    have h2m_eq : ((2 ^ m X : ℕ) : ℝ) = Real.exp ((m X : ℝ) * Real.log 2) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.log_pow, Real.exp_log (by positivity)]
    have hX_eq : (X : ℝ) = Real.exp (Real.log (X : ℝ)) := (Real.exp_log hX_pos).symm
    have h1 : ((2 ^ m X : ℕ) : ℝ) / (X : ℝ) ≤ Real.exp (-ε * Real.log (X : ℝ)) := by
      conv_lhs => rw [h2m_eq, hX_eq, ← Real.exp_sub]
      exact Real.exp_le_exp.mpr (by linarith only [hmlog2])
    have h2 := hdec (Real.log (X : ℝ)) hlogX_pos
    rw [Real.rpow_neg hlogX_pos.le, Real.rpow_natCast, ← div_eq_mul_inv] at h2
    exact le_trans h1 h2
  have hlog_2m_div : Real.log (X : ℝ) * (((2 ^ m X : ℕ) : ℝ) / (X : ℝ)) ≤ K_ε / Real.log (X : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left h2m_div hlogX_pos.le
    have hrew : Real.log (X : ℝ) * (K_ε / (Real.log (X : ℝ)) ^ 2) = K_ε / Real.log (X : ℝ) := by
      field_simp [hlogX_pos.ne']
    linarith only [h1, hrew]
  -- Split `Finset.Icc 1 X` at `N₀ = ⌊X / log X⌋₊`.
  set N₀ : ℕ := ⌊(X : ℝ) / Real.log (X : ℝ)⌋₊
  set S_sm : Finset ℕ := (Finset.Icc 1 X).filter (fun n => n ≤ N₀)
  set S_lg : Finset ℕ := (Finset.Icc 1 X).filter (fun n => ¬ n ≤ N₀)
  have hsm_card : (S_sm.card : ℝ) ≤ (X : ℝ) / Real.log (X : ℝ) := by
    have hsub : S_sm ⊆ Finset.Icc 1 N₀ := fun n hn => by
      rcases Finset.mem_filter.mp hn with ⟨hnIcc, hle⟩
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hnIcc).1, hle⟩
    have h1 : (S_sm.card : ℝ) ≤ (N₀ : ℝ) := by
      have := Finset.card_le_card hsub; rw [Nat.card_Icc, Nat.add_sub_cancel] at this; exact_mod_cast this
    exact le_trans h1 (Nat.floor_le (by positivity))
  have hdiff_Icc : ‖(((1 / (X : ℝ) : ℝ) : ℂ)) *
        ∑ n ∈ Finset.Icc 1 X, eUnit (logBase 3 (compIter (m X) n : ℝ)) -
      (((1 / (X : ℝ) : ℝ) : ℂ)) *
        ∑ n ∈ Finset.Icc 1 X, eUnit (-(m X : ℝ) * logBase 3 2) * eUnit (logBase 3 (n : ℝ))‖ ≤
      K_d / Real.log (X : ℝ) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have hsplit : ∑ n ∈ Finset.Icc 1 X, (eUnit (logBase 3 (compIter (m X) n : ℝ)) -
          eUnit (-(m X : ℝ) * logBase 3 2) * eUnit (logBase 3 (n : ℝ))) =
        (∑ n ∈ S_sm, (eUnit (logBase 3 (compIter (m X) n : ℝ)) -
          eUnit (-(m X : ℝ) * logBase 3 2) * eUnit (logBase 3 (n : ℝ)))) +
        (∑ n ∈ S_lg, (eUnit (logBase 3 (compIter (m X) n : ℝ)) -
          eUnit (-(m X : ℝ) * logBase 3 2) * eUnit (logBase 3 (n : ℝ)))) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit]
    have hsm_norm : ‖∑ n ∈ S_sm, (eUnit (logBase 3 (compIter (m X) n : ℝ)) -
          eUnit (-(m X : ℝ) * logBase 3 2) * eUnit (logBase 3 (n : ℝ)))‖ ≤
        2 * ((X : ℝ) / Real.log (X : ℝ)) := by
      calc _ ≤ ∑ n ∈ S_sm, ‖eUnit (logBase 3 (compIter (m X) n : ℝ)) -
            eUnit (-(m X : ℝ) * logBase 3 2) * eUnit (logBase 3 (n : ℝ))‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ S_sm, (2 : ℝ) := Finset.sum_le_sum fun _ _ => by
            calc _ ≤ ‖eUnit _‖ + ‖eUnit _ * eUnit _‖ := norm_sub_le _ _
              _ = 2 := by rw [norm_mul, eUnit_norm, eUnit_norm, eUnit_norm]; norm_num
        _ = 2 * (S_sm.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ 2 * ((X : ℝ) / Real.log (X : ℝ)) := mul_le_mul_of_nonneg_left hsm_card (by norm_num)
    have hlg_norm : ‖∑ n ∈ S_lg, (eUnit (logBase 3 (compIter (m X) n : ℝ)) -
          eUnit (-(m X : ℝ) * logBase 3 2) * eUnit (logBase 3 (n : ℝ)))‖ ≤
        (X : ℝ) * (2 * Real.pi / Real.log ((3 : ℕ) : ℝ) * (K_ε / Real.log (X : ℝ))) := by
      have hcard_lg : (S_lg.card : ℝ) ≤ (X : ℝ) := by
        have := Finset.card_filter_le (Finset.Icc 1 X) (fun n => ¬ n ≤ N₀)
        rw [Nat.card_Icc, Nat.add_sub_cancel] at this; exact_mod_cast this
      calc _ ≤ ∑ n ∈ S_lg, ‖eUnit (logBase 3 (compIter (m X) n : ℝ)) -
            eUnit (-(m X : ℝ) * logBase 3 2) * eUnit (logBase 3 (n : ℝ))‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ S_lg, (2 * Real.pi / Real.log ((3 : ℕ) : ℝ) * (K_ε / Real.log (X : ℝ))) := by
            refine Finset.sum_le_sum fun n hn => ?_
            rcases Finset.mem_filter.mp hn with ⟨hnIcc, hn_gt⟩
            have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnIcc).1
            have hn_ge_cut : (X : ℝ) / Real.log (X : ℝ) ≤ (n : ℝ) := by
              have hN1 : N₀ + 1 ≤ n := by omega
              have hfl := Nat.lt_floor_add_one ((X : ℝ) / Real.log (X : ℝ))
              have hR : (N₀ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hN1
              linarith only [hfl, hR]
            have hlog_ci := log_compIter_approx (m := m X) hn1
            have he_eq : eUnit (-(m X : ℝ) * logBase 3 2) * eUnit (logBase 3 (n : ℝ)) =
                eUnit (logBase 3 (n : ℝ) + (compOddCount (m X) n : ℝ) - (m X : ℝ) * logBase 3 2) := by
              rw [← eUnit_add, show logBase 3 (n : ℝ) + (compOddCount (m X) n : ℝ) - (m X : ℝ) * logBase 3 2 =
                  (-(m X : ℝ) * logBase 3 2 + logBase 3 (n : ℝ)) + ((compOddCount (m X) n : ℤ) : ℝ) by push_cast; ring,
                  eUnit_add_int]
            rw [he_eq]
            have hphase : logBase 3 (compIter (m X) n : ℝ) -
                (logBase 3 (n : ℝ) + (compOddCount (m X) n : ℝ) - (m X : ℝ) * logBase 3 2) =
                (Real.log (compIter (m X) n : ℝ) -
                  (Real.log (n : ℝ) + (compOddCount (m X) n : ℝ) * Real.log 3 - (m X : ℝ) * Real.log 2)) /
                  Real.log ((3 : ℕ) : ℝ) := by
              unfold logBase; rw [Nat.cast_ofNat]
              have h3ne : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
              field_simp [h3ne]
            have h2mn : (2 ^ m X : ℝ) / (n : ℝ) ≤ K_ε / Real.log (X : ℝ) := by
              have h1 : (2 ^ m X : ℝ) / (n : ℝ) ≤ (2 ^ m X : ℝ) / ((X : ℝ) / Real.log (X : ℝ)) :=
                div_le_div_of_nonneg_left (by positivity) (div_pos hX_pos hlogX_pos) hn_ge_cut
              have h2 : (2 ^ m X : ℝ) / ((X : ℝ) / Real.log (X : ℝ)) =
                  Real.log (X : ℝ) * (((2 ^ m X : ℕ) : ℝ) / (X : ℝ)) := by
                push_cast; field_simp [hX_pos.ne', hlogX_pos.ne']
              linarith only [h1, h2, hlog_2m_div]
            calc ‖eUnit (logBase 3 (compIter (m X) n : ℝ)) -
                  eUnit (logBase 3 (n : ℝ) + (compOddCount (m X) n : ℝ) - (m X : ℝ) * logBase 3 2)‖
                ≤ 2 * Real.pi * |logBase 3 (compIter (m X) n : ℝ) -
                    (logBase 3 (n : ℝ) + (compOddCount (m X) n : ℝ) - (m X : ℝ) * logBase 3 2)| :=
                  norm_eUnit_sub_eUnit_le _ _
              _ = 2 * Real.pi / Real.log ((3 : ℕ) : ℝ) *
                    (Real.log (compIter (m X) n : ℝ) -
                      (Real.log (n : ℝ) + (compOddCount (m X) n : ℝ) * Real.log 3 - (m X : ℝ) * Real.log 2)) := by
                  rw [hphase, abs_div, abs_of_pos hlog3, abs_of_nonneg hlog_ci.1]; ring
              _ ≤ 2 * Real.pi / Real.log ((3 : ℕ) : ℝ) * (K_ε / Real.log (X : ℝ)) :=
                  mul_le_mul_of_nonneg_left (le_trans hlog_ci.2 h2mn) (by positivity)
        _ = (S_lg.card : ℝ) * (2 * Real.pi / Real.log ((3 : ℕ) : ℝ) * (K_ε / Real.log (X : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (X : ℝ) * (2 * Real.pi / Real.log ((3 : ℕ) : ℝ) * (K_ε / Real.log (X : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_lg (by positivity)
    have htot := le_trans (norm_add_le _ _) (add_le_add hsm_norm hlg_norm)
    have hm := mul_le_mul_of_nonneg_left htot (show 0 ≤ 1 / (X : ℝ) by positivity)
    have hrew : (1 / (X : ℝ)) * (2 * ((X : ℝ) / Real.log (X : ℝ)) +
        (X : ℝ) * (2 * Real.pi / Real.log ((3 : ℕ) : ℝ) * (K_ε / Real.log (X : ℝ)))) =
        K_d / Real.log (X : ℝ) := by
      dsimp only [K_d]; field_simp [hX_pos.ne', hlogX_pos.ne']
    linarith only [hm, hrew]
  have hw_eq : compEnsembleWeyl (Finset.Icc 1 X) (3 ^ r) (m X) (r : ℤ) =
      (((1 / (X : ℝ) : ℝ) : ℂ)) *
        ∑ n ∈ Finset.Icc 1 X, eUnit (logBase 3 (compIter (m X) n : ℝ)) := by
    unfold compEnsembleWeyl
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    congr 1; refine Finset.sum_congr rfl fun n _ => ?_
    rw [Int.cast_natCast, r_mul_logBase_pow 3 r (by decide) hr]
  rw [hw_eq]
  have hmain_lo := weyl_logBase_Icc_lower (b := 3) (by decide) (show 1 ≤ X by omega)
  have hErr1 : K_d / Real.log (X : ℝ) ≤ 1 / 112 := by
    rw [div_le_div_iff₀ hlogX_pos (by norm_num)]; linarith only [hLKd]
  have hErr2 : C₁ * (1 + Real.log (X : ℝ)) / (X : ℝ) ≤ 1 / 112 := by
    have hinvX : (X : ℝ)⁻¹ ≤ K_x / (Real.log (X : ℝ)) ^ 2 := by
      have h1 : (X : ℝ)⁻¹ ≤ Real.exp (-(1 / 2 : ℝ) * Real.log (X : ℝ)) := by
        conv_lhs => rw [← Real.exp_log hX_pos, ← Real.exp_neg]
        exact Real.exp_le_exp.mpr (by linarith only [hlogX_pos])
      have h2 := le_trans h1 (hKx (Real.log (X : ℝ)) hlogX_pos)
      rwa [Real.rpow_neg hlogX_pos.le, Real.rpow_natCast, ← div_eq_mul_inv] at h2
    have h1log : 1 + Real.log (X : ℝ) ≤ 2 * Real.log (X : ℝ) := by linarith only [hL4]
    calc C₁ * (1 + Real.log (X : ℝ)) / (X : ℝ)
        ≤ C₁ * (2 * Real.log (X : ℝ)) * (X : ℝ)⁻¹ := by
          rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1log (by positivity)) (by positivity)
      _ ≤ C₁ * (2 * Real.log (X : ℝ)) * (K_x / (Real.log (X : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hinvX (by positivity)
      _ = 2 * C₁ * K_x / Real.log (X : ℝ) := by field_simp [hlogX_pos.ne']
      _ ≤ 1 / 112 := by
          rw [div_le_div_iff₀ hlogX_pos (by norm_num)]; linarith only [hLC1]
  have hphase_norm : ‖(((1 / (X : ℝ) : ℝ) : ℂ)) *
      ∑ n ∈ Finset.Icc 1 X, eUnit (-(m X : ℝ) * logBase 3 2) * eUnit (logBase 3 (n : ℝ))‖ =
      ‖(((1 / (X : ℝ) : ℝ) : ℂ)) * ∑ n ∈ Finset.Icc 1 X, eUnit (logBase 3 (n : ℝ))‖ := by
    rw [← Finset.mul_sum, mul_left_comm, norm_mul, eUnit_norm, one_mul]
  have hrev := norm_sub_norm_le
    ((((1 / (X : ℝ) : ℝ) : ℂ)) *
      ∑ n ∈ Finset.Icc 1 X, eUnit (-(m X : ℝ) * logBase 3 2) * eUnit (logBase 3 (n : ℝ)))
    ((((1 / (X : ℝ) : ℝ) : ℂ)) *
      ∑ n ∈ Finset.Icc 1 X, eUnit (logBase 3 (compIter (m X) n : ℝ)))
  rw [norm_sub_rev, hphase_norm] at hrev
  dsimp only [ω, C₁] at hgap hErr2
  linarith only [hrev, hdiff_Icc, hmain_lo, hgap, hErr1, hErr2]

/-- Explicit `b = 3` Compressed-Collatz Weyl non-decay (`‖W_comp(Icc 1 X, m X; 3, 1)‖ ≥ 1/8` eventually). -/
theorem comp_ensemble_base3_weyl_lower {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {m : ℕ → ℕ}
    (hm_le : ∀ᶠ X : ℕ in Filter.atTop, m X ≤ ⌊(1 - ε) * logBase 2 (X : ℝ)⌋₊) :
    ∀ᶠ X : ℕ in Filter.atTop,
      (1 / 8 : ℝ) ≤ ‖compEnsembleWeyl (Finset.Icc 1 X) 3 (m X) 1‖ := by
  simpa using comp_ensemble_pow3_weyl_lower (r := 1) le_rfl hε0 hε1 hm_le

/-- **Theorem 5.4(b) — Mantissa Equidistribution FAILS for Compressed Collatz at EVERY `b = 3^r` (`r ≥ 1`)**. -/
theorem comp_ensemble_pow3_mantissa_fails {r : ℕ} (hr : 1 ≤ r) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) {m : ℕ → ℕ}
    (hm_le : ∀ᶠ X : ℕ in Filter.atTop, m X ≤ ⌊(1 - ε) * logBase 2 (X : ℝ)⌋₊) :
    ¬ (∀ α β : ℝ, 0 ≤ α → α < β → β ≤ 1 →
        Filter.Tendsto (fun X =>
          probIcc X (fun n => α ≤ mantissa (3 ^ r) (compIter (m X) n) ∧
            mantissa (3 ^ r) (compIter (m X) n) < β)) Filter.atTop (nhds (β - α))) := by
  intro hequi
  have hne : ∀ᶠ X in Filter.atTop, (Finset.Icc 1 X).Nonempty :=
    Filter.eventually_atTop.mpr ⟨1, fun X hX => ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hX⟩⟩⟩
  have hlow := comp_ensemble_pow3_weyl_lower hr hε0 hε1 hm_le
  have hnot := not_mantissa_equidist_of_weyl_lower
    (S := fun X => Finset.Icc 1 X) (y := fun X n => logBase (3 ^ r) (compIter (m X) n : ℝ))
    hne (h := (r : ℤ)) (by exact_mod_cast (show r ≠ 0 by omega)) (c₀ := 1 / 8) (by norm_num) hlow
  apply hnot
  intro α β hα0 hαβ hβ1
  refine (hequi α β hα0 hαβ hβ1).congr fun X => ?_
  unfold probIcc
  simp only [Nat.card_Icc, Nat.add_sub_cancel]
  congr 1; exact congrArg Nat.cast (filter_card_eq_of_iff (Finset.Icc 1 X) fun _ _ => Iff.rfl)

/-- Explicit `b = 3` Compressed-Collatz mantissa equidistribution failure theorem. -/
theorem comp_ensemble_base3_mantissa_fails {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {m : ℕ → ℕ}
    (hm_le : ∀ᶠ X : ℕ in Filter.atTop, m X ≤ ⌊(1 - ε) * logBase 2 (X : ℝ)⌋₊) :
    ¬ (∀ α β : ℝ, 0 ≤ α → α < β → β ≤ 1 →
        Filter.Tendsto (fun X =>
          probIcc X (fun n => α ≤ mantissa 3 (compIter (m X) n) ∧
            mantissa 3 (compIter (m X) n) < β)) Filter.atTop (nhds (β - α))) := by
  simpa using comp_ensemble_pow3_mantissa_fails (r := 1) le_rfl hε0 hε1 hm_le

/-- **Theorem 5.5 — Exact Necessary-and-Sufficient Non-Power-of-3 Characterization for Compressed-Collatz
Ensemble Mantissa Equidistribution**:
for EVERY base `b ≥ 2`, `0 < ε < 1`, and `m X → ∞` with `m X ≤ ⌊(1 - ε) * logBase 2 X⌋₊`,
compressed-Collatz ensemble mantissas are equidistributed in base `b` IF AND ONLY IF `¬ ∃ r : ℕ, b = 3 ^ r`! -/
theorem comp_ensemble_mantissa_equidist_iff_not_pow_three {b : ℕ} (hb : 2 ≤ b)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {m : ℕ → ℕ} (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hm_le : ∀ᶠ X : ℕ in Filter.atTop, m X ≤ ⌊(1 - ε) * logBase 2 (X : ℝ)⌋₊) :
    (∀ α β : ℝ, 0 ≤ α → α < β → β ≤ 1 →
        Filter.Tendsto (fun X =>
          probIcc X (fun n => α ≤ mantissa b (compIter (m X) n) ∧
            mantissa b (compIter (m X) n) < β)) Filter.atTop (nhds (β - α))) ↔
      ¬ ∃ r : ℕ, b = 3 ^ r := by
  constructor
  · intro hequi ⟨r, hr_eq⟩
    have hr1 : 1 ≤ r := by
      by_contra hr0
      have hr' : r = 0 := by omega
      rw [hr', pow_zero] at hr_eq; omega
    subst hr_eq
    exact comp_ensemble_pow3_mantissa_fails hr1 hε0 hε1 hm_le hequi
  · intro hnot α β hα0 hαβ hβ1
    exact comp_ensemble_mantissa_equidist_Icc hb hnot hε0 hε1 hm_top hm_le hα0 hαβ hβ1

end SharpNonPowerDichotomy