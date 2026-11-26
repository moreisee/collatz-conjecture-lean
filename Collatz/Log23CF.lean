module

public import Collatz.FareyCycles
public import Collatz.MCycles
public import Collatz.NearSturmianCycles
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Certified 50-Digit Bounds on `Real.log 2`, `Real.log 3`, and the Continued-Fraction Push to `3.47 × 10^24`

This file builds the real-logarithm arithmetic and continued-fraction engine for unconditional
linear-forms-in-logarithms elimination of Collatz cycles:

1. **Exact `atanh` Taylor-Series Bounds** (`atanhPoly_lt_log_div`, `log_div_lt_atanhPoly_add_tail`):
   proved via monotonicity (`strictMonoOn_of_deriv_pos`) of `log((1+t)/(1-t)) - 2 ∑_{j<N} t^(2j+1)/(2j+1)`
   whose derivative is identically `2 * t^(2N) / (1 - t^2)`.
2. **Certified 50-Digit Rational Brackets on `Real.log 2` and `Real.log 3`**:
   instantiated at `x = 1/3` (`log 2`) and `x = 1/5` (`log (3/2)`) via pure-`ℕ` fixed-point
   summation (`10^55` internal scale), yielding exact `10^{-50}` brackets `log2_gt_lo`,
   `log2_lt_hi`, `log3_gt_lo`, `log3_lt_hi`.
3. **Real-Log Unimodular Farey-Sandwich Engine** (`real_farey_sandwich_step`):
   if `p₁ * q₀ = p₀ * q₁ + 1`, `p₀ * log 2 < q₀ * log 3`, `0 < S * log 2 - k * log 3`, and
   `q₁ * (S * log 2 - k * log 3) < k * (p₁ * log 2 - q₁ * log 3)`, then
   `k = a * q₁ + b * q₀` and `S = a * p₁ + b * p₀` with `a, b ≥ 1`, hence `q₁ + q₀ ≤ k`.
4. **Certified Continued-Fraction Push Past `10^13`, `10^14`, `10^20`, and `3.47 × 10^24`**:
   - `cf_push_to_3e24_of_pow_div30` & `cf_push_to_10_pow_13` / `cf_push_to_10_pow_14` /
     `cf_push_to_10_pow_20` / `cf_push_to_10_pow_24`:
     any `k ≥ 971` with `0 < S * log 2 - k * log 3 < 2^(-(k:ℝ)/30)` satisfies
     `k ≥ 3,473,229,337,418,774,934,657,366` (`> 3.47 × 10^24`).
   - `cf_push_to_3e24_of_nat_div30`: pure-`ℕ` equivalent (`2^(k/30) * (2^S - 3^k) ≤ 3^k`).
   - `cf_push_to_3e24_of_pow_div100` & `cf_push_to_3e24_of_nat_div100`: for `k ≥ 2966`, even
     `S * log 2 - k * log 3 < 2^(-(k:ℝ)/100)` forces `k ≥ 3,473,229,337,418,774,934,657,366`.
   - `real_rpow_div30_of_tail`, `subexp_nat_div29_of_tail`, `subexp_nat_div2_of_tail`:
     direct bridges combining any effective linear-form lower bound above `k₀ ≤ 3.47 × 10^24`
     with the CF push to cover all `k ≥ 971`.
5. **Unconditional `3.47 × 10^24` Lower Bounds & Route C Elimination Bridges**:
   - Unconditional lower bounds `≥ 3,473,229,337,418,774,934,657,366` for all nontrivial
     Steiner 1-cycles (`steiner_m_ge_3e24`), all `m`-spaced Sturmian cycles (`mSpaced_k_ge_3e24`),
     and all nontrivial Simons–de Weger `2..6`-cycles (`twoCycle_K_ge_3e24` .. `sixCycle_K_ge_3e24`).
   - Direct real-tail elimination theorems (`steiner_theorem_of_real_tail`,
     `no_mSpaced_cycle_of_real_tail`, `no_nontrivial_{two..six}Cycle_of_real_tail`) reducing all
     seven landmark cycle theorems to a single effective tail bound above any `k₀ ≤ 3.47 × 10^24`.
-/

@[expose] public section

/-!
## 1. Exact `atanh` Series Bounds and Certified 50-Digit Brackets on `Real.log 2` and `Real.log 3`
-/

/-- The `N`-term `2 * atanh` Taylor polynomial `2 * ∑_{j < N} t^(2j + 1) / (2j + 1)`. -/
noncomputable def atanhPoly (N : ℕ) (t : ℝ) : ℝ :=
  2 * ∑ j ∈ Finset.range N, t ^ (2 * j + 1) / (2 * j + 1 : ℝ)

/-- Remainder `log((1 + t) / (1 - t)) - atanhPoly N t`. -/
noncomputable def atanhRem (N : ℕ) (t : ℝ) : ℝ :=
  Real.log ((1 + t) / (1 - t)) - atanhPoly N t

section AtanhSeries

private theorem hasDerivAt_atanhPoly (N : ℕ) (t : ℝ) :
    HasDerivAt (atanhPoly N) (2 * ∑ j ∈ Finset.range N, (t ^ 2) ^ j) t := by
  unfold atanhPoly
  have hsum :
      HasDerivAt (fun u : ℝ => ∑ j ∈ Finset.range N, u ^ (2 * j + 1) / (2 * j + 1 : ℝ))
        (∑ j ∈ Finset.range N, (t ^ 2) ^ j) t := by
    have hterm : ∀ j ∈ Finset.range N,
        HasDerivAt (fun u : ℝ => u ^ (2 * j + 1) / (2 * j + 1 : ℝ)) ((t ^ 2) ^ j) t := by
      intro j _
      have hpow := hasDerivAt_pow (2 * j + 1) t
      have hdiv := hpow.div_const (2 * j + 1 : ℝ)
      have hne : (2 * j + 1 : ℝ) ≠ 0 := by positivity
      convert hdiv using 1
      rw [Nat.add_sub_cancel]
      have hp : t ^ (2 * j) = (t ^ 2) ^ j := by rw [← pow_mul]
      rw [hp]
      push_cast
      field_simp [hne]
    exact HasDerivAt.fun_sum hterm
  exact hsum.const_mul 2

private theorem hasDerivAt_atanhRem (N : ℕ) {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) :
    HasDerivAt (atanhRem N) (2 * t ^ (2 * N) / (1 - t ^ 2)) t := by
  have h1p : 0 < 1 + t := by linarith
  have h1m : 0 < 1 - t := by linarith
  have h1m2 : 1 - t ^ 2 ≠ 0 := by nlinarith
  have hlog1 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + t)) t := by
    have h := (hasDerivAt_id t).const_add (1 : ℝ)
    simpa using h.log (ne_of_gt h1p)
  have hlog2 : HasDerivAt (fun u : ℝ => Real.log (1 - u)) (-(1 / (1 - t))) t := by
    have h : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have hl := h.log (ne_of_gt h1m)
    convert hl using 1
    ring
  have hlog_eq : ∀ᶠ u in nhds t, Real.log ((1 + u) / (1 - u)) =
      Real.log (1 + u) - Real.log (1 - u) := by
    have hopen : IsOpen (Set.Ioo (-1 : ℝ) 1) := isOpen_Ioo
    filter_upwards [hopen.mem_nhds ⟨ht1, ht2⟩] with u hu
    exact Real.log_div (ne_of_gt (by linarith [hu.1])) (ne_of_gt (by linarith [hu.2]))
  have hlog_div : HasDerivAt (fun u : ℝ => Real.log ((1 + u) / (1 - u)))
      (1 / (1 + t) - -(1 / (1 - t))) t :=
    (hlog1.sub hlog2).congr_of_eventuallyEq hlog_eq
  have hsub := hlog_div.sub (hasDerivAt_atanhPoly N t)
  change HasDerivAt ((fun u : ℝ => Real.log ((1 + u) / (1 - u))) - atanhPoly N) _ t
  convert hsub using 1
  have hgeom : (1 - t ^ 2) * ∑ j ∈ Finset.range N, (t ^ 2) ^ j = 1 - t ^ (2 * N) := by
    have h := geom_sum_mul (t ^ 2) N
    rw [← pow_mul] at h
    linarith
  have hpoly_val : 2 * ∑ j ∈ Finset.range N, (t ^ 2) ^ j = (2 - 2 * t ^ (2 * N)) / (1 - t ^ 2) := by
    rw [eq_div_iff h1m2]
    linarith
  rw [hpoly_val]
  field_simp [ne_of_gt h1p, ne_of_gt h1m, h1m2]
  ring

private theorem continuousOn_atanhRem (N : ℕ) {x : ℝ} (hx1 : x < 1) :
    ContinuousOn (atanhRem N) (Set.Icc 0 x) := by
  intro t ht
  exact (hasDerivAt_atanhRem N (t := t) (by linarith [ht.1]) (by linarith [ht.2])).continuousAt.continuousWithinAt

private theorem atanhRem_zero (N : ℕ) : atanhRem N 0 = 0 := by
  unfold atanhRem atanhPoly
  simp

/-- Strict lower Taylor bound: `atanhPoly N x < Real.log ((1 + x) / (1 - x))` for `0 < x < 1`. -/
theorem atanhPoly_lt_log_div (N : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    atanhPoly N x < Real.log ((1 + x) / (1 - x)) := by
  have hmono : StrictMonoOn (atanhRem N) (Set.Icc 0 x) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 x) (continuousOn_atanhRem N hx1)
    intro t ht
    rw [interior_Icc] at ht
    have hd := hasDerivAt_atanhRem N (t := t) (by linarith [ht.1]) (by linarith [ht.2])
    rw [hd.deriv]
    have ht_pos : 0 < t := ht.1
    have hden_pos : 0 < 1 - t ^ 2 := by nlinarith [ht.2]
    positivity
  have hlt : atanhRem N 0 < atanhRem N x :=
    hmono ⟨le_rfl, le_of_lt hx0⟩ ⟨le_of_lt hx0, le_rfl⟩ hx0
  rw [atanhRem_zero] at hlt
  unfold atanhRem at hlt
  linarith

/-- Strict upper Taylor bound with geometric tail:
`Real.log ((1 + x) / (1 - x)) < atanhPoly N x + 2 * x^(2*N + 1) / ((2*N + 1) * (1 - x^2))`. -/
theorem log_div_lt_atanhPoly_add_tail (N : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.log ((1 + x) / (1 - x)) <
      atanhPoly N x + 2 * x ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - x ^ 2)) := by
  let U : ℝ → ℝ := fun t =>
    2 * t ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - x ^ 2)) - atanhRem N t
  have hx2_pos : 0 < 1 - x ^ 2 := by nlinarith
  have hU_deriv : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt U (2 * t ^ (2 * N) / (1 - x ^ 2) - 2 * t ^ (2 * N) / (1 - t ^ 2)) t := by
    intro t ht
    have hpow := (hasDerivAt_pow (2 * N + 1) t).const_mul (2 : ℝ)
    have hdiv := hpow.div_const ((2 * N + 1 : ℝ) * (1 - x ^ 2))
    have hrem := hasDerivAt_atanhRem N (t := t) (by linarith [ht.1]) (by linarith [ht.2])
    have hsub := hdiv.sub hrem
    convert hsub using 1
    rw [Nat.add_sub_cancel]
    have hne : (2 * N + 1 : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hne, ne_of_gt hx2_pos]
  have hU_cont : ContinuousOn U (Set.Icc 0 x) :=
    fun t ht => (hU_deriv t ht).continuousAt.continuousWithinAt
  have hU_mono : StrictMonoOn U (Set.Icc 0 x) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 x) hU_cont
    intro t ht
    rw [interior_Icc] at ht
    rw [(hU_deriv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).deriv]
    have ht_pos : 0 < t := ht.1
    have ht2_pos : 0 < 1 - t ^ 2 := by nlinarith [ht.2]
    have hlt_den : 1 - x ^ 2 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hinv : 1 / (1 - t ^ 2) < 1 / (1 - x ^ 2) := one_div_lt_one_div_of_lt hx2_pos hlt_den
    have hnum_pos : 0 < 2 * t ^ (2 * N) := by positivity
    have hmul : 2 * t ^ (2 * N) * (1 / (1 - t ^ 2)) < 2 * t ^ (2 * N) * (1 / (1 - x ^ 2)) :=
      mul_lt_mul_of_pos_left hinv hnum_pos
    have he1 : 2 * t ^ (2 * N) / (1 - t ^ 2) = 2 * t ^ (2 * N) * (1 / (1 - t ^ 2)) := by ring
    have he2 : 2 * t ^ (2 * N) / (1 - x ^ 2) = 2 * t ^ (2 * N) * (1 / (1 - x ^ 2)) := by ring
    linarith
  have hU0 : U 0 = 0 := by
    dsimp only [U]
    rw [atanhRem_zero, zero_pow (by omega : 2 * N + 1 ≠ 0)]
    ring
  have hlt : U 0 < U x := hU_mono ⟨le_rfl, le_of_lt hx0⟩ ⟨le_of_lt hx0, le_rfl⟩ hx0
  rw [hU0] at hlt
  dsimp only [U, atanhRem] at hlt
  linarith

/-! ### Fast Pure-`ℕ` Fixed-Point Summation and 50-Digit Certified Brackets -/

/-- Fixed-point lower numerator for `atanhPoly N (1 / a)` at scale `D`. -/
def atanhInvLoNum (D a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => atanhInvLoNum D a n + (2 * D) / ((2 * n + 1) * a ^ (2 * n + 1))

/-- Fixed-point upper numerator for `atanhPoly N (1 / a)` at scale `D`. -/
def atanhInvHiNum (D a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => atanhInvHiNum D a n + ((2 * D) / ((2 * n + 1) * a ^ (2 * n + 1)) + 1)

/-- Fixed-point upper numerator for the geometric tail at `x = 1 / a` and scale `D`. -/
def atanhInvTailHiNum (D a N : ℕ) : ℕ :=
  (2 * a * a * D) / ((2 * N + 1) * a ^ (2 * N + 1) * (a * a - 1)) + 1

private theorem atanhInvLoNum_le (D a N : ℕ) (hD : 0 < D) (ha : 1 < a) :
    (atanhInvLoNum D a N : ℝ) / (D : ℝ) ≤ atanhPoly N (1 / (a : ℝ)) := by
  induction N with
  | zero => simp [atanhInvLoNum, atanhPoly]
  | succ N ih =>
    unfold atanhInvLoNum atanhPoly
    rw [Finset.sum_range_succ, mul_add]
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    have hterm :
        (((2 * D) / ((2 * N + 1) * a ^ (2 * N + 1)) : ℕ) : ℝ) / (D : ℝ) ≤
          2 * ((1 / (a : ℝ)) ^ (2 * N + 1) / (2 * N + 1 : ℝ)) := by
      let den := (2 * N + 1) * a ^ (2 * N + 1)
      have hden_pos : (0 : ℝ) < (den : ℝ) := by
        dsimp only [den]
        have ha_pos : 0 < a := by omega
        exact Nat.cast_pos.mpr (Nat.mul_pos (by omega) (Nat.pow_pos ha_pos))
      have hnat : ((2 * D) / den) * den ≤ 2 * D := Nat.div_mul_le_self (2 * D) den
      have hreal : (((2 * D) / den : ℕ) : ℝ) * (den : ℝ) ≤ 2 * (D : ℝ) := by
        exact_mod_cast hnat
      have hrhs :
          2 * ((1 / (a : ℝ)) ^ (2 * N + 1) / (2 * N + 1 : ℝ)) = 2 / (den : ℝ) := by
        dsimp only [den]
        push_cast
        have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h2N_ne : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
        rw [one_div_pow]
        field_simp [ha_ne, h2N_ne]
      rw [hrhs, div_le_div_iff₀ hD_pos hden_pos]
      linarith
    rw [Nat.cast_add, add_div]
    unfold atanhPoly at ih
    linarith

private theorem atanhPoly_le_atanhInvHiNum (D a N : ℕ) (hD : 0 < D) (ha : 1 < a) :
    atanhPoly N (1 / (a : ℝ)) ≤ (atanhInvHiNum D a N : ℝ) / (D : ℝ) := by
  induction N with
  | zero => simp [atanhInvHiNum, atanhPoly]
  | succ N ih =>
    unfold atanhInvHiNum atanhPoly
    rw [Finset.sum_range_succ, mul_add]
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    have hterm :
        2 * ((1 / (a : ℝ)) ^ (2 * N + 1) / (2 * N + 1 : ℝ)) ≤
          (((2 * D) / ((2 * N + 1) * a ^ (2 * N + 1)) + 1 : ℕ) : ℝ) / (D : ℝ) := by
      let den := (2 * N + 1) * a ^ (2 * N + 1)
      have hden_pos_N : 0 < den := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
      have hden_pos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden_pos_N
      have hnat : 2 * D < ((2 * D) / den + 1) * den := by
        have hdm := Nat.div_add_mod (2 * D) den
        have hmlt := Nat.mod_lt (2 * D) hden_pos_N
        have hexp : ((2 * D) / den + 1) * den = den * ((2 * D) / den) + den := by ring
        omega
      have hreal : 2 * (D : ℝ) < (((2 * D) / den + 1 : ℕ) : ℝ) * (den : ℝ) := by
        exact_mod_cast hnat
      have hlhs :
          2 * ((1 / (a : ℝ)) ^ (2 * N + 1) / (2 * N + 1 : ℝ)) = 2 / (den : ℝ) := by
        dsimp only [den]
        push_cast
        have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h2N_ne : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
        rw [one_div_pow]
        field_simp [ha_ne, h2N_ne]
      rw [hlhs, div_le_div_iff₀ hden_pos hD_pos]
      linarith
    rw [Nat.cast_add, add_div]
    unfold atanhPoly at ih
    linarith

private theorem atanhTail_le_atanhInvTailHiNum (D a N : ℕ) (hD : 0 < D) (ha : 1 < a) :
    2 * (1 / (a : ℝ)) ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - (1 / (a : ℝ)) ^ 2)) ≤
      (atanhInvTailHiNum D a N : ℝ) / (D : ℝ) := by
  let den := (2 * N + 1) * a ^ (2 * N + 1) * (a * a - 1)
  have ha2_ge : 1 < a * a := by nlinarith
  have hden_pos_N : 0 < den :=
    Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) (by omega)
  have hden_pos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden_pos_N
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hnat : 2 * a * a * D < (atanhInvTailHiNum D a N) * den := by
    change 2 * a * a * D < ((2 * a * a * D) / den + 1) * den
    have hdm := Nat.div_add_mod (2 * a * a * D) den
    have hmlt := Nat.mod_lt (2 * a * a * D) hden_pos_N
    have hexp : ((2 * a * a * D) / den + 1) * den = den * ((2 * a * a * D) / den) + den := by ring
    omega
  have hreal : 2 * (a : ℝ) * (a : ℝ) * (D : ℝ) < (atanhInvTailHiNum D a N : ℝ) * (den : ℝ) := by
    exact_mod_cast hnat
  have hlhs :
      2 * (1 / (a : ℝ)) ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - (1 / (a : ℝ)) ^ 2)) =
        (2 * (a : ℝ) * (a : ℝ)) / (den : ℝ) := by
    have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2N_ne : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
    have hsub_cast : ((a * a - 1 : ℕ) : ℝ) = (a : ℝ) * (a : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      rfl
    have ha2_ne : (a : ℝ) * (a : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < (a : ℝ) * (a : ℝ) := by exact_mod_cast ha2_ge
      linarith
    dsimp only [den]
    rw [Nat.cast_mul, Nat.cast_mul, hsub_cast]
    push_cast
    rw [one_div_pow, one_div_pow]
    field_simp [ha_ne, h2N_ne, ha2_ne]
  rw [hlhs, div_le_div_iff₀ hden_pos hD_pos]
  linarith

/-- Certified 50-digit lower numerator for `Real.log 2` (denominator `10^50`). -/
def log2NumLo : ℕ := 69314718055994530941723212145817656807550013436025

/-- Certified 50-digit upper numerator for `Real.log 2` (denominator `10^50`). -/
def log2NumHi : ℕ := 69314718055994530941723212145817656807550013436026

/-- Certified 50-digit lower numerator for `Real.log 3` (denominator `10^50`). -/
def log3NumLo : ℕ := 109861228866810969139524523692252570464749055782274

/-- Certified 50-digit upper numerator for `Real.log 3` (denominator `10^50`). -/
def log3NumHi : ℕ := 109861228866810969139524523692252570464749055782275

private theorem log2_fixed_lo :
    log2NumLo * 10 ^ 5 ≤ atanhInvLoNum (10 ^ 55) 3 58 :=
  Nat.le_of_ble_eq_true rfl

private theorem log2_fixed_hi :
    atanhInvHiNum (10 ^ 55) 3 58 + atanhInvTailHiNum (10 ^ 55) 3 58 ≤ log2NumHi * 10 ^ 5 :=
  Nat.le_of_ble_eq_true rfl

private theorem log3_fixed_lo :
    log3NumLo * 10 ^ 5 ≤ atanhInvLoNum (10 ^ 55) 3 58 + atanhInvLoNum (10 ^ 55) 5 40 :=
  Nat.le_of_ble_eq_true rfl

private theorem log3_fixed_hi :
    (atanhInvHiNum (10 ^ 55) 3 58 + atanhInvTailHiNum (10 ^ 55) 3 58) +
      (atanhInvHiNum (10 ^ 55) 5 40 + atanhInvTailHiNum (10 ^ 55) 5 40) ≤ log3NumHi * 10 ^ 5 :=
  Nat.le_of_ble_eq_true rfl

private theorem div_pow10_50_le_55 {a b : ℕ} (h : a * 10 ^ 5 ≤ b) :
    (a : ℝ) / ((10 : ℝ) ^ 50) ≤ (b : ℝ) / ((10 ^ 55 : ℕ) : ℝ) := by
  have hcast : (a : ℝ) * (10 : ℝ) ^ 5 ≤ (b : ℝ) := by
    have := Nat.cast_le (α := ℝ).mpr h
    rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
  have h55 : ((10 ^ 55 : ℕ) : ℝ) = (10 : ℝ) ^ 5 * (10 : ℝ) ^ 50 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
  rw [h55, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [show (0 : ℝ) < (10 : ℝ) ^ 50 by positivity]

private theorem div_pow10_55_le_50 {a b : ℕ} (h : a ≤ b * 10 ^ 5) :
    (a : ℝ) / ((10 ^ 55 : ℕ) : ℝ) ≤ (b : ℝ) / ((10 : ℝ) ^ 50) := by
  have hcast : (a : ℝ) ≤ (b : ℝ) * (10 : ℝ) ^ 5 := by
    have := Nat.cast_le (α := ℝ).mpr h
    rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
  have h55 : ((10 ^ 55 : ℕ) : ℝ) = (10 : ℝ) ^ 5 * (10 : ℝ) ^ 50 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
  rw [h55, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [show (0 : ℝ) < (10 : ℝ) ^ 50 by positivity]

/-- Certified 50-digit lower bound on `Real.log 2`: `log2NumLo / 10^50 < Real.log 2`. -/
theorem log2_gt_lo : (log2NumLo : ℝ) / ((10 : ℝ) ^ 50) < Real.log 2 := by
  have h1 := atanhInvLoNum_le (10 ^ 55) 3 58 (by positivity) (by omega)
  have h2 := atanhPoly_lt_log_div 58 (x := 1 / (3 : ℝ)) (by norm_num) (by norm_num)
  have hdiv : ((1 : ℝ) + 1 / 3) / (1 - 1 / 3) = 2 := by norm_num
  rw [hdiv] at h2
  have h3 := div_pow10_50_le_55 log2_fixed_lo
  exact lt_of_le_of_lt (le_trans h3 (by simpa using h1)) h2

/-- Certified 50-digit upper bound on `Real.log 2`: `Real.log 2 < log2NumHi / 10^50`. -/
theorem log2_lt_hi : Real.log 2 < (log2NumHi : ℝ) / ((10 : ℝ) ^ 50) := by
  have h1 := log_div_lt_atanhPoly_add_tail 58 (x := 1 / (3 : ℝ)) (by norm_num) (by norm_num)
  have hdiv : ((1 : ℝ) + 1 / 3) / (1 - 1 / 3) = 2 := by norm_num
  rw [hdiv] at h1
  have h2 := atanhPoly_le_atanhInvHiNum (10 ^ 55) 3 58 (by positivity) (by omega)
  have h3 := atanhTail_le_atanhInvTailHiNum (10 ^ 55) 3 58 (by positivity) (by omega)
  have h4 := div_pow10_55_le_50 log2_fixed_hi
  rw [Nat.cast_add, add_div] at h4
  norm_num at h2 h3
  linarith

/-- Certified 50-digit lower bound on `Real.log 3`: `log3NumLo / 10^50 < Real.log 3`. -/
theorem log3_gt_lo : (log3NumLo : ℝ) / ((10 : ℝ) ^ 50) < Real.log 3 := by
  have h2_lo := atanhInvLoNum_le (10 ^ 55) 3 58 (by positivity) (by omega)
  have h2_lt := atanhPoly_lt_log_div 58 (x := 1 / (3 : ℝ)) (by norm_num) (by norm_num)
  have h32_lo := atanhInvLoNum_le (10 ^ 55) 5 40 (by positivity) (by omega)
  have h32_lt := atanhPoly_lt_log_div 40 (x := 1 / (5 : ℝ)) (by norm_num) (by norm_num)
  have hd2 : ((1 : ℝ) + 1 / 3) / (1 - 1 / 3) = 2 := by norm_num
  have hd32 : ((1 : ℝ) + 1 / 5) / (1 - 1 / 5) = 3 / 2 := by norm_num
  rw [hd2] at h2_lt
  rw [hd32] at h32_lt
  have hlog3 : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h4 := div_pow10_50_le_55 log3_fixed_lo
  rw [Nat.cast_add, add_div] at h4
  norm_num at h2_lo h32_lo
  linarith

/-- Certified 50-digit upper bound on `Real.log 3`: `Real.log 3 < log3NumHi / 10^50`. -/
theorem log3_lt_hi : Real.log 3 < (log3NumHi : ℝ) / ((10 : ℝ) ^ 50) := by
  have h2_lt := log_div_lt_atanhPoly_add_tail 58 (x := 1 / (3 : ℝ)) (by norm_num) (by norm_num)
  have h2_hi := atanhPoly_le_atanhInvHiNum (10 ^ 55) 3 58 (by positivity) (by omega)
  have h2_tail := atanhTail_le_atanhInvTailHiNum (10 ^ 55) 3 58 (by positivity) (by omega)
  have h32_lt := log_div_lt_atanhPoly_add_tail 40 (x := 1 / (5 : ℝ)) (by norm_num) (by norm_num)
  have h32_hi := atanhPoly_le_atanhInvHiNum (10 ^ 55) 5 40 (by positivity) (by omega)
  have h32_tail := atanhTail_le_atanhInvTailHiNum (10 ^ 55) 5 40 (by positivity) (by omega)
  have hd2 : ((1 : ℝ) + 1 / 3) / (1 - 1 / 3) = 2 := by norm_num
  have hd32 : ((1 : ℝ) + 1 / 5) / (1 - 1 / 5) = 3 / 2 := by norm_num
  rw [hd2] at h2_lt
  rw [hd32] at h32_lt
  have hlog3 : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h4 := div_pow10_55_le_50 log3_fixed_hi
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, add_div, add_div, add_div] at h4
  norm_num at h2_hi h2_tail h32_hi h32_tail
  linarith

/-- One-line integer test certifying `p * Real.log 2 < q * Real.log 3`. -/
theorem mul_log2_lt_mul_log3_of_nat {p q : ℕ} (hq : 0 < q)
    (h : p * log2NumHi ≤ q * log3NumLo) :
    (p : ℝ) * Real.log 2 < (q : ℝ) * Real.log 3 := by
  have hp2 : (p : ℝ) * Real.log 2 ≤ (p : ℝ) * ((log2NumHi : ℝ) / (10 : ℝ) ^ 50) :=
    mul_le_mul_of_nonneg_left (le_of_lt log2_lt_hi) (Nat.cast_nonneg p)
  have hq3 : (q : ℝ) * ((log3NumLo : ℝ) / (10 : ℝ) ^ 50) < (q : ℝ) * Real.log 3 :=
    mul_lt_mul_of_pos_left log3_gt_lo (Nat.cast_pos.mpr hq)
  have hmid : (p : ℝ) * ((log2NumHi : ℝ) / (10 : ℝ) ^ 50) ≤
      (q : ℝ) * ((log3NumLo : ℝ) / (10 : ℝ) ^ 50) := by
    have hcast : ((p * log2NumHi : ℕ) : ℝ) ≤ ((q * log3NumLo : ℕ) : ℝ) := Nat.cast_le.mpr h
    push_cast at hcast
    have hden : (0 : ℝ) < (10 : ℝ) ^ 50 := by positivity
    rw [mul_div_assoc', mul_div_assoc']
    exact div_le_div_of_nonneg_right hcast (le_of_lt hden)
  linarith

/-- One-line integer test certifying `c / 10^50 < p * Real.log 2 - q * Real.log 3`. -/
theorem mul_log2_sub_mul_log3_gt_of_nat {p q c : ℕ} (hp : 0 < p)
    (h : q * log3NumHi + c ≤ p * log2NumLo) :
    (c : ℝ) / ((10 : ℝ) ^ 50) < (p : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3 := by
  have hp2 : (p : ℝ) * ((log2NumLo : ℝ) / (10 : ℝ) ^ 50) < (p : ℝ) * Real.log 2 :=
    mul_lt_mul_of_pos_left log2_gt_lo (Nat.cast_pos.mpr hp)
  have hq3 : (q : ℝ) * Real.log 3 ≤ (q : ℝ) * ((log3NumHi : ℝ) / (10 : ℝ) ^ 50) :=
    mul_le_mul_of_nonneg_left (le_of_lt log3_lt_hi) (Nat.cast_nonneg q)
  have hcast : ((q * log3NumHi + c : ℕ) : ℝ) ≤ ((p * log2NumLo : ℕ) : ℝ) := Nat.cast_le.mpr h
  push_cast at hcast
  have hden : (0 : ℝ) < (10 : ℝ) ^ 50 := by positivity
  have hdiv : ((q : ℝ) * (log3NumHi : ℝ) + (c : ℝ)) / (10 : ℝ) ^ 50 ≤
      ((p : ℝ) * (log2NumLo : ℝ)) / (10 : ℝ) ^ 50 :=
    div_le_div_of_nonneg_right hcast (le_of_lt hden)
  have hrew1 : ((q : ℝ) * (log3NumHi : ℝ) + (c : ℝ)) / (10 : ℝ) ^ 50 =
      (q : ℝ) * ((log3NumHi : ℝ) / (10 : ℝ) ^ 50) + (c : ℝ) / (10 : ℝ) ^ 50 := by ring
  have hrew2 : ((p : ℝ) * (log2NumLo : ℝ)) / (10 : ℝ) ^ 50 =
      (p : ℝ) * ((log2NumLo : ℝ) / (10 : ℝ) ^ 50) := by ring
  linarith

end AtanhSeries

/-!
## 2. Real-Log Unimodular Farey-Sandwich Step Lemma and Pure-`ℕ` Bridges
-/

section RealFareyEngine

/-- Bridge from `3 ^ k < 2 ^ S` to strict positivity of `S * Real.log 2 - k * Real.log 3`. -/
theorem real_log_sub_pos_of_pow_lt {k S : ℕ} (hpow : 3 ^ k < 2 ^ S) :
    0 < (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by
  have hreal : (3 : ℝ) ^ k < (2 : ℝ) ^ S := by exact_mod_cast hpow
  have hlog := Real.log_lt_log (by positivity) hreal
  rw [Real.log_pow, Real.log_pow] at hlog
  linarith

/-- Bridge from `3 ^ k < 2 ^ S` to `S * Real.log 2 - k * Real.log 3 ≤ (2^S - 3^k) / 3^k`. -/
theorem real_log_sub_le_div_of_pow_lt {k S : ℕ} (hpow : 3 ^ k < 2 ^ S) :
    (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 ≤
      ((2 ^ S - 3 ^ k : ℕ) : ℝ) / ((3 : ℝ) ^ k) := by
  have hexp : Real.exp ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) =
      (2 : ℝ) ^ S / (3 : ℝ) ^ k := by
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  have h1 := Real.add_one_le_exp ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3)
  rw [hexp] at h1
  have hsub : ((2 ^ S - 3 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ S - (3 : ℝ) ^ k := by
    rw [Nat.cast_sub (le_of_lt hpow)]
    push_cast
    rfl
  rw [hsub, sub_div, div_self (by positivity : (3 : ℝ) ^ k ≠ 0)]
  linarith

/-- Unimodular Farey-sandwich step from exact ratio bounds `p₀ / q₀ < S / k < p₁ / q₁`. -/
theorem real_farey_sandwich_of_ratio {p₀ q₀ p₁ q₁ k S : ℕ}
    (hunimod : p₁ * q₀ = p₀ * q₁ + 1)
    (hlow : (p₀ : ℝ) * Real.log 2 < (q₀ : ℝ) * Real.log 3)
    (hk : 0 < k)
    (hpos : 0 < (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3)
    (hratio : q₁ * S < p₁ * k) :
    (∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ k = a * q₁ + b * q₀ ∧ S = a * p₁ + b * p₀) ∧
      q₁ + q₀ ≤ k ∧ p₁ + p₀ ≤ S := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlow_rat : p₀ * k < q₀ * S := by
    have hk_pos_R : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hmul1 : (p₀ : ℝ) * (k : ℝ) * Real.log 2 < (q₀ : ℝ) * (k : ℝ) * Real.log 3 := by
      have := mul_lt_mul_of_pos_right hlow hk_pos_R
      linarith
    have hmul2 : (q₀ : ℝ) * (k : ℝ) * Real.log 3 ≤ (q₀ : ℝ) * (S : ℝ) * Real.log 2 := by
      have hq0_nonneg : (0 : ℝ) ≤ (q₀ : ℝ) := Nat.cast_nonneg q₀
      nlinarith
    have hltR : (p₀ : ℝ) * (k : ℝ) < (q₀ : ℝ) * (S : ℝ) := by nlinarith
    have hcast : ((p₀ * k : ℕ) : ℝ) < ((q₀ * S : ℕ) : ℝ) := by push_cast; exact hltR
    exact Nat.cast_lt.mp hcast
  let a : ℕ := q₀ * S - p₀ * k
  let b : ℕ := p₁ * k - q₁ * S
  have ha : 1 ≤ a := by omega
  have hb : 1 ≤ b := by omega
  have huniZ : (p₁ : ℤ) * (q₀ : ℤ) - (p₀ : ℤ) * (q₁ : ℤ) = 1 := by
    have hZ : ((p₁ * q₀ : ℕ) : ℤ) = ((p₀ * q₁ + 1 : ℕ) : ℤ) := by exact_mod_cast hunimod
    push_cast at hZ
    linarith
  have hk_eq : k = a * q₁ + b * q₀ := by
    have hZ : (k : ℤ) = (a : ℤ) * (q₁ : ℤ) + (b : ℤ) * (q₀ : ℤ) := by
      have haZ : (a : ℤ) = (q₀ : ℤ) * (S : ℤ) - (p₀ : ℤ) * (k : ℤ) := by
        dsimp only [a]; rw [Int.ofNat_sub (le_of_lt hlow_rat)]; push_cast; rfl
      have hbZ : (b : ℤ) = (p₁ : ℤ) * (k : ℤ) - (q₁ : ℤ) * (S : ℤ) := by
        dsimp only [b]; rw [Int.ofNat_sub (le_of_lt hratio)]; push_cast; rfl
      rw [haZ, hbZ]
      linear_combination -(k : ℤ) * huniZ
    exact_mod_cast hZ
  have hS_eq : S = a * p₁ + b * p₀ := by
    have hZ : (S : ℤ) = (a : ℤ) * (p₁ : ℤ) + (b : ℤ) * (p₀ : ℤ) := by
      have haZ : (a : ℤ) = (q₀ : ℤ) * (S : ℤ) - (p₀ : ℤ) * (k : ℤ) := by
        dsimp only [a]; rw [Int.ofNat_sub (le_of_lt hlow_rat)]; push_cast; rfl
      have hbZ : (b : ℤ) = (p₁ : ℤ) * (k : ℤ) - (q₁ : ℤ) * (S : ℤ) := by
        dsimp only [b]; rw [Int.ofNat_sub (le_of_lt hratio)]; push_cast; rfl
      rw [haZ, hbZ]
      linear_combination -(S : ℤ) * huniZ
    exact_mod_cast hZ
  refine ⟨⟨a, b, ha, hb, hk_eq, hS_eq⟩, ?_, ?_⟩
  · have h1 : q₁ ≤ a * q₁ := Nat.le_mul_of_pos_left q₁ ha
    have h2 : q₀ ≤ b * q₀ := Nat.le_mul_of_pos_left q₀ hb
    omega
  · have h1 : p₁ ≤ a * p₁ := Nat.le_mul_of_pos_left p₁ ha
    have h2 : p₀ ≤ b * p₀ := Nat.le_mul_of_pos_left p₀ hb
    omega

/-- **Real-Log Unimodular Farey-Sandwich Step Lemma**:
given a unimodular bracket `p₁ * q₀ = p₀ * q₁ + 1` with `p₀ * log 2 < q₀ * log 3` and any
`(k, S)` with `k > 0`, `0 < S * log 2 - k * log 3`, and
`q₁ * (S * log 2 - k * log 3) < k * (p₁ * log 2 - q₁ * log 3)`, we obtain
`k = a * q₁ + b * q₀` and `S = a * p₁ + b * p₀` with `a, b ≥ 1`, hence `q₁ + q₀ ≤ k`. -/
theorem real_farey_sandwich_step {p₀ q₀ p₁ q₁ k S : ℕ}
    (hunimod : p₁ * q₀ = p₀ * q₁ + 1)
    (hlow : (p₀ : ℝ) * Real.log 2 < (q₀ : ℝ) * Real.log 3)
    (hk : 0 < k)
    (hpos : 0 < (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3)
    (hbound : (q₁ : ℝ) * ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) <
      (k : ℝ) * ((p₁ : ℝ) * Real.log 2 - (q₁ : ℝ) * Real.log 3)) :
    (∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ k = a * q₁ + b * q₀ ∧ S = a * p₁ + b * p₀) ∧
      q₁ + q₀ ≤ k ∧ p₁ + p₀ ≤ S := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hratio : q₁ * S < p₁ * k := by
    have hdiff : ((p₁ : ℝ) * (k : ℝ) - (q₁ : ℝ) * (S : ℝ)) * Real.log 2 =
        (k : ℝ) * ((p₁ : ℝ) * Real.log 2 - (q₁ : ℝ) * Real.log 3) -
          (q₁ : ℝ) * ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) := by ring
    have hpos_mul : 0 < ((p₁ : ℝ) * (k : ℝ) - (q₁ : ℝ) * (S : ℝ)) * Real.log 2 := by linarith
    have hltR : (q₁ : ℝ) * (S : ℝ) < (p₁ : ℝ) * (k : ℝ) := by nlinarith
    have hcast : ((q₁ * S : ℕ) : ℝ) < ((p₁ * k : ℕ) : ℝ) := by push_cast; exact hltR
    exact Nat.cast_lt.mp hcast
  exact real_farey_sandwich_of_ratio hunimod hlow hk hpos hratio

/-- Convenient form using the slightly stronger hypothesis `q₁ * Λ < p₁ * log 2 - q₁ * log 3`. -/
theorem real_farey_sandwich_step_unit {p₀ q₀ p₁ q₁ k S : ℕ}
    (hunimod : p₁ * q₀ = p₀ * q₁ + 1)
    (hlow : (p₀ : ℝ) * Real.log 2 < (q₀ : ℝ) * Real.log 3)
    (hhigh : (q₁ : ℝ) * Real.log 3 < (p₁ : ℝ) * Real.log 2)
    (hk : 0 < k)
    (hpos : 0 < (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3)
    (hbound : (q₁ : ℝ) * ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) <
      (p₁ : ℝ) * Real.log 2 - (q₁ : ℝ) * Real.log 3) :
    (∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ k = a * q₁ + b * q₀ ∧ S = a * p₁ + b * p₀) ∧
      q₁ + q₀ ≤ k ∧ p₁ + p₀ ≤ S := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hgap_pos : 0 < (p₁ : ℝ) * Real.log 2 - (q₁ : ℝ) * Real.log 3 := by linarith
  have hbound' : (q₁ : ℝ) * ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) <
      (k : ℝ) * ((p₁ : ℝ) * Real.log 2 - (q₁ : ℝ) * Real.log 3) := by
    nlinarith
  exact real_farey_sandwich_step hunimod hlow hk hpos hbound'

/-- Helper converting a real `rpow` bound `2^(-(k:ℝ)/C)` into an integer power `1 / 2^e`. -/
theorem rpow_neg_div_le_inv_two_pow {k C e : ℕ} (hC : 0 < C) (he : e * C ≤ k) :
    (2 : ℝ) ^ (-(k : ℝ) / (C : ℝ)) ≤ 1 / ((2 : ℝ) ^ e) := by
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC
  have hexp : -(k : ℝ) / (C : ℝ) ≤ -(e : ℝ) := by
    rw [div_le_iff₀ hC_pos]
    have hcast : ((e * C : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr he
    push_cast at hcast
    linarith
  calc
    (2 : ℝ) ^ (-(k : ℝ) / (C : ℝ)) ≤ (2 : ℝ) ^ (-(e : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = 1 / ((2 : ℝ) ^ e) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]

/-- Integer-certified Farey-sandwich step: given a unimodular bracket `(p₁, q₁) / (p₀, q₀)`,
a 50-digit certified lower bound `c / 10^50 < p₁ * log 2 - q₁ * log 3`, and an integer
power bound `2^e * (S * log 2 - k * log 3) < 1` with `q₁ * 10^50 ≤ k₀ * c * 2^e`,
every `k ≥ k₀` is pushed to `q₁ + q₀ ≤ k`. -/
theorem real_farey_push_of_nat_certs {p₀ q₀ p₁ q₁ c e k₀ k S : ℕ}
    (hq0 : 0 < q₀) (hp1 : 0 < p₁) (hk0 : 0 < k₀)
    (hunimod : p₁ * q₀ = p₀ * q₁ + 1)
    (hlow_nat : p₀ * log2NumHi ≤ q₀ * log3NumLo)
    (hgap_nat : q₁ * log3NumHi + c ≤ p₁ * log2NumLo)
    (hdom : q₁ * 10 ^ 50 ≤ k₀ * c * 2 ^ e)
    (hk_ge : k₀ ≤ k)
    (hpos : 0 < (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3)
    (hexp : (2 : ℝ) ^ e * ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) ≤ 1) :
    q₁ + q₀ ≤ k := by
  have hlow := mul_log2_lt_mul_log3_of_nat hq0 hlow_nat
  have hgap := mul_log2_sub_mul_log3_gt_of_nat hp1 hgap_nat
  have h2e_pos : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
  have h10_pos : (0 : ℝ) < (10 : ℝ) ^ 50 := by positivity
  have hk_pos : 0 < k := lt_of_lt_of_le hk0 hk_ge
  have hk_pos_R : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hΛ_le : (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 ≤ 1 / ((2 : ℝ) ^ e) := by
    rw [le_div_iff₀ h2e_pos]
    linarith
  have hbound : (q₁ : ℝ) * ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) <
      (k : ℝ) * ((p₁ : ℝ) * Real.log 2 - (q₁ : ℝ) * Real.log 3) := by
    have h1 : (q₁ : ℝ) * ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) ≤
        (q₁ : ℝ) / ((2 : ℝ) ^ e) := by
      rw [← mul_one_div]
      exact mul_le_mul_of_nonneg_left hΛ_le (Nat.cast_nonneg q₁)
    have h2 : (q₁ : ℝ) / ((2 : ℝ) ^ e) ≤ (k : ℝ) * ((c : ℝ) / ((10 : ℝ) ^ 50)) := by
      rw [mul_div_assoc', div_le_div_iff₀ h2e_pos h10_pos]
      have hdom' : q₁ * 10 ^ 50 ≤ k * c * 2 ^ e := by
        calc
          q₁ * 10 ^ 50 ≤ k₀ * c * 2 ^ e := hdom
          _ ≤ k * c * 2 ^ e := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk_ge)
      have hcast : ((q₁ * 10 ^ 50 : ℕ) : ℝ) ≤ ((k * c * 2 ^ e : ℕ) : ℝ) :=
        Nat.cast_le.mpr hdom'
      push_cast at hcast
      linarith
    have h3 : (k : ℝ) * ((c : ℝ) / ((10 : ℝ) ^ 50)) <
        (k : ℝ) * ((p₁ : ℝ) * Real.log 2 - (q₁ : ℝ) * Real.log 3) :=
      mul_lt_mul_of_pos_left hgap hk_pos_R
    linarith
  exact (real_farey_sandwich_step hunimod hlow hk_pos hpos hbound).2.1

end RealFareyEngine

/-!
## 3. Certified Convergent Chain Pushing Past `10^13`, `10^14`, `10^20`, and `3.47 × 10^24`
-/

section ConvergentPush

/-- Step 1 convergent bracket: `(p₁, q₁) = (24727, 15601)` (upper `n = 9`) paired with
`(p₀, q₀) = (1054, 665)` (lower `n = 8`), pushing to `q₁ + q₀ = 16,266`. -/
theorem cf_step_to_16266 {k S : ℕ} (hk : 971 ≤ k)
    (hpos : 0 < (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3)
    (hexp : (2 : ℝ) ^ 29 * ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) ≤ 1) :
    16266 ≤ k := by
  exact real_farey_push_of_nat_certs
    (p₀ := 1054) (q₀ := 665) (p₁ := 24727) (q₁ := 15601)
    (c := 1819000000000000000000000000000000000000000000) (e := 29) (k₀ := 971)
    (by decide) (by decide) (by decide) (by decide)
    (Nat.le_of_ble_eq_true rfl)
    (Nat.le_of_ble_eq_true rfl)
    (Nat.le_of_ble_eq_true rfl)
    hk hpos hexp

/-- Step 2 convergent bracket:
`(p₁, q₁) = (2777155680644301964114340, 1752190149218482586763461)` (upper `n = 47`)
paired with `(p₀, q₀) = (2727782575569043909543559, 1721039188200292347893905)` (lower `n = 46`),
pushing in a single jump from `k ≥ 16,266` all the way to
**`3,473,229,337,418,774,934,657,366 > 3.47 × 10^24`**! -/
theorem cf_step_to_3e24 {k S : ℕ} (hk : 16266 ≤ k)
    (hpos : 0 < (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3)
    (hexp : (2 : ℝ) ^ 149 * ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) ≤ 1) :
    3473229337418774934657366 ≤ k := by
  exact real_farey_push_of_nat_certs
    (p₀ := 2727782575569043909543559) (q₀ := 1721039188200292347893905)
    (p₁ := 2777155680644301964114340) (q₁ := 1752190149218482586763461)
    (c := 18200000000000000000000000) (e := 149) (k₀ := 16266)
    (by decide) (by decide) (by decide) (by decide)
    (Nat.le_of_ble_eq_true rfl)
    (Nat.le_of_ble_eq_true rfl)
    (Nat.le_of_ble_eq_true rfl)
    hk hpos hexp

/-- **Master Continued-Fraction Push (`C = 30`, `k ≥ 971 → k ≥ 3.47 × 10^24`)**:
any `(k, S)` with `k ≥ 971` and `0 < S * Real.log 2 - k * Real.log 3 < 2^(-(k:ℝ)/30)`
satisfies `3,473,229,337,418,774,934,657,366 ≤ k`. -/
theorem cf_push_to_3e24_of_pow_div30 {k S : ℕ} (hk : 971 ≤ k)
    (hpos : 0 < (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3)
    (hlt : (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 < (2 : ℝ) ^ (-(k : ℝ) / 30)) :
    3473229337418774934657366 ≤ k := by
  have h16266 : 16266 ≤ k := by
    apply cf_step_to_16266 hk hpos
    have hpow := rpow_neg_div_le_inv_two_pow (k := k) (C := 30) (e := 29) (by omega) (by omega)
    have hle : (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 ≤ 1 / ((2 : ℝ) ^ 29) :=
      le_trans (le_of_lt hlt) hpow
    have h29_pos : (0 : ℝ) < (2 : ℝ) ^ 29 := by positivity
    have := mul_le_mul_of_nonneg_left hle (le_of_lt h29_pos)
    field_simp [ne_of_gt h29_pos] at this
    linarith
  apply cf_step_to_3e24 h16266 hpos
  have hpow := rpow_neg_div_le_inv_two_pow (k := k) (C := 30) (e := 149) (by omega) (by omega)
  have hle : (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 ≤ 1 / ((2 : ℝ) ^ 149) :=
    le_trans (le_of_lt hlt) hpow
  have h149_pos : (0 : ℝ) < (2 : ℝ) ^ 149 := by positivity
  have := mul_le_mul_of_nonneg_left hle (le_of_lt h149_pos)
  field_simp [ne_of_gt h149_pos] at this
  linarith

/-- Corollary pushing past `10^13`. -/
theorem cf_push_to_10_pow_13 {k S : ℕ} (hk : 971 ≤ k)
    (hpos : 0 < (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3)
    (hlt : (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 < (2 : ℝ) ^ (-(k : ℝ) / 30)) :
    10 ^ 13 ≤ k :=
  le_trans (by decide : 10 ^ 13 ≤ 3473229337418774934657366)
    (cf_push_to_3e24_of_pow_div30 hk hpos hlt)

/-- Corollary pushing past `10^14`. -/
theorem cf_push_to_10_pow_14 {k S : ℕ} (hk : 971 ≤ k)
    (hpos : 0 < (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3)
    (hlt : (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 < (2 : ℝ) ^ (-(k : ℝ) / 30)) :
    10 ^ 14 ≤ k :=
  le_trans (by decide : 10 ^ 14 ≤ 3473229337418774934657366)
    (cf_push_to_3e24_of_pow_div30 hk hpos hlt)

/-- Corollary pushing past `10^15`. -/
theorem cf_push_to_10_pow_15 {k S : ℕ} (hk : 971 ≤ k)
    (hpos : 0 < (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3)
    (hlt : (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 < (2 : ℝ) ^ (-(k : ℝ) / 30)) :
    10 ^ 15 ≤ k :=
  le_trans (by decide : 10 ^ 15 ≤ 3473229337418774934657366)
    (cf_push_to_3e24_of_pow_div30 hk hpos hlt)

/-- Corollary pushing past `10^20`. -/
theorem cf_push_to_10_pow_20 {k S : ℕ} (hk : 971 ≤ k)
    (hpos : 0 < (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3)
    (hlt : (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 < (2 : ℝ) ^ (-(k : ℝ) / 30)) :
    10 ^ 20 ≤ k :=
  le_trans (by decide : 10 ^ 20 ≤ 3473229337418774934657366)
    (cf_push_to_3e24_of_pow_div30 hk hpos hlt)

/-- Corollary pushing past `10^24`. -/
theorem cf_push_to_10_pow_24 {k S : ℕ} (hk : 971 ≤ k)
    (hpos : 0 < (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3)
    (hlt : (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 < (2 : ℝ) ^ (-(k : ℝ) / 30)) :
    10 ^ 24 ≤ k :=
  le_trans (by decide : 10 ^ 24 ≤ 3473229337418774934657366)
    (cf_push_to_3e24_of_pow_div30 hk hpos hlt)

/-- **Pure-`ℕ` Master Continued-Fraction Push (`C = 30`, `k ≥ 971 → k ≥ 3.47 × 10^24`)**:
no `rpow` or `Real.log` in the statement! If `971 ≤ k`, `3^k < 2^S`, and
`2^(k / 30) * (2^S - 3^k) ≤ 3^k`, then `3,473,229,337,418,774,934,657,366 ≤ k`. -/
theorem cf_push_to_3e24_of_nat_div30 {k S : ℕ} (hk : 971 ≤ k) (hpow : 3 ^ k < 2 ^ S)
    (hle : 2 ^ (k / 30) * (2 ^ S - 3 ^ k) ≤ 3 ^ k) :
    3473229337418774934657366 ≤ k := by
  have hpos := real_log_sub_pos_of_pow_lt hpow
  have hdiv := real_log_sub_le_div_of_pow_lt hpow
  have hnat_R : (2 : ℝ) ^ (k / 30) * ((2 ^ S - 3 ^ k : ℕ) : ℝ) ≤ (3 : ℝ) ^ k := by
    have hcast : ((2 ^ (k / 30) * (2 ^ S - 3 ^ k) : ℕ) : ℝ) ≤ ((3 ^ k : ℕ) : ℝ) :=
      Nat.cast_le.mpr hle
    push_cast at hcast
    exact hcast
  have hbound_e : ∀ e : ℕ, e ≤ k / 30 →
      (2 : ℝ) ^ e * ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) ≤ 1 := by
    intro e he
    have h2e_le : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (k / 30) := by
      have : 2 ^ e ≤ 2 ^ (k / 30) := Nat.pow_le_pow_right (by omega) he
      exact_mod_cast this
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
    calc
      (2 : ℝ) ^ e * ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3)
          ≤ (2 : ℝ) ^ (k / 30) * (((2 ^ S - 3 ^ k : ℕ) : ℝ) / ((3 : ℝ) ^ k)) :=
            mul_le_mul h2e_le hdiv (le_of_lt hpos) (by positivity)
      _ = ((2 : ℝ) ^ (k / 30) * ((2 ^ S - 3 ^ k : ℕ) : ℝ)) / ((3 : ℝ) ^ k) := by ring
      _ ≤ (3 : ℝ) ^ k / (3 : ℝ) ^ k := by
            apply div_le_div_of_nonneg_right _ (le_of_lt h3pos)
            simpa using hnat_R
      _ = 1 := div_self (ne_of_gt h3pos)
  have h16266 : 16266 ≤ k := cf_step_to_16266 hk hpos (hbound_e 29 (by omega))
  exact cf_step_to_3e24 h16266 hpos (hbound_e 149 (by omega))

/-- **Ultra-Permissive Push (`C = 100`, `k ≥ 2966 → k ≥ 3.47 × 10^24`)**:
since `DeepCycleBound.nontrivial_cycle_length_ge_2966` already forces `k ≥ 2966` for every
nontrivial Syracuse cycle, even `S * log 2 - k * log 3 < 2^(-(k:ℝ)/100)` pushes `k` straight
past `3.47 × 10^24`. -/
theorem cf_push_to_3e24_of_pow_div100 {k S : ℕ} (hk : 2966 ≤ k)
    (hpos : 0 < (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3)
    (hlt : (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 < (2 : ℝ) ^ (-(k : ℝ) / 100)) :
    3473229337418774934657366 ≤ k := by
  have h16266 : 16266 ≤ k := by
    apply cf_step_to_16266 (by omega) hpos
    have hpow := rpow_neg_div_le_inv_two_pow (k := k) (C := 100) (e := 29) (by omega) (by omega)
    have hle : (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 ≤ 1 / ((2 : ℝ) ^ 29) :=
      le_trans (le_of_lt hlt) hpow
    have h29_pos : (0 : ℝ) < (2 : ℝ) ^ 29 := by positivity
    have := mul_le_mul_of_nonneg_left hle (le_of_lt h29_pos)
    field_simp [ne_of_gt h29_pos] at this
    linarith
  apply cf_step_to_3e24 h16266 hpos
  have hpow := rpow_neg_div_le_inv_two_pow (k := k) (C := 100) (e := 149) (by omega) (by omega)
  have hle : (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 ≤ 1 / ((2 : ℝ) ^ 149) :=
    le_trans (le_of_lt hlt) hpow
  have h149_pos : (0 : ℝ) < (2 : ℝ) ^ 149 := by positivity
  have := mul_le_mul_of_nonneg_left hle (le_of_lt h149_pos)
  field_simp [ne_of_gt h149_pos] at this
  linarith

/-- Pure-`ℕ` version of `cf_push_to_3e24_of_pow_div100`. -/
theorem cf_push_to_3e24_of_nat_div100 {k S : ℕ} (hk : 2966 ≤ k) (hpow : 3 ^ k < 2 ^ S)
    (hle : 2 ^ (k / 100) * (2 ^ S - 3 ^ k) ≤ 3 ^ k) :
    3473229337418774934657366 ≤ k := by
  have hpos := real_log_sub_pos_of_pow_lt hpow
  have hdiv := real_log_sub_le_div_of_pow_lt hpow
  have hnat_R : (2 : ℝ) ^ (k / 100) * ((2 ^ S - 3 ^ k : ℕ) : ℝ) ≤ (3 : ℝ) ^ k := by
    have hcast : ((2 ^ (k / 100) * (2 ^ S - 3 ^ k) : ℕ) : ℝ) ≤ ((3 ^ k : ℕ) : ℝ) :=
      Nat.cast_le.mpr hle
    push_cast at hcast
    exact hcast
  have hbound_e : ∀ e : ℕ, e ≤ k / 100 →
      (2 : ℝ) ^ e * ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) ≤ 1 := by
    intro e he
    have h2e_le : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (k / 100) := by
      have : 2 ^ e ≤ 2 ^ (k / 100) := Nat.pow_le_pow_right (by omega) he
      exact_mod_cast this
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
    calc
      (2 : ℝ) ^ e * ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3)
          ≤ (2 : ℝ) ^ (k / 100) * (((2 ^ S - 3 ^ k : ℕ) : ℝ) / ((3 : ℝ) ^ k)) :=
            mul_le_mul h2e_le hdiv (le_of_lt hpos) (by positivity)
      _ = ((2 : ℝ) ^ (k / 100) * ((2 ^ S - 3 ^ k : ℕ) : ℝ)) / ((3 : ℝ) ^ k) := by ring
      _ ≤ (3 : ℝ) ^ k / (3 : ℝ) ^ k := by
            apply div_le_div_of_nonneg_right _ (le_of_lt h3pos)
            simpa using hnat_R
      _ = 1 := div_self (ne_of_gt h3pos)
  have h16266 : 16266 ≤ k := cf_step_to_16266 (by omega) hpos (hbound_e 29 (by omega))
  exact cf_step_to_3e24 h16266 hpos (hbound_e 149 (by omega))

/-- Unconditional pure-`ℕ` sub-exponential lower bound for ALL `971 ≤ k < 3.47 × 10^24`:
`3^k < 2^(k / 30) * (2^S - 3^k)`. -/
theorem subexp_nat_of_lt_3e24 {k S : ℕ} (hk : 971 ≤ k)
    (hlt : k < 3473229337418774934657366) (hpow : 3 ^ k < 2 ^ S) :
    3 ^ k < 2 ^ (k / 30) * (2 ^ S - 3 ^ k) := by
  by_contra hle
  push Not at hle
  have hge := cf_push_to_3e24_of_nat_div30 hk hpow hle
  omega

/-- General real-to-`ℕ` bridge: if `k < e * C` and `2^(-(k:ℝ)/C) ≤ S * log 2 - k * log 3`,
then `3 ^ k < 2 ^ e * (2 ^ S - 3 ^ k)`. -/
theorem nat_subexp_of_real_rpow_le {k S C e : ℕ} (hC : 0 < C) (hpow : 3 ^ k < 2 ^ S)
    (he : k < e * C)
    (hlog : (2 : ℝ) ^ (-(k : ℝ) / (C : ℝ)) ≤ (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) :
    3 ^ k < 2 ^ e * (2 ^ S - 3 ^ k) := by
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC
  have h2e_pos : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
  have h3k_pos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
  have hexp : -(e : ℝ) < -(k : ℝ) / (C : ℝ) := by
    rw [lt_div_iff₀ hC_pos]
    have hcast : (k : ℝ) < ((e * C : ℕ) : ℝ) := Nat.cast_lt.mpr he
    push_cast at hcast
    linarith
  have hrpow : (1 : ℝ) / ((2 : ℝ) ^ e) < (2 : ℝ) ^ (-(k : ℝ) / (C : ℝ)) := by
    have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hexp
    rwa [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← one_div] at h
  have hdiv := real_log_sub_le_div_of_pow_lt hpow
  have hlt_div : (1 : ℝ) / ((2 : ℝ) ^ e) < ((2 ^ S - 3 ^ k : ℕ) : ℝ) / ((3 : ℝ) ^ k) :=
    lt_of_lt_of_le hrpow (le_trans hlog hdiv)
  rw [div_lt_div_iff₀ h2e_pos h3k_pos] at hlt_div
  have hcast : ((3 ^ k : ℕ) : ℝ) < ((2 ^ e * (2 ^ S - 3 ^ k) : ℕ) : ℝ) := by
    push_cast
    linarith
  exact Nat.cast_lt.mp hcast

/-- Unconditional gap lower bound for ALL `1 ≤ k < 16,266`:
`1 / 2^30 < S * Real.log 2 - k * Real.log 3` whenever `3^k < 2^S`. -/
theorem cf_gap_gt_inv_two_pow_30_of_lt_16266 {k S : ℕ} (hk : 1 ≤ k) (hlt : k < 16266)
    (hpow : 3 ^ k < 2 ^ S) :
    (1 : ℝ) / ((2 : ℝ) ^ 30) < (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by
  by_contra hle
  push Not at hle
  have h2_30_pos : (0 : ℝ) < (2 : ℝ) ^ 30 := by positivity
  have hexp : (2 : ℝ) ^ 30 * ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hle (le_of_lt h2_30_pos)
    field_simp [ne_of_gt h2_30_pos] at this
    linarith
  have h16266 : 16266 ≤ k :=
    real_farey_push_of_nat_certs
      (p₀ := 1054) (q₀ := 665) (p₁ := 24727) (q₁ := 15601)
      (c := 1819000000000000000000000000000000000000000000) (e := 30) (k₀ := 1)
      (by decide) (by decide) (by decide) (by decide)
      (Nat.le_of_ble_eq_true rfl)
      (Nat.le_of_ble_eq_true rfl)
      (Nat.le_of_ble_eq_true rfl)
      hk (real_log_sub_pos_of_pow_lt hpow) hexp
  omega

/-- **Coprime-to-General Reduction + CF Push (`k₀ ≤ 3.47 × 10^24`)**:
given a real linear-form tail bound ONLY for coprime pairs `(S, k)` above any
`k₀ ≤ 3,473,229,337,418,774,934,657,366`, this theorem removes `Nat.Coprime S k` via `gcd`
reduction and fills the entire finite range `[971, 3.47 × 10^24)` via the certified CF push,
yielding `2^(-(k:ℝ)/30) ≤ S * Real.log 2 - k * Real.log 3` for ALL `k ≥ 971`, `3^k < 2^S`. -/
theorem real_rpow_div30_of_coprime_tail {k₀ : ℕ} (hk₀ : k₀ ≤ 3473229337418774934657366)
    (htail : ∀ k S : ℕ, k₀ ≤ k → 3 ^ k < 2 ^ S → Nat.Coprime S k →
      (2 : ℝ) ^ (-(k : ℝ) / 30) ≤ (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) :
    ∀ k S : ℕ, 971 ≤ k → 3 ^ k < 2 ^ S →
      (2 : ℝ) ^ (-(k : ℝ) / 30) ≤ (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by
  intro k S hk971 hpow
  set d := Nat.gcd S k
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right S (by omega)
  set S' := S / d
  set k' := k / d
  have hS_eq : S = d * S' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left S k)).symm
  have hk_eq : k = d * k' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right S k)).symm
  have hcop : Nat.Coprime S' k' := Nat.coprime_div_gcd_div_gcd hd_pos
  have hk'_pos : 0 < k' := Nat.pos_of_mul_pos_left (hk_eq ▸ (by omega : 0 < k))
  have hk'_le : k' ≤ k := by
    rw [hk_eq]
    exact Nat.le_mul_of_pos_left k' hd_pos
  have hpow' : 3 ^ k' < 2 ^ S' := by
    by_contra hle
    push Not at hle
    have hd_le : (2 ^ S') ^ d ≤ (3 ^ k') ^ d := Nat.pow_le_pow_left hle d
    rw [← pow_mul, ← pow_mul, mul_comm S' d, mul_comm k' d, ← hS_eq, ← hk_eq] at hd_le
    omega
  have hpos' := real_log_sub_pos_of_pow_lt hpow'
  have hscale : (S' : ℝ) * Real.log 2 - (k' : ℝ) * Real.log 3 ≤
      (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by
    have hfactor : (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 =
        (d : ℝ) * ((S' : ℝ) * Real.log 2 - (k' : ℝ) * Real.log 3) := by
      have hSR : (S : ℝ) = (d : ℝ) * (S' : ℝ) := by exact_mod_cast hS_eq
      have hkR : (k : ℝ) = (d : ℝ) * (k' : ℝ) := by exact_mod_cast hk_eq
      rw [hSR, hkR]
      ring
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    rw [hfactor]
    nlinarith
  have hmono_rpow : (2 : ℝ) ^ (-(k : ℝ) / 30) ≤ (2 : ℝ) ^ (-(k' : ℝ) / 30) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hk'R : (k' : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk'_le
    linarith
  by_cases h16266 : k' < 16266
  · have hgap := cf_gap_gt_inv_two_pow_30_of_lt_16266 hk'_pos h16266 hpow'
    have hrpow := rpow_neg_div_le_inv_two_pow (k := k) (C := 30) (e := 30) (by omega) (by omega)
    linarith
  · by_cases h3e24 : k' < 3473229337418774934657366
    · have hge' : (2 : ℝ) ^ (-(k' : ℝ) / 30) ≤ (S' : ℝ) * Real.log 2 - (k' : ℝ) * Real.log 3 := by
        by_contra hcontra
        push Not at hcontra
        have := cf_push_to_3e24_of_pow_div30 (by omega) hpos' hcontra
        omega
      linarith
    · have hge' := htail k' S' (by omega) hpow' hcop
      linarith

/-- Combine any real linear-form tail bound above `k₀ ≤ 3.47 × 10^24` with the CF push to obtain
`2^(-(k:ℝ)/30) ≤ S * Real.log 2 - k * Real.log 3` for ALL `k ≥ 971`. -/
theorem real_rpow_div30_of_tail {k₀ : ℕ} (hk₀ : k₀ ≤ 3473229337418774934657366)
    (htail : ∀ k S : ℕ, k₀ ≤ k → 3 ^ k < 2 ^ S →
      (2 : ℝ) ^ (-(k : ℝ) / 30) ≤ (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) :
    ∀ k S : ℕ, 971 ≤ k → 3 ^ k < 2 ^ S →
      (2 : ℝ) ^ (-(k : ℝ) / 30) ≤ (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 :=
  real_rpow_div30_of_coprime_tail hk₀ (fun k S hk hpow _ => htail k S hk hpow)

/-- Combine any `C = 100` real tail bound above `k₀ ≤ 3.47 × 10^24` with the CF push to obtain
`2^(-(k:ℝ)/100) ≤ S * Real.log 2 - k * Real.log 3` for ALL `k ≥ 2966`. -/
theorem real_rpow_div100_of_tail {k₀ : ℕ} (hk₀ : k₀ ≤ 3473229337418774934657366)
    (htail : ∀ k S : ℕ, k₀ ≤ k → 3 ^ k < 2 ^ S →
      (2 : ℝ) ^ (-(k : ℝ) / 100) ≤ (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) :
    ∀ k S : ℕ, 2966 ≤ k → 3 ^ k < 2 ^ S →
      (2 : ℝ) ^ (-(k : ℝ) / 100) ≤ (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by
  intro k S hk2966 hpow
  by_cases hlt : k < 3473229337418774934657366
  · by_contra hcontra
    push Not at hcontra
    have hge := cf_push_to_3e24_of_pow_div100 hk2966 (real_log_sub_pos_of_pow_lt hpow) hcontra
    omega
  · exact htail k S (by omega) hpow

/-- Pure-`ℕ` `k / 29` bridge for all `k ≥ 971` from any real `C = 30` tail bound above
`k₀ ≤ 3.47 × 10^24`. -/
theorem subexp_nat_div29_of_tail {k₀ : ℕ} (hk₀ : k₀ ≤ 3473229337418774934657366)
    (htail : ∀ k S : ℕ, k₀ ≤ k → 3 ^ k < 2 ^ S →
      (2 : ℝ) ^ (-(k : ℝ) / 30) ≤ (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) :
    ∀ k S : ℕ, 971 ≤ k → 3 ^ k < 2 ^ S → 3 ^ k < 2 ^ (k / 29) * (2 ^ S - 3 ^ k) := by
  intro k S hk971 hpow
  have hreal := real_rpow_div30_of_tail hk₀ htail k S hk971 hpow
  exact nat_subexp_of_real_rpow_le (C := 30) (e := k / 29) (by omega) hpow (by omega) hreal

/-- Direct `NearSturmianCycles.SubexpLogBoundNat 971` bridge:
any real `C = 30` tail bound above `k₀ ≤ 3.47 × 10^24` yields
`SubexpLogBoundNat 971` (i.e., `∀ k S, 971 ≤ k → 3^k < 2^S → 3^k < 2^(k / 2) * (2^S - 3^k)`). -/
theorem subexp_nat_div2_of_tail {k₀ : ℕ} (hk₀ : k₀ ≤ 3473229337418774934657366)
    (htail : ∀ k S : ℕ, k₀ ≤ k → 3 ^ k < 2 ^ S →
      (2 : ℝ) ^ (-(k : ℝ) / 30) ≤ (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) :
    SubexpLogBoundNat 971 := by
  intro k S hk971 hpow
  have hreal := real_rpow_div30_of_tail hk₀ htail k S hk971 hpow
  exact nat_subexp_of_real_rpow_le (C := 30) (e := k / 2) (by omega) hpow (by omega) hreal

end ConvergentPush

/-!
## 4. Unconditional `3.47 × 10^24` Cycle Lower Bounds & Route C Elimination Bridges
-/

section ConcreteCycleCorollaries

/-- **Unconditional Steiner 1-Cycle Lower Bound (`m ≥ 3.47 × 10^24`)**:
every nontrivial Steiner 1-cycle (`2 ≤ m`) satisfies `3,473,229,337,418,774,934,657,366 ≤ m`. -/
theorem steiner_m_ge_3e24 {n₀ m ℓ : ℕ} (hcyc : IsSteinerOneCycle n₀ m ℓ) (hm2 : 2 ≤ m) :
    3473229337418774934657366 ≤ m := by
  have hm971 : 971 ≤ m := steiner_m_ge_971 hcyc hm2
  rcases steiner_equations hcyc with ⟨hpow, _, _, _, _, _, _, _, _, hsand2⟩
  have h2le : 2 ^ (m / 30) ≤ 2 ^ m - 1 := by
    have hlt : 2 ^ (m / 30) < 2 ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have hle : 2 ^ (m / 30) * (2 ^ (m + ℓ) - 3 ^ m) ≤ 3 ^ m :=
    le_trans (Nat.mul_le_mul_right _ h2le) (le_of_lt hsand2)
  exact cf_push_to_3e24_of_nat_div30 hm971 hpow hle

/-- **Unconditional `m`-Spaced Sturmian Cycle Lower Bound (`k ≥ 3.47 × 10^24`)**:
every positive `m`-spaced Sturmian Syracuse cycle (arbitrary `m ≥ 1`) satisfies
`3,473,229,337,418,774,934,657,366 ≤ k` (and primitive period `k' ≥ 3.47 × 10^24`). -/
theorem mSpaced_k_ge_3e24 {n₀ k b m t d : ℕ}
    (hcyc : IsMSpacedSturmianCycle n₀ k b m t d) :
    3473229337418774934657366 ≤ k := by
  rcases mSpaced_steiner_ineq hcyc with ⟨k', S', hk'2, hk'dvd, _, hpow', hsand1, hsand2⟩
  have hk'971 : 971 ≤ k' := exp_approx_ge_971 hk'2 hpow' hsand1
  have h2le : 2 ^ (k' / 30) ≤ 2 ^ k' - 1 := by
    have hlt : 2 ^ (k' / 30) < 2 ^ k' := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have hle : 2 ^ (k' / 30) * (2 ^ S' - 3 ^ k') ≤ 3 ^ k' :=
    le_trans (Nat.mul_le_mul_right _ h2le) (le_of_lt hsand2)
  have hk'3e24 : 3473229337418774934657366 ≤ k' :=
    cf_push_to_3e24_of_nat_div30 hk'971 hpow' hle
  have hk'le : k' ≤ k := Nat.le_of_dvd hcyc.2.2.1 hk'dvd
  omega

/-- **Route C Bridge for Steiner's 1977 Theorem**:
any effective real lower bound `2^(-(k:ℝ)/30) ≤ S * Real.log 2 - k * Real.log 3` above any
threshold `k₀ ≤ 3.47 × 10^24` unconditionally eliminates all nontrivial Steiner 1-cycles. -/
theorem steiner_theorem_of_real_tail {k₀ : ℕ} (hk₀ : k₀ ≤ 3473229337418774934657366)
    (htail : ∀ k S : ℕ, k₀ ≤ k → 3 ^ k < 2 ^ S →
      (2 : ℝ) ^ (-(k : ℝ) / 30) ≤ (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3)
    {n₀ m ℓ : ℕ} (hcyc : IsSteinerOneCycle n₀ m ℓ) :
    n₀ = 1 ∧ m = 1 ∧ ℓ = 1 := by
  by_cases hm1 : m = 1
  · subst hm1
    rcases steiner_equations hcyc with ⟨hpow, heq, _, _, _, _, _, _, hsand1, _⟩
    have hℓ : 0 < ℓ := hcyc.2.2.2.1
    have hℓ_lt2 : ℓ < 2 := by
      by_contra hge2
      push Not at hge2
      have h4 : 4 ≤ 2 ^ ℓ := by
        calc
          4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by omega) hge2
      simp at hsand1
      omega
    have hℓ1 : ℓ = 1 := by omega
    subst hℓ1
    norm_num at heq
    exact ⟨heq, rfl, rfl⟩
  · exfalso
    have hm2 : 2 ≤ m := by have := hcyc.2.2.1; omega
    have hm971 : 971 ≤ m := steiner_m_ge_971 hcyc hm2
    exact no_large_steiner_of_subexp (subexp_nat_div2_of_tail hk₀ htail) hcyc hm2 hm971

/-- **Route C Bridge for All `m`-Spaced Sturmian Cycles (All `m ≥ 1`)**:
any effective real lower bound `2^(-(k:ℝ)/30) ≤ S * Real.log 2 - k * Real.log 3` above any
threshold `k₀ ≤ 3.47 × 10^24` unconditionally eliminates every positive `m`-spaced Sturmian cycle. -/
theorem no_mSpaced_cycle_of_real_tail {k₀ : ℕ} (hk₀ : k₀ ≤ 3473229337418774934657366)
    (htail : ∀ k S : ℕ, k₀ ≤ k → 3 ^ k < 2 ^ S →
      (2 : ℝ) ^ (-(k : ℝ) / 30) ≤ (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3)
    {n₀ k b m t d : ℕ} (hcyc : IsMSpacedSturmianCycle n₀ k b m t d) : False := by
  rcases mSpaced_steiner_ineq hcyc with ⟨k', S', hk'2, _, _, hpow', hsand1, hsand2⟩
  have hk'971 : 971 ≤ k' := exp_approx_ge_971 hk'2 hpow' hsand1
  have hsub := subexp_nat_div2_of_tail hk₀ htail k' S' hk'971 hpow'
  have hlt : (2 ^ k' - 1) * (2 ^ S' - 3 ^ k') < 2 ^ (k' / 2) * (2 ^ S' - 3 ^ k') :=
    lt_trans hsand2 hsub
  have hcancel : 2 ^ k' - 1 < 2 ^ (k' / 2) := Nat.lt_of_mul_lt_mul_right hlt
  have hpow_le : 2 ^ (k' / 2) * 2 ≤ 2 ^ k' := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hpos : 1 ≤ 2 ^ (k' / 2) := Nat.one_le_two_pow
  omega

/-- Unified pure-`ℕ` exponential gap bound for Simons–de Weger `m`-cycles (`1 ≤ m ≤ 6`):
whenever `(C.K / 29 + 3) * mCycleHeightExp m ≤ 5 ^ (m - 1) * C.K` and `971 ≤ C.K`,
we obtain the strict bound `2 ^ (C.K / 29) * (2 ^ C.S - 3 ^ C.K) < 3 ^ C.K`. -/
theorem mCycle_nat_div29_lt {m : ℕ} (C : MCycle m) (hm6 : m ≤ 6) (hK : 971 ≤ C.K)
    (hexp : (C.K / 29 + 3) * mCycleHeightExp m ≤ 5 ^ (m - 1) * C.K) :
    2 ^ (C.K / 29) * (2 ^ C.S - 3 ^ C.K) < 3 ^ C.K := by
  rcases C.exists_min with ⟨i₀, hmin⟩
  set M := C.x i₀ + 1
  have hpow : 3 ^ C.K < 2 ^ C.S := mCycle_pow_lt C
  have hbm_pos : 0 < mCycleHeightExp m := by
    have hm := C.hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ r hr ih =>
      cases r with
      | zero => omega
      | succ r =>
        change 0 < 8 * mCycleHeightExp (r + 1) + 5 ^ (r + 1)
        positivity
  have h2_le_M : 2 ^ (C.K / 29 + 3) ≤ M := by
    have hht := mCycle_height_bound C i₀
    have hpow_le : (2 ^ (C.K / 29 + 3)) ^ (mCycleHeightExp m) ≤ M ^ (mCycleHeightExp m) := by
      calc
        (2 ^ (C.K / 29 + 3)) ^ (mCycleHeightExp m)
            = 2 ^ ((C.K / 29 + 3) * mCycleHeightExp m) := (pow_mul _ _ _).symm
        _ ≤ 2 ^ (5 ^ (m - 1) * C.K) := Nat.pow_le_pow_right (by omega) hexp
        _ ≤ M ^ (mCycleHeightExp m) := hht
    by_contra hlt
    push Not at hlt
    have := Nat.pow_lt_pow_left hlt (by omega : mCycleHeightExp m ≠ 0)
    omega
  have h2e_ge4 : 4 ≤ 2 ^ (C.K / 29) := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (C.K / 29) := Nat.pow_le_pow_right (by omega) (by omega)
  have hm_add_le : m * 2 ^ (C.K / 29) + m ≤ M := by
    have h8 : 2 ^ (C.K / 29 + 3) = 8 * 2 ^ (C.K / 29) := by rw [pow_add]; ring
    have hm_le : m * 2 ^ (C.K / 29) + m ≤ 8 * 2 ^ (C.K / 29) := by nlinarith
    omega
  have hm_lt : m < M := by
    have hpos : 0 < m * 2 ^ (C.K / 29) := Nat.mul_pos C.hm (Nat.two_pow_pos _)
    omega
  have hprod : 2 ^ C.S * (M - 1) ^ m < 3 ^ C.K * M ^ m := by
    simpa [M] using mCycle_product_bound C (C.x_pos i₀) hmin
  have hbern := nat_bernoulli_sub (m := M) (k := m) (by omega) C.hm
  have hbern_sub : (M - m) * M ^ m ≤ M * (M - 1) ^ m := by
    have hsplit : (M - m) * M ^ m + m * M ^ m = M ^ (m + 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hm_lt), pow_succ']
    omega
  have hM_mul : 2 ^ C.S * (M - m) * M ^ m < 3 ^ C.K * M * M ^ m := by
    calc
      2 ^ C.S * (M - m) * M ^ m = 2 ^ C.S * ((M - m) * M ^ m) := by ring
      _ ≤ 2 ^ C.S * (M * (M - 1) ^ m) := Nat.mul_le_mul_left _ hbern_sub
      _ = M * (2 ^ C.S * (M - 1) ^ m) := by ring
      _ < M * (3 ^ C.K * M ^ m) := Nat.mul_lt_mul_of_pos_left hprod (by omega)
      _ = 3 ^ C.K * M * M ^ m := by ring
  have hcancel : 2 ^ C.S * (M - m) < 3 ^ C.K * M := Nat.lt_of_mul_lt_mul_right hM_mul
  have hdiff : (2 ^ C.S - 3 ^ C.K) * (M - m) < m * 3 ^ C.K := by
    zify [le_of_lt hpow, le_of_lt hm_lt] at hcancel ⊢
    linarith
  have hmul_m : m * (2 ^ (C.K / 29) * (2 ^ C.S - 3 ^ C.K)) < m * 3 ^ C.K := by
    calc
      m * (2 ^ (C.K / 29) * (2 ^ C.S - 3 ^ C.K))
          = (2 ^ C.S - 3 ^ C.K) * (m * 2 ^ (C.K / 29)) := by ring
      _ ≤ (2 ^ C.S - 3 ^ C.K) * (M - m) := Nat.mul_le_mul_left _ (by omega)
      _ < m * 3 ^ C.K := hdiff
  exact Nat.lt_of_mul_lt_mul_left hmul_m

private theorem mCycle_K_ge_3e24_aux {m : ℕ} (C : MCycle m) (hm6 : m ≤ 6) (hK : 971 ≤ C.K)
    (hexp : (C.K / 29 + 3) * mCycleHeightExp m ≤ 5 ^ (m - 1) * C.K) :
    3473229337418774934657366 ≤ C.K := by
  have h29 := mCycle_nat_div29_lt C hm6 hK hexp
  have h30 : 2 ^ (C.K / 30) * (2 ^ C.S - 3 ^ C.K) ≤ 3 ^ C.K := by
    have hpow_le : 2 ^ (C.K / 30) ≤ 2 ^ (C.K / 29) :=
      Nat.pow_le_pow_right (by omega) (Nat.div_le_div_left (by omega) (by omega))
    exact le_trans (Nat.mul_le_mul_right _ hpow_le) (le_of_lt h29)
  exact cf_push_to_3e24_of_nat_div30 hK (mCycle_pow_lt C) h30

/-- **Unconditional 2-Cycle Lower Bound (`C.K ≥ 3.47 × 10^24`)**. -/
theorem twoCycle_K_ge_3e24 (C : MCycle 2) (hnt : 1 < C.x ⟨0, C.hm⟩) :
    3473229337418774934657366 ≤ C.K := by
  have hK := twoCycle_K_ge_971 C hnt
  exact mCycle_K_ge_3e24_aux C (by omega) hK (by rw [mCycleHeightExp_two]; omega)

/-- **Unconditional 3-Cycle Lower Bound (`C.K ≥ 3.47 × 10^24`)**. -/
theorem threeCycle_K_ge_3e24 (C : MCycle 3) (hnt : 1 < C.x ⟨0, C.hm⟩) :
    3473229337418774934657366 ≤ C.K := by
  have hK := threeCycle_K_ge_971 C hnt
  exact mCycle_K_ge_3e24_aux C (by omega) hK (by rw [mCycleHeightExp_three]; omega)

/-- **Unconditional 4-Cycle Lower Bound (`C.K ≥ 3.47 × 10^24`)**. -/
theorem fourCycle_K_ge_3e24 (C : MCycle 4) (hnt : 1 < C.x ⟨0, C.hm⟩) :
    3473229337418774934657366 ≤ C.K := by
  have hK := fourCycle_K_ge_1636 C hnt
  exact mCycle_K_ge_3e24_aux C (by omega) (by omega) (by rw [mCycleHeightExp_four]; omega)

/-- **Unconditional 5-Cycle Lower Bound (`C.K ≥ 3.47 × 10^24`)**. -/
theorem fiveCycle_K_ge_3e24 (C : MCycle 5) (hnt : 1 < C.x ⟨0, C.hm⟩) :
    3473229337418774934657366 ≤ C.K := by
  have hK := fiveCycle_K_ge_2966 C hnt
  exact mCycle_K_ge_3e24_aux C (by omega) (by omega) (by rw [mCycleHeightExp_five]; omega)

/-- **Unconditional 6-Cycle Lower Bound (`C.K ≥ 3.47 × 10^24`)**. -/
theorem sixCycle_K_ge_3e24 (C : MCycle 6) (hnt : 1 < C.x ⟨0, C.hm⟩) :
    3473229337418774934657366 ≤ C.K := by
  have hK := sixCycle_K_ge_4961 C hnt
  exact mCycle_K_ge_3e24_aux C (by omega) (by omega) (by rw [mCycleHeightExp_six]; omega)

/-- **Route C Bridge for Simons–de Weger 2-Cycles**:
any real tail bound `2^(-(k:ℝ)/30) ≤ S * Real.log 2 - k * Real.log 3` above `k₀ ≤ 3.47 × 10^24`
eliminates all nontrivial Collatz 2-cycles. -/
theorem no_nontrivial_twoCycle_of_real_tail {k₀ : ℕ} (hk₀ : k₀ ≤ 3473229337418774934657366)
    (htail : ∀ k S : ℕ, k₀ ≤ k → 3 ^ k < 2 ^ S →
      (2 : ℝ) ^ (-(k : ℝ) / 30) ≤ (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3)
    (C : MCycle 2) (hnt : 1 < C.x ⟨0, C.hm⟩) : False := by
  have hK := twoCycle_K_ge_971 C hnt
  have hlt := mCycle_nat_div29_lt C (by omega) hK (by rw [mCycleHeightExp_two]; omega)
  have hgt := subexp_nat_div29_of_tail hk₀ htail C.K C.S hK (mCycle_pow_lt C)
  omega

/-- **Route C Bridge for Simons–de Weger 3-Cycles**. -/
theorem no_nontrivial_threeCycle_of_real_tail {k₀ : ℕ} (hk₀ : k₀ ≤ 3473229337418774934657366)
    (htail : ∀ k S : ℕ, k₀ ≤ k → 3 ^ k < 2 ^ S →
      (2 : ℝ) ^ (-(k : ℝ) / 30) ≤ (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3)
    (C : MCycle 3) (hnt : 1 < C.x ⟨0, C.hm⟩) : False := by
  have hK := threeCycle_K_ge_971 C hnt
  have hlt := mCycle_nat_div29_lt C (by omega) hK (by rw [mCycleHeightExp_three]; omega)
  have hgt := subexp_nat_div29_of_tail hk₀ htail C.K C.S hK (mCycle_pow_lt C)
  omega

/-- **Route C Bridge for Simons–de Weger 4-Cycles**. -/
theorem no_nontrivial_fourCycle_of_real_tail {k₀ : ℕ} (hk₀ : k₀ ≤ 3473229337418774934657366)
    (htail : ∀ k S : ℕ, k₀ ≤ k → 3 ^ k < 2 ^ S →
      (2 : ℝ) ^ (-(k : ℝ) / 30) ≤ (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3)
    (C : MCycle 4) (hnt : 1 < C.x ⟨0, C.hm⟩) : False := by
  have hK := fourCycle_K_ge_1636 C hnt
  have hlt := mCycle_nat_div29_lt C (by omega) (by omega) (by rw [mCycleHeightExp_four]; omega)
  have hgt := subexp_nat_div29_of_tail hk₀ htail C.K C.S (by omega) (mCycle_pow_lt C)
  omega

/-- **Route C Bridge for Simons–de Weger 5-Cycles**. -/
theorem no_nontrivial_fiveCycle_of_real_tail {k₀ : ℕ} (hk₀ : k₀ ≤ 3473229337418774934657366)
    (htail : ∀ k S : ℕ, k₀ ≤ k → 3 ^ k < 2 ^ S →
      (2 : ℝ) ^ (-(k : ℝ) / 30) ≤ (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3)
    (C : MCycle 5) (hnt : 1 < C.x ⟨0, C.hm⟩) : False := by
  have hK := fiveCycle_K_ge_2966 C hnt
  have hlt := mCycle_nat_div29_lt C (by omega) (by omega) (by rw [mCycleHeightExp_five]; omega)
  have hgt := subexp_nat_div29_of_tail hk₀ htail C.K C.S (by omega) (mCycle_pow_lt C)
  omega

/-- **Route C Bridge for Simons–de Weger 6-Cycles**. -/
theorem no_nontrivial_sixCycle_of_real_tail {k₀ : ℕ} (hk₀ : k₀ ≤ 3473229337418774934657366)
    (htail : ∀ k S : ℕ, k₀ ≤ k → 3 ^ k < 2 ^ S →
      (2 : ℝ) ^ (-(k : ℝ) / 30) ≤ (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3)
    (C : MCycle 6) (hnt : 1 < C.x ⟨0, C.hm⟩) : False := by
  have hK := sixCycle_K_ge_4961 C hnt
  have hlt := mCycle_nat_div29_lt C (by omega) (by omega) (by rw [mCycleHeightExp_six]; omega)
  have hgt := subexp_nat_div29_of_tail hk₀ htail C.K C.S (by omega) (mCycle_pow_lt C)
  omega

end ConcreteCycleCorollaries

end
