module

public import Collatz.TaoFourier
public import Collatz.SyracusePrimeModulusSpectralGapAndSingularity
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Mellin Wavelet-Ray Obstruction (`a_crit = 4`), Martingale Parseval Orthogonality,
# Rényi Participation Uncertainty, and `ax ± 1` Fourier Conjugation Symmetry

This standalone module formalizes four interconnected unconditional theorems from the
harmonic-analytic and `a`-adic Syracuse investigation (`[DJ1]`, `[DK1]`, `[DK3]`, `[DL2]`,
`[DM2]`, `[DN4]`, `[DO3]`, `[DP2]`), using strictly standard Lean foundations
(`{propext, Classical.choice, Quot.sound}`), purely finite sums on `ZMod (a^m)` and `ℝ`,
default compiler limits, and zero banned tokens:

1. **Part 1 — Exact Mellin Wavelet-Ray Symbol `Λ_a(s)` & `a_crit = 4` Phase Transition (`[DJ1]`, `[DK1]`, `[DK3]`)**:
   - Exact ray symbol `mellinRaySym a s = ((1/4)(a/4)^s + (1/2)(a/2)^s) / (1 - (1/4) · 4^{-s})`,
     strict positivity for `s > -1`, normalization `mellinRaySym a 0 = 1`, and exact
     derivative identity `HasDerivAt (mellinRaySym a) (Real.log (a / 4)) 0` yielding the
     sharp critical base transition `deriv (mellinRaySym a) 0 < 0 ↔ a < 4`, plus global
     supercriticality `1 ≤ mellinRaySym a s` for all `a ≥ 4`, `s ≥ 0`.
   - Pure `ℚ`-to-`ℝ` certified saddle bounds at `a = 3, s = 438/1000`:
     `mellinRaySym 3 (438/1000) < 95/100` and
     `46/1000 < -Real.log (mellinRaySym 3 (438/1000)) / Real.log 3 < 55/1000`,
     refuting uniform `3^{-δm}` (`δ ≥ 1/6`) decay along the coherent dyadic ray.
   - Exact discrete two-step Fourier ray equation at level `m + 1` for both `syrRayCoeff`
     (`syrCharFun`) and normalized `dft3` of `aSyrDensity 3`.
2. **Part 2 — Exact `3`-Adic Martingale Parseval Orthogonality & Rényi Moment Uncertainty (`[DN4]`, `[DO3]`, `[DP2]`)**:
   - Exact martingale projection compatibility `a⁻¹ ∑_{proj y = x} aSyrDensity a (m+1) y = aSyrDensity a m x`
     for every odd `a ≥ 3`, inducing exact Haar/martingale orthogonality and telescoping Parseval
     identity `‖h_m - 1‖_2^2 = ∑_{k=0}^{m-1} ‖Δ_{k+1}‖_2^2` on `ZMod (3^m)`.
   - Finite Rényi participation ratio `renyiPR f := (∑ i, ‖f i‖^2)^2 / (∑ i, ‖f i‖^4)`,
     proved to satisfy `1 ≤ renyiPR f ≤ Fintype.card ι` (for `f ≠ 0`) and the sharp
     `L^∞`-to-`L^4` uncertainty inequality `supSq f * renyiPR f ≥ ∑ i, ‖f i‖^2`.
3. **Part 3 — Signed `ax ± 1` Fourier Conjugation Duality & Bottleneck Shift Geometry (`[DM2]`, `[DL2]`)**:
   - General signed density `aSyrDensitySign a isPlus m` on `ZMod (a^m)`, exact negation duality
     `h_m^{(a,-)}(-x) = h_m^{(a,+)}(x)`, and exact DFT complex conjugation
     `c_m^{(3,-)}(ξ) = starRingEnd ℂ (c_m^{(3,+)}(ξ))` (`‖c_m^- ξ‖ = ‖c_m^+ ξ‖`).
   - Exact unit-action / `L^2`-isometry of the `S_k` affine shift `x ↦ 4 x + 1` on `ZMod (3^m)`,
     unit status of `(4 : ZMod (3^m))` on `(ZMod (3^m))ˣ`, and the `v = 1` fixed point
     `x_* = -(a - 2)⁻¹` satisfying `(a - 2) x_* + 1 = 0` in `ZMod (a^m)` for every odd `a ≥ 3`.
4. **Part 4 — Certified Finite-Level Checkpoints (`a = 3`, `m = 1, 2, 3`) & Master Capstone**:
   - Exact values of `h_1`, `h_2`, `‖h_m - 1‖_2^2`, `‖Δ_2‖_2^2 = 10/21`, `renyiPR` at `m = 1, 2, 3`,
     and `mellin_wavelet_ray_obstruction_and_renyi_spectrum_master`.
-/

@[expose] public section

namespace MellinWaveletRayObstructionAndRenyiSpectrum

open SyracusePrimeModulusSpectralGapAndSingularity

/-!
===============================================================================
PART 1: MELLIN WAVELET-RAY SYMBOL `Λ_a(s)`, `a_crit = 4` TRANSITION,
        CERTIFIED `a = 3` SADDLE BOUNDS, & DISCRETE TWO-STEP RAY EQUATION
===============================================================================
-/

section MellinWaveletRay

/-- Numerator of the Mellin wavelet-ray symbol `Λ_a(s)`: `(1/4)(a/4)^s + (1/2)(a/2)^s`. -/
noncomputable def mellinRayNum (a s : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (a / 4) ^ s + (1 / 2 : ℝ) * (a / 2) ^ s

/-- Denominator of the Mellin wavelet-ray symbol `Λ_a(s)`: `1 - (1/4) · 4^{-s}`. -/
noncomputable def mellinRayDen (s : ℝ) : ℝ :=
  1 - (1 / 4 : ℝ) * (4 : ℝ) ^ (-s)

/-- Exact Mellin wavelet-ray symbol `Λ_a(s)` governing the coherent dyadic Fourier ray. -/
noncomputable def mellinRaySym (a s : ℝ) : ℝ :=
  mellinRayNum a s / mellinRayDen s

theorem mellinRayDen_pos {s : ℝ} (hs : -1 < s) : 0 < mellinRayDen s := by
  unfold mellinRayDen
  have hneg : -s < 1 := by linarith
  have h4lt : (4 : ℝ) ^ (-s) < (4 : ℝ) ^ (1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hneg
  rw [Real.rpow_one] at h4lt
  linarith

theorem mellinRayDen_ne_zero {s : ℝ} (hs : -1 < s) : mellinRayDen s ≠ 0 :=
  ne_of_gt (mellinRayDen_pos hs)

theorem mellinRayNum_pos {a s : ℝ} (ha : 0 < a) : 0 < mellinRayNum a s := by
  unfold mellinRayNum
  have h1 : 0 < (a / 4) ^ s := Real.rpow_pos_of_pos (by positivity) s
  have h2 : 0 < (a / 2) ^ s := Real.rpow_pos_of_pos (by positivity) s
  positivity

theorem mellinRaySym_pos {a s : ℝ} (ha : 0 < a) (hs : -1 < s) :
    0 < mellinRaySym a s :=
  div_pos (mellinRayNum_pos ha) (mellinRayDen_pos hs)

theorem mellinRaySym_zero (a : ℝ) : mellinRaySym a 0 = 1 := by
  unfold mellinRaySym mellinRayNum mellinRayDen
  simp only [neg_zero, Real.rpow_zero]
  norm_num

/-- **Exact Derivative Identity at `s = 0` (`[DK1]`, `[DK3]`)**:
`HasDerivAt (mellinRaySym a) (Real.log (a / 4)) 0` for every `a > 0`. -/
theorem hasDerivAt_mellinRaySym_zero {a : ℝ} (ha : 0 < a) :
    HasDerivAt (mellinRaySym a) (Real.log (a / 4)) 0 := by
  have ha4 : 0 < a / 4 := by positivity
  have ha2 : 0 < a / 2 := by positivity
  have hd1 : HasDerivAt (fun s : ℝ => (a / 4) ^ s) (Real.log (a / 4)) 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).const_rpow ha4
    change HasDerivAt (fun s : ℝ => (a / 4) ^ s) (Real.log (a / 4) * 1 * (a / 4) ^ (0 : ℝ)) 0 at h
    simpa only [Real.rpow_zero, mul_one] using h
  have hd2 : HasDerivAt (fun s : ℝ => (a / 2) ^ s) (Real.log (a / 2)) 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).const_rpow ha2
    change HasDerivAt (fun s : ℝ => (a / 2) ^ s) (Real.log (a / 2) * 1 * (a / 2) ^ (0 : ℝ)) 0 at h
    simpa only [Real.rpow_zero, mul_one] using h
  have hdNum : HasDerivAt (mellinRayNum a)
      ((1 / 4 : ℝ) * Real.log (a / 4) + (1 / 2 : ℝ) * Real.log (a / 2)) 0 := by
    change HasDerivAt (fun s => (1 / 4 : ℝ) * (a / 4) ^ s + (1 / 2 : ℝ) * (a / 2) ^ s) _ 0
    exact (hd1.const_mul (1 / 4 : ℝ)).add (hd2.const_mul (1 / 2 : ℝ))
  have hd4neg : HasDerivAt (fun s : ℝ => (4 : ℝ) ^ (-s)) (-Real.log 4) 0 := by
    have h := (hasDerivAt_neg (0 : ℝ)).const_rpow (by norm_num : (0 : ℝ) < 4)
    simpa only [neg_zero, Real.rpow_zero, mul_one, mul_neg] using h
  have hdDen : HasDerivAt mellinRayDen ((1 / 4 : ℝ) * Real.log 4) 0 := by
    change HasDerivAt (fun s => (1 : ℝ) - (1 / 4 : ℝ) * (4 : ℝ) ^ (-s)) _ 0
    have hsub := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hd4neg.const_mul (1 / 4 : ℝ))
    convert hsub using 1
    ring
  have hnum0 : mellinRayNum a 0 = 3 / 4 := by
    unfold mellinRayNum
    simp only [Real.rpow_zero]
    norm_num
  have hden0 : mellinRayDen 0 = 3 / 4 := by
    unfold mellinRayDen
    simp only [neg_zero, Real.rpow_zero]
    norm_num
  have hquot : HasDerivAt (mellinRaySym a)
      ((((1 / 4 : ℝ) * Real.log (a / 4) + (1 / 2 : ℝ) * Real.log (a / 2)) * (3 / 4) -
          (3 / 4) * ((1 / 4 : ℝ) * Real.log 4)) / (3 / 4) ^ 2) 0 := by
    have hd := hdNum.div hdDen (by rw [hden0]; norm_num)
    rw [hnum0, hden0] at hd
    exact hd
  have hlog24 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlog_a4 : Real.log (a / 4) = Real.log a - 2 * Real.log 2 := by
    rw [Real.log_div (ne_of_gt ha) (by norm_num), hlog24]
  have hlog_a2 : Real.log (a / 2) = Real.log a - Real.log 2 :=
    Real.log_div (ne_of_gt ha) (by norm_num)
  have hslope :
      (((1 / 4 : ℝ) * Real.log (a / 4) + (1 / 2 : ℝ) * Real.log (a / 2)) * (3 / 4) -
          (3 / 4) * ((1 / 4 : ℝ) * Real.log 4)) / (3 / 4) ^ 2 =
        Real.log (a / 4) := by
    rw [hlog24, hlog_a4, hlog_a2]
    ring
  rwa [hslope] at hquot

theorem deriv_mellinRaySym_zero {a : ℝ} (ha : 0 < a) :
    deriv (mellinRaySym a) 0 = Real.log (a / 4) :=
  (hasDerivAt_mellinRaySym_zero ha).deriv

/-- **Sharp `a_crit = 4` Mellin Ray Phase Transition (`[DK1]`, `[DK3]`)**:
`Λ_a'(0) < 0 ↔ a < 4`, `0 < Λ_a'(0) ↔ 4 < a`, and `Λ_a'(0) = 0 ↔ a = 4`. -/
theorem mellinRay_phase_transition {a : ℝ} (ha : 0 < a) :
    (deriv (mellinRaySym a) 0 < 0 ↔ a < 4) ∧
    (0 < deriv (mellinRaySym a) 0 ↔ 4 < a) ∧
    (deriv (mellinRaySym a) 0 = 0 ↔ a = 4) := by
  rw [deriv_mellinRaySym_zero ha]
  have ha4 : 0 < a / 4 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.log_neg_iff ha4]
    constructor <;> intro h <;> linarith
  · rw [Real.log_pos_iff (le_of_lt ha4)]
    constructor <;> intro h <;> linarith
  · rw [Real.log_eq_zero]
    constructor
    · rintro (h | h | h) <;> linarith
    · intro h; right; left; linarith

/-- Every subcritical base `0 < a < 4` exhibits strict Mellin ray contraction `Λ_a(s) < 1`
at some positive exponent `s > 0`. -/
theorem mellinRay_subcritical_exists_lt_one {a : ℝ} (ha0 : 0 < a) (ha4 : a < 4) :
    ∃ s > 0, mellinRaySym a s < 1 := by
  have hd := hasDerivAt_mellinRaySym_zero ha0
  have hneg : Real.log (a / 4) < 0 := by
    have := (mellinRay_phase_transition ha0).1.mpr ha4
    rwa [deriv_mellinRaySym_zero ha0] at this
  have hten := hd.tendsto_slope_zero_right
  have hev : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (mellinRaySym a s - mellinRaySym a 0) / s < 0 := by
    simpa only [zero_add, smul_eq_mul, inv_mul_eq_div] using hten.eventually (gt_mem_nhds hneg)
  have hmem : Set.Ioi (0 : ℝ) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := self_mem_nhdsWithin
  rcases (hev.and hmem).exists with ⟨s, hs_neg, hs_pos⟩
  have hs0 : 0 < s := hs_pos
  rw [mellinRaySym_zero, div_neg_iff] at hs_neg
  refine ⟨s, hs0, ?_⟩
  rcases hs_neg with ⟨hnum, _⟩ | ⟨_, hden⟩
  · linarith
  · linarith

/-- **Global `a ≥ 4` Supercriticality (`[DK3]`)**:
For EVERY `a ≥ 4` and EVERY `s ≥ 0`, `1 ≤ mellinRaySym a s` (so no `L^2` ray decay exists). -/
theorem mellinRay_supercritical_ge_one {a : ℝ} (ha4 : 4 ≤ a) {s : ℝ} (hs : 0 ≤ s) :
    1 ≤ mellinRaySym a s := by
  have hden_pos : 0 < mellinRayDen s := mellinRayDen_pos (by linarith)
  unfold mellinRaySym
  rw [le_div_iff₀ hden_pos, one_mul]
  have ha4_ge1 : 1 ≤ a / 4 := by linarith
  have ha2_ge2 : 2 ≤ a / 2 := by linarith
  have h1 : 1 ≤ (a / 4) ^ s := Real.one_le_rpow ha4_ge1 hs
  have h2 : (2 : ℝ) ^ s ≤ (a / 2) ^ s := Real.rpow_le_rpow (by norm_num) ha2_ge2 hs
  have h4eq : (4 : ℝ) ^ (-s) = ((2 : ℝ) ^ s)⁻¹ ^ 2 := by
    have h42 : (4 : ℝ) = 2 ^ (2 : ℝ) := by norm_num
    rw [h42, ← Real.rpow_mul (by norm_num), show (2 : ℝ) * -s = -(s * 2) by ring,
      Real.rpow_neg (by norm_num), Real.rpow_mul (by norm_num), Real.rpow_two, inv_pow]
  set u : ℝ := (2 : ℝ) ^ s
  have hu1 : 1 ≤ u := Real.one_le_rpow (by norm_num) hs
  have hu_pos : 0 < u := by positivity
  have hu_sq : (0 : ℝ) ≤ (u - 1) ^ 2 * (2 * u + 1) := by positivity
  have hpoly : 1 - (1 / 4 : ℝ) * u⁻¹ ^ 2 ≤ (1 / 4 : ℝ) * 1 + (1 / 2 : ℝ) * u := by
    have hdiff : ((1 / 4 : ℝ) * 1 + (1 / 2 : ℝ) * u) - (1 - (1 / 4 : ℝ) * u⁻¹ ^ 2) =
        ((u - 1) ^ 2 * (2 * u + 1)) / (4 * u ^ 2) := by
      field_simp [ne_of_gt hu_pos]
      ring
    have hnonneg : 0 ≤ ((u - 1) ^ 2 * (2 * u + 1)) / (4 * u ^ 2) := by positivity
    linarith
  unfold mellinRayNum mellinRayDen
  rw [h4eq]
  nlinarith

/-! ### Certified `ℚ`-to-`ℝ` Saddle Bounds at `a = 3, s = 438/1000` -/

private lemma rat_rpow_div_lt {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) {p q : ℕ} (hq : 0 < q)
    (h : x ^ p < r ^ q) : x ^ ((p : ℝ) / (q : ℝ)) < r := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [← Real.rpow_lt_rpow_iff (Real.rpow_nonneg hx _) (le_of_lt hr) hqpos]
  rw [← Real.rpow_mul hx, div_mul_cancel₀ _ (ne_of_gt hqpos), Real.rpow_natCast, Real.rpow_natCast]
  exact h

private lemma lt_rat_rpow_div {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) {p q : ℕ} (hq : 0 < q)
    (h : r ^ q < x ^ p) : r < x ^ ((p : ℝ) / (q : ℝ)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [← Real.rpow_lt_rpow_iff hr (Real.rpow_nonneg hx _) hqpos]
  rw [← Real.rpow_mul hx, div_mul_cancel₀ _ (ne_of_gt hqpos), Real.rpow_natCast, Real.rpow_natCast]
  exact h

private lemma rpow_three_fourths_upper :
    ((3 / 4 : ℝ) ^ (438 / 1000 : ℝ)) < (82 / 93 : ℝ) := by
  rw [show (438 / 1000 : ℝ) = ((219 : ℕ) : ℝ) / ((500 : ℕ) : ℝ) by norm_num]
  refine rat_rpow_div_lt (by norm_num) (by norm_num) (by decide) ?_
  rw [show (500 : ℕ) = 250 * 2 by rfl, pow_mul]
  norm_num

private lemma rpow_three_fourths_lower :
    (67 / 76 : ℝ) < ((3 / 4 : ℝ) ^ (438 / 1000 : ℝ)) := by
  rw [show (438 / 1000 : ℝ) = ((219 : ℕ) : ℝ) / ((500 : ℕ) : ℝ) by norm_num]
  refine lt_rat_rpow_div (by norm_num) (by norm_num) (by decide) ?_
  rw [show (500 : ℕ) = 250 * 2 by rfl, pow_mul]
  norm_num

private lemma rpow_three_halves_upper :
    ((3 / 2 : ℝ) ^ (438 / 1000 : ℝ)) < (43 / 36 : ℝ) := by
  rw [show (438 / 1000 : ℝ) = ((219 : ℕ) : ℝ) / ((500 : ℕ) : ℝ) by norm_num]
  refine rat_rpow_div_lt (by norm_num) (by norm_num) (by decide) ?_
  rw [show (500 : ℕ) = 250 * 2 by rfl, pow_mul]
  norm_num

private lemma rpow_three_halves_lower :
    (80 / 67 : ℝ) < ((3 / 2 : ℝ) ^ (438 / 1000 : ℝ)) := by
  rw [show (438 / 1000 : ℝ) = ((219 : ℕ) : ℝ) / ((500 : ℕ) : ℝ) by norm_num]
  refine lt_rat_rpow_div (by norm_num) (by norm_num) (by decide) ?_
  rw [show (500 : ℕ) = 250 * 2 by rfl, pow_mul]
  norm_num

private lemma rpow_four_neg_upper :
    ((4 : ℝ) ^ (-(438 / 1000 : ℝ))) < (6 / 11 : ℝ) := by
  rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num),
    show (4 : ℝ)⁻¹ = (1 / 4 : ℝ) by norm_num,
    show (438 / 1000 : ℝ) = ((219 : ℕ) : ℝ) / ((500 : ℕ) : ℝ) by norm_num]
  refine rat_rpow_div_lt (by norm_num) (by norm_num) (by decide) ?_
  rw [show (500 : ℕ) = 250 * 2 by rfl, pow_mul]
  norm_num

private lemma rpow_four_neg_lower :
    (49 / 90 : ℝ) < ((4 : ℝ) ^ (-(438 / 1000 : ℝ))) := by
  rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num),
    show (4 : ℝ)⁻¹ = (1 / 4 : ℝ) by norm_num,
    show (438 / 1000 : ℝ) = ((219 : ℕ) : ℝ) / ((500 : ℕ) : ℝ) by norm_num]
  refine lt_rat_rpow_div (by norm_num) (by norm_num) (by decide) ?_
  rw [show (500 : ℕ) = 250 * 2 by rfl, pow_mul]
  norm_num

private lemma mellinRaySym_three_lower_rat :
    (189 / 200 : ℝ) < mellinRaySym 3 (438 / 1000) := by
  unfold mellinRaySym mellinRayNum mellinRayDen
  have hden_pos : (0 : ℝ) < 1 - (1 / 4 : ℝ) * (4 : ℝ) ^ (-(438 / 1000 : ℝ)) :=
    mellinRayDen_pos (by norm_num)
  rw [lt_div_iff₀ hden_pos]
  have h1 := rpow_three_fourths_lower
  have h2 := rpow_three_halves_lower
  have h3 := rpow_four_neg_lower
  linarith

/-- **Certified `a = 3` Saddle Bound (`[DJ1]`, `[DK1]`)**:
`Λ_3(438 / 1000) < 95 / 100` (exact numerical saddle `Λ_3(0.43803) ≈ 0.946505 < 0.95`). -/
theorem mellinRaySym_three_saddle_lt :
    mellinRaySym 3 (438 / 1000) < 95 / 100 := by
  unfold mellinRaySym mellinRayNum mellinRayDen
  have hden_pos : (0 : ℝ) < 1 - (1 / 4 : ℝ) * (4 : ℝ) ^ (-(438 / 1000 : ℝ)) :=
    mellinRayDen_pos (by norm_num)
  rw [div_lt_iff₀ hden_pos]
  have h1 := rpow_three_fourths_upper
  have h2 := rpow_three_halves_upper
  have h3 := rpow_four_neg_upper
  linarith

/-- **Certified `a = 3` Saddle Decay Exponent Window (`[DJ1]`, `[DK1]`)**:
`46 / 1000 < -log(Λ_3(438 / 1000)) / log 3 < 55 / 1000` (`δ_∞ ≈ 0.050044`), hence `Λ_3(438 / 1000) > 3^{-1/6}`
and no uniform `3^{-δm}` ray decay holds with `δ ≥ 1/6`. -/
theorem mellinRaySym_three_exponent_bounds :
    (46 / 1000 : ℝ) < -Real.log (mellinRaySym 3 (438 / 1000)) / Real.log 3 ∧
      -Real.log (mellinRaySym 3 (438 / 1000)) / Real.log 3 < 55 / 1000 := by
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hM_pos : 0 < mellinRaySym 3 (438 / 1000) := mellinRaySym_pos (by norm_num) (by norm_num)
  have hpow_hi : (95 / 100 : ℝ) < (3 : ℝ) ^ (-(46 / 1000 : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num),
      show (3 : ℝ)⁻¹ = (1 / 3 : ℝ) by norm_num,
      show (46 / 1000 : ℝ) = ((23 : ℕ) : ℝ) / ((500 : ℕ) : ℝ) by norm_num]
    refine lt_rat_rpow_div (by norm_num) (by norm_num) (by decide) ?_
    rw [show (500 : ℕ) = 250 * 2 by rfl, pow_mul]
    norm_num
  have hpow_lo : (3 : ℝ) ^ (-(55 / 1000 : ℝ)) < (189 / 200 : ℝ) := by
    rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num),
      show (3 : ℝ)⁻¹ = (1 / 3 : ℝ) by norm_num,
      show (55 / 1000 : ℝ) = ((11 : ℕ) : ℝ) / ((200 : ℕ) : ℝ) by norm_num]
    refine rat_rpow_div_lt (by norm_num) (by norm_num) (by decide) ?_
    norm_num
  have hM_lt : mellinRaySym 3 (438 / 1000) < (3 : ℝ) ^ (-(46 / 1000 : ℝ)) :=
    lt_trans mellinRaySym_three_saddle_lt hpow_hi
  have hM_gt : (3 : ℝ) ^ (-(55 / 1000 : ℝ)) < mellinRaySym 3 (438 / 1000) :=
    lt_trans hpow_lo mellinRaySym_three_lower_rat
  have hlog_lt : Real.log (mellinRaySym 3 (438 / 1000)) < -(46 / 1000 : ℝ) * Real.log 3 := by
    have h := Real.log_lt_log hM_pos hM_lt
    rwa [Real.log_rpow (by norm_num)] at h
  have hlog_gt : -(55 / 1000 : ℝ) * Real.log 3 < Real.log (mellinRaySym 3 (438 / 1000)) := by
    have h := Real.log_lt_log (Real.rpow_pos_of_pos (by norm_num) _) hM_gt
    rwa [Real.log_rpow (by norm_num)] at h
  constructor
  · rw [lt_div_iff₀ hlog3_pos]
    linarith
  · rw [div_lt_iff₀ hlog3_pos]
    linarith

theorem mellinRaySym_three_beats_one_sixth :
    (3 : ℝ) ^ (-(1 / 6 : ℝ)) < mellinRaySym 3 (438 / 1000) := by
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hM_pos : 0 < mellinRaySym 3 (438 / 1000) := mellinRaySym_pos (by norm_num) (by norm_num)
  have hexp := mellinRaySym_three_exponent_bounds.2
  have h16 : -(1 / 6 : ℝ) * Real.log 3 < Real.log (mellinRaySym 3 (438 / 1000)) := by
    rw [div_lt_iff₀ hlog3_pos] at hexp
    linarith
  rw [← Real.log_rpow (by norm_num)] at h16
  exact (Real.log_lt_log_iff (Real.rpow_pos_of_pos (by norm_num) _) hM_pos).mp h16

/-! ### Discrete Two-Step Fourier Ray Equation at Level `m + 1` (`[DJ1]`) -/

/-- Wavelet-ray normalized Fourier coefficient `c_m(t) = ∑_x syrMeasure m x * e(-t x)`
using negative phase sign matching `[DJ1]`. -/
noncomputable def syrRayCoeff (m : ℕ) (t : ZMod (3 ^ m)) : ℂ :=
  syrCharFun m (-t)

/-- Wavelet-ray normalized Fourier transform of `aSyrDensity 3 m` on `ZMod (3^m)`. -/
noncomputable def syrDensityRayCoeff (m : ℕ) (t : ZMod (3 ^ m)) : ℂ :=
  (((3 ^ m : ℕ) : ℂ)⁻¹) * dft3 m (fun x => (aSyrDensity 3 m x : ℂ)) (-t)

/-- **Exact Two-Step Fourier Ray Equation (`[DJ1]`) on `syrRayCoeff`**:
`c_{m+1}(t) = (1/4) c_{m+1}(t/4) + (1/4) e(-t/4) c_m(π(t/4)) + (1/2) e(-t/2) c_m(π(t/2))`
identically for ALL `m : ℕ` and ALL `t : ZMod (3^(m+1))`. -/
theorem syrRayCoeff_twoStep_ray (m : ℕ) (t : ZMod (3 ^ (m + 1))) :
    let t2 : ZMod (3 ^ (m + 1)) := inv2ModThreePow (m + 1) * t
    let t4 : ZMod (3 ^ (m + 1)) := inv2ModThreePow (m + 1) ^ 2 * t
    syrRayCoeff (m + 1) t =
      (1 / 4 : ℂ) * syrRayCoeff (m + 1) t4 +
        (1 / 4 : ℂ) * e3 (m + 1) (-t4) * syrRayCoeff m (projThree m t4) +
        (1 / 2 : ℂ) * e3 (m + 1) (-t2) * syrRayCoeff m (projThree m t2) := by
  dsimp only
  unfold syrRayCoeff
  set t2 : ZMod (3 ^ (m + 1)) := inv2ModThreePow (m + 1) * t
  set t4 : ZMod (3 ^ (m + 1)) := inv2ModThreePow (m + 1) ^ 2 * t
  have ht_eq : -t = 2 * (-t2) := by
    have h2 : (2 : ZMod (3 ^ (m + 1))) * inv2ModThreePow (m + 1) = 1 :=
      two_mul_inv2ModThreePow (m + 1)
    calc
      -t = -((2 * inv2ModThreePow (m + 1)) * t) := by rw [h2, one_mul]
      _ = 2 * (-(inv2ModThreePow (m + 1) * t)) := by ring
  have ht2_eq : -t2 = 2 * (-t4) := by
    have h2 : (2 : ZMod (3 ^ (m + 1))) * inv2ModThreePow (m + 1) = 1 :=
      two_mul_inv2ModThreePow (m + 1)
    calc
      -t2 = -((2 * inv2ModThreePow (m + 1)) * (inv2ModThreePow (m + 1) * t)) := by
        rw [h2, one_mul]
      _ = 2 * (-(inv2ModThreePow (m + 1) ^ 2 * t)) := by
        rw [sq]; ring
  have hstep1 := syrCharFun_two_mul (m + 1) (-t2)
  rw [← ht_eq] at hstep1
  have hstep2 := syrCharFun_two_mul (m + 1) (-t4)
  rw [← ht2_eq] at hstep2
  have hproj2 : syrCharFun (m + 1) (3 * (-t2)) = syrCharFun m (-projThree m t2) := by
    rw [syrCharFun_three_mul, map_neg]
  have hproj4 : syrCharFun (m + 1) (3 * (-t4)) = syrCharFun m (-projThree m t4) := by
    rw [syrCharFun_three_mul, map_neg]
  rw [hstep1, hstep2, hproj2, hproj4]
  ring

private theorem zmod_three_pow_inv2_sq_mul_two (m : ℕ) :
    (4 : ZMod (3 ^ (m + 1))) * inv2ModThreePow (m + 1) ^ 2 = 1 := by
  have h2 := two_mul_inv2ModThreePow (m + 1)
  calc
    (4 : ZMod (3 ^ (m + 1))) * inv2ModThreePow (m + 1) ^ 2
        = ((2 : ZMod (3 ^ (m + 1))) * inv2ModThreePow (m + 1)) ^ 2 := by ring
    _ = 1 ^ 2 := by rw [h2]
    _ = 1 := one_pow 2

private lemma aOrder_three : aOrder 3 = 2 := by
  unfold aOrder
  rw [orderOf_eq_iff (by decide)]
  refine ⟨by decide, fun m hm0 hm2 => ?_⟩
  have hm1 : m = 1 := by omega
  subst hm1
  decide

private lemma zmod3_inv_two : (2 : ZMod 3)⁻¹ = 2 := by
  have hmul : (2 : ZMod 3) * (2 : ZMod 3)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime 2 3).mpr (by decide))
  calc
    (2 : ZMod 3)⁻¹ = 1 * (2 : ZMod 3)⁻¹ := (one_mul _).symm
    _ = ((2 : ZMod 3) * 2) * (2 : ZMod 3)⁻¹ := by rw [show (2 : ZMod 3) * 2 = 1 by decide]
    _ = 2 * ((2 : ZMod 3) * (2 : ZMod 3)⁻¹) := by ring
    _ = 2 := by rw [hmul, mul_one]

private lemma aResClass_three_zero : aResClass 3 ⟨0, by rw [aOrder_three]; decide⟩ = 2 := by
  unfold aResClass
  change ((2 : ZMod 3)⁻¹ ^ (0 + 1)).val = 2
  rw [zmod3_inv_two, zero_add, pow_one]
  decide

private lemma aResClass_three_one : aResClass 3 ⟨1, by rw [aOrder_three]; decide⟩ = 1 := by
  unfold aResClass
  change ((2 : ZMod 3)⁻¹ ^ (1 + 1)).val = 1
  rw [zmod3_inv_two]
  decide

/-- Closed-form expansion of `aBranch 3 m h y` on `ZMod (3^(m+1))`. -/
theorem aBranch_three_explicit (m : ℕ) (h : ZMod (3 ^ m) → ℝ) (y : ZMod (3 ^ (m + 1))) :
    aBranch 3 m h y =
      (if y.val % 3 = 2 then
        (3 / 2 : ℝ) * h (((2 * (y.val / 3) + 1 : ℕ) : ZMod (3 ^ m))) else 0) +
      (if y.val % 3 = 1 then
        (3 / 4 : ℝ) * h (((4 * (y.val / 3) + 1 : ℕ) : ZMod (3 ^ m))) else 0) := by
  unfold aBranch
  have hord : aOrder 3 = 2 := aOrder_three
  have hsum : ∀ f : Fin (aOrder 3) → ℝ,
      ∑ r : Fin (aOrder 3), f r =
        f ⟨0, by rw [hord]; decide⟩ + f ⟨1, by rw [hord]; decide⟩ := by
    intro f
    have heq : (Finset.univ : Finset (Fin (aOrder 3))) =
        {⟨0, by rw [hord]; decide⟩, ⟨1, by rw [hord]; decide⟩} := by
      ext ⟨r, hr⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
        true_iff]
      omega
    rw [heq, Finset.sum_pair (by intro h; have := congrArg Fin.val h; norm_num at this)]
  rw [hsum]
  have hc0 : aResClass 3 ⟨0, by rw [hord]; decide⟩ = 2 := aResClass_three_zero
  have hc1 : aResClass 3 ⟨1, by rw [hord]; decide⟩ = 1 := aResClass_three_one
  have hp0 : aPreBranch 3 m ⟨0, by rw [hord]; decide⟩ y =
      ((2 * (y.val / 3) + 1 : ℕ) : ZMod (3 ^ m)) := by
    unfold aPreBranch
    rw [hc0]
    norm_num
  have hp1 : aPreBranch 3 m ⟨1, by rw [hord]; decide⟩ y =
      ((4 * (y.val / 3) + 1 : ℕ) : ZMod (3 ^ m)) := by
    unfold aPreBranch
    rw [hc1]
    norm_num
  rw [hc0, hc1, hp0, hp1]
  simp only
  have hw0 : ((3 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (0 + 1) = 3 / 2 := by norm_num
  have hw1 : ((3 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (1 + 1) = 3 / 4 := by norm_num
  rw [hw0, hw1]

/-- **Exact Two-Step Fourier Ray Equation (`[DJ1]`) on `aSyrDensity 3`**:
the normalized DFT `syrDensityRayCoeff (m + 1) t` satisfies the identical
two-step wavelet-ray functional equation on `ZMod (3^(m+1))`. -/
theorem syrDensityRayCoeff_twoStep_ray (m : ℕ) (t : ZMod (3 ^ (m + 1))) :
    let t2 : ZMod (3 ^ (m + 1)) := inv2ModThreePow (m + 1) * t
    let t4 : ZMod (3 ^ (m + 1)) := inv2ModThreePow (m + 1) ^ 2 * t
    syrDensityRayCoeff (m + 1) t =
      (1 / 4 : ℂ) * syrDensityRayCoeff (m + 1) t4 +
        (1 / 4 : ℂ) * e3 (m + 1) (-t4) * syrDensityRayCoeff m (projThree m t4) +
        (1 / 2 : ℂ) * e3 (m + 1) (-t2) * syrDensityRayCoeff m (projThree m t2) := by
  dsimp only
  set t2 : ZMod (3 ^ (m + 1)) := inv2ModThreePow (m + 1) * t
  set t4 : ZMod (3 ^ (m + 1)) := inv2ModThreePow (m + 1) ^ 2 * t
  have haOdd3 : Odd 3 := ⟨1, rfl⟩
  have hfeq : ∀ y : ZMod (3 ^ (m + 1)),
      aSyrDensity 3 (m + 1) y =
        (1 / 4 : ℝ) * aSyrDensity 3 (m + 1) (4 * y) +
          aBranch 3 m (aSyrDensity 3 m) y := by
    intro y
    change aSyrStep 3 m (aSyrDensity 3 m) y = _
    have h := aSyrStep_functional_eq (by decide) haOdd3 m (aSyrDensity 3 m) y
    rw [aOrder_three] at h
    have h14 : (2 : ℝ)⁻¹ ^ 2 = (1 / 4 : ℝ) := by norm_num
    have h4 : (2 : ZMod (3 ^ (m + 1))) ^ 2 = 4 := by norm_num
    rwa [h14, h4] at h
  -- Rewrite `syrDensityRayCoeff (m + 1) t` using `hfeq`.
  have hsplit :
      syrDensityRayCoeff (m + 1) t =
        (1 / 4 : ℂ) * (((3 ^ (m + 1) : ℕ) : ℂ)⁻¹ *
          ∑ y : ZMod (3 ^ (m + 1)),
            (aSyrDensity 3 (m + 1) (4 * y) : ℂ) * e3 (m + 1) (-t * y)) +
        ((3 ^ (m + 1) : ℕ) : ℂ)⁻¹ *
          ∑ y : ZMod (3 ^ (m + 1)),
            (aBranch 3 m (aSyrDensity 3 m) y : ℂ) * e3 (m + 1) (-t * y) := by
    unfold syrDensityRayCoeff dft3
    have hsum :
        ∑ y : ZMod (3 ^ (m + 1)),
            (aSyrDensity 3 (m + 1) y : ℂ) * e3 (m + 1) (-t * y) =
          (1 / 4 : ℂ) * ∑ y : ZMod (3 ^ (m + 1)),
              (aSyrDensity 3 (m + 1) (4 * y) : ℂ) * e3 (m + 1) (-t * y) +
            ∑ y : ZMod (3 ^ (m + 1)),
              (aBranch 3 m (aSyrDensity 3 m) y : ℂ) * e3 (m + 1) (-t * y) := by
      have hterm : ∀ y : ZMod (3 ^ (m + 1)),
          (aSyrDensity 3 (m + 1) y : ℂ) * e3 (m + 1) (-t * y) =
            (1 / 4 : ℂ) * ((aSyrDensity 3 (m + 1) (4 * y) : ℂ) * e3 (m + 1) (-t * y)) +
              (aBranch 3 m (aSyrDensity 3 m) y : ℂ) * e3 (m + 1) (-t * y) := by
        intro y
        have hy := congrArg (fun r : ℝ => (r : ℂ)) (hfeq y)
        push_cast at hy
        rw [hy]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum, mul_add]
    ring
  -- Term 1: shift `y' = 4 * y` (`y = inv2^2 * y'`).
  have hshift4 :
      (((3 ^ (m + 1) : ℕ) : ℂ)⁻¹ *
        ∑ y : ZMod (3 ^ (m + 1)),
          (aSyrDensity 3 (m + 1) (4 * y) : ℂ) * e3 (m + 1) (-t * y)) =
        syrDensityRayCoeff (m + 1) t4 := by
    have hinv := zmod_three_pow_inv2_sq_mul_two m
    let e4 : ZMod (3 ^ (m + 1)) ≃ ZMod (3 ^ (m + 1)) :=
      { toFun := fun y => 4 * y
        invFun := fun y => inv2ModThreePow (m + 1) ^ 2 * y
        left_inv := fun y => by dsimp only; rw [← mul_assoc, mul_comm _ 4, hinv, one_mul]
        right_inv := fun y => by dsimp only; rw [← mul_assoc, hinv, one_mul] }
    unfold syrDensityRayCoeff dft3
    congr 1
    rw [← Equiv.sum_comp e4 (fun y' => (aSyrDensity 3 (m + 1) y' : ℂ) * e3 (m + 1) (-t4 * y'))]
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only [e4, Equiv.coe_fn_mk, t4]
    have harg : -(inv2ModThreePow (m + 1) ^ 2 * t) * (4 * y) = -t * y := by
      calc
        -(inv2ModThreePow (m + 1) ^ 2 * t) * (4 * y)
            = -(((4 : ZMod (3 ^ (m + 1))) * inv2ModThreePow (m + 1) ^ 2) * (t * y)) := by ring
        _ = -t * y := by rw [hinv, one_mul]; ring
    rw [harg]
  -- Term 2: evaluate `aBranch 3 m` over `ZMod (3^(m+1))` by `q ↦ 3q + r` decomposition.
  let embed3 : ZMod (3 ^ m) → Fin 3 → ZMod (3 ^ (m + 1)) :=
    fun q r => ((3 * q.val + r.val : ℕ) : ZMod (3 ^ (m + 1)))
  have hembed_lt : ∀ (q : ZMod (3 ^ m)) (r : Fin 3), 3 * q.val + r.val < 3 ^ (m + 1) := by
    intro q r
    have hq := ZMod.val_lt q
    have hr := r.isLt
    rw [pow_succ']
    omega
  have hembed_val : ∀ (q : ZMod (3 ^ m)) (r : Fin 3), (embed3 q r).val = 3 * q.val + r.val :=
    fun q r => ZMod.val_natCast_of_lt (hembed_lt q r)
  let he3_eqv : ZMod (3 ^ m) × Fin 3 ≃ ZMod (3 ^ (m + 1)) :=
    { toFun := fun qr => embed3 qr.1 qr.2
      invFun := fun y => (((y.val / 3 : ℕ) : ZMod (3 ^ m)), ⟨y.val % 3, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun ⟨q, r⟩ => by
        ext
        · dsimp only
          rw [hembed_val q r]
          rw [show (3 * q.val + r.val) / 3 = q.val by omega, ZMod.natCast_zmod_val]
        · dsimp only
          rw [hembed_val q r]
          omega
      right_inv := fun y => by
        apply ZMod.val_injective (3 ^ (m + 1))
        have hdiv : y.val / 3 < 3 ^ m := by
          have hy : y.val < 3 * 3 ^ m := by simpa only [pow_succ'] using ZMod.val_lt y
          omega
        dsimp only
        rw [hembed_val]
        simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv]
        omega }
  have hbranch_sum :
      (((3 ^ (m + 1) : ℕ) : ℂ)⁻¹ *
        ∑ y : ZMod (3 ^ (m + 1)),
          (aBranch 3 m (aSyrDensity 3 m) y : ℂ) * e3 (m + 1) (-t * y)) =
        (1 / 4 : ℂ) * e3 (m + 1) (-t4) * syrDensityRayCoeff m (projThree m t4) +
        (1 / 2 : ℂ) * e3 (m + 1) (-t2) * syrDensityRayCoeff m (projThree m t2) := by
    rw [← Equiv.sum_comp he3_eqv
      (fun y => (aBranch 3 m (aSyrDensity 3 m) y : ℂ) * e3 (m + 1) (-t * y))]
    rw [Fintype.sum_prod_type_right]
    have hinner : ∀ q : ZMod (3 ^ m), ∀ r : Fin 3,
        (he3_eqv (q, r)).val % 3 = r.val ∧ (he3_eqv (q, r)).val / 3 = q.val := by
      intro q r
      change (embed3 q r).val % 3 = r.val ∧ (embed3 q r).val / 3 = q.val
      rw [hembed_val q r]
      omega
    have hr_split : ∀ r : Fin 3,
        (∑ q : ZMod (3 ^ m),
          (aBranch 3 m (aSyrDensity 3 m) (he3_eqv (q, r)) : ℂ) *
            e3 (m + 1) (-t * he3_eqv (q, r))) =
        if r.val = 2 then
          (3 / 2 : ℂ) * e3 (m + 1) (-t2) *
            ∑ x : ZMod (3 ^ m), (aSyrDensity 3 m x : ℂ) * e3 m (-projThree m t2 * x)
        else if r.val = 1 then
          (3 / 4 : ℂ) * e3 (m + 1) (-t4) *
            ∑ x : ZMod (3 ^ m), (aSyrDensity 3 m x : ℂ) * e3 m (-projThree m t4 * x)
        else 0 := by
      intro r
      rcases r with ⟨rv, hrv⟩
      interval_cases rv
      · simp only [show (0 : ℕ) ≠ 2 by decide, ↓reduceIte, show (0 : ℕ) ≠ 1 by decide]
        apply Finset.sum_eq_zero; intro q _
        have hqr := (hinner q ⟨0, hrv⟩).1
        rw [aBranch_three_explicit, hqr]
        simp
      · simp only [show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]
        let e_q4 : ZMod (3 ^ m) ≃ ZMod (3 ^ m) :=
          { toFun := fun q => 4 * q + 1
            invFun := fun x => inv2ModThreePow m ^ 2 * (x - 1)
            left_inv := fun q => by
              dsimp only
              have h2 := two_mul_inv2ModThreePow m
              calc
                inv2ModThreePow m ^ 2 * (4 * q + 1 - 1)
                    = ((2 : ZMod (3 ^ m)) * inv2ModThreePow m) ^ 2 * q := by ring
                _ = 1 ^ 2 * q := by rw [h2]
                _ = q := by ring
            right_inv := fun x => by
              dsimp only
              have h2 := two_mul_inv2ModThreePow m
              calc
                4 * (inv2ModThreePow m ^ 2 * (x - 1)) + 1
                    = ((2 : ZMod (3 ^ m)) * inv2ModThreePow m) ^ 2 * (x - 1) + 1 := by ring
                _ = 1 ^ 2 * (x - 1) + 1 := by rw [h2]
                _ = x := by ring }
        rw [← Equiv.sum_comp e_q4
          (fun x => (aSyrDensity 3 m x : ℂ) * e3 m (-projThree m t4 * x))]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        have hqr := hinner q ⟨1, hrv⟩
        rw [aBranch_three_explicit, hqr.1, hqr.2]
        simp only [show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, zero_add]
        have hcast_x : ((4 * q.val + 1 : ℕ) : ZMod (3 ^ m)) = e_q4 q := by
          dsimp only [e_q4]
          push_cast
          simp
        rw [hcast_x]
        have hinv := zmod_three_pow_inv2_sq_mul_two m
        have hy_eq : he3_eqv (q, ⟨1, hrv⟩) =
            inv2ModThreePow (m + 1) ^ 2 * (3 * (((4 * q.val + 1 : ℕ) : ZMod (3 ^ (m + 1)))) + 1) := by
          change embed3 q ⟨1, hrv⟩ = _
          unfold embed3
          have h41' : (3 * (((4 * q.val + 1 : ℕ) : ZMod (3 ^ (m + 1)))) + 1) =
              4 * ((3 * q.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) := by
            push_cast; ring
          rw [h41', ← mul_assoc, mul_comm (inv2ModThreePow (m + 1) ^ 2) 4, hinv, one_mul]
        have he3_eq : e3 (m + 1) (-t * he3_eqv (q, ⟨1, hrv⟩)) =
            e3 (m + 1) (-t4) * e3 m (-projThree m t4 * e_q4 q) := by
          rw [hy_eq]
          have harg : -t * (inv2ModThreePow (m + 1) ^ 2 *
              (3 * ((4 * q.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) + 1)) =
              -t4 + 3 * (-t4 * ((4 * q.val + 1 : ℕ) : ZMod (3 ^ (m + 1)))) := by
            dsimp only [t4]; ring
          rw [harg, e3_add, e3_three_mul, map_mul, map_neg, map_natCast]
          congr 2
          dsimp only [e_q4]
          push_cast
          simp
        rw [he3_eq]
        push_cast
        ring
      · simp only [↓reduceIte]
        let e_q2 : ZMod (3 ^ m) ≃ ZMod (3 ^ m) :=
          { toFun := fun q => 2 * q + 1
            invFun := fun x => inv2ModThreePow m * (x - 1)
            left_inv := fun q => by
              dsimp only
              have h2 := two_mul_inv2ModThreePow m
              calc
                inv2ModThreePow m * (2 * q + 1 - 1)
                    = ((2 : ZMod (3 ^ m)) * inv2ModThreePow m) * q := by ring
                _ = 1 * q := by rw [h2]
                _ = q := one_mul q
            right_inv := fun x => by
              dsimp only
              have h2 := two_mul_inv2ModThreePow m
              calc
                2 * (inv2ModThreePow m * (x - 1)) + 1
                    = ((2 : ZMod (3 ^ m)) * inv2ModThreePow m) * (x - 1) + 1 := by ring
                _ = 1 * (x - 1) + 1 := by rw [h2]
                _ = x := by ring }
        rw [← Equiv.sum_comp e_q2
          (fun x => (aSyrDensity 3 m x : ℂ) * e3 m (-projThree m t2 * x))]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        have hqr := hinner q ⟨2, hrv⟩
        rw [aBranch_three_explicit, hqr.1, hqr.2]
        simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, add_zero]
        have hcast_x : ((2 * q.val + 1 : ℕ) : ZMod (3 ^ m)) = e_q2 q := by
          dsimp only [e_q2]
          push_cast
          simp
        rw [hcast_x]
        have h2 := two_mul_inv2ModThreePow (m + 1)
        have hy_eq : he3_eqv (q, ⟨2, hrv⟩) =
            inv2ModThreePow (m + 1) * (3 * (((2 * q.val + 1 : ℕ) : ZMod (3 ^ (m + 1)))) + 1) := by
          change embed3 q ⟨2, hrv⟩ = _
          unfold embed3
          have h21' : (3 * (((2 * q.val + 1 : ℕ) : ZMod (3 ^ (m + 1)))) + 1) =
              2 * ((3 * q.val + 2 : ℕ) : ZMod (3 ^ (m + 1))) := by
            push_cast; ring
          rw [h21', ← mul_assoc, mul_comm (inv2ModThreePow (m + 1)) 2, h2, one_mul]
        have he3_eq : e3 (m + 1) (-t * he3_eqv (q, ⟨2, hrv⟩)) =
            e3 (m + 1) (-t2) * e3 m (-projThree m t2 * e_q2 q) := by
          rw [hy_eq]
          have harg : -t * (inv2ModThreePow (m + 1) *
              (3 * ((2 * q.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) + 1)) =
              -t2 + 3 * (-t2 * ((2 * q.val + 1 : ℕ) : ZMod (3 ^ (m + 1)))) := by
            dsimp only [t2]; ring
          rw [harg, e3_add, e3_three_mul, map_mul, map_neg, map_natCast]
          congr 2
          dsimp only [e_q2]
          push_cast
          simp
        rw [he3_eq]
        push_cast
        ring
    rw [Fin.sum_univ_three]
    have s0 : ∑ q : ZMod (3 ^ m),
        (aBranch 3 m (aSyrDensity 3 m) (he3_eqv (q, 0)) : ℂ) *
          e3 (m + 1) (-t * he3_eqv (q, 0)) = 0 := by
      simpa using hr_split 0
    have s1 : ∑ q : ZMod (3 ^ m),
        (aBranch 3 m (aSyrDensity 3 m) (he3_eqv (q, 1)) : ℂ) *
          e3 (m + 1) (-t * he3_eqv (q, 1)) =
        (3 / 4 : ℂ) * e3 (m + 1) (-t4) *
          ∑ x : ZMod (3 ^ m), (aSyrDensity 3 m x : ℂ) * e3 m (-projThree m t4 * x) := by
      simpa using hr_split 1
    have s2 : ∑ q : ZMod (3 ^ m),
        (aBranch 3 m (aSyrDensity 3 m) (he3_eqv (q, 2)) : ℂ) *
          e3 (m + 1) (-t * he3_eqv (q, 2)) =
        (3 / 2 : ℂ) * e3 (m + 1) (-t2) *
          ∑ x : ZMod (3 ^ m), (aSyrDensity 3 m x : ℂ) * e3 m (-projThree m t2 * x) := by
      simpa using hr_split 2
    rw [s0, s1, s2, zero_add]
    have h3m_ne : ((3 ^ m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    have hpow_c : ((3 ^ (m + 1) : ℕ) : ℂ) = 3 * ((3 ^ m : ℕ) : ℂ) := by
      push_cast; rw [pow_succ']
    unfold syrDensityRayCoeff dft3
    rw [hpow_c]
    field_simp [h3m_ne]
  rw [hsplit, hshift4, hbranch_sum]
  ring

end MellinWaveletRay

/-!
===============================================================================
PART 2: EXACT `a`-ADIC MARTINGALE PROJECTION (`projModPow`), PARSEVAL
        ORTHOGONALITY (`‖h_m - 1‖_2^2 = ∑ ‖Δ_k‖_2^2`), & RÉNYI UNCERTAINTY
===============================================================================
-/

section MartingaleParsevalAndRenyi

/-- Canonical projection `ZMod (a ^ (m + 1)) →+* ZMod (a ^ m)` for arbitrary base `a : ℕ`. -/
def projModPow (a m : ℕ) : ZMod (a ^ (m + 1)) →+* ZMod (a ^ m) :=
  ZMod.castHom (Nat.pow_dvd_pow a (Nat.le_succ m)) (ZMod (a ^ m))

@[simp]
theorem projModPow_three (m : ℕ) : projModPow 3 m = projThree m := rfl

/-- Exact Haar fiber of `x : ZMod (a ^ m)` inside `ZMod (a ^ (m + 1))`. -/
def projFiber (a m : ℕ) [NeZero a] (x : ZMod (a ^ m)) : Finset (ZMod (a ^ (m + 1))) :=
  Finset.univ.filter (fun y : ZMod (a ^ (m + 1)) => projModPow a m y = x)

@[simp]
theorem mem_projFiber {a m : ℕ} [NeZero a] {x : ZMod (a ^ m)} {y : ZMod (a ^ (m + 1))} :
    y ∈ projFiber a m x ↔ projModPow a m y = x := by
  simp [projFiber]

private lemma val_add_mul_pow_lt {v k a m : ℕ} (hv : v < a ^ (m + 1)) (hk : k < a) :
    v + k * a ^ (m + 1) < a ^ (m + 2) := by
  have hp : a ^ (m + 2) = a ^ (m + 1) * a := pow_succ a (m + 1)
  nlinarith

private lemma val_add_mul_pow_mod (v k a m : ℕ) :
    (v + k * a ^ (m + 1)) % a = v % a := by
  rw [pow_succ, ← mul_assoc, Nat.add_mul_mod_self_right]

private lemma val_add_mul_pow_div (v k a m : ℕ) (ha : 0 < a) :
    (v + k * a ^ (m + 1)) / a = v / a + k * a ^ m := by
  rw [pow_succ, ← mul_assoc, Nat.add_mul_div_right _ _ ha]

/-- Bijection between `ZMod (a ^ m) × Fin a` and `ZMod (a ^ (m + 1))` realizing the Haar fiber
`projFiber a m x` as `{x.val + k.val * a ^ m | k : Fin a}`. -/
def fiberLiftEquiv (a m : ℕ) [NeZero a] :
    ZMod (a ^ m) × Fin a ≃ ZMod (a ^ (m + 1)) :=
  { toFun := fun xk => ((xk.1.val + xk.2.val * a ^ m : ℕ) : ZMod (a ^ (m + 1)))
    invFun := fun y => (((y.val % a ^ m : ℕ) : ZMod (a ^ m)),
      ⟨y.val / a ^ m, by
        have hy : y.val < a ^ m * a := by simpa only [pow_succ] using ZMod.val_lt y
        exact Nat.div_lt_of_lt_mul hy⟩)
    left_inv := fun ⟨x, k⟩ => by
      have ha : 0 < a := NeZero.pos a
      have hlt : x.val + k.val * a ^ m < a ^ (m + 1) := by
        have hx := ZMod.val_lt x
        have hk := k.isLt
        have hp : a ^ (m + 1) = a ^ m * a := pow_succ a m
        nlinarith
      have hval : ((x.val + k.val * a ^ m : ℕ) : ZMod (a ^ (m + 1))).val = x.val + k.val * a ^ m :=
        ZMod.val_natCast_of_lt hlt
      ext
      · dsimp only
        rw [hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (ZMod.val_lt x),
          ZMod.natCast_zmod_val]
      · dsimp only
        rw [hval, Nat.add_mul_div_right _ _ (Nat.pow_pos ha),
          Nat.div_eq_of_lt (ZMod.val_lt x), zero_add]
    right_inv := fun y => by
      have ha : 0 < a := NeZero.pos a
      apply ZMod.val_injective (a ^ (m + 1))
      have hmod_lt : y.val % a ^ m < a ^ m := Nat.mod_lt _ (Nat.pow_pos ha)
      have hcast_mod : (((y.val % a ^ m : ℕ) : ZMod (a ^ m))).val = y.val % a ^ m :=
        ZMod.val_natCast_of_lt hmod_lt
      dsimp only
      rw [hcast_mod]
      have hdiv_add : y.val % a ^ m + (y.val / a ^ m) * a ^ m = y.val := by
        have := Nat.div_add_mod y.val (a ^ m)
        linarith [mul_comm (y.val / a ^ m) (a ^ m)]
      rw [hdiv_add, ZMod.natCast_zmod_val] }

private lemma projModPow_fiberLiftEquiv {a m : ℕ} [NeZero a] (x : ZMod (a ^ m)) (k : Fin a) :
    projModPow a m (fiberLiftEquiv a m (x, k)) = x := by
  change (ZMod.castHom (Nat.pow_dvd_pow a (Nat.le_succ m)) (ZMod (a ^ m)))
    ((x.val + k.val * a ^ m : ℕ) : ZMod (a ^ (m + 1))) = x
  rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_self,
    mul_zero, add_zero]

private lemma projFiber_eq_image {a m : ℕ} [NeZero a] (x : ZMod (a ^ m)) :
    projFiber a m x = (Finset.univ : Finset (Fin a)).image (fun k => fiberLiftEquiv a m (x, k)) := by
  ext y
  simp only [mem_projFiber, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hy
    refine ⟨(fiberLiftEquiv a m).symm y |>.2, ?_⟩
    have hinv : fiberLiftEquiv a m ((fiberLiftEquiv a m).symm y) = y :=
      Equiv.apply_symm_apply _ y
    have h1 : ((fiberLiftEquiv a m).symm y).1 = x := by
      have hp := congrArg (projModPow a m) hinv
      rw [projModPow_fiberLiftEquiv, hy] at hp
      exact hp
    have hpair : (((fiberLiftEquiv a m).symm y).1, ((fiberLiftEquiv a m).symm y).2) =
        (fiberLiftEquiv a m).symm y := rfl
    calc
      fiberLiftEquiv a m (x, ((fiberLiftEquiv a m).symm y).2)
          = fiberLiftEquiv a m ((fiberLiftEquiv a m).symm y) := by rw [← h1]
      _ = y := hinv
  · rintro ⟨k, rfl⟩
    exact projModPow_fiberLiftEquiv x k

theorem projFiber_card {a m : ℕ} [NeZero a] (x : ZMod (a ^ m)) :
    (projFiber a m x).card = a := by
  rw [projFiber_eq_image x, Finset.card_image_of_injective]
  · simp
  · intro k₁ k₂ hk
    have h := congrArg (fun z => ((fiberLiftEquiv a m).symm z).2) hk
    simpa only [Equiv.symm_apply_apply] using h

theorem sum_projFiber {a m : ℕ} [NeZero a] (x : ZMod (a ^ m)) (g : ZMod (a ^ (m + 1)) → ℝ) :
    ∑ y ∈ projFiber a m x, g y = ∑ k : Fin a, g (fiberLiftEquiv a m (x, k)) := by
  rw [projFiber_eq_image x, Finset.sum_image]
  intro k₁ _ k₂ _ hk
  have h := congrArg (fun z => ((fiberLiftEquiv a m).symm z).2) hk
  simpa only [Equiv.symm_apply_apply] using h

theorem sum_univ_eq_sum_projFiber {a m : ℕ} [NeZero a] (g : ZMod (a ^ (m + 1)) → ℝ) :
    ∑ y : ZMod (a ^ (m + 1)), g y = ∑ x : ZMod (a ^ m), ∑ y ∈ projFiber a m x, g y := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod (a ^ m))))
    (g := projModPow a m) (fun _ _ => Finset.mem_univ _)]
  rfl

private theorem aBranch_proj_fiber_avg {a : ℕ} [NeZero a] (ha3 : 3 ≤ a) (haOdd : Odd a) (m : ℕ)
    (h : ZMod (a ^ (m + 1)) → ℝ) (h0 : ZMod (a ^ m) → ℝ)
    (hh : ∀ x0 : ZMod (a ^ m),
      (a : ℝ)⁻¹ * ∑ z ∈ projFiber a m x0, h z = h0 x0)
    (x : ZMod (a ^ (m + 1))) :
    (a : ℝ)⁻¹ * ∑ y ∈ projFiber a (m + 1) x, aBranch a (m + 1) h y =
      aBranch a m h0 x := by
  have ha_pos : 0 < a := by omega
  have ha_ne : (a : ℝ) ≠ 0 := by positivity
  rw [sum_projFiber x]
  have hy_val : ∀ k : Fin a,
      (fiberLiftEquiv a (m + 1) (x, k)).val = x.val + k.val * a ^ (m + 1) := by
    intro k
    have hlt := val_add_mul_pow_lt (ZMod.val_lt x) k.isLt
    change ((x.val + k.val * a ^ (m + 1) : ℕ) : ZMod (a ^ (m + 2))).val = _
    exact ZMod.val_natCast_of_lt hlt
  have hy_mod : ∀ k : Fin a,
      (fiberLiftEquiv a (m + 1) (x, k)).val % a = x.val % a := by
    intro k
    rw [hy_val k]
    exact val_add_mul_pow_mod x.val k.val a m
  have hy_div : ∀ k : Fin a,
      (fiberLiftEquiv a (m + 1) (x, k)).val / a = x.val / a + k.val * a ^ m := by
    intro k
    rw [hy_val k]
    exact val_add_mul_pow_div x.val k.val a m ha_pos
  have hswap :
      (∑ k : Fin a, aBranch a (m + 1) h (fiberLiftEquiv a (m + 1) (x, k))) =
        ∑ r : Fin (aOrder a),
          if x.val % a = aResClass a r then
            (a : ℝ) * (2 : ℝ)⁻¹ ^ (r.val + 1) *
              ∑ k : Fin a,
                h (aPreBranch a (m + 1) r (fiberLiftEquiv a (m + 1) (x, k)))
          else 0 := by
    conv_lhs =>
      arg 2; ext k
      unfold aBranch
      rw [hy_mod k]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with hcond
    · rw [← Finset.mul_sum]
    · simp
  rw [hswap, Finset.mul_sum]
  unfold aBranch
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs with hcond
  · have hstep :
        (a : ℝ)⁻¹ *
          ((a : ℝ) * (2 : ℝ)⁻¹ ^ (r.val + 1) *
            ∑ k : Fin a, h (aPreBranch a (m + 1) r (fiberLiftEquiv a (m + 1) (x, k)))) =
          (2 : ℝ)⁻¹ ^ (r.val + 1) *
            ∑ k : Fin a, h (aPreBranch a (m + 1) r (fiberLiftEquiv a (m + 1) (x, k))) := by
      field_simp [ha_ne]
    rw [hstep]
    have hpre : ∀ k : Fin a,
        aPreBranch a (m + 1) r (fiberLiftEquiv a (m + 1) (x, k)) =
          fiberLiftEquiv a m
            (aPreBranch a m r x,
              ⟨((2 ^ (r.val + 1) * k.val +
                (2 ^ (r.val + 1) * (x.val / a) + (2 ^ (r.val + 1) * aResClass a r - 1) / a) /
                  a ^ m) % a), Nat.mod_lt _ ha_pos⟩) := by
      intro k
      unfold aPreBranch
      rw [hy_div k]
      set q0 : ℕ := 2 ^ (r.val + 1) * (x.val / a) + (2 ^ (r.val + 1) * aResClass a r - 1) / a
      let s0 : ℕ := q0 / a ^ m
      let k' : ℕ := (2 ^ (r.val + 1) * k.val + s0) % a
      have hcast_lhs : (((2 ^ (r.val + 1) * (x.val / a + k.val * a ^ m) +
          (2 ^ (r.val + 1) * aResClass a r - 1) / a : ℕ) : ZMod (a ^ (m + 1)))) =
          ((q0 + 2 ^ (r.val + 1) * k.val * a ^ m : ℕ) : ZMod (a ^ (m + 1))) := by
        congr 1; dsimp only [q0]; ring
      rw [hcast_lhs]
      change ((q0 + 2 ^ (r.val + 1) * k.val * a ^ m : ℕ) : ZMod (a ^ (m + 1))) =
        ((((q0 : ℕ) : ZMod (a ^ m)).val + k' * a ^ m : ℕ) : ZMod (a ^ (m + 1)))
      have hq0_val : ((q0 : ℕ) : ZMod (a ^ m)).val = q0 % a ^ m := by rw [ZMod.val_natCast]
      rw [hq0_val]
      have hq0_decomp : q0 = s0 * a ^ m + q0 % a ^ m := by
        have hm := Nat.div_add_mod q0 (a ^ m)
        dsimp only [s0]
        linarith [mul_comm (a ^ m) (q0 / a ^ m)]
      have hk_decomp : 2 ^ (r.val + 1) * k.val + s0 =
          ((2 ^ (r.val + 1) * k.val + s0) / a) * a + k' := by
        have hm := Nat.div_add_mod (2 ^ (r.val + 1) * k.val + s0) a
        dsimp only [k']
        linarith [mul_comm a ((2 ^ (r.val + 1) * k.val + s0) / a)]
      have hp_a : a * a ^ m = a ^ (m + 1) := (pow_succ' a m).symm
      have hnat_eq : q0 + 2 ^ (r.val + 1) * k.val * a ^ m =
          (q0 % a ^ m + k' * a ^ m) +
            ((2 ^ (r.val + 1) * k.val + s0) / a) * a ^ (m + 1) := by
        calc
          q0 + 2 ^ (r.val + 1) * k.val * a ^ m
              = (q0 % a ^ m + s0 * a ^ m) + 2 ^ (r.val + 1) * k.val * a ^ m := by
                linarith [hq0_decomp]
          _ = q0 % a ^ m + (2 ^ (r.val + 1) * k.val + s0) * a ^ m := by ring
          _ = q0 % a ^ m + (((2 ^ (r.val + 1) * k.val + s0) / a) * a + k') * a ^ m := by
                rw [← hk_decomp]
          _ = (q0 % a ^ m + k' * a ^ m) +
                ((2 ^ (r.val + 1) * k.val + s0) / a) * (a * a ^ m) := by ring
          _ = (q0 % a ^ m + k' * a ^ m) +
                ((2 ^ (r.val + 1) * k.val + s0) / a) * a ^ (m + 1) := by
                rw [hp_a]
      rw [hnat_eq, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
    set s0 : ℕ :=
      (2 ^ (r.val + 1) * (x.val / a) + (2 ^ (r.val + 1) * aResClass a r - 1) / a) / a ^ m
    have hcop2 : Nat.Coprime (2 ^ (r.val + 1)) a := by
      refine Nat.Coprime.pow_left _ ?_
      rcases haOdd with ⟨j, rfl⟩
      exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have hunit2 : IsUnit ((2 ^ (r.val + 1) : ℕ) : ZMod a) :=
      (ZMod.isUnit_iff_coprime _ a).mpr hcop2
    let u2 : (ZMod a)ˣ := hunit2.unit
    have hu2_val : ((u2 : ZMod a)) = (2 : ZMod a) ^ (r.val + 1) := by
      convert hunit2.unit_spec
      push_cast
      rfl
    let permFin : Fin a ≃ Fin a :=
      { toFun := fun k => ⟨(2 ^ (r.val + 1) * k.val + s0) % a, Nat.mod_lt _ ha_pos⟩
        invFun := fun k =>
          ⟨((u2⁻¹ * (((k.val : ZMod a) - (s0 : ZMod a))))).val, ZMod.val_lt _⟩
        left_inv := fun k => by
          ext
          dsimp only
          have hk_cast : ((((2 ^ (r.val + 1) * k.val + s0) % a : ℕ) : ZMod a)) =
              (u2 : ZMod a) * (k.val : ZMod a) + (s0 : ZMod a) := by
            rw [ZMod.natCast_mod]
            push_cast
            rw [hu2_val]
          rw [hk_cast, add_sub_cancel_right, ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
            Units.val_one, one_mul, ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt]
        right_inv := fun k => by
          ext
          dsimp only
          have hval_cast :
              (((((u2⁻¹ * ((k.val : ZMod a) - (s0 : ZMod a))).val : ℕ)) : ZMod a)) =
                ((u2⁻¹ : (ZMod a)ˣ) : ZMod a) * ((k.val : ZMod a) - (s0 : ZMod a)) :=
            ZMod.natCast_zmod_val _
          have hcast_lhs :
              ((2 ^ (r.val + 1) * ((u2⁻¹ * ((k.val : ZMod a) - (s0 : ZMod a))).val) + s0 : ℕ) :
                ZMod a) = (k.val : ZMod a) := by
            push_cast
            rw [← hu2_val, hval_cast, ← mul_assoc, ← Units.val_mul, mul_inv_cancel,
              Units.val_one, one_mul, sub_add_cancel]
          have hval := congrArg ZMod.val hcast_lhs
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt] at hval
          exact hval }
    have hsum_k :
        (∑ k : Fin a, h (aPreBranch a (m + 1) r (fiberLiftEquiv a (m + 1) (x, k)))) =
          ∑ k' : Fin a, h (fiberLiftEquiv a m (aPreBranch a m r x, k')) := by
      have hrewrite :
          (∑ k : Fin a, h (aPreBranch a (m + 1) r (fiberLiftEquiv a (m + 1) (x, k)))) =
            ∑ k : Fin a, h (fiberLiftEquiv a m (aPreBranch a m r x, permFin k)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hpre k]
        rfl
      rw [hrewrite]
      exact Equiv.sum_comp permFin (fun k' => h (fiberLiftEquiv a m (aPreBranch a m r x, k')))
    rw [hsum_k, ← sum_projFiber (aPreBranch a m r x) h]
    have hhh := hh (aPreBranch a m r x)
    have hsum_eq : ∑ z ∈ projFiber a m (aPreBranch a m r x), h z = (a : ℝ) * h0 (aPreBranch a m r x) := by
      calc
        ∑ z ∈ projFiber a m (aPreBranch a m r x), h z
            = (a : ℝ) * ((a : ℝ)⁻¹ * ∑ z ∈ projFiber a m (aPreBranch a m r x), h z) := by
              field_simp [ha_ne]
        _ = (a : ℝ) * h0 (aPreBranch a m r x) := by rw [hhh]
    rw [hsum_eq]
    field_simp [ha_ne]
  · ring

/-- **Exact `a`-Adic Martingale Projection Theorem (`aSyrDensity_proj_eq`)**:
For EVERY odd `a ≥ 3`, EVERY `m : ℕ`, and EVERY residue `x : ZMod (a ^ m)`, the conditional
Haar average of `aSyrDensity a (m + 1)` over the fiber `{y : projModPow a m y = x}` equals
`aSyrDensity a m x` identically! -/
theorem aSyrDensity_proj_eq {a : ℕ} [NeZero a] (ha3 : 3 ≤ a) (haOdd : Odd a) :
    ∀ (m : ℕ) (x : ZMod (a ^ m)),
      (a : ℝ)⁻¹ * ∑ y ∈ projFiber a m x, aSyrDensity a (m + 1) y = aSyrDensity a m x := by
  intro m
  induction m with
  | zero =>
    intro x
    have hfib : projFiber a 0 x = Finset.univ := by
      ext y
      simp only [mem_projFiber, Finset.mem_univ, iff_true]
      apply ZMod.val_injective (a ^ 0)
      have hy := ZMod.val_lt (projModPow a 0 y)
      have hx := ZMod.val_lt x
      have hp0 : a ^ 0 = 1 := pow_zero a
      omega
    rw [hfib]
    have havg := aHaarAvg_aSyrDensity_eq_one ha3 haOdd 1
    unfold aHaarAvg at havg
    have hx : aSyrDensity a 0 x = 1 := rfl
    rw [hx]
    simpa only [pow_one] using havg
  | succ m ih =>
    intro x
    set d := aOrder a
    set u : ZMod (a ^ (m + 1)) := (2 : ZMod (a ^ (m + 1))) ^ d
    set v : ZMod (a ^ (m + 2)) := (2 : ZMod (a ^ (m + 2))) ^ d
    have huv_proj : projModPow a (m + 1) v = u := by
      dsimp only [u, v, projModPow]
      simp [map_pow, map_ofNat]
    have hcop2a : Nat.Coprime 2 a := by
      rcases haOdd with ⟨j, rfl⟩
      exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have hv_unit : IsUnit v :=
      ((ZMod.isUnit_iff_coprime 2 (a ^ (m + 2))).mpr (hcop2a.pow_right (m + 2))).pow d
    have hu_unit : IsUnit u :=
      ((ZMod.isUnit_iff_coprime 2 (a ^ (m + 1))).mpr (hcop2a.pow_right (m + 1))).pow d
    have hvu : v * v⁻¹ = 1 := ZMod.mul_inv_of_unit v hv_unit
    have huv : v⁻¹ * v = 1 := by rw [mul_comm]; exact hvu
    have huu : u⁻¹ * u = 1 := by rw [mul_comm]; exact ZMod.mul_inv_of_unit u hu_unit
    let g : ZMod (a ^ (m + 1)) → ℝ :=
      fun z => (a : ℝ)⁻¹ * ∑ y ∈ projFiber a (m + 1) z, aSyrDensity a (m + 2) y
    have hfeq2 : ∀ y : ZMod (a ^ (m + 2)),
        aSyrDensity a (m + 2) y =
          (2 : ℝ)⁻¹ ^ d * aSyrDensity a (m + 2) (v * y) +
            aBranch a (m + 1) (aSyrDensity a (m + 1)) y :=
      fun y => aSyrStep_functional_eq ha3 haOdd (m + 1) (aSyrDensity a (m + 1)) y
    have hshift_fiber : ∀ z : ZMod (a ^ (m + 1)),
        ∑ y ∈ projFiber a (m + 1) z, aSyrDensity a (m + 2) (v * y) =
          ∑ y' ∈ projFiber a (m + 1) (u * z), aSyrDensity a (m + 2) y' := by
      intro z
      refine Finset.sum_bij (fun y _ => v * y) ?_ ?_ ?_ ?_
      · intro y hy
        simp only [mem_projFiber] at hy ⊢
        rw [map_mul, huv_proj, hy]
      · intro y₁ _ y₂ _ heq
        have hmul := congrArg (fun t => v⁻¹ * t) heq
        simpa only [← mul_assoc, huv, one_mul] using hmul
      · intro y' hy'
        refine ⟨v⁻¹ * y', ?_, ?_⟩
        · simp only [mem_projFiber] at hy' ⊢
          have hproj_inv : projModPow a (m + 1) v⁻¹ = u⁻¹ := by
            have h1 := congrArg (projModPow a (m + 1)) hvu
            rw [map_mul, map_one, huv_proj] at h1
            calc
              projModPow a (m + 1) v⁻¹
                  = (u⁻¹ * u) * projModPow a (m + 1) v⁻¹ := by rw [huu, one_mul]
              _ = u⁻¹ * (u * projModPow a (m + 1) v⁻¹) := by ring
              _ = u⁻¹ := by rw [h1, mul_one]
          rw [map_mul, hproj_inv, hy', ← mul_assoc, huu, one_mul]
        · rw [← mul_assoc, hvu, one_mul]
      · intro y _; rfl
    have hg_feq : ∀ z : ZMod (a ^ (m + 1)),
        g z = (2 : ℝ)⁻¹ ^ d * g (u * z) + aBranch a m (aSyrDensity a m) z := by
      intro z
      dsimp only [g]
      conv_lhs =>
        arg 2; arg 2; ext y
        rw [hfeq2 y]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, hshift_fiber z,
        ← mul_assoc, mul_comm ((a : ℝ)⁻¹) ((2 : ℝ)⁻¹ ^ d), mul_assoc,
        aBranch_proj_fiber_avg ha3 haOdd m (aSyrDensity a (m + 1)) (aSyrDensity a m) ih z]
    have hh_feq : ∀ z : ZMod (a ^ (m + 1)),
        aSyrDensity a (m + 1) z =
          (2 : ℝ)⁻¹ ^ d * aSyrDensity a (m + 1) (u * z) + aBranch a m (aSyrDensity a m) z :=
      fun z => aSyrStep_functional_eq ha3 haOdd m (aSyrDensity a m) z
    have hdiff_step : ∀ z : ZMod (a ^ (m + 1)),
        g z - aSyrDensity a (m + 1) z =
          (2 : ℝ)⁻¹ ^ d * (g (u * z) - aSyrDensity a (m + 1) (u * z)) := by
      intro z
      rw [hg_feq z, hh_feq z]
      ring
    have hdiff_pow : ∀ j : ℕ, ∀ z : ZMod (a ^ (m + 1)),
        g z - aSyrDensity a (m + 1) z =
          ((2 : ℝ)⁻¹ ^ d) ^ j * (g (u ^ j * z) - aSyrDensity a (m + 1) (u ^ j * z)) := by
      intro j
      induction j with
      | zero => intro z; simp
      | succ j hj =>
        intro z
        have hu_eq : u ^ j * (u * z) = u ^ (j + 1) * z := by
          rw [← mul_assoc, ← pow_succ]
        rw [hdiff_step z, hj (u * z), hu_eq, ← mul_assoc, ← pow_succ']
    set L := aShiftOrder a m
    have hL_pos : 0 < L := aShiftOrder_pos ha3 haOdd m
    have huL : u ^ L = 1 := pow_orderOf_eq_one u
    have heq_x := hdiff_pow L x
    rw [huL, one_mul] at heq_x
    have hd_pos : 0 < d := aOrder_pos ha3 haOdd
    have hpow_lt1 : ((2 : ℝ)⁻¹ ^ d) ^ L < 1 :=
      pow_lt_one₀ (by positivity)
        (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt hd_pos))
        (Nat.ne_of_gt hL_pos)
    have h1m_ne : (1 - ((2 : ℝ)⁻¹ ^ d) ^ L) ≠ 0 := by linarith
    have hzero : (1 - ((2 : ℝ)⁻¹ ^ d) ^ L) * (g x - aSyrDensity a (m + 1) x) = 0 := by
      linarith
    have hx_sub : g x - aSyrDensity a (m + 1) x = 0 :=
      (mul_eq_zero.mp hzero).resolve_left h1m_ne
    exact sub_eq_zero.mp hx_sub

/-! ### Martingale Haar Inner Product, Orthogonality, & Parseval Identity (`[DN4]`, `[DP2]`) -/

/-- Haar-normalized `L^2` inner product `N⁻¹ ∑_{x : ZMod N} f x * g x`. -/
noncomputable def haarInner (N : ℕ) [NeZero N] (f g : ZMod N → ℝ) : ℝ :=
  ((N : ℝ)⁻¹) * ∑ x : ZMod N, f x * g x

/-- Haar-normalized `L^2` norm squared `N⁻¹ ∑_{x : ZMod N} (f x)^2`. -/
noncomputable def haarNormSq (N : ℕ) [NeZero N] (f : ZMod N → ℝ) : ℝ :=
  ((N : ℝ)⁻¹) * ∑ x : ZMod N, (f x) ^ 2

/-- Conditional pullback `f ∘ projModPow a m : ZMod (a^(m+1)) → ℝ`. -/
def aLift (a m : ℕ) (f : ZMod (a ^ m) → ℝ) : ZMod (a ^ (m + 1)) → ℝ :=
  fun y => f (projModPow a m y)

/-- Martingale difference shell `Δ_{m+1} := h_{m+1} - h_m ∘ proj`. -/
noncomputable def aDensityDiff (a m : ℕ) : ZMod (a ^ (m + 1)) → ℝ :=
  fun y => aSyrDensity a (m + 1) y - aLift a m (aSyrDensity a m) y

theorem haarNormSq_aLift {a m : ℕ} [NeZero a] (f : ZMod (a ^ m) → ℝ) :
    haarNormSq (a ^ (m + 1)) (aLift a m f) = haarNormSq (a ^ m) f := by
  have ha : 0 < a := NeZero.pos a
  have ha_ne : (a : ℝ) ≠ 0 := by positivity
  have hpow_ne : ((a ^ m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.pow_pos ha)
  unfold haarNormSq aLift
  rw [sum_univ_eq_sum_projFiber]
  have hfib : ∀ x : ZMod (a ^ m),
      ∑ y ∈ projFiber a m x, (f (projModPow a m y)) ^ 2 = (a : ℝ) * (f x) ^ 2 := by
    intro x
    have hconst : ∀ y ∈ projFiber a m x, (f (projModPow a m y)) ^ 2 = (f x) ^ 2 := by
      intro y hy
      rw [mem_projFiber.mp hy]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, projFiber_card x, nsmul_eq_mul]
  simp_rw [hfib, ← Finset.mul_sum]
  have hpow_cast : ((a ^ (m + 1) : ℕ) : ℝ) = (a : ℝ) * ((a ^ m : ℕ) : ℝ) := by
    push_cast; rw [pow_succ']
  rw [hpow_cast]
  field_simp [ha_ne, hpow_ne]

theorem haarInner_aLift_of_projFiber_sum_zero {a m : ℕ} [NeZero a]
    (f : ZMod (a ^ m) → ℝ) (g : ZMod (a ^ (m + 1)) → ℝ)
    (hg : ∀ x : ZMod (a ^ m), ∑ y ∈ projFiber a m x, g y = 0) :
    haarInner (a ^ (m + 1)) (aLift a m f) g = 0 := by
  unfold haarInner aLift
  rw [sum_univ_eq_sum_projFiber]
  have hzero : ∑ x : ZMod (a ^ m), ∑ y ∈ projFiber a m x, f (projModPow a m y) * g y = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    have hconst : ∀ y ∈ projFiber a m x, f (projModPow a m y) * g y = f x * g y := by
      intro y hy
      rw [mem_projFiber.mp hy]
    rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum, hg x, mul_zero]
  rw [hzero, mul_zero]

theorem haarNormSq_aLift_add {a m : ℕ} [NeZero a]
    (f : ZMod (a ^ m) → ℝ) (g : ZMod (a ^ (m + 1)) → ℝ)
    (hg : ∀ x : ZMod (a ^ m), ∑ y ∈ projFiber a m x, g y = 0) :
    haarNormSq (a ^ (m + 1)) (fun y => aLift a m f y + g y) =
      haarNormSq (a ^ m) f + haarNormSq (a ^ (m + 1)) g := by
  have horth := haarInner_aLift_of_projFiber_sum_zero f g hg
  have hpyth : haarNormSq (a ^ (m + 1)) (fun y => aLift a m f y + g y) =
      haarNormSq (a ^ (m + 1)) (aLift a m f) +
        2 * haarInner (a ^ (m + 1)) (aLift a m f) g +
        haarNormSq (a ^ (m + 1)) g := by
    unfold haarNormSq haarInner
    have hsq : ∀ y : ZMod (a ^ (m + 1)),
        (aLift a m f y + g y) ^ 2 = (aLift a m f y) ^ 2 + 2 * (aLift a m f y * g y) + (g y) ^ 2 := by
      intro y; ring
    simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hpyth, horth, mul_zero, add_zero, haarNormSq_aLift f]

theorem aDensityDiff_projFiber_sum_zero {a : ℕ} [NeZero a] (ha3 : 3 ≤ a) (haOdd : Odd a)
    (m : ℕ) (x : ZMod (a ^ m)) :
    ∑ y ∈ projFiber a m x, aDensityDiff a m y = 0 := by
  have ha_ne : (a : ℝ) ≠ 0 := by positivity
  have hproj := aSyrDensity_proj_eq ha3 haOdd m x
  have hsum : ∑ y ∈ projFiber a m x, aSyrDensity a (m + 1) y = (a : ℝ) * aSyrDensity a m x := by
    calc
      ∑ y ∈ projFiber a m x, aSyrDensity a (m + 1) y
          = (a : ℝ) * ((a : ℝ)⁻¹ * ∑ y ∈ projFiber a m x, aSyrDensity a (m + 1) y) := by
            field_simp [ha_ne]
      _ = (a : ℝ) * aSyrDensity a m x := by rw [hproj]
  have hconst : ∀ y ∈ projFiber a m x, aLift a m (aSyrDensity a m) y = aSyrDensity a m x := by
    intro y hy
    change aSyrDensity a m (projModPow a m y) = aSyrDensity a m x
    rw [mem_projFiber.mp hy]
  unfold aDensityDiff
  rw [Finset.sum_sub_distrib, hsum, Finset.sum_congr rfl hconst, Finset.sum_const,
    projFiber_card x, nsmul_eq_mul, sub_self]

/-- **One-Step Martingale Pythagoras Identity (`[DN4]`)**:
`‖h_{m+1} - 1‖_2^2 = ‖h_m - 1‖_2^2 + ‖Δ_{m+1}‖_2^2` for EVERY odd `a ≥ 3` and ALL `m : ℕ`. -/
theorem haarNormSq_aSyrDensity_succ {a : ℕ} [NeZero a] (ha3 : 3 ≤ a) (haOdd : Odd a) (m : ℕ) :
    haarNormSq (a ^ (m + 1)) (fun y => aSyrDensity a (m + 1) y - 1) =
      haarNormSq (a ^ m) (fun x => aSyrDensity a m x - 1) +
        haarNormSq (a ^ (m + 1)) (aDensityDiff a m) := by
  have hfun : (fun y : ZMod (a ^ (m + 1)) => aSyrDensity a (m + 1) y - 1) =
      fun y => aLift a m (fun x => aSyrDensity a m x - 1) y + aDensityDiff a m y := by
    ext y
    dsimp only [aLift, aDensityDiff]
    ring
  rw [hfun]
  exact haarNormSq_aLift_add (fun x => aSyrDensity a m x - 1) (aDensityDiff a m)
    (aDensityDiff_projFiber_sum_zero ha3 haOdd m)

/-- **Exact Martingale Telescoping Identity (`[DN4]`)**:
`‖h_m - 1‖_2^2 = ∑_{k < m} ‖Δ_{k+1}‖_2^2` for EVERY odd `a ≥ 3` and ALL `m : ℕ`. -/
theorem haarNormSq_aSyrDensity_eq_sum_diff {a : ℕ} [NeZero a] (ha3 : 3 ≤ a) (haOdd : Odd a) (m : ℕ) :
    haarNormSq (a ^ m) (fun x => aSyrDensity a m x - 1) =
      ∑ k ∈ Finset.range m, haarNormSq (a ^ (k + 1)) (aDensityDiff a k) := by
  induction m with
  | zero =>
    unfold haarNormSq
    have hsub : ∀ x : ZMod (a ^ 0), (aSyrDensity a 0 x - 1) ^ 2 = 0 := by
      intro x; change (1 - 1 : ℝ) ^ 2 = 0; norm_num
    simp_rw [hsub]
    simp
  | succ m ih =>
    rw [haarNormSq_aSyrDensity_succ ha3 haOdd m, ih, Finset.sum_range_succ]

/-- **Exact Martingale-Fourier Parseval Identity (`[DN4]`, `[DP2]`)**:
`∑_{k < m} ‖Δ_{k+1}‖_2^2 = ‖h_m - 1‖_2^2 = ∑_{ξ ≠ 0} ‖c_m(ξ)‖^2` on `ZMod (3^m)`. -/
theorem haarNormSq_three_sub_one_eq_fourier (m : ℕ) :
    haarNormSq (3 ^ m) (fun x => aSyrDensity 3 m x - 1) =
      ∑ ξ ∈ Finset.univ.erase (0 : ZMod (3 ^ m)), ‖syrDensityRayCoeff m ξ‖ ^ 2 := by
  have haOdd3 : Odd 3 := ⟨1, rfl⟩
  have havg := aHaarAvg_aSyrDensity_eq_one (by decide) haOdd3 m
  unfold aHaarAvg at havg
  have h3m_pos : (0 : ℝ) < ((3 ^ m : ℕ) : ℝ) := by positivity
  have h3m_ne : ((3 ^ m : ℕ) : ℝ) ≠ 0 := ne_of_gt h3m_pos
  have hsum_one : ∑ x : ZMod (3 ^ m), aSyrDensity 3 m x = ((3 ^ m : ℕ) : ℝ) := by
    calc
      ∑ x : ZMod (3 ^ m), aSyrDensity 3 m x
          = ((3 ^ m : ℕ) : ℝ) * (((3 ^ m : ℕ) : ℝ)⁻¹ * ∑ x : ZMod (3 ^ m), aSyrDensity 3 m x) := by
            field_simp [h3m_ne]
      _ = ((3 ^ m : ℕ) : ℝ) * 1 := by rw [havg]
      _ = ((3 ^ m : ℕ) : ℝ) := mul_one _
  let f : ZMod (3 ^ m) → ℂ := fun x => ((aSyrDensity 3 m x - 1 : ℝ) : ℂ)
  have hpl := dft3_plancherel m f
  have hleft_f : ∑ x : ZMod (3 ^ m), ‖f x‖ ^ 2 =
      ((3 ^ m : ℕ) : ℝ) * haarNormSq (3 ^ m) (fun x => aSyrDensity 3 m x - 1) := by
    unfold haarNormSq
    have hnorm : ∀ x : ZMod (3 ^ m), ‖f x‖ ^ 2 = (aSyrDensity 3 m x - 1) ^ 2 := by
      intro x
      dsimp only [f]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [hnorm]
    field_simp [h3m_ne]
  have hdft0 : dft3 m f 0 = 0 := by
    unfold dft3
    have h0 : ∀ x : ZMod (3 ^ m), f x * e3 m (0 * x) = f x := by
      intro x; simp [e3]
    simp_rw [h0]
    have hsum_c : ∑ x : ZMod (3 ^ m), f x = 0 := by
      dsimp only [f]
      push_cast
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
        mul_one]
      have hcast := congrArg (fun r : ℝ => (r : ℂ)) hsum_one
      push_cast at hcast
      rw [Nat.cast_pow, Nat.cast_ofNat]
      rw [hcast, sub_self]
    exact hsum_c
  have hdft_nz : ∀ ξ : ZMod (3 ^ m), ξ ≠ 0 →
      dft3 m f ξ = dft3 m (fun x => (aSyrDensity 3 m x : ℂ)) ξ := by
    intro ξ hξ
    unfold dft3
    have hsub : ∀ x : ZMod (3 ^ m),
        f x * e3 m (ξ * x) = (aSyrDensity 3 m x : ℂ) * e3 m (ξ * x) - e3 m (ξ * x) := by
      intro x; dsimp only [f]; push_cast; ring
    simp_rw [hsub, Finset.sum_sub_distrib]
    have he3_sum : ∑ x : ZMod (3 ^ m), e3 m (ξ * x) = 0 := by
      have hs := sum_e3_eq m ξ
      simp only [hξ, ↓reduceIte] at hs
      convert hs using 2 with x
    rw [he3_sum, sub_zero]
  have hfreq_split :
      ∑ ξ : ZMod (3 ^ m), ‖dft3 m f ξ‖ ^ 2 =
        ∑ ξ ∈ Finset.univ.erase (0 : ZMod (3 ^ m)),
          ‖dft3 m (fun x => (aSyrDensity 3 m x : ℂ)) (-ξ)‖ ^ 2 := by
    have herase : ∑ ξ : ZMod (3 ^ m), ‖dft3 m f ξ‖ ^ 2 =
        ‖dft3 m f 0‖ ^ 2 + ∑ ξ ∈ Finset.univ.erase (0 : ZMod (3 ^ m)), ‖dft3 m f ξ‖ ^ 2 := by
      rw [Finset.add_sum_erase Finset.univ (fun ξ => ‖dft3 m f ξ‖ ^ 2) (Finset.mem_univ 0)]
    rw [herase, hdft0, norm_zero, zero_pow (by decide), zero_add]
    have hcongr : ∑ ξ ∈ Finset.univ.erase (0 : ZMod (3 ^ m)), ‖dft3 m f ξ‖ ^ 2 =
        ∑ ξ ∈ Finset.univ.erase (0 : ZMod (3 ^ m)),
          ‖dft3 m (fun x => (aSyrDensity 3 m x : ℂ)) ξ‖ ^ 2 := by
      refine Finset.sum_congr rfl fun ξ hξ => ?_
      rw [hdft_nz ξ (Finset.mem_erase.mp hξ).1]
    rw [hcongr]
    refine Finset.sum_bij (fun ξ _ => -ξ) ?_ ?_ ?_ ?_
    · intro ξ hξ
      rw [Finset.mem_erase] at hξ ⊢
      exact ⟨neg_ne_zero.mpr hξ.1, Finset.mem_univ _⟩
    · intro ξ₁ _ ξ₂ _ h
      exact neg_injective h
    · intro η hη
      refine ⟨-η, ?_, neg_neg η⟩
      rw [Finset.mem_erase] at hη ⊢
      exact ⟨neg_ne_zero.mpr hη.1, Finset.mem_univ _⟩
    · intro ξ _; rw [neg_neg]
  have hray_norm : ∀ ξ : ZMod (3 ^ m),
      ‖syrDensityRayCoeff m ξ‖ ^ 2 =
        (((3 ^ m : ℕ) : ℝ) ^ 2)⁻¹ * ‖dft3 m (fun x => (aSyrDensity 3 m x : ℂ)) (-ξ)‖ ^ 2 := by
    intro ξ
    unfold syrDensityRayCoeff
    rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
  rw [hleft_f, ← mul_assoc, ← sq] at hpl
  have hpl' : ((3 ^ m : ℕ) : ℝ) ^ 2 * haarNormSq (3 ^ m) (fun x => aSyrDensity 3 m x - 1) =
      ((3 ^ m : ℕ) : ℝ) ^ 2 * ∑ ξ ∈ Finset.univ.erase (0 : ZMod (3 ^ m)), ‖syrDensityRayCoeff m ξ‖ ^ 2 := by
    rw [← hpl, hfreq_split, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [hray_norm ξ]
    have hsq_ne : (((3 ^ m : ℕ) : ℝ) ^ 2) ≠ 0 := by positivity
    field_simp [hsq_ne]
  exact mul_left_cancel₀ (by positivity : ((3 ^ m : ℕ) : ℝ) ^ 2 ≠ 0) hpl'

/-! ### Finite Rényi Participation Ratio & `L^∞`-to-`L^4` Uncertainty (`[DO3]`, `[DP2]`) -/

/-- Squared `L^2` mass `∑ i, ‖f i‖^2` on a finite index type `ι`. -/
noncomputable def renyiL2Sq {ι : Type*} [Fintype ι] (f : ι → ℂ) : ℝ :=
  ∑ i : ι, ‖f i‖ ^ 2

/-- `L^4` sum `∑ i, ‖f i‖^4` on a finite index type `ι`. -/
noncomputable def renyiL4Sum {ι : Type*} [Fintype ι] (f : ι → ℂ) : ℝ :=
  ∑ i : ι, ‖f i‖ ^ 4

/-- Finite Rényi participation ratio `PR(f) := (∑ i, ‖f i‖^2)^2 / (∑ i, ‖f i‖^4)`. -/
noncomputable def renyiPR {ι : Type*} [Fintype ι] (f : ι → ℂ) : ℝ :=
  (renyiL2Sq f) ^ 2 / renyiL4Sum f

/-- Peak squared amplitude `supSq f := max_i ‖f i‖^2` on a nonempty finite type `ι`. -/
noncomputable def supSq {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => ‖f i‖ ^ 2)

theorem renyiL4Sum_pos_of_ne_zero {ι : Type*} [Fintype ι] {f : ι → ℂ} (hf : f ≠ 0) :
    0 < renyiL4Sum f := by
  have hex : ∃ i : ι, f i ≠ 0 := by
    by_contra h
    apply hf
    ext i
    by_contra hi
    exact h ⟨i, hi⟩
  rcases hex with ⟨i₀, hi₀⟩
  have hi₀_pos : 0 < ‖f i₀‖ ^ 4 := pow_pos (norm_pos_iff.mpr hi₀) 4
  unfold renyiL4Sum
  exact lt_of_lt_of_le hi₀_pos
    (Finset.single_le_sum (fun i _ => pow_nonneg (norm_nonneg _) 4) (Finset.mem_univ i₀))

theorem renyiL4Sum_le_l2Sq_sq {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    renyiL4Sum f ≤ (renyiL2Sq f) ^ 2 := by
  unfold renyiL4Sum renyiL2Sq
  calc
    ∑ i : ι, ‖f i‖ ^ 4
        = ∑ i : ι, (‖f i‖ ^ 2) * (‖f i‖ ^ 2) := by
          refine Finset.sum_congr rfl fun i _ => ?_; ring
    _ ≤ ∑ i : ι, (‖f i‖ ^ 2) * (∑ j : ι, ‖f j‖ ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun j _ => sq_nonneg ‖f j‖) (Finset.mem_univ i))
            (sq_nonneg ‖f i‖)
    _ = (∑ i : ι, ‖f i‖ ^ 2) ^ 2 := by
          rw [← Finset.sum_mul, sq]

/-- **Rényi Participation Ratio Sandwich (`[DO3]`, `[DP2]`)**:
For any nonzero finite complex signal `f : ι → ℂ`, `1 ≤ renyiPR f ≤ Fintype.card ι`. -/
theorem renyiPR_ge_one {ι : Type*} [Fintype ι] {f : ι → ℂ} (hf : f ≠ 0) :
    1 ≤ renyiPR f := by
  have hpos := renyiL4Sum_pos_of_ne_zero hf
  unfold renyiPR
  rw [one_le_div hpos]
  exact renyiL4Sum_le_l2Sq_sq f

theorem renyiPR_le_card {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    renyiPR f ≤ (Fintype.card ι : ℝ) := by
  by_cases h4 : renyiL4Sum f = 0
  · unfold renyiPR
    rw [h4, div_zero]
    positivity
  · have hpos : 0 < renyiL4Sum f :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => pow_nonneg (norm_nonneg _) 4) (Ne.symm h4)
    unfold renyiPR
    rw [div_le_iff₀ hpos]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun _ => (1 : ℝ)) (fun i => ‖f i‖ ^ 2)
    have h1 : ∑ i : ι, (1 : ℝ) * ‖f i‖ ^ 2 = renyiL2Sq f := by
      unfold renyiL2Sq; simp
    have h2 : ∑ _i : ι, (1 : ℝ) ^ 2 = (Fintype.card ι : ℝ) := by simp
    have h3 : ∑ i : ι, (‖f i‖ ^ 2) ^ 2 = renyiL4Sum f := by
      unfold renyiL4Sum
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [h1, h2, h3] at hcs
    exact hcs

/-- **Rényi `L^∞`-to-`L^4` Uncertainty Principle (`[DO3]`, `[DP2]`)**:
`∑ i, ‖f i‖^2 ≤ (max_i ‖f i‖^2) * renyiPR f`, unconditionally for every finite `f : ι → ℂ`. -/
theorem renyiPR_supSq_uncertainty {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℂ) :
    renyiL2Sq f ≤ supSq f * renyiPR f := by
  by_cases hf : f = 0
  · subst hf
    unfold renyiL2Sq renyiPR supSq renyiL4Sum
    simp
  · have h4pos : 0 < renyiL4Sum f := renyiL4Sum_pos_of_ne_zero hf
    have h2pos : 0 < renyiL2Sq f := by
      have hex : ∃ i : ι, f i ≠ 0 := by
        by_contra h
        apply hf; ext i; by_contra hi; exact h ⟨i, hi⟩
      rcases hex with ⟨i₀, hi₀⟩
      unfold renyiL2Sq
      exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi₀) 2)
        (Finset.single_le_sum (fun i _ => sq_nonneg ‖f i‖) (Finset.mem_univ i₀))
    have h4_le : renyiL4Sum f ≤ supSq f * renyiL2Sq f := by
      unfold renyiL4Sum renyiL2Sq
      calc
        ∑ i : ι, ‖f i‖ ^ 4
            = ∑ i : ι, ‖f i‖ ^ 2 * ‖f i‖ ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => ?_; ring
        _ ≤ ∑ i : ι, supSq f * ‖f i‖ ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              exact mul_le_mul_of_nonneg_right
                (Finset.le_sup' (fun j => ‖f j‖ ^ 2) (Finset.mem_univ i))
                (sq_nonneg ‖f i‖)
        _ = supSq f * ∑ i : ι, ‖f i‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    have hmul : renyiL2Sq f * renyiL4Sum f ≤ supSq f * (renyiL2Sq f) ^ 2 := by
      calc
        renyiL2Sq f * renyiL4Sum f
            ≤ renyiL2Sq f * (supSq f * renyiL2Sq f) :=
              mul_le_mul_of_nonneg_left h4_le (le_of_lt h2pos)
        _ = supSq f * (renyiL2Sq f) ^ 2 := by ring
    unfold renyiPR
    rw [← mul_div_assoc, le_div_iff₀ h4pos]
    exact hmul

end MartingaleParsevalAndRenyi

/-!
===============================================================================
PART 3: SIGNED `ax ± 1` FOURIER CONJUGATION DUALITY (`[DM2]`),
        `S_k` AFFINE ISOMETRY, & BOTTLENECK FIXED POINT (`[DL2]`)
===============================================================================
-/

section SignedSyrAndBottleneck

/-- Signed active residue class modulo `a` for `ax + 1` (`isPlus = true`) vs `ax - 1` (`isPlus = false`). -/
noncomputable def aResClassSign (a : ℕ) (isPlus : Bool) (r : Fin (aOrder a)) : ℕ :=
  if isPlus then ((2 : ZMod a)⁻¹ ^ (r.val + 1)).val
  else (-((2 : ZMod a)⁻¹ ^ (r.val + 1))).val

/-- Signed `a`-adic preimage branch on `{y ∈ ZMod (a^{m+1}) | y % a = aResClassSign a isPlus r}`. -/
noncomputable def aPreBranchSign (a : ℕ) (isPlus : Bool) (m : ℕ)
    (r : Fin (aOrder a)) (y : ZMod (a ^ (m + 1))) : ZMod (a ^ m) :=
  if isPlus then
    (((2 ^ (r.val + 1) * (y.val / a) +
      (2 ^ (r.val + 1) * aResClassSign a true r - 1) / a) : ℕ) : ZMod (a ^ m))
  else
    (((2 ^ (r.val + 1) * (y.val / a) +
      (2 ^ (r.val + 1) * aResClassSign a false r + 1) / a) : ℕ) : ZMod (a ^ m))

/-- Signed `a`-adic Syracuse branch forcing term for `ax ± 1`. -/
noncomputable def aBranchSign (a : ℕ) (isPlus : Bool) (m : ℕ)
    (h : ZMod (a ^ m) → ℝ) (y : ZMod (a ^ (m + 1))) : ℝ :=
  ∑ r : Fin (aOrder a),
    if y.val % a = aResClassSign a isPlus r then
      (a : ℝ) * (2 : ℝ)⁻¹ ^ (r.val + 1) * h (aPreBranchSign a isPlus m r y)
    else 0

/-- Signed `a`-adic renewal step `K_a^{(±)}` on `ZMod (a^{m+1})`. -/
noncomputable def aSyrStepSign (a : ℕ) (isPlus : Bool) (m : ℕ)
    (h : ZMod (a ^ m) → ℝ) (y : ZMod (a ^ (m + 1))) : ℝ :=
  (1 - (2 : ℝ)⁻¹ ^ (aOrder a * aShiftOrder a m))⁻¹ *
    ∑ j : Fin (aShiftOrder a m),
      (2 : ℝ)⁻¹ ^ (aOrder a * j.val) *
        aBranchSign a isPlus m h (((2 : ZMod (a ^ (m + 1))) ^ aOrder a) ^ j.val * y)

/-- Recursive signed `a`-adic Syracuse density `h_m^{(a, ±)}` on `ZMod (a^m)`. -/
noncomputable def aSyrDensitySign (a : ℕ) (isPlus : Bool) : (m : ℕ) → ZMod (a ^ m) → ℝ
  | 0, _ => 1
  | m + 1, y => aSyrStepSign a isPlus m (aSyrDensitySign a isPlus m) y

theorem aResClassSign_true (a : ℕ) (r : Fin (aOrder a)) :
    aResClassSign a true r = aResClass a r := rfl

theorem aPreBranchSign_true (a m : ℕ) (r : Fin (aOrder a)) (y : ZMod (a ^ (m + 1))) :
    aPreBranchSign a true m r y = aPreBranch a m r y := rfl

theorem aBranchSign_true (a m : ℕ) (h : ZMod (a ^ m) → ℝ) (y : ZMod (a ^ (m + 1))) :
    aBranchSign a true m h y = aBranch a m h y := rfl

theorem aSyrStepSign_true (a m : ℕ) (h : ZMod (a ^ m) → ℝ) (y : ZMod (a ^ (m + 1))) :
    aSyrStepSign a true m h y = aSyrStep a m h y := rfl

@[simp]
theorem aSyrDensitySign_true (a m : ℕ) (y : ZMod (a ^ m)) :
    aSyrDensitySign a true m y = aSyrDensity a m y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change aSyrStepSign a true m (aSyrDensitySign a true m) y = aSyrStep a m (aSyrDensity a m) y
    have hfun : aSyrDensitySign a true m = aSyrDensity a m := funext ih
    rw [hfun, aSyrStepSign_true]

private lemma zmod_neg_val_eq_sub {N : ℕ} [NeZero N] {y : ZMod N} (hy : y ≠ 0) :
    (-y).val = N - y.val := by
  have hy_pos : 0 < y.val := Nat.pos_of_ne_zero (fun h => hy (by
    apply ZMod.val_injective N; rw [h, ZMod.val_zero]))
  have hy_lt : y.val < N := ZMod.val_lt y
  have hlt : N - y.val < N := by omega
  have hcast : ((N - y.val : ℕ) : ZMod N) = -y := by
    apply eq_neg_of_add_eq_zero_left
    have hsum : N - y.val + y.val = N := by omega
    calc
      ((N - y.val : ℕ) : ZMod N) + y
          = ((N - y.val : ℕ) : ZMod N) + ((y.val : ℕ) : ZMod N) := by rw [ZMod.natCast_zmod_val]
      _ = ((N - y.val + y.val : ℕ) : ZMod N) := (Nat.cast_add _ _).symm
      _ = ((N : ℕ) : ZMod N) := by rw [hsum]
      _ = 0 := ZMod.natCast_self N
  rw [← hcast, ZMod.val_natCast_of_lt hlt]

private lemma aResClass_pos {a : ℕ} [NeZero a] (ha3 : 3 ≤ a) (haOdd : Odd a)
    (r : Fin (aOrder a)) : 0 < aResClass a r ∧ aResClass a r < a := by
  have hlt : aResClass a r < a := ZMod.val_lt _
  have hcop : Nat.Coprime 2 a := by
    rcases haOdd with ⟨j, rfl⟩
    exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hu2 : IsUnit (2 : ZMod a) := (ZMod.isUnit_iff_coprime 2 a).mpr hcop
  have hmul : (2 : ZMod a) ^ (r.val + 1) * ((2 : ZMod a)⁻¹ ^ (r.val + 1)) = 1 := by
    rw [← mul_pow, ZMod.mul_inv_of_unit _ hu2, one_pow]
  have hne : (2 : ZMod a)⁻¹ ^ (r.val + 1) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hmul
    have h1 : (1 : ZMod a) = 0 := hmul.symm
    have hdvd : a ∣ 1 := (ZMod.natCast_eq_zero_iff 1 a).mp (by simpa using h1)
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have hpos : 0 < aResClass a r := Nat.pos_of_ne_zero (fun h => hne (by
    apply ZMod.val_injective a; rw [ZMod.val_zero]; exact h))
  exact ⟨hpos, hlt⟩

private lemma aResClassSign_false_eq {a : ℕ} [NeZero a] (ha3 : 3 ≤ a) (haOdd : Odd a)
    (r : Fin (aOrder a)) :
    aResClassSign a false r = a - aResClass a r := by
  have ⟨hpos, hlt⟩ := aResClass_pos ha3 haOdd r
  unfold aResClassSign
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hne : (2 : ZMod a)⁻¹ ^ (r.val + 1) ≠ 0 := by
    intro hz
    have h0 : aResClass a r = 0 := by unfold aResClass; rw [hz, ZMod.val_zero]
    omega
  exact zmod_neg_val_eq_sub hne

private lemma aResClass_neg_mod_iff {a m : ℕ} [NeZero a] (ha3 : 3 ≤ a) (haOdd : Odd a)
    (r : Fin (aOrder a)) (y : ZMod (a ^ (m + 1))) :
    (-y).val % a = aResClassSign a false r ↔ y.val % a = aResClass a r := by
  have ha_pos : 0 < a := by omega
  have ⟨hc_pos, hc_lt⟩ := aResClass_pos ha3 haOdd r
  have hcf := aResClassSign_false_eq ha3 haOdd r
  rw [hcf]
  by_cases hy0 : y = 0
  · subst hy0
    simp only [neg_zero]
    have hv0 : (0 : ZMod (a ^ (m + 1))).val = 0 := ZMod.val_zero
    rw [hv0, Nat.zero_mod]
    constructor <;> intro h <;> omega
  · have hy_pos : 0 < y.val := Nat.pos_of_ne_zero (fun h => hy0 (by
      apply ZMod.val_injective (a ^ (m + 1)); rw [ZMod.val_zero]; exact h))
    have hy_lt : y.val < a ^ (m + 1) := ZMod.val_lt y
    have hneg_val : (-y).val = a ^ (m + 1) - y.val := zmod_neg_val_eq_sub hy0
    have hdvd : a ∣ a ^ (m + 1) := dvd_pow_self a (Nat.succ_ne_zero m)
    rw [hneg_val]
    set v := y.val
    set q := v / a
    set rm := v % a
    have hm_eq : v = q * a + rm := by
      dsimp only [q, rm]
      rw [mul_comm]
      exact (Nat.div_add_mod v a).symm
    rcases hdvd with ⟨T, hT⟩
    have hT_pos : 0 < T := by
      have : 0 < a ^ (m + 1) := Nat.pow_pos ha_pos
      nlinarith
    have hT_gt : q < T := Nat.div_lt_of_lt_mul (by rw [← hT]; exact hy_lt)
    by_cases hmod0 : rm = 0
    · have hadd : (T - q) * a + v = a ^ (m + 1) := by
        have hle : q ≤ T := le_of_lt hT_gt
        calc
          (T - q) * a + v = (T - q) * a + q * a := by rw [hm_eq, hmod0, add_zero]
          _ = (T - q + q) * a := (Nat.add_mul _ _ _).symm
          _ = T * a := by rw [Nat.sub_add_cancel hle]
          _ = a ^ (m + 1) := by rw [hT, mul_comm]
      have hsub_eq : a ^ (m + 1) - v = (T - q) * a := Nat.sub_eq_of_eq_add hadd.symm
      rw [hsub_eq, Nat.mul_mod_left, hmod0]
      constructor <;> intro h <;> omega
    · have hym_lt : rm < a := Nat.mod_lt _ ha_pos
      have hadd : ((T - 1 - q) * a + (a - rm)) + v = a ^ (m + 1) := by
        have hq1 : q ≤ T - 1 := by omega
        have hT1 : 1 ≤ T := hT_pos
        calc
          ((T - 1 - q) * a + (a - rm)) + v
              = (T - 1 - q) * a + (a - rm) + (q * a + rm) := by rw [hm_eq]
          _ = ((T - 1 - q + q) * a) + ((a - rm) + rm) := by ring
          _ = (T - 1) * a + a := by rw [Nat.sub_add_cancel hq1, Nat.sub_add_cancel (le_of_lt hym_lt)]
          _ = (T - 1 + 1) * a := by ring
          _ = T * a := by rw [Nat.sub_add_cancel hT1]
          _ = a ^ (m + 1) := by rw [hT, mul_comm]
      have hsub_eq : a ^ (m + 1) - v = (T - 1 - q) * a + (a - rm) :=
        Nat.sub_eq_of_eq_add hadd.symm
      rw [hsub_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      constructor <;> intro h <;> omega

private lemma aPreBranchSign_neg_eq {a m : ℕ} [NeZero a] (ha3 : 3 ≤ a) (haOdd : Odd a)
    (r : Fin (aOrder a)) (y : ZMod (a ^ (m + 1))) (hy : y.val % a = aResClass a r) :
    aPreBranchSign a false m r (-y) = -aPreBranch a m r y := by
  have ha_pos : 0 < a := by omega
  have ⟨hc_pos, hc_lt⟩ := aResClass_pos ha3 haOdd r
  have hcf := aResClassSign_false_eq ha3 haOdd r
  have hy0 : y ≠ 0 := by
    intro h
    subst h
    have hv0 : (0 : ZMod (a ^ (m + 1))).val = 0 := ZMod.val_zero
    rw [hv0, Nat.zero_mod] at hy
    omega
  have hy_lt : y.val < a ^ (m + 1) := ZMod.val_lt y
  have hneg_val : (-y).val = a ^ (m + 1) - y.val := zmod_neg_val_eq_sub hy0
  have hcop : Nat.Coprime 2 a := by
    rcases haOdd with ⟨j, rfl⟩
    exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hu2 : IsUnit (2 : ZMod a) := (ZMod.isUnit_iff_coprime 2 a).mpr hcop
  have hmul_p : ((2 ^ (r.val + 1) * aResClass a r : ℕ) : ZMod a) = 1 := by
    push_cast
    change (2 : ZMod a) ^ (r.val + 1) * (((2 : ZMod a)⁻¹ ^ (r.val + 1)).val : ZMod a) = 1
    rw [ZMod.natCast_zmod_val, ← mul_pow, ZMod.mul_inv_of_unit _ hu2, one_pow]
  have hpow_ge1 : 1 ≤ 2 ^ (r.val + 1) * aResClass a r :=
    Nat.mul_pos (pow_pos (by decide) _) hc_pos
  have hdvd_p : a ∣ 2 ^ (r.val + 1) * aResClass a r - 1 := by
    refine (ZMod.natCast_eq_zero_iff _ a).mp ?_
    have hadd : ((2 ^ (r.val + 1) * aResClass a r - 1 : ℕ) : ZMod a) + 1 = (0 : ZMod a) + 1 := by
      calc
        ((2 ^ (r.val + 1) * aResClass a r - 1 : ℕ) : ZMod a) + 1
            = ((2 ^ (r.val + 1) * aResClass a r - 1 + 1 : ℕ) : ZMod a) := by push_cast; rfl
        _ = (0 : ZMod a) + 1 := by rw [Nat.sub_add_cancel hpow_ge1, hmul_p, zero_add]
    exact add_right_cancel hadd
  have hdvd_m : a ∣ 2 ^ (r.val + 1) * (a - aResClass a r) + 1 := by
    refine (ZMod.natCast_eq_zero_iff _ a).mp ?_
    have hc_eq : ((a - aResClass a r : ℕ) : ZMod a) = -((aResClass a r : ℕ) : ZMod a) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add, Nat.sub_add_cancel (le_of_lt hc_lt), ZMod.natCast_self]
    rw [Nat.cast_add, Nat.cast_mul, hc_eq, mul_neg, ← Nat.cast_mul, hmul_p, Nat.cast_one]
    ring
  have hp_div : a * ((2 ^ (r.val + 1) * aResClass a r - 1) / a) =
      2 ^ (r.val + 1) * aResClass a r - 1 := Nat.mul_div_cancel' hdvd_p
  have hm_div : a * ((2 ^ (r.val + 1) * (a - aResClass a r) + 1) / a) =
      2 ^ (r.val + 1) * (a - aResClass a r) + 1 := Nat.mul_div_cancel' hdvd_m
  set v := y.val
  set q := v / a
  set c := aResClass a r
  have hq_lt : q < a ^ m := by
    have hpow : a ^ (m + 1) = a * a ^ m := pow_succ' a m
    exact Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hy_lt)
  have hm_pos : 1 ≤ a ^ m := Nat.one_le_pow m a ha_pos
  have hneg_div : (-y).val / a = a ^ m - 1 - q := by
    have hy_eq : v = q * a + c := by
      dsimp only [q]
      rw [mul_comm]
      calc
        v = a * (v / a) + v % a := (Nat.div_add_mod v a).symm
        _ = a * (v / a) + c := by rw [hy]
    have hadd : ((a - c) + (a ^ m - 1 - q) * a) + v = a ^ (m + 1) := by
      have hq1 : q ≤ a ^ m - 1 := by omega
      calc
        ((a - c) + (a ^ m - 1 - q) * a) + v
            = ((a - c) + c) + (a ^ m - 1 - q + q) * a := by rw [hy_eq]; ring
        _ = a + (a ^ m - 1) * a := by
              rw [Nat.sub_add_cancel (le_of_lt hc_lt), Nat.sub_add_cancel hq1]
        _ = (a ^ m - 1 + 1) * a := by ring
        _ = a ^ m * a := by rw [Nat.sub_add_cancel hm_pos]
        _ = a ^ (m + 1) := (pow_succ a m).symm
    have hsub_eq : (-y).val = (a - c) + (a ^ m - 1 - q) * a := by
      rw [hneg_val]
      exact Nat.sub_eq_of_eq_add hadd.symm
    rw [hsub_eq, Nat.add_mul_div_right _ _ ha_pos, Nat.div_eq_of_lt (by omega), zero_add]
  set s := a ^ m - 1 - q
  set xp : ℕ := 2 ^ (r.val + 1) * q + (2 ^ (r.val + 1) * c - 1) / a
  set xm : ℕ := 2 ^ (r.val + 1) * (-y).val / a + (2 ^ (r.val + 1) * (a - c) + 1) / a
  change aPreBranchSign a false m r (-y) = -aPreBranch a m r y
  let xm0 : ℕ := 2 ^ (r.val + 1) * s + (2 ^ (r.val + 1) * (a - c) + 1) / a
  have hsum_mul : a * (xp + xm0) = a * (2 ^ (r.val + 1) * a ^ m) := by
    have hsq : a * q + a * s + a = a * a ^ m := by
      have h1 : q + s + 1 = a ^ m := by dsimp only [s]; omega
      calc
        a * q + a * s + a = a * (q + s + 1) := by ring
        _ = a * a ^ m := by rw [h1]
    dsimp only [xp, xm0]
    calc
      a * (2 ^ (r.val + 1) * q + (2 ^ (r.val + 1) * c - 1) / a +
          (2 ^ (r.val + 1) * s + (2 ^ (r.val + 1) * (a - c) + 1) / a))
          = 2 ^ (r.val + 1) * (a * q) + a * ((2 ^ (r.val + 1) * c - 1) / a) +
              2 ^ (r.val + 1) * (a * s) + a * ((2 ^ (r.val + 1) * (a - c) + 1) / a) := by ring
      _ = 2 ^ (r.val + 1) * (a * q) + (2 ^ (r.val + 1) * c - 1) +
            2 ^ (r.val + 1) * (a * s) + (2 ^ (r.val + 1) * (a - c) + 1) := by rw [hp_div, hm_div]
      _ = a * (2 ^ (r.val + 1) * a ^ m) := by
            have hz : ((a * q + a * s + a : ℕ) : ℤ) = ((a * a ^ m : ℕ) : ℤ) := by
              exact_mod_cast hsq
            push_cast at hz
            zify [hpow_ge1, le_of_lt hc_lt]
            nlinarith [hz]
  have hsum_nat : xp + xm0 = 2 ^ (r.val + 1) * a ^ m := Nat.eq_of_mul_eq_mul_left ha_pos hsum_mul
  unfold aPreBranchSign aPreBranch
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hcf, hneg_div]
  change (xm0 : ZMod (a ^ m)) = -(xp : ZMod (a ^ m))
  apply eq_neg_of_add_eq_zero_left
  rw [← Nat.cast_add, add_comm xm0 xp, hsum_nat, Nat.cast_mul, ZMod.natCast_self, mul_zero]

/-- **Exact `(ax ± 1)` Negation Duality (`[DM2]`)**:
For EVERY odd `a ≥ 3`, EVERY `m : ℕ`, and EVERY `y : ZMod (a^m)`,
`h_m^{(a,-)}(-y) = h_m^{(a,+)}(y)` identically! -/
theorem aSyrDensitySign_neg_eq {a : ℕ} [NeZero a] (ha3 : 3 ≤ a) (haOdd : Odd a) :
    ∀ (m : ℕ) (y : ZMod (a ^ m)),
      aSyrDensitySign a false m (-y) = aSyrDensity a m y := by
  intro m
  induction m with
  | zero => intro y; rfl
  | succ m ih =>
    intro y
    change aSyrStepSign a false m (aSyrDensitySign a false m) (-y) =
      aSyrStep a m (aSyrDensity a m) y
    unfold aSyrStepSign aSyrStep
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have hmul_neg : ((2 : ZMod (a ^ (m + 1))) ^ aOrder a) ^ j.val * (-y) =
        -(((2 : ZMod (a ^ (m + 1))) ^ aOrder a) ^ j.val * y) := by ring
    rw [hmul_neg]
    unfold aBranchSign aBranch
    refine Finset.sum_congr rfl fun r _ => ?_
    have hiff := aResClass_neg_mod_iff ha3 haOdd r
      (((2 : ZMod (a ^ (m + 1))) ^ aOrder a) ^ j.val * y)
    split_ifs with hneg hpos1 hpos2
    · rw [aPreBranchSign_neg_eq ha3 haOdd r _ hpos1, ih]
    · exact absurd (hiff.mp hneg) hpos1
    · exact absurd (hiff.mpr hpos2) hneg
    · rfl

/-- **Exact `3`-Adic `3x ± 1` DFT Conjugation Theorem (`[DM2]`)**:
`dft3 m (h_m^-) ξ = starRingEnd ℂ (dft3 m (h_m^+) ξ)` identically for EVERY `m : ℕ`
and EVERY frequency `ξ : ZMod (3^m)`. -/
theorem dft3_aSyrDensitySign_false_eq_star (m : ℕ) (ξ : ZMod (3 ^ m)) :
    dft3 m (fun x => (aSyrDensitySign 3 false m x : ℂ)) ξ =
      starRingEnd ℂ (dft3 m (fun x => (aSyrDensity 3 m x : ℂ)) ξ) := by
  have haOdd3 : Odd 3 := ⟨1, rfl⟩
  unfold dft3
  rw [map_sum]
  let eneg : ZMod (3 ^ m) ≃ ZMod (3 ^ m) :=
    { toFun := Neg.neg
      invFun := Neg.neg
      left_inv := neg_neg
      right_inv := neg_neg }
  rw [← Equiv.sum_comp eneg
    (fun z => (aSyrDensitySign 3 false m z : ℂ) * e3 m (ξ * z))]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only [eneg, Equiv.coe_fn_mk]
  rw [aSyrDensitySign_neg_eq (by decide) haOdd3 m x, map_mul, Complex.conj_ofReal,
    e3_conj, show ξ * (-x) = -(ξ * x) by ring]

/-- Pointwise Fourier magnitude equality `‖c_m^{(3,-)}(ξ)‖ = ‖c_m^{(3,+)}(ξ)‖` (`[DM2]`). -/
theorem norm_dft3_aSyrDensitySign_false_eq (m : ℕ) (ξ : ZMod (3 ^ m)) :
    ‖dft3 m (fun x => (aSyrDensitySign 3 false m x : ℂ)) ξ‖ =
      ‖dft3 m (fun x => (aSyrDensity 3 m x : ℂ)) ξ‖ := by
  rw [dft3_aSyrDensitySign_false_eq_star m ξ, Complex.norm_conj]

/-- Identical Rényi participation ratio for `(3x - 1)` vs `(3x + 1)` (`[DM2]`). -/
theorem renyiPR_aSyrDensitySign_false_eq (m : ℕ) :
    renyiPR (fun x : ZMod (3 ^ m) => (aSyrDensitySign 3 false m x : ℂ)) =
      renyiPR (fun x : ZMod (3 ^ m) => (aSyrDensity 3 m x : ℂ)) := by
  have haOdd3 : Odd 3 := ⟨1, rfl⟩
  let eneg : ZMod (3 ^ m) ≃ ZMod (3 ^ m) :=
    { toFun := Neg.neg
      invFun := Neg.neg
      left_inv := neg_neg
      right_inv := neg_neg }
  have hl2 : renyiL2Sq (fun x : ZMod (3 ^ m) => (aSyrDensitySign 3 false m x : ℂ)) =
      renyiL2Sq (fun x : ZMod (3 ^ m) => (aSyrDensity 3 m x : ℂ)) := by
    unfold renyiL2Sq
    rw [← Equiv.sum_comp eneg (fun z => ‖(aSyrDensitySign 3 false m z : ℂ)‖ ^ 2)]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [eneg, Equiv.coe_fn_mk]
    rw [aSyrDensitySign_neg_eq (by decide) haOdd3 m x]
  have hl4 : renyiL4Sum (fun x : ZMod (3 ^ m) => (aSyrDensitySign 3 false m x : ℂ)) =
      renyiL4Sum (fun x : ZMod (3 ^ m) => (aSyrDensity 3 m x : ℂ)) := by
    unfold renyiL4Sum
    rw [← Equiv.sum_comp eneg (fun z => ‖(aSyrDensitySign 3 false m z : ℂ)‖ ^ 4)]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [eneg, Equiv.coe_fn_mk]
    rw [aSyrDensitySign_neg_eq (by decide) haOdd3 m x]
  unfold renyiPR
  rw [hl2, hl4]

/-! ### `S_k` Affine Shift `x ↦ 4 x + 1` & `[DL2]` Bottleneck Fixed Point `x_* = -(a - 2)⁻¹` -/

/-- `S_k` affine shift `x ↦ 4 * x + 1` on `ZMod N`. -/
def syrShift41 (N : ℕ) (x : ZMod N) : ZMod N :=
  4 * x + 1

theorem isUnit_four_of_odd {a : ℕ} [NeZero a] (haOdd : Odd a) (m : ℕ) :
    IsUnit (4 : ZMod (a ^ m)) := by
  have hcop : Nat.Coprime 4 (a ^ m) := by
    refine Nat.Coprime.pow_right m ?_
    rcases haOdd with ⟨j, rfl⟩
    have h2 : Nat.Coprime 2 (2 * j + 1) :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    simpa only [show 4 = 2 ^ 2 by decide] using h2.pow_left 2
  exact (ZMod.isUnit_iff_coprime 4 (a ^ m)).mpr hcop

/-- Multiplication by `(4 : ZMod (a^m))` is a bijection on `(ZMod (a^m))ˣ` for every odd `a`. -/
theorem mul_four_bijective_units {a : ℕ} [NeZero a] (haOdd : Odd a) (m : ℕ) :
    Function.Bijective (fun u : (ZMod (a ^ m))ˣ => (isUnit_four_of_odd haOdd m).unit * u) :=
  (Equiv.mulLeft (isUnit_four_of_odd haOdd m).unit).bijective

/-- Exact bijection `ZMod (a^m) ≃ ZMod (a^m)` induced by `x ↦ 4 * x + 1` for every odd `a`. -/
noncomputable def syrShift41Equiv {a : ℕ} [NeZero a] (haOdd : Odd a) (m : ℕ) :
    ZMod (a ^ m) ≃ ZMod (a ^ m) :=
  let u4 := (isUnit_four_of_odd haOdd m).unit
  { toFun := syrShift41 (a ^ m)
    invFun := fun y => (u4⁻¹ : (ZMod (a ^ m))ˣ) * (y - 1)
    left_inv := fun x => by
      dsimp only [syrShift41]
      have hu4 : (u4 : ZMod (a ^ m)) = 4 := (isUnit_four_of_odd haOdd m).unit_spec
      calc
        ((u4⁻¹ : (ZMod (a ^ m))ˣ) : ZMod (a ^ m)) * (4 * x + 1 - 1)
            = ((u4⁻¹ : (ZMod (a ^ m))ˣ) : ZMod (a ^ m)) * ((u4 : ZMod (a ^ m)) * x) := by
              rw [hu4]; ring
        _ = (((u4⁻¹ * u4 : (ZMod (a ^ m))ˣ) : ZMod (a ^ m))) * x := by
              rw [Units.val_mul]; ring
        _ = x := by rw [inv_mul_cancel, Units.val_one, one_mul]
    right_inv := fun y => by
      dsimp only [syrShift41]
      have hu4 : (u4 : ZMod (a ^ m)) = 4 := (isUnit_four_of_odd haOdd m).unit_spec
      calc
        4 * (((u4⁻¹ : (ZMod (a ^ m))ˣ) : ZMod (a ^ m)) * (y - 1)) + 1
            = ((u4 : ZMod (a ^ m)) * ((u4⁻¹ : (ZMod (a ^ m))ˣ) : ZMod (a ^ m))) * (y - 1) + 1 := by
              rw [hu4]; ring
        _ = (((u4 * u4⁻¹ : (ZMod (a ^ m))ˣ) : ZMod (a ^ m))) * (y - 1) + 1 := by
              rw [Units.val_mul]
        _ = y := by rw [mul_inv_cancel, Units.val_one, one_mul, sub_add_cancel] }

/-- **Haar `L^2` Isometry of `S_k` (`x ↦ 4 * x + 1`)**:
`haarNormSq (a^m) (f ∘ syrShift41 (a^m)) = haarNormSq (a^m) f` for every odd `a` and all `m`. -/
theorem haarNormSq_comp_syrShift41 {a : ℕ} [NeZero a] (haOdd : Odd a) (m : ℕ)
    (f : ZMod (a ^ m) → ℝ) :
    haarNormSq (a ^ m) (fun x => f (syrShift41 (a ^ m) x)) = haarNormSq (a ^ m) f := by
  unfold haarNormSq
  congr 1
  exact Equiv.sum_comp (syrShift41Equiv haOdd m) (fun z => (f z) ^ 2)

/-- Exact `v = 1` bottleneck fixed point `x_* := -((a - 2)⁻¹)` in `ZMod (a^m)` (`[DL2]`). -/
noncomputable def syrFixedPt (a m : ℕ) : ZMod (a ^ m) :=
  -(((a - 2 : ℕ) : ZMod (a ^ m))⁻¹)

theorem coprime_sub_two_of_odd {a : ℕ} (ha3 : 3 ≤ a) (haOdd : Odd a) :
    Nat.Coprime (a - 2) a := by
  refine Nat.coprime_of_dvd fun p hp hpa2 hpa => ?_
  have h2 : p ∣ 2 := by
    have heq : (a - 2) + 2 = a := by omega
    exact (Nat.dvd_add_right hpa2).mp (by rwa [heq])
  have hp2 : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp h2).resolve_left hp.ne_one
  subst hp2
  rcases haOdd with ⟨j, rfl⟩
  omega

theorem isUnit_sub_two_mod_pow {a : ℕ} [NeZero a] (ha3 : 3 ≤ a) (haOdd : Odd a) (m : ℕ) :
    IsUnit ((a - 2 : ℕ) : ZMod (a ^ m)) :=
  (ZMod.isUnit_iff_coprime (a - 2) (a ^ m)).mpr ((coprime_sub_two_of_odd ha3 haOdd).pow_right m)

/-- **Fixed-Point Equation (`[DL2]`)**: `a * x_* + 1 = 2 * x_*` in `ZMod (a^m)` for every odd `a ≥ 3`. -/
theorem syrFixedPt_spec {a : ℕ} [NeZero a] (ha3 : 3 ≤ a) (haOdd : Odd a) (m : ℕ) :
    ((a : ZMod (a ^ m)) * syrFixedPt a m + 1) = 2 * syrFixedPt a m := by
  unfold syrFixedPt
  have hu := isUnit_sub_two_mod_pow ha3 haOdd m
  have hmul : ((a - 2 : ℕ) : ZMod (a ^ m)) * (((a - 2 : ℕ) : ZMod (a ^ m))⁻¹) = 1 :=
    ZMod.mul_inv_of_unit _ hu
  have hdiff : ((a : ZMod (a ^ m)) - 2) = ((a - 2 : ℕ) : ZMod (a ^ m)) := by
    have ha2 : 2 ≤ a := by omega
    rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_sub ha2]
  calc
    (a : ZMod (a ^ m)) * (-(((a - 2 : ℕ) : ZMod (a ^ m))⁻¹)) + 1
        = 2 * (-(((a - 2 : ℕ) : ZMod (a ^ m))⁻¹)) -
            (((a : ZMod (a ^ m)) - 2) * (((a - 2 : ℕ) : ZMod (a ^ m))⁻¹) - 1) := by ring
    _ = 2 * (-(((a - 2 : ℕ) : ZMod (a ^ m))⁻¹)) - (1 - 1) := by rw [hdiff, hmul]
    _ = 2 * (-(((a - 2 : ℕ) : ZMod (a ^ m))⁻¹)) := by ring

@[simp]
theorem syrFixedPt_three (m : ℕ) : syrFixedPt 3 m = -1 := by
  unfold syrFixedPt
  simp

private lemma projModPow_syrFixedPt {a : ℕ} [NeZero a] (ha3 : 3 ≤ a) (haOdd : Odd a) (m : ℕ) :
    projModPow a m (syrFixedPt a (m + 1)) = syrFixedPt a m := by
  have hu := isUnit_sub_two_mod_pow ha3 haOdd m
  have hmul : ((a - 2 : ℕ) : ZMod (a ^ m)) * (((a - 2 : ℕ) : ZMod (a ^ m))⁻¹) = 1 :=
    ZMod.mul_inv_of_unit _ hu
  have hspec := congrArg (projModPow a m) (syrFixedPt_spec ha3 haOdd (m + 1))
  simp only [map_add, map_mul, map_one, map_natCast, map_ofNat] at hspec
  have heq0 : ((a - 2 : ℕ) : ZMod (a ^ m)) * projModPow a m (syrFixedPt a (m + 1)) + 1 = 0 := by
    have ha2 : 2 ≤ a := by omega
    have hdiff : ((a : ZMod (a ^ m)) - 2) = ((a - 2 : ℕ) : ZMod (a ^ m)) := by
      rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_sub ha2]
    rw [← hdiff]
    calc
      ((a : ZMod (a ^ m)) - 2) * projModPow a m (syrFixedPt a (m + 1)) + 1
          = ((a : ZMod (a ^ m)) * projModPow a m (syrFixedPt a (m + 1)) + 1) -
              2 * projModPow a m (syrFixedPt a (m + 1)) := by ring
      _ = 0 := by rw [hspec, sub_self]
  calc
    projModPow a m (syrFixedPt a (m + 1))
        = 1 * projModPow a m (syrFixedPt a (m + 1)) := (one_mul _).symm
    _ = (((a - 2 : ℕ) : ZMod (a ^ m))⁻¹ * ((a - 2 : ℕ) : ZMod (a ^ m))) *
          projModPow a m (syrFixedPt a (m + 1)) := by
          rw [mul_comm _ ((a - 2 : ℕ) : ZMod (a ^ m)), hmul]
    _ = ((a - 2 : ℕ) : ZMod (a ^ m))⁻¹ *
          ((((a - 2 : ℕ) : ZMod (a ^ m)) * projModPow a m (syrFixedPt a (m + 1)) + 1) - 1) := by
          ring
    _ = -(((a - 2 : ℕ) : ZMod (a ^ m))⁻¹) := by rw [heq0]; ring
    _ = syrFixedPt a m := rfl

private lemma syrFixedPt_mod_a {a : ℕ} [NeZero a] (ha3 : 3 ≤ a) (haOdd : Odd a) (m : ℕ) :
    (syrFixedPt a (m + 1)).val % a = aResClass a ⟨0, aOrder_pos ha3 haOdd⟩ := by
  have hdvd : a ∣ a ^ (m + 1) := dvd_pow_self a (Nat.succ_ne_zero m)
  let π := ZMod.castHom hdvd (ZMod a)
  have hspec := congrArg π (syrFixedPt_spec ha3 haOdd (m + 1))
  simp only [map_add, map_mul, map_one, map_natCast, map_ofNat] at hspec
  rw [ZMod.natCast_self, zero_mul, zero_add] at hspec
  have hcop : Nat.Coprime 2 a := by
    rcases haOdd with ⟨j, rfl⟩
    exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hu2 : IsUnit (2 : ZMod a) := (ZMod.isUnit_iff_coprime 2 a).mpr hcop
  have h2inv : (2 : ZMod a)⁻¹ * 2 = 1 := by rw [mul_comm]; exact ZMod.mul_inv_of_unit _ hu2
  have hpi_eq : π (syrFixedPt a (m + 1)) = (2 : ZMod a)⁻¹ := by
    calc
      π (syrFixedPt a (m + 1))
          = ((2 : ZMod a)⁻¹ * 2) * π (syrFixedPt a (m + 1)) := by rw [h2inv, one_mul]
      _ = (2 : ZMod a)⁻¹ * (2 * π (syrFixedPt a (m + 1))) := by ring
      _ = (2 : ZMod a)⁻¹ := by rw [← hspec, mul_one]
  have hcast : (((syrFixedPt a (m + 1)).val : ℕ) : ZMod a) = π (syrFixedPt a (m + 1)) := by
    change (((syrFixedPt a (m + 1)).val : ℕ) : ZMod a) =
      (ZMod.castHom hdvd (ZMod a)) (syrFixedPt a (m + 1))
    conv_rhs => rw [← ZMod.natCast_zmod_val (syrFixedPt a (m + 1))]
    rw [map_natCast]
  rw [hpi_eq] at hcast
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast] at hval
  simpa only [aResClass, zero_add, pow_one] using hval

private lemma aPreBranch_zero_syrFixedPt {a : ℕ} [NeZero a] (ha3 : 3 ≤ a) (haOdd : Odd a) (m : ℕ) :
    aPreBranch a m ⟨0, aOrder_pos ha3 haOdd⟩ (syrFixedPt a (m + 1)) = syrFixedPt a m := by
  have ha_pos : 0 < a := by omega
  set y := syrFixedPt a (m + 1)
  set c0 := aResClass a ⟨0, aOrder_pos ha3 haOdd⟩
  have ⟨hc_pos, hc_lt⟩ := aResClass_pos ha3 haOdd ⟨0, aOrder_pos ha3 haOdd⟩
  have hymod : y.val % a = c0 := syrFixedPt_mod_a ha3 haOdd m
  have hcop : Nat.Coprime 2 a := by
    rcases haOdd with ⟨j, rfl⟩
    exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hu2 : IsUnit (2 : ZMod a) := (ZMod.isUnit_iff_coprime 2 a).mpr hcop
  have hmul2c : ((2 * c0 : ℕ) : ZMod a) = 1 := by
    push_cast
    change (2 : ZMod a) * (((2 : ZMod a)⁻¹ ^ (0 + 1)).val : ZMod a) = 1
    rw [ZMod.natCast_zmod_val, zero_add, pow_one, ZMod.mul_inv_of_unit _ hu2]
  have hdvd_2c : a ∣ 2 * c0 - 1 := by
    refine (ZMod.natCast_eq_zero_iff _ a).mp ?_
    have hge : 1 ≤ 2 * c0 := by omega
    have hadd : ((2 * c0 - 1 : ℕ) : ZMod a) + 1 = (0 : ZMod a) + 1 := by
      calc
        ((2 * c0 - 1 : ℕ) : ZMod a) + 1
            = ((2 * c0 - 1 + 1 : ℕ) : ZMod a) := by push_cast; rfl
        _ = (0 : ZMod a) + 1 := by rw [Nat.sub_add_cancel hge, hmul2c, zero_add]
    exact add_right_cancel hadd
  have hdiv_2c : a * ((2 * c0 - 1) / a) = 2 * c0 - 1 := Nat.mul_div_cancel' hdvd_2c
  set x0 : ℕ := 2 ^ (0 + 1) * (y.val / a) + (2 ^ (0 + 1) * c0 - 1) / a
  have hy_decomp : y.val = (y.val / a) * a + c0 := by
    have := Nat.div_add_mod y.val a
    linarith [mul_comm (y.val / a) a]
  have hx0_mul : a * x0 = 2 * y.val - 1 := by
    dsimp only [x0]
    simp only [zero_add, pow_one]
    calc
      a * (2 * (y.val / a) + (2 * c0 - 1) / a)
          = 2 * ((y.val / a) * a) + a * ((2 * c0 - 1) / a) := by ring
      _ = 2 * ((y.val / a) * a) + (2 * c0 - 1) := by rw [hdiv_2c]
      _ = 2 * y.val - 1 := by omega
  have hy_ge1 : 1 ≤ y.val := by omega
  have hspec := syrFixedPt_spec ha3 haOdd (m + 1)
  change ((a : ZMod (a ^ (m + 1))) * y + 1) = 2 * y at hspec
  have hdvd_y : a ^ (m + 1) ∣ (a - 2) * y.val + 1 := by
    refine (ZMod.natCast_eq_zero_iff _ (a ^ (m + 1))).mp ?_
    have ha2 : 2 ≤ a := by omega
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub ha2, ZMod.natCast_zmod_val, Nat.cast_one]
    calc
      ((a : ZMod (a ^ (m + 1))) - 2) * y + 1
          = ((a : ZMod (a ^ (m + 1))) * y + 1) - 2 * y := by ring
      _ = 0 := by rw [hspec, sub_self]
  rcases hdvd_y with ⟨k, hk⟩
  have hnat_mul : a * (x0 + k * a ^ m) = a * y.val := by
    have ha2 : 2 ≤ a := by omega
    have h2y : 1 ≤ 2 * y.val := by omega
    set ny := y.val
    have hk_y : (a - 2) * ny + 1 + (2 * ny - 1) = a * ny := by
      zify [ha2, h2y]
      ring
    calc
      a * (x0 + k * a ^ m) = a * x0 + k * (a * a ^ m) := by ring
      _ = (2 * ny - 1) + a ^ (m + 1) * k := by rw [hx0_mul, ← pow_succ', mul_comm k _]
      _ = (2 * ny - 1) + ((a - 2) * ny + 1) := by rw [← hk]
      _ = a * ny := by linarith [hk_y]
  have hnat_eq : x0 + k * a ^ m = y.val := Nat.eq_of_mul_eq_mul_left ha_pos hnat_mul
  have hcast : ((x0 : ℕ) : ZMod (a ^ m)) = ((y.val : ℕ) : ZMod (a ^ m)) := by
    have h := congrArg (fun n : ℕ => (n : ZMod (a ^ m))) hnat_eq
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero] at h
    exact h
  have hproj_y : ((y.val : ℕ) : ZMod (a ^ m)) = projModPow a m y := by
    change ((y.val : ℕ) : ZMod (a ^ m)) = (ZMod.castHom _ (ZMod (a ^ m))) y
    conv_rhs => rw [← ZMod.natCast_zmod_val y]
    rw [map_natCast]
  unfold aPreBranch
  change ((x0 : ℕ) : ZMod (a ^ m)) = syrFixedPt a m
  rw [hcast, hproj_y]
  exact projModPow_syrFixedPt ha3 haOdd m

/-- **Exact Bottleneck Peak Growth Theorem (`[DL2]`)**:
For EVERY odd `a ≥ 3` and EVERY `m : ℕ`, the `v = 1` fixed point `x_* = -(a - 2)⁻¹` satisfies
`((a : ℝ) / 2) ^ m ≤ h_m^{(a)}(x_*)`. -/
theorem syrFixedPt_density_ge_pow {a : ℕ} [NeZero a] (ha3 : 3 ≤ a) (haOdd : Odd a) (m : ℕ) :
    ((a : ℝ) / 2) ^ m ≤ aSyrDensity a m (syrFixedPt a m) := by
  induction m with
  | zero =>
    simp [aSyrDensity]
  | succ m ih =>
    set y := syrFixedPt a (m + 1)
    have hfeq : aSyrDensity a (m + 1) y =
        (2 : ℝ)⁻¹ ^ aOrder a *
            aSyrDensity a (m + 1) ((2 : ZMod (a ^ (m + 1))) ^ aOrder a * y) +
          aBranch a m (aSyrDensity a m) y :=
      aSyrStep_functional_eq ha3 haOdd m (aSyrDensity a m) y
    have hshift_nn : 0 ≤ (2 : ℝ)⁻¹ ^ aOrder a *
        aSyrDensity a (m + 1) ((2 : ZMod (a ^ (m + 1))) ^ aOrder a * y) :=
      mul_nonneg (by positivity) (aSyrDensity_nonneg ha3 haOdd (m + 1) _)
    have hr0_le :
        (a : ℝ) * (2 : ℝ)⁻¹ ^ (0 + 1) * aSyrDensity a m (syrFixedPt a m) ≤
          aBranch a m (aSyrDensity a m) y := by
      unfold aBranch
      set r0 : Fin (aOrder a) := ⟨0, aOrder_pos ha3 haOdd⟩
      have hcond : y.val % a = aResClass a r0 := syrFixedPt_mod_a ha3 haOdd m
      have hterm_eq :
          (if y.val % a = aResClass a r0 then
            (a : ℝ) * (2 : ℝ)⁻¹ ^ (r0.val + 1) * aSyrDensity a m (aPreBranch a m r0 y)
          else 0) =
            (a : ℝ) * (2 : ℝ)⁻¹ ^ (0 + 1) * aSyrDensity a m (syrFixedPt a m) := by
        simp only [hcond, ↓reduceIte]
        rw [aPreBranch_zero_syrFixedPt ha3 haOdd m]
      rw [← hterm_eq]
      exact Finset.single_le_sum (f := fun r : Fin (aOrder a) =>
        if y.val % a = aResClass a r then
          (a : ℝ) * (2 : ℝ)⁻¹ ^ (r.val + 1) * aSyrDensity a m (aPreBranch a m r y)
        else 0) (fun r _ => by
        split_ifs
        · exact mul_nonneg (by positivity) (aSyrDensity_nonneg ha3 haOdd m _)
        · exact le_rfl) (Finset.mem_univ r0)
    have hmul_le : ((a : ℝ) / 2) ^ (m + 1) ≤
        (a : ℝ) * (2 : ℝ)⁻¹ ^ (0 + 1) * aSyrDensity a m (syrFixedPt a m) := by
      rw [pow_succ', show ((a : ℝ) * (2 : ℝ)⁻¹ ^ (0 + 1)) = (a : ℝ) / 2 by ring]
      exact mul_le_mul_of_nonneg_left ih (by positivity)
    linarith [hfeq, hshift_nn, hr0_le, hmul_le]

end SignedSyrAndBottleneck

/-!
===============================================================================
PART 4: CERTIFIED FINITE-LEVEL CHECKPOINTS (`a = 3`, `m = 1, 2, 3`)
        & MASTER CAPSTONE
===============================================================================
-/

section FiniteCheckpointsAndMaster

/-- Fixed-point uniqueness for `aSyrStep`: any solution to `v y = 2^{-d} v (2^d y) + b_m(y)`
equals `aSyrStep a m h` identically on `ZMod (a^{m+1})`. -/
theorem aSyrStep_eq_of_functional_eq {a : ℕ} [NeZero a] (ha3 : 3 ≤ a) (haOdd : Odd a)
    (m : ℕ) (h : ZMod (a ^ m) → ℝ) (v : ZMod (a ^ (m + 1)) → ℝ)
    (hv : ∀ y : ZMod (a ^ (m + 1)),
      v y = (2 : ℝ)⁻¹ ^ aOrder a * v ((2 : ZMod (a ^ (m + 1))) ^ aOrder a * y) +
        aBranch a m h y) :
    ∀ y : ZMod (a ^ (m + 1)), aSyrStep a m h y = v y := by
  set d := aOrder a
  set u : ZMod (a ^ (m + 1)) := (2 : ZMod (a ^ (m + 1))) ^ d
  have hstep : ∀ y : ZMod (a ^ (m + 1)),
      aSyrStep a m h y - v y = (2 : ℝ)⁻¹ ^ d * (aSyrStep a m h (u * y) - v (u * y)) := by
    intro y
    have hs := aSyrStep_functional_eq ha3 haOdd m h y
    have hy := hv y
    linarith
  have hpow : ∀ j : ℕ, ∀ y : ZMod (a ^ (m + 1)),
      aSyrStep a m h y - v y =
        ((2 : ℝ)⁻¹ ^ d) ^ j * (aSyrStep a m h (u ^ j * y) - v (u ^ j * y)) := by
    intro j
    induction j with
    | zero => intro y; simp
    | succ j hj =>
      intro y
      have hu_eq : u ^ j * (u * y) = u ^ (j + 1) * y := by
        rw [← mul_assoc, ← pow_succ]
      rw [hstep y, hj (u * y), hu_eq, ← mul_assoc, ← pow_succ']
  intro y
  set L := aShiftOrder a m
  have hL_pos : 0 < L := aShiftOrder_pos ha3 haOdd m
  have huL : u ^ L = 1 := pow_orderOf_eq_one u
  have heq := hpow L y
  rw [huL, one_mul] at heq
  have hd_pos : 0 < d := aOrder_pos ha3 haOdd
  have hpow_lt1 : ((2 : ℝ)⁻¹ ^ d) ^ L < 1 :=
    pow_lt_one₀ (by positivity)
      (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt hd_pos))
      (Nat.ne_of_gt hL_pos)
  have h1m_ne : (1 - ((2 : ℝ)⁻¹ ^ d) ^ L) ≠ 0 := by linarith
  have hzero : (1 - ((2 : ℝ)⁻¹ ^ d) ^ L) * (aSyrStep a m h y - v y) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left h1m_ne)

/-- Canonical `ZMod N ≃ Fin N` bijection for `NeZero N`. -/
def zmodFinEquiv (N : ℕ) [NeZero N] : ZMod N ≃ Fin N where
  toFun x := ⟨x.val, ZMod.val_lt x⟩
  invFun i := (i.val : ZMod N)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)

private theorem aSyrDensity_three_eq_of_qTable {m : ℕ}
    (hPrev : Fin (3 ^ m) → ℚ) (v : Fin (3 ^ (m + 1)) → ℚ)
    (hh : ∀ x : ZMod (3 ^ m), aSyrDensity 3 m x = ((hPrev (zmodFinEquiv (3 ^ m) x) : ℚ) : ℝ))
    (hvq : ∀ k : Fin (3 ^ (m + 1)),
      v k =
        (1 / 4 : ℚ) * v ⟨(4 * k.val) % 3 ^ (m + 1), Nat.mod_lt _ (by positivity)⟩ +
        (if k.val % 3 = 2 then
          (3 / 2 : ℚ) * hPrev ⟨(2 * (k.val / 3) + 1) % 3 ^ m, Nat.mod_lt _ (by positivity)⟩
        else 0) +
        (if k.val % 3 = 1 then
          (3 / 4 : ℚ) * hPrev ⟨(4 * (k.val / 3) + 1) % 3 ^ m, Nat.mod_lt _ (by positivity)⟩
        else 0)) :
    ∀ y : ZMod (3 ^ (m + 1)),
      aSyrDensity 3 (m + 1) y = ((v (zmodFinEquiv (3 ^ (m + 1)) y) : ℚ) : ℝ) := by
  have haOdd3 : Odd 3 := ⟨1, rfl⟩
  let vr : ZMod (3 ^ (m + 1)) → ℝ := fun y => ((v (zmodFinEquiv (3 ^ (m + 1)) y) : ℚ) : ℝ)
  have hfeq : ∀ y : ZMod (3 ^ (m + 1)),
      vr y = (2 : ℝ)⁻¹ ^ aOrder 3 * vr ((2 : ZMod (3 ^ (m + 1))) ^ aOrder 3 * y) +
        aBranch 3 m (aSyrDensity 3 m) y := by
    intro y
    rw [aOrder_three, aBranch_three_explicit]
    have h4val : zmodFinEquiv (3 ^ (m + 1)) ((2 : ZMod (3 ^ (m + 1))) ^ 2 * y) =
        ⟨(4 * y.val) % 3 ^ (m + 1), Nat.mod_lt _ (by positivity)⟩ := by
      apply Fin.ext
      change ((2 : ZMod (3 ^ (m + 1))) ^ 2 * y).val = (4 * y.val) % 3 ^ (m + 1)
      have hcast : (2 : ZMod (3 ^ (m + 1))) ^ 2 * y =
          ((4 * y.val : ℕ) : ZMod (3 ^ (m + 1))) := by
        push_cast; rw [ZMod.natCast_zmod_val]; ring
      rw [hcast, ZMod.val_natCast]
    have hx2 : zmodFinEquiv (3 ^ m) (((2 * (y.val / 3) + 1 : ℕ) : ZMod (3 ^ m))) =
        ⟨(2 * (y.val / 3) + 1) % 3 ^ m, Nat.mod_lt _ (by positivity)⟩ := by
      apply Fin.ext
      change (((2 * (y.val / 3) + 1 : ℕ) : ZMod (3 ^ m))).val = (2 * (y.val / 3) + 1) % 3 ^ m
      rw [ZMod.val_natCast]
    have hx4 : zmodFinEquiv (3 ^ m) (((4 * (y.val / 3) + 1 : ℕ) : ZMod (3 ^ m))) =
        ⟨(4 * (y.val / 3) + 1) % 3 ^ m, Nat.mod_lt _ (by positivity)⟩ := by
      apply Fin.ext
      change (((4 * (y.val / 3) + 1 : ℕ) : ZMod (3 ^ m))).val = (4 * (y.val / 3) + 1) % 3 ^ m
      rw [ZMod.val_natCast]
    have h14 : (2 : ℝ)⁻¹ ^ 2 = (1 / 4 : ℝ) := by norm_num
    have hq_real := congrArg (fun q : ℚ => (q : ℝ)) (hvq (zmodFinEquiv (3 ^ (m + 1)) y))
    simp only [zmodFinEquiv, Equiv.coe_fn_mk] at hq_real
    dsimp only [vr]
    rw [h4val, hh _, hx2, hh _, hx4, h14]
    change ((v ⟨y.val, ZMod.val_lt y⟩ : ℚ) : ℝ) = _
    by_cases h2 : y.val % 3 = 2 <;> by_cases h1 : y.val % 3 = 1 <;>
      simp [h2, h1] at hq_real ⊢ <;> norm_num at hq_real ⊢ <;> linarith [hq_real]
  intro y
  change aSyrStep 3 m (aSyrDensity 3 m) y = vr y
  exact aSyrStep_eq_of_functional_eq (by decide) haOdd3 m (aSyrDensity 3 m) vr hfeq y

private lemma haarNormSq_eq_rat_cast {N : ℕ} [NeZero N] {f : ZMod N → ℝ} {q : Fin N → ℚ}
    (hf : ∀ x : ZMod N, f x = ((q (zmodFinEquiv N x) : ℚ) : ℝ))
    {ans : ℚ} (hq : ((N : ℚ)⁻¹ * ∑ k : Fin N, (q k) ^ 2) = ans) :
    haarNormSq N f = (ans : ℝ) := by
  unfold haarNormSq
  have hsum : ∑ x : ZMod N, (f x) ^ 2 = ∑ k : Fin N, ((q k : ℚ) : ℝ) ^ 2 := by
    rw [← Equiv.sum_comp (zmodFinEquiv N).symm (fun x => (f x) ^ 2)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hf, Equiv.apply_symm_apply]
  rw [hsum]
  have hcast := congrArg (fun r : ℚ => (r : ℝ)) hq
  push_cast at hcast
  exact hcast

private lemma renyiPR_eq_rat_cast {N : ℕ} [NeZero N] {f : ZMod N → ℂ} {q : Fin N → ℚ}
    (hf : ∀ x : ZMod N, f x = (((q (zmodFinEquiv N x) : ℚ) : ℝ) : ℂ))
    {ans : ℚ}
    (hq : ((∑ k : Fin N, (q k) ^ 2) ^ 2 / (∑ k : Fin N, (q k) ^ 4)) = ans) :
    renyiPR f = (ans : ℝ) := by
  have hl2 : renyiL2Sq f = ∑ k : Fin N, ((q k : ℚ) : ℝ) ^ 2 := by
    unfold renyiL2Sq
    rw [← Equiv.sum_comp (zmodFinEquiv N).symm (fun x => ‖f x‖ ^ 2)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hf, Equiv.apply_symm_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hl4 : renyiL4Sum f = ∑ k : Fin N, ((q k : ℚ) : ℝ) ^ 4 := by
    unfold renyiL4Sum
    rw [← Equiv.sum_comp (zmodFinEquiv N).symm (fun x => ‖f x‖ ^ 4)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hf, Equiv.apply_symm_apply, Complex.norm_real, Real.norm_eq_abs]
    have h4 : |((q k : ℚ) : ℝ)| ^ 4 = ((q k : ℚ) : ℝ) ^ 4 := by
      calc
        |((q k : ℚ) : ℝ)| ^ 4 = (|((q k : ℚ) : ℝ)| ^ 2) ^ 2 := by ring
        _ = (((q k : ℚ) : ℝ) ^ 2) ^ 2 := by rw [sq_abs]
        _ = ((q k : ℚ) : ℝ) ^ 4 := by ring
    exact h4
  unfold renyiPR
  rw [hl2, hl4]
  have hcast := congrArg (fun r : ℚ => (r : ℝ)) hq
  push_cast at hcast
  exact hcast

/-- Exact `ℚ` lookup table for `h_0 = aSyrDensity 3 0` (`Fin 1`). -/
def h0Q : Fin 1 → ℚ := fun _ => 1

/-- Exact `ℚ` lookup table for `h_1 = aSyrDensity 3 1` (`Fin 3`): `[0, 1, 2]`. -/
def h1Q : Fin 3 → ℚ := fun k =>
  match k.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | _ => 0

/-- Exact `ℚ` lookup table for `h_2 = aSyrDensity 3 2` (`Fin 9`):
`[0, 8/7, 16/7, 0, 11/7, 4/7, 0, 2/7, 22/7]`. -/
def h2Q : Fin 9 → ℚ := fun k =>
  match k.val with
  | 0 => 0
  | 1 => 8 / 7
  | 2 => 16 / 7
  | 3 => 0
  | 4 => 11 / 7
  | 5 => 4 / 7
  | 6 => 0
  | 7 => 2 / 7
  | 8 => 22 / 7
  | _ => 0

/-- Exact `ℚ` lookup table for `h_3 = aSyrDensity 3 3` (`Fin 27`). -/
def h3Q : Fin 27 → ℚ := fun k =>
  match k.val with
  | 0 => 0
  | 1 => 1376 / 1387
  | 2 => 2752 / 1387
  | 3 => 0
  | 4 => 5240 / 9709
  | 5 => 8632 / 9709
  | 6 => 0
  | 7 => 344 / 1387
  | 8 => 10480 / 9709
  | 9 => 0
  | 10 => 17264 / 9709
  | 11 => 12784 / 9709
  | 12 => 0
  | 13 => 23285 / 9709
  | 14 => 688 / 1387
  | 15 => 0
  | 16 => 4316 / 9709
  | 17 => 34492 / 9709
  | 18 => 0
  | 19 => 6392 / 9709
  | 20 => 34528 / 9709
  | 21 => 0
  | 22 => 17246 / 9709
  | 23 => 3196 / 9709
  | 24 => 0
  | 25 => 1598 / 9709
  | 26 => 46570 / 9709
  | _ => 0

theorem aSyrDensity_three_zero_eq (x : ZMod (3 ^ 0)) :
    aSyrDensity 3 0 x = ((h0Q (zmodFinEquiv (3 ^ 0) x) : ℚ) : ℝ) := by
  simp [aSyrDensity, h0Q]

theorem aSyrDensity_three_one_eq (y : ZMod (3 ^ 1)) :
    aSyrDensity 3 1 y = ((h1Q (zmodFinEquiv (3 ^ 1) y) : ℚ) : ℝ) := by
  refine aSyrDensity_three_eq_of_qTable h0Q h1Q aSyrDensity_three_zero_eq (fun k => ?_) y
  fin_cases k <;> simp [h0Q, h1Q] <;> norm_num

theorem aSyrDensity_three_two_eq (y : ZMod (3 ^ 2)) :
    aSyrDensity 3 2 y = ((h2Q (zmodFinEquiv (3 ^ 2) y) : ℚ) : ℝ) := by
  refine aSyrDensity_three_eq_of_qTable h1Q h2Q aSyrDensity_three_one_eq (fun k => ?_) y
  fin_cases k <;> simp [h1Q, h2Q] <;> norm_num

theorem aSyrDensity_three_three_eq (y : ZMod (3 ^ 3)) :
    aSyrDensity 3 3 y = ((h3Q (zmodFinEquiv (3 ^ 3) y) : ℚ) : ℝ) := by
  refine aSyrDensity_three_eq_of_qTable h2Q h3Q aSyrDensity_three_two_eq (fun k => ?_) y
  fin_cases k <;> simp [h2Q, h3Q] <;> norm_num

/-- Certified `m = 1` variance `‖h_1 - 1‖_2^2 = 2 / 3` and Rényi PR `25 / 17`. -/
theorem checkpoint_m1 :
    haarNormSq (3 ^ 1) (fun x => aSyrDensity 3 1 x - 1) = 2 / 3 ∧
      renyiPR (fun x : ZMod (3 ^ 1) => (aSyrDensity 3 1 x : ℂ)) = 25 / 17 := by
  constructor
  · have h := haarNormSq_eq_rat_cast (N := 3 ^ 1)
      (f := fun x => aSyrDensity 3 1 x - 1) (q := fun k => h1Q k - 1)
      (fun x => by rw [aSyrDensity_three_one_eq x]; push_cast; rfl)
      (ans := (2 / 3 : ℚ)) (by
        rw [show ((3 ^ 1 : ℕ) : ℚ) = 3 by norm_num]
        simp [Fin.sum_univ_succ, h1Q]; norm_num)
    simpa [show ((2 / 3 : ℚ) : ℝ) = (2 / 3 : ℝ) by norm_num] using h
  · have h := renyiPR_eq_rat_cast (N := 3 ^ 1)
      (f := fun x : ZMod (3 ^ 1) => (aSyrDensity 3 1 x : ℂ)) (q := h1Q)
      (fun x => by rw [aSyrDensity_three_one_eq x])
      (ans := (25 / 17 : ℚ)) (by simp [Fin.sum_univ_succ, h1Q]; norm_num)
    simpa [show ((25 / 17 : ℚ) : ℝ) = (25 / 17 : ℝ) by norm_num] using h

/-- Certified `m = 2` variance `‖h_2 - 1‖_2^2 = 8 / 7`, shell `‖Δ_2‖_2^2 = 10 / 21`,
and Rényi PR `42525 / 15181`. -/
theorem checkpoint_m2 :
    haarNormSq (3 ^ 2) (fun x => aSyrDensity 3 2 x - 1) = 8 / 7 ∧
      haarNormSq (3 ^ 2) (aDensityDiff 3 1) = 10 / 21 ∧
      renyiPR (fun x : ZMod (3 ^ 2) => (aSyrDensity 3 2 x : ℂ)) = 42525 / 15181 := by
  have hm2 : haarNormSq (3 ^ 2) (fun x => aSyrDensity 3 2 x - 1) = 8 / 7 := by
    have h := haarNormSq_eq_rat_cast (N := 3 ^ 2)
      (f := fun x => aSyrDensity 3 2 x - 1) (q := fun k => h2Q k - 1)
      (fun x => by rw [aSyrDensity_three_two_eq x]; push_cast; rfl)
      (ans := (8 / 7 : ℚ)) (by
        rw [show ((3 ^ 2 : ℕ) : ℚ) = 9 by norm_num]
        simp [Fin.sum_univ_succ, h2Q]; norm_num)
    simpa [show ((8 / 7 : ℚ) : ℝ) = (8 / 7 : ℝ) by norm_num] using h
  have hpy := haarNormSq_aSyrDensity_succ (a := 3) (by decide) ⟨1, rfl⟩ 1
  rw [hm2, checkpoint_m1.1] at hpy
  refine ⟨hm2, by linarith, ?_⟩
  have h := renyiPR_eq_rat_cast (N := 3 ^ 2)
    (f := fun x : ZMod (3 ^ 2) => (aSyrDensity 3 2 x : ℂ)) (q := h2Q)
    (fun x => by rw [aSyrDensity_three_two_eq x])
    (ans := (42525 / 15181 : ℚ)) (by simp [Fin.sum_univ_succ, h2Q]; norm_num)
  simpa [show ((42525 / 15181 : ℚ) : ℝ) = (42525 / 15181 : ℝ) by norm_num] using h

/-- Certified `m = 3` variance `‖h_3 - 1‖_2^2 = 109042 / 67963`, shell `‖Δ_3‖_2^2 = 31370 / 67963`,
and Rényi PR `3519918019998675 / 657340948796683`. -/
theorem checkpoint_m3 :
    haarNormSq (3 ^ 3) (fun x => aSyrDensity 3 3 x - 1) = 109042 / 67963 ∧
      haarNormSq (3 ^ 3) (aDensityDiff 3 2) = 31370 / 67963 ∧
      renyiPR (fun x : ZMod (3 ^ 3) => (aSyrDensity 3 3 x : ℂ)) =
        3519918019998675 / 657340948796683 := by
  have hm3 : haarNormSq (3 ^ 3) (fun x => aSyrDensity 3 3 x - 1) = 109042 / 67963 := by
    have h := haarNormSq_eq_rat_cast (N := 3 ^ 3)
      (f := fun x => aSyrDensity 3 3 x - 1) (q := fun k => h3Q k - 1)
      (fun x => by rw [aSyrDensity_three_three_eq x]; push_cast; rfl)
      (ans := (109042 / 67963 : ℚ)) (by
        rw [show ((3 ^ 3 : ℕ) : ℚ) = 27 by norm_num]
        simp [Fin.sum_univ_succ, h3Q]; norm_num)
    simpa [show ((109042 / 67963 : ℚ) : ℝ) = (109042 / 67963 : ℝ) by norm_num] using h
  have hpy := haarNormSq_aSyrDensity_succ (a := 3) (by decide) ⟨1, rfl⟩ 2
  rw [hm3, checkpoint_m2.1] at hpy
  refine ⟨hm3, by linarith, ?_⟩
  have h := renyiPR_eq_rat_cast (N := 3 ^ 3)
    (f := fun x : ZMod (3 ^ 3) => (aSyrDensity 3 3 x : ℂ)) (q := h3Q)
    (fun x => by rw [aSyrDensity_three_three_eq x])
    (ans := (3519918019998675 / 657340948796683 : ℚ)) (by
      simp [Fin.sum_univ_succ, h3Q]; norm_num)
  simpa [show ((3519918019998675 / 657340948796683 : ℚ) : ℝ) =
    (3519918019998675 / 657340948796683 : ℝ) by norm_num] using h

/-- **MASTER CAPSTONE (`mellin_wavelet_ray_obstruction_and_renyi_spectrum_master`)**:
Unconditional synthesis of:
1. Mellin wavelet-ray symbol `Λ_a(s)` (`deriv Λ_a 0 = log(a/4)`, sharp `a_crit = 4` transition,
   global `a ≥ 4` supercriticality, certified `a = 3` saddle `Λ_3(0.438) < 0.95` and decay
   exponent `0.046 < -log Λ_3(0.438) / log 3 < 0.055`, exact two-step discrete ray equations);
2. Exact `a`-adic martingale projection, Parseval telescoping `‖h_m - 1‖_2^2 = ∑ ‖Δ_k‖_2^2 = ∑_{ξ ≠ 0} ‖c_m(ξ)‖^2`,
   and finite Rényi `1 ≤ PR(f) ≤ |ι|` + `L^∞`-to-`L^4` uncertainty `∑ ‖f‖^2 ≤ supSq(f) * PR(f)`;
3. Exact signed `(ax ± 1)` negation/DFT conjugation symmetry (`h_m^-(-y) = h_m^+(y)`,
   `c_m^- = conj(c_m^+)`), `S_k` affine `L^2` isometry, and `v = 1` bottleneck fixed-point
   growth `(a/2)^m ≤ h_m(x_*)`;
4. Exact certified finite-level checkpoints at `a = 3, m = 1, 2, 3`. -/
theorem mellin_wavelet_ray_obstruction_and_renyi_spectrum_master :
    -- (1) Mellin Wavelet-Ray Symbol, a_crit = 4 Transition, Saddle Bounds, & Discrete Ray
    ((∀ {a : ℝ}, 0 < a →
      (deriv (mellinRaySym a) 0 < 0 ↔ a < 4) ∧
      (0 < deriv (mellinRaySym a) 0 ↔ 4 < a) ∧
      (deriv (mellinRaySym a) 0 = 0 ↔ a = 4)) ∧
     (∀ {a s : ℝ}, 4 ≤ a → 0 ≤ s → 1 ≤ mellinRaySym a s) ∧
     (mellinRaySym 3 (438 / 1000) < 95 / 100 ∧
      (46 / 1000 : ℝ) < -Real.log (mellinRaySym 3 (438 / 1000)) / Real.log 3 ∧
      -Real.log (mellinRaySym 3 (438 / 1000)) / Real.log 3 < 55 / 1000) ∧
     (∀ m : ℕ, ∀ t : ZMod (3 ^ (m + 1)),
       syrDensityRayCoeff (m + 1) t =
         (1 / 4 : ℂ) * syrDensityRayCoeff (m + 1) (inv2ModThreePow (m + 1) ^ 2 * t) +
         (1 / 4 : ℂ) * e3 (m + 1) (-(inv2ModThreePow (m + 1) ^ 2 * t)) *
           syrDensityRayCoeff m (projThree m (inv2ModThreePow (m + 1) ^ 2 * t)) +
         (1 / 2 : ℂ) * e3 (m + 1) (-(inv2ModThreePow (m + 1) * t)) *
           syrDensityRayCoeff m (projThree m (inv2ModThreePow (m + 1) * t)))) ∧
    -- (2) Martingale Parseval Orthogonality & Rényi Participation Uncertainty
    ((∀ {a : ℕ} [NeZero a], 3 ≤ a → Odd a → ∀ (m : ℕ) (x : ZMod (a ^ m)),
      (a : ℝ)⁻¹ * ∑ y ∈ projFiber a m x, aSyrDensity a (m + 1) y = aSyrDensity a m x) ∧
     (∀ m : ℕ,
      ∑ k ∈ Finset.range m, haarNormSq (3 ^ (k + 1)) (aDensityDiff 3 k) =
        ∑ ξ ∈ Finset.univ.erase (0 : ZMod (3 ^ m)), ‖syrDensityRayCoeff m ξ‖ ^ 2) ∧
     (∀ {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℂ),
      (f ≠ 0 → 1 ≤ renyiPR f) ∧
      renyiPR f ≤ (Fintype.card ι : ℝ) ∧
      renyiL2Sq f ≤ supSq f * renyiPR f)) ∧
    -- (3) Signed (ax ± 1) Duality, S_k Isometry, & Bottleneck Fixed-Point Growth
    ((∀ {a : ℕ} [NeZero a], 3 ≤ a → Odd a → ∀ (m : ℕ) (y : ZMod (a ^ m)),
      aSyrDensitySign a false m (-y) = aSyrDensity a m y) ∧
     (∀ (m : ℕ) (ξ : ZMod (3 ^ m)),
      dft3 m (fun x => (aSyrDensitySign 3 false m x : ℂ)) ξ =
        starRingEnd ℂ (dft3 m (fun x => (aSyrDensity 3 m x : ℂ)) ξ)) ∧
     (∀ {a : ℕ} [NeZero a], Odd a → ∀ (m : ℕ) (f : ZMod (a ^ m) → ℝ),
      haarNormSq (a ^ m) (fun x => f (syrShift41 (a ^ m) x)) = haarNormSq (a ^ m) f) ∧
     (∀ {a : ℕ} [NeZero a], 3 ≤ a → Odd a → ∀ m : ℕ,
      ((a : ZMod (a ^ m)) * syrFixedPt a m + 1 = 2 * syrFixedPt a m) ∧
      ((a : ℝ) / 2) ^ m ≤ aSyrDensity a m (syrFixedPt a m))) ∧
    -- (4) Exact Certified Finite-Level Checkpoints (a = 3, m = 1, 2, 3)
    ((haarNormSq (3 ^ 1) (fun x => aSyrDensity 3 1 x - 1) = 2 / 3 ∧
      renyiPR (fun x : ZMod (3 ^ 1) => (aSyrDensity 3 1 x : ℂ)) = 25 / 17) ∧
     (haarNormSq (3 ^ 2) (fun x => aSyrDensity 3 2 x - 1) = 8 / 7 ∧
      haarNormSq (3 ^ 2) (aDensityDiff 3 1) = 10 / 21 ∧
      renyiPR (fun x : ZMod (3 ^ 2) => (aSyrDensity 3 2 x : ℂ)) = 42525 / 15181) ∧
     (haarNormSq (3 ^ 3) (fun x => aSyrDensity 3 3 x - 1) = 109042 / 67963 ∧
      haarNormSq (3 ^ 3) (aDensityDiff 3 2) = 31370 / 67963 ∧
      renyiPR (fun x : ZMod (3 ^ 3) => (aSyrDensity 3 3 x : ℂ)) =
        3519918019998675 / 657340948796683)) := by
  have haOdd3 : Odd 3 := ⟨1, rfl⟩
  refine ⟨⟨fun ha => mellinRay_phase_transition ha,
           fun ha4 hs => mellinRay_supercritical_ge_one ha4 hs,
           ⟨mellinRaySym_three_saddle_lt,
            mellinRaySym_three_exponent_bounds.1,
            mellinRaySym_three_exponent_bounds.2⟩,
           fun m t => syrDensityRayCoeff_twoStep_ray m t⟩,
          ⟨fun ha3 haOdd m x => aSyrDensity_proj_eq ha3 haOdd m x,
           fun m => by
             rw [← haarNormSq_aSyrDensity_eq_sum_diff (by decide) haOdd3 m,
               haarNormSq_three_sub_one_eq_fourier m],
           fun f => ⟨fun hf => renyiPR_ge_one hf,
                     renyiPR_le_card f,
                     renyiPR_supSq_uncertainty f⟩⟩,
          ⟨fun ha3 haOdd m y => aSyrDensitySign_neg_eq ha3 haOdd m y,
           fun m ξ => dft3_aSyrDensitySign_false_eq_star m ξ,
           fun haOdd m f => haarNormSq_comp_syrShift41 haOdd m f,
           fun ha3 haOdd m => ⟨syrFixedPt_spec ha3 haOdd m,
                               syrFixedPt_density_ge_pow ha3 haOdd m⟩⟩,
          ⟨checkpoint_m1, checkpoint_m2, checkpoint_m3⟩⟩

end FiniteCheckpointsAndMaster

end MellinWaveletRayObstructionAndRenyiSpectrum

end
