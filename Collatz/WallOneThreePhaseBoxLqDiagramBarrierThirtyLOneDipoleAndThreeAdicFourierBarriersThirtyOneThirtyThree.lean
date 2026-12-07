module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Phase 25 Pillar 1 (Wall 1) Wave 21: Complete `3`-Phase `(m, p)` `BoxL_q` Regularity Diagram,
# Formal Barrier #30 (Exact `L^1`-Shell Fiber-Dipole Norm `→ 1`), Exact `3`-Adic Pontryagin
# Fourier Phased-Shift Operator, Universal All-`q' ∈ (2, ∞]` Formal Barrier #31,
# Universal All-`α ≠ 0` Exponential Formal Barrier #33, & Cramér Phase-Wall Dichotomy

100% standalone pure-Mathlib formalization of Pillar 1 Reports `[LF1A]`, `[LG1A]`, `[LH1A]`,
`[LI1A]`, and `[LI1B]`:
1. **Complete Universal `3`-Phase `(m, p)` `BoxL_q` Regularity Diagram (`[LG1A]`)**:
   For `boxLqFactor m p q := m^(q - 1) * p^q / (1 - (1 - p)^q)` and `geomEntropy p := -(p log p + (1-p) log(1-p)) / p`:
   - Phase I (`p ≤ 1 / m`): `boxLqFactor m p q < 1` for ALL `q > 1` (`q_c = +∞`, `L^∞`-regular);
   - Phase II (`1 / m < p` & `log m < geomEntropy p`): unique finite critical exponent `q_c ∈ (1, ∞)`
     with `< 1` on `(1, q_c)`, `= 1` at `q_c`, `> 1` on `(q_c, ∞)`, crossing `q_c = 2` iff `p = 2/(m + 1)`;
   - Phase III (`geomEntropy p ≤ log m`): `1 < boxLqFactor m p q` for ALL `q > 1` (`q_c ≤ 1`, `L^1`-singular;
     explicit `5x + 1` witness `m = 5, p = 1/2` with `H_Geom(1/2) = log 4 < log 5`);
   - Unique entropy boundary `p_ent(m) ∈ (1 / m, 1)` for EVERY `m > 1` + `(3, 2/5)` `q_c ∈ (5, 6)` + optimal
     `(3, 1/2)` Hölder ceiling `< 962 / 1000` at `q = 4 / 3`.
2. **Formal Barrier #30 (`[LF1A]`) — Exact `1`-Step `L^1`-Shell Operator Norm & Fiber-Dipole Formula**:
   Unconditionally for EVERY `N ≥ 1` and EVERY `v_min : ℕ`, the `T_4`-spaced fiber dipole
   `f_dip = (1/2)(e_0 - e_{T_4^[3^{N-1}] 0}) ∈ V_N ⊖ V_{N-1}` (`‖f_dip‖_{ℓ^1} = 1`) attains the EXACT
   closed-form `L^1` norm
   `3⁻¹ ∑ |ℒ_{v_min} f_dip| = (1 - 4^{-2·3^{N-1}}) / (1 + 4^{-3^{N-1}} + 4^{-2·3^{N-1}}) > 1 - 2 · 4^{-3^{N-1}} → 1`
   (matching `1365 / 1387` at `N = 2`), alongside universal `L^1` non-expansion `≤ 1` and `v_min + 2`
   `L^1`-shell equivalence (`SHIFT == V ≥ 2` at `k = 1, 2`).
3. **Exact `3`-Adic Pontryagin Fourier Phased-Shift Operator & Universal Formal Barrier #31 (`[LH1A]`)**:
   Proves Fourier inversion, Parseval, exact shell characterization (`isShellZeroC N f ↔ ∀ 3 ∣ m, dft3 N f m = 0`),
   exact `1`-step finite-sum Fourier phased-shift formula for `dft3 (N+1) (ℒ_{v_min} f) k`, and constructs the
   explicit unit-modulus phase-aligned shell witness `f_*` proving simultaneously:
   - **Barrier #31A (`ℓ^∞ → ℓ^∞`)**: `‖ℒ̂_{v_min}‖_{ℓ^∞} ≤ 1`, yet `1 - 2 · 4^{-3^{N-1}} ≤ ‖dft3 (N+1) (ℒ_{v_min} f_*) (2^{v_min})‖`
     for EVERY `N ≥ 1` and EVERY `v_min`;
   - **Barrier #31B (`ℓ^4 → ℓ^4` & ALL `q' > 2`)**: `(101/100) ‖dft3 f_*‖_{ℓ^4}^4 < ‖dft3 (ℒ_{v_min} f_*)‖_{ℓ^4}^4`
     for EVERY `N ≥ 4` and EVERY `v_min`, AND for EVERY real `q' > 2`, `∃ N₀, ∀ N ≥ N₀, ∀ v_min`,
     `‖dft3 f_*‖_{ℓ^{q'}}^{q'} < ‖dft3 (ℒ_{v_min} f_*)‖_{ℓ^{q'}}^{q'}` (bulk constant `1 + 2 · 3^{-q'/2} > 1`).
4. **Universal All-`α ≠ 0` Exponential Formal Barrier #33 & Exact Cramér Phase-Wall Dichotomy (`[LI1A]` + `[LI1B]`)**:
   Proves that for EVERY `α ≠ 0` (`α > 0` OR `α < 0`), EVERY `v_min : ℕ`, and EVERY `B : ℝ`,
   single-mode shell wrap-around (`(3^N + 1)/2 → 2^{v_min}` for `α > 0`; `1 → 2^{v_min} + 3^N` for `α < 0`)
   forces `‖ℒ̂_{v_min}|_{shell}‖_{w_α → w_α} > B` for all large `N` (exponential `Ω(3^{|α| N})` blowup!),
   contrasted with the exact non-wrapping Cramér phase-wall multiplier `g(α; v_min) = (3 / 2^{v_min})^α / (2 - 2^{-α})`
   (`SHIFT: > 1 ∀ α > 0`, `TRUE: < 1 ∀ α ∈ (0, 1)`, `V ≥ 2: < 1 ∀ α > 0`) and drift wall `1 < log_2 3 < 2 < 3`.
-/

@[expose] public section

namespace WallOneThreePhaseBoxLqAndThreeAdicFourierBarriers

open scoped BigOperators

/-!
## Section 1: `[LG1A]` Complete Universal `3`-Phase `(m, p)` `BoxL_q` Regularity Diagram
-/

/-- The collision-free `(m, p)` `BoxL_q` single-step factor `m^{q - 1} p^q / (1 - (1 - p)^q)`. -/
noncomputable def boxLqFactor (m p q : ℝ) : ℝ :=
  m ^ (q - 1) * p ^ q / (1 - (1 - p) ^ q)

/-- Exact Shannon entropy of `Geom(p)` (`P(X = k) = p (1 - p)^k`, `k ≥ 0`):
`H_Geom(p) = -(p log p + (1 - p) log (1 - p)) / p = -log p - ((1 - p)/p) log (1 - p)`. -/
noncomputable def geomEntropy (p : ℝ) : ℝ :=
  -(Real.log p + ((1 - p) / p) * Real.log (1 - p))

/-- Auxiliary strictly convex function `g_{m, p}(q) = (1 / m) (m p)^q + (1 - p)^q`,
satisfying `boxLqFactor m p q < 1 ↔ g_{m, p}(q) < 1` for all `m > 0, p ∈ (0, 1), q > 0`. -/
private noncomputable def boxG (m p q : ℝ) : ℝ :=
  (1 / m) * (m * p) ^ q + (1 - p) ^ q

private lemma boxG_eq_exp (m p q : ℝ) (hm : 0 < m) (hp0 : 0 < p) (hp1 : p < 1) :
    boxG m p q = (1 / m) * Real.exp (q * Real.log (m * p)) + Real.exp (q * Real.log (1 - p)) := by
  unfold boxG
  have hmp : 0 < m * p := mul_pos hm hp0
  have h1mp : 0 < 1 - p := by linarith
  rw [Real.rpow_def_of_pos hmp, Real.rpow_def_of_pos h1mp, mul_comm (Real.log (m * p)) q,
    mul_comm (Real.log (1 - p)) q]

private lemma boxG_one (m p : ℝ) (hm : 0 < m) : boxG m p 1 = 1 := by
  unfold boxG
  rw [Real.rpow_one, Real.rpow_one]
  field_simp [ne_of_gt hm]
  ring

private lemma boxLqFactor_sub_one_iff (m p q : ℝ) (hm : 0 < m) (hp0 : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) :
    (boxLqFactor m p q < 1 ↔ boxG m p q < 1) ∧
    (boxLqFactor m p q = 1 ↔ boxG m p q = 1) ∧
    (1 < boxLqFactor m p q ↔ 1 < boxG m p q) := by
  have h1mp_pos : 0 < 1 - p := by linarith
  have h1mp_lt : (1 - p) ^ q < 1 := Real.rpow_lt_one h1mp_pos.le (by linarith) hq
  have hden : 0 < 1 - (1 - p) ^ q := by linarith
  have hnum : m ^ (q - 1) * p ^ q = (1 / m) * (m * p) ^ q := by
    rw [Real.mul_rpow hm.le hp0.le, Real.rpow_sub hm, Real.rpow_one]
    field_simp [ne_of_gt hm]
  have heq : boxLqFactor m p q = ((1 / m) * (m * p) ^ q) / (1 - (1 - p) ^ q) := by
    unfold boxLqFactor; rw [hnum]
  refine ⟨?_, ?_, ?_⟩
  · rw [heq, div_lt_one hden]; unfold boxG; constructor <;> intro h <;> linarith
  · rw [heq, div_eq_one_iff_eq (ne_of_gt hden)]; unfold boxG; constructor <;> intro h <;> linarith
  · rw [heq, one_lt_div hden]; unfold boxG; constructor <;> intro h <;> linarith

private lemma strictConvexOn_boxG (m p : ℝ) (hm : 0 < m) (hp0 : 0 < p) (hp1 : p < 1) :
    StrictConvexOn ℝ Set.univ (boxG m p) := by
  have hlog1mp_neg : Real.log (1 - p) < 0 := Real.log_neg (by linarith) (by linarith)
  have h1 : ConvexOn ℝ Set.univ (fun q : ℝ => (1 / m) * Real.exp (q * Real.log (m * p))) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    have hexp : Real.exp ((a * x + b * y) * Real.log (m * p)) ≤
        a * Real.exp (x * Real.log (m * p)) + b * Real.exp (y * Real.log (m * p)) := by
      have hconv := convexOn_exp.2 (Set.mem_univ (x * Real.log (m * p)))
        (Set.mem_univ (y * Real.log (m * p))) ha hb hab
      simpa [smul_eq_mul, add_mul, mul_assoc, mul_left_comm] using hconv
    have hmul := mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ 1 / m)
    simpa [smul_eq_mul, mul_add, mul_left_comm] using hmul
  have h2 : StrictConvexOn ℝ Set.univ (fun q : ℝ => Real.exp (q * Real.log (1 - p))) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ hxy a b ha hb hab
    have hne : x * Real.log (1 - p) ≠ y * Real.log (1 - p) := by
      intro heq
      exact hxy (mul_right_cancel₀ (ne_of_lt hlog1mp_neg) heq)
    have hsc := strictConvexOn_exp.2 (Set.mem_univ (x * Real.log (1 - p)))
      (Set.mem_univ (y * Real.log (1 - p))) hne ha hb hab
    simpa [smul_eq_mul, add_mul, mul_assoc, mul_left_comm] using hsc
  have hsum := h1.add_strictConvexOn h2
  have hfun : boxG m p =
      (fun q : ℝ => (1 / m) * Real.exp (q * Real.log (m * p))) +
      (fun q : ℝ => Real.exp (q * Real.log (1 - p))) := by
    funext q; exact boxG_eq_exp m p q hm hp0 hp1
  rwa [hfun]

private lemma hasDerivAt_boxG (m p q : ℝ) (hm : 0 < m) (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (boxG m p)
      ((1 / m) * Real.exp (q * Real.log (m * p)) * Real.log (m * p) +
        Real.exp (q * Real.log (1 - p)) * Real.log (1 - p)) q := by
  have hfun : boxG m p =
      fun t : ℝ => (1 / m) * Real.exp (t * Real.log (m * p)) + Real.exp (t * Real.log (1 - p)) :=
    funext fun t => boxG_eq_exp m p t hm hp0 hp1
  rw [hfun]
  have hd1 : HasDerivAt (fun t : ℝ => (1 / m) * Real.exp (t * Real.log (m * p)))
      ((1 / m) * (Real.exp (q * Real.log (m * p)) * Real.log (m * p))) q :=
    (((hasDerivAt_id q).mul_const (Real.log (m * p))).exp.const_mul (1 / m)).congr_deriv
      (by simp only [id_eq]; ring)
  have hd2 : HasDerivAt (fun t : ℝ => Real.exp (t * Real.log (1 - p)))
      (Real.exp (q * Real.log (1 - p)) * Real.log (1 - p)) q :=
    (((hasDerivAt_id q).mul_const (Real.log (1 - p))).exp).congr_deriv
      (by simp only [id_eq]; ring)
  exact (hd1.add hd2).congr_deriv (by ring)

private lemma hasDerivAt_boxG_one (m p : ℝ) (hm : 0 < m) (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (boxG m p) (p * (Real.log m - geomEntropy p)) 1 := by
  have hd := hasDerivAt_boxG m p 1 hm hp0 hp1
  have hmp : 0 < m * p := mul_pos hm hp0
  have h1mp : 0 < 1 - p := by linarith
  have hval : (1 / m) * Real.exp (1 * Real.log (m * p)) * Real.log (m * p) +
      Real.exp (1 * Real.log (1 - p)) * Real.log (1 - p) =
      p * (Real.log m - geomEntropy p) := by
    rw [one_mul, one_mul, Real.exp_log hmp, Real.exp_log h1mp, Real.log_mul (ne_of_gt hm) (ne_of_gt hp0)]
    unfold geomEntropy
    field_simp [ne_of_gt hm, ne_of_gt hp0]
    ring
  rwa [hval] at hd

private lemma continuous_boxG (m p : ℝ) (hm : 0 < m) (hp0 : 0 < p) (hp1 : p < 1) :
    Continuous (boxG m p) := by
  have hfun : boxG m p =
      fun t : ℝ => (1 / m) * Real.exp (t * Real.log (m * p)) + Real.exp (t * Real.log (1 - p)) :=
    funext fun t => boxG_eq_exp m p t hm hp0 hp1
  rw [hfun]
  fun_prop

private lemma strictConvexOn_secant_gt {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f)
    {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    (f b - f a) / (b - a) < (f c - f b) / (c - b) := by
  have hac : 0 < c - a := by linarith
  have hta : 0 < (c - b) / (c - a) := div_pos (by linarith) hac
  have htc : 0 < (b - a) / (c - a) := div_pos (by linarith) hac
  have hsum : (c - b) / (c - a) + (b - a) / (c - a) = 1 := by field_simp [ne_of_gt hac]; ring
  have hlin : (c - b) / (c - a) * a + (b - a) / (c - a) * c = b := by field_simp [ne_of_gt hac]; ring
  have hlt := hf.2 (Set.mem_univ a) (Set.mem_univ c) (ne_of_lt (by linarith)) hta htc hsum
  simp only [smul_eq_mul] at hlt
  rw [hlin] at hlt
  have hba : 0 < b - a := by linarith
  have hcb : 0 < c - b := by linarith
  rw [div_lt_div_iff₀ hba hcb]
  have hmul : f b * (c - a) < (c - b) * f a + (b - a) * f c := by
    have h1 := mul_lt_mul_of_pos_right hlt hac
    have hrhs : ((c - b) / (c - a) * f a + (b - a) / (c - a) * f c) * (c - a) =
        (c - b) * f a + (b - a) * f c := by field_simp [ne_of_gt hac]
    linarith
  nlinarith

private lemma strictConvexOn_gt_tangent {f : ℝ → ℝ} {f' : ℝ}
    (hf : StrictConvexOn ℝ Set.univ f) (hd : HasDerivAt f f' 1) {q : ℝ} (hq : 1 < q) :
    f 1 + f' * (q - 1) < f q := by
  -- For any t ∈ (1, q), secant (1, t) < secant (t, q) and by MVT ∃ c ∈ (1, t), Wait: use slope_lt!
  -- Actually even simpler: for every t ∈ (1, q), (f t - f 1) / (t - 1) < (f q - f 1) / (q - 1)!
  -- Taking t → 1^+ in HasDerivAt gives f' ≤ (f m - f 1)/(m - 1) < (f q - f 1)/(q - 1) for m = (1 + q)/2!
  let m : ℝ := (1 + q) / 2
  have h1m : 1 < m := by dsimp only [m]; linarith
  have hmq : m < q := by dsimp only [m]; linarith
  have hsec_mq : (f m - f 1) / (m - 1) < (f q - f m) / (q - m) :=
    strictConvexOn_secant_gt hf h1m hmq
  have hsec_1m_lt_1q : (f m - f 1) / (m - 1) < (f q - f 1) / (q - 1) := by
    have h1 : 0 < m - 1 := by linarith
    have h2 : 0 < q - m := by linarith
    have h3 : 0 < q - 1 := by linarith
    rw [div_lt_div_iff₀ h1 h2] at hsec_mq
    rw [div_lt_div_iff₀ h1 h3]
    nlinarith
  -- Show f' ≤ (f m - f 1) / (m - 1) by contradiction: if (f m - f 1)/(m - 1) < f', then for small h > 0
  -- (f (1 + h) - f 1)/h > (f m - f 1)/(m - 1), contradicting strict convexity on 1 < 1 + h < m!
  have hf'_le : f' ≤ (f m - f 1) / (m - 1) := by
    by_contra hlt
    have hgt : (f m - f 1) / (m - 1) < f' := lt_of_not_ge hlt
    set ε := f' - (f m - f 1) / (m - 1)
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have hten : {y : ℝ | slope f 1 y ∈ Metric.ball f' ε} ∈ nhdsWithin (1 : ℝ) {1}ᶜ :=
      (hasDerivAt_iff_tendsto_slope.mp hd).eventually (Metric.ball_mem_nhds f' hε)
    rcases Metric.mem_nhdsWithin_iff.mp hten with ⟨δ, hδ, hball⟩
    let h := min (δ / 2) ((m - 1) / 2)
    have hh_pos : 0 < h := by dsimp only [h]; positivity
    have hh_lt_δ : h < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hh_lt_m : 1 + h < m := by
      have : h ≤ (m - 1) / 2 := min_le_right _ _
      linarith
    have hmem_ball : (1 + h) ∈ Metric.ball (1 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      rw [show 1 + h - 1 = h by ring, abs_of_pos hh_pos]; exact hh_lt_δ
    have hne : (1 + h : ℝ) ≠ 1 := by linarith
    have hslope : slope f 1 (1 + h) ∈ Metric.ball f' ε :=
      hball ⟨hmem_ball, Set.mem_compl_singleton_iff.mpr hne⟩
    rw [Metric.mem_ball, Real.dist_eq, slope_def_field] at hslope
    have hlow : (f m - f 1) / (m - 1) < (f (1 + h) - f 1) / (1 + h - 1) := by
      have habs := abs_lt.mp hslope
      dsimp only [ε] at habs; linarith
    have hconv := strictConvexOn_secant_gt hf (by linarith : (1 : ℝ) < 1 + h) hh_lt_m
    have h1h : 0 < 1 + h - 1 := by linarith
    have hmh : 0 < m - (1 + h) := by linarith
    have hm1 : 0 < m - 1 := by linarith
    rw [div_lt_div_iff₀ h1h hmh] at hconv
    rw [div_lt_div_iff₀ hm1 h1h] at hlow
    nlinarith
  have hlt_q : f' < (f q - f 1) / (q - 1) := lt_of_le_of_lt hf'_le hsec_1m_lt_1q
  have hq1 : 0 < q - 1 := by linarith
  have hmul := mul_lt_mul_of_pos_right hlt_q hq1
  rw [div_mul_cancel₀ _ (ne_of_gt hq1)] at hmul
  linarith

private lemma strictAntiOn_geomEntropy : StrictAntiOn geomEntropy (Set.Ioo (0 : ℝ) 1) := by
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt geomEntropy (Real.log (1 - x) / x ^ 2) x := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx.1
    have h1mx : 1 - x ≠ 0 := ne_of_gt (by linarith [hx.2])
    have hd_log : HasDerivAt (fun t : ℝ => Real.log t) x⁻¹ x := Real.hasDerivAt_log hx0
    have hd_1mx : HasDerivAt (fun t : ℝ => 1 - t) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
    have hd_log1mx : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((1 - x)⁻¹ * (-1)) x :=
      (Real.hasDerivAt_log h1mx).comp x hd_1mx
    have hd_div : HasDerivAt (fun t : ℝ => (1 - t) / t) (((-1) * x - (1 - x) * 1) / x ^ 2) x :=
      hd_1mx.div (hasDerivAt_id x) hx0
    have hd_prod := hd_div.mul hd_log1mx
    have hd_sum := hd_log.add hd_prod
    have hd_neg := hd_sum.neg
    have hsimp : -(x⁻¹ + (((-1) * x - (1 - x) * 1) / x ^ 2 * Real.log (1 - x) +
        (1 - x) / x * ((1 - x)⁻¹ * (-1)))) = Real.log (1 - x) / x ^ 2 := by
      field_simp [hx0, h1mx]; ring
    exact hd_neg.congr_deriv hsimp
  intro a ha b hb hab
  have hcont : ContinuousOn geomEntropy (Set.Icc a b) := by
    intro x hx
    have hxI : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le ha.1 hx.1, lt_of_le_of_lt hx.2 hb.2⟩
    exact (hderiv x hxI).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo a b, HasDerivAt geomEntropy (Real.log (1 - x) / x ^ 2) x :=
    fun x hx => hderiv x ⟨lt_trans ha.1 hx.1, lt_trans hx.2 hb.2⟩
  rcases exists_hasDerivAt_eq_slope geomEntropy (fun x => Real.log (1 - x) / x ^ 2) hab hcont hdiff with
    ⟨c, hc, hslope⟩
  have hc0 : 0 < c := lt_trans ha.1 hc.1
  have hc1 : c < 1 := lt_trans hc.2 hb.2
  have hneg : Real.log (1 - c) / c ^ 2 < 0 :=
    div_neg_of_neg_of_pos (Real.log_neg (by linarith) (by linarith)) (sq_pos_of_pos hc0)
  rw [hslope] at hneg
  have hba : 0 < b - a := by linarith
  have hmul := mul_lt_mul_of_pos_right hneg hba
  rw [div_mul_cancel₀ _ (ne_of_gt hba), zero_mul] at hmul
  linarith

private lemma continuousOn_geomEntropy : ContinuousOn geomEntropy (Set.Ioo (0 : ℝ) 1) := by
  intro x hx
  have hx0 : x ≠ 0 := ne_of_gt hx.1
  have h1mx : 1 - x ≠ 0 := ne_of_gt (by linarith [hx.2])
  have hc1 : ContinuousAt Real.log x := Real.continuousAt_log hx0
  have hc2 : ContinuousAt (fun t : ℝ => (1 - t) / t) x :=
    ((continuousAt_const.sub continuousAt_id).div continuousAt_id hx0)
  have hc3 : ContinuousAt (fun t : ℝ => Real.log (1 - t)) x :=
    (Real.continuousAt_log h1mx).comp (continuousAt_const.sub continuousAt_id)
  exact (hc1.add (hc2.mul hc3)).neg.continuousWithinAt

/-- **Theorem 1.1 (`[LG1A]`): Complete Universal `3`-Phase `(m, p)` `BoxL_q` Regularity Diagram**:
1. **Phase I (`p ≤ 1 / m`)**: `boxLqFactor m p q < 1` for EVERY `q > 1` (`q_c = +∞`, `L^∞`-regular);
2. **Phase II (`1 / m < p` & `log m < geomEntropy p`)**: unique finite critical exponent `q_c ∈ (1, ∞)`
   with `boxLqFactor m p q < 1` on `(1, q_c)`, `= 1` at `q_c`, `> 1` on `(q_c, ∞)`;
3. **Exact `L^2`-Critical Curve**: `boxLqFactor m p 2 = 1 ↔ p = 2 / (m + 1)`;
4. **Phase III (`geomEntropy p ≤ log m`)**: `1 < boxLqFactor m p q` for EVERY `q > 1` (`q_c ≤ 1`, `L^1`-singular);
5. **Unique Entropy Phase Boundary**: for EVERY `m > 1`, `∃! p_ent ∈ (1 / m, 1)` with `geomEntropy p_ent = log m`,
   with Phase II on `(1 / m, p_ent)` and Phase III on `[p_ent, 1)`;
6. **Explicit Witnesses**: `5x + 1` at `p = 1/2` (`H_Geom(1/2) = log 4 < log 5`, Phase III),
   `(3, 2/5)` (`q_c ∈ (5, 6)`, Phase II), and optimal `(3, 1/2)` Hölder ceiling `< 962 / 1000` at `q = 4/3`! -/
theorem universal_three_phase_mp_boxlq_regularity_diagram :
    -- (1) Phase I: p ≤ 1 / m ⇒ L^∞-regular (boxLqFactor < 1 for ALL q > 1)
    (∀ {m p : ℝ}, 1 < m → 0 < p → p ≤ 1 / m → ∀ {q : ℝ}, 1 < q → boxLqFactor m p q < 1) ∧
    -- (2) Phase II: 1 / m < p ∧ log m < geomEntropy p ⇒ unique finite q_c ∈ (1, ∞)
    (∀ {m p : ℝ}, 1 < m → 1 / m < p → p < 1 → Real.log m < geomEntropy p →
      ∃ q_c : ℝ, 1 < q_c ∧ boxLqFactor m p q_c = 1 ∧
        (∀ {q : ℝ}, 1 < q → q < q_c → boxLqFactor m p q < 1) ∧
        (∀ {q : ℝ}, q_c < q → 1 < boxLqFactor m p q)) ∧
    -- (3) Exact L^2-critical curve: boxLqFactor m p 2 = 1 ↔ p = 2 / (m + 1)
    (∀ {m p : ℝ}, 1 < m → 0 < p → p < 1 → (boxLqFactor m p 2 = 1 ↔ p = 2 / (m + 1))) ∧
    -- (4) Phase III: geomEntropy p ≤ log m ⇒ L^1-singular (1 < boxLqFactor for ALL q > 1)
    (∀ {m p : ℝ}, 1 < m → 0 < p → p < 1 → geomEntropy p ≤ Real.log m →
      ∀ {q : ℝ}, 1 < q → 1 < boxLqFactor m p q) ∧
    -- (5) Unique entropy boundary p_ent(m) ∈ (1 / m, 1) separating Phase II from Phase III
    (∀ {m : ℝ}, 1 < m →
      ∃ p_ent : ℝ, 1 / m < p_ent ∧ p_ent < 1 ∧ geomEntropy p_ent = Real.log m ∧
        (∀ {p : ℝ}, 1 / m < p → p < p_ent → Real.log m < geomEntropy p) ∧
        (∀ {p : ℝ}, p_ent ≤ p → p < 1 → geomEntropy p ≤ Real.log m)) ∧
    -- (6) Explicit witnesses: 5x + 1 Phase III, (3, 2/5) q_c ∈ (5, 6), optimal (3, 1/2) Hölder < 962/1000
    (geomEntropy (1 / 2 : ℝ) = Real.log 4 ∧ Real.log (4 : ℝ) < Real.log 5 ∧
      (∀ {q : ℝ}, 1 < q → 1 < boxLqFactor 5 (1 / 2) q) ∧
      boxLqFactor 3 (2 / 5) 5 < 1 ∧ 1 < boxLqFactor 3 (2 / 5) 6 ∧
      boxLqFactor 3 (1 / 2) (4 / 3) ^ (3 / 4 : ℝ) < 962 / 1000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Phase I: p ≤ 1 / m ⇒ m * p ≤ 1
    intro m p hm hp0 hpm q hq
    have hm_pos : 0 < m := by linarith
    have hp1 : p < 1 := by
      have : 1 / m < 1 := (div_lt_one hm_pos).mpr hm
      linarith
    rw [(boxLqFactor_sub_one_iff m p q hm_pos hp0 hp1 (by linarith)).1]
    unfold boxG
    have hmp_pos : 0 < m * p := mul_pos hm_pos hp0
    have hmp_le : m * p ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hpm hm_pos.le
      rwa [mul_one_div_cancel (ne_of_gt hm_pos)] at this
    have hpow_le : (m * p) ^ q ≤ m * p := by
      calc
        (m * p) ^ q ≤ (m * p) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hmp_pos hmp_le hq.le
        _ = m * p := Real.rpow_one _
    have h1mp_lt : (1 - p) ^ q < 1 - p := by
      calc
        (1 - p) ^ q < (1 - p) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_gt (by linarith) (by linarith) hq
        _ = 1 - p := Real.rpow_one _
    have hterm1 : (1 / m) * (m * p) ^ q ≤ p := by
      calc
        (1 / m) * (m * p) ^ q ≤ (1 / m) * (m * p) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = p := by field_simp [ne_of_gt hm_pos]
    linarith
  · -- (2) Phase II: unique finite q_c ∈ (1, ∞)
    intro m p hm hpm hp1 hent
    have hm_pos : 0 < m := by linarith
    have hp0 : 0 < p := lt_trans (by positivity) hpm
    have hmp_gt : 1 < m * p := by
      have := mul_lt_mul_of_pos_left hpm hm_pos
      rwa [mul_one_div_cancel (ne_of_gt hm_pos)] at this
    have hsc := strictConvexOn_boxG m p hm_pos hp0 hp1
    have hd1 := hasDerivAt_boxG_one m p hm_pos hp0 hp1
    have hneg_d : p * (Real.log m - geomEntropy p) < 0 := mul_neg_of_pos_of_neg hp0 (by linarith)
    -- Step 2a: ∃ q_lo > 1 with boxG m p q_lo < 1 (from negative derivative at 1!)
    have hex_lo : ∃ q_lo : ℝ, 1 < q_lo ∧ boxG m p q_lo < 1 := by
      set ε := -(p * (Real.log m - geomEntropy p)) / 2
      have hε : 0 < ε := by dsimp only [ε]; linarith
      have hten : {y : ℝ | slope (boxG m p) 1 y ∈ Metric.ball (p * (Real.log m - geomEntropy p)) ε} ∈
          nhdsWithin (1 : ℝ) {1}ᶜ :=
        (hasDerivAt_iff_tendsto_slope.mp hd1).eventually
          (Metric.ball_mem_nhds (p * (Real.log m - geomEntropy p)) hε)
      rcases Metric.mem_nhdsWithin_iff.mp hten with ⟨δ, hδ, hball⟩
      refine ⟨1 + δ / 2, by linarith, ?_⟩
      have hmem : (1 + δ / 2) ∈ Metric.ball (1 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, show 1 + δ / 2 - 1 = δ / 2 by ring, abs_of_pos (by linarith)]
        linarith
      have hsl : slope (boxG m p) 1 (1 + δ / 2) ∈ Metric.ball (p * (Real.log m - geomEntropy p)) ε :=
        hball ⟨hmem, Set.mem_compl_singleton_iff.mpr (by linarith)⟩
      rw [Metric.mem_ball, Real.dist_eq, slope_def_field, boxG_one m p hm_pos] at hsl
      have hlt0 : (boxG m p (1 + δ / 2) - 1) / (1 + δ / 2 - 1) < 0 := by
        have := (abs_lt.mp hsl).2; dsimp only [ε] at this; linarith
      have hden : 0 < (1 + δ / 2 - 1 : ℝ) := by linarith
      have hmul := mul_lt_mul_of_pos_right hlt0 hden
      rw [div_mul_cancel₀ _ (ne_of_gt hden), zero_mul] at hmul
      linarith
    rcases hex_lo with ⟨q_lo, hqlo_gt1, hqlo_lt1⟩
    -- Step 2b: ∃ q_hi > q_lo with 1 < boxG m p q_hi (since (m * p)^q ≥ 1 + q * log(m * p) → +∞!)
    have hex_hi : ∃ q_hi : ℝ, q_lo < q_hi ∧ 1 < boxG m p q_hi := by
      have hlogmp : 0 < Real.log (m * p) := Real.log_pos hmp_gt
      let q_hi : ℝ := max (q_lo + 1) (m / Real.log (m * p) + 1)
      refine ⟨q_hi, lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
      rw [boxG_eq_exp m p q_hi hm_pos hp0 hp1]
      have hexp1 : 1 + q_hi * Real.log (m * p) ≤ Real.exp (q_hi * Real.log (m * p)) := by
        linarith [Real.add_one_le_exp (q_hi * Real.log (m * p))]
      have hq_ge : m / Real.log (m * p) + 1 ≤ q_hi := le_max_right _ _
      have hprod : m < q_hi * Real.log (m * p) := by
        have h1 := mul_le_mul_of_nonneg_right hq_ge hlogmp.le
        rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hlogmp), one_mul] at h1
        linarith
      have hterm1 : 1 < (1 / m) * Real.exp (q_hi * Real.log (m * p)) := by
        have h1 : m < Real.exp (q_hi * Real.log (m * p)) := by linarith
        have := mul_lt_mul_of_pos_left h1 (by positivity : 0 < (1 / m : ℝ))
        rwa [one_div_mul_cancel (ne_of_gt hm_pos)] at this
      have hterm2 : 0 < Real.exp (q_hi * Real.log (1 - p)) := Real.exp_pos _
      linarith
    rcases hex_hi with ⟨q_hi, hqhi_gt, hqhi_gt1⟩
    -- Step 2c: IVT on [q_lo, q_hi] gives q_c > q_lo > 1 with boxG m p q_c = 1!
    have hivt := intermediate_value_Icc (le_of_lt hqhi_gt) (continuous_boxG m p hm_pos hp0 hp1).continuousOn
    have h1mem : (1 : ℝ) ∈ Set.Icc (boxG m p q_lo) (boxG m p q_hi) := ⟨hqlo_lt1.le, hqhi_gt1.le⟩
    rcases hivt h1mem with ⟨q_c, hqc_mem, hqc_eq⟩
    have hqc_gt1 : 1 < q_c := lt_of_lt_of_le hqlo_gt1 hqc_mem.1
    refine ⟨q_c, hqc_gt1, (boxLqFactor_sub_one_iff m p q_c hm_pos hp0 hp1 (by linarith)).2.1.mpr hqc_eq, ?_, ?_⟩
    · intro q hq1 hqqc
      rw [(boxLqFactor_sub_one_iff m p q hm_pos hp0 hp1 (by linarith)).1]
      have hsec := strictConvexOn_secant_gt hsc hq1 hqqc
      rw [boxG_one m p hm_pos, hqc_eq] at hsec
      have h1 : 0 < q - 1 := by linarith
      have h2 : 0 < q_c - q := by linarith
      rw [div_lt_div_iff₀ h1 h2] at hsec
      nlinarith
    · intro q hqqc
      rw [(boxLqFactor_sub_one_iff m p q hm_pos hp0 hp1 (by linarith)).2.2]
      have hsec := strictConvexOn_secant_gt hsc hqc_gt1 hqqc
      rw [boxG_one m p hm_pos, hqc_eq, sub_self, zero_div] at hsec
      have h1 : 0 < q - q_c := by linarith
      have hmul := mul_lt_mul_of_pos_right hsec h1
      rw [zero_mul, div_mul_cancel₀ _ (ne_of_gt h1)] at hmul
      linarith
  · -- (3) Exact L^2-critical curve: boxLqFactor m p 2 = 1 ↔ p = 2 / (m + 1)
    intro m p hm hp0 hp1
    have hm_pos : 0 < m := by linarith
    rw [(boxLqFactor_sub_one_iff m p 2 hm_pos hp0 hp1 (by norm_num)).2.1]
    unfold boxG
    have hpow2 : ∀ x : ℝ, x ^ (2 : ℝ) = x ^ 2 := fun x => Real.rpow_two x
    rw [hpow2, hpow2]
    have hm1_ne : m + 1 ≠ 0 := by linarith
    constructor
    · intro h
      have hmul : m * p ^ 2 + (1 - p) ^ 2 = 1 := by
        have h1 : (1 / m) * (m * p) ^ 2 = m * p ^ 2 := by field_simp [ne_of_gt hm_pos]
        linarith
      have hfac : p * ((m + 1) * p - 2) = 0 := by nlinarith
      rcases mul_eq_zero.mp hfac with hpz | hlin
      · linarith
      · exact eq_div_of_mul_eq hm1_ne (by linarith)
    · intro hp_eq
      rw [hp_eq]
      field_simp [ne_of_gt hm_pos, hm1_ne]
      ring
  · -- (4) Phase III: geomEntropy p ≤ log m ⇒ boxG'(1) ≥ 0 ⇒ boxG(q) > 1 for ALL q > 1!
    intro m p hm hp0 hp1 hent q hq
    have hm_pos : 0 < m := by linarith
    rw [(boxLqFactor_sub_one_iff m p q hm_pos hp0 hp1 (by linarith)).2.2]
    have hsc := strictConvexOn_boxG m p hm_pos hp0 hp1
    have hd1 := hasDerivAt_boxG_one m p hm_pos hp0 hp1
    have hgt := strictConvexOn_gt_tangent hsc hd1 hq
    rw [boxG_one m p hm_pos] at hgt
    have hd_nn : 0 ≤ p * (Real.log m - geomEntropy p) := mul_nonneg hp0.le (by linarith)
    nlinarith
  · -- (5) Unique entropy boundary p_ent(m) ∈ (1 / m, 1)
    intro m hm
    have hm_pos : 0 < m := by linarith
    have hlogm_pos : 0 < Real.log m := Real.log_pos hm
    -- At p_lo = 1 / m: geomEntropy (1 / m) = log m + (m - 1) * (-log (1 - 1 / m)) > log m!
    have hplo_gt : Real.log m < geomEntropy (1 / m) := by
      have h1m_pos : 0 < 1 - (1 / m : ℝ) := by
        have : 1 / m < 1 := (div_lt_one hm_pos).mpr hm
        linarith
      have h1m_lt1 : 1 - (1 / m : ℝ) < 1 := by
        have : (0 : ℝ) < 1 / m := by positivity
        linarith
      have hlog_neg : Real.log (1 - 1 / m) < 0 := Real.log_neg h1m_pos h1m_lt1
      unfold geomEntropy
      rw [one_div] at h1m_pos hlog_neg ⊢
      rw [Real.log_inv]
      have hcoeff : 0 < (1 - m⁻¹) / m⁻¹ := div_pos h1m_pos (by positivity)
      have hneg_prod : (1 - m⁻¹) / m⁻¹ * Real.log (1 - m⁻¹) < 0 := mul_neg_of_pos_of_neg hcoeff hlog_neg
      linarith
    -- Pick u > 0 small enough that p_hi = 1 - u ∈ (1 / m, 1) has geomEntropy p_hi < log m!
    -- Elementary upper bound for u ∈ (0, 1/2): geomEntropy (1 - u) ≤ 2 u + 4 √u < 6 √u!
    let s : ℝ := min (Real.log m / 12) (min (1 / 4) ((1 - 1 / m) / 2))
    have hs_pos : 0 < s := by
      have h1m : 0 < 1 - 1 / m := by
        have : 1 / m < 1 := (div_lt_one hm_pos).mpr hm
        linarith
      dsimp only [s]; positivity
    have hs_le_quarter : s ≤ 1 / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hs_le_log : s ≤ Real.log m / 12 := min_le_left _ _
    have hs_le_gap : s ≤ (1 - 1 / m) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    let u : ℝ := s ^ 2
    have hu_pos : 0 < u := sq_pos_of_pos hs_pos
    have hu_lt_s : u < s := by
      dsimp only [u]; nlinarith
    have hu_lt_half : u < 1 / 2 := by linarith
    let p_hi : ℝ := 1 - u
    have hphi_gt : 1 / m < p_hi := by dsimp only [p_hi]; linarith
    have hphi_lt1 : p_hi < 1 := by dsimp only [p_hi]; linarith
    have hphi_lt : geomEntropy p_hi < Real.log m := by
      unfold geomEntropy
      have h1mphi : 1 - p_hi = u := by dsimp only [p_hi]; ring
      rw [h1mphi]
      have hphi_ge_half : (1 / 2 : ℝ) ≤ p_hi := by dsimp only [p_hi]; linarith
      -- Bound -log(1 - u) = log(1 / (1 - u)) ≤ 1 / (1 - u) - 1 = u / (1 - u) ≤ 2 u!
      have hlog1 : -Real.log p_hi ≤ 2 * u := by
        have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < p_hi⁻¹)
        rw [Real.log_inv] at h1
        have h2 : p_hi⁻¹ - 1 ≤ 2 * u := by
          have hinv : p_hi⁻¹ = 1 + u / p_hi := by
            dsimp only [p_hi]; field_simp [ne_of_gt (by linarith : (0 : ℝ) < 1 - u)]; ring
          rw [hinv]
          have hdiv : u / p_hi ≤ 2 * u := by
            rw [div_le_iff₀ (by linarith : 0 < p_hi)]; nlinarith
          linarith
        linarith
      -- Bound -log(u) = 2 * log(1 / s) ≤ 2 * (1 / s - 1) ≤ 2 / s!
      have hlog2 : -Real.log u ≤ 2 / s := by
        have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < s⁻¹)
        rw [Real.log_inv] at h1
        have hu_log : Real.log u = 2 * Real.log s := by
          dsimp only [u]; rw [Real.log_pow]; norm_num
        rw [hu_log]
        have h2 : -Real.log s ≤ s⁻¹ := by linarith
        rw [div_eq_mul_inv]; linarith
      have hterm2 : (u / p_hi) * (-Real.log u) ≤ 4 * s := by
        have h1 : u / p_hi ≤ 2 * u := by
          rw [div_le_iff₀ (by linarith : 0 < p_hi)]; nlinarith
        have h2 : 0 ≤ -Real.log u := by
          have : Real.log u < 0 := Real.log_neg hu_pos (by linarith)
          linarith
        have h3 : (u / p_hi) * (-Real.log u) ≤ (2 * u) * (2 / s) :=
          mul_le_mul h1 hlog2 h2 (by positivity)
        have h4 : (2 * u) * (2 / s) = 4 * s := by
          dsimp only [u]; field_simp [ne_of_gt hs_pos]; ring
        linarith
      linarith
    -- Apply IVT to (-geomEntropy) on [1 / m, p_hi] (continuous on (0, 1)!)
    have hcont_seg : ContinuousOn (fun t => -geomEntropy t) (Set.Icc (1 / m) p_hi) := by
      refine continuousOn_geomEntropy.neg.mono ?_
      intro x hx
      exact ⟨lt_of_lt_of_le (by positivity) hx.1, lt_of_le_of_lt hx.2 hphi_lt1⟩
    have hivt := intermediate_value_Icc hphi_gt.le hcont_seg
    have hmem : (-Real.log m) ∈ Set.Icc (-geomEntropy (1 / m)) (-geomEntropy p_hi) :=
      ⟨by linarith, by linarith⟩
    rcases hivt hmem with ⟨p_ent, hpent_mem, hpent_neg⟩
    have hpent_eq : geomEntropy p_ent = Real.log m := by linarith
    have hpent_gt : 1 / m < p_ent := by
      rcases eq_or_lt_of_le hpent_mem.1 with heq | hlt
      · rw [← heq] at hpent_eq; linarith
      · exact hlt
    have hpent_lt1 : p_ent < 1 := lt_of_le_of_lt hpent_mem.2 hphi_lt1
    refine ⟨p_ent, hpent_gt, hpent_lt1, hpent_eq, ?_, ?_⟩
    · intro p hp1 hp2
      rw [← hpent_eq]
      exact strictAntiOn_geomEntropy ⟨lt_trans (by positivity) hp1, lt_trans hp2 hpent_lt1⟩
        ⟨lt_trans (by positivity) hpent_gt, hpent_lt1⟩ hp2
    · intro p hp1 hp2
      rcases eq_or_lt_of_le hp1 with rfl | hlt
      · exact hpent_eq.le
      · rw [← hpent_eq]
        exact (strictAntiOn_geomEntropy ⟨lt_trans (by positivity) hpent_gt, hpent_lt1⟩
          ⟨lt_trans (by positivity) (lt_trans hpent_gt hlt), hp2⟩ hlt).le
  · -- (6) Explicit witnesses: 5x+1 Phase III, (3, 2/5) q_c ∈ (5, 6), optimal (3, 1/2) Hölder < 962/1000
    have hHhalf : geomEntropy (1 / 2 : ℝ) = Real.log 4 := by
      unfold geomEntropy
      have h1 : (1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ) = 1 := by norm_num
      have h2 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
      rw [h1, h2, one_mul, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
      have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith
    have hlog45 : Real.log (4 : ℝ) < Real.log 5 := Real.log_lt_log (by norm_num) (by norm_num)
    refine ⟨hHhalf, hlog45, ?_, ?_, ?_, ?_⟩
    · intro q hq
      have hsc := strictConvexOn_boxG 5 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
      have hd1 := hasDerivAt_boxG_one 5 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
      rw [(boxLqFactor_sub_one_iff 5 (1 / 2) q (by norm_num) (by norm_num) (by norm_num) (by linarith)).2.2]
      have hgt := strictConvexOn_gt_tangent hsc hd1 hq
      rw [boxG_one 5 (1 / 2) (by norm_num), hHhalf] at hgt
      nlinarith
    · unfold boxLqFactor
      rw [show (5 : ℝ) - 1 = (4 : ℕ) by norm_num, Real.rpow_natCast,
        show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
      norm_num
    · unfold boxLqFactor
      rw [show (6 : ℝ) - 1 = (5 : ℕ) by norm_num, Real.rpow_natCast,
        show (6 : ℝ) = (6 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
      norm_num
    · -- Show boxLqFactor 3 (1/2) (4/3) ^ (3/4) < 962/1000 by raising both sides to the 4th power!
      -- Equivalently (boxLqFactor 3 (1/2) (4/3))^3 < (962/1000)^4, i.e., 3 / (2^(4/3) - 1)^3 < (962/1000)^4!
      -- Use 2^(4/3) > 2519/1000 (since (2519/1000)^3 < 16 = 2^4)!
      have h243_gt : (2519 / 1000 : ℝ) < (2 : ℝ) ^ (4 / 3 : ℝ) := by
        have h3 : ((2519 / 1000 : ℝ) ^ (3 : ℝ)) < ((2 : ℝ) ^ (4 / 3 : ℝ)) ^ (3 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), show (4 / 3 : ℝ) * 3 = (4 : ℕ) by norm_num,
            Real.rpow_natCast, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
          norm_num
        by_contra hle
        have hge : (2 : ℝ) ^ (4 / 3 : ℝ) ≤ 2519 / 1000 := le_of_not_gt hle
        have hpow := Real.rpow_le_rpow (by positivity) hge (by norm_num : (0 : ℝ) ≤ 3)
        linarith
      have hfac_eq : boxLqFactor 3 (1 / 2) (4 / 3) = (3 : ℝ) ^ (1 / 3 : ℝ) / ((2 : ℝ) ^ (4 / 3 : ℝ) - 1) := by
        unfold boxLqFactor
        have h1 : (4 / 3 : ℝ) - 1 = 1 / 3 := by norm_num
        have h2 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
        rw [h1, h2, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num)]
        have h2p : (0 : ℝ) < (2 : ℝ) ^ (4 / 3 : ℝ) := by positivity
        field_simp [ne_of_gt h2p]
      have hden_pos : 0 < (2 : ℝ) ^ (4 / 3 : ℝ) - 1 := by linarith
      have hfac_pos : 0 < boxLqFactor 3 (1 / 2) (4 / 3) := by
        rw [hfac_eq]; positivity
      have hcube_lt : boxLqFactor 3 (1 / 2) (4 / 3) ^ (3 : ℕ) < (962 / 1000 : ℝ) ^ (4 : ℕ) := by
        rw [hfac_eq, div_pow, ← Real.rpow_natCast ((3 : ℝ) ^ (1 / 3 : ℝ)) 3,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num,
          Real.rpow_one]
        have hden_gt : (1519 / 1000 : ℝ) < (2 : ℝ) ^ (4 / 3 : ℝ) - 1 := by linarith
        have hden3 : (1519 / 1000 : ℝ) ^ (3 : ℕ) < ((2 : ℝ) ^ (4 / 3 : ℝ) - 1) ^ (3 : ℕ) :=
          pow_lt_pow_left₀ hden_gt (by norm_num) (by decide)
        rw [div_lt_iff₀ (pow_pos hden_pos 3)]
        nlinarith [show (3 : ℝ) < (962 / 1000 : ℝ) ^ (4 : ℕ) * (1519 / 1000 : ℝ) ^ (3 : ℕ) by norm_num]
      -- Raise target inequality to the 4th power!
      by_contra hge
      have hge' : (962 / 1000 : ℝ) ≤ boxLqFactor 3 (1 / 2) (4 / 3) ^ (3 / 4 : ℝ) := le_of_not_gt hge
      have hpow4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 962 / 1000) hge' 4
      rw [← Real.rpow_natCast (boxLqFactor 3 (1 / 2) (4 / 3) ^ (3 / 4 : ℝ)) 4,
        ← Real.rpow_mul hfac_pos.le, show (3 / 4 : ℝ) * (4 : ℕ) = (3 : ℕ) by norm_num,
        Real.rpow_natCast] at hpow4
      linarith

/-!
## Section 2: `[LF1A]` Formal Barrier #30 — Exact `1`-Step `L^1`-Shell Operator Norm
## & Closed-Form Fiber-Dipole Formula (`∀ N ≥ 1, ∀ v_min : ℕ`)
-/

/-- The `3`-adic shift map `T_4(x) = 4 x + 1` on `ZMod (3 ^ N)`. -/
def t4Map (N : ℕ) (x : ZMod (3 ^ N)) : ZMod (3 ^ N) := 4 * x + 1

/-- The real-valued isometry lift `E_{v_min} : (ZMod (3^N) → ℝ) → (ZMod (3^{N+1}) → ℝ)`. -/
noncomputable def liftER (v_min N : ℕ) (f : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ (N + 1))) : ℝ :=
  if y.val % 3 = 0 then 0
  else if (2 ^ v_min * y.val) % 3 = 1 then
    (3 / 2 : ℝ) * f ((((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3 : ℕ) : ZMod (3 ^ N))
  else
    (3 / 4 : ℝ) * f ((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y - 1).val / 3 : ℕ) : ZMod (3 ^ N))

/-- The real-valued `T_4`-resolvent `F_N = (I - (1/4) T_4^T)^{-1}` on `ZMod (3 ^ N)`. -/
noncomputable def resolventFR (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (x : ZMod (3 ^ N)) : ℝ :=
  (1 - (1 / 4 : ℝ) ^ (3 ^ N))⁻¹ *
    ∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℝ) ^ r * f ((t4Map N)^[r] x)

/-- The real-valued `1`-step Syracuse transfer operator `ℒ_{v_min} = E_{v_min} ∘ F_N`. -/
noncomputable def syrStepLR (v_min N : ℕ) (f : ZMod (3 ^ N) → ℝ) : ZMod (3 ^ (N + 1)) → ℝ :=
  liftER v_min N (resolventFR N f)

/-- Real-valued shell-zero predicate `f ∈ V_N ⊖ V_{N - 1}` (zero on every `3`-element fiber). -/
def isShellZeroR (N : ℕ) (f : ZMod (3 ^ N) → ℝ) : Prop :=
  ∀ z : Fin (3 ^ (N - 1)),
    f ((z.val : ℕ) : ZMod (3 ^ N)) +
    f (((z.val + 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) +
    f (((z.val + 2 * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) = 0

private lemma three_pow_pos (N : ℕ) : 0 < 3 ^ N := Nat.pow_pos (by decide)

private instance instNeZeroThreePow (N : ℕ) : NeZero (3 ^ N) := ⟨Nat.ne_of_gt (three_pow_pos N)⟩

private lemma coprime_two_three_pow (N : ℕ) : Nat.Coprime 2 (3 ^ N) :=
  (by decide : Nat.Coprime 2 3).pow_right N

private lemma coprime_four_three_pow (N : ℕ) : Nat.Coprime 4 (3 ^ N) :=
  (by decide : Nat.Coprime 4 3).pow_right N

private lemma isUnit_two_zmod (N : ℕ) : IsUnit (2 : ZMod (3 ^ N)) := by
  have h : IsUnit ((2 : ℕ) : ZMod (3 ^ N)) :=
    (ZMod.isUnit_iff_coprime 2 (3 ^ N)).mpr (coprime_two_three_pow N)
  simpa using h

/-- Modular inverse `2⁻¹` in `ZMod (3 ^ N)`. -/
noncomputable def inv2Z (N : ℕ) : ZMod (3 ^ N) :=
  (show IsUnit (2 : ZMod (3 ^ N)) by
    simpa using (ZMod.isUnit_iff_coprime 2 (3 ^ N)).mpr ((by decide : Nat.Coprime 2 3).pow_right N)).unit.inv

private lemma two_mul_inv2Z (N : ℕ) : (2 : ZMod (3 ^ N)) * inv2Z N = 1 := by
  change (2 : ZMod (3 ^ N)) * (isUnit_two_zmod N).unit.inv = 1
  have h := (isUnit_two_zmod N).unit.val_inv
  rwa [(isUnit_two_zmod N).unit_spec] at h

private lemma inv2Z_mul_two (N : ℕ) : inv2Z N * (2 : ZMod (3 ^ N)) = 1 := by
  rw [mul_comm]; exact two_mul_inv2Z N

private lemma t4Map_bijective (N : ℕ) : Function.Bijective (t4Map N) := by
  have h4 : IsUnit (4 : ZMod (3 ^ N)) := by
    simpa using (ZMod.isUnit_iff_coprime 4 (3 ^ N)).mpr (coprime_four_three_pow N)
  have hinv_l : h4.unit.inv * (4 : ZMod (3 ^ N)) = 1 := by
    have h := h4.unit.inv_val; rwa [h4.unit_spec] at h
  have hinv_r : (4 : ZMod (3 ^ N)) * h4.unit.inv = 1 := by
    have h := h4.unit.val_inv; rwa [h4.unit_spec] at h
  refine Function.bijective_iff_has_inverse.mpr ⟨fun y => h4.unit.inv * (y - 1), ?_, ?_⟩
  · intro x; unfold t4Map
    calc h4.unit.inv * (4 * x + 1 - 1) = (h4.unit.inv * 4) * x := by ring
      _ = x := by rw [hinv_l, one_mul]
  · intro y; unfold t4Map
    calc 4 * (h4.unit.inv * (y - 1)) + 1 = (4 * h4.unit.inv) * (y - 1) + 1 := by ring
      _ = y := by rw [hinv_r, one_mul]; ring

/-- Exact elementary `3`-adic LTE: `3^{N + 1} ∣ 4^{3^N} - 1` AND `¬ (3^{N + 2} ∣ 4^{3^N} - 1)` `∀ N`. -/
private lemma four_pow_three_pow_sub_one_exact (N : ℕ) :
    3 ^ (N + 1) ∣ 4 ^ (3 ^ N) - 1 ∧ ¬ (3 ^ (N + 2) ∣ 4 ^ (3 ^ N) - 1) := by
  induction N with
  | zero => decide
  | succ N ih =>
    rcases ih with ⟨⟨k, hk⟩, hnd⟩
    have hge : 1 ≤ 4 ^ (3 ^ N) := Nat.one_le_pow _ _ (by decide)
    have hpow : 4 ^ (3 ^ (N + 1)) = (4 ^ (3 ^ N)) ^ 3 := by rw [pow_succ, pow_mul]
    have hfac : (4 ^ (3 ^ N)) ^ 3 - 1 = (4 ^ (3 ^ N) - 1) * ((4 ^ (3 ^ N)) ^ 2 + 4 ^ (3 ^ N) + 1) := by
      zify [hge, Nat.one_le_pow 3 (4 ^ (3 ^ N)) hge]; ring
    have h3_nd_k : ¬ (3 ∣ k) := by
      rintro ⟨q, rfl⟩
      apply hnd; refine ⟨q, ?_⟩; rw [hk, pow_succ]; ring
    have hq_eq : (4 ^ (3 ^ N)) ^ 2 + 4 ^ (3 ^ N) + 1 =
        3 * (1 + 3 ^ (N + 1) * k + 3 ^ (2 * N + 1) * k ^ 2) := by
      have h4 : 4 ^ (3 ^ N) = 1 + 3 ^ (N + 1) * k := by omega
      rw [h4]
      have hpow2 : 3 ^ (N + 1) * 3 ^ (N + 1) = 3 * 3 ^ (2 * N + 1) := by
        rw [← pow_add, ← pow_succ']; congr 1; omega
      calc
        (1 + 3 ^ (N + 1) * k) ^ 2 + (1 + 3 ^ (N + 1) * k) + 1
            = 3 + 3 * (3 ^ (N + 1) * k) + (3 ^ (N + 1) * 3 ^ (N + 1)) * k ^ 2 := by ring
        _ = 3 + 3 * (3 ^ (N + 1) * k) + (3 * 3 ^ (2 * N + 1)) * k ^ 2 := by rw [hpow2]
        _ = 3 * (1 + 3 ^ (N + 1) * k + 3 ^ (2 * N + 1) * k ^ 2) := by ring
    constructor
    · refine ⟨k * (1 + 3 ^ (N + 1) * k + 3 ^ (2 * N + 1) * k ^ 2), ?_⟩
      rw [hpow, hfac, hk, hq_eq, pow_succ]; ring
    · rw [hpow, hfac, hk, hq_eq]
      rintro ⟨q, hq⟩
      have hcancel : 3 * q = k * (1 + 3 ^ (N + 1) * k + 3 ^ (2 * N + 1) * k ^ 2) := by
        have h1 : 3 ^ (N + 1) * k * (3 * (1 + 3 ^ (N + 1) * k + 3 ^ (2 * N + 1) * k ^ 2)) =
            3 ^ (N + 2) * (k * (1 + 3 ^ (N + 1) * k + 3 ^ (2 * N + 1) * k ^ 2)) := by
          rw [pow_succ]; ring
        have h2 : 3 ^ (N + 3) * q = 3 ^ (N + 2) * (3 * q) := by rw [pow_succ]; ring
        have hmul : 3 ^ (N + 2) * (3 * q) =
            3 ^ (N + 2) * (k * (1 + 3 ^ (N + 1) * k + 3 ^ (2 * N + 1) * k ^ 2)) := by
          rw [← h2, ← hq, h1]
        exact Nat.eq_of_mul_eq_mul_left (three_pow_pos (N + 2)) hmul
      have h3m : (1 + 3 ^ (N + 1) * k + 3 ^ (2 * N + 1) * k ^ 2) % 3 = 1 := by
        rcases dvd_pow_self 3 (Nat.succ_ne_zero N) with ⟨a, ha⟩
        rcases dvd_pow_self 3 (by omega : 2 * N + 1 ≠ 0) with ⟨b, hb⟩
        rw [ha, hb, show 1 + 3 * a * k + 3 * b * k ^ 2 = 1 + 3 * (a * k + b * k ^ 2) by ring]
        omega
      have h3_dvd : 3 ∣ k * (1 + 3 ^ (N + 1) * k + 3 ^ (2 * N + 1) * k ^ 2) := ⟨q, hcancel.symm⟩
      rcases Nat.prime_three.dvd_mul.mp h3_dvd with hk3 | hf3
      · exact h3_nd_k hk3
      · omega

/-- Exact `3`-adic order of `4`: for ALL `N ≥ 1` and ALL `t : ℕ`, `3 ^ N ∣ 4 ^ t - 1 ↔ 3 ^ (N - 1) ∣ t`. -/
private lemma three_pow_dvd_four_pow_sub_one_iff (N : ℕ) (hN : 1 ≤ N) :
    ∀ t : ℕ, 3 ^ N ∣ 4 ^ t - 1 ↔ 3 ^ (N - 1) ∣ t := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  clear hN
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero =>
    intro t; simp only [zero_add, pow_one, pow_zero, one_dvd, iff_true]
    have h4m : 4 ^ t % 3 = 1 := by rw [Nat.pow_mod]; simp
    have hge : 1 ≤ 4 ^ t := Nat.one_le_pow _ _ (by decide)
    omega
  | succ m ih =>
    intro t
    constructor
    · intro hdvd
      have hdvd_prev : 3 ^ (m + 1) ∣ 4 ^ t - 1 :=
        dvd_trans (by rw [pow_succ]; exact dvd_mul_right (3 ^ (m + 1)) 3) hdvd
      rcases (ih t).mp hdvd_prev with ⟨q, rfl⟩
      rcases four_pow_three_pow_sub_one_exact m with ⟨⟨u, hu⟩, hnd⟩
      have h3_nd_u : ¬ (3 ∣ u) := by
        rintro ⟨v, rfl⟩; apply hnd; refine ⟨v, ?_⟩; rw [hu, pow_succ]; ring
      have hge4 : 1 ≤ 4 ^ (3 ^ m) := Nat.one_le_pow _ _ (by decide)
      have h4eq : 4 ^ (3 ^ m) = 1 + 3 ^ (m + 1) * u := by omega
      -- Modulo 3^{m + 2}: (1 + 3^{m+1} * u)^r ≡ 1 + r * 3^{m+1} * u (since 2(m+1) ≥ m+2!)
      have hbin : ∀ r : ℕ, ((1 + 3 ^ (m + 1) * u : ℕ) : ZMod (3 ^ (m + 2))) ^ r =
          1 + ((r : ℕ) : ZMod (3 ^ (m + 2))) * ((3 ^ (m + 1) * u : ℕ) : ZMod (3 ^ (m + 2))) := by
        intro r
        induction r with
        | zero => simp
        | succ r ihr =>
          rw [pow_succ ((1 + 3 ^ (m + 1) * u : ℕ) : ZMod (3 ^ (m + 2))) r, ihr]
          have hsq0 : ((3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2))) * ((3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2))) = 0 := by
            have hd : 3 ^ (m + 2) ∣ 3 ^ (m + 1) * 3 ^ (m + 1) := by
              rw [← pow_add]; exact Nat.pow_dvd_pow 3 (by omega)
            rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_zero_iff _ _).mpr hd
          push_cast
          calc
            (1 + (r : ZMod (3 ^ (m + 2))) * ((3 ^ (m + 1) : ZMod (3 ^ (m + 2))) * (u : ZMod (3 ^ (m + 2))))) *
                (1 + (3 ^ (m + 1) : ZMod (3 ^ (m + 2))) * (u : ZMod (3 ^ (m + 2))))
                = 1 + ((r : ZMod (3 ^ (m + 2))) + 1) * ((3 ^ (m + 1) : ZMod (3 ^ (m + 2))) * (u : ZMod (3 ^ (m + 2)))) +
                  (r : ZMod (3 ^ (m + 2))) * (u : ZMod (3 ^ (m + 2))) ^ 2 *
                    (((3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2))) * ((3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2)))) := by
                  push_cast; ring
            _ = _ := by rw [hsq0, mul_zero, add_zero]
      have hz : ((4 ^ (3 ^ m * q) - 1 : ℕ) : ZMod (3 ^ (m + 2))) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      have hge_t : 1 ≤ 4 ^ (3 ^ m * q) := Nat.one_le_pow _ _ (by decide)
      rw [Nat.cast_sub hge_t, Nat.cast_one, pow_mul, h4eq, Nat.cast_pow, hbin q] at hz
      have hprod0 : ((3 ^ (m + 1) * (q * u) : ℕ) : ZMod (3 ^ (m + 2))) = 0 := by
        push_cast at hz ⊢; linear_combination hz
      have hd_qu : 3 ^ (m + 2) ∣ 3 ^ (m + 1) * (q * u) := (ZMod.natCast_eq_zero_iff _ _).mp hprod0
      have h3_qu : 3 ∣ q * u := by
        rw [pow_succ] at hd_qu
        exact (Nat.mul_dvd_mul_iff_left (three_pow_pos (m + 1))).mp hd_qu
      rcases Nat.prime_three.dvd_mul.mp h3_qu with ⟨r, rfl⟩ | hu3
      · refine ⟨r, ?_⟩; rw [pow_succ]; ring
      · exact False.elim (h3_nd_u hu3)
    · rintro ⟨q, rfl⟩
      rcases (four_pow_three_pow_sub_one_exact (m + 1)).1 with ⟨u, hu⟩
      have h1 : 4 ^ (3 ^ (m + 1) * q) = (4 ^ (3 ^ (m + 1))) ^ q := pow_mul 4 (3 ^ (m + 1)) q
      have hd : 4 ^ (3 ^ (m + 1)) - 1 ∣ (4 ^ (3 ^ (m + 1))) ^ q - 1 := by
        have hsub : ∀ (a : ℕ), 1 ≤ a → ∀ (r : ℕ), a - 1 ∣ a ^ r - 1 := by
          intro a ha r
          induction r with
          | zero => simp
          | succ r ihr =>
            have hge' : 1 ≤ a ^ r := Nat.one_le_pow r a ha
            have hstep : a ^ (r + 1) - 1 = a * (a ^ r - 1) + (a - 1) := by
              zify [ha, hge', Nat.one_le_pow (r + 1) a ha]; rw [pow_succ']; ring
            rw [hstep]
            exact dvd_add (dvd_mul_of_dvd_right ihr a) (dvd_refl _)
        exact hsub _ (Nat.one_le_pow _ _ (by decide)) q
      rw [h1]
      exact dvd_trans ⟨u, hu⟩ hd

/-- Exact `3`-adic order of `2`: for ALL `N ≥ 1` and `m : ℕ`,
`(2 : ZMod (3 ^ N)) ^ m = 1 ↔ 2 * 3 ^ (N - 1) ∣ m`! -/
private lemma two_pow_eq_one_zmod_iff (N : ℕ) (hN : 1 ≤ N) (m : ℕ) :
    (2 : ZMod (3 ^ N)) ^ m = 1 ↔ 2 * 3 ^ (N - 1) ∣ m := by
  constructor
  · intro heq
    have hge : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
    have hd : 3 ^ N ∣ 2 ^ m - 1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_ofNat, heq, Nat.cast_one, sub_self]
    have h3 : 3 ∣ 2 ^ m - 1 := dvd_trans (dvd_pow_self 3 (by omega)) hd
    have heven : 2 ∣ m := by
      have h2m : ∀ k : ℕ, 2 ^ k % 3 = if k % 2 = 0 then 1 else 2 := by
        intro k
        induction k with
        | zero => decide
        | succ k ih =>
          rw [pow_succ', Nat.mul_mod, ih]
          split_ifs with h1 h2 <;> omega
      have hm1 : 2 ^ m % 3 = 1 := by omega
      have h2mm := h2m m
      by_cases he : m % 2 = 0
      · exact Nat.dvd_of_mod_eq_zero he
      · simp only [he, ↓reduceIte] at h2mm; omega
    rcases heven with ⟨t, rfl⟩
    have h4 : 2 ^ (2 * t) = 4 ^ t := by rw [pow_mul]; norm_num
    rw [h4] at hd
    rcases (three_pow_dvd_four_pow_sub_one_iff N hN t).mp hd with ⟨q, rfl⟩
    exact ⟨q, by ring⟩
  · rintro ⟨q, rfl⟩
    have h4 : 2 ^ (2 * 3 ^ (N - 1) * q) = 4 ^ (3 ^ (N - 1) * q) := by
      rw [show 2 * 3 ^ (N - 1) * q = 2 * (3 ^ (N - 1) * q) by ring, pow_mul]; norm_num
    have hd : 3 ^ N ∣ 4 ^ (3 ^ (N - 1) * q) - 1 :=
      (three_pow_dvd_four_pow_sub_one_iff N hN (3 ^ (N - 1) * q)).mpr (dvd_mul_right _ _)
    have hge : 1 ≤ 4 ^ (3 ^ (N - 1) * q) := Nat.one_le_pow _ _ (by decide)
    have hz : ((4 ^ (3 ^ (N - 1) * q) - 1 : ℕ) : ZMod (3 ^ N)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_sub hge, Nat.cast_one] at hz
    have h1 : ((2 ^ (2 * 3 ^ (N - 1) * q) : ℕ) : ZMod (3 ^ N)) = 1 := by
      rw [h4]; linear_combination hz
    simpa [Nat.cast_pow, Nat.cast_ofNat] using h1

private lemma t4Map_iterate (N r : ℕ) (y : ZMod (3 ^ N)) :
    (t4Map N)^[r] y = (4 : ZMod (3 ^ N)) ^ r * y + (((4 ^ r - 1) / 3 : ℕ) : ZMod (3 ^ N)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, t4Map]
    have h3dvd : 3 ∣ 4 ^ r - 1 := by
      have h4m : 4 ^ r % 3 = 1 := by rw [Nat.pow_mod]; simp
      omega
    have hge : 1 ≤ 4 ^ r := Nat.one_le_pow _ _ (by decide)
    have hstep : (4 ^ (r + 1) - 1) / 3 = 4 * ((4 ^ r - 1) / 3) + 1 := by
      have h1 : 4 ^ (r + 1) - 1 = 4 * (4 ^ r - 1) + 3 := by rw [pow_succ']; omega
      rw [h1, show 4 * (4 ^ r - 1) + 3 = 3 * (4 * ((4 ^ r - 1) / 3) + 1) by omega]
      exact Nat.mul_div_right _ (by decide)
    rw [hstep]; push_cast; ring

private lemma t4Map_iterate_three_pow (N : ℕ) (y : ZMod (3 ^ N)) :
    (t4Map N)^[3 ^ N] y = y := by
  rw [t4Map_iterate]
  rcases (four_pow_three_pow_sub_one_exact N).1 with ⟨k, hk⟩
  have hge : 1 ≤ 4 ^ (3 ^ N) := Nat.one_le_pow _ _ (by decide)
  have h4eq : 4 ^ (3 ^ N) = 1 + 3 ^ (N + 1) * k := by omega
  have hdiv : (4 ^ (3 ^ N) - 1) / 3 = 3 ^ N * k := by
    rw [hk, pow_succ', mul_assoc, Nat.mul_div_right _ (by decide)]
  have h4z : (4 : ZMod (3 ^ N)) ^ (3 ^ N) = 1 := by
    have hcast : ((4 ^ (3 ^ N) : ℕ) : ZMod (3 ^ N)) = ((1 + 3 ^ (N + 1) * k : ℕ) : ZMod (3 ^ N)) :=
      congrArg Nat.cast h4eq
    rw [Nat.cast_pow, Nat.cast_ofNat] at hcast
    rw [hcast, Nat.cast_add, Nat.cast_one, Nat.cast_mul, pow_succ, Nat.cast_mul, ZMod.natCast_self]
    simp
  have hcz : (((4 ^ (3 ^ N) - 1) / 3 : ℕ) : ZMod (3 ^ N)) = 0 := by
    rw [hdiv, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  rw [h4z, hcz, one_mul, add_zero]

private lemma t4Map_iterate_zero_eq_zero_iff (N r : ℕ) :
    (t4Map N)^[r] 0 = 0 ↔ 3 ^ N ∣ r := by
  rw [t4Map_iterate, mul_zero, zero_add, ZMod.natCast_eq_zero_iff]
  have h3dvd : 3 ∣ 4 ^ r - 1 := by
    have : 4 ^ r % 3 = 1 := by rw [Nat.pow_mod]; simp
    omega
  have hmul : 3 ^ N ∣ (4 ^ r - 1) / 3 ↔ 3 ^ (N + 1) ∣ 4 ^ r - 1 := by
    rw [pow_succ', ← Nat.mul_dvd_mul_iff_left (by decide : 0 < 3), Nat.mul_div_cancel' h3dvd]
  rw [hmul, three_pow_dvd_four_pow_sub_one_iff (N + 1) (by omega)]
  simp

/-- `T_4` acts as a SINGLE cycle of length `3 ^ N` on `ZMod (3 ^ N)`: `r ↦ (t4Map N)^[r] 0` is a bijection! -/
private lemma t4Map_orbit_bijective (N : ℕ) :
    Function.Bijective (fun r : Fin (3 ^ N) => (t4Map N)^[r.val] 0) := by
  have hinj : Function.Injective (fun r : Fin (3 ^ N) => (t4Map N)^[r.val] 0) := by
    intro r₁ r₂ heq
    wlog hle : r₁.val ≤ r₂.val generalizing r₁ r₂
    · exact (this heq.symm (by omega)).symm
    have hdiff : (t4Map N)^[r₂.val - r₁.val] 0 = 0 := by
      dsimp only at heq
      have h1 : (t4Map N)^[r₁.val] ((t4Map N)^[r₂.val - r₁.val] 0) = (t4Map N)^[r₁.val] 0 := by
        rw [← Function.iterate_add_apply, show r₁.val + (r₂.val - r₁.val) = r₂.val by omega, heq]
      exact (t4Map_bijective N).1.iterate r₁.val h1
    have hdvd : 3 ^ N ∣ r₂.val - r₁.val := (t4Map_iterate_zero_eq_zero_iff N _).mp hdiff
    have hlt : r₂.val - r₁.val < 3 ^ N := by have := r₂.isLt; omega
    have hz : r₂.val - r₁.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    exact Fin.ext (by omega)
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [Fintype.card_fin, ZMod.card]⟩

private noncomputable def branchEmb (v_min N : ℕ) (b : Fin 2) (x : ZMod (3 ^ N)) :
    ZMod (3 ^ (N + 1)) :=
  inv2Z (N + 1) ^ (v_min + b.val) * (((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))))

private lemma two_pow_mul_branchEmb (v_min N : ℕ) (b : Fin 2) (x : ZMod (3 ^ N)) :
    (2 : ZMod (3 ^ (N + 1))) ^ (v_min + b.val) * branchEmb v_min N b x =
      ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
  unfold branchEmb
  rw [← mul_assoc, ← mul_pow, two_mul_inv2Z, one_pow, one_mul]

private lemma val_mod_three_eq_mul_mod_three (N k : ℕ) (y : ZMod (3 ^ (N + 1))) :
    ((2 : ZMod (3 ^ (N + 1))) ^ k * y).val % 3 = (2 ^ k * y.val) % 3 := by
  have h1 : (2 : ZMod (3 ^ (N + 1))) ^ k * y = ((2 ^ k * y.val : ℕ) : ZMod (3 ^ (N + 1))) := by
    push_cast; simp
  rw [h1, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N))]

private lemma branchEmb_val_lt (N : ℕ) (x : ZMod (3 ^ N)) : 3 * x.val + 1 < 3 ^ (N + 1) := by
  have hx := x.val_lt; rw [pow_succ']; omega

private lemma branchEmb_inj (v_min N : ℕ) (b : Fin 2) : Function.Injective (branchEmb v_min N b) := by
  intro x₁ x₂ heq
  have hmul := congrArg (fun y => (2 : ZMod (3 ^ (N + 1))) ^ (v_min + b.val) * y) heq
  rw [two_pow_mul_branchEmb, two_pow_mul_branchEmb] at hmul
  have hv := congrArg ZMod.val hmul
  rw [ZMod.val_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt (branchEmb_val_lt N x₁), Nat.mod_eq_of_lt (branchEmb_val_lt N x₂)] at hv
  exact ZMod.val_injective (3 ^ N) (by omega)

/-- General `2`-branch decomposition for ANY function `F : ZMod (3^{N+1}) → G` vanishing on `3 ∣ y.val`,
used for BOTH `ℝ`-valued `L^1` norms AND `ℂ`-valued `3`-adic Fourier transforms! -/
private lemma sum_branch_decomp {G : Type*} [AddCommMonoid G] (v_min N : ℕ)
    (F : ZMod (3 ^ (N + 1)) → G)
    (hzero : ∀ y : ZMod (3 ^ (N + 1)), y.val % 3 = 0 → F y = 0) :
    ∑ y : ZMod (3 ^ (N + 1)), F y =
      (∑ x : ZMod (3 ^ N), F (branchEmb v_min N 0 x)) +
      (∑ x : ZMod (3 ^ N), F (branchEmb v_min N 1 x)) := by
  let S0 := Finset.univ.filter (fun y : ZMod (3 ^ (N + 1)) => y.val % 3 ≠ 0 ∧ (2 ^ v_min * y.val) % 3 = 1)
  let S1 := Finset.univ.filter (fun y : ZMod (3 ^ (N + 1)) => y.val % 3 ≠ 0 ∧ (2 ^ v_min * y.val) % 3 ≠ 1)
  have hpart : ∑ y : ZMod (3 ^ (N + 1)), F y = (∑ y ∈ S0, F y) + (∑ y ∈ S1, F y) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : ZMod (3 ^ (N + 1)) => y.val % 3 = 0)]
    have hz : ∑ y ∈ Finset.univ.filter (fun y : ZMod (3 ^ (N + 1)) => y.val % 3 = 0), F y = 0 :=
      Finset.sum_eq_zero fun y hy => hzero y (Finset.mem_filter.mp hy).2
    rw [hz, zero_add]
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun y : ZMod (3 ^ (N + 1)) => (2 ^ v_min * y.val) % 3 = 1)]
    congr 1 <;> (apply Finset.sum_congr _ (fun _ _ => rfl); ext y; simp [S0, S1])
  have hbij0 : ∑ y ∈ S0, F y = ∑ x : ZMod (3 ^ N), F (branchEmb v_min N 0 x) := by
    refine (Finset.sum_bij (fun x _ => branchEmb v_min N 0 x) ?_ ?_ ?_ (fun _ _ => rfl)).symm
    · intro x _
      have hmul : (2 : ZMod (3 ^ (N + 1))) ^ v_min * branchEmb v_min N 0 x =
          ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by simpa using two_pow_mul_branchEmb v_min N 0 x
      have hval : ((2 : ZMod (3 ^ (N + 1))) ^ v_min * branchEmb v_min N 0 x).val = 3 * x.val + 1 := by
        rw [hmul, ZMod.val_natCast, Nat.mod_eq_of_lt (branchEmb_val_lt N x)]
      have hm1 : (2 ^ v_min * (branchEmb v_min N 0 x).val) % 3 = 1 := by
        rw [← val_mod_three_eq_mul_mod_three, hval]; omega
      have hne0 : (branchEmb v_min N 0 x).val % 3 ≠ 0 := by
        intro h0; have : (2 ^ v_min * (branchEmb v_min N 0 x).val) % 3 = 0 := by rw [Nat.mul_mod, h0]; simp
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne0, hm1⟩
    · intro x₁ _ x₂ _ h; exact branchEmb_inj v_min N 0 h
    · intro y hy
      rcases (Finset.mem_filter.mp hy).2 with ⟨_, hm1⟩
      have hzv : ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y).val % 3 = 1 := by
        rw [val_mod_three_eq_mul_mod_three]; exact hm1
      set z := (2 : ZMod (3 ^ (N + 1))) ^ v_min * y
      have hdiv_lt : z.val / 3 < 3 ^ N := Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact z.val_lt)
      refine ⟨((z.val / 3 : ℕ) : ZMod (3 ^ N)), Finset.mem_univ _, ?_⟩
      have hxval : (((z.val / 3 : ℕ) : ZMod (3 ^ N))).val = z.val / 3 := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
      have h3x1 : 3 * (((z.val / 3 : ℕ) : ZMod (3 ^ N))).val + 1 = z.val := by rw [hxval]; omega
      have hmul : (2 : ZMod (3 ^ (N + 1))) ^ v_min * branchEmb v_min N 0 ((z.val / 3 : ℕ) : ZMod (3 ^ N)) =
          (2 : ZMod (3 ^ (N + 1))) ^ v_min * y := by
        have hb := two_pow_mul_branchEmb v_min N 0 ((z.val / 3 : ℕ) : ZMod (3 ^ N))
        simp only [Fin.val_zero, add_zero] at hb
        rw [hb, h3x1, ZMod.natCast_zmod_val]
      have hinv := congrArg (fun t => inv2Z (N + 1) ^ v_min * t) hmul
      have hcancel : inv2Z (N + 1) ^ v_min * (2 : ZMod (3 ^ (N + 1))) ^ v_min = 1 := by
        rw [← mul_pow, inv2Z_mul_two, one_pow]
      rw [← mul_assoc, ← mul_assoc, hcancel, one_mul, one_mul] at hinv
      exact hinv
  have hbij1 : ∑ y ∈ S1, F y = ∑ x : ZMod (3 ^ N), F (branchEmb v_min N 1 x) := by
    refine (Finset.sum_bij (fun x _ => branchEmb v_min N 1 x) ?_ ?_ ?_ (fun _ _ => rfl)).symm
    · intro x _
      have hmul : (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * branchEmb v_min N 1 x =
          ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by simpa using two_pow_mul_branchEmb v_min N 1 x
      have hval : ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * branchEmb v_min N 1 x).val = 3 * x.val + 1 := by
        rw [hmul, ZMod.val_natCast, Nat.mod_eq_of_lt (branchEmb_val_lt N x)]
      have hm1 : (2 ^ (v_min + 1) * (branchEmb v_min N 1 x).val) % 3 = 1 := by
        rw [← val_mod_three_eq_mul_mod_three, hval]; omega
      have hm2 : (2 ^ v_min * (branchEmb v_min N 1 x).val) % 3 = 2 := by
        have h2 : (2 ^ (v_min + 1) * (branchEmb v_min N 1 x).val) % 3 =
            (2 * ((2 ^ v_min * (branchEmb v_min N 1 x).val) % 3)) % 3 := by
          rw [pow_succ', mul_assoc, Nat.mul_mod]
        omega
      have hne0 : (branchEmb v_min N 1 x).val % 3 ≠ 0 := by
        intro h0; have : (2 ^ v_min * (branchEmb v_min N 1 x).val) % 3 = 0 := by rw [Nat.mul_mod, h0]; simp
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne0, by omega⟩
    · intro x₁ _ x₂ _ h; exact branchEmb_inj v_min N 1 h
    · intro y hy
      rcases (Finset.mem_filter.mp hy).2 with ⟨hne0, hnm1⟩
      have hm2 : (2 ^ v_min * y.val) % 3 = 2 := by
        have h2n : 2 ^ v_min % 3 = 1 ∨ 2 ^ v_min % 3 = 2 := by
          have : ¬ (3 ∣ 2 ^ v_min) := fun hd => by have := Nat.prime_three.dvd_of_dvd_pow hd; omega
          have : 2 ^ v_min % 3 ≠ 0 := fun h => this (Nat.dvd_of_mod_eq_zero h)
          omega
        have hy12 : y.val % 3 = 1 ∨ y.val % 3 = 2 := by omega
        have hne : (2 ^ v_min * y.val) % 3 ≠ 0 := by
          rw [Nat.mul_mod]
          rcases h2n with h | h <;> rcases hy12 with hy | hy <;> simp [h, hy]
        omega
      have hzv : ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y).val % 3 = 1 := by
        rw [val_mod_three_eq_mul_mod_three, pow_succ', mul_assoc, Nat.mul_mod, hm2]
      set z := (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y
      have hdiv_lt : z.val / 3 < 3 ^ N := Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact z.val_lt)
      refine ⟨((z.val / 3 : ℕ) : ZMod (3 ^ N)), Finset.mem_univ _, ?_⟩
      have hxval : (((z.val / 3 : ℕ) : ZMod (3 ^ N))).val = z.val / 3 := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
      have h3x1 : 3 * (((z.val / 3 : ℕ) : ZMod (3 ^ N))).val + 1 = z.val := by rw [hxval]; omega
      have hmul : (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * branchEmb v_min N 1 ((z.val / 3 : ℕ) : ZMod (3 ^ N)) =
          (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y := by
        have hb := two_pow_mul_branchEmb v_min N 1 ((z.val / 3 : ℕ) : ZMod (3 ^ N))
        simp only [Fin.val_one] at hb
        rw [hb, h3x1, ZMod.natCast_zmod_val]
      have hinv := congrArg (fun t => inv2Z (N + 1) ^ (v_min + 1) * t) hmul
      have hcancel : inv2Z (N + 1) ^ (v_min + 1) * (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) = 1 := by
        rw [← mul_pow, inv2Z_mul_two, one_pow]
      rw [← mul_assoc, ← mul_assoc, hcancel, one_mul, one_mul] at hinv
      exact hinv
  rw [hpart, hbij0, hbij1]

private lemma liftER_branchEmb_zero (v_min N : ℕ) (f : ZMod (3 ^ N) → ℝ) (x : ZMod (3 ^ N)) :
    liftER v_min N f (branchEmb v_min N 0 x) = (3 / 2 : ℝ) * f x := by
  set y := branchEmb v_min N 0 x
  have hmul : (2 : ZMod (3 ^ (N + 1))) ^ v_min * y = ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
    simpa using two_pow_mul_branchEmb v_min N 0 x
  have hval : ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y).val = 3 * x.val + 1 := by
    rw [hmul, ZMod.val_natCast, Nat.mod_eq_of_lt (branchEmb_val_lt N x)]
  have hmod1 : (2 ^ v_min * y.val) % 3 = 1 := by
    rw [← val_mod_three_eq_mul_mod_three N v_min y, hval]; omega
  have hy_ne0 : y.val % 3 ≠ 0 := by
    intro h0; have : (2 ^ v_min * y.val) % 3 = 0 := by rw [Nat.mul_mod, h0]; simp
    omega
  have hsub : ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val = 3 * x.val := by
    rw [hmul]
    have h3 : ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) - 1 = ((3 * x.val : ℕ) : ZMod (3 ^ (N + 1))) := by
      push_cast; ring
    rw [h3, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := branchEmb_val_lt N x; omega)]
  unfold liftER
  simp only [hy_ne0, hmod1, ↓reduceIte]
  rw [hsub, Nat.mul_div_right _ (by decide), ZMod.natCast_zmod_val]

private lemma liftER_branchEmb_one (v_min N : ℕ) (f : ZMod (3 ^ N) → ℝ) (x : ZMod (3 ^ N)) :
    liftER v_min N f (branchEmb v_min N 1 x) = (3 / 4 : ℝ) * f x := by
  set y := branchEmb v_min N 1 x
  have hmul : (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y = ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
    simpa using two_pow_mul_branchEmb v_min N 1 x
  have hval : ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y).val = 3 * x.val + 1 := by
    rw [hmul, ZMod.val_natCast, Nat.mod_eq_of_lt (branchEmb_val_lt N x)]
  have hmod1 : (2 ^ (v_min + 1) * y.val) % 3 = 1 := by
    rw [← val_mod_three_eq_mul_mod_three N (v_min + 1) y, hval]; omega
  have hmod2 : (2 ^ v_min * y.val) % 3 = 2 := by
    have h2 : (2 ^ (v_min + 1) * y.val) % 3 = (2 * ((2 ^ v_min * y.val) % 3)) % 3 := by
      rw [pow_succ', mul_assoc, Nat.mul_mod]
    omega
  have hy_ne0 : y.val % 3 ≠ 0 := by
    intro h0; have : (2 ^ v_min * y.val) % 3 = 0 := by rw [Nat.mul_mod, h0]; simp
    omega
  have hsub : ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y - 1).val = 3 * x.val := by
    rw [hmul]
    have h3 : ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) - 1 = ((3 * x.val : ℕ) : ZMod (3 ^ (N + 1))) := by
      push_cast; ring
    rw [h3, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := branchEmb_val_lt N x; omega)]
  unfold liftER
  have hne1 : (2 ^ v_min * y.val) % 3 ≠ 1 := by omega
  simp only [hy_ne0, hne1, ↓reduceIte]
  rw [hsub, Nat.mul_div_right _ (by decide), ZMod.natCast_zmod_val]

private lemma sum_abs_liftER (v_min N : ℕ) (u : ZMod (3 ^ N) → ℝ) :
    ∑ y : ZMod (3 ^ (N + 1)), |liftER v_min N u y| = (9 / 4 : ℝ) * ∑ x : ZMod (3 ^ N), |u x| := by
  rw [sum_branch_decomp v_min N (fun y => |liftER v_min N u y|)
    (fun y h0 => by unfold liftER; simp [h0])]
  simp_rw [liftER_branchEmb_zero, liftER_branchEmb_one, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4),
    ← Finset.mul_sum]
  ring

private lemma liftER_shift_two (v_min N : ℕ) (f : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ (N + 1))) :
    liftER (v_min + 2) N f y = liftER v_min N (fun x => f (t4Map N x)) y := by
  unfold liftER
  by_cases h0 : y.val % 3 = 0
  · simp [h0]
  · have h4mod : ∀ k : ℕ, (2 ^ (k + 2) * y.val) % 3 = (2 ^ k * y.val) % 3 := by
      intro k; rw [show 2 ^ (k + 2) * y.val = 4 * (2 ^ k * y.val) by ring, Nat.mul_mod]; simp
    have hq_t4 : ∀ k : ℕ, (2 ^ k * y.val) % 3 = 1 →
        ((((2 : ZMod (3 ^ (N + 1))) ^ (k + 2) * y - 1).val / 3 : ℕ) : ZMod (3 ^ N)) =
        t4Map N ((((2 : ZMod (3 ^ (N + 1))) ^ k * y - 1).val / 3 : ℕ) : ZMod (3 ^ N)) := by
      intro k hk1
      set z := (2 : ZMod (3 ^ (N + 1))) ^ k * y
      have hz1 : z.val % 3 = 1 := by rw [val_mod_three_eq_mul_mod_three]; exact hk1
      have hzm1 : (z - 1).val = z.val - 1 := by
        have hcast : ((z.val - 1 : ℕ) : ZMod (3 ^ (N + 1))) = z - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ z.val), ZMod.natCast_zmod_val, Nat.cast_one]
        rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := z.val_lt; omega)]
      set q := (z - 1).val / 3
      have h3q : 3 * q + 1 = z.val := by dsimp only [q]; rw [hzm1]; omega
      have hz4 : (2 : ZMod (3 ^ (N + 1))) ^ (k + 2) * y - 1 =
          ((3 * (4 * q + 1) : ℕ) : ZMod (3 ^ (N + 1))) := by
        have h24 : (2 : ZMod (3 ^ (N + 1))) ^ (k + 2) * y = 4 * z := by
          dsimp only [z]; rw [pow_add (2 : ZMod (3 ^ (N + 1))) k 2]; norm_num; ring
        rw [h24, show z = ((3 * q + 1 : ℕ) : ZMod (3 ^ (N + 1))) by rw [h3q, ZMod.natCast_zmod_val]]
        push_cast; ring
      have hv : ((2 : ZMod (3 ^ (N + 1))) ^ (k + 2) * y - 1).val = (3 * (4 * q + 1)) % (3 ^ (N + 1)) := by
        rw [hz4, ZMod.val_natCast]
      rw [hv, pow_succ', Nat.mul_mod_mul_left, Nat.mul_div_right _ (by decide)]
      unfold t4Map
      rw [ZMod.natCast_mod]; push_cast; rfl
    simp only [h0, ↓reduceIte]
    rw [h4mod v_min]
    by_cases h1 : (2 ^ v_min * y.val) % 3 = 1
    · simp only [h1, ↓reduceIte]; rw [hq_t4 v_min h1]
    · have h1' : (2 ^ (v_min + 1) * y.val) % 3 = 1 := by
        have h2n : 2 ^ v_min % 3 = 1 ∨ 2 ^ v_min % 3 = 2 := by
          have : ¬ (3 ∣ 2 ^ v_min) := fun hd => by have := Nat.prime_three.dvd_of_dvd_pow hd; omega
          have : 2 ^ v_min % 3 ≠ 0 := fun h => this (Nat.dvd_of_mod_eq_zero h)
          omega
        have hy12 : y.val % 3 = 1 ∨ y.val % 3 = 2 := by omega
        have hmul2 : (2 ^ v_min * y.val) % 3 = 2 := by
          rw [Nat.mul_mod] at h1 ⊢
          rcases h2n with h2 | h2 <;> rcases hy12 with hy | hy <;> simp [h2, hy] at h1 ⊢
        rw [pow_succ', mul_assoc, Nat.mul_mod, hmul2]
      simp only [h1, ↓reduceIte]
      rw [show v_min + 2 + 1 = (v_min + 1) + 2 by omega, hq_t4 (v_min + 1) h1']

private lemma resolventFR_comp_t4 (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (x : ZMod (3 ^ N)) :
    resolventFR N (fun z => f (t4Map N z)) x = resolventFR N f (t4Map N x) := by
  unfold resolventFR
  congr 1
  apply Finset.sum_congr rfl; intro r _
  dsimp only
  rw [← Function.iterate_succ_apply' (t4Map N), Function.iterate_succ_apply (t4Map N)]

/-- **Theorem 2.1 (`[LF1A]` — Formal Barrier #30): Exact `1`-Step `L^1`-Shell Operator Norm,
Exact Closed-Form Fiber-Dipole Formula (`∀ N ≥ 1, ∀ v_min`), & `v_min + 2` `L^1`-Shell Equivalence**:
1. Universal `L^1` non-expansion: `3⁻¹ ∑ |ℒ_{v_min} f| ≤ ∑ |f|` (`∀ v_min, N, f`);
2. Exact `v_min + 2` `L^1`-shell equivalence (`SHIFT == V ≥ 2` at `k = 1, 2` and all `N`);
3. **Exact Closed-Form Fiber-Dipole Attainment (Formal Barrier #30)**: for EVERY `N ≥ 1` and EVERY `v_min : ℕ`,
   there exists a unit-`L^1` fiber dipole `f_dip ∈ V_N ⊖ V_{N-1}` (`∑ |f_dip| = 1`) satisfying
   `3⁻¹ ∑ |ℒ_{v_min} f_dip| = (1 - (1/4)^{2·3^{N-1}}) / (1 + (1/4)^{3^{N-1}} + (1/4)^{2·3^{N-1}}) > 1 - 2 · (1/4)^{3^{N-1}}`;
4. Exact `N = 2` rational benchmark `1365 / 1387` (`= 0.9841384...`)! -/
theorem formal_barrier_thirty_exact_l1_shell_dipole_norm_and_v_min_shift :
    -- (1) Universal L^1 non-expansion
    (∀ (v_min N : ℕ) (f : ZMod (3 ^ N) → ℝ),
      (3 : ℝ)⁻¹ * ∑ y : ZMod (3 ^ (N + 1)), |syrStepLR v_min N f y| ≤ ∑ x : ZMod (3 ^ N), |f x|) ∧
    -- (2) Exact v_min + 2 L^1-shell equivalence (k = 1 and k = 2)
    (∀ (v_min N : ℕ) (f : ZMod (3 ^ N) → ℝ),
      (∑ y : ZMod (3 ^ (N + 1)), |syrStepLR (v_min + 2) N f y| =
        ∑ y : ZMod (3 ^ (N + 1)), |syrStepLR v_min N (fun x => f (t4Map N x)) y|) ∧
      (∑ z : ZMod (3 ^ (N + 2)), |syrStepLR (v_min + 2) (N + 1) (syrStepLR (v_min + 2) N f) z| =
        ∑ z : ZMod (3 ^ (N + 2)), |syrStepLR v_min (N + 1) (syrStepLR v_min N (fun x => f (t4Map N x))) z|)) ∧
    -- (3) Formal Barrier #30: Exact closed-form fiber-dipole L^1 norm ∀ N ≥ 1, ∀ v_min!
    (∀ (v_min N : ℕ), 1 ≤ N →
      ∃ f : ZMod (3 ^ N) → ℝ, isShellZeroR N f ∧ (∑ x : ZMod (3 ^ N), |f x| = 1) ∧
        (3 : ℝ)⁻¹ * ∑ y : ZMod (3 ^ (N + 1)), |syrStepLR v_min N f y| =
          (1 - (1 / 4 : ℝ) ^ (2 * 3 ^ (N - 1))) /
            (1 + (1 / 4 : ℝ) ^ (3 ^ (N - 1)) + (1 / 4 : ℝ) ^ (2 * 3 ^ (N - 1))) ∧
        1 - 2 * (1 / 4 : ℝ) ^ (3 ^ (N - 1)) <
          (3 : ℝ)⁻¹ * ∑ y : ZMod (3 ^ (N + 1)), |syrStepLR v_min N f y|) ∧
    -- (4) Exact N = 2 rational benchmark 1365 / 1387
    ((1 - (1 / 4 : ℝ) ^ (2 * 3 ^ (2 - 1))) /
      (1 + (1 / 4 : ℝ) ^ (3 ^ (2 - 1)) + (1 / 4 : ℝ) ^ (2 * 3 ^ (2 - 1))) = 1365 / 1387) := by
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · -- (1) Universal L^1 non-expansion
    intro v_min N f
    unfold syrStepLR
    rw [sum_abs_liftER]
    let M := 3 ^ N
    have hM : 1 ≤ M := three_pow_pos N
    have h1mq : 0 < 1 - (1 / 4 : ℝ) ^ M := by
      have : (1 / 4 : ℝ) ^ M < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
      linarith
    have hF_l1 : ∑ x : ZMod (3 ^ N), |resolventFR N f x| ≤ (4 / 3 : ℝ) * ∑ x : ZMod (3 ^ N), |f x| := by
      have hpt : ∀ x : ZMod (3 ^ N), |resolventFR N f x| ≤
          (1 - (1 / 4 : ℝ) ^ M)⁻¹ * ∑ r ∈ Finset.range M, (1 / 4 : ℝ) ^ r * |f ((t4Map N)^[r] x)| := by
        intro x; unfold resolventFR
        rw [abs_mul, abs_of_pos (inv_pos.mpr h1mq)]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h1mq.le)
        calc
          |∑ r ∈ Finset.range M, (1 / 4 : ℝ) ^ r * f ((t4Map N)^[r] x)|
              ≤ ∑ r ∈ Finset.range M, |(1 / 4 : ℝ) ^ r * f ((t4Map N)^[r] x)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ r ∈ Finset.range M, (1 / 4 : ℝ) ^ r * |f ((t4Map N)^[r] x)| := by
                apply Finset.sum_congr rfl; intro r _
                rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ r)]
      have hsum_le : ∑ x : ZMod (3 ^ N), |resolventFR N f x| ≤
          (1 - (1 / 4 : ℝ) ^ M)⁻¹ * ∑ r ∈ Finset.range M, (1 / 4 : ℝ) ^ r *
            (∑ x : ZMod (3 ^ N), |f ((t4Map N)^[r] x)|) := by
        calc
          ∑ x : ZMod (3 ^ N), |resolventFR N f x|
              ≤ ∑ x : ZMod (3 ^ N), ((1 - (1 / 4 : ℝ) ^ M)⁻¹ *
                  ∑ r ∈ Finset.range M, (1 / 4 : ℝ) ^ r * |f ((t4Map N)^[r] x)|) :=
                Finset.sum_le_sum fun x _ => hpt x
          _ = (1 - (1 / 4 : ℝ) ^ M)⁻¹ * ∑ r ∈ Finset.range M, ∑ x : ZMod (3 ^ N),
                (1 / 4 : ℝ) ^ r * |f ((t4Map N)^[r] x)| := by rw [← Finset.mul_sum, Finset.sum_comm]
          _ = _ := by
                congr 1; apply Finset.sum_congr rfl; intro r _; rw [← Finset.mul_sum]
      have hbij : ∀ r : ℕ, ∑ x : ZMod (3 ^ N), |f ((t4Map N)^[r] x)| = ∑ x : ZMod (3 ^ N), |f x| := by
        intro r
        exact Equiv.sum_comp (Equiv.ofBijective _ ((t4Map_bijective N).iterate r)) (fun x => |f x|)
      simp_rw [hbij, ← Finset.sum_mul] at hsum_le
      have hgeom : ∑ r ∈ Finset.range M, (1 / 4 : ℝ) ^ r = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ M) := by
        have hg := geom_sum_mul (1 / 4 : ℝ) M
        linarith
      rw [hgeom] at hsum_le
      have hcancel : (1 - (1 / 4 : ℝ) ^ M)⁻¹ * ((4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ M) *
          ∑ x : ZMod (3 ^ N), |f x|) = (4 / 3 : ℝ) * ∑ x : ZMod (3 ^ N), |f x| := by
        field_simp [ne_of_gt h1mq]
      linarith
    linarith
  · -- (2) Exact v_min + 2 L^1-shell equivalence (k = 1, 2)
    intro v_min N f
    have hstep : ∀ (v M : ℕ) (h : ZMod (3 ^ M) → ℝ),
        syrStepLR (v + 2) M h = syrStepLR v M (fun x => h (t4Map M x)) := by
      intro v M h; funext y; unfold syrStepLR
      rw [liftER_shift_two]
      have hcomp : (fun x => resolventFR M h (t4Map M x)) = resolventFR M (fun x => h (t4Map M x)) :=
        funext fun x => (resolventFR_comp_t4 M h x).symm
      rw [hcomp]
    constructor
    · rw [hstep v_min N f]
    · rw [hstep v_min N f]
      set g := syrStepLR v_min N (fun x => f (t4Map N x))
      rw [hstep v_min (N + 1) g]
      unfold syrStepLR
      rw [sum_abs_liftER, sum_abs_liftER]
      congr 1
      simp_rw [resolventFR_comp_t4 (N + 1) g]
      exact Equiv.sum_comp (Equiv.ofBijective _ (t4Map_bijective (N + 1))) (fun y => |resolventFR (N + 1) g y|)
  · -- (3) Formal Barrier #30: exact fiber dipole f_dip = (1/2) (e_0 - e_b), b = (t4Map N)^[3^{N-1}] 0!
    intro v_min N hN
    let K := 3 ^ (N - 1)
    let M := 3 ^ N
    have hK_pos : 1 ≤ K := three_pow_pos (N - 1)
    have hMK : M = 3 * K := by
      dsimp only [M, K]
      conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
    let b : ZMod (3 ^ N) := (t4Map N)^[K] 0
    have hb_ne0 : b ≠ 0 := by
      intro h0
      have hdvd : 3 ^ N ∣ K := (t4Map_iterate_zero_eq_zero_iff N K).mp h0
      have hle := Nat.le_of_dvd hK_pos hdvd
      omega
    -- Show b is in the 0-fiber: b = K or b = 2 * K in ZMod (3 ^ N)!
    have hb_fiber : b = ((K : ℕ) : ZMod (3 ^ N)) ∨ b = ((2 * K : ℕ) : ZMod (3 ^ N)) := by
      dsimp only [b]; rw [t4Map_iterate, mul_zero, zero_add]
      rcases four_pow_three_pow_sub_one_exact (N - 1) with ⟨⟨k, hk⟩, hnd⟩
      have hN1 : N - 1 + 1 = N := by omega
      rw [hN1] at hk
      have hdiv : (4 ^ K - 1) / 3 = K * k := by
        dsimp only [K]
        rw [hk, show 3 ^ N = 3 * 3 ^ (N - 1) from hMK, mul_assoc, Nat.mul_div_right _ (by decide)]
      have h3_nd_k : ¬ (3 ∣ k) := by
        rintro ⟨q, rfl⟩
        apply hnd; refine ⟨q, ?_⟩
        rw [show N - 1 + 2 = N + 1 by omega, hk, pow_succ]; ring
      have hk_mod : k % 3 = 1 ∨ k % 3 = 2 := by
        have : k % 3 ≠ 0 := fun h => h3_nd_k (Nat.dvd_of_mod_eq_zero h)
        omega
      have h3K0 : ((3 * K : ℕ) : ZMod (3 ^ N)) = 0 := by
        rw [← hMK]; exact ZMod.natCast_self (3 ^ N)
      have hq_rem : ((K * k : ℕ) : ZMod (3 ^ N)) = ((K * (k % 3) : ℕ) : ZMod (3 ^ N)) := by
        have hdecomp : k = 3 * (k / 3) + k % 3 := (Nat.div_add_mod k 3).symm
        conv_lhs => rw [hdecomp]
        have hmul : K * (3 * (k / 3) + k % 3) = (3 * K) * (k / 3) + K * (k % 3) := by ring
        rw [hmul, Nat.cast_add, Nat.cast_mul, h3K0, zero_mul, zero_add]
      rw [hdiv, hq_rem]
      rcases hk_mod with h1 | h2
      · left; rw [h1, mul_one]
      · right; rw [h2, mul_comm]
    let f : ZMod (3 ^ N) → ℝ := fun x => if x = 0 then (1 / 2 : ℝ) else if x = b then -(1 / 2 : ℝ) else 0
    have hK_ne0 : ((K : ℕ) : ZMod (3 ^ N)) ≠ 0 := by
      intro h0
      have hdvd : 3 ^ N ∣ K := (ZMod.natCast_eq_zero_iff K (3 ^ N)).mp h0
      have := Nat.le_of_dvd hK_pos hdvd; omega
    have h2K_ne0 : ((2 * K : ℕ) : ZMod (3 ^ N)) ≠ 0 := by
      intro h0
      have hdvd : 3 ^ N ∣ 2 * K := (ZMod.natCast_eq_zero_iff (2 * K) (3 ^ N)).mp h0
      have := Nat.le_of_dvd (by omega) hdvd; omega
    have hK_ne2K : ((K : ℕ) : ZMod (3 ^ N)) ≠ ((2 * K : ℕ) : ZMod (3 ^ N)) := by
      intro heq
      apply hK_ne0
      have h2k : ((2 * K : ℕ) : ZMod (3 ^ N)) = ((K : ℕ) : ZMod (3 ^ N)) + ((K : ℕ) : ZMod (3 ^ N)) := by
        push_cast; ring
      linear_combination -heq - h2k
    -- Verify f ∈ V_N ⊖ V_{N - 1}
    have hf_sh : isShellZeroR N f := by
      intro z
      dsimp only [f]
      change (if ((z.val : ℕ) : ZMod (3 ^ N)) = 0 then (1 / 2 : ℝ) else if ((z.val : ℕ) : ZMod (3 ^ N)) = b then -(1 / 2 : ℝ) else 0) +
        (if (((z.val + K : ℕ) : ZMod (3 ^ N))) = 0 then (1 / 2 : ℝ) else if (((z.val + K : ℕ) : ZMod (3 ^ N))) = b then -(1 / 2 : ℝ) else 0) +
        (if (((z.val + 2 * K : ℕ) : ZMod (3 ^ N))) = 0 then (1 / 2 : ℝ) else if (((z.val + 2 * K : ℕ) : ZMod (3 ^ N))) = b then -(1 / 2 : ℝ) else 0) = 0
      by_cases hz0 : z.val = 0
      · rw [hz0, zero_add, zero_add, Nat.cast_zero]
        rcases hb_fiber with hb1 | hb2
        · rw [hb1]; simp only [hK_ne0, h2K_ne0, hK_ne2K.symm, ↓reduceIte]; norm_num
        · rw [hb2]; simp only [hK_ne0, h2K_ne0, hK_ne2K, ↓reduceIte]; norm_num
      · have hne0 : ((z.val : ℕ) : ZMod (3 ^ N)) ≠ 0 := by
          intro h0
          have hv := congrArg ZMod.val h0
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := z.isLt; omega), ZMod.val_zero] at hv
          omega
        have hne1 : (((z.val + K : ℕ) : ZMod (3 ^ N))) ≠ 0 := by
          intro h0
          have hv := congrArg ZMod.val h0
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := z.isLt; omega), ZMod.val_zero] at hv
          omega
        have hne2 : (((z.val + 2 * K : ℕ) : ZMod (3 ^ N))) ≠ 0 := by
          intro h0
          have hv := congrArg ZMod.val h0
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := z.isLt; omega), ZMod.val_zero] at hv
          omega
        have hneb : ∀ c : ℕ, c < 3 → (((z.val + c * K : ℕ) : ZMod (3 ^ N))) ≠ b := by
          intro c hc heq
          have hval_lt : z.val + c * K < 3 ^ N := by
            have hc2 : c ≤ 2 := by omega
            have hzlt : z.val < K := z.isLt
            dsimp only [M] at hMK
            nlinarith
          have hmodK : (((z.val + c * K : ℕ) : ZMod (3 ^ N))).val % K = z.val := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hval_lt, Nat.add_mul_mod_self_right,
              Nat.mod_eq_of_lt z.isLt]
          have hb_modK : b.val % K = 0 := by
            rcases hb_fiber with hb1 | hb2
            · rw [hb1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : K < 3 ^ N)]; exact Nat.mod_self K
            · rw [hb2, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : 2 * K < 3 ^ N)]; exact Nat.mul_mod_left 2 K
          rw [heq] at hmodK; omega
        have hb0 : ((z.val : ℕ) : ZMod (3 ^ N)) ≠ b := by simpa using hneb 0 (by decide)
        have hb1 : (((z.val + K : ℕ) : ZMod (3 ^ N))) ≠ b := by simpa using hneb 1 (by decide)
        have hb2 : (((z.val + 2 * K : ℕ) : ZMod (3 ^ N))) ≠ b := hneb 2 (by decide)
        simp only [hne0, hne1, hne2, hb0, hb1, hb2, ↓reduceIte]; norm_num
    -- Verify ∑ |f x| = 1
    have hf_l1 : ∑ x : ZMod (3 ^ N), |f x| = 1 := by
      have hsub : Finset.univ.filter (fun x : ZMod (3 ^ N) => x = 0 ∨ x = b) = {0, b} := by
        ext x; simp
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : ZMod (3 ^ N) => x = 0 ∨ x = b)]
      have hrest : ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ N) => ¬ (x = 0 ∨ x = b)), |f x| = 0 := by
        apply Finset.sum_eq_zero; intro x hx
        have h := (Finset.mem_filter.mp hx).2
        have hx0 : x ≠ 0 := fun h0 => h (Or.inl h0)
        have hxb : x ≠ b := fun h1 => h (Or.inr h1)
        dsimp only [f]; simp [hx0, hxb]
      rw [hrest, add_zero, hsub, Finset.sum_pair hb_ne0.symm]
      dsimp only [f]; simp [hb_ne0]; norm_num
    -- Compute ∑ |resolventFR N f x| EXACTLY along the single T_4-cycle x_r = (t4Map N)^[r] 0!
    let q : ℝ := 1 / 4
    have hq_pos : 0 < q := by dsimp only [q]; norm_num
    have h1mqM : 0 < 1 - q ^ M := by
      have : q ^ M < 1 := pow_lt_one₀ hq_pos.le (by dsimp only [q]; norm_num) (by omega)
      linarith
    have horb_eq : ∀ (r j : ℕ), r < M → j < M →
        ((t4Map N)^[j] ((t4Map N)^[r] 0) = 0 ↔ j = (M - r) % M) ∧
        ((t4Map N)^[j] ((t4Map N)^[r] 0) = b ↔ j = (M + K - r) % M) := by
      intro r j hr hj
      have hcyc : ∀ (a c : ℕ), a < M → c < M →
          ((t4Map N)^[a] 0 = (t4Map N)^[c] 0 ↔ a = c) := by
        intro a c ha hc
        constructor
        · intro heq
          have h := (t4Map_orbit_bijective N).1 (show (t4Map N)^[(⟨a, ha⟩ : Fin M).val] 0 =
            (t4Map N)^[(⟨c, hc⟩ : Fin M).val] 0 from heq)
          exact congrArg Fin.val h
        · rintro rfl; rfl
      have hmod : ∀ n : ℕ, (t4Map N)^[n] 0 = (t4Map N)^[n % M] 0 := by
        intro n
        have hd : n = M * (n / M) + n % M := (Nat.div_add_mod n M).symm
        conv_lhs => rw [hd, Function.iterate_add_apply]
        have hM_id : ∀ t : ℕ, ∀ y : ZMod (3 ^ N), (t4Map N)^[M * t] y = y := by
          intro t; induction t with
          | zero => intro y; simp
          | succ t iht =>
            intro y; rw [Nat.mul_succ, Function.iterate_add_apply, iht, t4Map_iterate_three_pow]
        exact hM_id (n / M) _
      constructor
      · rw [← Function.iterate_add_apply, hmod (j + r)]
        have hcyc0 : (t4Map N)^[(j + r) % M] 0 = 0 ↔ (j + r) % M = 0 := by
          simpa using hcyc ((j + r) % M) 0 (Nat.mod_lt _ (by omega)) (by omega)
        rw [hcyc0]
        constructor
        · intro hdiv
          have : j + r = 0 ∨ j + r = M := by
            have := Nat.dvd_of_mod_eq_zero hdiv
            rcases this with ⟨t, ht⟩
            have : t = 0 ∨ t = 1 := by
              by_contra h
              have ht2 : 2 ≤ t := by omega
              nlinarith [ht, hr, hj]
            rcases this with rfl | rfl <;> omega
          rcases this with h0' | hM'
          · have : j = 0 ∧ r = 0 := by omega
            rcases this with ⟨rfl, rfl⟩; simp
          · have : M - r < M := by omega
            rw [Nat.mod_eq_of_lt this]; omega
        · intro hj_eq
          by_cases hr0 : r = 0
          · subst hr0; simp at hj_eq; subst hj_eq; simp
          · have hlt : M - r < M := by omega
            rw [Nat.mod_eq_of_lt hlt] at hj_eq
            rw [hj_eq, show M - r + r = M by omega, Nat.mod_self]
      · dsimp only [b]
        rw [← Function.iterate_add_apply, hmod (j + r)]
        rw [hcyc _ _ (Nat.mod_lt _ (by omega)) (by omega)]
        constructor
        · intro hrem
          have hcases : j + r = K ∨ j + r = M + K := by
            have hd := Nat.div_add_mod (j + r) M
            rw [hrem] at hd
            have hq_le : (j + r) / M = 0 ∨ (j + r) / M = 1 := by
              have hlt2 : (j + r) / M < 2 := Nat.div_lt_of_lt_mul (by omega)
              have hge0 : 0 ≤ (j + r) / M := Nat.zero_le _
              omega
            rcases hq_le with h0' | h1'
            · rw [h0', mul_zero, zero_add] at hd; left; omega
            · rw [h1', mul_one] at hd; right; omega
          rcases hcases with h1 | h2
          · have hlt : K - r < M := by omega
            rw [show M + K - r = M + (K - r) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]; omega
          · have hlt : M + K - r < M := by omega
            rw [Nat.mod_eq_of_lt hlt]; omega
        · intro hj_eq
          by_cases hrK : r ≤ K
          · have hlt : K - r < M := by omega
            rw [show M + K - r = M + (K - r) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hlt] at hj_eq
            rw [hj_eq, show K - r + r = K by omega, Nat.mod_eq_of_lt (by omega)]
          · have hlt : M + K - r < M := by omega
            rw [Nat.mod_eq_of_lt hlt] at hj_eq
            rw [hj_eq, show M + K - r + r = M + K by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    -- Evaluate resolventFR N f ((t4Map N)^[r] 0) for each r < M!
    have hres_eval : ∀ r : ℕ, r < M →
        resolventFR N f ((t4Map N)^[r] 0) =
          (1 / 2 : ℝ) * (1 - q ^ M)⁻¹ * (q ^ ((M - r) % M) - q ^ ((M + K - r) % M)) := by
      intro r hr
      unfold resolventFR
      set a0 := (M - r) % M
      set a1 := (M + K - r) % M
      have ha0_lt : a0 < M := Nat.mod_lt _ (by omega)
      have ha1_lt : a1 < M := Nat.mod_lt _ (by omega)
      have hne_a : a0 ≠ a1 := by
        intro heq
        have h1 := ((horb_eq r a0 hr ha0_lt).1).mpr rfl
        have h2 := ((horb_eq r a0 hr ha0_lt).2).mpr heq
        exact hb_ne0 (h2.symm.trans h1)
      have hsum : ∑ j ∈ Finset.range M, q ^ j * f ((t4Map N)^[j] ((t4Map N)^[r] 0)) =
          (1 / 2 : ℝ) * (q ^ a0 - q ^ a1) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range M) (fun j => j = a0 ∨ j = a1)]
        have hrest : ∑ j ∈ (Finset.range M).filter (fun j => ¬ (j = a0 ∨ j = a1)),
            q ^ j * f ((t4Map N)^[j] ((t4Map N)^[r] 0)) = 0 := by
          apply Finset.sum_eq_zero; intro j hj
          rcases Finset.mem_filter.mp hj with ⟨hjM, hne⟩
          have hj_lt : j < M := Finset.mem_range.mp hjM
          have h0 : (t4Map N)^[j] ((t4Map N)^[r] 0) ≠ 0 :=
            fun h => hne (Or.inl (((horb_eq r j hr hj_lt).1).mp h))
          have h1 : (t4Map N)^[j] ((t4Map N)^[r] 0) ≠ b :=
            fun h => hne (Or.inr (((horb_eq r j hr hj_lt).2).mp h))
          dsimp only [f]; simp [h0, h1]
        have hpair : (Finset.range M).filter (fun j => j = a0 ∨ j = a1) = {a0, a1} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · exact And.right
          · rintro (rfl | rfl)
            · exact ⟨ha0_lt, Or.inl rfl⟩
            · exact ⟨ha1_lt, Or.inr rfl⟩
        rw [hrest, add_zero, hpair, Finset.sum_pair hne_a]
        have hf0 : f ((t4Map N)^[a0] ((t4Map N)^[r] 0)) = 1 / 2 := by
          rw [((horb_eq r a0 hr ha0_lt).1).mpr rfl]; dsimp only [f]; simp
        have hf1 : f ((t4Map N)^[a1] ((t4Map N)^[r] 0)) = -(1 / 2) := by
          rw [((horb_eq r a1 hr ha1_lt).2).mpr rfl]; dsimp only [f]; simp [hb_ne0]
        rw [hf0, hf1]; ring
      dsimp only [q] at hsum ⊢
      rw [hsum]; ring
    -- Sum |resolventFR N f x| over ZMod (3 ^ N) by pulling back along the single T_4-orbit bijection!
    have hl1_u : ∑ x : ZMod (3 ^ N), |resolventFR N f x| =
        (4 / 3 : ℝ) * ((1 - q ^ (2 * K)) / (1 + q ^ K + q ^ (2 * K))) := by
      have hpull : ∑ x : ZMod (3 ^ N), |resolventFR N f x| =
          ∑ r ∈ Finset.range M, |resolventFR N f ((t4Map N)^[r] 0)| := by
        rw [← Equiv.sum_comp (Equiv.ofBijective _ (t4Map_orbit_bijective N)) (fun x => |resolventFR N f x|)]
        exact Fin.sum_univ_eq_sum_range (fun r => |resolventFR N f ((t4Map N)^[r] 0)|) M
      rw [hpull]
      -- Split range M = {0} ∪ Ico 1 (K + 1) ∪ Ico (K + 1) M!
      have hsplit1 : Finset.range M = insert 0 (Finset.Ico 1 M) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      have hsplit2 : Finset.Ico 1 M = Finset.Ico 1 (K + 1) ∪ Finset.Ico (K + 1) M := by
        ext r; simp only [Finset.mem_Ico, Finset.mem_union]; omega
      have hdisj2 : Disjoint (Finset.Ico 1 (K + 1)) (Finset.Ico (K + 1) M) := by
        rw [Finset.disjoint_left]; intro r h1 h2
        have := Finset.mem_Ico.mp h1; have := Finset.mem_Ico.mp h2; omega
      rw [hsplit1, Finset.sum_insert (by simp), hsplit2, Finset.sum_union hdisj2]
      -- Piece 0 (r = 0): (1/2) (1 - q^M)⁻¹ (1 - q^K)
      have hp0 : |resolventFR N f ((t4Map N)^[0] 0)| =
          (1 / 2 : ℝ) * (1 - q ^ M)⁻¹ * (1 - q ^ K) := by
        rw [hres_eval 0 (by omega)]
        simp only [Nat.sub_zero, Nat.mod_self, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : K < M), pow_zero]
        have hge0 : 0 ≤ (1 / 2 : ℝ) * (1 - q ^ M)⁻¹ * (1 - q ^ K) := by
          have : q ^ K ≤ 1 := pow_le_one₀ hq_pos.le (by dsimp only [q]; norm_num)
          have := inv_pos.mpr h1mqM; nlinarith
        exact abs_of_nonneg hge0
      -- Piece 1 (1 ≤ r ≤ K): negative sign! Reindex j = K - r ∈ range K → (1/2)(1-q^M)⁻¹ (1 - q^{2K}) ∑_{j < K} q^j
      have hp1 : ∑ r ∈ Finset.Ico 1 (K + 1), |resolventFR N f ((t4Map N)^[r] 0)| =
          (1 / 2 : ℝ) * (1 - q ^ M)⁻¹ * (1 - q ^ (2 * K)) * ∑ j ∈ Finset.range K, q ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun r _ => K - r) ?_ ?_ ?_ ?_
        · intro r hr; have := Finset.mem_Ico.mp hr; exact Finset.mem_range.mpr (by omega)
        · intro r₁ h1 r₂ h2 heq
          have := Finset.mem_Ico.mp h1; have := Finset.mem_Ico.mp h2; omega
        · intro j hj; have := Finset.mem_range.mp hj
          exact ⟨K - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro r hr
          have h1 := Finset.mem_Ico.mp hr
          rw [hres_eval r (by omega)]
          have hm1 : (M - r) % M = M - r := Nat.mod_eq_of_lt (by omega)
          have hm2 : (M + K - r) % M = K - r := by
            rw [show M + K - r = M + (K - r) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hm1, hm2]
          have hpow_eq : q ^ (M - r) = q ^ (2 * K) * q ^ (K - r) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow_eq]
          have hneg : (1 / 2 : ℝ) * (1 - q ^ M)⁻¹ * (q ^ (2 * K) * q ^ (K - r) - q ^ (K - r)) =
              -((1 / 2 : ℝ) * (1 - q ^ M)⁻¹ * (1 - q ^ (2 * K)) * q ^ (K - r)) := by ring
          rw [hneg, abs_neg]
          have hnn : 0 ≤ (1 / 2 : ℝ) * (1 - q ^ M)⁻¹ * (1 - q ^ (2 * K)) * q ^ (K - r) := by
            have : q ^ (2 * K) ≤ 1 := pow_le_one₀ hq_pos.le (by dsimp only [q]; norm_num)
            have := inv_pos.mpr h1mqM; positivity
          exact abs_of_nonneg hnn
      -- Piece 2 (K + 1 ≤ r < M): positive sign! Reindex j = M - r ∈ Ico 1 (2 K)
      have hp2 : ∑ r ∈ Finset.Ico (K + 1) M, |resolventFR N f ((t4Map N)^[r] 0)| =
          (1 / 2 : ℝ) * (1 - q ^ M)⁻¹ * (1 - q ^ K) * ∑ j ∈ Finset.Ico 1 (2 * K), q ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun r _ => M - r) ?_ ?_ ?_ ?_
        · intro r hr; have := Finset.mem_Ico.mp hr; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        · intro r₁ h1 r₂ h2 heq
          have := Finset.mem_Ico.mp h1; have := Finset.mem_Ico.mp h2; omega
        · intro j hj; have := Finset.mem_Ico.mp hj
          exact ⟨M - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro r hr
          have h1 := Finset.mem_Ico.mp hr
          rw [hres_eval r (by omega)]
          have hm1 : (M - r) % M = M - r := Nat.mod_eq_of_lt (by omega)
          have hm2 : (M + K - r) % M = M + K - r := Nat.mod_eq_of_lt (by omega)
          rw [hm1, hm2]
          have hpow_eq : q ^ (M + K - r) = q ^ K * q ^ (M - r) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow_eq]
          have hpos_eq : (1 / 2 : ℝ) * (1 - q ^ M)⁻¹ * (q ^ (M - r) - q ^ K * q ^ (M - r)) =
              (1 / 2 : ℝ) * (1 - q ^ M)⁻¹ * (1 - q ^ K) * q ^ (M - r) := by ring
          rw [hpos_eq]
          have hnn : 0 ≤ (1 / 2 : ℝ) * (1 - q ^ M)⁻¹ * (1 - q ^ K) * q ^ (M - r) := by
            have : q ^ K ≤ 1 := pow_le_one₀ hq_pos.le (by dsimp only [q]; norm_num)
            have := inv_pos.mpr h1mqM; positivity
          exact abs_of_nonneg hnn
      -- Combine Piece 0 + Piece 2 into ∑_{j ∈ range (2 K)} q^j!
      have hcomb02 : (1 / 2 : ℝ) * (1 - q ^ M)⁻¹ * (1 - q ^ K) +
          (1 / 2 : ℝ) * (1 - q ^ M)⁻¹ * (1 - q ^ K) * ∑ j ∈ Finset.Ico 1 (2 * K), q ^ j =
          (1 / 2 : ℝ) * (1 - q ^ M)⁻¹ * (1 - q ^ K) * ∑ j ∈ Finset.range (2 * K), q ^ j := by
        have hdisj : Finset.range (2 * K) = insert 0 (Finset.Ico 1 (2 * K)) := by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hdisj, Finset.sum_insert (by simp), pow_zero]; ring
      have hgK : ∑ j ∈ Finset.range K, q ^ j = (4 / 3 : ℝ) * (1 - q ^ K) := by
        have hg := geom_sum_mul q K; dsimp only [q] at hg ⊢; linarith
      have hg2K : ∑ j ∈ Finset.range (2 * K), q ^ j = (4 / 3 : ℝ) * (1 - q ^ (2 * K)) := by
        have hg := geom_sum_mul q (2 * K); dsimp only [q] at hg ⊢; linarith
      have hfac3K : 1 - q ^ M = (1 - q ^ K) * (1 + q ^ K + q ^ (2 * K)) := by
        have hM3 : q ^ M = (q ^ K) ^ 3 := by rw [hMK, mul_comm 3 K, pow_mul]
        have h2K : q ^ (2 * K) = (q ^ K) ^ 2 := by rw [mul_comm 2 K, pow_mul]
        rw [hM3, h2K]; ring
      have h1mqK_ne : 1 - q ^ K ≠ 0 := by
        have : q ^ K < 1 := pow_lt_one₀ hq_pos.le (by dsimp only [q]; norm_num) (by omega)
        linarith
      have hden3_ne : 1 + q ^ K + q ^ (2 * K) ≠ 0 := by positivity
      rw [hp0, hp1, hp2]
      have htot : (1 / 2 : ℝ) * (1 - q ^ M)⁻¹ * (1 - q ^ K) +
          ((1 / 2 : ℝ) * (1 - q ^ M)⁻¹ * (1 - q ^ (2 * K)) * ∑ j ∈ Finset.range K, q ^ j +
            (1 / 2 : ℝ) * (1 - q ^ M)⁻¹ * (1 - q ^ K) * ∑ j ∈ Finset.Ico 1 (2 * K), q ^ j) =
          (4 / 3 : ℝ) * (1 - q ^ M)⁻¹ * (1 - q ^ K) * (1 - q ^ (2 * K)) := by
        have hcomb := hcomb02; rw [hg2K] at hcomb; rw [hgK]; linarith
      rw [htot, hfac3K]
      field_simp [h1mqK_ne, hden3_ne]
    refine ⟨f, hf_sh, hf_l1, ?_, ?_⟩
    · unfold syrStepLR; rw [sum_abs_liftER, hl1_u]; dsimp only [q, K]; ring
    · unfold syrStepLR; rw [sum_abs_liftER, hl1_u]
      have hqK_pos : 0 < q ^ K := pow_pos hq_pos K
      have hqK_lt1 : q ^ K < 1 := pow_lt_one₀ hq_pos.le (by dsimp only [q]; norm_num) (by omega)
      have hq2K : q ^ (2 * K) = (q ^ K) ^ 2 := by rw [mul_comm 2 K, pow_mul]
      have hden_pos : 0 < 1 + q ^ K + q ^ (2 * K) := by positivity
      have hsimpl : (3 : ℝ)⁻¹ * ((9 / 4 : ℝ) * ((4 / 3 : ℝ) * ((1 - q ^ (2 * K)) / (1 + q ^ K + q ^ (2 * K))))) =
          (1 - q ^ (2 * K)) / (1 + q ^ K + q ^ (2 * K)) := by ring
      rw [hsimpl, lt_div_iff₀ hden_pos, hq2K]
      dsimp only [q, K] at hqK_pos hqK_lt1 ⊢
      nlinarith [sq_pos_of_pos hqK_pos, pow_pos hqK_pos 3]

/-!
## Section 3: `[LH1A]` Exact `3`-Adic Pontryagin Fourier Phased-Shift Operator &
## Universal All-`N`, All-`v_min`, All-`q' ∈ (2, ∞]` Formal Barrier #31
-/

/-- The additive `3`-adic Pontryagin character `e_N(m) = exp(2π i m / 3^N)` on `ZMod (3 ^ N)`. -/
noncomputable def char3 (N : ℕ) (m : ZMod (3 ^ N)) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) / (3 ^ N : ℂ))

/-- Normalized `3`-adic DFT `dft3 N f k = 3^{-N} ∑_x f(x) e_N(-k x)` on `ZMod (3 ^ N)`. -/
noncomputable def dft3 (N : ℕ) (f : ZMod (3 ^ N) → ℂ) (k : ZMod (3 ^ N)) : ℂ :=
  (3 ^ N : ℂ)⁻¹ * ∑ x : ZMod (3 ^ N), f x * char3 N (-(k * x))

/-- Inverse `3`-adic DFT `idft3 N F x = ∑_k F(k) e_N(k x)` on `ZMod (3 ^ N)`. -/
noncomputable def idft3 (N : ℕ) (F : ZMod (3 ^ N) → ℂ) (x : ZMod (3 ^ N)) : ℂ :=
  ∑ k : ZMod (3 ^ N), F k * char3 N (k * x)

/-- Complex-valued isometry lift `E_{v_min}` on `ZMod (3 ^ N)`. -/
noncomputable def liftEC (v_min N : ℕ) (f : ZMod (3 ^ N) → ℂ) (y : ZMod (3 ^ (N + 1))) : ℂ :=
  if y.val % 3 = 0 then 0
  else if (2 ^ v_min * y.val) % 3 = 1 then
    (3 / 2 : ℂ) * f ((((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3 : ℕ) : ZMod (3 ^ N))
  else
    (3 / 4 : ℂ) * f ((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y - 1).val / 3 : ℕ) : ZMod (3 ^ N))

/-- Complex-valued `T_4`-resolvent `F_N` on `ZMod (3 ^ N)`. -/
noncomputable def resolventFC (N : ℕ) (f : ZMod (3 ^ N) → ℂ) (x : ZMod (3 ^ N)) : ℂ :=
  (1 - (1 / 4 : ℂ) ^ (3 ^ N))⁻¹ *
    ∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℂ) ^ r * f ((t4Map N)^[r] x)

/-- Complex-valued `1`-step Syracuse transfer operator `ℒ_{v_min} = E_{v_min} ∘ F_N`. -/
noncomputable def syrStepLC (v_min N : ℕ) (f : ZMod (3 ^ N) → ℂ) : ZMod (3 ^ (N + 1)) → ℂ :=
  liftEC v_min N (resolventFC N f)

/-- Complex-valued shell-zero predicate `f ∈ V_N ⊖ V_{N - 1}`. -/
def isShellZeroC (N : ℕ) (f : ZMod (3 ^ N) → ℂ) : Prop :=
  ∀ z : Fin (3 ^ (N - 1)),
    f ((z.val : ℕ) : ZMod (3 ^ N)) +
    f (((z.val + 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) +
    f (((z.val + 2 * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) = 0

private lemma three_pow_ne_zero_C (N : ℕ) : (3 ^ N : ℂ) ≠ 0 :=
  pow_ne_zero N (by norm_num : (3 : ℂ) ≠ 0)

private lemma char3_natCast (N n : ℕ) :
    char3 N (n : ZMod (3 ^ N)) = Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (3 ^ N : ℂ)) := by
  unfold char3
  rw [ZMod.val_natCast]
  have hdiv : n = 3 ^ N * (n / 3 ^ N) + n % 3 ^ N := (Nat.div_add_mod n (3 ^ N)).symm
  have h3ne : (3 ^ N : ℂ) ≠ 0 := three_pow_ne_zero_C N
  have hsplit : 2 * Real.pi * Complex.I * (n : ℂ) / (3 ^ N : ℂ) =
      ((n / 3 ^ N : ℕ) : ℂ) * (2 * Real.pi * Complex.I) +
      2 * Real.pi * Complex.I * ((n % 3 ^ N : ℕ) : ℂ) / (3 ^ N : ℂ) := by
    conv_lhs => rw [hdiv]
    push_cast; field_simp [h3ne]
  rw [hsplit, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, one_mul]

private lemma char3_zero (N : ℕ) : char3 N 0 = 1 := by
  unfold char3; simp

private lemma char3_add (N : ℕ) (a b : ZMod (3 ^ N)) :
    char3 N (a + b) = char3 N a * char3 N b := by
  have ha : a = (a.val : ZMod (3 ^ N)) := (ZMod.natCast_zmod_val a).symm
  have hb : b = (b.val : ZMod (3 ^ N)) := (ZMod.natCast_zmod_val b).symm
  calc
    char3 N (a + b) = char3 N (((a.val + b.val : ℕ) : ZMod (3 ^ N))) := by
      conv_lhs => rw [ha, hb]; rw [← Nat.cast_add]
    _ = Complex.exp (2 * Real.pi * Complex.I * ((a.val + b.val : ℕ) : ℂ) / (3 ^ N : ℂ)) :=
      char3_natCast N (a.val + b.val)
    _ = Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (3 ^ N : ℂ) +
        2 * Real.pi * Complex.I * (b.val : ℂ) / (3 ^ N : ℂ)) := by push_cast; ring_nf
    _ = char3 N a * char3 N b := by rw [Complex.exp_add]; rfl

private lemma char3_neg (N : ℕ) (a : ZMod (3 ^ N)) : char3 N (-a) = (char3 N a)⁻¹ := by
  have h := char3_add N a (-a)
  rw [add_neg_cancel, char3_zero] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private lemma char3_sub (N : ℕ) (a b : ZMod (3 ^ N)) :
    char3 N (a - b) = char3 N a * char3 N (-b) := by
  rw [sub_eq_add_neg, char3_add]

private lemma norm_char3 (N : ℕ) (a : ZMod (3 ^ N)) : ‖char3 N a‖ = 1 := by
  unfold char3
  have h : 2 * Real.pi * Complex.I * (a.val : ℂ) / (3 ^ N : ℂ) =
      (((2 * Real.pi * (a.val : ℝ) / (3 ^ N : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma char3_eq_one_iff (N : ℕ) (a : ZMod (3 ^ N)) : char3 N a = 1 ↔ a = 0 := by
  constructor
  · intro h
    unfold char3 at h
    rw [Complex.exp_eq_one_iff] at h
    rcases h with ⟨k, hk⟩
    have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
      exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
    have h3ne : (3 ^ N : ℂ) ≠ 0 := three_pow_ne_zero_C N
    have heqC : (a.val : ℂ) = (k : ℂ) * (3 ^ N : ℂ) := by
      have h1 : (2 * Real.pi * Complex.I) * ((a.val : ℂ) / (3 ^ N : ℂ)) =
          (2 * Real.pi * Complex.I) * (k : ℂ) := by
        calc
          (2 * Real.pi * Complex.I) * ((a.val : ℂ) / (3 ^ N : ℂ))
              = 2 * Real.pi * Complex.I * (a.val : ℂ) / (3 ^ N : ℂ) := by ring
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
          _ = _ := by ring
      have h2 := mul_left_cancel₀ h2pi_ne h1
      exact (div_eq_iff h3ne).mp h2
    have heqR : (a.val : ℝ) = (k : ℝ) * (3 ^ N : ℝ) := by exact_mod_cast heqC
    have hlt : (a.val : ℝ) < (3 ^ N : ℝ) := by exact_mod_cast a.val_lt
    have hk0 : k = 0 := by
      have hge0 : (0 : ℝ) ≤ (a.val : ℝ) := Nat.cast_nonneg _
      have h3p : (0 : ℝ) < (3 ^ N : ℝ) := by positivity
      have hk_ge : (0 : ℝ) ≤ (k : ℝ) := by nlinarith
      have hk_lt : (k : ℝ) < 1 := by nlinarith
      have hk1 : (0 : ℤ) ≤ k := by exact_mod_cast hk_ge
      have hk2 : k < 1 := by exact_mod_cast hk_lt
      omega
    subst hk0
    have ha0 : a.val = 0 := by simp only [Int.cast_zero, zero_mul, Nat.cast_eq_zero] at heqR; exact heqR
    exact (ZMod.val_eq_zero a).mp ha0
  · rintro rfl; exact char3_zero N

private lemma sum_char3_eq (N : ℕ) (k : ZMod (3 ^ N)) :
    ∑ x : ZMod (3 ^ N), char3 N (k * x) = if k = 0 then (3 ^ N : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [zero_mul, char3_zero, ↓reduceIte, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [hk, ↓reduceIte]
    have hshift : char3 N k * ∑ x : ZMod (3 ^ N), char3 N (k * x) =
        ∑ x : ZMod (3 ^ N), char3 N (k * x) := by
      rw [Finset.mul_sum]
      have hrew : ∀ x : ZMod (3 ^ N), char3 N k * char3 N (k * x) = char3 N (k * (x + 1)) := by
        intro x; rw [mul_add, mul_one, add_comm (k * x) k, char3_add]
      simp_rw [hrew]
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod (3 ^ N))) (fun x => char3 N (k * x))
    have hne : char3 N k - 1 ≠ 0 := sub_ne_zero.mpr (fun h => hk ((char3_eq_one_iff N k).mp h))
    have hprod : (char3 N k - 1) * ∑ x : ZMod (3 ^ N), char3 N (k * x) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hprod).resolve_left hne

private lemma dft3_idft3 (N : ℕ) (F : ZMod (3 ^ N) → ℂ) (m : ZMod (3 ^ N)) :
    dft3 N (idft3 N F) m = F m := by
  unfold dft3 idft3
  have hswap : ∑ x : ZMod (3 ^ N), (∑ k : ZMod (3 ^ N), F k * char3 N (k * x)) * char3 N (-(m * x)) =
      ∑ k : ZMod (3 ^ N), F k * ∑ x : ZMod (3 ^ N), char3 N ((k - m) * x) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro x _
    rw [mul_assoc, ← char3_add, show k * x + -(m * x) = (k - m) * x by ring]
  rw [hswap]
  simp_rw [sum_char3_eq, sub_eq_zero]
  rw [Finset.sum_eq_single m]
  · simp only [↓reduceIte]
    have h3ne : (3 ^ N : ℂ) ≠ 0 := three_pow_ne_zero_C N
    field_simp [h3ne]
  · intro k _ hkm; simp [hkm]
  · intro h; exact absurd (Finset.mem_univ m) h

private lemma idft3_dft3 (N : ℕ) (f : ZMod (3 ^ N) → ℂ) (x : ZMod (3 ^ N)) :
    idft3 N (dft3 N f) x = f x := by
  unfold idft3 dft3
  have hswap : ∑ k : ZMod (3 ^ N),
        ((3 ^ N : ℂ)⁻¹ * ∑ y : ZMod (3 ^ N), f y * char3 N (-(k * y))) * char3 N (k * x) =
      (3 ^ N : ℂ)⁻¹ * ∑ y : ZMod (3 ^ N), f y * ∑ k : ZMod (3 ^ N), char3 N ((x - y) * k) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y _
    apply Finset.sum_congr rfl; intro k _
    rw [mul_assoc, ← char3_add, show -(k * y) + k * x = (x - y) * k by ring]
  rw [hswap]
  simp_rw [sum_char3_eq, sub_eq_zero]
  rw [Finset.sum_eq_single x]
  · simp only [↓reduceIte]
    have h3ne : (3 ^ N : ℂ) ≠ 0 := three_pow_ne_zero_C N
    field_simp [h3ne]
  · intro y _ hyx; simp [Ne.symm hyx]
  · intro h; exact absurd (Finset.mem_univ x) h

private lemma char3_three_mul (N : ℕ) (a : ZMod (3 ^ (N + 1))) (x : ZMod (3 ^ N)) :
    char3 (N + 1) (a * ((3 * x.val : ℕ) : ZMod (3 ^ (N + 1)))) =
      char3 N (((a.val : ℕ) : ZMod (3 ^ N)) * x) := by
  have ha : a = (a.val : ZMod (3 ^ (N + 1))) := (ZMod.natCast_zmod_val a).symm
  have hx : x = (x.val : ZMod (3 ^ N)) := (ZMod.natCast_zmod_val x).symm
  calc
    char3 (N + 1) (a * ((3 * x.val : ℕ) : ZMod (3 ^ (N + 1))))
        = char3 (N + 1) (((a.val * (3 * x.val) : ℕ) : ZMod (3 ^ (N + 1)))) := by
          conv_lhs => rw [ha]; rw [← Nat.cast_mul]
    _ = Complex.exp (2 * Real.pi * Complex.I * ((a.val * (3 * x.val) : ℕ) : ℂ) / (3 ^ (N + 1) : ℂ)) :=
      char3_natCast (N + 1) _
    _ = Complex.exp (2 * Real.pi * Complex.I * ((a.val * x.val : ℕ) : ℂ) / (3 ^ N : ℂ)) := by
      congr 1; rw [pow_succ' (3 : ℂ) N]; push_cast
      have h3ne : (3 ^ N : ℂ) ≠ 0 := three_pow_ne_zero_C N
      field_simp [h3ne]
    _ = char3 N (((a.val * x.val : ℕ) : ZMod (3 ^ N))) := (char3_natCast N _).symm
    _ = char3 N (((a.val : ℕ) : ZMod (3 ^ N)) * x) := by conv_rhs => rw [hx]; rw [← Nat.cast_mul]

private lemma isShellZeroC_iff_dft3_div_three (N : ℕ) (hN : 1 ≤ N) (f : ZMod (3 ^ N) → ℂ) :
    isShellZeroC N f ↔ ∀ m : ZMod (3 ^ N), m.val % 3 = 0 → dft3 N f m = 0 := by
  let K := 3 ^ (N - 1)
  have hpow : 3 ^ N = 3 * K := by
    dsimp only [K]; conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
  have hcharK : ∀ m : ZMod (3 ^ N),
      1 + char3 N (m * ((K : ℕ) : ZMod (3 ^ N))) + char3 N (m * ((2 * K : ℕ) : ZMod (3 ^ N))) =
        if m.val % 3 = 0 then 3 else 0 := by
    intro m
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    have hω3 : ω ^ 3 = 1 := by
      dsimp only [ω]
      rw [← Complex.exp_nat_mul, show ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I by
        push_cast; ring, Complex.exp_two_pi_mul_I]
    have hω_ne1 : ω ≠ 1 := by
      intro h1; dsimp only [ω] at h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)))
          Complex.I_ne_zero
      have h13 : (1 / 3 : ℂ) = (k : ℂ) :=
        mul_left_cancel₀ h2pi_ne (by linear_combination hk)
      have h13R : (1 / 3 : ℝ) = (k : ℝ) := by simpa using congrArg Complex.re h13
      have h3k : (3 : ℤ) * k = 1 := by
        have : (3 : ℝ) * (k : ℝ) = 1 := by linarith
        exact_mod_cast this
      omega
    have hω_sum : 1 + ω + ω ^ 2 = 0 := by
      have hfac : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by linear_combination hω3
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne1)
    have hm1 : char3 N (m * ((K : ℕ) : ZMod (3 ^ N))) = ω ^ (m.val % 3) := by
      have h1 : m * ((K : ℕ) : ZMod (3 ^ N)) = ((m.val * K : ℕ) : ZMod (3 ^ N)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val m]; rw [← Nat.cast_mul]
      rw [h1, char3_natCast]
      have hfrac : 2 * Real.pi * Complex.I * ((m.val * K : ℕ) : ℂ) / (3 ^ N : ℂ) =
          (m.val : ℂ) * (2 * Real.pi * Complex.I / 3) := by
        have h3C : (3 ^ N : ℂ) = 3 * (K : ℂ) := by exact_mod_cast hpow
        rw [h3C]; push_cast
        have hKne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (three_pow_pos (N - 1)))
        field_simp [hKne]
      rw [hfrac, Complex.exp_nat_mul]
      have hdiv : m.val = 3 * (m.val / 3) + m.val % 3 := (Nat.div_add_mod m.val 3).symm
      conv_lhs => rw [hdiv, pow_add, pow_mul, hω3, one_pow, one_mul]
    have hm2 : char3 N (m * ((2 * K : ℕ) : ZMod (3 ^ N))) = (ω ^ (m.val % 3)) ^ 2 := by
      have h2 : m * ((2 * K : ℕ) : ZMod (3 ^ N)) = m * ((K : ℕ) : ZMod (3 ^ N)) + m * ((K : ℕ) : ZMod (3 ^ N)) := by
        push_cast; ring
      rw [h2, char3_add, hm1, sq]
    rw [hm1, hm2]
    have hm_cases : m.val % 3 = 0 ∨ m.val % 3 = 1 ∨ m.val % 3 = 2 := by omega
    rcases hm_cases with h0 | h1 | h2
    · rw [h0]; simp; norm_num
    · rw [h1]; simp only [one_ne_zero, ↓reduceIte, pow_one]; exact hω_sum
    · rw [h2]; simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]
      have hω4 : (ω ^ 2) ^ 2 = ω := by
        calc (ω ^ 2) ^ 2 = ω ^ 3 * ω := by ring
          _ = ω := by rw [hω3, one_mul]
      rw [hω4]; linear_combination hω_sum
  constructor
  · intro hsh m hm0
    unfold dft3
    -- Partition ZMod (3^N) into 3^N-1 fibers {z, z+K, z+2K}!
    have hsum_fib : ∑ x : ZMod (3 ^ N), f x * char3 N (-(m * x)) =
        ∑ z : Fin K, (f ((z.val : ℕ) : ZMod (3 ^ N)) * char3 N (-(m * ((z.val : ℕ) : ZMod (3 ^ N)))) +
          f (((z.val + K : ℕ) : ZMod (3 ^ N))) * char3 N (-(m * (((z.val + K : ℕ) : ZMod (3 ^ N))))) +
          f (((z.val + 2 * K : ℕ) : ZMod (3 ^ N))) * char3 N (-(m * (((z.val + 2 * K : ℕ) : ZMod (3 ^ N)))))) := by
      have heq : ∑ x : ZMod (3 ^ N), f x * char3 N (-(m * x)) =
          ∑ p : Fin 3 × Fin K,
            f (((p.2.val + p.1.val * K : ℕ) : ZMod (3 ^ N))) *
              char3 N (-(m * (((p.2.val + p.1.val * K : ℕ) : ZMod (3 ^ N))))) := by
        refine (Fintype.sum_bijective (fun p : Fin 3 × Fin K => (((p.2.val + p.1.val * K : ℕ) : ZMod (3 ^ N))))
          ?_ _ _ (fun _ => rfl)).symm
        refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by
          rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ZMod.card, hpow]⟩
        intro p₁ p₂ h
        have hlt1 : p₁.2.val + p₁.1.val * K < 3 ^ N := by have := p₁.1.isLt; have := p₁.2.isLt; nlinarith
        have hlt2 : p₂.2.val + p₂.1.val * K < 3 ^ N := by have := p₂.1.isLt; have := p₂.2.isLt; nlinarith
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
        have h2 : p₁.2.val = p₂.2.val := by
          have := congrArg (· % K) hv
          rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt p₁.2.isLt, Nat.mod_eq_of_lt p₂.2.isLt] at this
          exact this
        have h1 : p₁.1.val = p₂.1.val := by
          have hK0 : 0 < K := three_pow_pos (N - 1)
          have : p₁.1.val * K = p₂.1.val * K := by omega
          exact Nat.eq_of_mul_eq_mul_right hK0 this
        exact Prod.ext (Fin.ext h1) (Fin.ext h2)
      rw [heq, Fintype.sum_prod_type_right]
      apply Finset.sum_congr rfl; intro z _
      rw [Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, add_zero, one_mul]
    rw [hsum_fib]
    have h0K : char3 N (-(m * ((K : ℕ) : ZMod (3 ^ N)))) = 1 := by
      rw [char3_neg]
      have h1 : char3 N (m * ((K : ℕ) : ZMod (3 ^ N))) = 1 := by
        have hm1 : m * ((K : ℕ) : ZMod (3 ^ N)) = 0 := by
          have h2 : m * ((K : ℕ) : ZMod (3 ^ N)) = ((m.val * K : ℕ) : ZMod (3 ^ N)) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val m]; rw [← Nat.cast_mul]
          rw [h2, ZMod.natCast_eq_zero_iff]
          have hd : ∀ (a b c : ℕ), a = 3 * b → 3 ∣ c → a ∣ c * b := by
            rintro _ b c rfl hc; exact Nat.mul_dvd_mul_right hc b
          exact hd (3 ^ N) K m.val hpow (Nat.dvd_of_mod_eq_zero hm0)
        rw [hm1, char3_zero]
      rw [h1, inv_one]
    have hsum0 : ∀ z : Fin K,
        f ((z.val : ℕ) : ZMod (3 ^ N)) * char3 N (-(m * ((z.val : ℕ) : ZMod (3 ^ N)))) +
        f (((z.val + K : ℕ) : ZMod (3 ^ N))) * char3 N (-(m * (((z.val + K : ℕ) : ZMod (3 ^ N))))) +
        f (((z.val + 2 * K : ℕ) : ZMod (3 ^ N))) * char3 N (-(m * (((z.val + 2 * K : ℕ) : ZMod (3 ^ N))))) = 0 := by
      intro z
      have hc1 : char3 N (-(m * (((z.val + K : ℕ) : ZMod (3 ^ N))))) =
          char3 N (-(m * ((z.val : ℕ) : ZMod (3 ^ N)))) := by
        rw [Nat.cast_add, mul_add, neg_add, char3_add, h0K, mul_one]
      have hc2 : char3 N (-(m * (((z.val + 2 * K : ℕ) : ZMod (3 ^ N))))) =
          char3 N (-(m * ((z.val : ℕ) : ZMod (3 ^ N)))) := by
        have : -(m * (((z.val + 2 * K : ℕ) : ZMod (3 ^ N)))) =
            -(m * ((z.val : ℕ) : ZMod (3 ^ N))) + -(m * ((K : ℕ) : ZMod (3 ^ N))) +
            -(m * ((K : ℕ) : ZMod (3 ^ N))) := by push_cast; ring
        rw [this, char3_add, char3_add, h0K, mul_one, mul_one]
      rw [hc1, hc2, ← add_mul, ← add_mul, hsh z, zero_mul]
    simp_rw [hsum0, Finset.sum_const_zero, mul_zero]
  · intro hF z
    have hinv : ∀ x : ZMod (3 ^ N), f x = idft3 N (dft3 N f) x := fun x => (idft3_dft3 N f x).symm
    rw [hinv, hinv, hinv]
    unfold idft3
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro m _
    have hfac :
        dft3 N f m * char3 N (m * ((z.val : ℕ) : ZMod (3 ^ N))) +
        dft3 N f m * char3 N (m * (((z.val + K : ℕ) : ZMod (3 ^ N)))) +
        dft3 N f m * char3 N (m * (((z.val + 2 * K : ℕ) : ZMod (3 ^ N)))) =
        dft3 N f m * char3 N (m * ((z.val : ℕ) : ZMod (3 ^ N))) *
          (1 + char3 N (m * ((K : ℕ) : ZMod (3 ^ N))) + char3 N (m * ((2 * K : ℕ) : ZMod (3 ^ N)))) := by
      have h1 : char3 N (m * (((z.val + K : ℕ) : ZMod (3 ^ N)))) =
          char3 N (m * ((z.val : ℕ) : ZMod (3 ^ N))) * char3 N (m * ((K : ℕ) : ZMod (3 ^ N))) := by
        rw [Nat.cast_add, mul_add, char3_add]
      have h2 : char3 N (m * (((z.val + 2 * K : ℕ) : ZMod (3 ^ N)))) =
          char3 N (m * ((z.val : ℕ) : ZMod (3 ^ N))) * char3 N (m * ((2 * K : ℕ) : ZMod (3 ^ N))) := by
        rw [Nat.cast_add, mul_add, char3_add]
      rw [h1, h2]; ring
    rw [hfac, hcharK m]
    by_cases hm0 : m.val % 3 = 0
    · rw [hF m hm0, zero_mul, zero_mul]
    · simp [hm0]

private lemma liftEC_branchEmb_zero (v_min N : ℕ) (f : ZMod (3 ^ N) → ℂ) (x : ZMod (3 ^ N)) :
    liftEC v_min N f (branchEmb v_min N 0 x) = (3 / 2 : ℂ) * f x := by
  set y := branchEmb v_min N 0 x
  have hmul : (2 : ZMod (3 ^ (N + 1))) ^ v_min * y = ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
    simpa using two_pow_mul_branchEmb v_min N 0 x
  have hval : ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y).val = 3 * x.val + 1 := by
    rw [hmul, ZMod.val_natCast, Nat.mod_eq_of_lt (branchEmb_val_lt N x)]
  have hmod1 : (2 ^ v_min * y.val) % 3 = 1 := by
    rw [← val_mod_three_eq_mul_mod_three N v_min y, hval]; omega
  have hy_ne0 : y.val % 3 ≠ 0 := by
    intro h0; have : (2 ^ v_min * y.val) % 3 = 0 := by rw [Nat.mul_mod, h0]; simp
    omega
  have hsub : ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val = 3 * x.val := by
    rw [hmul]
    have h3 : ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) - 1 = ((3 * x.val : ℕ) : ZMod (3 ^ (N + 1))) := by
      push_cast; ring
    rw [h3, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := branchEmb_val_lt N x; omega)]
  unfold liftEC
  simp only [hy_ne0, hmod1, ↓reduceIte]
  rw [hsub, Nat.mul_div_right _ (by decide), ZMod.natCast_zmod_val]

private lemma liftEC_branchEmb_one (v_min N : ℕ) (f : ZMod (3 ^ N) → ℂ) (x : ZMod (3 ^ N)) :
    liftEC v_min N f (branchEmb v_min N 1 x) = (3 / 4 : ℂ) * f x := by
  set y := branchEmb v_min N 1 x
  have hmul : (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y = ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
    simpa using two_pow_mul_branchEmb v_min N 1 x
  have hval : ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y).val = 3 * x.val + 1 := by
    rw [hmul, ZMod.val_natCast, Nat.mod_eq_of_lt (branchEmb_val_lt N x)]
  have hmod1 : (2 ^ (v_min + 1) * y.val) % 3 = 1 := by
    rw [← val_mod_three_eq_mul_mod_three N (v_min + 1) y, hval]; omega
  have hmod2 : (2 ^ v_min * y.val) % 3 = 2 := by
    have h2 : (2 ^ (v_min + 1) * y.val) % 3 = (2 * ((2 ^ v_min * y.val) % 3)) % 3 := by
      rw [pow_succ', mul_assoc, Nat.mul_mod]
    omega
  have hy_ne0 : y.val % 3 ≠ 0 := by
    intro h0; have : (2 ^ v_min * y.val) % 3 = 0 := by rw [Nat.mul_mod, h0]; simp
    omega
  have hsub : ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y - 1).val = 3 * x.val := by
    rw [hmul]
    have h3 : ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) - 1 = ((3 * x.val : ℕ) : ZMod (3 ^ (N + 1))) := by
      push_cast; ring
    rw [h3, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := branchEmb_val_lt N x; omega)]
  unfold liftEC
  have hne1 : (2 ^ v_min * y.val) % 3 ≠ 1 := by omega
  simp only [hy_ne0, hne1, ↓reduceIte]
  rw [hsub, Nat.mul_div_right _ (by decide), ZMod.natCast_zmod_val]

private lemma dft3_liftEC (v_min N : ℕ) (u : ZMod (3 ^ N) → ℂ) (k : ZMod (3 ^ (N + 1))) :
    dft3 (N + 1) (liftEC v_min N u) k =
      (1 / 2 : ℂ) * char3 (N + 1) (-(k * inv2Z (N + 1) ^ v_min)) *
        dft3 N u ((((k * inv2Z (N + 1) ^ v_min).val : ℕ) : ZMod (3 ^ N))) +
      (1 / 4 : ℂ) * char3 (N + 1) (-(k * inv2Z (N + 1) ^ (v_min + 1))) *
        dft3 N u ((((k * inv2Z (N + 1) ^ (v_min + 1)).val : ℕ) : ZMod (3 ^ N))) := by
  unfold dft3
  rw [sum_branch_decomp v_min N (fun y => liftEC v_min N u y * char3 (N + 1) (-(k * y)))
    (fun y h0 => by unfold liftEC; simp [h0])]
  have hbr : ∀ (b : Fin 2) (x : ZMod (3 ^ N)),
      char3 (N + 1) (-(k * branchEmb v_min N b x)) =
        char3 (N + 1) (-(k * inv2Z (N + 1) ^ (v_min + b.val))) *
          char3 N (-((((k * inv2Z (N + 1) ^ (v_min + b.val)).val : ℕ) : ZMod (3 ^ N)) * x)) := by
    intro b x
    set a := k * inv2Z (N + 1) ^ (v_min + b.val)
    have hprod : -(k * branchEmb v_min N b x) = -a + -(a * ((3 * x.val : ℕ) : ZMod (3 ^ (N + 1)))) := by
      unfold branchEmb; dsimp only [a]; push_cast; ring
    rw [hprod, char3_add, char3_neg (N + 1) (a * ((3 * x.val : ℕ) : ZMod (3 ^ (N + 1)))),
      char3_three_mul, ← char3_neg]
  simp_rw [liftEC_branchEmb_zero, liftEC_branchEmb_one, hbr]
  simp only [Fin.val_zero, add_zero, Fin.val_one]
  have hpull : ∀ (c : ℂ) (a : ZMod (3 ^ (N + 1))),
      ∑ x : ZMod (3 ^ N), c * u x * (char3 (N + 1) (-a) * char3 N (-(((a.val : ℕ) : ZMod (3 ^ N)) * x))) =
        c * char3 (N + 1) (-a) * ∑ x : ZMod (3 ^ N), u x * char3 N (-(((a.val : ℕ) : ZMod (3 ^ N)) * x)) := by
    intro c a; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
  rw [hpull, hpull, pow_succ' (3 : ℂ) N]
  have h3ne : (3 ^ N : ℂ) ≠ 0 := three_pow_ne_zero_C N
  field_simp [h3ne]

private lemma dft3_comp_t4 (N : ℕ) (f : ZMod (3 ^ N) → ℂ) (m : ZMod (3 ^ N)) :
    dft3 N (fun x => f (t4Map N x)) m =
      char3 N (m * inv2Z N ^ 2) * dft3 N f (m * inv2Z N ^ 2) := by
  unfold dft3
  have hinv4 : (4 : ZMod (3 ^ N)) * inv2Z N ^ 2 = 1 := by
    have : (4 : ZMod (3 ^ N)) * inv2Z N ^ 2 = ((2 : ZMod (3 ^ N)) * inv2Z N) ^ 2 := by ring
    rw [this, two_mul_inv2Z, one_pow]
  have hbij : ∑ x : ZMod (3 ^ N), f (t4Map N x) * char3 N (-(m * x)) =
      ∑ y : ZMod (3 ^ N), f y * char3 N (-(m * (inv2Z N ^ 2 * (y - 1)))) := by
    refine (Equiv.sum_comp (Equiv.ofBijective (t4Map N) (t4Map_bijective N))
      (fun y => f y * char3 N (-(m * (inv2Z N ^ 2 * (y - 1)))))).symm.trans ?_ |> Eq.symm
    exact Finset.sum_congr rfl fun x _ => by
      congr 2; unfold t4Map
      calc -(m * (inv2Z N ^ 2 * (4 * x + 1 - 1))) = -(m * ((4 * inv2Z N ^ 2) * x)) := by ring
        _ = -(m * x) := by rw [hinv4, one_mul]
  rw [hbij]
  have hsep : ∀ y : ZMod (3 ^ N),
      f y * char3 N (-(m * (inv2Z N ^ 2 * (y - 1)))) =
        char3 N (m * inv2Z N ^ 2) * (f y * char3 N (-(m * inv2Z N ^ 2 * y))) := by
    intro y
    have : -(m * (inv2Z N ^ 2 * (y - 1))) = m * inv2Z N ^ 2 + -(m * inv2Z N ^ 2 * y) := by ring
    rw [this, char3_add]; ring
  simp_rw [hsep, ← Finset.mul_sum]; ring

private lemma zmod_cast_inv2Z (N : ℕ) :
    (((inv2Z (N + 1)).val : ℕ) : ZMod (3 ^ N)) = inv2Z N := by
  have h2 : (2 : ZMod (3 ^ N)) * (((inv2Z (N + 1)).val : ℕ) : ZMod (3 ^ N)) = 1 := by
    have h1 := two_mul_inv2Z (N + 1)
    have hmul : ((2 * (inv2Z (N + 1)).val : ℕ) : ZMod (3 ^ (N + 1))) = 1 := by
      simpa [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val] using h1
    have hcast := congrArg (ZMod.castHom (by rw [pow_succ]; exact dvd_mul_right _ _) (ZMod (3 ^ N))) hmul
    rw [map_natCast, map_one, Nat.cast_mul, Nat.cast_ofNat] at hcast
    exact hcast
  calc
    (((inv2Z (N + 1)).val : ℕ) : ZMod (3 ^ N))
        = inv2Z N * ((2 : ZMod (3 ^ N)) * (((inv2Z (N + 1)).val : ℕ) : ZMod (3 ^ N))) := by
          rw [← mul_assoc, inv2Z_mul_two, one_mul]
    _ = inv2Z N := by rw [h2, mul_one]

private lemma zmod_cast_proj_mul (N : ℕ) (a b : ZMod (3 ^ (N + 1))) :
    ((((a * b).val : ℕ) : ZMod (3 ^ N))) =
      (((a.val : ℕ) : ZMod (3 ^ N))) * (((b.val : ℕ) : ZMod (3 ^ N))) := by
  have hcast : ∀ z : ZMod (3 ^ (N + 1)),
      ((z.val : ℕ) : ZMod (3 ^ N)) =
        ZMod.castHom (by rw [pow_succ]; exact dvd_mul_right _ _) (ZMod (3 ^ N)) z := by
    intro z; conv_rhs => rw [← ZMod.natCast_zmod_val z]; rw [map_natCast]
  rw [hcast (a * b), hcast a, hcast b, map_mul]

private lemma char3_t4_phase_telescope (N : ℕ) (z : ZMod (3 ^ (N + 1))) :
    char3 (N + 1) (-z) * char3 N ((((z.val : ℕ) : ZMod (3 ^ N))) * inv2Z N ^ 2) =
      char3 (N + 1) (-(z * inv2Z (N + 1) ^ 2)) := by
  have h1 : (((z.val : ℕ) : ZMod (3 ^ N))) * inv2Z N ^ 2 =
      ((((z * inv2Z (N + 1) ^ 2).val : ℕ) : ZMod (3 ^ N))) := by
    rw [sq, sq, zmod_cast_proj_mul, zmod_cast_proj_mul, zmod_cast_inv2Z]
  rw [h1]
  set w := z * inv2Z (N + 1) ^ 2
  have hw4 : z = 4 * w := by
    dsimp only [w]
    have h4 : (4 : ZMod (3 ^ (N + 1))) * inv2Z (N + 1) ^ 2 = 1 := by
      have : (4 : ZMod (3 ^ (N + 1))) * inv2Z (N + 1) ^ 2 = ((2 : ZMod (3 ^ (N + 1))) * inv2Z (N + 1)) ^ 2 := by ring
      rw [this, two_mul_inv2Z, one_pow]
    calc z = z * 1 := (mul_one z).symm
      _ = z * (4 * inv2Z (N + 1) ^ 2) := by rw [h4]
      _ = 4 * (z * inv2Z (N + 1) ^ 2) := by ring
  have h3w : char3 N (((w.val : ℕ) : ZMod (3 ^ N))) = char3 (N + 1) (3 * w) := by
    rw [char3_natCast N w.val]
    have h3w_eq : (3 : ZMod (3 ^ (N + 1))) * w = ((3 * w.val : ℕ) : ZMod (3 ^ (N + 1))) := by
      push_cast; simp
    rw [h3w_eq, char3_natCast (N + 1) (3 * w.val)]
    congr 1; rw [pow_succ' (3 : ℂ) N]; push_cast
    have h3ne : (3 ^ N : ℂ) ≠ 0 := three_pow_ne_zero_C N
    field_simp [h3ne]
  rw [h3w, ← char3_add, hw4]
  congr 1; ring

private lemma dft3_syrStepLC_exact (v_min N : ℕ) (f : ZMod (3 ^ N) → ℂ) (k : ZMod (3 ^ (N + 1))) :
    dft3 (N + 1) (syrStepLC v_min N f) k =
      (1 - (1 / 4 : ℂ) ^ (3 ^ N))⁻¹ *
        ∑ s ∈ Finset.range (2 * 3 ^ N),
          (1 / 2 : ℂ) ^ (s + 1) *
            char3 (N + 1) (-(k * inv2Z (N + 1) ^ (v_min + s))) *
            dft3 N f ((((k * inv2Z (N + 1) ^ (v_min + s)).val : ℕ) : ZMod (3 ^ N))) := by
  unfold syrStepLC
  rw [dft3_liftEC]
  -- Expand dft3 N (resolventFC N f) m into ∑_{r < 3^N} (1/4)^r dft3 N (f ∘ T_4^r) m!
  have hdft_res : ∀ (m : ZMod (3 ^ N)),
      dft3 N (resolventFC N f) m =
        (1 - (1 / 4 : ℂ) ^ (3 ^ N))⁻¹ *
          ∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℂ) ^ r * dft3 N (fun x => f ((t4Map N)^[r] x)) m := by
    intro m; unfold dft3 resolventFC
    simp_rw [mul_assoc, ← Finset.mul_sum]
    have hswap : ∑ x : ZMod (3 ^ N),
          (∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℂ) ^ r * f ((t4Map N)^[r] x)) * char3 N (-(m * x)) =
        ∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℂ) ^ r *
          ∑ x : ZMod (3 ^ N), f ((t4Map N)^[r] x) * char3 N (-(m * x)) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r _
      apply Finset.sum_congr rfl; intro x _; ring
    rw [mul_left_comm, hswap, Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro r _; ring
  -- Inductively prove char3 (N + 1) (-z) * dft3 N (f ∘ T_4^r) (z mod 3^N) = char3 (N + 1) (-(z * inv2^{2r})) * dft3 N f (z * inv2^{2r} mod 3^N)!
  have hiter_phase : ∀ (r : ℕ) (z : ZMod (3 ^ (N + 1))),
      char3 (N + 1) (-z) * dft3 N (fun x => f ((t4Map N)^[r] x)) (((z.val : ℕ) : ZMod (3 ^ N))) =
        char3 (N + 1) (-(z * inv2Z (N + 1) ^ (2 * r))) *
          dft3 N f ((((z * inv2Z (N + 1) ^ (2 * r)).val : ℕ) : ZMod (3 ^ N))) := by
    intro r
    induction r with
    | zero => intro z; simp
    | succ r ih =>
      intro z
      let g : ZMod (3 ^ N) → ℂ := fun y => f ((t4Map N)^[r] y)
      have hstep : (fun x => f ((t4Map N)^[r + 1] x)) = (fun x => g (t4Map N x)) := by
        funext x; exact congrArg f (Function.iterate_succ_apply (t4Map N) r x)
      rw [hstep, dft3_comp_t4 N g, ← mul_assoc, char3_t4_phase_telescope]
      dsimp only [g]
      have hm_eq : (((z.val : ℕ) : ZMod (3 ^ N))) * inv2Z N ^ 2 =
          ((((z * inv2Z (N + 1) ^ 2).val : ℕ) : ZMod (3 ^ N))) := by
        rw [sq, sq, zmod_cast_proj_mul, zmod_cast_proj_mul, zmod_cast_inv2Z]
      rw [hm_eq, ih (z * inv2Z (N + 1) ^ 2)]
      have hpow : z * inv2Z (N + 1) ^ 2 * inv2Z (N + 1) ^ (2 * r) =
          z * inv2Z (N + 1) ^ (2 * (r + 1)) := by
        rw [mul_assoc, ← pow_add]; congr 2; omega
      rw [hpow]
  rw [hdft_res, hdft_res]
  -- Pull out (1 - (1/4)^{3^N})⁻¹ and combine even s = 2 r and odd s = 2 r + 1!
  have hpull0 : (1 / 2 : ℂ) * char3 (N + 1) (-(k * inv2Z (N + 1) ^ v_min)) *
      ((1 - (1 / 4 : ℂ) ^ (3 ^ N))⁻¹ *
        ∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℂ) ^ r *
          dft3 N (fun x => f ((t4Map N)^[r] x)) ((((k * inv2Z (N + 1) ^ v_min).val : ℕ) : ZMod (3 ^ N)))) =
      (1 - (1 / 4 : ℂ) ^ (3 ^ N))⁻¹ *
        ∑ r ∈ Finset.range (3 ^ N), (1 / 2 : ℂ) ^ (2 * r + 1) *
          char3 (N + 1) (-(k * inv2Z (N + 1) ^ (v_min + 2 * r))) *
          dft3 N f ((((k * inv2Z (N + 1) ^ (v_min + 2 * r)).val : ℕ) : ZMod (3 ^ N))) := by
    rw [mul_left_comm, Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro r _
    have h1 : (1 / 2 : ℂ) * char3 (N + 1) (-(k * inv2Z (N + 1) ^ v_min)) *
        ((1 / 4 : ℂ) ^ r * dft3 N (fun x => f ((t4Map N)^[r] x)) ((((k * inv2Z (N + 1) ^ v_min).val : ℕ) : ZMod (3 ^ N)))) =
        (1 / 2 : ℂ) * (1 / 4 : ℂ) ^ r *
          (char3 (N + 1) (-(k * inv2Z (N + 1) ^ v_min)) *
            dft3 N (fun x => f ((t4Map N)^[r] x)) ((((k * inv2Z (N + 1) ^ v_min).val : ℕ) : ZMod (3 ^ N)))) := by ring
    rw [h1, hiter_phase r (k * inv2Z (N + 1) ^ v_min)]
    have hpow2 : (1 / 2 : ℂ) * (1 / 4 : ℂ) ^ r = (1 / 2 : ℂ) ^ (2 * r + 1) := by
      rw [pow_succ', pow_mul]; norm_num
    have hpowZ : k * inv2Z (N + 1) ^ v_min * inv2Z (N + 1) ^ (2 * r) =
        k * inv2Z (N + 1) ^ (v_min + 2 * r) := by rw [mul_assoc, ← pow_add]
    rw [hpow2, hpowZ]; ring
  have hpull1 : (1 / 4 : ℂ) * char3 (N + 1) (-(k * inv2Z (N + 1) ^ (v_min + 1))) *
      ((1 - (1 / 4 : ℂ) ^ (3 ^ N))⁻¹ *
        ∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℂ) ^ r *
          dft3 N (fun x => f ((t4Map N)^[r] x)) ((((k * inv2Z (N + 1) ^ (v_min + 1)).val : ℕ) : ZMod (3 ^ N)))) =
      (1 - (1 / 4 : ℂ) ^ (3 ^ N))⁻¹ *
        ∑ r ∈ Finset.range (3 ^ N), (1 / 2 : ℂ) ^ (2 * r + 1 + 1) *
          char3 (N + 1) (-(k * inv2Z (N + 1) ^ (v_min + (2 * r + 1)))) *
          dft3 N f ((((k * inv2Z (N + 1) ^ (v_min + (2 * r + 1))).val : ℕ) : ZMod (3 ^ N))) := by
    rw [mul_left_comm, Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro r _
    have h1 : (1 / 4 : ℂ) * char3 (N + 1) (-(k * inv2Z (N + 1) ^ (v_min + 1))) *
        ((1 / 4 : ℂ) ^ r * dft3 N (fun x => f ((t4Map N)^[r] x)) ((((k * inv2Z (N + 1) ^ (v_min + 1)).val : ℕ) : ZMod (3 ^ N)))) =
        (1 / 4 : ℂ) * (1 / 4 : ℂ) ^ r *
          (char3 (N + 1) (-(k * inv2Z (N + 1) ^ (v_min + 1))) *
            dft3 N (fun x => f ((t4Map N)^[r] x)) ((((k * inv2Z (N + 1) ^ (v_min + 1)).val : ℕ) : ZMod (3 ^ N)))) := by ring
    rw [h1, hiter_phase r (k * inv2Z (N + 1) ^ (v_min + 1))]
    have hpow2 : (1 / 4 : ℂ) * (1 / 4 : ℂ) ^ r = (1 / 2 : ℂ) ^ (2 * r + 1 + 1) := by
      rw [pow_succ', pow_succ', pow_mul]; norm_num; ring
    have hpowZ : k * inv2Z (N + 1) ^ (v_min + 1) * inv2Z (N + 1) ^ (2 * r) =
        k * inv2Z (N + 1) ^ (v_min + (2 * r + 1)) := by
      rw [mul_assoc, ← pow_add]; congr 2; omega
    rw [hpow2, hpowZ]; ring
  rw [hpull0, hpull1, ← mul_add]
  congr 1
  -- Combine even and odd indices into ∑_{s < 2 * 3^N}!
  let g : ℕ → ℂ := fun s => (1 / 2 : ℂ) ^ (s + 1) *
    char3 (N + 1) (-(k * inv2Z (N + 1) ^ (v_min + s))) *
    dft3 N f ((((k * inv2Z (N + 1) ^ (v_min + s)).val : ℕ) : ZMod (3 ^ N)))
  change (∑ r ∈ Finset.range (3 ^ N), g (2 * r)) + (∑ r ∈ Finset.range (3 ^ N), g (2 * r + 1)) =
      ∑ s ∈ Finset.range (2 * 3 ^ N), g s
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * 3 ^ N)) (fun s => s % 2 = 0)]
  congr 1
  · refine Finset.sum_bij (fun r _ => 2 * r) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro r hr; rw [Finset.mem_filter, Finset.mem_range]; exact ⟨by have := Finset.mem_range.mp hr; omega, by omega⟩
    · intro r₁ _ r₂ _ h; omega
    · intro s hs; rcases Finset.mem_filter.mp hs with ⟨hsr, hmod⟩
      have := Finset.mem_range.mp hsr
      exact ⟨s / 2, Finset.mem_range.mpr (by omega), by omega⟩
  · refine Finset.sum_bij (fun r _ => 2 * r + 1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro r hr; rw [Finset.mem_filter, Finset.mem_range]; exact ⟨by have := Finset.mem_range.mp hr; omega, by omega⟩
    · intro r₁ _ r₂ _ h; omega
    · intro s hs; rcases Finset.mem_filter.mp hs with ⟨hsr, hmod⟩
      have := Finset.mem_range.mp hsr
      exact ⟨s / 2, Finset.mem_range.mpr (by omega), by omega⟩

/-- **Theorem 3.1 (`[LH1A]`): Exact `3`-Adic Pontryagin Fourier Phased-Shift Operator Law**:
1. Exact `E_{v_min}` Fourier identity (`∀ v_min, N, u, k`);
2. Exact finite-sum `ℒ_{v_min}` Fourier phased-shift formula (`∀ v_min, N, f, k`);
3. Exact Fourier shell characterization (`∀ N ≥ 1`, `isShellZeroC N f ↔ ∀ m, m.val % 3 = 0 → dft3 N f m = 0`)
   and exact Parseval identity (`∑ k, ‖dft3 N f k‖ ^ 2 = (3 ^ N : ℝ)⁻¹ * ∑ x, ‖f x‖ ^ 2`)! -/
theorem exact_three_adic_fourier_phased_shift_operator_law :
    (∀ (v_min N : ℕ) (u : ZMod (3 ^ N) → ℂ) (k : ZMod (3 ^ (N + 1))),
      dft3 (N + 1) (liftEC v_min N u) k =
        (1 / 2 : ℂ) * char3 (N + 1) (-(k * inv2Z (N + 1) ^ v_min)) *
          dft3 N u ((((k * inv2Z (N + 1) ^ v_min).val : ℕ) : ZMod (3 ^ N))) +
        (1 / 4 : ℂ) * char3 (N + 1) (-(k * inv2Z (N + 1) ^ (v_min + 1))) *
          dft3 N u ((((k * inv2Z (N + 1) ^ (v_min + 1)).val : ℕ) : ZMod (3 ^ N)))) ∧
    (∀ (v_min N : ℕ) (f : ZMod (3 ^ N) → ℂ) (k : ZMod (3 ^ (N + 1))),
      dft3 (N + 1) (syrStepLC v_min N f) k =
        (1 - (1 / 4 : ℂ) ^ (3 ^ N))⁻¹ *
          ∑ s ∈ Finset.range (2 * 3 ^ N),
            (1 / 2 : ℂ) ^ (s + 1) *
              char3 (N + 1) (-(k * inv2Z (N + 1) ^ (v_min + s))) *
              dft3 N f ((((k * inv2Z (N + 1) ^ (v_min + s)).val : ℕ) : ZMod (3 ^ N)))) ∧
    (∀ (N : ℕ), 1 ≤ N → ∀ (f : ZMod (3 ^ N) → ℂ),
      isShellZeroC N f ↔ ∀ m : ZMod (3 ^ N), m.val % 3 = 0 → dft3 N f m = 0) ∧
    (∀ (N : ℕ) (f : ZMod (3 ^ N) → ℂ),
      ∑ k : ZMod (3 ^ N), ‖dft3 N f k‖ ^ 2 = (3 ^ N : ℝ)⁻¹ * ∑ x : ZMod (3 ^ N), ‖f x‖ ^ 2) := by
  refine ⟨dft3_liftEC, dft3_syrStepLC_exact, isShellZeroC_iff_dft3_div_three, ?_⟩
  intro N f
  -- Parseval via ℂ identity ∑ k, dft3 N f k * star (dft3 N f k) = (3^N)⁻¹ ∑ x, f x * star (f x)
  have hchar_star : ∀ (a : ZMod (3 ^ N)), starRingEnd ℂ (char3 N a) = char3 N (-a) := by
    intro a; unfold char3
    rw [← Complex.exp_conj]
    have hconj : starRingEnd ℂ (2 * Real.pi * Complex.I * (a.val : ℂ) / (3 ^ N : ℂ)) =
        -(2 * Real.pi * Complex.I * (a.val : ℂ) / (3 ^ N : ℂ)) := by
      simp only [map_div₀, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]; ring
    rw [hconj, Complex.exp_neg]; exact (char3_neg N a).symm
  have hC : ∑ k : ZMod (3 ^ N), (‖dft3 N f k‖ ^ 2 : ℂ) =
      ((3 ^ N : ℝ)⁻¹ : ℂ) * ∑ x : ZMod (3 ^ N), (‖f x‖ ^ 2 : ℂ) := by
    have hnormC : ∀ z : ℂ, (‖z‖ ^ 2 : ℂ) = z * starRingEnd ℂ z := by
      intro z; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    simp_rw [hnormC]
    have h1 : ∀ k : ZMod (3 ^ N),
        dft3 N f k * starRingEnd ℂ (dft3 N f k) =
          (3 ^ N : ℂ)⁻¹ * (3 ^ N : ℂ)⁻¹ *
            ∑ x : ZMod (3 ^ N), ∑ y : ZMod (3 ^ N),
              f x * starRingEnd ℂ (f y) * char3 N ((y - x) * k) := by
      intro k; unfold dft3
      rw [map_mul, map_inv₀, map_pow, map_ofNat, map_sum]
      simp_rw [map_mul, hchar_star, neg_neg]
      rw [mul_mul_mul_comm, Finset.sum_mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      have : char3 N (-(k * x)) * char3 N (k * y) = char3 N ((y - x) * k) := by
        rw [← char3_add]; congr 1; ring
      calc
        f x * char3 N (-(k * x)) * (starRingEnd ℂ (f y) * char3 N (k * y))
            = f x * starRingEnd ℂ (f y) * (char3 N (-(k * x)) * char3 N (k * y)) := by ring
        _ = _ := by rw [this]
    simp_rw [h1, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have h2 : ∑ x : ZMod (3 ^ N), ∑ k : ZMod (3 ^ N), ∑ y : ZMod (3 ^ N),
          f x * starRingEnd ℂ (f y) * char3 N ((y - x) * k) =
        ∑ x : ZMod (3 ^ N), ∑ y : ZMod (3 ^ N),
          f x * starRingEnd ℂ (f y) * ∑ k : ZMod (3 ^ N), char3 N ((y - x) * k) := by
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y _; rw [Finset.mul_sum]
    rw [h2]
    simp_rw [sum_char3_eq, sub_eq_zero]
    have h3 : ∀ x : ZMod (3 ^ N),
        ∑ y : ZMod (3 ^ N), f x * starRingEnd ℂ (f y) * (if y = x then (3 ^ N : ℂ) else 0) =
          (3 ^ N : ℂ) * (f x * starRingEnd ℂ (f x)) := by
      intro x
      rw [Finset.sum_eq_single x]
      · simp [mul_comm]
      · intro y _ hyx; simp [hyx]
      · intro h; exact absurd (Finset.mem_univ x) h
    simp_rw [h3, ← Finset.mul_sum]
    have h3ne : (3 ^ N : ℂ) ≠ 0 := three_pow_ne_zero_C N
    push_cast; field_simp [h3ne]
  exact_mod_cast hC

/-- Helper: `inv2Z N ^ t` (`t ∈ Fin (2 * 3^{N - 1})`) is a bijection onto `{m : ZMod (3^N) | m.val % 3 ≠ 0}`! -/
private lemma inv2Z_pow_inj (N : ℕ) (hN : 1 ≤ N) {t₁ t₂ : ℕ}
    (ht1 : t₁ < 2 * 3 ^ (N - 1)) (ht2 : t₂ < 2 * 3 ^ (N - 1))
    (heq : inv2Z N ^ t₁ = inv2Z N ^ t₂) : t₁ = t₂ := by
  wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
  · exact (this ht2 ht1 heq.symm (by omega)).symm
  have h2pow : (2 : ZMod (3 ^ N)) ^ (t₂ - t₁) = 1 := by
    have h1 := congrArg (fun z => (2 : ZMod (3 ^ N)) ^ t₂ * z) heq
    have h2 : (2 : ZMod (3 ^ N)) ^ t₂ * inv2Z N ^ t₂ = 1 := by rw [← mul_pow, two_mul_inv2Z, one_pow]
    have h3 : (2 : ZMod (3 ^ N)) ^ t₂ * inv2Z N ^ t₁ = (2 : ZMod (3 ^ N)) ^ (t₂ - t₁) := by
      have hsp : (2 : ZMod (3 ^ N)) ^ t₂ = (2 : ZMod (3 ^ N)) ^ (t₂ - t₁) * (2 : ZMod (3 ^ N)) ^ t₁ := by
        rw [← pow_add]; congr 1; omega
      rw [hsp, mul_assoc, ← mul_pow, two_mul_inv2Z, one_pow, mul_one]
    rw [h3, h2] at h1; exact h1
  have hdvd : 2 * 3 ^ (N - 1) ∣ t₂ - t₁ := (two_pow_eq_one_zmod_iff N hN _).mp h2pow
  have hz : t₂ - t₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
  omega

/-- Helper: cardinality of `{m : ZMod (3 ^ N) | m.val % 3 ≠ 0}` is `2 * 3 ^ (N - 1)` for `N ≥ 1`. -/
private lemma card_zmod_not_dvd_three (N : ℕ) (hN : 1 ≤ N) :
    (Finset.univ.filter (fun m : ZMod (3 ^ N) => m.val % 3 ≠ 0)).card = 2 * 3 ^ (N - 1) := by
  have hpow : 3 ^ N = 3 * 3 ^ (N - 1) := by
    conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
  have hdiv3 : (Finset.univ.filter (fun m : ZMod (3 ^ N) => m.val % 3 = 0)).card = 3 ^ (N - 1) := by
    have hcard : (Finset.univ.filter (fun m : ZMod (3 ^ N) => m.val % 3 = 0)).card =
        (Finset.univ : Finset (Fin (3 ^ (N - 1)))).card := by
      refine Finset.card_bij (fun m _ => ⟨m.val / 3, Nat.div_lt_of_lt_mul (by rw [← hpow]; exact m.val_lt)⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro m₁ h1 m₂ h2 heq
        have hm1 : m₁.val % 3 = 0 := (Finset.mem_filter.mp h1).2
        have hm2 : m₂.val % 3 = 0 := (Finset.mem_filter.mp h2).2
        have hq := congrArg Fin.val heq; dsimp only at hq
        exact ZMod.val_injective (3 ^ N) (by omega)
      · intro k _
        have hlt : 3 * k.val < 3 ^ N := by have := k.isLt; omega
        refine ⟨((3 * k.val : ℕ) : ZMod (3 ^ N)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext ?_⟩
        · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; omega
        · dsimp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_right _ (by decide)]
    rw [hcard, Finset.card_univ, Fintype.card_fin]
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod (3 ^ N))))
    (p := fun m : ZMod (3 ^ N) => m.val % 3 = 0)
  rw [Finset.card_univ, ZMod.card, hdiv3] at htot
  change 3 ^ (N - 1) + (Finset.univ.filter (fun m : ZMod (3 ^ N) => m.val % 3 ≠ 0)).card = 3 ^ N at htot
  omega

/-- Helper: every `m : ZMod (3 ^ N)` with `m.val % 3 ≠ 0` has a UNIQUE `t < 2 * 3 ^ (N - 1)` with `m = inv2Z N ^ t`! -/
private lemma inv2Z_pow_surj (N : ℕ) (hN : 1 ≤ N) :
    ∀ m : ZMod (3 ^ N), m.val % 3 ≠ 0 → ∃! t : Fin (2 * 3 ^ (N - 1)), inv2Z N ^ t.val = m := by
  let S := Finset.univ.filter (fun m : ZMod (3 ^ N) => m.val % 3 ≠ 0)
  let img := (Finset.univ : Finset (Fin (2 * 3 ^ (N - 1)))).image (fun t => inv2Z N ^ t.val)
  have hsub : img ⊆ S := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨t, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro h0
    have hmul : ((2 ^ t.val * (inv2Z N ^ t.val).val : ℕ) : ZMod (3 ^ N)) = 1 := by
      have : (2 : ZMod (3 ^ N)) ^ t.val * inv2Z N ^ t.val = 1 := by rw [← mul_pow, two_mul_inv2Z, one_pow]
      simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val] using this
    have h3 : 3 ∣ 2 ^ t.val * (inv2Z N ^ t.val).val := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _
    have hge : 1 ≤ 2 ^ t.val * (inv2Z N ^ t.val).val := by
      by_contra hlt; have hz : 2 ^ t.val * (inv2Z N ^ t.val).val = 0 := by omega
      rw [hz, Nat.cast_zero] at hmul
      have h1 : (1 : ZMod (3 ^ N)).val = 0 := by rw [← hmul, ZMod.val_zero]
      have hlt3 : 1 < 3 ^ N := by
        have : 3 ^ 1 ≤ 3 ^ N := Nat.pow_le_pow_right (by decide) hN; omega
      rw [ZMod.val_one'' (by omega)] at h1; omega
    have h3_1 : 3 ∣ 2 ^ t.val * (inv2Z N ^ t.val).val - 1 := by
      have hd : 3 ^ N ∣ 2 ^ t.val * (inv2Z N ^ t.val).val - 1 := by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        rw [Nat.cast_sub hge, hmul, Nat.cast_one, sub_self]
      exact dvd_trans (dvd_pow_self 3 (n := N) (by omega)) hd
    rcases h3 with ⟨a, ha⟩; rcases h3_1 with ⟨b, hb⟩; omega
  have hcard_img : img.card = 2 * 3 ^ (N - 1) := by
    rw [Finset.card_image_of_injective _ (fun t₁ t₂ h => Fin.ext (inv2Z_pow_inj N hN t₁.isLt t₂.isLt h)),
      Finset.card_univ, Fintype.card_fin]
  have heq_set : img = S := Finset.eq_of_subset_of_card_le hsub (by rw [hcard_img, card_zmod_not_dvd_three N hN])
  intro m hm
  have hmem : m ∈ img := heq_set.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
  rcases Finset.mem_image.mp hmem with ⟨t, _, ht⟩
  exact ⟨t, ht, fun t' ht' => Fin.ext (inv2Z_pow_inj N hN t'.isLt t.isLt (ht'.trans ht.symm))⟩

/-- Key norm identity for alternating cube-root-of-unity geometric sum `∑_{s < d} (1/2)^{s+1} ω^{(-1)^{v+s}}`:
for EVERY `v, d : ℕ` (`ω = exp(± 2π i / 3)`),
`‖∑_{s ∈ range d} (1/2)^{s+1} * exp(2π i * j * (inv2Z (N+1)^{v+s} * 3^N) / 3^{N+1})‖ ≥ 1/√3 - (1/2)^d`! -/
private lemma alternating_omega_geom_norm_ge (j : ℕ) (hj : j = 1 ∨ j = 2) (v d : ℕ) :
    (1 / Real.sqrt 3 : ℝ) - (1 / 2 : ℝ) ^ d ≤
      ‖∑ s ∈ Finset.range d, (1 / 2 : ℂ) ^ (s + 1) *
        Complex.exp (2 * Real.pi * Complex.I * (((j * (if (v + s) % 2 = 0 then 1 else 2) : ℕ) : ℂ)) / 3)‖ := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / 3)
  have hω_norm : ‖ω‖ = 1 := by
    dsimp only [ω]
    have h : 2 * Real.pi * Complex.I * (j : ℂ) / 3 =
        (((2 * Real.pi * (j : ℝ) / 3 : ℝ) : ℂ)) * Complex.I := by push_cast; ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  have hω2_norm : ‖ω ^ 2‖ = 1 := by rw [norm_pow, hω_norm, one_pow]
  have hω_eq : ∀ s : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (((j * (if (v + s) % 2 = 0 then 1 else 2) : ℕ) : ℂ)) / 3) =
        if (v + s) % 2 = 0 then ω else ω ^ 2 := by
    intro s
    split_ifs with hev
    · simp only [mul_one]; rfl
    · dsimp only [ω]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp_rw [hω_eq]
  -- Exact norm of (2/3) ω + (1/3) ω^2 = (1/3) (2 + ω) * ω (or (1/3)(1 + 2 ω) * ω): BOTH equal 1 / √3!
  have hω_re_im : ω.re = -(1 / 2 : ℝ) ∧ (ω.im = Real.sqrt 3 / 2 ∨ ω.im = -(Real.sqrt 3 / 2)) := by
    have hcos23 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    have hsin23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
    dsimp only [ω]
    have hexp : 2 * Real.pi * Complex.I * (j : ℂ) / 3 = (((2 * Real.pi * (j : ℝ) / 3 : ℝ) : ℂ)) * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.exp_mul_I]
    rcases hj with rfl | rfl
    · simp only [Nat.cast_one]
      have harg : (2 * Real.pi * (1 : ℝ) / 3 : ℝ) = 2 * Real.pi / 3 := by ring
      rw [harg]
      constructor
      · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.cos_ofReal_re, Complex.sin_ofReal_im, mul_zero, mul_one, sub_zero, add_zero, hcos23]
      · left
        simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.cos_ofReal_im, Complex.sin_ofReal_re, mul_zero, mul_one, zero_add, add_zero, hsin23]
    · simp only [Nat.cast_ofNat]
      have harg : (2 * Real.pi * (2 : ℝ) / 3 : ℝ) = 2 * Real.pi - 2 * Real.pi / 3 := by ring
      rw [harg]
      constructor
      · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.cos_ofReal_re, Complex.sin_ofReal_im, mul_zero, mul_one, sub_zero, add_zero,
          Real.cos_two_pi_sub, hcos23]
      · right
        simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.cos_ofReal_im, Complex.sin_ofReal_re, mul_zero, mul_one, zero_add, add_zero,
          Real.sin_two_pi_sub, hsin23]
  have hlim_norm_a : ‖(2 / 3 : ℂ) * ω + (1 / 3 : ℂ) * ω ^ 2‖ = 1 / Real.sqrt 3 := by
    have hfac : (2 / 3 : ℂ) * ω + (1 / 3 : ℂ) * ω ^ 2 = ω * ((2 / 3 : ℂ) + (1 / 3 : ℂ) * ω) := by ring
    rw [hfac, norm_mul, hω_norm, one_mul]
    have hsq : ‖(2 / 3 : ℂ) + (1 / 3 : ℂ) * ω‖ ^ 2 = 1 / 3 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : ((2 / 3 : ℂ) + (1 / 3 : ℂ) * ω).re = 1 / 2 := by
        simp [hω_re_im.1]; norm_num
      have him_sq : ((2 / 3 : ℂ) + (1 / 3 : ℂ) * ω).im * ((2 / 3 : ℂ) + (1 / 3 : ℂ) * ω).im = 1 / 12 := by
        have him : ((2 / 3 : ℂ) + (1 / 3 : ℂ) * ω).im = (1 / 3 : ℝ) * ω.im := by simp
        rw [him]
        rcases hω_re_im.2 with hpos | hneg
        · rw [hpos]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        · rw [hneg]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      rw [hre, him_sq]; norm_num
    have hnn : 0 ≤ ‖(2 / 3 : ℂ) + (1 / 3 : ℂ) * ω‖ := norm_nonneg _
    have h13 : (1 / Real.sqrt 3 : ℝ) ^ 2 = 1 / 3 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hpos_r : 0 < (1 / Real.sqrt 3 : ℝ) := div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num))
    nlinarith [sq_nonneg (‖(2 / 3 : ℂ) + (1 / 3 : ℂ) * ω‖ - 1 / Real.sqrt 3)]
  have hlim_norm_b : ‖(1 / 3 : ℂ) * ω + (2 / 3 : ℂ) * ω ^ 2‖ = 1 / Real.sqrt 3 := by
    have hfac : (1 / 3 : ℂ) * ω + (2 / 3 : ℂ) * ω ^ 2 = ω * ((1 / 3 : ℂ) + (2 / 3 : ℂ) * ω) := by ring
    rw [hfac, norm_mul, hω_norm, one_mul]
    have hsq : ‖(1 / 3 : ℂ) + (2 / 3 : ℂ) * ω‖ ^ 2 = 1 / 3 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : ((1 / 3 : ℂ) + (2 / 3 : ℂ) * ω).re = 0 := by
        simp [hω_re_im.1]; norm_num
      have him_sq : ((1 / 3 : ℂ) + (2 / 3 : ℂ) * ω).im * ((1 / 3 : ℂ) + (2 / 3 : ℂ) * ω).im = 1 / 3 := by
        have him : ((1 / 3 : ℂ) + (2 / 3 : ℂ) * ω).im = (2 / 3 : ℝ) * ω.im := by simp
        rw [him]
        rcases hω_re_im.2 with hpos | hneg
        · rw [hpos]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        · rw [hneg]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      rw [hre, him_sq]; norm_num
    have hnn : 0 ≤ ‖(1 / 3 : ℂ) + (2 / 3 : ℂ) * ω‖ := norm_nonneg _
    have h13 : (1 / Real.sqrt 3 : ℝ) ^ 2 = 1 / 3 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hpos_r : 0 < (1 / Real.sqrt 3 : ℝ) := div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num))
    nlinarith [sq_nonneg (‖(1 / 3 : ℂ) + (2 / 3 : ℂ) * ω‖ - 1 / Real.sqrt 3)]
  -- Split into L_inf - tail! Define exact closed form of finite alternating geometric sum!
  let L_inf : ℂ := if v % 2 = 0 then (2 / 3 : ℂ) * ω + (1 / 3 : ℂ) * ω ^ 2
                   else (1 / 3 : ℂ) * ω + (2 / 3 : ℂ) * ω ^ 2
  have hL_norm : ‖L_inf‖ = 1 / Real.sqrt 3 := by
    dsimp only [L_inf]; split_ifs <;> assumption
  have hdiff : ∀ n : ℕ, ‖(∑ s ∈ Finset.range n, (1 / 2 : ℂ) ^ (s + 1) *
      (if (v + s) % 2 = 0 then ω else ω ^ 2)) - L_inf‖ ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    -- Exact closed form by induction on n!
    have hexact : (∑ s ∈ Finset.range n, (1 / 2 : ℂ) ^ (s + 1) * (if (v + s) % 2 = 0 then ω else ω ^ 2)) - L_inf =
        -((1 / 2 : ℂ) ^ n * (if (v + n) % 2 = 0 then (2 / 3 : ℂ) * ω + (1 / 3 : ℂ) * ω ^ 2
                             else (1 / 3 : ℂ) * ω + (2 / 3 : ℂ) * ω ^ 2)) := by
      induction n with
      | zero => simp [L_inf]
      | succ n ihn =>
        rw [Finset.sum_range_succ]
        have hstep : (∑ s ∈ Finset.range n, (1 / 2 : ℂ) ^ (s + 1) * (if (v + s) % 2 = 0 then ω else ω ^ 2)) +
            (1 / 2 : ℂ) ^ (n + 1) * (if (v + n) % 2 = 0 then ω else ω ^ 2) - L_inf =
            ((∑ s ∈ Finset.range n, (1 / 2 : ℂ) ^ (s + 1) * (if (v + s) % 2 = 0 then ω else ω ^ 2)) - L_inf) +
              (1 / 2 : ℂ) ^ (n + 1) * (if (v + n) % 2 = 0 then ω else ω ^ 2) := by ring
        rw [hstep, ihn]
        by_cases hev : (v + n) % 2 = 0
        · have hodd : (v + (n + 1)) % 2 ≠ 0 := by omega
          simp only [hev, hodd, ↓reduceIte, pow_succ]; ring
        · have hev' : (v + (n + 1)) % 2 = 0 := by omega
          simp only [hev, hev', ↓reduceIte, pow_succ]; ring
    rw [hexact, norm_neg, norm_mul, norm_pow]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    have hfac_le : ‖if (v + n) % 2 = 0 then (2 / 3 : ℂ) * ω + (1 / 3 : ℂ) * ω ^ 2
                    else (1 / 3 : ℂ) * ω + (2 / 3 : ℂ) * ω ^ 2‖ ≤ 1 := by
      split_ifs
      · rw [hlim_norm_a]
        have hsqrt : (1 : ℝ) ≤ Real.sqrt 3 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        exact div_le_one_of_le₀ hsqrt (Real.sqrt_nonneg 3)
      · rw [hlim_norm_b]
        have hsqrt : (1 : ℝ) ≤ Real.sqrt 3 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        exact div_le_one_of_le₀ hsqrt (Real.sqrt_nonneg 3)
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
    nlinarith
  have htri := norm_sub_norm_le L_inf
    (∑ s ∈ Finset.range d, (1 / 2 : ℂ) ^ (s + 1) * (if (v + s) % 2 = 0 then ω else ω ^ 2))
  rw [norm_sub_rev, hL_norm] at htri
  linarith [hdiff d]

/-- Core analytic phase-aligned shell witness `F_*` on `ZMod (3 ^ N)` (`N ≥ 1`):
`F_*(inv2Z N ^ t) = char3 (N + 1) (inv2Z (N + 1) ^ t)` (`0 ≤ t < 2 * 3^{N - 1}`) and `0` on `3 ∣ m`,
simultaneously attaining BOTH Barrier #31A (`ℓ^∞ → 1`) AND Barrier #31B (`ℓ^4 > 1.01`, `∀ q' > 2` blowup)! -/
private lemma barrier31_witness_pointwise_bounds (N : ℕ) (hN : 1 ≤ N) (v_min : ℕ) :
    let L := 2 * 3 ^ (N - 1)
    ∃ f : ZMod (3 ^ N) → ℂ,
      isShellZeroC N f ∧
      (∀ m : ZMod (3 ^ N), ‖dft3 N f m‖ = if m.val % 3 = 0 then 0 else 1) ∧
      (∀ r : Fin L,
        let d := L - r.val
        let kr : ZMod (3 ^ (N + 1)) := (2 : ZMod (3 ^ (N + 1))) ^ v_min * inv2Z (N + 1) ^ r.val
        1 - 2 * (1 / 2 : ℝ) ^ d ≤ ‖dft3 (N + 1) (syrStepLC v_min N f) kr‖ ∧
        (∀ j : ℕ, j = 1 ∨ j = 2 →
          (1 / Real.sqrt 3 : ℝ) - 2 * (1 / 2 : ℝ) ^ d ≤
            ‖dft3 (N + 1) (syrStepLC v_min N f) (kr + ((j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))))‖)) := by
  intro L
  let F : ZMod (3 ^ N) → ℂ := fun m =>
    if hm : m.val % 3 = 0 then 0
    else char3 (N + 1) (inv2Z (N + 1) ^ (inv2Z_pow_surj N hN m hm).choose.val)
  let f : ZMod (3 ^ N) → ℂ := idft3 N F
  have hdft_f : ∀ m : ZMod (3 ^ N), dft3 N f m = F m := fun m => dft3_idft3 N F m
  have hF_eval : ∀ t : ℕ, t < L →
      F (inv2Z N ^ t) = char3 (N + 1) (inv2Z (N + 1) ^ t) := by
    intro t ht
    have hne0 : (inv2Z N ^ t).val % 3 ≠ 0 := by
      intro h0
      have hmul : ((2 ^ t * (inv2Z N ^ t).val : ℕ) : ZMod (3 ^ N)) = 1 := by
        have : (2 : ZMod (3 ^ N)) ^ t * inv2Z N ^ t = 1 := by rw [← mul_pow, two_mul_inv2Z, one_pow]
        simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val] using this
      have h3 : 3 ∣ 2 ^ t * (inv2Z N ^ t).val := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _
      have hge : 1 ≤ 2 ^ t * (inv2Z N ^ t).val := by
        by_contra hlt; have hz : 2 ^ t * (inv2Z N ^ t).val = 0 := by omega
        rw [hz, Nat.cast_zero] at hmul
        have h1 : (1 : ZMod (3 ^ N)).val = 0 := by rw [← hmul, ZMod.val_zero]
        have hlt3 : 1 < 3 ^ N := by have : 3 ^ 1 ≤ 3 ^ N := Nat.pow_le_pow_right (by decide) hN; omega
        rw [ZMod.val_one'' (by omega)] at h1; omega
      have h3_1 : 3 ∣ 2 ^ t * (inv2Z N ^ t).val - 1 :=
        dvd_trans (dvd_pow_self 3 (n := N) (by omega))
          ((ZMod.natCast_eq_zero_iff _ _).mp (by rw [Nat.cast_sub hge, hmul, Nat.cast_one, sub_self]))
      rcases h3 with ⟨a, ha⟩; rcases h3_1 with ⟨b, hb⟩; omega
    dsimp only [F]
    simp only [hne0, ↓reduceDIte]
    have huniq := (inv2Z_pow_surj N hN (inv2Z N ^ t) hne0).choose_spec
    have hteq : (inv2Z_pow_surj N hN (inv2Z N ^ t) hne0).choose = ⟨t, ht⟩ :=
      (huniq.2 ⟨t, ht⟩ rfl).symm
    rw [hteq]
  have hF_norm : ∀ m : ZMod (3 ^ N), ‖F m‖ = if m.val % 3 = 0 then 0 else 1 := by
    intro m; dsimp only [F]
    by_cases hm : m.val % 3 = 0
    · simp [hm]
    · simp only [hm, ↓reduceDIte, ↓reduceIte]; exact norm_char3 (N + 1) _
  have hf_sh : isShellZeroC N f := by
    rw [isShellZeroC_iff_dft3_div_three N hN]
    intro m hm; rw [hdft_f m]; dsimp only [F]; simp [hm]
  refine ⟨f, hf_sh, fun m => by rw [hdft_f]; exact hF_norm m, ?_⟩
  intro r d kr
  have h3L : 2 * 3 ^ N = 3 * L := by
    dsimp only [L]
    conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
    ring
  have hd_le : d ≤ 2 * 3 ^ N := by dsimp only [d]; omega
  have h1m4 : ‖(1 - (1 / 4 : ℂ) ^ (3 ^ N))‖ = 1 - (1 / 4 : ℝ) ^ (3 ^ N) := by
    have hcast : (1 - (1 / 4 : ℂ) ^ (3 ^ N)) = ((1 - (1 / 4 : ℝ) ^ (3 ^ N) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos]
    have : (1 / 4 : ℝ) ^ (3 ^ N) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt (three_pow_pos N))
    linarith
  have h1m4_pos : 0 < 1 - (1 / 4 : ℝ) ^ (3 ^ N) := by
    have : (1 / 4 : ℝ) ^ (3 ^ N) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt (three_pow_pos N))
    linarith
  have h1m4_le1 : 1 - (1 / 4 : ℝ) ^ (3 ^ N) ≤ 1 := by
    have : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (3 ^ N) := by positivity
    linarith
  have hinv_ge1 : (1 : ℝ) ≤ ‖(1 - (1 / 4 : ℂ) ^ (3 ^ N))⁻¹‖ := by
    rw [norm_inv, h1m4]; exact one_le_inv₀ h1m4_pos |>.mpr h1m4_le1
  -- Common tail bound for ANY k: ‖∑_{s ∈ Ico d (2*3^N)} (1/2)^{s+1} * char3 * F‖ ≤ (1/2)^d!
  have htail : ∀ k : ZMod (3 ^ (N + 1)),
      ‖∑ s ∈ Finset.Ico d (2 * 3 ^ N),
          (1 / 2 : ℂ) ^ (s + 1) * char3 (N + 1) (-(k * inv2Z (N + 1) ^ (v_min + s))) *
            dft3 N f ((((k * inv2Z (N + 1) ^ (v_min + s)).val : ℕ) : ZMod (3 ^ N)))‖ ≤ (1 / 2 : ℝ) ^ d := by
    intro k
    calc
      ‖∑ s ∈ Finset.Ico d (2 * 3 ^ N),
          (1 / 2 : ℂ) ^ (s + 1) * char3 (N + 1) (-(k * inv2Z (N + 1) ^ (v_min + s))) *
            dft3 N f ((((k * inv2Z (N + 1) ^ (v_min + s)).val : ℕ) : ZMod (3 ^ N)))‖
          ≤ ∑ s ∈ Finset.Ico d (2 * 3 ^ N),
              ‖(1 / 2 : ℂ) ^ (s + 1) * char3 (N + 1) (-(k * inv2Z (N + 1) ^ (v_min + s))) *
                dft3 N f ((((k * inv2Z (N + 1) ^ (v_min + s)).val : ℕ) : ZMod (3 ^ N)))‖ :=
            norm_sum_le _ _
      _ ≤ ∑ s ∈ Finset.Ico d (2 * 3 ^ N), (1 / 2 : ℝ) ^ (s + 1) := by
            apply Finset.sum_le_sum; intro s _
            rw [norm_mul, norm_mul, norm_pow, norm_char3, mul_one, hdft_f, hF_norm]
            have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
            rw [hhalf]
            split_ifs <;> simp
      _ ≤ (1 / 2 : ℝ) ^ d := by
            have hsplit : ∑ s ∈ Finset.range (2 * 3 ^ N), (1 / 2 : ℝ) ^ (s + 1) =
                (∑ s ∈ Finset.range d, (1 / 2 : ℝ) ^ (s + 1)) +
                (∑ s ∈ Finset.Ico d (2 * 3 ^ N), (1 / 2 : ℝ) ^ (s + 1)) :=
              (Finset.sum_range_add_sum_Ico _ hd_le).symm
            have hgeom : ∀ n : ℕ, ∑ s ∈ Finset.range n, (1 / 2 : ℝ) ^ (s + 1) = 1 - (1 / 2 : ℝ) ^ n := by
              intro n
              have h1 : ∑ s ∈ Finset.range n, (1 / 2 : ℝ) ^ (s + 1) =
                  (1 / 2 : ℝ) * ∑ s ∈ Finset.range n, (1 / 2 : ℝ) ^ s := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; rw [pow_succ']
              rw [h1]
              have hg := geom_sum_mul (1 / 2 : ℝ) n
              linarith
            rw [hgeom, hgeom] at hsplit
            have hnn : 0 ≤ (1 / 2 : ℝ) ^ (2 * 3 ^ N) := by positivity
            linarith
  have hsplit_range : ∀ (g : ℕ → ℂ),
      ∑ s ∈ Finset.range (2 * 3 ^ N), g s =
        (∑ s ∈ Finset.range d, g s) + (∑ s ∈ Finset.Ico d (2 * 3 ^ N), g s) :=
    fun g => (Finset.sum_range_add_sum_Ico g hd_le).symm
  -- Helper: kr * inv2Z (N+1)^{v_min + s} = inv2Z (N+1)^{r + s} and its mod-3^N projection is inv2Z N^{r + s}!
  have hkr_mul : ∀ s : ℕ, kr * inv2Z (N + 1) ^ (v_min + s) = inv2Z (N + 1) ^ (r.val + s) := by
    intro s; dsimp only [kr]
    rw [pow_add (inv2Z (N + 1)) v_min s, mul_assoc ((2 : ZMod (3 ^ (N + 1))) ^ v_min),
      mul_left_comm (inv2Z (N + 1) ^ r.val), ← mul_assoc ((2 : ZMod (3 ^ (N + 1))) ^ v_min),
      ← mul_pow, two_mul_inv2Z, one_pow, one_mul, ← pow_add]
  have hproj_pow : ∀ n : ℕ, (((inv2Z (N + 1) ^ n).val : ℕ) : ZMod (3 ^ N)) = inv2Z N ^ n := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, pow_zero]
      have hlt : 1 < 3 ^ (N + 1) := by have : 3 ^ 1 ≤ 3 ^ (N + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
      rw [ZMod.val_one'' (by omega), Nat.cast_one]
    | succ n ih => rw [pow_succ (inv2Z (N + 1)) n, pow_succ (inv2Z N) n, zmod_cast_proj_mul, ih, zmod_cast_inv2Z]
  constructor
  · -- j = 0: perfect phase cancellation on 0 ≤ s < d!
    rw [dft3_syrStepLC_exact, norm_mul, hsplit_range]
    have hhead : ∑ s ∈ Finset.range d,
        (1 / 2 : ℂ) ^ (s + 1) * char3 (N + 1) (-(kr * inv2Z (N + 1) ^ (v_min + s))) *
          dft3 N f ((((kr * inv2Z (N + 1) ^ (v_min + s)).val : ℕ) : ZMod (3 ^ N))) =
        ((1 - (1 / 2 : ℝ) ^ d : ℝ) : ℂ) := by
      have hterm : ∀ s ∈ Finset.range d,
          (1 / 2 : ℂ) ^ (s + 1) * char3 (N + 1) (-(kr * inv2Z (N + 1) ^ (v_min + s))) *
            dft3 N f ((((kr * inv2Z (N + 1) ^ (v_min + s)).val : ℕ) : ZMod (3 ^ N))) =
          (1 / 2 : ℂ) ^ (s + 1) := by
        intro s hs
        have hs_lt : s < d := Finset.mem_range.mp hs
        rw [hkr_mul s, hproj_pow, hdft_f, hF_eval (r.val + s) (by dsimp only [d] at hs_lt; omega)]
        rw [mul_assoc, ← char3_add, neg_add_cancel, char3_zero, mul_one]
      rw [Finset.sum_congr rfl hterm]
      have hgeom : ∑ s ∈ Finset.range d, (1 / 2 : ℂ) ^ (s + 1) = 1 - (1 / 2 : ℂ) ^ d := by
        have h1 : ∑ s ∈ Finset.range d, (1 / 2 : ℂ) ^ (s + 1) =
            (1 / 2 : ℂ) * ∑ s ∈ Finset.range d, (1 / 2 : ℂ) ^ s := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; rw [pow_succ']
        rw [h1]
        have hg := geom_sum_mul (1 / 2 : ℂ) d
        linear_combination -hg
      rw [hgeom]; push_cast; rfl
    rw [hhead]
    have hhead_norm : ‖((1 - (1 / 2 : ℝ) ^ d : ℝ) : ℂ)‖ = 1 - (1 / 2 : ℝ) ^ d := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      have : (1 / 2 : ℝ) ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have htri := norm_sub_norm_le ((1 - (1 / 2 : ℝ) ^ d : ℝ) : ℂ)
      (-(∑ s ∈ Finset.Ico d (2 * 3 ^ N),
        (1 / 2 : ℂ) ^ (s + 1) * char3 (N + 1) (-(kr * inv2Z (N + 1) ^ (v_min + s))) *
          dft3 N f ((((kr * inv2Z (N + 1) ^ (v_min + s)).val : ℕ) : ZMod (3 ^ N)))))
    rw [sub_neg_eq_add, norm_neg, hhead_norm] at htri
    have hsum_ge : 1 - 2 * (1 / 2 : ℝ) ^ d ≤
        ‖((1 - (1 / 2 : ℝ) ^ d : ℝ) : ℂ) +
          ∑ s ∈ Finset.Ico d (2 * 3 ^ N),
            (1 / 2 : ℂ) ^ (s + 1) * char3 (N + 1) (-(kr * inv2Z (N + 1) ^ (v_min + s))) *
              dft3 N f ((((kr * inv2Z (N + 1) ^ (v_min + s)).val : ℕ) : ZMod (3 ^ N)))‖ := by
      linarith [htail kr]
    have hnn_sum : 0 ≤ ‖((1 - (1 / 2 : ℝ) ^ d : ℝ) : ℂ) +
        ∑ s ∈ Finset.Ico d (2 * 3 ^ N),
          (1 / 2 : ℂ) ^ (s + 1) * char3 (N + 1) (-(kr * inv2Z (N + 1) ^ (v_min + s))) *
            dft3 N f ((((kr * inv2Z (N + 1) ^ (v_min + s)).val : ℕ) : ZMod (3 ^ N)))‖ := norm_nonneg _
    nlinarith
  · -- j ∈ {1, 2}: alternating cube-root phase on 0 ≤ s < d gives 1/√3 - 2 * (1/2)^d!
    intro j hj
    let kj : ZMod (3 ^ (N + 1)) := kr + ((j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))
    rw [dft3_syrStepLC_exact, norm_mul, hsplit_range]
    -- On 0 ≤ s < d, kj * inv2^{v+s} = inv2^{r+s} + j * 3^N * inv2^{v+s}, which projects to inv2^{r+s} mod 3^N!
    have hhead_term : ∀ s ∈ Finset.range d,
        (1 / 2 : ℂ) ^ (s + 1) * char3 (N + 1) (-(kj * inv2Z (N + 1) ^ (v_min + s))) *
          dft3 N f ((((kj * inv2Z (N + 1) ^ (v_min + s)).val : ℕ) : ZMod (3 ^ N))) =
        (1 / 2 : ℂ) ^ (s + 1) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((((3 - j) * (if (v_min + s) % 2 = 0 then 1 else 2) : ℕ) : ℂ)) / 3) := by
      intro s hs
      have hs_lt : s < d := Finset.mem_range.mp hs
      have hmul_kj : kj * inv2Z (N + 1) ^ (v_min + s) =
          inv2Z (N + 1) ^ (r.val + s) +
            ((j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) * inv2Z (N + 1) ^ (v_min + s) := by
        dsimp only [kj]; rw [add_mul, hkr_mul s]
      have hproj_kj : ((((kj * inv2Z (N + 1) ^ (v_min + s)).val : ℕ) : ZMod (3 ^ N))) = inv2Z N ^ (r.val + s) := by
        have hcast : ∀ z : ZMod (3 ^ (N + 1)),
            ((z.val : ℕ) : ZMod (3 ^ N)) =
              ZMod.castHom (by rw [pow_succ]; exact dvd_mul_right _ _) (ZMod (3 ^ N)) z := by
          intro z; conv_rhs => rw [← ZMod.natCast_zmod_val z]; rw [map_natCast]
        rw [hmul_kj, hcast, map_add, map_mul, map_natCast, Nat.cast_mul, ZMod.natCast_self, mul_zero,
          zero_mul, add_zero, ← hcast, hproj_pow]
      rw [hproj_kj, hdft_f, hF_eval (r.val + s) (by dsimp only [d] at hs_lt; omega), hmul_kj]
      rw [neg_add, char3_add, mul_assoc, mul_assoc, mul_left_comm (char3 (N + 1) (-(inv2Z (N + 1) ^ (r.val + s)))),
        ← char3_add, neg_add_cancel, char3_zero, mul_one]
      congr 1
      -- Evaluate char3 (N + 1) (-((j * 3^N) * inv2^{v + s}))!
      have hinv2_mod3 : (inv2Z (N + 1) ^ (v_min + s)).val % 3 = if (v_min + s) % 2 = 0 then 1 else 2 := by
        have h2m : 2 ^ (v_min + s) % 3 = if (v_min + s) % 2 = 0 then 1 else 2 := by
          induction (v_min + s) with
          | zero => decide
          | succ k ih => rw [pow_succ', Nat.mul_mod, ih]; split_ifs <;> omega
        have hmul1 : ((2 ^ (v_min + s) * (inv2Z (N + 1) ^ (v_min + s)).val : ℕ) : ZMod (3 ^ (N + 1))) = 1 := by
          have : (2 : ZMod (3 ^ (N + 1))) ^ (v_min + s) * inv2Z (N + 1) ^ (v_min + s) = 1 := by
            rw [← mul_pow, two_mul_inv2Z, one_pow]
          simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val] using this
        have hval1 : (2 ^ (v_min + s) * (inv2Z (N + 1) ^ (v_min + s)).val) % 3 = 1 := by
          have hv := congrArg ZMod.val hmul1
          rw [ZMod.val_natCast, ZMod.val_one'' (by have : 3 ^ 1 ≤ 3 ^ (N + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega)] at hv
          have := congrArg (· % 3) hv
          rwa [Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N))] at this
        rw [Nat.mul_mod, h2m] at hval1
        split_ifs at hval1 ⊢ <;> omega
      -- In ZMod (3^{N+1}), -((j * 3^N) * u) = (((3 - j) * (u.val % 3)) * 3^N : ℕ)!
      have hneg_eq : -(((j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) * inv2Z (N + 1) ^ (v_min + s)) =
          ((((3 - j) * (if (v_min + s) % 2 = 0 then 1 else 2) * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) := by
        set u := inv2Z (N + 1) ^ (v_min + s)
        have hu_div : u.val = 3 * (u.val / 3) + (if (v_min + s) % 2 = 0 then 1 else 2) := by
          rw [← hinv2_mod3]; exact (Nat.div_add_mod u.val 3).symm
        have h3N1 : ((3 * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) = 0 := by
          rw [← pow_succ', ZMod.natCast_self]
        have hsum0 : ((j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) * u +
            ((((3 - j) * (if (v_min + s) % 2 = 0 then 1 else 2) * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) = 0 := by
          have hu_eq : u = ((3 * (u.val / 3) + (if (v_min + s) % 2 = 0 then 1 else 2) : ℕ) : ZMod (3 ^ (N + 1))) := by
            rw [← hu_div, ZMod.natCast_zmod_val]
          rw [hu_eq]
          have hmul_nat : (j * 3 ^ N) * (3 * (u.val / 3) + (if (v_min + s) % 2 = 0 then 1 else 2)) +
              (3 - j) * (if (v_min + s) % 2 = 0 then 1 else 2) * 3 ^ N =
              (3 * 3 ^ N) * (j * (u.val / 3) + (if (v_min + s) % 2 = 0 then 1 else 2)) := by
            rcases hj with rfl | rfl <;> ring
          rw [← Nat.cast_mul, ← Nat.cast_add, hmul_nat, Nat.cast_mul, h3N1, zero_mul]
        exact (eq_neg_of_add_eq_zero_right hsum0).symm
      rw [hneg_eq, char3_natCast]
      congr 1; rw [pow_succ' (3 : ℂ) N]; push_cast
      have h3ne : (3 ^ N : ℂ) ≠ 0 := three_pow_ne_zero_C N
      field_simp [h3ne]
    rw [Finset.sum_congr rfl hhead_term]
    have hj' : 3 - j = 1 ∨ 3 - j = 2 := by omega
    have hhead_ge := alternating_omega_geom_norm_ge (3 - j) hj' v_min d
    have htri := norm_sub_norm_le
      (∑ s ∈ Finset.range d, (1 / 2 : ℂ) ^ (s + 1) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((((3 - j) * (if (v_min + s) % 2 = 0 then 1 else 2) : ℕ) : ℂ)) / 3))
      (-(∑ s ∈ Finset.Ico d (2 * 3 ^ N),
        (1 / 2 : ℂ) ^ (s + 1) * char3 (N + 1) (-(kj * inv2Z (N + 1) ^ (v_min + s))) *
          dft3 N f ((((kj * inv2Z (N + 1) ^ (v_min + s)).val : ℕ) : ZMod (3 ^ N)))))
    rw [sub_neg_eq_add, norm_neg] at htri
    have hsum_ge : (1 / Real.sqrt 3 : ℝ) - 2 * (1 / 2 : ℝ) ^ d ≤
        ‖(∑ s ∈ Finset.range d, (1 / 2 : ℂ) ^ (s + 1) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((((3 - j) * (if (v_min + s) % 2 = 0 then 1 else 2) : ℕ) : ℂ)) / 3)) +
        (∑ s ∈ Finset.Ico d (2 * 3 ^ N),
          (1 / 2 : ℂ) ^ (s + 1) * char3 (N + 1) (-(kj * inv2Z (N + 1) ^ (v_min + s))) *
            dft3 N f ((((kj * inv2Z (N + 1) ^ (v_min + s)).val : ℕ) : ZMod (3 ^ N))))‖ := by
      linarith [htail kj]
    have hnn := norm_nonneg ((∑ s ∈ Finset.range d, (1 / 2 : ℂ) ^ (s + 1) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((((3 - j) * (if (v_min + s) % 2 = 0 then 1 else 2) : ℕ) : ℂ)) / 3)) +
      (∑ s ∈ Finset.Ico d (2 * 3 ^ N),
        (1 / 2 : ℂ) ^ (s + 1) * char3 (N + 1) (-(kj * inv2Z (N + 1) ^ (v_min + s))) *
          dft3 N f ((((kj * inv2Z (N + 1) ^ (v_min + s)).val : ℕ) : ZMod (3 ^ N)))))
    nlinarith

/-- Helper: `(r, j) ↦ 2^{v_min} * inv2Z (N+1)^r + j * 3^N` is INJECTIVE on `Fin (2*3^{N-1}) × Fin 3`! -/
private lemma freq_lift_inj (N : ℕ) (hN : 1 ≤ N) (v_min : ℕ) :
    Function.Injective (fun p : Fin (2 * 3 ^ (N - 1)) × Fin 3 =>
      (2 : ZMod (3 ^ (N + 1))) ^ v_min * inv2Z (N + 1) ^ p.1.val +
        ((p.2.val * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) := by
  intro p₁ p₂ heq
  -- Project mod 3^N first to get p₁.1 = p₂.1!
  have hcast : ∀ z : ZMod (3 ^ (N + 1)),
      ((z.val : ℕ) : ZMod (3 ^ N)) =
        ZMod.castHom (by rw [pow_succ]; exact dvd_mul_right _ _) (ZMod (3 ^ N)) z := by
    intro z; conv_rhs => rw [← ZMod.natCast_zmod_val z]; rw [map_natCast]
  have hproj := congrArg (ZMod.castHom (by rw [pow_succ]; exact dvd_mul_right _ _) (ZMod (3 ^ N))) heq
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, Nat.cast_mul, ZMod.natCast_self,
    mul_zero, add_zero] at hproj
  have h2_cancel : (2 : ZMod (3 ^ N)) ^ v_min * inv2Z N ^ p₁.1.val =
      (2 : ZMod (3 ^ N)) ^ v_min * inv2Z N ^ p₂.1.val := by
    have hinv_c : ZMod.castHom (by rw [pow_succ]; exact dvd_mul_right _ _) (ZMod (3 ^ N)) (inv2Z (N + 1)) =
        inv2Z N := by rw [← hcast, zmod_cast_inv2Z]
    rwa [hinv_c] at hproj
  have hinv_eq : inv2Z N ^ p₁.1.val = inv2Z N ^ p₂.1.val := by
    have h1 := congrArg (fun z => inv2Z N ^ v_min * z) h2_cancel
    have hcan : inv2Z N ^ v_min * (2 : ZMod (3 ^ N)) ^ v_min = 1 := by
      rw [← mul_pow, inv2Z_mul_two, one_pow]
    rwa [← mul_assoc, ← mul_assoc, hcan, one_mul, one_mul] at h1
  have hr_eq : p₁.1 = p₂.1 := Fin.ext (inv2Z_pow_inj N hN p₁.1.isLt p₂.1.isLt hinv_eq)
  dsimp only at heq
  rw [hr_eq] at heq
  have hj_eq : ((p₁.2.val * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) =
      ((p₂.2.val * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) := add_left_cancel heq
  have hv := congrArg ZMod.val hj_eq
  have hlt1 : p₁.2.val * 3 ^ N < 3 ^ (N + 1) := by
    rw [pow_succ']; have := p₁.2.isLt; nlinarith [three_pow_pos N]
  have hlt2 : p₂.2.val * 3 ^ N < 3 ^ (N + 1) := by
    rw [pow_succ']; have := p₂.2.isLt; nlinarith [three_pow_pos N]
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
  exact Prod.ext hr_eq (Fin.ext (Nat.eq_of_mul_eq_mul_right (three_pow_pos N) hv))

/-- **Theorem 3.2 (`[LH1A]` — Universal Formal Barrier #31)**:
1. **Barrier #31A (`ℓ^∞ → ℓ^∞`)**: `‖dft3 (N+1) (ℒ_{v_min} f) k‖ ≤ ‖dft3 N f‖_{ℓ^∞}` for ALL `v_min, N, f, k`,
   YET for EVERY `N ≥ 1` and EVERY `v_min`, there exists a unit-`ℓ^∞` shell function `f_*` (`isShellZeroC N f_*`)
   achieving **`1 - 2 * (1 / 4)^{3^{N-1}} ≤ ‖dft3 (N+1) (ℒ_{v_min} f_*) (2^{v_min})‖`** (`→ 1` doubly-exponentially!);
2. **Barrier #31B Concrete (`ℓ^4 → ℓ^4`, ALL `N ≥ 4` & ALL `v_min`)**:
   for EVERY `N ≥ 4` and EVERY `v_min`, `f_*` satisfies
   **`(101 / 100) * (∑ m, ‖dft3 N f_* m‖ ^ 4) < ∑ k, ‖dft3 (N+1) (ℒ_{v_min} f_*) k‖ ^ 4`**;
3. **Barrier #31B Universal (`ℓ^{q'} → ℓ^{q'}`, ALL real `q' > 2` & ALL `v_min`)**:
   for EVERY `q' > 2`, there exists `N₀` such that for ALL `N ≥ N₀` and ALL `v_min`,
   **`∑ m, ‖dft3 N f_* m‖ ^ q' < ∑ k, ‖dft3 (N+1) (ℒ_{v_min} f_*) k‖ ^ q'`**! -/
theorem formal_barrier_thirty_one_three_adic_fourier_linf_and_lq_blowup :
    -- (1) Barrier #31A: ℓ^∞ non-expansion + universal doubly-exponential → 1 attainment (∀ N ≥ 1, ∀ v_min)
    ((∀ (v_min N : ℕ) (f : ZMod (3 ^ N) → ℂ) (M : ℝ),
        (∀ m : ZMod (3 ^ N), ‖dft3 N f m‖ ≤ M) →
        ∀ k : ZMod (3 ^ (N + 1)), ‖dft3 (N + 1) (syrStepLC v_min N f) k‖ ≤ M) ∧
     (∀ (v_min N : ℕ), 1 ≤ N →
        ∃ f : ZMod (3 ^ N) → ℂ, isShellZeroC N f ∧
          (∀ m : ZMod (3 ^ N), ‖dft3 N f m‖ ≤ 1) ∧
          (∃ m : ZMod (3 ^ N), ‖dft3 N f m‖ = 1) ∧
          1 - 2 * (1 / 4 : ℝ) ^ (3 ^ (N - 1)) ≤
            ‖dft3 (N + 1) (syrStepLC v_min N f) ((2 : ZMod (3 ^ (N + 1))) ^ v_min)‖)) ∧
    -- (2) Barrier #31B concrete: strict ℓ^4 blowup > 101/100 for ALL N ≥ 4 and ALL v_min!
    (∀ (v_min N : ℕ), 4 ≤ N →
      ∃ f : ZMod (3 ^ N) → ℂ, isShellZeroC N f ∧
        (0 < ∑ m : ZMod (3 ^ N), ‖dft3 N f m‖ ^ (4 : ℕ)) ∧
        (101 / 100 : ℝ) * (∑ m : ZMod (3 ^ N), ‖dft3 N f m‖ ^ (4 : ℕ)) <
          ∑ k : ZMod (3 ^ (N + 1)), ‖dft3 (N + 1) (syrStepLC v_min N f) k‖ ^ (4 : ℕ)) ∧
    -- (3) Barrier #31B universal: strict ℓ^{q'} blowup for EVERY real q' > 2 and ALL large N, ALL v_min!
    (∀ {q' : ℝ}, 2 < q' →
      ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N → ∀ (v_min : ℕ),
        ∃ f : ZMod (3 ^ N) → ℂ, isShellZeroC N f ∧
          (0 < ∑ m : ZMod (3 ^ N), ‖dft3 N f m‖ ^ q') ∧
          (∑ m : ZMod (3 ^ N), ‖dft3 N f m‖ ^ q') <
            ∑ k : ZMod (3 ^ (N + 1)), ‖dft3 (N + 1) (syrStepLC v_min N f) k‖ ^ q') := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · -- (1a) ℓ^∞ upper bound
    intro v_min N f M hM k
    rw [dft3_syrStepLC_exact, norm_mul, norm_inv]
    have h1m4 : ‖(1 - (1 / 4 : ℂ) ^ (3 ^ N))‖ = 1 - (1 / 4 : ℝ) ^ (3 ^ N) := by
      have hcast : (1 - (1 / 4 : ℂ) ^ (3 ^ N)) = ((1 - (1 / 4 : ℝ) ^ (3 ^ N) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos]
      have : (1 / 4 : ℝ) ^ (3 ^ N) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt (three_pow_pos N))
      linarith
    have h1m4_pos : 0 < 1 - (1 / 4 : ℝ) ^ (3 ^ N) := by
      have : (1 / 4 : ℝ) ^ (3 ^ N) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt (three_pow_pos N))
      linarith
    have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
    have hsum_le : ‖∑ s ∈ Finset.range (2 * 3 ^ N),
        (1 / 2 : ℂ) ^ (s + 1) * char3 (N + 1) (-(k * inv2Z (N + 1) ^ (v_min + s))) *
          dft3 N f ((((k * inv2Z (N + 1) ^ (v_min + s)).val : ℕ) : ZMod (3 ^ N)))‖ ≤
        (1 - (1 / 4 : ℝ) ^ (3 ^ N)) * M := by
      calc
        ‖∑ s ∈ Finset.range (2 * 3 ^ N), _‖
            ≤ ∑ s ∈ Finset.range (2 * 3 ^ N),
                ‖(1 / 2 : ℂ) ^ (s + 1) * char3 (N + 1) (-(k * inv2Z (N + 1) ^ (v_min + s))) *
                  dft3 N f ((((k * inv2Z (N + 1) ^ (v_min + s)).val : ℕ) : ZMod (3 ^ N)))‖ :=
              norm_sum_le _ _
        _ ≤ ∑ s ∈ Finset.range (2 * 3 ^ N), (1 / 2 : ℝ) ^ (s + 1) * M := by
              apply Finset.sum_le_sum; intro s _
              rw [norm_mul, norm_mul, norm_pow, norm_char3, mul_one]
              have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
              rw [hhalf]
              exact mul_le_mul_of_nonneg_left (hM _) (by positivity)
        _ = (∑ s ∈ Finset.range (2 * 3 ^ N), (1 / 2 : ℝ) ^ (s + 1)) * M := (Finset.sum_mul _ _ _).symm
        _ = (1 - (1 / 4 : ℝ) ^ (3 ^ N)) * M := by
              have h1 : ∑ s ∈ Finset.range (2 * 3 ^ N), (1 / 2 : ℝ) ^ (s + 1) =
                  (1 / 2 : ℝ) * ∑ s ∈ Finset.range (2 * 3 ^ N), (1 / 2 : ℝ) ^ s := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; rw [pow_succ']
              have hg := geom_sum_mul (1 / 2 : ℝ) (2 * 3 ^ N)
              have h24 : (1 / 2 : ℝ) ^ (2 * 3 ^ N) = (1 / 4 : ℝ) ^ (3 ^ N) := by
                rw [pow_mul]; norm_num
              rw [h1]; congr 1; linarith
    rw [h1m4]
    calc
      (1 - (1 / 4 : ℝ) ^ (3 ^ N))⁻¹ * ‖∑ s ∈ Finset.range (2 * 3 ^ N), _‖
          ≤ (1 - (1 / 4 : ℝ) ^ (3 ^ N))⁻¹ * ((1 - (1 / 4 : ℝ) ^ (3 ^ N)) * M) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr h1m4_pos.le)
      _ = M := by field_simp [ne_of_gt h1m4_pos]
  · -- (1b) Barrier #31A attainment at r = 0 (kr = 2^{v_min}, d = L = 2 * 3^{N - 1})!
    intro v_min N hN
    rcases barrier31_witness_pointwise_bounds N hN v_min with ⟨f, hf_sh, hnorm, hpts⟩
    have hL_pos : 0 < 2 * 3 ^ (N - 1) := by have := three_pow_pos (N - 1); omega
    have hr0 := (hpts ⟨0, hL_pos⟩).1
    simp only [Nat.sub_zero, pow_zero, mul_one] at hr0
    have h24 : (1 / 2 : ℝ) ^ (2 * 3 ^ (N - 1)) = (1 / 4 : ℝ) ^ (3 ^ (N - 1)) := by
      rw [pow_mul]; norm_num
    rw [h24] at hr0
    refine ⟨f, hf_sh, fun m => by rw [hnorm m]; split_ifs <;> norm_num, ⟨1, ?_⟩, hr0⟩
    rw [hnorm 1]
    have h1lt : 1 < 3 ^ N := by have : 3 ^ 1 ≤ 3 ^ N := Nat.pow_le_pow_right (by decide) hN; omega
    have h1val : (1 : ZMod (3 ^ N)).val = 1 := ZMod.val_one'' (by omega)
    rw [h1val]; simp
  · -- (2) Barrier #31B concrete: ℓ^4 blowup > 101/100 for ALL N ≥ 4 and ALL v_min!
    intro v_min N hN
    have hN1 : 1 ≤ N := by omega
    let L := 2 * 3 ^ (N - 1)
    have hL_ge54 : 54 ≤ L := by
      dsimp only [L]
      have : 3 ^ 3 ≤ 3 ^ (N - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rcases barrier31_witness_pointwise_bounds N hN1 v_min with ⟨f, hf_sh, hnorm, hpts⟩
    have hnorm_in : ∑ m : ZMod (3 ^ N), ‖dft3 N f m‖ ^ (4 : ℕ) = (L : ℝ) := by
      have hterm : ∀ m : ZMod (3 ^ N), ‖dft3 N f m‖ ^ (4 : ℕ) = if m.val % 3 ≠ 0 then 1 else 0 := by
        intro m; rw [hnorm m]; split_ifs <;> simp_all
      simp_rw [hterm, Finset.sum_boole]
      exact_mod_cast card_zmod_not_dvd_three N hN1
    have hpos_in : 0 < ∑ m : ZMod (3 ^ N), ‖dft3 N f m‖ ^ (4 : ℕ) := by
      rw [hnorm_in]; positivity
    -- Pull back lower bound over the injective image of (Fin L × Fin 3) inside ZMod (3^{N+1})!
    let emb : Fin L × Fin 3 → ZMod (3 ^ (N + 1)) := fun p =>
      (2 : ZMod (3 ^ (N + 1))) ^ v_min * inv2Z (N + 1) ^ p.1.val +
        ((p.2.val * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))
    have hsum_ge_img : ∑ r : Fin L,
        (‖dft3 (N + 1) (syrStepLC v_min N f) (emb (r, 0))‖ ^ (4 : ℕ) +
         ‖dft3 (N + 1) (syrStepLC v_min N f) (emb (r, 1))‖ ^ (4 : ℕ) +
         ‖dft3 (N + 1) (syrStepLC v_min N f) (emb (r, 2))‖ ^ (4 : ℕ)) ≤
        ∑ k : ZMod (3 ^ (N + 1)), ‖dft3 (N + 1) (syrStepLC v_min N f) k‖ ^ (4 : ℕ) := by
      have h1 : ∑ r : Fin L,
          (‖dft3 (N + 1) (syrStepLC v_min N f) (emb (r, 0))‖ ^ (4 : ℕ) +
           ‖dft3 (N + 1) (syrStepLC v_min N f) (emb (r, 1))‖ ^ (4 : ℕ) +
           ‖dft3 (N + 1) (syrStepLC v_min N f) (emb (r, 2))‖ ^ (4 : ℕ)) =
          ∑ p : Fin L × Fin 3, ‖dft3 (N + 1) (syrStepLC v_min N f) (emb p)‖ ^ (4 : ℕ) := by
        rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro r _; rw [Fin.sum_univ_three]
      have hinj : Set.InjOn emb ↑(Finset.univ : Finset (Fin L × Fin 3)) :=
        fun p₁ _ p₂ _ h => freq_lift_inj N hN1 v_min h
      rw [h1, ← Finset.sum_image (f := fun k => ‖dft3 (N + 1) (syrStepLC v_min N f) k‖ ^ (4 : ℕ)) hinj]
      exact Finset.sum_le_univ_sum_of_nonneg fun k => pow_nonneg (norm_nonneg _) 4
    -- On every bulk index r with r.val < L - 6 (i.e. d = L - r.val ≥ 7), 2 * (1/2)^d ≤ 1/64!
    have hsqrt3 : (577 / 1000 : ℝ) < 1 / Real.sqrt 3 := by
      rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      have hsq : (577 / 1000 : ℝ) ^ 2 * 3 < 1 := by norm_num
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
    let bulk := Finset.univ.filter (fun r : Fin L => 7 ≤ L - r.val)
    have hbulk_card : bulk.card = L - 6 := by
      have hbij : bulk.card = (Finset.range (L - 6)).card := by
        refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
        · intro r hr; have := (Finset.mem_filter.mp hr).2; exact Finset.mem_range.mpr (by omega)
        · intro r₁ _ r₂ _ h; exact Fin.ext h
        · intro m hm; have := Finset.mem_range.mp hm
          exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩
      rw [hbij, Finset.card_range]
    have hbulk_lb : ∀ r ∈ bulk,
        (63 / 64 : ℝ) ^ (4 : ℕ) + 2 * (4491 / 8000 : ℝ) ^ (4 : ℕ) ≤
          ‖dft3 (N + 1) (syrStepLC v_min N f) (emb (r, 0))‖ ^ (4 : ℕ) +
          ‖dft3 (N + 1) (syrStepLC v_min N f) (emb (r, 1))‖ ^ (4 : ℕ) +
          ‖dft3 (N + 1) (syrStepLC v_min N f) (emb (r, 2))‖ ^ (4 : ℕ) := by
      intro r hr
      have hd7 : 7 ≤ L - r.val := (Finset.mem_filter.mp hr).2
      have hpow_le : 2 * (1 / 2 : ℝ) ^ (L - r.val) ≤ 1 / 64 := by
        have h1 : (1 / 2 : ℝ) ^ (L - r.val) ≤ (1 / 2 : ℝ) ^ (7 : ℕ) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hd7
        linarith [show (2 : ℝ) * (1 / 2 : ℝ) ^ (7 : ℕ) = 1 / 64 by norm_num]
      have hp := hpts r
      have h0 : (63 / 64 : ℝ) ≤ ‖dft3 (N + 1) (syrStepLC v_min N f) (emb (r, 0))‖ := by
        have h := hp.1
        dsimp only [emb]; simp only [Fin.val_zero, zero_mul, Nat.cast_zero, add_zero]
        linarith
      have h1 : (4491 / 8000 : ℝ) ≤ ‖dft3 (N + 1) (syrStepLC v_min N f) (emb (r, 1))‖ := by
        have h := hp.2 1 (Or.inl rfl)
        dsimp only [emb]; simp only [Fin.val_one]
        linarith
      have h2 : (4491 / 8000 : ℝ) ≤ ‖dft3 (N + 1) (syrStepLC v_min N f) (emb (r, 2))‖ := by
        have h := hp.2 2 (Or.inr rfl)
        dsimp only [emb]; simp only [Fin.val_two]
        linarith
      have hp0 := pow_le_pow_left₀ (by norm_num) h0 4
      have hp1 := pow_le_pow_left₀ (by norm_num) h1 4
      have hp2 := pow_le_pow_left₀ (by norm_num) h2 4
      linarith
    have hsum_bulk : ((L - 6 : ℕ) : ℝ) * ((63 / 64 : ℝ) ^ (4 : ℕ) + 2 * (4491 / 8000 : ℝ) ^ (4 : ℕ)) ≤
        ∑ k : ZMod (3 ^ (N + 1)), ‖dft3 (N + 1) (syrStepLC v_min N f) k‖ ^ (4 : ℕ) := by
      calc
        ((L - 6 : ℕ) : ℝ) * ((63 / 64 : ℝ) ^ (4 : ℕ) + 2 * (4491 / 8000 : ℝ) ^ (4 : ℕ))
            = ∑ _r ∈ bulk, ((63 / 64 : ℝ) ^ (4 : ℕ) + 2 * (4491 / 8000 : ℝ) ^ (4 : ℕ)) := by
              rw [Finset.sum_const, hbulk_card, nsmul_eq_mul]
        _ ≤ ∑ r ∈ bulk, (‖dft3 (N + 1) (syrStepLC v_min N f) (emb (r, 0))‖ ^ (4 : ℕ) +
              ‖dft3 (N + 1) (syrStepLC v_min N f) (emb (r, 1))‖ ^ (4 : ℕ) +
              ‖dft3 (N + 1) (syrStepLC v_min N f) (emb (r, 2))‖ ^ (4 : ℕ)) :=
              Finset.sum_le_sum hbulk_lb
        _ ≤ ∑ r : Fin L, (‖dft3 (N + 1) (syrStepLC v_min N f) (emb (r, 0))‖ ^ (4 : ℕ) +
              ‖dft3 (N + 1) (syrStepLC v_min N f) (emb (r, 1))‖ ^ (4 : ℕ) +
              ‖dft3 (N + 1) (syrStepLC v_min N f) (emb (r, 2))‖ ^ (4 : ℕ)) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
        _ ≤ _ := hsum_ge_img
    refine ⟨f, hf_sh, hpos_in, ?_⟩
    rw [hnorm_in]
    have hL_sub : ((L - 6 : ℕ) : ℝ) = (L : ℝ) - 6 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hL54 : (54 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge54
    have h89 : (8 / 9 : ℝ) * (L : ℝ) ≤ (L : ℝ) - 6 := by linarith
    have hconst : (101 / 100 : ℝ) < (8 / 9 : ℝ) * ((63 / 64 : ℝ) ^ (4 : ℕ) + 2 * (4491 / 8000 : ℝ) ^ (4 : ℕ)) := by
      norm_num
    have hposC : 0 < (63 / 64 : ℝ) ^ (4 : ℕ) + 2 * (4491 / 8000 : ℝ) ^ (4 : ℕ) := by positivity
    have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
    rw [hL_sub] at hsum_bulk
    nlinarith
  · -- (3) Barrier #31B universal: strict ℓ^{q'} blowup for EVERY real q' > 2!
    intro q' hq'
    have hq'_pos : 0 < q' := by linarith
    -- Bulk limit is c(q') := 1 + 2 * (1 / √3)^{q'} > 1!
    -- Choose ε > 0 small enough that (1 - ε)^{q'} + 2 * (1/√3 - ε)^{q'} > 1 + δ (using continuity at ε = 0)!
    have hlim_gt1 : 1 < (1 : ℝ) ^ q' + 2 * (1 / Real.sqrt 3 : ℝ) ^ q' := by
      rw [Real.one_rpow]
      have hpos : 0 < (1 / Real.sqrt 3 : ℝ) ^ q' := Real.rpow_pos_of_pos (by positivity) q'
      linarith
    let Φ : ℝ → ℝ := fun ε => (1 - ε) ^ q' + 2 * (1 / Real.sqrt 3 - ε) ^ q'
    have hΦ_cont : ContinuousAt Φ 0 := by
      have hc1 : ContinuousAt (fun ε : ℝ => (1 - ε) ^ q') 0 :=
        ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num)))
      have hc2 : ContinuousAt (fun ε : ℝ => (1 / Real.sqrt 3 - ε) ^ q') 0 :=
        ((continuousAt_const.sub continuousAt_id).rpow_const
          (Or.inl (ne_of_gt (by rw [sub_zero]; positivity : (0 : ℝ) < 1 / Real.sqrt 3 - 0))))
      exact hc1.add (continuousAt_const.mul hc2)
    have hΦ0 : 1 < Φ 0 := by dsimp only [Φ]; simpa using hlim_gt1
    have hnhds : {ε : ℝ | 1 < Φ ε} ∈ nhds (0 : ℝ) :=
      hΦ_cont.eventually (lt_mem_nhds hΦ0)
    rcases Metric.mem_nhds_iff.mp hnhds with ⟨δ, hδ_pos, hball⟩
    -- Pick K ≥ 1 with 2 * (1/2)^K < min δ (1 / 4) (so 1 - ε > 0, 1/√3 - ε > 0, and Φ(ε) > 1!)
    have h_arch : ∃ K : ℕ, 1 ≤ K ∧ 2 * (1 / 2 : ℝ) ^ K < min δ (1 / 4 : ℝ) := by
      have hmin_pos : 0 < min δ (1 / 4 : ℝ) := lt_min hδ_pos (by norm_num)
      obtain ⟨K, hK⟩ := exists_nat_gt (2 / min δ (1 / 4 : ℝ))
      refine ⟨K + 1, by omega, ?_⟩
      have hpow_ge : ((K + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (K + 1) := by
        have hnat : K + 1 < 2 ^ (K + 1) := Nat.lt_two_pow_self
        exact_mod_cast hnat
      have hK_pos : 0 < ((K + 1 : ℕ) : ℝ) := by positivity
      have h1 : 2 / min δ (1 / 4 : ℝ) < (2 : ℝ) ^ (K + 1) := by
        have : (K : ℝ) < ((K + 1 : ℕ) : ℝ) := by push_cast; linarith
        linarith
      have h2 := (div_lt_iff₀ hmin_pos).mp h1
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) (K + 1))]
      linarith
    rcases h_arch with ⟨K, hK1, hK_small⟩
    set ε := 2 * (1 / 2 : ℝ) ^ K
    have hε_pos : 0 < ε := by dsimp only [ε]; positivity
    have hε_lt_δ : ε < δ := lt_of_lt_of_le hK_small (min_le_left _ _)
    have hε_lt_q : ε < 1 / 4 := lt_of_lt_of_le hK_small (min_le_right _ _)
    have hΦε_gt1 : 1 < Φ ε := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact hε_lt_δ
    -- Now pick N₀ ≥ 2 large enough that (L - (K - 1)) / L * Φ(ε) > 1, i.e. (K - 1) * Φ(ε) < (Φ(ε) - 1) * L!
    obtain ⟨M0, hM0⟩ := exists_nat_gt ((K : ℝ) * Φ ε / (Φ ε - 1))
    refine ⟨M0 + 2, ?_⟩
    intro N hN v_min
    have hN1 : 1 ≤ N := by omega
    let L := 2 * 3 ^ (N - 1)
    have hL_gt : (K : ℝ) * Φ ε / (Φ ε - 1) < (L : ℝ) := by
      have hpow_ge : N - 1 < 3 ^ (N - 1) := lt_trans Nat.lt_two_pow_self
        (Nat.pow_lt_pow_left (by decide : 2 < 3) (by omega))
      have hM0_lt_L : M0 < L := by dsimp only [L]; omega
      exact lt_trans hM0 (by exact_mod_cast hM0_lt_L)
    have hK_lt_L : K < L := by
      have h1 : (K : ℝ) < (K : ℝ) * Φ ε / (Φ ε - 1) := by
        rw [lt_div_iff₀ (by linarith)]
        nlinarith [show (0 : ℝ) < (K : ℝ) by positivity]
      have h2 : (K : ℝ) < (L : ℝ) := lt_trans h1 hL_gt
      exact_mod_cast h2
    rcases barrier31_witness_pointwise_bounds N hN1 v_min with ⟨f, hf_sh, hnorm, hpts⟩
    have hnorm_in : ∑ m : ZMod (3 ^ N), ‖dft3 N f m‖ ^ q' = (L : ℝ) := by
      have hterm : ∀ m : ZMod (3 ^ N), ‖dft3 N f m‖ ^ q' = if m.val % 3 ≠ 0 then 1 else 0 := by
        intro m; rw [hnorm m]
        by_cases hm : m.val % 3 = 0
        · simp [hm, Real.zero_rpow (ne_of_gt hq'_pos)]
        · simp [hm]
      simp_rw [hterm, Finset.sum_boole]
      exact_mod_cast card_zmod_not_dvd_three N hN1
    have hpos_in : 0 < ∑ m : ZMod (3 ^ N), ‖dft3 N f m‖ ^ q' := by
      rw [hnorm_in]; dsimp only [L]; positivity
    let emb : Fin L × Fin 3 → ZMod (3 ^ (N + 1)) := fun p =>
      (2 : ZMod (3 ^ (N + 1))) ^ v_min * inv2Z (N + 1) ^ p.1.val +
        ((p.2.val * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))
    have hsum_ge_img : ∑ r : Fin L,
        (‖dft3 (N + 1) (syrStepLC v_min N f) (emb (r, 0))‖ ^ q' +
         ‖dft3 (N + 1) (syrStepLC v_min N f) (emb (r, 1))‖ ^ q' +
         ‖dft3 (N + 1) (syrStepLC v_min N f) (emb (r, 2))‖ ^ q') ≤
        ∑ k : ZMod (3 ^ (N + 1)), ‖dft3 (N + 1) (syrStepLC v_min N f) k‖ ^ q' := by
      have h1 : ∑ r : Fin L,
          (‖dft3 (N + 1) (syrStepLC v_min N f) (emb (r, 0))‖ ^ q' +
           ‖dft3 (N + 1) (syrStepLC v_min N f) (emb (r, 1))‖ ^ q' +
           ‖dft3 (N + 1) (syrStepLC v_min N f) (emb (r, 2))‖ ^ q') =
          ∑ p : Fin L × Fin 3, ‖dft3 (N + 1) (syrStepLC v_min N f) (emb p)‖ ^ q' := by
        rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro r _; rw [Fin.sum_univ_three]
      have hinj : Set.InjOn emb ↑(Finset.univ : Finset (Fin L × Fin 3)) :=
        fun p₁ _ p₂ _ h => freq_lift_inj N hN1 v_min h
      rw [h1, ← Finset.sum_image (f := fun k => ‖dft3 (N + 1) (syrStepLC v_min N f) k‖ ^ q') hinj]
      exact Finset.sum_le_univ_sum_of_nonneg fun k => Real.rpow_nonneg (norm_nonneg _) q'
    let bulk := Finset.univ.filter (fun r : Fin L => K ≤ L - r.val)
    have hbulk_card : bulk.card = L - (K - 1) := by
      have hbij : bulk.card = (Finset.range (L - (K - 1))).card := by
        refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
        · intro r hr; have := (Finset.mem_filter.mp hr).2; exact Finset.mem_range.mpr (by omega)
        · intro r₁ _ r₂ _ h; exact Fin.ext h
        · intro m hm; have := Finset.mem_range.mp hm
          exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩
      rw [hbij, Finset.card_range]
    have h1me_nn : 0 ≤ 1 - ε := by linarith
    have hs3me_nn : 0 ≤ 1 / Real.sqrt 3 - ε := by
      have hsqrt : Real.sqrt 3 < 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have h13 : (1 / 2 : ℝ) < 1 / Real.sqrt 3 := by
        rw [div_lt_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]; linarith
      linarith
    have hbulk_lb : ∀ r ∈ bulk,
        Φ ε ≤
          ‖dft3 (N + 1) (syrStepLC v_min N f) (emb (r, 0))‖ ^ q' +
          ‖dft3 (N + 1) (syrStepLC v_min N f) (emb (r, 1))‖ ^ q' +
          ‖dft3 (N + 1) (syrStepLC v_min N f) (emb (r, 2))‖ ^ q' := by
      intro r hr
      have hdK : K ≤ L - r.val := (Finset.mem_filter.mp hr).2
      have hpow_le : 2 * (1 / 2 : ℝ) ^ (L - r.val) ≤ ε := by
        dsimp only [ε]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hdK) (by norm_num)
      have hp := hpts r
      have h0 : 1 - ε ≤ ‖dft3 (N + 1) (syrStepLC v_min N f) (emb (r, 0))‖ := by
        have h := hp.1; dsimp only [emb]; simp only [Fin.val_zero, zero_mul, Nat.cast_zero, add_zero]; linarith
      have h1 : 1 / Real.sqrt 3 - ε ≤ ‖dft3 (N + 1) (syrStepLC v_min N f) (emb (r, 1))‖ := by
        have h := hp.2 1 (Or.inl rfl); dsimp only [emb]; simp only [Fin.val_one]; linarith
      have h2 : 1 / Real.sqrt 3 - ε ≤ ‖dft3 (N + 1) (syrStepLC v_min N f) (emb (r, 2))‖ := by
        have h := hp.2 2 (Or.inr rfl); dsimp only [emb]; simp only [Fin.val_two]; linarith
      have hp0 := Real.rpow_le_rpow h1me_nn h0 hq'_pos.le
      have hp1 := Real.rpow_le_rpow hs3me_nn h1 hq'_pos.le
      have hp2 := Real.rpow_le_rpow hs3me_nn h2 hq'_pos.le
      dsimp only [Φ]; linarith
    have hsum_bulk : ((L - (K - 1) : ℕ) : ℝ) * Φ ε ≤
        ∑ k : ZMod (3 ^ (N + 1)), ‖dft3 (N + 1) (syrStepLC v_min N f) k‖ ^ q' := by
      calc
        ((L - (K - 1) : ℕ) : ℝ) * Φ ε = ∑ _r ∈ bulk, Φ ε := by
          rw [Finset.sum_const, hbulk_card, nsmul_eq_mul]
        _ ≤ ∑ r ∈ bulk, (‖dft3 (N + 1) (syrStepLC v_min N f) (emb (r, 0))‖ ^ q' +
              ‖dft3 (N + 1) (syrStepLC v_min N f) (emb (r, 1))‖ ^ q' +
              ‖dft3 (N + 1) (syrStepLC v_min N f) (emb (r, 2))‖ ^ q') :=
            Finset.sum_le_sum hbulk_lb
        _ ≤ ∑ r : Fin L, (‖dft3 (N + 1) (syrStepLC v_min N f) (emb (r, 0))‖ ^ q' +
              ‖dft3 (N + 1) (syrStepLC v_min N f) (emb (r, 1))‖ ^ q' +
              ‖dft3 (N + 1) (syrStepLC v_min N f) (emb (r, 2))‖ ^ q') :=
            Finset.sum_le_univ_sum_of_nonneg fun r => by
              have h0 := Real.rpow_nonneg (norm_nonneg (dft3 (N + 1) (syrStepLC v_min N f) (emb (r, 0)))) q'
              have h1 := Real.rpow_nonneg (norm_nonneg (dft3 (N + 1) (syrStepLC v_min N f) (emb (r, 1)))) q'
              have h2 := Real.rpow_nonneg (norm_nonneg (dft3 (N + 1) (syrStepLC v_min N f) (emb (r, 2)))) q'
              linarith
        _ ≤ _ := hsum_ge_img
    refine ⟨f, hf_sh, hpos_in, ?_⟩
    rw [hnorm_in]
    have hL_ge : (L : ℝ) - (K : ℝ) ≤ ((L - (K - 1) : ℕ) : ℝ) := by
      have : L - K ≤ L - (K - 1) := by omega
      have hsub : ((L - K : ℕ) : ℝ) = (L : ℝ) - (K : ℝ) := Nat.cast_sub (by omega)
      have hle : ((L - K : ℕ) : ℝ) ≤ ((L - (K - 1) : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hmul := (div_lt_iff₀ (by linarith : (0 : ℝ) < Φ ε - 1)).mp hL_gt
    nlinarith

/-!
## Section 4: `[LI1A]` + `[LI1B]` Universal All-`α ≠ 0` Exponential Formal Barrier #33
## & Exact Cramér Phase-Wall Multiplier Dichotomy
-/

/-- Normalized circular Lee distance `|k|_N / 3^N = min(k.val, 3^N - k.val) / 3^N` on `ZMod (3 ^ N)`. -/
noncomputable def leeDist (N : ℕ) (k : ZMod (3 ^ N)) : ℝ :=
  ((min k.val (3 ^ N - k.val) : ℕ) : ℝ) / (3 ^ N : ℝ)

/-- Exact non-wrapping Cramér phase-wall multiplier
`g(α; v_min) := ∑_{s ≥ 0} 2^{-(s + 1)} (3 / 2^{v_min + s})^α = (3 / 2^{v_min})^α / (2 - 2^{-α})`. -/
noncomputable def cramerPhaseWallG (v_min : ℕ) (α : ℝ) : ℝ :=
  (3 / (2 : ℝ) ^ v_min) ^ α / (2 - (2 : ℝ) ^ (-α))

/-- Helper: single-mode shell spectrum `δ_{m_0}` (`3 ∤ m_0`) evaluation of `dft3 (N+1) (ℒ_{v_min} f) k`
when `k * inv2^{v_min + s_0} ≡ m_0 (mod 3^N)` at an explicit step `s_0 < 2 * 3^{N - 1}`! -/
private lemma single_mode_dft3_syrStepLC_lower (v_min N : ℕ) (hN : 2 ≤ N)
    (m0 : ZMod (3 ^ N)) (hm0 : m0.val % 3 ≠ 0) (k : ZMod (3 ^ (N + 1)))
    (s0 : ℕ) (hs0 : s0 < 2 * 3 ^ (N - 1))
    (hhit : (((k * inv2Z (N + 1) ^ (v_min + s0)).val : ℕ) : ZMod (3 ^ N)) = m0) :
    let f : ZMod (3 ^ N) → ℂ := idft3 N (fun m => if m = m0 then 1 else 0)
    isShellZeroC N f ∧
    (∀ m : ZMod (3 ^ N), dft3 N f m = if m = m0 then 1 else 0) ∧
    (1 / 2 : ℝ) ^ (s0 + 1) - (1 / 2 : ℝ) ^ (2 * 3 ^ (N - 1)) ≤
      ‖dft3 (N + 1) (syrStepLC v_min N f) k‖ := by
  intro f
  have hN1 : 1 ≤ N := by omega
  have hdft : ∀ m : ZMod (3 ^ N), dft3 N f m = if m = m0 then 1 else 0 :=
    fun m => dft3_idft3 N _ m
  have hf_sh : isShellZeroC N f := by
    rw [isShellZeroC_iff_dft3_div_three N hN1]
    intro m hm; rw [hdft m]
    have hne : m ≠ m0 := fun h => hm0 (h ▸ hm)
    simp [hne]
  refine ⟨hf_sh, hdft, ?_⟩
  let L := 2 * 3 ^ (N - 1)
  have hL_le : L ≤ 2 * 3 ^ N := by
    dsimp only [L]
    conv_rhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
    omega
  rw [dft3_syrStepLC_exact, norm_mul, norm_inv]
  have h1m4 : ‖(1 - (1 / 4 : ℂ) ^ (3 ^ N))‖ = 1 - (1 / 4 : ℝ) ^ (3 ^ N) := by
    have hcast : (1 - (1 / 4 : ℂ) ^ (3 ^ N)) = ((1 - (1 / 4 : ℝ) ^ (3 ^ N) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos]
    have : (1 / 4 : ℝ) ^ (3 ^ N) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt (three_pow_pos N))
    linarith
  have h1m4_pos : 0 < 1 - (1 / 4 : ℝ) ^ (3 ^ N) := by
    have : (1 / 4 : ℝ) ^ (3 ^ N) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt (three_pow_pos N))
    linarith
  have hinv_ge1 : (1 : ℝ) ≤ (1 - (1 / 4 : ℝ) ^ (3 ^ N))⁻¹ := by
    refine (one_le_inv₀ h1m4_pos).mpr ?_
    have : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (3 ^ N) := by positivity
    linarith
  -- Split range (2 * 3^N) = range L ∪ Ico L (2 * 3^N); on range L ONLY s = s0 hits m0!
  rw [← Finset.sum_range_add_sum_Ico _ hL_le]
  have huniq_hit : ∀ s ∈ Finset.range L, s ≠ s0 →
      (((k * inv2Z (N + 1) ^ (v_min + s)).val : ℕ) : ZMod (3 ^ N)) ≠ m0 := by
    intro s hs hne heq
    have hs_lt : s < L := Finset.mem_range.mp hs
    have hcast : ∀ z : ZMod (3 ^ (N + 1)),
        ((z.val : ℕ) : ZMod (3 ^ N)) =
          ZMod.castHom (by rw [pow_succ]; exact dvd_mul_right _ _) (ZMod (3 ^ N)) z := by
      intro z; conv_rhs => rw [← ZMod.natCast_zmod_val z]; rw [map_natCast]
    have hinv_c : ZMod.castHom (by rw [pow_succ]; exact dvd_mul_right _ _) (ZMod (3 ^ N)) (inv2Z (N + 1)) =
        inv2Z N := by rw [← hcast, zmod_cast_inv2Z]
    have h1 : (((k.val : ℕ) : ZMod (3 ^ N))) * inv2Z N ^ (v_min + s) = m0 := by
      have := heq; rw [hcast, map_mul, map_pow, ← hcast k, hinv_c] at this
      exact this
    have h2 : (((k.val : ℕ) : ZMod (3 ^ N))) * inv2Z N ^ (v_min + s0) = m0 := by
      have := hhit; rw [hcast, map_mul, map_pow, ← hcast k, hinv_c] at this
      exact this
    -- Since m0 is a unit mod 3^N (3 ∤ m0), k mod 3^N is also a unit mod 3^N!
    have hk_unit : IsUnit (((k.val : ℕ) : ZMod (3 ^ N))) := by
      have hm_unit : IsUnit m0 := by
        have hcop : Nat.Coprime m0.val (3 ^ N) := by
          have : Nat.Coprime m0.val 3 := by
            rw [Nat.coprime_comm]; exact Nat.prime_three.coprime_iff_not_dvd.mpr
              (fun hd => hm0 (Nat.mod_eq_zero_of_dvd hd))
          exact this.pow_right N
        have := (ZMod.isUnit_iff_coprime m0.val (3 ^ N)).mpr hcop
        rwa [ZMod.natCast_zmod_val] at this
      rw [← h2] at hm_unit
      exact isUnit_of_mul_isUnit_left hm_unit
    have hpow_eq : inv2Z N ^ (v_min + s) = inv2Z N ^ (v_min + s0) := by
      have h3 := congrArg (fun z => hk_unit.unit.inv * z) (h1.trans h2.symm)
      have hcan : hk_unit.unit.inv * (((k.val : ℕ) : ZMod (3 ^ N))) = 1 := by
        have h := hk_unit.unit.inv_val; rwa [hk_unit.unit_spec] at h
      rwa [← mul_assoc, ← mul_assoc, hcan, one_mul, one_mul] at h3
    have hpow_s : inv2Z N ^ s = inv2Z N ^ s0 := by
      have h3 := congrArg (fun z => (2 : ZMod (3 ^ N)) ^ v_min * z) hpow_eq
      have hcan : (2 : ZMod (3 ^ N)) ^ v_min * inv2Z N ^ v_min = 1 := by
        rw [← mul_pow, two_mul_inv2Z, one_pow]
      rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc, hcan, one_mul, one_mul] at h3
      exact h3
    exact hne (inv2Z_pow_inj N hN1 hs_lt hs0 hpow_s)
  have hhead : ∑ s ∈ Finset.range L,
      (1 / 2 : ℂ) ^ (s + 1) * char3 (N + 1) (-(k * inv2Z (N + 1) ^ (v_min + s))) *
        dft3 N f ((((k * inv2Z (N + 1) ^ (v_min + s)).val : ℕ) : ZMod (3 ^ N))) =
      (1 / 2 : ℂ) ^ (s0 + 1) * char3 (N + 1) (-(k * inv2Z (N + 1) ^ (v_min + s0))) := by
    rw [Finset.sum_eq_single s0]
    · rw [hdft, hhit]; simp
    · intro s hs hne; rw [hdft]; simp only [huniq_hit s hs hne, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr hs0) h
  have hhead_norm : ‖(1 / 2 : ℂ) ^ (s0 + 1) * char3 (N + 1) (-(k * inv2Z (N + 1) ^ (v_min + s0)))‖ =
      (1 / 2 : ℝ) ^ (s0 + 1) := by
    rw [norm_mul, norm_pow, norm_char3, mul_one]; norm_num
  have htail_le : ‖∑ s ∈ Finset.Ico L (2 * 3 ^ N),
      (1 / 2 : ℂ) ^ (s + 1) * char3 (N + 1) (-(k * inv2Z (N + 1) ^ (v_min + s))) *
        dft3 N f ((((k * inv2Z (N + 1) ^ (v_min + s)).val : ℕ) : ZMod (3 ^ N)))‖ ≤ (1 / 2 : ℝ) ^ L := by
    calc
      ‖∑ s ∈ Finset.Ico L (2 * 3 ^ N), _‖
          ≤ ∑ s ∈ Finset.Ico L (2 * 3 ^ N),
              ‖(1 / 2 : ℂ) ^ (s + 1) * char3 (N + 1) (-(k * inv2Z (N + 1) ^ (v_min + s))) *
                dft3 N f ((((k * inv2Z (N + 1) ^ (v_min + s)).val : ℕ) : ZMod (3 ^ N)))‖ :=
            norm_sum_le _ _
      _ ≤ ∑ s ∈ Finset.Ico L (2 * 3 ^ N), (1 / 2 : ℝ) ^ (s + 1) := by
            apply Finset.sum_le_sum; intro s _
            rw [norm_mul, norm_mul, norm_pow, norm_char3, mul_one, hdft]
            have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
            rw [hhalf]; split_ifs <;> simp
      _ ≤ (1 / 2 : ℝ) ^ L := by
            have hsp := (Finset.sum_range_add_sum_Ico (fun s => (1 / 2 : ℝ) ^ (s + 1)) hL_le).symm
            have hgeom : ∀ n : ℕ, ∑ s ∈ Finset.range n, (1 / 2 : ℝ) ^ (s + 1) = 1 - (1 / 2 : ℝ) ^ n := by
              intro n
              have h1 : ∑ s ∈ Finset.range n, (1 / 2 : ℝ) ^ (s + 1) =
                  (1 / 2 : ℝ) * ∑ s ∈ Finset.range n, (1 / 2 : ℝ) ^ s := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; rw [pow_succ']
              rw [h1]; linarith [geom_sum_mul (1 / 2 : ℝ) n]
            rw [hgeom, hgeom] at hsp
            have : 0 ≤ (1 / 2 : ℝ) ^ (2 * 3 ^ N) := by positivity
            linarith
  rw [hhead, h1m4]
  have htri := norm_sub_norm_le
    ((1 / 2 : ℂ) ^ (s0 + 1) * char3 (N + 1) (-(k * inv2Z (N + 1) ^ (v_min + s0))))
    (-(∑ s ∈ Finset.Ico L (2 * 3 ^ N),
      (1 / 2 : ℂ) ^ (s + 1) * char3 (N + 1) (-(k * inv2Z (N + 1) ^ (v_min + s))) *
        dft3 N f ((((k * inv2Z (N + 1) ^ (v_min + s)).val : ℕ) : ZMod (3 ^ N)))))
  rw [sub_neg_eq_add, norm_neg, hhead_norm] at htri
  have hnn := norm_nonneg ((1 / 2 : ℂ) ^ (s0 + 1) * char3 (N + 1) (-(k * inv2Z (N + 1) ^ (v_min + s0))) +
    ∑ s ∈ Finset.Ico L (2 * 3 ^ N),
      (1 / 2 : ℂ) ^ (s + 1) * char3 (N + 1) (-(k * inv2Z (N + 1) ^ (v_min + s))) *
        dft3 N f ((((k * inv2Z (N + 1) ^ (v_min + s)).val : ℕ) : ZMod (3 ^ N))))
  nlinarith

/-- **Theorem 4.1 (`[LI1A]` + `[LI1B]` — Universal Formal Barrier #33 & Cramér Phase-Wall Dichotomy)**:
1. **Barrier #33A (`α > 0`, ALL `v_min`, ALL `B : ℝ`)**: Single-mode wrap-around `(3^N + 1)/2 → 2^{v_min}`
   blows up the `w_α`-weighted `ℓ^∞`-shell operator norm exponentially (`Ω(3^{α N}) → +∞`);
2. **Barrier #33B (`α < 0`, ALL `v_min`, ALL `B : ℝ`)**: Reverse wrap-around `1 → 2^{v_min} + 3^N`
   blows up the `w_α`-weighted `ℓ^∞`-shell operator norm exponentially (`Ω(3^{|α| N}) → +∞`);
3. **Exact Non-Wrapping Cramér Phase-Wall Multiplier `g(α; v_min) = (3 / 2^{v_min})^α / (2 - 2^{-α})`**:
   - Exact finite geometric identity `∀ v_min, K, α > 0`;
   - **`SHIFT` (`v_min = 0`)**: `1 < g(α; 0)` for ALL `α > 0` (`> 133/100` at `α = 1/2`);
   - **`TRUE` (`v_min = 1`)**: `g(α; 1) < 1` for ALL `α ∈ (0, 1)`, `= 1` at `α = 1`, `> 1` for `α > 1` (`< 95/100` at `α = 1/2`);
   - **`V ≥ 2` (`v_min ≥ 2`)**: `g(α; v_min) < 1` for ALL `α > 0` (`< 67/100` at `v_min = 2, α = 1/2`);
   - **Cramér Mean-Drift Wall**: `(0 + 1 : ℝ) < Real.log 3 / Real.log 2 ∧ Real.log 3 / Real.log 2 < (1 + 1 : ℝ)`! -/
theorem formal_barrier_thirty_three_weighted_fourier_wraparound_blowup_and_cramer_phase_wall :
    -- (1) Barrier #33A: Exponential weighted ℓ^∞ blowup for EVERY α > 0, EVERY v_min, EVERY bound B!
    (∀ {α : ℝ}, 0 < α → ∀ (v_min : ℕ) (B : ℝ),
      ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N →
        ∃ f : ZMod (3 ^ N) → ℂ, isShellZeroC N f ∧
          (∀ m : ZMod (3 ^ N), m.val % 3 ≠ 0 → ‖dft3 N f m‖ ≤ leeDist N m ^ α) ∧
          ∃ k : ZMod (3 ^ (N + 1)), k.val % 3 ≠ 0 ∧
            B * leeDist (N + 1) k ^ α < ‖dft3 (N + 1) (syrStepLC v_min N f) k‖) ∧
    -- (2) Barrier #33B: Exponential weighted ℓ^∞ blowup for EVERY α < 0, EVERY v_min, EVERY bound B!
    (∀ {α : ℝ}, α < 0 → ∀ (v_min : ℕ) (B : ℝ),
      ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N →
        ∃ f : ZMod (3 ^ N) → ℂ, isShellZeroC N f ∧
          (∀ m : ZMod (3 ^ N), m.val % 3 ≠ 0 → ‖dft3 N f m‖ ≤ leeDist N m ^ α) ∧
          ∃ k : ZMod (3 ^ (N + 1)), k.val % 3 ≠ 0 ∧
            B * leeDist (N + 1) k ^ α < ‖dft3 (N + 1) (syrStepLC v_min N f) k‖) ∧
    -- (3) Exact non-wrapping Cramér phase-wall multiplier finite-sum identity & 3-way dichotomy!
    ((∀ (v_min K : ℕ) {α : ℝ}, 0 < α →
        ∑ s ∈ Finset.range K, (1 / 2 : ℝ) ^ (s + 1) * (3 / (2 : ℝ) ^ (v_min + s)) ^ α =
          cramerPhaseWallG v_min α * (1 - ((2 : ℝ) ^ (-(1 + α))) ^ K)) ∧
     (∀ {α : ℝ}, 0 < α → 1 < cramerPhaseWallG 0 α) ∧
     (133 / 100 < cramerPhaseWallG 0 (1 / 2)) ∧
     (∀ {α : ℝ}, 0 < α → α < 1 → cramerPhaseWallG 1 α < 1) ∧
     (cramerPhaseWallG 1 1 = 1) ∧
     (∀ {α : ℝ}, 1 < α → 1 < cramerPhaseWallG 1 α) ∧
     (cramerPhaseWallG 1 (1 / 2) < 95 / 100) ∧
     (∀ (v_min : ℕ), 2 ≤ v_min → ∀ {α : ℝ}, 0 < α → cramerPhaseWallG v_min α < 1) ∧
     (cramerPhaseWallG 2 (1 / 2) < 67 / 100) ∧
     ((1 : ℝ) < Real.log 3 / Real.log 2 ∧ Real.log 3 / Real.log 2 < (2 : ℝ))) := by
  have harch3 : ∀ (R : ℝ), ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → R < (3 : ℝ) ^ N := by
    intro R
    obtain ⟨n, hn⟩ := exists_nat_gt R
    refine ⟨max n 1, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_max_right n 1) hN
    have h1 : N < 3 ^ N := lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_left (by decide : 2 < 3) (by omega))
    have h2 : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left n 1) hN
    have h3 : (N : ℝ) < (3 : ℝ) ^ N := by exact_mod_cast h1
    linarith
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Barrier #33A: α > 0, m0 = inv2Z N = (3^N + 1)/2, k = 2^{v_min}!
    intro α hα v_min B
    let C : ℝ := max 1 (16 / 3 * max B 1)
    have hC_pos : 0 < C := by dsimp only [C]; positivity
    obtain ⟨N₁, hN₁⟩ := harch3 (2 * (2 : ℝ) ^ v_min * C ^ (1 / α))
    obtain ⟨N₂, hN₂⟩ := harch3 ((4 : ℝ) * (2 : ℝ) ^ v_min)
    refine ⟨max 2 (max N₁ N₂), ?_⟩
    intro N hN
    have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
    have hN_1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    have hN_2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
    -- m0 = inv2Z N has m0.val = (3^N + 1) / 2, so leeDist N m0 = (3^N - 1) / (2 * 3^N) ≥ 1/3!
    let m0 : ZMod (3 ^ N) := inv2Z N
    have hm0_val : m0.val = (3 ^ N + 1) / 2 := by
      have hodd : 3 ^ N % 2 = 1 := by rw [Nat.pow_mod]; simp
      have h2m : 2 * ((3 ^ N + 1) / 2) = 3 ^ N + 1 := by omega
      have heq : m0 = (((3 ^ N + 1) / 2 : ℕ) : ZMod (3 ^ N)) := by
        have h1 : (2 : ZMod (3 ^ N)) * (((3 ^ N + 1) / 2 : ℕ) : ZMod (3 ^ N)) = 1 := by
          have hmul : (2 : ZMod (3 ^ N)) * (((3 ^ N + 1) / 2 : ℕ) : ZMod (3 ^ N)) =
              ((2 * ((3 ^ N + 1) / 2) : ℕ) : ZMod (3 ^ N)) := by push_cast; rfl
          rw [hmul, h2m, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
        calc
          m0 = m0 * ((2 : ZMod (3 ^ N)) * (((3 ^ N + 1) / 2 : ℕ) : ZMod (3 ^ N))) := by rw [h1, mul_one]
          _ = (inv2Z N * 2) * (((3 ^ N + 1) / 2 : ℕ) : ZMod (3 ^ N)) := by dsimp only [m0]; ring
          _ = (((3 ^ N + 1) / 2 : ℕ) : ZMod (3 ^ N)) := by rw [inv2Z_mul_two, one_mul]
      have hlt : (3 ^ N + 1) / 2 < 3 ^ N := by
        have : 9 ≤ 3 ^ N := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) hN2
        omega
      rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    have hm0_ne0 : m0.val % 3 ≠ 0 := by
      rw [hm0_val]
      have hodd : 3 ^ N % 2 = 1 := by rw [Nat.pow_mod]; simp
      have h3 : 3 ∣ 3 ^ N := dvd_pow_self 3 (by omega)
      omega
    have hlee_m0 : (1 / 3 : ℝ) ≤ leeDist N m0 := by
      unfold leeDist; rw [hm0_val]
      have hodd : 3 ^ N % 2 = 1 := by rw [Nat.pow_mod]; simp
      have h9 : 9 ≤ 3 ^ N := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) hN2
      have hmin : min ((3 ^ N + 1) / 2) (3 ^ N - (3 ^ N + 1) / 2) = (3 ^ N - 1) / 2 := by omega
      rw [hmin]
      have hpos3 : (0 : ℝ) < (3 ^ N : ℝ) := by positivity
      rw [le_div_iff₀ hpos3]
      have hnat : 3 ^ N ≤ 3 * ((3 ^ N - 1) / 2) := by omega
      have hreal : (3 ^ N : ℝ) ≤ 3 * (((3 ^ N - 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    let k0 : ZMod (3 ^ (N + 1)) := (2 : ZMod (3 ^ (N + 1))) ^ v_min
    have h2v_lt : 2 ^ v_min * 2 < 3 ^ (N + 1) := by
      have h1 := hN₂ N hN_2
      have h2 : (4 : ℝ) * (2 : ℝ) ^ v_min < (3 : ℝ) ^ N := h1
      have h3 : 4 * 2 ^ v_min < 3 ^ N := by exact_mod_cast h2
      rw [pow_succ']; omega
    have hk0_val : k0.val = 2 ^ v_min := by
      dsimp only [k0]
      have : (2 : ZMod (3 ^ (N + 1))) ^ v_min = ((2 ^ v_min : ℕ) : ZMod (3 ^ (N + 1))) := by push_cast; rfl
      rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hk0_ne0 : k0.val % 3 ≠ 0 := by
      rw [hk0_val]; intro h0
      have : 3 ∣ 2 ^ v_min := Nat.dvd_of_mod_eq_zero h0
      have : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow this
      omega
    have hlee_k0 : leeDist (N + 1) k0 = (2 : ℝ) ^ v_min / (3 ^ (N + 1) : ℝ) := by
      unfold leeDist; rw [hk0_val, min_eq_left (by omega)]; push_cast; rfl
    have hhit : (((k0 * inv2Z (N + 1) ^ (v_min + 1)).val : ℕ) : ZMod (3 ^ N)) = m0 := by
      dsimp only [k0, m0]
      rw [pow_succ (inv2Z (N + 1)) v_min, ← mul_assoc, ← mul_pow, two_mul_inv2Z, one_pow, one_mul, zmod_cast_inv2Z]
    have hs0_lt : 1 < 2 * 3 ^ (N - 1) := by have := three_pow_pos (N - 1); omega
    let f0 : ZMod (3 ^ N) → ℂ := idft3 N (fun m => if m = m0 then 1 else 0)
    rcases single_mode_dft3_syrStepLC_lower v_min N hN2 m0 hm0_ne0 k0 1 hs0_lt hhit with
      ⟨hf0_sh, hf0_dft, hf0_lb⟩
    -- Scale f = (leeDist N m0 ^ α : ℂ) • f0 so ‖dft3 N f m‖ ≤ leeDist N m ^ α for ALL m!
    let cR : ℝ := leeDist N m0 ^ α
    have hcR_pos : 0 < cR := Real.rpow_pos_of_pos (by linarith) α
    let f : ZMod (3 ^ N) → ℂ := fun x => (cR : ℂ) * f0 x
    have hf_sh : isShellZeroC N f := by
      intro z; dsimp only [f]; rw [← mul_add, ← mul_add, hf0_sh z, mul_zero]
    have hdft_scale : ∀ (M : ℕ) (h : ZMod (3 ^ M) → ℂ) (a : ℂ) (k : ZMod (3 ^ M)),
        dft3 M (fun x => a * h x) k = a * dft3 M h k := by
      intro M h a k; unfold dft3
      have : ∑ x : ZMod (3 ^ M), a * h x * char3 M (-(k * x)) =
          a * ∑ x : ZMod (3 ^ M), h x * char3 M (-(k * x)) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
      rw [this]; ring
    have hsyr_scale : syrStepLC v_min N f = fun y => (cR : ℂ) * syrStepLC v_min N f0 y := by
      funext y; unfold syrStepLC liftEC resolventFC
      have hres : ∀ x : ZMod (3 ^ N),
          (1 - (1 / 4 : ℂ) ^ (3 ^ N))⁻¹ * ∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℂ) ^ r * f ((t4Map N)^[r] x) =
            (cR : ℂ) * ((1 - (1 / 4 : ℂ) ^ (3 ^ N))⁻¹ *
              ∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℂ) ^ r * f0 ((t4Map N)^[r] x)) := by
        intro x; dsimp only [f]
        have : ∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℂ) ^ r * ((cR : ℂ) * f0 ((t4Map N)^[r] x)) =
            (cR : ℂ) * ∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℂ) ^ r * f0 ((t4Map N)^[r] x) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
        rw [this]; ring
      simp_rw [hres]
      split_ifs <;> ring
    refine ⟨f, hf_sh, ?_, k0, hk0_ne0, ?_⟩
    · intro m _
      rw [hdft_scale N f0 (cR : ℂ) m, hf0_dft m, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hcR_pos]
      split_ifs with hm
      · subst hm; simp [cR]
      · simp only [norm_zero, mul_zero]
        exact Real.rpow_nonneg (by unfold leeDist; positivity) α
    · rw [hsyr_scale, hdft_scale (N + 1) (syrStepLC v_min N f0) (cR : ℂ) k0, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcR_pos]
      have hL_ge6 : 6 ≤ 2 * 3 ^ (N - 1) := by
        have : 3 ^ 1 ≤ 3 ^ (N - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hlb316 : (3 / 16 : ℝ) ≤ ‖dft3 (N + 1) (syrStepLC v_min N f0) k0‖ := by
        have hpow6 : (1 / 2 : ℝ) ^ (2 * 3 ^ (N - 1)) ≤ (1 / 2 : ℝ) ^ (6 : ℕ) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hL_ge6
        linarith [show (1 / 2 : ℝ) ^ (1 + 1) - (1 / 2 : ℝ) ^ (6 : ℕ) = 15 / 64 by norm_num]
      -- Ratio leeDist N m0 / leeDist (N+1) k0 ≥ (1/3) / (2^{v_min} / 3^{N+1}) = 3^N / 2^{v_min} > 2 * C^{1/α} > C^{1/α}!
      have hrat_gt : C ^ (1 / α) < leeDist N m0 / leeDist (N + 1) k0 := by
        rw [hlee_k0]
        have h1 : (3 : ℝ) ^ N / (2 : ℝ) ^ v_min ≤ leeDist N m0 / ((2 : ℝ) ^ v_min / (3 ^ (N + 1) : ℝ)) := by
          have hSimpl : (1 / 3 : ℝ) / ((2 : ℝ) ^ v_min / (3 ^ (N + 1) : ℝ)) = (3 : ℝ) ^ N / (2 : ℝ) ^ v_min := by
            rw [pow_succ']; field_simp [show (2 : ℝ) ^ v_min ≠ 0 by positivity, show (3 : ℝ) ^ N ≠ 0 by positivity]
          rw [← hSimpl]
          exact div_le_div_of_nonneg_right hlee_m0 (by positivity)
        have h2 := hN₁ N hN_1
        have h3 : C ^ (1 / α) < (3 : ℝ) ^ N / (2 : ℝ) ^ v_min := by
          rw [lt_div_iff₀ (by positivity)]
          have : (0 : ℝ) < C ^ (1 / α) := Real.rpow_pos_of_pos hC_pos _
          nlinarith [show (0 : ℝ) < (2 : ℝ) ^ v_min by positivity]
        linarith
      have hpow_gt : C < (leeDist N m0 / leeDist (N + 1) k0) ^ α := by
        have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hC_pos.le _) hrat_gt hα
        rwa [← Real.rpow_mul hC_pos.le, one_div_mul_cancel (ne_of_gt hα), Real.rpow_one] at h1
      have hlee_k0_pos : 0 < leeDist (N + 1) k0 := by rw [hlee_k0]; positivity
      rw [Real.div_rpow (by linarith) hlee_k0_pos.le, lt_div_iff₀ (Real.rpow_pos_of_pos hlee_k0_pos α)] at hpow_gt
      have hB_le : B ≤ (3 / 16 : ℝ) * C := by
        have h1 : max B 1 ≤ (3 / 16 : ℝ) * C := by
          have : (16 / 3 : ℝ) * max B 1 ≤ C := le_max_right _ _
          linarith
        exact le_trans (le_max_left B 1) h1
      have hleek_pow_pos : 0 < leeDist (N + 1) k0 ^ α := Real.rpow_pos_of_pos hlee_k0_pos α
      dsimp only [cR]
      nlinarith
  · -- (2) Barrier #33B: α < 0 (write β = -α > 0), m0 = 1, k = 2^{v_min} + 3^N!
    intro α hα v_min B
    set β := -α
    have hβ : 0 < β := by dsimp only [β]; linarith
    let C : ℝ := max 1 (8 / 3 * max B 1)
    have hC_pos : 0 < C := by dsimp only [C]; positivity
    obtain ⟨N₁, hN₁⟩ := harch3 (3 * C ^ (1 / β))
    obtain ⟨N₂, hN₂⟩ := harch3 ((4 : ℝ) * (2 : ℝ) ^ v_min)
    refine ⟨max 2 (max N₁ N₂), ?_⟩
    intro N hN
    have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
    have hN_1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    have hN_2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
    let m0 : ZMod (3 ^ N) := 1
    have h9 : 9 ≤ 3 ^ N := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) hN2
    have hm0_val : m0.val = 1 := ZMod.val_one'' (by omega)
    have hm0_ne0 : m0.val % 3 ≠ 0 := by rw [hm0_val]; decide
    have hlee_m0 : leeDist N m0 = 1 / (3 ^ N : ℝ) := by
      unfold leeDist; rw [hm0_val, min_eq_left (by omega)]; norm_num
    let k0 : ZMod (3 ^ (N + 1)) := (2 : ZMod (3 ^ (N + 1))) ^ v_min + ((3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))
    have h2v_lt : 4 * 2 ^ v_min < 3 ^ N := by exact_mod_cast hN₂ N hN_2
    have hk0_val : k0.val = 2 ^ v_min + 3 ^ N := by
      dsimp only [k0]
      have : (2 : ZMod (3 ^ (N + 1))) ^ v_min + ((3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) =
          ((2 ^ v_min + 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) := by push_cast; rfl
      rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by rw [pow_succ']; omega)]
    have hk0_ne0 : k0.val % 3 ≠ 0 := by
      rw [hk0_val]
      have h3 : 3 ∣ 3 ^ N := dvd_pow_self 3 (by omega)
      intro h0
      have h3_sum : 3 ∣ 2 ^ v_min + 3 ^ N := Nat.dvd_of_mod_eq_zero h0
      have h3_2 : 3 ∣ 2 ^ v_min := (Nat.dvd_add_left h3).mp h3_sum
      have : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h3_2
      omega
    have hlee_k0 : (1 / 3 : ℝ) ≤ leeDist (N + 1) k0 := by
      unfold leeDist; rw [hk0_val]
      have hlt_half : 2 ^ v_min + 3 ^ N ≤ 3 ^ (N + 1) - (2 ^ v_min + 3 ^ N) := by rw [pow_succ']; omega
      rw [min_eq_left hlt_half]
      have hpos : (0 : ℝ) < (3 ^ (N + 1) : ℝ) := by positivity
      rw [le_div_iff₀ hpos, pow_succ']; push_cast
      have : (0 : ℝ) ≤ (2 : ℝ) ^ v_min := by positivity
      linarith
    have hhit : (((k0 * inv2Z (N + 1) ^ (v_min + 0)).val : ℕ) : ZMod (3 ^ N)) = m0 := by
      dsimp only [k0, m0]
      rw [add_zero, add_mul, ← mul_pow, two_mul_inv2Z, one_pow]
      have hcast : ∀ z : ZMod (3 ^ (N + 1)),
          ((z.val : ℕ) : ZMod (3 ^ N)) =
            ZMod.castHom (by rw [pow_succ]; exact dvd_mul_right _ _) (ZMod (3 ^ N)) z := by
        intro z; conv_rhs => rw [← ZMod.natCast_zmod_val z]; rw [map_natCast]
      rw [hcast, map_add, map_one, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero]
    have hs0_lt : 0 < 2 * 3 ^ (N - 1) := by have := three_pow_pos (N - 1); omega
    let f0 : ZMod (3 ^ N) → ℂ := idft3 N (fun m => if m = m0 then 1 else 0)
    rcases single_mode_dft3_syrStepLC_lower v_min N hN2 m0 hm0_ne0 k0 0 hs0_lt hhit with
      ⟨hf0_sh, hf0_dft, hf0_lb⟩
    let cR : ℝ := leeDist N m0 ^ α
    have hcR_pos : 0 < cR := Real.rpow_pos_of_pos (by rw [hlee_m0]; positivity) α
    let f : ZMod (3 ^ N) → ℂ := fun x => (cR : ℂ) * f0 x
    have hf_sh : isShellZeroC N f := by
      intro z; dsimp only [f]; rw [← mul_add, ← mul_add, hf0_sh z, mul_zero]
    have hdft_scale : ∀ (M : ℕ) (h : ZMod (3 ^ M) → ℂ) (a : ℂ) (k : ZMod (3 ^ M)),
        dft3 M (fun x => a * h x) k = a * dft3 M h k := by
      intro M h a k; unfold dft3
      have : ∑ x : ZMod (3 ^ M), a * h x * char3 M (-(k * x)) =
          a * ∑ x : ZMod (3 ^ M), h x * char3 M (-(k * x)) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
      rw [this]; ring
    have hsyr_scale : syrStepLC v_min N f = fun y => (cR : ℂ) * syrStepLC v_min N f0 y := by
      funext y; unfold syrStepLC liftEC resolventFC
      have hres : ∀ x : ZMod (3 ^ N),
          (1 - (1 / 4 : ℂ) ^ (3 ^ N))⁻¹ * ∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℂ) ^ r * f ((t4Map N)^[r] x) =
            (cR : ℂ) * ((1 - (1 / 4 : ℂ) ^ (3 ^ N))⁻¹ *
              ∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℂ) ^ r * f0 ((t4Map N)^[r] x)) := by
        intro x; dsimp only [f]
        have : ∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℂ) ^ r * ((cR : ℂ) * f0 ((t4Map N)^[r] x)) =
            (cR : ℂ) * ∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℂ) ^ r * f0 ((t4Map N)^[r] x) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
        rw [this]; ring
      simp_rw [hres]
      split_ifs <;> ring
    refine ⟨f, hf_sh, ?_, k0, hk0_ne0, ?_⟩
    · intro m _
      rw [hdft_scale N f0 (cR : ℂ) m, hf0_dft m, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hcR_pos]
      split_ifs with hm
      · subst hm; simp [cR]
      · simp only [norm_zero, mul_zero]
        exact Real.rpow_nonneg (by unfold leeDist; positivity) α
    · rw [hsyr_scale, hdft_scale (N + 1) (syrStepLC v_min N f0) (cR : ℂ) k0, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcR_pos]
      have hL_ge6 : 6 ≤ 2 * 3 ^ (N - 1) := by
        have : 3 ^ 1 ≤ 3 ^ (N - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hlb38 : (3 / 8 : ℝ) ≤ ‖dft3 (N + 1) (syrStepLC v_min N f0) k0‖ := by
        have hpow6 : (1 / 2 : ℝ) ^ (2 * 3 ^ (N - 1)) ≤ (1 / 2 : ℝ) ^ (6 : ℕ) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hL_ge6
        linarith [show (1 / 2 : ℝ) ^ (0 + 1) - (1 / 2 : ℝ) ^ (6 : ℕ) = 31 / 64 by norm_num]
      -- Ratio (leeDist (N+1) k0 / leeDist N m0) ≥ (1/3) / (1/3^N) = 3^N / 3 > C^{1/β}!
      have hrat_gt : C ^ (1 / β) < leeDist (N + 1) k0 / leeDist N m0 := by
        rw [hlee_m0]
        have h1 : (3 : ℝ) ^ N / 3 ≤ leeDist (N + 1) k0 / (1 / (3 ^ N : ℝ)) := by
          have hS : (1 / 3 : ℝ) / (1 / (3 ^ N : ℝ)) = (3 : ℝ) ^ N / 3 := by
            field_simp [show (3 : ℝ) ^ N ≠ 0 by positivity]
          rw [← hS]
          exact div_le_div_of_nonneg_right hlee_k0 (by positivity)
        have h2 := hN₁ N hN_1
        linarith
      have hpow_gt : C < (leeDist (N + 1) k0 / leeDist N m0) ^ β := by
        have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hC_pos.le _) hrat_gt hβ
        rwa [← Real.rpow_mul hC_pos.le, one_div_mul_cancel (ne_of_gt hβ), Real.rpow_one] at h1
      have hlee_m0_pos : 0 < leeDist N m0 := by rw [hlee_m0]; positivity
      have hlee_k0_pos : 0 < leeDist (N + 1) k0 := by linarith
      have hdiv_eq : (leeDist (N + 1) k0 / leeDist N m0) ^ β = leeDist N m0 ^ α / leeDist (N + 1) k0 ^ α := by
        rw [Real.div_rpow hlee_k0_pos.le hlee_m0_pos.le]
        change leeDist (N + 1) k0 ^ (-α) / leeDist N m0 ^ (-α) = leeDist N m0 ^ α / leeDist (N + 1) k0 ^ α
        rw [Real.rpow_neg hlee_k0_pos.le, Real.rpow_neg hlee_m0_pos.le]
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hlee_m0_pos α),
          ne_of_gt (Real.rpow_pos_of_pos hlee_k0_pos α)]
      rw [hdiv_eq, lt_div_iff₀ (Real.rpow_pos_of_pos hlee_k0_pos α)] at hpow_gt
      have hB_le : B ≤ (3 / 8 : ℝ) * C := by
        have h1 : max B 1 ≤ (3 / 8 : ℝ) * C := by
          have : (8 / 3 : ℝ) * max B 1 ≤ C := le_max_right _ _
          linarith
        exact le_trans (le_max_left B 1) h1
      have hleek_pow_pos : 0 < leeDist (N + 1) k0 ^ α := Real.rpow_pos_of_pos hlee_k0_pos α
      dsimp only [cR]
      nlinarith
  · -- (3) Exact Cramér phase-wall multiplier g(α; v_min) finite-sum identity & 3-way dichotomy!
    have hden_pos : ∀ {α : ℝ}, 0 < α → 0 < 2 - (2 : ℝ) ^ (-α) := by
      intro α hα
      have hlt : (2 : ℝ) ^ (-α) < 1 := by
        rw [Real.rpow_neg (by norm_num)]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hα)
      linarith
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Exact finite geometric identity
      intro v_min K α hα
      have hterm : ∀ s : ℕ, (1 / 2 : ℝ) ^ (s + 1) * (3 / (2 : ℝ) ^ (v_min + s)) ^ α =
          (1 / 2 : ℝ) * (3 / (2 : ℝ) ^ v_min) ^ α * ((2 : ℝ) ^ (-(1 + α))) ^ s := by
        intro s
        have h1 : (3 / (2 : ℝ) ^ (v_min + s)) ^ α =
            (3 / (2 : ℝ) ^ v_min) ^ α * ((2 : ℝ) ^ (-α)) ^ s := by
          rw [pow_add, ← div_div, Real.div_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast ((2 : ℝ) ^ (-α)) s, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_natCast (2 : ℝ) s, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          congr 2; ring
        have h2 : (1 / 2 : ℝ) ^ (s + 1) * ((2 : ℝ) ^ (-α)) ^ s =
            (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(1 + α))) ^ s := by
          rw [pow_succ', mul_assoc, ← mul_pow]
          congr 2
          rw [show -(1 + α) = -1 + (-α) by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            Real.rpow_neg_one]
          norm_num
        calc
          (1 / 2 : ℝ) ^ (s + 1) * (3 / (2 : ℝ) ^ (v_min + s)) ^ α
              = (3 / (2 : ℝ) ^ v_min) ^ α * ((1 / 2 : ℝ) ^ (s + 1) * ((2 : ℝ) ^ (-α)) ^ s) := by rw [h1]; ring
          _ = (1 / 2 : ℝ) * (3 / (2 : ℝ) ^ v_min) ^ α * ((2 : ℝ) ^ (-(1 + α))) ^ s := by rw [h2]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hg := geom_sum_mul ((2 : ℝ) ^ (-(1 + α))) K
      have h1mr : 1 - (2 : ℝ) ^ (-(1 + α)) = (1 / 2 : ℝ) * (2 - (2 : ℝ) ^ (-α)) := by
        rw [show -(1 + α) = -1 + (-α) by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          Real.rpow_neg_one]; ring
      have hne : 2 - (2 : ℝ) ^ (-α) ≠ 0 := ne_of_gt (hden_pos hα)
      have hsum_eq : ∑ s ∈ Finset.range K, ((2 : ℝ) ^ (-(1 + α))) ^ s =
          (1 - ((2 : ℝ) ^ (-(1 + α))) ^ K) / ((1 / 2 : ℝ) * (2 - (2 : ℝ) ^ (-α))) := by
        have hne' : (1 / 2 : ℝ) * (2 - (2 : ℝ) ^ (-α)) ≠ 0 := mul_ne_zero (by norm_num) hne
        rw [eq_div_iff hne', ← h1mr]
        linear_combination -hg
      rw [hsum_eq]; unfold cramerPhaseWallG; field_simp [hne]
    · -- SHIFT (v_min = 0): 1 < g(α; 0) ∀ α > 0!
      intro α hα
      unfold cramerPhaseWallG
      rw [pow_zero, div_one, one_lt_div (hden_pos hα)]
      have h2lt3 : (2 : ℝ) ^ α < (3 : ℝ) ^ α := Real.rpow_lt_rpow (by norm_num) (by norm_num) hα
      have hamgm : (2 : ℝ) ≤ (2 : ℝ) ^ α + (2 : ℝ) ^ (-α) := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        have hp : 0 < (2 : ℝ) ^ α := by positivity
        have hsq : 0 ≤ ((2 : ℝ) ^ α - 1) ^ 2 := sq_nonneg _
        have hmul : 2 * (2 : ℝ) ^ α ≤ (2 : ℝ) ^ α * (2 : ℝ) ^ α + 1 := by nlinarith
        have hdiv := (le_div_iff₀ hp).mpr hmul
        rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hp), one_div] at hdiv
        linarith
      linarith
    · -- SHIFT at α = 1/2: 133/100 < g(1/2; 0) (≈ 1.33967)!
      unfold cramerPhaseWallG
      rw [pow_zero, div_one, lt_div_iff₀ (hden_pos (by norm_num))]
      rw [← Real.sqrt_eq_rpow, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
      have hs3 : (1732 / 1000 : ℝ) < Real.sqrt 3 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1732 / 1000)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hs2 : (1414 / 1000 : ℝ) < Real.sqrt 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1414 / 1000)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hs2_lt : Real.sqrt 2 < 1415 / 1000 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1415 / 1000)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hinv2 : (1000 / 1415 : ℝ) < (Real.sqrt 2)⁻¹ := by
        rw [lt_inv_comm₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]; norm_num at hs2_lt ⊢; linarith
      nlinarith
    · -- TRUE (v_min = 1): g(α; 1) < 1 ∀ α ∈ (0, 1) via strict convexity of h(α) = (3/2)^α + (1/2)^α!
      intro α hα0 hα1
      unfold cramerPhaseWallG
      rw [pow_one, div_lt_one (hden_pos hα0)]
      have h1 : (3 / 2 : ℝ) ^ α = Real.exp (α * Real.log (3 / 2)) := by
        rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
      have h2 : (2 : ℝ) ^ (-α) = Real.exp (α * Real.log (1 / 2)) := by
        rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num), ← one_div,
          Real.rpow_def_of_pos (by norm_num), mul_comm]
      have hconv1 : Real.exp (α * Real.log (3 / 2)) <
          (1 - α) * Real.exp 0 + α * Real.exp (Real.log (3 / 2)) := by
        have hne : (0 : ℝ) ≠ Real.log (3 / 2) := ne_of_lt (Real.log_pos (by norm_num))
        have hsc := strictConvexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (Real.log (3 / 2)))
          hne (by linarith : (0 : ℝ) < 1 - α) hα0 (by ring)
        simpa [smul_eq_mul] using hsc
      have hconv2 : Real.exp (α * Real.log (1 / 2)) <
          (1 - α) * Real.exp 0 + α * Real.exp (Real.log (1 / 2)) := by
        have hne : (0 : ℝ) ≠ Real.log (1 / 2) := ne_of_gt (Real.log_neg (by norm_num) (by norm_num))
        have hsc := strictConvexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (Real.log (1 / 2)))
          hne (by linarith : (0 : ℝ) < 1 - α) hα0 (by ring)
        simpa [smul_eq_mul] using hsc
      rw [Real.exp_zero, Real.exp_log (by norm_num)] at hconv1 hconv2
      rw [h1, h2]; linarith
    · -- TRUE at α = 1: g(1; 1) = 1
      unfold cramerPhaseWallG
      rw [pow_one, Real.rpow_one, Real.rpow_neg_one]; norm_num
    · -- TRUE for α > 1: 1 < g(α; 1) via strict convexity at 0 < 1 < α!
      intro α hα1
      unfold cramerPhaseWallG
      rw [pow_one, one_lt_div (hden_pos (by linarith))]
      have h1 : (3 / 2 : ℝ) ^ α = Real.exp (α * Real.log (3 / 2)) := by
        rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
      have h2 : (2 : ℝ) ^ (-α) = Real.exp (α * Real.log (1 / 2)) := by
        rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num), ← one_div,
          Real.rpow_def_of_pos (by norm_num), mul_comm]
      have hα0 : 0 < α := by linarith
      have hta : 0 < (α - 1) / α := div_pos (by linarith) hα0
      have htb : 0 < 1 / α := div_pos zero_lt_one hα0
      have htab : (α - 1) / α + 1 / α = 1 := by field_simp [ne_of_gt hα0]; ring
      have hconv1 : Real.exp (Real.log (3 / 2)) <
          ((α - 1) / α) * Real.exp 0 + (1 / α) * Real.exp (α * Real.log (3 / 2)) := by
        have hne : (0 : ℝ) ≠ α * Real.log (3 / 2) :=
          ne_of_lt (mul_pos hα0 (Real.log_pos (by norm_num)))
        have hsc := strictConvexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (α * Real.log (3 / 2)))
          hne hta htb htab
        have harg : (α - 1) / α * 0 + 1 / α * (α * Real.log (3 / 2)) = Real.log (3 / 2) := by
          field_simp [ne_of_gt hα0]; ring
        rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, harg] at hsc
        exact hsc
      have hconv2 : Real.exp (Real.log (1 / 2)) <
          ((α - 1) / α) * Real.exp 0 + (1 / α) * Real.exp (α * Real.log (1 / 2)) := by
        have hne : (0 : ℝ) ≠ α * Real.log (1 / 2) :=
          ne_of_gt (mul_neg_of_pos_of_neg hα0 (Real.log_neg (by norm_num) (by norm_num)))
        have hsc := strictConvexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (α * Real.log (1 / 2)))
          hne hta htb htab
        have harg : (α - 1) / α * 0 + 1 / α * (α * Real.log (1 / 2)) = Real.log (1 / 2) := by
          field_simp [ne_of_gt hα0]; ring
        rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, harg] at hsc
        exact hsc
      rw [Real.exp_zero, Real.exp_log (by norm_num)] at hconv1 hconv2
      have hsum : 2 < 2 * ((α - 1) / α) + (1 / α) * (Real.exp (α * Real.log (3 / 2)) + Real.exp (α * Real.log (1 / 2))) := by
        linarith
      have hmul := mul_lt_mul_of_pos_left hsum hα0
      have hrhs : α * (2 * ((α - 1) / α) + (1 / α) * (Real.exp (α * Real.log (3 / 2)) + Real.exp (α * Real.log (1 / 2)))) =
          2 * (α - 1) + (Real.exp (α * Real.log (3 / 2)) + Real.exp (α * Real.log (1 / 2))) := by
        field_simp [ne_of_gt hα0]
      rw [h1, h2]; linarith
    · -- TRUE at α = 1/2: g(1/2; 1) < 95/100 (≈ 0.94729)!
      unfold cramerPhaseWallG
      rw [pow_one, div_lt_iff₀ (hden_pos (by norm_num))]
      rw [← Real.sqrt_eq_rpow, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
      have hs32 : Real.sqrt (3 / 2 : ℝ) < 1225 / 1000 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1225 / 1000)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hs2 : (1414 / 1000 : ℝ) < Real.sqrt 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1414 / 1000)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hinv2 : (Real.sqrt 2)⁻¹ < 1000 / 1414 := by
        rw [inv_lt_comm₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]; norm_num at hs2 ⊢; linarith
      nlinarith
    · -- V ≥ 2: g(α; v_min) < 1 ∀ α > 0!
      intro v_min hv α hα
      unfold cramerPhaseWallG
      rw [div_lt_one (hden_pos hα)]
      have hbase_lt1 : 3 / (2 : ℝ) ^ v_min < 1 := by
        have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ v_min := by
          have : 2 ^ 2 ≤ 2 ^ v_min := Nat.pow_le_pow_right (by decide) hv
          exact_mod_cast this
        rw [div_lt_one (by positivity)]; linarith
      have h1 : (3 / (2 : ℝ) ^ v_min) ^ α < 1 := Real.rpow_lt_one (by positivity) hbase_lt1 hα
      have h2 : (2 : ℝ) ^ (-α) < 1 := by
        rw [Real.rpow_neg (by norm_num)]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hα)
      linarith
    · -- V ≥ 2 at v_min = 2, α = 1/2: g(1/2; 2) < 67/100 (≈ 0.66984)!
      unfold cramerPhaseWallG
      rw [div_lt_iff₀ (hden_pos (by norm_num))]
      rw [← Real.sqrt_eq_rpow, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
      have hs34 : Real.sqrt (3 / (2 : ℝ) ^ 2) < 8661 / 10000 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8661 / 10000)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hs2 : (14142 / 10000 : ℝ) < Real.sqrt 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14142 / 10000)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hinv2 : (Real.sqrt 2)⁻¹ < 10000 / 14142 := by
        rw [inv_lt_comm₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]; norm_num at hs2 ⊢; linarith
      nlinarith
    · -- Cramér mean-drift wall: 1 < log 3 / log 2 < 2!
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      constructor
      · rw [one_lt_div hlog2]; exact Real.log_lt_log (by norm_num) (by norm_num)
      · rw [div_lt_iff₀ hlog2]
        have h4 : 2 * Real.log 2 = Real.log 4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        rw [h4]; exact Real.log_lt_log (by norm_num) (by norm_num)

/-!
## Section 5: Unified Phase 25 Pillar 1 Wave 21 Master Capstone
-/

/-- **Master Capstone (`Phase 25 Pillar 1 Wave 21` — `[LF1A]` + `[LG1A]` + `[LH1A]` + `[LI1A]` + `[LI1B]`)**:
Bundles unconditionally in one 100% pure-Mathlib theorem:
1. **Complete `3`-Phase `(m, p)` `BoxL_q` Regularity Diagram** (Phase I `L^∞`, Phase II unique `q_c ∈ (1, ∞)` with
   `q_c = 2 ↔ p = 2/(m + 1)`, Phase III `L^1`-singular + `5x + 1` witness, unique `p_ent(m) ∈ (1/m, 1)`);
2. **Formal Barrier #30** (exact closed-form `L^1`-shell fiber-dipole norm
   `(1 - 4^{-2·3^{N-1}}) / (1 + 4^{-3^{N-1}} + 4^{-2·3^{N-1}}) > 1 - 2 · 4^{-3^{N-1}} → 1` `∀ N ≥ 1, ∀ v_min`);
3. **Exact `3`-Adic Pontryagin Fourier Phased-Shift Operator Law** + **Universal Formal Barrier #31**
   (`ℓ^∞ → 1` doubly-exponentially `∀ N ≥ 1`; `ℓ^4 > 101/100` `∀ N ≥ 4`; `ℓ^{q'} > 1` `∀ q' > 2`);
4. **Universal All-`α ≠ 0` Exponential Formal Barrier #33** (`Ω(3^{|α| N}) → +∞` for BOTH `α > 0` & `α < 0`)
   AND **Exact Cramér Phase-Wall Multiplier Dichotomy** (`SHIFT > 1`, `TRUE < 1` on `(0, 1)`, `V ≥ 2 < 1`, `1 < log_2 3 < 2`)! -/
theorem wall_one_three_phase_boxlq_barrier_thirty_fourier_phased_shift_and_barriers_thirty_one_thirty_three_master :
    -- (1) Complete 3-phase (m, p) BoxL_q diagram + 5x+1 Phase III
    ((∀ {m p : ℝ}, 1 < m → 0 < p → p ≤ 1 / m → ∀ {q : ℝ}, 1 < q → boxLqFactor m p q < 1) ∧
     (∀ {m p : ℝ}, 1 < m → 1 / m < p → p < 1 → Real.log m < geomEntropy p →
       ∃ q_c : ℝ, 1 < q_c ∧ boxLqFactor m p q_c = 1 ∧
         (∀ {q : ℝ}, 1 < q → q < q_c → boxLqFactor m p q < 1) ∧
         (∀ {q : ℝ}, q_c < q → 1 < boxLqFactor m p q)) ∧
     (∀ {m p : ℝ}, 1 < m → 0 < p → p < 1 → geomEntropy p ≤ Real.log m →
       ∀ {q : ℝ}, 1 < q → 1 < boxLqFactor m p q) ∧
     (∀ {q : ℝ}, 1 < q → 1 < boxLqFactor 5 (1 / 2) q)) ∧
    -- (2) Formal Barrier #30: exact L^1 fiber-dipole norm ∀ N ≥ 1, ∀ v_min
    (∀ (v_min N : ℕ), 1 ≤ N →
      ∃ f : ZMod (3 ^ N) → ℝ, isShellZeroR N f ∧ (∑ x : ZMod (3 ^ N), |f x| = 1) ∧
        (3 : ℝ)⁻¹ * ∑ y : ZMod (3 ^ (N + 1)), |syrStepLR v_min N f y| =
          (1 - (1 / 4 : ℝ) ^ (2 * 3 ^ (N - 1))) /
            (1 + (1 / 4 : ℝ) ^ (3 ^ (N - 1)) + (1 / 4 : ℝ) ^ (2 * 3 ^ (N - 1))) ∧
        1 - 2 * (1 / 4 : ℝ) ^ (3 ^ (N - 1)) <
          (3 : ℝ)⁻¹ * ∑ y : ZMod (3 ^ (N + 1)), |syrStepLR v_min N f y|) ∧
    -- (3) Exact 3-adic Fourier phased-shift law & Universal Formal Barrier #31 (ℓ^∞, ℓ^4, ∀ q' > 2)
    ((∀ (v_min N : ℕ) (f : ZMod (3 ^ N) → ℂ) (k : ZMod (3 ^ (N + 1))),
        dft3 (N + 1) (syrStepLC v_min N f) k =
          (1 - (1 / 4 : ℂ) ^ (3 ^ N))⁻¹ *
            ∑ s ∈ Finset.range (2 * 3 ^ N),
              (1 / 2 : ℂ) ^ (s + 1) *
                char3 (N + 1) (-(k * inv2Z (N + 1) ^ (v_min + s))) *
                dft3 N f ((((k * inv2Z (N + 1) ^ (v_min + s)).val : ℕ) : ZMod (3 ^ N)))) ∧
     (∀ (v_min N : ℕ), 1 ≤ N →
        ∃ f : ZMod (3 ^ N) → ℂ, isShellZeroC N f ∧
          (∀ m : ZMod (3 ^ N), ‖dft3 N f m‖ ≤ 1) ∧
          (∃ m : ZMod (3 ^ N), ‖dft3 N f m‖ = 1) ∧
          1 - 2 * (1 / 4 : ℝ) ^ (3 ^ (N - 1)) ≤
            ‖dft3 (N + 1) (syrStepLC v_min N f) ((2 : ZMod (3 ^ (N + 1))) ^ v_min)‖) ∧
     (∀ (v_min N : ℕ), 4 ≤ N →
        ∃ f : ZMod (3 ^ N) → ℂ, isShellZeroC N f ∧
          (0 < ∑ m : ZMod (3 ^ N), ‖dft3 N f m‖ ^ (4 : ℕ)) ∧
          (101 / 100 : ℝ) * (∑ m : ZMod (3 ^ N), ‖dft3 N f m‖ ^ (4 : ℕ)) <
            ∑ k : ZMod (3 ^ (N + 1)), ‖dft3 (N + 1) (syrStepLC v_min N f) k‖ ^ (4 : ℕ)) ∧
     (∀ {q' : ℝ}, 2 < q' →
        ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N → ∀ (v_min : ℕ),
          ∃ f : ZMod (3 ^ N) → ℂ, isShellZeroC N f ∧
            (0 < ∑ m : ZMod (3 ^ N), ‖dft3 N f m‖ ^ q') ∧
            (∑ m : ZMod (3 ^ N), ‖dft3 N f m‖ ^ q') <
              ∑ k : ZMod (3 ^ (N + 1)), ‖dft3 (N + 1) (syrStepLC v_min N f) k‖ ^ q')) ∧
    -- (4) Universal All-α ≠ 0 Exponential Barrier #33 & Exact Cramér Phase-Wall Dichotomy
    ((∀ {α : ℝ}, 0 < α → ∀ (v_min : ℕ) (B : ℝ),
        ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N →
          ∃ f : ZMod (3 ^ N) → ℂ, isShellZeroC N f ∧
            (∀ m : ZMod (3 ^ N), m.val % 3 ≠ 0 → ‖dft3 N f m‖ ≤ leeDist N m ^ α) ∧
            ∃ k : ZMod (3 ^ (N + 1)), k.val % 3 ≠ 0 ∧
              B * leeDist (N + 1) k ^ α < ‖dft3 (N + 1) (syrStepLC v_min N f) k‖) ∧
     (∀ {α : ℝ}, α < 0 → ∀ (v_min : ℕ) (B : ℝ),
        ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N →
          ∃ f : ZMod (3 ^ N) → ℂ, isShellZeroC N f ∧
            (∀ m : ZMod (3 ^ N), m.val % 3 ≠ 0 → ‖dft3 N f m‖ ≤ leeDist N m ^ α) ∧
            ∃ k : ZMod (3 ^ (N + 1)), k.val % 3 ≠ 0 ∧
              B * leeDist (N + 1) k ^ α < ‖dft3 (N + 1) (syrStepLC v_min N f) k‖) ∧
     (∀ {α : ℝ}, 0 < α → 1 < cramerPhaseWallG 0 α) ∧
     (∀ {α : ℝ}, 0 < α → α < 1 → cramerPhaseWallG 1 α < 1) ∧
     (∀ (v_min : ℕ), 2 ≤ v_min → ∀ {α : ℝ}, 0 < α → cramerPhaseWallG v_min α < 1) ∧
     ((1 : ℝ) < Real.log 3 / Real.log 2 ∧ Real.log 3 / Real.log 2 < (2 : ℝ))) :=
  ⟨⟨universal_three_phase_mp_boxlq_regularity_diagram.1,
    universal_three_phase_mp_boxlq_regularity_diagram.2.1,
    universal_three_phase_mp_boxlq_regularity_diagram.2.2.2.1,
    universal_three_phase_mp_boxlq_regularity_diagram.2.2.2.2.2.2.2.1⟩,
   formal_barrier_thirty_exact_l1_shell_dipole_norm_and_v_min_shift.2.2.1,
   ⟨exact_three_adic_fourier_phased_shift_operator_law.2.1,
    formal_barrier_thirty_one_three_adic_fourier_linf_and_lq_blowup.1.2,
    formal_barrier_thirty_one_three_adic_fourier_linf_and_lq_blowup.2.1,
    formal_barrier_thirty_one_three_adic_fourier_linf_and_lq_blowup.2.2⟩,
   ⟨formal_barrier_thirty_three_weighted_fourier_wraparound_blowup_and_cramer_phase_wall.1,
    formal_barrier_thirty_three_weighted_fourier_wraparound_blowup_and_cramer_phase_wall.2.1,
    formal_barrier_thirty_three_weighted_fourier_wraparound_blowup_and_cramer_phase_wall.2.2.2.1,
    formal_barrier_thirty_three_weighted_fourier_wraparound_blowup_and_cramer_phase_wall.2.2.2.2.2.1,
    formal_barrier_thirty_three_weighted_fourier_wraparound_blowup_and_cramer_phase_wall.2.2.2.2.2.2.2.2.2.1,
    formal_barrier_thirty_three_weighted_fourier_wraparound_blowup_and_cramer_phase_wall.2.2.2.2.2.2.2.2.2.2.2⟩⟩

end WallOneThreePhaseBoxLqAndThreeAdicFourierBarriers

end
