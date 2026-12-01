module

public import Collatz.Wall1Barrier12And13AndMinFloor
public import Collatz.Wall1PerronFrobeniusRenewalTower
public import Collatz.TaoFourier
public import Collatz.SyracusePrimeModulusSpectralGapAndSingularity
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Wall-1 Barriers 15–19 (`L^p(w)`, Lasota–Yorke, `ker(P_m)`, Haar Shells `V_r`, Besov `B^s_{p,q}`,
# High-Archimedean Band Exclusion, & 100%-Fourier-Flat Phase Adversary), Exact `mod (3^d · m)`
# CRT Decoupling, and Exact Martingale Fourier Anatomy & `Δ_m` Physical-Space Scaling

Building on committed `Collatz.Wall1Barrier12And13AndMinFloor`, `Collatz.Wall1PerronFrobeniusRenewalTower`,
`Collatz.TaoFourier`, and `Collatz.SyracusePrimeModulusSpectralGapAndSingularity`, this module
establishes all four pillars of the Wall-1 Barriers 15–19 and CRT Decoupling theory using strictly
standard Lean foundations (`{propext, Classical.choice, Quot.sound}`), purely finite sums, and
default compiler limits:

1. **Part 1 — Barriers 15–17 (`L^p(w)`, Positive Lasota–Yorke / `ker(P_m)`, Single Haar Shell `V_r`,
   and `3`-Adic Besov `B^s_{p,q}(ℤ_3)` No-Go Trilogy, for BOTH `K_2` and `K_3^{Syr}`)**:
   - **Unified `Wall1OpSpec` Engine**: Unifies Tao's `K_2` (`taoK2Step`) and `3`-adic Syracuse
     `K_3^{Syr}` (`aSyrStep 3`) with exact `T_4`-resolvent truncation `‖K f - K_{≤ V} f‖_p ≤ 2 · 4^{-V} ‖f‖_p`,
     exact tiling and projection commutation, and exact multi-scale dyadic step-wave factorization.
   - **Barrier 15 (`[CA1]`)**: For EVERY `m ≥ 0`, `k ≥ 1`, `p > 1`, and positive finite-modulus weight
     `w : Fin (3^m) → ℝ`, `v = w^{-1/(p-1)}` satisfies `‖K^k v‖_{L^p(w)} > ‖v‖_{L^p(w)}`.
   - **Barrier 16 (`[CD1]`)**: For EVERY `p > 1`, `k ≥ 1`, `α < M_k(p)`, `C ≥ 0`, and `m ≥ 0`,
     multi-scale dyadic flat waves unconditionally disprove BOTH positive Lasota–Yorke
     (`‖K^k v‖_p^p ≤ α ‖v‖_p^p + C (𝔼[v])^p`) AND uniform-in-`d` `ker(P_m)` `L^p` contraction
     (`‖K^k|_{ker(P_m)}‖_p ≥ M_k(p)^{1/p} > 1`), plus a concrete finite rational witness.
   - **Barrier 17 (`[CF1]`)**: Exact intertwining `K^k (I - P_{r-1}) = (I - P_{r+k-1}) K^k`,
     exact disjoint-coset `c_p` identity, and unconditional disproof of BOTH single-shell `V_r`
     contraction (`sup_r ‖K^k|_{V_r}‖_p ≥ M_k(p)^{1/p} > 1`) AND every nonnegative `3`-adic Besov
     `B^s_{p,q}(ℤ_3)` (`s ≥ 0`) contraction, plus a concrete `V_r` witness.
2. **Part 2 — Barriers 18 & 19 (`[CH1]` & `[CI1]` — High-Archimedean + Dyadic Exclusion No-Go
   & Exact 100%-Fourier-Flat Phase-Adversary Dichotomy)**:
   - **Barrier 18 (`[CH1]`)**: Modulating Barrier 17's single-shell wave by zero-mean `u` on `ℤ/3^s ℤ`
     and projecting off ANY `|ξ| < B(r)` (`B(r) / 3^r → 0`, including `c · 3^{r/2}`) AND ALL dyadic
     powers `{±2^j}` STILL satisfies `sup_r ‖K^k|_{V_r^{high}(B) ∩ {ĝ(±2^j)=0}}‖_p ≥ M_k(p)^{1/p} > 1`!
   - **Barrier 19 (`[CI1]`)**: Exact analytic all-`r`, all-`p > 1` closed-form proof on the
     100%-Fourier-flat vector `g_r^{(-1)} = (I - P_{r-1}) δ_{-1} ∈ V_r` (`‖ĝ_r^{(-1)}(ξ)‖ ≡ 1` on
     all `3 ∤ ξ`, achieving the exact theoretical global minimum of BOTH `‖ĝ‖_∞ / ‖g‖_2` AND Gowers
     `U^2`!), proving `lim_{r → ∞} ‖K_2 g_r^{(-1)}‖_p^p / ‖g_r^{(-1)}‖_p^p = (1/3)((3/2)^p + (9/8)^p / (1 - 4^{-p})) > 1`
     for EVERY `p > 1` (explicitly `> 1.09` at `p = 2` and `> 1.04` at `p = 3/2` for ALL `r ≥ 2`),
     in stark contrast to `g_r^{(0)} = (I - P_{r-1}) δ_0` which has IDENTICAL Fourier magnitudes yet
     contracts `< 1` at `p = 3/2`!
3. **Part 3 — Exact Finite-Time `mod (3^d · m)` CRT Decoupling (`[CD3]`, `gcd(m, 6) = 1`)**:
   - Exact product stationarity `π_prod(y, z) = syrMeasure d y / m = aSyrDensity 3 d y / (3^d m)`,
     exact finite-time decoupling `((P_{3^d m}^*)^t u_M) = π_prod` (`L^1 = 0`) for ALL `t ≥ d`,
     exact nonzero spectral equivalence `Spec(P_{3^d m}) \ {0} = Spec(K_m) \ {0}` (independent of `d`),
     and geometric `L^1` convergence at the exact `K_m` rate from `SyracusePrimeModulusSpectralGapAndSingularity`.
4. **Part 4 — Exact Martingale Fourier Identity, `Δ_m` Physical-Space Scaling (`p = 3/2` vs `p_c = 2`),
   and Exponential `3^{+r/2}` Low-Archimedean Band Separation (`[CG1]` + `[CJ1]`)**:
   - Exact martingale DFT identity `dft3Avg (m + 1) h_{m+1} (3 ξ) = dft3Avg m h_m ξ`, `Δ_m` supported
     100% on primitive frequencies `3 ∤ ξ`, exact intertwining `K_2 Δ_m = Δ_{m+1}`, certified exact
     comparison proving `Δ_1 ∈ V_2` contracts strictly in `L^{3/2}` (`‖K_2 Δ_1‖_{3/2} < (94/100) ‖Δ_1‖_{3/2}`,
     beating Barrier 19's `> 104/100` on the exact same shell `V_2` by `> 10%`) while ALREADY
     expanding in `L^2` (`‖Δ_1‖_2 < ‖K_2 Δ_1‖_2`), and exponential `3^{+r/2}` low-Archimedean band
     separation (`E_low ≥ 1/12` on coherent `V_{2q}` block waves vs `E_low ≤ 3 · 3^{-q}` on flat shells,
     ratio `≥ 3^q / 36`).
5. **Part 5 — Master Capstone**: `wall1_barriers_15_to_19_and_crt_decoupling_master`.
-/

@[expose] public section

namespace Wall1Barriers15To19AndCRTDecoupling

open scoped BigOperators
open Wall1Barrier12And13AndMinFloor
open SyracusePrimeModulusSpectralGapAndSingularity

/-!
===============================================================================
PART 0: ELEMENTARY `L^p` CALCULUS, STRICT JENSEN, & UNIFIED `Wall1OpSpec` ENGINE
===============================================================================
-/

section Part0LpAndWall1OpSpec

/-! ### 0.1 Finite `L^p` Means, Minkowski Inequality, and Strict Jensen -/

/-- Normalized `L^p` `p`-th power mean `𝔼[|f|^p]` on `Fin (3^n)`. -/
noncomputable def lpMeanPow (p : ℝ) {n : ℕ} (f : Fin (3 ^ n) → ℝ) : ℝ :=
  taoHaarAvg (fun y => |f y| ^ p)

/-- Normalized `L^p` norm `(𝔼[|f|^p])^{1/p}` on `Fin (3^n)`. -/
noncomputable def lpNorm (p : ℝ) {n : ℕ} (f : Fin (3 ^ n) → ℝ) : ℝ :=
  (lpMeanPow p f) ^ (1 / p)

/-- Weighted `L^p` `p`-th power mean `𝔼[w * |f|^p]` on `Fin (3^n)`. -/
noncomputable def weightedLpMeanPow (p : ℝ) {n : ℕ} (w f : Fin (3 ^ n) → ℝ) : ℝ :=
  taoHaarAvg (fun y => w y * |f y| ^ p)

theorem lpMeanPow_nonneg (p : ℝ) {n : ℕ} (f : Fin (3 ^ n) → ℝ) : 0 ≤ lpMeanPow p f :=
  taoHaarAvg_nonneg fun y => Real.rpow_nonneg (abs_nonneg (f y)) p

theorem lpNorm_nonneg (p : ℝ) {n : ℕ} (f : Fin (3 ^ n) → ℝ) : 0 ≤ lpNorm p f :=
  Real.rpow_nonneg (lpMeanPow_nonneg p f) (1 / p)

theorem lpNorm_rpow {p : ℝ} (hp : 0 < p) {n : ℕ} (f : Fin (3 ^ n) → ℝ) :
    (lpNorm p f) ^ p = lpMeanPow p f := by
  unfold lpNorm
  rw [← Real.rpow_mul (lpMeanPow_nonneg p f), one_div_mul_cancel hp.ne', Real.rpow_one]

theorem lpMeanPow_smul (p : ℝ) {n : ℕ} (c : ℝ) (f : Fin (3 ^ n) → ℝ) :
    lpMeanPow p (fun y => c * f y) = |c| ^ p * lpMeanPow p f := by
  unfold lpMeanPow
  have hfun : (fun y : Fin (3 ^ n) => |c * f y| ^ p) = fun y => |c| ^ p * |f y| ^ p := by
    funext y; rw [abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg (f y))]
  rw [hfun, taoHaarAvg_const_mul]

theorem lpNorm_smul {p : ℝ} (hp : 0 < p) {n : ℕ} (c : ℝ) (f : Fin (3 ^ n) → ℝ) :
    lpNorm p (fun y => c * f y) = |c| * lpNorm p f := by
  unfold lpNorm
  rw [lpMeanPow_smul p, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p) (lpMeanPow_nonneg p f),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

theorem lpMeanPow_neg (p : ℝ) {n : ℕ} (f : Fin (3 ^ n) → ℝ) :
    lpMeanPow p (fun y => -f y) = lpMeanPow p f := by
  unfold lpMeanPow; simp_rw [abs_neg]

theorem lpNorm_neg (p : ℝ) {n : ℕ} (f : Fin (3 ^ n) → ℝ) :
    lpNorm p (fun y => -f y) = lpNorm p f := by
  unfold lpNorm; rw [lpMeanPow_neg]

theorem lpMeanPow_tilePow (p : ℝ) {d : ℕ} (k : ℕ) (f : Fin (3 ^ d) → ℝ) :
    lpMeanPow p (tilePow k f) = lpMeanPow p f := by
  unfold lpMeanPow
  have hfun : (fun y : Fin (3 ^ (d + k)) => |tilePow k f y| ^ p) =
      tilePow k (fun x : Fin (3 ^ d) => |f x| ^ p) := rfl
  rw [hfun, taoHaarAvg_tilePow]

theorem lpNorm_tilePow (p : ℝ) {d : ℕ} (k : ℕ) (f : Fin (3 ^ d) → ℝ) :
    lpNorm p (tilePow k f) = lpNorm p f := by
  unfold lpNorm; rw [lpMeanPow_tilePow]

theorem lpNorm_const {p : ℝ} (hp : 0 < p) {n : ℕ} (c : ℝ) :
    lpNorm p (fun _ : Fin (3 ^ n) => c) = |c| := by
  unfold lpNorm lpMeanPow
  rw [taoHaarAvg_const, ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

theorem lpNorm_le_sup {p : ℝ} (hp : 0 < p) {n : ℕ} {f : Fin (3 ^ n) → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ y, |f y| ≤ M) : lpNorm p f ≤ M := by
  have h1 : lpMeanPow p f ≤ M ^ p := by
    rw [← taoHaarAvg_const (n := n) (M ^ p)]
    exact taoHaarAvg_mono fun y => Real.rpow_le_rpow (abs_nonneg _) (hf y) hp.le
  unfold lpNorm
  calc (lpMeanPow p f) ^ (1 / p) ≤ (M ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (lpMeanPow_nonneg p f) h1 (by positivity)
    _ = M := by rw [← Real.rpow_mul hM, mul_one_div_cancel hp.ne', Real.rpow_one]

theorem lpNorm_add_le {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (f g : Fin (3 ^ n) → ℝ) :
    lpNorm p (fun y => f y + g y) ≤ lpNorm p f + lpNorm p g := by
  have hp0 : 0 < p := by linarith
  have hmink := Real.Lp_add_le (s := (Finset.univ : Finset (Fin (3 ^ n))))
    (f := fun y => |f y|) (g := fun y => |g y|) hp
  have htri : (∑ y : Fin (3 ^ n), |f y + g y| ^ p) ^ (1 / p) ≤
      (∑ y : Fin (3 ^ n), (|f y| + |g y|) ^ p) ^ (1 / p) := by
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun y _ => Real.rpow_nonneg (abs_nonneg _) p) ?_ (by positivity)
    exact Finset.sum_le_sum fun y _ => Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) hp0.le
  have hcomb : (∑ y : Fin (3 ^ n), |f y + g y| ^ p) ^ (1 / p) ≤
      (∑ y : Fin (3 ^ n), |f y| ^ p) ^ (1 / p) + (∑ y : Fin (3 ^ n), |g y| ^ p) ^ (1 / p) := by
    have habs : ∀ h : Fin (3 ^ n) → ℝ,
        (∑ y : Fin (3 ^ n), |(|h y|)| ^ p) ^ (1 / p) = (∑ y : Fin (3 ^ n), |h y| ^ p) ^ (1 / p) := by
      intro h; simp_rw [abs_abs]
    have hsum : (∑ y : Fin (3 ^ n), |(|f y| + |g y|)| ^ p) ^ (1 / p) =
        (∑ y : Fin (3 ^ n), (|f y| + |g y|) ^ p) ^ (1 / p) := by
      congr 1; refine Finset.sum_congr rfl fun y _ => by rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
    have hm' : (∑ i : Fin (3 ^ n), |(|f i| + |g i|)| ^ p) ^ (1 / p) ≤
        (∑ i : Fin (3 ^ n), |(|f i|)| ^ p) ^ (1 / p) + (∑ i : Fin (3 ^ n), |(|g i|)| ^ p) ^ (1 / p) := hmink
    rw [hsum, habs f, habs g] at hm'
    exact le_trans htri hm'
  have hc_pos : (0 : ℝ) < (1 / ((3 ^ n : ℕ) : ℝ)) ^ (1 / p) := by positivity
  have hrew : ∀ h : Fin (3 ^ n) → ℝ,
      lpNorm p h = (1 / ((3 ^ n : ℕ) : ℝ)) ^ (1 / p) * (∑ y : Fin (3 ^ n), |h y| ^ p) ^ (1 / p) := fun h => by
    unfold lpNorm lpMeanPow taoHaarAvg
    rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun y _ => Real.rpow_nonneg (abs_nonneg _) p)]
  rw [hrew (fun y => f y + g y), hrew f, hrew g, ← mul_add]
  exact mul_le_mul_of_nonneg_left hcomb hc_pos.le

theorem lpNorm_sub_le {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (f g : Fin (3 ^ n) → ℝ) :
    lpNorm p (fun y => f y - g y) ≤ lpNorm p f + lpNorm p g := by
  have hrew : (fun y => f y - g y) = fun y => f y + (-g y) := by funext y; ring
  rw [hrew]
  calc lpNorm p (fun y => f y + (-g y)) ≤ lpNorm p f + lpNorm p (fun y => -g y) := lpNorm_add_le hp f _
    _ = lpNorm p f + lpNorm p g := by rw [lpNorm_neg]

theorem lpNorm_reverse_triangle {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (f g : Fin (3 ^ n) → ℝ) :
    lpNorm p f - lpNorm p g ≤ lpNorm p (fun y => f y - g y) := by
  have hrew : f = fun y => (f y - g y) + g y := by funext y; ring
  have h := lpNorm_add_le hp (fun y => f y - g y) g
  rw [← hrew] at h
  linarith

/-- Elementary strict tangent inequality for `t ↦ t^p` (`p > 1`):
for `a ≥ 0`, `b > 0`, `b^p + p * b^(p - 1) * (a - b) ≤ a^p`, with STRICT `<` whenever `a ≠ b`! -/
theorem rpow_strict_tangent {p a b : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hb : 0 < b) :
    b ^ p + p * b ^ (p - 1) * (a - b) ≤ a ^ p ∧
    (a ≠ b → b ^ p + p * b ^ (p - 1) * (a - b) < a ^ p) := by
  have hderiv : ∀ x : ℝ, 0 < x →
      HasDerivAt (fun t : ℝ => t ^ p - p * b ^ (p - 1) * t) (p * (x ^ (p - 1) - b ^ (p - 1))) x := by
    intro x hx
    have h1 := Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')
    have h2 : HasDerivAt (fun t : ℝ => p * b ^ (p - 1) * t) (p * b ^ (p - 1)) x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul (p * b ^ (p - 1))
    have hsub := h1.sub h2
    have heq : p * x ^ (p - 1) - p * b ^ (p - 1) = p * (x ^ (p - 1) - b ^ (p - 1)) := by ring
    rwa [heq] at hsub
  let g : ℝ → ℝ := fun t => t ^ p - p * b ^ (p - 1) * t
  have hcont : ContinuousOn g (Set.Ici 0) :=
    ((Real.continuous_rpow_const (by linarith)).sub (continuous_const.mul continuous_id)).continuousOn
  have hgt_b : ∀ x : ℝ, b < x → g b < g x := by
    intro x hbx
    have hmvt := exists_hasDerivAt_eq_slope g (fun t => p * (t ^ (p - 1) - b ^ (p - 1))) hbx
      (hcont.mono fun t ht => le_trans hb.le ht.1)
      (fun t ht => hderiv t (lt_trans hb ht.1))
    obtain ⟨c, ⟨hbc, _⟩, hc⟩ := hmvt
    have hc_pos : 0 < c := lt_trans hb hbc
    have hpow_lt : b ^ (p - 1) < c ^ (p - 1) := Real.rpow_lt_rpow hb.le hbc (by linarith)
    have hslope_pos : 0 < (g x - g b) / (x - b) := by rw [← hc]; exact mul_pos (by linarith) (by linarith)
    have hsub_pos : 0 < x - b := by linarith
    have := (div_pos_iff_of_pos_right hsub_pos).mp hslope_pos
    linarith
  have hlt_b : ∀ x : ℝ, 0 ≤ x → x < b → g b < g x := by
    intro x hx0 hxb
    have hmvt := exists_hasDerivAt_eq_slope g (fun t => p * (t ^ (p - 1) - b ^ (p - 1))) hxb
      (hcont.mono fun t ht => le_trans hx0 ht.1)
      (fun t ht => hderiv t (lt_of_le_of_lt hx0 ht.1))
    obtain ⟨c, ⟨hxc, hcb⟩, hc⟩ := hmvt
    have hc_pos : 0 < c := lt_of_le_of_lt hx0 hxc
    have hpow_lt : c ^ (p - 1) < b ^ (p - 1) := Real.rpow_lt_rpow hc_pos.le hcb (by linarith)
    have hslope_neg : (g b - g x) / (b - x) < 0 := by rw [← hc]; nlinarith
    have hsub_pos : 0 < b - x := by linarith
    have hneg : g b - g x < 0 := by
      rcases div_neg_iff.mp hslope_neg with ⟨_, h2⟩ | ⟨h1, _⟩
      · linarith
      · exact h1
    linarith
  have hgb_eq : g a - g b = a ^ p - (b ^ p + p * b ^ (p - 1) * (a - b)) := by dsimp only [g]; ring
  constructor
  · rcases lt_trichotomy a b with hlt | rfl | hgt
    · linarith [hlt_b a ha hlt, hgb_eq]
    · simp
    · linarith [hgt_b a hgt, hgb_eq]
  · intro hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hlt_b a ha hlt, hgb_eq]
    · linarith [hgt_b a hgt, hgb_eq]

/-- **Universal Finite Strict Jensen Inequality for `t ↦ t^p` (`p > 1`)**:
If `μ i > 0` on `s` with `∑ μ i = 1`, `x i ≥ 0`, and `m := ∑ μ i * x i > 0`, then
`m ^ p ≤ ∑ μ i * (x i) ^ p`, with STRICT `<` whenever `∃ i ∈ s, x i ≠ m`! -/
theorem strict_jensen_rpow_finset {ι : Type*} (s : Finset ι) {μ x : ι → ℝ} {p : ℝ} (hp : 1 < p)
    (hμ_pos : ∀ i ∈ s, 0 < μ i) (hμ_sum : ∑ i ∈ s, μ i = 1)
    (hx_nn : ∀ i ∈ s, 0 ≤ x i) (hm_pos : 0 < ∑ i ∈ s, μ i * x i) :
    (∑ i ∈ s, μ i * x i) ^ p ≤ ∑ i ∈ s, μ i * (x i) ^ p ∧
    ((∃ i ∈ s, x i ≠ ∑ j ∈ s, μ j * x j) →
      (∑ i ∈ s, μ i * x i) ^ p < ∑ i ∈ s, μ i * (x i) ^ p) := by
  set m : ℝ := ∑ i ∈ s, μ i * x i
  have hpt : ∀ i ∈ s, μ i * (m ^ p + p * m ^ (p - 1) * (x i - m)) ≤ μ i * (x i) ^ p :=
    fun i hi => mul_le_mul_of_nonneg_left (rpow_strict_tangent hp (hx_nn i hi) hm_pos).1 (hμ_pos i hi).le
  have hlhs_eq : ∑ i ∈ s, μ i * (m ^ p + p * m ^ (p - 1) * (x i - m)) = m ^ p := by
    have hrew : ∀ i ∈ s, μ i * (m ^ p + p * m ^ (p - 1) * (x i - m)) =
        m ^ p * μ i + p * m ^ (p - 1) * (μ i * x i - m * μ i) := fun i _ => by ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hμ_sum, mul_one, mul_one]
    dsimp only [m]; ring
  constructor
  · rw [← hlhs_eq]; exact Finset.sum_le_sum hpt
  · rintro ⟨i₀, hi₀, hne⟩
    rw [← hlhs_eq]
    exact Finset.sum_lt_sum hpt ⟨i₀, hi₀,
      mul_lt_mul_of_pos_left ((rpow_strict_tangent hp (hx_nn i₀ hi₀) hm_pos).2 hne) (hμ_pos i₀ hi₀)⟩

/-! ### 0.2 Unified Wall-1 Operator Engine (`Wall1OpSpec`) Covering BOTH `K_2` and `K_3^{Syr}` -/

/-- Unified specification for a Wall-1 `3`-adic transfer operator on `Fin (3^n) → ℝ`:
`K f (y) = (1/4) K f (4 y + c₀) + b(f)(y)`, where `b(f)(3q + r₀) = (3/4) f(4q + c₁)`,
`b(f)(3q + r₂) = (3/2) f(2q + c₂)`, and `b(f) = 0` on the remaining residue `mod 3`.
- `k2Spec` (`c₀=2, r₀=0, c₁=0, r₂=2, c₂=1`) is Tao's `K_2` (`taoK2Step`);
- `syr3Spec` (`c₀=0, r₀=1, c₁=1, r₂=2, c₂=1`) is `3`-adic Syracuse `K_3^{Syr}` (`aSyrStep 3`)! -/
structure Wall1OpSpec where
  c0 : ℕ
  r0 : ℕ
  c1 : ℕ
  r2 : ℕ
  c2 : ℕ
  hr0 : r0 < 3
  hr2 : r2 < 3
  hne : r0 ≠ r2

/-- Tao's compressed `K_2` specification. -/
def k2Spec : Wall1OpSpec := ⟨2, 0, 0, 2, 1, by decide, by decide, by decide⟩

/-- `3`-adic Syracuse `K_3^{Syr}` specification. -/
def syr3Spec : Wall1OpSpec := ⟨0, 1, 1, 2, 1, by decide, by decide, by decide⟩

/-- Unified `T_4` shift `y ↦ (4 * y + spec.c0) % 3^n` on `Fin (3^n)`. -/
def wall1T4 (spec : Wall1OpSpec) (n : ℕ) (y : Fin (3 ^ n)) : Fin (3 ^ n) :=
  ⟨(4 * y.val + spec.c0) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

/-- Unified branch input `b_spec(f)` on `Fin (3^(n+1))`. -/
noncomputable def wall1Branch (spec : Wall1OpSpec) {n : ℕ} (f : Fin (3 ^ n) → ℝ)
    (y : Fin (3 ^ (n + 1))) : ℝ :=
  if y.val % 3 = spec.r0 then
    (3 / 4 : ℝ) * f ⟨(4 * (y.val / 3) + spec.c1) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  else if y.val % 3 = spec.r2 then
    (3 / 2 : ℝ) * f ⟨(2 * (y.val / 3) + spec.c2) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  else 0

/-- Exact `V`-step resolvent truncation `K_{≤ V} f y = ∑_{j < V} (1/4)^j b(f)(T_4^j y)`. -/
noncomputable def wall1Trunc (spec : Wall1OpSpec) (V : ℕ) {n : ℕ} (f : Fin (3 ^ n) → ℝ)
    (y : Fin (3 ^ (n + 1))) : ℝ :=
  ∑ j ∈ Finset.range V, (1 / 4 : ℝ) ^ j * wall1Branch spec f (((wall1T4 spec (n + 1))^[j]) y)

/-- Iterated `V`-step truncated operator `K_{≤ V}^k`. -/
noncomputable def wall1TruncIter (spec : Wall1OpSpec) (V : ℕ) :
    (k : ℕ) → {n : ℕ} → (Fin (3 ^ n) → ℝ) → (Fin (3 ^ (n + k)) → ℝ)
  | 0, _, f => f
  | k + 1, _, f => wall1Trunc spec V (wall1TruncIter spec V k f)

/-- Exact unified Wall-1 step operator `K_spec : (Fin (3^n) → ℝ) → (Fin (3^(n+1)) → ℝ)`. -/
noncomputable def wall1Step (spec : Wall1OpSpec) {n : ℕ} (f : Fin (3 ^ n) → ℝ)
    (y : Fin (3 ^ (n + 1))) : ℝ :=
  (1 - (1 / 4 : ℝ) ^ (3 ^ (n + 1)))⁻¹ * wall1Trunc spec (3 ^ (n + 1)) f y

/-- Exact `k`-th iterate `K_spec^k : (Fin (3^n) → ℝ) → (Fin (3^(n+k)) → ℝ)`. -/
noncomputable def wall1Iter (spec : Wall1OpSpec) :
    (k : ℕ) → {n : ℕ} → (Fin (3 ^ n) → ℝ) → (Fin (3 ^ (n + k)) → ℝ)
  | 0, _, f => f
  | k + 1, _, f => wall1Step spec (wall1Iter spec k f)

/-- Canonical `k`-th density `h_k^{(spec)} := K_spec^k (1)` on `Fin (3^k)`. -/
noncomputable def wall1Density (spec : Wall1OpSpec) (k : ℕ) : Fin (3 ^ k) → ℝ :=
  fun y => wall1Iter spec k (n := 0) (fun _ => (1 : ℝ)) ⟨y.val, by simp⟩

/-- Canonical `L^p` moment `M_k^{(spec)}(p) := 𝔼[(h_k^{(spec)})^p]`. -/
noncomputable def wall1Moment (spec : Wall1OpSpec) (k : ℕ) (p : ℝ) : ℝ :=
  lpMeanPow p (wall1Density spec k)

/-- Exact single-shell Haar projection `I - P_{r-1}` on `Fin (3^(r+1)) → ℝ`. -/
noncomputable def projVr {r : ℕ} (f : Fin (3 ^ (r + 1)) → ℝ) : Fin (3 ^ (r + 1)) → ℝ :=
  fun y => f y - tileOne (projOne f) y

private theorem three_pow_dvd_four_pow_three_pow_sub_one (n : ℕ) :
    3 ^ (n + 2) ∣ 4 ^ (3 ^ (n + 1)) - 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hpow : 4 ^ (3 ^ (n + 2)) = (4 ^ (3 ^ (n + 1))) ^ 3 := by
      rw [← pow_mul, ← pow_succ]
    set a := 4 ^ (3 ^ (n + 1))
    have ha1 : 1 ≤ a := Nat.one_le_pow _ 4 (by decide)
    have hfac : a ^ 3 - 1 = (a - 1) * (a ^ 2 + a + 1) := by
      zify [ha1, show 1 ≤ a ^ 3 from Nat.one_le_pow _ _ (by omega)]
      ring
    have h3_dvd_sub : 3 ∣ a - 1 := dvd_trans (dvd_pow_self 3 (by omega : n + 2 ≠ 0)) ih
    have h3_dvd_q : 3 ∣ a ^ 2 + a + 1 := by
      obtain ⟨t, ht⟩ := h3_dvd_sub
      have ha_eq : a = 3 * t + 1 := by omega
      rw [ha_eq]
      exact ⟨3 * t ^ 2 + 3 * t + 1, by ring⟩
    rw [hpow, hfac, pow_succ]
    exact mul_dvd_mul ih h3_dvd_q

private theorem wall1T4_iter_formula (spec : Wall1OpSpec) (n : ℕ) (j : ℕ) (y : Fin (3 ^ n)) :
    3 * (((wall1T4 spec n)^[j]) y).val ≡ 3 * 4 ^ j * y.val + spec.c0 * (4 ^ j - 1) [MOD 3 * 3 ^ n] := by
  induction j with
  | zero => simp [Nat.ModEq]
  | succ j ih =>
    have hstep : (((wall1T4 spec n)^[j + 1]) y).val = (4 * (((wall1T4 spec n)^[j]) y).val + spec.c0) % 3 ^ n := by
      rw [Function.iterate_succ_apply']; rfl
    have hmod1 : 3 * (((wall1T4 spec n)^[j + 1]) y).val ≡ 3 * (4 * (((wall1T4 spec n)^[j]) y).val + spec.c0) [MOD 3 * 3 ^ n] := by
      rw [hstep, Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
    have hmod2 : 3 * (4 * (((wall1T4 spec n)^[j]) y).val + spec.c0) =
        4 * (3 * (((wall1T4 spec n)^[j]) y).val) + 3 * spec.c0 := by ring
    have hmod3 : 4 * (3 * (((wall1T4 spec n)^[j]) y).val) + 3 * spec.c0 ≡
        4 * (3 * 4 ^ j * y.val + spec.c0 * (4 ^ j - 1)) + 3 * spec.c0 [MOD 3 * 3 ^ n] :=
      (ih.mul_left 4).add_right (3 * spec.c0)
    have h4ge : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by decide)
    have halg : 4 * (3 * 4 ^ j * y.val + spec.c0 * (4 ^ j - 1)) + 3 * spec.c0 =
        3 * 4 ^ (j + 1) * y.val + spec.c0 * (4 ^ (j + 1) - 1) := by
      zify [h4ge, show 1 ≤ 4 ^ (j + 1) from Nat.one_le_pow (j + 1) 4 (by decide)]
      rw [pow_succ]; ring
    rw [hmod2] at hmod1; rw [halg] at hmod3
    exact hmod1.trans hmod3

theorem wall1T4_bijective (spec : Wall1OpSpec) (n : ℕ) : Function.Bijective (wall1T4 spec n) :=
  affine_mul_add_bijective (a := 4) (b := spec.c0) (by decide)

theorem taoHaarAvg_comp_wall1T4 (spec : Wall1OpSpec) {n : ℕ} (g : Fin (3 ^ n) → ℝ) :
    taoHaarAvg (fun y => g (wall1T4 spec n y)) = taoHaarAvg g := by
  unfold taoHaarAvg
  rw [Fintype.sum_bijective (wall1T4 spec n) (wall1T4_bijective spec n) _ g (fun _ => rfl)]

theorem wall1T4_iter_three_pow (spec : Wall1OpSpec) (n : ℕ) (y : Fin (3 ^ (n + 1))) :
    ((wall1T4 spec (n + 1))^[3 ^ (n + 1)]) y = y := by
  have hmod := wall1T4_iter_formula spec (n + 1) (3 ^ (n + 1)) y
  have hdvd : 3 ^ (n + 2) ∣ 4 ^ (3 ^ (n + 1)) - 1 := three_pow_dvd_four_pow_three_pow_sub_one n
  have hmod3n : 3 * 3 ^ (n + 1) = 3 ^ (n + 2) := (pow_succ' 3 (n + 1)).symm
  rw [hmod3n] at hmod
  obtain ⟨k, hk⟩ := hdvd
  have h4ge : 1 ≤ 4 ^ (3 ^ (n + 1)) := Nat.one_le_pow _ 4 (by decide)
  have h4eq : 4 ^ (3 ^ (n + 1)) = 3 ^ (n + 2) * k + 1 := by omega
  have hrhs : 3 * 4 ^ (3 ^ (n + 1)) * y.val + spec.c0 * (4 ^ (3 ^ (n + 1)) - 1) =
      3 ^ (n + 2) * (3 * k * y.val + spec.c0 * k) + 3 * y.val := by
    rw [hk, h4eq]; ring
  rw [hrhs] at hmod
  have hmod' : 3 * (((wall1T4 spec (n + 1))^[3 ^ (n + 1)]) y).val ≡ 3 * y.val [MOD 3 * 3 ^ (n + 1)] := by
    rw [hmod3n]
    exact hmod.trans (by rw [Nat.ModEq, Nat.mul_add_mod])
  rw [Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hmod'
  have hcancel : (((wall1T4 spec (n + 1))^[3 ^ (n + 1)]) y).val % 3 ^ (n + 1) = y.val % 3 ^ (n + 1) :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hmod'
  rw [Nat.mod_eq_of_lt (((wall1T4 spec (n + 1))^[3 ^ (n + 1)]) y).isLt, Nat.mod_eq_of_lt y.isLt] at hcancel
  exact Fin.ext hcancel

/-- Core minimum principle for `(I - (1/4) wall1T4)`: if `(1/4) u(T_4 y) ≤ u y`, then `0 ≤ u y`. -/
theorem wall1T4_contraction_nonneg (spec : Wall1OpSpec) {n : ℕ} {u : Fin (3 ^ n) → ℝ}
    (hu : ∀ y, (1 / 4 : ℝ) * u (wall1T4 spec n y) ≤ u y) : ∀ y, 0 ≤ u y := by
  have hne : (Finset.univ : Finset (Fin (3 ^ n))).Nonempty :=
    ⟨⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
  obtain ⟨y₀, _, hy₀⟩ := Finset.exists_min_image Finset.univ u hne
  have h1 : u y₀ ≤ u (wall1T4 spec n y₀) := hy₀ (wall1T4 spec n y₀) (Finset.mem_univ _)
  have h0 : 0 ≤ u y₀ := by linarith [hu y₀]
  intro y; exact le_trans h0 (hy₀ y (Finset.mem_univ _))

theorem wall1T4_contraction_eq_zero (spec : Wall1OpSpec) {n : ℕ} {u : Fin (3 ^ n) → ℝ}
    (hu : ∀ y, u y = (1 / 4 : ℝ) * u (wall1T4 spec n y)) : ∀ y, u y = 0 := by
  have hge := wall1T4_contraction_nonneg spec (fun y => (hu y).ge)
  have hle := wall1T4_contraction_nonneg spec (u := fun y => -u y) (fun y => by linarith [hu y])
  intro y; linarith [hge y, hle y]

/-- Exact functional equation `wall1Step spec f y = (1/4) wall1Step spec f (T_4 y) + wall1Branch spec f y`. -/
theorem wall1Step_functional_eq (spec : Wall1OpSpec) {n : ℕ} (f : Fin (3 ^ n) → ℝ)
    (y : Fin (3 ^ (n + 1))) :
    wall1Step spec f y =
      (1 / 4 : ℝ) * wall1Step spec f (wall1T4 spec (n + 1) y) + wall1Branch spec f y := by
  let L := 3 ^ (n + 1)
  have hL_pos : 0 < L := Nat.pow_pos (by decide)
  have h1m_pos : (0 : ℝ) < 1 - (1 / 4 : ℝ) ^ L := by
    have : (1 / 4 : ℝ) ^ L < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hL_pos.ne'
    linarith
  let g : ℕ → ℝ := fun j => (1 / 4 : ℝ) ^ j * wall1Branch spec f (((wall1T4 spec (n + 1))^[j]) y)
  have hshift : (1 / 4 : ℝ) * wall1Trunc spec L f (wall1T4 spec (n + 1) y) =
      ∑ j ∈ Finset.range L, g (j + 1) := by
    unfold wall1Trunc; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hiter : ((wall1T4 spec (n + 1))^[j]) (wall1T4 spec (n + 1) y) =
        ((wall1T4 spec (n + 1))^[j + 1]) y := (Function.iterate_succ_apply _ _ _).symm
    dsimp only [g]; rw [hiter, pow_succ' (1 / 4 : ℝ) j, mul_assoc]
  have hmain : wall1Trunc spec L f y = ∑ j ∈ Finset.range L, g j := rfl
  have htel : (∑ j ∈ Finset.range L, g j) - (∑ j ∈ Finset.range L, g (j + 1)) = g 0 - g L := by
    have h := Finset.sum_range_sub' g L
    rw [Finset.sum_sub_distrib] at h; exact h
  have hg0 : g 0 = wall1Branch spec f y := by simp [g]
  have hgL : g L = (1 / 4 : ℝ) ^ L * wall1Branch spec f y := by
    dsimp only [g, L]; rw [wall1T4_iter_three_pow spec n y]
  have hdiff : wall1Step spec f y - (1 / 4 : ℝ) * wall1Step spec f (wall1T4 spec (n + 1) y) =
      wall1Branch spec f y := by
    unfold wall1Step
    change (1 - (1 / 4 : ℝ) ^ L)⁻¹ * wall1Trunc spec L f y -
      (1 / 4 : ℝ) * ((1 - (1 / 4 : ℝ) ^ L)⁻¹ * wall1Trunc spec L f (wall1T4 spec (n + 1) y)) = _
    rw [mul_left_comm (1 / 4 : ℝ), ← mul_sub, hmain, hshift, htel, hg0, hgL]
    have hfac : wall1Branch spec f y - (1 / 4 : ℝ) ^ L * wall1Branch spec f y =
        (1 - (1 / 4 : ℝ) ^ L) * wall1Branch spec f y := by ring
    rw [hfac, ← mul_assoc, inv_mul_cancel₀ h1m_pos.ne', one_mul]
  linarith only [hdiff]

theorem wall1Step_eq_of_spec (spec : Wall1OpSpec) {n : ℕ} {f : Fin (3 ^ n) → ℝ}
    {g : Fin (3 ^ (n + 1)) → ℝ}
    (hg : ∀ y, g y = (1 / 4 : ℝ) * g (wall1T4 spec (n + 1) y) + wall1Branch spec f y) :
    g = wall1Step spec f := by
  funext y
  have hz : ∀ z, g z - wall1Step spec f z = 0 :=
    wall1T4_contraction_eq_zero spec fun z => by linarith [hg z, wall1Step_functional_eq spec f z]
  linarith [hz y]

/-- Exact identification: `wall1Step k2Spec = taoK2Step`! -/
theorem wall1Step_k2Spec_eq_taoK2Step {n : ℕ} (f : Fin (3 ^ n) → ℝ) :
    wall1Step k2Spec f = taoK2Step f := by
  symm; apply wall1Step_eq_of_spec k2Spec
  intro y
  have h := taoK2Step_eq_quarter_T4_add_k2Branch f y
  have hT : wall1T4 k2Spec (n + 1) y = T4Map (n + 1) y := rfl
  have hB : wall1Branch k2Spec f y = k2Branch f y := by
    unfold wall1Branch k2Branch k2Spec; simp only [add_zero]
  rw [hT, hB]; exact h

theorem wall1Iter_k2Spec_eq_k2Iter (k : ℕ) {n : ℕ} (f : Fin (3 ^ n) → ℝ) :
    wall1Iter k2Spec k f = k2Iter k f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change wall1Step k2Spec (wall1Iter k2Spec k f) = taoK2Step (k2Iter k f)
    rw [ih, wall1Step_k2Spec_eq_taoK2Step]

theorem wall1Density_k2Spec_eq_hm (k : ℕ) : wall1Density k2Spec k = hm k := by
  induction k with
  | zero =>
    funext y; unfold wall1Density hm; simp [wall1Iter, taoDensity_one_eq_one]
  | succ k ih =>
    funext y
    have hstep : wall1Density k2Spec (k + 1) y = taoK2Step (wall1Density k2Spec k) y := by
      unfold wall1Density
      change wall1Step k2Spec (wall1Iter k2Spec k (fun _ => (1 : ℝ))) ⟨y.val, _⟩ =
        taoK2Step (fun x => wall1Iter k2Spec k (fun _ => (1 : ℝ)) ⟨x.val, _⟩) y
      rw [wall1Step_k2Spec_eq_taoK2Step]
      have hcongr : ∀ {a b : ℕ} (hab : a = b) (g : Fin (3 ^ a) → ℝ) (z : Fin (3 ^ (b + 1))),
          taoK2Step (fun x : Fin (3 ^ b) => g ⟨x.val, hab ▸ x.isLt⟩) z =
          taoK2Step g ⟨z.val, (congrArg (· + 1) hab).symm ▸ z.isLt⟩ := by
        intro a b hab g z; subst hab; rfl
      exact (hcongr (zero_add k) (wall1Iter k2Spec k (n := 0) (fun _ => 1)) y).symm
    rw [hstep, ih]
    unfold hm; rw [← taoK2Step_taoDensity k]

/-- Exact identification: `wall1Step syr3Spec` matches `aSyrStep 3` on `ZMod (3^(n+1))`! -/
theorem wall1Step_syr3Spec_eq_aSyrStep {n : ℕ} (f : ZMod (3 ^ n) → ℝ) (y : ZMod (3 ^ (n + 1))) :
    wall1Step syr3Spec (fun x : Fin (3 ^ n) => f (x.val : ZMod (3 ^ n))) (zmodToFin3 (n + 1) y) =
      aSyrStep 3 n f y := by
  have hord3 : aOrder 3 = 2 := by
    unfold aOrder
    have h2 : (2 : ZMod 3) ^ 2 = 1 := by decide
    have hne1 : (2 : ZMod 3) ^ 1 ≠ 1 := by decide
    have hdvd : orderOf (2 : ZMod 3) ∣ 2 := orderOf_dvd_of_pow_eq_one h2
    have hpos : 0 < orderOf (2 : ZMod 3) := aOrder_pos (by decide) (by decide)
    have hle : orderOf (2 : ZMod 3) ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hne : orderOf (2 : ZMod 3) ≠ 1 := fun h1 => hne1 (by simpa [h1] using pow_orderOf_eq_one (2 : ZMod 3))
    omega
  have hfun : (fun z : Fin (3 ^ (n + 1)) => aSyrStep 3 n f (z.val : ZMod (3 ^ (n + 1)))) =
      wall1Step syr3Spec (fun x : Fin (3 ^ n) => f (x.val : ZMod (3 ^ n))) := by
    apply wall1Step_eq_of_spec syr3Spec
    intro z
    have hfe := aSyrStep_functional_eq (a := 3) (by decide) (by decide) n f (z.val : ZMod (3 ^ (n + 1)))
    rw [hord3] at hfe
    have hpow4 : ((2 : ℝ)⁻¹ ^ 2) = (1 / 4 : ℝ) := by norm_num
    have hT4 : ((wall1T4 syr3Spec (n + 1) z).val : ZMod (3 ^ (n + 1))) =
        (2 : ZMod (3 ^ (n + 1))) ^ 2 * (z.val : ZMod (3 ^ (n + 1))) := by
      change (((4 * z.val + 0) % 3 ^ (n + 1) : ℕ) : ZMod (3 ^ (n + 1))) = _
      rw [add_zero, ZMod.natCast_mod]; push_cast; ring
    have hBr : aBranch 3 n f (z.val : ZMod (3 ^ (n + 1))) =
        wall1Branch syr3Spec (fun x : Fin (3 ^ n) => f (x.val : ZMod (3 ^ n))) z := by
      unfold aBranch wall1Branch syr3Spec
      have hzval : ((z.val : ZMod (3 ^ (n + 1)))).val = z.val := ZMod.val_natCast_of_lt z.isLt
      have hfin2 : ∑ r : Fin (aOrder 3),
            (if (z.val : ZMod (3 ^ (n + 1))).val % 3 = aResClass 3 r then
              ((3 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (r.val + 1) * f (aPreBranch 3 n r (z.val : ZMod (3 ^ (n + 1))))
            else 0) =
          (if z.val % 3 = aResClass 3 ⟨0, by rw [hord3]; decide⟩ then
              (3 : ℝ) * (2 : ℝ)⁻¹ ^ 1 * f (aPreBranch 3 n ⟨0, by rw [hord3]; decide⟩ (z.val : ZMod (3 ^ (n + 1))))
            else 0) +
          (if z.val % 3 = aResClass 3 ⟨1, by rw [hord3]; decide⟩ then
              (3 : ℝ) * (2 : ℝ)⁻¹ ^ 2 * f (aPreBranch 3 n ⟨1, by rw [hord3]; decide⟩ (z.val : ZMod (3 ^ (n + 1))))
            else 0) := by
        rw [← Equiv.sum_comp (finCongr hord3).symm, Fin.sum_univ_two]
        simp only [hzval, finCongr_symm_apply, Fin.val_cast, Fin.val_zero, Fin.val_one, Nat.cast_ofNat]
        rfl
      have hinv2 : (2 : ZMod 3)⁻¹ = 2 := by
        have h : (2 : ZMod 3) * (2 : ZMod 3)⁻¹ = 1 :=
          ZMod.mul_inv_of_unit 2 ((ZMod.isUnit_iff_coprime 2 3).mpr (by decide))
        have h22 : (2 : ZMod 3) * 2 = 1 := by decide
        have heq : (2 : ZMod 3) * (2 : ZMod 3)⁻¹ = (2 : ZMod 3) * 2 := h.trans h22.symm
        exact ((ZMod.isUnit_iff_coprime 2 3).mpr (by decide)).mul_left_cancel heq
      have hc0 : aResClass 3 ⟨0, by rw [hord3]; decide⟩ = 2 := by
        unfold aResClass; simp only [zero_add, pow_one, hinv2]; decide
      have hc1 : aResClass 3 ⟨1, by rw [hord3]; decide⟩ = 1 := by
        unfold aResClass; simp only [hinv2]; decide
      rw [hfin2, hc0, hc1]
      have hpre0 : z.val % 3 = 2 →
          aPreBranch 3 n ⟨0, by rw [hord3]; decide⟩ (z.val : ZMod (3 ^ (n + 1))) =
          (((2 * (z.val / 3) + 1) % 3 ^ n : ℕ) : ZMod (3 ^ n)) := by
        intro hm2; unfold aPreBranch; simp only [hzval, hc0, ZMod.natCast_mod]
        norm_num [Nat.cast_add, Nat.cast_mul]
      have hpre1 : z.val % 3 = 1 →
          aPreBranch 3 n ⟨1, by rw [hord3]; decide⟩ (z.val : ZMod (3 ^ (n + 1))) =
          (((4 * (z.val / 3) + 1) % 3 ^ n : ℕ) : ZMod (3 ^ n)) := by
        intro hm1; unfold aPreBranch; simp only [hzval, hc1, ZMod.natCast_mod]
        norm_num [Nat.cast_add, Nat.cast_mul]
      have hmod : z.val % 3 = 0 ∨ z.val % 3 = 1 ∨ z.val % 3 = 2 := by omega
      rcases hmod with hm0 | hm1 | hm2
      · simp [hm0]
      · simp only [hm1, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, zero_add, hpre1 hm1]; norm_num
      · simp only [hm2, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, add_zero, hpre0 hm2]; norm_num
    rw [hT4, ← hBr, ← hpow4]; exact hfe
  have hy := congrFun hfun (zmodToFin3 (n + 1) y)
  dsimp only [zmodToFin3] at hy
  rw [ZMod.natCast_zmod_val] at hy
  exact hy.symm

/-! ### 0.3 Linearity, Positivity, Mass Conservation, Truncation, Tiling, and Projection Commutation -/

theorem wall1Branch_add (spec : Wall1OpSpec) {n : ℕ} (f g : Fin (3 ^ n) → ℝ) (y : Fin (3 ^ (n + 1))) :
    wall1Branch spec (fun x => f x + g x) y = wall1Branch spec f y + wall1Branch spec g y := by
  unfold wall1Branch; split_ifs <;> ring

theorem wall1Branch_smul (spec : Wall1OpSpec) {n : ℕ} (c : ℝ) (f : Fin (3 ^ n) → ℝ) (y : Fin (3 ^ (n + 1))) :
    wall1Branch spec (fun x => c * f x) y = c * wall1Branch spec f y := by
  unfold wall1Branch; split_ifs <;> ring

theorem wall1Branch_mono (spec : Wall1OpSpec) {n : ℕ} {f g : Fin (3 ^ n) → ℝ} (h : ∀ x, f x ≤ g x)
    (y : Fin (3 ^ (n + 1))) : wall1Branch spec f y ≤ wall1Branch spec g y := by
  unfold wall1Branch; split_ifs
  · exact mul_le_mul_of_nonneg_left (h _) (by norm_num)
  · exact mul_le_mul_of_nonneg_left (h _) (by norm_num)
  · exact le_rfl

theorem wall1Branch_abs (spec : Wall1OpSpec) {n : ℕ} (f : Fin (3 ^ n) → ℝ) (y : Fin (3 ^ (n + 1))) :
    |wall1Branch spec f y| = wall1Branch spec (fun x => |f x|) y := by
  unfold wall1Branch; split_ifs
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  · exact abs_zero

theorem wall1Step_add (spec : Wall1OpSpec) {n : ℕ} (f g : Fin (3 ^ n) → ℝ) :
    wall1Step spec (fun x => f x + g x) = fun y => wall1Step spec f y + wall1Step spec g y := by
  symm; apply wall1Step_eq_of_spec spec
  intro y; rw [wall1Branch_add]
  linarith [wall1Step_functional_eq spec f y, wall1Step_functional_eq spec g y]

theorem wall1Step_smul (spec : Wall1OpSpec) {n : ℕ} (c : ℝ) (f : Fin (3 ^ n) → ℝ) :
    wall1Step spec (fun x => c * f x) = fun y => c * wall1Step spec f y := by
  symm; apply wall1Step_eq_of_spec spec
  intro y; rw [wall1Branch_smul, wall1Step_functional_eq spec f y]; ring

theorem wall1Step_sub (spec : Wall1OpSpec) {n : ℕ} (f g : Fin (3 ^ n) → ℝ) :
    wall1Step spec (fun x => f x - g x) = fun y => wall1Step spec f y - wall1Step spec g y := by
  have h1 : (fun x => f x - g x) = fun x => f x + (-1 : ℝ) * g x := by funext x; ring
  rw [h1, wall1Step_add, wall1Step_smul]; funext y; ring

theorem wall1Step_mono (spec : Wall1OpSpec) {n : ℕ} {f g : Fin (3 ^ n) → ℝ} (h : ∀ x, f x ≤ g x)
    (y : Fin (3 ^ (n + 1))) : wall1Step spec f y ≤ wall1Step spec g y := by
  have hnn : ∀ z, 0 ≤ wall1Step spec g z - wall1Step spec f z :=
    wall1T4_contraction_nonneg spec fun z => by
      linarith [wall1Step_functional_eq spec f z, wall1Step_functional_eq spec g z,
        wall1Branch_mono spec h z]
  linarith [hnn y]

theorem wall1Step_zero (spec : Wall1OpSpec) (n : ℕ) :
    wall1Step spec (fun _ : Fin (3 ^ n) => (0 : ℝ)) = fun _ => 0 := by
  symm; apply wall1Step_eq_of_spec spec; intro y; unfold wall1Branch; split_ifs <;> ring

theorem wall1Step_nonneg (spec : Wall1OpSpec) {n : ℕ} {f : Fin (3 ^ n) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (y : Fin (3 ^ (n + 1))) : 0 ≤ wall1Step spec f y := by
  have h := wall1Step_mono spec hf y
  rw [wall1Step_zero] at h; exact h

theorem wall1Iter_add (spec : Wall1OpSpec) (k : ℕ) {n : ℕ} (f g : Fin (3 ^ n) → ℝ) :
    wall1Iter spec k (fun x => f x + g x) = fun y => wall1Iter spec k f y + wall1Iter spec k g y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change wall1Step spec (wall1Iter spec k (fun x => f x + g x)) = _
    rw [ih, wall1Step_add]; rfl

theorem wall1Iter_smul (spec : Wall1OpSpec) (k : ℕ) {n : ℕ} (c : ℝ) (f : Fin (3 ^ n) → ℝ) :
    wall1Iter spec k (fun x => c * f x) = fun y => c * wall1Iter spec k f y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change wall1Step spec (wall1Iter spec k (fun x => c * f x)) = _
    rw [ih, wall1Step_smul]; rfl

theorem wall1Iter_sub (spec : Wall1OpSpec) (k : ℕ) {n : ℕ} (f g : Fin (3 ^ n) → ℝ) :
    wall1Iter spec k (fun x => f x - g x) = fun y => wall1Iter spec k f y - wall1Iter spec k g y := by
  have h1 : (fun x => f x - g x) = fun x => f x + (-1 : ℝ) * g x := by funext x; ring
  rw [h1, wall1Iter_add, wall1Iter_smul]; funext y; ring

theorem wall1Iter_mono (spec : Wall1OpSpec) (k : ℕ) {n : ℕ} {f g : Fin (3 ^ n) → ℝ}
    (h : ∀ x, f x ≤ g x) (y : Fin (3 ^ (n + k))) :
    wall1Iter spec k f y ≤ wall1Iter spec k g y := by
  induction k with
  | zero => exact h y
  | succ k ih => exact wall1Step_mono spec ih y

theorem wall1Iter_nonneg (spec : Wall1OpSpec) (k : ℕ) {n : ℕ} {f : Fin (3 ^ n) → ℝ}
    (hf : ∀ x, 0 ≤ f x) (y : Fin (3 ^ (n + k))) : 0 ≤ wall1Iter spec k f y := by
  induction k with
  | zero => exact hf y
  | succ k ih => exact wall1Step_nonneg spec ih y

/-- Exact `L^p` expectation of `wall1Branch spec f` for ANY nonnegative `f` and `p > 0`:
`𝔼[(wall1Branch spec f)^p] = (1/3) * ((3/4)^p + (3/2)^p) * 𝔼[f^p]`. -/
theorem taoHaarAvg_wall1Branch_rpow (spec : Wall1OpSpec) {n : ℕ} {f : Fin (3 ^ n) → ℝ}
    (hf : ∀ x, 0 ≤ f x) {p : ℝ} (hp : 0 < p) :
    taoHaarAvg (fun y : Fin (3 ^ (n + 1)) => (wall1Branch spec f y) ^ p) =
      ((1 / 3 : ℝ) * ((3 / 4 : ℝ) ^ p + (3 / 2 : ℝ) ^ p)) *
        taoHaarAvg (fun x : Fin (3 ^ n) => (f x) ^ p) := by
  let e3 : Fin (3 ^ n) × Fin 3 ≃ Fin (3 ^ (n + 1)) :=
    { toFun := fun qr => ⟨3 * qr.1.val + qr.2.val, by
        have h1 := qr.1.isLt; have h2 := qr.2.isLt; rw [pow_succ']; omega⟩
      invFun := fun y => (⟨y.val / 3, by
        have hy : y.val < 3 * 3 ^ n := by simpa [pow_succ'] using y.isLt
        omega⟩, ⟨y.val % 3, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun ⟨q, r⟩ => by
        apply Prod.ext <;> apply Fin.ext
        · change (3 * q.val + r.val) / 3 = q.val
          rw [Nat.mul_add_div (by decide : 0 < 3), Nat.div_eq_of_lt r.isLt, add_zero]
        · change (3 * q.val + r.val) % 3 = r.val
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      right_inv := fun y => by apply Fin.ext; exact Nat.div_add_mod y.val 3 }
  unfold taoHaarAvg
  rw [← Equiv.sum_comp e3, Fintype.sum_prod_type]
  have hinner : ∀ q : Fin (3 ^ n),
      ∑ r : Fin 3, (wall1Branch spec f (e3 (q, r))) ^ p =
        (3 / 4 : ℝ) ^ p * (f ⟨(4 * q.val + spec.c1) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ p +
        (3 / 2 : ℝ) ^ p * (f ⟨(2 * q.val + spec.c2) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ p := by
    intro q
    set r0F : Fin 3 := ⟨spec.r0, spec.hr0⟩
    set r2F : Fin 3 := ⟨spec.r2, spec.hr2⟩
    have hr02 : r0F ≠ r2F := fun h => spec.hne (congrArg Fin.val h)
    have hval_r : ∀ r : Fin 3,
        (wall1Branch spec f (e3 (q, r))) ^ p =
          if r = r0F then (3 / 4 : ℝ) ^ p * (f ⟨(4 * q.val + spec.c1) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ p
          else if r = r2F then (3 / 2 : ℝ) ^ p * (f ⟨(2 * q.val + spec.c2) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ p
          else 0 := by
      intro r
      have hm : (3 * q.val + r.val) % 3 = r.val := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      have hd : (3 * q.val + r.val) / 3 = q.val := by
        rw [Nat.mul_add_div (by decide : 0 < 3), Nat.div_eq_of_lt r.isLt, add_zero]
      unfold wall1Branch; simp only [e3, Equiv.coe_fn_mk, hm, hd]
      by_cases h0 : r = r0F
      · subst h0; simp only [r0F, ↓reduceIte]; exact Real.mul_rpow (by norm_num) (hf _)
      · have h0v : r.val ≠ spec.r0 := fun h => h0 (Fin.ext h)
        by_cases h2 : r = r2F
        · subst h2; simp only [h0, h0v, r2F, ↓reduceIte]; exact Real.mul_rpow (by norm_num) (hf _)
        · have h2v : r.val ≠ spec.r2 := fun h => h2 (Fin.ext h)
          simp only [h0, h0v, h2, h2v, ↓reduceIte, Real.zero_rpow hp.ne']
    have hsplit : ∀ r : Fin 3,
        (if r = r0F then (3 / 4 : ℝ) ^ p * (f ⟨(4 * q.val + spec.c1) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ p
         else if r = r2F then (3 / 2 : ℝ) ^ p * (f ⟨(2 * q.val + spec.c2) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ p
         else 0) =
        (if r = r0F then (3 / 4 : ℝ) ^ p * (f ⟨(4 * q.val + spec.c1) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ p else 0) +
        (if r = r2F then (3 / 2 : ℝ) ^ p * (f ⟨(2 * q.val + spec.c2) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ p else 0) := by
      intro r; by_cases h0 : r = r0F
      · subst h0; simp only [hr02, ↓reduceIte, add_zero]
      · simp only [h0, ↓reduceIte, zero_add]
    simp_rw [hval_r, hsplit, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hbij4 := affine_mul_add_bijective (n := n) (a := 4) (b := spec.c1) (by decide)
  have hbij2 := affine_mul_add_bijective (n := n) (a := 2) (b := spec.c2) (by decide)
  have hsum4 : ∑ q : Fin (3 ^ n), (f ⟨(4 * q.val + spec.c1) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ p =
      ∑ x : Fin (3 ^ n), (f x) ^ p := Fintype.sum_bijective _ hbij4 _ _ (fun _ => rfl)
  have hsum2 : ∑ q : Fin (3 ^ n), (f ⟨(2 * q.val + spec.c2) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ p =
      ∑ x : Fin (3 ^ n), (f x) ^ p := Fintype.sum_bijective _ hbij2 _ _ (fun _ => rfl)
  rw [hsum4, hsum2]
  have hpowR : ((3 ^ (n + 1) : ℕ) : ℝ) = 3 * ((3 ^ n : ℕ) : ℝ) := by rw [pow_succ']; push_cast; ring
  rw [hpowR]; ring

/-- Exact expectation of `wall1Branch spec f`: `𝔼[wall1Branch spec f] = (3 / 4) * 𝔼[f]`. -/
theorem taoHaarAvg_wall1Branch (spec : Wall1OpSpec) {n : ℕ} (f : Fin (3 ^ n) → ℝ) :
    taoHaarAvg (wall1Branch spec f) = (3 / 4 : ℝ) * taoHaarAvg f := by
  let e3 : Fin (3 ^ n) × Fin 3 ≃ Fin (3 ^ (n + 1)) :=
    { toFun := fun qr => ⟨3 * qr.1.val + qr.2.val, by
        have h1 := qr.1.isLt; have h2 := qr.2.isLt; rw [pow_succ']; omega⟩
      invFun := fun y => (⟨y.val / 3, by
        have hy : y.val < 3 * 3 ^ n := by simpa [pow_succ'] using y.isLt
        omega⟩, ⟨y.val % 3, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun ⟨q, r⟩ => by
        apply Prod.ext <;> apply Fin.ext
        · change (3 * q.val + r.val) / 3 = q.val
          rw [Nat.mul_add_div (by decide : 0 < 3), Nat.div_eq_of_lt r.isLt, add_zero]
        · change (3 * q.val + r.val) % 3 = r.val
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      right_inv := fun y => by apply Fin.ext; exact Nat.div_add_mod y.val 3 }
  unfold taoHaarAvg
  rw [← Equiv.sum_comp e3, Fintype.sum_prod_type]
  have hinner : ∀ q : Fin (3 ^ n),
      ∑ r : Fin 3, wall1Branch spec f (e3 (q, r)) =
        (3 / 4 : ℝ) * f ⟨(4 * q.val + spec.c1) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ +
        (3 / 2 : ℝ) * f ⟨(2 * q.val + spec.c2) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
    intro q
    set r0F : Fin 3 := ⟨spec.r0, spec.hr0⟩
    set r2F : Fin 3 := ⟨spec.r2, spec.hr2⟩
    have hr02 : r0F ≠ r2F := fun h => spec.hne (congrArg Fin.val h)
    have hval_r : ∀ r : Fin 3,
        wall1Branch spec f (e3 (q, r)) =
          (if r = r0F then (3 / 4 : ℝ) * f ⟨(4 * q.val + spec.c1) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ else 0) +
          (if r = r2F then (3 / 2 : ℝ) * f ⟨(2 * q.val + spec.c2) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ else 0) := by
      intro r
      have hm : (3 * q.val + r.val) % 3 = r.val := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      have hd : (3 * q.val + r.val) / 3 = q.val := by
        rw [Nat.mul_add_div (by decide : 0 < 3), Nat.div_eq_of_lt r.isLt, add_zero]
      unfold wall1Branch; simp only [e3, Equiv.coe_fn_mk, hm, hd]
      by_cases h0 : r = r0F
      · subst h0; simp only [r0F, hr02, ↓reduceIte, add_zero]
      · have h0v : r.val ≠ spec.r0 := fun h => h0 (Fin.ext h)
        by_cases h2 : r = r2F
        · subst h2; simp only [h0, h0v, r2F, ↓reduceIte, zero_add]
        · have h2v : r.val ≠ spec.r2 := fun h => h2 (Fin.ext h)
          simp only [h0, h0v, h2, h2v, ↓reduceIte, add_zero]
    simp_rw [hval_r, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hbij4 := affine_mul_add_bijective (n := n) (a := 4) (b := spec.c1) (by decide)
  have hbij2 := affine_mul_add_bijective (n := n) (a := 2) (b := spec.c2) (by decide)
  have hsum4 : ∑ q : Fin (3 ^ n), f ⟨(4 * q.val + spec.c1) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ =
      ∑ x : Fin (3 ^ n), f x := Fintype.sum_bijective _ hbij4 _ _ (fun _ => rfl)
  have hsum2 : ∑ q : Fin (3 ^ n), f ⟨(2 * q.val + spec.c2) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ =
      ∑ x : Fin (3 ^ n), f x := Fintype.sum_bijective _ hbij2 _ _ (fun _ => rfl)
  rw [hsum4, hsum2]
  have hpowR : ((3 ^ (n + 1) : ℕ) : ℝ) = 3 * ((3 ^ n : ℕ) : ℝ) := by rw [pow_succ']; push_cast; ring
  rw [hpowR]; ring

/-- Exact mass conservation: `𝔼[wall1Step spec f] = 𝔼[f]` and `𝔼[wall1Iter spec k f] = 𝔼[f]`. -/
theorem taoHaarAvg_wall1Step (spec : Wall1OpSpec) {n : ℕ} (f : Fin (3 ^ n) → ℝ) :
    taoHaarAvg (wall1Step spec f) = taoHaarAvg f := by
  have hfun : wall1Step spec f = fun y => (1 / 4 : ℝ) * wall1Step spec f (wall1T4 spec (n + 1) y) + wall1Branch spec f y :=
    funext (wall1Step_functional_eq spec f)
  have havg : taoHaarAvg (wall1Step spec f) =
      (1 / 4 : ℝ) * taoHaarAvg (fun y => wall1Step spec f (wall1T4 spec (n + 1) y)) + taoHaarAvg (wall1Branch spec f) := by
    conv_lhs => rw [hfun]
    rw [taoHaarAvg_add, taoHaarAvg_const_mul]
  rw [taoHaarAvg_comp_wall1T4, taoHaarAvg_wall1Branch] at havg
  linarith

theorem taoHaarAvg_wall1Iter (spec : Wall1OpSpec) (k : ℕ) {n : ℕ} (f : Fin (3 ^ n) → ℝ) :
    taoHaarAvg (wall1Iter spec k f) = taoHaarAvg f := by
  induction k with
  | zero => rfl
  | succ k ih => exact (taoHaarAvg_wall1Step spec _).trans ih

/-- Exact `L^p` operator bound for `wall1Step spec` (`p ≥ 1`): `‖wall1Step spec f‖_p ≤ 2 * ‖f‖_p`! -/
theorem lpNorm_wall1Step_le (spec : Wall1OpSpec) {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (f : Fin (3 ^ n) → ℝ) :
    lpNorm p (wall1Step spec f) ≤ 2 * lpNorm p f := by
  have hp0 : 0 < p := by linarith
  have hfun : wall1Step spec f = fun y => (1 / 4 : ℝ) * wall1Step spec f (wall1T4 spec (n + 1) y) + wall1Branch spec f y :=
    funext (wall1Step_functional_eq spec f)
  have htri : lpNorm p (wall1Step spec f) ≤
      lpNorm p (fun y => (1 / 4 : ℝ) * wall1Step spec f (wall1T4 spec (n + 1) y)) + lpNorm p (wall1Branch spec f) := by
    conv_lhs => rw [hfun]
    exact lpNorm_add_le hp _ _
  have hshift : lpNorm p (fun y => (1 / 4 : ℝ) * wall1Step spec f (wall1T4 spec (n + 1) y)) =
      (1 / 4 : ℝ) * lpNorm p (wall1Step spec f) := by
    rw [lpNorm_smul hp0, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    congr 1; unfold lpNorm lpMeanPow
    exact congrArg (· ^ (1 / p)) (taoHaarAvg_comp_wall1T4 spec (fun y => |wall1Step spec f y| ^ p))
  have hbr : lpNorm p (wall1Branch spec f) ≤ (3 / 2 : ℝ) * lpNorm p f := by
    have hpow : lpMeanPow p (wall1Branch spec f) =
        ((1 / 3 : ℝ) * ((3 / 4 : ℝ) ^ p + (3 / 2 : ℝ) ^ p)) * lpMeanPow p f := by
      unfold lpMeanPow
      have habs : (fun y => |wall1Branch spec f y| ^ p) = fun y => (wall1Branch spec (fun x => |f x|) y) ^ p := by
        funext y; rw [wall1Branch_abs]
      rw [habs, taoHaarAvg_wall1Branch_rpow spec (fun x => abs_nonneg (f x)) hp0]
    have hc_le : (1 / 3 : ℝ) * ((3 / 4 : ℝ) ^ p + (3 / 2 : ℝ) ^ p) ≤ (3 / 2 : ℝ) ^ p := by
      have h1 : (3 / 4 : ℝ) ^ p ≤ (3 / 2 : ℝ) ^ p := Real.rpow_le_rpow (by norm_num) (by norm_num) hp0.le
      have h2 : 0 ≤ (3 / 2 : ℝ) ^ p := by positivity
      linarith
    have hmp : lpMeanPow p (wall1Branch spec f) ≤ (3 / 2 : ℝ) ^ p * lpMeanPow p f := by
      rw [hpow]; exact mul_le_mul_of_nonneg_right hc_le (lpMeanPow_nonneg p f)
    unfold lpNorm
    calc (lpMeanPow p (wall1Branch spec f)) ^ (1 / p)
        ≤ ((3 / 2 : ℝ) ^ p * lpMeanPow p f) ^ (1 / p) :=
          Real.rpow_le_rpow (lpMeanPow_nonneg p _) hmp (by positivity)
      _ = ((3 / 2 : ℝ) ^ p) ^ (1 / p) * (lpMeanPow p f) ^ (1 / p) :=
          Real.mul_rpow (by positivity) (lpMeanPow_nonneg p f)
      _ = (3 / 2 : ℝ) * (lpMeanPow p f) ^ (1 / p) := by
          rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hp0.ne', Real.rpow_one]
  rw [hshift] at htri
  linarith

theorem lpNorm_wall1Iter_le (spec : Wall1OpSpec) (k : ℕ) {p : ℝ} (hp : 1 ≤ p) {n : ℕ}
    (f : Fin (3 ^ n) → ℝ) :
    lpNorm p (wall1Iter spec k f) ≤ (2 : ℝ) ^ k * lpNorm p f := by
  induction k with
  | zero => simp [wall1Iter]
  | succ k ih =>
    calc lpNorm p (wall1Step spec (wall1Iter spec k f))
        ≤ 2 * lpNorm p (wall1Iter spec k f) := lpNorm_wall1Step_le spec hp _
      _ ≤ 2 * ((2 : ℝ) ^ k * lpNorm p f) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (2 : ℝ) ^ (k + 1) * lpNorm p f := by rw [pow_succ']; ring

/-- Exact `V`-step resolvent remainder identity:
`wall1Step spec f y - wall1Trunc spec V f y = (1 / 4)^V * wall1Step spec f (T_4^V y)`! -/
theorem wall1Step_sub_trunc_eq (spec : Wall1OpSpec) (V : ℕ) {n : ℕ} (f : Fin (3 ^ n) → ℝ)
    (y : Fin (3 ^ (n + 1))) :
    wall1Step spec f y - wall1Trunc spec V f y =
      (1 / 4 : ℝ) ^ V * wall1Step spec f (((wall1T4 spec (n + 1))^[V]) y) := by
  induction V with
  | zero => simp [wall1Trunc]
  | succ V ih =>
    unfold wall1Trunc
    rw [Finset.sum_range_succ]
    have hfe := wall1Step_functional_eq spec f (((wall1T4 spec (n + 1))^[V]) y)
    have hV1 : wall1T4 spec (n + 1) (((wall1T4 spec (n + 1))^[V]) y) = ((wall1T4 spec (n + 1))^[V + 1]) y :=
      (Function.iterate_succ_apply' (wall1T4 spec (n + 1)) V y).symm
    rw [hV1] at hfe
    have hV : wall1Step spec f y - ∑ j ∈ Finset.range V, (1 / 4 : ℝ) ^ j * wall1Branch spec f (((wall1T4 spec (n + 1))^[j]) y) =
        (1 / 4 : ℝ) ^ V * wall1Step spec f (((wall1T4 spec (n + 1))^[V]) y) := ih
    rw [hfe] at hV; rw [pow_succ (1 / 4 : ℝ) V]; linarith only [hV]

/-- Uniform-in-`n` `L^p` truncation error bound: `‖K_spec f - K_{≤ V} f‖_p ≤ 2 * (1/4)^V * ‖f‖_p`! -/
theorem lpNorm_wall1Step_sub_trunc_le (spec : Wall1OpSpec) (V : ℕ) {p : ℝ} (hp : 1 ≤ p) {n : ℕ}
    (f : Fin (3 ^ n) → ℝ) :
    lpNorm p (fun y => wall1Step spec f y - wall1Trunc spec V f y) ≤
      2 * (1 / 4 : ℝ) ^ V * lpNorm p f := by
  have hp0 : 0 < p := by linarith
  have hfun : (fun y => wall1Step spec f y - wall1Trunc spec V f y) =
      fun y => (1 / 4 : ℝ) ^ V * wall1Step spec f (((wall1T4 spec (n + 1))^[V]) y) :=
    funext (wall1Step_sub_trunc_eq spec V f)
  have hiter_avg : ∀ (j : ℕ) (g : Fin (3 ^ (n + 1)) → ℝ),
      taoHaarAvg (fun y => g (((wall1T4 spec (n + 1))^[j]) y)) = taoHaarAvg g := by
    intro j; induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro g
      have hf : (fun y => g (((wall1T4 spec (n + 1))^[j + 1]) y)) =
          fun y => g (((wall1T4 spec (n + 1))^[j]) (wall1T4 spec (n + 1) y)) := by
        funext y; rw [Function.iterate_succ_apply]
      rw [hf, taoHaarAvg_comp_wall1T4 spec (fun y => g (((wall1T4 spec (n + 1))^[j]) y)), ih]
  rw [hfun, lpNorm_smul hp0, abs_of_pos (by positivity : (0 : ℝ) < (1 / 4 : ℝ) ^ V)]
  have hnorm_eq : lpNorm p (fun y => wall1Step spec f (((wall1T4 spec (n + 1))^[V]) y)) =
      lpNorm p (wall1Step spec f) := by
    unfold lpNorm lpMeanPow; rw [hiter_avg V (fun y => |wall1Step spec f y| ^ p)]
  rw [hnorm_eq]
  have hbd := lpNorm_wall1Step_le spec hp f
  have h4nn : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ V := by positivity
  nlinarith

theorem lpNorm_wall1Trunc_le (spec : Wall1OpSpec) (V : ℕ) {p : ℝ} (hp : 1 ≤ p) {n : ℕ}
    (f : Fin (3 ^ n) → ℝ) :
    lpNorm p (wall1Trunc spec V f) ≤ 4 * lpNorm p f := by
  have h1 := lpNorm_sub_le hp (wall1Step spec f) (fun y => wall1Step spec f y - wall1Trunc spec V f y)
  have hrew : (fun y => wall1Step spec f y - (wall1Step spec f y - wall1Trunc spec V f y)) = wall1Trunc spec V f := by
    funext y; ring
  rw [hrew] at h1
  have h2 := lpNorm_wall1Step_le spec hp f
  have h3 := lpNorm_wall1Step_sub_trunc_le spec V hp f
  have h4le : (1 / 4 : ℝ) ^ V ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hnn : 0 ≤ lpNorm p f := lpNorm_nonneg p f
  nlinarith

theorem wall1Trunc_sub (spec : Wall1OpSpec) (V : ℕ) {n : ℕ} (f g : Fin (3 ^ n) → ℝ) :
    wall1Trunc spec V (fun x => f x - g x) = fun y => wall1Trunc spec V f y - wall1Trunc spec V g y := by
  funext y; unfold wall1Trunc
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hb : wall1Branch spec (fun x => f x - g x) (((wall1T4 spec (n + 1))^[j]) y) =
      wall1Branch spec f (((wall1T4 spec (n + 1))^[j]) y) - wall1Branch spec g (((wall1T4 spec (n + 1))^[j]) y) := by
    have h1 : (fun x => f x - g x) = fun x => f x + (-1 : ℝ) * g x := by funext x; ring
    rw [h1, wall1Branch_add, wall1Branch_smul]; ring
  rw [hb]; ring

/-- Uniform-in-`n` `k`-step `L^p` truncation error:
`‖K_spec^k f - K_{≤ V}^k f‖_p ≤ 6^k * (1/4)^V * ‖f‖_p` (vanishing exponentially in `V`!)! -/
theorem lpNorm_wall1Iter_sub_truncIter_le (spec : Wall1OpSpec) (V k : ℕ) {p : ℝ} (hp : 1 ≤ p)
    {n : ℕ} (f : Fin (3 ^ n) → ℝ) :
    lpNorm p (fun y => wall1Iter spec k f y - wall1TruncIter spec V k f y) ≤
      (6 : ℝ) ^ k * (1 / 4 : ℝ) ^ V * lpNorm p f := by
  induction k with
  | zero =>
    have h0 : (fun y : Fin (3 ^ (n + 0)) => wall1Iter spec 0 f y - wall1TruncIter spec V 0 f y) = fun _ => 0 := by
      funext y; simp [wall1Iter, wall1TruncIter]
    rw [h0, lpNorm_const (by linarith), abs_zero]
    exact mul_nonneg (by positivity) (lpNorm_nonneg p f)
  | succ k ih =>
    have hsplit : (fun y => wall1Step spec (wall1Iter spec k f) y - wall1Trunc spec V (wall1TruncIter spec V k f) y) =
        fun y => (wall1Step spec (wall1Iter spec k f) y - wall1Trunc spec V (wall1Iter spec k f) y) +
          wall1Trunc spec V (fun x => wall1Iter spec k f x - wall1TruncIter spec V k f x) y := by
      funext y; rw [wall1Trunc_sub]; ring
    change lpNorm p (fun y => wall1Step spec (wall1Iter spec k f) y - wall1Trunc spec V (wall1TruncIter spec V k f) y) ≤ _
    rw [hsplit]
    have htri := lpNorm_add_le hp
      (fun y => wall1Step spec (wall1Iter spec k f) y - wall1Trunc spec V (wall1Iter spec k f) y)
      (wall1Trunc spec V (fun x => wall1Iter spec k f x - wall1TruncIter spec V k f x))
    have h1 := lpNorm_wall1Step_sub_trunc_le spec V hp (wall1Iter spec k f)
    have h1' := lpNorm_wall1Iter_le spec k hp f
    have h2 := lpNorm_wall1Trunc_le spec V hp (fun x => wall1Iter spec k f x - wall1TruncIter spec V k f x)
    have h2k_le : (2 : ℝ) ^ k ≤ (6 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have hnf : 0 ≤ lpNorm p f := lpNorm_nonneg p f
    have hterm1 : 2 * (1 / 4 : ℝ) ^ V * lpNorm p (wall1Iter spec k f) ≤
        2 * (6 : ℝ) ^ k * (1 / 4 : ℝ) ^ V * lpNorm p f := by
      calc 2 * (1 / 4 : ℝ) ^ V * lpNorm p (wall1Iter spec k f)
          ≤ 2 * (1 / 4 : ℝ) ^ V * ((2 : ℝ) ^ k * lpNorm p f) :=
            mul_le_mul_of_nonneg_left h1' (by positivity)
        _ ≤ 2 * (1 / 4 : ℝ) ^ V * ((6 : ℝ) ^ k * lpNorm p f) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2k_le hnf) (by positivity)
        _ = 2 * (6 : ℝ) ^ k * (1 / 4 : ℝ) ^ V * lpNorm p f := by ring
    have hterm2 : 4 * lpNorm p (fun x => wall1Iter spec k f x - wall1TruncIter spec V k f x) ≤
        4 * ((6 : ℝ) ^ k * (1 / 4 : ℝ) ^ V * lpNorm p f) :=
      mul_le_mul_of_nonneg_left ih (by norm_num)
    have hpow6 : (6 : ℝ) ^ (k + 1) = 6 * (6 : ℝ) ^ k := pow_succ' 6 k
    rw [hpow6]; linarith

/-- Exact tiling commutation for ANY `Wall1OpSpec` (`n ≥ 1`):
`wall1Step spec (tileOne f) = tileOne (wall1Step spec f)`! -/
theorem wall1Step_tileOne (spec : Wall1OpSpec) {n : ℕ} (hn : 1 ≤ n) (f : Fin (3 ^ n) → ℝ) :
    wall1Step spec (tileOne f) = tileOne (wall1Step spec f) := by
  symm; apply wall1Step_eq_of_spec spec
  intro y
  have h3_dvd : 3 ∣ 3 ^ (n + 1) := dvd_pow_self 3 (by omega)
  set r : Fin (3 ^ (n + 1)) := ⟨y.val % 3 ^ (n + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  have hT4 : (wall1T4 spec (n + 2) y).val % 3 ^ (n + 1) = (wall1T4 spec (n + 1) r).val := by
    change ((4 * y.val + spec.c0) % 3 ^ (n + 2)) % 3 ^ (n + 1) = (4 * (y.val % 3 ^ (n + 1)) + spec.c0) % 3 ^ (n + 1)
    rw [Nat.mod_mod_of_dvd _ ⟨3, by rw [pow_succ]⟩]
    have hdiv := Nat.div_add_mod y.val (3 ^ (n + 1))
    have hrew : 4 * y.val + spec.c0 =
        3 ^ (n + 1) * (4 * (y.val / 3 ^ (n + 1))) + (4 * (y.val % 3 ^ (n + 1)) + spec.c0) := by linarith [hdiv]
    rw [hrew, Nat.mul_add_mod]
  have hT4_eq : tileOne (wall1Step spec f) (wall1T4 spec (n + 2) y) =
      wall1Step spec f (wall1T4 spec (n + 1) r) := by
    unfold tileOne; congr 1; exact Fin.ext hT4
  have hbr : wall1Branch spec (tileOne f) y = wall1Branch spec f r := by
    unfold wall1Branch tileOne
    have hmod3 : y.val % 3 = r.val % 3 := (Nat.mod_mod_of_dvd y.val h3_dvd).symm
    have hdiv3 : (y.val / 3) % 3 ^ n = r.val / 3 := by
      have hy : y.val = 3 ^ (n + 1) * (y.val / 3 ^ (n + 1)) + r.val := (Nat.div_add_mod _ _).symm
      have hrew : y.val = 3 * (3 ^ n * (y.val / 3 ^ (n + 1))) + r.val := by
        rw [← mul_assoc, ← pow_succ']; exact hy
      have hq : y.val / 3 = 3 ^ n * (y.val / 3 ^ (n + 1)) + r.val / 3 := by
        conv_lhs => rw [hrew]; rw [Nat.mul_add_div (by decide : 0 < 3)]
      rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt]
      have hr_lt : r.val < 3 * 3 ^ n := by rw [← pow_succ']; exact r.isLt
      omega
    simp only [hmod3]
    split_ifs
    · congr 2; apply Fin.ext; dsimp only
      rw [Nat.mod_mod_of_dvd _ ⟨3, by rw [pow_succ]⟩]
      have h1 := Nat.div_add_mod (y.val / 3) (3 ^ n)
      have hrew : 4 * (y.val / 3) + spec.c1 =
          3 ^ n * (4 * ((y.val / 3) / 3 ^ n)) + (4 * (r.val / 3) + spec.c1) := by linarith [h1, hdiv3]
      rw [hrew, Nat.mul_add_mod]
    · congr 2; apply Fin.ext; dsimp only
      rw [Nat.mod_mod_of_dvd _ ⟨3, by rw [pow_succ]⟩]
      have h1 := Nat.div_add_mod (y.val / 3) (3 ^ n)
      have hrew : 2 * (y.val / 3) + spec.c2 =
          3 ^ n * (2 * ((y.val / 3) / 3 ^ n)) + (2 * (r.val / 3) + spec.c2) := by linarith [h1, hdiv3]
      rw [hrew, Nat.mul_add_mod]
    · rfl
  change wall1Step spec f r = (1 / 4 : ℝ) * tileOne (wall1Step spec f) (wall1T4 spec (n + 2) y) + wall1Branch spec (tileOne f) y
  rw [hT4_eq, hbr]
  exact wall1Step_functional_eq spec f r

private theorem sum_fiber_affine_gen {k a b : ℕ} (ha : Nat.Coprime a 3)
    (g : Fin (3 ^ (k + 1)) → ℝ) (z : ℕ) :
    ∑ t : Fin (3 ^ 1),
      g ⟨(a * (3 ^ k * t.val + z) + b) % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ =
    ∑ t : Fin (3 ^ 1),
      g ⟨3 ^ k * t.val + (a * z + b) % 3 ^ k,
        threePow_mul_add_lt t ⟨(a * z + b) % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩⟩ := by
  let q := (a * z + b) / 3 ^ k
  let rem := (a * z + b) % 3 ^ k
  let e : Fin (3 ^ 1) → Fin (3 ^ 1) := fun t =>
    ⟨(a * t.val + q) % 3 ^ 1, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  have hbij : Function.Bijective e := affine_mul_add_bijective (n := 1) (a := a) (b := q) ha
  refine Fintype.sum_bijective e hbij _ _ fun t => ?_
  congr 1; apply Fin.ext
  have hpos : 0 < 3 ^ k := Nat.pow_pos (by decide)
  have hdiv : 3 ^ k * q + rem = a * z + b := Nat.div_add_mod (a * z + b) (3 ^ k)
  have hrem_lt : rem < 3 ^ k := Nat.mod_lt _ hpos
  have h1 : a * (3 ^ k * t.val + z) + b = 3 ^ k * (a * t.val + q) + rem := by
    have : a * (3 ^ k * t.val + z) + b = 3 ^ k * (a * t.val) + (a * z + b) := by ring
    rw [this, ← hdiv]; ring
  have hdiv3 := Nat.div_add_mod (a * t.val + q) 3
  have h2 : 3 ^ k * (a * t.val + q) + rem =
      3 ^ (k + 1) * ((a * t.val + q) / 3) + (3 ^ k * ((a * t.val + q) % 3) + rem) := by
    have hpow : 3 ^ (k + 1) = 3 ^ k * 3 := pow_succ 3 k
    calc 3 ^ k * (a * t.val + q) + rem
        = 3 ^ k * (3 * ((a * t.val + q) / 3) + (a * t.val + q) % 3) + rem := by rw [hdiv3]
      _ = (3 ^ k * 3) * ((a * t.val + q) / 3) + (3 ^ k * ((a * t.val + q) % 3) + rem) := by ring
      _ = 3 ^ (k + 1) * ((a * t.val + q) / 3) + (3 ^ k * ((a * t.val + q) % 3) + rem) := by rw [← hpow]
  have hlt : 3 ^ k * ((a * t.val + q) % 3) + rem < 3 ^ (k + 1) := by
    have hmod3 : (a * t.val + q) % 3 < 3 := Nat.mod_lt _ (by decide)
    have hpow : 3 ^ (k + 1) = 3 ^ k * 3 := pow_succ 3 k
    nlinarith
  change (a * (3 ^ k * t.val + z) + b) % 3 ^ (k + 1) = 3 ^ k * ((a * t.val + q) % 3 ^ 1) + rem
  rw [h1, h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]; rfl

/-- Exact projection commutation for ANY `Wall1OpSpec`:
`projOne (wall1Step spec f) = wall1Step spec (projOne f)`! -/
theorem projOne_wall1Step (spec : Wall1OpSpec) (m : ℕ) (f : Fin (3 ^ (m + 1)) → ℝ) :
    projOne (wall1Step spec f) = wall1Step spec (projOne f) := by
  apply wall1Step_eq_of_spec spec
  intro r
  unfold projOne avgModPow
  have hfun : (fun t : Fin (3 ^ 1) => wall1Step spec f ⟨3 ^ (m + 1) * t.val + r.val, threePow_mul_add_lt t r⟩) =
      fun t : Fin (3 ^ 1) =>
        (1 / 4 : ℝ) * wall1Step spec f (wall1T4 spec (m + 2) ⟨3 ^ (m + 1) * t.val + r.val, threePow_mul_add_lt t r⟩) +
        wall1Branch spec f ⟨3 ^ (m + 1) * t.val + r.val, threePow_mul_add_lt t r⟩ :=
    funext fun t => wall1Step_functional_eq spec f _
  rw [hfun, taoHaarAvg_add, taoHaarAvg_const_mul]
  congr 1
  · congr 1; unfold taoHaarAvg; congr 1
    exact sum_fiber_affine_gen (k := m + 1) (a := 4) (b := spec.c0) (by decide) (wall1Step spec f) r.val
  · unfold wall1Branch
    have hmod3 : ∀ t : Fin (3 ^ 1), (3 ^ (m + 1) * t.val + r.val) % 3 = r.val % 3 := fun t => by
      have hrew : 3 ^ (m + 1) * t.val + r.val = 3 * (3 ^ m * t.val) + r.val := by rw [← mul_assoc, ← pow_succ']
      rw [hrew, Nat.mul_add_mod]
    have hdiv3 : ∀ t : Fin (3 ^ 1), (3 ^ (m + 1) * t.val + r.val) / 3 = 3 ^ m * t.val + r.val / 3 := fun t => by
      have hrew : 3 ^ (m + 1) * t.val + r.val = 3 * (3 ^ m * t.val) + r.val := by rw [← mul_assoc, ← pow_succ']
      rw [hrew, Nat.mul_add_div (by decide : 0 < 3)]
    simp only [hmod3]
    split_ifs
    · rw [taoHaarAvg_const_mul]; congr 1; unfold taoHaarAvg; congr 1
      simp only [hdiv3]
      exact sum_fiber_affine_gen (k := m) (a := 4) (b := spec.c1) (by decide) f (r.val / 3)
    · rw [taoHaarAvg_const_mul]; congr 1; unfold taoHaarAvg; congr 1
      simp only [hdiv3]
      exact sum_fiber_affine_gen (k := m) (a := 2) (b := spec.c2) (by decide) f (r.val / 3)
    · exact taoHaarAvg_const 0

/-- Level-polymorphic previous-level average `P_{m-1}` on `Fin (3^m)` (`m ≥ 1`), avoiding dependent casts. -/
noncomputable def projPrev (m : ℕ) (hm : 1 ≤ m) (f : Fin (3 ^ m) → ℝ) (y : Fin (3 ^ m)) : ℝ :=
  (1 / 3 : ℝ) * ∑ t : Fin 3,
    f ⟨3 ^ (m - 1) * t.val + y.val % 3 ^ (m - 1), by
      have h1 : 3 ^ m = 3 ^ (m - 1) * 3 := by rw [← pow_succ, Nat.sub_add_cancel hm]
      have h2 := Nat.mod_lt y.val (Nat.pow_pos (a := 3) (n := m - 1) (by decide))
      have h3 : t.val ≤ 2 := by have := t.isLt; omega
      have h4 : 3 ^ (m - 1) * t.val ≤ 3 ^ (m - 1) * 2 := Nat.mul_le_mul_left _ h3
      omega⟩

/-- Level-polymorphic single-shell Haar projection `I - P_{m-1}` on `Fin (3^m)` (`m ≥ 1`). -/
noncomputable def projVrAt (m : ℕ) (hm : 1 ≤ m) (f : Fin (3 ^ m) → ℝ) (y : Fin (3 ^ m)) : ℝ :=
  f y - projPrev m hm f y

theorem projPrev_succ (r : ℕ) (f : Fin (3 ^ (r + 1)) → ℝ) :
    projPrev (r + 1) (Nat.succ_pos r) f = tileOne (projOne f) := by
  funext y; unfold projPrev tileOne projOne avgModPow taoHaarAvg
  simp only [Nat.add_sub_cancel, pow_one, Nat.cast_ofNat]
  congr 1

theorem projVrAt_succ (r : ℕ) (f : Fin (3 ^ (r + 1)) → ℝ) :
    projVrAt (r + 1) (Nat.succ_pos r) f = projVr f := by
  funext y; unfold projVrAt projVr; rw [projPrev_succ]

/-- Exact Haar-shell intertwining for ANY `Wall1OpSpec` (`r ≥ 1`):
`wall1Step spec (projVr f) = projVr (wall1Step spec f)` and
`wall1Iter spec k (projVrAt m hm f) = projVrAt (m + k) _ (wall1Iter spec k f)`! -/
theorem wall1Step_projVr (spec : Wall1OpSpec) {r : ℕ} (hr : 1 ≤ r) (f : Fin (3 ^ (r + 1)) → ℝ) :
    wall1Step spec (projVr f) = projVr (wall1Step spec f) := by
  unfold projVr
  rw [wall1Step_sub, wall1Step_tileOne spec hr, projOne_wall1Step spec r]

theorem wall1Step_projVrAt (spec : Wall1OpSpec) {m : ℕ} (hm : 2 ≤ m) (f : Fin (3 ^ m) → ℝ) :
    wall1Step spec (projVrAt m (by omega) f) = projVrAt (m + 1) (by omega) (wall1Step spec f) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  rw [projVrAt_succ, projVrAt_succ]
  exact wall1Step_projVr spec (by omega) f

theorem wall1Iter_projVrAt (spec : Wall1OpSpec) (k : ℕ) {m : ℕ} (hm : 2 ≤ m) (f : Fin (3 ^ m) → ℝ) :
    wall1Iter spec k (projVrAt m (by omega) f) = projVrAt (m + k) (by omega) (wall1Iter spec k f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change wall1Step spec (wall1Iter spec k (projVrAt m _ f)) =
      projVrAt (m + (k + 1)) _ (wall1Step spec (wall1Iter spec k f))
    rw [ih]
    exact wall1Step_projVrAt spec (m := m + k) (by omega) (wall1Iter spec k f)

/-- Corner growth lower bound for ANY `Wall1OpSpec` with `r2 = 2, c2 = 1` (both `k2Spec` and `syr3Spec`):
for nonnegative `f`, `(3 / 2)^k * f (-1) ≤ wall1Iter spec k f (-1)`! -/
theorem wall1Iter_negOne_ge (spec : Wall1OpSpec) (hr2 : spec.r2 = 2) (hc2 : spec.c2 = 1)
    (k : ℕ) {n : ℕ} {f : Fin (3 ^ n) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (3 / 2 : ℝ) ^ k * f (negOneFin n) ≤ wall1Iter spec k f (negOneFin (n + k)) := by
  induction k with
  | zero => simp [wall1Iter]
  | succ k ih =>
    have hfe := wall1Step_functional_eq spec (wall1Iter spec k f) (negOneFin (n + (k + 1)))
    have hnn_T4 : 0 ≤ wall1Step spec (wall1Iter spec k f) (wall1T4 spec (n + k + 1) (negOneFin (n + (k + 1)))) :=
      wall1Step_nonneg spec (wall1Iter_nonneg spec k hf) _
    have hbr : wall1Branch spec (wall1Iter spec k f) (negOneFin (n + (k + 1))) =
        (3 / 2 : ℝ) * wall1Iter spec k f (negOneFin (n + k)) := by
      unfold wall1Branch negOneFin
      have hpos : 0 < 3 ^ (n + k) := Nat.pow_pos (by decide)
      have hpow : 3 ^ (n + (k + 1)) = 3 * 3 ^ (n + k) := by rw [show n + (k + 1) = (n + k) + 1 by omega, pow_succ']
      have hm3 : (3 ^ (n + (k + 1)) - 1) % 3 = 2 := by omega
      have hd3 : (3 ^ (n + (k + 1)) - 1) / 3 = 3 ^ (n + k) - 1 := by omega
      have hne0 : (2 : ℕ) ≠ spec.r0 := fun h => spec.hne (h.symm.trans hr2.symm)
      simp only [hm3, hd3, hne0, hr2, hc2, ↓reduceIte]
      congr 2; apply Fin.ext; dsimp only
      have hrew : 2 * (3 ^ (n + k) - 1) + 1 = 3 ^ (n + k) * 1 + (3 ^ (n + k) - 1) := by omega
      rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [pow_succ', mul_assoc]
    have hstep : (3 / 2 : ℝ) * wall1Iter spec k f (negOneFin (n + k)) ≤
        wall1Iter spec (k + 1) f (negOneFin (n + (k + 1))) := by
      change (3 / 2 : ℝ) * _ ≤ wall1Step spec (wall1Iter spec k f) (negOneFin (n + (k + 1)))
      rw [hfe, hbr]; linarith
    exact le_trans (mul_le_mul_of_nonneg_left ih (by norm_num)) hstep

/-- Strict expansion of `M_k^{(spec)}(p) = 𝔼[(h_k^{(spec)})^p] > 1` for EVERY `k ≥ 1`, EVERY `p > 1`,
and BOTH `k2Spec` and `syr3Spec`! -/
theorem one_lt_wall1Moment (spec : Wall1OpSpec) (hr2 : spec.r2 = 2) (hc2 : spec.c2 = 1)
    {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 1 < p) :
    1 < wall1Moment spec k p := by
  have hnn : ∀ y : Fin (3 ^ k), 0 ≤ wall1Density spec k y := fun y =>
    wall1Iter_nonneg spec k (fun _ => zero_le_one) _
  have havg : taoHaarAvg (wall1Density spec k) = 1 := by
    have h := taoHaarAvg_wall1Iter spec k (n := 0) (fun _ => (1 : ℝ))
    rw [taoHaarAvg_const] at h
    have hrew : taoHaarAvg (wall1Density spec k) = taoHaarAvg (wall1Iter spec k (n := 0) (fun _ => (1 : ℝ))) := by
      unfold wall1Density taoHaarAvg
      have hcast : 3 ^ k = 3 ^ (0 + k) := by simp
      have hsum : ∑ y : Fin (3 ^ k), wall1Iter spec k (n := 0) (fun _ => (1 : ℝ)) ⟨y.val, by simp⟩ =
          ∑ y : Fin (3 ^ (0 + k)), wall1Iter spec k (n := 0) (fun _ => (1 : ℝ)) y :=
        Fintype.sum_equiv (finCongr hcast) _ _ (fun y => rfl)
      rw [hsum, hcast]
    rw [hrew, h]
  have hgt1 : 1 < wall1Density spec k (negOneFin k) := by
    have h1 := wall1Iter_negOne_ge spec hr2 hc2 k (n := 0) (f := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
    have h32 : (1 : ℝ) < (3 / 2 : ℝ) ^ k := one_lt_pow₀ (by norm_num) (by omega)
    have heq : wall1Density spec k (negOneFin k) = wall1Iter spec k (n := 0) (fun _ => (1 : ℝ)) (negOneFin (0 + k)) := by
      unfold wall1Density negOneFin; congr 1; apply Fin.ext; simp
    rw [heq]; linarith
  have hcard : (0 : ℝ) < ((3 ^ k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have hj := strict_jensen_rpow_finset (Finset.univ : Finset (Fin (3 ^ k)))
    (μ := fun _ => 1 / ((3 ^ k : ℕ) : ℝ)) (x := wall1Density spec k) hp
    (fun _ _ => by positivity)
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hcard.ne'])
    (fun y _ => hnn y)
    (by rw [← Finset.mul_sum]; change 0 < taoHaarAvg (wall1Density spec k); rw [havg]; norm_num)
  have hne : ∃ y ∈ (Finset.univ : Finset (Fin (3 ^ k))),
      wall1Density spec k y ≠ ∑ z : Fin (3 ^ k), (1 / ((3 ^ k : ℕ) : ℝ)) * wall1Density spec k z := by
    refine ⟨negOneFin k, Finset.mem_univ _, ?_⟩
    rw [← Finset.mul_sum]; change wall1Density spec k (negOneFin k) ≠ taoHaarAvg (wall1Density spec k)
    rw [havg]; exact hgt1.ne'
  have hlt := hj.2 hne
  have hlhs : (∑ z : Fin (3 ^ k), (1 / ((3 ^ k : ℕ) : ℝ)) * wall1Density spec k z) ^ p = 1 := by
    rw [← Finset.mul_sum]; change (taoHaarAvg (wall1Density spec k)) ^ p = 1
    rw [havg, Real.one_rpow]
  have hrhs : ∑ z : Fin (3 ^ k), (1 / ((3 ^ k : ℕ) : ℝ)) * (wall1Density spec k z) ^ p = wall1Moment spec k p := by
    rw [← Finset.mul_sum]; unfold wall1Moment lpMeanPow taoHaarAvg
    congr 1; refine Finset.sum_congr rfl fun y _ => by dsimp only; rw [abs_of_nonneg (hnn y)]
  rw [hlhs, hrhs] at hlt
  exact hlt

end Part0LpAndWall1OpSpec

/-!
===============================================================================
PART 1: BARRIERS 15–17 (`L^p(w)`, LASOTA–YORKE / `ker(P_m)`, HAAR SHELLS `V_r`,
        & `3`-ADIC BESOV `B^s_{p,q}(ℤ_3)` NO-GO TRILOGY)
===============================================================================
-/

section Part1Barriers15To17

/-! ### 1.1 BARRIER 15 (`[CA1]`): Universal Finite-Modulus Weighted-`L^p(w)` No-Go -/

/-- **BARRIER 15 (`wall1_barrier15_weighted_Lp_nogo`) — Report CA (`[CA1]`)**:
For EVERY Wall-1 operator `spec` with `r2 = 2, c2 = 1` (covering BOTH Tao's `K_2` and `3`-adic
Syracuse `K_3^{Syr}`!), EVERY modulus level `m : ℕ`, EVERY iterate `k ≥ 1`, EVERY `p > 1`, and
EVERY strictly positive finite-modulus weight `w : Fin (3^m) → ℝ`:
setting `v(x) := w(x)^{-1 / (p - 1)} > 0` yields:
1. `0 < weightedLpMeanPow p w v = taoHaarAvg v`;
2. **STRICT WEIGHTED-`L^p` EXPANSION**:
   `weightedLpMeanPow p w v < weightedLpMeanPow p (tilePow k w) (wall1Iter spec k v)`
   (so `‖K^k‖_{L^p(w) → L^p(w)} > 1` for ALL positive finite-modulus weights `w`, ALL `p > 1`, ALL `k ≥ 1`!). -/
theorem wall1_barrier15_weighted_Lp_nogo (spec : Wall1OpSpec) (hr2 : spec.r2 = 2) (hc2 : spec.c2 = 1)
    {m k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 1 < p)
    {w : Fin (3 ^ m) → ℝ} (hw : ∀ x, 0 < w x) :
    ∃ v : Fin (3 ^ m) → ℝ,
      (∀ x, 0 < v x) ∧
      0 < weightedLpMeanPow p w v ∧
      weightedLpMeanPow p w v < weightedLpMeanPow p (tilePow k w) (wall1Iter spec k v) := by
  let v : Fin (3 ^ m) → ℝ := fun x => (w x) ^ (-(1 / (p - 1)))
  have hv_pos : ∀ x, 0 < v x := fun x => Real.rpow_pos_of_pos (hw x) _
  have hwv : ∀ x, w x * (v x) ^ p = v x := fun x => by
    dsimp only [v]
    rw [← Real.rpow_mul (hw x).le, ← Real.rpow_one_add' (hw x).le (by
      have hp1 : p - 1 ≠ 0 := by linarith
      have : 1 + -(1 / (p - 1)) * p = -(1 / (p - 1)) := by field_simp [hp1]; ring
      rw [this]; exact neg_ne_zero.mpr (one_div_ne_zero hp1))]
    congr 1; field_simp [(show p - 1 ≠ 0 by linarith)]; ring
  have hw_eq : ∀ x, w x = (v x) ^ (1 - p) := fun x => by
    dsimp only [v]
    rw [← Real.rpow_mul (hw x).le, show -(1 / (p - 1)) * (1 - p) = 1 by field_simp [(show p - 1 ≠ 0 by linarith)]; ring,
      Real.rpow_one]
  have hnorm_v : weightedLpMeanPow p w v = taoHaarAvg v := by
    unfold weightedLpMeanPow
    congr 1; funext x; rw [abs_of_pos (hv_pos x), hwv x]
  have hEv_pos : 0 < taoHaarAvg v := by
    have hne : (Finset.univ : Finset (Fin (3 ^ m))).Nonempty := Finset.univ_nonempty
    obtain ⟨x₀, _, hx₀⟩ := Finset.exists_min_image Finset.univ v hne
    have hle : taoHaarAvg (fun _ : Fin (3 ^ m) => v x₀) ≤ taoHaarAvg v :=
      taoHaarAvg_mono fun x => hx₀ x (Finset.mem_univ x)
    rw [taoHaarAvg_const] at hle
    exact lt_of_lt_of_le (hv_pos x₀) hle
  refine ⟨v, hv_pos, by rwa [hnorm_v], ?_⟩
  rw [hnorm_v]
  -- Define strictly positive probability weights `μ y := tilePow k v y / (3^(m+k) * 𝔼[v])`:
  have hN_pos : (0 : ℝ) < ((3 ^ (m + k) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  let μ : Fin (3 ^ (m + k)) → ℝ := fun y => tilePow k v y / (((3 ^ (m + k) : ℕ) : ℝ) * taoHaarAvg v)
  let r : Fin (3 ^ (m + k)) → ℝ := fun y => wall1Iter spec k v y / tilePow k v y
  have hμ_pos : ∀ y, 0 < μ y := fun y => div_pos (hv_pos _) (mul_pos hN_pos hEv_pos)
  have hμ_sum : ∑ y : Fin (3 ^ (m + k)), μ y = 1 := by
    dsimp only [μ]; rw [← Finset.sum_div]
    have havg : (1 / ((3 ^ (m + k) : ℕ) : ℝ)) * ∑ y : Fin (3 ^ (m + k)), tilePow k v y = taoHaarAvg v :=
      taoHaarAvg_tilePow k v
    have hsum : ∑ y : Fin (3 ^ (m + k)), tilePow k v y = ((3 ^ (m + k) : ℕ) : ℝ) * taoHaarAvg v := by
      rw [← havg]; field_simp [hN_pos.ne']
    rw [hsum, div_self (mul_pos hN_pos hEv_pos).ne']
  have hr_nn : ∀ y, 0 ≤ r y := fun y =>
    div_nonneg (wall1Iter_nonneg spec k (fun x => (hv_pos x).le) y) (hv_pos _).le
  have hmean_r : ∑ y : Fin (3 ^ (m + k)), μ y * r y = 1 := by
    have hterm : ∀ y : Fin (3 ^ (m + k)),
        μ y * r y = wall1Iter spec k v y / (((3 ^ (m + k) : ℕ) : ℝ) * taoHaarAvg v) := fun y => by
      dsimp only [μ, r]
      have htv : tilePow k v y ≠ 0 := (hv_pos _).ne'
      field_simp [htv, hN_pos.ne', hEv_pos.ne']
    simp_rw [hterm]; rw [← Finset.sum_div]
    have havg : (1 / ((3 ^ (m + k) : ℕ) : ℝ)) * ∑ y : Fin (3 ^ (m + k)), wall1Iter spec k v y = taoHaarAvg v :=
      taoHaarAvg_wall1Iter spec k v
    have hsum : ∑ y : Fin (3 ^ (m + k)), wall1Iter spec k v y = ((3 ^ (m + k) : ℕ) : ℝ) * taoHaarAvg v := by
      rw [← havg]; field_simp [hN_pos.ne']
    rw [hsum, div_self (mul_pos hN_pos hEv_pos).ne']
  have hr_neg1_gt : 1 < r (negOneFin (m + k)) := by
    dsimp only [r]
    have htile_neg1 : tilePow k v (negOneFin (m + k)) = v (negOneFin m) := by
      unfold tilePow negOneFin; congr 1; apply Fin.ext; dsimp only
      have hpos : 0 < 3 ^ m := Nat.pow_pos (by decide)
      have hposk : 0 < 3 ^ k := Nat.pow_pos (by decide)
      have hposmk : 1 ≤ 3 ^ (m + k) := Nat.one_le_pow (m + k) 3 (by decide)
      have hrew : 3 ^ (m + k) - 1 = 3 ^ m * (3 ^ k - 1) + (3 ^ m - 1) := by
        zify [hposmk, hpos, hposk]; rw [pow_add]; ring
      rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [htile_neg1, one_lt_div (hv_pos _)]
    have hge := wall1Iter_negOne_ge spec hr2 hc2 k (fun x => (hv_pos x).le)
    have h32 : (1 : ℝ) < (3 / 2 : ℝ) ^ k := one_lt_pow₀ (by norm_num) (by omega)
    have hlt : v (negOneFin m) < (3 / 2 : ℝ) ^ k * v (negOneFin m) := by nlinarith [hv_pos (negOneFin m)]
    exact lt_of_lt_of_le hlt hge
  have hj := (strict_jensen_rpow_finset Finset.univ hp (fun y _ => hμ_pos y) hμ_sum
    (fun y _ => hr_nn y) (by rw [hmean_r]; norm_num)).2
    ⟨negOneFin (m + k), Finset.mem_univ _, by rw [hmean_r]; exact hr_neg1_gt.ne'⟩
  rw [hmean_r, Real.one_rpow] at hj
  have hrhs_eq : weightedLpMeanPow p (tilePow k w) (wall1Iter spec k v) =
      taoHaarAvg v * ∑ y : Fin (3 ^ (m + k)), μ y * (r y) ^ p := by
    change (1 / ((3 ^ (m + k) : ℕ) : ℝ)) * ∑ y : Fin (3 ^ (m + k)), tilePow k w y * |wall1Iter spec k v y| ^ p =
      taoHaarAvg v * ∑ y : Fin (3 ^ (m + k)), μ y * (r y) ^ p
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only [μ, r]
    have hKv_nn : 0 ≤ wall1Iter spec k v y := wall1Iter_nonneg spec k (fun x => (hv_pos x).le) y
    have htv_pos : 0 < tilePow k v y := hv_pos _
    rw [abs_of_nonneg hKv_nn, Real.div_rpow hKv_nn htv_pos.le]
    have htw_eq : tilePow k w y = (tilePow k v y) ^ (1 - p) := hw_eq _
    rw [htw_eq]
    have hpow_comb : (tilePow k v y) ^ (1 - p) = tilePow k v y / (tilePow k v y) ^ p := by
      rw [Real.rpow_sub htv_pos, Real.rpow_one]
    rw [hpow_comb]
    have htv_ne : tilePow k v y ≠ 0 := htv_pos.ne'
    have htvp_ne : (tilePow k v y) ^ p ≠ 0 := (Real.rpow_pos_of_pos htv_pos p).ne'
    field_simp [hN_pos.ne', hEv_pos.ne', htv_ne, htvp_ne]
  rw [hrhs_eq]
  nlinarith

/-- Concrete Barrier 15 instantiation for Tao's `K_2` (`k2Iter`). -/
theorem wall1_barrier15_K2_weighted_Lp_nogo {m k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 1 < p)
    {w : Fin (3 ^ m) → ℝ} (hw : ∀ x, 0 < w x) :
    ∃ v : Fin (3 ^ m) → ℝ,
      (∀ x, 0 < v x) ∧
      0 < weightedLpMeanPow p w v ∧
      weightedLpMeanPow p w v < weightedLpMeanPow p (tilePow k w) (k2Iter k v) := by
  simpa only [wall1Iter_k2Spec_eq_k2Iter] using
    wall1_barrier15_weighted_Lp_nogo k2Spec rfl rfl hk hp hw

/-! ### 1.2 Multi-Scale Dyadic Step-Wave Engine (Unified Core for Barriers 16, 17, and 18) -/

/-- Set of odd integers `1 ≤ j < 2^m`. -/
def oddRange (m : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ m)).filter (fun j => j % 2 = 1)

theorem card_oddRange {m : ℕ} (hm : 1 ≤ m) : (oddRange m).card = 2 ^ (m - 1) := by
  unfold oddRange
  have hbij : ((Finset.range (2 ^ m)).filter (fun j => j % 2 = 1)).card = (Finset.range (2 ^ (m - 1))).card := by
    refine Finset.card_bij (fun j _ => j / 2) ?_ ?_ ?_
    · intro j hj
      obtain ⟨h1, _⟩ := Finset.mem_filter.mp hj
      have hlt := Finset.mem_range.mp h1
      have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm]
      exact Finset.mem_range.mpr (by omega)
    · intro j₁ h1 j₂ h2 hEq
      have hm1 := (Finset.mem_filter.mp h1).2
      have hm2 := (Finset.mem_filter.mp h2).2
      omega
    · intro q hq
      have hlt := Finset.mem_range.mp hq
      have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm]
      exact ⟨2 * q + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
  rw [hbij, Finset.card_range]

/-- Left endpoint `j / 2^m - δ / 2^t` of the multi-scale dyadic shell interval `J_{m, j, t}`. -/
noncomputable def dyadIntLo (m j t : ℕ) (δ : ℝ) : ℝ :=
  (j : ℝ) / (2 : ℝ) ^ m - δ / (2 : ℝ) ^ t

/-- Right endpoint `j / 2^m - δ / 2^(t+1)` of the multi-scale dyadic shell interval `J_{m, j, t}`. -/
noncomputable def dyadIntHi (m j t : ℕ) (δ : ℝ) : ℝ :=
  (j : ℝ) / (2 : ℝ) ^ m - δ / (2 : ℝ) ^ (t + 1)

/-- Buffered membership in the dyadic shell interval `J_{m, j, t}(η)`. -/
def inDyadInt (m j t : ℕ) (δ η θ : ℝ) : Prop :=
  dyadIntLo m j t δ + η ≤ θ ∧ θ < dyadIntHi m j t δ - η

/-- Piecewise-constant multi-scale dyadic step wave `Φ_{p, M₀, L, T, δ}(θ)` on `[0, 1)`. -/
noncomputable def dyadWave (p : ℝ) (M₀ L T : ℕ) (δ θ : ℝ) : ℝ := by
  classical
  exact ∑ m ∈ Finset.Icc M₀ (M₀ + L),
    ∑ j ∈ oddRange m,
      ∑ t ∈ Finset.range T,
        if inDyadInt m j t δ 0 θ then (2 : ℝ) ^ (-(m : ℝ) / p) * (2 : ℝ) ^ ((t : ℝ) / p) else 0

/-- Product wave `f(y) = u(y mod 3^s) * Φ(y / 3^d)` on `Fin (3^d)` (`s ≤ d`). -/
noncomputable def prodWave (s d : ℕ) (u : Fin (3 ^ s) → ℝ) (Φ : ℝ → ℝ) (y : Fin (3 ^ d)) : ℝ :=
  u ⟨y.val % 3 ^ s, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ * Φ ((y.val : ℝ) / ((3 ^ d : ℕ) : ℝ))

/-- Upper bound on the affine rounding shift `(c₀ + 3 c₁ + 3 c₂ + 16)` of `spec`. -/
def specShiftBound (spec : Wall1OpSpec) : ℝ :=
  ((spec.c0 + 3 * spec.c1 + 3 * spec.c2 + 16 : ℕ) : ℝ)

/-- Inductive interior buffer for `k` iterations of `wall1Trunc spec V` at grid scale `3^d`. -/
noncomputable def iterBuf (spec : Wall1OpSpec) (V : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k + 1, d => (4 : ℝ) ^ (V + 1) * (iterBuf spec V k d + specShiftBound spec / ((3 ^ d : ℕ) : ℝ))

theorem specShiftBound_pos (spec : Wall1OpSpec) : 0 < specShiftBound spec := by
  unfold specShiftBound; positivity

theorem iterBuf_nonneg (spec : Wall1OpSpec) (V k d : ℕ) : 0 ≤ iterBuf spec V k d := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => unfold iterBuf; have := specShiftBound_pos spec; positivity

/-- Distinct odd dyadic rationals `j₁ / 2^{m₁} ≠ j₂ / 2^{m₂}` (`m₁, m₂ ≤ M`) differ by `≥ 1 / 2^M`. -/
private theorem odd_dyadic_sep {M m₁ m₂ j₁ j₂ : ℕ} (hm₁ : m₁ ≤ M) (hm₂ : m₂ ≤ M)
    (hj₁ : j₁ % 2 = 1) (hj₂ : j₂ % 2 = 1) (hne : m₁ ≠ m₂ ∨ j₁ ≠ j₂) :
    1 / (2 : ℝ) ^ M ≤ |(j₁ : ℝ) / (2 : ℝ) ^ m₁ - (j₂ : ℝ) / (2 : ℝ) ^ m₂| := by
  have h2M : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  rw [div_le_iff₀ h2M]
  set A : ℤ := (j₁ : ℤ) * (2 : ℤ) ^ (M - m₁)
  set B : ℤ := (j₂ : ℤ) * (2 : ℤ) ^ (M - m₂)
  have hAB_ne : A ≠ B := by
    intro hEq
    dsimp only [A, B] at hEq
    have hnat : j₁ * 2 ^ (M - m₁) = j₂ * 2 ^ (M - m₂) := by exact_mod_cast hEq
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · have hd : 1 ≤ (M - m₁) - (M - m₂) := by omega
      have hfac : 2 ^ (M - m₁) = 2 ^ (M - m₂) * 2 ^ ((M - m₁) - (M - m₂)) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rw [hfac, ← mul_assoc, mul_comm j₁ (2 ^ (M - m₂)), mul_assoc, mul_comm j₂ (2 ^ (M - m₂))] at hnat
      have hcancel : j₁ * 2 ^ ((M - m₁) - (M - m₂)) = j₂ :=
        Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hnat
      have heven : 2 ∣ j₂ := by
        rw [← hcancel]; exact dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) j₁
      omega
    · have hjeq : j₁ = j₂ := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) hnat
      rcases hne with h | h <;> exact h (by first | rfl | exact hjeq)
    · have hd : 1 ≤ (M - m₂) - (M - m₁) := by omega
      have hfac : 2 ^ (M - m₂) = 2 ^ (M - m₁) * 2 ^ ((M - m₂) - (M - m₁)) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rw [hfac, ← mul_assoc, mul_comm j₂ (2 ^ (M - m₁)), mul_assoc, mul_comm j₁ (2 ^ (M - m₁))] at hnat
      have hcancel : j₁ = j₂ * 2 ^ ((M - m₂) - (M - m₁)) :=
        Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hnat
      have heven : 2 ∣ j₁ := by
        rw [hcancel]; exact dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) j₂
      omega
  have h1le : (1 : ℝ) ≤ |(A - B : ℤ)| := by
    have : (1 : ℤ) ≤ |A - B| := Int.one_le_abs (sub_ne_zero.mpr hAB_ne)
    exact_mod_cast this
  have hrew : |(j₁ : ℝ) / (2 : ℝ) ^ m₁ - (j₂ : ℝ) / (2 : ℝ) ^ m₂| * (2 : ℝ) ^ M = |((A - B : ℤ) : ℝ)| := by
    rw [← abs_of_pos h2M, ← abs_mul, sub_mul]
    have h1 : (j₁ : ℝ) / (2 : ℝ) ^ m₁ * (2 : ℝ) ^ M = (A : ℝ) := by
      dsimp only [A]; push_cast
      rw [show (2 : ℝ) ^ M = (2 : ℝ) ^ m₁ * (2 : ℝ) ^ (M - m₁) by rw [← pow_add, Nat.add_sub_of_le hm₁]]
      field_simp [(by positivity : (2 : ℝ) ^ m₁ ≠ 0)]
    have h2 : (j₂ : ℝ) / (2 : ℝ) ^ m₂ * (2 : ℝ) ^ M = (B : ℝ) := by
      dsimp only [B]; push_cast
      rw [show (2 : ℝ) ^ M = (2 : ℝ) ^ m₂ * (2 : ℝ) ^ (M - m₂) by rw [← pow_add, Nat.add_sub_of_le hm₂]]
      field_simp [(by positivity : (2 : ℝ) ^ m₂ ≠ 0)]
    rw [h1, h2]; push_cast; rfl
  rw [hrew]; exact_mod_cast h1le

/-- Pairwise disjointness of all dyadic shell intervals `J_{m, j, t}` when `δ < 1 / (6 * 2^(M₀ + L))`. -/
theorem dyadInt_disjoint {M₀ L m₁ m₂ j₁ j₂ t₁ t₂ : ℕ} {δ θ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ < 1 / (6 * (2 : ℝ) ^ (M₀ + L)))
    (hm₁ : m₁ ∈ Finset.Icc M₀ (M₀ + L)) (hm₂ : m₂ ∈ Finset.Icc M₀ (M₀ + L))
    (hj₁ : j₁ ∈ oddRange m₁) (hj₂ : j₂ ∈ oddRange m₂)
    (h1 : inDyadInt m₁ j₁ t₁ δ 0 θ) (h2 : inDyadInt m₂ j₂ t₂ δ 0 θ) :
    m₁ = m₂ ∧ j₁ = j₂ ∧ t₁ = t₂ := by
  have hmj : m₁ = m₂ ∧ j₁ = j₂ := by
    by_contra hne
    have hne' : m₁ ≠ m₂ ∨ j₁ ≠ j₂ := by tauto
    have hsep := odd_dyadic_sep (Finset.mem_Icc.mp hm₁).2 (Finset.mem_Icc.mp hm₂).2
      (Finset.mem_filter.mp hj₁).2 (Finset.mem_filter.mp hj₂).2 hne'
    have hlo1 : (j₁ : ℝ) / (2 : ℝ) ^ m₁ - δ ≤ θ := by
      have h1a := h1.1; unfold dyadIntLo at h1a
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ t₁ := one_le_pow₀ (by norm_num)
      have hdiv : δ / (2 : ℝ) ^ t₁ ≤ δ := div_le_self hδ0.le hpow
      linarith
    have hhi1 : θ < (j₁ : ℝ) / (2 : ℝ) ^ m₁ := by
      have h1b := h1.2; unfold dyadIntHi at h1b
      have hpos : 0 < δ / (2 : ℝ) ^ (t₁ + 1) := by positivity
      linarith
    have hlo2 : (j₂ : ℝ) / (2 : ℝ) ^ m₂ - δ ≤ θ := by
      have h2a := h2.1; unfold dyadIntLo at h2a
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ t₂ := one_le_pow₀ (by norm_num)
      have hdiv : δ / (2 : ℝ) ^ t₂ ≤ δ := div_le_self hδ0.le hpow
      linarith
    have hhi2 : θ < (j₂ : ℝ) / (2 : ℝ) ^ m₂ := by
      have h2b := h2.2; unfold dyadIntHi at h2b
      have hpos : 0 < δ / (2 : ℝ) ^ (t₂ + 1) := by positivity
      linarith
    have hdiff : |(j₁ : ℝ) / (2 : ℝ) ^ m₁ - (j₂ : ℝ) / (2 : ℝ) ^ m₂| < δ := by
      rw [abs_lt]; constructor <;> linarith
    have hsmall : δ < 1 / (2 : ℝ) ^ (M₀ + L) := by
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (M₀ + L) := by positivity
      calc δ < 1 / (6 * (2 : ℝ) ^ (M₀ + L)) := hδ
        _ < 1 / (2 : ℝ) ^ (M₀ + L) := by
            rw [div_lt_div_iff₀ (by positivity) h2pos]; linarith
    linarith
  rcases hmj with ⟨rfl, rfl⟩
  refine ⟨rfl, rfl, ?_⟩
  by_contra htne
  rcases lt_or_gt_of_ne htne with hlt | hgt
  · have hle : (2 : ℝ) ^ (t₁ + 1) ≤ (2 : ℝ) ^ t₂ := pow_le_pow_right₀ (by norm_num) hlt
    have hdiv : δ / (2 : ℝ) ^ t₂ ≤ δ / (2 : ℝ) ^ (t₁ + 1) := div_le_div_of_nonneg_left hδ0.le (by positivity) hle
    have h1b := h1.2; have h2a := h2.1; unfold dyadIntHi at h1b; unfold dyadIntLo at h2a; linarith
  · have hle : (2 : ℝ) ^ (t₂ + 1) ≤ (2 : ℝ) ^ t₁ := pow_le_pow_right₀ (by norm_num) hgt
    have hdiv : δ / (2 : ℝ) ^ t₁ ≤ δ / (2 : ℝ) ^ (t₂ + 1) := div_le_div_of_nonneg_left hδ0.le (by positivity) hle
    have h2b := h2.2; have h1a := h1.1; unfold dyadIntHi at h2b; unfold dyadIntLo at h1a; linarith

theorem dyadWave_nonneg (p : ℝ) (M₀ L T : ℕ) (δ θ : ℝ) : 0 ≤ dyadWave p M₀ L T δ θ := by
  unfold dyadWave
  refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
  split_ifs <;> positivity

theorem dyadWave_eq_on_int {p : ℝ} {M₀ L T m j t : ℕ} {δ θ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ < 1 / (6 * (2 : ℝ) ^ (M₀ + L)))
    (hm : m ∈ Finset.Icc M₀ (M₀ + L)) (hj : j ∈ oddRange m) (ht : t ∈ Finset.range T)
    (hin : inDyadInt m j t δ 0 θ) :
    dyadWave p M₀ L T δ θ = (2 : ℝ) ^ (-(m : ℝ) / p) * (2 : ℝ) ^ ((t : ℝ) / p) := by
  unfold dyadWave
  rw [Finset.sum_eq_single m]
  · rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single t]
      · simp only [hin, ↓reduceIte]
      · intro t' _ hne
        have hnot : ¬ inDyadInt m j t' δ 0 θ := fun h' => hne (dyadInt_disjoint hδ0 hδ hm hm hj hj h' hin).2.2
        simp only [hnot, ↓reduceIte]
      · intro h; exact absurd ht h
    · intro j' hj' hne
      refine Finset.sum_eq_zero fun t' _ => ?_
      have hnot : ¬ inDyadInt m j' t' δ 0 θ := fun h' => hne (dyadInt_disjoint hδ0 hδ hm hm hj' hj h' hin).2.1
      simp only [hnot, ↓reduceIte]
    · intro h; exact absurd hj h
  · intro m' hm' hne
    refine Finset.sum_eq_zero fun j' hj' => Finset.sum_eq_zero fun t' _ => ?_
    have hnot : ¬ inDyadInt m' j' t' δ 0 θ := fun h' => hne (dyadInt_disjoint hδ0 hδ hm' hm hj' hj h' hin).1
    simp only [hnot, ↓reduceIte]
  · intro h; exact absurd hm h

theorem dyadWave_rpow_eq_sum {p : ℝ} (hp : 0 < p) {M₀ L T : ℕ} {δ θ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ < 1 / (6 * (2 : ℝ) ^ (M₀ + L))) :
    (dyadWave p M₀ L T δ θ) ^ p = by
      classical
      exact ∑ m ∈ Finset.Icc M₀ (M₀ + L),
        ∑ j ∈ oddRange m,
          ∑ t ∈ Finset.range T,
            if inDyadInt m j t δ 0 θ then (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (t : ℝ) else 0 := by
  by_cases hex : ∃ m ∈ Finset.Icc M₀ (M₀ + L), ∃ j ∈ oddRange m, ∃ t ∈ Finset.range T, inDyadInt m j t δ 0 θ
  · rcases hex with ⟨m, hm, j, hj, t, ht, hin⟩
    rw [dyadWave_eq_on_int hδ0 hδ hm hj ht hin,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
      div_mul_cancel₀ _ hp.ne', div_mul_cancel₀ _ hp.ne']
    symm
    rw [Finset.sum_eq_single m]
    · rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single t]
        · simp only [hin, ↓reduceIte]
        · intro t' _ hne
          have hnot : ¬ inDyadInt m j t' δ 0 θ := fun h' => hne (dyadInt_disjoint hδ0 hδ hm hm hj hj h' hin).2.2
          simp only [hnot, ↓reduceIte]
        · intro h; exact absurd ht h
      · intro j' hj' hne
        refine Finset.sum_eq_zero fun t' _ => ?_
        have hnot : ¬ inDyadInt m j' t' δ 0 θ := fun h' => hne (dyadInt_disjoint hδ0 hδ hm hm hj' hj h' hin).2.1
        simp only [hnot, ↓reduceIte]
      · intro h; exact absurd hj h
    · intro m' hm' hne
      refine Finset.sum_eq_zero fun j' hj' => Finset.sum_eq_zero fun t' _ => ?_
      have hnot : ¬ inDyadInt m' j' t' δ 0 θ := fun h' => hne (dyadInt_disjoint hδ0 hδ hm' hm hj' hj h' hin).1
      simp only [hnot, ↓reduceIte]
    · intro h; exact absurd hm h
  · push Not at hex
    have h0 : dyadWave p M₀ L T δ θ = 0 := by
      unfold dyadWave
      exact Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun t ht => by
        simp only [hex m hm j hj t ht, ↓reduceIte]
    rw [h0, Real.zero_rpow hp.ne']
    symm
    exact Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun t ht => by
      simp only [hex m hm j hj t ht, ↓reduceIte]

/-- **3-Line Pure-Integer Third-Shift Disjointness**:
Any two points `θ₁, θ₂` each within `< 1 / (6 * 2^M)` of a dyadic rational `j / 2^M`
CANNOT differ by `1 / 3` or `2 / 3` (because `3 ∤ 2^M`)! -/
theorem dyadic_third_shift_disjoint {M : ℕ} {ε θ₁ θ₂ : ℝ}
    (hε : ε < 1 / (6 * (2 : ℝ) ^ M))
    (h1 : ∃ j₁ : ℤ, |θ₁ - (j₁ : ℝ) / (2 : ℝ) ^ M| ≤ ε)
    (h2 : ∃ j₂ : ℤ, |θ₂ - (j₂ : ℝ) / (2 : ℝ) ^ M| ≤ ε)
    (hdiff : θ₂ - θ₁ = 1 / 3 ∨ θ₂ - θ₁ = 2 / 3) : False := by
  obtain ⟨j₁, hj₁⟩ := h1
  obtain ⟨j₂, hj₂⟩ := h2
  have h2M : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  -- Let `a = 1` or `2`: `|(j₂ - j₁) / 2^M - a / 3| ≤ 2 ε < 1 / (3 * 2^M)`!
  have hcontra : ∀ a : ℤ, (a = 1 ∨ a = 2) → θ₂ - θ₁ = (a : ℝ) / 3 → False := by
    intro a ha hda
    have htri : |((j₂ - j₁ : ℤ) : ℝ) / (2 : ℝ) ^ M - (a : ℝ) / 3| ≤ 2 * ε := by
      have hrew : ((j₂ - j₁ : ℤ) : ℝ) / (2 : ℝ) ^ M - (a : ℝ) / 3 =
          (θ₁ - (j₁ : ℝ) / (2 : ℝ) ^ M) - (θ₂ - (j₂ : ℝ) / (2 : ℝ) ^ M) := by
        push_cast; rw [sub_div]; linarith
      rw [hrew]
      calc |(θ₁ - (j₁ : ℝ) / (2 : ℝ) ^ M) - (θ₂ - (j₂ : ℝ) / (2 : ℝ) ^ M)|
          ≤ |θ₁ - (j₁ : ℝ) / (2 : ℝ) ^ M| + |θ₂ - (j₂ : ℝ) / (2 : ℝ) ^ M| := abs_sub _ _
        _ ≤ ε + ε := add_le_add hj₁ hj₂
        _ = 2 * ε := by ring
    set N : ℤ := 3 * (j₂ - j₁) - a * (2 : ℤ) ^ M
    have hN_ne : N ≠ 0 := by
      intro h0
      have h3dvd : (3 : ℤ) ∣ a * (2 : ℤ) ^ M := ⟨j₂ - j₁, by dsimp only [N] at h0; linarith⟩
      have hcop : IsCoprime (3 : ℤ) ((2 : ℤ) ^ M) := by
        have hnat : Nat.Coprime 3 (2 ^ M) := (by decide : Nat.Coprime 3 2).pow_right M
        exact_mod_cast hnat.isCoprime
      have h3a : (3 : ℤ) ∣ a := hcop.dvd_of_dvd_mul_right h3dvd
      rcases ha with rfl | rfl <;> omega
    have h1le : (1 : ℝ) ≤ |(N : ℝ)| := by
      have : (1 : ℤ) ≤ |N| := Int.one_le_abs hN_ne
      exact_mod_cast this
    have hN_lt : |(N : ℝ)| < 1 := by
      have hrew : |(N : ℝ)| = |((j₂ - j₁ : ℤ) : ℝ) / (2 : ℝ) ^ M - (a : ℝ) / 3| * (3 * (2 : ℝ) ^ M) := by
        rw [← abs_of_pos (show (0 : ℝ) < 3 * (2 : ℝ) ^ M by positivity), ← abs_mul]
        congr 1; dsimp only [N]; push_cast; field_simp [h2M.ne']
      rw [hrew]
      have h2ε : 2 * ε * (3 * (2 : ℝ) ^ M) < 1 := by
        have hlt := (lt_div_iff₀ (show (0 : ℝ) < 6 * (2 : ℝ) ^ M by positivity)).mp hε
        linarith
      have hle := mul_le_mul_of_nonneg_right htri (show (0 : ℝ) ≤ 3 * (2 : ℝ) ^ M by positivity)
      linarith
    linarith
  rcases hdiff with h13 | h23
  · exact hcontra 1 (Or.inl rfl) (by norm_num; exact h13)
  · exact hcontra 2 (Or.inr rfl) (by norm_num; exact h23)

/-- **Exact Interval-Residue Equidistribution Lemma on `Fin (3^d)`**:
For ANY `[a, b) ⊆ [0, 1]`, ANY `s ≤ d`, and ANY residue `r : Fin (3^s)`, the number of grid points
`y : Fin (3^d)` with `y % 3^s = r` and `a ≤ y / 3^d < b` differs from `(b - a) * 3^(d - s)` by at most `1`! -/
theorem card_interval_mod_bounds {s d : ℕ} (hsd : s ≤ d) (r : Fin (3 ^ s)) {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    let cnt := ((Finset.univ : Finset (Fin (3 ^ d))).filter
      (fun y => y.val % 3 ^ s = r.val ∧ a ≤ (y.val : ℝ) / ((3 ^ d : ℕ) : ℝ) ∧
        (y.val : ℝ) / ((3 ^ d : ℕ) : ℝ) < b)).card
    (b - a) * ((3 ^ (d - s) : ℕ) : ℝ) - 1 ≤ (cnt : ℝ) ∧
    (cnt : ℝ) ≤ (b - a) * ((3 ^ (d - s) : ℕ) : ℝ) + 1 := by
  intro cnt
  have h3d_pos : (0 : ℝ) < ((3 ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have h3s_pos : (0 : ℝ) < ((3 ^ s : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have hpow : 3 ^ d = 3 ^ s * 3 ^ (d - s) := by rw [← pow_add, Nat.add_sub_of_le hsd]
  have hpowR : ((3 ^ d : ℕ) : ℝ) = ((3 ^ s : ℕ) : ℝ) * ((3 ^ (d - s) : ℕ) : ℝ) := by exact_mod_cast hpow
  -- Biject the filtered `y` onto `q ∈ Finset.range (3 ^ (d - s))` via `y = 3^s * q + r`:
  let A : ℝ := (a * ((3 ^ d : ℕ) : ℝ) - (r.val : ℝ)) / ((3 ^ s : ℕ) : ℝ)
  let B : ℝ := (b * ((3 ^ d : ℕ) : ℝ) - (r.val : ℝ)) / ((3 ^ s : ℕ) : ℝ)
  have hB_sub_A : B - A = (b - a) * ((3 ^ (d - s) : ℕ) : ℝ) := by
    dsimp only [A, B]; rw [hpowR]; field_simp [h3s_pos.ne']; ring
  have hA_le_B : A ≤ B := by
    have hnn : 0 ≤ (b - a) * ((3 ^ (d - s) : ℕ) : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    linarith
  have hB_le_N : B ≤ ((3 ^ (d - s) : ℕ) : ℝ) := by
    dsimp only [B]; rw [div_le_iff₀ h3s_pos, hpowR]
    have hr0 : (0 : ℝ) ≤ (r.val : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hcard_eq : cnt = ((Finset.range (3 ^ (d - s))).filter (fun q : ℕ => A ≤ (q : ℝ) ∧ (q : ℝ) < B)).card := by
    dsimp only [cnt]
    refine Finset.card_bij (fun y _ => y.val / 3 ^ s) ?_ ?_ ?_
    · intro y hy
      obtain ⟨_, hmod, hlo, hhi⟩ := Finset.mem_filter.mp hy
      have hq_lt : y.val / 3 ^ s < 3 ^ (d - s) := by
        have hy_lt : y.val < 3 ^ s * 3 ^ (d - s) := by rw [← hpow]; exact y.isLt
        exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr (by rw [mul_comm]; exact hy_lt)
      have hy_eq : (y.val : ℝ) = ((3 ^ s : ℕ) : ℝ) * ((y.val / 3 ^ s : ℕ) : ℝ) + (r.val : ℝ) := by
        have hnat := Nat.div_add_mod y.val (3 ^ s)
        rw [hmod] at hnat
        exact_mod_cast hnat.symm
      rw [le_div_iff₀ h3d_pos] at hlo
      rw [div_lt_iff₀ h3d_pos] at hhi
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq_lt, ?_, ?_⟩
      · dsimp only [A]; rw [div_le_iff₀ h3s_pos]; linarith
      · dsimp only [B]; rw [lt_div_iff₀ h3s_pos]; linarith
    · intro y₁ h1 y₂ h2 hEq
      have hm1 := (Finset.mem_filter.mp h1).2.1
      have hm2 := (Finset.mem_filter.mp h2).2.1
      have hd1 := Nat.div_add_mod y₁.val (3 ^ s)
      have hd2 := Nat.div_add_mod y₂.val (3 ^ s)
      exact Fin.ext (by rw [← hd1, ← hd2, hEq, hm1, hm2])
    · intro q hq
      obtain ⟨hq_lt, hlo, hhi⟩ := Finset.mem_filter.mp hq
      have hq_lt' := Finset.mem_range.mp hq_lt
      have hy_lt : 3 ^ s * q + r.val < 3 ^ d := by
        rw [hpow]; have hr_lt := r.isLt
        have h1 : 3 ^ s * (q + 1) ≤ 3 ^ s * 3 ^ (d - s) := Nat.mul_le_mul_left _ hq_lt'
        linarith
      refine ⟨⟨3 ^ s * q + r.val, hy_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩
      · dsimp only; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      · dsimp only; rw [le_div_iff₀ h3d_pos]; dsimp only [A] at hlo
        rw [div_le_iff₀ h3s_pos] at hlo; simp only [Nat.cast_add, Nat.cast_mul]; linarith
      · dsimp only; rw [div_lt_iff₀ h3d_pos]; dsimp only [B] at hhi
        rw [lt_div_iff₀ h3s_pos] at hhi; simp only [Nat.cast_add, Nat.cast_mul]; linarith
      · dsimp only; rw [Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_eq_of_lt r.isLt, add_zero]
  rw [hcard_eq, ← hB_sub_A]
  -- Count integers `q ∈ range N` with `A ≤ q < B` using `Nat.ceil A` and `Nat.ceil B`:
  set lo : ℕ := ⌈A⌉₊
  set hi : ℕ := ⌈B⌉₊
  have hlo_le_hi : lo ≤ hi := Nat.ceil_mono hA_le_B
  have hhi_le_N : hi ≤ 3 ^ (d - s) := Nat.ceil_le.mpr hB_le_N
  have hset_eq : (Finset.range (3 ^ (d - s))).filter (fun q : ℕ => A ≤ (q : ℝ) ∧ (q : ℝ) < B) = Finset.Ico lo hi := by
    ext q; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨_, hA, hB⟩
      refine ⟨Nat.ceil_le.mpr hA, ?_⟩
      by_contra hge; push Not at hge
      have := Nat.le_ceil B
      have hqR : (hi : ℝ) ≤ (q : ℝ) := by exact_mod_cast hge
      linarith
    · rintro ⟨hlo, hhi⟩
      refine ⟨lt_of_lt_of_le hhi hhi_le_N, ?_, ?_⟩
      · exact le_trans (Nat.le_ceil A) (by exact_mod_cast hlo)
      · exact (Nat.lt_ceil).mp hhi
  rw [hset_eq, Nat.card_Ico, Nat.cast_sub hlo_le_hi]
  have hlo_ge : A ≤ (lo : ℝ) := Nat.le_ceil A
  have hhi_ge : B ≤ (hi : ℝ) := Nat.le_ceil B
  have hlo_lt : (lo : ℝ) < A + 1 ∨ lo = 0 := by
    by_cases hA0 : A ≤ 0
    · right; exact Nat.ceil_eq_zero.mpr hA0
    · left; push Not at hA0; exact Nat.ceil_lt_add_one hA0.le
  have hhi_lt : (hi : ℝ) < B + 1 ∨ hi = 0 := by
    by_cases hB0 : B ≤ 0
    · right; exact Nat.ceil_eq_zero.mpr hB0
    · left; push Not at hB0; exact Nat.ceil_lt_add_one hB0.le
  constructor
  · rcases hlo_lt with h1 | h0
    · linarith
    · have hA_gt : -1 < A := by
        dsimp only [A]; rw [lt_div_iff₀ h3s_pos]
        have hr_lt : (r.val : ℝ) < ((3 ^ s : ℕ) : ℝ) := by exact_mod_cast r.isLt
        have ha_nn : 0 ≤ a * ((3 ^ d : ℕ) : ℝ) := by positivity
        linarith
      rw [h0, Nat.cast_zero]; linarith
  · rcases hhi_lt with h1 | h0
    · linarith
    · rw [h0, Nat.cast_zero]
      have hlo0 : lo = 0 := by omega
      rw [hlo0, Nat.cast_zero]; linarith

/-- **1-Step `wall1T4` Interval Preservation**:
If `y / 3^(d+1) ∈ J_{m, j, t}(4 η + C_spec / 3^(d+1))` (`m ≥ 3, t ≥ 2`), then
`(wall1T4 spec (d+1) y) / 3^(d+1) ∈ J_{m-2, j % 2^(m-2), t-2}(η)`! -/
private theorem wall1T4_maps_dyadInt (spec : Wall1OpSpec) {d M₀ L m j t : ℕ} {δ η : ℝ}
    (hδ0 : 0 < δ) (hδ : δ < 1 / (6 * (2 : ℝ) ^ (M₀ + L)))
    (hm3 : 3 ≤ m) (hmU : m ≤ M₀ + L) (hj : j ∈ oddRange m) (ht2 : 2 ≤ t) (hη : 0 ≤ η)
    {y : Fin (3 ^ (d + 1))}
    (hy : inDyadInt m j t δ (4 * η + specShiftBound spec / ((3 ^ (d + 1) : ℕ) : ℝ))
      ((y.val : ℝ) / ((3 ^ (d + 1) : ℕ) : ℝ))) :
    inDyadInt (m - 2) (j % 2 ^ (m - 2)) (t - 2) δ η
      (((wall1T4 spec (d + 1) y).val : ℝ) / ((3 ^ (d + 1) : ℕ) : ℝ)) ∧
    j % 2 ^ (m - 2) ∈ oddRange (m - 2) := by
  have hj_lt : j < 2 ^ m := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  have hj_odd : j % 2 = 1 := (Finset.mem_filter.mp hj).2
  have hodd' : j % 2 ^ (m - 2) ∈ oddRange (m - 2) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.pow_pos (by decide))), ?_⟩
    rw [Nat.mod_mod_of_dvd j (dvd_pow_self 2 (by omega : m - 2 ≠ 0))]; exact hj_odd
  refine ⟨?_, hodd'⟩
  let N : ℕ := 3 ^ (d + 1)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  set q : ℕ := j / 2 ^ (m - 2)
  set j' : ℕ := j % 2 ^ (m - 2)
  have hj_split : 4 * ((j : ℝ) / (2 : ℝ) ^ m) = (q : ℝ) + (j' : ℝ) / (2 : ℝ) ^ (m - 2) := by
    have hpow : (2 : ℝ) ^ m = 4 * (2 : ℝ) ^ (m - 2) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_add, show 2 + (m - 2) = m by omega]
    have hdiv : (j : ℝ) = (2 : ℝ) ^ (m - 2) * (q : ℝ) + (j' : ℝ) := by
      exact_mod_cast (Nat.div_add_mod j (2 ^ (m - 2))).symm
    rw [hpow, hdiv]; field_simp [(by positivity : (2 : ℝ) ^ (m - 2) ≠ 0)]
  have hshift_le : (spec.c0 : ℝ) / (N : ℝ) ≤ specShiftBound spec / (N : ℝ) := by
    apply div_le_div_of_nonneg_right _ hN_pos.le
    unfold specShiftBound; push_cast; linarith
  have hpow_t : 4 * (δ / (2 : ℝ) ^ t) = δ / (2 : ℝ) ^ (t - 2) := by
    rw [show (2 : ℝ) ^ t = 4 * (2 : ℝ) ^ (t - 2) by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_add, show 2 + (t - 2) = t by omega]]
    field_simp [(by positivity : (2 : ℝ) ^ (t - 2) ≠ 0)]
  have hpow_t1 : 4 * (δ / (2 : ℝ) ^ (t + 1)) = δ / (2 : ℝ) ^ (t - 2 + 1) := by
    rw [show (2 : ℝ) ^ (t + 1) = 4 * (2 : ℝ) ^ (t - 2 + 1) by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_add, show 2 + (t - 2 + 1) = t + 1 by omega]]
    field_simp [(by positivity : (2 : ℝ) ^ (t - 2 + 1) ≠ 0)]
  have hlo0 : dyadIntLo (m - 2) j' (t - 2) δ + η ≤
      (4 * (y.val : ℝ) + (spec.c0 : ℝ)) / (N : ℝ) - (q : ℝ) := by
    have h1 : (j : ℝ) / (2 : ℝ) ^ m - δ / (2 : ℝ) ^ t + (4 * η + specShiftBound spec / (N : ℝ)) ≤
        (y.val : ℝ) / (N : ℝ) := hy.1
    unfold dyadIntLo
    have hnn : 0 ≤ (spec.c0 : ℝ) / (N : ℝ) := by positivity
    have hsp : 0 ≤ specShiftBound spec / (N : ℝ) := by have := specShiftBound_pos spec; positivity
    have hrew : (4 * (y.val : ℝ) + (spec.c0 : ℝ)) / (N : ℝ) = 4 * ((y.val : ℝ) / (N : ℝ)) + (spec.c0 : ℝ) / (N : ℝ) := by ring
    rw [hrew]; linarith [hj_split, hpow_t]
  have hhi0 : (4 * (y.val : ℝ) + (spec.c0 : ℝ)) / (N : ℝ) - (q : ℝ) <
      dyadIntHi (m - 2) j' (t - 2) δ - η := by
    have h2 : (y.val : ℝ) / (N : ℝ) <
        (j : ℝ) / (2 : ℝ) ^ m - δ / (2 : ℝ) ^ (t + 1) - (4 * η + specShiftBound spec / (N : ℝ)) := hy.2
    unfold dyadIntHi
    have hsp : 0 ≤ specShiftBound spec / (N : ℝ) := by have := specShiftBound_pos spec; positivity
    have hrew : (4 * (y.val : ℝ) + (spec.c0 : ℝ)) / (N : ℝ) = 4 * ((y.val : ℝ) / (N : ℝ)) + (spec.c0 : ℝ) / (N : ℝ) := by ring
    rw [hrew]; linarith [hj_split, hpow_t1, hshift_le]
  -- Deduce `q * N ≤ 4 * y.val + spec.c0 < (q + 1) * N`, so `(4 * y.val + spec.c0) % N = 4 * y.val + spec.c0 - q * N`!
  have hj'_ge1 : (1 : ℝ) / (2 : ℝ) ^ (m - 2) ≤ (j' : ℝ) / (2 : ℝ) ^ (m - 2) := by
    have h1 : 1 ≤ j' := by have := (Finset.mem_filter.mp hodd').2; omega
    exact div_le_div_of_nonneg_right (by exact_mod_cast h1) (by positivity)
  have hδ_lt_unit : δ / (2 : ℝ) ^ (t - 2) < 1 / (2 : ℝ) ^ (m - 2) := by
    have h1 : δ / (2 : ℝ) ^ (t - 2) ≤ δ := div_le_self hδ0.le (one_le_pow₀ (by norm_num))
    have h2 : (2 : ℝ) ^ (m - 2) ≤ (2 : ℝ) ^ (M₀ + L) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : 1 / (6 * (2 : ℝ) ^ (M₀ + L)) < 1 / (2 : ℝ) ^ (m - 2) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith [show (0 : ℝ) < (2 : ℝ) ^ (M₀ + L) by positivity]
    linarith
  have hlo_pos : 0 ≤ dyadIntLo (m - 2) j' (t - 2) δ + η := by unfold dyadIntLo; linarith
  have hhi_lt1 : dyadIntHi (m - 2) j' (t - 2) δ - η < 1 := by
    unfold dyadIntHi
    have hlt1 : (j' : ℝ) / (2 : ℝ) ^ (m - 2) < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast Nat.mod_lt j (Nat.pow_pos (by decide)))
    have hpos : 0 < δ / (2 : ℝ) ^ (t - 2 + 1) := by positivity
    linarith
  have hge : q * N ≤ 4 * y.val + spec.c0 := by
    have hR : (q : ℝ) * (N : ℝ) ≤ (4 * y.val + spec.c0 : ℕ) := by
      push_cast; have := (le_div_iff₀ hN_pos).mp (show (q : ℝ) ≤ (4 * (y.val : ℝ) + (spec.c0 : ℝ)) / (N : ℝ) by linarith)
      linarith
    exact_mod_cast hR
  have hlt : 4 * y.val + spec.c0 - q * N < N := by
    have hR : ((4 * y.val + spec.c0 : ℕ) : ℝ) < ((q + 1 : ℕ) : ℝ) * (N : ℝ) := by
      push_cast; have := (div_lt_iff₀ hN_pos).mp (show (4 * (y.val : ℝ) + (spec.c0 : ℝ)) / (N : ℝ) < (q : ℝ) + 1 by linarith)
      linarith
    have hN' : 4 * y.val + spec.c0 < (q + 1) * N := by exact_mod_cast hR
    have hmul : (q + 1) * N = q * N + N := by ring
    omega
  have hmod_nat : (4 * y.val + spec.c0) % N = 4 * y.val + spec.c0 - q * N := by
    have hrew : 4 * y.val + spec.c0 = N * q + (4 * y.val + spec.c0 - q * N) := by rw [mul_comm N q]; omega
    conv_lhs => rw [hrew]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have hval_eq : (((wall1T4 spec (d + 1) y).val : ℝ) / (N : ℝ)) =
      (4 * (y.val : ℝ) + (spec.c0 : ℝ)) / (N : ℝ) - (q : ℝ) := by
    change (((4 * y.val + spec.c0) % N : ℕ) : ℝ) / (N : ℝ) = _
    rw [hmod_nat, Nat.cast_sub hge]; push_cast; field_simp [hN_pos.ne']
  rw [hval_eq]
  exact ⟨hlo0, hhi0⟩

/-- **1-Step `wall1Branch` Interval Preservation** (both `r0` mult-4 branch and `r2` mult-2 branch!). -/
private theorem wall1Branch_maps_dyadInt (spec : Wall1OpSpec) {d M₀ L m j t : ℕ} {δ η : ℝ}
    (hδ0 : 0 < δ) (hδ : δ < 1 / (6 * (2 : ℝ) ^ (M₀ + L)))
    (hm3 : 3 ≤ m) (hmU : m ≤ M₀ + L) (hj : j ∈ oddRange m) (ht2 : 2 ≤ t) (hη : 0 ≤ η)
    {y : Fin (3 ^ (d + 1))}
    (hy : inDyadInt m j t δ (4 * η + specShiftBound spec / ((3 ^ (d + 1) : ℕ) : ℝ))
      ((y.val : ℝ) / ((3 ^ (d + 1) : ℕ) : ℝ))) :
    (y.val % 3 = spec.r0 →
      inDyadInt (m - 2) (j % 2 ^ (m - 2)) (t - 2) δ η
        ((((4 * (y.val / 3) + spec.c1) % 3 ^ d : ℕ) : ℝ) / ((3 ^ d : ℕ) : ℝ)) ∧
      j % 2 ^ (m - 2) ∈ oddRange (m - 2)) ∧
    (y.val % 3 = spec.r2 →
      inDyadInt (m - 1) (j % 2 ^ (m - 1)) (t - 1) δ η
        ((((2 * (y.val / 3) + spec.c2) % 3 ^ d : ℕ) : ℝ) / ((3 ^ d : ℕ) : ℝ)) ∧
      j % 2 ^ (m - 1) ∈ oddRange (m - 1)) := by
  have hj_odd : j % 2 = 1 := (Finset.mem_filter.mp hj).2
  let N1 : ℕ := 3 ^ (d + 1)
  let N0 : ℕ := 3 ^ d
  have hN1_eq : (N1 : ℝ) = 3 * (N0 : ℝ) := by dsimp only [N1, N0]; rw [pow_succ']; push_cast; ring
  have hN0_pos : (0 : ℝ) < (N0 : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have hN1_pos : (0 : ℝ) < (N1 : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  constructor
  · intro hmod0
    have hodd' : j % 2 ^ (m - 2) ∈ oddRange (m - 2) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.pow_pos (by decide))), ?_⟩
      rw [Nat.mod_mod_of_dvd j (dvd_pow_self 2 (by omega : m - 2 ≠ 0))]; exact hj_odd
    refine ⟨?_, hodd'⟩
    set q : ℕ := j / 2 ^ (m - 2)
    set j' : ℕ := j % 2 ^ (m - 2)
    have hj_split : 4 * ((j : ℝ) / (2 : ℝ) ^ m) = (q : ℝ) + (j' : ℝ) / (2 : ℝ) ^ (m - 2) := by
      have hpow : (2 : ℝ) ^ m = 4 * (2 : ℝ) ^ (m - 2) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_add, show 2 + (m - 2) = m by omega]
      have hdiv : (j : ℝ) = (2 : ℝ) ^ (m - 2) * (q : ℝ) + (j' : ℝ) := by
        exact_mod_cast (Nat.div_add_mod j (2 ^ (m - 2))).symm
      rw [hpow, hdiv]; field_simp [(by positivity : (2 : ℝ) ^ (m - 2) ≠ 0)]
    have hpow_t : 4 * (δ / (2 : ℝ) ^ t) = δ / (2 : ℝ) ^ (t - 2) := by
      rw [show (2 : ℝ) ^ t = 4 * (2 : ℝ) ^ (t - 2) by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_add, show 2 + (t - 2) = t by omega]]
      field_simp [(by positivity : (2 : ℝ) ^ (t - 2) ≠ 0)]
    have hpow_t1 : 4 * (δ / (2 : ℝ) ^ (t + 1)) = δ / (2 : ℝ) ^ (t - 2 + 1) := by
      rw [show (2 : ℝ) ^ (t + 1) = 4 * (2 : ℝ) ^ (t - 2 + 1) by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_add, show 2 + (t - 2 + 1) = t + 1 by omega]]
      field_simp [(by positivity : (2 : ℝ) ^ (t - 2 + 1) ≠ 0)]
    have hy_div3 : (4 * ((y.val / 3 : ℕ) : ℝ) + (spec.c1 : ℝ)) / (N0 : ℝ) =
        4 * ((y.val : ℝ) / (N1 : ℝ)) + (3 * (spec.c1 : ℝ) - 4 * (spec.r0 : ℝ)) / (N1 : ℝ) := by
      have hdiv : (y.val : ℝ) = 3 * ((y.val / 3 : ℕ) : ℝ) + (spec.r0 : ℝ) := by
        have := Nat.div_add_mod y.val 3; rw [hmod0] at this; exact_mod_cast this.symm
      rw [hdiv, hN1_eq]; field_simp [hN0_pos.ne']; ring
    have herr_abs : |(3 * (spec.c1 : ℝ) - 4 * (spec.r0 : ℝ)) / (N1 : ℝ)| ≤ specShiftBound spec / (N1 : ℝ) := by
      rw [abs_div, abs_of_pos hN1_pos]
      apply div_le_div_of_nonneg_right _ hN1_pos.le
      have hr0 : (spec.r0 : ℝ) ≤ 3 := by exact_mod_cast spec.hr0.le
      unfold specShiftBound; push_cast; rw [abs_le]; constructor <;> linarith
    have hlo0 : dyadIntLo (m - 2) j' (t - 2) δ + η ≤
        (4 * ((y.val / 3 : ℕ) : ℝ) + (spec.c1 : ℝ)) / (N0 : ℝ) - (q : ℝ) := by
      have h1 : (j : ℝ) / (2 : ℝ) ^ m - δ / (2 : ℝ) ^ t + (4 * η + specShiftBound spec / (N1 : ℝ)) ≤
          (y.val : ℝ) / (N1 : ℝ) := hy.1
      unfold dyadIntLo
      have h2 := (abs_le.mp herr_abs).1
      have hsp : 0 ≤ specShiftBound spec / (N1 : ℝ) := by have := specShiftBound_pos spec; positivity
      rw [hy_div3]; linarith [hj_split, hpow_t]
    have hhi0 : (4 * ((y.val / 3 : ℕ) : ℝ) + (spec.c1 : ℝ)) / (N0 : ℝ) - (q : ℝ) <
        dyadIntHi (m - 2) j' (t - 2) δ - η := by
      have h1 : (y.val : ℝ) / (N1 : ℝ) <
          (j : ℝ) / (2 : ℝ) ^ m - δ / (2 : ℝ) ^ (t + 1) - (4 * η + specShiftBound spec / (N1 : ℝ)) := hy.2
      unfold dyadIntHi
      have h2 := (abs_le.mp herr_abs).2
      have hsp : 0 ≤ specShiftBound spec / (N1 : ℝ) := by have := specShiftBound_pos spec; positivity
      rw [hy_div3]; linarith [hj_split, hpow_t1]
    have hj'_ge1 : (1 : ℝ) / (2 : ℝ) ^ (m - 2) ≤ (j' : ℝ) / (2 : ℝ) ^ (m - 2) := by
      have h1 : 1 ≤ j' := by have := (Finset.mem_filter.mp hodd').2; omega
      exact div_le_div_of_nonneg_right (by exact_mod_cast h1) (by positivity)
    have hδ_lt_unit : δ / (2 : ℝ) ^ (t - 2) < 1 / (2 : ℝ) ^ (m - 2) := by
      have h1 : δ / (2 : ℝ) ^ (t - 2) ≤ δ := div_le_self hδ0.le (one_le_pow₀ (by norm_num))
      have h2 : (2 : ℝ) ^ (m - 2) ≤ (2 : ℝ) ^ (M₀ + L) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : 1 / (6 * (2 : ℝ) ^ (M₀ + L)) < 1 / (2 : ℝ) ^ (m - 2) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith [show (0 : ℝ) < (2 : ℝ) ^ (M₀ + L) by positivity]
      linarith
    have hlo_pos : 0 ≤ dyadIntLo (m - 2) j' (t - 2) δ + η := by unfold dyadIntLo; linarith
    have hhi_lt1 : dyadIntHi (m - 2) j' (t - 2) δ - η < 1 := by
      unfold dyadIntHi
      have hlt1 : (j' : ℝ) / (2 : ℝ) ^ (m - 2) < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast Nat.mod_lt j (Nat.pow_pos (by decide)))
      have hpos : 0 < δ / (2 : ℝ) ^ (t - 2 + 1) := by positivity
      linarith
    have hge_nat : q * N0 ≤ 4 * (y.val / 3) + spec.c1 := by
      have hR : (q : ℝ) * (N0 : ℝ) ≤ ((4 * (y.val / 3) + spec.c1 : ℕ) : ℝ) := by
        push_cast; have := (le_div_iff₀ hN0_pos).mp (show (q : ℝ) ≤ (4 * ((y.val / 3 : ℕ) : ℝ) + (spec.c1 : ℝ)) / (N0 : ℝ) by linarith)
        linarith
      exact_mod_cast hR
    have hlt_nat : 4 * (y.val / 3) + spec.c1 - q * N0 < N0 := by
      have hR : ((4 * (y.val / 3) + spec.c1 : ℕ) : ℝ) < ((q + 1 : ℕ) : ℝ) * (N0 : ℝ) := by
        push_cast; have := (div_lt_iff₀ hN0_pos).mp (show (4 * ((y.val / 3 : ℕ) : ℝ) + (spec.c1 : ℝ)) / (N0 : ℝ) < (q : ℝ) + 1 by linarith)
        linarith
      have hN' : 4 * (y.val / 3) + spec.c1 < (q + 1) * N0 := by exact_mod_cast hR
      have hmul : (q + 1) * N0 = q * N0 + N0 := by ring
      omega
    have hmod_nat : (4 * (y.val / 3) + spec.c1) % N0 = 4 * (y.val / 3) + spec.c1 - q * N0 := by
      have hrew : 4 * (y.val / 3) + spec.c1 = N0 * q + (4 * (y.val / 3) + spec.c1 - q * N0) := by rw [mul_comm N0 q]; omega
      conv_lhs => rw [hrew]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_nat]
    have hval_eq : (((4 * (y.val / 3) + spec.c1) % N0 : ℕ) : ℝ) / (N0 : ℝ) =
        (4 * ((y.val / 3 : ℕ) : ℝ) + (spec.c1 : ℝ)) / (N0 : ℝ) - (q : ℝ) := by
      rw [hmod_nat, Nat.cast_sub hge_nat]; push_cast; field_simp [hN0_pos.ne']
    rw [hval_eq]; exact ⟨hlo0, hhi0⟩
  · intro hmod2
    have hodd' : j % 2 ^ (m - 1) ∈ oddRange (m - 1) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.pow_pos (by decide))), ?_⟩
      rw [Nat.mod_mod_of_dvd j (dvd_pow_self 2 (by omega : m - 1 ≠ 0))]; exact hj_odd
    refine ⟨?_, hodd'⟩
    set q : ℕ := j / 2 ^ (m - 1)
    set j' : ℕ := j % 2 ^ (m - 1)
    have hj_split : 2 * ((j : ℝ) / (2 : ℝ) ^ m) = (q : ℝ) + (j' : ℝ) / (2 : ℝ) ^ (m - 1) := by
      have hpow : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
        rw [← pow_succ', show m - 1 + 1 = m by omega]
      have hdiv : (j : ℝ) = (2 : ℝ) ^ (m - 1) * (q : ℝ) + (j' : ℝ) := by
        exact_mod_cast (Nat.div_add_mod j (2 ^ (m - 1))).symm
      rw [hpow, hdiv]; field_simp [(by positivity : (2 : ℝ) ^ (m - 1) ≠ 0)]
    have hpow_t : 2 * (δ / (2 : ℝ) ^ t) = δ / (2 : ℝ) ^ (t - 1) := by
      rw [show (2 : ℝ) ^ t = 2 * (2 : ℝ) ^ (t - 1) by rw [← pow_succ', show t - 1 + 1 = t by omega]]
      field_simp [(by positivity : (2 : ℝ) ^ (t - 1) ≠ 0)]
    have hpow_t1 : 2 * (δ / (2 : ℝ) ^ (t + 1)) = δ / (2 : ℝ) ^ (t - 1 + 1) := by
      rw [show (2 : ℝ) ^ (t + 1) = 2 * (2 : ℝ) ^ (t - 1 + 1) by rw [← pow_succ', show t - 1 + 1 + 1 = t + 1 by omega]]
      field_simp [(by positivity : (2 : ℝ) ^ (t - 1 + 1) ≠ 0)]
    have hy_div3 : (2 * ((y.val / 3 : ℕ) : ℝ) + (spec.c2 : ℝ)) / (N0 : ℝ) =
        2 * ((y.val : ℝ) / (N1 : ℝ)) + (3 * (spec.c2 : ℝ) - 2 * (spec.r2 : ℝ)) / (N1 : ℝ) := by
      have hdiv : (y.val : ℝ) = 3 * ((y.val / 3 : ℕ) : ℝ) + (spec.r2 : ℝ) := by
        have := Nat.div_add_mod y.val 3; rw [hmod2] at this; exact_mod_cast this.symm
      rw [hdiv, hN1_eq]; field_simp [hN0_pos.ne']; ring
    have herr_abs : |(3 * (spec.c2 : ℝ) - 2 * (spec.r2 : ℝ)) / (N1 : ℝ)| ≤ specShiftBound spec / (N1 : ℝ) := by
      rw [abs_div, abs_of_pos hN1_pos]
      apply div_le_div_of_nonneg_right _ hN1_pos.le
      have hr2 : (spec.r2 : ℝ) ≤ 3 := by exact_mod_cast spec.hr2.le
      unfold specShiftBound; push_cast; rw [abs_le]; constructor <;> linarith
    have hlo0 : dyadIntLo (m - 1) j' (t - 1) δ + η ≤
        (2 * ((y.val / 3 : ℕ) : ℝ) + (spec.c2 : ℝ)) / (N0 : ℝ) - (q : ℝ) := by
      have h1 : (j : ℝ) / (2 : ℝ) ^ m - δ / (2 : ℝ) ^ t + (4 * η + specShiftBound spec / (N1 : ℝ)) ≤
          (y.val : ℝ) / (N1 : ℝ) := hy.1
      unfold dyadIntLo
      have h2 := (abs_le.mp herr_abs).1
      have hsp : 0 ≤ specShiftBound spec / (N1 : ℝ) := by have := specShiftBound_pos spec; positivity
      rw [hy_div3]; linarith [hj_split, hpow_t]
    have hhi0 : (2 * ((y.val / 3 : ℕ) : ℝ) + (spec.c2 : ℝ)) / (N0 : ℝ) - (q : ℝ) <
        dyadIntHi (m - 1) j' (t - 1) δ - η := by
      have h1 : (y.val : ℝ) / (N1 : ℝ) <
          (j : ℝ) / (2 : ℝ) ^ m - δ / (2 : ℝ) ^ (t + 1) - (4 * η + specShiftBound spec / (N1 : ℝ)) := hy.2
      unfold dyadIntHi
      have h2 := (abs_le.mp herr_abs).2
      have hsp : 0 ≤ specShiftBound spec / (N1 : ℝ) := by have := specShiftBound_pos spec; positivity
      rw [hy_div3]; linarith [hj_split, hpow_t1]
    have hj'_ge1 : (1 : ℝ) / (2 : ℝ) ^ (m - 1) ≤ (j' : ℝ) / (2 : ℝ) ^ (m - 1) := by
      have h1 : 1 ≤ j' := by have := (Finset.mem_filter.mp hodd').2; omega
      exact div_le_div_of_nonneg_right (by exact_mod_cast h1) (by positivity)
    have hδ_lt_unit : δ / (2 : ℝ) ^ (t - 1) < 1 / (2 : ℝ) ^ (m - 1) := by
      have h1 : δ / (2 : ℝ) ^ (t - 1) ≤ δ := div_le_self hδ0.le (one_le_pow₀ (by norm_num))
      have h2 : (2 : ℝ) ^ (m - 1) ≤ (2 : ℝ) ^ (M₀ + L) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : 1 / (6 * (2 : ℝ) ^ (M₀ + L)) < 1 / (2 : ℝ) ^ (m - 1) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith [show (0 : ℝ) < (2 : ℝ) ^ (M₀ + L) by positivity]
      linarith
    have hlo_pos : 0 ≤ dyadIntLo (m - 1) j' (t - 1) δ + η := by unfold dyadIntLo; linarith
    have hhi_lt1 : dyadIntHi (m - 1) j' (t - 1) δ - η < 1 := by
      unfold dyadIntHi
      have hlt1 : (j' : ℝ) / (2 : ℝ) ^ (m - 1) < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast Nat.mod_lt j (Nat.pow_pos (by decide)))
      have hpos : 0 < δ / (2 : ℝ) ^ (t - 1 + 1) := by positivity
      linarith
    have hge_nat : q * N0 ≤ 2 * (y.val / 3) + spec.c2 := by
      have hR : (q : ℝ) * (N0 : ℝ) ≤ ((2 * (y.val / 3) + spec.c2 : ℕ) : ℝ) := by
        push_cast; have := (le_div_iff₀ hN0_pos).mp (show (q : ℝ) ≤ (2 * ((y.val / 3 : ℕ) : ℝ) + (spec.c2 : ℝ)) / (N0 : ℝ) by linarith)
        linarith
      exact_mod_cast hR
    have hlt_nat : 2 * (y.val / 3) + spec.c2 - q * N0 < N0 := by
      have hR : ((2 * (y.val / 3) + spec.c2 : ℕ) : ℝ) < ((q + 1 : ℕ) : ℝ) * (N0 : ℝ) := by
        push_cast; have := (div_lt_iff₀ hN0_pos).mp (show (2 * ((y.val / 3 : ℕ) : ℝ) + (spec.c2 : ℝ)) / (N0 : ℝ) < (q : ℝ) + 1 by linarith)
        linarith
      have hN' : 2 * (y.val / 3) + spec.c2 < (q + 1) * N0 := by exact_mod_cast hR
      have hmul : (q + 1) * N0 = q * N0 + N0 := by ring
      omega
    have hmod_nat : (2 * (y.val / 3) + spec.c2) % N0 = 2 * (y.val / 3) + spec.c2 - q * N0 := by
      have hrew : 2 * (y.val / 3) + spec.c2 = N0 * q + (2 * (y.val / 3) + spec.c2 - q * N0) := by rw [mul_comm N0 q]; omega
      conv_lhs => rw [hrew]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_nat]
    have hval_eq : (((2 * (y.val / 3) + spec.c2) % N0 : ℕ) : ℝ) / (N0 : ℝ) =
        (2 * ((y.val / 3 : ℕ) : ℝ) + (spec.c2 : ℝ)) / (N0 : ℝ) - (q : ℝ) := by
      rw [hmod_nat, Nat.cast_sub hge_nat]; push_cast; field_simp [hN0_pos.ne']
    rw [hval_eq]; exact ⟨hlo0, hhi0⟩

/-- Recursive interior buffer for `n` iterations of `wall1T4 spec (d + 1)`. -/
private noncomputable def t4Buf (spec : Wall1OpSpec) (d : ℕ) (η : ℝ) : ℕ → ℝ
  | 0 => η
  | n + 1 => 4 * t4Buf spec d η n + specShiftBound spec / ((3 ^ (d + 1) : ℕ) : ℝ)

private theorem t4Buf_nonneg (spec : Wall1OpSpec) (d : ℕ) {η : ℝ} (hη : 0 ≤ η) (n : ℕ) :
    0 ≤ t4Buf spec d η n := by
  induction n with
  | zero => exact hη
  | succ n ih => unfold t4Buf; have := specShiftBound_pos spec; positivity

private theorem t4Buf_eq (spec : Wall1OpSpec) (d : ℕ) (η : ℝ) (n : ℕ) :
    t4Buf spec d η n =
      (4 : ℝ) ^ n * η + ((4 : ℝ) ^ n - 1) / 3 * (specShiftBound spec / ((3 ^ (d + 1) : ℕ) : ℝ)) := by
  induction n with
  | zero => unfold t4Buf; ring
  | succ n ih => unfold t4Buf; rw [ih, pow_succ']; ring

private theorem t4Buf_le_iterBuf_step (spec : Wall1OpSpec) (V d : ℕ) {η : ℝ} (hη : 0 ≤ η)
    {j : ℕ} (hj : j < V) :
    t4Buf spec d (4 * η + specShiftBound spec / ((3 ^ (d + 1) : ℕ) : ℝ)) j ≤
      (4 : ℝ) ^ (V + 1) * (η + specShiftBound spec / ((3 ^ d : ℕ) : ℝ)) := by
  rw [t4Buf_eq]
  have hpow : (4 : ℝ) ^ (j + 1) ≤ (4 : ℝ) ^ (V + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h3le : (1 : ℝ) / ((3 ^ (d + 1) : ℕ) : ℝ) ≤ 1 / ((3 ^ d : ℕ) : ℝ) := by
    apply div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr (Nat.pow_pos (by decide)))
    exact_mod_cast Nat.pow_le_pow_right (by decide) (Nat.le_succ d)
  have hC0 : 0 ≤ specShiftBound spec := (specShiftBound_pos spec).le
  have hCd1 : specShiftBound spec / ((3 ^ (d + 1) : ℕ) : ℝ) ≤ specShiftBound spec / ((3 ^ d : ℕ) : ℝ) := by
    have := mul_le_mul_of_nonneg_left h3le hC0
    simpa only [mul_one_div] using this
  have hCd1_nn : 0 ≤ specShiftBound spec / ((3 ^ (d + 1) : ℕ) : ℝ) := by positivity
  have h4j1 : (4 : ℝ) ^ (j + 1) = (4 : ℝ) ^ j * 4 := pow_succ (4 : ℝ) j
  have hcoeff : (4 : ℝ) ^ j + ((4 : ℝ) ^ j - 1) / 3 ≤ (4 : ℝ) ^ (j + 1) := by
    have h4j_pos : (0 : ℝ) ≤ (4 : ℝ) ^ j := by positivity
    linarith [h4j1]
  calc (4 : ℝ) ^ j * (4 * η + specShiftBound spec / ((3 ^ (d + 1) : ℕ) : ℝ)) +
        ((4 : ℝ) ^ j - 1) / 3 * (specShiftBound spec / ((3 ^ (d + 1) : ℕ) : ℝ))
      = (4 : ℝ) ^ (j + 1) * η + ((4 : ℝ) ^ j + ((4 : ℝ) ^ j - 1) / 3) *
          (specShiftBound spec / ((3 ^ (d + 1) : ℕ) : ℝ)) := by rw [h4j1]; ring
    _ ≤ (4 : ℝ) ^ (j + 1) * η + (4 : ℝ) ^ (j + 1) *
          (specShiftBound spec / ((3 ^ (d + 1) : ℕ) : ℝ)) := by
        gcongr
    _ ≤ (4 : ℝ) ^ (j + 1) * η + (4 : ℝ) ^ (j + 1) *
          (specShiftBound spec / ((3 ^ d : ℕ) : ℝ)) := by
        gcongr
    _ = (4 : ℝ) ^ (j + 1) * (η + specShiftBound spec / ((3 ^ d : ℕ) : ℝ)) := by ring
    _ ≤ (4 : ℝ) ^ (V + 1) * (η + specShiftBound spec / ((3 ^ d : ℕ) : ℝ)) := by
        have hnn : 0 ≤ η + specShiftBound spec / ((3 ^ d : ℕ) : ℝ) := by positivity
        exact mul_le_mul_of_nonneg_right hpow hnn

private theorem inDyadInt_mono {m j t : ℕ} {δ η₁ η₂ θ : ℝ} (hη : η₁ ≤ η₂)
    (h : inDyadInt m j t δ η₂ θ) : inDyadInt m j t δ η₁ θ :=
  ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Multi-step `wall1T4^[n]` interval preservation. -/
private theorem wall1T4_iter_maps_dyadInt (spec : Wall1OpSpec) {d M₀ L : ℕ} {δ η : ℝ}
    (hδ0 : 0 < δ) (hδ : δ < 1 / (6 * (2 : ℝ) ^ (M₀ + L))) (hη : 0 ≤ η) :
    ∀ n m j t : ℕ, 2 * n + 1 ≤ m → m ≤ M₀ + L → j ∈ oddRange m → 2 * n ≤ t →
      ∀ y : Fin (3 ^ (d + 1)),
        inDyadInt m j t δ (t4Buf spec d η n) ((y.val : ℝ) / ((3 ^ (d + 1) : ℕ) : ℝ)) →
        inDyadInt (m - 2 * n) (j % 2 ^ (m - 2 * n)) (t - 2 * n) δ η
          ((((wall1T4 spec (d + 1))^[n] y).val : ℝ) / ((3 ^ (d + 1) : ℕ) : ℝ)) ∧
        j % 2 ^ (m - 2 * n) ∈ oddRange (m - 2 * n) := by
  intro n
  induction n with
  | zero =>
    intro m j t _ _ hj _ y hy
    simp only [Nat.mul_zero, Nat.sub_zero, Function.iterate_zero, id_eq]
    have hj_lt : j < 2 ^ m := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    rw [Nat.mod_eq_of_lt hj_lt]
    exact ⟨hy, hj⟩
  | succ n ih =>
    intro m j t hm hmU hj ht y hy
    have hstep := wall1T4_maps_dyadInt spec hδ0 hδ (by omega) hmU hj (by omega)
      (t4Buf_nonneg spec d hη n) hy
    have hrec := ih (m - 2) (j % 2 ^ (m - 2)) (t - 2) (by omega) (by omega) hstep.2 (by omega)
      (wall1T4 spec (d + 1) y) hstep.1
    rw [Function.iterate_succ_apply]
    have hsub_m : m - 2 - 2 * n = m - 2 * (n + 1) := by omega
    have hsub_t : t - 2 - 2 * n = t - 2 * (n + 1) := by omega
    have hmod : j % 2 ^ (m - 2) % 2 ^ (m - 2 * (n + 1)) = j % 2 ^ (m - 2 * (n + 1)) :=
      Nat.mod_mod_of_dvd j (Nat.pow_dvd_pow 2 (by omega))
    rw [hsub_m, hsub_t, hmod] at hrec
    exact hrec

/-- Modular compatibility of `wall1T4` from level `d + 1` down to `s + 1` (`s ≤ d`). -/
private theorem wall1T4_mod (spec : Wall1OpSpec) {s d : ℕ} (hsd : s ≤ d) (y : Fin (3 ^ (d + 1))) :
    (wall1T4 spec (d + 1) y).val % 3 ^ (s + 1) =
      (wall1T4 spec (s + 1) ⟨y.val % 3 ^ (s + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩).val := by
  change ((4 * y.val + spec.c0) % 3 ^ (d + 1)) % 3 ^ (s + 1) =
    (4 * (y.val % 3 ^ (s + 1)) + spec.c0) % 3 ^ (s + 1)
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 (Nat.succ_le_succ hsd))]
  simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]

private theorem wall1T4_iter_mod (spec : Wall1OpSpec) {s d : ℕ} (hsd : s ≤ d) :
    ∀ n (y : Fin (3 ^ (d + 1))),
      ((wall1T4 spec (d + 1))^[n] y).val % 3 ^ (s + 1) =
        ((wall1T4 spec (s + 1))^[n] ⟨y.val % 3 ^ (s + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩).val := by
  intro n
  induction n with
  | zero => intro y; rfl
  | succ n ih =>
    intro y
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', wall1T4_mod spec hsd]
    exact congrArg (fun x => (wall1T4 spec (s + 1) x).val) (Fin.ext (ih y))

/-- Modular compatibility of `wall1Branch` from level `d + 1` down to `s + 1` (`s ≤ d`). -/
private theorem wall1Branch_mod (spec : Wall1OpSpec) {s d : ℕ} (hsd : s ≤ d)
    (u : Fin (3 ^ s) → ℝ) (y : Fin (3 ^ (d + 1))) :
    wall1Branch spec (fun z : Fin (3 ^ d) => u ⟨z.val % 3 ^ s, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) y =
      wall1Branch spec u ⟨y.val % 3 ^ (s + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
  have hmod3 : y.val % 3 = (y.val % 3 ^ (s + 1)) % 3 := by
    rw [Nat.mod_mod_of_dvd y.val (dvd_pow_self 3 (Nat.succ_ne_zero s))]
  have hdiv3 : (y.val / 3) % 3 ^ s = (y.val % 3 ^ (s + 1)) / 3 := by
    have hpow : 3 ^ (s + 1) = 3 * 3 ^ s := pow_succ' 3 s
    have h1 := Nat.div_add_mod y.val (3 ^ (s + 1))
    have hdiv_eq : y.val / 3 = 3 ^ s * (y.val / 3 ^ (s + 1)) + (y.val % 3 ^ (s + 1)) / 3 := by
      have : y.val = 3 * (3 ^ s * (y.val / 3 ^ (s + 1))) + y.val % 3 ^ (s + 1) := by
        rw [← mul_assoc, ← hpow]; exact h1.symm
      conv_lhs => rw [this]
      rw [Nat.mul_add_div (by decide : 0 < 3)]
    rw [hdiv_eq, Nat.mul_add_mod]
    apply Nat.mod_eq_of_lt
    have hlt : y.val % 3 ^ (s + 1) < 3 * 3 ^ s := by rw [← hpow]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr (by rw [mul_comm]; exact hlt)
  have hmod_lin : ∀ a b : ℕ, ((a * (y.val / 3) + b) % 3 ^ d) % 3 ^ s =
      (a * ((y.val % 3 ^ (s + 1)) / 3) + b) % 3 ^ s := by
    intro a b
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 hsd), Nat.add_mod, Nat.mul_mod, hdiv3]
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  unfold wall1Branch
  simp only [← hmod3]
  split_ifs with h0 h2
  · congr 1; apply congrArg u; exact Fin.ext (hmod_lin 4 spec.c1)
  · congr 1; apply congrArg u; exact Fin.ext (hmod_lin 2 spec.c2)
  · rfl

/-- Exact `k`-step pointwise factorization of `wall1TruncIter` on `prodWave s d u (dyadWave p M₀ L T δ)`!
On every interior grid point `y / 3^(d+k) ∈ J_{m, j, t}(iterBuf spec V k d)` (`M₀ + 2 k V ≤ m ≤ M₀ + L`,
`2 k V ≤ t < T`), the truncated `k`-th iterate factors **EXACTLY** into `(K_{≤V}^k u)(y mod 3^(s+k)) * Φ(y / 3^(d+k))`! -/
theorem wall1TruncIter_prodWave_exact (spec : Wall1OpSpec) {p : ℝ}
    {M₀ L T V s d : ℕ} (hsd : s ≤ d) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ < 1 / (6 * (2 : ℝ) ^ (M₀ + L))) (hM0 : 1 ≤ M₀)
    (u : Fin (3 ^ s) → ℝ) :
    ∀ k : ℕ, ∀ m j t : ℕ,
      M₀ + 2 * k * V ≤ m → m ≤ M₀ + L → j ∈ oddRange m → 2 * k * V ≤ t → t < T →
      ∀ y : Fin (3 ^ (d + k)),
        inDyadInt m j t δ (iterBuf spec V k d) ((y.val : ℝ) / ((3 ^ (d + k) : ℕ) : ℝ)) →
        wall1TruncIter spec V k (prodWave s d u (dyadWave p M₀ L T δ)) y =
          wall1TruncIter spec V k u ⟨y.val % 3 ^ (s + k), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ *
            dyadWave p M₀ L T δ ((y.val : ℝ) / ((3 ^ (d + k) : ℕ) : ℝ)) := by
  intro k
  induction k with
  | zero =>
    intro m j t _ _ _ _ _ y _
    rfl
  | succ k ih =>
    intro m j t hm hmU hj ht htT y hy
    have hη_nn : 0 ≤ iterBuf spec V k d := iterBuf_nonneg spec V k d
    have hΦ_y : dyadWave p M₀ L T δ ((y.val : ℝ) / ((3 ^ (d + (k + 1)) : ℕ) : ℝ)) =
        (2 : ℝ) ^ (-(m : ℝ) / p) * (2 : ℝ) ^ ((t : ℝ) / p) :=
      dyadWave_eq_on_int hδ0 hδ (Finset.mem_Icc.mpr ⟨by omega, hmU⟩) hj (Finset.mem_range.mpr htT)
        (inDyadInt_mono (iterBuf_nonneg spec V (k + 1) d) hy)
    have hshift_eq : ∀ Δ : ℕ, Δ ≤ m → Δ ≤ t →
        (2 : ℝ) ^ (-((m - Δ : ℕ) : ℝ) / p) * (2 : ℝ) ^ (((t - Δ : ℕ) : ℝ) / p) =
          (2 : ℝ) ^ (-(m : ℝ) / p) * (2 : ℝ) ^ ((t : ℝ) / p) := by
      intro Δ hΔm hΔt
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1
      rw [Nat.cast_sub hΔm, Nat.cast_sub hΔt]; ring
    change wall1Trunc spec V (wall1TruncIter spec V k (prodWave s d u (dyadWave p M₀ L T δ))) y =
      wall1Trunc spec V (wall1TruncIter spec V k u)
        ⟨y.val % 3 ^ (s + k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ *
      dyadWave p M₀ L T δ ((y.val : ℝ) / ((3 ^ (d + (k + 1)) : ℕ) : ℝ))
    unfold wall1Trunc
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun idx hidx => ?_
    have hidxV : idx < V := Finset.mem_range.mp hidx
    have h2V : 2 * idx + 2 ≤ 2 * V := by omega
    have h2kV : 2 * (k + 1) * V = 2 * k * V + 2 * V := by ring
    rw [mul_assoc]; congr 1
    -- Let `w = wall1T4^[idx] y`:
    let w : Fin (3 ^ (d + k + 1)) := (wall1T4 spec (d + k + 1))^[idx] y
    have hbuf_le : t4Buf spec (d + k)
        (4 * iterBuf spec V k d + specShiftBound spec / ((3 ^ (d + k + 1) : ℕ) : ℝ)) idx ≤
        iterBuf spec V (k + 1) d := by
      have h1 := t4Buf_le_iterBuf_step spec V (d + k) hη_nn hidxV
      have h3dk : specShiftBound spec / ((3 ^ (d + k) : ℕ) : ℝ) ≤
          specShiftBound spec / ((3 ^ d : ℕ) : ℝ) := by
        apply div_le_div_of_nonneg_left (specShiftBound_pos spec).le
          (Nat.cast_pos.mpr (Nat.pow_pos (by decide)))
        exact_mod_cast Nat.pow_le_pow_right (by decide) (Nat.le_add_right d k)
      change _ ≤ (4 : ℝ) ^ (V + 1) * (iterBuf spec V k d + specShiftBound spec / ((3 ^ d : ℕ) : ℝ))
      have h4pos : (0 : ℝ) ≤ (4 : ℝ) ^ (V + 1) := by positivity
      linarith [mul_le_mul_of_nonneg_left (add_le_add_left h3dk (iterBuf spec V k d)) h4pos]
    have hw_in := wall1T4_iter_maps_dyadInt spec hδ0 hδ
      (by have := specShiftBound_pos spec; positivity) idx m j t
      (by omega) hmU hj (by omega) y (inDyadInt_mono hbuf_le hy)
    have hbr := wall1Branch_maps_dyadInt spec hδ0 hδ (by omega) (by omega)
      hw_in.2 (by omega) hη_nn hw_in.1
    -- Modular link between `w` and `w_s = (wall1T4 spec (s+k+1))^[idx] (y % 3^(s+k+1))`:
    let ws : Fin (3 ^ (s + k + 1)) :=
      (wall1T4 spec (s + k + 1))^[idx] ⟨y.val % 3 ^ (s + k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
    have hw_mod : w.val % 3 ^ (s + k + 1) = ws.val := wall1T4_iter_mod spec (by omega : s + k ≤ d + k) idx y
    have hmod3_eq : w.val % 3 = ws.val % 3 := by
      rw [← hw_mod, Nat.mod_mod_of_dvd w.val (dvd_pow_self 3 (Nat.succ_ne_zero (s + k)))]
    have hdiv3_eq : (w.val / 3) % 3 ^ (s + k) = ws.val / 3 := by
      rw [← hw_mod]
      have hpow : 3 ^ (s + k + 1) = 3 * 3 ^ (s + k) := pow_succ' 3 (s + k)
      have h1 := Nat.div_add_mod w.val (3 ^ (s + k + 1))
      have hdiv_eq : w.val / 3 = 3 ^ (s + k) * (w.val / 3 ^ (s + k + 1)) + (w.val % 3 ^ (s + k + 1)) / 3 := by
        have : w.val = 3 * (3 ^ (s + k) * (w.val / 3 ^ (s + k + 1))) + w.val % 3 ^ (s + k + 1) := by
          rw [← mul_assoc, ← hpow]; exact h1.symm
        conv_lhs => rw [this]
        rw [Nat.mul_add_div (by decide : 0 < 3)]
      rw [hdiv_eq, Nat.mul_add_mod]
      apply Nat.mod_eq_of_lt
      have hlt : w.val % 3 ^ (s + k + 1) < 3 * 3 ^ (s + k) := by
        rw [← hpow]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr (by rw [mul_comm]; exact hlt)
    have hlin_mod : ∀ a b : ℕ, ((a * (w.val / 3) + b) % 3 ^ (d + k)) % 3 ^ (s + k) =
        (a * (ws.val / 3) + b) % 3 ^ (s + k) := by
      intro a b
      rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 (by omega : s + k ≤ d + k)),
        Nat.add_mod, Nat.mul_mod, hdiv3_eq]
      simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    show wall1Branch spec (wall1TruncIter spec V k (prodWave s d u (dyadWave p M₀ L T δ))) w =
      wall1Branch spec (wall1TruncIter spec V k u) ws *
        dyadWave p M₀ L T δ ((y.val : ℝ) / ((3 ^ (d + (k + 1)) : ℕ) : ℝ))
    unfold wall1Branch
    simp only [hmod3_eq]
    split_ifs with h0 h2
    · have h0' : w.val % 3 = spec.r0 := by rw [hmod3_eq]; exact h0
      have hz := hbr.1 h0'
      let z : Fin (3 ^ (d + k)) := ⟨(4 * (w.val / 3) + spec.c1) % 3 ^ (d + k), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
      have hih := ih (m - 2 * idx - 2) (j % 2 ^ (m - 2 * idx) % 2 ^ (m - 2 * idx - 2)) (t - 2 * idx - 2)
        (by omega) (by omega) hz.2 (by omega) (by omega) z hz.1
      have hΦ_z : dyadWave p M₀ L T δ ((z.val : ℝ) / ((3 ^ (d + k) : ℕ) : ℝ)) =
          dyadWave p M₀ L T δ ((y.val : ℝ) / ((3 ^ (d + (k + 1)) : ℕ) : ℝ)) := by
        have hEqz := dyadWave_eq_on_int (p := p) (T := T) hδ0 hδ
          (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hz.2
          (Finset.mem_range.mpr (by omega)) (inDyadInt_mono hη_nn hz.1)
        trans ((2 : ℝ) ^ (-((m - 2 * idx - 2 : ℕ) : ℝ) / p) * (2 : ℝ) ^ (((t - 2 * idx - 2 : ℕ) : ℝ) / p))
        · exact hEqz
        · rw [hΦ_y]
          have hm_sub : m - 2 * idx - 2 = m - (2 * idx + 2) := by omega
          have ht_sub : t - 2 * idx - 2 = t - (2 * idx + 2) := by omega
          rw [hm_sub, ht_sub]
          exact hshift_eq (2 * idx + 2) (by omega) (by omega)
      rw [show (⟨(4 * (w.val / 3) + spec.c1) % 3 ^ (d + k), _⟩ : Fin (3 ^ (d + k))) = z from rfl,
        hih, hΦ_z, mul_assoc]
      congr 1; congr 1
      apply congrArg (wall1TruncIter spec V k u)
      exact Fin.ext (hlin_mod 4 spec.c1)
    · have h2' : w.val % 3 = spec.r2 := by rw [hmod3_eq]; exact h2
      have hz := hbr.2 h2'
      let z : Fin (3 ^ (d + k)) := ⟨(2 * (w.val / 3) + spec.c2) % 3 ^ (d + k), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
      have hih := ih (m - 2 * idx - 1) (j % 2 ^ (m - 2 * idx) % 2 ^ (m - 2 * idx - 1)) (t - 2 * idx - 1)
        (by omega) (by omega) hz.2 (by omega) (by omega) z hz.1
      have hΦ_z : dyadWave p M₀ L T δ ((z.val : ℝ) / ((3 ^ (d + k) : ℕ) : ℝ)) =
          dyadWave p M₀ L T δ ((y.val : ℝ) / ((3 ^ (d + (k + 1)) : ℕ) : ℝ)) := by
        have hEqz := dyadWave_eq_on_int (p := p) (T := T) hδ0 hδ
          (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hz.2
          (Finset.mem_range.mpr (by omega)) (inDyadInt_mono hη_nn hz.1)
        trans ((2 : ℝ) ^ (-((m - 2 * idx - 1 : ℕ) : ℝ) / p) * (2 : ℝ) ^ (((t - 2 * idx - 1 : ℕ) : ℝ) / p))
        · exact hEqz
        · rw [hΦ_y]
          have hm_sub : m - 2 * idx - 1 = m - (2 * idx + 1) := by omega
          have ht_sub : t - 2 * idx - 1 = t - (2 * idx + 1) := by omega
          rw [hm_sub, ht_sub]
          exact hshift_eq (2 * idx + 1) (by omega) (by omega)
      rw [show (⟨(2 * (w.val / 3) + spec.c2) % 3 ^ (d + k), _⟩ : Fin (3 ^ (d + k))) = z from rfl,
        hih, hΦ_z, mul_assoc]
      congr 1; congr 1
      apply congrArg (wall1TruncIter spec V k u)
      exact Fin.ext (hlin_mod 2 spec.c2)
    · simp

/-- Backward dyadic approximation under `wall1T4`: every preimage of an `R`-neighborhood of
`ℤ / 2^M` stays in an `(R + C_spec / 3^(d+1)) / 4`-neighborhood of `ℤ / 2^(M+2)`! -/
private theorem wall1T4_preimage_dyadic (spec : Wall1OpSpec) {d M : ℕ} {R : ℝ}
    (y : Fin (3 ^ (d + 1)))
    (h : ∃ a : ℤ, |(((wall1T4 spec (d + 1) y).val : ℝ) / ((3 ^ (d + 1) : ℕ) : ℝ)) - (a : ℝ) / (2 : ℝ) ^ M| ≤ R) :
    ∃ a' : ℤ, |((y.val : ℝ) / ((3 ^ (d + 1) : ℕ) : ℝ)) - (a' : ℝ) / (2 : ℝ) ^ (M + 2)| ≤
      (R + specShiftBound spec / ((3 ^ (d + 1) : ℕ) : ℝ)) / 4 := by
  obtain ⟨a, ha⟩ := h
  let N : ℕ := 3 ^ (d + 1)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  let q : ℕ := (4 * y.val + spec.c0) / N
  have hdiv : (4 * y.val + spec.c0 : ℝ) = (q : ℝ) * (N : ℝ) + ((wall1T4 spec (d + 1) y).val : ℝ) := by
    have hnat : N * q + (4 * y.val + spec.c0) % N = 4 * y.val + spec.c0 := Nat.div_add_mod _ N
    have : (4 * y.val + spec.c0 : ℝ) = (N : ℝ) * (q : ℝ) + (((4 * y.val + spec.c0) % N : ℕ) : ℝ) := by
      exact_mod_cast hnat.symm
    change _ = _ + (((4 * y.val + spec.c0) % N : ℕ) : ℝ)
    linarith
  refine ⟨(q : ℤ) * (2 : ℤ) ^ M + a, ?_⟩
  have h2M : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hdiff : 4 * ((y.val : ℝ) / (N : ℝ) - (((q : ℤ) * (2 : ℤ) ^ M + a : ℤ) : ℝ) / (2 : ℝ) ^ (M + 2)) =
      ((((wall1T4 spec (d + 1) y).val : ℝ) / (N : ℝ)) - (a : ℝ) / (2 : ℝ) ^ M) - (spec.c0 : ℝ) / (N : ℝ) := by
    push_cast
    rw [show (2 : ℝ) ^ (M + 2) = 4 * (2 : ℝ) ^ M by rw [pow_add]; ring]
    field_simp [hN_pos.ne', h2M.ne']; linear_combination (2 : ℝ) ^ M * hdiv
  have hc0 : |(spec.c0 : ℝ) / (N : ℝ)| ≤ specShiftBound spec / (N : ℝ) := by
    rw [abs_of_nonneg (by positivity)]
    apply div_le_div_of_nonneg_right _ hN_pos.le
    unfold specShiftBound; push_cast; linarith
  have h4abs : 4 * |((y.val : ℝ) / (N : ℝ)) - (((q : ℤ) * (2 : ℤ) ^ M + a : ℤ) : ℝ) / (2 : ℝ) ^ (M + 2)| ≤
      R + specShiftBound spec / (N : ℝ) := by
    rw [← abs_of_pos (by norm_num : (0 : ℝ) < 4), ← abs_mul, hdiff]
    calc _ ≤ |(((wall1T4 spec (d + 1) y).val : ℝ) / (N : ℝ)) - (a : ℝ) / (2 : ℝ) ^ M| +
              |(spec.c0 : ℝ) / (N : ℝ)| := abs_sub _ _
      _ ≤ R + specShiftBound spec / (N : ℝ) := add_le_add ha hc0
  linarith

private theorem wall1T4_iter_preimage_dyadic (spec : Wall1OpSpec) {d : ℕ} {R : ℝ}
    (hR : specShiftBound spec / ((3 ^ (d + 1) : ℕ) : ℝ) ≤ R) :
    ∀ n M : ℕ, ∀ y : Fin (3 ^ (d + 1)),
      (∃ a : ℤ, |((((wall1T4 spec (d + 1))^[n] y).val : ℝ) / ((3 ^ (d + 1) : ℕ) : ℝ)) - (a : ℝ) / (2 : ℝ) ^ M| ≤ R) →
      ∃ a' : ℤ, |((y.val : ℝ) / ((3 ^ (d + 1) : ℕ) : ℝ)) - (a' : ℝ) / (2 : ℝ) ^ (M + 2 * n)| ≤ R := by
  intro n
  have hR0 : 0 ≤ R := le_trans (by have := specShiftBound_pos spec; positivity) hR
  induction n with
  | zero => intro M y h; simpa using h
  | succ n ih =>
    intro M y h
    rw [Function.iterate_succ_apply] at h
    obtain ⟨a₁, ha₁⟩ := ih M (wall1T4 spec (d + 1) y) h
    obtain ⟨a₂, ha₂⟩ := wall1T4_preimage_dyadic spec y ⟨a₁, ha₁⟩
    refine ⟨a₂, ?_⟩
    rw [show M + 2 * (n + 1) = M + 2 * n + 2 by omega]
    linarith

/-- Backward dyadic approximation under `wall1Branch`: every point `y` whose branch target
lies within `R` (`≥ C_spec / 3^(d+1)`) of `ℤ / 2^M` itself lies within `R` of `ℤ / 2^(M+2)`! -/
private theorem wall1Branch_preimage_dyadic (spec : Wall1OpSpec) {d M : ℕ} {R : ℝ}
    (hR : specShiftBound spec / ((3 ^ (d + 1) : ℕ) : ℝ) ≤ R)
    {f : Fin (3 ^ d) → ℝ}
    (hf : ∀ z : Fin (3 ^ d), f z ≠ 0 →
      ∃ a : ℤ, |((z.val : ℝ) / ((3 ^ d : ℕ) : ℝ)) - (a : ℝ) / (2 : ℝ) ^ M| ≤ R)
    {y : Fin (3 ^ (d + 1))} (hy : wall1Branch spec f y ≠ 0) :
    ∃ a' : ℤ, |((y.val : ℝ) / ((3 ^ (d + 1) : ℕ) : ℝ)) - (a' : ℝ) / (2 : ℝ) ^ (M + 2)| ≤ R := by
  let N1 : ℕ := 3 ^ (d + 1)
  let N0 : ℕ := 3 ^ d
  have hN1_eq : (N1 : ℝ) = 3 * (N0 : ℝ) := by dsimp only [N1, N0]; rw [pow_succ']; push_cast; ring
  have hN0_pos : (0 : ℝ) < (N0 : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have hN1_pos : (0 : ℝ) < (N1 : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have h2M : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  unfold wall1Branch at hy
  split_ifs at hy with h0 h2
  · have hfz : f ⟨(4 * (y.val / 3) + spec.c1) % N0, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ ≠ 0 :=
      fun hz => hy (by change (3 / 4 : ℝ) * f ⟨(4 * (y.val / 3) + spec.c1) % N0, _⟩ = 0; rw [hz, mul_zero])
    obtain ⟨a, ha⟩ := hf _ hfz
    let q : ℕ := (4 * (y.val / 3) + spec.c1) / N0
    have hdiv_z : (4 * ((y.val / 3 : ℕ) : ℝ) + (spec.c1 : ℝ)) / (N0 : ℝ) =
        (q : ℝ) + (((4 * (y.val / 3) + spec.c1) % N0 : ℕ) : ℝ) / (N0 : ℝ) := by
      have hnat : N0 * q + (4 * (y.val / 3) + spec.c1) % N0 = 4 * (y.val / 3) + spec.c1 := Nat.div_add_mod _ N0
      have hR' : (4 * ((y.val / 3 : ℕ) : ℝ) + (spec.c1 : ℝ)) =
          (N0 : ℝ) * (q : ℝ) + (((4 * (y.val / 3) + spec.c1) % N0 : ℕ) : ℝ) := by exact_mod_cast hnat.symm
      rw [hR']; field_simp [hN0_pos.ne']
    have hy_div3 : (4 * ((y.val / 3 : ℕ) : ℝ) + (spec.c1 : ℝ)) / (N0 : ℝ) =
        4 * ((y.val : ℝ) / (N1 : ℝ)) + (3 * (spec.c1 : ℝ) - 4 * (spec.r0 : ℝ)) / (N1 : ℝ) := by
      have hdiv : (y.val : ℝ) = 3 * ((y.val / 3 : ℕ) : ℝ) + (spec.r0 : ℝ) := by
        have := Nat.div_add_mod y.val 3; rw [h0] at this; exact_mod_cast this.symm
      rw [hdiv, hN1_eq]; field_simp [hN0_pos.ne']; ring
    have herr : |(3 * (spec.c1 : ℝ) - 4 * (spec.r0 : ℝ)) / (N1 : ℝ)| ≤ specShiftBound spec / (N1 : ℝ) := by
      rw [abs_div, abs_of_pos hN1_pos]
      apply div_le_div_of_nonneg_right _ hN1_pos.le
      have hr0 : (spec.r0 : ℝ) ≤ 3 := by exact_mod_cast spec.hr0.le
      unfold specShiftBound; push_cast; rw [abs_le]; constructor <;> linarith
    refine ⟨(q : ℤ) * (2 : ℤ) ^ M + a, ?_⟩
    have hdiff : 4 * ((y.val : ℝ) / (N1 : ℝ) - (((q : ℤ) * (2 : ℤ) ^ M + a : ℤ) : ℝ) / (2 : ℝ) ^ (M + 2)) =
        ((((4 * (y.val / 3) + spec.c1) % N0 : ℕ) : ℝ) / (N0 : ℝ) - (a : ℝ) / (2 : ℝ) ^ M) -
        (3 * (spec.c1 : ℝ) - 4 * (spec.r0 : ℝ)) / (N1 : ℝ) := by
      push_cast; rw [show (2 : ℝ) ^ (M + 2) = 4 * (2 : ℝ) ^ M by rw [pow_add]; ring]
      have hmul : 4 * (((q : ℝ) * (2 : ℝ) ^ M + (a : ℝ)) / (4 * (2 : ℝ) ^ M)) = (q : ℝ) + (a : ℝ) / (2 : ℝ) ^ M := by
        field_simp [h2M.ne']
      linarith [hdiv_z, hy_div3, hmul]
    have h4abs : 4 * |((y.val : ℝ) / (N1 : ℝ)) - (((q : ℤ) * (2 : ℤ) ^ M + a : ℤ) : ℝ) / (2 : ℝ) ^ (M + 2)| ≤
        R + specShiftBound spec / (N1 : ℝ) := by
      rw [← abs_of_pos (by norm_num : (0 : ℝ) < 4), ← abs_mul, hdiff]
      exact le_trans (abs_sub _ _) (add_le_add ha herr)
    have hR0 : 0 ≤ R := le_trans (by have := specShiftBound_pos spec; positivity) hR
    linarith
  · have hfz : f ⟨(2 * (y.val / 3) + spec.c2) % N0, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ ≠ 0 :=
      fun hz => hy (by change (3 / 2 : ℝ) * f ⟨(2 * (y.val / 3) + spec.c2) % N0, _⟩ = 0; rw [hz, mul_zero])
    obtain ⟨a, ha⟩ := hf _ hfz
    let q : ℕ := (2 * (y.val / 3) + spec.c2) / N0
    have hdiv_z : (2 * ((y.val / 3 : ℕ) : ℝ) + (spec.c2 : ℝ)) / (N0 : ℝ) =
        (q : ℝ) + (((2 * (y.val / 3) + spec.c2) % N0 : ℕ) : ℝ) / (N0 : ℝ) := by
      have hnat : N0 * q + (2 * (y.val / 3) + spec.c2) % N0 = 2 * (y.val / 3) + spec.c2 := Nat.div_add_mod _ N0
      have hR' : (2 * ((y.val / 3 : ℕ) : ℝ) + (spec.c2 : ℝ)) =
          (N0 : ℝ) * (q : ℝ) + (((2 * (y.val / 3) + spec.c2) % N0 : ℕ) : ℝ) := by exact_mod_cast hnat.symm
      rw [hR']; field_simp [hN0_pos.ne']
    have hy_div3 : (2 * ((y.val / 3 : ℕ) : ℝ) + (spec.c2 : ℝ)) / (N0 : ℝ) =
        2 * ((y.val : ℝ) / (N1 : ℝ)) + (3 * (spec.c2 : ℝ) - 2 * (spec.r2 : ℝ)) / (N1 : ℝ) := by
      have hdiv : (y.val : ℝ) = 3 * ((y.val / 3 : ℕ) : ℝ) + (spec.r2 : ℝ) := by
        have := Nat.div_add_mod y.val 3; rw [h2] at this; exact_mod_cast this.symm
      rw [hdiv, hN1_eq]; field_simp [hN0_pos.ne']; ring
    have herr : |(3 * (spec.c2 : ℝ) - 2 * (spec.r2 : ℝ)) / (N1 : ℝ)| ≤ specShiftBound spec / (N1 : ℝ) := by
      rw [abs_div, abs_of_pos hN1_pos]
      apply div_le_div_of_nonneg_right _ hN1_pos.le
      have hr2 : (spec.r2 : ℝ) ≤ 3 := by exact_mod_cast spec.hr2.le
      unfold specShiftBound; push_cast; rw [abs_le]; constructor <;> linarith
    refine ⟨2 * ((q : ℤ) * (2 : ℤ) ^ M + a), ?_⟩
    have hdiff : 2 * ((y.val : ℝ) / (N1 : ℝ) - ((2 * ((q : ℤ) * (2 : ℤ) ^ M + a) : ℤ) : ℝ) / (2 : ℝ) ^ (M + 2)) =
        ((((2 * (y.val / 3) + spec.c2) % N0 : ℕ) : ℝ) / (N0 : ℝ) - (a : ℝ) / (2 : ℝ) ^ M) -
        (3 * (spec.c2 : ℝ) - 2 * (spec.r2 : ℝ)) / (N1 : ℝ) := by
      push_cast; rw [show (2 : ℝ) ^ (M + 2) = 4 * (2 : ℝ) ^ M by rw [pow_add]; ring]
      have hmul : 2 * (2 * ((q : ℝ) * (2 : ℝ) ^ M + (a : ℝ)) / (4 * (2 : ℝ) ^ M)) = (q : ℝ) + (a : ℝ) / (2 : ℝ) ^ M := by
        field_simp [h2M.ne']; ring
      linarith [hdiv_z, hy_div3, hmul]
    have h2abs : 2 * |((y.val : ℝ) / (N1 : ℝ)) - ((2 * ((q : ℤ) * (2 : ℤ) ^ M + a) : ℤ) : ℝ) / (2 : ℝ) ^ (M + 2)| ≤
        R + specShiftBound spec / (N1 : ℝ) := by
      have hrew2 : 2 * |((y.val : ℝ) / (N1 : ℝ)) - ((2 * ((q : ℤ) * (2 : ℤ) ^ M + a) : ℤ) : ℝ) / (2 : ℝ) ^ (M + 2)| =
          |2 * ((y.val : ℝ) / (N1 : ℝ) - ((2 * ((q : ℤ) * (2 : ℤ) ^ M + a) : ℤ) : ℝ) / (2 : ℝ) ^ (M + 2))| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [hrew2, hdiff]
      exact le_trans (abs_sub _ _) (add_le_add ha herr)
    linarith
  · exact absurd rfl hy

/-- **Global Dyadic Support Invariant for `wall1TruncIter spec V k`**:
Every nonzero point of `wall1TruncIter spec V k (prodWave s d u (dyadWave p M₀ L T δ))` lies
within `δ + C_spec / 3^d` of `ℤ / 2^(M₀ + L + 2 k V)`! -/
theorem wall1TruncIter_support_dyadic (spec : Wall1OpSpec) {p : ℝ} {M₀ L T V s d : ℕ} {δ : ℝ}
    (hδ0 : 0 < δ) (u : Fin (3 ^ s) → ℝ) :
    ∀ k : ℕ, ∀ y : Fin (3 ^ (d + k)),
      wall1TruncIter spec V k (prodWave s d u (dyadWave p M₀ L T δ)) y ≠ 0 →
      ∃ a : ℤ, |((y.val : ℝ) / ((3 ^ (d + k) : ℕ) : ℝ)) - (a : ℝ) / (2 : ℝ) ^ (M₀ + L + 2 * k * V)| ≤
        δ + specShiftBound spec / ((3 ^ d : ℕ) : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro y hy
    simp only [Nat.add_zero, Nat.mul_zero, zero_mul] at hy ⊢
    have hΦ : dyadWave p M₀ L T δ ((y.val : ℝ) / ((3 ^ d : ℕ) : ℝ)) ≠ 0 := by
      intro h0; apply hy; change u _ * dyadWave p M₀ L T δ ((y.val : ℝ) / ((3 ^ d : ℕ) : ℝ)) = 0; rw [h0, mul_zero]
    have hex : ∃ m ∈ Finset.Icc M₀ (M₀ + L), ∃ j ∈ oddRange m, ∃ t ∈ Finset.range T,
        inDyadInt m j t δ 0 ((y.val : ℝ) / ((3 ^ d : ℕ) : ℝ)) := by
      by_contra hall; push Not at hall
      apply hΦ; unfold dyadWave
      exact Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun t ht => by
        simp only [hall m hm j hj t ht, ↓reduceIte]
    obtain ⟨m, hm, j, _, t, _, hin⟩ := hex
    have hmU : m ≤ M₀ + L := (Finset.mem_Icc.mp hm).2
    refine ⟨(j : ℤ) * (2 : ℤ) ^ (M₀ + L - m), ?_⟩
    have hrat : (((j : ℤ) * (2 : ℤ) ^ (M₀ + L - m) : ℤ) : ℝ) / (2 : ℝ) ^ (M₀ + L) =
        (j : ℝ) / (2 : ℝ) ^ m := by
      push_cast
      rw [show (2 : ℝ) ^ (M₀ + L) = (2 : ℝ) ^ m * (2 : ℝ) ^ (M₀ + L - m) by
        rw [← pow_add, Nat.add_sub_of_le hmU]]
      field_simp [(by positivity : (2 : ℝ) ^ m ≠ 0)]
    rw [hrat]
    have h1 := hin.1; have h2 := hin.2; unfold dyadIntLo at h1; unfold dyadIntHi at h2
    have hdiv_le : δ / (2 : ℝ) ^ t ≤ δ := div_le_self hδ0.le (one_le_pow₀ (by norm_num))
    have hpos : 0 < δ / (2 : ℝ) ^ (t + 1) := by positivity
    have hCnn : 0 ≤ specShiftBound spec / ((3 ^ d : ℕ) : ℝ) := by
      have := specShiftBound_pos spec; positivity
    rw [abs_le]; constructor <;> linarith
  | succ k ih =>
    intro y hy
    change wall1Trunc spec V (wall1TruncIter spec V k (prodWave s d u (dyadWave p M₀ L T δ))) y ≠ 0 at hy
    unfold wall1Trunc at hy
    obtain ⟨idx, hidx, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    have hidxV : idx < V := Finset.mem_range.mp hidx
    have hbr_ne : wall1Branch spec (wall1TruncIter spec V k (prodWave s d u (dyadWave p M₀ L T δ)))
        ((wall1T4 spec (d + k + 1))^[idx] y) ≠ 0 := by
      intro h0; apply hterm; simp [h0]
    have hR : specShiftBound spec / ((3 ^ (d + k + 1) : ℕ) : ℝ) ≤
        δ + specShiftBound spec / ((3 ^ d : ℕ) : ℝ) := by
      have h3le : specShiftBound spec / ((3 ^ (d + k + 1) : ℕ) : ℝ) ≤ specShiftBound spec / ((3 ^ d : ℕ) : ℝ) := by
        apply div_le_div_of_nonneg_left (specShiftBound_pos spec).le
          (Nat.cast_pos.mpr (Nat.pow_pos (by decide)))
        exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega : d ≤ d + k + 1)
      linarith
    have hbr := wall1Branch_preimage_dyadic spec hR ih hbr_ne
    obtain ⟨a', ha'⟩ := wall1T4_iter_preimage_dyadic spec hR idx (M₀ + L + 2 * k * V + 2) y hbr
    have hMle : M₀ + L + 2 * k * V + 2 + 2 * idx ≤ M₀ + L + 2 * (k + 1) * V := by nlinarith
    refine ⟨a' * (2 : ℤ) ^ ((M₀ + L + 2 * (k + 1) * V) - (M₀ + L + 2 * k * V + 2 + 2 * idx)), ?_⟩
    have hrat : ((a' * (2 : ℤ) ^ ((M₀ + L + 2 * (k + 1) * V) - (M₀ + L + 2 * k * V + 2 + 2 * idx)) : ℤ) : ℝ) /
          (2 : ℝ) ^ (M₀ + L + 2 * (k + 1) * V) =
        (a' : ℝ) / (2 : ℝ) ^ (M₀ + L + 2 * k * V + 2 + 2 * idx) := by
      push_cast
      rw [show (2 : ℝ) ^ (M₀ + L + 2 * (k + 1) * V) =
        (2 : ℝ) ^ (M₀ + L + 2 * k * V + 2 + 2 * idx) *
          (2 : ℝ) ^ ((M₀ + L + 2 * (k + 1) * V) - (M₀ + L + 2 * k * V + 2 + 2 * idx)) by
        rw [← pow_add, Nat.add_sub_of_le hMle]]
      field_simp [(by positivity : (2 : ℝ) ^ (M₀ + L + 2 * k * V + 2 + 2 * idx) ≠ 0)]
    rw [hrat]; exact ha'

/-- **Exact Disjoint-Coset `c_p` Identity**:
If `f : Fin (3^m) → ℝ` (`1 ≤ m`) has at most ONE nonzero entry in every `mod 3^(m-1)` coset,
then `lpMeanPow p (projVrAt m hm f) = ((2/3)^p + 2 * (1/3)^p) * lpMeanPow p f`! -/
theorem lpMeanPow_projVrAt_of_atMostOnePerCoset {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp : 0 < p)
    (f : Fin (3 ^ m) → ℝ)
    (hdisj : ∀ y₁ y₂ : Fin (3 ^ m), y₁ ≠ y₂ → y₁.val % 3 ^ (m - 1) = y₂.val % 3 ^ (m - 1) →
      f y₁ = 0 ∨ f y₂ = 0) :
    lpMeanPow p (projVrAt m hm f) =
      (((2 : ℝ) / 3) ^ p + 2 * ((1 : ℝ) / 3) ^ p) * lpMeanPow p f := by
  have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
  have hpow : 3 ^ m = 3 * 3 ^ (m - 1) := by conv_lhs => rw [hm1]; exact pow_succ' 3 (m - 1)
  have h3m_pos : (0 : ℝ) < ((3 ^ m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  unfold lpMeanPow taoHaarAvg
  rw [← mul_assoc, mul_comm (((2 : ℝ) / 3) ^ p + 2 * ((1 : ℝ) / 3) ^ p), mul_assoc]
  congr 1
  -- Decompose both sums over `Fin (3^m)` into cosets `q : Fin (3^(m-1))` and `c : Fin 3`:
  let equiv : Fin (3 ^ (m - 1)) × Fin 3 ≃ Fin (3 ^ m) :=
    { toFun := fun ⟨q, c⟩ => ⟨q.val + c.val * 3 ^ (m - 1), by
        have hq := q.isLt; have hc := c.isLt
        have : q.val + c.val * 3 ^ (m - 1) < (c.val + 1) * 3 ^ (m - 1) := by nlinarith
        have hle : (c.val + 1) * 3 ^ (m - 1) ≤ 3 * 3 ^ (m - 1) := Nat.mul_le_mul_right _ hc
        rw [hpow]; omega⟩
      invFun := fun y => (⟨y.val % 3 ^ (m - 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩,
        ⟨y.val / 3 ^ (m - 1), by
          have hy : y.val < 3 * 3 ^ (m - 1) := by rw [← hpow]; exact y.isLt
          exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr hy⟩)
      left_inv := fun ⟨q, c⟩ => by
        ext
        · dsimp only; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q.isLt]
        · dsimp only; rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt q.isLt, zero_add]
      right_inv := fun y => by
        ext; dsimp only; rw [mul_comm, Nat.mod_add_div] }
  rw [← Fintype.sum_equiv equiv (fun x => |projVrAt m hm f (equiv x)| ^ p) (fun y => |projVrAt m hm f y| ^ p) (fun _ => rfl),
    ← Fintype.sum_equiv equiv (fun x => |f (equiv x)| ^ p) (fun y => |f y| ^ p) (fun _ => rfl),
    Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  let y0 : Fin (3 ^ m) := equiv (q, 0)
  let y1 : Fin (3 ^ m) := equiv (q, 1)
  let y2 : Fin (3 ^ m) := equiv (q, 2)
  have hmod : ∀ c : Fin 3, (equiv (q, c)).val % 3 ^ (m - 1) = q.val := fun c => by
    change (q.val + c.val * 3 ^ (m - 1)) % 3 ^ (m - 1) = q.val
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q.isLt]
  have hprev : ∀ c : Fin 3, projPrev m hm f (equiv (q, c)) = (f y0 + f y1 + f y2) / 3 := by
    intro c
    unfold projPrev
    rw [Fin.sum_univ_three]
    have hprev_elem : ∀ j : Fin 3,
        f ⟨3 ^ (m - 1) * j.val + (equiv (q, c)).val % 3 ^ (m - 1),
          by have hlt := Nat.mod_lt (equiv (q, c)).val (Nat.pow_pos (by decide : 0 < 3) (n := m - 1))
             have hj := j.isLt
             calc 3 ^ (m - 1) * j.val + (equiv (q, c)).val % 3 ^ (m - 1)
                 < 3 ^ (m - 1) * (j.val + 1) := by nlinarith
               _ ≤ 3 ^ (m - 1) * 3 := Nat.mul_le_mul_left _ hj
               _ = 3 ^ m := by rw [hpow, mul_comm]⟩ = f (equiv (q, j)) := fun j =>
      congrArg f (Fin.ext (by change 3 ^ (m - 1) * j.val + (equiv (q, c)).val % 3 ^ (m - 1) = q.val + j.val * 3 ^ (m - 1); rw [hmod c]; ring))
    rw [hprev_elem 0, hprev_elem 1, hprev_elem 2]; ring
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  show |f y0 - projPrev m hm f y0| ^ p + |f y1 - projPrev m hm f y1| ^ p + |f y2 - projPrev m hm f y2| ^ p =
    (((2 : ℝ) / 3) ^ p + 2 * ((1 : ℝ) / 3) ^ p) * (|f y0| ^ p + |f y1| ^ p + |f y2| ^ p)
  rw [hprev 0, hprev 1, hprev 2]
  have h01 : f y0 = 0 ∨ f y1 = 0 := hdisj y0 y1 (fun h => by have := equiv.injective h; simp at this) (by rw [hmod 0, hmod 1])
  have h02 : f y0 = 0 ∨ f y2 = 0 := hdisj y0 y2 (fun h => by have := equiv.injective h; simp at this) (by rw [hmod 0, hmod 2])
  have h12 : f y1 = 0 ∨ f y2 = 0 := hdisj y1 y2 (fun h => by have := equiv.injective h; simp at this) (by rw [hmod 1, hmod 2])
  have hsingle : ∀ a : ℝ, |a - a / 3| ^ p + |0 - a / 3| ^ p + |0 - a / 3| ^ p =
      (((2 : ℝ) / 3) ^ p + 2 * ((1 : ℝ) / 3) ^ p) * |a| ^ p := by
    intro a
    rw [show a - a / 3 = (2 / 3 : ℝ) * a by ring,
      show (0 : ℝ) - a / 3 = -((1 / 3 : ℝ) * a) by ring,
      abs_neg, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3),
      Real.mul_rpow (by norm_num) (abs_nonneg a), Real.mul_rpow (by norm_num) (abs_nonneg a)]
    ring
  rcases h01 with hz0 | hz1
  · rcases h12 with hz1 | hz2
    · rw [hz0, hz1, abs_zero, Real.zero_rpow hp.ne']; simp only [zero_add, add_zero]; linarith [hsingle (f y2)]
    · rw [hz0, hz2, abs_zero, Real.zero_rpow hp.ne']; simp only [zero_add, add_zero]; linarith [hsingle (f y1)]
  · rcases h02 with hz0 | hz2
    · rw [hz0, hz1, abs_zero, Real.zero_rpow hp.ne']; simp only [zero_add, add_zero]; linarith [hsingle (f y2)]
    · rw [hz1, hz2, abs_zero, Real.zero_rpow hp.ne']; simp only [add_zero]; linarith [hsingle (f y0)]

/-- `projPrev` is a contraction in `L^p` (`‖projPrev m hm f‖_p ≤ ‖f‖_p`), so
`‖projVrAt m hm f‖_p ≤ 2 * ‖f‖_p` for ALL `p ≥ 1`! -/
theorem lpNorm_projPrev_le {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp : 1 ≤ p) (f : Fin (3 ^ m) → ℝ) :
    lpNorm p (projPrev m hm f) ≤ lpNorm p f := by
  have hp0 : 0 < p := by linarith
  have hpow_le : lpMeanPow p (projPrev m hm f) ≤ lpMeanPow p f := by
    have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
    have hpow : 3 ^ m = 3 * 3 ^ (m - 1) := by conv_lhs => rw [hm1]; exact pow_succ' 3 (m - 1)
    have h3m_pos : (0 : ℝ) < ((3 ^ m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    unfold lpMeanPow taoHaarAvg
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    let equiv : Fin (3 ^ (m - 1)) × Fin 3 ≃ Fin (3 ^ m) :=
      { toFun := fun ⟨q, c⟩ => ⟨q.val + c.val * 3 ^ (m - 1), by
          have hq := q.isLt; have hc := c.isLt
          have : q.val + c.val * 3 ^ (m - 1) < (c.val + 1) * 3 ^ (m - 1) := by nlinarith
          have hle : (c.val + 1) * 3 ^ (m - 1) ≤ 3 * 3 ^ (m - 1) := Nat.mul_le_mul_right _ hc
          rw [hpow]; omega⟩
        invFun := fun y => (⟨y.val % 3 ^ (m - 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩,
          ⟨y.val / 3 ^ (m - 1), by
            have hy : y.val < 3 * 3 ^ (m - 1) := by rw [← hpow]; exact y.isLt
            exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr hy⟩)
        left_inv := fun ⟨q, c⟩ => by
          ext
          · dsimp only; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q.isLt]
          · dsimp only; rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt q.isLt, zero_add]
        right_inv := fun y => by
          ext; dsimp only; rw [mul_comm, Nat.mod_add_div] }
    rw [← Fintype.sum_equiv equiv (fun x => |projPrev m hm f (equiv x)| ^ p) (fun y => |projPrev m hm f y| ^ p) (fun _ => rfl),
      ← Fintype.sum_equiv equiv (fun x => |f (equiv x)| ^ p) (fun y => |f y| ^ p) (fun _ => rfl),
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun q _ => ?_
    have hmod : ∀ c : Fin 3, (equiv (q, c)).val % 3 ^ (m - 1) = q.val := fun c => by
      change (q.val + c.val * 3 ^ (m - 1)) % 3 ^ (m - 1) = q.val
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q.isLt]
    have hprev_eq : ∀ c : Fin 3, projPrev m hm f (equiv (q, c)) =
        ∑ j : Fin 3, (1 / 3 : ℝ) * f (equiv (q, j)) := by
      intro c; unfold projPrev; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; apply congrArg f
      exact Fin.ext (by change 3 ^ (m - 1) * j.val + (equiv (q, c)).val % 3 ^ (m - 1) = q.val + j.val * 3 ^ (m - 1); rw [hmod c]; ring)
    have hjensen : |∑ j : Fin 3, (1 / 3 : ℝ) * f (equiv (q, j))| ^ p ≤
        ∑ j : Fin 3, (1 / 3 : ℝ) * |f (equiv (q, j))| ^ p := by
      have habs : |∑ j : Fin 3, (1 / 3 : ℝ) * f (equiv (q, j))| ≤
          ∑ j : Fin 3, (1 / 3 : ℝ) * |f (equiv (q, j))| := by
        calc _ ≤ ∑ j : Fin 3, |(1 / 3 : ℝ) * f (equiv (q, j))| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin 3, (1 / 3 : ℝ) * |f (equiv (q, j))| := by
              refine Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_pos (by norm_num)]
      have hconv := (convexOn_rpow hp).map_sum_le (t := (Finset.univ : Finset (Fin 3)))
        (w := fun _ => (1 / 3 : ℝ)) (p := fun j => |f (equiv (q, j))|)
        (fun _ _ => by norm_num) (by simp) (fun _ _ => Set.mem_Ici.mpr (abs_nonneg _))
      calc |∑ j : Fin 3, (1 / 3 : ℝ) * f (equiv (q, j))| ^ p
          ≤ (∑ j : Fin 3, (1 / 3 : ℝ) * |f (equiv (q, j))|) ^ p :=
            Real.rpow_le_rpow (abs_nonneg _) habs hp0.le
        _ ≤ ∑ j : Fin 3, (1 / 3 : ℝ) * |f (equiv (q, j))| ^ p := by simpa only [smul_eq_mul] using hconv
    calc ∑ c : Fin 3, |projPrev m hm f (equiv (q, c))| ^ p
        = ∑ _c : Fin 3, |∑ j : Fin 3, (1 / 3 : ℝ) * f (equiv (q, j))| ^ p :=
          Finset.sum_congr rfl fun c _ => by rw [hprev_eq c]
      _ = 3 * |∑ j : Fin 3, (1 / 3 : ℝ) * f (equiv (q, j))| ^ p := by simp
      _ ≤ 3 * ∑ j : Fin 3, (1 / 3 : ℝ) * |f (equiv (q, j))| ^ p :=
          mul_le_mul_of_nonneg_left hjensen (by norm_num)
      _ = ∑ j : Fin 3, |f (equiv (q, j))| ^ p := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  unfold lpNorm
  exact Real.rpow_le_rpow (lpMeanPow_nonneg p _) hpow_le (by positivity)

theorem lpNorm_projVrAt_le {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp : 1 ≤ p) (f : Fin (3 ^ m) → ℝ) :
    lpNorm p (projVrAt m hm f) ≤ 2 * lpNorm p f := by
  have h1 := lpNorm_sub_le hp f (projPrev m hm f)
  have h2 := lpNorm_projPrev_le hm hp f
  have heq : (fun y => f y - projPrev m hm f y) = projVrAt m hm f := rfl
  rw [heq] at h1; linarith

/-- Exact constant factor of `iterBuf spec V k d = iterBufConst spec V k / 3^d`. -/
private noncomputable def iterBufConst (spec : Wall1OpSpec) (V : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (4 : ℝ) ^ (V + 1) * (iterBufConst spec V k + specShiftBound spec)

private theorem iterBufConst_nonneg (spec : Wall1OpSpec) (V k : ℕ) : 0 ≤ iterBufConst spec V k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => unfold iterBufConst; have := specShiftBound_pos spec; positivity

private theorem iterBuf_eq_div (spec : Wall1OpSpec) (V k d : ℕ) :
    iterBuf spec V k d = iterBufConst spec V k / ((3 ^ d : ℕ) : ℝ) := by
  induction k with
  | zero => unfold iterBuf iterBufConst; simp
  | succ k ih =>
    unfold iterBuf iterBufConst
    rw [ih]; ring

/-- Helper: `∑ m ∈ Icc a b, ∑ j ∈ oddRange m, ∑ t ∈ Ico c T, 2^(-m) * 2^t * (δ / 2^(t+1)) = (δ / 4) * (b + 1 - a) * (T - c)`. -/
private theorem sum_dyad_weights {a b c T : ℕ} (ha1 : 1 ≤ a) (δ : ℝ) :
    ∑ m ∈ Finset.Icc a b, ∑ _j ∈ oddRange m, ∑ t ∈ Finset.Ico c T,
      ((2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (t : ℝ)) * (δ / (2 : ℝ) ^ (t + 1)) =
    (δ / 4) * ((b + 1 - a : ℕ) : ℝ) * ((T - c : ℕ) : ℝ) := by
  have hinner : ∀ m ∈ Finset.Icc a b,
      ∑ _j ∈ oddRange m, ∑ t ∈ Finset.Ico c T,
        ((2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (t : ℝ)) * (δ / (2 : ℝ) ^ (t + 1)) =
      (δ / 4) * ((T - c : ℕ) : ℝ) := by
    intro m hm
    have hm1 : 1 ≤ m := le_trans ha1 (Finset.mem_Icc.mp hm).1
    have hterm : ∀ t : ℕ, ((2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (t : ℝ)) * (δ / (2 : ℝ) ^ (t + 1)) =
        (2 : ℝ) ^ (-(m : ℝ)) * (δ / 2) := by
      intro t
      rw [Real.rpow_natCast, pow_succ]
      have h2t : (2 : ℝ) ^ t ≠ 0 := by positivity
      field_simp [h2t]
    simp_rw [hterm, Finset.sum_const, Nat.card_Ico, card_oddRange hm1, nsmul_eq_mul]
    have h2m : ((2 ^ (m - 1) : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) = 1 / 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_neg (by norm_num), Real.rpow_natCast]
      have hpow : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hm1]
      rw [hpow]; field_simp [(by positivity : (2 : ℝ) ^ (m - 1) ≠ 0)]
    calc ((2 ^ (m - 1) : ℕ) : ℝ) * (((T - c : ℕ) : ℝ) * ((2 : ℝ) ^ (-(m : ℝ)) * (δ / 2)))
        = (((2 ^ (m - 1) : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) * (((T - c : ℕ) : ℝ) * (δ / 2)) := by ring
      _ = (1 / 2 : ℝ) * (((T - c : ℕ) : ℝ) * (δ / 2)) := by rw [h2m]
      _ = (δ / 4) * ((T - c : ℕ) : ℝ) := by ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  ring

/-- Error sum `E(a, b, T) := ∑_{m=a}^b ∑_{j ∈ oddRange m} ∑_{t=0}^{T-1} 2^(-m) * 2^t`. -/
noncomputable def dyadErrSum (a b T : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc a b, ∑ _j ∈ oddRange m, ∑ t ∈ Finset.range T, (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (t : ℝ)

theorem dyadErrSum_nonneg (a b T : ℕ) : 0 ≤ dyadErrSum a b T :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

/-- **Exact `L^p` Mean Bounds for `prodWave s d u (dyadWave p M₀ L T δ)`**:
For every `s ≤ d`, `lpMeanPow p (prodWave s d u Φ)` differs from `(δ / 4) * (L + 1) * T * lpMeanPow p u`
by at most `lpMeanPow p u * dyadErrSum M₀ (M₀ + L) T / 3^(d - s)`! -/
theorem prodWave_lpMeanPow_bounds {p : ℝ} (hp : 0 < p) {M₀ L T s d : ℕ}
    (hsd : s ≤ d) (hM0 : 1 ≤ M₀) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ < 1 / (6 * (2 : ℝ) ^ (M₀ + L))) (u : Fin (3 ^ s) → ℝ) :
    let f := prodWave s d u (dyadWave p M₀ L T δ)
    let E := dyadErrSum M₀ (M₀ + L) T
    lpMeanPow p u * ((δ / 4) * ((L + 1 : ℕ) : ℝ) * (T : ℝ) - E / ((3 ^ (d - s) : ℕ) : ℝ)) ≤ lpMeanPow p f ∧
    lpMeanPow p f ≤ lpMeanPow p u * ((δ / 4) * ((L + 1 : ℕ) : ℝ) * (T : ℝ) + E / ((3 ^ (d - s) : ℕ) : ℝ)) := by
  intro f E
  have h3d_pos : (0 : ℝ) < ((3 ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have h3s_pos : (0 : ℝ) < ((3 ^ s : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have h3ds_pos : (0 : ℝ) < ((3 ^ (d - s) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have hpow : ((3 ^ d : ℕ) : ℝ) = ((3 ^ s : ℕ) : ℝ) * ((3 ^ (d - s) : ℕ) : ℝ) := by
    exact_mod_cast (show 3 ^ d = 3 ^ s * 3 ^ (d - s) by rw [← pow_add, Nat.add_sub_of_le hsd])
  -- Expand `lpMeanPow p f` by residue `r : Fin (3^s)` and interval `(m, j, t)`:
  have hexpand : lpMeanPow p f =
      (1 / ((3 ^ s : ℕ) : ℝ)) * ∑ r : Fin (3 ^ s), |u r| ^ p *
        ((1 / ((3 ^ (d - s) : ℕ) : ℝ)) *
          ∑ m ∈ Finset.Icc M₀ (M₀ + L), ∑ j ∈ oddRange m, ∑ t ∈ Finset.range T,
            ((2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (t : ℝ)) *
              ((((Finset.univ : Finset (Fin (3 ^ d))).filter (fun y =>
                y.val % 3 ^ s = r.val ∧
                dyadIntLo m j t δ ≤ (y.val : ℝ) / ((3 ^ d : ℕ) : ℝ) ∧
                (y.val : ℝ) / ((3 ^ d : ℕ) : ℝ) < dyadIntHi m j t δ)).card : ℕ) : ℝ)) := by
    classical
    unfold lpMeanPow taoHaarAvg
    have hsplit_r : ∑ y : Fin (3 ^ d), |f y| ^ p =
        ∑ r : Fin (3 ^ s), ∑ y ∈ (Finset.univ : Finset (Fin (3 ^ d))).filter (fun y => y.val % 3 ^ s = r.val),
          |f y| ^ p := by
      symm
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun y : Fin (3 ^ d) =>
        (⟨y.val % 3 ^ s, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ s)))
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr ?_ (fun _ _ => rfl)
      ext y; simp [Fin.ext_iff]
    have h1div : (1 : ℝ) / ((3 ^ d : ℕ) : ℝ) = (1 / ((3 ^ s : ℕ) : ℝ)) * (1 / ((3 ^ (d - s) : ℕ) : ℝ)) := by
      rw [hpow]; field_simp [h3s_pos.ne', h3ds_pos.ne']
    rw [hsplit_r, h1div, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hr_sum : ∑ y ∈ (Finset.univ : Finset (Fin (3 ^ d))).filter (fun y => y.val % 3 ^ s = r.val), |f y| ^ p =
        |u r| ^ p *
          ∑ m ∈ Finset.Icc M₀ (M₀ + L), ∑ j ∈ oddRange m, ∑ t ∈ Finset.range T,
            ((2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (t : ℝ)) *
              ((((Finset.univ : Finset (Fin (3 ^ d))).filter (fun y =>
                y.val % 3 ^ s = r.val ∧
                dyadIntLo m j t δ ≤ (y.val : ℝ) / ((3 ^ d : ℕ) : ℝ) ∧
                (y.val : ℝ) / ((3 ^ d : ℕ) : ℝ) < dyadIntHi m j t δ)).card : ℕ) : ℝ) := by
      have hpoint : ∀ y ∈ (Finset.univ : Finset (Fin (3 ^ d))).filter (fun y => y.val % 3 ^ s = r.val),
          |f y| ^ p = |u r| ^ p * ∑ m ∈ Finset.Icc M₀ (M₀ + L), ∑ j ∈ oddRange m, ∑ t ∈ Finset.range T,
            if inDyadInt m j t δ 0 ((y.val : ℝ) / ((3 ^ d : ℕ) : ℝ)) then
              (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (t : ℝ) else 0 := by
        intro y hy
        have hmod := (Finset.mem_filter.mp hy).2
        have hur : (⟨y.val % 3 ^ s, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ s)) = r := Fin.ext hmod
        dsimp only [f, prodWave]
        rw [hur, abs_mul, abs_of_nonneg (dyadWave_nonneg p M₀ L T δ _),
          Real.mul_rpow (abs_nonneg _) (dyadWave_nonneg p M₀ L T δ _),
          dyadWave_rpow_eq_sum hp hδ0 hδ]
      rw [Finset.sum_congr rfl hpoint, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 1
      refine congrArg (fun S : Finset (Fin (3 ^ d)) => (S.card : ℝ)) ?_
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, inDyadInt, add_zero, sub_zero]
    rw [hr_sum]; ring
  -- Bound the inner count for every `(r, m, j, t)` via `card_interval_mod_bounds`:
  have hinner_bounds : ∀ r : Fin (3 ^ s),
      (δ / 4) * ((L + 1 : ℕ) : ℝ) * (T : ℝ) - E / ((3 ^ (d - s) : ℕ) : ℝ) ≤
        (1 / ((3 ^ (d - s) : ℕ) : ℝ)) *
          ∑ m ∈ Finset.Icc M₀ (M₀ + L), ∑ j ∈ oddRange m, ∑ t ∈ Finset.range T,
            ((2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (t : ℝ)) *
              ((((Finset.univ : Finset (Fin (3 ^ d))).filter (fun y =>
                y.val % 3 ^ s = r.val ∧
                dyadIntLo m j t δ ≤ (y.val : ℝ) / ((3 ^ d : ℕ) : ℝ) ∧
                (y.val : ℝ) / ((3 ^ d : ℕ) : ℝ) < dyadIntHi m j t δ)).card : ℕ) : ℝ) ∧
      (1 / ((3 ^ (d - s) : ℕ) : ℝ)) *
          ∑ m ∈ Finset.Icc M₀ (M₀ + L), ∑ j ∈ oddRange m, ∑ t ∈ Finset.range T,
            ((2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (t : ℝ)) *
              ((((Finset.univ : Finset (Fin (3 ^ d))).filter (fun y =>
                y.val % 3 ^ s = r.val ∧
                dyadIntLo m j t δ ≤ (y.val : ℝ) / ((3 ^ d : ℕ) : ℝ) ∧
                (y.val : ℝ) / ((3 ^ d : ℕ) : ℝ) < dyadIntHi m j t δ)).card : ℕ) : ℝ) ≤
        (δ / 4) * ((L + 1 : ℕ) : ℝ) * (T : ℝ) + E / ((3 ^ (d - s) : ℕ) : ℝ) := by
    intro r
    have hmain_sum : ∑ m ∈ Finset.Icc M₀ (M₀ + L), ∑ _j ∈ oddRange m, ∑ t ∈ Finset.range T,
        ((2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (t : ℝ)) * (δ / (2 : ℝ) ^ (t + 1)) =
        (δ / 4) * ((L + 1 : ℕ) : ℝ) * (T : ℝ) := by
      have h := sum_dyad_weights (a := M₀) (b := M₀ + L) (c := 0) (T := T) hM0 δ
      rw [show Finset.Ico 0 T = Finset.range T from Nat.Ico_zero_eq_range T] at h
      simpa only [show M₀ + L + 1 - M₀ = L + 1 by omega, Nat.sub_zero] using h
    have hterm_bds : ∀ m ∈ Finset.Icc M₀ (M₀ + L), ∀ j ∈ oddRange m, ∀ t ∈ Finset.range T,
        let cnt := ((Finset.univ : Finset (Fin (3 ^ d))).filter (fun y =>
          y.val % 3 ^ s = r.val ∧
          dyadIntLo m j t δ ≤ (y.val : ℝ) / ((3 ^ d : ℕ) : ℝ) ∧
          (y.val : ℝ) / ((3 ^ d : ℕ) : ℝ) < dyadIntHi m j t δ)).card
        (δ / (2 : ℝ) ^ (t + 1)) * ((3 ^ (d - s) : ℕ) : ℝ) - 1 ≤ (cnt : ℝ) ∧
        (cnt : ℝ) ≤ (δ / (2 : ℝ) ^ (t + 1)) * ((3 ^ (d - s) : ℕ) : ℝ) + 1 := by
      intro m hm j hj t _
      have hmU := (Finset.mem_Icc.mp hm).2
      have hj_odd := (Finset.mem_filter.mp hj).2
      have hj_lt : j < 2 ^ m := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      have hlo0 : 0 ≤ dyadIntLo m j t δ := by
        unfold dyadIntLo
        have hj1 : (1 : ℝ) / (2 : ℝ) ^ m ≤ (j : ℝ) / (2 : ℝ) ^ m :=
          div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ j)) (by positivity)
        have hδ1 : δ / (2 : ℝ) ^ t ≤ δ := div_le_self hδ0.le (one_le_pow₀ (by norm_num))
        have h2m : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (M₀ + L) := pow_le_pow_right₀ (by norm_num) hmU
        have hlt : 1 / (6 * (2 : ℝ) ^ (M₀ + L)) < 1 / (2 : ℝ) ^ m := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          linarith [show (0 : ℝ) < (2 : ℝ) ^ (M₀ + L) by positivity]
        linarith
      have hhi_sub : dyadIntHi m j t δ - dyadIntLo m j t δ = δ / (2 : ℝ) ^ (t + 1) := by
        unfold dyadIntHi dyadIntLo; rw [pow_succ]; ring
      have hle : dyadIntLo m j t δ ≤ dyadIntHi m j t δ := by
        have : 0 < δ / (2 : ℝ) ^ (t + 1) := by positivity
        linarith
      have hhi1 : dyadIntHi m j t δ ≤ 1 := by
        unfold dyadIntHi
        have hlt1 : (j : ℝ) / (2 : ℝ) ^ m < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hj_lt)
        have : 0 < δ / (2 : ℝ) ^ (t + 1) := by positivity
        linarith
      have hcb := card_interval_mod_bounds hsd r hlo0 hle hhi1
      simpa only [hhi_sub] using hcb
    constructor
    · rw [← mul_le_mul_iff_right₀ h3ds_pos, ← mul_assoc, mul_one_div_cancel h3ds_pos.ne', one_mul,
        mul_sub, mul_div_cancel₀ _ h3ds_pos.ne', mul_comm ((3 ^ (d - s) : ℕ) : ℝ), ← hmain_sum]
      have hrew : ((∑ m ∈ Finset.Icc M₀ (M₀ + L), ∑ _j ∈ oddRange m, ∑ t ∈ Finset.range T,
          ((2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (t : ℝ)) * (δ / (2 : ℝ) ^ (t + 1))) * ((3 ^ (d - s) : ℕ) : ℝ)) - E =
          ∑ m ∈ Finset.Icc M₀ (M₀ + L), ∑ _j ∈ oddRange m, ∑ t ∈ Finset.range T,
            ((2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (t : ℝ)) * ((δ / (2 : ℝ) ^ (t + 1)) * ((3 ^ (d - s) : ℕ) : ℝ) - 1) := by
        dsimp only [E, dyadErrSum]
        simp_rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun m _ => ?_
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => by ring
      rw [hrew]
      refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun t ht => ?_
      exact mul_le_mul_of_nonneg_left (hterm_bds m hm j hj t ht).1 (by positivity)
    · rw [← mul_le_mul_iff_right₀ h3ds_pos, ← mul_assoc, mul_one_div_cancel h3ds_pos.ne', one_mul,
        mul_add, mul_div_cancel₀ _ h3ds_pos.ne', mul_comm ((3 ^ (d - s) : ℕ) : ℝ), ← hmain_sum]
      have hrew : ((∑ m ∈ Finset.Icc M₀ (M₀ + L), ∑ _j ∈ oddRange m, ∑ t ∈ Finset.range T,
          ((2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (t : ℝ)) * (δ / (2 : ℝ) ^ (t + 1))) * ((3 ^ (d - s) : ℕ) : ℝ)) + E =
          ∑ m ∈ Finset.Icc M₀ (M₀ + L), ∑ _j ∈ oddRange m, ∑ t ∈ Finset.range T,
            ((2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (t : ℝ)) * ((δ / (2 : ℝ) ^ (t + 1)) * ((3 ^ (d - s) : ℕ) : ℝ) + 1) := by
        dsimp only [E, dyadErrSum]
        simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ => ?_
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => by ring
      rw [hrew]
      refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun t ht => ?_
      exact mul_le_mul_of_nonneg_left (hterm_bds m hm j hj t ht).2 (by positivity)
  rw [hexpand]
  constructor
  · unfold lpMeanPow taoHaarAvg
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun r _ => ?_
    exact mul_le_mul_of_nonneg_left (hinner_bounds r).1 (by positivity)
  · unfold lpMeanPow taoHaarAvg
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun r _ => ?_
    exact mul_le_mul_of_nonneg_left (hinner_bounds r).2 (by positivity)

/-- **Uniform `L^1` Bound for `prodWave s d u (dyadWave p M₀ L T δ)`**:
`𝔼[|f|] ≤ 𝔼[|u|] * (2^{T/p} * (L + 1) * δ + C_L1(p, M₀, L, T) / 3^(d - s))`! -/
theorem prodWave_L1_bound {p : ℝ} (hp : 0 < p) {M₀ L T s d : ℕ}
    (hsd : s ≤ d) (hM0 : 1 ≤ M₀) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ < 1 / (6 * (2 : ℝ) ^ (M₀ + L))) (u : Fin (3 ^ s) → ℝ) :
    let f := prodWave s d u (dyadWave p M₀ L T δ)
    let C_err := (2 : ℝ) ^ ((T : ℝ) / p) * ((L + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (M₀ + L) * (T : ℝ)
    taoHaarAvg (fun y => |f y|) ≤
      taoHaarAvg (fun r => |u r|) *
        ((2 : ℝ) ^ ((T : ℝ) / p) * ((L + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (M₀ + L) * δ +
          C_err / ((3 ^ (d - s) : ℕ) : ℝ)) := by
  classical
  intro f C_err
  have h3d_pos : (0 : ℝ) < ((3 ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have h3s_pos : (0 : ℝ) < ((3 ^ s : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have h3ds_pos : (0 : ℝ) < ((3 ^ (d - s) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have hpow : ((3 ^ d : ℕ) : ℝ) = ((3 ^ s : ℕ) : ℝ) * ((3 ^ (d - s) : ℕ) : ℝ) := by
    exact_mod_cast (show 3 ^ d = 3 ^ s * 3 ^ (d - s) by rw [← pow_add, Nat.add_sub_of_le hsd])
  have hheight : ∀ m ∈ Finset.Icc M₀ (M₀ + L), ∀ t ∈ Finset.range T,
      (2 : ℝ) ^ (-(m : ℝ) / p) * (2 : ℝ) ^ ((t : ℝ) / p) ≤ (2 : ℝ) ^ ((T : ℝ) / p) := by
    intro m _ t ht
    have h1 : (2 : ℝ) ^ (-(m : ℝ) / p) ≤ 1 := by
      have : -(m : ℝ) / p ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m]) hp.le
      calc (2 : ℝ) ^ (-(m : ℝ) / p) ≤ (2 : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) this
        _ = 1 := Real.rpow_zero 2
    have h2 : (2 : ℝ) ^ ((t : ℝ) / p) ≤ (2 : ℝ) ^ ((T : ℝ) / p) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (div_le_div_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp ht).le) hp.le)
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((t : ℝ) / p)]
  -- Decompose `taoHaarAvg (|f|)` by residue `r : Fin (3^s)` and sum over `(m, j, t)`:
  unfold taoHaarAvg
  have hsplit_r : ∑ y : Fin (3 ^ d), |f y| =
      ∑ r : Fin (3 ^ s), ∑ y ∈ (Finset.univ : Finset (Fin (3 ^ d))).filter (fun y => y.val % 3 ^ s = r.val), |f y| := by
    symm
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun y : Fin (3 ^ d) =>
      (⟨y.val % 3 ^ s, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ s)))
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr ?_ (fun _ _ => rfl)
    ext y; simp [Fin.ext_iff]
  have h1div : (1 : ℝ) / ((3 ^ d : ℕ) : ℝ) = (1 / ((3 ^ s : ℕ) : ℝ)) * (1 / ((3 ^ (d - s) : ℕ) : ℝ)) := by
    rw [hpow]; field_simp [h3s_pos.ne', h3ds_pos.ne']
  rw [hsplit_r, h1div, mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun r _ => ?_
  have hr_le : ∑ y ∈ (Finset.univ : Finset (Fin (3 ^ d))).filter (fun y => y.val % 3 ^ s = r.val), |f y| ≤
      |u r| * ((2 : ℝ) ^ ((T : ℝ) / p) *
        ∑ m ∈ Finset.Icc M₀ (M₀ + L), ∑ j ∈ oddRange m, ∑ t ∈ Finset.range T,
          ((δ / (2 : ℝ) ^ (t + 1)) * ((3 ^ (d - s) : ℕ) : ℝ) + 1)) := by
    have hpt : ∀ y ∈ (Finset.univ : Finset (Fin (3 ^ d))).filter (fun y => y.val % 3 ^ s = r.val),
        |f y| ≤ |u r| * ((2 : ℝ) ^ ((T : ℝ) / p) *
          ∑ m ∈ Finset.Icc M₀ (M₀ + L), ∑ j ∈ oddRange m, ∑ t ∈ Finset.range T,
            if inDyadInt m j t δ 0 ((y.val : ℝ) / ((3 ^ d : ℕ) : ℝ)) then (1 : ℝ) else 0) := by
      intro y hy
      have hmod := (Finset.mem_filter.mp hy).2
      have hur : (⟨y.val % 3 ^ s, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ s)) = r := Fin.ext hmod
      dsimp only [f, prodWave]
      rw [hur, abs_mul, abs_of_nonneg (dyadWave_nonneg p M₀ L T δ _)]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      unfold dyadWave
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m hm => ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t ht => ?_
      split_ifs
      · simpa only [mul_one] using hheight m hm t ht
      · simp
    calc ∑ y ∈ (Finset.univ : Finset (Fin (3 ^ d))).filter (fun y => y.val % 3 ^ s = r.val), |f y|
        ≤ ∑ y ∈ (Finset.univ : Finset (Fin (3 ^ d))).filter (fun y => y.val % 3 ^ s = r.val),
            |u r| * ((2 : ℝ) ^ ((T : ℝ) / p) *
              ∑ m ∈ Finset.Icc M₀ (M₀ + L), ∑ j ∈ oddRange m, ∑ t ∈ Finset.range T,
                if inDyadInt m j t δ 0 ((y.val : ℝ) / ((3 ^ d : ℕ) : ℝ)) then (1 : ℝ) else 0) :=
          Finset.sum_le_sum hpt
      _ = |u r| * ((2 : ℝ) ^ ((T : ℝ) / p) *
            ∑ m ∈ Finset.Icc M₀ (M₀ + L), ∑ j ∈ oddRange m, ∑ t ∈ Finset.range T,
              ((((Finset.univ : Finset (Fin (3 ^ d))).filter (fun y =>
                y.val % 3 ^ s = r.val ∧
                dyadIntLo m j t δ ≤ (y.val : ℝ) / ((3 ^ d : ℕ) : ℝ) ∧
                (y.val : ℝ) / ((3 ^ d : ℕ) : ℝ) < dyadIntHi m j t δ)).card : ℕ) : ℝ)) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]; congr 2
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, inDyadInt, add_zero, sub_zero]
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun t _ => ?_
          have hmU := (Finset.mem_Icc.mp hm).2
          have hj_odd := (Finset.mem_filter.mp hj).2
          have hj_lt : j < 2 ^ m := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
          have hlo0 : 0 ≤ dyadIntLo m j t δ := by
            unfold dyadIntLo
            have hj1 : (1 : ℝ) / (2 : ℝ) ^ m ≤ (j : ℝ) / (2 : ℝ) ^ m :=
              div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ j)) (by positivity)
            have hδ1 : δ / (2 : ℝ) ^ t ≤ δ := div_le_self hδ0.le (one_le_pow₀ (by norm_num))
            have h2m : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (M₀ + L) := pow_le_pow_right₀ (by norm_num) hmU
            have hlt : 1 / (6 * (2 : ℝ) ^ (M₀ + L)) < 1 / (2 : ℝ) ^ m := by
              rw [div_lt_div_iff₀ (by positivity) (by positivity)]
              linarith [show (0 : ℝ) < (2 : ℝ) ^ (M₀ + L) by positivity]
            linarith
          have hhi_sub : dyadIntHi m j t δ - dyadIntLo m j t δ = δ / (2 : ℝ) ^ (t + 1) := by
            unfold dyadIntHi dyadIntLo; rw [pow_succ]; ring
          have hle : dyadIntLo m j t δ ≤ dyadIntHi m j t δ := by
            have hpos : 0 < δ / (2 : ℝ) ^ (t + 1) := by positivity
            linarith
          have hhi1 : dyadIntHi m j t δ ≤ 1 := by
            unfold dyadIntHi
            have hlt1 : (j : ℝ) / (2 : ℝ) ^ m < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hj_lt)
            have hpos : 0 < δ / (2 : ℝ) ^ (t + 1) := by positivity
            linarith
          simpa only [hhi_sub] using (card_interval_mod_bounds hsd r hlo0 hle hhi1).2
  -- Bound the geometric sum `∑_{t=0}^{T-1} δ / 2^(t+1) ≤ δ`, `#(oddRange m) ≤ 2^(M₀+L)`, `#(Icc M₀ (M₀+L)) = L+1`:
  have hgeom : ∑ t ∈ Finset.range T, δ / (2 : ℝ) ^ (t + 1) ≤ δ := by
    have hsum : ∑ t ∈ Finset.range T, ((1 / 2 : ℝ) ^ t) * (δ / 2) =
        (δ / 2) * (1 - (1 / 2 : ℝ) ^ T) / (1 - 1 / 2) := by
      rw [← Finset.sum_mul, mul_comm _ (δ / 2), mul_div_assoc, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      ring
    have hrew : ∑ t ∈ Finset.range T, δ / (2 : ℝ) ^ (t + 1) =
        ∑ t ∈ Finset.range T, ((1 / 2 : ℝ) ^ t) * (δ / 2) := by
      refine Finset.sum_congr rfl fun t _ => by rw [pow_succ, one_div_pow]; ring
    rw [hrew, hsum]
    have hrew2 : (δ / 2) * (1 - (1 / 2 : ℝ) ^ T) / (1 - 1 / 2) = δ - δ * (1 / 2 : ℝ) ^ T := by ring
    have hnn : 0 ≤ δ * (1 / 2 : ℝ) ^ T := by positivity
    linarith
  have hsum_le : ∑ m ∈ Finset.Icc M₀ (M₀ + L), ∑ _j ∈ oddRange m, ∑ t ∈ Finset.range T,
      ((δ / (2 : ℝ) ^ (t + 1)) * ((3 ^ (d - s) : ℕ) : ℝ) + 1) ≤
      ((L + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (M₀ + L) * (δ * ((3 ^ (d - s) : ℕ) : ℝ) + (T : ℝ)) := by
    have h1 : ∀ m ∈ Finset.Icc M₀ (M₀ + L),
        ∑ _j ∈ oddRange m, ∑ t ∈ Finset.range T,
          ((δ / (2 : ℝ) ^ (t + 1)) * ((3 ^ (d - s) : ℕ) : ℝ) + 1) ≤
        (2 : ℝ) ^ (M₀ + L) * (δ * ((3 ^ (d - s) : ℕ) : ℝ) + (T : ℝ)) := by
      intro m hm
      have hm1 : 1 ≤ m := le_trans hM0 (Finset.mem_Icc.mp hm).1
      have hmU := (Finset.mem_Icc.mp hm).2
      rw [Finset.sum_const, card_oddRange hm1, nsmul_eq_mul, Finset.sum_add_distrib,
        ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hcard_le : ((2 ^ (m - 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (M₀ + L) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hterm_le : (∑ t ∈ Finset.range T, δ / (2 : ℝ) ^ (t + 1)) * ((3 ^ (d - s) : ℕ) : ℝ) + (T : ℝ) ≤
          δ * ((3 ^ (d - s) : ℕ) : ℝ) + (T : ℝ) := by gcongr
      have hnn1 : 0 ≤ (∑ t ∈ Finset.range T, δ / (2 : ℝ) ^ (t + 1)) * ((3 ^ (d - s) : ℕ) : ℝ) + (T : ℝ) := by
        have : 0 ≤ ∑ t ∈ Finset.range T, δ / (2 : ℝ) ^ (t + 1) := Finset.sum_nonneg fun _ _ => by positivity
        positivity
      exact mul_le_mul hcard_le hterm_le hnn1 (by positivity)
    calc _ ≤ ∑ _m ∈ Finset.Icc M₀ (M₀ + L),
            (2 : ℝ) ^ (M₀ + L) * (δ * ((3 ^ (d - s) : ℕ) : ℝ) + (T : ℝ)) := Finset.sum_le_sum h1
      _ = ((L + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (M₀ + L) * (δ * ((3 ^ (d - s) : ℕ) : ℝ) + (T : ℝ))) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show M₀ + L + 1 - M₀ = L + 1 by omega]
      _ = _ := by ring
  calc (1 / ((3 ^ (d - s) : ℕ) : ℝ)) *
        ∑ y ∈ (Finset.univ : Finset (Fin (3 ^ d))).filter (fun y => y.val % 3 ^ s = r.val), |f y|
      ≤ (1 / ((3 ^ (d - s) : ℕ) : ℝ)) *
          (|u r| * ((2 : ℝ) ^ ((T : ℝ) / p) *
            (((L + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (M₀ + L) * (δ * ((3 ^ (d - s) : ℕ) : ℝ) + (T : ℝ))))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact le_trans hr_le (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (by positivity)) (abs_nonneg _))
    _ = |u r| * ((2 : ℝ) ^ ((T : ℝ) / p) * ((L + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (M₀ + L) * δ +
          C_err / ((3 ^ (d - s) : ℕ) : ℝ)) := by
        dsimp only [C_err]; field_simp [h3ds_pos.ne']

/-- **Lower Bound on `lpMeanPow p (wall1TruncIter spec V k (prodWave s d u Φ))`**:
Restricting to interior intervals `m ∈ [M₀ + 2 k V, M₀ + L]`, `t ∈ [2 k V, T)` where
`wall1TruncIter_prodWave_exact` holds yields an exact asymptotic factor `(δ/4)(L+1-2kV)(T-2kV)`! -/
theorem wall1TruncIter_prodWave_lpMeanPow_lower (spec : Wall1OpSpec) {p : ℝ} (hp : 0 < p)
    {M₀ L T V s d k : ℕ} (hsd : s ≤ d) (hM0 : 1 ≤ M₀)
    (hL : 2 * k * V ≤ L) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ < 1 / (6 * (2 : ℝ) ^ (M₀ + L)))
    (hbuf : 2 * iterBuf spec V k d ≤ δ / (2 : ℝ) ^ T)
    (u : Fin (3 ^ s) → ℝ) :
    let f := prodWave s d u (dyadWave p M₀ L T δ)
    let E := dyadErrSum M₀ (M₀ + L) T
    lpMeanPow p (wall1TruncIter spec V k u) *
      ((δ / 4) * ((L + 1 - 2 * k * V : ℕ) : ℝ) * ((T - 2 * k * V : ℕ) : ℝ) -
        E * (2 * iterBuf spec V k d + 1 / ((3 ^ (d - s) : ℕ) : ℝ))) ≤
      lpMeanPow p (wall1TruncIter spec V k f) := by
  classical
  intro f E
  let η : ℝ := iterBuf spec V k d
  have hη_nn : 0 ≤ η := iterBuf_nonneg spec V k d
  have h3dk_pos : (0 : ℝ) < ((3 ^ (d + k) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have h3sk_pos : (0 : ℝ) < ((3 ^ (s + k) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have h3ds_pos : (0 : ℝ) < ((3 ^ (d - s) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have hpow : ((3 ^ (d + k) : ℕ) : ℝ) = ((3 ^ (s + k) : ℕ) : ℝ) * ((3 ^ (d - s) : ℕ) : ℝ) := by
    exact_mod_cast (show 3 ^ (d + k) = 3 ^ (s + k) * 3 ^ (d - s) by
      rw [← pow_add, show s + k + (d - s) = d + k by omega])
  -- Pointwise lower bound by summing over disjoint interior intervals `(m, j, t)`:
  have hpt : ∀ y : Fin (3 ^ (d + k)),
      ∑ m ∈ Finset.Icc (M₀ + 2 * k * V) (M₀ + L),
        ∑ j ∈ oddRange m,
          ∑ t ∈ Finset.Ico (2 * k * V) T,
            (if inDyadInt m j t δ η ((y.val : ℝ) / ((3 ^ (d + k) : ℕ) : ℝ)) then
              |wall1TruncIter spec V k u ⟨y.val % 3 ^ (s + k), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩| ^ p *
                ((2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (t : ℝ)) else 0) ≤
      |wall1TruncIter spec V k f y| ^ p := by
    intro y
    by_cases hex : ∃ m ∈ Finset.Icc (M₀ + 2 * k * V) (M₀ + L),
        ∃ j ∈ oddRange m, ∃ t ∈ Finset.Ico (2 * k * V) T,
          inDyadInt m j t δ η ((y.val : ℝ) / ((3 ^ (d + k) : ℕ) : ℝ))
    · obtain ⟨m, hm, j, hj, t, ht, hin⟩ := hex
      have hm_icc : m ∈ Finset.Icc M₀ (M₀ + L) := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hm).1; omega, (Finset.mem_Icc.mp hm).2⟩
      have ht_rng : t ∈ Finset.range T := Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2
      have hsingle : ∑ m' ∈ Finset.Icc (M₀ + 2 * k * V) (M₀ + L),
          ∑ j' ∈ oddRange m', ∑ t' ∈ Finset.Ico (2 * k * V) T,
            (if inDyadInt m' j' t' δ η ((y.val : ℝ) / ((3 ^ (d + k) : ℕ) : ℝ)) then
              |wall1TruncIter spec V k u ⟨y.val % 3 ^ (s + k), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩| ^ p *
                ((2 : ℝ) ^ (-(m' : ℝ)) * (2 : ℝ) ^ (t' : ℝ)) else 0) =
          |wall1TruncIter spec V k u ⟨y.val % 3 ^ (s + k), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩| ^ p *
            ((2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (t : ℝ)) := by
        rw [Finset.sum_eq_single m]
        · rw [Finset.sum_eq_single j]
          · rw [Finset.sum_eq_single t]
            · simp only [hin, ↓reduceIte]
            · intro t' _ hne
              have hnot : ¬ inDyadInt m j t' δ η ((y.val : ℝ) / ((3 ^ (d + k) : ℕ) : ℝ)) := fun h' =>
                hne (dyadInt_disjoint hδ0 hδ hm_icc hm_icc hj hj (inDyadInt_mono hη_nn h') (inDyadInt_mono hη_nn hin)).2.2
              simp only [hnot, ↓reduceIte]
            · intro h; exact absurd ht h
          · intro j' hj' hne
            refine Finset.sum_eq_zero fun t' _ => ?_
            have hnot : ¬ inDyadInt m j' t' δ η ((y.val : ℝ) / ((3 ^ (d + k) : ℕ) : ℝ)) := fun h' =>
              hne (dyadInt_disjoint hδ0 hδ hm_icc hm_icc hj' hj (inDyadInt_mono hη_nn h') (inDyadInt_mono hη_nn hin)).2.1
            simp only [hnot, ↓reduceIte]
          · intro h; exact absurd hj h
        · intro m' hm' hne
          have hm'_icc : m' ∈ Finset.Icc M₀ (M₀ + L) := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hm').1; omega, (Finset.mem_Icc.mp hm').2⟩
          refine Finset.sum_eq_zero fun j' hj' => Finset.sum_eq_zero fun t' _ => ?_
          have hnot : ¬ inDyadInt m' j' t' δ η ((y.val : ℝ) / ((3 ^ (d + k) : ℕ) : ℝ)) := fun h' =>
            hne (dyadInt_disjoint hδ0 hδ hm'_icc hm_icc hj' hj (inDyadInt_mono hη_nn h') (inDyadInt_mono hη_nn hin)).1
          simp only [hnot, ↓reduceIte]
        · intro h; exact absurd hm h
      rw [hsingle]
      have hexact := wall1TruncIter_prodWave_exact spec (p := p) hsd hδ0 hδ hM0 u k m j t
        (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2 hj (Finset.mem_Ico.mp ht).1 (Finset.mem_Ico.mp ht).2 y hin
      have hΦ := dyadWave_eq_on_int (p := p) hδ0 hδ hm_icc hj ht_rng (inDyadInt_mono hη_nn hin)
      rw [hexact, hΦ, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(m : ℝ) / p) * (2 : ℝ) ^ ((t : ℝ) / p)),
        Real.mul_rpow (abs_nonneg _) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
        div_mul_cancel₀ _ hp.ne', div_mul_cancel₀ _ hp.ne']
    · push Not at hex
      have h0 : ∑ m ∈ Finset.Icc (M₀ + 2 * k * V) (M₀ + L),
          ∑ j ∈ oddRange m, ∑ t ∈ Finset.Ico (2 * k * V) T,
            (if inDyadInt m j t δ η ((y.val : ℝ) / ((3 ^ (d + k) : ℕ) : ℝ)) then
              |wall1TruncIter spec V k u ⟨y.val % 3 ^ (s + k), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩| ^ p *
                ((2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (t : ℝ)) else 0) = 0 :=
        Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun t ht => by
          simp only [hex m hm j hj t ht, ↓reduceIte]
      rw [h0]; positivity
  -- Sum `hpt` over `y : Fin (3^(d+k))`, group by `r = y % 3^(s+k)`, and apply `card_interval_mod_bounds`:
  have hsum_ge :
      (1 / ((3 ^ (s + k) : ℕ) : ℝ)) * ∑ r : Fin (3 ^ (s + k)), |wall1TruncIter spec V k u r| ^ p *
        ((1 / ((3 ^ (d - s) : ℕ) : ℝ)) *
          ∑ m ∈ Finset.Icc (M₀ + 2 * k * V) (M₀ + L), ∑ j ∈ oddRange m, ∑ t ∈ Finset.Ico (2 * k * V) T,
            ((2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (t : ℝ)) *
              ((((Finset.univ : Finset (Fin (3 ^ (d + k)))).filter (fun y =>
                y.val % 3 ^ (s + k) = r.val ∧
                dyadIntLo m j t δ + η ≤ (y.val : ℝ) / ((3 ^ (d + k) : ℕ) : ℝ) ∧
                (y.val : ℝ) / ((3 ^ (d + k) : ℕ) : ℝ) < dyadIntHi m j t δ - η)).card : ℕ) : ℝ)) ≤
      lpMeanPow p (wall1TruncIter spec V k f) := by
    unfold lpMeanPow taoHaarAvg
    have h1div : (1 : ℝ) / ((3 ^ (d + k) : ℕ) : ℝ) = (1 / ((3 ^ (s + k) : ℕ) : ℝ)) * (1 / ((3 ^ (d - s) : ℕ) : ℝ)) := by
      rw [hpow]; field_simp [h3sk_pos.ne', h3ds_pos.ne']
    conv_rhs => rw [h1div, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hsplit_r : ∑ y : Fin (3 ^ (d + k)), |wall1TruncIter spec V k f y| ^ p =
        ∑ r : Fin (3 ^ (s + k)),
          ∑ y ∈ (Finset.univ : Finset (Fin (3 ^ (d + k)))).filter (fun y => y.val % 3 ^ (s + k) = r.val),
            |wall1TruncIter spec V k f y| ^ p := by
      symm
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun y : Fin (3 ^ (d + k)) =>
        (⟨y.val % 3 ^ (s + k), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ (s + k))))
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr ?_ (fun _ _ => rfl)
      ext y; simp [Fin.ext_iff]
    rw [hsplit_r, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [← mul_assoc, mul_comm (|wall1TruncIter spec V k u r| ^ p), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc |wall1TruncIter spec V k u r| ^ p *
          ∑ m ∈ Finset.Icc (M₀ + 2 * k * V) (M₀ + L), ∑ j ∈ oddRange m, ∑ t ∈ Finset.Ico (2 * k * V) T,
            ((2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (t : ℝ)) *
              ((((Finset.univ : Finset (Fin (3 ^ (d + k)))).filter (fun y =>
                y.val % 3 ^ (s + k) = r.val ∧
                dyadIntLo m j t δ + η ≤ (y.val : ℝ) / ((3 ^ (d + k) : ℕ) : ℝ) ∧
                (y.val : ℝ) / ((3 ^ (d + k) : ℕ) : ℝ) < dyadIntHi m j t δ - η)).card : ℕ) : ℝ)
        = ∑ y ∈ (Finset.univ : Finset (Fin (3 ^ (d + k)))).filter (fun y => y.val % 3 ^ (s + k) = r.val),
            ∑ m ∈ Finset.Icc (M₀ + 2 * k * V) (M₀ + L), ∑ j ∈ oddRange m, ∑ t ∈ Finset.Ico (2 * k * V) T,
              if inDyadInt m j t δ η ((y.val : ℝ) / ((3 ^ (d + k) : ℕ) : ℝ)) then
                |wall1TruncIter spec V k u ⟨y.val % 3 ^ (s + k), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩| ^ p *
                  ((2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (t : ℝ)) else 0 := by
          symm
          rw [Finset.sum_comm]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_comm]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
          have hsub : ∀ y ∈ (Finset.univ : Finset (Fin (3 ^ (d + k)))).filter (fun y => y.val % 3 ^ (s + k) = r.val),
              (if inDyadInt m j t δ η ((y.val : ℝ) / ((3 ^ (d + k) : ℕ) : ℝ)) then
                |wall1TruncIter spec V k u ⟨y.val % 3 ^ (s + k), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩| ^ p *
                  ((2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (t : ℝ)) else 0) =
              if inDyadInt m j t δ η ((y.val : ℝ) / ((3 ^ (d + k) : ℕ) : ℝ)) then
                |wall1TruncIter spec V k u r| ^ p * ((2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (t : ℝ)) else 0 := by
            intro y hy
            have hur : (⟨y.val % 3 ^ (s + k), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ (s + k))) = r :=
              Fin.ext (Finset.mem_filter.mp hy).2
            rw [hur]
          rw [Finset.sum_congr rfl hsub, Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, nsmul_eq_mul]
          have hcard_eq : (((Finset.univ : Finset (Fin (3 ^ (d + k)))).filter (fun y => y.val % 3 ^ (s + k) = r.val)).filter
              (fun y => inDyadInt m j t δ η ((y.val : ℝ) / ((3 ^ (d + k) : ℕ) : ℝ)))).card =
              ((Finset.univ : Finset (Fin (3 ^ (d + k)))).filter (fun y =>
                y.val % 3 ^ (s + k) = r.val ∧
                dyadIntLo m j t δ + η ≤ (y.val : ℝ) / ((3 ^ (d + k) : ℕ) : ℝ) ∧
                (y.val : ℝ) / ((3 ^ (d + k) : ℕ) : ℝ) < dyadIntHi m j t δ - η)).card := by
            congr 1; ext y; simp [inDyadInt]
          rw [hcard_eq]; ring
      _ ≤ ∑ y ∈ (Finset.univ : Finset (Fin (3 ^ (d + k)))).filter (fun y => y.val % 3 ^ (s + k) = r.val),
            |wall1TruncIter spec V k f y| ^ p := Finset.sum_le_sum fun y _ => hpt y
  -- Lower bound each inner `(r)` sum via `card_interval_mod_bounds`:
  have hinner_ge : ∀ r : Fin (3 ^ (s + k)),
      (δ / 4) * ((L + 1 - 2 * k * V : ℕ) : ℝ) * ((T - 2 * k * V : ℕ) : ℝ) -
        E * (2 * η + 1 / ((3 ^ (d - s) : ℕ) : ℝ)) ≤
      (1 / ((3 ^ (d - s) : ℕ) : ℝ)) *
        ∑ m ∈ Finset.Icc (M₀ + 2 * k * V) (M₀ + L), ∑ j ∈ oddRange m, ∑ t ∈ Finset.Ico (2 * k * V) T,
          ((2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (t : ℝ)) *
            ((((Finset.univ : Finset (Fin (3 ^ (d + k)))).filter (fun y =>
              y.val % 3 ^ (s + k) = r.val ∧
              dyadIntLo m j t δ + η ≤ (y.val : ℝ) / ((3 ^ (d + k) : ℕ) : ℝ) ∧
              (y.val : ℝ) / ((3 ^ (d + k) : ℕ) : ℝ) < dyadIntHi m j t δ - η)).card : ℕ) : ℝ) := by
    intro r
    have hmain := sum_dyad_weights (a := M₀ + 2 * k * V) (b := M₀ + L) (c := 2 * k * V) (T := T)
      (by omega) δ
    rw [show M₀ + L + 1 - (M₀ + 2 * k * V) = L + 1 - 2 * k * V by omega] at hmain
    have hE_sub : ∑ m ∈ Finset.Icc (M₀ + 2 * k * V) (M₀ + L), ∑ _j ∈ oddRange m, ∑ t ∈ Finset.Ico (2 * k * V) T,
        (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (t : ℝ) ≤ E := by
      dsimp only [E, dyadErrSum]
      have hsub1 : ∑ m ∈ Finset.Icc (M₀ + 2 * k * V) (M₀ + L), ∑ _j ∈ oddRange m, ∑ t ∈ Finset.Ico (2 * k * V) T,
          (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (t : ℝ) ≤
          ∑ m ∈ Finset.Icc (M₀ + 2 * k * V) (M₀ + L), ∑ _j ∈ oddRange m, ∑ t ∈ Finset.range T,
          (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (t : ℝ) := by
        refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun j _ => ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2)
          (fun _ _ _ => by positivity)
      exact le_trans hsub1 (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc (by omega : M₀ ≤ M₀ + 2 * k * V) le_rfl)
        (fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity))
    have hterm_ge : ∀ m ∈ Finset.Icc (M₀ + 2 * k * V) (M₀ + L), ∀ j ∈ oddRange m, ∀ t ∈ Finset.Ico (2 * k * V) T,
        ((δ / (2 : ℝ) ^ (t + 1) - 2 * η) * ((3 ^ (d - s) : ℕ) : ℝ) - 1) ≤
        ((((Finset.univ : Finset (Fin (3 ^ (d + k)))).filter (fun y =>
          y.val % 3 ^ (s + k) = r.val ∧
          dyadIntLo m j t δ + η ≤ (y.val : ℝ) / ((3 ^ (d + k) : ℕ) : ℝ) ∧
          (y.val : ℝ) / ((3 ^ (d + k) : ℕ) : ℝ) < dyadIntHi m j t δ - η)).card : ℕ) : ℝ) := by
      intro m hm j hj t ht
      have hmU := (Finset.mem_Icc.mp hm).2
      have htT := (Finset.mem_Ico.mp ht).2
      have hj_odd := (Finset.mem_filter.mp hj).2
      have hj_lt : j < 2 ^ m := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      have hlo0 : 0 ≤ dyadIntLo m j t δ + η := by
        unfold dyadIntLo
        have hj1 : (1 : ℝ) / (2 : ℝ) ^ m ≤ (j : ℝ) / (2 : ℝ) ^ m :=
          div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ j)) (by positivity)
        have hδ1 : δ / (2 : ℝ) ^ t ≤ δ := div_le_self hδ0.le (one_le_pow₀ (by norm_num))
        have h2m : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (M₀ + L) := pow_le_pow_right₀ (by norm_num) hmU
        have hlt : 1 / (6 * (2 : ℝ) ^ (M₀ + L)) < 1 / (2 : ℝ) ^ m := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          linarith [show (0 : ℝ) < (2 : ℝ) ^ (M₀ + L) by positivity]
        linarith
      have hlen : (dyadIntHi m j t δ - η) - (dyadIntLo m j t δ + η) = δ / (2 : ℝ) ^ (t + 1) - 2 * η := by
        unfold dyadIntHi dyadIntLo; rw [pow_succ]; ring
      have hle : dyadIntLo m j t δ + η ≤ dyadIntHi m j t δ - η := by
        have hpow_le : (2 : ℝ) ^ (t + 1) ≤ (2 : ℝ) ^ T := pow_le_pow_right₀ (by norm_num) htT
        have hδ_ge : δ / (2 : ℝ) ^ T ≤ δ / (2 : ℝ) ^ (t + 1) := div_le_div_of_nonneg_left hδ0.le (by positivity) hpow_le
        linarith
      have hhi1 : dyadIntHi m j t δ - η ≤ 1 := by
        unfold dyadIntHi
        have hlt1 : (j : ℝ) / (2 : ℝ) ^ m < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hj_lt)
        have : 0 < δ / (2 : ℝ) ^ (t + 1) := by positivity
        linarith
      have hcb := card_interval_mod_bounds (s := s + k) (d := d + k) (by omega) r hlo0 hle hhi1
      rw [show d + k - (s + k) = d - s by omega, hlen] at hcb
      exact hcb.1
    rw [← mul_le_mul_iff_right₀ h3ds_pos, ← mul_assoc, mul_one_div_cancel h3ds_pos.ne', one_mul,
      mul_sub, mul_comm ((3 ^ (d - s) : ℕ) : ℝ), ← hmain]
    have hE_mul : ((3 ^ (d - s) : ℕ) : ℝ) * (E * (2 * η + 1 / ((3 ^ (d - s) : ℕ) : ℝ))) =
        E * (2 * η * ((3 ^ (d - s) : ℕ) : ℝ) + 1) := by field_simp [h3ds_pos.ne']
    rw [hE_mul]
    have hE_ge : (∑ m ∈ Finset.Icc (M₀ + 2 * k * V) (M₀ + L), ∑ _j ∈ oddRange m, ∑ t ∈ Finset.Ico (2 * k * V) T,
        (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (t : ℝ)) * (2 * η * ((3 ^ (d - s) : ℕ) : ℝ) + 1) ≤
        E * (2 * η * ((3 ^ (d - s) : ℕ) : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hE_sub (by positivity)
    have hrew : (∑ m ∈ Finset.Icc (M₀ + 2 * k * V) (M₀ + L), ∑ _j ∈ oddRange m, ∑ t ∈ Finset.Ico (2 * k * V) T,
          ((2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (t : ℝ)) * (δ / (2 : ℝ) ^ (t + 1))) * ((3 ^ (d - s) : ℕ) : ℝ) -
        (∑ m ∈ Finset.Icc (M₀ + 2 * k * V) (M₀ + L), ∑ _j ∈ oddRange m, ∑ t ∈ Finset.Ico (2 * k * V) T,
          (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (t : ℝ)) * (2 * η * ((3 ^ (d - s) : ℕ) : ℝ) + 1) =
        ∑ m ∈ Finset.Icc (M₀ + 2 * k * V) (M₀ + L), ∑ _j ∈ oddRange m, ∑ t ∈ Finset.Ico (2 * k * V) T,
          ((2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (t : ℝ)) *
            ((δ / (2 : ℝ) ^ (t + 1) - 2 * η) * ((3 ^ (d - s) : ℕ) : ℝ) - 1) := by
      simp_rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => by ring
    calc _ ≤ (∑ m ∈ Finset.Icc (M₀ + 2 * k * V) (M₀ + L), ∑ _j ∈ oddRange m, ∑ t ∈ Finset.Ico (2 * k * V) T,
            ((2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (t : ℝ)) * (δ / (2 : ℝ) ^ (t + 1))) * ((3 ^ (d - s) : ℕ) : ℝ) -
          (∑ m ∈ Finset.Icc (M₀ + 2 * k * V) (M₀ + L), ∑ _j ∈ oddRange m, ∑ t ∈ Finset.Ico (2 * k * V) T,
            (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (t : ℝ)) * (2 * η * ((3 ^ (d - s) : ℕ) : ℝ) + 1) := by linarith
      _ = ∑ m ∈ Finset.Icc (M₀ + 2 * k * V) (M₀ + L), ∑ _j ∈ oddRange m, ∑ t ∈ Finset.Ico (2 * k * V) T,
            ((2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (t : ℝ)) *
              ((δ / (2 : ℝ) ^ (t + 1) - 2 * η) * ((3 ^ (d - s) : ℕ) : ℝ) - 1) := hrew
      _ ≤ _ := Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun t ht =>
            mul_le_mul_of_nonneg_left (hterm_ge m hm j hj t ht) (by positivity)
  refine le_trans ?_ hsum_ge
  unfold lpMeanPow taoHaarAvg
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun r _ => ?_
  exact mul_le_mul_of_nonneg_left (hinner_ge r) (by positivity)

/-- Helper: at most ONE nonzero entry per `mod 3^(d + j_step - 1)` coset for `wall1TruncIter spec V j_step`. -/
private theorem wall1TruncIter_atMostOnePerCoset (spec : Wall1OpSpec) {p : ℝ}
    {M₀ L T V s d k j_step : ℕ} (hd1 : 1 ≤ d) (hjk : j_step ≤ k) {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_lt12 : δ < 1 / (12 * (2 : ℝ) ^ (M₀ + L + 2 * k * V)))
    (hshift : specShiftBound spec / ((3 ^ d : ℕ) : ℝ) < 1 / (12 * (2 : ℝ) ^ (M₀ + L + 2 * k * V)))
    (u : Fin (3 ^ s) → ℝ) :
    let f := prodWave s d u (dyadWave p M₀ L T δ)
    ∀ y₁ y₂ : Fin (3 ^ (d + j_step)),
      y₁ ≠ y₂ → y₁.val % 3 ^ (d + j_step - 1) = y₂.val % 3 ^ (d + j_step - 1) →
      wall1TruncIter spec V j_step f y₁ = 0 ∨ wall1TruncIter spec V j_step f y₂ = 0 := by
  intro f y₁ y₂ hne hmod
  by_contra hboth; push Not at hboth
  have h1 := wall1TruncIter_support_dyadic spec hδ_pos u j_step y₁ hboth.1
  have h2 := wall1TruncIter_support_dyadic spec hδ_pos u j_step y₂ hboth.2
  have hR_lt : δ + specShiftBound spec / ((3 ^ d : ℕ) : ℝ) < 1 / (6 * (2 : ℝ) ^ (M₀ + L + 2 * j_step * V)) := by
    have h2le : (2 : ℝ) ^ (M₀ + L + 2 * j_step * V) ≤ (2 : ℝ) ^ (M₀ + L + 2 * k * V) :=
      pow_le_pow_right₀ (by norm_num) (by nlinarith)
    have hfrac : 1 / (6 * (2 : ℝ) ^ (M₀ + L + 2 * k * V)) ≤ 1 / (6 * (2 : ℝ) ^ (M₀ + L + 2 * j_step * V)) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity); linarith
    have hhalf : 1 / (12 * (2 : ℝ) ^ (M₀ + L + 2 * k * V)) + 1 / (12 * (2 : ℝ) ^ (M₀ + L + 2 * k * V)) =
        1 / (6 * (2 : ℝ) ^ (M₀ + L + 2 * k * V)) := by ring
    linarith
  have hpow_step : 3 ^ (d + j_step) = 3 * 3 ^ (d + j_step - 1) := by
    conv_lhs => rw [show d + j_step = (d + j_step - 1) + 1 by omega]
    exact pow_succ' 3 (d + j_step - 1)
  have hq_lt : ∀ z : Fin (3 ^ (d + j_step)), z.val / 3 ^ (d + j_step - 1) < 3 := fun z => by
    have hz : z.val < 3 * 3 ^ (d + j_step - 1) := by rw [← hpow_step]; exact z.isLt
    exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr hz
  have hq_ne : y₁.val / 3 ^ (d + j_step - 1) ≠ y₂.val / 3 ^ (d + j_step - 1) := by
    intro hq; apply hne; apply Fin.ext
    have d1 := Nat.div_add_mod y₁.val (3 ^ (d + j_step - 1))
    have d2 := Nat.div_add_mod y₂.val (3 ^ (d + j_step - 1))
    rw [← d1, ← d2, hq, hmod]
  have hdiff_third : ∀ a b : Fin (3 ^ (d + j_step)),
      a.val % 3 ^ (d + j_step - 1) = b.val % 3 ^ (d + j_step - 1) →
      a.val / 3 ^ (d + j_step - 1) < b.val / 3 ^ (d + j_step - 1) →
      ((b.val : ℝ) / ((3 ^ (d + j_step) : ℕ) : ℝ)) - ((a.val : ℝ) / ((3 ^ (d + j_step) : ℕ) : ℝ)) = 1 / 3 ∨
      ((b.val : ℝ) / ((3 ^ (d + j_step) : ℕ) : ℝ)) - ((a.val : ℝ) / ((3 ^ (d + j_step) : ℕ) : ℝ)) = 2 / 3 := by
    intro a b hab hlt
    set qa : ℕ := a.val / 3 ^ (d + j_step - 1)
    set qb : ℕ := b.val / 3 ^ (d + j_step - 1)
    have haq : qa < 3 := hq_lt a
    have hbq : qb < 3 := hq_lt b
    have hba : (b.val : ℝ) - (a.val : ℝ) =
        ((qb - qa : ℕ) : ℝ) * ((3 ^ (d + j_step - 1) : ℕ) : ℝ) := by
      have d1 : (a.val : ℝ) = ((3 ^ (d + j_step - 1) : ℕ) : ℝ) * (qa : ℝ) +
          ((a.val % 3 ^ (d + j_step - 1) : ℕ) : ℝ) := by exact_mod_cast (Nat.div_add_mod a.val _).symm
      have d2 : (b.val : ℝ) = ((3 ^ (d + j_step - 1) : ℕ) : ℝ) * (qb : ℝ) +
          ((b.val % 3 ^ (d + j_step - 1) : ℕ) : ℝ) := by exact_mod_cast (Nat.div_add_mod b.val _).symm
      rw [hab] at d1; rw [Nat.cast_sub hlt.le]; linarith
    have h3step : ((3 ^ (d + j_step) : ℕ) : ℝ) = 3 * ((3 ^ (d + j_step - 1) : ℕ) : ℝ) := by exact_mod_cast hpow_step
    have h3m_pos : (0 : ℝ) < ((3 ^ (d + j_step - 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    have hsub : ((b.val : ℝ) / ((3 ^ (d + j_step) : ℕ) : ℝ)) - ((a.val : ℝ) / ((3 ^ (d + j_step) : ℕ) : ℝ)) =
        ((qb - qa : ℕ) : ℝ) / 3 := by
      rw [← sub_div, hba, h3step]; field_simp [h3m_pos.ne']
    rw [hsub]
    have hlt' : qa < qb := hlt
    have hcases : qb - qa = 1 ∨ qb - qa = 2 := by
      have h1 : 1 ≤ qb - qa := Nat.sub_pos_of_lt hlt'
      have h2 : qb - qa ≤ 2 := by exact Nat.sub_le_of_le_add (by linarith)
      interval_cases (qb - qa) <;> simp
    rcases hcases with h1' | h2'
    · left; rw [h1']; norm_num
    · right; rw [h2']; norm_num
  rcases lt_or_gt_of_ne hq_ne with hlt | hgt
  · exact dyadic_third_shift_disjoint hR_lt h1 h2 (hdiff_third y₁ y₂ hmod hlt)
  · exact dyadic_third_shift_disjoint hR_lt h2 h1 (hdiff_third y₂ y₁ hmod.symm hgt)

/-- **Master Product-Wave Amplification Engine (Unified for `K_2` and `K_3^{Syr}`, All `p > 1`, All `k ≥ 1`)**:
Given ANY finite-level seed `u : Fin (3^s) → ℝ` with `γ * ‖u‖_p < ‖K^k u‖_p`, there exist fixed
multi-scale wave parameters `(M₀, L, T, V, δ₀, c₀, C₁)` such that for EVERY `δ ∈ (0, δ₀]` and ALL
sufficiently large scales `d ≥ D₀(δ)`, `f = prodWave s d u (dyadWave p M₀ L T δ)` and its single-shell
projection `g = projVrAt d _ f ∈ V_d` BOTH amplify by `> γ`, satisfy the exact `c_p` coset identity,
and enjoy `‖f‖_p^p ≥ c₀ δ` alongside `𝔼[|f|] ≤ C₁ δ`! -/
theorem wall1_dyadWave_product_amplification (spec : Wall1OpSpec)
    {p : ℝ} (hp : 1 < p) {k : ℕ} (hk : 1 ≤ k)
    {s : ℕ} (u : Fin (3 ^ s) → ℝ) (hu : 0 < lpNorm p u)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ * lpNorm p u < lpNorm p (wall1Iter spec k u)) :
    ∃ M₀ L T V : ℕ, ∃ δ₀ C₁ c₀ : ℝ,
      1 ≤ M₀ ∧ 1 ≤ L ∧ 1 ≤ T ∧ 0 < δ₀ ∧
      δ₀ < 1 / (12 * (2 : ℝ) ^ (M₀ + L + 2 * k * V)) ∧
      0 < c₀ ∧ 0 < C₁ ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∃ D₀ : ℕ, ∀ d : ℕ, D₀ ≤ d →
          ∃ (hd2 : 2 ≤ d), s ≤ d ∧
            let f := prodWave s d u (dyadWave p M₀ L T δ)
            let g := projVrAt d (by omega) f
            0 < lpNorm p f ∧
            0 < lpNorm p g ∧
            c₀ * δ ≤ lpMeanPow p f ∧
            taoHaarAvg (fun y => |f y|) ≤ C₁ * δ ∧
            lpMeanPow p g = (((2 : ℝ) / 3) ^ p + 2 * ((1 : ℝ) / 3) ^ p) * lpMeanPow p f ∧
            γ * lpNorm p f < lpNorm p (wall1Iter spec k f) ∧
            γ * lpNorm p g < lpNorm p (wall1Iter spec k g) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := hp.le
  have hcp_pos : 0 < ((2 : ℝ) / 3) ^ p + 2 * ((1 : ℝ) / 3) ^ p := by positivity
  have hcp_pow_pos : 0 < (((2 : ℝ) / 3) ^ p + 2 * ((1 : ℝ) / 3) ^ p) ^ (1 / p) := by positivity
  -- Step 1: Choose spectral margin `Δ := (‖K^k u‖_p - γ ‖u‖_p) > 0` and truncation level `V`:
  let U : ℝ := lpNorm p u
  let Ku : ℝ := lpNorm p (wall1Iter spec k u)
  let Δ : ℝ := Ku - γ * U
  have hΔ : 0 < Δ := sub_pos.mpr hγ
  have hKu_pos : 0 < Ku := lt_trans (mul_pos hγ0 hu) hγ
  -- Choose `V` large enough that `6^k * 4^(-V) < min(Δ / (8 U), Δ * c_p^(1/p) / (16 U))`:
  let ε_V : ℝ := min (Δ / (8 * U)) (Δ * (((2 : ℝ) / 3) ^ p + 2 * ((1 : ℝ) / 3) ^ p) ^ (1 / p) / (16 * U))
  have hεV_pos : 0 < ε_V := lt_min (by positivity) (by positivity)
  have h6k_pos : (0 : ℝ) < (6 : ℝ) ^ k := by positivity
  obtain ⟨V, hV⟩ : ∃ V : ℕ, (6 : ℝ) ^ k * (1 / 4 : ℝ) ^ V < ε_V := by
    obtain ⟨V, hV⟩ := exists_pow_lt_of_lt_one (div_pos hεV_pos h6k_pos) (by norm_num : (1 / 4 : ℝ) < 1)
    exact ⟨V, by rwa [lt_div_iff₀' h6k_pos] at hV⟩
  have hV_a : (6 : ℝ) ^ k * (1 / 4 : ℝ) ^ V * U < Δ / 8 := by
    have h1 : (6 : ℝ) ^ k * (1 / 4 : ℝ) ^ V < Δ / (8 * U) := lt_of_lt_of_le hV (min_le_left _ _)
    have hU : 0 < U := hu
    have h2 := (lt_div_iff₀ (show 0 < 8 * U by positivity)).mp h1
    linarith only [h2]
  have hV_b : 2 * (6 : ℝ) ^ k * (1 / 4 : ℝ) ^ V <
      Δ * (((2 : ℝ) / 3) ^ p + 2 * ((1 : ℝ) / 3) ^ p) ^ (1 / p) / (8 * U) := by
    have h1 : (6 : ℝ) ^ k * (1 / 4 : ℝ) ^ V <
        Δ * (((2 : ℝ) / 3) ^ p + 2 * ((1 : ℝ) / 3) ^ p) ^ (1 / p) / (16 * U) :=
      lt_of_lt_of_le hV (min_le_right _ _)
    have hrew : 2 * (Δ * (((2 : ℝ) / 3) ^ p + 2 * ((1 : ℝ) / 3) ^ p) ^ (1 / p) / (16 * U)) =
        Δ * (((2 : ℝ) / 3) ^ p + 2 * ((1 : ℝ) / 3) ^ p) ^ (1 / p) / (8 * U) := by ring
    linarith only [h1, hrew]
  -- Truncated norm `K_V u := ‖K_{≤V}^k u‖_p ≥ Ku - Δ/8 > γ U + 7Δ/8`:
  let KVu : ℝ := lpNorm p (wall1TruncIter spec V k u)
  have hKVu_ge : Ku - Δ / 8 < KVu := by
    have htri := lpNorm_reverse_triangle hp1 (wall1Iter spec k u) (wall1TruncIter spec V k u)
    have herr := lpNorm_wall1Iter_sub_truncIter_le spec V k hp1 u
    linarith only [htri, herr, hV_a]
  have hKVu_pos : 0 < KVu := by
    have hγU : 0 < γ * U := mul_pos hγ0 hu
    have hKu_eq : Ku = γ * U + Δ := by dsimp only [Δ]; ring
    linarith only [hKVu_ge, hγU, hKu_eq, hΔ]
  -- Step 2: Choose `M₀ := 1`, and `L = T` large enough so `(((L+1-2kV)(T-2kV)) / ((L+1)T))^(1/p) * KVu > γ U + Δ/2`:
  let ρ : ℝ := (γ * U + 5 * Δ / 8) / KVu
  have hρ_pos : 0 < ρ := div_pos (by have hγU : 0 < γ * U := mul_pos hγ0 hu; linarith only [hγU, hΔ]) hKVu_pos
  have hρ_lt1 : ρ < 1 := by
    rw [div_lt_one hKVu_pos]
    have hKu_eq : Ku = γ * U + Δ := by dsimp only [Δ]; ring
    linarith only [hKVu_ge, hKu_eq, hΔ]
  have hρp_lt1 : ρ ^ p < 1 := Real.rpow_lt_one hρ_pos.le hρ_lt1 hp0
  let θ_t : ℝ := (1 + ρ ^ p) / 2
  have hθ_lt1 : θ_t < 1 := by dsimp only [θ_t]; linarith only [hρp_lt1]
  have hθ_gt : ρ ^ p < θ_t := by dsimp only [θ_t]; linarith only [hρp_lt1]
  obtain ⟨N_s, hNs⟩ := exists_nat_gt ((4 * ((k * V : ℕ) : ℝ) + 1) / (1 - θ_t))
  let L : ℕ := max N_s (2 * k * V + 1)
  let T : ℕ := L + 1
  let M₀ : ℕ := 1
  have hL_ge : 2 * k * V ≤ L := by omega
  have hT_ge : 2 * k * V ≤ T := by omega
  have hL1 : 1 ≤ L := by omega
  have hT1 : 1 ≤ T := by omega
  have hratio_gt : θ_t < (((L + 1 - 2 * k * V : ℕ) : ℝ) * ((T - 2 * k * V : ℕ) : ℝ)) /
      (((L + 1 : ℕ) : ℝ) * (T : ℝ)) := by
    have hTpos : (0 : ℝ) < (T : ℝ) := by positivity
    have hT_gt : (4 * ((k * V : ℕ) : ℝ) + 1) / (1 - θ_t) < (T : ℝ) := by
      have h1 : (N_s : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_max_left N_s (2 * k * V + 1)
      have h2 : (L : ℝ) < (T : ℝ) := by exact_mod_cast Nat.lt_succ_self L
      linarith only [hNs, h1, h2]
    have h1m : 0 < 1 - θ_t := by linarith only [hθ_lt1]
    have h4kV : 4 * ((k * V : ℕ) : ℝ) + 1 < (1 - θ_t) * (T : ℝ) := (div_lt_iff₀' h1m).mp hT_gt
    have hnum_eq : ((L + 1 - 2 * k * V : ℕ) : ℝ) * ((T - 2 * k * V : ℕ) : ℝ) =
        ((T : ℝ) - 2 * ((k * V : ℕ) : ℝ)) ^ 2 := by
      have h1 : L + 1 = T := rfl
      rw [h1, Nat.cast_sub hT_ge]; push_cast; ring
    rw [hnum_eq, show ((L + 1 : ℕ) : ℝ) = (T : ℝ) from rfl, lt_div_iff₀ (by positivity)]
    have hmul : (4 * ((k * V : ℕ) : ℝ) + 1) * (T : ℝ) < (1 - θ_t) * (T : ℝ) * (T : ℝ) :=
      mul_lt_mul_of_pos_right h4kV hTpos
    have hsq : ((T : ℝ) - 2 * ((k * V : ℕ) : ℝ)) ^ 2 =
        (T : ℝ) * (T : ℝ) - 4 * ((k * V : ℕ) : ℝ) * (T : ℝ) + (2 * ((k * V : ℕ) : ℝ)) ^ 2 := by ring
    have hnn : 0 ≤ (2 * ((k * V : ℕ) : ℝ)) ^ 2 := by positivity
    have hrew : (1 - θ_t) * (T : ℝ) * (T : ℝ) = (T : ℝ) * (T : ℝ) - θ_t * ((T : ℝ) * (T : ℝ)) := by ring
    have hrew2 : (4 * ((k * V : ℕ) : ℝ) + 1) * (T : ℝ) = 4 * ((k * V : ℕ) : ℝ) * (T : ℝ) + (T : ℝ) := by ring
    linarith only [hmul, hsq, hnn, hrew, hrew2, hTpos]
  -- Step 3: Set `δ₀ := 1 / (24 * 2^(M₀ + L + 2*k*V))`, `c₀ := (1/8) * (L+1) * T * lpMeanPow p u`, `C₁`:
  let δ₀ : ℝ := 1 / (24 * (2 : ℝ) ^ (M₀ + L + 2 * k * V))
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hδ₀_lt : δ₀ < 1 / (12 * (2 : ℝ) ^ (M₀ + L + 2 * k * V)) := by
    dsimp only [δ₀]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith [show (0 : ℝ) < (2 : ℝ) ^ (M₀ + L + 2 * k * V) by positivity]
  have hlpU_pos : 0 < lpMeanPow p u := by
    by_contra hle; push Not at hle
    have h0 : lpMeanPow p u = 0 := le_antisymm hle (lpMeanPow_nonneg p u)
    have : lpNorm p u = 0 := by unfold lpNorm; rw [h0, Real.zero_rpow (by positivity)]
    linarith
  let c₀ : ℝ := (1 / 8 : ℝ) * ((L + 1 : ℕ) : ℝ) * (T : ℝ) * lpMeanPow p u
  have hc₀_pos : 0 < c₀ := by positivity
  let C₁ : ℝ := taoHaarAvg (fun r => |u r|) * ((2 : ℝ) ^ ((T : ℝ) / p) * ((L + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (M₀ + L)) + 1
  have hC₁_pos : 0 < C₁ := by
    have : 0 ≤ taoHaarAvg (fun r => |u r|) := by
      unfold taoHaarAvg; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    positivity
  refine ⟨M₀, L, T, V, δ₀, C₁, c₀, le_rfl, hL1, hT1, hδ₀_pos, hδ₀_lt, hc₀_pos, hC₁_pos, ?_⟩
  -- Step 4: For ANY `δ ∈ (0, δ₀]`, choose `D₀` large enough so all `O(3^(-d))` errors are tiny!
  intro δ hδ_pos hδ_le
  have hδ_lt6 : δ < 1 / (6 * (2 : ℝ) ^ (M₀ + L)) := by
    have hpow_le : (2 : ℝ) ^ (M₀ + L) ≤ (2 : ℝ) ^ (M₀ + L + 2 * k * V) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc δ ≤ δ₀ := hδ_le
      _ < 1 / (12 * (2 : ℝ) ^ (M₀ + L + 2 * k * V)) := hδ₀_lt
      _ < 1 / (6 * (2 : ℝ) ^ (M₀ + L)) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          linarith [show (0 : ℝ) < (2 : ℝ) ^ (M₀ + L) by positivity]
  have hδ_lt12 : δ < 1 / (12 * (2 : ℝ) ^ (M₀ + L + 2 * k * V)) := lt_of_le_of_lt hδ_le hδ₀_lt
  let E : ℝ := dyadErrSum M₀ (M₀ + L) T
  have hE_nn : 0 ≤ E := dyadErrSum_nonneg M₀ (M₀ + L) T
  let C_b : ℝ := iterBufConst spec V k
  have hCb_nn : 0 ≤ C_b := iterBufConst_nonneg spec V k
  let A_main : ℝ := (δ / 4) * ((L + 1 : ℕ) : ℝ) * (T : ℝ)
  let B_main : ℝ := (δ / 4) * ((L + 1 - 2 * k * V : ℕ) : ℝ) * ((T - 2 * k * V : ℕ) : ℝ)
  have hA_pos : 0 < A_main := by positivity
  have hB_gt : θ_t * A_main < B_main := by
    have h := (lt_div_iff₀ (show (0 : ℝ) < ((L + 1 : ℕ) : ℝ) * (T : ℝ) by positivity)).mp hratio_gt
    dsimp only [A_main, B_main]
    have := mul_lt_mul_of_pos_left h (show 0 < δ / 4 by positivity)
    linarith
  -- Choose `ε_err > 0` small enough so `(B_main - ε_err) / (A_main + ε_err) > ρ^p` AND `ε_err < A_main / 2`:
  have hmargin : 0 < B_main - ρ ^ p * A_main := by
    have : ρ ^ p * A_main < θ_t * A_main := mul_lt_mul_of_pos_right hθ_gt hA_pos
    linarith
  let ε_err : ℝ := min (A_main / 2) ((B_main - ρ ^ p * A_main) / (2 * (1 + ρ ^ p)))
  have hε_err_pos : 0 < ε_err := lt_min (by positivity) (div_pos hmargin (by positivity))
  -- Collect a single threshold `M_big` so `3^d > M_big` simultaneously satisfies ALL 5 `3^(-d)` requirements!
  let C_L1_err : ℝ := taoHaarAvg (fun r => |u r|) * ((2 : ℝ) ^ ((T : ℝ) / p) * ((L + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (M₀ + L) * (T : ℝ))
  have hCL1_nn : 0 ≤ C_L1_err := by
    have : 0 ≤ taoHaarAvg (fun r => |u r|) := by
      unfold taoHaarAvg; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    positivity
  let M_big : ℝ := max (max
    (2 * C_b / (δ / (2 : ℝ) ^ T))
    (12 * (2 : ℝ) ^ (M₀ + L + 2 * k * V) * specShiftBound spec))
    (max
      (((3 ^ s : ℕ) : ℝ) * (E * (2 * C_b + 1) + 1) / ε_err)
      (((3 ^ s : ℕ) : ℝ) * (C_L1_err + 1) / δ))
  obtain ⟨D₁, hD₁⟩ : ∃ D₁ : ℕ, M_big < ((3 ^ D₁ : ℕ) : ℝ) := by
    obtain ⟨D₁, hD₁⟩ := exists_nat_gt M_big
    refine ⟨D₁, lt_of_lt_of_le hD₁ ?_⟩
    exact_mod_cast (Nat.lt_pow_self (by decide : 1 < 3) (n := D₁)).le
  refine ⟨max (max D₁ s) 2, fun d hd => ?_⟩
  have hd2 : 2 ≤ d := le_trans (le_max_right _ _) hd
  have hd1 : 1 ≤ d := by omega
  have hsd : s ≤ d := le_trans (le_trans (le_max_right D₁ s) (le_max_left _ _)) hd
  have hdD1 : D₁ ≤ d := le_trans (le_trans (le_max_left D₁ s) (le_max_left _ _)) hd
  refine ⟨hd2, hsd, ?_⟩
  have h3d_gt : M_big < ((3 ^ d : ℕ) : ℝ) :=
    lt_of_lt_of_le hD₁ (by exact_mod_cast Nat.pow_le_pow_right (by decide) hdD1)
  have h3d_pos : (0 : ℝ) < ((3 ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have h3s_pos : (0 : ℝ) < ((3 ^ s : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have h3ds_pos : (0 : ℝ) < ((3 ^ (d - s) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have h3d_eq : ((3 ^ d : ℕ) : ℝ) = ((3 ^ s : ℕ) : ℝ) * ((3 ^ (d - s) : ℕ) : ℝ) := by
    exact_mod_cast (show 3 ^ d = 3 ^ s * 3 ^ (d - s) by rw [← pow_add, Nat.add_sub_of_le hsd])
  -- Check the 4 threshold consequences:
  have hbuf : 2 * iterBuf spec V k d ≤ δ / (2 : ℝ) ^ T := by
    rw [iterBuf_eq_div]
    have h1 : 2 * C_b / (δ / (2 : ℝ) ^ T) < ((3 ^ d : ℕ) : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) h3d_gt
    have h2 : 2 * C_b < (δ / (2 : ℝ) ^ T) * ((3 ^ d : ℕ) : ℝ) := (div_lt_iff₀' (by positivity)).mp h1
    rw [show 2 * (C_b / ((3 ^ d : ℕ) : ℝ)) = (2 * C_b) / ((3 ^ d : ℕ) : ℝ) by ring, div_le_iff₀ h3d_pos]
    exact h2.le
  have hshift_small : specShiftBound spec / ((3 ^ d : ℕ) : ℝ) < 1 / (12 * (2 : ℝ) ^ (M₀ + L + 2 * k * V)) := by
    have h1 : 12 * (2 : ℝ) ^ (M₀ + L + 2 * k * V) * specShiftBound spec < ((3 ^ d : ℕ) : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) h3d_gt
    rw [div_lt_div_iff₀ h3d_pos (by positivity)]; linarith only [h1]
  have herr_small : E * (2 * iterBuf spec V k d + 1 / ((3 ^ (d - s) : ℕ) : ℝ)) < ε_err := by
    have h1 : ((3 ^ s : ℕ) : ℝ) * (E * (2 * C_b + 1) + 1) / ε_err < ((3 ^ d : ℕ) : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) h3d_gt
    have h2 : ((3 ^ s : ℕ) : ℝ) * (E * (2 * C_b + 1) + 1) < ((3 ^ s : ℕ) : ℝ) * (ε_err * ((3 ^ (d - s) : ℕ) : ℝ)) := by
      have h2a : ((3 ^ s : ℕ) : ℝ) * (E * (2 * C_b + 1) + 1) < ε_err * ((3 ^ d : ℕ) : ℝ) :=
        (div_lt_iff₀' hε_err_pos).mp h1
      rw [h3d_eq] at h2a; linarith only [h2a]
    have h3 : E * (2 * C_b + 1) < ε_err * ((3 ^ (d - s) : ℕ) : ℝ) := by
      have h3a := lt_of_mul_lt_mul_left h2 h3s_pos.le
      linarith only [h3a]
    rw [iterBuf_eq_div]
    calc E * (2 * (C_b / ((3 ^ d : ℕ) : ℝ)) + 1 / ((3 ^ (d - s) : ℕ) : ℝ))
        ≤ E * (2 * (C_b / ((3 ^ (d - s) : ℕ) : ℝ)) + 1 / ((3 ^ (d - s) : ℕ) : ℝ)) := by
          gcongr; exact Nat.sub_le d s
      _ = E * (2 * C_b + 1) / ((3 ^ (d - s) : ℕ) : ℝ) := by ring
      _ < ε_err := (div_lt_iff₀ h3ds_pos).mpr h3
  have hE_div_small : E / ((3 ^ (d - s) : ℕ) : ℝ) < ε_err := by
    have hnn : 0 ≤ E * (2 * iterBuf spec V k d) := mul_nonneg hE_nn (by have := iterBuf_nonneg spec V k d; positivity)
    have hrew : E * (2 * iterBuf spec V k d + 1 / ((3 ^ (d - s) : ℕ) : ℝ)) =
        E * (2 * iterBuf spec V k d) + E / ((3 ^ (d - s) : ℕ) : ℝ) := by ring
    linarith only [herr_small, hnn, hrew]
  have hL1_small : C_L1_err / ((3 ^ (d - s) : ℕ) : ℝ) ≤ δ := by
    have h1 : ((3 ^ s : ℕ) : ℝ) * (C_L1_err + 1) / δ < ((3 ^ d : ℕ) : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) h3d_gt
    have h2 : ((3 ^ s : ℕ) : ℝ) * (C_L1_err + 1) < ((3 ^ s : ℕ) : ℝ) * (δ * ((3 ^ (d - s) : ℕ) : ℝ)) := by
      have h2a : ((3 ^ s : ℕ) : ℝ) * (C_L1_err + 1) < δ * ((3 ^ d : ℕ) : ℝ) := (div_lt_iff₀' hδ_pos).mp h1
      rw [h3d_eq] at h2a; linarith only [h2a]
    have h3 := lt_of_mul_lt_mul_left h2 h3s_pos.le
    rw [div_le_iff₀ h3ds_pos]; linarith only [h3]
  -- Now establish all 7 conclusions for `f` and `g = projVrAt d hd1 f`!
  intro f g
  have hf_bds := prodWave_lpMeanPow_bounds (T := T) hp0 hsd (le_rfl : 1 ≤ M₀) hδ_pos hδ_lt6 u
  have hf_lo : c₀ * δ ≤ lpMeanPow p f := by
    have h1 : A_main / 2 ≤ A_main - E / ((3 ^ (d - s) : ℕ) : ℝ) := by
      have hε_a : ε_err ≤ A_main / 2 := min_le_left _ _
      linarith only [hE_div_small, hε_a]
    have h2 : lpMeanPow p u * (A_main / 2) = c₀ * δ := by dsimp only [A_main, c₀]; ring
    exact le_trans (by rw [← h2]; exact mul_le_mul_of_nonneg_left h1 hlpU_pos.le) hf_bds.1
  have hf_hi : lpMeanPow p f ≤ lpMeanPow p u * (A_main + ε_err) := by
    have h1 : A_main + E / ((3 ^ (d - s) : ℕ) : ℝ) ≤ A_main + ε_err := by linarith only [hE_div_small]
    exact le_trans hf_bds.2 (mul_le_mul_of_nonneg_left h1 hlpU_pos.le)
  have hf_pos : 0 < lpNorm p f := by
    unfold lpNorm; exact Real.rpow_pos_of_pos (lt_of_lt_of_le (mul_pos hc₀_pos hδ_pos) hf_lo) _
  -- Exact `c_p` identity for `f` AND for `wall1TruncIter spec V k f` via `wall1TruncIter_atMostOnePerCoset`:
  have hg_cp : lpMeanPow p g = (((2 : ℝ) / 3) ^ p + 2 * ((1 : ℝ) / 3) ^ p) * lpMeanPow p f :=
    lpMeanPow_projVrAt_of_atMostOnePerCoset hd1 hp0 f
      (wall1TruncIter_atMostOnePerCoset spec hd1 (Nat.zero_le k) hδ_pos hδ_lt12 hshift_small u)
  have hg_norm : lpNorm p g = (((2 : ℝ) / 3) ^ p + 2 * ((1 : ℝ) / 3) ^ p) ^ (1 / p) * lpNorm p f := by
    unfold lpNorm; rw [hg_cp, Real.mul_rpow hcp_pos.le (lpMeanPow_nonneg p f)]
  have hg_pos : 0 < lpNorm p g := by rw [hg_norm]; exact mul_pos hcp_pow_pos hf_pos
  have hKg_cp : lpMeanPow p (projVrAt (d + k) (by omega) (wall1TruncIter spec V k f)) =
      (((2 : ℝ) / 3) ^ p + 2 * ((1 : ℝ) / 3) ^ p) * lpMeanPow p (wall1TruncIter spec V k f) :=
    lpMeanPow_projVrAt_of_atMostOnePerCoset (by omega) hp0 (wall1TruncIter spec V k f)
      (wall1TruncIter_atMostOnePerCoset spec hd1 le_rfl hδ_pos hδ_lt12 hshift_small u)
  have hKg_norm : lpNorm p (projVrAt (d + k) (by omega) (wall1TruncIter spec V k f)) =
      (((2 : ℝ) / 3) ^ p + 2 * ((1 : ℝ) / 3) ^ p) ^ (1 / p) * lpNorm p (wall1TruncIter spec V k f) := by
    unfold lpNorm; rw [hKg_cp, Real.mul_rpow hcp_pos.le (lpMeanPow_nonneg p _)]
  -- Truncated amplification bound `‖K_{≤V}^k f‖_p ≥ (γ + 5 Δ / (8 U)) * ‖f‖_p`:
  have htrunc_amp : (γ + 5 * Δ / (8 * U)) * lpNorm p f ≤ lpNorm p (wall1TruncIter spec V k f) := by
    have hlow := wall1TruncIter_prodWave_lpMeanPow_lower spec hp0 hsd (le_rfl : 1 ≤ M₀) hL_ge
      hδ_pos hδ_lt6 hbuf u
    have hε_b : ε_err ≤ (B_main - ρ ^ p * A_main) / (2 * (1 + ρ ^ p)) := min_le_right _ _
    have h1ρ : 0 < 1 + ρ ^ p := by positivity
    have hB_ge : ρ ^ p * (A_main + ε_err) ≤ B_main - ε_err := by
      have hmul : (2 * (1 + ρ ^ p)) * ε_err ≤ B_main - ρ ^ p * A_main := (le_div_iff₀' (by positivity)).mp hε_b
      have hrew : (2 * (1 + ρ ^ p)) * ε_err = 2 * ε_err + 2 * (ρ ^ p * ε_err) := by ring
      have hrew2 : ρ ^ p * (A_main + ε_err) = ρ ^ p * A_main + ρ ^ p * ε_err := by ring
      have hnn : 0 ≤ ρ ^ p * ε_err := by positivity
      linarith only [hmul, hrew, hrew2, hnn, hε_err_pos]
    have hKVu_pow : lpMeanPow p (wall1TruncIter spec V k u) = KVu ^ p := by
      dsimp only [KVu]; unfold lpNorm
      rw [← Real.rpow_mul (lpMeanPow_nonneg p _), one_div_mul_cancel hp0.ne', Real.rpow_one]
    have hU_pow : lpMeanPow p u = U ^ p := by
      dsimp only [U]; unfold lpNorm
      rw [← Real.rpow_mul (lpMeanPow_nonneg p _), one_div_mul_cancel hp0.ne', Real.rpow_one]
    have hU_pos : 0 < U := hu
    have hcoef_nn : 0 ≤ γ + 5 * Δ / (8 * U) := by positivity
    have hcoef_eq : (γ + 5 * Δ / (8 * U)) * U = KVu * ρ := by
      dsimp only [ρ]; field_simp [hU_pos.ne', hKVu_pos.ne']
    have hpow_ge : ((γ + 5 * Δ / (8 * U)) ^ p) * lpMeanPow p f ≤ lpMeanPow p (wall1TruncIter spec V k f) := by
      have h1 : (γ + 5 * Δ / (8 * U)) ^ p * lpMeanPow p u = lpMeanPow p (wall1TruncIter spec V k u) * ρ ^ p := by
        rw [hU_pow, hKVu_pow, ← Real.mul_rpow hcoef_nn hU_pos.le,
          ← Real.mul_rpow hKVu_pos.le hρ_pos.le, hcoef_eq]
      have h2 : lpMeanPow p (wall1TruncIter spec V k u) * (B_main - ε_err) ≤ lpMeanPow p (wall1TruncIter spec V k f) := by
        have hsub_le : B_main - ε_err ≤ B_main - E * (2 * iterBuf spec V k d + 1 / ((3 ^ (d - s) : ℕ) : ℝ)) := by
          linarith only [herr_small]
        exact le_trans (mul_le_mul_of_nonneg_left hsub_le (lpMeanPow_nonneg p _)) hlow
      calc (γ + 5 * Δ / (8 * U)) ^ p * lpMeanPow p f
          ≤ (γ + 5 * Δ / (8 * U)) ^ p * (lpMeanPow p u * (A_main + ε_err)) :=
            mul_le_mul_of_nonneg_left hf_hi (by positivity)
        _ = ((γ + 5 * Δ / (8 * U)) ^ p * lpMeanPow p u) * (A_main + ε_err) := by ring
        _ = (lpMeanPow p (wall1TruncIter spec V k u) * ρ ^ p) * (A_main + ε_err) := by rw [h1]
        _ = lpMeanPow p (wall1TruncIter spec V k u) * (ρ ^ p * (A_main + ε_err)) := by ring
        _ ≤ lpMeanPow p (wall1TruncIter spec V k u) * (B_main - ε_err) :=
            mul_le_mul_of_nonneg_left hB_ge (lpMeanPow_nonneg p _)
        _ ≤ lpMeanPow p (wall1TruncIter spec V k f) := h2
    have hr := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hcoef_nn p) (lpMeanPow_nonneg p f))
      hpow_ge (by positivity : (0 : ℝ) ≤ 1 / p)
    rw [Real.mul_rpow (Real.rpow_nonneg hcoef_nn p) (lpMeanPow_nonneg p f),
      ← Real.rpow_mul hcoef_nn, mul_one_div_cancel hp0.ne', Real.rpow_one] at hr
    exact hr
  -- Exact amplification for `f`:
  have hf_amp : γ * lpNorm p f < lpNorm p (wall1Iter spec k f) := by
    have htri := lpNorm_reverse_triangle hp1 (wall1TruncIter spec V k f) (wall1Iter spec k f)
    have hsymm : lpNorm p (fun y => wall1TruncIter spec V k f y - wall1Iter spec k f y) =
        lpNorm p (fun y => wall1Iter spec k f y - wall1TruncIter spec V k f y) := by
      unfold lpNorm lpMeanPow taoHaarAvg; congr 2; refine Finset.sum_congr rfl fun y _ => by dsimp only; rw [abs_sub_comm]
    rw [hsymm] at htri
    have herr := lpNorm_wall1Iter_sub_truncIter_le spec V k hp1 f
    have hV_rate : (6 : ℝ) ^ k * (1 / 4 : ℝ) ^ V < Δ / (8 * U) := lt_of_lt_of_le hV (min_le_left _ _)
    have hmargin_f : (6 : ℝ) ^ k * (1 / 4 : ℝ) ^ V * lpNorm p f < (Δ / (8 * U)) * lpNorm p f :=
      mul_lt_mul_of_pos_right hV_rate hf_pos
    have hU_pos : 0 < U := hu
    have hpos_m : 0 < (Δ / (2 * U)) * lpNorm p f := by positivity
    have hrew : (γ + 5 * Δ / (8 * U)) * lpNorm p f - (Δ / (8 * U)) * lpNorm p f =
        γ * lpNorm p f + (Δ / (2 * U)) * lpNorm p f := by ring
    linarith only [htri, herr, htrunc_amp, hmargin_f, hpos_m, hrew]
  -- Exact amplification for `g = projVrAt d hd1 f`:
  have hg_amp : γ * lpNorm p g < lpNorm p (wall1Iter spec k g) := by
    have hcomm : wall1Iter spec k g = projVrAt (d + k) (by omega) (wall1Iter spec k f) :=
      wall1Iter_projVrAt spec k hd2 f
    rw [hcomm]
    have htri := lpNorm_reverse_triangle hp1
      (projVrAt (d + k) (by omega) (wall1TruncIter spec V k f))
      (projVrAt (d + k) (by omega) (wall1Iter spec k f))
    have hsymm : lpNorm p (fun y => projVrAt (d + k) (by omega) (wall1TruncIter spec V k f) y -
        projVrAt (d + k) (by omega) (wall1Iter spec k f) y) =
        lpNorm p (fun y => projVrAt (d + k) (by omega) (wall1Iter spec k f) y -
        projVrAt (d + k) (by omega) (wall1TruncIter spec V k f) y) := by
      unfold lpNorm lpMeanPow taoHaarAvg; congr 2; refine Finset.sum_congr rfl fun y _ => by dsimp only; rw [abs_sub_comm]
    rw [hsymm] at htri
    have hproj_sub : (fun y => projVrAt (d + k) (by omega) (wall1Iter spec k f) y -
        projVrAt (d + k) (by omega) (wall1TruncIter spec V k f) y) =
        projVrAt (d + k) (by omega) (fun y => wall1Iter spec k f y - wall1TruncIter spec V k f y) := by
      ext y; unfold projVrAt projPrev
      simp only [Finset.sum_sub_distrib]; ring
    have herr_g : lpNorm p (fun y => projVrAt (d + k) (by omega) (wall1Iter spec k f) y -
        projVrAt (d + k) (by omega) (wall1TruncIter spec V k f) y) ≤
        2 * (6 : ℝ) ^ k * (1 / 4 : ℝ) ^ V * lpNorm p f := by
      rw [hproj_sub]
      calc lpNorm p (projVrAt (d + k) (by omega) (fun y => wall1Iter spec k f y - wall1TruncIter spec V k f y))
          ≤ 2 * lpNorm p (fun y => wall1Iter spec k f y - wall1TruncIter spec V k f y) :=
            lpNorm_projVrAt_le (by omega) hp1 _
        _ ≤ 2 * ((6 : ℝ) ^ k * (1 / 4 : ℝ) ^ V * lpNorm p f) :=
            mul_le_mul_of_nonneg_left (lpNorm_wall1Iter_sub_truncIter_le spec V k hp1 f) (by norm_num)
        _ = 2 * (6 : ℝ) ^ k * (1 / 4 : ℝ) ^ V * lpNorm p f := by ring
    have htrunc_g : (γ + 5 * Δ / (8 * U)) * lpNorm p g ≤
        lpNorm p (projVrAt (d + k) (by omega) (wall1TruncIter spec V k f)) := by
      rw [hKg_norm, hg_norm]
      have h1 := mul_le_mul_of_nonneg_left htrunc_amp hcp_pow_pos.le
      have hrew : (((2 : ℝ) / 3) ^ p + 2 * ((1 : ℝ) / 3) ^ p) ^ (1 / p) * ((γ + 5 * Δ / (8 * U)) * lpNorm p f) =
          (γ + 5 * Δ / (8 * U)) * ((((2 : ℝ) / 3) ^ p + 2 * ((1 : ℝ) / 3) ^ p) ^ (1 / p) * lpNorm p f) := by ring
      linarith only [h1, hrew]
    have herr_lt : 2 * (6 : ℝ) ^ k * (1 / 4 : ℝ) ^ V * lpNorm p f < (Δ / (8 * U)) * lpNorm p g := by
      rw [hg_norm]
      have h1 := mul_lt_mul_of_pos_right hV_b hf_pos
      have hrew : Δ * (((2 : ℝ) / 3) ^ p + 2 * ((1 : ℝ) / 3) ^ p) ^ (1 / p) / (8 * U) * lpNorm p f =
          Δ / (8 * U) * ((((2 : ℝ) / 3) ^ p + 2 * ((1 : ℝ) / 3) ^ p) ^ (1 / p) * lpNorm p f) := by ring
      linarith only [h1, hrew]
    have hU_pos : 0 < U := hu
    have hpos_m : 0 < (Δ / (2 * U)) * lpNorm p g := by positivity
    have hrew : (γ + 5 * Δ / (8 * U)) * lpNorm p g - (Δ / (8 * U)) * lpNorm p g =
        γ * lpNorm p g + (Δ / (2 * U)) * lpNorm p g := by ring
    linarith only [htri, herr_g, htrunc_g, herr_lt, hpos_m, hrew]
  -- Uniform `L^1` bound `𝔼[|f|] ≤ C₁ * δ`:
  have hf_L1 : taoHaarAvg (fun y => |f y|) ≤ C₁ * δ := by
    have hL1 := prodWave_L1_bound (T := T) hp0 hsd (le_rfl : 1 ≤ M₀) hδ_pos hδ_lt6 u
    have hrew : taoHaarAvg (fun r => |u r|) *
        ((2 : ℝ) ^ ((T : ℝ) / p) * ((L + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (M₀ + L) * δ +
          ((2 : ℝ) ^ ((T : ℝ) / p) * ((L + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (M₀ + L) * (T : ℝ)) / ((3 ^ (d - s) : ℕ) : ℝ)) =
        (taoHaarAvg (fun r => |u r|) * ((2 : ℝ) ^ ((T : ℝ) / p) * ((L + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (M₀ + L))) * δ +
          C_L1_err / ((3 ^ (d - s) : ℕ) : ℝ) := by
      dsimp only [C_L1_err]; ring
    have hC1_eq : C₁ * δ =
        (taoHaarAvg (fun r => |u r|) * ((2 : ℝ) ^ ((T : ℝ) / p) * ((L + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (M₀ + L))) * δ + δ := by
      dsimp only [C₁]; ring
    linarith only [hL1, hrew, hC1_eq, hL1_small]
  exact ⟨hf_pos, hg_pos, hf_lo, hf_L1, hg_cp, hf_amp, hg_amp⟩

/-!
### Section 1.3 — Barrier 16 (`[CD1]`): Disproof of Positive Lasota–Yorke & `ker(P_m)` Contraction
-/

/-- Helper: constant `1` seed `u_one : Fin (3^0) → ℝ` satisfies `lpNorm p u_one = 1` and
`lpNorm p (wall1Iter spec k u_one) = (wall1Moment spec k p) ^ (1 / p)`. -/
private theorem lpNorm_seedOne {p : ℝ} :
    lpNorm p (fun _ : Fin (3 ^ 0) => (1 : ℝ)) = 1 := by
  unfold lpNorm lpMeanPow taoHaarAvg
  simp [Real.one_rpow]

private theorem lpNorm_wall1Iter_seedOne (spec : Wall1OpSpec) (k : ℕ) {p : ℝ} :
    lpNorm p (wall1Iter spec k (fun _ : Fin (3 ^ 0) => (1 : ℝ))) =
      (wall1Moment spec k p) ^ (1 / p) := by
  unfold lpNorm wall1Moment lpMeanPow taoHaarAvg
  congr 1
  have h0k : 3 ^ (0 + k) = 3 ^ k := by simp
  refine congrArg₂ (· * ·) (by rw [h0k]) ?_
  refine Fintype.sum_equiv (finCongr h0k) _ _ (fun y => ?_)
  dsimp only [wall1Density, finCongr]
  rfl

/-- **BARRIER 16a (Unified Positive Lasota–Yorke No-Go, `[CD1]`)**:
For EVERY `Wall1OpSpec` with `1 < wall1Moment spec k p` (in particular BOTH `K_2` and `K_3^{Syr}`),
EVERY `p > 1`, `k ≥ 1`, `α < M_k^{(spec)}(p)`, and `C ≥ 0`, there exists a finite grid scale `d ≥ 1`
and a NONNEGATIVE function `f : Fin (3^d) → ℝ` (`0 < ‖f‖_p`) that STRICTLY VIOLATES the Lasota–Yorke
inequality `‖K^k f‖_p^p ≤ α ‖f‖_p^p + C (𝔼[f])^p`! -/
theorem wall1_barrier16_lasota_yorke_nogo (spec : Wall1OpSpec)
    {p : ℝ} (hp : 1 < p) {k : ℕ} (hk : 1 ≤ k)
    (hMk : 1 < wall1Moment spec k p)
    (α C : ℝ) (hα : α < wall1Moment spec k p) (hC : 0 ≤ C) :
    ∃ (d : ℕ) (f : Fin (3 ^ d) → ℝ),
      1 ≤ d ∧ (∀ y, 0 ≤ f y) ∧ 0 < lpNorm p f ∧
      α * lpMeanPow p f + C * (taoHaarAvg f) ^ p < lpMeanPow p (wall1Iter spec k f) := by
  have hp0 : 0 < p := by linarith
  have hpm1 : 0 < p - 1 := by linarith
  have hMk_pos : 0 < wall1Moment spec k p := by linarith
  -- Choose `α' := (max α 0 + M_k) / 2` so `α < α' < M_k` and `0 < α'`, then `γ := α' ^ (1/p)`:
  let α' : ℝ := (max α 0 + wall1Moment spec k p) / 2
  have hα'_pos : 0 < α' := by
    have : 0 ≤ max α 0 := le_max_right α 0
    dsimp only [α']; linarith
  have hα_lt : α < α' := by
    have : α ≤ max α 0 := le_max_left α 0
    have : max α 0 < wall1Moment spec k p := max_lt hα hMk_pos
    dsimp only [α']; linarith
  have hα'_lt : α' < wall1Moment spec k p := by
    have : max α 0 < wall1Moment spec k p := max_lt hα hMk_pos
    dsimp only [α']; linarith
  let γ : ℝ := α' ^ (1 / p)
  have hγ0 : 0 < γ := Real.rpow_pos_of_pos hα'_pos _
  have hγp : γ ^ p = α' := by
    dsimp only [γ]; rw [← Real.rpow_mul hα'_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
  let u : Fin (3 ^ 0) → ℝ := fun _ => 1
  have hu1 : lpNorm p u = 1 := lpNorm_seedOne
  have hu_pos : 0 < lpNorm p u := by rw [hu1]; norm_num
  have hγ_lt : γ * lpNorm p u < lpNorm p (wall1Iter spec k u) := by
    rw [hu1, mul_one, lpNorm_wall1Iter_seedOne spec k]
    exact Real.rpow_lt_rpow hα'_pos.le hα'_lt (by positivity)
  obtain ⟨M₀, L, T, V, δ₀, C₁, c₀, _, _, _, hδ₀_pos, _, hc₀_pos, hC₁_pos, hamp⟩ :=
    wall1_dyadWave_product_amplification spec hp hk u hu_pos hγ0 hγ_lt
  -- Pick `δ ∈ (0, δ₀]` small enough that `C * C₁^p * δ^(p-1) ≤ (α' - α) * c₀`:
  let thr : ℝ := ((α' - α) * c₀ / ((C + 1) * C₁ ^ p)) ^ (1 / (p - 1))
  have hthr_pos : 0 < thr := Real.rpow_pos_of_pos (div_pos (mul_pos (by linarith) hc₀_pos) (by positivity)) _
  let δ : ℝ := min δ₀ thr
  have hδ_pos : 0 < δ := lt_min hδ₀_pos hthr_pos
  have hδ_le0 : δ ≤ δ₀ := min_le_left _ _
  have hδ_le_thr : δ ≤ thr := min_le_right _ _
  have hδ_pow : δ ^ (p - 1) ≤ (α' - α) * c₀ / ((C + 1) * C₁ ^ p) := by
    calc δ ^ (p - 1) ≤ thr ^ (p - 1) := Real.rpow_le_rpow hδ_pos.le hδ_le_thr hpm1.le
      _ = (α' - α) * c₀ / ((C + 1) * C₁ ^ p) := by
          dsimp only [thr]
          rw [← Real.rpow_mul (div_nonneg (mul_nonneg (by linarith) hc₀_pos.le) (by positivity)),
            one_div_mul_cancel hpm1.ne', Real.rpow_one]
  obtain ⟨D₀, hD₀⟩ := hamp δ hδ_pos hδ_le0
  obtain ⟨hd2, _, hf_pos, _, hf_lo, hf_L1, _, hf_amp, _⟩ := hD₀ D₀ le_rfl
  let f : Fin (3 ^ D₀) → ℝ := prodWave 0 D₀ u (dyadWave p M₀ L T δ)
  refine ⟨D₀, f, by omega, ?_, hf_pos, ?_⟩
  · intro y; dsimp only [f, prodWave, u]; rw [one_mul]; exact dyadWave_nonneg p M₀ L T δ _
  · have hfn_nn : ∀ y, 0 ≤ f y := fun y => by dsimp only [f, prodWave, u]; rw [one_mul]; exact dyadWave_nonneg p M₀ L T δ _
    have havg_eq : taoHaarAvg f = taoHaarAvg (fun y => |f y|) := by
      unfold taoHaarAvg; congr 1; refine Finset.sum_congr rfl fun y _ => (abs_of_nonneg (hfn_nn y)).symm
    have havg_nn : 0 ≤ taoHaarAvg f := by
      unfold taoHaarAvg; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => hfn_nn y)
    have hC_term : C * (taoHaarAvg f) ^ p ≤ (α' - α) * lpMeanPow p f := by
      have h1 : (taoHaarAvg f) ^ p ≤ (C₁ * δ) ^ p :=
        Real.rpow_le_rpow havg_nn (by rw [havg_eq]; exact hf_L1) hp0.le
      have h2 : C * (C₁ * δ) ^ p ≤ (C + 1) * C₁ ^ p * δ ^ (p - 1) * δ := by
        rw [Real.mul_rpow hC₁_pos.le hδ_pos.le]
        have hδp : δ ^ (p - 1) * δ = δ ^ p := by
          conv_rhs => rw [show p = (p - 1) + 1 by ring]
          rw [Real.rpow_add hδ_pos, Real.rpow_one]
        have hC_le : C * (C₁ ^ p * δ ^ p) ≤ (C + 1) * (C₁ ^ p * δ ^ p) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        calc C * (C₁ ^ p * δ ^ p) ≤ (C + 1) * (C₁ ^ p * δ ^ p) := hC_le
          _ = (C + 1) * C₁ ^ p * (δ ^ (p - 1) * δ) := by rw [hδp]; ring
          _ = (C + 1) * C₁ ^ p * δ ^ (p - 1) * δ := by ring
      have h3 : (C + 1) * C₁ ^ p * δ ^ (p - 1) ≤ (α' - α) * c₀ := by
        have hpos : 0 < (C + 1) * C₁ ^ p := by positivity
        exact (le_div_iff₀' hpos).mp hδ_pow
      calc C * (taoHaarAvg f) ^ p ≤ C * (C₁ * δ) ^ p := mul_le_mul_of_nonneg_left h1 hC
        _ ≤ (C + 1) * C₁ ^ p * δ ^ (p - 1) * δ := h2
        _ ≤ ((α' - α) * c₀) * δ := mul_le_mul_of_nonneg_right h3 hδ_pos.le
        _ = (α' - α) * (c₀ * δ) := by ring
        _ ≤ (α' - α) * lpMeanPow p f := mul_le_mul_of_nonneg_left hf_lo (by linarith)
    have hamp_pow : α' * lpMeanPow p f < lpMeanPow p (wall1Iter spec k f) := by
      have hr := Real.rpow_lt_rpow (mul_nonneg hγ0.le (lpNorm_nonneg p f)) hf_amp hp0
      rw [Real.mul_rpow hγ0.le (lpNorm_nonneg p f), hγp] at hr
      have hpow_eq : ∀ {m : ℕ} (h : Fin (3 ^ m) → ℝ), (lpNorm p h) ^ p = lpMeanPow p h := fun h => by
        unfold lpNorm; rw [← Real.rpow_mul (lpMeanPow_nonneg p h), one_div_mul_cancel hp0.ne', Real.rpow_one]
      rwa [hpow_eq f, hpow_eq (wall1Iter spec k f)] at hr
    linarith

/-- **BARRIER 16a (`K_2` Specialization)**: Unconditional disproof of positive Lasota–Yorke for `K_2^k`
for ALL `p > 1`, `k ≥ 1`, `α < M_k(p)`, `C ≥ 0`! -/
theorem wall1_barrier16_K2_lasota_yorke_nogo {p : ℝ} (hp : 1 < p) {k : ℕ} (hk : 1 ≤ k)
    (α C : ℝ) (hα : α < wall1Moment k2Spec k p) (hC : 0 ≤ C) :
    ∃ (d : ℕ) (f : Fin (3 ^ d) → ℝ),
      1 ≤ d ∧ (∀ y, 0 ≤ f y) ∧ 0 < lpNorm p f ∧
      α * lpMeanPow p f + C * (taoHaarAvg f) ^ p < lpMeanPow p (k2Iter k f) := by
  obtain ⟨d, f, hd, hnn, hpos, hlt⟩ :=
    wall1_barrier16_lasota_yorke_nogo k2Spec hp hk (one_lt_wall1Moment k2Spec rfl rfl hk hp) α C hα hC
  exact ⟨d, f, hd, hnn, hpos, by rwa [← wall1Iter_k2Spec_eq_k2Iter k f]⟩

/-- **BARRIER 16a (`K_3^{Syr}` Specialization)**: Unconditional disproof of positive Lasota–Yorke for `(K_3^{Syr})^k`
for ALL `p > 1`, `k ≥ 1`, `α < M_k^{Syr}(p)`, `C ≥ 0`! -/
theorem wall1_barrier16_Syr3_lasota_yorke_nogo {p : ℝ} (hp : 1 < p) {k : ℕ} (hk : 1 ≤ k)
    (α C : ℝ) (hα : α < wall1Moment syr3Spec k p) (hC : 0 ≤ C) :
    ∃ (d : ℕ) (f : Fin (3 ^ d) → ℝ),
      1 ≤ d ∧ (∀ y, 0 ≤ f y) ∧ 0 < lpNorm p f ∧
      α * lpMeanPow p f + C * (taoHaarAvg f) ^ p < lpMeanPow p (wall1Iter syr3Spec k f) :=
  wall1_barrier16_lasota_yorke_nogo syr3Spec hp hk (one_lt_wall1Moment syr3Spec rfl rfl hk hp) α C hα hC

/-- Conditional expectation projection `P_m` onto functions measurable `mod 3^m` (`m ≤ d`). -/
noncomputable def projMod (m d : ℕ) (hmd : m ≤ d) (f : Fin (3 ^ d) → ℝ) (y : Fin (3 ^ d)) : ℝ :=
  (1 / ((3 ^ (d - m) : ℕ) : ℝ)) *
    ∑ q : Fin (3 ^ (d - m)),
      f ⟨3 ^ m * q.val + y.val % 3 ^ m, by
        have hq := q.isLt
        have hr := Nat.mod_lt y.val (Nat.pow_pos (by decide : 0 < 3) (n := m))
        have hpow : 3 ^ d = 3 ^ m * 3 ^ (d - m) := by rw [← pow_add, Nat.add_sub_of_le hmd]
        calc 3 ^ m * q.val + y.val % 3 ^ m < 3 ^ m * (q.val + 1) := by nlinarith
          _ ≤ 3 ^ m * 3 ^ (d - m) := Nat.mul_le_mul_left _ hq
          _ = 3 ^ d := hpow.symm⟩

theorem projMod_zero_eq_taoHaarAvg {d : ℕ} (f : Fin (3 ^ d) → ℝ) (y : Fin (3 ^ d)) :
    projMod 0 d (Nat.zero_le d) f y = taoHaarAvg f := by
  unfold projMod taoHaarAvg
  simp only [Nat.sub_zero, pow_zero, one_mul, Nat.mod_one, add_zero]

/-- Tower annihilation: every single-shell element `projVrAt d hd f ∈ V_d` lies in `ker(P_m)`
for EVERY `m < d`! -/
theorem projMod_projVrAt {m d : ℕ} (hmd : m < d) (f : Fin (3 ^ d) → ℝ) (y : Fin (3 ^ d)) :
    projMod m d (by omega) (projVrAt d (by omega) f) y = 0 := by
  have hd1 : 1 ≤ d := by omega
  have hpow_sub : 3 ^ (d - m) = 3 * 3 ^ (d - 1 - m) := by
    conv_lhs => rw [show d - m = (d - 1 - m) + 1 by omega]
    exact pow_succ' 3 (d - 1 - m)
  have hpow_d1 : 3 ^ (d - 1) = 3 ^ m * 3 ^ (d - 1 - m) := by
    rw [← pow_add, show m + (d - 1 - m) = d - 1 by omega]
  have hpow_d : 3 ^ d = 3 * 3 ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega]
    exact pow_succ' 3 (d - 1)
  unfold projMod
  suffices hzero : ∑ q : Fin (3 ^ (d - m)),
      projVrAt d hd1 f ⟨3 ^ m * q.val + y.val % 3 ^ m, by
        have hq := q.isLt
        have hr := Nat.mod_lt y.val (Nat.pow_pos (by decide : 0 < 3) (n := m))
        have hpow : 3 ^ d = 3 ^ m * 3 ^ (d - m) := by rw [← pow_add, Nat.add_sub_of_le (by omega : m ≤ d)]
        calc 3 ^ m * q.val + y.val % 3 ^ m < 3 ^ m * (q.val + 1) := by nlinarith
          _ ≤ 3 ^ m * 3 ^ (d - m) := Nat.mul_le_mul_left _ hq
          _ = 3 ^ d := hpow.symm⟩ = 0 by
    rw [hzero, mul_zero]
  let equiv : Fin (3 ^ (d - 1 - m)) × Fin 3 ≃ Fin (3 ^ (d - m)) :=
    { toFun := fun ⟨q1, c⟩ => ⟨q1.val + c.val * 3 ^ (d - 1 - m), by
        have h1 := q1.isLt; have hc := c.isLt
        have : q1.val + c.val * 3 ^ (d - 1 - m) < (c.val + 1) * 3 ^ (d - 1 - m) := by nlinarith
        have hle : (c.val + 1) * 3 ^ (d - 1 - m) ≤ 3 * 3 ^ (d - 1 - m) := Nat.mul_le_mul_right _ hc
        rw [hpow_sub]; omega⟩
      invFun := fun q => (⟨q.val % 3 ^ (d - 1 - m), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩,
        ⟨q.val / 3 ^ (d - 1 - m), by
          have hq : q.val < 3 * 3 ^ (d - 1 - m) := by rw [← hpow_sub]; exact q.isLt
          exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr hq⟩)
      left_inv := fun ⟨q1, c⟩ => by
        ext
        · dsimp only; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q1.isLt]
        · dsimp only; rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt q1.isLt, zero_add]
      right_inv := fun q => by ext; dsimp only; rw [mul_comm, Nat.mod_add_div] }
  rw [← Fintype.sum_equiv equiv
    (fun x => projVrAt d hd1 f ⟨3 ^ m * (equiv x).val + y.val % 3 ^ m, by
      have hq := (equiv x).isLt
      have hr := Nat.mod_lt y.val (Nat.pow_pos (by decide : 0 < 3) (n := m))
      have hpow : 3 ^ d = 3 ^ m * 3 ^ (d - m) := by rw [← pow_add, Nat.add_sub_of_le (by omega : m ≤ d)]
      calc 3 ^ m * (equiv x).val + y.val % 3 ^ m < 3 ^ m * ((equiv x).val + 1) := by nlinarith
        _ ≤ 3 ^ m * 3 ^ (d - m) := Nat.mul_le_mul_left _ hq
        _ = 3 ^ d := hpow.symm⟩)
    _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun q1 _ => ?_
  -- For fixed `q1`, let `r0 := 3^m * q1.val + y.val % 3^m < 3^(d - 1)`:
  have hr0_lt : 3 ^ m * q1.val + y.val % 3 ^ m < 3 ^ (d - 1) := by
    have hq1 := q1.isLt; have hr := Nat.mod_lt y.val (Nat.pow_pos (by decide : 0 < 3) (n := m))
    calc 3 ^ m * q1.val + y.val % 3 ^ m < 3 ^ m * (q1.val + 1) := by nlinarith
      _ ≤ 3 ^ m * 3 ^ (d - 1 - m) := Nat.mul_le_mul_left _ hq1
      _ = 3 ^ (d - 1) := hpow_d1.symm
  let pt : Fin 3 → Fin (3 ^ d) := fun c => ⟨3 ^ (d - 1) * c.val + (3 ^ m * q1.val + y.val % 3 ^ m), by
    have hc := c.isLt
    calc 3 ^ (d - 1) * c.val + (3 ^ m * q1.val + y.val % 3 ^ m)
        < 3 ^ (d - 1) * (c.val + 1) := by nlinarith
      _ ≤ 3 ^ (d - 1) * 3 := Nat.mul_le_mul_left _ hc
      _ = 3 ^ d := by rw [hpow_d, mul_comm]⟩
  have hpt_eq : ∀ c : Fin 3,
      (⟨3 ^ m * (equiv (q1, c)).val + y.val % 3 ^ m, by
        have hq := (equiv (q1, c)).isLt
        have hr := Nat.mod_lt y.val (Nat.pow_pos (by decide : 0 < 3) (n := m))
        have hpow : 3 ^ d = 3 ^ m * 3 ^ (d - m) := by rw [← pow_add, Nat.add_sub_of_le (by omega : m ≤ d)]
        calc 3 ^ m * (equiv (q1, c)).val + y.val % 3 ^ m < 3 ^ m * ((equiv (q1, c)).val + 1) := by nlinarith
          _ ≤ 3 ^ m * 3 ^ (d - m) := Nat.mul_le_mul_left _ hq
          _ = 3 ^ d := hpow.symm⟩ : Fin (3 ^ d)) = pt c := fun c => by
    apply Fin.ext
    change 3 ^ m * (q1.val + c.val * 3 ^ (d - 1 - m)) + y.val % 3 ^ m =
      3 ^ (d - 1) * c.val + (3 ^ m * q1.val + y.val % 3 ^ m)
    rw [hpow_d1]; ring
  have hpt_mod : ∀ c : Fin 3, (pt c).val % 3 ^ (d - 1) = 3 ^ m * q1.val + y.val % 3 ^ m := fun c => by
    change (3 ^ (d - 1) * c.val + (3 ^ m * q1.val + y.val % 3 ^ m)) % 3 ^ (d - 1) = _
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr0_lt]
  have hprev_eq : ∀ c : Fin 3, projPrev d hd1 f (pt c) = (1 / 3 : ℝ) * ∑ j : Fin 3, f (pt j) := by
    intro c; unfold projPrev; congr 1
    refine Finset.sum_congr rfl fun j _ => congrArg f (Fin.ext ?_)
    change 3 ^ (d - 1) * j.val + (pt c).val % 3 ^ (d - 1) = 3 ^ (d - 1) * j.val + (3 ^ m * q1.val + y.val % 3 ^ m)
    rw [hpt_mod c]
  have hrew : ∑ c : Fin 3, projVrAt d hd1 f ⟨3 ^ m * (equiv (q1, c)).val + y.val % 3 ^ m, by
        have hq := (equiv (q1, c)).isLt
        have hr := Nat.mod_lt y.val (Nat.pow_pos (by decide : 0 < 3) (n := m))
        have hpow : 3 ^ d = 3 ^ m * 3 ^ (d - m) := by rw [← pow_add, Nat.add_sub_of_le (by omega : m ≤ d)]
        calc 3 ^ m * (equiv (q1, c)).val + y.val % 3 ^ m < 3 ^ m * ((equiv (q1, c)).val + 1) := by nlinarith
          _ ≤ 3 ^ m * 3 ^ (d - m) := Nat.mul_le_mul_left _ hq
          _ = 3 ^ d := hpow.symm⟩ =
      ∑ c : Fin 3, (f (pt c) - (1 / 3 : ℝ) * ∑ j : Fin 3, f (pt j)) :=
    Finset.sum_congr rfl fun c _ => by rw [hpt_eq c]; unfold projVrAt; rw [hprev_eq c]
  rw [hrew, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- **BARRIER 16b (Unified `ker(P_m)` Contraction No-Go, `[CD1]`)**:
For EVERY `Wall1OpSpec` with `1 < M_k^{(spec)}(p)`, EVERY `p > 1`, `k ≥ 1`, modulus level `m : ℕ`,
and ANY threshold `γ < (M_k^{(spec)}(p))^(1/p)` (in particular EVERY `γ ≤ 1`!), there exist arbitrarily
large scales `d ≥ m + 1` and nonzero vectors `g ∈ ker(P_m)` (`projMod m d g = 0`) with
`γ * ‖g‖_p < ‖K^k g‖_p`! Thus `sup_d ‖K^k|_{ker(P_m)}‖_p ≥ M_k^{(spec)}(p)^{1/p} > 1`! -/
theorem wall1_barrier16_kerPm_nogo (spec : Wall1OpSpec)
    {p : ℝ} (hp : 1 < p) {k : ℕ} (hk : 1 ≤ k)
    (hMk : 1 < wall1Moment spec k p) (m : ℕ)
    {γ : ℝ} (hγ : γ < (wall1Moment spec k p) ^ (1 / p)) :
    ∃ (d : ℕ) (hmd : m < d) (g : Fin (3 ^ d) → ℝ),
      (∀ y, projMod m d (by omega) g y = 0) ∧
      0 < lpNorm p g ∧
      γ * lpNorm p g < lpNorm p (wall1Iter spec k g) := by
  have hp0 : 0 < p := by linarith
  have hMk_pow_pos : 0 < (wall1Moment spec k p) ^ (1 / p) := Real.rpow_pos_of_pos (by linarith) _
  let γ' : ℝ := (max γ 0 + (wall1Moment spec k p) ^ (1 / p)) / 2
  have hγ'_pos : 0 < γ' := by have : 0 ≤ max γ 0 := le_max_right γ 0; dsimp only [γ']; linarith
  have hγ_le : γ ≤ γ' := by
    have : γ ≤ max γ 0 := le_max_left γ 0
    have : max γ 0 < (wall1Moment spec k p) ^ (1 / p) := max_lt hγ hMk_pow_pos
    dsimp only [γ']; linarith
  have hγ'_lt : γ' < (wall1Moment spec k p) ^ (1 / p) := by
    have : max γ 0 < (wall1Moment spec k p) ^ (1 / p) := max_lt hγ hMk_pow_pos
    dsimp only [γ']; linarith
  let u : Fin (3 ^ 0) → ℝ := fun _ => 1
  have hu1 : lpNorm p u = 1 := lpNorm_seedOne
  have hu_pos : 0 < lpNorm p u := by rw [hu1]; norm_num
  have hγ'_u : γ' * lpNorm p u < lpNorm p (wall1Iter spec k u) := by
    rw [hu1, mul_one, lpNorm_wall1Iter_seedOne spec k]; exact hγ'_lt
  obtain ⟨M₀, L, T, V, δ₀, _, _, _, _, _, hδ₀_pos, _, _, _, hamp⟩ :=
    wall1_dyadWave_product_amplification spec hp hk u hu_pos hγ'_pos hγ'_u
  obtain ⟨D₀, hD₀⟩ := hamp δ₀ hδ₀_pos le_rfl
  let d : ℕ := max D₀ (m + 1)
  obtain ⟨hd2, _, _, hg_pos, _, _, _, _, hg_amp⟩ := hD₀ d (le_max_left D₀ (m + 1))
  let g : Fin (3 ^ d) → ℝ := projVrAt d (by omega) (prodWave 0 d u (dyadWave p M₀ L T δ₀))
  refine ⟨d, by omega, g, fun y => projMod_projVrAt (by omega : m < d) _ y, hg_pos, ?_⟩
  have hle : γ * lpNorm p g ≤ γ' * lpNorm p g := mul_le_mul_of_nonneg_right hγ_le hg_pos.le
  exact lt_of_le_of_lt hle hg_amp

/-- **BARRIER 16b (`K_2` Specialization)**: `sup_d ‖K_2^k|_{ker(P_m)}‖_p ≥ M_k(p)^{1/p} > 1` for ALL `p > 1, k ≥ 1, m ≥ 0`! -/
theorem wall1_barrier16_K2_kerPm_nogo {p : ℝ} (hp : 1 < p) {k : ℕ} (hk : 1 ≤ k) (m : ℕ)
    {γ : ℝ} (hγ : γ < (wall1Moment k2Spec k p) ^ (1 / p)) :
    ∃ (d : ℕ) (hmd : m < d) (g : Fin (3 ^ d) → ℝ),
      (∀ y, projMod m d (by omega) g y = 0) ∧
      0 < lpNorm p g ∧
      γ * lpNorm p g < lpNorm p (k2Iter k g) := by
  obtain ⟨d, hmd, g, hker, hg_pos, hg_amp⟩ :=
    wall1_barrier16_kerPm_nogo k2Spec hp hk (one_lt_wall1Moment k2Spec rfl rfl hk hp) m hγ
  exact ⟨d, hmd, g, hker, hg_pos, by rwa [← wall1Iter_k2Spec_eq_k2Iter k g]⟩

/-- **BARRIER 16b (`K_3^{Syr}` Specialization)**: `sup_d ‖(K_3^{Syr})^k|_{ker(P_m)}‖_p ≥ M_k^{Syr}(p)^{1/p} > 1`! -/
theorem wall1_barrier16_Syr3_kerPm_nogo {p : ℝ} (hp : 1 < p) {k : ℕ} (hk : 1 ≤ k) (m : ℕ)
    {γ : ℝ} (hγ : γ < (wall1Moment syr3Spec k p) ^ (1 / p)) :
    ∃ (d : ℕ) (hmd : m < d) (g : Fin (3 ^ d) → ℝ),
      (∀ y, projMod m d (by omega) g y = 0) ∧
      0 < lpNorm p g ∧
      γ * lpNorm p g < lpNorm p (wall1Iter syr3Spec k g) :=
  wall1_barrier16_kerPm_nogo syr3Spec hp hk (one_lt_wall1Moment syr3Spec rfl rfl hk hp) m hγ

/-- **Concrete Finite Witness for Barriers 16 & 17 (`V_1 = ker(P_0)` on `Fin 3 → Fin 9`)**:
The exact zero-mean single-shell vector `u = ![-1, -1, 2] ∈ V_1 = ker(P_0)` satisfies `‖u‖_2^2 = 2`
and `‖K_2 u‖_2^2 = 3210 / 1387 > 2` (`‖K_2 u‖_2 / ‖u‖_2 = √(1605 / 1387) > 107 / 100 > 1`)! -/
def concreteKerP0Witness : Fin (3 ^ 1) → ℝ := ![-1, -1, 2]

noncomputable def concreteKerP0WitnessImg : Fin (3 ^ 2) → ℝ :=
  ![-1512 / 1387, 774 / 1387, -1887 / 1387, -1584 / 1387, -378 / 1387,
    -2175 / 1387, 3096 / 1387, -396 / 1387, 4062 / 1387]

theorem taoK2Step_concreteKerP0Witness :
    taoK2Step concreteKerP0Witness = concreteKerP0WitnessImg := by
  rw [← wall1Step_k2Spec_eq_taoK2Step concreteKerP0Witness]
  symm
  refine wall1Step_eq_of_spec k2Spec ?_
  intro y
  fin_cases y <;>
    simp [concreteKerP0Witness, concreteKerP0WitnessImg, wall1T4, wall1Branch, k2Spec] <;>
    norm_num

theorem wall1_barrier16_K2_concrete_kerP0_witness :
    taoHaarAvg concreteKerP0Witness = 0 ∧
    (∀ y, projPrev 1 le_rfl concreteKerP0Witness y = 0) ∧
    lpMeanPow 2 concreteKerP0Witness = 2 ∧
    lpMeanPow 2 (taoK2Step concreteKerP0Witness) = 3210 / 1387 ∧
    ((107 : ℝ) / 100) * lpNorm 2 concreteKerP0Witness <
      lpNorm 2 (taoK2Step concreteKerP0Witness) := by
  have havg : taoHaarAvg concreteKerP0Witness = 0 := by
    unfold taoHaarAvg
    change (1 / ((3 : ℕ) : ℝ)) * ∑ i : Fin 3, concreteKerP0Witness i = 0
    simp only [Fin.sum_univ_three, concreteKerP0Witness, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    norm_num
  have hprev : ∀ y, projPrev 1 le_rfl concreteKerP0Witness y = 0 := by
    intro y; unfold projPrev; rw [Fin.sum_univ_three]
    fin_cases y <;> simp [concreteKerP0Witness] <;> norm_num
  have hnorm_in : lpMeanPow 2 concreteKerP0Witness = 2 := by
    unfold lpMeanPow taoHaarAvg
    change (1 / ((3 : ℕ) : ℝ)) * ∑ i : Fin 3, |concreteKerP0Witness i| ^ (2 : ℝ) = 2
    simp only [Fin.sum_univ_three, concreteKerP0Witness, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    norm_num
  have hnorm_out : lpMeanPow 2 (taoK2Step concreteKerP0Witness) = 3210 / 1387 := by
    rw [taoK2Step_concreteKerP0Witness]
    unfold lpMeanPow taoHaarAvg
    change (1 / ((9 : ℕ) : ℝ)) * ∑ i : Fin 9, |concreteKerP0WitnessImg i| ^ (2 : ℝ) = 3210 / 1387
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, concreteKerP0WitnessImg, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Matrix.cons_val_fin_one]
    norm_num
  refine ⟨havg, hprev, hnorm_in, hnorm_out, ?_⟩
  have hpow : (((107 : ℝ) / 100) * lpNorm 2 concreteKerP0Witness) ^ (2 : ℝ) <
      (lpNorm 2 (taoK2Step concreteKerP0Witness)) ^ (2 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (lpNorm_nonneg 2 _)]
    have h1 : (lpNorm 2 concreteKerP0Witness) ^ (2 : ℝ) = lpMeanPow 2 concreteKerP0Witness := by
      unfold lpNorm; rw [← Real.rpow_mul (lpMeanPow_nonneg 2 _)]; norm_num
    have h2 : (lpNorm 2 (taoK2Step concreteKerP0Witness)) ^ (2 : ℝ) =
        lpMeanPow 2 (taoK2Step concreteKerP0Witness) := by
      unfold lpNorm; rw [← Real.rpow_mul (lpMeanPow_nonneg 2 _)]; norm_num
    rw [h1, h2, hnorm_in, hnorm_out]; norm_num
  by_contra hle; push Not at hle
  have hpow_le := Real.rpow_le_rpow (lpNorm_nonneg 2 _) hle (by norm_num : (0 : ℝ) ≤ 2)
  linarith

/-!
### Section 1.4 — Barrier 17 (`[CF1]`): Single Haar Shell `V_r` & `3`-Adic Besov `B^s_{p,q}(ℤ_3)` No-Go
-/

/-- **BARRIER 17a (Unified Single-Haar-Shell `V_r` Contraction No-Go, `[CF1]`)**:
For EVERY `Wall1OpSpec` with `1 < M_k^{(spec)}(p)` (both `K_2` and `K_3^{Syr}`), EVERY `p > 1`, `k ≥ 1`,
EVERY starting shell `r₀ : ℕ`, and EVERY `γ < (M_k^{(spec)}(p))^(1/p)`, there exists a shell `r ≥ max r₀ 1`
and `g : Fin (3^r) → ℝ` lying strictly in the single Haar shell `V_r` (`projPrev r _ g = 0`, hence
`K^k g ∈ V_{r+k}` via `wall1Iter_projVrAt`!) with `0 < ‖g‖_p` and `γ * ‖g‖_p < ‖K^k g‖_p`! -/
theorem wall1_barrier17_single_shell_Vr_nogo (spec : Wall1OpSpec)
    {p : ℝ} (hp : 1 < p) {k : ℕ} (hk : 1 ≤ k)
    (hMk : 1 < wall1Moment spec k p) (r₀ : ℕ)
    {γ : ℝ} (hγ : γ < (wall1Moment spec k p) ^ (1 / p)) :
    ∃ (r : ℕ) (hr : 1 ≤ r) (g : Fin (3 ^ r) → ℝ),
      r₀ ≤ r ∧
      (∀ y, projPrev r hr g y = 0) ∧
      (∀ y, projPrev (r + k) (by omega) (wall1Iter spec k g) y = 0) ∧
      0 < lpNorm p g ∧
      γ * lpNorm p g < lpNorm p (wall1Iter spec k g) := by
  have hp0 : 0 < p := by linarith
  have hMk_pow_pos : 0 < (wall1Moment spec k p) ^ (1 / p) := Real.rpow_pos_of_pos (by linarith) _
  let γ' : ℝ := (max γ 0 + (wall1Moment spec k p) ^ (1 / p)) / 2
  have hγ'_pos : 0 < γ' := by have : 0 ≤ max γ 0 := le_max_right γ 0; dsimp only [γ']; linarith
  have hγ_le : γ ≤ γ' := by
    have : γ ≤ max γ 0 := le_max_left γ 0
    have : max γ 0 < (wall1Moment spec k p) ^ (1 / p) := max_lt hγ hMk_pow_pos
    dsimp only [γ']; linarith
  have hγ'_lt : γ' < (wall1Moment spec k p) ^ (1 / p) := by
    have : max γ 0 < (wall1Moment spec k p) ^ (1 / p) := max_lt hγ hMk_pow_pos
    dsimp only [γ']; linarith
  let u : Fin (3 ^ 0) → ℝ := fun _ => 1
  have hu1 : lpNorm p u = 1 := lpNorm_seedOne
  have hu_pos : 0 < lpNorm p u := by rw [hu1]; norm_num
  have hγ'_u : γ' * lpNorm p u < lpNorm p (wall1Iter spec k u) := by
    rw [hu1, mul_one, lpNorm_wall1Iter_seedOne spec k]; exact hγ'_lt
  obtain ⟨M₀, L, T, V, δ₀, _, _, _, _, _, hδ₀_pos, _, _, _, hamp⟩ :=
    wall1_dyadWave_product_amplification spec hp hk u hu_pos hγ'_pos hγ'_u
  obtain ⟨D₀, hD₀⟩ := hamp δ₀ hδ₀_pos le_rfl
  let r : ℕ := max (max D₀ r₀) 2
  obtain ⟨hr2, _, _, hg_pos, _, _, _, _, hg_amp⟩ := hD₀ r (le_trans (le_max_left D₀ r₀) (le_max_left _ 2))
  have hr1 : 1 ≤ r := by omega
  let f : Fin (3 ^ r) → ℝ := prodWave 0 r u (dyadWave p M₀ L T δ₀)
  let g : Fin (3 ^ r) → ℝ := projVrAt r hr1 f
  have hprojPrev_zero : ∀ {m : ℕ} (hm : 1 ≤ m) (h : Fin (3 ^ m) → ℝ) (y : Fin (3 ^ m)),
      projPrev m hm (projVrAt m hm h) y = 0 := by
    intro m hm h y
    have hpm := projMod_projVrAt (m := m - 1) (d := m) (by omega) h y
    have heq : projPrev m hm (projVrAt m hm h) y = projMod (m - 1) m (by omega) (projVrAt m hm h) y := by
      unfold projPrev projMod
      have hsub : m - (m - 1) = 1 := by omega
      have h31 : ((3 ^ (m - (m - 1)) : ℕ) : ℝ) = 3 := by rw [hsub]; norm_num
      rw [h31]
      congr 1
      let e : Fin 3 ≃ Fin (3 ^ (m - (m - 1))) := finCongr (by rw [hsub]; norm_num)
      exact Fintype.sum_equiv e _ _ (fun j => congrArg (projVrAt m hm h) (Fin.ext rfl))
    rw [heq, hpm]
  refine ⟨r, hr1, g, le_trans (le_max_right D₀ r₀) (le_max_left _ 2),
    hprojPrev_zero hr1 f, ?_, hg_pos, ?_⟩
  · intro y
    rw [show wall1Iter spec k g = projVrAt (r + k) (by omega) (wall1Iter spec k f) from
      wall1Iter_projVrAt spec k hr2 f]
    exact hprojPrev_zero (by omega) (wall1Iter spec k f) y
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hγ_le hg_pos.le) hg_amp

/-- **BARRIER 17a (`K_2` Specialization)**: `sup_{r ≥ r₀} ‖K_2^k|_{V_r}‖_p ≥ M_k(p)^{1/p} > 1`! -/
theorem wall1_barrier17_K2_single_shell_Vr_nogo {p : ℝ} (hp : 1 < p) {k : ℕ} (hk : 1 ≤ k) (r₀ : ℕ)
    {γ : ℝ} (hγ : γ < (wall1Moment k2Spec k p) ^ (1 / p)) :
    ∃ (r : ℕ) (hr : 1 ≤ r) (g : Fin (3 ^ r) → ℝ),
      r₀ ≤ r ∧
      (∀ y, projPrev r hr g y = 0) ∧
      (∀ y, projPrev (r + k) (by omega) (k2Iter k g) y = 0) ∧
      0 < lpNorm p g ∧
      γ * lpNorm p g < lpNorm p (k2Iter k g) := by
  obtain ⟨r, hr, g, hr0, hg0, hKg0, hg_pos, hg_amp⟩ :=
    wall1_barrier17_single_shell_Vr_nogo k2Spec hp hk (one_lt_wall1Moment k2Spec rfl rfl hk hp) r₀ hγ
  exact ⟨r, hr, g, hr0, hg0, by simpa only [← wall1Iter_k2Spec_eq_k2Iter k g] using hKg0,
    hg_pos, by rwa [← wall1Iter_k2Spec_eq_k2Iter k g]⟩

/-- **BARRIER 17a (`K_3^{Syr}` Specialization)**: `sup_{r ≥ r₀} ‖(K_3^{Syr})^k|_{V_r}‖_p ≥ M_k^{Syr}(p)^{1/p} > 1`! -/
theorem wall1_barrier17_Syr3_single_shell_Vr_nogo {p : ℝ} (hp : 1 < p) {k : ℕ} (hk : 1 ≤ k) (r₀ : ℕ)
    {γ : ℝ} (hγ : γ < (wall1Moment syr3Spec k p) ^ (1 / p)) :
    ∃ (r : ℕ) (hr : 1 ≤ r) (g : Fin (3 ^ r) → ℝ),
      r₀ ≤ r ∧
      (∀ y, projPrev r hr g y = 0) ∧
      (∀ y, projPrev (r + k) (by omega) (wall1Iter syr3Spec k g) y = 0) ∧
      0 < lpNorm p g ∧
      γ * lpNorm p g < lpNorm p (wall1Iter syr3Spec k g) :=
  wall1_barrier17_single_shell_Vr_nogo syr3Spec hp hk (one_lt_wall1Moment syr3Spec rfl rfl hk hp) r₀ hγ

/-- Exact `3`-adic Besov `B^s_{p,q}(ℤ_3)` norm of a single-shell element `g ∈ V_r`:
for ANY `q ∈ [1, ∞]`, a single-shell function `g ∈ V_r` has `‖g‖_{B^s_{p,q}(ℤ_3)} = 3^{s r} ‖g‖_p`! -/
noncomputable def besovShellNorm (s p : ℝ) (r : ℕ) (g : Fin (3 ^ r) → ℝ) : ℝ :=
  (3 : ℝ) ^ (s * (r : ℝ)) * lpNorm p g

/-- **BARRIER 17b (Unified `3`-Adic Besov `B^s_{p,q}(ℤ_3)` Contraction No-Go, `[CF1]`)**:
For EVERY `s ≥ 0`, EVERY `p > 1`, `k ≥ 1`, `r₀ : ℕ`, and EVERY `γ < 3^{s k} * M_k^{(spec)}(p)^{1/p}`
(with `1 < 3^{s k} * M_k^{(spec)}(p)^{1/p}`, so EVERY `γ ≤ 1` is ruled out!), there exists `r ≥ max r₀ 1`
and `g ∈ V_r` (`K^k g ∈ V_{r+k}`) whose `3`-adic Besov norm expands strictly faster than `γ`! -/
theorem wall1_barrier17_besov_nogo (spec : Wall1OpSpec)
    {s p : ℝ} (hs : 0 ≤ s) (hp : 1 < p) {k : ℕ} (hk : 1 ≤ k)
    (hMk : 1 < wall1Moment spec k p) (r₀ : ℕ)
    {γ : ℝ} (hγ : γ < (3 : ℝ) ^ (s * (k : ℝ)) * (wall1Moment spec k p) ^ (1 / p)) :
    1 < (3 : ℝ) ^ (s * (k : ℝ)) * (wall1Moment spec k p) ^ (1 / p) ∧
    ∃ (r : ℕ) (hr : 1 ≤ r) (g : Fin (3 ^ r) → ℝ),
      r₀ ≤ r ∧
      (∀ y, projPrev r hr g y = 0) ∧
      (∀ y, projPrev (r + k) (by omega) (wall1Iter spec k g) y = 0) ∧
      0 < besovShellNorm s p r g ∧
      γ * besovShellNorm s p r g < besovShellNorm s p (r + k) (wall1Iter spec k g) := by
  have h3sk_ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ (s * (k : ℝ)) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg hs (Nat.cast_nonneg k))
  have hMk_gt1 : (1 : ℝ) < (wall1Moment spec k p) ^ (1 / p) :=
    Real.one_lt_rpow hMk (by positivity)
  refine ⟨by nlinarith, ?_⟩
  have h3sk_pos : 0 < (3 : ℝ) ^ (s * (k : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hγ_div : γ / (3 : ℝ) ^ (s * (k : ℝ)) < (wall1Moment spec k p) ^ (1 / p) :=
    (div_lt_iff₀' h3sk_pos).mpr hγ
  obtain ⟨r, hr, g, hr0, hg0, hKg0, hg_pos, hg_amp⟩ :=
    wall1_barrier17_single_shell_Vr_nogo spec hp hk hMk r₀ hγ_div
  have h3sr_pos : 0 < (3 : ℝ) ^ (s * (r : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨r, hr, g, hr0, hg0, hKg0, mul_pos h3sr_pos hg_pos, ?_⟩
  unfold besovShellNorm
  have h3_add : (3 : ℝ) ^ (s * ((r + k : ℕ) : ℝ)) = (3 : ℝ) ^ (s * (r : ℝ)) * (3 : ℝ) ^ (s * (k : ℝ)) := by
    rw [Nat.cast_add, mul_add, Real.rpow_add (by norm_num)]
  rw [h3_add]
  have h1 : γ * lpNorm p g < (3 : ℝ) ^ (s * (k : ℝ)) * lpNorm p (wall1Iter spec k g) := by
    have hmul := mul_lt_mul_of_pos_left hg_amp h3sk_pos
    have hcancel : (3 : ℝ) ^ (s * (k : ℝ)) * (γ / (3 : ℝ) ^ (s * (k : ℝ)) * lpNorm p g) = γ * lpNorm p g := by
      field_simp [h3sk_pos.ne']
    linarith only [hmul, hcancel]
  have h2 := mul_lt_mul_of_pos_left h1 h3sr_pos
  have hlhs : (3 : ℝ) ^ (s * (r : ℝ)) * (γ * lpNorm p g) = γ * ((3 : ℝ) ^ (s * (r : ℝ)) * lpNorm p g) := by ring
  have hrhs : (3 : ℝ) ^ (s * (r : ℝ)) * ((3 : ℝ) ^ (s * (k : ℝ)) * lpNorm p (wall1Iter spec k g)) =
      (3 : ℝ) ^ (s * (r : ℝ)) * (3 : ℝ) ^ (s * (k : ℝ)) * lpNorm p (wall1Iter spec k g) := by ring
  linarith only [h2, hlhs, hrhs]

/-- **BARRIER 17b (`K_2` Besov Specialization)**: NO `B^s_{p,q}(ℤ_3)` (`s ≥ 0, p > 1`) contracts `K_2^k`! -/
theorem wall1_barrier17_K2_besov_nogo {s p : ℝ} (hs : 0 ≤ s) (hp : 1 < p) {k : ℕ} (hk : 1 ≤ k) (r₀ : ℕ)
    {γ : ℝ} (hγ : γ < (3 : ℝ) ^ (s * (k : ℝ)) * (wall1Moment k2Spec k p) ^ (1 / p)) :
    1 < (3 : ℝ) ^ (s * (k : ℝ)) * (wall1Moment k2Spec k p) ^ (1 / p) ∧
    ∃ (r : ℕ) (hr : 1 ≤ r) (g : Fin (3 ^ r) → ℝ),
      r₀ ≤ r ∧
      (∀ y, projPrev r hr g y = 0) ∧
      (∀ y, projPrev (r + k) (by omega) (k2Iter k g) y = 0) ∧
      0 < besovShellNorm s p r g ∧
      γ * besovShellNorm s p r g < besovShellNorm s p (r + k) (k2Iter k g) := by
  obtain ⟨hgt1, r, hr, g, hr0, hg0, hKg0, hpos, hamp⟩ :=
    wall1_barrier17_besov_nogo k2Spec hs hp hk (one_lt_wall1Moment k2Spec rfl rfl hk hp) r₀ hγ
  exact ⟨hgt1, r, hr, g, hr0, hg0, by simpa only [← wall1Iter_k2Spec_eq_k2Iter k g] using hKg0,
    hpos, by rwa [← wall1Iter_k2Spec_eq_k2Iter k g]⟩

/-- **BARRIER 17b (`K_3^{Syr}` Besov Specialization)**: NO `B^s_{p,q}(ℤ_3)` (`s ≥ 0, p > 1`) contracts `(K_3^{Syr})^k`! -/
theorem wall1_barrier17_Syr3_besov_nogo {s p : ℝ} (hs : 0 ≤ s) (hp : 1 < p) {k : ℕ} (hk : 1 ≤ k) (r₀ : ℕ)
    {γ : ℝ} (hγ : γ < (3 : ℝ) ^ (s * (k : ℝ)) * (wall1Moment syr3Spec k p) ^ (1 / p)) :
    1 < (3 : ℝ) ^ (s * (k : ℝ)) * (wall1Moment syr3Spec k p) ^ (1 / p) ∧
    ∃ (r : ℕ) (hr : 1 ≤ r) (g : Fin (3 ^ r) → ℝ),
      r₀ ≤ r ∧
      (∀ y, projPrev r hr g y = 0) ∧
      (∀ y, projPrev (r + k) (by omega) (wall1Iter syr3Spec k g) y = 0) ∧
      0 < besovShellNorm s p r g ∧
      γ * besovShellNorm s p r g < besovShellNorm s p (r + k) (wall1Iter syr3Spec k g) :=
  wall1_barrier17_besov_nogo syr3Spec hs hp hk (one_lt_wall1Moment syr3Spec rfl rfl hk hp) r₀ hγ

end Part1Barriers15To17

/-!
## Part 2 — Barriers 18 & 19 (`[CH1]` & `[CI1]`): High-Archimedean + Dyadic Exclusion No-Go
## & Exact 100%-Fourier-Flat Phase-Adversary Dichotomy
-/

section Part2Barriers18And19

/-!
### Section 2.1 — Normalized Discrete Fourier Transform on `Fin (3^m)` & Real Spectral Band Zeroing
-/

/-- Canonical bijection `ZMod (3^m) ≃ Fin (3^m)` preserving `.val` definitionally. -/
private def zmodFinEquiv (m : ℕ) : ZMod (3 ^ m) ≃ Fin (3 ^ m) where
  toFun x := ⟨x.val, ZMod.val_lt x⟩
  invFun y := (y.val : ZMod (3 ^ m))
  left_inv x := ZMod.natCast_zmod_val x
  right_inv y := Fin.ext (by dsimp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt y.isLt])

private theorem zmodFinEquiv_symm_val (m : ℕ) (y : Fin (3 ^ m)) :
    ((zmodFinEquiv m).symm y).val = y.val := by
  change ((y.val : ZMod (3 ^ m))).val = y.val
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt y.isLt]

/-- Canonical embedding of `f : Fin (3^m) → ℝ` as a complex-valued function on `ZMod (3^m)`. -/
noncomputable def toZModC (m : ℕ) (f : Fin (3 ^ m) → ℝ) (x : ZMod (3 ^ m)) : ℂ :=
  (f ⟨x.val, ZMod.val_lt x⟩ : ℂ)

/-- Normalized discrete Fourier coefficient `f̂(ξ) = 3^(-m) ∑_{x} f(x) e_m(ξ x)` on `ZMod (3^m)`. -/
noncomputable def dft3Avg (m : ℕ) (f : Fin (3 ^ m) → ℝ) (ξ : ZMod (3 ^ m)) : ℂ :=
  (((3 ^ m : ℕ) : ℂ)⁻¹) * dft3 m (toZModC m f) ξ

/-- Exact Fourier inversion for `dft3Avg` on `Fin (3^m)`. -/
theorem dft3Avg_inversion (m : ℕ) (f : Fin (3 ^ m) → ℝ) (y : Fin (3 ^ m)) :
    (f y : ℂ) =
      ∑ ξ : ZMod (3 ^ m), dft3Avg m f ξ * e3 m (-(ξ * (y.val : ZMod (3 ^ m)))) := by
  have hinv := dft3_inversion m (toZModC m f) (y.val : ZMod (3 ^ m))
  have hval : (y.val : ZMod (3 ^ m)).val = y.val := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt y.isLt]
  have hlhs : toZModC m f (y.val : ZMod (3 ^ m)) = (f y : ℂ) := by
    unfold toZModC; congr 2; exact Fin.ext hval
  rw [hlhs] at hinv
  rw [hinv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  unfold dft3Avg; ring

/-- Exact Plancherel identity for `dft3Avg`: `∑ ξ, ‖f̂(ξ)‖^2 = lpMeanPow 2 f`. -/
theorem dft3Avg_plancherel (m : ℕ) (f : Fin (3 ^ m) → ℝ) :
    ∑ ξ : ZMod (3 ^ m), ‖dft3Avg m f ξ‖ ^ 2 = lpMeanPow 2 f := by
  have hpl := dft3_plancherel m (toZModC m f)
  have h3m_pos : (0 : ℝ) < ((3 ^ m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have hnorm_dft : ∀ ξ : ZMod (3 ^ m),
      ‖dft3Avg m f ξ‖ ^ 2 = (((3 ^ m : ℕ) : ℝ) ^ 2)⁻¹ * ‖dft3 m (toZModC m f) ξ‖ ^ 2 := by
    intro ξ; unfold dft3Avg
    rw [norm_mul, mul_pow, norm_inv, Complex.norm_natCast, inv_pow]
  simp_rw [hnorm_dft, ← Finset.mul_sum, hpl]
  unfold lpMeanPow taoHaarAvg
  have hsum_eq : ∑ x : ZMod (3 ^ m), ‖toZModC m f x‖ ^ 2 = ∑ y : Fin (3 ^ m), |f y| ^ (2 : ℝ) := by
    refine Fintype.sum_equiv (zmodFinEquiv m) _ _ (fun x => ?_)
    unfold toZModC zmodFinEquiv
    dsimp only [Equiv.coe_fn_mk]
    rw [Complex.norm_real, Real.norm_eq_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hsum_eq]
  field_simp [h3m_pos.ne']

/-- Hermitian symmetry of `dft3Avg` for real-valued `f`: `f̂(-ξ) = conj(f̂(ξ))`. -/
theorem dft3Avg_neg (m : ℕ) (f : Fin (3 ^ m) → ℝ) (ξ : ZMod (3 ^ m)) :
    dft3Avg m f (-ξ) = starRingEnd ℂ (dft3Avg m f ξ) := by
  unfold dft3Avg dft3 toZModC
  rw [map_mul, map_inv₀, map_natCast, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul, Complex.conj_ofReal, e3_conj]
  congr 2; ring

theorem dft3Avg_zero (m : ℕ) (f : Fin (3 ^ m) → ℝ) :
    dft3Avg m f 0 = (taoHaarAvg f : ℂ) := by
  unfold dft3Avg dft3 toZModC taoHaarAvg
  simp only [zero_mul, e3_zero, mul_one, one_div]
  push_cast
  congr 1
  refine Fintype.sum_equiv (zmodFinEquiv m) _ _ (fun _ => rfl)

/-- Exact linearity of `dft3Avg`. -/
theorem dft3Avg_sub (m : ℕ) (f g : Fin (3 ^ m) → ℝ) (ξ : ZMod (3 ^ m)) :
    dft3Avg m (fun y => f y - g y) ξ = dft3Avg m f ξ - dft3Avg m g ξ := by
  unfold dft3Avg dft3 toZModC
  simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, mul_sub]

/-- Helper: `e3 m (3 * η * x)` is invariant under shifting `x` by `3^(m-1)` (`1 ≤ m`). -/
private theorem e3_three_mul_shift {m : ℕ} (hm : 1 ≤ m) (η x : ZMod (3 ^ m)) (c : ℕ) :
    e3 m (3 * η * (x + ((c * 3 ^ (m - 1) : ℕ) : ZMod (3 ^ m)))) = e3 m (3 * η * x) := by
  have hzero : (3 : ZMod (3 ^ m)) * ((c * 3 ^ (m - 1) : ℕ) : ZMod (3 ^ m)) = 0 := by
    push_cast
    have hpow : (3 : ZMod (3 ^ m)) * (3 : ZMod (3 ^ m)) ^ (m - 1) = ((3 ^ m : ℕ) : ZMod (3 ^ m)) := by
      rw [← pow_succ', Nat.sub_add_cancel hm]; push_cast; rfl
    calc (3 : ZMod (3 ^ m)) * ((c : ZMod (3 ^ m)) * (3 : ZMod (3 ^ m)) ^ (m - 1))
        = (c : ZMod (3 ^ m)) * ((3 : ZMod (3 ^ m)) * (3 : ZMod (3 ^ m)) ^ (m - 1)) := by ring
      _ = (c : ZMod (3 ^ m)) * ((3 ^ m : ℕ) : ZMod (3 ^ m)) := by rw [hpow]
      _ = 0 := by simp
  have harg : 3 * η * (x + ((c * 3 ^ (m - 1) : ℕ) : ZMod (3 ^ m))) = 3 * η * x := by
    calc 3 * η * (x + ((c * 3 ^ (m - 1) : ℕ) : ZMod (3 ^ m)))
        = 3 * η * x + η * ((3 : ZMod (3 ^ m)) * ((c * 3 ^ (m - 1) : ℕ) : ZMod (3 ^ m))) := by ring
      _ = 3 * η * x := by rw [hzero, mul_zero, add_zero]
  rw [harg]

/-- Exact characterization of `V_m` in Fourier space (`→` direction):
every `g ∈ V_m` (`projPrev m hm g = 0`) vanishes identically on `3 ∣ ξ` (`dft3Avg m g (3 * η) = 0`)! -/
theorem dft3Avg_three_mul_eq_zero_of_projPrev_zero {m : ℕ} (hm : 1 ≤ m)
    (g : Fin (3 ^ m) → ℝ) (hg : ∀ y, projPrev m hm g y = 0) (η : ZMod (3 ^ m)) :
    dft3Avg m g (3 * η) = 0 := by
  unfold dft3Avg dft3
  suffices hsum : ∑ x : ZMod (3 ^ m), toZModC m g x * e3 m (3 * η * x) = 0 by rw [hsum, mul_zero]
  have hpow : 3 ^ m = 3 * 3 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    exact pow_succ' 3 (m - 1)
  let e1 : Fin (3 ^ (m - 1)) × Fin 3 ≃ Fin (3 ^ m) :=
    { toFun := fun ⟨q, c⟩ => ⟨q.val + c.val * 3 ^ (m - 1), by
        have hq := q.isLt; have hc := c.isLt
        have : q.val + c.val * 3 ^ (m - 1) < (c.val + 1) * 3 ^ (m - 1) := by nlinarith
        have hle : (c.val + 1) * 3 ^ (m - 1) ≤ 3 * 3 ^ (m - 1) := Nat.mul_le_mul_right _ hc
        rw [hpow]; omega⟩
      invFun := fun y => (⟨y.val % 3 ^ (m - 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩,
        ⟨y.val / 3 ^ (m - 1), by
          have hy : y.val < 3 * 3 ^ (m - 1) := by rw [← hpow]; exact y.isLt
          exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr hy⟩)
      left_inv := fun ⟨q, c⟩ => by
        ext
        · dsimp only; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q.isLt]
        · dsimp only; rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt q.isLt, zero_add]
      right_inv := fun y => by ext; dsimp only; rw [mul_comm, Nat.mod_add_div] }
  let e : Fin (3 ^ (m - 1)) × Fin 3 ≃ ZMod (3 ^ m) := e1.trans (zmodFinEquiv m).symm
  rw [← Fintype.sum_equiv e (fun p => toZModC m g (e p) * e3 m (3 * η * e p)) _ (fun _ => rfl),
    Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun q _ => ?_
  have he_val : ∀ c : Fin 3, (e (q, c)).val = q.val + c.val * 3 ^ (m - 1) := fun c => by
    dsimp only [e, Equiv.trans_apply]
    rw [zmodFinEquiv_symm_val]; rfl
  have he_eq : ∀ c : Fin 3, e (q, c) = (q.val : ZMod (3 ^ m)) + ((c.val * 3 ^ (m - 1) : ℕ) : ZMod (3 ^ m)) := fun c => by
    have hv := he_val c
    rw [← ZMod.natCast_zmod_val (e (q, c)), hv, Nat.cast_add]
  have hchar : ∀ c : Fin 3, e3 m (3 * η * e (q, c)) = e3 m (3 * η * (q.val : ZMod (3 ^ m))) := fun c => by
    rw [he_eq c]; exact e3_three_mul_shift hm η (q.val : ZMod (3 ^ m)) c.val
  have hrew : ∑ c : Fin 3, toZModC m g (e (q, c)) * e3 m (3 * η * e (q, c)) =
      (∑ c : Fin 3, (g (e1 (q, c)) : ℂ)) * e3 m (3 * η * (q.val : ZMod (3 ^ m))) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [hchar c]; congr 1; unfold toZModC; congr 2; exact Fin.ext (he_val c)
  rw [hrew]
  have hcoset0 : ∑ c : Fin 3, g (e1 (q, c)) = 0 := by
    have hp0 := hg (e1 (q, 0))
    unfold projPrev at hp0
    have hsum_eq : ∑ t : Fin 3, g ⟨3 ^ (m - 1) * t.val + (e1 (q, 0)).val % 3 ^ (m - 1),
        by have hlt := Nat.mod_lt (e1 (q, 0)).val (Nat.pow_pos (by decide : 0 < 3) (n := m - 1))
           have ht := t.isLt
           calc 3 ^ (m - 1) * t.val + (e1 (q, 0)).val % 3 ^ (m - 1) < 3 ^ (m - 1) * (t.val + 1) := by nlinarith
             _ ≤ 3 ^ (m - 1) * 3 := Nat.mul_le_mul_left _ ht
             _ = 3 ^ m := by rw [hpow, mul_comm]⟩ = ∑ c : Fin 3, g (e1 (q, c)) := by
      refine Finset.sum_congr rfl fun c _ => congrArg g (Fin.ext ?_)
      change 3 ^ (m - 1) * c.val + (q.val + 0 * 3 ^ (m - 1)) % 3 ^ (m - 1) = q.val + c.val * 3 ^ (m - 1)
      rw [zero_mul, add_zero, Nat.mod_eq_of_lt q.isLt]; ring
    rw [hsum_eq] at hp0; linarith
  have hcosetC : ∑ c : Fin 3, (g (e1 (q, c)) : ℂ) = 0 := by exact_mod_cast hcoset0
  rw [hcosetC, zero_mul]

/-- Exact characterization of `V_m` in Fourier space (`←` direction):
if `dft3Avg m g (3 * η) = 0` for all `η`, then `projPrev m hm g = 0` (`g ∈ V_m`)! -/
theorem projPrev_eq_zero_of_dft3Avg_three_mul_zero {m : ℕ} (hm : 1 ≤ m)
    (g : Fin (3 ^ m) → ℝ) (hhat : ∀ η : ZMod (3 ^ m), dft3Avg m g (3 * η) = 0)
    (y : Fin (3 ^ m)) : projPrev m hm g y = 0 := by
  have hpow : 3 ^ m = 3 * 3 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    exact pow_succ' 3 (m - 1)
  suffices hC : (projPrev m hm g y : ℂ) = 0 by exact_mod_cast hC
  unfold projPrev
  push_cast
  have hinv : ∀ t : Fin 3,
      (g ⟨3 ^ (m - 1) * t.val + y.val % 3 ^ (m - 1), by
        have hlt := Nat.mod_lt y.val (Nat.pow_pos (by decide : 0 < 3) (n := m - 1))
        have ht := t.isLt
        calc 3 ^ (m - 1) * t.val + y.val % 3 ^ (m - 1) < 3 ^ (m - 1) * (t.val + 1) := by nlinarith
          _ ≤ 3 ^ (m - 1) * 3 := Nat.mul_le_mul_left _ ht
          _ = 3 ^ m := by rw [hpow, mul_comm]⟩ : ℂ) =
      ∑ ξ : ZMod (3 ^ m), dft3Avg m g ξ *
        e3 m (-(ξ * ((y.val % 3 ^ (m - 1) : ℕ) : ZMod (3 ^ m)))) *
        e3 m (-(ξ * ((3 ^ (m - 1) : ℕ) : ZMod (3 ^ m)))) ^ t.val := by
    intro t
    rw [dft3Avg_inversion m g]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [mul_assoc]; congr 1
    have hpow_e : e3 m (-(ξ * ((3 ^ (m - 1) : ℕ) : ZMod (3 ^ m)))) ^ t.val =
        e3 m (-((t.val : ZMod (3 ^ m)) * (ξ * ((3 ^ (m - 1) : ℕ) : ZMod (3 ^ m))))) := by
      clear * -; induction t.val with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ih, ← e3_add]; congr 1; push_cast; ring
    rw [hpow_e, ← e3_add]; congr 1; push_cast; ring
  simp_rw [hinv]
  rw [Finset.sum_comm]
  suffices hzero : ∑ ξ : ZMod (3 ^ m),
      ∑ t : Fin 3, dft3Avg m g ξ * e3 m (-(ξ * ((y.val % 3 ^ (m - 1) : ℕ) : ZMod (3 ^ m)))) *
        e3 m (-(ξ * ((3 ^ (m - 1) : ℕ) : ZMod (3 ^ m)))) ^ t.val = 0 by rw [hzero, mul_zero]
  refine Finset.sum_eq_zero fun ξ _ => ?_
  rw [← Finset.mul_sum]
  by_cases h3 : 3 ∣ ξ.val
  · obtain ⟨q, hq⟩ := h3
    have hξ : ξ = 3 * (q : ZMod (3 ^ m)) := by
      rw [← ZMod.natCast_zmod_val ξ, hq, Nat.cast_mul]; norm_num
    rw [hξ, hhat, zero_mul, zero_mul]
  · -- When `3 ∤ ξ.val`, `ω := e3 m (-(ξ * 3^(m-1)))` satisfies `ω ≠ 1` and `ω^3 = 1`, so `1 + ω + ω^2 = 0`!
    let ω : ℂ := e3 m (-(ξ * ((3 ^ (m - 1) : ℕ) : ZMod (3 ^ m))))
    have hω3 : ω ^ 3 = 1 := by
      have h3m : (3 : ZMod (3 ^ m)) * ((3 ^ (m - 1) : ℕ) : ZMod (3 ^ m)) = 0 := by
        have : (3 : ZMod (3 ^ m)) * ((3 ^ (m - 1) : ℕ) : ZMod (3 ^ m)) = ((3 ^ m : ℕ) : ZMod (3 ^ m)) := by
          rw [hpow, Nat.cast_mul]; norm_num
        rw [this, ZMod.natCast_self]
      have hcube : ∀ z : ℂ, z ^ 3 = z * z * z := fun z => by ring
      rw [hcube]
      dsimp only [ω]
      rw [← e3_add, ← e3_add]
      have hsum3 : -(ξ * ((3 ^ (m - 1) : ℕ) : ZMod (3 ^ m))) + -(ξ * ((3 ^ (m - 1) : ℕ) : ZMod (3 ^ m))) +
          -(ξ * ((3 ^ (m - 1) : ℕ) : ZMod (3 ^ m))) = 0 := by
        calc _ = -ξ * ((3 : ZMod (3 ^ m)) * ((3 ^ (m - 1) : ℕ) : ZMod (3 ^ m))) := by ring
          _ = 0 := by rw [h3m, mul_zero]
      rw [hsum3, e3_zero]
    have hω_ne1 : ω ≠ 1 := by
      apply e3_ne_one_of_ne_zero
      intro h0
      have hpos0 : ξ * ((3 ^ (m - 1) : ℕ) : ZMod (3 ^ m)) = 0 := neg_eq_zero.mp h0
      let kξ : ℕ := ξ.val
      have hnat : ((kξ * 3 ^ (m - 1) : ℕ) : ZMod (3 ^ m)) = 0 := by
        dsimp only [kξ]; rw [Nat.cast_mul, ZMod.natCast_zmod_val]; exact hpos0
      have hdvd : 3 ^ m ∣ kξ * 3 ^ (m - 1) := (ZMod.natCast_eq_zero_iff _ _).mp hnat
      rw [hpow] at hdvd
      exact h3 (Nat.dvd_of_mul_dvd_mul_right (Nat.pow_pos (by decide)) hdvd)
    have hsum_ω : ∑ t : Fin 3, ω ^ t.val = 0 := by
      rw [Fin.sum_univ_three]
      have hmul : (ω - 1) * (ω ^ 0 + ω ^ 1 + ω ^ 2) = ω ^ 3 - 1 := by ring
      rw [hω3, sub_self] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hω_ne1)
    rw [hsum_ω, mul_zero]

/-- Exact Fourier formula for `projVrAt`: `dft3Avg m (projVrAt m hm f) ξ` equals `0` if `3 ∣ ξ.val`
and `dft3Avg m f ξ` otherwise! Hence `‖dft3Avg m (projVrAt m hm f) ξ‖ ≤ ‖dft3Avg m f ξ‖`! -/
theorem dft3Avg_projPrev_of_not_three_dvd {m : ℕ} (hm : 1 ≤ m) (f : Fin (3 ^ m) → ℝ)
    {ξ : ZMod (3 ^ m)} (h3 : ¬ (3 ∣ ξ.val)) :
    dft3Avg m (projPrev m hm f) ξ = 0 := by
  unfold dft3Avg dft3
  suffices hsum : ∑ x : ZMod (3 ^ m), toZModC m (projPrev m hm f) x * e3 m (ξ * x) = 0 by rw [hsum, mul_zero]
  have hpow : 3 ^ m = 3 * 3 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    exact pow_succ' 3 (m - 1)
  let e1 : Fin (3 ^ (m - 1)) × Fin 3 ≃ Fin (3 ^ m) :=
    { toFun := fun ⟨q, c⟩ => ⟨q.val + c.val * 3 ^ (m - 1), by
        have hq := q.isLt; have hc := c.isLt
        have : q.val + c.val * 3 ^ (m - 1) < (c.val + 1) * 3 ^ (m - 1) := by nlinarith
        have hle : (c.val + 1) * 3 ^ (m - 1) ≤ 3 * 3 ^ (m - 1) := Nat.mul_le_mul_right _ hc
        rw [hpow]; omega⟩
      invFun := fun y => (⟨y.val % 3 ^ (m - 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩,
        ⟨y.val / 3 ^ (m - 1), by
          have hy : y.val < 3 * 3 ^ (m - 1) := by rw [← hpow]; exact y.isLt
          exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr hy⟩)
      left_inv := fun ⟨q, c⟩ => by
        ext
        · dsimp only; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q.isLt]
        · dsimp only; rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt q.isLt, zero_add]
      right_inv := fun y => by ext; dsimp only; rw [mul_comm, Nat.mod_add_div] }
  let e : Fin (3 ^ (m - 1)) × Fin 3 ≃ ZMod (3 ^ m) := e1.trans (zmodFinEquiv m).symm
  rw [← Fintype.sum_equiv e (fun p => toZModC m (projPrev m hm f) (e p) * e3 m (ξ * e p)) _ (fun _ => rfl),
    Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun q _ => ?_
  have he_val : ∀ c : Fin 3, (e (q, c)).val = q.val + c.val * 3 ^ (m - 1) := fun c => by
    dsimp only [e, Equiv.trans_apply]
    rw [zmodFinEquiv_symm_val]; rfl
  have hprev_const : ∀ c : Fin 3, toZModC m (projPrev m hm f) (e (q, c)) =
      toZModC m (projPrev m hm f) (e (q, 0)) := fun c => by
    unfold toZModC projPrev
    congr 1; congr 1
    refine Finset.sum_congr rfl fun t _ => congrArg f (Fin.ext ?_)
    change 3 ^ (m - 1) * t.val + (e (q, c)).val % 3 ^ (m - 1) =
      3 ^ (m - 1) * t.val + (e (q, 0)).val % 3 ^ (m - 1)
    rw [he_val c, he_val 0, Fin.val_zero, Nat.add_mul_mod_self_right, zero_mul, add_zero]
  let ω : ℂ := e3 m (ξ * ((3 ^ (m - 1) : ℕ) : ZMod (3 ^ m)))
  have hchar : ∀ c : Fin 3, e3 m (ξ * e (q, c)) = e3 m (ξ * (q.val : ZMod (3 ^ m))) * ω ^ c.val := fun c => by
    have he_eq : e (q, c) = (q.val : ZMod (3 ^ m)) + ((c.val : ZMod (3 ^ m)) * ((3 ^ (m - 1) : ℕ) : ZMod (3 ^ m))) := by
      rw [← ZMod.natCast_zmod_val (e (q, c)), he_val c]; push_cast; rfl
    have hpow_e : ω ^ c.val = e3 m ((c.val : ZMod (3 ^ m)) * (ξ * ((3 ^ (m - 1) : ℕ) : ZMod (3 ^ m)))) := by
      dsimp only [ω]; clear * -; induction c.val with
      | zero => simp
      | succ n ih => rw [pow_succ, ih, ← e3_add]; congr 1; push_cast; ring
    rw [he_eq, hpow_e, ← e3_add]; congr 1; ring
  have hrew : ∑ c : Fin 3, toZModC m (projPrev m hm f) (e (q, c)) * e3 m (ξ * e (q, c)) =
      (toZModC m (projPrev m hm f) (e (q, 0)) * e3 m (ξ * (q.val : ZMod (3 ^ m)))) * ∑ c : Fin 3, ω ^ c.val := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [hprev_const c, hchar c]; ring
  rw [hrew]
  have hω3 : ω ^ 3 = 1 := by
    have hcube : ∀ z : ℂ, z ^ 3 = z * z * z := fun z => by ring
    rw [hcube]
    dsimp only [ω]
    rw [← e3_add, ← e3_add]
    have h3m : (3 : ZMod (3 ^ m)) * ((3 ^ (m - 1) : ℕ) : ZMod (3 ^ m)) = 0 := by
      have : (3 : ZMod (3 ^ m)) * ((3 ^ (m - 1) : ℕ) : ZMod (3 ^ m)) = ((3 ^ m : ℕ) : ZMod (3 ^ m)) := by
        rw [hpow, Nat.cast_mul]; norm_num
      rw [this, ZMod.natCast_self]
    have hsum3 : ξ * ((3 ^ (m - 1) : ℕ) : ZMod (3 ^ m)) + ξ * ((3 ^ (m - 1) : ℕ) : ZMod (3 ^ m)) +
        ξ * ((3 ^ (m - 1) : ℕ) : ZMod (3 ^ m)) = 0 := by
      calc _ = ξ * ((3 : ZMod (3 ^ m)) * ((3 ^ (m - 1) : ℕ) : ZMod (3 ^ m))) := by ring
        _ = 0 := by rw [h3m, mul_zero]
    rw [hsum3, e3_zero]
  have hω_ne1 : ω ≠ 1 := by
    apply e3_ne_one_of_ne_zero
    intro h0
    let kξ : ℕ := ξ.val
    have hnat : ((kξ * 3 ^ (m - 1) : ℕ) : ZMod (3 ^ m)) = 0 := by
      dsimp only [kξ]; rw [Nat.cast_mul, ZMod.natCast_zmod_val]; exact h0
    have hdvd : 3 ^ m ∣ kξ * 3 ^ (m - 1) := (ZMod.natCast_eq_zero_iff _ _).mp hnat
    rw [hpow] at hdvd
    exact h3 (Nat.dvd_of_mul_dvd_mul_right (Nat.pow_pos (by decide)) hdvd)
  have hsum_ω : ∑ c : Fin 3, ω ^ c.val = 0 := by
    rw [Fin.sum_univ_three]
    have hmul : (ω - 1) * (ω ^ 0 + ω ^ 1 + ω ^ 2) = ω ^ 3 - 1 := by ring
    rw [hω3, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hω_ne1)
  rw [hsum_ω, mul_zero]

theorem norm_dft3Avg_projVrAt_le {m : ℕ} (hm : 1 ≤ m) (f : Fin (3 ^ m) → ℝ) (ξ : ZMod (3 ^ m)) :
    ‖dft3Avg m (projVrAt m hm f) ξ‖ ≤ ‖dft3Avg m f ξ‖ := by
  by_cases h3 : 3 ∣ ξ.val
  · obtain ⟨q, hq⟩ := h3
    have hξ : ξ = 3 * (q : ZMod (3 ^ m)) := by rw [← ZMod.natCast_zmod_val ξ, hq, Nat.cast_mul]; norm_num
    have hproj0 : ∀ y, projPrev m hm (projVrAt m hm f) y = 0 := fun y => by
      have hpm := projMod_projVrAt (m := m - 1) (d := m) (by omega) f y
      have heq : projPrev m hm (projVrAt m hm f) y = projMod (m - 1) m (by omega) (projVrAt m hm f) y := by
        unfold projPrev projMod
        have hsub : m - (m - 1) = 1 := by omega
        have h31 : ((3 ^ (m - (m - 1)) : ℕ) : ℝ) = 3 := by rw [hsub]; norm_num
        rw [h31]; congr 1
        let e : Fin 3 ≃ Fin (3 ^ (m - (m - 1))) := finCongr (by rw [hsub]; norm_num)
        exact Fintype.sum_equiv e _ _ (fun j => congrArg (projVrAt m hm f) (Fin.ext rfl))
      rw [heq, hpm]
    rw [hξ, dft3Avg_three_mul_eq_zero_of_projPrev_zero hm _ hproj0, norm_zero]
    exact norm_nonneg _
  · have hsub : dft3Avg m (projVrAt m hm f) ξ = dft3Avg m f ξ - dft3Avg m (projPrev m hm f) ξ :=
      dft3Avg_sub m f (projPrev m hm f) ξ
    rw [hsub, dft3Avg_projPrev_of_not_three_dvd hm f h3, sub_zero]

/-- Symmetric circular distance `dist_T(ξ, 0) = min(ξ.val, 3^m - ξ.val)` on `ZMod (3^m)`. -/
def circDist (m : ℕ) (ξ : ZMod (3 ^ m)) : ℕ :=
  min ξ.val (3 ^ m - ξ.val)

theorem circDist_neg (m : ℕ) (ξ : ZMod (3 ^ m)) : circDist m (-ξ) = circDist m ξ := by
  unfold circDist
  by_cases h0 : ξ = 0
  · subst h0; simp
  · have hpos : 0 < ξ.val := Nat.pos_of_ne_zero (fun h => h0 (by rw [← ZMod.natCast_zmod_val ξ, h]; simp))
    have hlt : ξ.val < 3 ^ m := ZMod.val_lt ξ
    have hneg : (-ξ).val = 3 ^ m - ξ.val := by
      rw [ZMod.neg_val', Nat.mod_eq_of_lt (by omega)]
    rw [hneg, Nat.sub_sub_self hlt.le, min_comm]

theorem circDist_eq_zero_iff (m : ℕ) (ξ : ZMod (3 ^ m)) : circDist m ξ = 0 ↔ ξ = 0 := by
  unfold circDist
  have hlt : ξ.val < 3 ^ m := ZMod.val_lt ξ
  constructor
  · intro h
    have hcases : ξ.val = 0 ∨ 3 ^ m - ξ.val = 0 := by omega
    rcases hcases with h0 | h1
    · rw [← ZMod.natCast_zmod_val ξ, h0]; simp
    · omega
  · intro h; subst h; simp

theorem circDist_triangle (m : ℕ) (ξ η : ZMod (3 ^ m)) :
    circDist m (ξ + η) ≤ circDist m ξ + circDist m η := by
  unfold circDist
  have hξ := ZMod.val_lt ξ
  have hη := ZMod.val_lt η
  have hsum : (ξ + η).val = (ξ.val + η.val) % 3 ^ m := ZMod.val_add ξ η
  by_cases hlt : ξ.val + η.val < 3 ^ m
  · rw [hsum, Nat.mod_eq_of_lt hlt]; omega
  · have hmod : (ξ.val + η.val) % 3 ^ m = ξ.val + η.val - 3 ^ m := by
      have hge : 3 ^ m ≤ ξ.val + η.val := by omega
      have hlt2 : ξ.val + η.val - 3 ^ m < 3 ^ m := by omega
      conv_lhs => rw [show ξ.val + η.val = 3 ^ m + (ξ.val + η.val - 3 ^ m) by omega]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]
    rw [hsum, hmod]; omega

/-- Low-Archimedean frequency band `S_low(B) := {ξ : ZMod (3^m) | circDist m ξ < B}`. -/
def isLowFreq (m : ℕ) (B : ℝ) (ξ : ZMod (3 ^ m)) : Prop :=
  (circDist m ξ : ℝ) < B

/-- Dyadic frequency set `S_dyad := {ξ : ZMod (3^m) | ∃ j, 2^j < 3^m ∧ ξ = ± 2^j}`. -/
def isDyadicFreq (m : ℕ) (ξ : ZMod (3 ^ m)) : Prop :=
  ∃ j : ℕ, 2 ^ j < 3 ^ m ∧ (ξ = ((2 ^ j : ℕ) : ZMod (3 ^ m)) ∨ ξ = -((2 ^ j : ℕ) : ZMod (3 ^ m)))

theorem isLowFreq_neg (m : ℕ) (B : ℝ) (ξ : ZMod (3 ^ m)) :
    isLowFreq m B (-ξ) ↔ isLowFreq m B ξ := by
  unfold isLowFreq; rw [circDist_neg]

theorem isDyadicFreq_neg (m : ℕ) (ξ : ZMod (3 ^ m)) :
    isDyadicFreq m (-ξ) ↔ isDyadicFreq m ξ := by
  unfold isDyadicFreq
  constructor <;> rintro ⟨j, hj, h | h⟩ <;> refine ⟨j, hj, ?_⟩
  · right; exact neg_eq_iff_eq_neg.mp h
  · left; exact neg_inj.mp h
  · right; rw [h]
  · left; rw [h, neg_neg]

/-- Real spectral projection onto any conjugation-symmetric frequency subset `S : ZMod (3^m) → Prop`. -/
noncomputable def bandPart (m : ℕ) (S : ZMod (3 ^ m) → Prop) (f : Fin (3 ^ m) → ℝ) (y : Fin (3 ^ m)) : ℝ := by
  classical
  exact (∑ ξ : ZMod (3 ^ m), if S ξ then dft3Avg m f ξ * e3 m (-(ξ * (y.val : ZMod (3 ^ m)))) else 0).re

/-- Exact complex identity for `bandPart` when `S` is conjugation-symmetric (`S (-ξ) ↔ S ξ`),
plus exact Fourier coefficients and `L^∞` / `L^p` norm bound! -/
theorem bandPart_ofReal {m : ℕ} {S : ZMod (3 ^ m) → Prop} (hS : ∀ ξ, S (-ξ) ↔ S ξ)
    (f : Fin (3 ^ m) → ℝ) (y : Fin (3 ^ m)) :
    (bandPart m S f y : ℂ) = by
      classical
      exact ∑ ξ : ZMod (3 ^ m), if S ξ then dft3Avg m f ξ * e3 m (-(ξ * (y.val : ZMod (3 ^ m)))) else 0 := by
  classical
  set z : ℂ := ∑ ξ : ZMod (3 ^ m), if S ξ then dft3Avg m f ξ * e3 m (-(ξ * (y.val : ZMod (3 ^ m)))) else 0
  have hconj : starRingEnd ℂ z = z := by
    dsimp only [z]
    rw [map_sum]
    have hreidx : ∑ ξ : ZMod (3 ^ m),
        starRingEnd ℂ (if S ξ then dft3Avg m f ξ * e3 m (-(ξ * (y.val : ZMod (3 ^ m)))) else 0) =
        ∑ ξ : ZMod (3 ^ m),
        starRingEnd ℂ (if S (-ξ) then dft3Avg m f (-ξ) * e3 m (-((-ξ) * (y.val : ZMod (3 ^ m)))) else 0) :=
      (Fintype.sum_equiv (Equiv.neg (ZMod (3 ^ m))) _ _ (fun _ => rfl)).symm
    rw [hreidx]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    simp only [hS ξ]
    split_ifs
    · rw [map_mul, dft3Avg_neg, starRingEnd_self_apply, e3_conj]
      congr 2; ring
    · simp
  have him : z.im = 0 := by
    have := congrArg Complex.im hconj
    simp at this; linarith
  change (z.re : ℂ) = z
  exact Complex.ext (by simp) (by simp [him])

theorem dft3Avg_bandPart {m : ℕ} {S : ZMod (3 ^ m) → Prop} (hS : ∀ ξ, S (-ξ) ↔ S ξ)
    (f : Fin (3 ^ m) → ℝ) (η : ZMod (3 ^ m)) :
    dft3Avg m (bandPart m S f) η = by
      classical exact if S η then dft3Avg m f η else 0 := by
  classical
  unfold dft3Avg dft3 toZModC
  have hpt : ∀ x : ZMod (3 ^ m),
      (bandPart m S f ⟨x.val, ZMod.val_lt x⟩ : ℂ) * e3 m (η * x) =
      ∑ ξ : ZMod (3 ^ m), (if S ξ then dft3Avg m f ξ else 0) * e3 m ((η - ξ) * x) := by
    intro x
    rw [bandPart_ofReal hS f ⟨x.val, ZMod.val_lt x⟩, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    split_ifs
    · rw [mul_assoc, ← e3_add]; congr 2; simp only [ZMod.natCast_zmod_val]; ring
    · simp
  simp_rw [hpt]
  rw [Finset.sum_comm]
  have hinner : ∀ ξ : ZMod (3 ^ m),
      ∑ x : ZMod (3 ^ m), (if S ξ then dft3Avg m f ξ else 0) * e3 m ((η - ξ) * x) =
      (if S ξ then dft3Avg m f ξ else 0) * (if η - ξ = 0 then ((3 ^ m : ℕ) : ℂ) else 0) := by
    intro ξ; rw [← Finset.mul_sum, sum_e3_eq]
  simp_rw [hinner]
  rw [Finset.sum_eq_single η]
  · simp only [sub_self, ↓reduceIte]
    have hne : ((3 ^ m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pow_pos (by decide)).ne'
    by_cases hη : S η
    · simp only [hη, ↓reduceIte]
      unfold dft3Avg dft3 toZModC
      field_simp [hne]
    · simp only [hη, ↓reduceIte, zero_mul, mul_zero]
  · intro ξ _ hne
    have hsub : η - ξ ≠ 0 := sub_ne_zero.mpr hne.symm
    simp [hsub]
  · intro h; exact absurd (Finset.mem_univ η) h

theorem lpNorm_bandPart_le {m : ℕ} {S : ZMod (3 ^ m) → Prop} (hS : ∀ ξ, S (-ξ) ↔ S ξ)
    {p : ℝ} (hp : 0 < p) (f : Fin (3 ^ m) → ℝ)
    (T : Finset (ZMod (3 ^ m))) (hST : ∀ ξ, S ξ → ξ ∈ T) :
    lpNorm p (bandPart m S f) ≤ ∑ ξ ∈ T, ‖dft3Avg m f ξ‖ := by
  classical
  set B_sum : ℝ := ∑ ξ ∈ T, ‖dft3Avg m f ξ‖
  have hB_nn : 0 ≤ B_sum := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hpt : ∀ y : Fin (3 ^ m), |bandPart m S f y| ≤ B_sum := by
    intro y
    have hnorm : |bandPart m S f y| = ‖(bandPart m S f y : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, bandPart_ofReal hS f y]
    calc ‖∑ ξ : ZMod (3 ^ m), if S ξ then dft3Avg m f ξ * e3 m (-(ξ * (y.val : ZMod (3 ^ m)))) else 0‖
        ≤ ∑ ξ : ZMod (3 ^ m), ‖if S ξ then dft3Avg m f ξ * e3 m (-(ξ * (y.val : ZMod (3 ^ m)))) else 0‖ :=
          norm_sum_le _ _
      _ = ∑ ξ ∈ Finset.univ.filter S, ‖dft3Avg m f ξ‖ := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun ξ _ => ?_
          split_ifs
          · rw [norm_mul, e3_norm, mul_one]
          · simp
      _ ≤ B_sum := Finset.sum_le_sum_of_subset_of_nonneg
          (fun ξ hξ => hST ξ (Finset.mem_filter.mp hξ).2) (fun _ _ _ => norm_nonneg _)
  have hmean : lpMeanPow p (bandPart m S f) ≤ B_sum ^ p := by
    unfold lpMeanPow taoHaarAvg
    have h3m_pos : (0 : ℝ) < ((3 ^ m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    calc (1 / ((3 ^ m : ℕ) : ℝ)) * ∑ y : Fin (3 ^ m), |bandPart m S f y| ^ p
        ≤ (1 / ((3 ^ m : ℕ) : ℝ)) * ∑ _y : Fin (3 ^ m), B_sum ^ p := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum fun y _ => Real.rpow_le_rpow (abs_nonneg _) (hpt y) hp.le
      _ = B_sum ^ p := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [h3m_pos.ne']
  unfold lpNorm
  calc (lpMeanPow p (bandPart m S f)) ^ (1 / p)
      ≤ (B_sum ^ p) ^ (1 / p) := Real.rpow_le_rpow (lpMeanPow_nonneg p _) hmean (by positivity)
    _ = B_sum := by rw [← Real.rpow_mul hB_nn, mul_one_div_cancel hp.ne', Real.rpow_one]

/-!
### Section 2.2 — Barrier 18 (`[CH1]`): High-Archimedean + Dyadic Exclusion No-Go
-/

/-- Exact Jordan lower bound on `‖e3 m η - 1‖ ≥ 4 * circDist m η / 3^m` (`π` cancels identically!). -/
theorem norm_e3_sub_one_ge (m : ℕ) (η : ZMod (3 ^ m)) :
    4 * (circDist m η : ℝ) / ((3 ^ m : ℕ) : ℝ) ≤ ‖e3 m η - 1‖ := by
  have h3m_pos : (0 : ℝ) < ((3 ^ m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  -- Work with `η` or `-η` so `θ := 2π * circDist m η / 3^m ∈ [0, π]`:
  have hsymm : ‖e3 m (-η) - 1‖ = ‖e3 m η - 1‖ := by
    have hmul : ‖e3 m η‖ * ‖e3 m (-η) - 1‖ = ‖e3 m η * (e3 m (-η) - 1)‖ := (norm_mul _ _).symm
    rw [e3_norm, one_mul, mul_sub, ← e3_add, add_neg_cancel, e3_zero, mul_one,
      norm_sub_rev (1 : ℂ) (e3 m η)] at hmul
    exact hmul
  have hchoose : ∃ ξ : ZMod (3 ^ m), ξ.val = circDist m η ∧ ‖e3 m ξ - 1‖ = ‖e3 m η - 1‖ := by
    unfold circDist
    by_cases hle : η.val ≤ 3 ^ m - η.val
    · exact ⟨η, by rw [min_eq_left hle], rfl⟩
    · have hlt : η.val < 3 ^ m := ZMod.val_lt η
      have hpos : 0 < η.val := by omega
      refine ⟨-η, ?_, hsymm⟩
      rw [ZMod.neg_val', Nat.mod_eq_of_lt (by omega), min_eq_right (le_of_not_ge hle)]
  obtain ⟨ξ, hξ_val, hξ_norm⟩ := hchoose
  rw [← hξ_norm]
  let θ : ℝ := 2 * Real.pi * (ξ.val : ℝ) / ((3 ^ m : ℕ) : ℝ)
  have hθ_nn : 0 ≤ θ := by positivity
  have hξ_half : 2 * ξ.val ≤ 3 ^ m := by
    have hlt : η.val < 3 ^ m := ZMod.val_lt η
    have h1 : circDist m η ≤ 3 ^ m - η.val := min_le_right _ _
    have h2 : circDist m η ≤ η.val := min_le_left _ _
    omega
  have hhalf_le : θ / 2 ≤ Real.pi / 2 := by
    dsimp only [θ]
    have hξ_le : (ξ.val : ℝ) / ((3 ^ m : ℕ) : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ h3m_pos (by norm_num)]
      exact_mod_cast (show ξ.val * 2 ≤ 1 * 3 ^ m by omega)
    have hrew : 2 * Real.pi * (ξ.val : ℝ) / ((3 ^ m : ℕ) : ℝ) / 2 = Real.pi * ((ξ.val : ℝ) / ((3 ^ m : ℕ) : ℝ)) := by ring
    rw [hrew]
    nlinarith [Real.pi_pos]
  -- Exact identity `‖exp(i θ) - 1‖ = 2 * |sin(θ / 2)|` via `exp(i θ) - 1 = exp(i θ/2) * (2 i sin(θ/2))`:
  have hexp_norm : ‖e3 m ξ - 1‖ = 2 * |Real.sin (θ / 2)| := by
    rw [e3_eq_exp_ofReal]
    have hfac : Complex.exp (↑θ * Complex.I) - 1 =
        Complex.exp (↑(θ / 2) * Complex.I) * (Complex.exp (↑(θ / 2) * Complex.I) - Complex.exp (↑(-(θ / 2)) * Complex.I)) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      · congr 1; push_cast; ring
      · rw [show ↑(θ / 2) * Complex.I + ↑(-(θ / 2)) * Complex.I = (0 : ℂ) by push_cast; ring, Complex.exp_zero]
    have hsin : Complex.exp (↑(θ / 2) * Complex.I) - Complex.exp (↑(-(θ / 2)) * Complex.I) =
        2 * Complex.I * (Real.sin (θ / 2) : ℂ) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I]
      simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
      rw [← Complex.ofReal_sin]; ring
    have hθ_eq : 2 * Real.pi * (ξ.val : ℝ) / ((3 ^ m : ℕ) : ℝ) = θ := rfl
    rw [hθ_eq, hfac, hsin, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
  rw [hexp_norm]
  have hjordan : 2 / Real.pi * (θ / 2) ≤ Real.sin (θ / 2) := Real.mul_le_sin (by positivity) hhalf_le
  have hsin_nn : 0 ≤ Real.sin (θ / 2) := le_trans (by positivity) hjordan
  rw [abs_of_nonneg hsin_nn]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hcancel : 2 * (2 / Real.pi * (θ / 2)) = 4 * (circDist m η : ℝ) / ((3 ^ m : ℕ) : ℝ) := by
    dsimp only [θ]; rw [hξ_val]; field_simp [hpi, h3m_pos.ne']; ring
  linarith

/-- Telescoping geometric-sum bound for any contiguous interval `Ico lo hi`:
`‖∑_{y ∈ Ico lo hi} e3 m (η * y)‖ ≤ 3^m / (2 * circDist m η)` for EVERY `η ≠ 0`! -/
theorem norm_sum_e3_Ico_le {m lo hi : ℕ} {η : ZMod (3 ^ m)} (hη : η ≠ 0) :
    ‖∑ y ∈ Finset.Ico lo hi, e3 m (η * (y : ZMod (3 ^ m)))‖ ≤
      ((3 ^ m : ℕ) : ℝ) / (2 * (circDist m η : ℝ)) := by
  have hdist_pos : (0 : ℝ) < (circDist m η : ℝ) := by
    have : circDist m η ≠ 0 := fun h => hη ((circDist_eq_zero_iff m η).mp h)
    exact_mod_cast Nat.pos_of_ne_zero this
  have h3m_pos : (0 : ℝ) < ((3 ^ m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have hden_ge := norm_e3_sub_one_ge m η
  have hden_pos : 0 < ‖e3 m η - 1‖ := lt_of_lt_of_le (by positivity) hden_ge
  -- Telescoping: `(e3 m η - 1) * ∑_{y=lo}^{hi-1} e3 m (η * y) = e3 m (η * hi) - e3 m (η * lo)` (if `lo ≤ hi`):
  have htel_le : ‖(e3 m η - 1) * ∑ y ∈ Finset.Ico lo hi, e3 m (η * (y : ZMod (3 ^ m)))‖ ≤ 2 := by
    by_cases hle : lo ≤ hi
    · have htel : (e3 m η - 1) * ∑ y ∈ Finset.Ico lo hi, e3 m (η * (y : ZMod (3 ^ m))) =
          e3 m (η * (hi : ZMod (3 ^ m))) - e3 m (η * (lo : ZMod (3 ^ m))) := by
        rw [Finset.mul_sum]
        have hstep : ∀ y : ℕ, (e3 m η - 1) * e3 m (η * (y : ZMod (3 ^ m))) =
            e3 m (η * ((y + 1 : ℕ) : ZMod (3 ^ m))) - e3 m (η * (y : ZMod (3 ^ m))) := by
          intro y; rw [sub_mul, one_mul, ← e3_add]; congr 2; push_cast; ring
        simp_rw [hstep]
        exact Finset.sum_Ico_sub (f := fun y : ℕ => e3 m (η * (y : ZMod (3 ^ m)))) hle
      rw [htel]
      calc ‖e3 m (η * (hi : ZMod (3 ^ m))) - e3 m (η * (lo : ZMod (3 ^ m)))‖
          ≤ ‖e3 m (η * (hi : ZMod (3 ^ m)))‖ + ‖e3 m (η * (lo : ZMod (3 ^ m)))‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [e3_norm, e3_norm]
        _ = 2 := by norm_num
    · have hemp : Finset.Ico lo hi = ∅ := Finset.Ico_eq_empty_of_le (le_of_not_ge hle)
      rw [hemp, Finset.sum_empty, mul_zero, norm_zero]; norm_num
  rw [norm_mul] at htel_le
  have h1 : 4 * (circDist m η : ℝ) / ((3 ^ m : ℕ) : ℝ) *
      ‖∑ y ∈ Finset.Ico lo hi, e3 m (η * (y : ZMod (3 ^ m)))‖ ≤ 2 :=
    le_trans (mul_le_mul_of_nonneg_right hden_ge (norm_nonneg _)) htel_le
  have h1' : (4 * (circDist m η : ℝ) *
      ‖∑ y ∈ Finset.Ico lo hi, e3 m (η * (y : ZMod (3 ^ m)))‖) / ((3 ^ m : ℕ) : ℝ) ≤ 2 := by
    have heq : (4 * (circDist m η : ℝ) *
        ‖∑ y ∈ Finset.Ico lo hi, e3 m (η * (y : ZMod (3 ^ m)))‖) / ((3 ^ m : ℕ) : ℝ) =
        4 * (circDist m η : ℝ) / ((3 ^ m : ℕ) : ℝ) *
        ‖∑ y ∈ Finset.Ico lo hi, e3 m (η * (y : ZMod (3 ^ m)))‖ := by ring
    rw [heq]; exact h1
  have hmul : 4 * (circDist m η : ℝ) * ‖∑ y ∈ Finset.Ico lo hi, e3 m (η * (y : ZMod (3 ^ m)))‖ ≤
      2 * ((3 ^ m : ℕ) : ℝ) := (div_le_iff₀ h3m_pos).mp h1'
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- Total height sum `H(p, M₀, L, T) := ∑_{m,j,t} 2^(-m/p) * 2^(t/p)` (independent of `δ` and `d`!). -/
noncomputable def dyadHeightTotal (p : ℝ) (M₀ L T : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc M₀ (M₀ + L), ∑ _j ∈ oddRange m, ∑ t ∈ Finset.range T,
    (2 : ℝ) ^ (-(m : ℝ) / p) * (2 : ℝ) ^ ((t : ℝ) / p)

theorem dyadHeightTotal_nonneg (p : ℝ) (M₀ L T : ℕ) : 0 ≤ dyadHeightTotal p M₀ L T :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

/-- **Uniform Fourier Decay of `Φ_d(y) = dyadWave p M₀ L T δ (y / 3^d)`**:
For EVERY `η ≠ 0`, `‖dft3Avg d Φ_d η‖ ≤ dyadHeightTotal p M₀ L T / (2 * circDist d η)` (completely
independent of `δ` AND `d`!) -/
theorem norm_dft3Avg_dyadWave_le {p : ℝ} {M₀ L T d : ℕ} {δ : ℝ} (hδ0 : 0 < δ)
    {η : ZMod (3 ^ d)} (hη : η ≠ 0) :
    ‖dft3Avg d (fun y : Fin (3 ^ d) => dyadWave p M₀ L T δ ((y.val : ℝ) / ((3 ^ d : ℕ) : ℝ))) η‖ ≤
      dyadHeightTotal p M₀ L T / (2 * (circDist d η : ℝ)) := by
  classical
  have h3d_pos : (0 : ℝ) < ((3 ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have hdist_pos : (0 : ℝ) < (circDist d η : ℝ) := by
    have : circDist d η ≠ 0 := fun h => hη ((circDist_eq_zero_iff d η).mp h)
    exact_mod_cast Nat.pos_of_ne_zero this
  unfold dft3Avg dft3 toZModC
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  -- Swap sum over `x : ZMod (3^d)` with `(m, j, t)` sum in `dyadWave`:
  have hexp : ∑ x : ZMod (3 ^ d),
      (dyadWave p M₀ L T δ ((x.val : ℝ) / ((3 ^ d : ℕ) : ℝ)) : ℂ) * e3 d (η * x) =
      ∑ m ∈ Finset.Icc M₀ (M₀ + L), ∑ j ∈ oddRange m, ∑ t ∈ Finset.range T,
        (((2 : ℝ) ^ (-(m : ℝ) / p) * (2 : ℝ) ^ ((t : ℝ) / p) : ℝ) : ℂ) *
          ∑ y ∈ (Finset.range (3 ^ d)).filter (fun y : ℕ => inDyadInt m j t δ 0 ((y : ℝ) / ((3 ^ d : ℕ) : ℝ))),
            e3 d (η * (y : ZMod (3 ^ d))) := by
    have hreidx : ∑ x : ZMod (3 ^ d),
        (dyadWave p M₀ L T δ ((x.val : ℝ) / ((3 ^ d : ℕ) : ℝ)) : ℂ) * e3 d (η * x) =
        ∑ y ∈ Finset.range (3 ^ d),
        (dyadWave p M₀ L T δ ((y : ℝ) / ((3 ^ d : ℕ) : ℝ)) : ℂ) * e3 d (η * (y : ZMod (3 ^ d))) := by
      refine Finset.sum_bij (fun x _ => x.val) (fun x _ => Finset.mem_range.mpr (ZMod.val_lt x))
        (fun x₁ _ x₂ _ h => by rw [← ZMod.natCast_zmod_val x₁, ← ZMod.natCast_zmod_val x₂, h])
        (fun y hy => ⟨(y : ZMod (3 ^ d)), Finset.mem_univ _, by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hy)]⟩)
        (fun x _ => by simp only [ZMod.natCast_zmod_val])
    rw [hreidx]
    have hpt : ∀ y : ℕ,
        (dyadWave p M₀ L T δ ((y : ℝ) / ((3 ^ d : ℕ) : ℝ)) : ℂ) * e3 d (η * (y : ZMod (3 ^ d))) =
        ∑ m ∈ Finset.Icc M₀ (M₀ + L), ∑ j ∈ oddRange m, ∑ t ∈ Finset.range T,
          if inDyadInt m j t δ 0 ((y : ℝ) / ((3 ^ d : ℕ) : ℝ)) then
            (((2 : ℝ) ^ (-(m : ℝ) / p) * (2 : ℝ) ^ ((t : ℝ) / p) : ℝ) : ℂ) * e3 d (η * (y : ZMod (3 ^ d)))
          else 0 := by
      intro y; unfold dyadWave
      push_cast; simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> simp
    simp_rw [hpt]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.mul_sum]
  rw [hexp]
  -- Every filtered set `{y ∈ range (3^d) | inDyadInt m j t δ 0 (y / 3^d)}` is a contiguous `Finset.Ico lo hi`:
  have hico : ∀ m ∈ Finset.Icc M₀ (M₀ + L), ∀ j ∈ oddRange m, ∀ t ∈ Finset.range T,
      ∃ lo hi : ℕ,
        (Finset.range (3 ^ d)).filter (fun y : ℕ => inDyadInt m j t δ 0 ((y : ℝ) / ((3 ^ d : ℕ) : ℝ))) =
          Finset.Ico lo hi := by
    intro m _ j hj t _
    have hj_lt : j < 2 ^ m := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hhi_le : dyadIntHi m j t δ * ((3 ^ d : ℕ) : ℝ) ≤ ((3 ^ d : ℕ) : ℝ) := by
      have hhi1 : dyadIntHi m j t δ ≤ 1 := by
        unfold dyadIntHi
        have hlt1 : (j : ℝ) / (2 : ℝ) ^ m < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hj_lt)
        have hpos : 0 < δ / (2 : ℝ) ^ (t + 1) := by positivity
        linarith
      nlinarith
    refine ⟨⌈dyadIntLo m j t δ * ((3 ^ d : ℕ) : ℝ)⌉₊, ⌈dyadIntHi m j t δ * ((3 ^ d : ℕ) : ℝ)⌉₊, ?_⟩
    have hceil_hi : ⌈dyadIntHi m j t δ * ((3 ^ d : ℕ) : ℝ)⌉₊ ≤ 3 ^ d := Nat.ceil_le.mpr hhi_le
    ext y; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, inDyadInt, add_zero, sub_zero]
    rw [le_div_iff₀ h3d_pos, div_lt_iff₀ h3d_pos]
    constructor
    · rintro ⟨_, hlo, hhi⟩
      refine ⟨Nat.ceil_le.mpr hlo, ?_⟩
      by_contra hge; push Not at hge
      have := Nat.le_ceil (dyadIntHi m j t δ * ((3 ^ d : ℕ) : ℝ))
      have hyR : (⌈dyadIntHi m j t δ * ((3 ^ d : ℕ) : ℝ)⌉₊ : ℝ) ≤ (y : ℝ) := by exact_mod_cast hge
      linarith
    · rintro ⟨hlo, hhi⟩
      exact ⟨lt_of_lt_of_le hhi hceil_hi,
        le_trans (Nat.le_ceil _) (by exact_mod_cast hlo), (Nat.lt_ceil).mp hhi⟩
  have hsum_norm : ‖∑ m ∈ Finset.Icc M₀ (M₀ + L), ∑ j ∈ oddRange m, ∑ t ∈ Finset.range T,
      (((2 : ℝ) ^ (-(m : ℝ) / p) * (2 : ℝ) ^ ((t : ℝ) / p) : ℝ) : ℂ) *
        ∑ y ∈ (Finset.range (3 ^ d)).filter (fun y : ℕ => inDyadInt m j t δ 0 ((y : ℝ) / ((3 ^ d : ℕ) : ℝ))),
          e3 d (η * (y : ZMod (3 ^ d)))‖ ≤
      dyadHeightTotal p M₀ L T * (((3 ^ d : ℕ) : ℝ) / (2 * (circDist d η : ℝ))) := by
    calc _ ≤ ∑ m ∈ Finset.Icc M₀ (M₀ + L), ∑ j ∈ oddRange m, ∑ t ∈ Finset.range T,
          ‖(((2 : ℝ) ^ (-(m : ℝ) / p) * (2 : ℝ) ^ ((t : ℝ) / p) : ℝ) : ℂ) *
            ∑ y ∈ (Finset.range (3 ^ d)).filter (fun y : ℕ => inDyadInt m j t δ 0 ((y : ℝ) / ((3 ^ d : ℕ) : ℝ))),
              e3 d (η * (y : ZMod (3 ^ d)))‖ :=
        le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m _ =>
          le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => norm_sum_le _ _))
      _ ≤ ∑ m ∈ Finset.Icc M₀ (M₀ + L), ∑ j ∈ oddRange m, ∑ t ∈ Finset.range T,
          ((2 : ℝ) ^ (-(m : ℝ) / p) * (2 : ℝ) ^ ((t : ℝ) / p)) * (((3 ^ d : ℕ) : ℝ) / (2 * (circDist d η : ℝ))) := by
        refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun t ht => ?_
        obtain ⟨lo, hi, hset⟩ := hico m hm j hj t ht
        rw [hset, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (norm_sum_e3_Ico_le hη) (by positivity)
      _ = dyadHeightTotal p M₀ L T * (((3 ^ d : ℕ) : ℝ) / (2 * (circDist d η : ℝ))) := by
        unfold dyadHeightTotal
        simp_rw [← Finset.sum_mul]
  calc (((3 ^ d : ℕ) : ℝ)⁻¹) * _ ≤ (((3 ^ d : ℕ) : ℝ)⁻¹) *
        (dyadHeightTotal p M₀ L T * (((3 ^ d : ℕ) : ℝ) / (2 * (circDist d η : ℝ)))) :=
        mul_le_mul_of_nonneg_left hsum_norm (by positivity)
    _ = dyadHeightTotal p M₀ L T / (2 * (circDist d η : ℝ)) := by field_simp [h3d_pos.ne']

/-- Exact Fourier modulation identity for `prodWave s d u Φ` (`s ≤ d`, `taoHaarAvg u = 0`):
`dft3Avg d (prodWave s d u Φ) ξ = ∑_{a ≠ 0} dft3Avg s u a * dft3Avg d Φ_d (ξ - a * 3^(d - s))`! -/
theorem dft3Avg_prodWave_of_mean_zero {s d : ℕ} (hsd : s ≤ d)
    (u : Fin (3 ^ s) → ℝ) (hu0 : taoHaarAvg u = 0) (Φ : ℝ → ℝ) (ξ : ZMod (3 ^ d)) :
    dft3Avg d (prodWave s d u Φ) ξ =
      ∑ a ∈ (Finset.univ : Finset (ZMod (3 ^ s))).filter (fun a => a ≠ 0),
        dft3Avg s u a *
          dft3Avg d (fun y : Fin (3 ^ d) => Φ ((y.val : ℝ) / ((3 ^ d : ℕ) : ℝ)))
            (ξ - ((a.val * 3 ^ (d - s) : ℕ) : ZMod (3 ^ d))) := by
  classical
  -- Key character identity: `e3 s (-(a * (y % 3^s))) = e3 d (-((a.val * 3^(d-s)) * y))`!
  have hchar : ∀ (a : ZMod (3 ^ s)) (x : ZMod (3 ^ d)),
      e3 s (-(a * ((x.val % 3 ^ s : ℕ) : ZMod (3 ^ s)))) =
        e3 d (-(((a.val * 3 ^ (d - s) : ℕ) : ZMod (3 ^ d)) * x)) := by
    intro a x
    have hpow : 3 ^ d = 3 ^ s * 3 ^ (d - s) := by rw [← pow_add, Nat.add_sub_of_le hsd]
    have hpowC : ((3 ^ d : ℕ) : ℂ) = ((3 ^ s : ℕ) : ℂ) * ((3 ^ (d - s) : ℕ) : ℂ) := by exact_mod_cast hpow
    have h3sC : ((3 ^ s : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pow_pos (by decide)).ne'
    have h3dsC : ((3 ^ (d - s) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pow_pos (by decide)).ne'
    rw [e3_neg, e3_neg]; congr 1
    have h1 : a * ((x.val % 3 ^ s : ℕ) : ZMod (3 ^ s)) = ((a.val * x.val : ℕ) : ZMod (3 ^ s)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val a]
      rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']
      exact (Nat.ModEq.refl a.val).mul (Nat.mod_modEq x.val (3 ^ s))
    have h2 : ((a.val * 3 ^ (d - s) : ℕ) : ZMod (3 ^ d)) * x =
        (((a.val * x.val) * 3 ^ (d - s) : ℕ) : ZMod (3 ^ d)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      push_cast; ring
    rw [h1, h2, e3_natCast, e3_natCast, hpowC]
    congr 1; push_cast; field_simp [h3sC, h3dsC]
  unfold dft3Avg dft3 toZModC prodWave
  have hpt : ∀ x : ZMod (3 ^ d),
      ((u ⟨x.val % 3 ^ s, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ *
        Φ ((x.val : ℝ) / ((3 ^ d : ℕ) : ℝ)) : ℝ) : ℂ) * e3 d (ξ * x) =
      ∑ a ∈ (Finset.univ : Finset (ZMod (3 ^ s))).filter (fun a => a ≠ 0),
        dft3Avg s u a *
          ((Φ ((x.val : ℝ) / ((3 ^ d : ℕ) : ℝ)) : ℂ) *
            e3 d ((ξ - ((a.val * 3 ^ (d - s) : ℕ) : ZMod (3 ^ d))) * x)) := by
    intro x
    have hu_inv := dft3Avg_inversion s u ⟨x.val % 3 ^ s, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
    have hu_zero : dft3Avg s u 0 = 0 := by rw [dft3Avg_zero, hu0, Complex.ofReal_zero]
    have hu_filt : ∑ a : ZMod (3 ^ s), dft3Avg s u a * e3 s (-(a * ((x.val % 3 ^ s : ℕ) : ZMod (3 ^ s)))) =
        ∑ a ∈ (Finset.univ : Finset (ZMod (3 ^ s))).filter (fun a => a ≠ 0),
          dft3Avg s u a * e3 s (-(a * ((x.val % 3 ^ s : ℕ) : ZMod (3 ^ s)))) := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun a : ZMod (3 ^ s) => a ≠ 0)]
      have h0 : ∑ a ∈ (Finset.univ : Finset (ZMod (3 ^ s))).filter (fun a => ¬ a ≠ 0),
          dft3Avg s u a * e3 s (-(a * ((x.val % 3 ^ s : ℕ) : ZMod (3 ^ s)))) = 0 :=
        Finset.sum_eq_zero fun a ha => by
          have ha0 : a = 0 := not_not.mp (Finset.mem_filter.mp ha).2
          rw [ha0, hu_zero, zero_mul]
      rw [h0, add_zero]
    rw [Complex.ofReal_mul, hu_inv, hu_filt, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hchar a x]
    have hexp_eq : e3 d (-(((a.val * 3 ^ (d - s) : ℕ) : ZMod (3 ^ d)) * x)) * e3 d (ξ * x) =
        e3 d ((ξ - ((a.val * 3 ^ (d - s) : ℕ) : ZMod (3 ^ d))) * x) := by
      rw [← e3_add]; congr 1; ring
    calc dft3Avg s u a * e3 d (-(((a.val * 3 ^ (d - s) : ℕ) : ZMod (3 ^ d)) * x)) *
          (Φ ((x.val : ℝ) / ((3 ^ d : ℕ) : ℝ)) : ℂ) * e3 d (ξ * x)
        = dft3Avg s u a * ((Φ ((x.val : ℝ) / ((3 ^ d : ℕ) : ℝ)) : ℂ) *
            (e3 d (-(((a.val * 3 ^ (d - s) : ℕ) : ZMod (3 ^ d)) * x)) * e3 d (ξ * x))) := by ring
      _ = _ := by rw [hexp_eq]
  simp_rw [hpt]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum, mul_left_comm]
  unfold dft3Avg dft3 toZModC; rfl

/-- **2-Line Dyadic Near-Hit Uniqueness Lemma**:
For ANY fixed nonzero residue `a ∈ {1, ..., 3^s - 1}` (`s ≤ d`), at most ONE exponent `j` with `2^j < 3^d`
satisfies `circDist d (2^j - a * 3^(d - s)) < 3^(d - s) / 4` (because `2 * (a - 1/4) ≥ a + 1/2 > a + 1/4`)! -/
private theorem dyadic_near_hit_unique {s d : ℕ} (hsd : s ≤ d) {a : ZMod (3 ^ s)} (ha : a ≠ 0)
    {j₁ j₂ : ℕ} (hj₁ : 2 ^ j₁ < 3 ^ d) (hj₂ : 2 ^ j₂ < 3 ^ d)
    (h1 : (circDist d (((2 ^ j₁ : ℕ) : ZMod (3 ^ d)) - ((a.val * 3 ^ (d - s) : ℕ) : ZMod (3 ^ d))) : ℝ) <
      ((3 ^ (d - s) : ℕ) : ℝ) / 4)
    (h2 : (circDist d (((2 ^ j₂ : ℕ) : ZMod (3 ^ d)) - ((a.val * 3 ^ (d - s) : ℕ) : ZMod (3 ^ d))) : ℝ) <
      ((3 ^ (d - s) : ℕ) : ℝ) / 4) :
    j₁ = j₂ := by
  have ha_pos : 1 ≤ a.val := Nat.pos_of_ne_zero (fun h => ha (by rw [← ZMod.natCast_zmod_val a, h]; simp))
  have ha_lt : a.val < 3 ^ s := ZMod.val_lt a
  have hpow : 3 ^ d = 3 ^ s * 3 ^ (d - s) := by rw [← pow_add, Nat.add_sub_of_le hsd]
  -- For any `x < 3^d`, `circDist d (x - a * 3^(d-s)) < 3^(d-s)/4` implies `|(x : ℝ) - a * 3^(d-s)| < 3^(d-s)/4`:
  have hno_wrap : ∀ x : ℕ, x < 3 ^ d →
      (circDist d ((x : ZMod (3 ^ d)) - ((a.val * 3 ^ (d - s) : ℕ) : ZMod (3 ^ d))) : ℝ) <
        ((3 ^ (d - s) : ℕ) : ℝ) / 4 →
      ((a.val : ℝ) - 1 / 4) * ((3 ^ (d - s) : ℕ) : ℝ) < (x : ℝ) ∧
      (x : ℝ) < ((a.val : ℝ) + 1 / 4) * ((3 ^ (d - s) : ℕ) : ℝ) := by
    intro x hx hdist
    let M : ℕ := 3 ^ (d - s)
    let C : ℕ := a.val * M
    have hC_ge : M ≤ C := Nat.le_mul_of_pos_left M ha_pos
    have hC_le : C + M ≤ 3 ^ d := by
      have hmul : a.val * M + M ≤ 3 ^ s * M := by
        simpa only [Nat.succ_mul] using Nat.mul_le_mul_right M ha_lt
      rw [hpow]; exact hmul
    have hC_lt : C < 3 ^ d := by have hM : 0 < M := Nat.pow_pos (by decide); omega
    let z : ZMod (3 ^ d) := (x : ZMod (3 ^ d)) - (C : ZMod (3 ^ d))
    have hz_val : z.val = if C ≤ x then x - C else 3 ^ d + x - C := by
      dsimp only [z]
      split_ifs with hle
      · rw [show (x : ZMod (3 ^ d)) - (C : ZMod (3 ^ d)) = ((x - C : ℕ) : ZMod (3 ^ d)) by
            rw [Nat.cast_sub hle], ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      · rw [show (x : ZMod (3 ^ d)) - (C : ZMod (3 ^ d)) = ((3 ^ d + x - C : ℕ) : ZMod (3 ^ d)) by
            rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add],
          ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hlt4 : 4 * circDist d z < M := by
      have hR : (4 * circDist d z : ℝ) < (M : ℝ) := by dsimp only [z, M]; linarith
      exact_mod_cast hR
    unfold circDist at hlt4
    split_ifs at hz_val with hle
    · have hdiff_lt : 4 * (x - C) < M := by
        have hcomp : M ≤ 3 ^ d - z.val := by rw [hz_val]; omega
        rw [hz_val] at hlt4; omega
      have hdiffR : (4 : ℝ) * ((x : ℝ) - (C : ℝ)) < (M : ℝ) := by
        have : ((4 * (x - C) : ℕ) : ℝ) < (M : ℝ) := by exact_mod_cast hdiff_lt
        rw [Nat.cast_mul, Nat.cast_sub hle] at this; push_cast at this; linarith
      have hCR : (C : ℝ) = (a.val : ℝ) * (M : ℝ) := by dsimp only [C]; push_cast; rfl
      have hxC : (C : ℝ) ≤ (x : ℝ) := by exact_mod_cast hle
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
      constructor <;> linarith
    · have hdiff_lt : 4 * (C - x) < M := by
        have hbig : M ≤ z.val := by rw [hz_val]; omega
        have hcomp : 3 ^ d - z.val = C - x := by rw [hz_val]; omega
        omega
      have hdiffR : (4 : ℝ) * ((C : ℝ) - (x : ℝ)) < (M : ℝ) := by
        have : ((4 * (C - x) : ℕ) : ℝ) < (M : ℝ) := by exact_mod_cast hdiff_lt
        rw [Nat.cast_mul, Nat.cast_sub (by omega : x ≤ C)] at this; push_cast at this; linarith
      have hCR : (C : ℝ) = (a.val : ℝ) * (M : ℝ) := by dsimp only [C]; push_cast; rfl
      have hxC : (x : ℝ) ≤ (C : ℝ) := by exact_mod_cast (by omega : x ≤ C)
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
      constructor <;> linarith
  have hb1 := hno_wrap (2 ^ j₁) hj₁ h1
  have hb2 := hno_wrap (2 ^ j₂) hj₂ h2
  have ha1 : (1 : ℝ) ≤ (a.val : ℝ) := by exact_mod_cast ha_pos
  have hMpos : (0 : ℝ) < ((3 ^ (d - s) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h2x : 2 * ((2 ^ j₁ : ℕ) : ℝ) ≤ ((2 ^ j₂ : ℕ) : ℝ) := by
      have : 2 * 2 ^ j₁ ≤ 2 ^ j₂ := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) hlt
      exact_mod_cast this
    nlinarith
  · have h2x : 2 * ((2 ^ j₂ : ℕ) : ℝ) ≤ ((2 ^ j₁ : ℕ) : ℝ) := by
      have : 2 * 2 ^ j₂ ≤ 2 ^ j₁ := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) hgt
      exact_mod_cast this
    nlinarith

/-- Helper 1 for Barrier 18: Clean low-Archimedean Fourier `L^1` sum bound for `projVrAt r _ (prodWave s r u (dyadWave ...))`. -/
private theorem barrier18_low_band_sum_le {p : ℝ} {M₀ L T s r : ℕ} (hsr : s ≤ r) (hr1 : 1 ≤ r)
    {δ B_r : ℝ} (hδ_pos : 0 < δ) (hB_lt : B_r < ((3 ^ (r - s) : ℕ) : ℝ) / 2)
    (u : Fin (3 ^ s) → ℝ) (hu_mean0 : taoHaarAvg u = 0)
    [DecidablePred (fun ξ : ZMod (3 ^ r) => isLowFreq r B_r ξ)] :
    let g₀ := projVrAt r hr1 (prodWave s r u (dyadWave p M₀ L T δ))
    let U_hat := ∑ a ∈ (Finset.univ : Finset (ZMod (3 ^ s))).filter (fun a => a ≠ 0), ‖dft3Avg s u a‖
    let H_dyad := dyadHeightTotal p M₀ L T
    ∑ ξ ∈ (Finset.univ : Finset (ZMod (3 ^ r))).filter (fun ξ => isLowFreq r B_r ξ), ‖dft3Avg r g₀ ξ‖ ≤
      (2 * max B_r 0 + 4) * (U_hat * H_dyad * ((3 ^ s : ℕ) : ℝ) / ((3 ^ r : ℕ) : ℝ)) := by
  classical
  intro g₀ U_hat H_dyad
  have h3r_pos : (0 : ℝ) < ((3 ^ r : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have h3s_pos : (0 : ℝ) < ((3 ^ s : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have h3rs_pos : (0 : ℝ) < ((3 ^ (r - s) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have h3r_eq : ((3 ^ r : ℕ) : ℝ) = ((3 ^ s : ℕ) : ℝ) * ((3 ^ (r - s) : ℕ) : ℝ) := by
    exact_mod_cast (show 3 ^ r = 3 ^ s * 3 ^ (r - s) by rw [← pow_add, Nat.add_sub_of_le hsr])
  have hUhat_nn : 0 ≤ U_hat := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hH_nn : 0 ≤ H_dyad := dyadHeightTotal_nonneg p M₀ L T
  have hcard_low : (((Finset.univ : Finset (ZMod (3 ^ r))).filter (fun ξ => isLowFreq r B_r ξ)).card : ℝ) ≤
      2 * max B_r 0 + 4 := by
    by_cases hB0 : B_r ≤ 0
    · have hemp : (Finset.univ : Finset (ZMod (3 ^ r))).filter (fun ξ => isLowFreq r B_r ξ) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro ξ _
        unfold isLowFreq; linarith [Nat.cast_nonneg (α := ℝ) (circDist r ξ)]
      rw [hemp, Finset.card_empty, Nat.cast_zero]; have : 0 ≤ max B_r 0 := le_max_right _ _; linarith
    · push Not at hB0
      let K : ℕ := ⌈B_r⌉₊
      have hsub : (Finset.univ : Finset (ZMod (3 ^ r))).filter (fun ξ => isLowFreq r B_r ξ) ⊆
          (Finset.range (K + 1)).image (fun n : ℕ => (n : ZMod (3 ^ r))) ∪
          (Finset.range (K + 1)).image (fun n : ℕ => -((n : ZMod (3 ^ r)))) := by
        intro ξ hξ
        have hlt : (circDist r ξ : ℝ) < B_r := (Finset.mem_filter.mp hξ).2
        have hcd_le : circDist r ξ ≤ K := by
          have h1 : (circDist r ξ : ℝ) ≤ (K : ℝ) := le_trans hlt.le (Nat.le_ceil _)
          exact_mod_cast h1
        have hmem : circDist r ξ ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
        rw [Finset.mem_union]
        unfold circDist at hmem
        by_cases hle : ξ.val ≤ 3 ^ r - ξ.val
        · left; rw [Finset.mem_image]
          refine ⟨ξ.val, by rwa [min_eq_left hle] at hmem, ZMod.natCast_zmod_val ξ⟩
        · right; rw [Finset.mem_image]
          refine ⟨3 ^ r - ξ.val, by rwa [min_eq_right (le_of_not_ge hle)] at hmem, ?_⟩
          rw [Nat.cast_sub (ZMod.val_lt ξ).le, ZMod.natCast_self, zero_sub, neg_neg, ZMod.natCast_zmod_val]
      have hcard_le : ((Finset.univ : Finset (ZMod (3 ^ r))).filter (fun ξ => isLowFreq r B_r ξ)).card ≤
          2 * (K + 1) := by
        calc _ ≤ ((Finset.range (K + 1)).image (fun n : ℕ => (n : ZMod (3 ^ r))) ∪
                  (Finset.range (K + 1)).image (fun n : ℕ => -((n : ZMod (3 ^ r))))).card :=
              Finset.card_le_card hsub
          _ ≤ ((Finset.range (K + 1)).image (fun n : ℕ => (n : ZMod (3 ^ r)))).card +
              ((Finset.range (K + 1)).image (fun n : ℕ => -((n : ZMod (3 ^ r))))).card :=
              Finset.card_union_le _ _
          _ ≤ (Finset.range (K + 1)).card + (Finset.range (K + 1)).card :=
              add_le_add Finset.card_image_le Finset.card_image_le
          _ = 2 * (K + 1) := by rw [Finset.card_range]; ring
      have hK_lt : (K : ℝ) < B_r + 1 := Nat.ceil_lt_add_one hB0.le
      have hR : (((Finset.univ : Finset (ZMod (3 ^ r))).filter (fun ξ => isLowFreq r B_r ξ)).card : ℝ) ≤
          2 * ((K : ℝ) + 1) := by exact_mod_cast hcard_le
      rw [max_eq_left hB0.le]; linarith
  have hpt_low : ∀ ξ ∈ (Finset.univ : Finset (ZMod (3 ^ r))).filter (fun ξ => isLowFreq r B_r ξ),
      ‖dft3Avg r g₀ ξ‖ ≤ U_hat * H_dyad * ((3 ^ s : ℕ) : ℝ) / ((3 ^ r : ℕ) : ℝ) := by
    intro ξ hξ
    have hξ_lt : (circDist r ξ : ℝ) < B_r := (Finset.mem_filter.mp hξ).2
    let Φ_r : Fin (3 ^ r) → ℝ := fun y => dyadWave p M₀ L T δ ((y.val : ℝ) / ((3 ^ r : ℕ) : ℝ))
    calc ‖dft3Avg r g₀ ξ‖
        ≤ ‖dft3Avg r (prodWave s r u (dyadWave p M₀ L T δ)) ξ‖ := norm_dft3Avg_projVrAt_le hr1 _ ξ
      _ = ‖∑ a ∈ (Finset.univ : Finset (ZMod (3 ^ s))).filter (fun a => a ≠ 0),
            dft3Avg s u a * dft3Avg r Φ_r (ξ - ((a.val * 3 ^ (r - s) : ℕ) : ZMod (3 ^ r)))‖ := by
          rw [dft3Avg_prodWave_of_mean_zero hsr u hu_mean0]
      _ ≤ ∑ a ∈ (Finset.univ : Finset (ZMod (3 ^ s))).filter (fun a => a ≠ 0),
            ‖dft3Avg s u a‖ * ‖dft3Avg r Φ_r (ξ - ((a.val * 3 ^ (r - s) : ℕ) : ZMod (3 ^ r)))‖ := by
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun a _ => ?_); rw [norm_mul]
      _ ≤ ∑ a ∈ (Finset.univ : Finset (ZMod (3 ^ s))).filter (fun a => a ≠ 0),
            ‖dft3Avg s u a‖ * (H_dyad * ((3 ^ s : ℕ) : ℝ) / ((3 ^ r : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have ha_ne : a ≠ 0 := (Finset.mem_filter.mp ha).2
          have ha_pos : 1 ≤ a.val := Nat.pos_of_ne_zero (fun h => ha_ne (by rw [← ZMod.natCast_zmod_val a, h]; simp))
          have ha_lt : a.val < 3 ^ s := ZMod.val_lt a
          let shift : ZMod (3 ^ r) := ((a.val * 3 ^ (r - s) : ℕ) : ZMod (3 ^ r))
          have hshift_cd : 3 ^ (r - s) ≤ circDist r shift := by
            have hpow : 3 ^ r = 3 ^ s * 3 ^ (r - s) := by rw [← pow_add, Nat.add_sub_of_le hsr]
            have hval : shift.val = a.val * 3 ^ (r - s) := by
              dsimp only [shift]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
              rw [hpow]; exact Nat.mul_lt_mul_of_pos_right ha_lt (Nat.pow_pos (by decide))
            unfold circDist; rw [hval]
            have h1 : 3 ^ (r - s) ≤ a.val * 3 ^ (r - s) := Nat.le_mul_of_pos_left _ ha_pos
            have h2 : a.val * 3 ^ (r - s) + 3 ^ (r - s) ≤ 3 ^ s * 3 ^ (r - s) := by
              simpa only [Nat.succ_mul] using Nat.mul_le_mul_right (3 ^ (r - s)) ha_lt
            rw [hpow]; omega
          have hcd_ge : ((3 ^ (r - s) : ℕ) : ℝ) / 2 ≤ (circDist r (ξ - shift) : ℝ) := by
            have h1 : circDist r shift ≤ circDist r (shift - ξ) + circDist r ξ := by
              have := circDist_triangle r (shift - ξ) ξ; rwa [sub_add_cancel] at this
            have hsym : circDist r (shift - ξ) = circDist r (ξ - shift) := by
              rw [← circDist_neg r (ξ - shift), neg_sub]
            rw [hsym] at h1
            have h1R : ((3 ^ (r - s) : ℕ) : ℝ) ≤ (circDist r (ξ - shift) : ℝ) + (circDist r ξ : ℝ) := by
              exact_mod_cast le_trans hshift_cd h1
            linarith
          have hne0 : ξ - shift ≠ 0 := by
            intro h0; rw [h0] at hcd_ge
            have : circDist r (0 : ZMod (3 ^ r)) = 0 := (circDist_eq_zero_iff r 0).mpr rfl
            rw [this, Nat.cast_zero] at hcd_ge; linarith
          calc ‖dft3Avg r Φ_r (ξ - shift)‖
              ≤ H_dyad / (2 * (circDist r (ξ - shift) : ℝ)) := norm_dft3Avg_dyadWave_le hδ_pos hne0
            _ ≤ H_dyad / ((3 ^ (r - s) : ℕ) : ℝ) := by
                apply div_le_div_of_nonneg_left hH_nn h3rs_pos; linarith
            _ = H_dyad * ((3 ^ s : ℕ) : ℝ) / ((3 ^ r : ℕ) : ℝ) := by
                rw [h3r_eq]; field_simp [h3s_pos.ne', h3rs_pos.ne']
      _ = U_hat * H_dyad * ((3 ^ s : ℕ) : ℝ) / ((3 ^ r : ℕ) : ℝ) := by
          rw [← Finset.sum_mul]; ring
  calc ∑ ξ ∈ (Finset.univ : Finset (ZMod (3 ^ r))).filter (fun ξ => isLowFreq r B_r ξ), ‖dft3Avg r g₀ ξ‖
      ≤ ∑ _ξ ∈ (Finset.univ : Finset (ZMod (3 ^ r))).filter (fun ξ => isLowFreq r B_r ξ),
          (U_hat * H_dyad * ((3 ^ s : ℕ) : ℝ) / ((3 ^ r : ℕ) : ℝ)) := Finset.sum_le_sum hpt_low
    _ = (((Finset.univ : Finset (ZMod (3 ^ r))).filter (fun ξ => isLowFreq r B_r ξ)).card : ℝ) *
          (U_hat * H_dyad * ((3 ^ s : ℕ) : ℝ) / ((3 ^ r : ℕ) : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * max B_r 0 + 4) * (U_hat * H_dyad * ((3 ^ s : ℕ) : ℝ) / ((3 ^ r : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_low (by positivity)

/-- Helper 2 for Barrier 18: Clean dyadic-set Fourier `L^1` sum bound for `projVrAt r _ (prodWave s r u (dyadWave ...))`. -/
private theorem barrier18_dyadic_band_sum_le {p : ℝ} (hp0 : 0 < p) {M₀ L T s r : ℕ}
    (hM0 : 1 ≤ M₀) (hsr : s ≤ r) (hr1 : 1 ≤ r)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt6 : δ < 1 / (6 * (2 : ℝ) ^ (M₀ + L)))
    (u : Fin (3 ^ s) → ℝ) (hu_mean0 : taoHaarAvg u = 0)
    [DecidablePred (fun ξ : ZMod (3 ^ r) => isDyadicFreq r ξ)] :
    let g₀ := projVrAt r hr1 (prodWave s r u (dyadWave p M₀ L T δ))
    let U_hat := ∑ a ∈ (Finset.univ : Finset (ZMod (3 ^ s))).filter (fun a => a ≠ 0), ‖dft3Avg s u a‖
    let H_dyad := dyadHeightTotal p M₀ L T
    let C_Φ1 := (2 : ℝ) ^ ((T : ℝ) / p) * ((L + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (M₀ + L)
    ∑ ξ ∈ (Finset.univ : Finset (ZMod (3 ^ r))).filter (fun ξ => isDyadicFreq r ξ), ‖dft3Avg r g₀ ξ‖ ≤
      2 * U_hat * C_Φ1 * δ +
      2 * U_hat * (C_Φ1 * (T : ℝ)) / ((3 ^ r : ℕ) : ℝ) +
      8 * U_hat * H_dyad * ((3 ^ s : ℕ) : ℝ) * ((r : ℝ) / ((3 ^ r : ℕ) : ℝ)) := by
  classical
  intro g₀ U_hat H_dyad C_Φ1
  have h3r_pos : (0 : ℝ) < ((3 ^ r : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have h3s_pos : (0 : ℝ) < ((3 ^ s : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have h3rs_pos : (0 : ℝ) < ((3 ^ (r - s) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have h3r_eq : ((3 ^ r : ℕ) : ℝ) = ((3 ^ s : ℕ) : ℝ) * ((3 ^ (r - s) : ℕ) : ℝ) := by
    exact_mod_cast (show 3 ^ r = 3 ^ s * 3 ^ (r - s) by rw [← pow_add, Nat.add_sub_of_le hsr])
  have hH_nn : 0 ≤ H_dyad := dyadHeightTotal_nonneg p M₀ L T
  let Φ_r : Fin (3 ^ r) → ℝ := fun y => dyadWave p M₀ L T δ ((y.val : ℝ) / ((3 ^ r : ℕ) : ℝ))
  -- Uniform `L^1` bound on `‖dft3Avg r Φ_r η‖ ≤ C_Φ1 * δ + (C_Φ1 * T) / 3^r`:
  have hΦ_L1_all : ∀ η : ZMod (3 ^ r), ‖dft3Avg r Φ_r η‖ ≤ C_Φ1 * δ + (C_Φ1 * (T : ℝ)) / ((3 ^ r : ℕ) : ℝ) := by
    intro η
    have htriv : ‖dft3Avg r Φ_r η‖ ≤ taoHaarAvg (fun y => |Φ_r y|) := by
      unfold dft3Avg dft3 toZModC taoHaarAvg
      rw [norm_mul, norm_inv, Complex.norm_natCast, one_div]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc ‖∑ x : ZMod (3 ^ r), (Φ_r ⟨x.val, ZMod.val_lt x⟩ : ℂ) * e3 r (η * x)‖
          ≤ ∑ x : ZMod (3 ^ r), ‖(Φ_r ⟨x.val, ZMod.val_lt x⟩ : ℂ) * e3 r (η * x)‖ := norm_sum_le _ _
        _ = ∑ y : Fin (3 ^ r), |Φ_r y| := by
            refine Fintype.sum_equiv (zmodFinEquiv r) _ _ (fun x => ?_)
            unfold zmodFinEquiv; dsimp only [Equiv.coe_fn_mk]
            rw [norm_mul, e3_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hL1 := prodWave_L1_bound (T := T) hp0 (Nat.zero_le r) hM0 hδ_pos hδ_lt6 (fun _ : Fin (3 ^ 0) => (1 : ℝ))
    dsimp only at hL1
    have havg1 : taoHaarAvg (fun _ : Fin (3 ^ 0) => |(1 : ℝ)|) = 1 := by unfold taoHaarAvg; simp
    have hprod_eq : (fun y : Fin (3 ^ r) => |prodWave 0 r (fun _ => (1 : ℝ)) (dyadWave p M₀ L T δ) y|) =
        (fun y => |Φ_r y|) := by ext y; unfold prodWave; simp [Φ_r]
    rw [havg1, one_mul, hprod_eq, Nat.sub_zero] at hL1
    exact le_trans htriv (by dsimp only [C_Φ1]; simpa only [mul_assoc] using hL1)
  have hmod_le : ∀ ξ : ZMod (3 ^ r),
      ‖dft3Avg r g₀ ξ‖ ≤
        ∑ a ∈ (Finset.univ : Finset (ZMod (3 ^ s))).filter (fun a => a ≠ 0),
          ‖dft3Avg s u a‖ * ‖dft3Avg r Φ_r (ξ - ((a.val * 3 ^ (r - s) : ℕ) : ZMod (3 ^ r)))‖ := by
    intro ξ
    calc ‖dft3Avg r g₀ ξ‖ ≤ ‖dft3Avg r (prodWave s r u (dyadWave p M₀ L T δ)) ξ‖ := norm_dft3Avg_projVrAt_le hr1 _ ξ
      _ = ‖∑ a ∈ (Finset.univ : Finset (ZMod (3 ^ s))).filter (fun a => a ≠ 0),
            dft3Avg s u a * dft3Avg r Φ_r (ξ - ((a.val * 3 ^ (r - s) : ℕ) : ZMod (3 ^ r)))‖ := by
          rw [dft3Avg_prodWave_of_mean_zero hsr u hu_mean0]
      _ ≤ _ := le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun a _ => by rw [norm_mul])
  let J_set : Finset ℕ := (Finset.range (2 * r)).filter (fun j => 2 ^ j < 3 ^ r)
  have h2r_gt : 3 ^ r < 2 ^ (2 * r) := by
    rw [pow_mul]; exact Nat.pow_lt_pow_left (by decide : 3 < 2 ^ 2) (by omega)
  have hsub_dyad : (Finset.univ : Finset (ZMod (3 ^ r))).filter (fun ξ => isDyadicFreq r ξ) ⊆
      J_set.image (fun j : ℕ => ((2 ^ j : ℕ) : ZMod (3 ^ r))) ∪
      J_set.image (fun j : ℕ => -((2 ^ j : ℕ) : ZMod (3 ^ r))) := by
    intro ξ hξ
    obtain ⟨j, hj_lt, hj_eq⟩ := (Finset.mem_filter.mp hξ).2
    have hj_2r : j < 2 * r := by
      by_contra hge; push Not at hge
      have : 2 ^ (2 * r) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hge
      omega
    have hj_mem : j ∈ J_set := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_2r, hj_lt⟩
    rw [Finset.mem_union]
    rcases hj_eq with rfl | rfl
    · exact Or.inl (Finset.mem_image.mpr ⟨j, hj_mem, rfl⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨j, hj_mem, rfl⟩)
  have hneg_norm : ∀ ξ : ZMod (3 ^ r), ‖dft3Avg r g₀ (-ξ)‖ = ‖dft3Avg r g₀ ξ‖ := fun ξ => by
    rw [dft3Avg_neg, Complex.norm_conj]
  have hsum_half : ∑ j ∈ J_set, ‖dft3Avg r g₀ ((2 ^ j : ℕ) : ZMod (3 ^ r))‖ ≤
      U_hat * (C_Φ1 * δ + (C_Φ1 * (T : ℝ)) / ((3 ^ r : ℕ) : ℝ)) +
      ((2 * r : ℕ) : ℝ) * (2 * U_hat * H_dyad * ((3 ^ s : ℕ) : ℝ) / ((3 ^ r : ℕ) : ℝ)) := by
    calc ∑ j ∈ J_set, ‖dft3Avg r g₀ ((2 ^ j : ℕ) : ZMod (3 ^ r))‖
        ≤ ∑ j ∈ J_set, ∑ a ∈ (Finset.univ : Finset (ZMod (3 ^ s))).filter (fun a => a ≠ 0),
            ‖dft3Avg s u a‖ * ‖dft3Avg r Φ_r (((2 ^ j : ℕ) : ZMod (3 ^ r)) - ((a.val * 3 ^ (r - s) : ℕ) : ZMod (3 ^ r)))‖ :=
          Finset.sum_le_sum fun j _ => hmod_le _
      _ = ∑ a ∈ (Finset.univ : Finset (ZMod (3 ^ s))).filter (fun a => a ≠ 0),
            ‖dft3Avg s u a‖ * ∑ j ∈ J_set,
              ‖dft3Avg r Φ_r (((2 ^ j : ℕ) : ZMod (3 ^ r)) - ((a.val * 3 ^ (r - s) : ℕ) : ZMod (3 ^ r)))‖ := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ a ∈ (Finset.univ : Finset (ZMod (3 ^ s))).filter (fun a => a ≠ 0),
            ‖dft3Avg s u a‖ *
              ((C_Φ1 * δ + (C_Φ1 * (T : ℝ)) / ((3 ^ r : ℕ) : ℝ)) +
                ((2 * r : ℕ) : ℝ) * (2 * H_dyad * ((3 ^ s : ℕ) : ℝ) / ((3 ^ r : ℕ) : ℝ))) := by
          refine Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have ha_ne : a ≠ 0 := (Finset.mem_filter.mp ha).2
          let P_near : ℕ → Prop := fun j =>
            (circDist r (((2 ^ j : ℕ) : ZMod (3 ^ r)) - ((a.val * 3 ^ (r - s) : ℕ) : ZMod (3 ^ r))) : ℝ) <
              ((3 ^ (r - s) : ℕ) : ℝ) / 4
          rw [← Finset.sum_filter_add_sum_filter_not (s := J_set) (p := P_near)]
          have hnear_card : (J_set.filter P_near).card ≤ 1 := by
            refine Finset.card_le_one.mpr fun j₁ h1 j₂ h2 => ?_
            exact dyadic_near_hit_unique hsr ha_ne
              (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
              (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
              (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
          have hnear_part : ∑ j ∈ J_set.filter P_near,
              ‖dft3Avg r Φ_r (((2 ^ j : ℕ) : ZMod (3 ^ r)) - ((a.val * 3 ^ (r - s) : ℕ) : ZMod (3 ^ r)))‖ ≤
              C_Φ1 * δ + (C_Φ1 * (T : ℝ)) / ((3 ^ r : ℕ) : ℝ) := by
            calc _ ≤ ∑ _j ∈ J_set.filter P_near, (C_Φ1 * δ + (C_Φ1 * (T : ℝ)) / ((3 ^ r : ℕ) : ℝ)) :=
                  Finset.sum_le_sum fun j _ => hΦ_L1_all _
              _ = ((J_set.filter P_near).card : ℝ) * (C_Φ1 * δ + (C_Φ1 * (T : ℝ)) / ((3 ^ r : ℕ) : ℝ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ 1 * (C_Φ1 * δ + (C_Φ1 * (T : ℝ)) / ((3 ^ r : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hnear_card) (by positivity)
              _ = _ := one_mul _
          have hfar_card : (J_set.filter (fun j => ¬ P_near j)).card ≤ 2 * r :=
            le_trans (Finset.card_filter_le _ _) (le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range]))
          have hfar_part : ∑ j ∈ J_set.filter (fun j => ¬ P_near j),
              ‖dft3Avg r Φ_r (((2 ^ j : ℕ) : ZMod (3 ^ r)) - ((a.val * 3 ^ (r - s) : ℕ) : ZMod (3 ^ r)))‖ ≤
              ((2 * r : ℕ) : ℝ) * (2 * H_dyad * ((3 ^ s : ℕ) : ℝ) / ((3 ^ r : ℕ) : ℝ)) := by
            calc _ ≤ ∑ _j ∈ J_set.filter (fun j => ¬ P_near j),
                    (2 * H_dyad * ((3 ^ s : ℕ) : ℝ) / ((3 ^ r : ℕ) : ℝ)) := by
                  refine Finset.sum_le_sum fun j hj => ?_
                  have hfar : ((3 ^ (r - s) : ℕ) : ℝ) / 4 ≤
                      (circDist r (((2 ^ j : ℕ) : ZMod (3 ^ r)) - ((a.val * 3 ^ (r - s) : ℕ) : ZMod (3 ^ r))) : ℝ) :=
                    not_lt.mp (Finset.mem_filter.mp hj).2
                  have hne0 : ((2 ^ j : ℕ) : ZMod (3 ^ r)) - ((a.val * 3 ^ (r - s) : ℕ) : ZMod (3 ^ r)) ≠ 0 := by
                    intro h0; rw [h0] at hfar
                    have : circDist r (0 : ZMod (3 ^ r)) = 0 := (circDist_eq_zero_iff r 0).mpr rfl
                    rw [this, Nat.cast_zero] at hfar; linarith
                  calc ‖dft3Avg r Φ_r _‖
                      ≤ H_dyad / (2 * (circDist r _ : ℝ)) := norm_dft3Avg_dyadWave_le hδ_pos hne0
                    _ ≤ H_dyad / (((3 ^ (r - s) : ℕ) : ℝ) / 2) := by
                        apply div_le_div_of_nonneg_left hH_nn (by positivity); linarith
                    _ = 2 * H_dyad * ((3 ^ s : ℕ) : ℝ) / ((3 ^ r : ℕ) : ℝ) := by
                        rw [h3r_eq]; field_simp [h3s_pos.ne', h3rs_pos.ne']
              _ = ((J_set.filter (fun j => ¬ P_near j)).card : ℝ) *
                    (2 * H_dyad * ((3 ^ s : ℕ) : ℝ) / ((3 ^ r : ℕ) : ℝ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ((2 * r : ℕ) : ℝ) * (2 * H_dyad * ((3 ^ s : ℕ) : ℝ) / ((3 ^ r : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hfar_card) (by positivity)
          exact add_le_add hnear_part hfar_part
      _ = _ := by rw [← Finset.sum_mul]; ring
  have htot : ∑ ξ ∈ (Finset.univ : Finset (ZMod (3 ^ r))).filter (fun ξ => isDyadicFreq r ξ), ‖dft3Avg r g₀ ξ‖ ≤
      2 * ∑ j ∈ J_set, ‖dft3Avg r g₀ ((2 ^ j : ℕ) : ZMod (3 ^ r))‖ := by
    calc _ ≤ ∑ ξ ∈ J_set.image (fun j : ℕ => ((2 ^ j : ℕ) : ZMod (3 ^ r))) ∪
                J_set.image (fun j : ℕ => -((2 ^ j : ℕ) : ZMod (3 ^ r))), ‖dft3Avg r g₀ ξ‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_dyad (fun _ _ _ => norm_nonneg _)
      _ ≤ (∑ ξ ∈ J_set.image (fun j : ℕ => ((2 ^ j : ℕ) : ZMod (3 ^ r))), ‖dft3Avg r g₀ ξ‖) +
          (∑ ξ ∈ J_set.image (fun j : ℕ => -((2 ^ j : ℕ) : ZMod (3 ^ r))), ‖dft3Avg r g₀ ξ‖) := by
            have hu := Finset.sum_union_inter (s₁ := J_set.image (fun j : ℕ => ((2 ^ j : ℕ) : ZMod (3 ^ r))))
              (s₂ := J_set.image (fun j : ℕ => -((2 ^ j : ℕ) : ZMod (3 ^ r)))) (f := fun ξ => ‖dft3Avg r g₀ ξ‖)
            have hnn : 0 ≤ ∑ ξ ∈ J_set.image (fun j : ℕ => ((2 ^ j : ℕ) : ZMod (3 ^ r))) ∩
                J_set.image (fun j : ℕ => -((2 ^ j : ℕ) : ZMod (3 ^ r))), ‖dft3Avg r g₀ ξ‖ :=
              Finset.sum_nonneg fun _ _ => norm_nonneg _
            linarith only [hu, hnn]
      _ ≤ (∑ j ∈ J_set, ‖dft3Avg r g₀ ((2 ^ j : ℕ) : ZMod (3 ^ r))‖) +
          (∑ j ∈ J_set, ‖dft3Avg r g₀ (-((2 ^ j : ℕ) : ZMod (3 ^ r)))‖) :=
            add_le_add (Finset.sum_image_le_of_nonneg (fun _ _ => norm_nonneg _))
              (Finset.sum_image_le_of_nonneg (fun _ _ => norm_nonneg _))
      _ = 2 * ∑ j ∈ J_set, ‖dft3Avg r g₀ ((2 ^ j : ℕ) : ZMod (3 ^ r))‖ := by
            simp_rw [hneg_norm]; ring
  have hrew : 2 * (U_hat * (C_Φ1 * δ + (C_Φ1 * (T : ℝ)) / ((3 ^ r : ℕ) : ℝ)) +
      ((2 * r : ℕ) : ℝ) * (2 * U_hat * H_dyad * ((3 ^ s : ℕ) : ℝ) / ((3 ^ r : ℕ) : ℝ))) =
      2 * U_hat * C_Φ1 * δ + 2 * U_hat * (C_Φ1 * (T : ℝ)) / ((3 ^ r : ℕ) : ℝ) +
      8 * U_hat * H_dyad * ((3 ^ s : ℕ) : ℝ) * ((r : ℝ) / ((3 ^ r : ℕ) : ℝ)) := by
    push_cast; ring
  linarith only [htot, hsum_half, hrew]

/-- **BARRIER 18 (Unified High-Archimedean + Dyadic Exclusion No-Go, `[CH1]`)**:
For EVERY `Wall1OpSpec` with `1 < M_k^{(spec)}(p)` (both `K_2` and `K_3^{Syr}`), EVERY `p > 1`, `k ≥ 1`,
EVERY threshold `γ < M_k^{(spec)}(p)^{1/p}`, EVERY starting shell `r₀ : ℕ`, AND EVERY cutoff sequence
`B : ℕ → ℝ` with `B(r) / 3^r → 0` (i.e. `∀ ε > 0, ∃ R, ∀ r ≥ R, B r / 3^r < ε`, covering `c * 3^{r/2}`,
`3^{(1-δ) r}`, `r^C`, etc.!), there exists `r ≥ max r₀ 1` and a nonzero single-shell function `g ∈ V_r`
(`projPrev r _ g = 0`, hence `dft3Avg r g (3 * η) = 0`) that is **EXACTLY ZERO** on BOTH the low-Archimedean
band `{circDist r ξ < B r}` AND ALL dyadic powers `{± 2^j : 2^j < 3^r}`, yet STILL satisfies
`γ * ‖g‖_p < ‖K^k g‖_p`! -/
theorem wall1_barrier18_high_archimedean_and_dyadic_nogo (spec : Wall1OpSpec)
    {p : ℝ} (hp : 1 < p) {k : ℕ} (hk : 1 ≤ k)
    (hMk : 1 < wall1Moment spec k p) (r₀ : ℕ)
    (B : ℕ → ℝ) (hB : ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ r : ℕ, R ≤ r → B r / ((3 ^ r : ℕ) : ℝ) < ε)
    {γ : ℝ} (hγ : γ < (wall1Moment spec k p) ^ (1 / p)) :
    ∃ (r : ℕ) (hr : 1 ≤ r) (g : Fin (3 ^ r) → ℝ),
      r₀ ≤ r ∧
      (∀ y, projPrev r hr g y = 0) ∧
      (∀ ξ : ZMod (3 ^ r), isLowFreq r (B r) ξ → dft3Avg r g ξ = 0) ∧
      (∀ ξ : ZMod (3 ^ r), isDyadicFreq r ξ → dft3Avg r g ξ = 0) ∧
      0 < lpNorm p g ∧
      γ * lpNorm p g < lpNorm p (wall1Iter spec k g) := by
  classical
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := hp.le
  have hMk_pow_pos : 0 < (wall1Moment spec k p) ^ (1 / p) := Real.rpow_pos_of_pos (by linarith) _
  -- Step 1: Pick `γ₁, γ₂` with `max γ 0 < γ₁ < γ₂ < M_k(p)^{1/p}` and fetch a zero-mean seed `u` via Barrier 16b!
  let γ_pos : ℝ := max γ 0
  have hγpos_lt : γ_pos < (wall1Moment spec k p) ^ (1 / p) := max_lt hγ hMk_pow_pos
  let γ₁ : ℝ := (2 * γ_pos + (wall1Moment spec k p) ^ (1 / p)) / 3
  let γ₂ : ℝ := (γ_pos + 2 * (wall1Moment spec k p) ^ (1 / p)) / 3
  have hγ₁_pos : 0 < γ₁ := by have : 0 ≤ γ_pos := le_max_right γ 0; dsimp only [γ₁]; linarith
  have hγ_le_γ₁ : γ ≤ γ₁ := by have : γ ≤ γ_pos := le_max_left γ 0; dsimp only [γ₁]; linarith
  have hγ₁_lt_γ₂ : γ₁ < γ₂ := by dsimp only [γ₁, γ₂]; linarith
  have hγ₂_lt : γ₂ < (wall1Moment spec k p) ^ (1 / p) := by dsimp only [γ₂]; linarith
  obtain ⟨s, _hs0, u, hu_ker, hu_pos, hu_amp⟩ :=
    wall1_barrier16_kerPm_nogo spec hp hk hMk 0 hγ₂_lt
  have hu_mean0 : taoHaarAvg u = 0 := by
    have := hu_ker ⟨0, Nat.pow_pos (by decide)⟩
    rwa [projMod_zero_eq_taoHaarAvg] at this
  -- Step 2: Apply `wall1_dyadWave_product_amplification` to `u` with threshold `γ₂`:
  have hγ₂_pos : 0 < γ₂ := lt_trans hγ₁_pos hγ₁_lt_γ₂
  obtain ⟨M₀, L, T, V, δ₀, C₁, c₀, hM0, _hL1, _hT1, hδ₀_pos, hδ₀_lt, hc₀_pos, _hC₁_pos, hamp⟩ :=
    wall1_dyadWave_product_amplification spec hp hk u hu_pos hγ₂_pos hu_amp
  let ε_rel : ℝ := min (1 / 2) ((γ₂ - γ₁) / (2 * (γ₁ + (2 : ℝ) ^ k)))
  have hε_rel_pos : 0 < ε_rel := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  -- Step 3: Collect `δ`-independent spectral constants:
  let U_hat : ℝ := ∑ a ∈ (Finset.univ : Finset (ZMod (3 ^ s))).filter (fun a => a ≠ 0), ‖dft3Avg s u a‖
  have hUhat_nn : 0 ≤ U_hat := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let H_dyad : ℝ := dyadHeightTotal p M₀ L T
  have hH_nn : 0 ≤ H_dyad := dyadHeightTotal_nonneg p M₀ L T
  let C_Φ1 : ℝ := (2 : ℝ) ^ ((T : ℝ) / p) * ((L + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (M₀ + L)
  have hCΦ1_pos : 0 < C_Φ1 := by positivity
  let c_g : ℝ := ((((2 : ℝ) / 3) ^ p + 2 * ((1 : ℝ) / 3) ^ p) * c₀) ^ (1 / p)
  have hcg_pos : 0 < c_g := Real.rpow_pos_of_pos (mul_pos (by positivity) hc₀_pos) _
  -- Step 4: Fix `δ ∈ (0, δ₀]` small enough that `2 * U_hat * C_Φ1 * δ ≤ (ε_rel / 3) * c_g * δ^(1/p)`!
  have hexp_pos : 0 < 1 - 1 / p := by
    have : 1 / p < 1 := (div_lt_one hp0).mpr hp
    linarith
  let near_thr : ℝ := ((ε_rel * c_g) / (3 * (2 * U_hat * C_Φ1 + 1))) ^ (1 / (1 - 1 / p))
  have hnear_pos : 0 < near_thr := Real.rpow_pos_of_pos (div_pos (mul_pos hε_rel_pos hcg_pos) (by positivity)) _
  let δ : ℝ := min δ₀ near_thr
  have hδ_pos : 0 < δ := lt_min hδ₀_pos hnear_pos
  have hδ_le0 : δ ≤ δ₀ := min_le_left _ _
  have hδ_lt6 : δ < 1 / (6 * (2 : ℝ) ^ (M₀ + L)) := by
    have hpow_le : (2 : ℝ) ^ (M₀ + L) ≤ (2 : ℝ) ^ (M₀ + L + 2 * k * V) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc δ ≤ δ₀ := hδ_le0
      _ < 1 / (12 * (2 : ℝ) ^ (M₀ + L + 2 * k * V)) := hδ₀_lt
      _ < 1 / (6 * (2 : ℝ) ^ (M₀ + L)) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          linarith [show (0 : ℝ) < (2 : ℝ) ^ (M₀ + L) by positivity]
  have hnear_bound : 2 * U_hat * C_Φ1 * δ ≤ (ε_rel / 3) * (c_g * δ ^ (1 / p)) := by
    have hδ_exp : δ ^ (1 - 1 / p) ≤ (ε_rel * c_g) / (3 * (2 * U_hat * C_Φ1 + 1)) := by
      calc δ ^ (1 - 1 / p) ≤ near_thr ^ (1 - 1 / p) :=
            Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) hexp_pos.le
        _ = (ε_rel * c_g) / (3 * (2 * U_hat * C_Φ1 + 1)) := by
            dsimp only [near_thr]
            rw [← Real.rpow_mul (div_nonneg (mul_nonneg hε_rel_pos.le hcg_pos.le) (by positivity)),
              one_div_mul_cancel hexp_pos.ne', Real.rpow_one]
    have h1 : (2 * U_hat * C_Φ1 + 1) * δ ^ (1 - 1 / p) ≤ (ε_rel / 3) * c_g := by
      have hpos : 0 < 3 * (2 * U_hat * C_Φ1 + 1) := by positivity
      have hm := (le_div_iff₀' hpos).mp hδ_exp
      linarith
    have hδ_split : δ ^ (1 - 1 / p) * δ ^ (1 / p) = δ := by
      rw [← Real.rpow_add hδ_pos, show 1 - 1 / p + 1 / p = 1 by ring, Real.rpow_one]
    have h2 : 2 * U_hat * C_Φ1 * δ ^ (1 - 1 / p) ≤ (ε_rel / 3) * c_g := by
      have hnn : 0 ≤ δ ^ (1 - 1 / p) := by positivity
      linarith
    calc 2 * U_hat * C_Φ1 * δ = (2 * U_hat * C_Φ1 * δ ^ (1 - 1 / p)) * δ ^ (1 / p) := by
          rw [mul_assoc (2 * U_hat * C_Φ1), hδ_split]
      _ ≤ ((ε_rel / 3) * c_g) * δ ^ (1 / p) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (ε_rel / 3) * (c_g * δ ^ (1 / p)) := by ring
  -- Step 5: Now with `δ` FIXED, choose `r` large enough so BOTH `B(r)/3^r` and `r/3^r` kill the remaining two terms!
  obtain ⟨D₀, hD₀⟩ := hamp δ hδ_pos hδ_le0
  let η_target : ℝ := (ε_rel / 3) * (c_g * δ ^ (1 / p))
  have hη_pos : 0 < η_target := by positivity
  let ε_B : ℝ := min (1 / (2 * ((3 ^ s : ℕ) : ℝ))) (η_target / (4 * (U_hat * H_dyad * ((3 ^ s : ℕ) : ℝ) + 1)))
  have hεB_pos : 0 < ε_B := lt_min (by positivity) (div_pos hη_pos (by positivity))
  obtain ⟨R_B, hRB⟩ := hB ε_B hεB_pos
  let C_tail : ℝ := 2 * U_hat * (C_Φ1 * (T : ℝ)) + 8 * U_hat * H_dyad * ((3 ^ s : ℕ) : ℝ) +
      4 * U_hat * H_dyad * ((3 ^ s : ℕ) : ℝ) + 1
  have hCtail_pos : 0 < C_tail := by positivity
  obtain ⟨R_tail, hRtail⟩ : ∃ R_tail : ℕ, C_tail * (2 / 3 : ℝ) ^ R_tail < η_target / 2 := by
    obtain ⟨R_tail, hR⟩ := exists_pow_lt_of_lt_one (div_pos (by positivity : 0 < η_target / 2) hCtail_pos)
      (by norm_num : (2 / 3 : ℝ) < 1)
    exact ⟨R_tail, by rwa [lt_div_iff₀' hCtail_pos] at hR⟩
  let r : ℕ := max (max (max D₀ r₀) (max R_B R_tail)) (s + 2)
  have hr_D0 : D₀ ≤ r := le_trans (le_trans (le_max_left D₀ r₀) (le_max_left _ _)) (le_max_left _ _)
  have hr_r0 : r₀ ≤ r := le_trans (le_trans (le_max_right D₀ r₀) (le_max_left _ _)) (le_max_left _ _)
  have hr_RB : R_B ≤ r := le_trans (le_trans (le_max_left R_B R_tail) (le_max_right _ _)) (le_max_left _ _)
  have hr_Rt : R_tail ≤ r := le_trans (le_trans (le_max_right R_B R_tail) (le_max_right _ _)) (le_max_left _ _)
  obtain ⟨_hr2, hsr, _hf_pos, hg0_pos, hf_lo, _, hg0_cp, _, hg0_amp⟩ := hD₀ r hr_D0
  have hr1 : 1 ≤ r := by omega
  let f : Fin (3 ^ r) → ℝ := prodWave s r u (dyadWave p M₀ L T δ)
  let g₀ : Fin (3 ^ r) → ℝ := projVrAt r hr1 f
  have hg0_norm_ge : c_g * δ ^ (1 / p) ≤ lpNorm p g₀ := by
    have hpow_ge : ((((2 : ℝ) / 3) ^ p + 2 * ((1 : ℝ) / 3) ^ p) * c₀) * δ ≤ lpMeanPow p g₀ := by
      rw [hg0_cp]; nlinarith [show (0 : ℝ) < ((2 : ℝ) / 3) ^ p + 2 * ((1 : ℝ) / 3) ^ p by positivity]
    unfold lpNorm
    calc c_g * δ ^ (1 / p) = (((((2 : ℝ) / 3) ^ p + 2 * ((1 : ℝ) / 3) ^ p) * c₀) * δ) ^ (1 / p) := by
          dsimp only [c_g]; rw [Real.mul_rpow (by positivity) hδ_pos.le]
      _ ≤ (lpMeanPow p g₀) ^ (1 / p) := Real.rpow_le_rpow (by positivity) hpow_ge (by positivity)
  -- Step 6: Define `S ξ := isLowFreq r (B r) ξ ∨ isDyadicFreq r ξ` and `g := g₀ - bandPart r S g₀`!
  let S : ZMod (3 ^ r) → Prop := fun ξ => isLowFreq r (B r) ξ ∨ isDyadicFreq r ξ
  have hS_symm : ∀ ξ : ZMod (3 ^ r), S (-ξ) ↔ S ξ := fun ξ => by
    dsimp only [S]; rw [isLowFreq_neg, isDyadicFreq_neg]
  let bp : Fin (3 ^ r) → ℝ := bandPart r S g₀
  let g : Fin (3 ^ r) → ℝ := fun y => g₀ y - bp y
  have hg0_prev0 : ∀ y, projPrev r hr1 g₀ y = 0 := fun y => by
    have hpm := projMod_projVrAt (m := r - 1) (d := r) (by omega) f y
    have heq : projPrev r hr1 g₀ y = projMod (r - 1) r (by omega) g₀ y := by
      unfold projPrev projMod
      have hsub : r - (r - 1) = 1 := by omega
      have h31 : ((3 ^ (r - (r - 1)) : ℕ) : ℝ) = 3 := by rw [hsub]; norm_num
      rw [h31]; congr 1
      let e : Fin 3 ≃ Fin (3 ^ (r - (r - 1))) := finCongr (by rw [hsub]; norm_num)
      exact Fintype.sum_equiv e _ _ (fun j => congrArg g₀ (Fin.ext rfl))
    rw [heq, hpm]
  have hg_dft : ∀ ξ : ZMod (3 ^ r), dft3Avg r g ξ = if S ξ then 0 else dft3Avg r g₀ ξ := fun ξ => by
    dsimp only [g, bp]; rw [dft3Avg_sub, dft3Avg_bandPart hS_symm]
    split_ifs <;> ring
  have hg_prev0 : ∀ y, projPrev r hr1 g y = 0 := fun y =>
    projPrev_eq_zero_of_dft3Avg_three_mul_zero hr1 g (fun η => by
      rw [hg_dft]; split_ifs
      · rfl
      · exact dft3Avg_three_mul_eq_zero_of_projPrev_zero hr1 g₀ hg0_prev0 η) y
  -- Step 7: Combine our two clean helper lemmas to get `lpNorm p bp < ε_rel * lpNorm p g₀`!
  have h3r_pos : (0 : ℝ) < ((3 ^ r : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have h3s_pos : (0 : ℝ) < ((3 ^ s : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have h3r_eq : ((3 ^ r : ℕ) : ℝ) = ((3 ^ s : ℕ) : ℝ) * ((3 ^ (r - s) : ℕ) : ℝ) := by
    exact_mod_cast (show 3 ^ r = 3 ^ s * 3 ^ (r - s) by rw [← pow_add, Nat.add_sub_of_le hsr])
  have hpow_r_le : (((r + 1 : ℕ) : ℝ)) / ((3 ^ r : ℕ) : ℝ) ≤ (2 / 3 : ℝ) ^ r := by
    have hnat : r + 1 ≤ 2 ^ r := by
      clear * -; induction r with
      | zero => decide
      | succ n ih => rw [pow_succ']; have : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide); omega
    have hR : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast hnat
    rw [div_pow, show ((3 ^ r : ℕ) : ℝ) = (3 : ℝ) ^ r by push_cast; rfl]
    exact div_le_div_of_nonneg_right hR (by positivity)
  have htail_small : C_tail * (((r + 1 : ℕ) : ℝ) / ((3 ^ r : ℕ) : ℝ)) < η_target / 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (le_trans hpow_r_le (pow_le_pow_of_le_one (by norm_num) (by norm_num) hr_Rt)) hCtail_pos.le) hRtail
  have hinv_le_r : 1 / ((3 ^ r : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) / ((3 ^ r : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ r + 1)) h3r_pos.le
  have hB_r := hRB r hr_RB
  have hB_lt_half : B r < ((3 ^ (r - s) : ℕ) : ℝ) / 2 := by
    have h1 : B r / ((3 ^ r : ℕ) : ℝ) < 1 / (2 * ((3 ^ s : ℕ) : ℝ)) := lt_of_lt_of_le hB_r (min_le_left _ _)
    have h2 : B r < ((3 ^ r : ℕ) : ℝ) / (2 * ((3 ^ s : ℕ) : ℝ)) := by
      have := (div_lt_iff₀ h3r_pos).mp h1
      linarith [show 1 / (2 * ((3 ^ s : ℕ) : ℝ)) * ((3 ^ r : ℕ) : ℝ) =
        ((3 ^ r : ℕ) : ℝ) / (2 * ((3 ^ s : ℕ) : ℝ)) by ring]
    rw [h3r_eq] at h2
    have hcancel : ((3 ^ s : ℕ) : ℝ) * ((3 ^ (r - s) : ℕ) : ℝ) / (2 * ((3 ^ s : ℕ) : ℝ)) =
        ((3 ^ (r - s) : ℕ) : ℝ) / 2 := by field_simp [h3s_pos.ne']
    linarith
  have hlow_sum : ∑ ξ ∈ (Finset.univ : Finset (ZMod (3 ^ r))).filter (fun ξ => isLowFreq r (B r) ξ),
      ‖dft3Avg r g₀ ξ‖ < η_target := by
    have hlow_le := barrier18_low_band_sum_le (p := p) (M₀ := M₀) (L := L) (T := T) hsr hr1 hδ_pos hB_lt_half u hu_mean0
    dsimp only at hlow_le
    have hpart1 : 2 * (max (B r) 0 / ((3 ^ r : ℕ) : ℝ)) * (U_hat * H_dyad * ((3 ^ s : ℕ) : ℝ)) < η_target / 2 := by
      have hmax_lt : max (B r) 0 / ((3 ^ r : ℕ) : ℝ) < η_target / (4 * (U_hat * H_dyad * ((3 ^ s : ℕ) : ℝ) + 1)) := by
        by_cases hB0 : 0 ≤ B r
        · rw [max_eq_left hB0]; exact lt_of_lt_of_le hB_r (min_le_right _ _)
        · rw [max_eq_right (le_of_not_ge hB0), zero_div]; exact div_pos hη_pos (by positivity)
      have h1 : 2 * (max (B r) 0 / ((3 ^ r : ℕ) : ℝ)) * (U_hat * H_dyad * ((3 ^ s : ℕ) : ℝ) + 1) < η_target / 2 := by
        have hm := (lt_div_iff₀ (show 0 < 4 * (U_hat * H_dyad * ((3 ^ s : ℕ) : ℝ) + 1) by positivity)).mp hmax_lt
        linarith
      have hnn : 0 ≤ 2 * (max (B r) 0 / ((3 ^ r : ℕ) : ℝ)) := by positivity
      linarith
    have hpart2 : 4 * U_hat * H_dyad * ((3 ^ s : ℕ) : ℝ) * (1 / ((3 ^ r : ℕ) : ℝ)) < η_target / 2 := by
      have hC_ge : 4 * U_hat * H_dyad * ((3 ^ s : ℕ) : ℝ) ≤ C_tail := by
        have hnn1 : 0 ≤ 2 * U_hat * (C_Φ1 * (T : ℝ)) := by positivity
        have hnn2 : 0 ≤ 8 * U_hat * H_dyad * ((3 ^ s : ℕ) : ℝ) := by positivity
        dsimp only [C_tail]; linarith
      calc _ ≤ C_tail * (1 / ((3 ^ r : ℕ) : ℝ)) := mul_le_mul_of_nonneg_right hC_ge (by positivity)
        _ ≤ C_tail * (((r + 1 : ℕ) : ℝ) / ((3 ^ r : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hinv_le_r hCtail_pos.le
        _ < η_target / 2 := htail_small
    have hrew : (2 * max (B r) 0 + 4) * (U_hat * H_dyad * ((3 ^ s : ℕ) : ℝ) / ((3 ^ r : ℕ) : ℝ)) =
        2 * (max (B r) 0 / ((3 ^ r : ℕ) : ℝ)) * (U_hat * H_dyad * ((3 ^ s : ℕ) : ℝ)) +
        4 * U_hat * H_dyad * ((3 ^ s : ℕ) : ℝ) * (1 / ((3 ^ r : ℕ) : ℝ)) := by ring
    linarith only [hlow_le, hrew, hpart1, hpart2]
  have hdyad_sum : ∑ ξ ∈ (Finset.univ : Finset (ZMod (3 ^ r))).filter (fun ξ => isDyadicFreq r ξ),
      ‖dft3Avg r g₀ ξ‖ < 2 * η_target := by
    have hdy_le : ∑ ξ ∈ (Finset.univ : Finset (ZMod (3 ^ r))).filter (fun ξ => isDyadicFreq r ξ), ‖dft3Avg r g₀ ξ‖ ≤
        2 * U_hat * C_Φ1 * δ +
        2 * U_hat * (C_Φ1 * (T : ℝ)) / ((3 ^ r : ℕ) : ℝ) +
        8 * U_hat * H_dyad * ((3 ^ s : ℕ) : ℝ) * ((r : ℝ) / ((3 ^ r : ℕ) : ℝ)) :=
      barrier18_dyadic_band_sum_le (T := T) hp0 hM0 hsr hr1 hδ_pos hδ_lt6 u hu_mean0
    have hnear_le : 2 * U_hat * C_Φ1 * δ ≤ η_target := hnear_bound
    have hr_le : (r : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ r
    have h1 : 2 * U_hat * (C_Φ1 * (T : ℝ)) * (1 / ((3 ^ r : ℕ) : ℝ)) ≤
        2 * U_hat * (C_Φ1 * (T : ℝ)) * (((r + 1 : ℕ) : ℝ) / ((3 ^ r : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hinv_le_r (by positivity)
    have h2 : 8 * U_hat * H_dyad * ((3 ^ s : ℕ) : ℝ) * ((r : ℝ) / ((3 ^ r : ℕ) : ℝ)) ≤
        8 * U_hat * H_dyad * ((3 ^ s : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) / ((3 ^ r : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hr_le h3r_pos.le) (by positivity)
    have hsum_coeff : 2 * U_hat * (C_Φ1 * (T : ℝ)) + 8 * U_hat * H_dyad * ((3 ^ s : ℕ) : ℝ) ≤ C_tail := by
      have hnn : 0 ≤ 4 * U_hat * H_dyad * ((3 ^ s : ℕ) : ℝ) := by positivity
      dsimp only [C_tail]; linarith
    have htail_dyad : 2 * U_hat * (C_Φ1 * (T : ℝ)) / ((3 ^ r : ℕ) : ℝ) +
        8 * U_hat * H_dyad * ((3 ^ s : ℕ) : ℝ) * ((r : ℝ) / ((3 ^ r : ℕ) : ℝ)) < η_target / 2 := by
      have hrew1 : 2 * U_hat * (C_Φ1 * (T : ℝ)) / ((3 ^ r : ℕ) : ℝ) =
          2 * U_hat * (C_Φ1 * (T : ℝ)) * (1 / ((3 ^ r : ℕ) : ℝ)) := by ring
      rw [hrew1]
      calc _ ≤ (2 * U_hat * (C_Φ1 * (T : ℝ)) + 8 * U_hat * H_dyad * ((3 ^ s : ℕ) : ℝ)) *
              (((r + 1 : ℕ) : ℝ) / ((3 ^ r : ℕ) : ℝ)) := by linarith only [h1, h2]
        _ ≤ C_tail * (((r + 1 : ℕ) : ℝ) / ((3 ^ r : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right hsum_coeff (by positivity)
        _ < η_target / 2 := htail_small
    linarith only [hdy_le, hnear_le, htail_dyad, hη_pos]
  have hbp_lt : lpNorm p bp < ε_rel * lpNorm p g₀ := by
    let T_low : Finset (ZMod (3 ^ r)) := (Finset.univ : Finset (ZMod (3 ^ r))).filter (fun ξ => isLowFreq r (B r) ξ)
    let T_dyad : Finset (ZMod (3 ^ r)) := (Finset.univ : Finset (ZMod (3 ^ r))).filter (fun ξ => isDyadicFreq r ξ)
    have hbp_le : lpNorm p bp ≤ ∑ ξ ∈ T_low ∪ T_dyad, ‖dft3Avg r g₀ ξ‖ :=
      lpNorm_bandPart_le hS_symm hp0 g₀ (T_low ∪ T_dyad) fun ξ hξ => by
        rw [Finset.mem_union]; rcases hξ with h1 | h2
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    have hsplit : ∑ ξ ∈ T_low ∪ T_dyad, ‖dft3Avg r g₀ ξ‖ ≤
        (∑ ξ ∈ T_low, ‖dft3Avg r g₀ ξ‖) + (∑ ξ ∈ T_dyad, ‖dft3Avg r g₀ ξ‖) := by
      have hu := Finset.sum_union_inter (s₁ := T_low) (s₂ := T_dyad) (f := fun ξ => ‖dft3Avg r g₀ ξ‖)
      have hnn : 0 ≤ ∑ ξ ∈ T_low ∩ T_dyad, ‖dft3Avg r g₀ ξ‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      linarith only [hu, hnn]
    have h3η : 3 * η_target ≤ ε_rel * lpNorm p g₀ := by
      have h1 : 3 * η_target = ε_rel * (c_g * δ ^ (1 / p)) := by dsimp only [η_target]; ring
      rw [h1]; exact mul_le_mul_of_nonneg_left hg0_norm_ge hε_rel_pos.le
    linarith only [hbp_le, hsplit, hlow_sum, hdyad_sum, h3η]
  -- Step 8: Deduce `0 < lpNorm p g` and `γ * lpNorm p g < lpNorm p (wall1Iter spec k g)` via triangle inequality!
  have hg_pos : 0 < lpNorm p g := by
    have htri := lpNorm_reverse_triangle hp1 g₀ g
    have hsub_eq : (fun y => g₀ y - g y) = bp := by ext y; dsimp only [g]; ring
    rw [hsub_eq] at htri
    have hhalf_mul : ε_rel * lpNorm p g₀ ≤ (1 / 2) * lpNorm p g₀ :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hg0_pos.le
    linarith only [htri, hbp_lt, hhalf_mul, hg0_pos]
  have hg_amp : γ * lpNorm p g < lpNorm p (wall1Iter spec k g) := by
    have hlin : (fun y => wall1Iter spec k g₀ y - wall1Iter spec k g y) = wall1Iter spec k bp := by
      have hiter_sub : ∀ (m : ℕ) {n : ℕ} (h₁ h₂ : Fin (3 ^ n) → ℝ),
          (fun y => wall1Iter spec m h₁ y - wall1Iter spec m h₂ y) = wall1Iter spec m (fun y => h₁ y - h₂ y) := by
        intro m; induction m with
        | zero => intro n h₁ h₂; rfl
        | succ m ih =>
          intro n h₁ h₂
          have hstep_sub : ∀ {l : ℕ} (a b : Fin (3 ^ l) → ℝ),
              (fun y => wall1Step spec a y - wall1Step spec b y) = wall1Step spec (fun y => a y - b y) := by
            intro l a b; ext y; unfold wall1Step wall1Trunc
            rw [← mul_sub, ← Finset.sum_sub_distrib]
            congr 1; refine Finset.sum_congr rfl fun j _ => ?_
            rw [← mul_sub]; congr 1; unfold wall1Branch
            split_ifs <;> ring
          change (fun y => wall1Step spec (wall1Iter spec m h₁) y - wall1Step spec (wall1Iter spec m h₂) y) =
            wall1Step spec (wall1Iter spec m (fun y => h₁ y - h₂ y))
          rw [hstep_sub, ih]
      have hsub_eq : (fun y => g₀ y - g y) = bp := by ext y; dsimp only [g]; ring
      rw [hiter_sub k g₀ g, hsub_eq]
    have htri_out := lpNorm_reverse_triangle hp1 (wall1Iter spec k g₀) (wall1Iter spec k g)
    rw [hlin] at htri_out
    have hKbp : lpNorm p (wall1Iter spec k bp) ≤ (2 : ℝ) ^ k * lpNorm p bp :=
      lpNorm_wall1Iter_le spec k hp1 bp
    have hg_le : lpNorm p g ≤ lpNorm p g₀ + lpNorm p bp := lpNorm_sub_le hp1 g₀ bp
    have hε_b : ε_rel ≤ (γ₂ - γ₁) / (2 * (γ₁ + (2 : ℝ) ^ k)) := min_le_right _ _
    have hε_mul : (γ₁ + (2 : ℝ) ^ k) * ε_rel ≤ (γ₂ - γ₁) / 2 := by
      have hm := (le_div_iff₀' (show 0 < 2 * (γ₁ + (2 : ℝ) ^ k) by positivity)).mp hε_b
      linarith only [hm]
    have hbp_comb : (γ₁ + (2 : ℝ) ^ k) * lpNorm p bp < ((γ₂ - γ₁) / 2) * lpNorm p g₀ := by
      have h1 : (γ₁ + (2 : ℝ) ^ k) * lpNorm p bp < (γ₁ + (2 : ℝ) ^ k) * (ε_rel * lpNorm p g₀) :=
        mul_lt_mul_of_pos_left hbp_lt (by positivity)
      have h2 : (γ₁ + (2 : ℝ) ^ k) * (ε_rel * lpNorm p g₀) = ((γ₁ + (2 : ℝ) ^ k) * ε_rel) * lpNorm p g₀ := by ring
      have h3 : ((γ₁ + (2 : ℝ) ^ k) * ε_rel) * lpNorm p g₀ ≤ ((γ₂ - γ₁) / 2) * lpNorm p g₀ :=
        mul_le_mul_of_nonneg_right hε_mul hg0_pos.le
      linarith only [h1, h2, h3]
    have hγ1_mul : γ₁ * lpNorm p g ≤ γ₁ * lpNorm p g₀ + γ₁ * lpNorm p bp := by
      have := mul_le_mul_of_nonneg_left hg_le hγ₁_pos.le; linarith only [this]
    have hγ_le_mul : γ * lpNorm p g ≤ γ₁ * lpNorm p g := mul_le_mul_of_nonneg_right hγ_le_γ₁ hg_pos.le
    have hmargin_pos : 0 < ((γ₂ - γ₁) / 2) * lpNorm p g₀ := by positivity
    have hrew_comb : (γ₁ + (2 : ℝ) ^ k) * lpNorm p bp = γ₁ * lpNorm p bp + (2 : ℝ) ^ k * lpNorm p bp := by ring
    have hrew_gap : γ₂ * lpNorm p g₀ - ((γ₂ - γ₁) / 2) * lpNorm p g₀ =
        γ₁ * lpNorm p g₀ + ((γ₂ - γ₁) / 2) * lpNorm p g₀ := by ring
    linarith only [htri_out, hKbp, hg0_amp, hbp_comb, hγ1_mul, hγ_le_mul, hmargin_pos, hrew_comb, hrew_gap]
  refine ⟨r, hr1, g, hr_r0, hg_prev0, ?_, ?_, hg_pos, hg_amp⟩
  · intro ξ hlow; rw [hg_dft]; simp [S, hlow]
  · intro ξ hdyad; rw [hg_dft]; simp [S, hdyad]

/-- Helper: ANY polynomial-or-sqrt cutoff `B r = c * 3^(r / 2)` (with `c ≥ 0`) satisfies `B r / 3^r → 0`! -/
theorem sqrt_cutoff_tendsto_zero (c : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ r : ℕ, R ≤ r → (c * (3 : ℝ) ^ ((r : ℝ) / 2)) / ((3 ^ r : ℕ) : ℝ) < ε := by
  intro ε hε
  let C : ℝ := max c 0 + 1
  have hC : 0 < C := by have : 0 ≤ max c 0 := le_max_right c 0; dsimp only [C]; linarith
  have hbase_lt1 : (1 / Real.sqrt 3 : ℝ) < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
    have : (1 : ℝ) = Real.sqrt 1 := by norm_num
    rw [this]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one (div_pos hε hC) hbase_lt1
  refine ⟨R, fun r hr => ?_⟩
  have h3r : ((3 ^ r : ℕ) : ℝ) = (3 : ℝ) ^ (r : ℝ) := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
  have hdiv_pow : (3 : ℝ) ^ ((r : ℝ) / 2) / (3 : ℝ) ^ (r : ℝ) = (1 / Real.sqrt 3) ^ r := by
    rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 3), show (r : ℝ) / 2 - (r : ℝ) = -((r : ℝ) / 2) by ring,
      Real.rpow_neg (by norm_num), one_div_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((3 : ℝ) ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul (by norm_num), one_div, one_div]; ring_nf
  have hmono : (1 / Real.sqrt 3) ^ r ≤ (1 / Real.sqrt 3) ^ R :=
    pow_le_pow_of_le_one (by positivity) hbase_lt1.le hr
  have hc_le : c ≤ C := le_trans (le_max_left c 0) (by dsimp only [C]; linarith)
  calc (c * (3 : ℝ) ^ ((r : ℝ) / 2)) / ((3 ^ r : ℕ) : ℝ)
      = c * ((3 : ℝ) ^ ((r : ℝ) / 2) / (3 : ℝ) ^ (r : ℝ)) := by rw [h3r, mul_div_assoc]
    _ = c * (1 / Real.sqrt 3) ^ r := by rw [hdiv_pow]
    _ ≤ C * (1 / Real.sqrt 3) ^ r := mul_le_mul_of_nonneg_right hc_le (by positivity)
    _ ≤ C * (1 / Real.sqrt 3) ^ R := mul_le_mul_of_nonneg_left hmono hC.le
    _ < ε := (lt_div_iff₀' hC).mp hR

/-- **BARRIER 18 (`K_2` Specialization with Explicit `c * 3^(r/2)` + All Dyadic Powers `{±2^j}` Exclusion)**:
For EVERY `p > 1`, `k ≥ 1`, `c : ℝ`, `r₀ : ℕ`, and `γ < M_k(p)^{1/p}`, there exists `r ≥ max r₀ 1` and
`g ∈ V_r` strictly orthogonal to BOTH `{circDist ξ < c * 3^(r/2)}` AND ALL `{±2^j}` with
`γ * ‖g‖_p < ‖K_2^k g‖_p`! -/
theorem wall1_barrier18_K2_sqrt_and_dyadic_nogo {p : ℝ} (hp : 1 < p) {k : ℕ} (hk : 1 ≤ k)
    (c : ℝ) (r₀ : ℕ) {γ : ℝ} (hγ : γ < (wall1Moment k2Spec k p) ^ (1 / p)) :
    ∃ (r : ℕ) (hr : 1 ≤ r) (g : Fin (3 ^ r) → ℝ),
      r₀ ≤ r ∧
      (∀ y, projPrev r hr g y = 0) ∧
      (∀ ξ : ZMod (3 ^ r), isLowFreq r (c * (3 : ℝ) ^ ((r : ℝ) / 2)) ξ → dft3Avg r g ξ = 0) ∧
      (∀ ξ : ZMod (3 ^ r), isDyadicFreq r ξ → dft3Avg r g ξ = 0) ∧
      0 < lpNorm p g ∧
      γ * lpNorm p g < lpNorm p (k2Iter k g) := by
  obtain ⟨r, hr, g, hr0, hg0, hlow, hdyad, hpos, hamp⟩ :=
    wall1_barrier18_high_archimedean_and_dyadic_nogo k2Spec hp hk
      (one_lt_wall1Moment k2Spec rfl rfl hk hp) r₀
      (fun m => c * (3 : ℝ) ^ ((m : ℝ) / 2)) (sqrt_cutoff_tendsto_zero c) hγ
  exact ⟨r, hr, g, hr0, hg0, hlow, hdyad, hpos, by rwa [← wall1Iter_k2Spec_eq_k2Iter k g]⟩

/-- **BARRIER 18 (`K_3^{Syr}` Specialization with `c * 3^(r/2)` + All Dyadic Powers `{±2^j}` Exclusion)**! -/
theorem wall1_barrier18_Syr3_sqrt_and_dyadic_nogo {p : ℝ} (hp : 1 < p) {k : ℕ} (hk : 1 ≤ k)
    (c : ℝ) (r₀ : ℕ) {γ : ℝ} (hγ : γ < (wall1Moment syr3Spec k p) ^ (1 / p)) :
    ∃ (r : ℕ) (hr : 1 ≤ r) (g : Fin (3 ^ r) → ℝ),
      r₀ ≤ r ∧
      (∀ y, projPrev r hr g y = 0) ∧
      (∀ ξ : ZMod (3 ^ r), isLowFreq r (c * (3 : ℝ) ^ ((r : ℝ) / 2)) ξ → dft3Avg r g ξ = 0) ∧
      (∀ ξ : ZMod (3 ^ r), isDyadicFreq r ξ → dft3Avg r g ξ = 0) ∧
      0 < lpNorm p g ∧
      γ * lpNorm p g < lpNorm p (wall1Iter syr3Spec k g) :=
  wall1_barrier18_high_archimedean_and_dyadic_nogo syr3Spec hp hk
    (one_lt_wall1Moment syr3Spec rfl rfl hk hp) r₀
    (fun m => c * (3 : ℝ) ^ ((m : ℝ) / 2)) (sqrt_cutoff_tendsto_zero c) hγ

/-!
### Section 2.3 — Barrier 19 (`[CI1]`): Exact 100%-Fourier-Flat Phase-Adversary Dichotomy
-/

/-- Exact rational certification helper: `q^2 < x^3` implies `q < x^(3/2)` (`0 ≤ q, 0 ≤ x`). -/
theorem rpow_three_halves_gt {q x : ℝ} (hq : 0 ≤ q) (hx : 0 ≤ x) (h : q ^ 2 < x ^ 3) :
    q < x ^ (3 / 2 : ℝ) := by
  have hsq : (x ^ (3 / 2 : ℝ)) ^ 2 = x ^ 3 := by
    rw [← Real.rpow_natCast (x ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hx]
    norm_num
  have hy_nn : 0 ≤ x ^ (3 / 2 : ℝ) := Real.rpow_nonneg hx _
  nlinarith [sq_nonneg (x ^ (3 / 2 : ℝ) - q)]

/-- Exact rational certification helper: `x^3 < q^2` implies `x^(3/2) < q` (`0 ≤ q, 0 ≤ x`). -/
theorem rpow_three_halves_lt {q x : ℝ} (hq : 0 ≤ q) (hx : 0 ≤ x) (h : x ^ 3 < q ^ 2) :
    x ^ (3 / 2 : ℝ) < q := by
  have hsq : (x ^ (3 / 2 : ℝ)) ^ 2 = x ^ 3 := by
    rw [← Real.rpow_natCast (x ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hx]
    norm_num
  have hy_nn : 0 ≤ x ^ (3 / 2 : ℝ) := Real.rpow_nonneg hx _
  nlinarith [sq_nonneg (x ^ (3 / 2 : ℝ) - q)]

/-- Point-mass delta function `δ_{x₀}` on `Fin (3^r)`. -/
def spikeAt (r : ℕ) (x₀ : Fin (3 ^ r)) (y : Fin (3 ^ r)) : ℝ :=
  if y = x₀ then 1 else 0

/-- Canonical 100%-Fourier-flat shell adversary `g_r^{(-1)} := (I - P_{r-1}) δ_{-1} ∈ V_r`. -/
noncomputable def flatSpikeNegOne (r : ℕ) (hr : 1 ≤ r) : Fin (3 ^ r) → ℝ :=
  projVrAt r hr (spikeAt r ⟨3 ^ r - 1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩)

/-- Pure-phase twin `g_r^{(0)} := (I - P_{r-1}) δ_{0} ∈ V_r` with 100% IDENTICAL Fourier magnitudes! -/
noncomputable def flatSpikeZero (r : ℕ) (hr : 1 ≤ r) : Fin (3 ^ r) → ℝ :=
  projVrAt r hr (spikeAt r ⟨0, Nat.pow_pos (by decide)⟩)

/-- Exact closed-form asymptotic `L^p` amplification factor `F(p) = (1/3)((3/2)^p + (9/8)^p / (1 - 4^(-p)))`. -/
noncomputable def barrier19LimitRatio (p : ℝ) : ℝ :=
  (1 / 3 : ℝ) * ((3 / 2 : ℝ) ^ p + (9 / 8 : ℝ) ^ p / (1 - (4 : ℝ) ^ (-p)))

/-- Exact `V_r` membership of `projVrAt r hr f`. -/
private theorem projPrev_projVrAt_eq_zero {r : ℕ} (hr : 1 ≤ r) (f : Fin (3 ^ r) → ℝ) (y : Fin (3 ^ r)) :
    projPrev r hr (projVrAt r hr f) y = 0 := by
  have hpm := projMod_projVrAt (m := r - 1) (d := r) (by omega) f y
  have heq : projPrev r hr (projVrAt r hr f) y = projMod (r - 1) r (by omega) (projVrAt r hr f) y := by
    unfold projPrev projMod
    have hsub : r - (r - 1) = 1 := by omega
    have h31 : ((3 ^ (r - (r - 1)) : ℕ) : ℝ) = 3 := by rw [hsub]; norm_num
    rw [h31]; congr 1
    let e : Fin 3 ≃ Fin (3 ^ (r - (r - 1))) := finCongr (by rw [hsub]; norm_num)
    exact Fintype.sum_equiv e _ _ (fun j => congrArg (projVrAt r hr f) (Fin.ext rfl))
  rw [heq, hpm]

/-- Exact Fourier transform of `spikeAt r x₀`: `dft3Avg r (spikeAt r x₀) ξ = 3^(-r) * e3 r (ξ * x₀)`. -/
theorem dft3Avg_spikeAt (r : ℕ) (x₀ : Fin (3 ^ r)) (ξ : ZMod (3 ^ r)) :
    dft3Avg r (spikeAt r x₀) ξ = (((3 ^ r : ℕ) : ℂ)⁻¹) * e3 r (ξ * (x₀.val : ZMod (3 ^ r))) := by
  unfold dft3Avg dft3 toZModC spikeAt
  congr 1
  rw [Finset.sum_eq_single (x₀.val : ZMod (3 ^ r))]
  · have hval : (x₀.val : ZMod (3 ^ r)).val = x₀.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt x₀.isLt]
    have hfin : (⟨(x₀.val : ZMod (3 ^ r)).val, ZMod.val_lt _⟩ : Fin (3 ^ r)) = x₀ := Fin.ext hval
    rw [hfin]; simp
  · intro x _ hne
    have hfin : (⟨x.val, ZMod.val_lt x⟩ : Fin (3 ^ r)) ≠ x₀ := by
      intro heq; apply hne
      have hv : x.val = x₀.val := congrArg Fin.val heq
      rw [← ZMod.natCast_zmod_val x, hv]
    simp [hfin]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Exact 100%-Fourier-Flatness of `projVrAt r hr (spikeAt r x₀)`**:
`dft3Avg` vanishes on `3 ∣ ξ` and has CONSTANT magnitude `3^(-r)` (i.e., `‖dft3‖ ≡ 1`) on ALL `3 ∤ ξ`! -/
theorem dft3Avg_projVrAt_spikeAt_zero_of_three_dvd {r : ℕ} (hr : 1 ≤ r) (x₀ : Fin (3 ^ r))
    {ξ : ZMod (3 ^ r)} (h3 : 3 ∣ ξ.val) :
    dft3Avg r (projVrAt r hr (spikeAt r x₀)) ξ = 0 := by
  obtain ⟨q, hq⟩ := h3
  have hξ : ξ = 3 * (q : ZMod (3 ^ r)) := by
    rw [← ZMod.natCast_zmod_val ξ, hq, Nat.cast_mul]; norm_num
  rw [hξ]
  exact dft3Avg_three_mul_eq_zero_of_projPrev_zero hr _ (projPrev_projVrAt_eq_zero hr _) _

theorem norm_dft3Avg_projVrAt_spikeAt_of_not_three_dvd {r : ℕ} (hr : 1 ≤ r) (x₀ : Fin (3 ^ r))
    {ξ : ZMod (3 ^ r)} (h3 : ¬ 3 ∣ ξ.val) :
    ‖dft3Avg r (projVrAt r hr (spikeAt r x₀)) ξ‖ = (((3 ^ r : ℕ) : ℝ)⁻¹) := by
  have hsub : dft3Avg r (projVrAt r hr (spikeAt r x₀)) ξ =
      dft3Avg r (spikeAt r x₀) ξ - dft3Avg r (projPrev r hr (spikeAt r x₀)) ξ :=
    dft3Avg_sub r _ _ ξ
  rw [hsub, dft3Avg_projPrev_of_not_three_dvd hr _ h3, sub_zero, dft3Avg_spikeAt,
    norm_mul, norm_inv, Complex.norm_natCast, e3_norm, mul_one]

/-- **100% Identical Fourier Magnitudes**: `flatSpikeNegOne r` and `flatSpikeZero r` have IDENTICAL
`‖dft3Avg r _ ξ‖` at EVERY SINGLE frequency `ξ : ZMod (3^r)` (they differ purely in Fourier phases)! -/
theorem flatSpikeNegOne_eq_flatSpikeZero_fourier_mag {r : ℕ} (hr : 1 ≤ r) (ξ : ZMod (3 ^ r)) :
    ‖dft3Avg r (flatSpikeNegOne r hr) ξ‖ = ‖dft3Avg r (flatSpikeZero r hr) ξ‖ := by
  unfold flatSpikeNegOne flatSpikeZero
  by_cases h3 : 3 ∣ ξ.val
  · rw [dft3Avg_projVrAt_spikeAt_zero_of_three_dvd hr _ h3,
        dft3Avg_projVrAt_spikeAt_zero_of_three_dvd hr _ h3]
  · rw [norm_dft3Avg_projVrAt_spikeAt_of_not_three_dvd hr _ h3,
        norm_dft3Avg_projVrAt_spikeAt_of_not_three_dvd hr _ h3]

/-- Exact cardinality of primitive frequencies `{ξ : ZMod (3^r) | ¬ 3 ∣ ξ.val}` is `2 * 3^(r-1)`. -/
theorem card_primitive_ZMod_three_pow {r : ℕ} (hr : 1 ≤ r) :
    ((Finset.univ : Finset (ZMod (3 ^ r))).filter (fun ξ => ¬ 3 ∣ ξ.val)).card = 2 * 3 ^ (r - 1) := by
  have hpow : 3 ^ r = 3 * 3 ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega]
    exact pow_succ' 3 (r - 1)
  have hbij : ((Finset.univ : Finset (ZMod (3 ^ r))).filter (fun ξ => ¬ 3 ∣ ξ.val)).card =
      (Finset.univ : Finset (Fin (3 ^ (r - 1)) × Fin 2)).card := by
    symm
    refine Finset.card_bij (fun p _ => ((3 * p.1.val + (p.2.val + 1) : ℕ) : ZMod (3 ^ r))) ?_ ?_ ?_
    · intro ⟨q, c⟩ _
      have hlt : 3 * q.val + (c.val + 1) < 3 ^ r := by
        have hq := q.isLt; have hc := c.isLt; rw [hpow]; omega
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have hc := c.isLt; omega
    · intro ⟨q₁, c₁⟩ _ ⟨q₂, c₂⟩ _ heq
      have hlt1 : 3 * q₁.val + (c₁.val + 1) < 3 ^ r := by
        have hq := q₁.isLt; have hc := c₁.isLt; rw [hpow]; omega
      have hlt2 : 3 * q₂.val + (c₂.val + 1) < 3 ^ r := by
        have hq := q₂.isLt; have hc := c₂.isLt; rw [hpow]; omega
      have hv := congrArg ZMod.val heq
      dsimp only at hv
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, ZMod.val_natCast, Nat.mod_eq_of_lt hlt2] at hv
      have hc1 := c₁.isLt; have hc2 := c₂.isLt
      ext <;> dsimp only <;> omega
    · intro ξ hξ
      have h3 : ¬ 3 ∣ ξ.val := (Finset.mem_filter.mp hξ).2
      let kξ : ℕ := ξ.val
      have hlt : kξ < 3 * 3 ^ (r - 1) := by simpa [hpow] using ZMod.val_lt ξ
      have hmod_ne0 : kξ % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
      have hmod_lt : kξ % 3 < 3 := Nat.mod_lt _ (by decide)
      refine ⟨(⟨kξ / 3, by omega⟩, ⟨kξ % 3 - 1, by omega⟩), Finset.mem_univ _, ?_⟩
      dsimp only
      have hrew : 3 * (kξ / 3) + (kξ % 3 - 1 + 1) = ξ.val := by dsimp only [kξ]; omega
      rw [hrew, ZMod.natCast_zmod_val]
  rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring

/-- **Exact Global Minimality of BOTH `‖ĝ‖_∞ / ‖g‖_2` AND Gowers `U^2` Norm on `V_r`**:
1. For EVERY `g ∈ V_r`, if `‖ĝ(ξ)‖ ≤ M` for all `ξ`, then `‖g‖_2^2 ≤ 2 · 3^(r-1) · M^2`
   (so `‖ĝ‖_∞ / ‖g‖_2 ≥ (2 · 3^(r-1))^(-1/2)`), AND
   `(‖g‖_2^2)^2 ≤ 2 · 3^(r-1) · ∑ ξ, ‖ĝ(ξ)‖^4` (so `‖g‖_{U^2} / ‖g‖_2 ≥ (2 · 3^(r-1))^(-1/4)`).
2. BOTH `flatSpikeNegOne r` AND `flatSpikeZero r` achieve **EXACT EQUALITY** in BOTH global minima! -/
theorem vr_fourier_flatness_and_gowers_u2_global_min {r : ℕ} (hr : 1 ≤ r) :
    (∀ (g : Fin (3 ^ r) → ℝ), (∀ y, projPrev r hr g y = 0) →
      (∀ (M : ℝ), 0 ≤ M → (∀ ξ, ‖dft3Avg r g ξ‖ ≤ M) →
        lpMeanPow 2 g ≤ ((2 * 3 ^ (r - 1) : ℕ) : ℝ) * M ^ 2) ∧
      (lpMeanPow 2 g) ^ 2 ≤ ((2 * 3 ^ (r - 1) : ℕ) : ℝ) * ∑ ξ : ZMod (3 ^ r), ‖dft3Avg r g ξ‖ ^ 4) ∧
    (∀ (x₀ : Fin (3 ^ r)),
      let g := projVrAt r hr (spikeAt r x₀)
      (∀ y, projPrev r hr g y = 0) ∧
      lpMeanPow 2 g = ((2 * 3 ^ (r - 1) : ℕ) : ℝ) * ((((3 ^ r : ℕ) : ℝ)⁻¹) ^ 2) ∧
      (lpMeanPow 2 g) ^ 2 = ((2 * 3 ^ (r - 1) : ℕ) : ℝ) * ∑ ξ : ZMod (3 ^ r), ‖dft3Avg r g ξ‖ ^ 4) := by
  let S_prim : Finset (ZMod (3 ^ r)) := (Finset.univ : Finset (ZMod (3 ^ r))).filter (fun ξ => ¬ 3 ∣ ξ.val)
  have hcard : S_prim.card = 2 * 3 ^ (r - 1) := card_primitive_ZMod_three_pow hr
  constructor
  · intro g hg
    have hzero3 : ∀ ξ : ZMod (3 ^ r), 3 ∣ ξ.val → dft3Avg r g ξ = 0 := by
      intro ξ ⟨q, hq⟩
      have hξ : ξ = 3 * (q : ZMod (3 ^ r)) := by
        rw [← ZMod.natCast_zmod_val ξ, hq, Nat.cast_mul]; norm_num
      rw [hξ]; exact dft3Avg_three_mul_eq_zero_of_projPrev_zero hr g hg q
    have hpl : lpMeanPow 2 g = ∑ ξ ∈ S_prim, ‖dft3Avg r g ξ‖ ^ 2 := by
      rw [← dft3Avg_plancherel r g]
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun ξ : ZMod (3 ^ r) => ¬ 3 ∣ ξ.val)]
      have h0 : ∑ ξ ∈ (Finset.univ : Finset (ZMod (3 ^ r))).filter (fun ξ => ¬ ¬ 3 ∣ ξ.val), ‖dft3Avg r g ξ‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun ξ hξ => by
          rw [hzero3 ξ (not_not.mp (Finset.mem_filter.mp hξ).2), norm_zero, zero_pow (by decide)]
      rw [h0, add_zero]
    constructor
    · intro M hM hbound
      rw [hpl]
      calc ∑ ξ ∈ S_prim, ‖dft3Avg r g ξ‖ ^ 2
          ≤ ∑ _ξ ∈ S_prim, M ^ 2 := Finset.sum_le_sum fun ξ _ =>
              pow_le_pow_left₀ (norm_nonneg _) (hbound ξ) 2
        _ = (S_prim.card : ℝ) * M ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((2 * 3 ^ (r - 1) : ℕ) : ℝ) * M ^ 2 := by rw [hcard]
    · have h4 : ∑ ξ ∈ S_prim, ‖dft3Avg r g ξ‖ ^ 4 ≤ ∑ ξ : ZMod (3 ^ r), ‖dft3Avg r g ξ‖ ^ 4 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      have hcs : (∑ ξ ∈ S_prim, ‖dft3Avg r g ξ‖ ^ 2) ^ 2 ≤
          (S_prim.card : ℝ) * ∑ ξ ∈ S_prim, ‖dft3Avg r g ξ‖ ^ 4 := by
        have hnn : 0 ≤ ∑ x ∈ S_prim, ∑ y ∈ S_prim, (‖dft3Avg r g x‖ ^ 2 - ‖dft3Avg r g y‖ ^ 2) ^ 2 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hexp : ∑ x ∈ S_prim, ∑ y ∈ S_prim, (‖dft3Avg r g x‖ ^ 2 - ‖dft3Avg r g y‖ ^ 2) ^ 2 =
            2 * ((S_prim.card : ℝ) * ∑ x ∈ S_prim, ‖dft3Avg r g x‖ ^ 4 -
              (∑ x ∈ S_prim, ‖dft3Avg r g x‖ ^ 2) ^ 2) := by
          have hsub : ∀ x y : ZMod (3 ^ r),
              (‖dft3Avg r g x‖ ^ 2 - ‖dft3Avg r g y‖ ^ 2) ^ 2 =
                ‖dft3Avg r g x‖ ^ 4 - 2 * (‖dft3Avg r g x‖ ^ 2 * ‖dft3Avg r g y‖ ^ 2) + ‖dft3Avg r g y‖ ^ 4 :=
            fun x y => by ring
          simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
          ring
        linarith
      rw [hpl]
      rw [hcard] at hcs
      exact le_trans hcs (mul_le_mul_of_nonneg_left h4 (by positivity))
  · intro x₀; dsimp only
    let g := projVrAt r hr (spikeAt r x₀)
    have hprev : ∀ y, projPrev r hr g y = 0 := projPrev_projVrAt_eq_zero hr _
    have hpl : lpMeanPow 2 g = ((2 * 3 ^ (r - 1) : ℕ) : ℝ) * ((((3 ^ r : ℕ) : ℝ)⁻¹) ^ 2) := by
      rw [← dft3Avg_plancherel r g]
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun ξ : ZMod (3 ^ r) => ¬ 3 ∣ ξ.val)]
      have h0 : ∑ ξ ∈ (Finset.univ : Finset (ZMod (3 ^ r))).filter (fun ξ => ¬ ¬ 3 ∣ ξ.val), ‖dft3Avg r g ξ‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun ξ hξ => by
          rw [dft3Avg_projVrAt_spikeAt_zero_of_three_dvd hr x₀ (not_not.mp (Finset.mem_filter.mp hξ).2),
            norm_zero, zero_pow (by decide)]
      rw [h0, add_zero]
      have hconst : ∑ ξ ∈ S_prim, ‖dft3Avg r g ξ‖ ^ 2 = ∑ _ξ ∈ S_prim, ((((3 ^ r : ℕ) : ℝ)⁻¹) ^ 2) :=
        Finset.sum_congr rfl fun ξ hξ => by
          rw [norm_dft3Avg_projVrAt_spikeAt_of_not_three_dvd hr x₀ (Finset.mem_filter.mp hξ).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul, hcard]
    have h4 : ∑ ξ : ZMod (3 ^ r), ‖dft3Avg r g ξ‖ ^ 4 = ((2 * 3 ^ (r - 1) : ℕ) : ℝ) * ((((3 ^ r : ℕ) : ℝ)⁻¹) ^ 4) := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun ξ : ZMod (3 ^ r) => ¬ 3 ∣ ξ.val)]
      have h0 : ∑ ξ ∈ (Finset.univ : Finset (ZMod (3 ^ r))).filter (fun ξ => ¬ ¬ 3 ∣ ξ.val), ‖dft3Avg r g ξ‖ ^ 4 = 0 :=
        Finset.sum_eq_zero fun ξ hξ => by
          rw [dft3Avg_projVrAt_spikeAt_zero_of_three_dvd hr x₀ (not_not.mp (Finset.mem_filter.mp hξ).2),
            norm_zero, zero_pow (by decide)]
      rw [h0, add_zero]
      have hconst : ∑ ξ ∈ S_prim, ‖dft3Avg r g ξ‖ ^ 4 = ∑ _ξ ∈ S_prim, ((((3 ^ r : ℕ) : ℝ)⁻¹) ^ 4) :=
        Finset.sum_congr rfl fun ξ hξ => by
          rw [norm_dft3Avg_projVrAt_spikeAt_of_not_three_dvd hr x₀ (Finset.mem_filter.mp hξ).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul, hcard]
    refine ⟨hprev, hpl, ?_⟩
    rw [hpl, h4]; ring

/-- **10-Line Elementary Proof of `barrier19LimitRatio p > 1` for EVERY `p > 1`**:
Uses ONLY `Real.add_one_le_exp` three times and `16384 < 19683` (`(27/16)^3 > 4`)! -/
theorem one_lt_barrier19LimitRatio {p : ℝ} (hp : 1 < p) : 1 < barrier19LimitRatio p := by
  let t : ℝ := p - 1
  have ht : 0 < t := by dsimp only [t]; linarith
  have hp_eq : p = 1 + t := by dsimp only [t]; ring
  have h1 : (3 / 2 : ℝ) * (1 + t * Real.log (3 / 2)) ≤ (3 / 2 : ℝ) ^ p := by
    rw [hp_eq, Real.rpow_add (by norm_num : (0 : ℝ) < 3 / 2), Real.rpow_one,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    have hexp := Real.add_one_le_exp (t * Real.log (3 / 2))
    rw [mul_comm (Real.log (3 / 2)) t]; linarith
  have h2 : (9 / 8 : ℝ) * (1 + t * Real.log (9 / 8)) ≤ (9 / 8 : ℝ) ^ p := by
    rw [hp_eq, Real.rpow_add (by norm_num : (0 : ℝ) < 9 / 8), Real.rpow_one,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 9 / 8)]
    have hexp := Real.add_one_le_exp (t * Real.log (9 / 8))
    rw [mul_comm (Real.log (9 / 8)) t]; linarith
  have h3 : (1 / 4 : ℝ) * (1 - t * Real.log 4) ≤ (4 : ℝ) ^ (-p) := by
    have hneg : -p = -1 + (-t) := by dsimp only [t]; ring
    rw [hneg, Real.rpow_add (by norm_num : (0 : ℝ) < 4), Real.rpow_neg_one,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hexp := Real.add_one_le_exp (-t * Real.log 4)
    have hcomm : Real.log 4 * (-t) = -t * Real.log 4 := by ring
    rw [hcomm]; linarith
  have h4p_lt1 : (4 : ℝ) ^ (-p) < 1 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
    exact inv_lt_one_of_one_lt₀ (by
      calc (1 : ℝ) < 4 ^ (1 : ℝ) := by norm_num
        _ < 4 ^ p := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hp)
  have hden_pos : 0 < 1 - (4 : ℝ) ^ (-p) := by linarith
  have hden_le : 1 - (4 : ℝ) ^ (-p) ≤ (3 / 4 : ℝ) * (1 + (1 / 3 : ℝ) * t * Real.log 4) := by linarith
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog32_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hlog98_pos : 0 < Real.log (9 / 8) := Real.log_pos (by norm_num)
  have hD_pos : 0 < 1 + (1 / 3 : ℝ) * t * Real.log 4 := by positivity
  have hdiv_ge : (3 / 2 : ℝ) * (1 + t * Real.log (9 / 8)) / (1 + (1 / 3 : ℝ) * t * Real.log 4) ≤
      (9 / 8 : ℝ) ^ p / (1 - (4 : ℝ) ^ (-p)) := by
    have hnum_nn : 0 ≤ (9 / 8 : ℝ) * (1 + t * Real.log (9 / 8)) := by positivity
    calc (3 / 2 : ℝ) * (1 + t * Real.log (9 / 8)) / (1 + (1 / 3 : ℝ) * t * Real.log 4)
        = (9 / 8 : ℝ) * (1 + t * Real.log (9 / 8)) / ((3 / 4 : ℝ) * (1 + (1 / 3 : ℝ) * t * Real.log 4)) := by
            field_simp [hD_pos.ne']; ring
      _ ≤ (9 / 8 : ℝ) ^ p / ((3 / 4 : ℝ) * (1 + (1 / 3 : ℝ) * t * Real.log 4)) :=
          div_le_div_of_nonneg_right h2 (by positivity)
      _ ≤ (9 / 8 : ℝ) ^ p / (1 - (4 : ℝ) ^ (-p)) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  -- Crucial rational log positivity: `log(3/2) + log(9/8) - (1/3) log 4 = (1/3) log(19683 / 16384) > 0`!
  have hlog_comb : 0 < Real.log (3 / 2) + Real.log (9 / 8) - (1 / 3 : ℝ) * Real.log 4 := by
    have hprod : Real.log (3 / 2) + Real.log (9 / 8) = Real.log (27 / 16) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have hcube : 3 * Real.log (27 / 16) = Real.log ((27 / 16 : ℝ) ^ 3) := by
      rw [Real.log_pow]; norm_num
    have hsub : 3 * (Real.log (3 / 2) + Real.log (9 / 8) - (1 / 3 : ℝ) * Real.log 4) =
        Real.log (19683 / 16384) := by
      rw [show 3 * (Real.log (3 / 2) + Real.log (9 / 8) - (1 / 3 : ℝ) * Real.log 4) =
        3 * (Real.log (3 / 2) + Real.log (9 / 8)) - Real.log 4 by ring,
        hprod, hcube, ← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    have hpos : 0 < Real.log (19683 / 16384) := Real.log_pos (by norm_num)
    linarith
  have hnum_strict : 3 * (1 + (1 / 3 : ℝ) * t * Real.log 4) <
      (3 / 2 : ℝ) * (1 + t * Real.log (3 / 2)) * (1 + (1 / 3 : ℝ) * t * Real.log 4) +
      (3 / 2 : ℝ) * (1 + t * Real.log (9 / 8)) := by
    have hdiff : (3 / 2 : ℝ) * (1 + t * Real.log (3 / 2)) * (1 + (1 / 3 : ℝ) * t * Real.log 4) +
        (3 / 2 : ℝ) * (1 + t * Real.log (9 / 8)) - 3 * (1 + (1 / 3 : ℝ) * t * Real.log 4) =
        (3 / 2 : ℝ) * t * (Real.log (3 / 2) + Real.log (9 / 8) - (1 / 3 : ℝ) * Real.log 4) +
        (1 / 2 : ℝ) * t ^ 2 * Real.log (3 / 2) * Real.log 4 := by ring
    have hpos1 : 0 < (3 / 2 : ℝ) * t * (Real.log (3 / 2) + Real.log (9 / 8) - (1 / 3 : ℝ) * Real.log 4) := by positivity
    have hpos2 : 0 < (1 / 2 : ℝ) * t ^ 2 * Real.log (3 / 2) * Real.log 4 := by positivity
    linarith
  have hgt3 : 3 < (3 / 2 : ℝ) * (1 + t * Real.log (3 / 2)) +
      (3 / 2 : ℝ) * (1 + t * Real.log (9 / 8)) / (1 + (1 / 3 : ℝ) * t * Real.log 4) := by
    have hmul := (lt_div_iff₀ hD_pos).mpr hnum_strict
    have hrew : ((3 / 2 : ℝ) * (1 + t * Real.log (3 / 2)) * (1 + (1 / 3 : ℝ) * t * Real.log 4) +
        (3 / 2 : ℝ) * (1 + t * Real.log (9 / 8))) / (1 + (1 / 3 : ℝ) * t * Real.log 4) =
        (3 / 2 : ℝ) * (1 + t * Real.log (3 / 2)) +
        (3 / 2 : ℝ) * (1 + t * Real.log (9 / 8)) / (1 + (1 / 3 : ℝ) * t * Real.log 4) := by
      field_simp [hD_pos.ne']
    linarith
  unfold barrier19LimitRatio
  linarith

/-- Helper: `(T4Map d)^[3^d] z = z` (exact period `3^d` of the Hull–Dobell single cycle). -/
private theorem T4Map_pow_card (d : ℕ) (z : Fin (3 ^ d)) : (T4Map d)^[3 ^ d] z = z := by
  have hbij := T4Map_orbit_bijective d z
  obtain ⟨j, hj⟩ := hbij.2 z
  dsimp only at hj
  by_cases hlast : j.val + 1 = 3 ^ d
  · rwa [hlast] at hj
  · have hlt : j.val + 1 < 3 ^ d := by omega
    have hstep : (T4Map d)^[0 + 1] z = (T4Map d)^[(j.val + 1) + 1] z := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hj]; rfl
    have heq : (⟨0, Nat.pow_pos (by decide)⟩ : Fin (3 ^ d)) = ⟨j.val + 1, hlt⟩ := hbij.1 hstep
    have hval := congrArg Fin.val heq; dsimp only at hval; omega

/-- Helper: `wall1T4 k2Spec d` equals `T4Map d` definitionally. -/
private theorem wall1T4_k2Spec_eq_T4Map (d : ℕ) : wall1T4 k2Spec d = T4Map d := rfl

/-- Exact closed-form evaluation of `wall1Step k2Spec (spikeAt r ⟨3^r - 1, _⟩)` along the
reverse Hull–Dobell cycle `z_j := (T4Map (r+1))^[3^(r+1) - j] (3^(r+1) - 1)` for ALL `r ≥ 1`! -/
private theorem wall1Step_k2Spec_spikeNegOne_exact {r : ℕ} (_hr : 1 ≤ r) :
    let L : ℕ := 3 ^ (r + 1)
    let xStar : Fin (3 ^ r) := ⟨3 ^ r - 1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩
    let y₂ : Fin (3 ^ (r + 1)) := ⟨L - 1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩
    let zOrb : Fin L → Fin (3 ^ (r + 1)) := fun j => (T4Map (r + 1))^[L - j.val] y₂
    Function.Bijective zOrb ∧
    (∀ j₁ j₂ : Fin L, j₁.val < 3 ^ r → j₂.val < 3 ^ r →
      (zOrb j₁).val % 3 ^ r = (zOrb j₂).val % 3 ^ r → j₁ = j₂) ∧
    (wall1Step k2Spec (spikeAt r xStar) (zOrb ⟨0, Nat.pow_pos (by decide)⟩) =
      (3 / 2 : ℝ) + (1 / 4 : ℝ) ^ (L - 1) * ((9 / 8 : ℝ) / (1 - (1 / 4 : ℝ) ^ L))) ∧
    (∀ j : Fin L, 1 ≤ j.val →
      wall1Step k2Spec (spikeAt r xStar) (zOrb j) =
        (1 / 4 : ℝ) ^ (j.val - 1) * ((9 / 8 : ℝ) / (1 - (1 / 4 : ℝ) ^ L))) := by
  intro L xStar y₂ zOrb
  have h3r_pos : 0 < 3 ^ r := Nat.pow_pos (by decide)
  have hL_eq : L = 3 * 3 ^ r := by dsimp only [L]; rw [pow_succ']
  have hL_pos : 0 < L := Nat.pow_pos (by decide)
  have hL_ge3 : 3 ≤ L := by have : 1 ≤ 3 ^ r := h3r_pos; omega
  -- Step 1: Identify `zOrb 0 = y₂` and `y₁ := zOrb 1`, verify `T4Map (r+1) y₁ = y₂`, and prove `zOrb` is bijective!
  have hz0 : zOrb ⟨0, hL_pos⟩ = y₂ := by
    dsimp only [zOrb]; rw [Nat.sub_zero]; exact T4Map_pow_card (r + 1) y₂
  have hT_z : ∀ j : Fin L, (T4Map (r + 1))^[j.val] (zOrb j) = y₂ := by
    intro j; dsimp only [zOrb]
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le j.isLt.le]
    exact T4Map_pow_card (r + 1) y₂
  have hz_bij : Function.Bijective zOrb := by
    rw [← Finite.injective_iff_bijective]
    intro j₁ j₂ heq
    have h1 : (T4Map (r + 1))^[L - j₁.val] y₂ = (T4Map (r + 1))^[L - j₂.val] y₂ := heq
    have hbij := T4Map_orbit_bijective (r + 1) y₂
    have hidx : (⟨L - j₁.val - 1, by omega⟩ : Fin L) = ⟨L - j₂.val - 1, by omega⟩ := by
      apply hbij.1
      change (T4Map (r + 1))^[L - j₁.val - 1 + 1] y₂ = (T4Map (r + 1))^[L - j₂.val - 1 + 1] y₂
      rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]
      exact h1
    exact Fin.ext (by have := congrArg Fin.val hidx; dsimp only at this; omega)
  -- Step 2: Disjoint `mod 3^r` cosets for `j < 3^r`:
  have hdisj : ∀ j₁ j₂ : Fin L, j₁.val < 3 ^ r → j₂.val < 3 ^ r →
      (zOrb j₁).val % 3 ^ r = (zOrb j₂).val % 3 ^ r → j₁ = j₂ := by
    intro j₁ j₂ hj₁ hj₂ hmod
    let y₂_mod : Fin (3 ^ r) := ⟨y₂.val % 3 ^ r, Nat.mod_lt _ h3r_pos⟩
    have hred : ∀ j : Fin L, j.val < 3 ^ r →
        (⟨(zOrb j).val % 3 ^ r, Nat.mod_lt _ h3r_pos⟩ : Fin (3 ^ r)) =
        (T4Map r)^[3 ^ r - j.val] y₂_mod := by
      intro j hj
      have hm := T4Map_iter_mod r 1 (L - j.val) y₂
      have hcast : (⟨(zOrb j).val % 3 ^ r, Nat.mod_lt _ h3r_pos⟩ : Fin (3 ^ r)) =
          (T4Map r)^[L - j.val] y₂_mod := by
        apply Fin.ext; exact hm
      rw [hcast]
      have hsplit : L - j.val = (3 ^ r - j.val) + 3 ^ r + 3 ^ r := by omega
      rw [hsplit, Function.iterate_add_apply, T4Map_pow_card r, Function.iterate_add_apply, T4Map_pow_card r]
    have heq_r : (T4Map r)^[3 ^ r - j₁.val] y₂_mod = (T4Map r)^[3 ^ r - j₂.val] y₂_mod := by
      rw [← hred j₁ hj₁, ← hred j₂ hj₂]; exact Fin.ext hmod
    have hbij_r := T4Map_orbit_bijective r y₂_mod
    have hidx : (⟨3 ^ r - j₁.val - 1, by omega⟩ : Fin (3 ^ r)) = ⟨3 ^ r - j₂.val - 1, by omega⟩ := by
      apply hbij_r.1
      change (T4Map r)^[3 ^ r - j₁.val - 1 + 1] y₂_mod = (T4Map r)^[3 ^ r - j₂.val - 1 + 1] y₂_mod
      rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]
      exact heq_r
    exact Fin.ext (by have := congrArg Fin.val hidx; dsimp only at this; omega)
  -- Step 3: Exact characterization of `wall1Branch k2Spec (spikeAt r xStar)`:
  -- Supported ONLY at `y₂ = zOrb 0` (value `3/2`) and `y₁ := zOrb 1` (value `3/4`)!
  let y₁ : Fin (3 ^ (r + 1)) := zOrb ⟨1, by omega⟩
  have hTy1 : T4Map (r + 1) y₁ = y₂ := by
    have := hT_z ⟨1, by omega⟩; simpa only [Function.iterate_one] using this
  have hy1_ne_y2 : y₁ ≠ y₂ := by
    intro h; rw [← hz0] at h
    have := congrArg Fin.val (hz_bij.1 h); dsimp only at this; omega
  have hbranch_exact : ∀ y : Fin (3 ^ (r + 1)),
      wall1Branch k2Spec (spikeAt r xStar) y =
        if y = y₂ then (3 / 2 : ℝ) else if y = y₁ then (3 / 4 : ℝ) else 0 := by
    intro y
    unfold wall1Branch k2Spec spikeAt; dsimp only
    -- Check the two branches `y.val % 3 = 0` and `y.val % 3 = 2`:
    have hy2_mod3 : y₂.val % 3 = 2 := by
      have : y₂.val = 3 * (3 ^ r - 1) + 2 := by dsimp only [y₂]; omega
      rw [this]; omega
    have hy2_div3 : (2 * (y₂.val / 3) + 1) % 3 ^ r = xStar.val := by
      have hdiv : y₂.val / 3 = 3 ^ r - 1 := by dsimp only [y₂]; omega
      rw [hdiv]
      have hrew : 2 * (3 ^ r - 1) + 1 = 3 ^ r + (3 ^ r - 1) := by omega
      rw [hrew, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hy1_mod3 : y₁.val % 3 = 0 := by
      have h4 : (4 * y₁.val + 2) % L = L - 1 := congrArg Fin.val hTy1
      have h3dvdL : 3 ∣ L := ⟨3 ^ r, hL_eq⟩
      have hmod3 : (4 * y₁.val + 2) % 3 = (L - 1) % 3 := by
        rw [← Nat.mod_mod_of_dvd (4 * y₁.val + 2) h3dvdL, h4]
      have hLm1 : (L - 1) % 3 = 2 := by omega
      omega
    have hy1_div3 : (4 * (y₁.val / 3) + 0) % 3 ^ r = xStar.val := by
      have h4 : (4 * y₁.val + 2) % L = L - 1 := congrArg Fin.val hTy1
      have h3q : y₁.val = 3 * (y₁.val / 3) := by omega
      have h4q : (3 * (4 * (y₁.val / 3)) + 2) % (3 * 3 ^ r) = 3 * 3 ^ r - 1 := by
        rw [← hL_eq]; simpa only [← h3q, show 3 * (4 * (y₁.val / 3)) = 4 * (3 * (y₁.val / 3)) by ring] using h4
      have hdiv : (3 * (4 * (y₁.val / 3)) + 2) % (3 * 3 ^ r) = 3 * ((4 * (y₁.val / 3)) % 3 ^ r) + 2 := by
        have hlt : 2 < 3 := by decide
        have hm := Nat.mul_mod_mul_left 3 (4 * (y₁.val / 3)) (3 ^ r)
        have hlt_rem : 3 * ((4 * (y₁.val / 3)) % 3 ^ r) + 2 < 3 * 3 ^ r := by
          have := Nat.mod_lt (4 * (y₁.val / 3)) h3r_pos; omega
        have hquot := Nat.div_add_mod (4 * (y₁.val / 3)) (3 ^ r)
        have hrew : 3 * (4 * (y₁.val / 3)) + 2 = (3 * 3 ^ r) * (4 * (y₁.val / 3) / 3 ^ r) +
            (3 * ((4 * (y₁.val / 3)) % 3 ^ r) + 2) := by linarith
        rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_rem]
      rw [hdiv] at h4q
      rw [add_zero]; dsimp only [xStar]; omega
    by_cases hy2 : y = y₂
    · subst hy2
      have hfin_eq : (⟨(2 * (y₂.val / 3) + 1) % 3 ^ r, Nat.mod_lt _ h3r_pos⟩ : Fin (3 ^ r)) = xStar :=
        Fin.ext hy2_div3
      simp [hy2_mod3, hfin_eq]
    · by_cases hy1 : y = y₁
      · subst hy1
        have hfin_eq : (⟨(4 * (y₁.val / 3)) % 3 ^ r, Nat.mod_lt _ h3r_pos⟩ : Fin (3 ^ r)) = xStar :=
          Fin.ext (by simpa only [add_zero] using hy1_div3)
        simp [hy1_mod3, hy1_ne_y2, hfin_eq]
      · -- Neither `y₁` nor `y₂`: both `if` branches give `0`!
        simp only [hy2, hy1, ↓reduceIte]
        by_cases hm0 : y.val % 3 = 0
        · simp only [hm0, add_zero, ↓reduceIte]
          suffices hne : (⟨(4 * (y.val / 3)) % 3 ^ r, Nat.mod_lt _ h3r_pos⟩ : Fin (3 ^ r)) ≠ xStar by
            simp [hne]
          intro heq
          have hmod_r : (4 * (y.val / 3)) % 3 ^ r = 3 ^ r - 1 := by
            have := congrArg Fin.val heq; dsimp only [xStar] at this; omega
          have hTy : T4Map (r + 1) y = y₂ := by
            apply Fin.ext; change (4 * y.val + 2) % L = L - 1
            have hy4 : 4 * y.val = 3 * (4 * (y.val / 3)) := by omega
            have hquot := Nat.div_add_mod (4 * (y.val / 3)) (3 ^ r)
            have h3mul : 3 * (3 ^ r * (4 * (y.val / 3) / 3 ^ r) + (4 * (y.val / 3)) % 3 ^ r) =
                3 * (4 * (y.val / 3)) := congrArg (3 * ·) hquot
            have hassoc : 3 * (3 ^ r * (4 * (y.val / 3) / 3 ^ r)) = L * (4 * (y.val / 3) / 3 ^ r) := by
              rw [hL_eq]; ring
            have hrew : 4 * y.val + 2 = L * (4 * (y.val / 3) / 3 ^ r) + (L - 1) := by
              omega
            rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          exact hy1 ((T4Map_bijective (r + 1)).1 (hTy.trans hTy1.symm))
        · simp only [hm0, ↓reduceIte]
          by_cases hm2 : y.val % 3 = 2
          · simp only [hm2, ↓reduceIte]
            suffices hne : (⟨(2 * (y.val / 3) + 1) % 3 ^ r, Nat.mod_lt _ h3r_pos⟩ : Fin (3 ^ r)) ≠ xStar by
              simp [hne]
            intro heq
            have hmod_r : (2 * (y.val / 3) + 1) % 3 ^ r = 3 ^ r - 1 := congrArg Fin.val heq
            have hq_lt : y.val / 3 < 3 ^ r := by
              let yv := y.val
              have hy_lt : yv < 3 * 3 ^ r := by simpa [pow_succ'] using y.isLt
              omega
            have hq_eq : y.val / 3 = 3 ^ r - 1 := by
              by_cases hsmall : 2 * (y.val / 3) + 1 < 3 ^ r
              · rw [Nat.mod_eq_of_lt hsmall] at hmod_r
                -- Wait: `2 * q + 1 = 3^r - 1` is IMPOSSIBLE because `3^r - 1` is EVEN!
                have hodd3 : 3 ^ r % 2 = 1 := by
                  clear * -; induction r with
                  | zero => decide
                  | succ n ih => rw [pow_succ']; omega
                omega
              · have hge : 3 ^ r ≤ 2 * (y.val / 3) + 1 := by omega
                have hlt2 : 2 * (y.val / 3) + 1 - 3 ^ r < 3 ^ r := by omega
                have hsub : (2 * (y.val / 3) + 1) % 3 ^ r = 2 * (y.val / 3) + 1 - 3 ^ r := by
                  conv_lhs => rw [show 2 * (y.val / 3) + 1 = 3 ^ r + (2 * (y.val / 3) + 1 - 3 ^ r) by omega]
                  rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]
                rw [hsub] at hmod_r; omega
            exact hy2 (Fin.ext (by dsimp only [y₂]; omega))
          · simp [hm2]
  -- Step 4: Evaluate `wall1Step k2Spec (spikeAt r xStar) (zOrb j)` cleanly via unique-hit sums!
  have hden_ne : (1 - (1 / 4 : ℝ) ^ L) ≠ 0 := by
    have : (1 / 4 : ℝ) ^ L < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hL_pos.ne'
    linarith
  have hstep_hit : ∀ (j : Fin L) (t : ℕ), t < L →
      ((T4Map (r + 1))^[t] (zOrb j) = y₂ ↔ t = j.val) ∧
      ((T4Map (r + 1))^[t] (zOrb j) = y₁ ↔ (if j.val = 0 then t = L - 1 else t = j.val - 1)) := by
    intro j t ht
    have hbij := T4Map_orbit_bijective (r + 1) y₂
    have hshift : (T4Map (r + 1))^[t] (zOrb j) = (T4Map (r + 1))^[L - j.val + t] y₂ := by
      dsimp only [zOrb]; rw [← Function.iterate_add_apply, add_comm t (L - j.val)]
    have hmod_orb : ∀ a b : ℕ, 1 ≤ a → a ≤ L → 1 ≤ b → b ≤ L →
        ((T4Map (r + 1))^[a] y₂ = (T4Map (r + 1))^[b] y₂ ↔ a = b) := by
      intro a b ha1 haL hb1 hbL
      constructor
      · intro heq
        have hidx : (⟨a - 1, by omega⟩ : Fin L) = ⟨b - 1, by omega⟩ := by
          apply hbij.1
          change (T4Map (r + 1))^[a - 1 + 1] y₂ = (T4Map (r + 1))^[b - 1 + 1] y₂
          rw [Nat.sub_add_cancel ha1, Nat.sub_add_cancel hb1]; exact heq
        have := congrArg Fin.val hidx; dsimp only at this; omega
      · intro h; rw [h]
    constructor
    · rw [hshift]
      have hy2_eq : ((T4Map (r + 1))^[L - j.val + t] y₂ = y₂) ↔
          ((T4Map (r + 1))^[L - j.val + t] y₂ = (T4Map (r + 1))^[L] y₂) := by
        rw [T4Map_pow_card (r + 1) y₂]
      rw [hy2_eq]
      by_cases hle : t ≤ j.val
      · have := hmod_orb (L - j.val + t) L (by omega) (by omega) (by omega) le_rfl
        rw [this]; omega
      · have hgt : j.val < t := by omega
        have hred : (T4Map (r + 1))^[L - j.val + t] y₂ = (T4Map (r + 1))^[t - j.val] y₂ := by
          rw [show L - j.val + t = (t - j.val) + L by omega, Function.iterate_add_apply, T4Map_pow_card]
        rw [hred]
        have := hmod_orb (t - j.val) L (by omega) (by omega) (by omega) le_rfl
        rw [this]; omega
    · rw [hshift]
      dsimp only [y₁, zOrb]
      by_cases hj0 : j.val = 0
      · simp only [hj0, ↓reduceIte, Nat.sub_zero]
        by_cases ht0 : t = 0
        · rw [ht0, add_zero]
          have := hmod_orb L (L - 1) (by omega) le_rfl (by omega) (by omega)
          rw [this]; omega
        · have hred : (T4Map (r + 1))^[L + t] y₂ = (T4Map (r + 1))^[t] y₂ := by
            rw [add_comm L t, Function.iterate_add_apply, T4Map_pow_card]
          rw [hred]
          have := hmod_orb t (L - 1) (by omega) (by omega) (by omega) (by omega)
          exact this
      · simp only [hj0, ↓reduceIte]
        by_cases hle : t ≤ j.val
        · have := hmod_orb (L - j.val + t) (L - 1) (by omega) (by omega) (by omega) (by omega)
          rw [this]; omega
        · have hred : (T4Map (r + 1))^[L - j.val + t] y₂ = (T4Map (r + 1))^[t - j.val] y₂ := by
            rw [show L - j.val + t = (t - j.val) + L by omega, Function.iterate_add_apply, T4Map_pow_card]
          rw [hred]
          have := hmod_orb (t - j.val) (L - 1) (by omega) (by omega) (by omega) (by omega)
          rw [this]; omega
  refine ⟨hz_bij, hdisj, ?_, ?_⟩
  · -- `j = 0`: hits `y₂` at `t = 0` and `y₁` at `t = L - 1`!
    unfold wall1Step wall1Trunc
    simp_rw [wall1T4_k2Spec_eq_T4Map, hbranch_exact]
    have hsum : ∑ t ∈ Finset.range L, (1 / 4 : ℝ) ^ t *
        (if (T4Map (r + 1))^[t] (zOrb ⟨0, hL_pos⟩) = y₂ then (3 / 2 : ℝ)
         else if (T4Map (r + 1))^[t] (zOrb ⟨0, hL_pos⟩) = y₁ then (3 / 4 : ℝ) else 0) =
        (3 / 2 : ℝ) + (1 / 4 : ℝ) ^ (L - 1) * (3 / 4 : ℝ) := by
      have hsplit : ∑ t ∈ Finset.range L, (1 / 4 : ℝ) ^ t *
          (if (T4Map (r + 1))^[t] (zOrb ⟨0, hL_pos⟩) = y₂ then (3 / 2 : ℝ)
           else if (T4Map (r + 1))^[t] (zOrb ⟨0, hL_pos⟩) = y₁ then (3 / 4 : ℝ) else 0) =
          (∑ t ∈ Finset.range L, if t = 0 then (3 / 2 : ℝ) else 0) +
          (∑ t ∈ Finset.range L, if t = L - 1 then (1 / 4 : ℝ) ^ (L - 1) * (3 / 4 : ℝ) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hhit := hstep_hit ⟨0, hL_pos⟩ t (Finset.mem_range.mp ht)
        dsimp only at hhit
        simp only [hhit.1, hhit.2]
        by_cases ht0 : t = 0
        · subst ht0; have hne : (0 : ℕ) ≠ L - 1 := by omega
          simp [hne]
        · by_cases htL : t = L - 1
          · subst htL; simp [ht0]
          · simp [ht0, htL]
      rw [hsplit, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp [Finset.mem_range, show 0 < L from hL_pos, show L - 1 < L by omega]
    change (1 - (1 / 4 : ℝ) ^ L)⁻¹ * _ = _
    rw [hsum]
    have hpowL : (1 / 4 : ℝ) ^ L = (1 / 4 : ℝ) ^ (L - 1) * (1 / 4 : ℝ) := by
      conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ]
    field_simp [hden_ne]; rw [hpowL]; ring
  · -- `1 ≤ j < L`: hits `y₁` at `t = j - 1` and `y₂` at `t = j`!
    intro j hj1
    unfold wall1Step wall1Trunc
    simp_rw [wall1T4_k2Spec_eq_T4Map, hbranch_exact]
    have hj0 : j.val ≠ 0 := by omega
    have hsum : ∑ t ∈ Finset.range L, (1 / 4 : ℝ) ^ t *
        (if (T4Map (r + 1))^[t] (zOrb j) = y₂ then (3 / 2 : ℝ)
         else if (T4Map (r + 1))^[t] (zOrb j) = y₁ then (3 / 4 : ℝ) else 0) =
        (1 / 4 : ℝ) ^ (j.val - 1) * (9 / 8 : ℝ) := by
      have hsplit : ∑ t ∈ Finset.range L, (1 / 4 : ℝ) ^ t *
          (if (T4Map (r + 1))^[t] (zOrb j) = y₂ then (3 / 2 : ℝ)
           else if (T4Map (r + 1))^[t] (zOrb j) = y₁ then (3 / 4 : ℝ) else 0) =
          (∑ t ∈ Finset.range L, if t = j.val then (1 / 4 : ℝ) ^ j.val * (3 / 2 : ℝ) else 0) +
          (∑ t ∈ Finset.range L, if t = j.val - 1 then (1 / 4 : ℝ) ^ (j.val - 1) * (3 / 4 : ℝ) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hhit := hstep_hit j t (Finset.mem_range.mp ht)
        simp only [hj0, ↓reduceIte] at hhit
        simp only [hhit.1, hhit.2]
        by_cases htj : t = j.val
        · subst htj; have hne : j.val ≠ j.val - 1 := by omega
          simp [hne]
        · by_cases htj1 : t = j.val - 1
          · subst htj1; simp [htj]
          · simp [htj, htj1]
      rw [hsplit, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [Finset.mem_range, j.isLt, show j.val - 1 < L by omega, ↓reduceIte]
      have hpowj : (1 / 4 : ℝ) ^ j.val = (1 / 4 : ℝ) ^ (j.val - 1) * (1 / 4 : ℝ) := by
        conv_lhs => rw [show j.val = (j.val - 1) + 1 by omega, pow_succ]
      rw [hpowj]; ring
    change (1 - (1 / 4 : ℝ) ^ L)⁻¹ * _ = _
    rw [hsum]; field_simp [hden_ne]

/-- **Quantitative All-`r ≥ 2`, All-`p > 1` Closed-Form Lower Bound for `K_2 (flatSpikeNegOne r)`**:
For EVERY `r ≥ 2` and EVERY `p > 1`, `‖K_2 (flatSpikeNegOne r)‖_p` exceeds
`( (1/3)((3/2)^p + (9/8)^p (1 - 4^{-p(3^r - 1)}) / (1 - 4^{-p})) )^(1/p) * ‖flatSpikeNegOne r‖_p`
minus the double-exponentially tiny tail `4 * (1/4)^(3^r - 1)`! -/
theorem wall1_barrier19_flatSpikeNegOne_quantitative {r : ℕ} (hr2 : 2 ≤ r) {p : ℝ} (hp : 1 < p) :
    let hr1 : 1 ≤ r := by omega
    let g := flatSpikeNegOne r hr1
    let F_r : ℝ := (1 / 3 : ℝ) * ((3 / 2 : ℝ) ^ p +
      (9 / 8 : ℝ) ^ p * (1 - ((4 : ℝ) ^ (-p)) ^ (3 ^ r - 1)) / (1 - (4 : ℝ) ^ (-p)))
    F_r ^ (1 / p) * lpNorm p g - 4 * (1 / 4 : ℝ) ^ (3 ^ r - 1) ≤ lpNorm p (taoK2Step g) ∧
    lpMeanPow p g = (((2 / 3 : ℝ) ^ p + 2 * (1 / 3 : ℝ) ^ p) / ((3 ^ r : ℕ) : ℝ)) := by
  classical
  intro hr1 g F_r
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := hp.le
  have h3r_pos : 0 < 3 ^ r := Nat.pow_pos (by decide)
  have h3r_R : (0 : ℝ) < ((3 ^ r : ℕ) : ℝ) := Nat.cast_pos.mpr h3r_pos
  let L : ℕ := 3 ^ (r + 1)
  have hL_pos : 0 < L := Nat.pow_pos (by decide)
  have hL_R : (0 : ℝ) < ((L : ℕ) : ℝ) := Nat.cast_pos.mpr hL_pos
  have hL_eq : L = 3 * 3 ^ r := by dsimp only [L]; rw [pow_succ']
  let xStar : Fin (3 ^ r) := ⟨3 ^ r - 1, Nat.sub_lt h3r_pos (by decide)⟩
  let y₂ : Fin (3 ^ (r + 1)) := ⟨L - 1, Nat.sub_lt hL_pos (by decide)⟩
  let zOrb : Fin L → Fin (3 ^ (r + 1)) := fun j => (T4Map (r + 1))^[L - j.val] y₂
  obtain ⟨hz_bij, hdisj, hval0, hval_ge1⟩ := wall1Step_k2Spec_spikeNegOne_exact hr1
  let eOrb : Fin L ≃ Fin (3 ^ (r + 1)) := Equiv.ofBijective zOrb hz_bij
  -- Step 1: Exact `lpMeanPow p g = c_p / 3^r` (via `lpMeanPow_projVrAt_of_atMostOnePerCoset` on single-point `spikeAt`):
  let c_p : ℝ := (2 / 3 : ℝ) ^ p + 2 * (1 / 3 : ℝ) ^ p
  have hcp_pos : 0 < c_p := by positivity
  have hg_pow : lpMeanPow p g = c_p / ((3 ^ r : ℕ) : ℝ) := by
    have h1cos : ∀ y₁ y₂ : Fin (3 ^ r), y₁ ≠ y₂ → y₁.val % 3 ^ (r - 1) = y₂.val % 3 ^ (r - 1) →
        spikeAt r xStar y₁ = 0 ∨ spikeAt r xStar y₂ = 0 := by
      intro a b hne _
      by_contra h; push Not at h
      unfold spikeAt at h
      have ha' : a = xStar := by by_contra h1; simp [h1] at h
      have hb' : b = xStar := by by_contra h2; simp [h2] at h
      exact hne (ha'.trans hb'.symm)
    have hsp := lpMeanPow_projVrAt_of_atMostOnePerCoset hr1 hp0 (spikeAt r xStar) h1cos
    have hmean_sp : lpMeanPow p (spikeAt r xStar) = 1 / ((3 ^ r : ℕ) : ℝ) := by
      unfold lpMeanPow taoHaarAvg spikeAt
      have hsum : ∑ y : Fin (3 ^ r), |if y = xStar then (1 : ℝ) else 0| ^ p = 1 := by
        rw [Finset.sum_eq_single xStar]
        · simp [Real.one_rpow]
        · intro y _ hne; simp [hne, Real.zero_rpow hp0.ne']
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, mul_one]
    change lpMeanPow p (projVrAt r hr1 (spikeAt r xStar)) = _
    rw [hsp, hmean_sp]; ring
  -- Step 2: Intertwining `taoK2Step g = projVrAt (r+1) _ (wall1Step k2Spec (spikeAt r xStar))`:
  let hFull : Fin (3 ^ (r + 1)) → ℝ := wall1Step k2Spec (spikeAt r xStar)
  have hKg_eq : taoK2Step g = projVrAt (r + 1) (by omega) hFull := by
    rw [← wall1Step_k2Spec_eq_taoK2Step]
    exact wall1Step_projVrAt k2Spec hr2 (spikeAt r xStar)
  -- Step 3: Split `hFull = hMain + hTail` at orbit index `3^r`:
  let hMain : Fin (3 ^ (r + 1)) → ℝ := fun y => if (eOrb.symm y).val < 3 ^ r then hFull y else 0
  let hTail : Fin (3 ^ (r + 1)) → ℝ := fun y => if (eOrb.symm y).val < 3 ^ r then 0 else hFull y
  have hproj_split : ∀ y : Fin (3 ^ (r + 1)),
      projVrAt (r + 1) (by omega) hFull y =
        projVrAt (r + 1) (by omega) hMain y + projVrAt (r + 1) (by omega) hTail y := by
    intro y
    have hpt : hFull = fun z => hMain z + hTail z := funext fun z => by
      dsimp only [hMain, hTail]; split_ifs <;> ring
    rw [hpt]
    unfold projVrAt projPrev
    rw [Finset.sum_add_distrib]; ring
  -- Step 4: Exact `c_p` identity on `hMain` (disjoint `mod 3^r` cosets!) & lower bound `F_r * (c_p / 3^r)`:
  have hMain_1cos : ∀ a b : Fin (3 ^ (r + 1)), a ≠ b →
      a.val % 3 ^ (r + 1 - 1) = b.val % 3 ^ (r + 1 - 1) → hMain a = 0 ∨ hMain b = 0 := by
    intro a b hne hmod
    by_contra h; push Not at h
    have ha_lt : (eOrb.symm a).val < 3 ^ r := by by_contra h1; dsimp only [hMain] at h; simp [h1] at h
    have hb_lt : (eOrb.symm b).val < 3 ^ r := by by_contra h2; dsimp only [hMain] at h; simp [h2] at h
    have hmod' : (zOrb (eOrb.symm a)).val % 3 ^ r = (zOrb (eOrb.symm b)).val % 3 ^ r := by
      have hae : zOrb (eOrb.symm a) = a := eOrb.apply_symm_apply a
      have hbe : zOrb (eOrb.symm b) = b := eOrb.apply_symm_apply b
      rw [hae, hbe]; simpa only [Nat.add_sub_cancel] using hmod
    exact hne (eOrb.symm.injective (hdisj (eOrb.symm a) (eOrb.symm b) ha_lt hb_lt hmod'))
  have hMain_cp := lpMeanPow_projVrAt_of_atMostOnePerCoset (m := r + 1) (by omega) hp0 hMain hMain_1cos
  have hdenL_lt1 : (1 / 4 : ℝ) ^ L < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hL_pos.ne'
  have hdenL_pos : 0 < 1 - (1 / 4 : ℝ) ^ L := by linarith
  have hdenL_le1 : 1 - (1 / 4 : ℝ) ^ L ≤ 1 := by linarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) ^ L by positivity]
  have h4p_lt1 : (4 : ℝ) ^ (-p) < 1 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
    exact inv_lt_one_of_one_lt₀ (by
      calc (1 : ℝ) < 4 ^ (1 : ℝ) := by norm_num
        _ < 4 ^ p := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hp)
  have hMain_lb : F_r / ((3 ^ r : ℕ) : ℝ) ≤ lpMeanPow p hMain := by
    unfold lpMeanPow taoHaarAvg
    have hreidx : ∑ y : Fin (3 ^ (r + 1)), |hMain y| ^ p =
        ∑ j : Fin L, |if j.val < 3 ^ r then hFull (zOrb j) else 0| ^ p := by
      refine (Fintype.sum_equiv eOrb (fun j => |if j.val < 3 ^ r then hFull (zOrb j) else 0| ^ p)
        (fun y => |hMain y| ^ p) fun j => ?_).symm
      dsimp only [hMain]
      rw [eOrb.symm_apply_apply j]; rfl
    rw [hreidx]
    -- Split `j = 0` and `1 ≤ j < 3^r` using `m : Fin (3^r - 1)`:
    have hsplit_sum : ∑ j : Fin L, |if j.val < 3 ^ r then hFull (zOrb j) else 0| ^ p =
        |hFull (zOrb ⟨0, hL_pos⟩)| ^ p +
        ∑ m : Fin (3 ^ r - 1), |hFull (zOrb ⟨m.val + 1, by have := m.isLt; omega⟩)| ^ p := by
      have hfilt : ∑ j : Fin L, |if j.val < 3 ^ r then hFull (zOrb j) else 0| ^ p =
          ∑ j ∈ (Finset.univ : Finset (Fin L)).filter (fun j => j.val < 3 ^ r), |hFull (zOrb j)| ^ p := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · rfl
        · rw [abs_zero, Real.zero_rpow hp0.ne']
      rw [hfilt]
      have hbij_fin : ∑ j ∈ (Finset.univ : Finset (Fin L)).filter (fun j => j.val < 3 ^ r), |hFull (zOrb j)| ^ p =
          ∑ n : Fin (3 ^ r), |hFull (zOrb ⟨n.val, by have := n.isLt; omega⟩)| ^ p := by
        refine Finset.sum_bij (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin (3 ^ r)))
          (fun _ _ => Finset.mem_univ _)
          (fun j₁ _ j₂ _ h => Fin.ext (congrArg (Fin.val (n := 3 ^ r)) h))
          (fun n _ => ⟨⟨n.val, by have := n.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, n.isLt⟩, Fin.ext rfl⟩)
          (fun j _ => rfl)
      rw [hbij_fin]
      let eSplit : Fin (3 ^ r) ≃ Fin ((3 ^ r - 1) + 1) := finCongr (by omega)
      have hsplit_fin : ∑ n : Fin (3 ^ r), |hFull (zOrb ⟨n.val, by have := n.isLt; omega⟩)| ^ p =
          ∑ k : Fin ((3 ^ r - 1) + 1), |hFull (zOrb ⟨k.val, by have := k.isLt; omega⟩)| ^ p :=
        Fintype.sum_equiv eSplit _ _ (fun _ => rfl)
      rw [hsplit_fin, Fin.sum_univ_succ]
      rfl
    rw [hsplit_sum]
    have hterm0 : (3 / 2 : ℝ) ^ p ≤ |hFull (zOrb ⟨0, hL_pos⟩)| ^ p := by
      have hv0 : (3 / 2 : ℝ) ≤ hFull (zOrb ⟨0, hL_pos⟩) := by
        dsimp only [hFull]; rw [hval0]
        have hpos_extra : 0 ≤ (1 / 4 : ℝ) ^ (L - 1) * ((9 / 8 : ℝ) / (1 - (1 / 4 : ℝ) ^ L)) := by positivity
        linarith
      rw [abs_of_nonneg (by linarith)]
      exact Real.rpow_le_rpow (by norm_num) hv0 hp0.le
    have hterm_ge1 : ∀ m : Fin (3 ^ r - 1),
        (9 / 8 : ℝ) ^ p * ((4 : ℝ) ^ (-p)) ^ m.val ≤ |hFull (zOrb ⟨m.val + 1, by have := m.isLt; omega⟩)| ^ p := by
      intro m
      have hm_lt : m.val + 1 < L := by have := m.isLt; omega
      have hv : hFull (zOrb ⟨m.val + 1, hm_lt⟩) = (1 / 4 : ℝ) ^ m.val * ((9 / 8 : ℝ) / (1 - (1 / 4 : ℝ) ^ L)) := by
        dsimp only [hFull]
        simpa only [Nat.add_sub_cancel] using hval_ge1 ⟨m.val + 1, hm_lt⟩ (Nat.succ_le_succ (Nat.zero_le m.val))
      have hv_ge : (9 / 8 : ℝ) * (1 / 4 : ℝ) ^ m.val ≤ hFull (zOrb ⟨m.val + 1, hm_lt⟩) := by
        rw [hv]
        have hfrac : (9 / 8 : ℝ) ≤ (9 / 8 : ℝ) / (1 - (1 / 4 : ℝ) ^ L) := by
          rw [le_div_iff₀ hdenL_pos]; linarith
        nlinarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) ^ m.val by positivity]
      rw [abs_of_nonneg (le_trans (by positivity) hv_ge)]
      have hlhs_eq : (9 / 8 : ℝ) ^ p * ((4 : ℝ) ^ (-p)) ^ m.val = ((9 / 8 : ℝ) * (1 / 4 : ℝ) ^ m.val) ^ p := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        congr 1
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), ← Real.inv_rpow (by norm_num), ← one_div,
          ← Real.rpow_natCast ((1 / 4 : ℝ) ^ p) m.val, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast (1 / 4 : ℝ) m.val, ← Real.rpow_mul (by norm_num), mul_comm]
      rw [hlhs_eq]
      exact Real.rpow_le_rpow (by positivity) hv_ge hp0.le
    have hgeom : ∑ m : Fin (3 ^ r - 1), (9 / 8 : ℝ) ^ p * ((4 : ℝ) ^ (-p)) ^ m.val =
        (9 / 8 : ℝ) ^ p * (1 - ((4 : ℝ) ^ (-p)) ^ (3 ^ r - 1)) / (1 - (4 : ℝ) ^ (-p)) := by
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun m => ((4 : ℝ) ^ (-p)) ^ m),
        geom_sum_eq (ne_of_lt h4p_lt1)]
      have hne : (4 : ℝ) ^ (-p) - 1 ≠ 0 := by linarith
      have hne' : 1 - (4 : ℝ) ^ (-p) ≠ 0 := by linarith
      field_simp [hne, hne']; ring
    have hsum_ge : (3 / 2 : ℝ) ^ p +
        (9 / 8 : ℝ) ^ p * (1 - ((4 : ℝ) ^ (-p)) ^ (3 ^ r - 1)) / (1 - (4 : ℝ) ^ (-p)) ≤
        |hFull (zOrb ⟨0, hL_pos⟩)| ^ p +
        ∑ m : Fin (3 ^ r - 1), |hFull (zOrb ⟨m.val + 1, by have := m.isLt; omega⟩)| ^ p := by
      rw [← hgeom]; exact add_le_add hterm0 (Finset.sum_le_sum fun m _ => hterm_ge1 m)
    have h3L : ((3 ^ (r + 1) : ℕ) : ℝ) = 3 * ((3 ^ r : ℕ) : ℝ) := by
      exact_mod_cast (show 3 ^ (r + 1) = 3 * 3 ^ r by rw [pow_succ'])
    calc F_r / ((3 ^ r : ℕ) : ℝ)
        = (1 / ((3 ^ (r + 1) : ℕ) : ℝ)) * ((3 / 2 : ℝ) ^ p +
            (9 / 8 : ℝ) ^ p * (1 - ((4 : ℝ) ^ (-p)) ^ (3 ^ r - 1)) / (1 - (4 : ℝ) ^ (-p))) := by
          dsimp only [F_r]; rw [h3L]; field_simp [h3r_R.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  have hMain_norm_lb : F_r ^ (1 / p) * lpNorm p g ≤ lpNorm p (projVrAt (r + 1) (by omega) hMain) := by
    have hFr_nn : 0 ≤ F_r := by
      dsimp only [F_r]
      have hpow_le : ((4 : ℝ) ^ (-p)) ^ (3 ^ r - 1) ≤ 1 := pow_le_one₀ (by positivity) h4p_lt1.le
      have h1m : 0 ≤ 1 - ((4 : ℝ) ^ (-p)) ^ (3 ^ r - 1) := by linarith
      have hden_pos : 0 < 1 - (4 : ℝ) ^ (-p) := by linarith
      positivity
    have hpow_ge : F_r * lpMeanPow p g ≤ lpMeanPow p (projVrAt (r + 1) (by omega) hMain) := by
      rw [hg_pow, hMain_cp]
      calc F_r * (c_p / ((3 ^ r : ℕ) : ℝ)) = c_p * (F_r / ((3 ^ r : ℕ) : ℝ)) := by ring
        _ ≤ c_p * lpMeanPow p hMain := mul_le_mul_of_nonneg_left hMain_lb hcp_pos.le
    unfold lpNorm
    rw [← Real.mul_rpow hFr_nn (lpMeanPow_nonneg p g)]
    exact Real.rpow_le_rpow (mul_nonneg hFr_nn (lpMeanPow_nonneg p g)) hpow_ge (by positivity)
  -- Step 5: Double-exponential tail bound `lpNorm p (projVrAt (r+1) _ hTail) ≤ 4 * (1/4)^(3^r - 1)`:
  have hTail_pt : ∀ y : Fin (3 ^ (r + 1)), |hTail y| ≤ 2 * (1 / 4 : ℝ) ^ (3 ^ r - 1) := by
    intro y; dsimp only [hTail]
    split_ifs with hlt
    · rw [abs_zero]; positivity
    · push Not at hlt
      let j : Fin L := eOrb.symm y
      have hj1 : 1 ≤ j.val := by omega
      have hyeq : y = zOrb j := (eOrb.apply_symm_apply y).symm
      rw [hyeq]
      have hv : hFull (zOrb j) = (1 / 4 : ℝ) ^ (j.val - 1) * ((9 / 8 : ℝ) / (1 - (1 / 4 : ℝ) ^ L)) :=
        hval_ge1 j hj1
      rw [hv, abs_of_nonneg (by positivity)]
      have hpow_le : (1 / 4 : ℝ) ^ (j.val - 1) ≤ (1 / 4 : ℝ) ^ (3 ^ r - 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hden_ge : (3 / 4 : ℝ) ≤ 1 - (1 / 4 : ℝ) ^ L := by
        have : (1 / 4 : ℝ) ^ L ≤ (1 / 4 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith
      have hfrac_le : (9 / 8 : ℝ) / (1 - (1 / 4 : ℝ) ^ L) ≤ 2 := by
        rw [div_le_iff₀ hdenL_pos]; linarith
      calc (1 / 4 : ℝ) ^ (j.val - 1) * ((9 / 8 : ℝ) / (1 - (1 / 4 : ℝ) ^ L))
          ≤ (1 / 4 : ℝ) ^ (3 ^ r - 1) * 2 := mul_le_mul hpow_le hfrac_le (by positivity) (by positivity)
        _ = 2 * (1 / 4 : ℝ) ^ (3 ^ r - 1) := by ring
  have hTail_norm : lpNorm p (projVrAt (r + 1) (by omega) hTail) ≤ 4 * (1 / 4 : ℝ) ^ (3 ^ r - 1) := by
    have hproj_le : lpNorm p (projVrAt (r + 1) (by omega) hTail) ≤ 2 * lpNorm p hTail :=
      lpNorm_projVrAt_le (by omega) hp1 hTail
    have hT_le : lpNorm p hTail ≤ 2 * (1 / 4 : ℝ) ^ (3 ^ r - 1) := by
      have hmean : lpMeanPow p hTail ≤ (2 * (1 / 4 : ℝ) ^ (3 ^ r - 1)) ^ p := by
        unfold lpMeanPow taoHaarAvg
        calc (1 / ((3 ^ (r + 1) : ℕ) : ℝ)) * ∑ y : Fin (3 ^ (r + 1)), |hTail y| ^ p
            ≤ (1 / ((3 ^ (r + 1) : ℕ) : ℝ)) * ∑ _y : Fin (3 ^ (r + 1)), (2 * (1 / 4 : ℝ) ^ (3 ^ r - 1)) ^ p := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact Finset.sum_le_sum fun y _ => Real.rpow_le_rpow (abs_nonneg _) (hTail_pt y) hp0.le
          _ = (2 * (1 / 4 : ℝ) ^ (3 ^ r - 1)) ^ p := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hL_R.ne']
      unfold lpNorm
      calc (lpMeanPow p hTail) ^ (1 / p)
          ≤ ((2 * (1 / 4 : ℝ) ^ (3 ^ r - 1)) ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow (lpMeanPow_nonneg p _) hmean (by positivity)
        _ = 2 * (1 / 4 : ℝ) ^ (3 ^ r - 1) := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]
    linarith
  -- Step 6: Combine via reverse triangle inequality!
  have htri := lpNorm_reverse_triangle hp1 (projVrAt (r + 1) (by omega) hMain) (taoK2Step g)
  have hdiff_eq : (fun y => projVrAt (r + 1) (by omega) hMain y - taoK2Step g y) =
      fun y => -(projVrAt (r + 1) (by omega) hTail y) := by
    ext y; rw [hKg_eq, hproj_split y]; ring
  have hneg_norm : lpNorm p (fun y => -(projVrAt (r + 1) (by omega) hTail y)) =
      lpNorm p (projVrAt (r + 1) (by omega) hTail) := by
    unfold lpNorm lpMeanPow taoHaarAvg; simp_rw [abs_neg]
  rw [hdiff_eq, hneg_norm] at htri
  exact ⟨by linarith, hg_pow⟩

/-- **BARRIER 19A (All-`p > 1`, All-`r` 100%-Fourier-Flat Asymptotic Expansion, `[CI1]`)**:
For EVERY `p > 1` and EVERY threshold `γ < barrier19LimitRatio p ^ (1 / p)` (where
`barrier19LimitRatio p > 1` for EVERY `p > 1`!), there exists `R₀` such that for ALL `r ≥ R₀`,
the 100%-Fourier-flat shell adversary `g_r^{(-1)} = flatSpikeNegOne r` (`∈ V_r`, achieving the
EXACT global minimum of BOTH `‖ĝ‖_∞ / ‖g‖_2` AND Gowers `U^2` on `V_r`!) satisfies
`γ * ‖g_r^{(-1)}‖_p < ‖K_2 g_r^{(-1)}‖_p`! -/
theorem wall1_barrier19_fourier_flat_all_p {p : ℝ} (hp : 1 < p)
    {γ : ℝ} (hγ : γ < (barrier19LimitRatio p) ^ (1 / p)) :
    ∃ (R₀ : ℕ) (hR₀ : 2 ≤ R₀), ∀ (r : ℕ) (hr : R₀ ≤ r),
      let hr1 : 1 ≤ r := le_trans (by decide : 1 ≤ 2) (le_trans hR₀ hr)
      let g := flatSpikeNegOne r hr1
      (∀ y, projPrev r hr1 g y = 0) ∧
      (∀ ξ, 3 ∣ ξ.val → dft3Avg r g ξ = 0) ∧
      (∀ ξ, ¬ 3 ∣ ξ.val → ‖dft3Avg r g ξ‖ = (((3 ^ r : ℕ) : ℝ)⁻¹)) ∧
      0 < lpNorm p g ∧
      γ * lpNorm p g < lpNorm p (taoK2Step g) := by
  have hp0 : 0 < p := by linarith
  have hF_gt1 : 1 < barrier19LimitRatio p := one_lt_barrier19LimitRatio hp
  have hF_pos : 0 < barrier19LimitRatio p := by linarith
  have hFpow_pos : 0 < (barrier19LimitRatio p) ^ (1 / p) := Real.rpow_pos_of_pos hF_pos _
  let γ_pos : ℝ := max γ 0
  have hγpos_lt : γ_pos < (barrier19LimitRatio p) ^ (1 / p) := max_lt hγ hFpow_pos
  let γ₁ : ℝ := (γ_pos + (barrier19LimitRatio p) ^ (1 / p)) / 2
  have hγ₁_pos : 0 < γ₁ := by have : 0 ≤ γ_pos := le_max_right γ 0; dsimp only [γ₁]; linarith
  have hγ_le_γ₁ : γ ≤ γ₁ := by have : γ ≤ γ_pos := le_max_left γ 0; dsimp only [γ₁]; linarith
  have hγ₁_lt : γ₁ < (barrier19LimitRatio p) ^ (1 / p) := by dsimp only [γ₁]; linarith
  have hγ₁_pow_lt : γ₁ ^ p < barrier19LimitRatio p := by
    calc γ₁ ^ p < ((barrier19LimitRatio p) ^ (1 / p)) ^ p :=
          Real.rpow_lt_rpow hγ₁_pos.le hγ₁_lt hp0
      _ = barrier19LimitRatio p := by rw [← Real.rpow_mul hF_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
  -- Pick `R₁` so `F_r > ((γ₁ + F^(1/p))/2)^p` for all `r ≥ R₁`, and `R₂` so relative tail error `< (F^(1/p) - γ₁)/2`:
  let γ₂ : ℝ := (γ₁ + (barrier19LimitRatio p) ^ (1 / p)) / 2
  have hγ₁_lt_γ₂ : γ₁ < γ₂ := by dsimp only [γ₂]; linarith
  have hγ₂_lt : γ₂ < (barrier19LimitRatio p) ^ (1 / p) := by dsimp only [γ₂]; linarith
  have hγ₂_pow_lt : γ₂ ^ p < barrier19LimitRatio p := by
    calc γ₂ ^ p < ((barrier19LimitRatio p) ^ (1 / p)) ^ p :=
          Real.rpow_lt_rpow (by linarith) hγ₂_lt hp0
      _ = barrier19LimitRatio p := by rw [← Real.rpow_mul hF_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have h4p_lt1 : (4 : ℝ) ^ (-p) < 1 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
    exact inv_lt_one_of_one_lt₀ (by
      calc (1 : ℝ) < 4 ^ (1 : ℝ) := by norm_num
        _ < 4 ^ p := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hp)
  have hden_pos : 0 < 1 - (4 : ℝ) ^ (-p) := by linarith
  let C_geom : ℝ := (1 / 3 : ℝ) * (9 / 8 : ℝ) ^ p / (1 - (4 : ℝ) ^ (-p))
  have hCg_pos : 0 < C_geom := by positivity
  obtain ⟨R₁, hR₁⟩ := exists_pow_lt_of_lt_one
    (div_pos (show 0 < barrier19LimitRatio p - γ₂ ^ p by linarith) hCg_pos) h4p_lt1
  let c_p : ℝ := (2 / 3 : ℝ) ^ p + 2 * (1 / 3 : ℝ) ^ p
  have hcp_pos : 0 < c_p := by positivity
  let C_tail : ℝ := 4 / c_p ^ (1 / p)
  have hCt_pos : 0 < C_tail := by positivity
  obtain ⟨R₂, hR₂⟩ := exists_pow_lt_of_lt_one
    (div_pos (show 0 < γ₂ - γ₁ by linarith) hCt_pos) (by norm_num : (3 / 16 : ℝ) < 1)
  refine ⟨max (max R₁ R₂) 2, le_max_right _ _, fun r hr => ?_⟩
  have hr2 : 2 ≤ r := le_trans (le_max_right _ _) hr
  have hrR₁ : R₁ ≤ r := le_trans (le_trans (le_max_left R₁ R₂) (le_max_left _ _)) hr
  have hrR₂ : R₂ ≤ r := le_trans (le_trans (le_max_right R₁ R₂) (le_max_left _ _)) hr
  have hr1 : 1 ≤ r := by omega
  dsimp only
  let g := flatSpikeNegOne r hr1
  obtain ⟨hquant, hg_pow⟩ := wall1_barrier19_flatSpikeNegOne_quantitative hr2 hp
  have h3r_pos : (0 : ℝ) < ((3 ^ r : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have hg_pos : 0 < lpNorm p g := by
    unfold lpNorm; rw [hg_pow]; exact Real.rpow_pos_of_pos (div_pos hcp_pos h3r_pos) _
  -- Check `F_r ≥ γ₂^p`:
  let F_r : ℝ := (1 / 3 : ℝ) * ((3 / 2 : ℝ) ^ p +
    (9 / 8 : ℝ) ^ p * (1 - ((4 : ℝ) ^ (-p)) ^ (3 ^ r - 1)) / (1 - (4 : ℝ) ^ (-p)))
  have h3r_ge_r : r ≤ 3 ^ r - 1 := by
    have : r + 1 ≤ 3 ^ r := by
      clear * -; induction r with
      | zero => decide
      | succ n ih => rw [pow_succ']; have : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide); omega
    omega
  have hFr_ge : γ₂ ^ p ≤ F_r := by
    have hdiff : barrier19LimitRatio p - F_r = C_geom * ((4 : ℝ) ^ (-p)) ^ (3 ^ r - 1) := by
      unfold barrier19LimitRatio; dsimp only [F_r, C_geom]; ring
    have hpow_le : ((4 : ℝ) ^ (-p)) ^ (3 ^ r - 1) ≤ ((4 : ℝ) ^ (-p)) ^ R₁ :=
      pow_le_pow_of_le_one (by positivity) h4p_lt1.le (le_trans hrR₁ h3r_ge_r)
    have hlt : C_geom * ((4 : ℝ) ^ (-p)) ^ (3 ^ r - 1) < barrier19LimitRatio p - γ₂ ^ p := by
      calc C_geom * ((4 : ℝ) ^ (-p)) ^ (3 ^ r - 1) ≤ C_geom * ((4 : ℝ) ^ (-p)) ^ R₁ :=
            mul_le_mul_of_nonneg_left hpow_le hCg_pos.le
        _ < barrier19LimitRatio p - γ₂ ^ p := (lt_div_iff₀' hCg_pos).mp hR₁
    linarith
  have hFr_root : γ₂ ≤ F_r ^ (1 / p) := by
    calc γ₂ = (γ₂ ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (by linarith), mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ ≤ F_r ^ (1 / p) := Real.rpow_le_rpow (by positivity) hFr_ge (by positivity)
  -- Check `4 * (1/4)^(3^r - 1) < (γ₂ - γ₁) * lpNorm p g`:
  have htail_lt : 4 * (1 / 4 : ℝ) ^ (3 ^ r - 1) < (γ₂ - γ₁) * lpNorm p g := by
    have h3r_ge_2r : 2 * r ≤ 3 ^ r - 1 := by
      have : 2 * r + 1 ≤ 3 ^ r := by
        clear * -; induction r with
        | zero => decide
        | succ n ih => rw [pow_succ']; have : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide); omega
      omega
    have h4pow : (1 / 4 : ℝ) ^ (3 ^ r - 1) ≤ (1 / 16 : ℝ) ^ r := by
      calc (1 / 4 : ℝ) ^ (3 ^ r - 1) ≤ (1 / 4 : ℝ) ^ (2 * r) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) h3r_ge_2r
        _ = (1 / 16 : ℝ) ^ r := by rw [pow_mul]; norm_num
    have h3r_rpow : ((3 ^ r : ℕ) : ℝ) ^ (1 / p) ≤ ((3 ^ r : ℕ) : ℝ) := by
      have hge1 : (1 : ℝ) ≤ ((3 ^ r : ℕ) : ℝ) := by exact_mod_cast (Nat.one_le_pow r 3 (by decide))
      have h1p_le1 : 1 / p ≤ 1 := (div_le_one hp0).mpr hp.le
      calc ((3 ^ r : ℕ) : ℝ) ^ (1 / p) ≤ ((3 ^ r : ℕ) : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 h1p_le1
        _ = ((3 ^ r : ℕ) : ℝ) := Real.rpow_one _
    have hratio_lt : 4 * (1 / 4 : ℝ) ^ (3 ^ r - 1) / lpNorm p g < γ₂ - γ₁ := by
      have hnorm_eq : lpNorm p g = c_p ^ (1 / p) / ((3 ^ r : ℕ) : ℝ) ^ (1 / p) := by
        unfold lpNorm; rw [hg_pow, Real.div_rpow hcp_pos.le h3r_pos.le]
      rw [hnorm_eq, div_div_eq_mul_div]
      calc 4 * (1 / 4 : ℝ) ^ (3 ^ r - 1) * ((3 ^ r : ℕ) : ℝ) ^ (1 / p) / c_p ^ (1 / p)
          = C_tail * (((3 ^ r : ℕ) : ℝ) ^ (1 / p) * (1 / 4 : ℝ) ^ (3 ^ r - 1)) := by dsimp only [C_tail]; ring
        _ ≤ C_tail * (((3 ^ r : ℕ) : ℝ) * (1 / 16 : ℝ) ^ r) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h3r_rpow h4pow (by positivity) (by positivity)) hCt_pos.le
        _ = C_tail * (3 / 16 : ℝ) ^ r := by
            congr 1; rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]; norm_num
        _ ≤ C_tail * (3 / 16 : ℝ) ^ R₂ :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hrR₂) hCt_pos.le
        _ < γ₂ - γ₁ := (lt_div_iff₀' hCt_pos).mp hR₂
    exact (div_lt_iff₀ hg_pos).mp hratio_lt
  have hamp : γ * lpNorm p g < lpNorm p (taoK2Step g) := by
    have h1 : γ * lpNorm p g ≤ γ₁ * lpNorm p g := mul_le_mul_of_nonneg_right hγ_le_γ₁ hg_pos.le
    have h2 : γ₂ * lpNorm p g ≤ F_r ^ (1 / p) * lpNorm p g := mul_le_mul_of_nonneg_right hFr_root hg_pos.le
    linarith
  exact ⟨projPrev_projVrAt_eq_zero hr1 _,
    fun ξ h3 => dft3Avg_projVrAt_spikeAt_zero_of_three_dvd hr1 _ h3,
    fun ξ h3 => norm_dft3Avg_projVrAt_spikeAt_of_not_three_dvd hr1 _ h3,
    hg_pos, hamp⟩

/-- **BARRIER 19B (Explicit All-`r ≥ 2` Quantitative Amplification at BOTH `p = 2` (`> 109/100`)
AND `p = 3/2` (`> 104/100`), `[CI1]`)**! -/
theorem wall1_barrier19_explicit_ge_two {r : ℕ} (hr2 : 2 ≤ r) :
    let hr1 : 1 ≤ r := by omega
    let g := flatSpikeNegOne r hr1
    (109 / 100 : ℝ) * lpNorm 2 g < lpNorm 2 (taoK2Step g) ∧
    (104 / 100 : ℝ) * lpNorm (3 / 2 : ℝ) g < lpNorm (3 / 2 : ℝ) (taoK2Step g) := by
  intro hr1 g
  have h3r_ge9 : 9 ≤ 3 ^ r := by
    calc 9 = 3 ^ 2 := by decide
      _ ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) hr2
  -- Helper: `3^r * (1/4)^(3^r - 1) ≤ 9 / 65536` for ALL `r ≥ 2`!
  have htail_num : ((3 ^ r : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (3 ^ r - 1) ≤ 9 / 65536 := by
    have hind : ∀ n : ℕ, 9 ≤ n → (n : ℝ) * (1 / 4 : ℝ) ^ (n - 1) ≤ 9 * (1 / 4 : ℝ) ^ 8 := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ih =>
        by_cases hm9 : 9 ≤ m
        · have hstep := ih hm9
          have hpow : (1 / 4 : ℝ) ^ (m + 1 - 1) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (m - 1) := by
            rw [Nat.add_sub_cancel]
            conv_lhs => rw [show m = (m - 1) + 1 by omega]
            rw [pow_succ']
          rw [hpow]
          have hmR : (m : ℝ) + 1 ≤ 4 * (m : ℝ) := by
            have hm9R : (9 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm9
            linarith
          have hnn : 0 ≤ (1 / 4 : ℝ) ^ (m - 1) := by positivity
          calc ((m + 1 : ℕ) : ℝ) * ((1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (m - 1))
              = (((m : ℝ) + 1) / 4) * (1 / 4 : ℝ) ^ (m - 1) := by push_cast; ring
            _ ≤ (m : ℝ) * (1 / 4 : ℝ) ^ (m - 1) := by
                apply mul_le_mul_of_nonneg_right _ hnn; linarith
            _ ≤ 9 * (1 / 4 : ℝ) ^ 8 := hstep
        · have hm8 : m = 8 := by omega
          subst hm8; norm_num
    have hres := hind (3 ^ r) h3r_ge9
    linarith [show (9 : ℝ) * (1 / 4 : ℝ) ^ 8 = 9 / 65536 by norm_num]
  have h3r_pos : (0 : ℝ) < ((3 ^ r : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  constructor
  · -- Case `p = 2`: `F_r(2) ≥ 1.19999... > (1092/1000)^2`, tail `< (1/1000) * ‖g‖_2`, net `> 109/100`!
    obtain ⟨hquant, hg_pow⟩ := wall1_barrier19_flatSpikeNegOne_quantitative hr2 (by norm_num : (1 : ℝ) < 2)
    have hcp2 : (2 / 3 : ℝ) ^ (2 : ℝ) + 2 * (1 / 3 : ℝ) ^ (2 : ℝ) = 2 / 3 := by norm_num
    rw [hcp2] at hg_pow
    have hg_pos : 0 < lpNorm 2 g := by
      unfold lpNorm; rw [hg_pow]; exact Real.rpow_pos_of_pos (div_pos (by norm_num) h3r_pos) _
    have h4m2 : (4 : ℝ) ^ (-(2 : ℝ)) = 1 / 16 := by norm_num
    have hFr_ge : (1092 / 1000 : ℝ) ^ (2 : ℝ) ≤ (1 / 3 : ℝ) * ((3 / 2 : ℝ) ^ (2 : ℝ) +
        (9 / 8 : ℝ) ^ (2 : ℝ) * (1 - ((4 : ℝ) ^ (-(2 : ℝ))) ^ (3 ^ r - 1)) / (1 - (4 : ℝ) ^ (-(2 : ℝ)))) := by
      rw [h4m2]
      have hpow_le : (1 / 16 : ℝ) ^ (3 ^ r - 1) ≤ (1 / 16 : ℝ) ^ 8 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      norm_num at hpow_le ⊢; linarith
    have hFr_root : (1092 / 1000 : ℝ) ≤ ((1 / 3 : ℝ) * ((3 / 2 : ℝ) ^ (2 : ℝ) +
        (9 / 8 : ℝ) ^ (2 : ℝ) * (1 - ((4 : ℝ) ^ (-(2 : ℝ))) ^ (3 ^ r - 1)) / (1 - (4 : ℝ) ^ (-(2 : ℝ))))) ^ (1 / 2 : ℝ) := by
      calc (1092 / 1000 : ℝ) = ((1092 / 1000 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hFr_ge (by norm_num)
    have htail_lt : 4 * (1 / 4 : ℝ) ^ (3 ^ r - 1) < (2 / 1000 : ℝ) * lpNorm 2 g := by
      have hg_ge : (2 / 3 : ℝ) / ((3 ^ r : ℕ) : ℝ) ≤ lpNorm 2 g := by
        unfold lpNorm; rw [hg_pow]
        have hlt1 : (2 / 3 : ℝ) / ((3 ^ r : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one h3r_pos]
          have h9R : (9 : ℝ) ≤ ((3 ^ r : ℕ) : ℝ) := by exact_mod_cast h3r_ge9
          linarith
        calc (2 / 3 : ℝ) / ((3 ^ r : ℕ) : ℝ)
            = ((2 / 3 : ℝ) / ((3 ^ r : ℕ) : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ ((2 / 3 : ℝ) / ((3 ^ r : ℕ) : ℝ)) ^ (1 / (2 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_ge (by positivity) hlt1 (by norm_num)
      have hstep1 : 4 * (1 / 4 : ℝ) ^ (3 ^ r - 1) ≤ (4 * (9 / 65536)) / ((3 ^ r : ℕ) : ℝ) := by
        rw [le_div_iff₀ h3r_pos]; linarith
      have hstep2 : (4 * (9 / 65536) : ℝ) < (2 / 1000 : ℝ) * (2 / 3 : ℝ) := by norm_num
      calc 4 * (1 / 4 : ℝ) ^ (3 ^ r - 1) ≤ (4 * (9 / 65536)) / ((3 ^ r : ℕ) : ℝ) := hstep1
        _ < ((2 / 1000 : ℝ) * (2 / 3 : ℝ)) / ((3 ^ r : ℕ) : ℝ) := div_lt_div_of_pos_right hstep2 h3r_pos
        _ = (2 / 1000 : ℝ) * ((2 / 3 : ℝ) / ((3 ^ r : ℕ) : ℝ)) := by ring
        _ ≤ (2 / 1000 : ℝ) * lpNorm 2 g := mul_le_mul_of_nonneg_left hg_ge (by norm_num)
    have h1 : (1092 / 1000 : ℝ) * lpNorm 2 g ≤ _ := mul_le_mul_of_nonneg_right hFr_root hg_pos.le
    linarith
  · -- Case `p = 3/2`: `F_r(3/2) > (1043/1000)^(3/2)`, tail `< (3/1000) * ‖g‖_{3/2}`, net `> 104/100`!
    obtain ⟨hquant, hg_pow⟩ := wall1_barrier19_flatSpikeNegOne_quantitative hr2 (by norm_num : (1 : ℝ) < 3 / 2)
    have hcp_ge : (2 / 3 : ℝ) ≤ (2 / 3 : ℝ) ^ (3 / 2 : ℝ) + 2 * (1 / 3 : ℝ) ^ (3 / 2 : ℝ) := by
      have h1 : (54 / 100 : ℝ) < (2 / 3 : ℝ) ^ (3 / 2 : ℝ) := rpow_three_halves_gt (by norm_num) (by norm_num) (by norm_num)
      have h2 : (19 / 100 : ℝ) < (1 / 3 : ℝ) ^ (3 / 2 : ℝ) := rpow_three_halves_gt (by norm_num) (by norm_num) (by norm_num)
      linarith
    have hg_ge : (2 / 3 : ℝ) / ((3 ^ r : ℕ) : ℝ) ≤ lpNorm (3 / 2 : ℝ) g := by
      unfold lpNorm; rw [hg_pow]
      have h1 : (2 / 3 : ℝ) / ((3 ^ r : ℕ) : ℝ) ≤ ((2 / 3 : ℝ) ^ (3 / 2 : ℝ) + 2 * (1 / 3 : ℝ) ^ (3 / 2 : ℝ)) / ((3 ^ r : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hcp_ge h3r_pos.le
      have hlt1 : (2 / 3 : ℝ) / ((3 ^ r : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one h3r_pos]
        have h9R : (9 : ℝ) ≤ ((3 ^ r : ℕ) : ℝ) := by exact_mod_cast h3r_ge9
        linarith
      calc (2 / 3 : ℝ) / ((3 ^ r : ℕ) : ℝ)
          = ((2 / 3 : ℝ) / ((3 ^ r : ℕ) : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ((2 / 3 : ℝ) / ((3 ^ r : ℕ) : ℝ)) ^ (1 / (3 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_ge (by positivity) hlt1 (by norm_num)
        _ ≤ _ := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have hg_pos : 0 < lpNorm (3 / 2 : ℝ) g := lt_of_lt_of_le (by positivity) hg_ge
    have h4m32 : (4 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / 8 := by
      rw [Real.rpow_neg (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num)]; norm_num
    have hFr_ge : (1043 / 1000 : ℝ) ^ (3 / 2 : ℝ) ≤ (1 / 3 : ℝ) * ((3 / 2 : ℝ) ^ (3 / 2 : ℝ) +
        (9 / 8 : ℝ) ^ (3 / 2 : ℝ) * (1 - ((4 : ℝ) ^ (-(3 / 2 : ℝ))) ^ (3 ^ r - 1)) / (1 - (4 : ℝ) ^ (-(3 / 2 : ℝ)))) := by
      rw [h4m32]
      have h32_gt : (1837 / 1000 : ℝ) < (3 / 2 : ℝ) ^ (3 / 2 : ℝ) :=
        rpow_three_halves_gt (by norm_num) (by norm_num) (by norm_num)
      have h98_gt : (1193 / 1000 : ℝ) < (9 / 8 : ℝ) ^ (3 / 2 : ℝ) :=
        rpow_three_halves_gt (by norm_num) (by norm_num) (by norm_num)
      have hpow_le : (1 / 8 : ℝ) ^ (3 ^ r - 1) ≤ (1 / 8 : ℝ) ^ 8 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h1043_lt : (1043 / 1000 : ℝ) ^ (3 / 2 : ℝ) < 1066 / 1000 :=
        rpow_three_halves_lt (by norm_num) (by norm_num) (by norm_num)
      have h98_mul : (1193 / 1000 : ℝ) * (1 - (1 / 8 : ℝ) ^ 8) ≤ (9 / 8 : ℝ) ^ (3 / 2 : ℝ) * (1 - (1 / 8 : ℝ) ^ (3 ^ r - 1)) := by
        apply mul_le_mul h98_gt.le (by linarith) (by norm_num) (by positivity)
      norm_num at h98_mul ⊢; linarith
    have hFr_root : (1043 / 1000 : ℝ) ≤ ((1 / 3 : ℝ) * ((3 / 2 : ℝ) ^ (3 / 2 : ℝ) +
        (9 / 8 : ℝ) ^ (3 / 2 : ℝ) * (1 - ((4 : ℝ) ^ (-(3 / 2 : ℝ))) ^ (3 ^ r - 1)) / (1 - (4 : ℝ) ^ (-(3 / 2 : ℝ))))) ^ (1 / (3 / 2 : ℝ)) := by
      calc (1043 / 1000 : ℝ) = ((1043 / 1000 : ℝ) ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2 : ℝ)) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hFr_ge (by norm_num)
    have htail_lt : 4 * (1 / 4 : ℝ) ^ (3 ^ r - 1) < (3 / 1000 : ℝ) * lpNorm (3 / 2 : ℝ) g := by
      have hstep1 : 4 * (1 / 4 : ℝ) ^ (3 ^ r - 1) ≤ (4 * (9 / 65536)) / ((3 ^ r : ℕ) : ℝ) := by
        rw [le_div_iff₀ h3r_pos]; linarith
      have hstep2 : (4 * (9 / 65536) : ℝ) < (3 / 1000 : ℝ) * (2 / 3 : ℝ) := by norm_num
      calc 4 * (1 / 4 : ℝ) ^ (3 ^ r - 1) ≤ (4 * (9 / 65536)) / ((3 ^ r : ℕ) : ℝ) := hstep1
        _ < ((3 / 1000 : ℝ) * (2 / 3 : ℝ)) / ((3 ^ r : ℕ) : ℝ) := div_lt_div_of_pos_right hstep2 h3r_pos
        _ = (3 / 1000 : ℝ) * ((2 / 3 : ℝ) / ((3 ^ r : ℕ) : ℝ)) := by ring
        _ ≤ (3 / 1000 : ℝ) * lpNorm (3 / 2 : ℝ) g := mul_le_mul_of_nonneg_left hg_ge (by norm_num)
    have h1 : (1043 / 1000 : ℝ) * lpNorm (3 / 2 : ℝ) g ≤ _ := mul_le_mul_of_nonneg_right hFr_root hg_pos.le
    linarith

/-- Exact certified rational vector `taoK2Step (flatSpikeNegOne 1)` on `Fin 9`. -/
noncomputable def flatSpikeNegOne1Img : Fin 9 → ℝ :=
  ![-504 / 1387, 258 / 1387, -629 / 1387, -528 / 1387, -126 / 1387, -725 / 1387,
    1032 / 1387, -132 / 1387, 1354 / 1387]

/-- Exact certified rational vector `taoK2Step (flatSpikeZero 1)` on `Fin 9`. -/
noncomputable def flatSpikeZero1Img : Fin 9 → ℝ :=
  ![512 / 1387, -130 / 1387, -726 / 1387, 8 / 1387, 128 / 1387, 1419 / 1387,
    -520 / 1387, 2 / 1387, -693 / 1387]

private theorem flatSpikeNegOne_one_eq :
    flatSpikeNegOne 1 (by decide) = ![-1 / 3, -1 / 3, 2 / 3] := by
  ext y; fin_cases y <;>
  · unfold flatSpikeNegOne projVrAt projPrev spikeAt
    simp only [Fin.sum_univ_three, Fin.isValue]
    norm_num

private theorem flatSpikeZero_one_eq :
    flatSpikeZero 1 (by decide) = ![2 / 3, -1 / 3, -1 / 3] := by
  ext y; fin_cases y <;>
  · unfold flatSpikeZero projVrAt projPrev spikeAt
    simp only [Fin.sum_univ_three, Fin.isValue]
    norm_num

private theorem taoK2Step_flatSpikeNegOne_one :
    taoK2Step (flatSpikeNegOne 1 (by decide)) = flatSpikeNegOne1Img := by
  rw [← wall1Step_k2Spec_eq_taoK2Step, flatSpikeNegOne_one_eq]
  symm
  exact wall1Step_eq_of_spec k2Spec (n := 1) (f := ![-1 / 3, -1 / 3, 2 / 3]) (g := flatSpikeNegOne1Img) fun y => by
    fin_cases y <;>
    · unfold wall1Branch k2Spec wall1T4 flatSpikeNegOne1Img
      norm_num

private theorem taoK2Step_flatSpikeZero_one :
    taoK2Step (flatSpikeZero 1 (by decide)) = flatSpikeZero1Img := by
  rw [← wall1Step_k2Spec_eq_taoK2Step, flatSpikeZero_one_eq]
  symm
  exact wall1Step_eq_of_spec k2Spec (n := 1) (f := ![2 / 3, -1 / 3, -1 / 3]) (g := flatSpikeZero1Img) fun y => by
    fin_cases y <;>
    · unfold wall1Branch k2Spec wall1T4 flatSpikeZero1Img
      norm_num

/-- **BARRIER 19C (Concrete `r = 1` Pure-Phase Dichotomy at BOTH `p = 2` AND `p = 3/2`, `[CI1]`)**:
`g₁ := flatSpikeNegOne 1 ∈ V_1` and `g₀ := flatSpikeZero 1 ∈ V_1` have **100% IDENTICAL**
Fourier magnitudes at EVERY frequency (`‖ĝ₁(ξ)‖ = ‖ĝ₀(ξ)‖ = 1/3` for `3 ∤ ξ`, `0` for `3 ∣ ξ`),
yet under ONE step of `K_2`:
- `g₁` STRICTLY EXPANDS in BOTH `L^2` (`> 107/100`) AND `L^{3/2}` (`> 102/100`),
- `g₀` STRICTLY CONTRACTS in BOTH `L^2` (`< 97/100`) AND `L^{3/2}` (`< 88/100`)!
This proves unconditionally that NO Fourier-magnitude-only or Gowers-`U^2` norm can separate
expanding from contracting shells under `K_2`! -/
theorem wall1_barrier19_pure_phase_dichotomy :
    let g₁ := flatSpikeNegOne 1 (by decide)
    let g₀ := flatSpikeZero 1 (by decide)
    (∀ y, projPrev 1 (by decide) g₁ y = 0) ∧
    (∀ y, projPrev 1 (by decide) g₀ y = 0) ∧
    (∀ ξ : ZMod (3 ^ 1), ‖dft3Avg 1 g₁ ξ‖ = ‖dft3Avg 1 g₀ ξ‖) ∧
    (107 / 100 : ℝ) * lpNorm 2 g₁ < lpNorm 2 (taoK2Step g₁) ∧
    (102 / 100 : ℝ) * lpNorm (3 / 2 : ℝ) g₁ < lpNorm (3 / 2 : ℝ) (taoK2Step g₁) ∧
    lpNorm 2 (taoK2Step g₀) < (97 / 100 : ℝ) * lpNorm 2 g₀ ∧
    lpNorm (3 / 2 : ℝ) (taoK2Step g₀) < (88 / 100 : ℝ) * lpNorm (3 / 2 : ℝ) g₀ := by
  intro g₁ g₀
  have h1_prev := projPrev_projVrAt_eq_zero (r := 1) (by decide) (spikeAt 1 ⟨3 ^ 1 - 1, by decide⟩)
  have h0_prev := projPrev_projVrAt_eq_zero (r := 1) (by decide) (spikeAt 1 ⟨0, by decide⟩)
  have hmag := flatSpikeNegOne_eq_flatSpikeZero_fourier_mag (r := 1) (by decide)
  -- Exact `L^2` mean squares:
  have hrpow2 : ∀ x : ℝ, |x| ^ (2 : ℝ) = |x| ^ (2 : ℕ) := fun x => by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h1_l2 : lpMeanPow 2 g₁ = 2 / 9 := by
    dsimp only [g₁]; rw [flatSpikeNegOne_one_eq]; unfold lpMeanPow taoHaarAvg
    simp_rw [hrpow2]
    change (1 / 3 : ℝ) * ∑ y : Fin 3, |(![-1 / 3, -1 / 3, 2 / 3] : Fin 3 → ℝ) y| ^ 2 = 2 / 9
    simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero]
    norm_num
  have h0_l2 : lpMeanPow 2 g₀ = 2 / 9 := by
    dsimp only [g₀]; rw [flatSpikeZero_one_eq]; unfold lpMeanPow taoHaarAvg
    simp_rw [hrpow2]
    change (1 / 3 : ℝ) * ∑ y : Fin 3, |(![2 / 3, -1 / 3, -1 / 3] : Fin 3 → ℝ) y| ^ 2 = 2 / 9
    simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero]
    norm_num
  have hK1_l2 : lpMeanPow 2 (taoK2Step g₁) = 1070 / 4161 := by
    dsimp only [g₁]; rw [taoK2Step_flatSpikeNegOne_one]; unfold lpMeanPow taoHaarAvg
    simp_rw [hrpow2]
    change (1 / 9 : ℝ) * ∑ y : Fin 9, |flatSpikeNegOne1Img y| ^ 2 = 1070 / 4161
    unfold flatSpikeNegOne1Img
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one]
    norm_num
  have hK0_l2 : lpMeanPow 2 (taoK2Step g₀) = 862 / 4161 := by
    dsimp only [g₀]; rw [taoK2Step_flatSpikeZero_one]; unfold lpMeanPow taoHaarAvg
    simp_rw [hrpow2]
    change (1 / 9 : ℝ) * ∑ y : Fin 9, |flatSpikeZero1Img y| ^ 2 = 862 / 4161
    unfold flatSpikeZero1Img
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one]
    norm_num
  -- `p = 2` expansion / contraction:
  have h1_amp2 : (107 / 100 : ℝ) * lpNorm 2 g₁ < lpNorm 2 (taoK2Step g₁) := by
    unfold lpNorm; rw [h1_l2, hK1_l2]
    rw [show (107 / 100 : ℝ) = ((107 / 100 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) by
      rw [← Real.rpow_mul (by norm_num)]; norm_num,
      ← Real.mul_rpow (by positivity) (by norm_num)]
    exact Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)
  have h0_con2 : lpNorm 2 (taoK2Step g₀) < (97 / 100 : ℝ) * lpNorm 2 g₀ := by
    unfold lpNorm; rw [h0_l2, hK0_l2]
    rw [show (97 / 100 : ℝ) = ((97 / 100 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) by
      rw [← Real.rpow_mul (by norm_num)]; norm_num,
      ← Real.mul_rpow (by positivity) (by norm_num)]
    exact Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)
  -- `p = 3/2` exact rational sandwich on `lpMeanPow (3/2)` of `g₁`, `g₀`, `K_2 g₁`, `K_2 g₀`:
  have h_in_13_lo : (1924 / 10000 : ℝ) < (1 / 3 : ℝ) ^ (3 / 2 : ℝ) :=
    rpow_three_halves_gt (by norm_num) (by norm_num) (by norm_num)
  have h_in_13_hi : (1 / 3 : ℝ) ^ (3 / 2 : ℝ) < 1925 / 10000 :=
    rpow_three_halves_lt (by norm_num) (by norm_num) (by norm_num)
  have h_in_23_lo : (5443 / 10000 : ℝ) < (2 / 3 : ℝ) ^ (3 / 2 : ℝ) :=
    rpow_three_halves_gt (by norm_num) (by norm_num) (by norm_num)
  have h_in_23_hi : (2 / 3 : ℝ) ^ (3 / 2 : ℝ) < 5444 / 10000 :=
    rpow_three_halves_lt (by norm_num) (by norm_num) (by norm_num)
  have h1_in_hi : lpMeanPow (3 / 2 : ℝ) g₁ < 9294 / 30000 := by
    dsimp only [g₁]; rw [flatSpikeNegOne_one_eq]; unfold lpMeanPow taoHaarAvg
    change (1 / 3 : ℝ) * ∑ y : Fin 3, |(![-1 / 3, -1 / 3, 2 / 3] : Fin 3 → ℝ) y| ^ (3 / 2 : ℝ) < _
    simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero]
    norm_num; linarith
  have h0_in_lo : (9291 / 30000 : ℝ) < lpMeanPow (3 / 2 : ℝ) g₀ := by
    dsimp only [g₀]; rw [flatSpikeZero_one_eq]; unfold lpMeanPow taoHaarAvg
    change _ < (1 / 3 : ℝ) * ∑ y : Fin 3, |(![2 / 3, -1 / 3, -1 / 3] : Fin 3 → ℝ) y| ^ (3 / 2 : ℝ)
    simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero]
    norm_num; linarith
  have hK1_32_lo : (2876 / 9000 : ℝ) < lpMeanPow (3 / 2 : ℝ) (taoK2Step g₁) := by
    dsimp only [g₁]; rw [taoK2Step_flatSpikeNegOne_one]; unfold lpMeanPow taoHaarAvg
    change _ < (1 / 9 : ℝ) * ∑ y : Fin 9, |flatSpikeNegOne1Img y| ^ (3 / 2 : ℝ)
    unfold flatSpikeNegOne1Img
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one]
    have b0 : (219 / 1000 : ℝ) < (504 / 1387 : ℝ) ^ (3 / 2 : ℝ) := rpow_three_halves_gt (by norm_num) (by norm_num) (by norm_num)
    have b1 : (80 / 1000 : ℝ) < (258 / 1387 : ℝ) ^ (3 / 2 : ℝ) := rpow_three_halves_gt (by norm_num) (by norm_num) (by norm_num)
    have b2 : (305 / 1000 : ℝ) < (629 / 1387 : ℝ) ^ (3 / 2 : ℝ) := rpow_three_halves_gt (by norm_num) (by norm_num) (by norm_num)
    have b3 : (234 / 1000 : ℝ) < (528 / 1387 : ℝ) ^ (3 / 2 : ℝ) := rpow_three_halves_gt (by norm_num) (by norm_num) (by norm_num)
    have b4 : (27 / 1000 : ℝ) < (126 / 1387 : ℝ) ^ (3 / 2 : ℝ) := rpow_three_halves_gt (by norm_num) (by norm_num) (by norm_num)
    have b5 : (377 / 1000 : ℝ) < (725 / 1387 : ℝ) ^ (3 / 2 : ℝ) := rpow_three_halves_gt (by norm_num) (by norm_num) (by norm_num)
    have b6 : (641 / 1000 : ℝ) < (1032 / 1387 : ℝ) ^ (3 / 2 : ℝ) := rpow_three_halves_gt (by norm_num) (by norm_num) (by norm_num)
    have b7 : (29 / 1000 : ℝ) < (132 / 1387 : ℝ) ^ (3 / 2 : ℝ) := rpow_three_halves_gt (by norm_num) (by norm_num) (by norm_num)
    have b8 : (964 / 1000 : ℝ) < (1354 / 1387 : ℝ) ^ (3 / 2 : ℝ) := rpow_three_halves_gt (by norm_num) (by norm_num) (by norm_num)
    norm_num at b0 b1 b2 b3 b4 b5 b6 b7 b8 ⊢; linarith
  have hK0_32_hi : lpMeanPow (3 / 2 : ℝ) (taoK2Step g₀) < 2283 / 9000 := by
    dsimp only [g₀]; rw [taoK2Step_flatSpikeZero_one]; unfold lpMeanPow taoHaarAvg
    change (1 / 9 : ℝ) * ∑ y : Fin 9, |flatSpikeZero1Img y| ^ (3 / 2 : ℝ) < _
    unfold flatSpikeZero1Img
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one]
    have b0 : (512 / 1387 : ℝ) ^ (3 / 2 : ℝ) < 225 / 1000 := rpow_three_halves_lt (by norm_num) (by norm_num) (by norm_num)
    have b1 : (130 / 1387 : ℝ) ^ (3 / 2 : ℝ) < 29 / 1000 := rpow_three_halves_lt (by norm_num) (by norm_num) (by norm_num)
    have b2 : (726 / 1387 : ℝ) ^ (3 / 2 : ℝ) < 379 / 1000 := rpow_three_halves_lt (by norm_num) (by norm_num) (by norm_num)
    have b3 : (8 / 1387 : ℝ) ^ (3 / 2 : ℝ) < 1 / 1000 := rpow_three_halves_lt (by norm_num) (by norm_num) (by norm_num)
    have b4 : (128 / 1387 : ℝ) ^ (3 / 2 : ℝ) < 29 / 1000 := rpow_three_halves_lt (by norm_num) (by norm_num) (by norm_num)
    have b5 : (1419 / 1387 : ℝ) ^ (3 / 2 : ℝ) < 1035 / 1000 := rpow_three_halves_lt (by norm_num) (by norm_num) (by norm_num)
    have b6 : (520 / 1387 : ℝ) ^ (3 / 2 : ℝ) < 230 / 1000 := rpow_three_halves_lt (by norm_num) (by norm_num) (by norm_num)
    have b7 : (2 / 1387 : ℝ) ^ (3 / 2 : ℝ) < 1 / 1000 := rpow_three_halves_lt (by norm_num) (by norm_num) (by norm_num)
    have b8 : (693 / 1387 : ℝ) ^ (3 / 2 : ℝ) < 354 / 1000 := rpow_three_halves_lt (by norm_num) (by norm_num) (by norm_num)
    norm_num at b0 b1 b2 b3 b4 b5 b6 b7 b8 ⊢; linarith
  have h1_amp32 : (102 / 100 : ℝ) * lpNorm (3 / 2 : ℝ) g₁ < lpNorm (3 / 2 : ℝ) (taoK2Step g₁) := by
    unfold lpNorm
    rw [show (102 / 100 : ℝ) = ((102 / 100 : ℝ) ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2 : ℝ)) by
      rw [← Real.rpow_mul (by norm_num)]; norm_num,
      ← Real.mul_rpow (by positivity) (lpMeanPow_nonneg _ _)]
    apply Real.rpow_lt_rpow (mul_nonneg (by positivity) (lpMeanPow_nonneg _ _)) _ (by norm_num)
    have h102_lt : (102 / 100 : ℝ) ^ (3 / 2 : ℝ) < 1031 / 1000 :=
      rpow_three_halves_lt (by norm_num) (by norm_num) (by norm_num)
    have hmul : (102 / 100 : ℝ) ^ (3 / 2 : ℝ) * lpMeanPow (3 / 2 : ℝ) g₁ < (1031 / 1000 : ℝ) * (9294 / 30000 : ℝ) :=
      mul_lt_mul' h102_lt.le h1_in_hi (lpMeanPow_nonneg _ _) (by norm_num)
    linarith
  have h0_con32 : lpNorm (3 / 2 : ℝ) (taoK2Step g₀) < (88 / 100 : ℝ) * lpNorm (3 / 2 : ℝ) g₀ := by
    unfold lpNorm
    rw [show (88 / 100 : ℝ) = ((88 / 100 : ℝ) ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2 : ℝ)) by
      rw [← Real.rpow_mul (by norm_num)]; norm_num,
      ← Real.mul_rpow (by positivity) (lpMeanPow_nonneg _ _)]
    apply Real.rpow_lt_rpow (lpMeanPow_nonneg _ _) _ (by norm_num)
    have h88_gt : (825 / 1000 : ℝ) < (88 / 100 : ℝ) ^ (3 / 2 : ℝ) :=
      rpow_three_halves_gt (by norm_num) (by norm_num) (by norm_num)
    have hmul : (825 / 1000 : ℝ) * (9291 / 30000 : ℝ) < (88 / 100 : ℝ) ^ (3 / 2 : ℝ) * lpMeanPow (3 / 2 : ℝ) g₀ :=
      mul_lt_mul' h88_gt.le h0_in_lo (by norm_num) (by positivity)
    linarith
  exact ⟨h1_prev, h0_prev, hmag, h1_amp2, h1_amp32, h0_con2, h0_con32⟩

end Part2Barriers18And19

/-!
## Part 3 — Exact Finite-Time `mod (3^d · m)` CRT Decoupling (`[CD3]`, `gcd(m, 6) = 1`)
-/

section Part3ExactCRTDecoupling

/-!
### Section 3.1 — Exact Bridge `syrMeasure d y = aSyrDensity 3 d y / 3^d` & Geometric Period Collapse
-/

/-- Exact `geomWeight` formula: `geomWeight P r = (1 - (2⁻¹)^P)⁻¹ * (2⁻¹)^(r + 1)` (`0 < P`). -/
theorem geomWeight_eq_inv_two_pow {P : ℕ} (hP : 0 < P) (r : Fin P) :
    geomWeight P r = (1 - (2 : ℝ)⁻¹ ^ P)⁻¹ * (2 : ℝ)⁻¹ ^ (r.val + 1) := by
  unfold geomWeight
  have h2P_pos : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
  have h2P_gt1 : (1 : ℝ) < (2 : ℝ) ^ P := by
    have : 2 ≤ 2 ^ P := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hP)
    exact_mod_cast (by omega : 1 < 2 ^ P)
  have h2Pm1_ne : ((2 ^ P - 1 : ℕ) : ℝ) ≠ 0 := by
    have : 1 ≤ 2 ^ P := Nat.one_le_two_pow
    rw [Nat.cast_sub this, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]; linarith
  have h1m_ne : 1 - (2 : ℝ)⁻¹ ^ P ≠ 0 := by
    rw [inv_pow]; have : ((2 : ℝ) ^ P)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2P_gt1; linarith
  have hcast_sub : ((2 ^ P - 1 : ℕ) : ℝ) = (2 : ℝ) ^ P - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hr_le : r.val + 1 ≤ P := r.isLt
  have hpow_split : (2 : ℝ) ^ (P - 1 - r.val) * (2 : ℝ) ^ (r.val + 1) = (2 : ℝ) ^ P := by
    rw [← pow_add, show P - 1 - r.val + (r.val + 1) = P by omega]
  rw [hcast_sub, Nat.cast_pow, Nat.cast_ofNat, inv_pow, inv_pow]
  field_simp [h2P_pos.ne', h1m_ne]
  have hnum : (2 : ℝ) ^ (P - 1 - r.val) * ((2 : ℝ) ^ P - 1) * (2 : ℝ) ^ (r.val + 1) =
      (2 : ℝ) ^ P * ((2 : ℝ) ^ P - 1) := by
    calc _ = ((2 : ℝ) ^ (P - 1 - r.val) * (2 : ℝ) ^ (r.val + 1)) * ((2 : ℝ) ^ P - 1) := by ring
      _ = (2 : ℝ) ^ P * ((2 : ℝ) ^ P - 1) := by rw [hpow_split]
  have hden_ne : (2 : ℝ) ^ P - 1 ≠ 0 := by linarith
  nlinarith [hpow_split]

/-- **Universal Geometric-Period Collapsing Lemma (Real)**:
If `g : ℕ → ℝ` is `Q`-periodic (`∀ v, g (v + Q) = g v`) with `0 < Q, 0 < k`, then the `Geom(1/2)`
average modulo `Q * k` collapses IDENTICALLY to the `Geom(1/2)` average modulo `Q`! -/
theorem geomAvg_period_collapse_real {Q k : ℕ} (hQ : 0 < Q) (hk : 0 < k)
    (g : ℕ → ℝ) (hper : ∀ v, g (v + Q) = g v) :
    (1 - (2 : ℝ)⁻¹ ^ (Q * k))⁻¹ * ∑ r : Fin (Q * k), (2 : ℝ)⁻¹ ^ (r.val + 1) * g (r.val + 1) =
      (1 - (2 : ℝ)⁻¹ ^ Q)⁻¹ * ∑ j : Fin Q, (2 : ℝ)⁻¹ ^ (j.val + 1) * g (j.val + 1) := by
  have hper_mul : ∀ q v : ℕ, g (v + q * Q) = g v := by
    intro q; induction q with
    | zero => intro v; simp
    | succ q ih =>
      intro v; rw [Nat.succ_mul, ← add_assoc, hper, ih]
  let e : Fin k × Fin Q ≃ Fin (Q * k) :=
    { toFun := fun ⟨q, j⟩ => ⟨q.val * Q + j.val, by
        have hq := q.isLt; have hj := j.isLt
        have h1 : q.val * Q + j.val < (q.val + 1) * Q := by nlinarith
        have h2 : (q.val + 1) * Q ≤ k * Q := Nat.mul_le_mul_right Q hq
        rw [mul_comm Q k]; omega⟩
      invFun := fun r => (⟨r.val / Q, by
        have hr : r.val < k * Q := by rw [mul_comm k Q]; exact r.isLt
        exact (Nat.div_lt_iff_lt_mul hQ).mpr hr⟩,
        ⟨r.val % Q, Nat.mod_lt _ hQ⟩)
      left_inv := fun ⟨q, j⟩ => by
        ext
        · dsimp only; rw [Nat.mul_comm, Nat.mul_add_div hQ, Nat.div_eq_of_lt j.isLt, add_zero]
        · dsimp only; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      right_inv := fun r => Fin.ext (by dsimp only; rw [mul_comm, Nat.div_add_mod]) }
  rw [← Fintype.sum_equiv e (fun p => (2 : ℝ)⁻¹ ^ ((e p).val + 1) * g ((e p).val + 1)) _ (fun _ => rfl),
    Fintype.sum_prod_type]
  have hfact : ∀ (q : Fin k) (j : Fin Q),
      (2 : ℝ)⁻¹ ^ ((e (q, j)).val + 1) * g ((e (q, j)).val + 1) =
        ((2 : ℝ)⁻¹ ^ Q) ^ q.val * ((2 : ℝ)⁻¹ ^ (j.val + 1) * g (j.val + 1)) := by
    intro q j
    change (2 : ℝ)⁻¹ ^ (q.val * Q + j.val + 1) * g (q.val * Q + j.val + 1) = _
    have hg : g (q.val * Q + j.val + 1) = g (j.val + 1) := by
      rw [show q.val * Q + j.val + 1 = (j.val + 1) + q.val * Q by ring, hper_mul]
    rw [hg, show q.val * Q + j.val + 1 = Q * q.val + (j.val + 1) by ring, pow_add, pow_mul]; ring
  simp_rw [hfact, ← Finset.mul_sum, ← Finset.sum_mul]
  have hr_lt1 : (2 : ℝ)⁻¹ ^ Q < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hQ.ne'
  have hgeom : ∑ q : Fin k, ((2 : ℝ)⁻¹ ^ Q) ^ q.val =
      (1 - (2 : ℝ)⁻¹ ^ (Q * k)) / (1 - (2 : ℝ)⁻¹ ^ Q) := by
    rw [Fin.sum_univ_eq_sum_range (fun n => ((2 : ℝ)⁻¹ ^ Q) ^ n), geom_sum_eq (ne_of_lt hr_lt1),
      ← pow_mul]
    have hne : (2 : ℝ)⁻¹ ^ Q - 1 ≠ 0 := by linarith
    have hne' : 1 - (2 : ℝ)⁻¹ ^ Q ≠ 0 := by linarith
    rw [div_eq_div_iff hne hne']; ring
  rw [hgeom]
  have hneQk : 1 - (2 : ℝ)⁻¹ ^ (Q * k) ≠ 0 := by
    have : (2 : ℝ)⁻¹ ^ (Q * k) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (Nat.mul_pos hQ hk).ne'
    linarith
  have hneQ : 1 - (2 : ℝ)⁻¹ ^ Q ≠ 0 := by linarith
  have hcancel : (1 - (2 : ℝ)⁻¹ ^ (Q * k))⁻¹ * ((1 - (2 : ℝ)⁻¹ ^ (Q * k)) / (1 - (2 : ℝ)⁻¹ ^ Q)) =
      (1 - (2 : ℝ)⁻¹ ^ Q)⁻¹ := by
    rw [inv_mul_eq_div, div_div, mul_comm (1 - (2 : ℝ)⁻¹ ^ Q), ← div_div, div_self hneQk, one_div]
  rw [← mul_assoc, hcancel]

/-- Helper: congruence of real/complex `Geom(1/2)` averages under equal period expressions `P₁ = P₂`. -/
private theorem geomAvg_congr_real {P₁ P₂ : ℕ} (h : P₁ = P₂) (g : ℕ → ℝ) :
    (1 - (2 : ℝ)⁻¹ ^ P₁)⁻¹ * ∑ r : Fin P₁, (2 : ℝ)⁻¹ ^ (r.val + 1) * g (r.val + 1) =
    (1 - (2 : ℝ)⁻¹ ^ P₂)⁻¹ * ∑ r : Fin P₂, (2 : ℝ)⁻¹ ^ (r.val + 1) * g (r.val + 1) := by
  subst h; rfl

private theorem geomAvg_congr_complex {P₁ P₂ : ℕ} (h : P₁ = P₂) (g : ℕ → ℂ) :
    (((1 - (2 : ℝ)⁻¹ ^ P₁)⁻¹ : ℝ) : ℂ) * ∑ r : Fin P₁, (((2 : ℝ)⁻¹ ^ (r.val + 1) : ℝ) : ℂ) * g (r.val + 1) =
    (((1 - (2 : ℝ)⁻¹ ^ P₂)⁻¹ : ℝ) : ℂ) * ∑ r : Fin P₂, (((2 : ℝ)⁻¹ ^ (r.val + 1) : ℝ) : ℂ) * g (r.val + 1) := by
  subst h; rfl

/-- **Universal Geometric-Period Collapsing Lemma (Complex)**:
Complex-valued companion for exact complex spectrum equivalence! -/
theorem geomAvg_period_collapse_complex {Q k : ℕ} (hQ : 0 < Q) (hk : 0 < k)
    (g : ℕ → ℂ) (hper : ∀ v, g (v + Q) = g v) :
    (((1 - (2 : ℝ)⁻¹ ^ (Q * k))⁻¹ : ℝ) : ℂ) *
        ∑ r : Fin (Q * k), (((2 : ℝ)⁻¹ ^ (r.val + 1) : ℝ) : ℂ) * g (r.val + 1) =
      (((1 - (2 : ℝ)⁻¹ ^ Q)⁻¹ : ℝ) : ℂ) *
        ∑ j : Fin Q, (((2 : ℝ)⁻¹ ^ (j.val + 1) : ℝ) : ℂ) * g (j.val + 1) := by
  have hre := geomAvg_period_collapse_real hQ hk (fun v => (g v).re) (fun v => congrArg Complex.re (hper v))
  have him := geomAvg_period_collapse_real hQ hk (fun v => (g v).im) (fun v => congrArg Complex.im (hper v))
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using hre
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.im_sum]
    simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using him

/-- Exact Euler theorem for base `2` modulo `3^m`: `(2 : ZMod (3^m)) ^ syrPeriod m = 1` for EVERY `m : ℕ`! -/
theorem two_pow_syrPeriod_eq_one (m : ℕ) : (2 : ZMod (3 ^ m)) ^ syrPeriod m = 1 := by
  cases m with
  | zero =>
    change (2 : ZMod 1) ^ syrPeriod 0 = 1
    exact Subsingleton.elim _ _
  | succ k =>
    suffices hdvd : 3 ^ (k + 1) ∣ 2 ^ (2 * 3 ^ k) - 1 by
      have hge1 : 1 ≤ 2 ^ (2 * 3 ^ k) := Nat.one_le_two_pow
      have hcast : ((2 ^ (2 * 3 ^ k) - 1 : ℕ) : ZMod (3 ^ (k + 1))) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      rw [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hcast
      unfold syrPeriod; simpa only [Nat.add_sub_cancel] using sub_eq_zero.mp hcast
    induction k with
    | zero => decide
    | succ n ih =>
      obtain ⟨t, ht⟩ := ih
      have hge1 : 1 ≤ 2 ^ (2 * 3 ^ n) := Nat.one_le_two_pow
      have hval : 2 ^ (2 * 3 ^ n) = 1 + 3 ^ (n + 1) * t := by omega
      have hcube : 2 ^ (2 * 3 ^ (n + 1)) = (2 ^ (2 * 3 ^ n)) ^ 3 := by
        rw [← pow_mul]; congr 1; rw [pow_succ]; ring
      rw [hcube, hval]
      refine ⟨t + 3 ^ (n + 1) * t ^ 2 + 3 ^ (2 * n + 1) * t ^ 3, ?_⟩
      have hpow_alg : 3 ^ (n + 2) * (t + 3 ^ (n + 1) * t ^ 2 + 3 ^ (2 * n + 1) * t ^ 3) =
          3 * 3 ^ (n + 1) * t + 3 * (3 ^ (n + 1) * t) ^ 2 + (3 ^ (n + 1) * t) ^ 3 := by
        have h1 : 3 ^ (n + 2) = 3 * 3 ^ (n + 1) := by rw [pow_succ']
        have h2 : 3 ^ (n + 2) * 3 ^ (n + 1) = 3 * (3 ^ (n + 1)) ^ 2 := by rw [h1]; ring
        have h3 : 3 ^ (n + 2) * 3 ^ (2 * n + 1) = (3 ^ (n + 1)) ^ 3 := by
          rw [← pow_add, ← pow_mul]; congr 1; omega
        calc 3 ^ (n + 2) * (t + 3 ^ (n + 1) * t ^ 2 + 3 ^ (2 * n + 1) * t ^ 3)
            = 3 ^ (n + 2) * t + (3 ^ (n + 2) * 3 ^ (n + 1)) * t ^ 2 +
              (3 ^ (n + 2) * 3 ^ (2 * n + 1)) * t ^ 3 := by ring
          _ = 3 * 3 ^ (n + 1) * t + 3 * (3 ^ (n + 1)) ^ 2 * t ^ 2 + (3 ^ (n + 1)) ^ 3 * t ^ 3 := by
              rw [h2, h3, h1]
          _ = _ := by ring
      have hexp : (1 + 3 ^ (n + 1) * t) ^ 3 - 1 =
          3 * 3 ^ (n + 1) * t + 3 * (3 ^ (n + 1) * t) ^ 2 + (3 ^ (n + 1) * t) ^ 3 := by
        have hle : 1 ≤ (1 + 3 ^ (n + 1) * t) ^ 3 := Nat.one_le_pow 3 _ (by omega)
        zify [hle]; ring
      rw [hexp, hpow_alg]

/-- Exact periodicity of `inv2ModThreePow m ^ v` and `syrMod m v x` with period `syrPeriod m`. -/
theorem inv2ModThreePow_pow_syrPeriod (m : ℕ) : inv2ModThreePow m ^ syrPeriod m = 1 := by
  have h1 : (2 : ZMod (3 ^ m)) ^ syrPeriod m * inv2ModThreePow m ^ syrPeriod m = 1 := by
    rw [← mul_pow, two_mul_inv2ModThreePow, one_pow]
  rwa [two_pow_syrPeriod_eq_one, one_mul] at h1

theorem syrMod_add_syrPeriod (m v : ℕ) (x : ZMod (3 ^ m)) :
    syrMod m (v + syrPeriod m) x = syrMod m v x := by
  unfold syrMod
  rw [pow_add, inv2ModThreePow_pow_syrPeriod, mul_one]

/-- Helper: `inv2ModThreePow m` equals `(2 : ZMod (3^m))⁻¹` (since `2` is a unit in `ZMod (3^m)`). -/
theorem inv2ModThreePow_eq_inv (m : ℕ) : inv2ModThreePow m = (2 : ZMod (3 ^ m))⁻¹ := by
  have hcop : Nat.Coprime 2 (3 ^ m) := Nat.Coprime.pow_right m (by decide)
  have hu : IsUnit (2 : ZMod (3 ^ m)) := (ZMod.isUnit_iff_coprime 2 (3 ^ m)).mpr hcop
  have hmul : (2 : ZMod (3 ^ m)) * (2 : ZMod (3 ^ m))⁻¹ = 1 := ZMod.mul_inv_of_unit 2 hu
  calc inv2ModThreePow m = inv2ModThreePow m * ((2 : ZMod (3 ^ m)) * (2 : ZMod (3 ^ m))⁻¹) := by
        rw [hmul, mul_one]
    _ = ((2 : ZMod (3 ^ m)) * inv2ModThreePow m) * (2 : ZMod (3 ^ m))⁻¹ := by ring
    _ = (2 : ZMod (3 ^ m))⁻¹ := by rw [two_mul_inv2ModThreePow, one_mul]

/-- Helper: `aOrder 3 = 2`, `aResClass 3 0 = 2`, `aResClass 3 1 = 1`. -/
private theorem aOrder_three : aOrder 3 = 2 := by
  unfold aOrder
  apply orderOf_eq_prime
  · decide
  · decide

private theorem aResClass_three_vals :
    aResClass 3 ⟨0, by rw [aOrder_three]; decide⟩ = 2 ∧
    aResClass 3 ⟨1, by rw [aOrder_three]; decide⟩ = 1 := by
  have hinv2 : (2 : ZMod 3)⁻¹ = 2 := by
    have hu : IsUnit (2 : ZMod 3) := (ZMod.isUnit_iff_coprime 2 3).mpr (by decide)
    have hmul : (2 : ZMod 3) * (2 : ZMod 3)⁻¹ = 1 := ZMod.mul_inv_of_unit 2 hu
    have h22 : (2 : ZMod 3) * 2 = 1 := by decide
    calc (2 : ZMod 3)⁻¹ = ((2 : ZMod 3) * 2) * (2 : ZMod 3)⁻¹ := by rw [h22, one_mul]
      _ = 2 * ((2 : ZMod 3) * (2 : ZMod 3)⁻¹) := by ring
      _ = 2 := by rw [hmul, mul_one]
  constructor
  · unfold aResClass; simp only [hinv2]; decide
  · unfold aResClass; simp only [hinv2]; decide

/-- **Exact Bridge Between Tao's `syrMeasure` (`Collatz.LogDensity`) and `aSyrDensity 3`
(`Collatz.SyracusePrimeModulusSpectralGapAndSingularity`)**:
For EVERY `d : ℕ` and EVERY `y : ZMod (3^d)`,
`syrMeasure d y = aSyrDensity 3 d y / 3^d`! -/
theorem syrMeasure_eq_aSyrDensity_div (d : ℕ) (y : ZMod (3 ^ d)) :
    syrMeasure d y = aSyrDensity 3 d y / ((3 ^ d : ℕ) : ℝ) := by
  induction d with
  | zero =>
    have hy0 : y = 0 := @Subsingleton.elim (ZMod 1) _ y 0
    subst hy0; unfold syrMeasure syrKernel aSyrDensity; simp
  | succ m ih =>
    have h3m_pos : (0 : ℝ) < ((3 ^ m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    have h3m1_pos : (0 : ℝ) < ((3 ^ (m + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    -- Show `g(z) := 3^(m+1) * syrMeasure (m+1) z` satisfies the exact `aSyrStep 3` functional equation:
    let g : ZMod (3 ^ (m + 1)) → ℝ := fun z => ((3 ^ (m + 1) : ℕ) : ℝ) * syrMeasure (m + 1) z
    have hg_feq : ∀ z : ZMod (3 ^ (m + 1)),
        g z = (1 / 4 : ℝ) * g (4 * z) + aBranch 3 m (aSyrDensity 3 m) z := by
      intro z
      let P : ℕ := syrPeriod (m + 1)
      have hP_ge2 : 2 ≤ P := by
        dsimp only [P]; unfold syrPeriod; rw [Nat.add_sub_cancel]
        have : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide); omega
      have hP_pos : 0 < P := by omega
      -- Expand `syrMeasure (m+1) w = ∑ r : Fin P, geomWeight P r * fib(r+1, w)`:
      let fib : ℕ → ZMod (3 ^ (m + 1)) → ℝ := fun v w =>
        ∑ x : ZMod (3 ^ (m + 1)), if syrMod (m + 1) v x = w then syrMeasure (m + 1) x else 0
      have hstat : ∀ w : ZMod (3 ^ (m + 1)),
          syrMeasure (m + 1) w = ∑ r : Fin P, geomWeight P r * fib (r.val + 1) w := by
        intro w
        have hs := congrFun (syrMeasure_stationary (m + 1)) w
        rw [← hs]
        unfold syrMarkov syrKernel
        simp only [syrKernel, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> ring
      have hfib_4 : ∀ v : ℕ, fib v (4 * z) = fib (v + 2) z := by
        intro v; dsimp only [fib]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hiff : syrMod (m + 1) v x = 4 * z ↔ syrMod (m + 1) (v + 2) x = z := by
          unfold syrMod
          have h4eq : (4 : ZMod (3 ^ (m + 1))) = (2 : ZMod (3 ^ (m + 1))) ^ 2 := by norm_num
          have h2inv : (2 : ZMod (3 ^ (m + 1))) ^ 2 * inv2ModThreePow (m + 1) ^ 2 = 1 := by
            rw [← mul_pow, two_mul_inv2ModThreePow, one_pow]
          constructor
          · intro h
            calc inv2ModThreePow (m + 1) ^ (v + 2) * (3 * x + 1)
                = inv2ModThreePow (m + 1) ^ 2 * (inv2ModThreePow (m + 1) ^ v * (3 * x + 1)) := by
                    rw [pow_add (inv2ModThreePow (m + 1)) v 2]; ring
              _ = inv2ModThreePow (m + 1) ^ 2 * (4 * z) := by rw [h]
              _ = ((2 : ZMod (3 ^ (m + 1))) ^ 2 * inv2ModThreePow (m + 1) ^ 2) * z := by rw [h4eq]; ring
              _ = z := by rw [h2inv, one_mul]
          · intro h
            calc inv2ModThreePow (m + 1) ^ v * (3 * x + 1)
                = ((2 : ZMod (3 ^ (m + 1))) ^ 2 * inv2ModThreePow (m + 1) ^ 2) *
                    (inv2ModThreePow (m + 1) ^ v * (3 * x + 1)) := by rw [h2inv, one_mul]
              _ = 4 * (inv2ModThreePow (m + 1) ^ (v + 2) * (3 * x + 1)) := by
                    rw [h4eq, pow_add (inv2ModThreePow (m + 1)) v 2]; ring
              _ = 4 * z := by rw [h]
        simp only [hiff]
      have hfib_per : ∀ v : ℕ, fib (v + P) z = fib v z := fun v => by
        dsimp only [fib]; refine Finset.sum_congr rfl fun x _ => ?_; rw [syrMod_add_syrPeriod]
      -- Exact difference `syrMeasure (m+1) z - (1/4) * syrMeasure (m+1) (4*z) = (1/2)*fib 1 z + (1/4)*fib 2 z`:
      have hdiff_meas : syrMeasure (m + 1) z - (1 / 4 : ℝ) * syrMeasure (m + 1) (4 * z) =
          (1 / 2 : ℝ) * fib 1 z + (1 / 4 : ℝ) * fib 2 z := by
        rw [hstat z, hstat (4 * z), Finset.mul_sum]
        let rot : Fin P ≃ Fin P :=
          { toFun := fun r => ⟨(r.val + 2) % P, Nat.mod_lt _ hP_pos⟩
            invFun := fun r => ⟨(r.val + P - 2) % P, Nat.mod_lt _ hP_pos⟩
            left_inv := fun r => Fin.ext (by
              dsimp only
              by_cases hlt : r.val + 2 < P
              · rw [Nat.mod_eq_of_lt hlt, show r.val + 2 + P - 2 = r.val + P by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
              · have hmod : (r.val + 2) % P = r.val + 2 - P := by
                  conv_lhs => rw [show r.val + 2 = P + (r.val + 2 - P) by omega]
                  rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                rw [hmod, show r.val + 2 - P + P - 2 = r.val by omega, Nat.mod_eq_of_lt r.isLt])
            right_inv := fun r => Fin.ext (by
              dsimp only
              by_cases hge : 2 ≤ r.val
              · have hmod : (r.val + P - 2) % P = r.val - 2 := by
                  conv_lhs => rw [show r.val + P - 2 = P + (r.val - 2) by omega]
                  rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                rw [hmod, show r.val - 2 + 2 = r.val by omega, Nat.mod_eq_of_lt r.isLt]
              · have hmod : (r.val + P - 2) % P = r.val + P - 2 := Nat.mod_eq_of_lt (by omega)
                rw [hmod, show r.val + P - 2 + 2 = P + r.val by omega,
                  Nat.add_mod_left, Nat.mod_eq_of_lt r.isLt]) }
        rw [← Fintype.sum_equiv rot.symm _ (fun r => (1 / 4 : ℝ) * (geomWeight P r * fib (r.val + 1) (4 * z)))
          (fun _ => rfl), ← Finset.sum_sub_distrib]
        have hterm : ∀ r : Fin P,
            geomWeight P r * fib (r.val + 1) z -
              (1 / 4 : ℝ) * (geomWeight P (rot.symm r) * fib ((rot.symm r).val + 1) (4 * z)) =
            if r.val = 0 then (1 / 2 : ℝ) * fib 1 z
            else if r.val = 1 then (1 / 4 : ℝ) * fib 2 z else 0 := by
          intro r
          rw [hfib_4, geomWeight_eq_inv_two_pow hP_pos r, geomWeight_eq_inv_two_pow hP_pos (rot.symm r)]
          have h1m_ne : 1 - (2 : ℝ)⁻¹ ^ P ≠ 0 := by
            have : (2 : ℝ)⁻¹ ^ P < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hP_pos.ne'
            linarith
          by_cases hr0 : r.val = 0
          · have hsym : (rot.symm r).val = P - 2 := by
              change (r.val + P - 2) % P = P - 2; rw [hr0, zero_add, Nat.mod_eq_of_lt (by omega)]
            rw [hr0, hsym, show P - 2 + 1 + 2 = 1 + P by omega, hfib_per 1]
            simp only [↓reduceIte, zero_add]
            have hpow : (1 / 4 : ℝ) * ((2 : ℝ)⁻¹ ^ (P - 2 + 1)) = (2 : ℝ)⁻¹ ^ P * (2 : ℝ)⁻¹ ^ 1 := by
              have : (1 / 4 : ℝ) = (2 : ℝ)⁻¹ ^ 2 := by norm_num
              rw [this, ← pow_add, ← pow_add]; congr 1; omega
            have hfac : (1 - (2 : ℝ)⁻¹ ^ P)⁻¹ * (2 : ℝ)⁻¹ ^ 1 * fib 1 z -
                (1 / 4 : ℝ) * ((1 - (2 : ℝ)⁻¹ ^ P)⁻¹ * (2 : ℝ)⁻¹ ^ (P - 2 + 1) * fib 1 z) =
                ((1 - (2 : ℝ)⁻¹ ^ P)⁻¹ * (1 - (2 : ℝ)⁻¹ ^ P)) * ((2 : ℝ)⁻¹ ^ 1 * fib 1 z) := by
              calc _ = (1 - (2 : ℝ)⁻¹ ^ P)⁻¹ * ((2 : ℝ)⁻¹ ^ 1 - (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ (P - 2 + 1)) * fib 1 z := by ring
                _ = (1 - (2 : ℝ)⁻¹ ^ P)⁻¹ * ((2 : ℝ)⁻¹ ^ 1 - (2 : ℝ)⁻¹ ^ P * (2 : ℝ)⁻¹ ^ 1) * fib 1 z := by rw [hpow]
                _ = _ := by ring
            rw [hfac, inv_mul_cancel₀ h1m_ne, one_mul]; norm_num
          · by_cases hr1 : r.val = 1
            · have hsym : (rot.symm r).val = P - 1 := by
                change (r.val + P - 2) % P = P - 1
                rw [hr1, show 1 + P - 2 = P - 1 by omega, Nat.mod_eq_of_lt (by omega)]
              rw [hr1, hsym, show P - 1 + 1 + 2 = 2 + P by omega, hfib_per 2]
              simp only [↓reduceIte]
              have hpow : (1 / 4 : ℝ) * ((2 : ℝ)⁻¹ ^ (P - 1 + 1)) = (2 : ℝ)⁻¹ ^ P * (2 : ℝ)⁻¹ ^ 2 := by
                have : (1 / 4 : ℝ) = (2 : ℝ)⁻¹ ^ 2 := by norm_num
                rw [this, ← pow_add, ← pow_add]; congr 1; omega
              have hfac : (1 - (2 : ℝ)⁻¹ ^ P)⁻¹ * (2 : ℝ)⁻¹ ^ (1 + 1) * fib 2 z -
                  (1 / 4 : ℝ) * ((1 - (2 : ℝ)⁻¹ ^ P)⁻¹ * (2 : ℝ)⁻¹ ^ (P - 1 + 1) * fib 2 z) =
                  ((1 - (2 : ℝ)⁻¹ ^ P)⁻¹ * (1 - (2 : ℝ)⁻¹ ^ P)) * ((2 : ℝ)⁻¹ ^ 2 * fib 2 z) := by
                calc _ = (1 - (2 : ℝ)⁻¹ ^ P)⁻¹ * ((2 : ℝ)⁻¹ ^ 2 - (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ (P - 1 + 1)) * fib 2 z := by ring
                  _ = (1 - (2 : ℝ)⁻¹ ^ P)⁻¹ * ((2 : ℝ)⁻¹ ^ 2 - (2 : ℝ)⁻¹ ^ P * (2 : ℝ)⁻¹ ^ 2) * fib 2 z := by rw [hpow]
                  _ = _ := by ring
              rw [hfac, inv_mul_cancel₀ h1m_ne, one_mul]; norm_num
            · have hr2 : 2 ≤ r.val := by omega
              have hsym : (rot.symm r).val = r.val - 2 := by
                change (r.val + P - 2) % P = r.val - 2
                conv_lhs => rw [show r.val + P - 2 = P + (r.val - 2) by omega]
                rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              rw [hsym, show r.val - 2 + 1 + 2 = r.val + 1 by omega]
              simp only [hr0, hr1, ↓reduceIte]
              have hpow : (1 / 4 : ℝ) * ((2 : ℝ)⁻¹ ^ (r.val - 2 + 1)) = (2 : ℝ)⁻¹ ^ (r.val + 1) := by
                have : (1 / 4 : ℝ) = (2 : ℝ)⁻¹ ^ 2 := by norm_num
                rw [this, ← pow_add]; congr 1; omega
              calc (1 - (2 : ℝ)⁻¹ ^ P)⁻¹ * (2 : ℝ)⁻¹ ^ (r.val + 1) * fib (r.val + 1) z -
                  (1 / 4 : ℝ) * ((1 - (2 : ℝ)⁻¹ ^ P)⁻¹ * (2 : ℝ)⁻¹ ^ (r.val - 2 + 1) * fib (r.val + 1) z)
                  = (1 - (2 : ℝ)⁻¹ ^ P)⁻¹ * ((2 : ℝ)⁻¹ ^ (r.val + 1) - (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ (r.val - 2 + 1)) *
                      fib (r.val + 1) z := by ring
                _ = 0 := by rw [hpow, sub_self, mul_zero, zero_mul]
        simp_rw [hterm]
        have hsplit : ∑ r : Fin P, (if r.val = 0 then (1 / 2 : ℝ) * fib 1 z
            else if r.val = 1 then (1 / 4 : ℝ) * fib 2 z else 0) =
            (∑ r : Fin P, if r = ⟨0, hP_pos⟩ then (1 / 2 : ℝ) * fib 1 z else 0) +
            (∑ r : Fin P, if r = ⟨1, by omega⟩ then (1 / 4 : ℝ) * fib 2 z else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases h0 : r = ⟨0, hP_pos⟩
          · subst h0; simp
          · have hv0 : r.val ≠ 0 := fun h => h0 (Fin.ext h)
            by_cases h1 : r = ⟨1, by omega⟩
            · subst h1; simp
            · have hv1 : r.val ≠ 1 := fun h => h1 (Fin.ext h)
              simp [h0, h1, hv0, hv1]
        rw [hsplit, Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp
      -- Match `(1/2)*fib 1 z + (1/4)*fib 2 z` with `aBranch 3 m (aSyrDensity 3 m) z / 3^(m+1)`!
      have hfib_eval : ∀ (v : ℕ) (hv : v = 1 ∨ v = 2),
          fib v z =
            if z.val % 3 = (if v = 1 then 2 else 1) then
              syrMeasure m ((((2 ^ v * (z.val / 3) + (2 ^ v * (if v = 1 then 2 else 1) - 1) / 3) : ℕ) : ZMod (3 ^ m)))
            else 0 := by
        intro v hv
        let c : ℕ := if v = 1 then 2 else 1
        let target : ZMod (3 ^ m) := (((2 ^ v * (z.val / 3) + (2 ^ v * c - 1) / 3) : ℕ) : ZMod (3 ^ m))
        have h2v_c : 2 ^ v * c - 1 = 3 * ((2 ^ v * c - 1) / 3) := by
          rcases hv with rfl | rfl <;> decide
        have hcond : ∀ x : ZMod (3 ^ (m + 1)),
            syrMod (m + 1) v x = z ↔ (z.val % 3 = c ∧ projThree m x = target) := by
          intro x
          have h2inv : (2 : ZMod (3 ^ (m + 1))) ^ v * inv2ModThreePow (m + 1) ^ v = 1 := by
            rw [← mul_pow, two_mul_inv2ModThreePow, one_pow]
          have hstep1 : syrMod (m + 1) v x = z ↔ 3 * x + 1 = (2 : ZMod (3 ^ (m + 1))) ^ v * z := by
            unfold syrMod; constructor
            · intro h
              calc 3 * x + 1 = ((2 : ZMod (3 ^ (m + 1))) ^ v * inv2ModThreePow (m + 1) ^ v) * (3 * x + 1) := by
                    rw [h2inv, one_mul]
                _ = (2 : ZMod (3 ^ (m + 1))) ^ v * (inv2ModThreePow (m + 1) ^ v * (3 * x + 1)) := by ring
                _ = (2 : ZMod (3 ^ (m + 1))) ^ v * z := by rw [h]
            · intro h
              calc inv2ModThreePow (m + 1) ^ v * (3 * x + 1)
                  = inv2ModThreePow (m + 1) ^ v * ((2 : ZMod (3 ^ (m + 1))) ^ v * z) := by rw [h]
                _ = ((2 : ZMod (3 ^ (m + 1))) ^ v * inv2ModThreePow (m + 1) ^ v) * z := by ring
                _ = z := by rw [h2inv, one_mul]
          rw [hstep1]
          have hcast_eq : (3 * x + 1 = (2 : ZMod (3 ^ (m + 1))) ^ v * z) ↔
              (3 * x.val + 1 ≡ 2 ^ v * z.val [MOD 3 ^ (m + 1)]) := by
            have hl : (3 * x + 1 : ZMod (3 ^ (m + 1))) = ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) := by
              push_cast; simp only [ZMod.natCast_zmod_val]
            have hr : ((2 : ZMod (3 ^ (m + 1))) ^ v * z : ZMod (3 ^ (m + 1))) =
                ((2 ^ v * z.val : ℕ) : ZMod (3 ^ (m + 1))) := by
              push_cast; simp only [ZMod.natCast_zmod_val]
            rw [hl, hr, ZMod.natCast_eq_natCast_iff]
          rw [hcast_eq]
          have hproj_iff : projThree m x = target ↔
              (x.val ≡ 2 ^ v * (z.val / 3) + (2 ^ v * c - 1) / 3 [MOD 3 ^ m]) := by
            have hpx : projThree m x = (x.val : ZMod (3 ^ m)) := by
              conv_lhs => rw [← ZMod.natCast_zmod_val x]
              exact map_natCast (projThree m) x.val
            rw [hpx]; dsimp only [target]; exact ZMod.natCast_eq_natCast_iff _ _ _
          rw [hproj_iff]
          have hz_decomp : z.val = 3 * (z.val / 3) + z.val % 3 := (Nat.div_add_mod z.val 3).symm
          have hpow3 : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
          have hrew_of : z.val % 3 = c →
              2 ^ v * z.val = 3 * (2 ^ v * (z.val / 3) + (2 ^ v * c - 1) / 3) + 1 := fun hzmod => by
            have h1le : 1 ≤ 2 ^ v * c := by rcases hv with rfl | rfl <;> dsimp only [c] <;> decide
            have hdist : 2 ^ v * (3 * (z.val / 3) + c) = 3 * (2 ^ v * (z.val / 3)) + 2 ^ v * c := by ring
            have hsub1 : 2 ^ v * c = (2 ^ v * c - 1) + 1 := by omega
            calc 2 ^ v * z.val = 2 ^ v * (3 * (z.val / 3) + c) := by rw [← hzmod, ← hz_decomp]
              _ = 3 * (2 ^ v * (z.val / 3)) + ((2 ^ v * c - 1) + 1) := by rw [hdist, ← hsub1]
              _ = 3 * (2 ^ v * (z.val / 3)) + (3 * ((2 ^ v * c - 1) / 3) + 1) := by
                    conv_lhs => rw [h2v_c]
              _ = 3 * (2 ^ v * (z.val / 3) + (2 ^ v * c - 1) / 3) + 1 := by ring
          constructor
          · intro hmod
            have hmod3 : (3 * x.val + 1) % 3 = (2 ^ v * z.val) % 3 := by
              have h3dvd : 3 ∣ 3 ^ (m + 1) := ⟨3 ^ m, hpow3⟩
              exact hmod.of_dvd h3dvd
            have hzmod : z.val % 3 = c := by
              have hlt : z.val % 3 < 3 := Nat.mod_lt _ (by decide)
              rcases hv with rfl | rfl
              · dsimp only [c]; simp only [↓reduceIte]
                have : (3 * x.val + 1) % 3 = 1 := by omega
                have h2 : (2 ^ 1 * z.val) % 3 = (2 * (z.val % 3)) % 3 := by
                  rw [pow_one, Nat.mul_mod, show 2 % 3 = 2 by decide]
                omega
              · dsimp only [c]; simp only [show ¬ (2 : ℕ) = 1 by decide, ↓reduceIte]
                have : (3 * x.val + 1) % 3 = 1 := by omega
                have h4 : (2 ^ 2 * z.val) % 3 = (z.val % 3) % 3 := by
                  rw [show 2 ^ 2 = 4 by decide, Nat.mul_mod, show 4 % 3 = 1 by decide, one_mul]
                omega
            refine ⟨hzmod, ?_⟩
            rw [hrew_of hzmod] at hmod
            have hmod' : 3 * x.val ≡ 3 * (2 ^ v * (z.val / 3) + (2 ^ v * c - 1) / 3) [MOD 3 * 3 ^ m] := by
              have hcancel := Nat.ModEq.add_right_cancel' 1 hmod
              exact Nat.ModEq.of_dvd (by rw [hpow3]) hcancel
            exact Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0) hmod'
          · rintro ⟨hzmod, hxm⟩
            rw [hrew_of hzmod]
            exact Nat.ModEq.of_dvd (by rw [hpow3]) ((hxm.mul_left' 3).add_right 1)
        dsimp only [fib]
        by_cases hzc : z.val % 3 = c
        · have hsum_eq : ∑ x : ZMod (3 ^ (m + 1)), (if syrMod (m + 1) v x = z then syrMeasure (m + 1) x else 0) =
              ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ (m + 1)) => projThree m x = target),
                syrMeasure (m + 1) x := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun x _ => ?_
            simp only [hcond x, hzc, true_and]
          rw [hsum_eq, syrMeasure_proj_eq]
          dsimp only [c, target] at hzc ⊢
          simp only [hzc, ↓reduceIte]
        · have hzero : ∑ x : ZMod (3 ^ (m + 1)), (if syrMod (m + 1) v x = z then syrMeasure (m + 1) x else 0) = 0 := by
            refine Finset.sum_eq_zero fun x _ => ?_
            simp [hcond x, hzc]
          rw [hzero]
          dsimp only [c] at hzc
          simp only [hzc, ↓reduceIte]
      -- Expand `aBranch 3 m (aSyrDensity 3 m) z` (only 2 terms since `aOrder 3 = 2`!) and compare!
      have hbr_eq : aBranch 3 m (aSyrDensity 3 m) z =
          ((3 ^ (m + 1) : ℕ) : ℝ) * ((1 / 2 : ℝ) * fib 1 z + (1 / 4 : ℝ) * fib 2 z) := by
        unfold aBranch
        let e2 : Fin (aOrder 3) ≃ Fin 2 := finCongr aOrder_three
        rw [Fintype.sum_equiv e2 _ (fun j : Fin 2 =>
          if z.val % 3 = aResClass 3 (e2.symm j) then
            (3 : ℝ) * (2 : ℝ)⁻¹ ^ (j.val + 1) * aSyrDensity 3 m (aPreBranch 3 m (e2.symm j) z)
          else 0) (fun r => by
            have hsym : e2.symm (e2 r) = r := e2.symm_apply_apply r
            rw [hsym]; rfl)]
        rw [Fin.sum_univ_two]
        have he0 : e2.symm 0 = ⟨0, by rw [aOrder_three]; decide⟩ := Fin.ext rfl
        have he1 : e2.symm 1 = ⟨1, by rw [aOrder_three]; decide⟩ := Fin.ext rfl
        have hres0 : aResClass 3 (e2.symm 0) = 2 := by rw [he0]; exact aResClass_three_vals.1
        have hres1 : aResClass 3 (e2.symm 1) = 1 := by rw [he1]; exact aResClass_three_vals.2
        have hpre0 : aPreBranch 3 m (e2.symm 0) z =
            (((2 ^ 1 * (z.val / 3) + (2 ^ 1 * 2 - 1) / 3) : ℕ) : ZMod (3 ^ m)) := by
          unfold aPreBranch; rw [hres0, he0]
        have hpre1 : aPreBranch 3 m (e2.symm 1) z =
            (((2 ^ 2 * (z.val / 3) + (2 ^ 2 * 1 - 1) / 3) : ℕ) : ZMod (3 ^ m)) := by
          unfold aPreBranch; rw [hres1, he1]
        rw [hres0, hres1, hpre0, hpre1, hfib_eval 1 (Or.inl rfl), hfib_eval 2 (Or.inr rfl)]
        simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, show ¬ (2 : ℕ) = 1 by decide]
        have h3m1 : ((3 ^ (m + 1) : ℕ) : ℝ) = 3 * ((3 ^ m : ℕ) : ℝ) := by
          exact_mod_cast (pow_succ' 3 m)
        rw [h3m1]
        have h1_ih := ih (((2 ^ 1 * (z.val / 3) + (2 ^ 1 * 2 - 1) / 3) : ℕ) : ZMod (3 ^ m))
        have h2_ih := ih (((2 ^ 2 * (z.val / 3) + (2 ^ 2 * 1 - 1) / 3) : ℕ) : ZMod (3 ^ m))
        rw [h1_ih, h2_ih]
        split_ifs <;> field_simp [h3m_pos.ne'] <;> norm_num <;> ring
      dsimp only [g]
      rw [hbr_eq]; linarith [congrArg (((3 ^ (m + 1) : ℕ) : ℝ) * ·) hdiff_meas]
    -- Uniqueness of the fixed point `h(z) = (1/4) h(4 z) + b(z)` on `ZMod (3^(m+1))`:
    have ha_feq : ∀ z : ZMod (3 ^ (m + 1)),
        aSyrDensity 3 (m + 1) z = (1 / 4 : ℝ) * aSyrDensity 3 (m + 1) (4 * z) +
          aBranch 3 m (aSyrDensity 3 m) z := fun z => by
      have hf := aSyrStep_functional_eq (a := 3) (by decide) (by decide) m (aSyrDensity 3 m) z
      rw [aOrder_three] at hf
      simpa only [aSyrDensity, show (2 : ℝ)⁻¹ ^ 2 = (1 / 4 : ℝ) by norm_num,
        show (2 : ZMod (3 ^ (m + 1))) ^ 2 = 4 by norm_num] using hf
    let u : ZMod (3 ^ (m + 1)) → ℝ := fun z => g z - aSyrDensity 3 (m + 1) z
    have hu_eq : ∀ z, u z = (1 / 4 : ℝ) * u (4 * z) := fun z => by
      dsimp only [u]; linarith [hg_feq z, ha_feq z]
    obtain ⟨z₀, _, hz₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod (3 ^ (m + 1))))
      (fun z => |u z|) Finset.univ_nonempty
    have huz₀ : |u z₀| = 0 := by
      have h1 : |u z₀| = (1 / 4 : ℝ) * |u (4 * z₀)| := by
        rw [hu_eq z₀, abs_mul, abs_of_nonneg (by norm_num)]
      have h2 : |u (4 * z₀)| ≤ |u z₀| := hz₀_max (4 * z₀) (Finset.mem_univ _)
      have hnn : 0 ≤ |u z₀| := abs_nonneg _
      linarith
    have huy : u y = 0 := abs_eq_zero.mp (le_antisymm (by linarith [hz₀_max y (Finset.mem_univ _)]) (abs_nonneg _))
    have hgy : g y = aSyrDensity 3 (m + 1) y := sub_eq_zero.mp huy
    dsimp only [g] at hgy
    rw [eq_div_iff h3m1_pos.ne', mul_comm]; exact hgy

/-!
### Section 3.2 — Coupled `mod (3^d · m)` Syracuse Operator, Exact CRT Decoupling, Spectrum & Decay
-/

/-- Helper: `3^d * m` is nonzero whenever `Nat.Coprime m 6`. -/
theorem neZero_three_pow_mul {d m : ℕ} (hm : Nat.Coprime m 6) : NeZero (3 ^ d * m) := by
  have : NeZero m := neZero_of_coprime6 hm
  have h1 : 0 < 3 ^ d := Nat.pow_pos (by decide)
  have h2 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  exact ⟨(Nat.mul_pos h1 h2).ne'⟩

/-- Coprimality `Nat.Coprime (3^d) m` from `Nat.Coprime m 6`. -/
theorem coprime_three_pow_of_coprime6 {d m : ℕ} (hm : Nat.Coprime m 6) : Nat.Coprime (3 ^ d) m :=
  ((Nat.Coprime.coprime_dvd_right (by decide : 3 ∣ 6) hm).symm).pow_left d

/-- Canonical CRT ring bijection `ZMod (3^d * m) ≃ ZMod (3^d) × ZMod m` (`Nat.Coprime m 6`). -/
def crtZModEquiv {d m : ℕ} (hm : Nat.Coprime m 6) :
    ZMod (3 ^ d * m) ≃ ZMod (3 ^ d) × ZMod m where
  toFun x := (ZMod.castHom (dvd_mul_right (3 ^ d) m) (ZMod (3 ^ d)) x,
              ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) x)
  invFun p := ((Nat.chineseRemainder (coprime_three_pow_of_coprime6 (d := d) hm) p.1.val p.2.val).val : ZMod (3 ^ d * m))
  left_inv x := by
    have : NeZero (3 ^ d * m) := neZero_three_pow_mul hm
    have : NeZero m := neZero_of_coprime6 hm
    let p1 : ZMod (3 ^ d) := ZMod.castHom (dvd_mul_right (3 ^ d) m) (ZMod (3 ^ d)) x
    let p2 : ZMod m := ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) x
    let k := Nat.chineseRemainder (coprime_three_pow_of_coprime6 (d := d) hm) p1.val p2.val
    have h1 : k.val ≡ x.val [MOD 3 ^ d] := by
      have hp1 : p1 = (x.val : ZMod (3 ^ d)) := by
        dsimp only [p1]; conv_lhs => rw [← ZMod.natCast_zmod_val x]
        exact map_natCast _ x.val
      have hmod1 : p1.val ≡ x.val [MOD 3 ^ d] := by
        rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, hp1]
      exact k.2.1.trans hmod1
    have h2 : k.val ≡ x.val [MOD m] := by
      have hp2 : p2 = (x.val : ZMod m) := by
        dsimp only [p2]; conv_lhs => rw [← ZMod.natCast_zmod_val x]
        exact map_natCast _ x.val
      have hmod2 : p2.val ≡ x.val [MOD m] := by
        rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, hp2]
      exact k.2.2.trans hmod2
    have hmul : k.val ≡ x.val [MOD 3 ^ d * m] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (coprime_three_pow_of_coprime6 (d := d) hm)).mp ⟨h1, h2⟩
    have hcast : (k.val : ZMod (3 ^ d * m)) = (x.val : ZMod (3 ^ d * m)) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmul
    simpa only [ZMod.natCast_zmod_val] using hcast
  right_inv p := by
    have : NeZero m := neZero_of_coprime6 hm
    let k := Nat.chineseRemainder (coprime_three_pow_of_coprime6 (d := d) hm) p.1.val p.2.val
    dsimp only
    apply Prod.ext
    · change ZMod.castHom (dvd_mul_right (3 ^ d) m) (ZMod (3 ^ d)) (k.val : ZMod (3 ^ d * m)) = p.1
      rw [map_natCast]
      exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr k.2.1).trans (ZMod.natCast_zmod_val p.1)
    · change ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) (k.val : ZMod (3 ^ d * m)) = p.2
      rw [map_natCast]
      exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr k.2.2).trans (ZMod.natCast_zmod_val p.2)

private theorem crtZModEquiv_fst {d m : ℕ} (hm : Nat.Coprime m 6) (x : ZMod (3 ^ d * m)) :
    (crtZModEquiv hm x).1 = ZMod.castHom (dvd_mul_right (3 ^ d) m) (ZMod (3 ^ d)) x := rfl

private theorem crtZModEquiv_snd {d m : ℕ} (hm : Nat.Coprime m 6) (x : ZMod (3 ^ d * m)) :
    (crtZModEquiv hm x).2 = ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) x := rfl

private theorem crtZModEquiv_symm_fst {d m : ℕ} (hm : Nat.Coprime m 6)
    (x₁ : ZMod (3 ^ d)) (x₂ : ZMod m) :
    ZMod.castHom (dvd_mul_right (3 ^ d) m) (ZMod (3 ^ d)) ((crtZModEquiv hm).symm (x₁, x₂)) = x₁ :=
  congrArg Prod.fst ((crtZModEquiv hm).apply_symm_apply (x₁, x₂))

private theorem crtZModEquiv_symm_snd {d m : ℕ} (hm : Nat.Coprime m 6)
    (x₁ : ZMod (3 ^ d)) (x₂ : ZMod m) :
    ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) ((crtZModEquiv hm).symm (x₁, x₂)) = x₂ :=
  congrArg Prod.snd ((crtZModEquiv hm).apply_symm_apply (x₁, x₂))

/-- Exact coupled Syracuse period `P_{3^d m} := orderOf (2 : ZMod (3^d * m))`. -/
noncomputable def coupledPeriod (d m : ℕ) : ℕ :=
  orderOf (2 : ZMod (3 ^ d * m))

/-- Coupled Syracuse branch map `x ↦ 2^(-v) (3 x + 1)` on `ZMod (3^d * m)`. -/
noncomputable def coupledSyrBranch (d m v : ℕ) (x : ZMod (3 ^ d * m)) : ZMod (3 ^ d * m) :=
  (2 : ZMod (3 ^ d * m))⁻¹ ^ v * (3 * x + 1)

/-- Coupled Syracuse Markov operator `P_{3^d m}` on real functions `ZMod (3^d * m) → ℝ`. -/
noncomputable def coupledSyrOp (d m : ℕ) (f : ZMod (3 ^ d * m) → ℝ) (x : ZMod (3 ^ d * m)) : ℝ :=
  (1 - (2 : ℝ)⁻¹ ^ coupledPeriod d m)⁻¹ *
    ∑ r : Fin (coupledPeriod d m), (2 : ℝ)⁻¹ ^ (r.val + 1) * f (coupledSyrBranch d m (r.val + 1) x)

/-- Complex coupled Syracuse Markov operator `P_{3^d m}` on `ZMod (3^d * m) → ℂ`. -/
noncomputable def coupledSyrOpC (d m : ℕ) (f : ZMod (3 ^ d * m) → ℂ) (x : ZMod (3 ^ d * m)) : ℂ :=
  (((1 - (2 : ℝ)⁻¹ ^ coupledPeriod d m)⁻¹ : ℝ) : ℂ) *
    ∑ r : Fin (coupledPeriod d m), (((2 : ℝ)⁻¹ ^ (r.val + 1) : ℝ) : ℂ) *
      f (coupledSyrBranch d m (r.val + 1) x)

/-- Complex `mod m` Syracuse Markov operator `K_m` on `ZMod m → ℂ`. -/
noncomputable def syrOpC (m : ℕ) (g : ZMod m → ℂ) (x : ZMod m) : ℂ :=
  (((1 - (2 : ℝ)⁻¹ ^ syrOrder m)⁻¹ : ℝ) : ℂ) *
    ∑ r : Fin (syrOrder m), (((2 : ℝ)⁻¹ ^ (r.val + 1) : ℝ) : ℂ) *
      g ((2 : ZMod m)⁻¹ ^ (r.val + 1) * (3 * x + 1))

/-- Iterates of `coupledSyrOp` and `coupledSyrOpC`. -/
noncomputable def coupledSyrOpIter (d m : ℕ) : ℕ → (ZMod (3 ^ d * m) → ℝ) → (ZMod (3 ^ d * m) → ℝ)
  | 0, f => f
  | k + 1, f => coupledSyrOp d m (coupledSyrOpIter d m k f)

noncomputable def coupledSyrOpCIter (d m : ℕ) : ℕ → (ZMod (3 ^ d * m) → ℂ) → (ZMod (3 ^ d * m) → ℂ)
  | 0, f => f
  | k + 1, f => coupledSyrOpC d m (coupledSyrOpCIter d m k f)

/-- Exact `t`-step transition kernel `K_{3^d m}(t, x, y)` on `ZMod (3^d * m)`. -/
noncomputable def coupledSyrKernel (d m : ℕ) :
    ℕ → ZMod (3 ^ d * m) → ZMod (3 ^ d * m) → ℝ
  | 0, x, y => if x = y then 1 else 0
  | k + 1, x, y =>
      (1 - (2 : ℝ)⁻¹ ^ coupledPeriod d m)⁻¹ *
        ∑ r : Fin (coupledPeriod d m),
          (2 : ℝ)⁻¹ ^ (r.val + 1) * coupledSyrKernel d m k (coupledSyrBranch d m (r.val + 1) x) y

/-- Pushforward (adjoint) coupled operator `P_{3^d m}^*` on probability vectors `ZMod (3^d * m) → ℝ`. -/
noncomputable def coupledSyrAdj (d m : ℕ) [NeZero (3 ^ d * m)]
    (μ : ZMod (3 ^ d * m) → ℝ) (y : ZMod (3 ^ d * m)) : ℝ :=
  ∑ x : ZMod (3 ^ d * m), coupledSyrKernel d m 1 x y * μ x

/-- `t`-step pushforward `(P_{3^d m}^*)^t μ`. -/
noncomputable def coupledSyrAdjIter (d m : ℕ) [NeZero (3 ^ d * m)] :
    ℕ → (ZMod (3 ^ d * m) → ℝ) → (ZMod (3 ^ d * m) → ℝ)
  | 0, μ => μ
  | k + 1, μ => coupledSyrAdj d m (coupledSyrAdjIter d m k μ)

/-- Exact product stationary measure `π_{3^d, m}(x) := syrMeasure d (π_{3^d} x) / m` on `ZMod (3^d * m)`. -/
noncomputable def piProd (d m : ℕ) (x : ZMod (3 ^ d * m)) : ℝ :=
  syrMeasure d (ZMod.castHom (dvd_mul_right (3 ^ d) m) (ZMod (3 ^ d)) x) / (m : ℝ)

/-- Exact `ZMod m`-marginal of any distribution `μ` on `ZMod (3^d * m)`. -/
noncomputable def marginalM (d m : ℕ) [NeZero (3 ^ d * m)]
    (μ : ZMod (3 ^ d * m) → ℝ) (z : ZMod m) : ℝ :=
  ∑ x ∈ (Finset.univ : Finset (ZMod (3 ^ d * m))).filter
    (fun x => ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) x = z), μ x

/-- Core unit & period properties of `2` in `ZMod (3^d * m)` (`Nat.Coprime m 6`). -/
theorem coupledPeriod_pos (d : ℕ) {m : ℕ} (hm : Nat.Coprime m 6) : 0 < coupledPeriod d m := by
  have : NeZero (3 ^ d * m) := neZero_three_pow_mul hm
  have h2m : Nat.Coprime 2 m := (Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ 6) hm).symm
  have h23 : Nat.Coprime 2 (3 ^ d) := Nat.Coprime.pow_right d (by decide)
  have hu : IsUnit (2 : ZMod (3 ^ d * m)) :=
    (ZMod.isUnit_iff_coprime 2 (3 ^ d * m)).mpr (h23.mul_right h2m)
  unfold coupledPeriod
  exact orderOf_pos_iff.mpr hu.isOfFinOrder

theorem two_pow_coupledPeriod_mul_eq_one (d : ℕ) {m : ℕ} (hm : Nat.Coprime m 6) :
    (2 : ZMod (3 ^ d * m)) ^ (syrPeriod d * syrOrder m) = 1 := by
  have : NeZero (3 ^ d * m) := neZero_three_pow_mul hm
  have : NeZero m := neZero_of_coprime6 hm
  apply (crtZModEquiv hm).injective
  apply Prod.ext
  · rw [crtZModEquiv_fst, crtZModEquiv_fst, map_pow, map_ofNat, map_one, pow_mul, two_pow_syrPeriod_eq_one, one_pow]
  · rw [crtZModEquiv_snd, crtZModEquiv_snd, map_pow, map_ofNat, map_one, mul_comm, pow_mul]
    unfold syrOrder; rw [pow_orderOf_eq_one, one_pow]

theorem coupledPeriod_dvd_prod (d : ℕ) {m : ℕ} (hm : Nat.Coprime m 6) :
    coupledPeriod d m ∣ syrPeriod d * syrOrder m :=
  orderOf_dvd_of_pow_eq_one (two_pow_coupledPeriod_mul_eq_one d hm)

/-- Exact CRT projection of `coupledSyrBranch d m v x` onto BOTH `ZMod (3^d)` AND `ZMod m`! -/
theorem coupledSyrBranch_proj {d m : ℕ} (hm : Nat.Coprime m 6) (v : ℕ) (x : ZMod (3 ^ d * m)) :
    ZMod.castHom (dvd_mul_right (3 ^ d) m) (ZMod (3 ^ d)) (coupledSyrBranch d m v x) =
      syrMod d v (ZMod.castHom (dvd_mul_right (3 ^ d) m) (ZMod (3 ^ d)) x) ∧
    ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) (coupledSyrBranch d m v x) =
      (2 : ZMod m)⁻¹ ^ v * (3 * ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) x + 1) := by
  have : NeZero (3 ^ d * m) := neZero_three_pow_mul hm
  have : NeZero m := neZero_of_coprime6 hm
  have h2m : Nat.Coprime 2 m := (Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ 6) hm).symm
  have h23 : Nat.Coprime 2 (3 ^ d) := Nat.Coprime.pow_right d (by decide)
  have huN : IsUnit (2 : ZMod (3 ^ d * m)) := (ZMod.isUnit_iff_coprime 2 (3 ^ d * m)).mpr (h23.mul_right h2m)
  have hum : IsUnit (2 : ZMod m) := (ZMod.isUnit_iff_coprime 2 m).mpr h2m
  have h2invN : (2 : ZMod (3 ^ d * m)) * (2 : ZMod (3 ^ d * m))⁻¹ = 1 := ZMod.mul_inv_of_unit 2 huN
  let c3 : ZMod (3 ^ d) := ZMod.castHom (dvd_mul_right (3 ^ d) m) (ZMod (3 ^ d)) (2 : ZMod (3 ^ d * m))⁻¹
  have hcast_inv3 : c3 = inv2ModThreePow d := by
    have hmul : (2 : ZMod (3 ^ d)) * c3 = 1 := by
      have := congrArg (ZMod.castHom (dvd_mul_right (3 ^ d) m) (ZMod (3 ^ d))) h2invN
      simpa only [map_mul, map_ofNat, map_one] using this
    calc c3 = (inv2ModThreePow d * (2 : ZMod (3 ^ d))) * c3 := by
          rw [mul_comm (inv2ModThreePow d), two_mul_inv2ModThreePow, one_mul]
      _ = inv2ModThreePow d * ((2 : ZMod (3 ^ d)) * c3) := by ring
      _ = inv2ModThreePow d := by rw [hmul, mul_one]
  let cm : ZMod m := ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) (2 : ZMod (3 ^ d * m))⁻¹
  have hcast_invm : cm = (2 : ZMod m)⁻¹ := by
    have hmul : (2 : ZMod m) * cm = 1 := by
      have := congrArg (ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m)) h2invN
      simpa only [map_mul, map_ofNat, map_one] using this
    have hm2 : (2 : ZMod m)⁻¹ * (2 : ZMod m) = 1 := by rw [mul_comm]; exact ZMod.mul_inv_of_unit 2 hum
    calc cm = ((2 : ZMod m)⁻¹ * (2 : ZMod m)) * cm := by rw [hm2, one_mul]
      _ = (2 : ZMod m)⁻¹ * ((2 : ZMod m) * cm) := by ring
      _ = (2 : ZMod m)⁻¹ := by rw [hmul, mul_one]
  constructor
  · unfold coupledSyrBranch syrMod
    simp only [map_mul, map_pow, map_add, map_ofNat, map_one]; exact congrArg (fun t => t ^ v * _) hcast_inv3
  · unfold coupledSyrBranch
    simp only [map_mul, map_pow, map_add, map_ofNat, map_one]; exact congrArg (fun t => t ^ v * _) hcast_invm

/-- Basic Markov kernel properties: nonnegativity, row sum `= 1`, Chapman–Kolmogorov `k₁ + k₂`,
and exact representations of `coupledSyrOpIter` and `coupledSyrAdjIter`. -/
theorem coupledSyrKernel_nonneg {d m : ℕ} (hm : Nat.Coprime m 6) (k : ℕ) (x y : ZMod (3 ^ d * m)) :
    0 ≤ coupledSyrKernel d m k x y := by
  have hP := coupledPeriod_pos d hm
  have h1m : 0 < 1 - (2 : ℝ)⁻¹ ^ coupledPeriod d m := by
    have : (2 : ℝ)⁻¹ ^ coupledPeriod d m < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hP.ne'
    linarith
  induction k generalizing x with
  | zero => unfold coupledSyrKernel; split_ifs <;> norm_num
  | succ k ih =>
    unfold coupledSyrKernel
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ => mul_nonneg (by positivity) (ih _))

theorem sum_coupledSyrKernel {d m : ℕ} (hm : Nat.Coprime m 6) [NeZero (3 ^ d * m)]
    (k : ℕ) (x : ZMod (3 ^ d * m)) :
    ∑ y : ZMod (3 ^ d * m), coupledSyrKernel d m k x y = 1 := by
  have hP := coupledPeriod_pos d hm
  induction k generalizing x with
  | zero => simp [coupledSyrKernel]
  | succ k ih =>
    unfold coupledSyrKernel
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ r : Fin (coupledPeriod d m),
        ∑ y : ZMod (3 ^ d * m), (2 : ℝ)⁻¹ ^ (r.val + 1) *
          coupledSyrKernel d m k (coupledSyrBranch d m (r.val + 1) x) y = (2 : ℝ)⁻¹ ^ (r.val + 1) := by
      intro r; rw [← Finset.mul_sum, ih, mul_one]
    simp_rw [hinner]
    calc (1 - (2 : ℝ)⁻¹ ^ coupledPeriod d m)⁻¹ *
            ∑ r : Fin (coupledPeriod d m), (2 : ℝ)⁻¹ ^ (r.val + 1)
        = ∑ r : Fin (coupledPeriod d m), geomWeight (coupledPeriod d m) r := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => (geomWeight_eq_inv_two_pow hP r).symm
      _ = 1 := sum_geomWeight hP

theorem coupledSyrKernel_add {d m : ℕ} (_hm : Nat.Coprime m 6) [NeZero (3 ^ d * m)]
    (k₁ k₂ : ℕ) (x z : ZMod (3 ^ d * m)) :
    coupledSyrKernel d m (k₁ + k₂) x z =
      ∑ y : ZMod (3 ^ d * m), coupledSyrKernel d m k₁ x y * coupledSyrKernel d m k₂ y z := by
  induction k₁ generalizing x with
  | zero => simp [coupledSyrKernel]
  | succ k₁ ih =>
    rw [Nat.succ_add]
    change (1 - (2 : ℝ)⁻¹ ^ coupledPeriod d m)⁻¹ *
        ∑ r : Fin (coupledPeriod d m), (2 : ℝ)⁻¹ ^ (r.val + 1) *
          coupledSyrKernel d m (k₁ + k₂) (coupledSyrBranch d m (r.val + 1) x) z = _
    simp_rw [ih]
    calc (1 - (2 : ℝ)⁻¹ ^ coupledPeriod d m)⁻¹ *
          ∑ r : Fin (coupledPeriod d m), (2 : ℝ)⁻¹ ^ (r.val + 1) *
            ∑ y : ZMod (3 ^ d * m), coupledSyrKernel d m k₁ (coupledSyrBranch d m (r.val + 1) x) y *
              coupledSyrKernel d m k₂ y z
        = ∑ y : ZMod (3 ^ d * m),
            ((1 - (2 : ℝ)⁻¹ ^ coupledPeriod d m)⁻¹ *
              ∑ r : Fin (coupledPeriod d m), (2 : ℝ)⁻¹ ^ (r.val + 1) *
                coupledSyrKernel d m k₁ (coupledSyrBranch d m (r.val + 1) x) y) *
              coupledSyrKernel d m k₂ y z := by
          rw [Finset.mul_sum]
          have h1 : ∀ r : Fin (coupledPeriod d m),
              (1 - (2 : ℝ)⁻¹ ^ coupledPeriod d m)⁻¹ * ((2 : ℝ)⁻¹ ^ (r.val + 1) *
                ∑ y : ZMod (3 ^ d * m), coupledSyrKernel d m k₁ (coupledSyrBranch d m (r.val + 1) x) y *
                  coupledSyrKernel d m k₂ y z) =
              ∑ y : ZMod (3 ^ d * m), ((1 - (2 : ℝ)⁻¹ ^ coupledPeriod d m)⁻¹ *
                ((2 : ℝ)⁻¹ ^ (r.val + 1) * coupledSyrKernel d m k₁ (coupledSyrBranch d m (r.val + 1) x) y)) *
                coupledSyrKernel d m k₂ y z := by
            intro r; rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
          simp_rw [h1]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = _ := rfl

theorem coupledSyrAdjIter_eq_sum_kernel {d m : ℕ} (hm : Nat.Coprime m 6) [NeZero (3 ^ d * m)]
    (k : ℕ) (μ : ZMod (3 ^ d * m) → ℝ) (y : ZMod (3 ^ d * m)) :
    coupledSyrAdjIter d m k μ y = ∑ x : ZMod (3 ^ d * m), coupledSyrKernel d m k x y * μ x := by
  induction k generalizing y with
  | zero => simp [coupledSyrAdjIter, coupledSyrKernel]
  | succ k ih =>
    unfold coupledSyrAdjIter coupledSyrAdj
    simp_rw [ih]
    calc ∑ z : ZMod (3 ^ d * m), coupledSyrKernel d m 1 z y *
            ∑ x : ZMod (3 ^ d * m), coupledSyrKernel d m k x z * μ x
        = ∑ x : ZMod (3 ^ d * m),
            (∑ z : ZMod (3 ^ d * m), coupledSyrKernel d m k x z * coupledSyrKernel d m 1 z y) * μ x := by
          have h1 : ∀ z, coupledSyrKernel d m 1 z y * ∑ x, coupledSyrKernel d m k x z * μ x =
              ∑ x, (coupledSyrKernel d m k x z * coupledSyrKernel d m 1 z y) * μ x := fun z => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
          simp_rw [h1]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ x : ZMod (3 ^ d * m), coupledSyrKernel d m (k + 1) x y * μ x := by
          refine Finset.sum_congr rfl fun x _ => ?_; rw [← coupledSyrKernel_add hm k 1 x y]

theorem coupledSyrOpCIter_eq_sum_kernel {d m : ℕ} (_hm : Nat.Coprime m 6) [NeZero (3 ^ d * m)]
    (k : ℕ) (f : ZMod (3 ^ d * m) → ℂ) (x : ZMod (3 ^ d * m)) :
    coupledSyrOpCIter d m k f x =
      ∑ y : ZMod (3 ^ d * m), (coupledSyrKernel d m k x y : ℂ) * f y := by
  induction k generalizing x with
  | zero =>
    simp only [coupledSyrOpCIter, coupledSyrKernel, apply_ite Complex.ofReal, Complex.ofReal_one,
      Complex.ofReal_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  | succ k ih =>
    unfold coupledSyrOpCIter coupledSyrOpC coupledSyrKernel
    simp_rw [ih]
    rw [Finset.mul_sum]
    have h1 : ∀ r : Fin (coupledPeriod d m),
        (((1 - (2 : ℝ)⁻¹ ^ coupledPeriod d m)⁻¹ : ℝ) : ℂ) *
          ((((2 : ℝ)⁻¹ ^ (r.val + 1) : ℝ) : ℂ) *
            ∑ y : ZMod (3 ^ d * m), (coupledSyrKernel d m k (coupledSyrBranch d m (r.val + 1) x) y : ℂ) * f y) =
        ∑ y : ZMod (3 ^ d * m),
          (((1 - (2 : ℝ)⁻¹ ^ coupledPeriod d m)⁻¹ : ℝ) : ℂ) *
            ((((2 : ℝ)⁻¹ ^ (r.val + 1) : ℝ) : ℂ) *
              (coupledSyrKernel d m k (coupledSyrBranch d m (r.val + 1) x) y : ℂ)) * f y := by
      intro r; rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    simp only [Complex.ofReal_mul, Complex.ofReal_sum]

/-- **KEY CRT FACTORIZATION LEMMA 1 (`coupledSyrKernel d m k` depends ONLY on `π_m x` when `k ≥ d`)**:
For EVERY `k ≥ d` and ANY two states `x, x' ∈ ZMod (3^d * m)` with the SAME `ZMod m` projection
(`π_m x = π_m x'`), `coupledSyrKernel d m k x y = coupledSyrKernel d m k x' y` IDENTICALLY! -/
theorem coupledSyrKernel_indep_three_pow {d m : ℕ} (hm : Nat.Coprime m 6)
    (k : ℕ) (hk : d ≤ k) {x x' : ZMod (3 ^ d * m)}
    (hxm : ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) x =
           ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) x')
    (y : ZMod (3 ^ d * m)) :
    coupledSyrKernel d m k x y = coupledSyrKernel d m k x' y := by
  -- Prove stronger inductive statement: if `x - x'` is divisible by `3^j` in `ZMod (3^d)` (i.e. `3^(d - j) * (π_{3^d} x - π_{3^d} x') = 0`), then `k ≥ d - j` suffices!
  suffices hgen : ∀ (j : ℕ) (a b : ZMod (3 ^ d * m)),
      (3 : ZMod (3 ^ d)) ^ j *
        (ZMod.castHom (dvd_mul_right (3 ^ d) m) (ZMod (3 ^ d)) a -
         ZMod.castHom (dvd_mul_right (3 ^ d) m) (ZMod (3 ^ d)) b) = 0 →
      ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) a =
        ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) b →
      coupledSyrKernel d m j a y = coupledSyrKernel d m j b y by
    refine hgen k x x' ?_ hxm
    have h3k : (3 : ZMod (3 ^ d)) ^ k = 0 := by
      have hdvd : 3 ^ d ∣ 3 ^ k := Nat.pow_dvd_pow 3 hk
      have := (ZMod.natCast_eq_zero_iff (3 ^ k) (3 ^ d)).mpr hdvd
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using this
    rw [h3k, zero_mul]
  intro j; induction j with
  | zero =>
    intro a b h3 habm
    rw [pow_zero, one_mul, sub_eq_zero] at h3
    have hab : a = b := (crtZModEquiv hm).injective (Prod.ext (by rw [crtZModEquiv_fst, crtZModEquiv_fst]; exact h3)
      (by rw [crtZModEquiv_snd, crtZModEquiv_snd]; exact habm))
    rw [hab]
  | succ j ih =>
    intro a b h3 habm
    unfold coupledSyrKernel
    congr 1; refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    refine ih _ _ ?_ ?_
    · rw [(coupledSyrBranch_proj hm (r.val + 1) a).1, (coupledSyrBranch_proj hm (r.val + 1) b).1]
      unfold syrMod
      have hfactor : (3 : ZMod (3 ^ d)) ^ j *
          (inv2ModThreePow d ^ (r.val + 1) * (3 * ZMod.castHom (dvd_mul_right (3 ^ d) m) (ZMod (3 ^ d)) a + 1) -
           inv2ModThreePow d ^ (r.val + 1) * (3 * ZMod.castHom (dvd_mul_right (3 ^ d) m) (ZMod (3 ^ d)) b + 1)) =
          inv2ModThreePow d ^ (r.val + 1) *
            ((3 : ZMod (3 ^ d)) ^ (j + 1) *
              (ZMod.castHom (dvd_mul_right (3 ^ d) m) (ZMod (3 ^ d)) a -
               ZMod.castHom (dvd_mul_right (3 ^ d) m) (ZMod (3 ^ d)) b)) := by
        rw [pow_succ]; ring
      rw [hfactor, h3, mul_zero]
    · rw [(coupledSyrBranch_proj hm (r.val + 1) a).2, (coupledSyrBranch_proj hm (r.val + 1) b).2, habm]

/-- **KEY CRT FACTORIZATION LEMMA 2 (`ZMod m` Marginal Intertwining)**:
For EVERY distribution `μ : ZMod (3^d * m) → ℝ` and EVERY `k : ℕ`, the `ZMod m`-marginal of
`coupledSyrAdjIter d m k μ` equals `syrAdjIter m k (marginalM d m μ)` IDENTICALLY! -/
theorem marginalM_coupledSyrAdj {d m : ℕ} (hm : Nat.Coprime m 6) [NeZero (3 ^ d * m)] [NeZero m]
    (μ : ZMod (3 ^ d * m) → ℝ) (z : ZMod m) :
    marginalM d m (coupledSyrAdj d m μ) z = syrAdj m (marginalM d m μ) z := by
  have hP := coupledPeriod_pos d hm
  have hQm := syrOrder_pos hm
  have h3m : Nat.Coprime 3 m := (Nat.Coprime.coprime_dvd_right (by decide : 3 ∣ 6) hm).symm
  have h2m : Nat.Coprime 2 m := (Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ 6) hm).symm
  have hu3 : IsUnit (3 : ZMod m) := (ZMod.isUnit_iff_coprime 3 m).mpr h3m
  have hu2 : IsUnit (2 : ZMod m) := (ZMod.isUnit_iff_coprime 2 m).mpr h2m
  have h3inv : (3 : ZMod m) * (3 : ZMod m)⁻¹ = 1 := ZMod.mul_inv_of_unit 3 hu3
  have h2inv : (2 : ZMod m) * (2 : ZMod m)⁻¹ = 1 := ZMod.mul_inv_of_unit 2 hu2
  -- Step 1: Express `marginalM d m (coupledSyrAdj d m μ) z` as a `coupledPeriod`-geometric average over `x`:
  unfold marginalM coupledSyrAdj
  rw [Finset.sum_comm]
  have hinner : ∀ x : ZMod (3 ^ d * m),
      ∑ y ∈ (Finset.univ : Finset (ZMod (3 ^ d * m))).filter
          (fun y => ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) y = z),
        coupledSyrKernel d m 1 x y * μ x =
      ((1 - (2 : ℝ)⁻¹ ^ coupledPeriod d m)⁻¹ *
        ∑ r : Fin (coupledPeriod d m), (2 : ℝ)⁻¹ ^ (r.val + 1) *
          if (2 : ZMod m)⁻¹ ^ (r.val + 1) * (3 * ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) x + 1) = z
          then (1 : ℝ) else 0) * μ x := by
    intro x
    rw [← Finset.sum_mul]; congr 1
    unfold coupledSyrKernel
    simp only [coupledSyrKernel]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1; refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, (coupledSyrBranch_proj hm (r.val + 1) x).2]
  simp_rw [hinner]
  -- Step 2: Collapse `coupledPeriod d m` → `syrPeriod d * syrOrder m` → `syrOrder m`!
  obtain ⟨q₁, hq₁⟩ := coupledPeriod_dvd_prod d hm
  have hq₁_pos : 0 < q₁ := by
    have hprod : 0 < syrPeriod d * syrOrder m := Nat.mul_pos (by unfold syrPeriod; positivity) hQm
    by_contra h0; have h0' : q₁ = 0 := by omega
    rw [h0', mul_zero] at hq₁; omega
  have hsp_pos : 0 < syrPeriod d := by unfold syrPeriod; positivity
  have hcol : ∀ w : ZMod m,
      (1 - (2 : ℝ)⁻¹ ^ coupledPeriod d m)⁻¹ *
        ∑ r : Fin (coupledPeriod d m), (2 : ℝ)⁻¹ ^ (r.val + 1) *
          (if (2 : ZMod m)⁻¹ ^ (r.val + 1) * (3 * w + 1) = z then (1 : ℝ) else 0) =
      (1 - (2 : ℝ)⁻¹ ^ syrOrder m)⁻¹ *
        ∑ r : Fin (syrOrder m), (2 : ℝ)⁻¹ ^ (r.val + 1) *
          (if (2 : ZMod m)⁻¹ ^ (r.val + 1) * (3 * w + 1) = z then (1 : ℝ) else 0) := by
    intro w
    have hper_m : ∀ v : ℕ, (if (2 : ZMod m)⁻¹ ^ (v + syrOrder m) * (3 * w + 1) = z then (1 : ℝ) else 0) =
        (if (2 : ZMod m)⁻¹ ^ v * (3 * w + 1) = z then (1 : ℝ) else 0) := by
      intro v
      have h2inv_ord : (2 : ZMod m)⁻¹ ^ syrOrder m = 1 := by
        have h1 : (2 : ZMod m) ^ syrOrder m * (2 : ZMod m)⁻¹ ^ syrOrder m = 1 := by
          rw [← mul_pow, h2inv, one_pow]
        unfold syrOrder at h1 ⊢; rwa [pow_orderOf_eq_one, one_mul] at h1
      rw [pow_add, h2inv_ord, mul_one]
    have hper_P : ∀ v : ℕ, (if (2 : ZMod m)⁻¹ ^ (v + coupledPeriod d m) * (3 * w + 1) = z then (1 : ℝ) else 0) =
        (if (2 : ZMod m)⁻¹ ^ v * (3 * w + 1) = z then (1 : ℝ) else 0) := by
      intro v
      have h2powP : (2 : ZMod m) ^ coupledPeriod d m = 1 := by
        have hN : (2 : ZMod (3 ^ d * m)) ^ coupledPeriod d m = 1 := pow_orderOf_eq_one _
        have := congrArg (ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m)) hN
        simpa only [map_pow, map_ofNat, map_one] using this
      have h2invP : (2 : ZMod m)⁻¹ ^ coupledPeriod d m = 1 := by
        have h1 : (2 : ZMod m) ^ coupledPeriod d m * (2 : ZMod m)⁻¹ ^ coupledPeriod d m = 1 := by
          rw [← mul_pow, h2inv, one_pow]
        rwa [h2powP, one_mul] at h1
      rw [pow_add, h2invP, mul_one]
    let indW : ℕ → ℝ := fun v => if (2 : ZMod m)⁻¹ ^ v * (3 * w + 1) = z then (1 : ℝ) else 0
    calc _ = (1 - (2 : ℝ)⁻¹ ^ (coupledPeriod d m * q₁))⁻¹ *
              ∑ r : Fin (coupledPeriod d m * q₁), (2 : ℝ)⁻¹ ^ (r.val + 1) * indW (r.val + 1) :=
            (geomAvg_period_collapse_real hP hq₁_pos indW hper_P).symm
      _ = (1 - (2 : ℝ)⁻¹ ^ (syrOrder m * syrPeriod d))⁻¹ *
            ∑ r : Fin (syrOrder m * syrPeriod d), (2 : ℝ)⁻¹ ^ (r.val + 1) * indW (r.val + 1) :=
            geomAvg_congr_real (by rw [← hq₁, mul_comm]) indW
      _ = _ := geomAvg_period_collapse_real hQm hsp_pos indW hper_m
  simp_rw [hcol]
  -- Step 3: Invert `(2⁻¹)^(r+1) * (3 * w + 1) = z ↔ w = 3⁻¹ * (2^(r+1) * z - 1)` and match `syrAdj`!
  unfold syrAdj geomAvgAdj affineAdj
  dsimp only
  rw [Finset.mul_sum]
  have hswap : ∑ x : ZMod (3 ^ d * m),
      ((1 - (2 : ℝ)⁻¹ ^ syrOrder m)⁻¹ *
        ∑ r : Fin (syrOrder m), (2 : ℝ)⁻¹ ^ (r.val + 1) *
          (if (2 : ZMod m)⁻¹ ^ (r.val + 1) * (3 * ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) x + 1) = z
           then (1 : ℝ) else 0)) * μ x =
      ∑ r : Fin (syrOrder m),
        (1 - (2 : ℝ)⁻¹ ^ syrOrder m)⁻¹ * ((2 : ℝ)⁻¹ ^ (r.val + 1) *
          ∑ x : ZMod (3 ^ d * m),
            if ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) x = (3 : ZMod m)⁻¹ * ((2 : ZMod m) ^ (r.val + 1) * z - 1)
            then μ x else 0) := by
    have hpt : ∀ x : ZMod (3 ^ d * m),
        ((1 - (2 : ℝ)⁻¹ ^ syrOrder m)⁻¹ *
          ∑ r : Fin (syrOrder m), (2 : ℝ)⁻¹ ^ (r.val + 1) *
            (if (2 : ZMod m)⁻¹ ^ (r.val + 1) * (3 * ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) x + 1) = z
             then (1 : ℝ) else 0)) * μ x =
        ∑ r : Fin (syrOrder m),
          (1 - (2 : ℝ)⁻¹ ^ syrOrder m)⁻¹ * ((2 : ℝ)⁻¹ ^ (r.val + 1) *
            (if ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) x = (3 : ZMod m)⁻¹ * ((2 : ZMod m) ^ (r.val + 1) * z - 1)
             then μ x else 0)) := by
      intro x; rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hiff : (2 : ZMod m)⁻¹ ^ (r.val + 1) * (3 * ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) x + 1) = z ↔
          ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) x = (3 : ZMod m)⁻¹ * ((2 : ZMod m) ^ (r.val + 1) * z - 1) := by
        have h2p : (2 : ZMod m) ^ (r.val + 1) * (2 : ZMod m)⁻¹ ^ (r.val + 1) = 1 := by
          rw [← mul_pow, h2inv, one_pow]
        constructor
        · intro h
          have h1 : 3 * ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) x + 1 = (2 : ZMod m) ^ (r.val + 1) * z := by
            calc _ = ((2 : ZMod m) ^ (r.val + 1) * (2 : ZMod m)⁻¹ ^ (r.val + 1)) *
                      (3 * ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) x + 1) := by rw [h2p, one_mul]
              _ = (2 : ZMod m) ^ (r.val + 1) *
                    ((2 : ZMod m)⁻¹ ^ (r.val + 1) * (3 * ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) x + 1)) := by ring
              _ = (2 : ZMod m) ^ (r.val + 1) * z := by rw [h]
          have h2 : 3 * ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) x = (2 : ZMod m) ^ (r.val + 1) * z - 1 :=
            eq_sub_of_add_eq h1
          calc ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) x
              = ((3 : ZMod m) * (3 : ZMod m)⁻¹) * ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) x := by rw [h3inv, one_mul]
            _ = (3 : ZMod m)⁻¹ * (3 * ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) x) := by ring
            _ = (3 : ZMod m)⁻¹ * ((2 : ZMod m) ^ (r.val + 1) * z - 1) := by rw [h2]
        · intro h
          rw [h]
          have h1 : 3 * ((3 : ZMod m)⁻¹ * ((2 : ZMod m) ^ (r.val + 1) * z - 1)) + 1 = (2 : ZMod m) ^ (r.val + 1) * z := by
            calc _ = ((3 : ZMod m) * (3 : ZMod m)⁻¹) * ((2 : ZMod m) ^ (r.val + 1) * z - 1) + 1 := by ring
              _ = (2 : ZMod m) ^ (r.val + 1) * z := by rw [h3inv, one_mul, sub_add_cancel]
          rw [h1]
          calc (2 : ZMod m)⁻¹ ^ (r.val + 1) * ((2 : ZMod m) ^ (r.val + 1) * z)
              = ((2 : ZMod m) ^ (r.val + 1) * (2 : ZMod m)⁻¹ ^ (r.val + 1)) * z := by ring
            _ = z := by rw [h2p, one_mul]
      simp only [hiff]; split_ifs <;> ring
    simp_rw [hpt]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => by rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [hswap]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_filter]

theorem marginalM_coupledSyrAdjIter {d m : ℕ} (hm : Nat.Coprime m 6) [NeZero (3 ^ d * m)] [NeZero m]
    (k : ℕ) (μ : ZMod (3 ^ d * m) → ℝ) :
    marginalM d m (coupledSyrAdjIter d m k μ) = syrAdjIter m k (marginalM d m μ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext z; change marginalM d m (coupledSyrAdj d m (coupledSyrAdjIter d m k μ)) z = _
    rw [marginalM_coupledSyrAdj hm, ih]; rfl

/-- **KEY CRT FACTORIZATION LEMMA 3 (Uniform `ZMod m` Marginal ⇒ Exact `piProd` at `t = d`)**:
For EVERY `d : ℕ`, EVERY `y : ZMod (3^d * m)`,
`∑ x : ZMod (3^d * m), coupledSyrKernel d m d x y = 3^d * syrMeasure d (π_{3^d} y)`!
In particular, `∑ z₂ : ZMod m, coupledSyrKernel d m d (crt⁻¹(0, z₂)) y = syrMeasure d (π_{3^d} y)`! -/
theorem sum_coupledSyrKernel_over_m {d m : ℕ} (hm : Nat.Coprime m 6) [NeZero (3 ^ d * m)] [NeZero m]
    (k : ℕ) (x₁ : ZMod (3 ^ d)) (y : ZMod (3 ^ d * m)) :
    ∑ z₂ : ZMod m, coupledSyrKernel d m k ((crtZModEquiv hm).symm (x₁, z₂)) y =
      syrKernel d k x₁ (ZMod.castHom (dvd_mul_right (3 ^ d) m) (ZMod (3 ^ d)) y) := by
  have hP := coupledPeriod_pos d hm
  have hQm := syrOrder_pos hm
  have hsp_pos : 0 < syrPeriod d := by unfold syrPeriod; positivity
  have h3m : Nat.Coprime 3 m := (Nat.Coprime.coprime_dvd_right (by decide : 3 ∣ 6) hm).symm
  have h2m : Nat.Coprime 2 m := (Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ 6) hm).symm
  have hu3 : IsUnit (3 : ZMod m) := (ZMod.isUnit_iff_coprime 3 m).mpr h3m
  have hu2 : IsUnit (2 : ZMod m) := (ZMod.isUnit_iff_coprime 2 m).mpr h2m
  have h3inv : (3 : ZMod m) * (3 : ZMod m)⁻¹ = 1 := ZMod.mul_inv_of_unit 3 hu3
  have h2inv : (2 : ZMod m) * (2 : ZMod m)⁻¹ = 1 := ZMod.mul_inv_of_unit 2 hu2
  induction k generalizing x₁ with
  | zero =>
    let y₁ := ZMod.castHom (dvd_mul_right (3 ^ d) m) (ZMod (3 ^ d)) y
    let y₂ := ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) y
    have hiff : ∀ z₂ : ZMod m, ((crtZModEquiv hm).symm (x₁, z₂) = y) ↔ (x₁ = y₁ ∧ z₂ = y₂) := by
      intro z₂
      rw [← (crtZModEquiv hm).apply_eq_iff_eq, (crtZModEquiv hm).apply_symm_apply, Prod.ext_iff,
        crtZModEquiv_fst, crtZModEquiv_snd]
    unfold coupledSyrKernel syrKernel
    simp_rw [hiff]
    by_cases hx : x₁ = y₁
    · simp only [hx, true_and, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ, y₁]
    · simp only [hx, false_and, ↓reduceIte, Finset.sum_const_zero]
      have hx' : x₁ ≠ ZMod.castHom (dvd_mul_right (3 ^ d) m) (ZMod (3 ^ d)) y := hx
      simp only [hx', ↓reduceIte]
  | succ k ih =>
    unfold coupledSyrKernel syrKernel
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hstep : ∀ r : Fin (coupledPeriod d m),
        ∑ z₂ : ZMod m, (2 : ℝ)⁻¹ ^ (r.val + 1) *
          coupledSyrKernel d m k (coupledSyrBranch d m (r.val + 1) ((crtZModEquiv hm).symm (x₁, z₂))) y =
        (2 : ℝ)⁻¹ ^ (r.val + 1) *
          syrKernel d k (syrMod d (r.val + 1) x₁) (ZMod.castHom (dvd_mul_right (3 ^ d) m) (ZMod (3 ^ d)) y) := by
      intro r
      rw [← Finset.mul_sum]; congr 1
      -- Each `z₂ ↦ (2⁻¹)^(r+1) * (3 * z₂ + 1)` is a BIJECTION on `ZMod m`!
      let φ : ZMod m ≃ ZMod m :=
        { toFun := fun z₂ => (2 : ZMod m)⁻¹ ^ (r.val + 1) * (3 * z₂ + 1)
          invFun := fun w => (3 : ZMod m)⁻¹ * ((2 : ZMod m) ^ (r.val + 1) * w - 1)
          left_inv := fun z₂ => by
            have h2p : (2 : ZMod m) ^ (r.val + 1) * (2 : ZMod m)⁻¹ ^ (r.val + 1) = 1 := by
              rw [← mul_pow, h2inv, one_pow]
            calc (3 : ZMod m)⁻¹ * ((2 : ZMod m) ^ (r.val + 1) * ((2 : ZMod m)⁻¹ ^ (r.val + 1) * (3 * z₂ + 1)) - 1)
                = (3 : ZMod m)⁻¹ * (((2 : ZMod m) ^ (r.val + 1) * (2 : ZMod m)⁻¹ ^ (r.val + 1)) * (3 * z₂ + 1) - 1) := by ring
              _ = ((3 : ZMod m) * (3 : ZMod m)⁻¹) * z₂ := by rw [h2p, one_mul]; ring
              _ = z₂ := by rw [h3inv, one_mul]
          right_inv := fun w => by
            have h2p : (2 : ZMod m) ^ (r.val + 1) * (2 : ZMod m)⁻¹ ^ (r.val + 1) = 1 := by
              rw [← mul_pow, h2inv, one_pow]
            calc (2 : ZMod m)⁻¹ ^ (r.val + 1) * (3 * ((3 : ZMod m)⁻¹ * ((2 : ZMod m) ^ (r.val + 1) * w - 1)) + 1)
                = (2 : ZMod m)⁻¹ ^ (r.val + 1) * (((3 : ZMod m) * (3 : ZMod m)⁻¹) * ((2 : ZMod m) ^ (r.val + 1) * w - 1) + 1) := by ring
              _ = ((2 : ZMod m) ^ (r.val + 1) * (2 : ZMod m)⁻¹ ^ (r.val + 1)) * w := by rw [h3inv, one_mul, sub_add_cancel]; ring
              _ = w := by rw [h2p, one_mul] }
      have hbr_crt : ∀ z₂ : ZMod m,
          coupledSyrBranch d m (r.val + 1) ((crtZModEquiv hm).symm (x₁, z₂)) =
            (crtZModEquiv hm).symm (syrMod d (r.val + 1) x₁, φ z₂) := by
        intro z₂
        apply (crtZModEquiv hm).injective
        rw [(crtZModEquiv hm).apply_symm_apply]
        have hproj := coupledSyrBranch_proj hm (r.val + 1) ((crtZModEquiv hm).symm (x₁, z₂))
        have h1 := crtZModEquiv_symm_fst hm x₁ z₂
        have h2 := crtZModEquiv_symm_snd hm x₁ z₂
        apply Prod.ext
        · rw [crtZModEquiv_fst, hproj.1, h1]
        · rw [crtZModEquiv_snd, hproj.2, h2]; rfl
      simp_rw [hbr_crt]
      rw [Fintype.sum_equiv φ _ (fun w => coupledSyrKernel d m k ((crtZModEquiv hm).symm (syrMod d (r.val + 1) x₁, w)) y)
        (fun _ => rfl)]
      exact ih (syrMod d (r.val + 1) x₁)
    simp_rw [hstep]
    -- Collapse `coupledPeriod d m` → `syrPeriod d * syrOrder m` → `syrPeriod d`!
    obtain ⟨q₁, hq₁⟩ := coupledPeriod_dvd_prod d hm
    have hq₁_pos : 0 < q₁ := by
      have hprod : 0 < syrPeriod d * syrOrder m := Nat.mul_pos hsp_pos hQm
      by_contra h0; have h0' : q₁ = 0 := by omega
      rw [h0', mul_zero] at hq₁; omega
    have hper_3 : ∀ v : ℕ,
        syrKernel d k (syrMod d (v + syrPeriod d) x₁) (ZMod.castHom (dvd_mul_right (3 ^ d) m) (ZMod (3 ^ d)) y) =
        syrKernel d k (syrMod d v x₁) (ZMod.castHom (dvd_mul_right (3 ^ d) m) (ZMod (3 ^ d)) y) := fun v => by
      rw [syrMod_add_syrPeriod]
    have hper_P : ∀ v : ℕ,
        syrKernel d k (syrMod d (v + coupledPeriod d m) x₁) (ZMod.castHom (dvd_mul_right (3 ^ d) m) (ZMod (3 ^ d)) y) =
        syrKernel d k (syrMod d v x₁) (ZMod.castHom (dvd_mul_right (3 ^ d) m) (ZMod (3 ^ d)) y) := by
      intro v
      have h2powP : (2 : ZMod (3 ^ d)) ^ coupledPeriod d m = 1 := by
        have hN : (2 : ZMod (3 ^ d * m)) ^ coupledPeriod d m = 1 := pow_orderOf_eq_one _
        have := congrArg (ZMod.castHom (dvd_mul_right (3 ^ d) m) (ZMod (3 ^ d))) hN
        simpa only [map_pow, map_ofNat, map_one] using this
      have hinvP : inv2ModThreePow d ^ coupledPeriod d m = 1 := by
        have h1 : (2 : ZMod (3 ^ d)) ^ coupledPeriod d m * inv2ModThreePow d ^ coupledPeriod d m = 1 := by
          rw [← mul_pow, two_mul_inv2ModThreePow, one_pow]
        rwa [h2powP, one_mul] at h1
      have hmodP : syrMod d (v + coupledPeriod d m) x₁ = syrMod d v x₁ := by
        unfold syrMod; rw [pow_add, hinvP, mul_one]
      rw [hmodP]
    let kerFn : ℕ → ℝ := fun v =>
      syrKernel d k (syrMod d v x₁) (ZMod.castHom (dvd_mul_right (3 ^ d) m) (ZMod (3 ^ d)) y)
    calc _ = (1 - (2 : ℝ)⁻¹ ^ (coupledPeriod d m * q₁))⁻¹ *
              ∑ r : Fin (coupledPeriod d m * q₁), (2 : ℝ)⁻¹ ^ (r.val + 1) * kerFn (r.val + 1) :=
            (geomAvg_period_collapse_real hP hq₁_pos kerFn hper_P).symm
      _ = (1 - (2 : ℝ)⁻¹ ^ (syrPeriod d * syrOrder m))⁻¹ *
            ∑ r : Fin (syrPeriod d * syrOrder m), (2 : ℝ)⁻¹ ^ (r.val + 1) * kerFn (r.val + 1) :=
            geomAvg_congr_real hq₁.symm kerFn
      _ = (1 - (2 : ℝ)⁻¹ ^ syrPeriod d)⁻¹ *
            ∑ r : Fin (syrPeriod d), (2 : ℝ)⁻¹ ^ (r.val + 1) * kerFn (r.val + 1) :=
            geomAvg_period_collapse_real hsp_pos hQm kerFn hper_3
      _ = ∑ r : Fin (syrPeriod d), geomWeight (syrPeriod d) r *
            syrKernel d k (syrMod d (r.val + 1) x₁) (ZMod.castHom (dvd_mul_right (3 ^ d) m) (ZMod (3 ^ d)) y) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
            rw [geomWeight_eq_inv_two_pow hsp_pos r, mul_assoc]

/-- **CRT DECOUPLING THEOREM 1 (Exact Finite-Time Product Decoupling from ANY `ZMod m`-Uniform Start)**:
For EVERY `d : ℕ`, EVERY `m` with `Nat.Coprime m 6`, EVERY `t ≥ d`, and EVERY distribution `μ` on
`ZMod (3^d * m)` whose `ZMod m`-marginal is `modUnif m` (including `modUnif (3^d * m)` AND `piProd d m`!),
`coupledSyrAdjIter d m t μ = piProd d m` IDENTICALLY (ZERO `L^1` error at `t = d` and all `t ≥ d`!) -/
theorem coupledSyrAdjIter_eq_piProd_of_marginal_unif {d m : ℕ} (hm : Nat.Coprime m 6)
    [NeZero (3 ^ d * m)] [NeZero m] {t : ℕ} (ht : d ≤ t)
    {μ : ZMod (3 ^ d * m) → ℝ} (hμm : marginalM d m μ = modUnif m) :
    coupledSyrAdjIter d m t μ = piProd d m := by
  ext y
  rw [coupledSyrAdjIter_eq_sum_kernel hm t μ y]
  -- Reindex `x : ZMod (3^d * m)` via `(crtZModEquiv hm).symm (x₁, x₂)` and factor out `coupledSyrKernel d m t (0, x₂) y`:
  rw [← Fintype.sum_equiv (crtZModEquiv hm).symm
      (fun p => coupledSyrKernel d m t ((crtZModEquiv hm).symm p) y * μ ((crtZModEquiv hm).symm p)) _ (fun _ => rfl),
    Fintype.sum_prod_type, Finset.sum_comm]
  have hrow : ∀ x₂ : ZMod m,
      ∑ x₁ : ZMod (3 ^ d), coupledSyrKernel d m t ((crtZModEquiv hm).symm (x₁, x₂)) y *
        μ ((crtZModEquiv hm).symm (x₁, x₂)) =
      coupledSyrKernel d m t ((crtZModEquiv hm).symm (0, x₂)) y * marginalM d m μ x₂ := by
    intro x₂
    have hconst : ∀ x₁ : ZMod (3 ^ d),
        coupledSyrKernel d m t ((crtZModEquiv hm).symm (x₁, x₂)) y =
        coupledSyrKernel d m t ((crtZModEquiv hm).symm (0, x₂)) y := fun x₁ => by
      apply coupledSyrKernel_indep_three_pow hm t ht _ y
      rw [crtZModEquiv_symm_snd, crtZModEquiv_symm_snd]
    simp_rw [hconst, ← Finset.mul_sum]
    congr 1
    unfold marginalM
    refine Finset.sum_bij (fun x₁ _ => (crtZModEquiv hm).symm (x₁, x₂)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x₁ _; rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, crtZModEquiv_symm_snd hm x₁ x₂⟩
    · intro a _ b _ heq
      have := (crtZModEquiv hm).symm.injective heq
      exact congrArg Prod.fst this
    · intro x hx
      have hxm : ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) x = x₂ := (Finset.mem_filter.mp hx).2
      refine ⟨ZMod.castHom (dvd_mul_right (3 ^ d) m) (ZMod (3 ^ d)) x, Finset.mem_univ _, ?_⟩
      apply (crtZModEquiv hm).injective
      rw [(crtZModEquiv hm).apply_symm_apply]
      exact Prod.ext (crtZModEquiv_fst hm x).symm ((crtZModEquiv_snd hm x).trans hxm).symm
  simp_rw [hrow, hμm]
  unfold modUnif
  rw [← Finset.sum_mul, sum_coupledSyrKernel_over_m hm t 0 y]
  -- Finally `syrKernel d t 0 y₁ = syrMeasure d y₁` for ALL `t ≥ d`!
  have hsyr_eq : syrKernel d t 0 (ZMod.castHom (dvd_mul_right (3 ^ d) m) (ZMod (3 ^ d)) y) =
      syrMeasure d (ZMod.castHom (dvd_mul_right (3 ^ d) m) (ZMod (3 ^ d)) y) := by
    have h1 := syrMarkov_iter_eq_syrMeasure d t ht (fun x : ZMod (3 ^ d) => if x = 0 then 1 else 0) (by simp)
    have h2 := congrFun h1 (ZMod.castHom (dvd_mul_right (3 ^ d) m) (ZMod (3 ^ d)) y)
    rw [syrMarkov_iter_eq_sum_kernel] at h2
    simpa using h2
  rw [hsyr_eq]; unfold piProd; ring

/-- **CRT DECOUPLING COROLLARY 1A**: Starting from `modUnif (3^d * m)`, exact product decoupling
`coupledSyrAdjIter d m t (modUnif (3^d * m)) = piProd d m` holds for EVERY `t ≥ d`! -/
theorem coupledSyrAdjIter_uniform_exact_decoupling {d m : ℕ} (hm : Nat.Coprime m 6)
    [NeZero (3 ^ d * m)] [NeZero m] {t : ℕ} (ht : d ≤ t) :
    coupledSyrAdjIter d m t (modUnif (3 ^ d * m)) = piProd d m := by
  apply coupledSyrAdjIter_eq_piProd_of_marginal_unif hm ht
  ext z; unfold marginalM modUnif
  have hcard : ((Finset.univ : Finset (ZMod (3 ^ d * m))).filter
      (fun x => ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) x = z)).card = 3 ^ d := by
    have hbij : ((Finset.univ : Finset (ZMod (3 ^ d * m))).filter
        (fun x => ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) x = z)).card =
        (Finset.univ : Finset (ZMod (3 ^ d))).card := by
      symm
      refine Finset.card_bij (fun x₁ _ => (crtZModEquiv hm).symm (x₁, z)) ?_ ?_ ?_
      · intro x₁ _; rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, crtZModEquiv_symm_snd hm x₁ z⟩
      · intro a _ b _ heq; exact congrArg Prod.fst ((crtZModEquiv hm).symm.injective heq)
      · intro x hx
        have hxm : ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) x = z := (Finset.mem_filter.mp hx).2
        refine ⟨ZMod.castHom (dvd_mul_right (3 ^ d) m) (ZMod (3 ^ d)) x, Finset.mem_univ _, ?_⟩
        apply (crtZModEquiv hm).injective
        rw [(crtZModEquiv hm).apply_symm_apply]
        exact Prod.ext (crtZModEquiv_fst hm x).symm ((crtZModEquiv_snd hm x).trans hxm).symm
    rw [hbij, Finset.card_univ, ZMod.card]
  rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have h3d : ((3 ^ d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pow_pos (by decide)).ne'
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [Nat.cast_mul]; field_simp [h3d, hm0]

/-- **CRT DECOUPLING THEOREM 2 (Exact Product Stationarity)**:
`coupledSyrAdj d m (piProd d m) = piProd d m`! -/
theorem coupledSyrAdj_piProd {d m : ℕ} (hm : Nat.Coprime m 6) [NeZero (3 ^ d * m)] [NeZero m] :
    coupledSyrAdj d m (piProd d m) = piProd d m := by
  have hd := coupledSyrAdjIter_uniform_exact_decoupling (d := d) hm (le_refl d)
  have hd1 := coupledSyrAdjIter_uniform_exact_decoupling (d := d) hm (Nat.le_succ d)
  change coupledSyrAdj d m (coupledSyrAdjIter d m d (modUnif (3 ^ d * m))) = piProd d m at hd1
  rwa [hd] at hd1

/-- **CRT DECOUPLING THEOREM 3 (Exact Nonzero Complex Spectrum Equivalence `[CD3]`)**:
For EVERY `d : ℕ`, EVERY `m` with `Nat.Coprime m 6`, and EVERY nonzero `λ : ℂ` (`λ ≠ 0`),
`λ` is an eigenvalue of the coupled operator `coupledSyrOpC d m` on `ZMod (3^d * m)`
IF AND ONLY IF `λ` is an eigenvalue of the pure `mod m` operator `syrOpC m` on `ZMod m`! -/
theorem coupledSyrOpC_nonzero_eigenvalue_iff {d m : ℕ} (hm : Nat.Coprime m 6)
    [NeZero (3 ^ d * m)] [NeZero m] {lam : ℂ} (hlam : lam ≠ 0) :
    (∃ f : ZMod (3 ^ d * m) → ℂ, f ≠ 0 ∧ coupledSyrOpC d m f = fun x => lam * f x) ↔
    (∃ g : ZMod m → ℂ, g ≠ 0 ∧ syrOpC m g = fun x => lam * g x) := by
  have hP := coupledPeriod_pos d hm
  have hQm := syrOrder_pos hm
  have hsp_pos : 0 < syrPeriod d := by unfold syrPeriod; positivity
  have h2m : Nat.Coprime 2 m := (Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ 6) hm).symm
  have hu2 : IsUnit (2 : ZMod m) := (ZMod.isUnit_iff_coprime 2 m).mpr h2m
  have h2inv : (2 : ZMod m) * (2 : ZMod m)⁻¹ = 1 := ZMod.mul_inv_of_unit 2 hu2
  -- Key lift identity: for ANY `g : ZMod m → ℂ`, `coupledSyrOpC d m (g ∘ π_m) x = syrOpC m g (π_m x)`!
  have hlift : ∀ (g : ZMod m → ℂ) (x : ZMod (3 ^ d * m)),
      coupledSyrOpC d m (fun y => g (ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) y)) x =
      syrOpC m g (ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) x) := by
    intro g x
    unfold coupledSyrOpC syrOpC
    simp_rw [(coupledSyrBranch_proj hm _ x).2]
    obtain ⟨q₁, hq₁⟩ := coupledPeriod_dvd_prod d hm
    have hq₁_pos : 0 < q₁ := by
      have hprod : 0 < syrPeriod d * syrOrder m := Nat.mul_pos hsp_pos hQm
      by_contra h0; have h0' : q₁ = 0 := by omega
      rw [h0', mul_zero] at hq₁; omega
    let w : ZMod m := ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) x
    have hper_m : ∀ v : ℕ, g ((2 : ZMod m)⁻¹ ^ (v + syrOrder m) * (3 * w + 1)) =
        g ((2 : ZMod m)⁻¹ ^ v * (3 * w + 1)) := by
      intro v
      have h2inv_ord : (2 : ZMod m)⁻¹ ^ syrOrder m = 1 := by
        have h1 : (2 : ZMod m) ^ syrOrder m * (2 : ZMod m)⁻¹ ^ syrOrder m = 1 := by
          rw [← mul_pow, h2inv, one_pow]
        unfold syrOrder at h1 ⊢; rwa [pow_orderOf_eq_one, one_mul] at h1
      rw [pow_add, h2inv_ord, mul_one]
    have hper_P : ∀ v : ℕ, g ((2 : ZMod m)⁻¹ ^ (v + coupledPeriod d m) * (3 * w + 1)) =
        g ((2 : ZMod m)⁻¹ ^ v * (3 * w + 1)) := by
      intro v
      have h2powP : (2 : ZMod m) ^ coupledPeriod d m = 1 := by
        have hN : (2 : ZMod (3 ^ d * m)) ^ coupledPeriod d m = 1 := pow_orderOf_eq_one _
        have := congrArg (ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m)) hN
        simpa only [map_pow, map_ofNat, map_one] using this
      have h2invP : (2 : ZMod m)⁻¹ ^ coupledPeriod d m = 1 := by
        have h1 : (2 : ZMod m) ^ coupledPeriod d m * (2 : ZMod m)⁻¹ ^ coupledPeriod d m = 1 := by
          rw [← mul_pow, h2inv, one_pow]
        rwa [h2powP, one_mul] at h1
      rw [pow_add, h2invP, mul_one]
    let gW : ℕ → ℂ := fun v => g ((2 : ZMod m)⁻¹ ^ v * (3 * w + 1))
    calc _ = (((1 - (2 : ℝ)⁻¹ ^ (coupledPeriod d m * q₁))⁻¹ : ℝ) : ℂ) *
              ∑ r : Fin (coupledPeriod d m * q₁), (((2 : ℝ)⁻¹ ^ (r.val + 1) : ℝ) : ℂ) * gW (r.val + 1) :=
            (geomAvg_period_collapse_complex hP hq₁_pos gW hper_P).symm
      _ = (((1 - (2 : ℝ)⁻¹ ^ (syrOrder m * syrPeriod d))⁻¹ : ℝ) : ℂ) *
            ∑ r : Fin (syrOrder m * syrPeriod d), (((2 : ℝ)⁻¹ ^ (r.val + 1) : ℝ) : ℂ) * gW (r.val + 1) :=
            geomAvg_congr_complex (by rw [← hq₁, mul_comm]) gW
      _ = (((1 - (2 : ℝ)⁻¹ ^ syrOrder m)⁻¹ : ℝ) : ℂ) *
            ∑ r : Fin (syrOrder m), (((2 : ℝ)⁻¹ ^ (r.val + 1) : ℝ) : ℂ) * gW (r.val + 1) :=
            geomAvg_period_collapse_complex hQm hsp_pos gW hper_m
  constructor
  · rintro ⟨f, hf_ne, hf_eig⟩
    -- Prove `coupledSyrOpCIter d m k f = fun x => lam^k * f x` by induction on `k`:
    have hiter : ∀ k : ℕ, coupledSyrOpCIter d m k f = fun x => lam ^ k * f x := by
      intro k; induction k with
      | zero => ext x; simp [coupledSyrOpCIter]
      | succ k ih =>
        ext x; unfold coupledSyrOpCIter
        rw [ih]
        have hsmul : coupledSyrOpC d m (fun y => lam ^ k * f y) x = lam ^ k * coupledSyrOpC d m f x := by
          unfold coupledSyrOpC
          have h1 : ∀ r : Fin (coupledPeriod d m),
              (((2 : ℝ)⁻¹ ^ (r.val + 1) : ℝ) : ℂ) * (lam ^ k * f (coupledSyrBranch d m (r.val + 1) x)) =
              lam ^ k * ((((2 : ℝ)⁻¹ ^ (r.val + 1) : ℝ) : ℂ) * f (coupledSyrBranch d m (r.val + 1) x)) := fun _ => by ring
          simp_rw [h1, ← Finset.mul_sum]; ring
        rw [hsmul, hf_eig, pow_succ']; ring
    -- Since `lam^d ≠ 0`, `f x = lam^(-d) * (coupledSyrOpCIter d m d f x)` depends ONLY on `π_m x`!
    let g : ZMod m → ℂ := fun z => f ((crtZModEquiv hm).symm (0, z))
    have hf_eq_g : ∀ x : ZMod (3 ^ d * m), f x = g (ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) x) := by
      intro x
      have hlamd : lam ^ d ≠ 0 := pow_ne_zero d hlam
      have h1 : lam ^ d * f x = lam ^ d * f ((crtZModEquiv hm).symm (0, ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) x)) := by
        rw [← congrFun (hiter d) x, ← congrFun (hiter d),
          coupledSyrOpCIter_eq_sum_kernel hm d f x, coupledSyrOpCIter_eq_sum_kernel hm d f]
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 1; exact_mod_cast coupledSyrKernel_indep_three_pow hm d le_rfl (by
          symm; exact crtZModEquiv_symm_snd hm 0 _) y
      exact mul_left_cancel₀ hlamd h1
    have hg_ne : g ≠ 0 := by
      intro hg0; apply hf_ne; ext x
      rw [hf_eq_g x, hg0]; rfl
    have hg_eig : syrOpC m g = fun z => lam * g z := by
      ext z
      let x : ZMod (3 ^ d * m) := (crtZModEquiv (d := d) hm).symm (0, z)
      have hxm : ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) x = z :=
        crtZModEquiv_symm_snd hm 0 z
      have hfeq : f = fun y => g (ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) y) := funext hf_eq_g
      calc syrOpC m g z = syrOpC m g (ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) x) := by rw [hxm]
        _ = coupledSyrOpC d m f x := by rw [hfeq, hlift g x]
        _ = lam * f x := congrFun hf_eig x
        _ = lam * g z := by rw [hf_eq_g x, hxm]
    exact ⟨g, hg_ne, hg_eig⟩
  · rintro ⟨g, hg_ne, hg_eig⟩
    let f : ZMod (3 ^ d * m) → ℂ := fun x => g (ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) x)
    have hf_ne : f ≠ 0 := by
      intro hf0; apply hg_ne; ext z
      have hxm : ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) ((crtZModEquiv (d := d) hm).symm (0, z)) = z :=
        crtZModEquiv_symm_snd hm 0 z
      have := congrFun hf0 ((crtZModEquiv (d := d) hm).symm (0, z))
      dsimp only [f] at this; rwa [hxm] at this
    exact ⟨f, hf_ne, funext fun x => (hlift g x).trans (congrFun hg_eig _)⟩

/-- **CRT DECOUPLING THEOREM 4 (Exact Arbitrary-Start `L^1` Geometric Convergence `[CD3]`)**:
For EVERY `5 ≤ m` with `Nat.Coprime m 6`, EVERY `d : ℕ`, EVERY `t ≥ d`, and EVERY starting
probability distribution `μ : ZMod (3^d * m) → ℝ` (`∑ x, μ x = 1`),
the `L^1` distance `∑ y, |(P_{3^d m}^*)^t μ y - piProd d m y|` contracts geometrically at the
EXACT pure `mod m` spectral gap rate `syrTwoStepRate m < 1` after the `d`-step nilpotent transient:
`∑ y, |(P_{3^d m}^*)^t μ y - piProd d m y| ≤ √m · (syrTwoStepRate m)^((t - d) / 2) · ‖marginalM d m μ - modUnif m‖_2`! -/
theorem coupledSyrAdjIter_l1_geometric_decay {d m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6)
    [NeZero (3 ^ d * m)] [NeZero m] {t : ℕ} (ht : d ≤ t)
    {μ : ZMod (3 ^ d * m) → ℝ} (hμ_sum : ∑ x : ZMod (3 ^ d * m), μ x = 1) :
    ∑ y : ZMod (3 ^ d * m), |coupledSyrAdjIter d m t μ y - piProd d m y| ≤
      Real.sqrt (m : ℝ) * (syrTwoStepRate m) ^ ((t - d) / 2) *
        l2Norm m (fun z => marginalM d m μ z - modUnif m z) := by
  let k : ℕ := t - d
  have ht_eq : t = k + d := by omega
  let ν : ZMod (3 ^ d * m) → ℝ := coupledSyrAdjIter d m k μ
  -- Step 1: Write `coupledSyrAdjIter d m (k + d) μ = coupledSyrAdjIter d m d ν`!
  have hsplit_iter : ∀ (a b : ℕ) (ρ : ZMod (3 ^ d * m) → ℝ),
      coupledSyrAdjIter d m (a + b) ρ = coupledSyrAdjIter d m b (coupledSyrAdjIter d m a ρ) := by
    intro a b; induction b with
    | zero => intro ρ; rfl
    | succ b ih =>
      intro ρ; rw [← Nat.add_assoc]; change coupledSyrAdj d m (coupledSyrAdjIter d m (a + b) ρ) = _
      rw [ih]; rfl
  have hdiff_pt : ∀ y : ZMod (3 ^ d * m),
      coupledSyrAdjIter d m t μ y - piProd d m y =
      ∑ z₂ : ZMod m, coupledSyrKernel d m d ((crtZModEquiv hm6).symm (0, z₂)) y *
        (syrAdjIter m k (marginalM d m μ) z₂ - modUnif m z₂) := by
    intro y
    rw [ht_eq, hsplit_iter k d μ, coupledSyrAdjIter_eq_sum_kernel hm6 d ν y]
    -- Factor `∑ x, K_d(x, y) * ν x = ∑ z₂, K_d((0, z₂), y) * marginalM d m ν z₂`:
    have hfac : ∑ x : ZMod (3 ^ d * m), coupledSyrKernel d m d x y * ν x =
        ∑ z₂ : ZMod m, coupledSyrKernel d m d ((crtZModEquiv hm6).symm (0, z₂)) y *
          marginalM d m ν z₂ := by
      rw [← Fintype.sum_equiv (crtZModEquiv hm6).symm
          (fun p => coupledSyrKernel d m d ((crtZModEquiv hm6).symm p) y * ν ((crtZModEquiv hm6).symm p)) _ (fun _ => rfl),
        Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun z₂ _ => ?_
      have hconst : ∀ x₁ : ZMod (3 ^ d),
          coupledSyrKernel d m d ((crtZModEquiv hm6).symm (x₁, z₂)) y =
          coupledSyrKernel d m d ((crtZModEquiv hm6).symm (0, z₂)) y := fun x₁ => by
        apply coupledSyrKernel_indep_three_pow hm6 d le_rfl _ y
        rw [crtZModEquiv_symm_snd, crtZModEquiv_symm_snd]
      simp_rw [hconst, ← Finset.mul_sum]; congr 1
      unfold marginalM
      refine Finset.sum_bij (fun x₁ _ => (crtZModEquiv hm6).symm (x₁, z₂)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro x₁ _; rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, crtZModEquiv_symm_snd hm6 x₁ z₂⟩
      · intro a _ b _ heq; exact congrArg Prod.fst ((crtZModEquiv hm6).symm.injective heq)
      · intro x hx
        have hxm : ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) x = z₂ := (Finset.mem_filter.mp hx).2
        refine ⟨ZMod.castHom (dvd_mul_right (3 ^ d) m) (ZMod (3 ^ d)) x, Finset.mem_univ _, ?_⟩
        apply (crtZModEquiv hm6).injective
        rw [(crtZModEquiv hm6).apply_symm_apply]
        exact Prod.ext (crtZModEquiv_fst hm6 x).symm ((crtZModEquiv_snd hm6 x).trans hxm).symm
    have hpi : piProd d m y = ∑ z₂ : ZMod m, coupledSyrKernel d m d ((crtZModEquiv hm6).symm (0, z₂)) y * modUnif m z₂ := by
      unfold modUnif; rw [← Finset.sum_mul, sum_coupledSyrKernel_over_m hm6 d 0 y]
      unfold piProd syrMeasure; ring
    have hmarg_ν : marginalM d m ν = syrAdjIter m k (marginalM d m μ) :=
      marginalM_coupledSyrAdjIter hm6 k μ
    rw [hfac, hpi, hmarg_ν, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z₂ _ => by ring
  -- Step 2: Bound `L^1` distance on `ZMod (3^d * m)` by `L^1` distance on `ZMod m` via Markov contraction!
  have hl1_contr : ∑ y : ZMod (3 ^ d * m), |coupledSyrAdjIter d m t μ y - piProd d m y| ≤
      ∑ z₂ : ZMod m, |syrAdjIter m k (marginalM d m μ) z₂ - modUnif m z₂| := by
    simp_rw [hdiff_pt]
    calc ∑ y : ZMod (3 ^ d * m),
            |∑ z₂ : ZMod m, coupledSyrKernel d m d ((crtZModEquiv hm6).symm (0, z₂)) y *
              (syrAdjIter m k (marginalM d m μ) z₂ - modUnif m z₂)|
        ≤ ∑ y : ZMod (3 ^ d * m), ∑ z₂ : ZMod m,
            coupledSyrKernel d m d ((crtZModEquiv hm6).symm (0, z₂)) y *
              |syrAdjIter m k (marginalM d m μ) z₂ - modUnif m z₂| := by
          refine Finset.sum_le_sum fun y _ => ?_
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun z₂ _ => ?_)
          rw [abs_mul, abs_of_nonneg (coupledSyrKernel_nonneg hm6 d _ y)]
      _ = ∑ z₂ : ZMod m,
            (∑ y : ZMod (3 ^ d * m), coupledSyrKernel d m d ((crtZModEquiv hm6).symm (0, z₂)) y) *
              |syrAdjIter m k (marginalM d m μ) z₂ - modUnif m z₂| := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z₂ _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ z₂ : ZMod m, |syrAdjIter m k (marginalM d m μ) z₂ - modUnif m z₂| := by
          refine Finset.sum_congr rfl fun z₂ _ => by rw [sum_coupledSyrKernel hm6 d, one_mul]
  -- Step 3: Cauchy–Schwarz `L^1 ≤ √m * L^2` + `syrAdjIter_l2_geom_decay`!
  let δ : ZMod m → ℝ := fun z => syrAdjIter m k (marginalM d m μ) z - modUnif m z
  have hcs : ∑ z : ZMod m, |δ z| ≤ Real.sqrt (m : ℝ) * l2Norm m δ := by
    have hsq : (∑ z : ZMod m, |δ z|) ^ 2 ≤ (m : ℝ) * l2NormSq m δ := by
      have hnn : 0 ≤ ∑ x : ZMod m, ∑ y : ZMod m, (|δ x| - |δ y|) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ x : ZMod m, ∑ y : ZMod m, (|δ x| - |δ y|) ^ 2 =
          2 * ((m : ℝ) * l2NormSq m δ - (∑ x : ZMod m, |δ x|) ^ 2) := by
        have hpt : ∀ x y : ZMod m, (|δ x| - |δ y|) ^ 2 = (δ x) ^ 2 - 2 * (|δ x| * |δ y|) + (δ y) ^ 2 := fun x y => by
          rw [sub_sq, sq_abs, sq_abs]; ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
        unfold l2NormSq; ring
      linarith
    have hnn_sum : 0 ≤ ∑ z : ZMod m, |δ z| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hnn_rhs : 0 ≤ Real.sqrt (m : ℝ) * l2Norm m δ := by unfold l2Norm; positivity
    have hsq_rhs : (Real.sqrt (m : ℝ) * l2Norm m δ) ^ 2 = (m : ℝ) * l2NormSq m δ := by
      unfold l2Norm
      have hnn_sq : 0 ≤ l2NormSq m δ := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), Real.sq_sqrt hnn_sq]
    nlinarith [sq_nonneg (Real.sqrt (m : ℝ) * l2Norm m δ - ∑ z : ZMod m, |δ z|)]
  have hmarg_sum : ∑ z : ZMod m, marginalM d m μ z = 1 := by
    unfold marginalM
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun x : ZMod (3 ^ d * m) => ZMod.castHom (dvd_mul_left m (3 ^ d)) (ZMod m) x)
      (fun _ _ => Finset.mem_univ _) μ] at hμ_sum
    exact hμ_sum
  have hdecay := syrAdjIter_l2_geom_decay hm5 hm6 k hmarg_sum
  calc ∑ y : ZMod (3 ^ d * m), |coupledSyrAdjIter d m t μ y - piProd d m y|
      ≤ ∑ z : ZMod m, |δ z| := hl1_contr
    _ ≤ Real.sqrt (m : ℝ) * l2Norm m δ := hcs
    _ ≤ Real.sqrt (m : ℝ) * ((syrTwoStepRate m) ^ (k / 2) * l2Norm m (fun z => marginalM d m μ z - modUnif m z)) :=
        mul_le_mul_of_nonneg_left hdecay (Real.sqrt_nonneg _)
    _ = Real.sqrt (m : ℝ) * (syrTwoStepRate m) ^ ((t - d) / 2) *
          l2Norm m (fun z => marginalM d m μ z - modUnif m z) := by ring

end Part3ExactCRTDecoupling

/-!
===============================================================================
PART 4: EXACT MARTINGALE FOURIER ANATOMY, `Δ_m` PHYSICAL-SPACE SCALING
(`p = 3/2` vs `p_c = 2`), & EXPONENTIAL `3^{+r/2}` BAND SEPARATION (`[CG1]` + `[CJ1]`)
===============================================================================
-/

section Part4MartingaleFourierAndScaling

/-! ### 4.1 Exact `3`-Adic Martingale Fourier Anatomy (`[CG1]`) -/

/-- Exact `3`-adic frequency pull-back under `projOne`:
for EVERY `m : ℕ`, `h : Fin (3^(m+1)) → ℝ`, and `η : ZMod (3^(m+1))`,
`dft3Avg (m + 1) h (3 * η) = dft3Avg m (projOne h) (projThree m η)`. -/
theorem dft3Avg_projOne_eq (m : ℕ) (h : Fin (3 ^ (m + 1)) → ℝ) (η : ZMod (3 ^ (m + 1))) :
    dft3Avg (m + 1) h (3 * η) = dft3Avg m (projOne h) (projThree m η) := by
  have h3m_pos : 0 < 3 ^ m := Nat.pow_pos (by decide)
  have hpow : 3 ^ (m + 1) = 3 ^ m * 3 := pow_succ 3 m
  let e : ZMod (3 ^ m) × Fin 3 ≃ ZMod (3 ^ (m + 1)) :=
    { toFun := fun p => (((3 ^ m * p.2.val + p.1.val : ℕ) : ZMod (3 ^ (m + 1))))
      invFun := fun x =>
        (projThree m x,
         ⟨x.val / 3 ^ m, by
           have hx : x.val < 3 ^ m * 3 := by rw [← hpow]; exact ZMod.val_lt x
           exact (Nat.div_lt_iff_lt_mul h3m_pos).mpr (by rw [mul_comm]; exact hx)⟩)
      left_inv := fun ⟨r, t⟩ => by
        have hlt : 3 ^ m * t.val + r.val < 3 ^ (m + 1) := by
          have hr : r.val < 3 ^ m := ZMod.val_lt r
          have ht : t.val < 3 := t.isLt
          rw [hpow]; nlinarith
        have hval : (((3 ^ m * t.val + r.val : ℕ) : ZMod (3 ^ (m + 1)))).val = 3 ^ m * t.val + r.val := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        apply Prod.ext
        · change projThree m (((3 ^ m * t.val + r.val : ℕ) : ZMod (3 ^ (m + 1)))) = r
          rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add,
            ZMod.natCast_zmod_val]
        · apply Fin.ext; dsimp only; rw [hval]
          rw [Nat.mul_add_div h3m_pos, Nat.div_eq_of_lt (ZMod.val_lt r), add_zero]
      right_inv := fun x => by
        have hpr : (projThree m x).val = x.val % 3 ^ m := by
          have h1 : projThree m x = (x.val : ZMod (3 ^ m)) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val x]
            exact map_natCast (projThree m) x.val
          rw [h1, ZMod.val_natCast]
        dsimp only; rw [hpr, Nat.div_add_mod, ZMod.natCast_zmod_val] }
  have hval_e : ∀ (r : ZMod (3 ^ m)) (t : Fin 3),
      (e (r, t)).val = 3 ^ m * t.val + r.val := fun r t => by
    have hlt : 3 ^ m * t.val + r.val < 3 ^ (m + 1) := by
      have hr : r.val < 3 ^ m := ZMod.val_lt r
      have ht : t.val < 3 := t.isLt
      rw [hpow]; nlinarith
    change (((3 ^ m * t.val + r.val : ℕ) : ZMod (3 ^ (m + 1)))).val = _
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hproj_e : ∀ (r : ZMod (3 ^ m)) (t : Fin 3), projThree m (e (r, t)) = r := fun r t => by
    change projThree m (((3 ^ m * t.val + r.val : ℕ) : ZMod (3 ^ (m + 1)))) = r
    rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add,
      ZMod.natCast_zmod_val]
  unfold dft3Avg dft3
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hinner : ∀ r : ZMod (3 ^ m),
      ∑ t : Fin 3, toZModC (m + 1) h (e (r, t)) * e3 (m + 1) ((3 * η) * e (r, t)) =
        (3 : ℂ) * (toZModC m (projOne h) r * e3 m (projThree m η * r)) := by
    intro r
    have hchar : ∀ t : Fin 3, e3 (m + 1) ((3 * η) * e (r, t)) = e3 m (projThree m η * r) := by
      intro t
      rw [mul_assoc, e3_three_mul, map_mul, hproj_e]
    simp_rw [hchar, ← Finset.sum_mul]
    rw [← mul_assoc]; congr 1
    have hsumR : ∑ t : Fin 3, h (zmodFinEquiv (m + 1) (e (r, t))) =
        ∑ t : Fin (3 ^ 1), h ⟨3 ^ m * t.val + r.val, threePow_mul_add_lt t (zmodFinEquiv m r)⟩ := by
      let e31 : Fin 3 ≃ Fin (3 ^ 1) := finCongr (pow_one 3).symm
      refine Fintype.sum_equiv e31 _ _ fun t => ?_
      congr 1; apply Fin.ext; exact hval_e r t
    have hcast : ∑ t : Fin 3, toZModC (m + 1) h (e (r, t)) =
        ((∑ t : Fin 3, h (zmodFinEquiv (m + 1) (e (r, t))) : ℝ) : ℂ) := by
      unfold toZModC; push_cast; rfl
    rw [hcast, hsumR]
    unfold toZModC projOne avgModPow taoHaarAvg
    change ((∑ t : Fin (3 ^ 1), h ⟨3 ^ m * t.val + r.val, threePow_mul_add_lt t (zmodFinEquiv m r)⟩ : ℝ) : ℂ) =
      (3 : ℂ) * ((1 / ((3 ^ 1 : ℕ) : ℝ) * ∑ t : Fin (3 ^ 1), h ⟨3 ^ m * t.val + r.val, threePow_mul_add_lt t (zmodFinEquiv m r)⟩ : ℝ) : ℂ)
    push_cast
    have h3ne : (3 : ℂ) ≠ 0 := by norm_num
    field_simp [h3ne]
  simp_rw [hinner, ← Finset.mul_sum]
  have hpowC : ((3 ^ (m + 1) : ℕ) : ℂ) = ((3 ^ m : ℕ) : ℂ) * 3 := by
    exact_mod_cast hpow
  rw [hpowC]
  have h3ne : (3 : ℂ) ≠ 0 := by norm_num
  have h3mne : ((3 ^ m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h3m_pos.ne'
  field_simp [h3ne, h3mne]

/-- Exact frequency lift of `tileOne f`: `dft3Avg (m + 1) (tileOne f) (3 * η) = dft3Avg m f (projThree m η)`. -/
theorem dft3Avg_tileOne_three_mul (m : ℕ) (f : Fin (3 ^ m) → ℝ) (η : ZMod (3 ^ (m + 1))) :
    dft3Avg (m + 1) (tileOne f) (3 * η) = dft3Avg m f (projThree m η) := by
  rw [dft3Avg_projOne_eq, projOne_tileOne]

/-- **Exact Martingale Fourier Identity (`[CG1]`)**:
for EVERY `m : ℕ` and EVERY `η : ZMod (3^(m+1))`,
`dft3Avg (m + 1) (hm (m + 1)) (3 * η) = dft3Avg m (hm m) (projThree m η)`!
Thus the Fourier coefficients of Tao's densities `h_m` form an exact projective system
on multiples of `3`, and every new frequency shell `Δ_m` lives 100% on primitive frequencies `3 ∤ ξ`. -/
theorem hm_dft3Avg_three_mul (m : ℕ) (η : ZMod (3 ^ (m + 1))) :
    dft3Avg (m + 1) (hm (m + 1)) (3 * η) = dft3Avg m (hm m) (projThree m η) := by
  rw [dft3Avg_projOne_eq, hm_L5_martingale_one]

/-- Exact `m`-th martingale shell increment `Δ_m := h_{m+1} - tileOne h_m` on `Fin (3^(m+1))`. -/
noncomputable def deltaHm (m : ℕ) : Fin (3 ^ (m + 1)) → ℝ :=
  fun y => hm (m + 1) y - tileOne (hm m) y

/-- Identification of `projPrev (m + 1)` with `tileOne ∘ projOne`. -/
theorem projPrev_eq_tileOne_projOne (m : ℕ) (f : Fin (3 ^ (m + 1)) → ℝ) (y : Fin (3 ^ (m + 1))) :
    projPrev (m + 1) (by omega) f y = tileOne (projOne f) y := by
  unfold projPrev tileOne projOne avgModPow taoHaarAvg
  simp only [Nat.add_sub_cancel]
  have h13 : (1 / ((3 ^ 1 : ℕ) : ℝ)) = (1 / 3 : ℝ) := by norm_num
  rw [h13]; congr 1

private theorem projOne_sub {m : ℕ} (f g : Fin (3 ^ (m + 1)) → ℝ) :
    projOne (fun y => f y - g y) = fun r => projOne f r - projOne g r :=
  funext fun _ => taoHaarAvg_sub _ _

/-- `Δ_m ∈ V_{m+1}`: `projPrev (m + 1) _ (deltaHm m) = 0` for EVERY `m : ℕ`. -/
theorem deltaHm_projPrev_zero (m : ℕ) (y : Fin (3 ^ (m + 1))) :
    projPrev (m + 1) (by omega) (deltaHm m) y = 0 := by
  rw [projPrev_eq_tileOne_projOne]
  unfold tileOne
  rw [show deltaHm m = fun z => hm (m + 1) z - tileOne (hm m) z from rfl,
    projOne_sub, hm_L5_martingale_one, projOne_tileOne]
  exact sub_self _

/-- **100% Primitive Frequency Support of `Δ_m`**: `dft3Avg (m + 1) (deltaHm m) (3 * η) = 0`. -/
theorem deltaHm_dft3Avg_three_mul (m : ℕ) (η : ZMod (3 ^ (m + 1))) :
    dft3Avg (m + 1) (deltaHm m) (3 * η) = 0 := by
  unfold deltaHm
  rw [dft3Avg_sub, hm_dft3Avg_three_mul, dft3Avg_tileOne_three_mul, sub_self]

/-- **Exact Parseval Shell Decomposition of `h_m` and `Δ_m`**:
1. `lpMeanPow 2 (hm (m + 1)) = lpMeanPow 2 (hm m) + lpMeanPow 2 (deltaHm m)`,
2. `lpMeanPow 2 (deltaHm m) = ∑_{3 ∤ ξ} ‖dft3Avg (m + 1) (deltaHm m) ξ‖^2`. -/
theorem hm_parseval_shell_decomp (m : ℕ) :
    lpMeanPow 2 (hm (m + 1)) = lpMeanPow 2 (hm m) + lpMeanPow 2 (deltaHm m) ∧
    lpMeanPow 2 (deltaHm m) =
      ∑ ξ ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun ξ => ¬ 3 ∣ ξ.val),
        ‖dft3Avg (m + 1) (deltaHm m) ξ‖ ^ 2 := by
  have hlp2 : ∀ {k : ℕ} (f : Fin (3 ^ k) → ℝ), lpMeanPow 2 f = taoHaarAvg (fun y => (f y) ^ 2) := by
    intro k f; unfold lpMeanPow
    refine congrArg taoHaarAvg (funext fun y => ?_)
    rw [Real.rpow_two, sq_abs]
  have h1 : lpMeanPow 2 (hm (m + 1)) = lpMeanPow 2 (hm m) + lpMeanPow 2 (deltaHm m) := by
    have hpyth := hm_L6_pythagorean m 1
    rw [hlp2, hlp2, hlp2]
    change secondMoment (m + 1) = secondMoment m + taoHaarAvg (fun y => (deltaHm m y) ^ 2)
    have heq : (fun y : Fin (3 ^ (m + 1)) => (deltaHm m y) ^ 2) =
        fun y => (hm (m + 1) y - tilePow 1 (hm m) y) ^ 2 := rfl
    rw [heq, hpyth]; ring
  have h2 : lpMeanPow 2 (deltaHm m) =
      ∑ ξ ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun ξ => ¬ 3 ∣ ξ.val),
        ‖dft3Avg (m + 1) (deltaHm m) ξ‖ ^ 2 := by
    rw [← dft3Avg_plancherel (m + 1) (deltaHm m)]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    by_cases h3 : 3 ∣ ξ.val
    · simp only [h3, not_true_eq_false, ↓reduceIte]
      obtain ⟨q, hq⟩ := h3
      have hξ : ξ = 3 * (q : ZMod (3 ^ (m + 1))) := by
        rw [← ZMod.natCast_zmod_val ξ, hq, Nat.cast_mul]; norm_num
      rw [hξ, deltaHm_dft3Avg_three_mul, norm_zero, zero_pow (by decide)]
    · simp only [h3, not_false_eq_true, ↓reduceIte]
  exact ⟨h1, h2⟩

/-- **Exact Intertwining `K_2 Δ_m = Δ_{m+1}` for ALL `m ≥ 1`**:
`taoK2Step (deltaHm m) = deltaHm (m + 1)`! -/
theorem taoK2Step_deltaHm {m : ℕ} (hm1 : 1 ≤ m) :
    taoK2Step (deltaHm m) = deltaHm (m + 1) := by
  have hrew : deltaHm m = fun y => hm (m + 1) y + (-1 : ℝ) * tileOne (hm m) y := by
    funext y; unfold deltaHm; ring
  rw [hrew, taoK2Step_add, taoK2Step_smul, taoK2Step_tileOne hm1]
  funext y; unfold deltaHm hm
  rw [taoK2Step_taoDensity (m + 1), taoK2Step_taoDensity m]; ring

/-! ### 4.2 Certified Physical-Space Scaling of `Δ_1 → Δ_2` (`p = 3/2` Contraction vs `p_c = 2` Expansion) -/

private noncomputable def h1Cert : Fin 3 → ℝ := ![8 / 7, 2 / 7, 11 / 7]

private noncomputable def h2Cert : Fin 9 → ℝ :=
  ![1376 / 1387, 4316 / 9709, 5240 / 9709, 6392 / 9709, 344 / 1387,
    17246 / 9709, 17264 / 9709, 1598 / 9709, 23285 / 9709]

private noncomputable def d1Cert : Fin 9 → ℝ :=
  ![-1464 / 9709, 1542 / 9709, -1431 / 1387, -672 / 1387, -366 / 9709,
    1989 / 9709, 6168 / 9709, -168 / 1387, 8028 / 9709]

private noncomputable def d2Cert (y : Fin 27) : ℝ :=
  match y.val with
  | 0 => -2047409102016 / 31771425942649
  | 1 => 51660237016188 / 222399981598543
  | 2 => 43278242865336 / 222399981598543
  | 3 => -17206526539800 / 222399981598543
  | 4 => 26512668528552 / 222399981598543
  | 5 => -167361251498118 / 222399981598543
  | 6 => 206640948064752 / 222399981598543
  | 7 => -4301631634950 / 222399981598543
  | 8 => 9609481772631 / 31771425942649
  | 9 => -91718810400096 / 222399981598543
  | 10 => -5545529035380 / 31771425942649
  | 11 => -43617589904160 / 222399981598543
  | 12 => 1713441056616 / 11705262189397
  | 13 => -511852275504 / 31771425942649
  | 14 => -43674681728754 / 222399981598543
  | 15 => -22182116141520 / 31771425942649
  | 16 => 428360264154 / 11705262189397
  | 17 => -342148100930757 / 222399981598543
  | 18 => 106050674114208 / 222399981598543
  | 19 => -12841533768528 / 222399981598543
  | 20 => 339347038824 / 222399981598543
  | 21 => -2192693362272 / 31771425942649
  | 22 => -22929702600024 / 222399981598543
  | 23 => 211035933226872 / 222399981598543
  | 24 => -51366135074112 / 222399981598543
  | 25 => -548173340568 / 31771425942649
  | 26 => 274881728522340 / 222399981598543
  | _ => 0

private noncomputable def d1AbsLo (y : Fin 9) : ℝ :=
  match y.val with
  | 0 => 1507 / 10000 | 1 => 1588 / 10000 | 2 => 10317 / 10000
  | 3 => 4844 / 10000 | 4 => 376 / 10000 | 5 => 2048 / 10000
  | 6 => 6352 / 10000 | 7 => 1211 / 10000 | 8 => 8268 / 10000
  | _ => 0

private noncomputable def d1Pow32Lo (y : Fin 9) : ℝ :=
  match y.val with
  | 0 => 58 / 1000 | 1 => 63 / 1000 | 2 => 1047 / 1000
  | 3 => 337 / 1000 | 4 => 7 / 1000 | 5 => 92 / 1000
  | 6 => 506 / 1000 | 7 => 42 / 1000 | 8 => 751 / 1000
  | _ => 0

private noncomputable def d2AbsLo (y : Fin 27) : ℝ :=
  match y.val with
  | 0 => 644 / 10000 | 1 => 2322 / 10000 | 2 => 1945 / 10000
  | 3 => 773 / 10000 | 4 => 1192 / 10000 | 5 => 7525 / 10000
  | 6 => 9291 / 10000 | 7 => 193 / 10000 | 8 => 3024 / 10000
  | 9 => 4124 / 10000 | 10 => 1745 / 10000 | 11 => 1961 / 10000
  | 12 => 1463 / 10000 | 13 => 161 / 10000 | 14 => 1963 / 10000
  | 15 => 6981 / 10000 | 16 => 365 / 10000 | 17 => 15384 / 10000
  | 18 => 4768 / 10000 | 19 => 577 / 10000 | 20 => 15 / 10000
  | 21 => 690 / 10000 | 22 => 1031 / 10000 | 23 => 9489 / 10000
  | 24 => 2309 / 10000 | 25 => 172 / 10000 | 26 => 12359 / 10000
  | _ => 0

private noncomputable def d2AbsHi (y : Fin 27) : ℝ :=
  d2AbsLo y + 1 / 10000

private noncomputable def d2Pow32Hi (y : Fin 27) : ℝ :=
  match y.val with
  | 0 => 17 / 1000 | 1 => 112 / 1000 | 2 => 86 / 1000
  | 3 => 22 / 1000 | 4 => 42 / 1000 | 5 => 653 / 1000
  | 6 => 896 / 1000 | 7 => 3 / 1000 | 8 => 167 / 1000
  | 9 => 265 / 1000 | 10 => 73 / 1000 | 11 => 87 / 1000
  | 12 => 57 / 1000 | 13 => 3 / 1000 | 14 => 88 / 1000
  | 15 => 584 / 1000 | 16 => 8 / 1000 | 17 => 1909 / 1000
  | 18 => 330 / 1000 | 19 => 14 / 1000 | 20 => 1 / 1000
  | 21 => 19 / 1000 | 22 => 34 / 1000 | 23 => 925 / 1000
  | 24 => 112 / 1000 | 25 => 3 / 1000 | 26 => 1375 / 1000
  | _ => 0

private theorem hm_one_eq_cert : hm 1 = h1Cert := by
  have h0 : hm 0 = fun _ => (1 : ℝ) := funext taoDensity_one_eq_one
  have h1 : hm 1 = taoK2Step (hm 0) := (taoK2Step_taoDensity 0).symm
  rw [h1, h0]
  symm
  apply taoK2Step_eq_of_spec (n := 0)
  intro y
  fin_cases y <;> norm_num [h1Cert, T4Map, k2Branch]

private theorem hm_two_eq_cert : hm 2 = h2Cert := by
  have h2 : hm 2 = taoK2Step (hm 1) := (taoK2Step_taoDensity 1).symm
  rw [h2, hm_one_eq_cert]
  symm
  apply taoK2Step_eq_of_spec (n := 1)
  intro y
  fin_cases y <;> norm_num [h1Cert, h2Cert, T4Map, k2Branch]

private theorem deltaHm_one_eq_cert : deltaHm 1 = d1Cert := by
  funext y
  unfold deltaHm tileOne
  rw [hm_two_eq_cert, hm_one_eq_cert]
  fin_cases y <;> norm_num [h1Cert, h2Cert, d1Cert]

private theorem deltaHm_two_eq_cert : deltaHm 2 = d2Cert := by
  have h2 : deltaHm 2 = taoK2Step (deltaHm 1) := (taoK2Step_deltaHm (m := 1) le_rfl).symm
  rw [h2, deltaHm_one_eq_cert]
  symm
  apply taoK2Step_eq_of_spec (n := 2)
  intro y
  fin_cases y <;> norm_num [d1Cert, d2Cert, T4Map, k2Branch]

private theorem d1_pow32_gt (y : Fin 9) :
    d1Pow32Lo y < |d1Cert y| ^ ((3 : ℝ) / 2) := by
  have hlo : d1AbsLo y ≤ |d1Cert y| := by
    fin_cases y <;> norm_num [d1AbsLo, d1Cert]
  have hnn : 0 ≤ d1AbsLo y := by
    fin_cases y <;> norm_num [d1AbsLo]
  have hstrict : d1Pow32Lo y < (d1AbsLo y) ^ ((3 : ℝ) / 2) := by
    fin_cases y <;>
      exact rpow_three_halves_gt (by norm_num [d1Pow32Lo]) (by norm_num [d1AbsLo])
        (by norm_num [d1Pow32Lo, d1AbsLo])
  exact lt_of_lt_of_le hstrict (Real.rpow_le_rpow hnn hlo (by norm_num))

private theorem d2_abs_bounds (y : Fin 27) :
    d2AbsLo y ≤ |d2Cert y| ∧ |d2Cert y| ≤ d2AbsHi y := by
  fin_cases y <;> constructor <;> norm_num [d2AbsLo, d2AbsHi, d2Cert]

private theorem d2_pow32_lt (y : Fin 27) :
    |d2Cert y| ^ ((3 : ℝ) / 2) < d2Pow32Hi y := by
  have hhi : |d2Cert y| ≤ d2AbsHi y := (d2_abs_bounds y).2
  have hstrict : (d2AbsHi y) ^ ((3 : ℝ) / 2) < d2Pow32Hi y := by
    fin_cases y <;>
      exact rpow_three_halves_lt (by norm_num [d2Pow32Hi]) (by norm_num [d2AbsHi, d2AbsLo])
        (by norm_num [d2Pow32Hi, d2AbsHi, d2AbsLo])
  exact lt_of_le_of_lt (Real.rpow_le_rpow (abs_nonneg _) hhi (by norm_num)) hstrict

/-- **Certified Physical-Space Scaling Dichotomy on `Δ_1 ∈ V_2` (`[CG1]` + `[CI1]` + `[CJ1]`)**:
On the EXACT same Haar shell `V_2 ⊂ L^p(ℤ / 9ℤ)` where Barrier 19's 100%-Fourier-flat adversary
`flatSpikeNegOne 2` expands `‖K_2 g‖_{3/2} > (104/100) ‖g‖_{3/2}`, Tao's ACTUAL martingale shell
`Δ_1 = h_2 - tileOne h_1 ∈ V_2` satisfies:
1. **Strict `L^{3/2}` Contraction (`> 10%` below Barrier 19)**:
   `lpNorm (3 / 2) (taoK2Step (deltaHm 1)) < (94 / 100) * lpNorm (3 / 2) (deltaHm 1)`,
2. **Strict `L^2` Expansion (already at `m = 1 → 2`)**:
   `lpNorm 2 (deltaHm 1) < lpNorm 2 (taoK2Step (deltaHm 1))`,
3. **Global `L^2` Blowup**: `Filter.Tendsto secondMoment Filter.atTop Filter.atTop` (`h_∞ ∉ L^2(ℤ_3)`). -/
theorem wall1_deltaHm_scaling_dichotomy :
    (∀ y : Fin (3 ^ 2), projPrev 2 (by decide) (deltaHm 1) y = 0) ∧
    taoK2Step (deltaHm 1) = deltaHm 2 ∧
    lpNorm (3 / 2 : ℝ) (taoK2Step (deltaHm 1)) < (94 / 100 : ℝ) * lpNorm (3 / 2 : ℝ) (deltaHm 1) ∧
    lpNorm 2 (deltaHm 1) < lpNorm 2 (taoK2Step (deltaHm 1)) ∧
    Filter.Tendsto secondMoment Filter.atTop Filter.atTop := by
  have hk2 : taoK2Step (deltaHm 1) = deltaHm 2 := taoK2Step_deltaHm (m := 1) le_rfl
  -- Part A: Strict `L^{3/2}` contraction (`< 94/100`)
  have hl32_d1_gt : (2903 / 9000 : ℝ) < lpMeanPow (3 / 2 : ℝ) (deltaHm 1) := by
    rw [deltaHm_one_eq_cert]
    unfold lpMeanPow taoHaarAvg
    have hsum_gt : ∑ y : Fin 9, d1Pow32Lo y < ∑ y : Fin 9, |d1Cert y| ^ ((3 : ℝ) / 2) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun y _ => d1_pow32_gt y
    have hsum_lo : ∑ y : Fin 9, d1Pow32Lo y = (2903 / 1000 : ℝ) := by
      rw [Finset.sum_fin_eq_sum_range]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, d1Pow32Lo]
      norm_num
    change (2903 / 9000 : ℝ) < 1 / ((3 ^ 2 : ℕ) : ℝ) * ∑ y : Fin 9, |d1Cert y| ^ ((3 : ℝ) / 2)
    have hpow9 : ((3 ^ 2 : ℕ) : ℝ) = 9 := by norm_num
    rw [hpow9]
    linarith
  have hl32_d2_lt : lpMeanPow (3 / 2 : ℝ) (deltaHm 2) < (7885 / 27000 : ℝ) := by
    rw [deltaHm_two_eq_cert]
    unfold lpMeanPow taoHaarAvg
    have hsum_lt : ∑ y : Fin 27, |d2Cert y| ^ ((3 : ℝ) / 2) < ∑ y : Fin 27, d2Pow32Hi y :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun y _ => d2_pow32_lt y
    have hsum_hi : ∑ y : Fin 27, d2Pow32Hi y = (7885 / 1000 : ℝ) := by
      rw [Finset.sum_fin_eq_sum_range]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, d2Pow32Hi]
      norm_num
    change 1 / ((3 ^ 3 : ℕ) : ℝ) * ∑ y : Fin 27, |d2Cert y| ^ ((3 : ℝ) / 2) < (7885 / 27000 : ℝ)
    have hpow27 : ((3 ^ 3 : ℕ) : ℝ) = 27 := by norm_num
    rw [hpow27]
    linarith
  have hl32_contr : lpNorm (3 / 2 : ℝ) (taoK2Step (deltaHm 1)) <
      (94 / 100 : ℝ) * lpNorm (3 / 2 : ℝ) (deltaHm 1) := by
    rw [hk2]
    have h911 : (911 / 1000 : ℝ) < (94 / 100 : ℝ) ^ ((3 : ℝ) / 2) :=
      rpow_three_halves_gt (by norm_num) (by norm_num) (by norm_num)
    have hmp : lpMeanPow (3 / 2 : ℝ) (deltaHm 2) <
        (94 / 100 : ℝ) ^ ((3 : ℝ) / 2) * lpMeanPow (3 / 2 : ℝ) (deltaHm 1) := by
      have h1 : (7885 / 27000 : ℝ) < (911 / 1000 : ℝ) * (2903 / 9000 : ℝ) := by norm_num
      have h2 : (911 / 1000 : ℝ) * (2903 / 9000 : ℝ) <
          (94 / 100 : ℝ) ^ ((3 : ℝ) / 2) * lpMeanPow (3 / 2 : ℝ) (deltaHm 1) := by
        calc (911 / 1000 : ℝ) * (2903 / 9000 : ℝ)
            < (94 / 100 : ℝ) ^ ((3 : ℝ) / 2) * (2903 / 9000 : ℝ) :=
              mul_lt_mul_of_pos_right h911 (by norm_num)
          _ < (94 / 100 : ℝ) ^ ((3 : ℝ) / 2) * lpMeanPow (3 / 2 : ℝ) (deltaHm 1) :=
              mul_lt_mul_of_pos_left hl32_d1_gt (Real.rpow_pos_of_pos (by norm_num) _)
      linarith
    unfold lpNorm
    have hlt := Real.rpow_lt_rpow (lpMeanPow_nonneg _ _) hmp (by norm_num : (0 : ℝ) < 1 / (3 / 2 : ℝ))
    rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (lpMeanPow_nonneg _ _),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 94 / 100),
      show ((3 : ℝ) / 2) * (1 / ((3 : ℝ) / 2)) = 1 by norm_num, Real.rpow_one] at hlt
    exact hlt
  -- Part B: Strict `L^2` expansion (`‖Δ_1‖_2 < ‖Δ_2‖_2`)
  have hl2_d1 : lpMeanPow 2 (deltaHm 1) = (18822 / 67963 : ℝ) := by
    rw [deltaHm_one_eq_cert]
    unfold lpMeanPow taoHaarAvg
    simp_rw [Real.rpow_two, sq_abs]
    change 1 / ((3 ^ 2 : ℕ) : ℝ) * ∑ y : Fin 9, (d1Cert y) ^ 2 = (18822 / 67963 : ℝ)
    rw [Finset.sum_fin_eq_sum_range]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, d1Cert]
    norm_num
  have hl2_d2_gt : (18822 / 67963 : ℝ) < lpMeanPow 2 (deltaHm 2) := by
    rw [deltaHm_two_eq_cert]
    unfold lpMeanPow taoHaarAvg
    simp_rw [Real.rpow_two]
    have hsum_le : ∑ y : Fin 27, (d2AbsLo y) ^ 2 ≤ ∑ y : Fin 27, |d2Cert y| ^ 2 := by
      refine Finset.sum_le_sum fun y _ => ?_
      have hnn : 0 ≤ d2AbsLo y := by fin_cases y <;> norm_num [d2AbsLo]
      exact pow_le_pow_left₀ hnn (d2_abs_bounds y).1 2
    have hsum_lo : ∑ y : Fin 27, (d2AbsLo y) ^ 2 = (751943698 / 100000000 : ℝ) := by
      rw [Finset.sum_fin_eq_sum_range]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, d2AbsLo]
      norm_num
    change (18822 / 67963 : ℝ) < 1 / ((3 ^ 3 : ℕ) : ℝ) * ∑ y : Fin 27, |d2Cert y| ^ 2
    have hpow27 : ((3 ^ 3 : ℕ) : ℝ) = 27 := by norm_num
    rw [hpow27]
    linarith
  have hl2_exp : lpNorm 2 (deltaHm 1) < lpNorm 2 (taoK2Step (deltaHm 1)) := by
    rw [hk2]
    unfold lpNorm
    exact Real.rpow_lt_rpow (lpMeanPow_nonneg _ _) (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)
  exact ⟨deltaHm_projPrev_zero 1, hk2, hl32_contr, hl2_exp, wall1_barrier13_L2_blowup⟩

/-! ### 4.3 Exponential `3^{+r/2}` Low-Archimedean Band Separation (`[CG1]` + `[CJ1]`) -/

/-- Exact low-Archimedean-band `L^2` spectral energy on `{ξ : ZMod (3^m) | circDist m ξ < K}`. -/
noncomputable def lowBandEnergyNat (m K : ℕ) (f : Fin (3 ^ m) → ℝ) : ℝ :=
  ∑ ξ ∈ (Finset.univ : Finset (ZMod (3 ^ m))).filter (fun ξ => circDist m ξ < K),
    ‖dft3Avg m f ξ‖ ^ 2

/-- Coherent block indicator on `[0, 3^(q-1))` inside `Fin (3^(2*q))`. -/
def blockIndicator (q : ℕ) : Fin (3 ^ (2 * q)) → ℝ :=
  fun y => if y.val < 3 ^ (q - 1) then (1 : ℝ) else 0

/-- Coherent single-shell block wave in `V_{2*q}` (`r = 2*q`). -/
noncomputable def blockWave (q : ℕ) (hq : 1 ≤ q) : Fin (3 ^ (2 * q)) → ℝ :=
  projVrAt (2 * q) (by omega) (blockIndicator q)

/-- Exact total `L^2` energy of `blockWave q hq`: `(2/3) * 3^(q-1) / 3^(2*q) = (2/9) / 3^q`. -/
theorem lpMeanPow_two_blockWave (q : ℕ) (hq : 1 ≤ q) :
    lpMeanPow 2 (blockWave q hq) =
      (2 / 3 : ℝ) * (((3 ^ (q - 1) : ℕ) : ℝ) / ((3 ^ (2 * q) : ℕ) : ℝ)) := by
  have hle_exp : 3 ^ (q - 1) ≤ 3 ^ (2 * q - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hdisj : ∀ y₁ y₂ : Fin (3 ^ (2 * q)), y₁ ≠ y₂ →
      y₁.val % 3 ^ (2 * q - 1) = y₂.val % 3 ^ (2 * q - 1) →
      blockIndicator q y₁ = 0 ∨ blockIndicator q y₂ = 0 := by
    intro y₁ y₂ hne hmod
    by_contra hboth
    push Not at hboth
    have h1 : y₁.val < 3 ^ (q - 1) := by
      unfold blockIndicator at hboth; by_contra hge; simp [hge] at hboth
    have h2 : y₂.val < 3 ^ (q - 1) := by
      unfold blockIndicator at hboth; by_contra hge; simp [hge] at hboth
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le h1 hle_exp),
        Nat.mod_eq_of_lt (lt_of_lt_of_le h2 hle_exp)] at hmod
    exact hne (Fin.ext hmod)
  unfold blockWave
  rw [lpMeanPow_projVrAt_of_atMostOnePerCoset (by omega) (by norm_num : (0 : ℝ) < 2) _ hdisj]
  have hc2 : (((2 : ℝ) / 3) ^ (2 : ℝ) + 2 * ((1 : ℝ) / 3) ^ (2 : ℝ)) = 2 / 3 := by
    rw [Real.rpow_two, Real.rpow_two]; norm_num
  rw [hc2]; congr 1
  unfold lpMeanPow taoHaarAvg blockIndicator
  have hterm : ∀ y : Fin (3 ^ (2 * q)),
      |if y.val < 3 ^ (q - 1) then (1 : ℝ) else 0| ^ (2 : ℝ) =
        if y.val < 3 ^ (q - 1) then (1 : ℝ) else 0 := by
    intro y; split_ifs <;> norm_num
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : ((Finset.univ : Finset (Fin (3 ^ (2 * q)))).filter (fun y => y.val < 3 ^ (q - 1))).card =
      3 ^ (q - 1) := by
    have hlt_pow : 3 ^ (q - 1) ≤ 3 ^ (2 * q) := Nat.pow_le_pow_right (by decide) (by omega)
    trans (Finset.univ : Finset (Fin (3 ^ (q - 1)))).card
    · symm
      refine Finset.card_bij (fun (j : Fin (3 ^ (q - 1))) _ => (⟨j.val, lt_of_lt_of_le j.isLt hlt_pow⟩ : Fin (3 ^ (2 * q)))) ?_ ?_ ?_
      · intro j _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, j.isLt⟩
      · intro a _ b _ heq; exact Fin.ext (Fin.mk.inj heq)
      · intro y hy; exact ⟨⟨y.val, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · rw [Finset.card_univ, Fintype.card_fin]
  rw [hcard]; ring

/-- Cardinality of the low-Archimedean ball `{ξ : ZMod (3^m) | circDist m ξ < K}` is at most `2 * K`. -/
theorem card_circDist_lt_le (m K : ℕ) :
    ((Finset.univ : Finset (ZMod (3 ^ m))).filter (fun ξ => circDist m ξ < K)).card ≤ 2 * K := by
  let S₁ : Finset (ZMod (3 ^ m)) := (Finset.range K).image (fun k : ℕ => (k : ZMod (3 ^ m)))
  let S₂ : Finset (ZMod (3 ^ m)) := (Finset.range K).image (fun k : ℕ => -((k : ℕ) : ZMod (3 ^ m)))
  have hsub : (Finset.univ : Finset (ZMod (3 ^ m))).filter (fun ξ => circDist m ξ < K) ⊆ S₁ ∪ S₂ := by
    intro ξ hξ
    have hlt : circDist m ξ < K := (Finset.mem_filter.mp hξ).2
    unfold circDist at hlt
    rw [Finset.mem_union]
    rcases lt_or_ge ξ.val K with h1 | h1
    · left; exact Finset.mem_image.mpr ⟨ξ.val, Finset.mem_range.mpr h1, ZMod.natCast_zmod_val ξ⟩
    · right
      have h2 : 3 ^ m - ξ.val < K := by omega
      refine Finset.mem_image.mpr ⟨3 ^ m - ξ.val, Finset.mem_range.mpr h2, ?_⟩
      have hle : ξ.val ≤ 3 ^ m := le_of_lt (ZMod.val_lt ξ)
      rw [Nat.cast_sub hle, ZMod.natCast_self, zero_sub, neg_neg, ZMod.natCast_zmod_val]
  calc ((Finset.univ : Finset (ZMod (3 ^ m))).filter (fun ξ => circDist m ξ < K)).card
      ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
    _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
    _ ≤ (Finset.range K).card + (Finset.range K).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * K := by rw [Finset.card_range]; omega

/-- **Exponential `3^{+r/2}` Low-Archimedean Band Separation (`[CG1]` + `[CJ1]`)**:
For EVERY `q ≥ 1` (`r = 2 * q`, low-frequency cutoff `B = 3^q = 3^{r/2}`):
1. The coherent single-shell block wave `blockWave q ∈ V_{2q}` concentrates **`≥ 1/12`** (`> 8.3%`)
   of its total `L^2` energy inside the low-Archimedean band `circDist (2*q) ξ < 3^q`;
2. Barrier 19's 100%-Fourier-flat shell `flatSpikeNegOne (2*q) ∈ V_{2q}` concentrates
   **`≤ 3 / 3^q`** (`= 3 · 3^{-r/2}`) of its total `L^2` energy in the exact same band;
3. Their low-band energy-fraction ratio is **`≥ 3^q / 36 = 3^{r/2} / 36`**, proving an
   unconditional exponential `3^{+r/2}` spectral separation between coherent low-band shells and
   100%-Fourier-flat shells! -/
theorem wall1_low_band_exponential_separation (q : ℕ) (hq : 1 ≤ q) :
    (∀ y, projPrev (2 * q) (by omega) (blockWave q hq) y = 0) ∧
    (0 < lpMeanPow 2 (blockWave q hq)) ∧
    ((1 / 12 : ℝ) * lpMeanPow 2 (blockWave q hq) ≤
      lowBandEnergyNat (2 * q) (3 ^ q) (blockWave q hq)) ∧
    (0 < lpMeanPow 2 (flatSpikeNegOne (2 * q) (by omega))) ∧
    (0 < lowBandEnergyNat (2 * q) (3 ^ q) (flatSpikeNegOne (2 * q) (by omega))) ∧
    (lowBandEnergyNat (2 * q) (3 ^ q) (flatSpikeNegOne (2 * q) (by omega)) ≤
      (3 / ((3 ^ q : ℕ) : ℝ)) * lpMeanPow 2 (flatSpikeNegOne (2 * q) (by omega))) ∧
    (((3 ^ q : ℕ) : ℝ) / 36 ≤
      (lowBandEnergyNat (2 * q) (3 ^ q) (blockWave q hq) / lpMeanPow 2 (blockWave q hq)) /
      (lowBandEnergyNat (2 * q) (3 ^ q) (flatSpikeNegOne (2 * q) (by omega)) /
        lpMeanPow 2 (flatSpikeNegOne (2 * q) (by omega)))) := by
  have h3q_pos : (0 : ℝ) < ((3 ^ q : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have h3q1_pos : (0 : ℝ) < ((3 ^ (q - 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have h32q_pos : (0 : ℝ) < ((3 ^ (2 * q) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have hpow_q : 3 ^ q = 3 * 3 ^ (q - 1) := by
    conv_lhs => rw [show q = (q - 1) + 1 by omega]; exact pow_succ' 3 (q - 1)
  have hpow_2q : 3 ^ (2 * q) = 3 ^ q * 3 ^ q := by
    rw [← pow_add, show q + q = 2 * q by omega]
  have hpow_2q_1 : 3 ^ (2 * q) = 3 * (3 ^ q * 3 ^ (q - 1)) := by
    rw [hpow_2q, hpow_q]; ring
  -- Part 1: Total energy of `blockWave q hq`
  have hblk_tot := lpMeanPow_two_blockWave q hq
  have hblk_pos : 0 < lpMeanPow 2 (blockWave q hq) := by rw [hblk_tot]; positivity
  -- Part 2: Lower bound on `lowBandEnergyNat (2*q) (3^q) (blockWave q hq)`
  let kIdx : Fin (3 ^ (q - 1)) → ℕ := fun j => 3 * (j.val / 2) + j.val % 2 + 1
  have hk_bounds : ∀ j : Fin (3 ^ (q - 1)),
      1 ≤ kIdx j ∧ 2 * kIdx j ≤ 3 ^ q - 1 ∧ ¬ 3 ∣ kIdx j := by
    intro j
    have hj : j.val ≤ 3 ^ (q - 1) - 1 := Nat.le_sub_one_of_lt j.isLt
    have hpos_q1 : 1 ≤ 3 ^ (q - 1) := Nat.one_le_pow _ 3 (by decide)
    have h2k : 2 * kIdx j ≤ 3 * j.val + 2 := by dsimp only [kIdx]; omega
    refine ⟨by dsimp only [kIdx]; omega, by omega, by dsimp only [kIdx]; omega⟩
  have hk_lt_half : ∀ j : Fin (3 ^ (q - 1)), 2 * kIdx j < 3 ^ (2 * q) := by
    intro j
    have h1 := (hk_bounds j).2.1
    have hle : 3 ^ q ≤ 3 ^ (2 * q) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpos_q : 1 ≤ 3 ^ q := Nat.one_le_pow _ 3 (by decide)
    omega
  have hk_inj : Function.Injective kIdx := by
    intro a b hab
    dsimp only [kIdx] at hab
    apply Fin.ext; omega
  let φ : Fin (3 ^ (q - 1)) × Bool → ZMod (3 ^ (2 * q)) := fun p =>
    if p.2 then (kIdx p.1 : ZMod (3 ^ (2 * q))) else -(kIdx p.1 : ZMod (3 ^ (2 * q)))
  have hφ_inj : Function.Injective φ := by
    intro ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ h
    have hval_pos : ∀ j : Fin (3 ^ (q - 1)), ((kIdx j : ℕ) : ZMod (3 ^ (2 * q))).val = kIdx j := fun j => by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := hk_lt_half j; omega)]
    have hval_neg : ∀ j : Fin (3 ^ (q - 1)), (-(kIdx j : ZMod (3 ^ (2 * q)))).val = 3 ^ (2 * q) - kIdx j := fun j => by
      have hne0 : (kIdx j : ZMod (3 ^ (2 * q))) ≠ 0 := by
        intro h0
        have hv := congrArg ZMod.val h0
        rw [hval_pos j, ZMod.val_zero] at hv
        have := (hk_bounds j).1; omega
      rw [ZMod.neg_val, hval_pos j]
      simp only [hne0, ↓reduceIte]
    cases b₁ <;> cases b₂
    · simp only [φ, Bool.false_eq_true, ↓reduceIte, neg_inj] at h
      have hv := congrArg ZMod.val h
      rw [hval_pos j₁, hval_pos j₂] at hv
      exact Prod.ext (hk_inj hv) rfl
    · simp only [φ, Bool.false_eq_true, ↓reduceIte] at h
      have hv := congrArg ZMod.val h
      rw [hval_neg j₁, hval_pos j₂] at hv
      have := hk_lt_half j₁; have := hk_lt_half j₂; omega
    · simp only [φ, Bool.false_eq_true, ↓reduceIte] at h
      have hv := congrArg ZMod.val h
      rw [hval_pos j₁, hval_neg j₂] at hv
      have := hk_lt_half j₁; have := hk_lt_half j₂; omega
    · simp only [φ, ↓reduceIte] at h
      have hv := congrArg ZMod.val h
      rw [hval_pos j₁, hval_pos j₂] at hv
      exact Prod.ext (hk_inj hv) rfl
  have hφ_low : ∀ p : Fin (3 ^ (q - 1)) × Bool, circDist (2 * q) (φ p) < 3 ^ q := by
    intro ⟨j, b⟩
    have hpos_cd : circDist (2 * q) (kIdx j : ZMod (3 ^ (2 * q))) < 3 ^ q := by
      unfold circDist
      have hval : ((kIdx j : ℕ) : ZMod (3 ^ (2 * q))).val = kIdx j := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := hk_lt_half j; omega)]
      rw [hval]
      have h1 := (hk_bounds j).2.1
      have hpos_q : 1 ≤ 3 ^ q := Nat.one_le_pow _ 3 (by decide)
      exact lt_of_le_of_lt (min_le_left _ _) (by omega)
    cases b
    · simpa only [φ, Bool.false_eq_true, ↓reduceIte, circDist_neg] using hpos_cd
    · simpa only [φ, ↓reduceIte] using hpos_cd
  have hnorm_pos_k : ∀ j : Fin (3 ^ (q - 1)),
      ((3 ^ (q - 1) : ℕ) : ℝ) / (2 * ((3 ^ (2 * q) : ℕ) : ℝ)) ≤
        ‖dft3Avg (2 * q) (blockWave q hq) (kIdx j : ZMod (3 ^ (2 * q)))‖ := by
    intro j
    let ξ : ZMod (3 ^ (2 * q)) := (kIdx j : ZMod (3 ^ (2 * q)))
    have hξ_val : ξ.val = kIdx j := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := hk_lt_half j; omega)]
    have hξ_ndvd : ¬ 3 ∣ ξ.val := by rw [hξ_val]; exact (hk_bounds j).2.2
    have hsub : dft3Avg (2 * q) (blockWave q hq) ξ = dft3Avg (2 * q) (blockIndicator q) ξ := by
      unfold blockWave
      rw [show projVrAt (2 * q) (by omega) (blockIndicator q) =
          fun y => blockIndicator q y - projPrev (2 * q) (by omega) (blockIndicator q) y from rfl,
        dft3Avg_sub, dft3Avg_projPrev_of_not_three_dvd (by omega) _ hξ_ndvd, sub_zero]
    rw [hsub]
    -- Compute `dft3Avg (2*q) (blockIndicator q) ξ` as `(3^(2*q))⁻¹ * ∑ y : Fin (3^(q-1)), e3 (2*q) (kIdx j * y)`!
    have hsum_eq : dft3 (2 * q) (toZModC (2 * q) (blockIndicator q)) ξ =
        ∑ y : Fin (3 ^ (q - 1)), e3 (2 * q) (((kIdx j * y.val : ℕ) : ZMod (3 ^ (2 * q)))) := by
      unfold dft3
      have hterm : ∀ x : ZMod (3 ^ (2 * q)),
          toZModC (2 * q) (blockIndicator q) x * e3 (2 * q) (ξ * x) =
          if x.val < 3 ^ (q - 1) then e3 (2 * q) (ξ * x) else 0 := by
        intro x
        unfold toZModC blockIndicator
        change ((if x.val < 3 ^ (q - 1) then (1 : ℝ) else 0 : ℝ) : ℂ) * e3 (2 * q) (ξ * x) = _
        by_cases hx : x.val < 3 ^ (q - 1)
        · simp only [hx, ↓reduceIte, Complex.ofReal_one, one_mul]
        · simp only [hx, ↓reduceIte, Complex.ofReal_zero, zero_mul]
      simp_rw [hterm, ← Finset.sum_filter]
      symm
      have hlt_pow : 3 ^ (q - 1) ≤ 3 ^ (2 * q) := Nat.pow_le_pow_right (by decide) (by omega)
      refine Finset.sum_bij (fun (y : Fin (3 ^ (q - 1))) _ => (y.val : ZMod (3 ^ (2 * q)))) ?_ ?_ ?_ ?_
      · intro y _
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le y.isLt hlt_pow)]; exact y.isLt
      · intro a _ b _ heq
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le a.isLt hlt_pow),
            ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le b.isLt hlt_pow)] at hv
        exact Fin.ext hv
      · intro x hx
        have hlt : x.val < 3 ^ (q - 1) := (Finset.mem_filter.mp hx).2
        exact ⟨⟨x.val, hlt⟩, Finset.mem_univ _, ZMod.natCast_zmod_val x⟩
      · intro y _
        congr 1; push_cast; rfl
    -- Lower bound real part of EVERY term by `cos(π/3) = 1/2`!
    have hre_ge : ∀ y : Fin (3 ^ (q - 1)),
        (1 / 2 : ℝ) ≤ (e3 (2 * q) (((kIdx j * y.val : ℕ) : ZMod (3 ^ (2 * q))))).re := by
      intro y
      rw [e3_natCast]
      let θ : ℝ := 2 * Real.pi * ((kIdx j * y.val : ℕ) : ℝ) / ((3 ^ (2 * q) : ℕ) : ℝ)
      have hexp_eq : 2 * Real.pi * Complex.I * ((kIdx j * y.val : ℕ) : ℂ) / ((3 ^ (2 * q) : ℕ) : ℂ) =
          (θ : ℂ) * Complex.I := by
        dsimp only [θ]; push_cast; ring
      rw [hexp_eq, Complex.exp_ofReal_mul_I_re]
      have hθ_nn : 0 ≤ θ := by dsimp only [θ]; positivity
      have hprod_le : 6 * (kIdx j * y.val) ≤ 3 ^ (2 * q) := by
        have h2k : 2 * kIdx j ≤ 3 ^ q := by have := (hk_bounds j).2.1; omega
        have hy : y.val ≤ 3 ^ (q - 1) := le_of_lt y.isLt
        have h1 : 2 * kIdx j * y.val ≤ 3 ^ q * 3 ^ (q - 1) := Nat.mul_le_mul h2k hy
        rw [hpow_2q_1]; linarith
      have hθ_le : θ ≤ Real.pi / 3 := by
        dsimp only [θ]
        rw [div_le_div_iff₀ h32q_pos (by norm_num : (0 : ℝ) < 3)]
        have hprodR : (6 : ℝ) * ((kIdx j * y.val : ℕ) : ℝ) ≤ ((3 ^ (2 * q) : ℕ) : ℝ) := by
          exact_mod_cast hprod_le
        nlinarith [Real.pi_pos]
      have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hθ_nn (by linarith [Real.pi_pos]) hθ_le
      rwa [Real.cos_pi_div_three] at hcos
    have hsum_re : ((3 ^ (q - 1) : ℕ) : ℝ) / 2 ≤
        (dft3 (2 * q) (toZModC (2 * q) (blockIndicator q)) ξ).re := by
      rw [hsum_eq, Complex.re_sum]
      calc ((3 ^ (q - 1) : ℕ) : ℝ) / 2
          = ∑ _y : Fin (3 ^ (q - 1)), (1 / 2 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ ∑ y : Fin (3 ^ (q - 1)), (e3 (2 * q) (((kIdx j * y.val : ℕ) : ZMod (3 ^ (2 * q))))).re :=
            Finset.sum_le_sum fun y _ => hre_ge y
    have hnorm_sum : ((3 ^ (q - 1) : ℕ) : ℝ) / 2 ≤
        ‖dft3 (2 * q) (toZModC (2 * q) (blockIndicator q)) ξ‖ :=
      le_trans hsum_re (Complex.re_le_norm _)
    unfold dft3Avg
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc ((3 ^ (q - 1) : ℕ) : ℝ) / (2 * ((3 ^ (2 * q) : ℕ) : ℝ))
        = ((3 ^ (2 * q) : ℕ) : ℝ)⁻¹ * (((3 ^ (q - 1) : ℕ) : ℝ) / 2) := by ring
      _ ≤ ((3 ^ (2 * q) : ℕ) : ℝ)⁻¹ * ‖dft3 (2 * q) (toZModC (2 * q) (blockIndicator q)) ξ‖ :=
          mul_le_mul_of_nonneg_left hnorm_sum (inv_nonneg.mpr h32q_pos.le)
  have hnorm_φ : ∀ p : Fin (3 ^ (q - 1)) × Bool,
      ((3 ^ (q - 1) : ℕ) : ℝ) / (2 * ((3 ^ (2 * q) : ℕ) : ℝ)) ≤
        ‖dft3Avg (2 * q) (blockWave q hq) (φ p)‖ := by
    intro ⟨j, b⟩
    cases b
    · simp only [φ, Bool.false_eq_true, ↓reduceIte, dft3Avg_neg, RCLike.norm_conj]
      exact hnorm_pos_k j
    · simp only [φ, ↓reduceIte]; exact hnorm_pos_k j
  have hblk_low : (1 / 12 : ℝ) * lpMeanPow 2 (blockWave q hq) ≤
      lowBandEnergyNat (2 * q) (3 ^ q) (blockWave q hq) := by
    unfold lowBandEnergyNat
    let img : Finset (ZMod (3 ^ (2 * q))) := Finset.univ.image φ
    have himg_sub : img ⊆ (Finset.univ : Finset (ZMod (3 ^ (2 * q)))).filter (fun ξ => circDist (2 * q) ξ < 3 ^ q) := by
      intro ξ hξ
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hξ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ_low p⟩
    have hsum_img : ∑ ξ ∈ img, ‖dft3Avg (2 * q) (blockWave q hq) ξ‖ ^ 2 ≤
        ∑ ξ ∈ (Finset.univ : Finset (ZMod (3 ^ (2 * q)))).filter (fun ξ => circDist (2 * q) ξ < 3 ^ q),
          ‖dft3Avg (2 * q) (blockWave q hq) ξ‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => sq_nonneg _
    have hsum_ge : (((2 * 3 ^ (q - 1) : ℕ) : ℝ)) *
        (((3 ^ (q - 1) : ℕ) : ℝ) / (2 * ((3 ^ (2 * q) : ℕ) : ℝ))) ^ 2 ≤
        ∑ ξ ∈ img, ‖dft3Avg (2 * q) (blockWave q hq) ξ‖ ^ 2 := by
      rw [Finset.sum_image (fun a _ b _ h => hφ_inj h)]
      calc (((2 * 3 ^ (q - 1) : ℕ) : ℝ)) * (((3 ^ (q - 1) : ℕ) : ℝ) / (2 * ((3 ^ (2 * q) : ℕ) : ℝ))) ^ 2
          = ∑ _p : Fin (3 ^ (q - 1)) × Bool,
              (((3 ^ (q - 1) : ℕ) : ℝ) / (2 * ((3 ^ (2 * q) : ℕ) : ℝ))) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_mul]
            norm_num; ring
        _ ≤ ∑ p : Fin (3 ^ (q - 1)) × Bool, ‖dft3Avg (2 * q) (blockWave q hq) (φ p)‖ ^ 2 :=
            Finset.sum_le_sum fun p _ => pow_le_pow_left₀ (by positivity) (hnorm_φ p) 2
    have hident : (1 / 12 : ℝ) * lpMeanPow 2 (blockWave q hq) =
        (((2 * 3 ^ (q - 1) : ℕ) : ℝ)) *
          (((3 ^ (q - 1) : ℕ) : ℝ) / (2 * ((3 ^ (2 * q) : ℕ) : ℝ))) ^ 2 := by
      rw [hblk_tot]
      have hR : ((3 ^ (2 * q) : ℕ) : ℝ) = 9 * ((3 ^ (q - 1) : ℕ) : ℝ) ^ 2 := by
        have hN : 3 ^ (2 * q) = 9 * (3 ^ (q - 1)) ^ 2 := by
          rw [hpow_2q, hpow_q]; ring
        exact_mod_cast hN
      rw [hR, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [h3q1_pos.ne']
      ring
    linarith
  -- Part 3: Exact total energy and low-band energy upper bound for `flatSpikeNegOne (2*q)`
  have hflat_tot : lpMeanPow 2 (flatSpikeNegOne (2 * q) (by omega)) =
      (2 / 3 : ℝ) * ((3 ^ (2 * q) : ℕ) : ℝ)⁻¹ := by
    rw [← dft3Avg_plancherel]
    have hsum : ∑ ξ : ZMod (3 ^ (2 * q)), ‖dft3Avg (2 * q) (flatSpikeNegOne (2 * q) (by omega)) ξ‖ ^ 2 =
        ∑ ξ ∈ (Finset.univ : Finset (ZMod (3 ^ (2 * q)))).filter (fun ξ => ¬ 3 ∣ ξ.val),
          (((3 ^ (2 * q) : ℕ) : ℝ)⁻¹) ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      unfold flatSpikeNegOne
      by_cases h3 : 3 ∣ ξ.val
      · simp only [h3, not_true_eq_false, ↓reduceIte,
          dft3Avg_projVrAt_spikeAt_zero_of_three_dvd (by omega) _ h3, norm_zero,
          zero_pow (by decide : (2 : ℕ) ≠ 0)]
      · simp only [h3, not_false_eq_true, ↓reduceIte,
          norm_dft3Avg_projVrAt_spikeAt_of_not_three_dvd (by omega) _ h3]
    rw [hsum, Finset.sum_const, card_primitive_ZMod_three_pow (by omega), nsmul_eq_mul]
    have hpow2q1 : ((3 ^ (2 * q) : ℕ) : ℝ) = 3 * ((3 ^ (2 * q - 1) : ℕ) : ℝ) := by
      have hN : 3 ^ (2 * q) = 3 * 3 ^ (2 * q - 1) := by
        conv_lhs => rw [show 2 * q = (2 * q - 1) + 1 by omega]; exact pow_succ' 3 (2 * q - 1)
      exact_mod_cast hN
    rw [Nat.cast_mul, Nat.cast_ofNat, hpow2q1]
    have h3m1_ne : ((3 ^ (2 * q - 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pow_pos (by decide)).ne'
    field_simp [h3m1_ne]
  have hflat_pos : 0 < lpMeanPow 2 (flatSpikeNegOne (2 * q) (by omega)) := by
    rw [hflat_tot]; positivity
  have hflat_low_pos : 0 < lowBandEnergyNat (2 * q) (3 ^ q) (flatSpikeNegOne (2 * q) (by omega)) := by
    unfold lowBandEnergyNat
    have hgt1 : 1 < 3 ^ (2 * q) := by
      have : 3 ^ 2 ≤ 3 ^ (2 * q) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have h1val : (1 : ZMod (3 ^ (2 * q))).val = 1 := by
      rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt hgt1]
    have h1_mem : (1 : ZMod (3 ^ (2 * q))) ∈
        (Finset.univ : Finset (ZMod (3 ^ (2 * q)))).filter (fun ξ => circDist (2 * q) ξ < 3 ^ q) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      unfold circDist
      rw [h1val]
      have h3ge : 3 ≤ 3 ^ q := by
        have : 3 ^ 1 ≤ 3 ^ q := Nat.pow_le_pow_right (by decide) hq; omega
      exact lt_of_le_of_lt (min_le_left _ _) (by omega)
    have h1_ndvd : ¬ 3 ∣ (1 : ZMod (3 ^ (2 * q))).val := by
      rw [h1val]; decide
    have hterm_pos : 0 < ‖dft3Avg (2 * q) (flatSpikeNegOne (2 * q) (by omega)) 1‖ ^ 2 := by
      unfold flatSpikeNegOne
      rw [norm_dft3Avg_projVrAt_spikeAt_of_not_three_dvd (by omega) _ h1_ndvd]
      positivity
    exact lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (f := fun ξ => ‖dft3Avg (2 * q) (flatSpikeNegOne (2 * q) (by omega)) ξ‖ ^ 2)
        (fun _ _ => sq_nonneg _) h1_mem)
  have hflat_low_le : lowBandEnergyNat (2 * q) (3 ^ q) (flatSpikeNegOne (2 * q) (by omega)) ≤
      (3 / ((3 ^ q : ℕ) : ℝ)) * lpMeanPow 2 (flatSpikeNegOne (2 * q) (by omega)) := by
    unfold lowBandEnergyNat
    have hpt : ∀ ξ : ZMod (3 ^ (2 * q)),
        ‖dft3Avg (2 * q) (flatSpikeNegOne (2 * q) (by omega)) ξ‖ ^ 2 ≤
          (((3 ^ (2 * q) : ℕ) : ℝ)⁻¹) ^ 2 := by
      intro ξ; unfold flatSpikeNegOne
      by_cases h3 : 3 ∣ ξ.val
      · rw [dft3Avg_projVrAt_spikeAt_zero_of_three_dvd (by omega) _ h3, norm_zero, zero_pow (by decide)]
        positivity
      · rw [norm_dft3Avg_projVrAt_spikeAt_of_not_three_dvd (by omega) _ h3]
    calc ∑ ξ ∈ (Finset.univ : Finset (ZMod (3 ^ (2 * q)))).filter (fun ξ => circDist (2 * q) ξ < 3 ^ q),
            ‖dft3Avg (2 * q) (flatSpikeNegOne (2 * q) (by omega)) ξ‖ ^ 2
        ≤ ∑ _ξ ∈ (Finset.univ : Finset (ZMod (3 ^ (2 * q)))).filter (fun ξ => circDist (2 * q) ξ < 3 ^ q),
            (((3 ^ (2 * q) : ℕ) : ℝ)⁻¹) ^ 2 := Finset.sum_le_sum fun ξ _ => hpt ξ
      _ = (((Finset.univ : Finset (ZMod (3 ^ (2 * q)))).filter (fun ξ => circDist (2 * q) ξ < 3 ^ q)).card : ℝ) *
            (((3 ^ (2 * q) : ℕ) : ℝ)⁻¹) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * 3 ^ q : ℕ) : ℝ) * (((3 ^ (2 * q) : ℕ) : ℝ)⁻¹) ^ 2 := by
            have hcardR : (((Finset.univ : Finset (ZMod (3 ^ (2 * q)))).filter
                (fun ξ => circDist (2 * q) ξ < 3 ^ q)).card : ℝ) ≤ ((2 * 3 ^ q : ℕ) : ℝ) := by
              exact_mod_cast card_circDist_lt_le (2 * q) (3 ^ q)
            exact mul_le_mul_of_nonneg_right hcardR (sq_nonneg _)
      _ = (3 / ((3 ^ q : ℕ) : ℝ)) * lpMeanPow 2 (flatSpikeNegOne (2 * q) (by omega)) := by
            rw [hflat_tot]
            have h2qR : ((3 ^ (2 * q) : ℕ) : ℝ) = ((3 ^ q : ℕ) : ℝ) * ((3 ^ q : ℕ) : ℝ) := by
              exact_mod_cast hpow_2q
            rw [Nat.cast_mul, Nat.cast_ofNat, h2qR]
            field_simp [h3q_pos.ne']
  -- Part 4: Combine into `3^q / 36` exponential separation ratio!
  have hratio : ((3 ^ q : ℕ) : ℝ) / 36 ≤
      (lowBandEnergyNat (2 * q) (3 ^ q) (blockWave q hq) / lpMeanPow 2 (blockWave q hq)) /
      (lowBandEnergyNat (2 * q) (3 ^ q) (flatSpikeNegOne (2 * q) (by omega)) /
        lpMeanPow 2 (flatSpikeNegOne (2 * q) (by omega))) := by
    have hnum_ge : (1 / 12 : ℝ) ≤
        lowBandEnergyNat (2 * q) (3 ^ q) (blockWave q hq) / lpMeanPow 2 (blockWave q hq) :=
      (le_div_iff₀ hblk_pos).mpr hblk_low
    have hden_le : lowBandEnergyNat (2 * q) (3 ^ q) (flatSpikeNegOne (2 * q) (by omega)) /
        lpMeanPow 2 (flatSpikeNegOne (2 * q) (by omega)) ≤ 3 / ((3 ^ q : ℕ) : ℝ) :=
      (div_le_iff₀ hflat_pos).mpr hflat_low_le
    have hden_pos : 0 < lowBandEnergyNat (2 * q) (3 ^ q) (flatSpikeNegOne (2 * q) (by omega)) /
        lpMeanPow 2 (flatSpikeNegOne (2 * q) (by omega)) := div_pos hflat_low_pos hflat_pos
    rw [le_div_iff₀ hden_pos]
    calc ((3 ^ q : ℕ) : ℝ) / 36 *
            (lowBandEnergyNat (2 * q) (3 ^ q) (flatSpikeNegOne (2 * q) (by omega)) /
              lpMeanPow 2 (flatSpikeNegOne (2 * q) (by omega)))
        ≤ ((3 ^ q : ℕ) : ℝ) / 36 * (3 / ((3 ^ q : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hden_le (by positivity)
      _ = 1 / 12 := by field_simp [h3q_pos.ne']; ring
      _ ≤ lowBandEnergyNat (2 * q) (3 ^ q) (blockWave q hq) / lpMeanPow 2 (blockWave q hq) := hnum_ge
  exact ⟨projPrev_projVrAt_eq_zero (by omega) _, hblk_pos, hblk_low,
    hflat_pos, hflat_low_pos, hflat_low_le, hratio⟩

end Part4MartingaleFourierAndScaling

/-!
===============================================================================
PART 5: MASTER CAPSTONE (`wall1_barriers_15_to_19_and_crt_decoupling_master`)
===============================================================================
-/

section Part5MasterCapstone

/-- **WALL-1 BARRIERS 15–19, EXACT CRT DECOUPLING, & MARTINGALE SCALING MASTER CAPSTONE**:
Unconditionally packages all four pillars in a single zero-assumption theorem on standard Lean
foundations (`{propext, Classical.choice, Quot.sound}`):
1. **Barrier 15 (`[CA1]`)**: Every finite-modulus positive weighted `L^p(w)` norm (`p > 1`) fails
   to contract `K^k` for BOTH `K_2` and `K_3^{Syr}` (`v = w^{-1/(p-1)}`).
2. **Barrier 16 (`[CD1]`)**: Positive Lasota–Yorke inequalities AND uniform `ker(P_m)` `L^p`
   contraction fail for ALL `p > 1`, `k ≥ 1`, `m ≥ 0` (for BOTH `K_2` and `K_3^{Syr}`), plus a
   concrete rational `ker(P_0)` witness `[-1, -1, 2]`.
3. **Barrier 17 (`[CF1]`)**: Single Haar shell `V_r` contraction AND every nonnegative `3`-adic
   Besov `B^s_{p,q}(ℤ_3)` (`s ≥ 0, p > 1`) contraction fail for BOTH `K_2` and `K_3^{Syr}`.
4. **Barrier 18 (`[CH1]`)**: High-Archimedean (`circDist < c · 3^{r/2}`) AND all-dyadic (`±2^j`)
   Fourier-excluded single shells STILL violate `L^p` contraction for BOTH `K_2` and `K_3^{Syr}`.
5. **Barrier 19 (`[CI1]`)**: Exact global `U^2` & `L^∞`-Fourier-flatness minimality, analytic
   all-`p > 1` expansion (`> 109/100` in `L^2`, `> 104/100` in `L^{3/2}` for all `r ≥ 2`), and the
   exact `r = 1` pure-phase dichotomy between identical-magnitude shells `g₁` and `g₀`.
6. **Exact Finite-Time `mod (3^d · m)` CRT Decoupling (`[CD3]`)**: `syrMeasure d y = aSyrDensity 3 d y / 3^d`,
   exact product stationarity `piProd`, exact `t ≥ d` uniform decoupling (`L^1 = 0`), exact nonzero
   complex spectrum equivalence `Spec(P_{3^d m}) \ {0} = Spec(K_m) \ {0}`, and geometric `L^1`
   convergence at the exact `K_m` rate for all `5 ≤ m`, `Nat.Coprime m 6`.
7. **Martingale Fourier Anatomy, `Δ_1 → Δ_2` Physical-Space Scaling (`p = 3/2` vs `p_c = 2`),
   & Exponential `3^{+r/2}` Low-Archimedean Band Separation (`[CG1]` + `[CJ1]`)**:
   Exact projective Fourier system on `3 ∣ ξ`, primitive support of `Δ_m`, exact intertwining
   `K_2 Δ_m = Δ_{m+1}`, certified strict `L^{3/2}` contraction (`< 94/100`) vs `L^2` expansion on
   `Δ_1 ∈ V_2`, global `L^2` blowup, and exponential `3^q / 36` low-band separation for all `q ≥ 1`. -/
theorem wall1_barriers_15_to_19_and_crt_decoupling_master :
    -- (1) Barrier 15 (`[CA1]`): weighted `L^p(w)` no-go for `K_2` and `K_3^{Syr}`
    (∀ (spec : Wall1OpSpec), spec.r2 = 2 → spec.c2 = 1 →
      ∀ {m k : ℕ}, 1 ≤ k → ∀ {p : ℝ}, 1 < p → ∀ {w : Fin (3 ^ m) → ℝ}, (∀ x, 0 < w x) →
        ∃ v : Fin (3 ^ m) → ℝ,
          (∀ x, 0 < v x) ∧ 0 < weightedLpMeanPow p w v ∧
          weightedLpMeanPow p w v < weightedLpMeanPow p (tilePow k w) (wall1Iter spec k v)) ∧
    -- (2) Barrier 16 (`[CD1]`): Lasota–Yorke, `ker(P_m)`, and concrete `ker(P_0)` witness
    ((∀ {p : ℝ}, 1 < p → ∀ {k : ℕ}, 1 ≤ k → ∀ (α C : ℝ), α < wall1Moment k2Spec k p → 0 ≤ C →
        ∃ (d : ℕ) (f : Fin (3 ^ d) → ℝ), 1 ≤ d ∧ (∀ y, 0 ≤ f y) ∧ 0 < lpNorm p f ∧
          α * lpMeanPow p f + C * (taoHaarAvg f) ^ p < lpMeanPow p (k2Iter k f)) ∧
     (∀ {p : ℝ}, 1 < p → ∀ {k : ℕ}, 1 ≤ k → ∀ (α C : ℝ), α < wall1Moment syr3Spec k p → 0 ≤ C →
        ∃ (d : ℕ) (f : Fin (3 ^ d) → ℝ), 1 ≤ d ∧ (∀ y, 0 ≤ f y) ∧ 0 < lpNorm p f ∧
          α * lpMeanPow p f + C * (taoHaarAvg f) ^ p < lpMeanPow p (wall1Iter syr3Spec k f)) ∧
     (∀ {p : ℝ}, 1 < p → ∀ {k : ℕ}, 1 ≤ k → ∀ (m : ℕ) {γ : ℝ}, γ < (wall1Moment k2Spec k p) ^ (1 / p) →
        ∃ (d : ℕ) (hmd : m < d) (g : Fin (3 ^ d) → ℝ),
          (∀ y, projMod m d (le_of_lt hmd) g y = 0) ∧ 0 < lpNorm p g ∧
          γ * lpNorm p g < lpNorm p (k2Iter k g)) ∧
     (∀ {p : ℝ}, 1 < p → ∀ {k : ℕ}, 1 ≤ k → ∀ (m : ℕ) {γ : ℝ}, γ < (wall1Moment syr3Spec k p) ^ (1 / p) →
        ∃ (d : ℕ) (hmd : m < d) (g : Fin (3 ^ d) → ℝ),
          (∀ y, projMod m d (le_of_lt hmd) g y = 0) ∧ 0 < lpNorm p g ∧
          γ * lpNorm p g < lpNorm p (wall1Iter syr3Spec k g)) ∧
     (taoHaarAvg concreteKerP0Witness = 0 ∧
      (∀ y : Fin (3 ^ 1), projPrev 1 (by decide) concreteKerP0Witness y = 0) ∧
      lpMeanPow 2 concreteKerP0Witness = 2 ∧
      lpMeanPow 2 (taoK2Step concreteKerP0Witness) = 3210 / 1387 ∧
      (107 / 100 : ℝ) * lpNorm 2 concreteKerP0Witness < lpNorm 2 (taoK2Step concreteKerP0Witness))) ∧
    -- (3) Barrier 17 (`[CF1]`): single-shell `V_r` and Besov `B^s_{p,q}(ℤ_3)` no-go (`K_2` & `K_3^{Syr}`)
    ((∀ {p : ℝ}, 1 < p → ∀ {k : ℕ}, 1 ≤ k → ∀ (r₀ : ℕ) {γ : ℝ}, γ < (wall1Moment k2Spec k p) ^ (1 / p) →
        ∃ (r : ℕ) (hr : 1 ≤ r) (g : Fin (3 ^ r) → ℝ), r₀ ≤ r ∧
          (∀ y, projPrev r hr g y = 0) ∧ (∀ y, projPrev (r + k) (by omega) (k2Iter k g) y = 0) ∧
          0 < lpNorm p g ∧ γ * lpNorm p g < lpNorm p (k2Iter k g)) ∧
     (∀ {s p : ℝ}, 0 ≤ s → 1 < p → ∀ {k : ℕ}, 1 ≤ k → ∀ (r₀ : ℕ) {γ : ℝ},
        γ < (3 : ℝ) ^ (s * (k : ℝ)) * (wall1Moment k2Spec k p) ^ (1 / p) →
        1 < (3 : ℝ) ^ (s * (k : ℝ)) * (wall1Moment k2Spec k p) ^ (1 / p) ∧
        ∃ (r : ℕ) (hr : 1 ≤ r) (g : Fin (3 ^ r) → ℝ), r₀ ≤ r ∧
          (∀ y, projPrev r hr g y = 0) ∧ (∀ y, projPrev (r + k) (by omega) (k2Iter k g) y = 0) ∧
          0 < besovShellNorm s p r g ∧ γ * besovShellNorm s p r g < besovShellNorm s p (r + k) (k2Iter k g)) ∧
     (∀ {s p : ℝ}, 0 ≤ s → 1 < p → ∀ {k : ℕ}, 1 ≤ k → ∀ (r₀ : ℕ) {γ : ℝ},
        γ < (3 : ℝ) ^ (s * (k : ℝ)) * (wall1Moment syr3Spec k p) ^ (1 / p) →
        1 < (3 : ℝ) ^ (s * (k : ℝ)) * (wall1Moment syr3Spec k p) ^ (1 / p) ∧
        ∃ (r : ℕ) (hr : 1 ≤ r) (g : Fin (3 ^ r) → ℝ), r₀ ≤ r ∧
          (∀ y, projPrev r hr g y = 0) ∧ (∀ y, projPrev (r + k) (by omega) (wall1Iter syr3Spec k g) y = 0) ∧
          0 < besovShellNorm s p r g ∧
          γ * besovShellNorm s p r g < besovShellNorm s p (r + k) (wall1Iter syr3Spec k g))) ∧
    -- (4) Barrier 18 (`[CH1]`): `c · 3^{r/2}` low-Archimedean + all-dyadic `{±2^j}` exclusion no-go
    ((∀ {p : ℝ}, 1 < p → ∀ {k : ℕ}, 1 ≤ k → ∀ (c : ℝ) (r₀ : ℕ) {γ : ℝ},
        γ < (wall1Moment k2Spec k p) ^ (1 / p) →
        ∃ (r : ℕ) (hr : 1 ≤ r) (g : Fin (3 ^ r) → ℝ), r₀ ≤ r ∧
          (∀ y, projPrev r hr g y = 0) ∧
          (∀ ξ : ZMod (3 ^ r), isLowFreq r (c * (3 : ℝ) ^ ((r : ℝ) / 2)) ξ → dft3Avg r g ξ = 0) ∧
          (∀ ξ : ZMod (3 ^ r), isDyadicFreq r ξ → dft3Avg r g ξ = 0) ∧
          0 < lpNorm p g ∧ γ * lpNorm p g < lpNorm p (k2Iter k g)) ∧
     (∀ {p : ℝ}, 1 < p → ∀ {k : ℕ}, 1 ≤ k → ∀ (c : ℝ) (r₀ : ℕ) {γ : ℝ},
        γ < (wall1Moment syr3Spec k p) ^ (1 / p) →
        ∃ (r : ℕ) (hr : 1 ≤ r) (g : Fin (3 ^ r) → ℝ), r₀ ≤ r ∧
          (∀ y, projPrev r hr g y = 0) ∧
          (∀ ξ : ZMod (3 ^ r), isLowFreq r (c * (3 : ℝ) ^ ((r : ℝ) / 2)) ξ → dft3Avg r g ξ = 0) ∧
          (∀ ξ : ZMod (3 ^ r), isDyadicFreq r ξ → dft3Avg r g ξ = 0) ∧
          0 < lpNorm p g ∧ γ * lpNorm p g < lpNorm p (wall1Iter syr3Spec k g))) ∧
    -- (5) Barrier 19 (`[CI1]`): 100%-Fourier-flat adversary (all `p > 1`, `r ≥ 2`, & `r = 1` phase dichotomy)
    ((∀ {p : ℝ}, 1 < p → ∀ {γ : ℝ}, γ < (barrier19LimitRatio p) ^ (1 / p) →
        1 < (barrier19LimitRatio p) ^ (1 / p) ∧
        ∃ R₀ : ℕ, ∃ (_ : 2 ≤ R₀), ∀ (r : ℕ) (hr : R₀ ≤ r),
          let hr1 : 1 ≤ r := by omega
          let g := flatSpikeNegOne r hr1
          (∀ y, projPrev r hr1 g y = 0) ∧
          (∀ ξ : ZMod (3 ^ r), 3 ∣ ξ.val → dft3Avg r g ξ = 0) ∧
          (∀ ξ : ZMod (3 ^ r), ¬ 3 ∣ ξ.val → ‖dft3Avg r g ξ‖ = ((3 ^ r : ℕ) : ℝ)⁻¹) ∧
          0 < lpNorm p g ∧
          γ * lpNorm p g < lpNorm p (taoK2Step g)) ∧
     (∀ {r : ℕ} (hr2 : 2 ≤ r),
        (109 / 100 : ℝ) * lpNorm 2 (flatSpikeNegOne r (by omega)) <
          lpNorm 2 (taoK2Step (flatSpikeNegOne r (by omega))) ∧
        (104 / 100 : ℝ) * lpNorm (3 / 2 : ℝ) (flatSpikeNegOne r (by omega)) <
          lpNorm (3 / 2 : ℝ) (taoK2Step (flatSpikeNegOne r (by omega)))) ∧
     (let g₁ := flatSpikeNegOne 1 (by decide)
      let g₀ := flatSpikeZero 1 (by decide)
      (∀ y, projPrev 1 (by decide) g₁ y = 0) ∧
      (∀ y, projPrev 1 (by decide) g₀ y = 0) ∧
      (∀ ξ : ZMod (3 ^ 1), ‖dft3Avg 1 g₁ ξ‖ = ‖dft3Avg 1 g₀ ξ‖) ∧
      (107 / 100 : ℝ) * lpNorm 2 g₁ < lpNorm 2 (taoK2Step g₁) ∧
      (102 / 100 : ℝ) * lpNorm (3 / 2 : ℝ) g₁ < lpNorm (3 / 2 : ℝ) (taoK2Step g₁) ∧
      lpNorm 2 (taoK2Step g₀) < (97 / 100 : ℝ) * lpNorm 2 g₀ ∧
      lpNorm (3 / 2 : ℝ) (taoK2Step g₀) < (88 / 100 : ℝ) * lpNorm (3 / 2 : ℝ) g₀)) ∧
    -- (6) Exact Finite-Time `mod (3^d * m)` CRT Decoupling (`[CD3]`)
    ((∀ d y, syrMeasure d y = aSyrDensity 3 d y / ((3 ^ d : ℕ) : ℝ)) ∧
     (∀ {d m : ℕ} (_ : Nat.Coprime m 6) [NeZero (3 ^ d * m)] [NeZero m],
        coupledSyrAdj d m (piProd d m) = piProd d m) ∧
     (∀ {d m : ℕ} (_ : Nat.Coprime m 6) [NeZero (3 ^ d * m)] [NeZero m] {t : ℕ}, d ≤ t →
        coupledSyrAdjIter d m t (modUnif (3 ^ d * m)) = piProd d m) ∧
     (∀ {d m : ℕ} (_ : Nat.Coprime m 6) [NeZero (3 ^ d * m)] [NeZero m] {lam : ℂ}, lam ≠ 0 →
        ((∃ f : ZMod (3 ^ d * m) → ℂ, f ≠ 0 ∧ coupledSyrOpC d m f = fun x => lam * f x) ↔
         (∃ g : ZMod m → ℂ, g ≠ 0 ∧ syrOpC m g = fun x => lam * g x))) ∧
     (∀ {d m : ℕ} (_ : 5 ≤ m) (_ : Nat.Coprime m 6) [NeZero (3 ^ d * m)] [NeZero m]
        {t : ℕ}, d ≤ t → ∀ {μ : ZMod (3 ^ d * m) → ℝ}, (∑ x : ZMod (3 ^ d * m), μ x = 1) →
        ∑ y : ZMod (3 ^ d * m), |coupledSyrAdjIter d m t μ y - piProd d m y| ≤
          Real.sqrt (m : ℝ) * (syrTwoStepRate m) ^ ((t - d) / 2) *
            l2Norm m (fun z => marginalM d m μ z - modUnif m z))) ∧
    -- (7) Martingale Fourier Anatomy, `Δ_1 → Δ_2` Scaling (`p = 3/2` vs `p_c = 2`), & `3^{+r/2}` Band Separation
    ((∀ m η, dft3Avg (m + 1) (hm (m + 1)) (3 * η) = dft3Avg m (hm m) (projThree m η)) ∧
     (∀ m η, dft3Avg (m + 1) (deltaHm m) (3 * η) = 0) ∧
     (∀ {m : ℕ}, 1 ≤ m → taoK2Step (deltaHm m) = deltaHm (m + 1)) ∧
     ((∀ y : Fin (3 ^ 2), projPrev 2 (by decide) (deltaHm 1) y = 0) ∧
      taoK2Step (deltaHm 1) = deltaHm 2 ∧
      lpNorm (3 / 2 : ℝ) (taoK2Step (deltaHm 1)) < (94 / 100 : ℝ) * lpNorm (3 / 2 : ℝ) (deltaHm 1) ∧
      lpNorm 2 (deltaHm 1) < lpNorm 2 (taoK2Step (deltaHm 1)) ∧
      Filter.Tendsto secondMoment Filter.atTop Filter.atTop) ∧
     (∀ (q : ℕ) (hq : 1 ≤ q),
        (1 / 12 : ℝ) * lpMeanPow 2 (blockWave q hq) ≤
          lowBandEnergyNat (2 * q) (3 ^ q) (blockWave q hq) ∧
        lowBandEnergyNat (2 * q) (3 ^ q) (flatSpikeNegOne (2 * q) (by omega)) ≤
          (3 / ((3 ^ q : ℕ) : ℝ)) * lpMeanPow 2 (flatSpikeNegOne (2 * q) (by omega)) ∧
        ((3 ^ q : ℕ) : ℝ) / 36 ≤
          (lowBandEnergyNat (2 * q) (3 ^ q) (blockWave q hq) / lpMeanPow 2 (blockWave q hq)) /
          (lowBandEnergyNat (2 * q) (3 ^ q) (flatSpikeNegOne (2 * q) (by omega)) /
            lpMeanPow 2 (flatSpikeNegOne (2 * q) (by omega))))) :=
  ⟨@wall1_barrier15_weighted_Lp_nogo,
   ⟨@wall1_barrier16_K2_lasota_yorke_nogo,
    @wall1_barrier16_Syr3_lasota_yorke_nogo,
    @wall1_barrier16_K2_kerPm_nogo,
    @wall1_barrier16_Syr3_kerPm_nogo,
    wall1_barrier16_K2_concrete_kerP0_witness⟩,
   ⟨@wall1_barrier17_K2_single_shell_Vr_nogo,
    @wall1_barrier17_K2_besov_nogo,
    @wall1_barrier17_Syr3_besov_nogo⟩,
   ⟨@wall1_barrier18_K2_sqrt_and_dyadic_nogo,
    @wall1_barrier18_Syr3_sqrt_and_dyadic_nogo⟩,
   ⟨fun {p} hp {_} hγ =>
      ⟨Real.one_lt_rpow (one_lt_barrier19LimitRatio hp) (by positivity),
       wall1_barrier19_fourier_flat_all_p hp hγ⟩,
    @wall1_barrier19_explicit_ge_two,
    wall1_barrier19_pure_phase_dichotomy⟩,
   ⟨syrMeasure_eq_aSyrDensity_div,
    @coupledSyrAdj_piProd,
    @coupledSyrAdjIter_uniform_exact_decoupling,
    @coupledSyrOpC_nonzero_eigenvalue_iff,
    @coupledSyrAdjIter_l1_geometric_decay⟩,
   ⟨hm_dft3Avg_three_mul,
    deltaHm_dft3Avg_three_mul,
    @taoK2Step_deltaHm,
    wall1_deltaHm_scaling_dichotomy,
    fun q hq =>
      let h := wall1_low_band_exponential_separation q hq
      ⟨h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩⟩

end Part5MasterCapstone

end Wall1Barriers15To19AndCRTDecoupling

end


