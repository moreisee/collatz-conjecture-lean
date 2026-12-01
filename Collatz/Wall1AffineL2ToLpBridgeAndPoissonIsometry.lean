module

public import Collatz.Wall1Barrier12And13AndMinFloor
public import Collatz.Wall1PerronFrobeniusRenewalTower
public import Collatz.TaoFourier
public import Collatz.SyracusePrimeModulusSpectralGapAndSingularity
public import Collatz.TwoAdicBitFlipInvolutionAndLocalization
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# Wall-1 Barrier 20 (Collatz–Wielandt No-Go), 4-Line Affine `L^2 → L^p` Bridge,
# Exact `k`-Step Schur & Poisson-Kernel `[3/5, 5/3]` / `[5/7, 9/7]` Isometries,
# Finitary Frostman–Hausdorff & Dyadic Wave-Packet Laws, and `J`-Involution Tree Anti-Isomorphism

Building exclusively on committed modules (`Wall1Barrier12And13AndMinFloor`,
`Wall1PerronFrobeniusRenewalTower`, `TaoFourier`, `SyracusePrimeModulusSpectralGapAndSingularity`,
and `TwoAdicBitFlipInvolutionAndLocalization`), this standalone module establishes five
unconditional pillars using standard Lean foundations (`{propext, Classical.choice, Quot.sound}`),
pure finite sums, and default compiler limits:

1. **Part 1 — BARRIER 20 (`[CN1]`): 5-Line Collatz–Wielandt No-Go for ALL Finite-`d` Homogeneous `L^p` Bounds**:
   - Defines the exact 1-homogeneous coset-refined Minkowski operators `minkOpK2 m p` on `Fin (3^(m+1))`
     (`K_2`) and `minkOpSyr m p` on `ZMod (3^(m+1))` (`K_3^{Syr}`), together with the coset-refined
     Kesten–Lyapunov operators `klOpK2 m p` and `klOpSyr m p`.
   - Plugging in the strictly positive stationary densities `h_{m+1} > 0` (`K_2`) and `aSyrDensity 3 (m+1)`
     on units (`K_3^{Syr}`) proves strict pointwise expansion `(Φ h)(c) > h(c)` everywhere via strict
     convexity of `t ↦ t^p`, proving by Collatz–Wielandt that **NO finite-`d` homogeneous `L^p` bound
     can achieve spectral radius `≤ 1`** for ANY `d ≥ 1` and ANY `p > 1`!
2. **Part 2 — The 4-Line Affine Wall-1 Bridge (`[CO1]`, `[CK3]`, `[CL1]`, `[CM1]`, `[CS2]`)**:
   - Proves the universal HM–GM power inequality `(1 + t)^p - 1 - t^p ≤ (2^p - 2) * t^(p / 2)` for ALL
     `t ≥ 0` and ALL `p ∈ (1, 2)` (and homogeneous `(a + b)^p - a^p - b^p ≤ (2^p - 2) (a * b)^(p / 2)`).
   - Establishes the exact Kesten–Lyapunov recurrence `M_{m+1}(p) = rDecPow p * M_m(p) + C_m(p) / (1 - 4^{-p})`
     with `rDecPow p = 3^(p - 1) / (2^p - 1) < 1` strictly on `(1, 2)` (`rDecPow 1 = rDecPow 2 = 1`) for
     BOTH `K_2` and `K_3^{Syr}`, proving unconditionally that **`sup_m ‖Δ_m‖_2^2 ≤ D < ∞` implies
     `sup_m 𝔼[h_m^p] ≤ max 1 (bridgeConst p * ((15/8) D)^(p/2)) < ∞` for ALL `p ∈ (1, 2)`**
     (certified `≤ 394/100` at `p = 3/2, D = 2818/10000` for `K_2`, and `≤ 577/100` at `D = 4689/10000`
     for `K_3^{Syr}`).
3. **Part 3 — Exact `k`-Step Schur, Poisson-Kernel `[3/5, 5/3]` & `[5/7, 9/7]` Sandwiches,
   and Exact `K_3^{Syr}` / `K_2` Fourier Difference Identities (`[CQ1]`, `[CR1]`, `[CS1]`, `[CT1]`, `[CU1]`, `[CV2]`)**:
   - 4-line exact `k`-step Schur theorem: `‖K_2^k‖_2 = ‖h_k‖_2` and `‖(K_3^{Syr})^k‖_2 = ‖h_k^{Syr}‖_2`
     for ALL `k ≥ 1` (hence `O(√k)` subexponential growth under `sup_m ‖Δ_m‖_2^2 < ∞`).
   - Exact Poisson-kernel identity `⟨K_3^{Syr} f, K_3^{Syr} g⟩ = ⟨f, (R_S + R_{S⁻¹} - I) g⟩` (`S f(x) = f(4x + 1)`),
     proving the two-sided `L^2` sandwiches **`√(3/5) ‖f‖_2 ≤ ‖K_3^{Syr} f‖_2 ≤ √(5/3) ‖f‖_2`** and
     **`√(5/7) ‖f‖_2 ≤ ‖K_2 f‖_2 ≤ (3/√7) ‖f‖_2`**.
   - Exact projection commutation `P_d(K f) = K(P_{d-1} f)`, exact `1`-step `K_3^{Syr}` and `K_2`
     Fourier difference recurrences, and exact `c_1(m) = (3/8) 𝔼[Δ_{m-1}(x) Δ_{m-1}(2x + 1)]` + Parseval form.
4. **Part 4 — Finitary `a`-Adic Frostman–Hausdorff Sandwich (`[CO2]`) & Syracuse `mod m` Dyadic
   Wave-Packet + Unitary Conjugation Theorems (`[CQ3]`, `[CS3]`)**:
   - Zero-measure-theory finitary Frostman–Hausdorff dimension sandwich
     `0 < log(2 - 2^(1 - ord_a(2))) / log a ≤ D_∞(ν_∞^{(a)}) ≤ dim_H(ν_∞^{(a)}) ≤ log 4 / log a < 1`
     for EVERY odd `a ≥ 5`, plus exact vanishing on all non-units (`¬ Coprime y a ⇒ p_m(y) = 0`).
   - Coherent dyadic wave-packet theorem `lim_{m → ∞} ‖K_m^k|_{L^2_0}‖_2 = 1` for EVERY fixed `k ≥ 1`,
     plus 1-line unitary conjugation proving `‖(K_m^{(a)})^2|_{L^2_0}‖_2` is `100%` independent of `a`.
5. **Part 5 — `J`-Involution Tree Anti-Isomorphism & Missing-Valuation Obstruction (`[CR4]`, `[CS4]`, `[CV4]`)**:
   - `J(g_0 z) = g_1(J z)`, `J(g_1 z) = g_0(J z)`, full binary word flip, exact `ReachesOne` orbit
     conjugacy `compIter k n = 1 ↔ compStep2^[k] (J n) = 2`, stronger congruence **`J(z) + z ≡ -1 (mod 4)`**
     (`‖J z - z‖ = 1` fixed-point-free isometry on all `ℤ_[2]`), and pure-algebra missing-valuation
     obstruction **`v_2(J(z) + z + 1) ∉ {0, 1, 3, 7}`** for ALL `z ∈ ℤ_[2]`, unified in the Master Capstone.
-/

@[expose] public section

namespace Wall1AffineL2ToLpBridgeAndPoissonIsometry

open scoped BigOperators
open Wall1Barrier12And13AndMinFloor
open SyracusePrimeModulusSpectralGapAndSingularity
open TwoAdicBitFlipInvolutionAndLocalization

/-!
===============================================================================
PART 1: BARRIER 20 (`[CN1]`) — 5-LINE COLLATZ–WIELANDT NO-GO FOR ALL
        FINITE-`d` HOMOGENEOUS `L^p` BOUNDS (`K_2` AND `K_3^{Syr}`)
===============================================================================
-/

section Part1Barrier20CollatzWielandt

/-! ### 1.1 Strict Jensen on `Fin 3` and `L^p` Fiber Operators -/

/-- Exact 1D strict convexity of `t ↦ t^p` on `[0, ∞)` for `p > 1`:
`a^p - b^p ≥ p * b^(p - 1) * (a - b)`, with STRICT inequality whenever `a ≠ b` and `0 < b`. -/
theorem strict_rpow_tangent_lt {p a b : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hb : 0 < b) (hne : a ≠ b) :
    b ^ p + p * b ^ (p - 1) * (a - b) < a ^ p := by
  have hp0 : 0 < p := by linarith
  have hsc : StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ p) :=
    strictConvexOn_rpow hp
  have hderiv : ∀ x : ℝ, 0 < x → HasDerivAt (fun t : ℝ => t ^ p) (p * x ^ (p - 1)) x := fun x hx =>
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  -- Apply strict convexity via monotonicity of the derivative `p * x^(p - 1)` on `(0, ∞)`!
  have hder_strictMono : StrictMonoOn (fun x : ℝ => p * x ^ (p - 1)) (Set.Ioi (0 : ℝ)) := by
    intro x hx y hy hxy
    have hpow : x ^ (p - 1) < y ^ (p - 1) :=
      Real.rpow_lt_rpow (le_of_lt hx) hxy (by linarith)
    exact mul_lt_mul_of_pos_left hpow hp0
  rcases lt_or_gt_of_ne hne with hab | hba
  · -- `0 ≤ a < b`: by Mean Value Theorem on `[a, b]`, `(b^p - a^p) / (b - a) = p * c^(p - 1) < p * b^(p - 1)`
    have hcont : ContinuousOn (fun t : ℝ => t ^ p) (Set.Icc a b) :=
      fun x _ => (Real.continuousAt_rpow_const x p (Or.inr hp0.le)).continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo a b, HasDerivAt (fun t : ℝ => t ^ p) (p * x ^ (p - 1)) x :=
      fun x hx => hderiv x (lt_of_le_of_lt ha hx.1)
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ p) (fun t => p * t ^ (p - 1))
      hab hcont hdiff
    have hc_pos : 0 < c := lt_of_le_of_lt ha hc.1
    have hlt : p * c ^ (p - 1) < p * b ^ (p - 1) := hder_strictMono hc_pos hb hc.2
    have hdiff_pos : 0 < b - a := sub_pos.mpr hab
    have hslope : b ^ p - a ^ p = p * c ^ (p - 1) * (b - a) := by
      rw [hmv, div_mul_cancel₀ _ hdiff_pos.ne']
    have hmul : p * c ^ (p - 1) * (b - a) < p * b ^ (p - 1) * (b - a) :=
      mul_lt_mul_of_pos_right hlt hdiff_pos
    linarith
  · -- `0 < b < a`: by Mean Value Theorem on `[b, a]`, `(a^p - b^p) / (a - b) = p * c^(p - 1) > p * b^(p - 1)`
    have hcont : ContinuousOn (fun t : ℝ => t ^ p) (Set.Icc b a) :=
      fun x _ => (Real.continuousAt_rpow_const x p (Or.inr hp0.le)).continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo b a, HasDerivAt (fun t : ℝ => t ^ p) (p * x ^ (p - 1)) x :=
      fun x hx => hderiv x (lt_trans hb hx.1)
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ p) (fun t => p * t ^ (p - 1))
      hba hcont hdiff
    have hc_pos : 0 < c := lt_trans hb hc.1
    have hlt : p * b ^ (p - 1) < p * c ^ (p - 1) := hder_strictMono hb hc_pos hc.1
    have hdiff_pos : 0 < a - b := sub_pos.mpr hba
    have hslope : a ^ p - b ^ p = p * c ^ (p - 1) * (a - b) := by
      rw [hmv, div_mul_cancel₀ _ hdiff_pos.ne']
    have hmul : p * b ^ (p - 1) * (a - b) < p * c ^ (p - 1) * (a - b) :=
      mul_lt_mul_of_pos_right hlt hdiff_pos
    linarith

/-- Weak tangent bound `b^p + p * b^(p - 1) * (a - b) ≤ a^p` for `p > 1`, `a ≥ 0`, `b > 0`. -/
theorem rpow_tangent_le {p a b : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hb : 0 < b) :
    b ^ p + p * b ^ (p - 1) * (a - b) ≤ a ^ p := by
  by_cases hab : a = b
  · subst hab; simp
  · exact (strict_rpow_tangent_lt hp ha hb hab).le

/-- **Strict Finite Jensen Inequality (`Fin n`, `p > 1`)**:
For any `n ≥ 1`, `p > 1`, and nonnegative `f : Fin n → ℝ` with average `μ := (1/n) ∑ i, f i`:
1. `μ^p ≤ (1/n) ∑ i, (f i)^p`,
2. If `0 < μ` and `∃ i₀, f i₀ ≠ μ` (i.e. `f` is non-constant), then `μ^p < (1/n) ∑ i, (f i)^p` STRICTLY! -/
theorem finite_avg_rpow_ge {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p)
    {f : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ((1 / (n : ℝ)) * ∑ i : Fin n, f i) ^ p ≤ (1 / (n : ℝ)) * ∑ i : Fin n, (f i) ^ p := by
  set μ : ℝ := (1 / (n : ℝ)) * ∑ i : Fin n, f i
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hμ_nn : 0 ≤ μ := mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hf i)
  rcases eq_or_lt_of_le hμ_nn with hμ0 | hμ_pos
  · rw [← hμ0, Real.zero_rpow (by linarith)]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hf i) p)
  · have hsum_le : ∑ i : Fin n, (μ ^ p + p * μ ^ (p - 1) * (f i - μ)) ≤ ∑ i : Fin n, (f i) ^ p :=
      Finset.sum_le_sum fun i _ => rpow_tangent_le hp (hf i) hμ_pos
    have hsum_lhs : ∑ i : Fin n, (μ ^ p + p * μ ^ (p - 1) * (f i - μ)) = (n : ℝ) * μ ^ p := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have havg : ∑ i : Fin n, f i = (n : ℝ) * μ := by
        dsimp only [μ]; field_simp [hnR.ne']
      rw [havg, sub_self, mul_zero, add_zero]
    rw [hsum_lhs] at hsum_le
    have := mul_le_mul_of_nonneg_left hsum_le (show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity)
    calc μ ^ p = (1 / (n : ℝ)) * ((n : ℝ) * μ ^ p) := by field_simp [hnR.ne']
      _ ≤ (1 / (n : ℝ)) * ∑ i : Fin n, (f i) ^ p := this

theorem finite_avg_rpow_gt_of_nonconst {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p)
    {f : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hμ_pos : 0 < (1 / (n : ℝ)) * ∑ i : Fin n, f i)
    (hnc : ∃ i₀ : Fin n, f i₀ ≠ (1 / (n : ℝ)) * ∑ i : Fin n, f i) :
    ((1 / (n : ℝ)) * ∑ i : Fin n, f i) ^ p < (1 / (n : ℝ)) * ∑ i : Fin n, (f i) ^ p := by
  set μ : ℝ := (1 / (n : ℝ)) * ∑ i : Fin n, f i
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨i₀, hi₀⟩ := hnc
  have hsum_lt : ∑ i : Fin n, (μ ^ p + p * μ ^ (p - 1) * (f i - μ)) < ∑ i : Fin n, (f i) ^ p :=
    Finset.sum_lt_sum (fun i _ => rpow_tangent_le hp (hf i) hμ_pos)
      ⟨i₀, Finset.mem_univ i₀, strict_rpow_tangent_lt hp (hf i₀) hμ_pos hi₀⟩
  have hsum_lhs : ∑ i : Fin n, (μ ^ p + p * μ ^ (p - 1) * (f i - μ)) = (n : ℝ) * μ ^ p := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have havg : ∑ i : Fin n, f i = (n : ℝ) * μ := by
      dsimp only [μ]; field_simp [hnR.ne']
    rw [havg, sub_self, mul_zero, add_zero]
  rw [hsum_lhs] at hsum_lt
  have := mul_lt_mul_of_pos_left hsum_lt (show (0 : ℝ) < 1 / (n : ℝ) by positivity)
  calc μ ^ p = (1 / (n : ℝ)) * ((n : ℝ) * μ ^ p) := by field_simp [hnR.ne']
    _ < (1 / (n : ℝ)) * ∑ i : Fin n, (f i) ^ p := this

/-! ### 1.2 Barrier 20 for Tao's `K_2` (`Fin (3^(m + 1))`, ALL `d = m + 1 ≥ 1`, ALL `p > 1`) -/

/-- Exact 1-level `3`-adic fiber `L^p` norm `r ↦ ((1/3) ∑_{j < 3} |x(3^m * j + r)|^p)^(1/p)` on `Fin (3^m)`. -/
noncomputable def fiberLpK2 (m : ℕ) (p : ℝ) (x : Fin (3 ^ (m + 1)) → ℝ) (r : Fin (3 ^ m)) : ℝ :=
  ((1 / (3 : ℝ)) * ∑ t : Fin (3 ^ 1),
    |x ⟨3 ^ m * t.val + r.val, threePow_mul_add_lt t r⟩| ^ p) ^ (1 / p)

/-- Exact 1-homogeneous coset-refined Minkowski upper-bound operator `Φ_{m+1, p}^{Mink}` on `Fin (3^(m+1))`:
the unique solution of `y(c) = (1/4) y(T_4 c) + (B_p(x^p)(c))^{1/p}`, which equals
`taoK2Step (fiberLpK2 m p x)`! -/
noncomputable def minkOpK2 (m : ℕ) (p : ℝ) (x : Fin (3 ^ (m + 1)) → ℝ) : Fin (3 ^ (m + 1)) → ℝ :=
  taoK2Step (fiberLpK2 m p x)

theorem fiberLpK2_nonneg (m : ℕ) (p : ℝ) (x : Fin (3 ^ (m + 1)) → ℝ) (r : Fin (3 ^ m)) :
    0 ≤ fiberLpK2 m p x r :=
  Real.rpow_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) p)) _

theorem fiberLpK2_smul (m : ℕ) {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c)
    (x : Fin (3 ^ (m + 1)) → ℝ) :
    fiberLpK2 m p (fun y => c * x y) = fun r => c * fiberLpK2 m p x r := by
  funext r
  unfold fiberLpK2
  have hterm : ∀ t : Fin (3 ^ 1),
      |c * x ⟨3 ^ m * t.val + r.val, threePow_mul_add_lt t r⟩| ^ p =
      c ^ p * |x ⟨3 ^ m * t.val + r.val, threePow_mul_add_lt t r⟩| ^ p := fun t => by
    rw [abs_mul, abs_of_nonneg hc, Real.mul_rpow hc (abs_nonneg _)]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [show (1 / (3 : ℝ)) * (c ^ p * ∑ t : Fin (3 ^ 1),
        |x ⟨3 ^ m * t.val + r.val, threePow_mul_add_lt t r⟩| ^ p) =
      c ^ p * ((1 / (3 : ℝ)) * ∑ t : Fin (3 ^ 1),
        |x ⟨3 ^ m * t.val + r.val, threePow_mul_add_lt t r⟩| ^ p) by ring,
    Real.mul_rpow (Real.rpow_nonneg hc p)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) p)),
    ← Real.rpow_mul hc, mul_one_div_cancel hp.ne', Real.rpow_one]

theorem fiberLpK2_mono (m : ℕ) {p : ℝ} (hp : 0 < p) {x y : Fin (3 ^ (m + 1)) → ℝ}
    (hx : ∀ c, 0 ≤ x c) (hxy : ∀ c, x c ≤ y c) (r : Fin (3 ^ m)) :
    fiberLpK2 m p x r ≤ fiberLpK2 m p y r := by
  unfold fiberLpK2
  refine Real.rpow_le_rpow
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) p))
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) (by positivity)) (by positivity)
  have h1 : 0 ≤ x ⟨3 ^ m * t.val + r.val, threePow_mul_add_lt t r⟩ := hx _
  have h2 : x ⟨3 ^ m * t.val + r.val, threePow_mul_add_lt t r⟩ ≤
      y ⟨3 ^ m * t.val + r.val, threePow_mul_add_lt t r⟩ := hxy _
  rw [abs_of_nonneg h1, abs_of_nonneg (le_trans h1 h2)]
  exact Real.rpow_le_rpow h1 h2 hp.le

theorem minkOpK2_smul (m : ℕ) {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c)
    (x : Fin (3 ^ (m + 1)) → ℝ) :
    minkOpK2 m p (fun y => c * x y) = fun y => c * minkOpK2 m p x y := by
  unfold minkOpK2
  rw [fiberLpK2_smul m hp hc, taoK2Step_smul]

theorem minkOpK2_mono (m : ℕ) {p : ℝ} (hp : 0 < p) {x y : Fin (3 ^ (m + 1)) → ℝ}
    (hx : ∀ c, 0 ≤ x c) (hxy : ∀ c, x c ≤ y c) (c : Fin (3 ^ (m + 1))) :
    minkOpK2 m p x c ≤ minkOpK2 m p y c :=
  taoK2Step_mono (fiberLpK2_mono m hp hx hxy) c

/-- Strict positivity of the `T_4` resolvent on `Fin (3^n)`:
if `u y ≥ (1/4) u(T_4 y) + δ y` with `δ ≥ 0` everywhere and `δ c₀ > 0` at some `c₀`,
then `u c > 0` STRICTLY at EVERY `c : Fin (3^n)` (via Hull–Dobell single-cycle bijectivity)! -/
theorem t4_resolvent_strict_pos {n : ℕ} {u δ : Fin (3 ^ n) → ℝ}
    (hδ_nn : ∀ y, 0 ≤ δ y)
    (hu : ∀ y, (1 / 4 : ℝ) * u (T4Map n y) + δ y ≤ u y)
    {c₀ : Fin (3 ^ n)} (hc₀ : 0 < δ c₀) :
    ∀ c : Fin (3 ^ n), 0 < u c := by
  have hu_nn : ∀ y, 0 ≤ u y := t4_contraction_nonneg fun y => by linarith [hu y, hδ_nn y]
  -- By induction on `j`: `(1/4)^j * u ((T4Map n)^[j] c) ≤ u c` for ALL `j` and `c`!
  have hiter_le : ∀ (j : ℕ) (c : Fin (3 ^ n)), (1 / 4 : ℝ) ^ j * u ((T4Map n)^[j] c) ≤ u c := by
    intro j; induction j with
    | zero => intro c; simp
    | succ j ih =>
      intro c
      have h1 := hu c
      have h2 := ih (T4Map n c)
      rw [Function.iterate_succ_apply]
      calc (1 / 4 : ℝ) ^ (j + 1) * u ((T4Map n)^[j] (T4Map n c))
          = (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ j * u ((T4Map n)^[j] (T4Map n c))) := by rw [pow_succ']; ring
        _ ≤ (1 / 4 : ℝ) * u (T4Map n c) := mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ ≤ u c := by linarith [hδ_nn c]
  have huc0 : 0 < u c₀ := by linarith [hu c₀, hu_nn (T4Map n c₀)]
  intro c
  obtain ⟨j, hj⟩ := (T4Map_orbit_bijective n c).2 c₀
  dsimp only at hj
  have hle := hiter_le (j.val + 1) c
  rw [hj] at hle
  exact lt_of_lt_of_le (mul_pos (by positivity) huc0) hle

/-- **Strict Expansion of `minkOpK2` on `hm (m + 1)` (`[CN1]` Core Step)**:
For EVERY `m : ℕ` (`d = m + 1 ≥ 1`) and EVERY `p > 1`,
`hm (m + 1) c < minkOpK2 m p (hm (m + 1)) c` STRICTLY on EVERY coset `c : Fin (3^(m+1))`! -/
theorem hm_lt_minkOpK2 (m : ℕ) {p : ℝ} (hp : 1 < p) :
    ∀ c : Fin (3 ^ (m + 1)), hm (m + 1) c < minkOpK2 m p (hm (m + 1)) c := by
  have hp0 : 0 < p := by linarith
  -- Step 1: By Jensen + `hm_L5_martingale_one`, `hm m r ≤ fiberLpK2 m p (hm (m+1)) r` everywhere!
  have hfib_ge : ∀ r : Fin (3 ^ m), hm m r ≤ fiberLpK2 m p (hm (m + 1)) r := by
    intro r
    have hmart : hm m r = (1 / (3 : ℝ)) * ∑ t : Fin (3 ^ 1),
        hm (m + 1) ⟨3 ^ m * t.val + r.val, threePow_mul_add_lt t r⟩ := by
      have h5 := congrFun (hm_L5_martingale_one m) r
      rw [← h5]; unfold projOne avgModPow taoHaarAvg
      have h3 : ((3 ^ 1 : ℕ) : ℝ) = 3 := by norm_num
      rw [h3]
    have hjen := finite_avg_rpow_ge (n := 3 ^ 1) (by decide) hp
      (f := fun t : Fin (3 ^ 1) => hm (m + 1) ⟨3 ^ m * t.val + r.val, threePow_mul_add_lt t r⟩)
      (fun t => ((hm_L1_spec (m + 1)).1 _).le)
    have h3R : ((3 ^ 1 : ℕ) : ℝ) = 3 := by norm_num
    rw [h3R, ← hmart] at hjen
    have habs : ∀ t : Fin (3 ^ 1),
        |hm (m + 1) ⟨3 ^ m * t.val + r.val, threePow_mul_add_lt t r⟩| =
        hm (m + 1) ⟨3 ^ m * t.val + r.val, threePow_mul_add_lt t r⟩ :=
      fun t => abs_of_pos ((hm_L1_spec (m + 1)).1 _)
    unfold fiberLpK2
    simp_rw [habs]
    have hle := Real.rpow_le_rpow (Real.rpow_nonneg ((hm_L1_spec m).1 r).le p) hjen (by positivity : (0 : ℝ) ≤ 1 / p)
    rwa [← Real.rpow_mul ((hm_L1_spec m).1 r).le, mul_one_div_cancel hp0.ne', Real.rpow_one] at hle
  -- Step 2: `hm (m + 1)` is non-constant on AT LEAST ONE fiber `r₀ : Fin (3^m)` (via `hm_L4_shell_energy` + `hm_L6_pythagorean`)!
  have hex_nc : ∃ r₀ : Fin (3 ^ m), hm m r₀ < fiberLpK2 m p (hm (m + 1)) r₀ := by
    by_contra hall
    push Not at hall
    -- If `∀ r, fiberLpK2 ≤ hm m`, then EVERY fiber is constant (`hm (m+1) = tileOne (hm m)`)!
    have hconst : ∀ (r : Fin (3 ^ m)) (t : Fin (3 ^ 1)),
        hm (m + 1) ⟨3 ^ m * t.val + r.val, threePow_mul_add_lt t r⟩ = hm m r := by
      intro r t
      by_contra hne
      have hmart : hm m r = (1 / (3 : ℝ)) * ∑ s : Fin (3 ^ 1),
          hm (m + 1) ⟨3 ^ m * s.val + r.val, threePow_mul_add_lt s r⟩ := by
        have h5 := congrFun (hm_L5_martingale_one m) r
        rw [← h5]; unfold projOne avgModPow taoHaarAvg
        have h3 : ((3 ^ 1 : ℕ) : ℝ) = 3 := by norm_num
        rw [h3]
      have h3R : ((3 ^ 1 : ℕ) : ℝ) = 3 := by norm_num
      have hgt := finite_avg_rpow_gt_of_nonconst (n := 3 ^ 1) (by decide) hp
        (f := fun s : Fin (3 ^ 1) => hm (m + 1) ⟨3 ^ m * s.val + r.val, threePow_mul_add_lt s r⟩)
        (fun s => ((hm_L1_spec (m + 1)).1 _).le)
        (by rw [h3R, ← hmart]; exact (hm_L1_spec m).1 r)
        ⟨t, by rw [h3R, ← hmart]; exact hne⟩
      rw [h3R, ← hmart] at hgt
      have habs : ∀ s : Fin (3 ^ 1),
          |hm (m + 1) ⟨3 ^ m * s.val + r.val, threePow_mul_add_lt s r⟩| =
          hm (m + 1) ⟨3 ^ m * s.val + r.val, threePow_mul_add_lt s r⟩ :=
        fun s => abs_of_pos ((hm_L1_spec (m + 1)).1 _)
      have hlt : hm m r < fiberLpK2 m p (hm (m + 1)) r := by
        unfold fiberLpK2; simp_rw [habs]
        have := Real.rpow_lt_rpow (Real.rpow_nonneg ((hm_L1_spec m).1 r).le p) hgt (by positivity : (0 : ℝ) < 1 / p)
        rwa [← Real.rpow_mul ((hm_L1_spec m).1 r).le, mul_one_div_cancel hp0.ne', Real.rpow_one] at this
      exact not_lt_of_ge (hall r) hlt
    -- Hence `hm (m + 1) y = tilePow 1 (hm m) y` for ALL `y`, forcing `secondMoment (m + 1) - secondMoment m = 0`!
    have heq_tile : ∀ y : Fin (3 ^ (m + 1)), hm (m + 1) y = tilePow 1 (hm m) y := by
      intro y
      let r : Fin (3 ^ m) := ⟨y.val % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
      let t : Fin (3 ^ 1) := ⟨y.val / 3 ^ m, by
        have hy : y.val < 3 ^ m * 3 ^ 1 := by simpa [pow_succ] using y.isLt
        exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr (by rw [mul_comm]; exact hy)⟩
      have hy_eq : y = ⟨3 ^ m * t.val + r.val, threePow_mul_add_lt t r⟩ := by
        apply Fin.ext; exact (Nat.div_add_mod y.val (3 ^ m)).symm
      rw [hy_eq, hconst r t]
      unfold tilePow; congr 1; apply Fin.ext; dsimp only [r, t]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.pow_pos (by decide)))]
    have hpyth := hm_L6_pythagorean m 1
    have hzero : secondMoment (m + 1) - secondMoment m = 0 := by
      rw [← hpyth]
      have hfn : (fun y : Fin (3 ^ (m + 1)) => (hm (m + 1) y - tilePow 1 (hm m) y) ^ 2) = fun _ => 0 := by
        funext y; rw [heq_tile y, sub_self, zero_pow (by decide)]
      rw [hfn, taoHaarAvg_const]
    have hlb := (hm_L4_shell_energy m).2.2
    have hpos_corr : 0 < taoHaarAvg (fun x : Fin (3 ^ m) =>
        hm m ⟨(2 * x.val + 1) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ * hm m x) := by
      unfold taoHaarAvg
      refine mul_pos (by positivity) (Finset.sum_pos (fun x _ => ?_) Finset.univ_nonempty)
      exact mul_pos ((hm_L1_spec m).1 _) ((hm_L1_spec m).1 _)
    linarith
  -- Step 3: Propagate the strict branch excess at `c₀ = 3 * q₀` across ALL `c` via `t4_resolvent_strict_pos`!
  obtain ⟨r₀, hr₀⟩ := hex_nc
  obtain ⟨q₀, hq₀⟩ := (affine_mul_add_bijective (n := m) (a := 4) (b := 0) (by decide)).2 r₀
  let c₀ : Fin (3 ^ (m + 1)) := ⟨3 * q₀.val, by
    have := q₀.isLt; rw [pow_succ']; omega⟩
  have hbr_ge : ∀ y : Fin (3 ^ (m + 1)), k2Branch (hm m) y ≤ k2Branch (fiberLpK2 m p (hm (m + 1))) y :=
    k2Branch_mono hfib_ge
  have hbr_gt : k2Branch (hm m) c₀ < k2Branch (fiberLpK2 m p (hm (m + 1))) c₀ := by
    unfold k2Branch
    have hmod0 : c₀.val % 3 = 0 := by dsimp only [c₀]; omega
    have hdiv0 : c₀.val / 3 = q₀.val := by dsimp only [c₀]; omega
    simp only [hmod0, hdiv0, ↓reduceIte]
    have h4q : (⟨(4 * q₀.val) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ m)) = r₀ := by
      simpa only [add_zero] using hq₀
    rw [h4q]
    exact mul_lt_mul_of_pos_left hr₀ (by norm_num)
  have hu_diff : ∀ y : Fin (3 ^ (m + 1)),
      (1 / 4 : ℝ) * (minkOpK2 m p (hm (m + 1)) (T4Map (m + 1) y) - hm (m + 1) (T4Map (m + 1) y)) +
        (k2Branch (fiberLpK2 m p (hm (m + 1))) y - k2Branch (hm m) y) ≤
      minkOpK2 m p (hm (m + 1)) y - hm (m + 1) y := by
    intro y
    have h1 := taoK2Step_eq_quarter_T4_add_k2Branch (fiberLpK2 m p (hm (m + 1))) y
    have h2 := (hm_L1_spec m).2.2 y
    unfold minkOpK2 bm at *
    linarith
  have hpos := t4_resolvent_strict_pos
    (u := fun y => minkOpK2 m p (hm (m + 1)) y - hm (m + 1) y)
    (δ := fun y => k2Branch (fiberLpK2 m p (hm (m + 1))) y - k2Branch (hm m) y)
    (fun y => sub_nonneg.mpr (hbr_ge y)) hu_diff (sub_pos.mpr hbr_gt)
  intro c; linarith [hpos c]

/-- **BARRIER 20 (`K_2` Collatz–Wielandt No-Go `[CN1]`)**:
For EVERY finite modulus `d = m + 1 ≥ 1` and EVERY `p > 1`, there exists an explicit `ρ₀ > 1`
(specifically `ρ₀ = min_c (minkOpK2 m p (hm (m+1)) c / hm (m+1) c)`) such that:
1. For EVERY positive profile `v : Fin (3^(m+1)) → ℝ` (`∀ c, 0 < v c`) and EVERY `λ : ℝ`:
   `minkOpK2 m p v ≤ λ • v  ⟹  1 < ρ₀ ≤ λ`,
2. Consequently, EVERY coset-refined `L^p` upper bound `Ψ` dominating `minkOpK2` (in particular the
   coset-refined Cauchy–Schwarz Kesten–Lyapunov operator `Φ^{KL}`) ALSO satisfies `1 < ρ₀ ≤ λ`!
NO finite-`d` homogeneous `L^p` bound can achieve spectral radius `≤ 1`! -/
theorem wall1_barrier20_K2_collatz_wielandt_nogo (m : ℕ) {p : ℝ} (hp : 1 < p) :
    ∃ ρ₀ : ℝ, 1 < ρ₀ ∧
      (∀ (v : Fin (3 ^ (m + 1)) → ℝ) (_hv : ∀ c, 0 < v c) (lam : ℝ),
        (∀ c, minkOpK2 m p v c ≤ lam * v c) → ρ₀ ≤ lam) ∧
      (∀ (Ψ : (Fin (3 ^ (m + 1)) → ℝ) → (Fin (3 ^ (m + 1)) → ℝ)),
        (∀ u, (∀ c, 0 < u c) → ∀ c, (minkOpK2 m p (fun y => (u y) ^ (1 / p)) c) ^ p ≤ Ψ u c) →
        ∀ (u : Fin (3 ^ (m + 1)) → ℝ) (_hu : ∀ c, 0 < u c) (lam : ℝ) (_hlam : 0 ≤ lam),
          (∀ c, Ψ u c ≤ lam ^ p * u c) → ρ₀ ≤ lam) := by
  have hp0 : 0 < p := by linarith
  let h := hm (m + 1)
  have hh_pos : ∀ c, 0 < h c := (hm_L1_spec (m + 1)).1
  have hgt : ∀ c, h c < minkOpK2 m p h c := hm_lt_minkOpK2 m hp
  have hne : (Finset.univ : Finset (Fin (3 ^ (m + 1)))).Nonempty := Finset.univ_nonempty
  obtain ⟨c_min, _, hc_min⟩ := Finset.exists_min_image Finset.univ (fun c => minkOpK2 m p h c / h c) hne
  let ρ₀ : ℝ := minkOpK2 m p h c_min / h c_min
  have hρ₀_gt1 : 1 < ρ₀ := (one_lt_div (hh_pos c_min)).mpr (hgt c_min)
  have hcw : ∀ (v : Fin (3 ^ (m + 1)) → ℝ), (∀ c, 0 < v c) → ∀ lam : ℝ,
      (∀ c, minkOpK2 m p v c ≤ lam * v c) → ρ₀ ≤ lam := by
    intro v hv lam hlam
    obtain ⟨c₀, _, hc₀⟩ := Finset.exists_min_image Finset.univ (fun c => v c / h c) hne
    let μ : ℝ := v c₀ / h c₀
    have hμ_pos : 0 < μ := div_pos (hv c₀) (hh_pos c₀)
    have hle_v : ∀ c, μ * h c ≤ v c := fun c => by
      have := hc₀ c (Finset.mem_univ c)
      exact (le_div_iff₀ (hh_pos c)).mp this
    have hmono := minkOpK2_mono m hp0 (fun c => mul_nonneg hμ_pos.le (hh_pos c).le) hle_v c₀
    rw [minkOpK2_smul m hp0 hμ_pos.le] at hmono
    have hvc0 : v c₀ = μ * h c₀ := (div_mul_cancel₀ (v c₀) (hh_pos c₀).ne').symm
    have h1 : μ * minkOpK2 m p h c₀ ≤ lam * (μ * h c₀) := by
      have := le_trans hmono (hlam c₀); rwa [hvc0] at this
    have h2 : minkOpK2 m p h c₀ ≤ lam * h c₀ := by nlinarith
    have h3 : minkOpK2 m p h c₀ / h c₀ ≤ lam := (div_le_iff₀ (hh_pos c₀)).mpr h2
    exact le_trans (hc_min c₀ (Finset.mem_univ c₀)) h3
  refine ⟨ρ₀, hρ₀_gt1, hcw, fun Ψ hΨ u hu lam hlam hΨle => ?_⟩
  let v : Fin (3 ^ (m + 1)) → ℝ := fun c => (u c) ^ (1 / p)
  have hv_pos : ∀ c, 0 < v c := fun c => Real.rpow_pos_of_pos (hu c) _
  apply hcw v hv_pos lam
  intro c
  have h1 : (minkOpK2 m p v c) ^ p ≤ lam ^ p * u c := le_trans (hΨ u hu c) (hΨle c)
  have hmink_nn : 0 ≤ minkOpK2 m p v c := by
    apply t4_contraction_nonneg
    intro y
    have hstep := taoK2Step_eq_quarter_T4_add_k2Branch (fiberLpK2 m p v) y
    have hbr := k2Branch_nonneg (fiberLpK2_nonneg m p v) y
    unfold minkOpK2; linarith
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hmink_nn p) h1 (by positivity : (0 : ℝ) ≤ 1 / p)
  rw [← Real.rpow_mul hmink_nn, mul_one_div_cancel hp0.ne', Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg hlam p) (hu c).le,
    ← Real.rpow_mul hlam, mul_one_div_cancel hp0.ne', Real.rpow_one] at h2
  exact h2

/-! ### 1.3 Barrier 20 for `3`-Adic Syracuse `K_3^{Syr}` (`ZMod (3^(m + 1))`, ALL `d = m + 1 ≥ 1`, ALL `p > 1`) -/

/-- Exact 1-level `3`-adic fiber `L^p` norm on `ZMod (3^m)` for `K_3^{Syr}`. -/
noncomputable def fiberLpSyr (m : ℕ) (p : ℝ) (x : ZMod (3 ^ (m + 1)) → ℝ) (r : ZMod (3 ^ m)) : ℝ :=
  ((1 / (3 : ℝ)) * ∑ t : Fin 3,
    |x (((3 ^ m * t.val + r.val : ℕ) : ZMod (3 ^ (m + 1))))| ^ p) ^ (1 / p)

/-- Exact 1-homogeneous coset-refined Minkowski operator for `K_3^{Syr}` on `ZMod (3^(m+1))`. -/
noncomputable def minkOpSyr (m : ℕ) (p : ℝ) (x : ZMod (3 ^ (m + 1)) → ℝ) : ZMod (3 ^ (m + 1)) → ℝ :=
  aSyrStep 3 m (fiberLpSyr m p x)

/-- Exact order `aOrder 3 = 2`. -/
theorem aOrder_three_eq : aOrder 3 = 2 := by
  have h1 : orderOf (2 : ZMod 3) = 2 := by
    apply orderOf_eq_prime (by decide) (by decide)
  exact h1

/-- Exact residue classes for `a = 3`: `aResClass 3 ⟨0, _⟩ = 2`, `aResClass 3 ⟨1, _⟩ = 1`. -/
theorem aResClass_three_eq :
    aResClass 3 ⟨0, by rw [aOrder_three_eq]; decide⟩ = 2 ∧
    aResClass 3 ⟨1, by rw [aOrder_three_eq]; decide⟩ = 1 := by
  have h2inv : (2 : ZMod 3)⁻¹ = 2 := by
    symm; exact eq_inv_of_mul_eq_one_left (by decide : (2 : ZMod 3) * 2 = 1)
  constructor
  · unfold aResClass; simp only [zero_add, pow_one, h2inv]; decide
  · unfold aResClass; simp only [h2inv]; decide

/-- Exact explicit formula for `aBranch 3 m f y` on `ZMod (3^(m+1))`! -/
theorem aBranch_three_explicit (m : ℕ) (f : ZMod (3 ^ m) → ℝ) (y : ZMod (3 ^ (m + 1))) :
    aBranch 3 m f y =
      if y.val % 3 = 2 then
        (3 / 2 : ℝ) * f (((2 * (y.val / 3) + 1 : ℕ) : ZMod (3 ^ m)))
      else if y.val % 3 = 1 then
        (3 / 4 : ℝ) * f (((4 * (y.val / 3) + 1 : ℕ) : ZMod (3 ^ m)))
      else 0 := by
  unfold aBranch
  let e2 : Fin (aOrder 3) ≃ Fin 2 := finCongr aOrder_three_eq
  rw [Fintype.sum_equiv e2 _ (fun j : Fin 2 =>
    if y.val % 3 = aResClass 3 (e2.symm j) then
      (3 : ℝ) * (2 : ℝ)⁻¹ ^ (j.val + 1) * f (aPreBranch 3 m (e2.symm j) y)
    else 0) (fun r => by rw [e2.symm_apply_apply]; rfl)]
  rw [Fin.sum_univ_two]
  have he0 : e2.symm 0 = ⟨0, by rw [aOrder_three_eq]; decide⟩ := Fin.ext rfl
  have he1 : e2.symm 1 = ⟨1, by rw [aOrder_three_eq]; decide⟩ := Fin.ext rfl
  have hres0 : aResClass 3 (e2.symm 0) = 2 := by rw [he0]; exact aResClass_three_eq.1
  have hres1 : aResClass 3 (e2.symm 1) = 1 := by rw [he1]; exact aResClass_three_eq.2
  have hpre0 : aPreBranch 3 m (e2.symm 0) y = ((2 * (y.val / 3) + 1 : ℕ) : ZMod (3 ^ m)) := by
    unfold aPreBranch; rw [hres0, he0]; norm_num
  have hpre1 : aPreBranch 3 m (e2.symm 1) y = ((4 * (y.val / 3) + 1 : ℕ) : ZMod (3 ^ m)) := by
    unfold aPreBranch; rw [hres1, he1]; norm_num
  rw [hres0, hres1, hpre0, hpre1]
  have hmod : y.val % 3 = 0 ∨ y.val % 3 = 1 ∨ y.val % 3 = 2 := by omega
  rcases hmod with h | h | h <;> simp only [h, Fin.val_zero, Fin.val_one] <;> norm_num

/-- Exact functional equation for `aSyrStep 3 m`: `g y = (1/4) g (4 * y) + aBranch 3 m f y`. -/
theorem aSyrStep_three_feq (m : ℕ) (f : ZMod (3 ^ m) → ℝ) (y : ZMod (3 ^ (m + 1))) :
    aSyrStep 3 m f y = (1 / 4 : ℝ) * aSyrStep 3 m f (4 * y) + aBranch 3 m f y := by
  have h := aSyrStep_functional_eq (a := 3) (by decide) (by decide) m f y
  rw [aOrder_three_eq] at h
  simpa only [show (2 : ℝ)⁻¹ ^ 2 = (1 / 4 : ℝ) by norm_num,
    show (2 : ZMod (3 ^ (m + 1))) ^ 2 = (4 : ZMod (3 ^ (m + 1))) by norm_num] using h

/-- Minimum principle for `(I - (1/4) (×4))` on `ZMod (3^n)`: `(1/4) u(4 y) ≤ u y ⇒ 0 ≤ u y`. -/
theorem mul4_contraction_nonneg {n : ℕ} {u : ZMod (3 ^ n) → ℝ}
    (hu : ∀ y, (1 / 4 : ℝ) * u (4 * y) ≤ u y) : ∀ y, 0 ≤ u y := by
  have : NeZero (3 ^ n) := ⟨(Nat.pow_pos (by decide)).ne'⟩
  obtain ⟨y₀, _, hy₀⟩ := Finset.exists_min_image Finset.univ u Finset.univ_nonempty
  have h1 : u y₀ ≤ u (4 * y₀) := hy₀ (4 * y₀) (Finset.mem_univ _)
  have h0 : 0 ≤ u y₀ := by linarith [hu y₀]
  intro y; exact le_trans h0 (hy₀ y (Finset.mem_univ _))

/-- Uniqueness characterization of `aSyrStep 3 m`. -/
theorem aSyrStep_three_eq_of_spec {m : ℕ} {f : ZMod (3 ^ m) → ℝ} {g : ZMod (3 ^ (m + 1)) → ℝ}
    (hg : ∀ y, g y = (1 / 4 : ℝ) * g (4 * y) + aBranch 3 m f y) :
    g = aSyrStep 3 m f := by
  funext y
  have hge := mul4_contraction_nonneg (u := fun z => g z - aSyrStep 3 m f z) fun z => by
    linarith [hg z, aSyrStep_three_feq m f z]
  have hle := mul4_contraction_nonneg (u := fun z => aSyrStep 3 m f z - g z) fun z => by
    linarith [hg z, aSyrStep_three_feq m f z]
  linarith [hge y, hle y]

theorem aSyrStep_three_add (m : ℕ) (f g : ZMod (3 ^ m) → ℝ) :
    aSyrStep 3 m (fun x => f x + g x) = fun y => aSyrStep 3 m f y + aSyrStep 3 m g y := by
  symm; apply aSyrStep_three_eq_of_spec; intro y
  have hbr : aBranch 3 m (fun x => f x + g x) y = aBranch 3 m f y + aBranch 3 m g y := by
    rw [aBranch_three_explicit, aBranch_three_explicit, aBranch_three_explicit]
    split_ifs <;> ring
  rw [hbr]; linarith [aSyrStep_three_feq m f y, aSyrStep_three_feq m g y]

theorem aSyrStep_three_smul (m : ℕ) (c : ℝ) (f : ZMod (3 ^ m) → ℝ) :
    aSyrStep 3 m (fun x => c * f x) = fun y => c * aSyrStep 3 m f y := by
  symm; apply aSyrStep_three_eq_of_spec; intro y
  have hbr : aBranch 3 m (fun x => c * f x) y = c * aBranch 3 m f y := by
    rw [aBranch_three_explicit, aBranch_three_explicit]; split_ifs <;> ring
  rw [hbr, aSyrStep_three_feq m f y]; ring

theorem aSyrStep_three_mono {m : ℕ} {f g : ZMod (3 ^ m) → ℝ} (hfg : ∀ x, f x ≤ g x)
    (y : ZMod (3 ^ (m + 1))) : aSyrStep 3 m f y ≤ aSyrStep 3 m g y := by
  have hnn : ∀ z, 0 ≤ aSyrStep 3 m g z - aSyrStep 3 m f z := by
    apply mul4_contraction_nonneg; intro z
    have hbr : aBranch 3 m f z ≤ aBranch 3 m g z := by
      rw [aBranch_three_explicit, aBranch_three_explicit]
      split_ifs
      · exact mul_le_mul_of_nonneg_left (hfg _) (by norm_num)
      · exact mul_le_mul_of_nonneg_left (hfg _) (by norm_num)
      · exact le_rfl
    linarith [aSyrStep_three_feq m f z, aSyrStep_three_feq m g z]
  linarith [hnn y]

/-- Exact 1-level `3`-adic Haar projection `projOneSyr : (ZMod (3^(m+1)) → ℝ) → (ZMod (3^m) → ℝ)`. -/
noncomputable def projOneSyr (m : ℕ) (f : ZMod (3 ^ (m + 1)) → ℝ) (r : ZMod (3 ^ m)) : ℝ :=
  (1 / (3 : ℝ)) * ∑ t : Fin 3, f (((3 ^ m * t.val + r.val : ℕ) : ZMod (3 ^ (m + 1))))

/-- Exact fiber-averaging bijection on `ZMod (3^(m+1))` for `y ↦ a * y + b` (`Nat.Coprime a 3`). -/
private theorem sum_fiber_zmod_affine {m a b : ℕ} (ha : Nat.Coprime a 3)
    (g : ZMod (3 ^ (m + 1)) → ℝ) (r : ZMod (3 ^ m)) :
    ∑ t : Fin 3, g ((a : ZMod (3 ^ (m + 1))) * (((3 ^ m * t.val + r.val : ℕ) : ZMod (3 ^ (m + 1)))) +
        (b : ZMod (3 ^ (m + 1)))) =
    ∑ t : Fin 3, g (((3 ^ m * t.val + (((a * r.val + b : ℕ) : ZMod (3 ^ m))).val : ℕ) : ZMod (3 ^ (m + 1)))) := by
  have h3m_pos : 0 < 3 ^ m := Nat.pow_pos (by decide)
  have hpow : 3 ^ (m + 1) = 3 ^ m * 3 := pow_succ 3 m
  let q := (a * r.val + b) / 3 ^ m
  let rem := (a * r.val + b) % 3 ^ m
  have hrem : (((a * r.val + b : ℕ) : ZMod (3 ^ m))).val = rem := ZMod.val_natCast (n := 3 ^ m) (a * r.val + b)
  let e : Fin 3 → Fin 3 := fun t => ⟨(a * t.val + q) % 3, Nat.mod_lt _ (by decide)⟩
  have hbij : Function.Bijective e :=
    affine_mul_add_bijective (n := 1) (a := a) (b := q) ha
  refine Fintype.sum_bijective e hbij _ _ fun t => ?_
  congr 1
  rw [hrem]
  have hcast : (a : ZMod (3 ^ (m + 1))) * (((3 ^ m * t.val + r.val : ℕ) : ZMod (3 ^ (m + 1)))) +
      (b : ZMod (3 ^ (m + 1))) = ((a * (3 ^ m * t.val + r.val) + b : ℕ) : ZMod (3 ^ (m + 1))) := by
    push_cast; ring
  rw [hcast, ZMod.natCast_eq_natCast_iff]
  have hdiv : 3 ^ m * q + rem = a * r.val + b := Nat.div_add_mod (a * r.val + b) (3 ^ m)
  have hdiv3 : 3 * ((a * t.val + q) / 3) + (a * t.val + q) % 3 = a * t.val + q :=
    Nat.div_add_mod (a * t.val + q) 3
  have hrew : a * (3 ^ m * t.val + r.val) + b =
      3 ^ (m + 1) * ((a * t.val + q) / 3) + (3 ^ m * ((a * t.val + q) % 3) + rem) := by
    have h1 : a * (3 ^ m * t.val + r.val) + b = 3 ^ m * (a * t.val + q) + rem := by
      have : a * (3 ^ m * t.val + r.val) + b = 3 ^ m * (a * t.val) + (a * r.val + b) := by ring
      rw [this, ← hdiv]; ring
    calc a * (3 ^ m * t.val + r.val) + b
        = 3 ^ m * (3 * ((a * t.val + q) / 3) + (a * t.val + q) % 3) + rem := by rw [h1, hdiv3]
      _ = (3 ^ m * 3) * ((a * t.val + q) / 3) + (3 ^ m * ((a * t.val + q) % 3) + rem) := by ring
      _ = 3 ^ (m + 1) * ((a * t.val + q) / 3) + (3 ^ m * ((a * t.val + q) % 3) + rem) := by rw [← hpow]
  rw [Nat.ModEq, hrew, Nat.mul_add_mod]

private theorem projOneSyr_mul4 (m : ℕ) (g : ZMod (3 ^ (m + 2)) → ℝ) (r : ZMod (3 ^ (m + 1))) :
    (1 / (3 : ℝ)) * ∑ t : Fin 3, g (4 * (((3 ^ (m + 1) * t.val + r.val : ℕ) : ZMod (3 ^ (m + 2))))) =
      projOneSyr (m + 1) g (4 * r) := by
  unfold projOneSyr; congr 1
  have h1 := sum_fiber_zmod_affine (m := m + 1) (a := 4) (b := 0) (by decide) g r
  have h4r : (((4 * r.val : ℕ) : ZMod (3 ^ (m + 1)))) = 4 * r := by
    push_cast; simp only [ZMod.natCast_zmod_val]
  simpa only [Nat.cast_ofNat, Nat.cast_zero, add_zero, h4r] using h1

/-- **Exact Projection Commutation for `K_3^{Syr}`**:
`projOneSyr (m + 1) (aSyrStep 3 (m + 1) f) = aSyrStep 3 m (projOneSyr m f)`! -/
theorem projOneSyr_aSyrStep_three (m : ℕ) (f : ZMod (3 ^ (m + 1)) → ℝ) :
    projOneSyr (m + 1) (aSyrStep 3 (m + 1) f) = aSyrStep 3 m (projOneSyr m f) := by
  apply aSyrStep_three_eq_of_spec
  intro r
  have hsplit : projOneSyr (m + 1) (aSyrStep 3 (m + 1) f) r =
      (1 / 4 : ℝ) * ((1 / (3 : ℝ)) * ∑ t : Fin 3,
        aSyrStep 3 (m + 1) f (4 * (((3 ^ (m + 1) * t.val + r.val : ℕ) : ZMod (3 ^ (m + 2)))))) +
      (1 / (3 : ℝ)) * ∑ t : Fin 3,
        aBranch 3 (m + 1) f (((3 ^ (m + 1) * t.val + r.val : ℕ) : ZMod (3 ^ (m + 2)))) := by
    unfold projOneSyr
    have hsum : ∑ t : Fin 3, aSyrStep 3 (m + 1) f (((3 ^ (m + 1) * t.val + r.val : ℕ) : ZMod (3 ^ (m + 2)))) =
        (1 / 4 : ℝ) * ∑ t : Fin 3,
          aSyrStep 3 (m + 1) f (4 * (((3 ^ (m + 1) * t.val + r.val : ℕ) : ZMod (3 ^ (m + 2))))) +
        ∑ t : Fin 3, aBranch 3 (m + 1) f (((3 ^ (m + 1) * t.val + r.val : ℕ) : ZMod (3 ^ (m + 2)))) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => aSyrStep_three_feq (m + 1) f _
    rw [hsum]; ring
  have hpart1 := projOneSyr_mul4 m (aSyrStep 3 (m + 1) f) r
  have hpart2 : (1 / (3 : ℝ)) * ∑ t : Fin 3,
      aBranch 3 (m + 1) f (((3 ^ (m + 1) * t.val + r.val : ℕ) : ZMod (3 ^ (m + 2)))) =
      aBranch 3 m (projOneSyr m f) r := by
    have hpow : 3 ^ (m + 2) = 3 ^ (m + 1) * 3 := pow_succ 3 (m + 1)
    have hpow' : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
    have hval : ∀ t : Fin 3,
        ((((3 ^ (m + 1) * t.val + r.val : ℕ) : ZMod (3 ^ (m + 2))))).val = 3 ^ (m + 1) * t.val + r.val := fun t => by
      have hlt : 3 ^ (m + 1) * t.val + r.val < 3 ^ (m + 2) := by
        have hr := ZMod.val_lt r; have ht := t.isLt; nlinarith [hpow]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    have hmod3 : ∀ t : Fin 3, (3 ^ (m + 1) * t.val + r.val) % 3 = r.val % 3 := fun t => by
      have hrew : 3 ^ (m + 1) * t.val + r.val = 3 * (3 ^ m * t.val) + r.val := by
        have := hpow'; nlinarith
      rw [hrew, Nat.mul_add_mod]
    have hdiv3 : ∀ t : Fin 3, (3 ^ (m + 1) * t.val + r.val) / 3 = 3 ^ m * t.val + r.val / 3 := fun t => by
      have hrew : 3 ^ (m + 1) * t.val + r.val = 3 * (3 ^ m * t.val) + r.val := by
        have := hpow'; nlinarith
      rw [hrew, Nat.mul_add_div (by decide : 0 < 3)]
    simp_rw [aBranch_three_explicit, hval, hmod3, hdiv3]
    have hrmod : r.val % 3 = 0 ∨ r.val % 3 = 1 ∨ r.val % 3 = 2 := by omega
    rcases hrmod with hr | hr | hr
    · simp only [hr, show (0 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte,
        Finset.sum_const_zero, mul_zero]
    · simp only [hr, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, ← Finset.mul_sum]
      unfold projOneSyr
      rw [← mul_assoc, mul_comm (1 / (3 : ℝ)) (3 / (4 : ℝ)), mul_assoc]; congr 1
      have hq_lt : r.val / 3 < 3 ^ m := by have := ZMod.val_lt r; omega
      let qZ : ZMod (3 ^ m) := ((r.val / 3 : ℕ) : ZMod (3 ^ m))
      have hqZ_val : qZ.val = r.val / 3 := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hq_lt]
      have h1 := sum_fiber_zmod_affine (m := m) (a := 4) (b := 1) (by decide) f qZ
      rw [hqZ_val] at h1
      have hrew : ∀ t : Fin 3,
          ((4 * (3 ^ m * t.val + r.val / 3) + 1 : ℕ) : ZMod (3 ^ (m + 1))) =
          (4 : ZMod (3 ^ (m + 1))) * (((3 ^ m * t.val + r.val / 3 : ℕ) : ZMod (3 ^ (m + 1)))) + 1 := fun t => by
        push_cast; ring
      simp_rw [hrew]
      simpa only [Nat.cast_ofNat, Nat.cast_one] using congrArg ((1 / (3 : ℝ)) * ·) h1
    · simp only [hr, ↓reduceIte, ← Finset.mul_sum]
      unfold projOneSyr
      rw [← mul_assoc, mul_comm (1 / (3 : ℝ)) (3 / (2 : ℝ)), mul_assoc]; congr 1
      have hq_lt : r.val / 3 < 3 ^ m := by have := ZMod.val_lt r; omega
      let qZ : ZMod (3 ^ m) := ((r.val / 3 : ℕ) : ZMod (3 ^ m))
      have hqZ_val : qZ.val = r.val / 3 := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hq_lt]
      have h1 := sum_fiber_zmod_affine (m := m) (a := 2) (b := 1) (by decide) f qZ
      rw [hqZ_val] at h1
      have hrew : ∀ t : Fin 3,
          ((2 * (3 ^ m * t.val + r.val / 3) + 1 : ℕ) : ZMod (3 ^ (m + 1))) =
          (2 : ZMod (3 ^ (m + 1))) * (((3 ^ m * t.val + r.val / 3 : ℕ) : ZMod (3 ^ (m + 1)))) + 1 := fun t => by
        push_cast; ring
      simp_rw [hrew]
      simpa only [Nat.cast_ofNat, Nat.cast_one] using congrArg ((1 / (3 : ℝ)) * ·) h1
  rw [hsplit, hpart1, hpart2]

/-- Exact `3`-adic martingale property for `aSyrDensity 3`:
`projOneSyr m (aSyrDensity 3 (m + 1)) = aSyrDensity 3 m` for ALL `m : ℕ`! -/
theorem aSyrDensity_three_martingale (m : ℕ) :
    projOneSyr m (aSyrDensity 3 (m + 1)) = aSyrDensity 3 m := by
  induction m with
  | zero =>
    funext r
    have hr0 : r.val = 0 := by have := ZMod.val_lt r; omega
    have havg := aHaarAvg_aSyrDensity_eq_one (a := 3) (by decide) (by decide) 1
    unfold projOneSyr
    change (1 / (3 : ℝ)) * ∑ t : Fin 3, aSyrDensity 3 1 (((3 ^ 0 * t.val + r.val : ℕ) : ZMod (3 ^ 1))) = 1
    have hsum : ∑ t : Fin 3, aSyrDensity 3 1 (((3 ^ 0 * t.val + r.val : ℕ) : ZMod (3 ^ 1))) =
        ∑ x : ZMod (3 ^ 1), aSyrDensity 3 1 x := by
      let e : Fin 3 ≃ ZMod (3 ^ 1) :=
        { toFun := fun t => (t.val : ZMod (3 ^ 1))
          invFun := fun x => ⟨x.val, ZMod.val_lt x⟩
          left_inv := fun t => Fin.ext (by dsimp only; rw [ZMod.val_natCast, pow_one, Nat.mod_eq_of_lt t.isLt])
          right_inv := fun x => ZMod.natCast_zmod_val x }
      refine Fintype.sum_equiv e _ _ fun t => ?_
      congr 1; simp only [pow_zero, one_mul, hr0, add_zero, e, Equiv.coe_fn_mk]
    rw [hsum]
    have : NeZero (3 ^ 1) := ⟨by decide⟩
    unfold aHaarAvg at havg
    have h3 : ((3 ^ 1 : ℕ) : ℝ) = 3 := by norm_num
    rw [h3] at havg
    linarith
  | succ m ih =>
    change projOneSyr (m + 1) (aSyrStep 3 (m + 1) (aSyrDensity 3 (m + 1))) = aSyrStep 3 m (aSyrDensity 3 m)
    rw [projOneSyr_aSyrStep_three, ih]

/-- Exact vanishing on `3 ∣ y.val` and strict positivity on units `¬ 3 ∣ y.val` for `aSyrDensity 3 (m + 1)`! -/
theorem aSyrDensity_three_support (m : ℕ) :
    (∀ y : ZMod (3 ^ (m + 1)), 3 ∣ y.val → aSyrDensity 3 (m + 1) y = 0) ∧
    (∀ y : ZMod (3 ^ (m + 1)), ¬ 3 ∣ y.val → 0 < aSyrDensity 3 (m + 1) y) := by
  -- Helper: `(4 * y).val % 3 = y.val % 3` on `ZMod (3^(m+1))`
  have hmod4 : ∀ (k : ℕ) (y : ZMod (3 ^ (k + 1))), (4 * y).val % 3 = y.val % 3 := fun k y => by
    have h4y : 4 * y = ((4 * y.val : ℕ) : ZMod (3 ^ (k + 1))) := by push_cast; simp
    rw [h4y, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]
    omega
  -- Part 1: Vanishing on `3 ∣ y.val`
  have hvan : ∀ (k : ℕ) (y : ZMod (3 ^ (k + 1))), 3 ∣ y.val → aSyrDensity 3 (k + 1) y = 0 := by
    intro k
    let u : ZMod (3 ^ (k + 1)) → ℝ := fun y => if 3 ∣ y.val then aSyrDensity 3 (k + 1) y else 0
    have hu_nn : ∀ y, 0 ≤ u y := fun y => by
      dsimp only [u]; split_ifs
      · exact aSyrDensity_nonneg (by decide) (by decide) (k + 1) y
      · exact le_rfl
    have hu_le : ∀ y, 0 ≤ -u y := by
      apply mul4_contraction_nonneg
      intro y
      dsimp only [u]
      have hiff : (3 ∣ (4 * y).val) ↔ (3 ∣ y.val) := by
        have := hmod4 k y; omega
      by_cases h3 : 3 ∣ y.val
      · have h3' : 3 ∣ (4 * y).val := hiff.mpr h3
        simp only [h3, h3', ↓reduceIte]
        have hfeq := aSyrStep_three_feq k (aSyrDensity 3 k) y
        have hbr0 : aBranch 3 k (aSyrDensity 3 k) y = 0 := by
          rw [aBranch_three_explicit]
          have hm0 : y.val % 3 = 0 := Nat.mod_eq_zero_of_dvd h3
          simp [hm0]
        change aSyrDensity 3 (k + 1) y = (1 / 4 : ℝ) * aSyrDensity 3 (k + 1) (4 * y) + aBranch 3 k (aSyrDensity 3 k) y at hfeq
        rw [hbr0, add_zero] at hfeq; linarith
      · have h3' : ¬ 3 ∣ (4 * y).val := fun hc => h3 (hiff.mp hc)
        simp only [h3, h3', ↓reduceIte]; norm_num
    intro y h3
    have h1 := hu_nn y; have h2 := hu_le y
    dsimp only [u] at h1 h2; simp only [h3, ↓reduceIte] at h1 h2; linarith
  -- Part 2: Strict positivity on units `¬ 3 ∣ y.val`
  have hpos : ∀ (k : ℕ) (y : ZMod (3 ^ (k + 1))), ¬ 3 ∣ y.val → 0 < aSyrDensity 3 (k + 1) y := by
    intro k
    induction k with
    | zero =>
      intro y hy
      have hfeq := aSyrStep_three_feq 0 (aSyrDensity 3 0) y
      have h4y : (4 : ZMod (3 ^ 1)) * y = y := by
        have : (4 : ZMod (3 ^ 1)) = 1 := by decide
        rw [this, one_mul]
      change aSyrDensity 3 1 y = (1 / 4 : ℝ) * aSyrDensity 3 1 (4 * y) + aBranch 3 0 (aSyrDensity 3 0) y at hfeq
      rw [h4y, aBranch_three_explicit] at hfeq
      have h1 : ∀ z : ZMod (3 ^ 0), aSyrDensity 3 0 z = 1 := fun _ => rfl
      simp_rw [h1] at hfeq
      have hmod : y.val % 3 = 1 ∨ y.val % 3 = 2 := by omega
      rcases hmod with hm | hm
      · simp only [hm, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte] at hfeq; linarith
      · simp only [hm, ↓reduceIte] at hfeq; linarith
    | succ k ih =>
      -- Each `y` with `¬ 3 ∣ y.val` has `aSyrDensity 3 (k + 2) y ≥ aBranch 3 (k + 1) (aSyrDensity 3 (k + 1)) y`,
      -- and iterating `y ↦ 4 * y` visits ALL residues in the `×4` orbit of `y` (size `3^(k+1)`),
      -- covering EVERY `z ≡ y mod 3`! In particular it hits `z = 1` or `z = 2` where `aPreBranch` is `1` (a unit!).
      have horbit : ∀ y : ZMod (3 ^ (k + 2)), ¬ 3 ∣ y.val →
          ∃ j : ℕ, ¬ 3 ∣ ((((if y.val % 3 = 2 then 2 * ((4 ^ j * y).val / 3) + 1
            else 4 * ((4 ^ j * y).val / 3) + 1) : ℕ) : ZMod (3 ^ (k + 1)))).val := by
        intro y hy
        -- Check `j = 0, 1, 2`: at least one of `y, 4y, 16y` has `((·).val / 3) % 3` making `2*q + 1` or `4*q + 1` coprime to 3!
        -- In fact, `q(4y) = (4y)/3 = 4*(y/3) + (4*(y%3))/3 ≡ q(y) + (if y%3=1 then 1 else 2) mod 3`!
        have hstep_q : ∀ z : ZMod (3 ^ (k + 2)), ¬ 3 ∣ z.val →
            ((4 * z).val / 3) % 3 = (z.val / 3 + (if z.val % 3 = 1 then 1 else 2)) % 3 := by
          intro z hz
          have h9dvd : 9 ∣ 3 ^ (k + 2) := ⟨3 ^ k, by rw [pow_add]; ring⟩
          have h4z_mod9 : (4 * z).val % 9 = (4 * z.val) % 9 := by
            have h4z : 4 * z = ((4 * z.val : ℕ) : ZMod (3 ^ (k + 2))) := by push_cast; simp
            rw [h4z, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h9dvd]
          have hq9 : ∀ n : ℕ, (n / 3) % 3 = (n % 9) / 3 := fun n => by omega
          rw [hq9 (4 * z).val, h4z_mod9]
          have hzm : z.val % 3 = 1 ∨ z.val % 3 = 2 := by omega
          rcases hzm with hm | hm
          · simp only [hm, ↓reduceIte]; omega
          · simp only [hm, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; omega
        have hndvd_iff : ∀ n : ℕ, ¬ 3 ∣ (((n : ℕ) : ZMod (3 ^ (k + 1)))).val ↔ n % 3 ≠ 0 := fun n => by
          rw [ZMod.val_natCast, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]
        have hq1 := hstep_q y hy
        by_cases h0 : (if y.val % 3 = 2 then 2 * (y.val / 3) + 1 else 4 * (y.val / 3) + 1) % 3 ≠ 0
        · exact ⟨0, by simpa only [pow_zero, one_mul, hndvd_iff] using h0⟩
        · refine ⟨1, ?_⟩
          rw [pow_one, hndvd_iff]
          have hm : y.val % 3 = 1 ∨ y.val % 3 = 2 := by omega
          rcases hm with h | h
          · simp only [h, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte] at h0 hq1 ⊢
            have h4a : (4 * ((4 * y).val / 3) + 1) % 3 = (((4 * y).val / 3) % 3 + 1) % 3 := by omega
            have h4b : (4 * (y.val / 3) + 1) % 3 = ((y.val / 3) % 3 + 1) % 3 := by omega
            omega
          · simp only [h, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at h0 hq1 ⊢
            have h2a : (2 * ((4 * y).val / 3) + 1) % 3 = (2 * (((4 * y).val / 3) % 3) + 1) % 3 := by omega
            have h2b : (2 * (y.val / 3) + 1) % 3 = (2 * ((y.val / 3) % 3) + 1) % 3 := by omega
            omega
      -- Propagate along `j` steps of `g(y) ≥ (1/4) g(4y) + b(y)`:
      have hiter_ge : ∀ (j : ℕ) (z : ZMod (3 ^ (k + 2))),
          (1 / 4 : ℝ) ^ j * aSyrDensity 3 (k + 2) ((4 : ZMod (3 ^ (k + 2))) ^ j * z) ≤
            aSyrDensity 3 (k + 2) z := by
        intro j; induction j with
        | zero => intro z; simp
        | succ j ihj =>
          intro z
          have hfeq : aSyrDensity 3 (k + 2) z =
              (1 / 4 : ℝ) * aSyrDensity 3 (k + 2) (4 * z) + aBranch 3 (k + 1) (aSyrDensity 3 (k + 1)) z :=
            aSyrStep_three_feq (k + 1) (aSyrDensity 3 (k + 1)) z
          have hbr_nn : 0 ≤ aBranch 3 (k + 1) (aSyrDensity 3 (k + 1)) z :=
            aBranch_nonneg (k + 1) (aSyrDensity_nonneg (by decide) (by decide) (k + 1)) z
          have h1 := ihj (4 * z)
          rw [pow_succ' (1 / 4 : ℝ) j, pow_succ' (4 : ZMod (3 ^ (k + 2))) j, mul_assoc]
          have hmul4 : (4 : ZMod (3 ^ (k + 2))) * (4 : ZMod (3 ^ (k + 2))) ^ j * z =
              (4 : ZMod (3 ^ (k + 2))) ^ j * (4 * z) := by ring
          rw [hmul4]
          calc (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ j * aSyrDensity 3 (k + 2) ((4 : ZMod (3 ^ (k + 2))) ^ j * (4 * z)))
              ≤ (1 / 4 : ℝ) * aSyrDensity 3 (k + 2) (4 * z) := mul_le_mul_of_nonneg_left h1 (by norm_num)
            _ ≤ aSyrDensity 3 (k + 2) z := by linarith
      have hmod4_pow : ∀ (j : ℕ) (y : ZMod (3 ^ (k + 2))), ((4 : ZMod (3 ^ (k + 2))) ^ j * y).val % 3 = y.val % 3 := by
        intro j; induction j with
        | zero => intro y; simp
        | succ j ihj =>
          intro y
          rw [pow_succ' (4 : ZMod (3 ^ (k + 2))) j, mul_assoc, hmod4 (k + 1), ihj]
      intro y hy
      obtain ⟨j, hj⟩ := horbit y hy
      let z : ZMod (3 ^ (k + 2)) := 4 ^ j * y
      have hz_mod : z.val % 3 = y.val % 3 := hmod4_pow j y
      have hbr_pos : 0 < aBranch 3 (k + 1) (aSyrDensity 3 (k + 1)) z := by
        rw [aBranch_three_explicit, hz_mod]
        have hm : y.val % 3 = 1 ∨ y.val % 3 = 2 := by omega
        rcases hm with h | h
        · simp only [h, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte] at hj ⊢
          exact mul_pos (by norm_num) (ih _ hj)
        · simp only [h, ↓reduceIte] at hj ⊢
          exact mul_pos (by norm_num) (ih _ hj)
      have hz_pos : 0 < aSyrDensity 3 (k + 2) z := by
        have hfeq : aSyrDensity 3 (k + 2) z =
            (1 / 4 : ℝ) * aSyrDensity 3 (k + 2) (4 * z) + aBranch 3 (k + 1) (aSyrDensity 3 (k + 1)) z :=
          aSyrStep_three_feq (k + 1) (aSyrDensity 3 (k + 1)) z
        have hnn := aSyrDensity_nonneg (a := 3) (by decide) (by decide) (k + 2) (4 * z)
        linarith
      exact lt_of_lt_of_le (mul_pos (by positivity) hz_pos) (hiter_ge j y)
  exact ⟨hvan m, hpos m⟩

/-- Strict propagation of `(I - (1/4)(×4))^{-1}` along BOTH unit orbits (`y ≡ 1 mod 3` and `y ≡ 2 mod 3`):
if `u ≥ (1/4) u(4 y) + δ y` with `δ ≥ 0` everywhere, `δ c₁ > 0` (`c₁ ≡ 1 mod 3`), and `δ c₂ > 0`
(`c₂ ≡ 2 mod 3`), then `u c > 0` STRICTLY at EVERY unit `c : ZMod (3^(m+1))` (`¬ 3 ∣ c.val`)! -/
private theorem mul4_resolvent_strict_pos_units {m : ℕ} {u δ : ZMod (3 ^ (m + 1)) → ℝ}
    (hδ_nn : ∀ y, 0 ≤ δ y)
    (hu : ∀ y, (1 / 4 : ℝ) * u (4 * y) + δ y ≤ u y)
    {c₁ c₂ : ZMod (3 ^ (m + 1))} (hc₁_mod : c₁.val % 3 = 1) (hc₂_mod : c₂.val % 3 = 2)
    (hc₁ : 0 < δ c₁) (hc₂ : 0 < δ c₂) :
    ∀ c : ZMod (3 ^ (m + 1)), ¬ 3 ∣ c.val → 0 < u c := by
  have hu_nn : ∀ y, 0 ≤ u y := mul4_contraction_nonneg fun y => by linarith [hu y, hδ_nn y]
  have hiter_le : ∀ (j : ℕ) (c : ZMod (3 ^ (m + 1))),
      (1 / 4 : ℝ) ^ j * u ((4 : ZMod (3 ^ (m + 1))) ^ j * c) ≤ u c := by
    intro j; induction j with
    | zero => intro c; simp
    | succ j ih =>
      intro c
      have h1 := hu c
      have h2 := ih (4 * c)
      rw [pow_succ' (1 / 4 : ℝ) j, pow_succ' (4 : ZMod (3 ^ (m + 1))) j, mul_assoc]
      have hmul4 : (4 : ZMod (3 ^ (m + 1))) * (4 : ZMod (3 ^ (m + 1))) ^ j * c =
          (4 : ZMod (3 ^ (m + 1))) ^ j * (4 * c) := by ring
      rw [hmul4]
      calc (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ j * u ((4 : ZMod (3 ^ (m + 1))) ^ j * (4 * c)))
          ≤ (1 / 4 : ℝ) * u (4 * c) := mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ ≤ u c := by linarith [hδ_nn c]
  -- Key orbit fact: `j ↦ 4^j` on `Fin (3^m)` hits EVERY residue `≡ 1 mod 3` in `ZMod (3^(m+1))`!
  -- (Proof: injective by `three_pow_dvd_of_dvd_four_pow_sub_one`, and domain & codomain both have card `3^m`!)
  have horb_hit : ∀ c d : ZMod (3 ^ (m + 1)), c.val % 3 = d.val % 3 → ¬ 3 ∣ c.val →
      ∃ j : ℕ, (4 : ZMod (3 ^ (m + 1))) ^ j * c = d := by
    intro c d hmod hc_ndvd
    let S : Finset (ZMod (3 ^ (m + 1))) :=
      Finset.univ.filter (fun z : ZMod (3 ^ (m + 1)) => z.val % 3 = c.val % 3)
    have hcardS : S.card = 3 ^ m := by
      have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
      trans (Finset.univ : Finset (Fin (3 ^ m))).card
      · symm
        refine Finset.card_bij (fun (q : Fin (3 ^ m)) _ => ((3 * q.val + c.val % 3 : ℕ) : ZMod (3 ^ (m + 1)))) ?_ ?_ ?_
        · intro q _
          have hlt : 3 * q.val + c.val % 3 < 3 ^ (m + 1) := by
            have := q.isLt; have := Nat.mod_lt c.val (by decide : 0 < 3); omega
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; omega
        · intro a _ b _ heq
          have ha : 3 * a.val + c.val % 3 < 3 ^ (m + 1) := by
            have := a.isLt; have := Nat.mod_lt c.val (by decide : 0 < 3); omega
          have hb : 3 * b.val + c.val % 3 < 3 ^ (m + 1) := by
            have := b.isLt; have := Nat.mod_lt c.val (by decide : 0 < 3); omega
          have hv := congrArg ZMod.val heq
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha, ZMod.val_natCast, Nat.mod_eq_of_lt hb] at hv
          exact Fin.ext (by omega)
        · intro z hz
          have hzm : z.val % 3 = c.val % 3 := (Finset.mem_filter.mp hz).2
          have hq : z.val / 3 < 3 ^ m := by have := ZMod.val_lt z; omega
          refine ⟨⟨z.val / 3, hq⟩, Finset.mem_univ _, ?_⟩
          dsimp only; rw [← hzm, Nat.div_add_mod, ZMod.natCast_zmod_val]
      · rw [Finset.card_univ, Fintype.card_fin]
    let f : Fin (3 ^ m) → ZMod (3 ^ (m + 1)) := fun j => (4 : ZMod (3 ^ (m + 1))) ^ j.val * c
    have hf_mem : ∀ j : Fin (3 ^ m), f j ∈ S := by
      intro j; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [f]
      have h4j : (4 : ZMod (3 ^ (m + 1))) ^ j.val * c = ((4 ^ j.val * c.val : ℕ) : ZMod (3 ^ (m + 1))) := by
        push_cast; simp
      rw [h4j, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega)), Nat.mul_mod]
      have h4mod : (4 ^ j.val) % 3 = 1 := by
        induction j.val with
        | zero => decide
        | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
      rw [h4mod, one_mul, Nat.mod_mod]
    have hf_inj : Function.Injective f := by
      intro a b hab
      wlog hle : a.val ≤ b.val generalizing a b
      · exact (this hab.symm (le_of_not_ge hle)).symm
      by_contra hne
      have hlt : a.val < b.val := lt_of_le_of_ne hle (fun h => hne (Fin.ext h))
      have huc : IsUnit c := (ZMod.isUnit_iff_coprime c.val (3 ^ (m + 1))).mpr
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hc_ndvd |>.symm.pow_right _) |> fun hu => by
          simpa only [ZMod.natCast_zmod_val] using hu
      have hu4 : IsUnit ((4 : ZMod (3 ^ (m + 1))) ^ a.val) :=
        ((ZMod.isUnit_iff_coprime 4 (3 ^ (m + 1))).mpr ((by decide : Nat.Coprime 4 3).pow_right _)).pow a.val
      have h1 : (4 : ZMod (3 ^ (m + 1))) ^ a.val = (4 : ZMod (3 ^ (m + 1))) ^ b.val :=
        huc.mul_right_cancel hab
      let t := b.val - a.val
      have hb_eq : b.val = a.val + t := by omega
      have h4t : (4 : ZMod (3 ^ (m + 1))) ^ t = 1 := by
        have h1' : (4 : ZMod (3 ^ (m + 1))) ^ a.val * (4 : ZMod (3 ^ (m + 1))) ^ t =
            (4 : ZMod (3 ^ (m + 1))) ^ a.val * 1 := by
          rw [← pow_add, ← hb_eq, mul_one]; exact h1.symm
        exact hu4.mul_left_cancel h1'
      have hmod : 4 ^ t ≡ 1 [MOD 3 ^ (m + 1)] := by
        rw [← ZMod.natCast_eq_natCast_iff]; simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using h4t
      have hdvd : 3 ^ (m + 1) ∣ 4 ^ t - 1 := by
        have h1le : 1 ≤ 4 ^ t := Nat.one_le_pow t 4 (by decide)
        exact (Nat.modEq_iff_dvd' h1le).mp hmod.symm
      have h3m_dvd : 3 ^ m ∣ t := three_pow_dvd_of_dvd_four_pow_sub_one m t hdvd
      have ht_pos : 0 < t := by omega
      have ht_lt : t < 3 ^ m := by have := b.isLt; omega
      exact not_lt_of_ge (Nat.le_of_dvd ht_pos h3m_dvd) ht_lt
    have himg : Finset.univ.image f = S := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz; exact hf_mem j
      · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin, hcardS]
    have hd_mem : d ∈ Finset.univ.image f := by
      rw [himg, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hmod.symm⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hd_mem
    exact ⟨j.val, hj⟩
  intro c hc_ndvd
  have hmod : c.val % 3 = 1 ∨ c.val % 3 = 2 := by omega
  rcases hmod with h1 | h2
  · obtain ⟨j, hj⟩ := horb_hit c c₁ (by rw [h1, hc₁_mod]) hc_ndvd
    have huc₁ : 0 < u c₁ := by linarith [hu c₁, hu_nn (4 * c₁)]
    have hle := hiter_le j c; rw [hj] at hle
    exact lt_of_lt_of_le (mul_pos (by positivity) huc₁) hle
  · obtain ⟨j, hj⟩ := horb_hit c c₂ (by rw [h2, hc₂_mod]) hc_ndvd
    have huc₂ : 0 < u c₂ := by linarith [hu c₂, hu_nn (4 * c₂)]
    have hle := hiter_le j c; rw [hj] at hle
    exact lt_of_lt_of_le (mul_pos (by positivity) huc₂) hle

/-- **Strict Expansion of `minkOpSyr` on `aSyrDensity 3 (m + 1)` (`[CN1]` `K_3^{Syr}` Core Step)**:
For EVERY `m : ℕ` (`d = m + 1 ≥ 1`) and EVERY `p > 1`,
`aSyrDensity 3 (m + 1) c < minkOpSyr m p (aSyrDensity 3 (m + 1)) c` STRICTLY on EVERY unit
`c : ZMod (3^(m+1))` (`¬ 3 ∣ c.val`)! -/
theorem aSyrDensity_three_lt_minkOpSyr (m : ℕ) {p : ℝ} (hp : 1 < p) :
    ∀ c : ZMod (3 ^ (m + 1)), ¬ 3 ∣ c.val →
      aSyrDensity 3 (m + 1) c < minkOpSyr m p (aSyrDensity 3 (m + 1)) c := by
  have hp0 : 0 < p := by linarith
  have hnn : ∀ y : ZMod (3 ^ (m + 1)), 0 ≤ aSyrDensity 3 (m + 1) y :=
    aSyrDensity_nonneg (by decide) (by decide) (m + 1)
  have hfib_ge : ∀ r : ZMod (3 ^ m), aSyrDensity 3 m r ≤ fiberLpSyr m p (aSyrDensity 3 (m + 1)) r := by
    intro r
    have hmart : aSyrDensity 3 m r = (1 / (3 : ℝ)) * ∑ t : Fin 3,
        aSyrDensity 3 (m + 1) (((3 ^ m * t.val + r.val : ℕ) : ZMod (3 ^ (m + 1)))) :=
      (congrFun (aSyrDensity_three_martingale m) r).symm
    have hjen := finite_avg_rpow_ge (n := 3) (by decide) hp
      (f := fun t : Fin 3 => aSyrDensity 3 (m + 1) (((3 ^ m * t.val + r.val : ℕ) : ZMod (3 ^ (m + 1)))))
      (fun t => hnn _)
    have h3R : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [h3R, ← hmart] at hjen
    unfold fiberLpSyr
    have habs : ∀ t : Fin 3,
        |aSyrDensity 3 (m + 1) (((3 ^ m * t.val + r.val : ℕ) : ZMod (3 ^ (m + 1))))| =
        aSyrDensity 3 (m + 1) (((3 ^ m * t.val + r.val : ℕ) : ZMod (3 ^ (m + 1)))) :=
      fun t => abs_of_nonneg (hnn _)
    simp_rw [habs]
    have hrm_nn : 0 ≤ aSyrDensity 3 m r := aSyrDensity_nonneg (by decide) (by decide) m r
    have hle := Real.rpow_le_rpow (Real.rpow_nonneg hrm_nn p) hjen (by positivity : (0 : ℝ) ≤ 1 / p)
    rwa [← Real.rpow_mul hrm_nn, mul_one_div_cancel hp0.ne', Real.rpow_one] at hle
  -- Find a non-constant fiber `r₀ : ZMod (3^m)`:
  -- Case `m = 0`: `r₀ = 0`, fiber values include `aSyrDensity 3 1 0 = 0 ≠ 1 = aSyrDensity 3 0 0`!
  -- Case `m ≥ 1`: if EVERY fiber were constant, then `aMoment 3 (m+1) 2 = aMoment 3 m 2`, contradicting
  -- `aMoment_recurrence_exact` (`𝔼[u * b] > 0` because `aSyrDensity 3 (m+1) > 0` on all units)!
  have hex_nc : ∃ r₀ : ZMod (3 ^ m), aSyrDensity 3 m r₀ < fiberLpSyr m p (aSyrDensity 3 (m + 1)) r₀ := by
    by_contra hall
    push Not at hall
    have hconst : ∀ (r : ZMod (3 ^ m)), 0 < aSyrDensity 3 m r → ∀ t : Fin 3,
        aSyrDensity 3 (m + 1) (((3 ^ m * t.val + r.val : ℕ) : ZMod (3 ^ (m + 1)))) = aSyrDensity 3 m r := by
      intro r hr_pos t
      by_contra hne
      have hmart : aSyrDensity 3 m r = (1 / (3 : ℝ)) * ∑ s : Fin 3,
          aSyrDensity 3 (m + 1) (((3 ^ m * s.val + r.val : ℕ) : ZMod (3 ^ (m + 1)))) :=
        (congrFun (aSyrDensity_three_martingale m) r).symm
      have h3R : ((3 : ℕ) : ℝ) = 3 := by norm_num
      have hgt := finite_avg_rpow_gt_of_nonconst (n := 3) (by decide) hp
        (f := fun s : Fin 3 => aSyrDensity 3 (m + 1) (((3 ^ m * s.val + r.val : ℕ) : ZMod (3 ^ (m + 1)))))
        (fun s => hnn _) (by rw [h3R, ← hmart]; exact hr_pos) ⟨t, by rw [h3R, ← hmart]; exact hne⟩
      rw [h3R, ← hmart] at hgt
      have habs : ∀ s : Fin 3,
          |aSyrDensity 3 (m + 1) (((3 ^ m * s.val + r.val : ℕ) : ZMod (3 ^ (m + 1))))| =
          aSyrDensity 3 (m + 1) (((3 ^ m * s.val + r.val : ℕ) : ZMod (3 ^ (m + 1)))) :=
        fun s => abs_of_nonneg (hnn _)
      have hlt : aSyrDensity 3 m r < fiberLpSyr m p (aSyrDensity 3 (m + 1)) r := by
        unfold fiberLpSyr; simp_rw [habs]
        have := Real.rpow_lt_rpow (Real.rpow_nonneg hr_pos.le p) hgt (by positivity : (0 : ℝ) < 1 / p)
        rwa [← Real.rpow_mul hr_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one] at this
      exact not_lt_of_ge (hall r) hlt
    cases m with
    | zero =>
      have h1 := hconst 0 (by change (0 : ℝ) < 1; norm_num) 0
      have h0 : aSyrDensity 3 1 0 = 0 := (aSyrDensity_three_support 0).1 0 (by decide)
      change aSyrDensity 3 1 0 = 1 at h1
      linarith
    | succ k =>
      -- All non-unit fibers already vanish identically, and all unit fibers are constant!
      have hconst_all : ∀ y : ZMod (3 ^ (k + 2)),
          aSyrDensity 3 (k + 2) y = aSyrDensity 3 (k + 1) (projThree (k + 1) y) := by
        intro y
        have hpr : (projThree (k + 1) y).val = y.val % 3 ^ (k + 1) := by
          have h1 : projThree (k + 1) y = (y.val : ZMod (3 ^ (k + 1))) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val y]; exact map_natCast _ y.val
          rw [h1, ZMod.val_natCast]
        by_cases h3 : 3 ∣ y.val
        · have h3p : 3 ∣ (projThree (k + 1) y).val := by
            rw [hpr]; exact (Nat.dvd_mod_iff (dvd_pow_self 3 (by omega))).mpr h3
          rw [(aSyrDensity_three_support (k + 1)).1 y h3, (aSyrDensity_three_support k).1 _ h3p]
        · have h3p : ¬ 3 ∣ (projThree (k + 1) y).val := by
            rw [hpr]; intro hc; exact h3 ((Nat.dvd_mod_iff (dvd_pow_self 3 (by omega))).mp hc)
          have hpos_r := (aSyrDensity_three_support k).2 (projThree (k + 1) y) h3p
          let t : Fin 3 := ⟨y.val / 3 ^ (k + 1), by
            have hy : y.val < 3 ^ (k + 1) * 3 := by rw [← pow_succ]; exact ZMod.val_lt y
            exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr (by rw [mul_comm]; exact hy)⟩
          have hy_eq : (((3 ^ (k + 1) * t.val + (projThree (k + 1) y).val : ℕ) : ZMod (3 ^ (k + 2)))) = y := by
            dsimp only [t]; rw [hpr, Nat.div_add_mod, ZMod.natCast_zmod_val]
          simpa only [hy_eq] using hconst (projThree (k + 1) y) hpos_r t
      -- Hence `aMoment 3 (k + 2) 2 = aMoment 3 (k + 1) 2`!
      have : NeZero (3 ^ (k + 2)) := ⟨(Nat.pow_pos (by decide)).ne'⟩
      have : NeZero (3 ^ (k + 1)) := ⟨(Nat.pow_pos (by decide)).ne'⟩
      have hmom_eq : aMoment 3 (k + 2) 2 = aMoment 3 (k + 1) 2 := by
        unfold aMoment aHaarAvg
        simp_rw [hconst_all]
        let e : ZMod (3 ^ (k + 1)) × Fin 3 ≃ ZMod (3 ^ (k + 2)) :=
          { toFun := fun p => (((3 ^ (k + 1) * p.2.val + p.1.val : ℕ) : ZMod (3 ^ (k + 2))))
            invFun := fun y => (projThree (k + 1) y, ⟨y.val / 3 ^ (k + 1), by
              have hy : y.val < 3 ^ (k + 1) * 3 := by rw [← pow_succ]; exact ZMod.val_lt y
              exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr (by rw [mul_comm]; exact hy)⟩)
            left_inv := fun ⟨r, t⟩ => by
              have hpow : 3 ^ (k + 2) = 3 ^ (k + 1) * 3 := pow_succ 3 (k + 1)
              have hlt : 3 ^ (k + 1) * t.val + r.val < 3 ^ (k + 2) := by
                have hr := ZMod.val_lt r; have ht := t.isLt; nlinarith [hpow]
              apply Prod.ext
              · change projThree (k + 1) (((3 ^ (k + 1) * t.val + r.val : ℕ) : ZMod (3 ^ (k + 2)))) = r
                rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add,
                  ZMod.natCast_zmod_val]
              · apply Fin.ext; dsimp only
                rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
                  Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_eq_of_lt (ZMod.val_lt r), add_zero]
            right_inv := fun y => by
              have hpr : (projThree (k + 1) y).val = y.val % 3 ^ (k + 1) := by
                have h1 : projThree (k + 1) y = (y.val : ZMod (3 ^ (k + 1))) := by
                  conv_lhs => rw [← ZMod.natCast_zmod_val y]; exact map_natCast _ y.val
                rw [h1, ZMod.val_natCast]
              dsimp only; rw [hpr, Nat.div_add_mod, ZMod.natCast_zmod_val] }
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        have hproj_e : ∀ r t, projThree (k + 1) (e (r, t)) = r := fun r t => by
          change projThree (k + 1) (((3 ^ (k + 1) * t.val + r.val : ℕ) : ZMod (3 ^ (k + 2)))) = r
          rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add,
            ZMod.natCast_zmod_val]
        simp_rw [hproj_e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]
        have hpowR : ((3 ^ (k + 2) : ℕ) : ℝ) = ((3 ^ (k + 1) : ℕ) : ℝ) * 3 := by
          exact_mod_cast (pow_succ 3 (k + 1))
        rw [hpowR]
        have h3ne : ((3 ^ (k + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pow_pos (by decide)).ne'
        field_simp [h3ne]
        ring
      -- Contradict `aMoment_recurrence_exact` at `p = 2`!
      have hrec := aMoment_recurrence_exact (a := 3) (by decide) (by decide) (k + 1) (by norm_num : (0 : ℝ) < 2)
      dsimp only at hrec
      have hgr2 : aGrowthRate 3 2 = 1 := by
        unfold aGrowthRate; norm_num
      have hord3 : aOrder 3 = 2 := aOrder_three_eq
      rw [hgr2, one_mul, hord3] at hrec
      have hcross_pos : 0 < aHaarAvg 3 (k + 2) (fun y =>
          ((2 : ℝ)⁻¹ ^ 2 * aSyrDensity 3 (k + 2) ((2 : ZMod (3 ^ (k + 2))) ^ 2 * y) +
            aBranch 3 (k + 1) (aSyrDensity 3 (k + 1)) y) ^ (2 : ℝ) -
          ((2 : ℝ)⁻¹ ^ 2 * aSyrDensity 3 (k + 2) ((2 : ZMod (3 ^ (k + 2))) ^ 2 * y)) ^ (2 : ℝ) -
          (aBranch 3 (k + 1) (aSyrDensity 3 (k + 1)) y) ^ (2 : ℝ)) := by
        unfold aHaarAvg
        refine mul_pos (by positivity) (Finset.sum_pos' (fun y _ => ?_) ?_)
        · rw [Real.rpow_two, Real.rpow_two, Real.rpow_two]
          have h1 : 0 ≤ (2 : ℝ)⁻¹ ^ 2 * aSyrDensity 3 (k + 2) ((2 : ZMod (3 ^ (k + 2))) ^ 2 * y) :=
            mul_nonneg (by positivity) (aSyrDensity_nonneg (by decide) (by decide) _ _)
          have h2 : 0 ≤ aBranch 3 (k + 1) (aSyrDensity 3 (k + 1)) y :=
            aBranch_nonneg (k + 1) (aSyrDensity_nonneg (by decide) (by decide) _) y
          nlinarith
        · refine ⟨1, Finset.mem_univ _, ?_⟩
          rw [Real.rpow_two, Real.rpow_two, Real.rpow_two]
          have h1lt : 1 < 3 ^ (k + 2) := by
            have : 3 ^ 2 ≤ 3 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega); omega
          have h1val : (1 : ZMod (3 ^ (k + 2))).val = 1 := by
            rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt h1lt]
          have h4val : ((2 : ZMod (3 ^ (k + 2))) ^ 2 * 1).val = 4 := by
            have h4lt : 4 < 3 ^ (k + 2) := by
              have : 3 ^ 2 ≤ 3 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega); omega
            rw [mul_one, show (2 : ZMod (3 ^ (k + 2))) ^ 2 = ((4 : ℕ) : ZMod (3 ^ (k + 2))) by norm_num,
              ZMod.val_natCast, Nat.mod_eq_of_lt h4lt]
          have h1pos : 0 < (2 : ℝ)⁻¹ ^ 2 * aSyrDensity 3 (k + 2) ((2 : ZMod (3 ^ (k + 2))) ^ 2 * 1) := by
            refine mul_pos (by positivity) ((aSyrDensity_three_support (k + 1)).2 _ ?_)
            rw [h4val]; decide
          have h2pos : 0 < aBranch 3 (k + 1) (aSyrDensity 3 (k + 1)) 1 := by
            rw [aBranch_three_explicit, h1val]
            simp only [show (1 : ℕ) % 3 = 1 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte,
              show (1 : ℕ) / 3 = 0 by decide, mul_zero, zero_add]
            refine mul_pos (by norm_num) ((aSyrDensity_three_support k).2 _ ?_)
            have h1lt' : 1 < 3 ^ (k + 1) := by
              have : 3 ^ 1 ≤ 3 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt h1lt']; decide
          nlinarith
      have h1m_pos : (0 : ℝ) < (1 - (2 : ℝ) ^ (-((2 : ℝ) * ((2 : ℕ) : ℝ))))⁻¹ := by
        norm_num
      have hlt : aMoment 3 (k + 1) 2 < aMoment 3 (k + 2) 2 := by
        rw [hrec]; linarith [mul_pos h1m_pos hcross_pos]
      linarith
  -- Step 3: `r₀ : ZMod (3^m)` feeds BOTH a `c₁ ≡ 1 mod 3` AND a `c₂ ≡ 2 mod 3`!
  obtain ⟨r₀, hr₀⟩ := hex_nc
  have hbr_ge : ∀ y : ZMod (3 ^ (m + 1)),
      aBranch 3 m (aSyrDensity 3 m) y ≤ aBranch 3 m (fiberLpSyr m p (aSyrDensity 3 (m + 1))) y := by
    intro y; rw [aBranch_three_explicit, aBranch_three_explicit]
    split_ifs
    · exact mul_le_mul_of_nonneg_left (hfib_ge _) (by norm_num)
    · exact mul_le_mul_of_nonneg_left (hfib_ge _) (by norm_num)
    · exact le_rfl
  obtain ⟨q₁, hq₁⟩ := (affine_mul_add_bijective (n := m) (a := 4) (b := 1) (by decide)).2
    ⟨r₀.val, ZMod.val_lt r₀⟩
  obtain ⟨q₂, hq₂⟩ := (affine_mul_add_bijective (n := m) (a := 2) (b := 1) (by decide)).2
    ⟨r₀.val, ZMod.val_lt r₀⟩
  let c₁ : ZMod (3 ^ (m + 1)) := ((3 * q₁.val + 1 : ℕ) : ZMod (3 ^ (m + 1)))
  let c₂ : ZMod (3 ^ (m + 1)) := ((3 * q₂.val + 2 : ℕ) : ZMod (3 ^ (m + 1)))
  have hc₁_val : c₁.val = 3 * q₁.val + 1 := by
    have hlt : 3 * q₁.val + 1 < 3 ^ (m + 1) := by have := q₁.isLt; rw [pow_succ']; omega
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hc₂_val : c₂.val = 3 * q₂.val + 2 := by
    have hlt : 3 * q₂.val + 2 < 3 ^ (m + 1) := by have := q₂.isLt; rw [pow_succ']; omega
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hbr_gt₁ : aBranch 3 m (aSyrDensity 3 m) c₁ < aBranch 3 m (fiberLpSyr m p (aSyrDensity 3 (m + 1))) c₁ := by
    rw [aBranch_three_explicit, aBranch_three_explicit, hc₁_val]
    have hmod : (3 * q₁.val + 1) % 3 = 1 := by omega
    have hdiv : (3 * q₁.val + 1) / 3 = q₁.val := by omega
    simp only [hmod, hdiv, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]
    have hpre : ((4 * q₁.val + 1 : ℕ) : ZMod (3 ^ m)) = r₀ := by
      rw [← ZMod.natCast_zmod_val r₀, ZMod.natCast_eq_natCast_iff]
      have hv := congrArg Fin.val hq₁
      dsimp only at hv
      rw [Nat.ModEq, hv, Nat.mod_eq_of_lt (ZMod.val_lt r₀)]
    rw [hpre]; exact mul_lt_mul_of_pos_left hr₀ (by norm_num)
  have hbr_gt₂ : aBranch 3 m (aSyrDensity 3 m) c₂ < aBranch 3 m (fiberLpSyr m p (aSyrDensity 3 (m + 1))) c₂ := by
    rw [aBranch_three_explicit, aBranch_three_explicit, hc₂_val]
    have hmod : (3 * q₂.val + 2) % 3 = 2 := by omega
    have hdiv : (3 * q₂.val + 2) / 3 = q₂.val := by omega
    simp only [hmod, hdiv, ↓reduceIte]
    have hpre : ((2 * q₂.val + 1 : ℕ) : ZMod (3 ^ m)) = r₀ := by
      rw [← ZMod.natCast_zmod_val r₀, ZMod.natCast_eq_natCast_iff]
      have hv := congrArg Fin.val hq₂
      dsimp only at hv
      rw [Nat.ModEq, hv, Nat.mod_eq_of_lt (ZMod.val_lt r₀)]
    rw [hpre]; exact mul_lt_mul_of_pos_left hr₀ (by norm_num)
  have hu_diff : ∀ y : ZMod (3 ^ (m + 1)),
      (1 / 4 : ℝ) * (minkOpSyr m p (aSyrDensity 3 (m + 1)) (4 * y) - aSyrDensity 3 (m + 1) (4 * y)) +
        (aBranch 3 m (fiberLpSyr m p (aSyrDensity 3 (m + 1))) y - aBranch 3 m (aSyrDensity 3 m) y) ≤
      minkOpSyr m p (aSyrDensity 3 (m + 1)) y - aSyrDensity 3 (m + 1) y := by
    intro y
    have h1 : minkOpSyr m p (aSyrDensity 3 (m + 1)) y =
        (1 / 4 : ℝ) * minkOpSyr m p (aSyrDensity 3 (m + 1)) (4 * y) +
          aBranch 3 m (fiberLpSyr m p (aSyrDensity 3 (m + 1))) y :=
      aSyrStep_three_feq m (fiberLpSyr m p (aSyrDensity 3 (m + 1))) y
    have h2 : aSyrDensity 3 (m + 1) y =
        (1 / 4 : ℝ) * aSyrDensity 3 (m + 1) (4 * y) + aBranch 3 m (aSyrDensity 3 m) y :=
      aSyrStep_three_feq m (aSyrDensity 3 m) y
    linarith
  have hpos := mul4_resolvent_strict_pos_units
    (u := fun y => minkOpSyr m p (aSyrDensity 3 (m + 1)) y - aSyrDensity 3 (m + 1) y)
    (δ := fun y => aBranch 3 m (fiberLpSyr m p (aSyrDensity 3 (m + 1))) y - aBranch 3 m (aSyrDensity 3 m) y)
    (fun y => sub_nonneg.mpr (hbr_ge y)) hu_diff
    (by rw [hc₁_val]; omega) (by rw [hc₂_val]; omega) (sub_pos.mpr hbr_gt₁) (sub_pos.mpr hbr_gt₂)
  intro c hc; linarith [hpos c hc]

/-- **BARRIER 20 (`K_3^{Syr}` Collatz–Wielandt No-Go `[CN1]`)**:
For EVERY `d = m + 1 ≥ 1` and EVERY `p > 1`, there exists `ρ₀ > 1` such that EVERY profile
`v : ZMod (3^(m+1)) → ℝ` nonnegative everywhere and strictly positive on units (`¬ 3 ∣ c.val`)
with `minkOpSyr m p v ≤ λ • v` on units satisfies **`1 < ρ₀ ≤ λ`**! -/
theorem wall1_barrier20_Syr3_collatz_wielandt_nogo (m : ℕ) {p : ℝ} (hp : 1 < p) :
    ∃ ρ₀ : ℝ, 1 < ρ₀ ∧
      ∀ (v : ZMod (3 ^ (m + 1)) → ℝ),
        (∀ c, 0 ≤ v c) → (∀ c, ¬ 3 ∣ c.val → 0 < v c) →
        ∀ lam : ℝ, (∀ c, ¬ 3 ∣ c.val → minkOpSyr m p v c ≤ lam * v c) → ρ₀ ≤ lam := by
  have hp0 : 0 < p := by linarith
  let h := aSyrDensity 3 (m + 1)
  let U : Finset (ZMod (3 ^ (m + 1))) := Finset.univ.filter (fun c => ¬ 3 ∣ c.val)
  have hU_ne : U.Nonempty := by
    refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hgt1 : 1 < 3 ^ (m + 1) := by have : 3 ^ 1 ≤ 3 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
    rw [show (1 : ZMod (3 ^ (m + 1))) = ((1 : ℕ) : ZMod (3 ^ (m + 1))) from Nat.cast_one.symm,
      ZMod.val_natCast, Nat.mod_eq_of_lt hgt1]; decide
  have hh_pos : ∀ c ∈ U, 0 < h c := fun c hc =>
    (aSyrDensity_three_support m).2 c (Finset.mem_filter.mp hc).2
  have hgt : ∀ c ∈ U, h c < minkOpSyr m p h c := fun c hc =>
    aSyrDensity_three_lt_minkOpSyr m hp c (Finset.mem_filter.mp hc).2
  obtain ⟨c_min, hc_min_mem, hc_min⟩ := Finset.exists_min_image U (fun c => minkOpSyr m p h c / h c) hU_ne
  let ρ₀ : ℝ := minkOpSyr m p h c_min / h c_min
  have hρ₀_gt1 : 1 < ρ₀ := (one_lt_div (hh_pos c_min hc_min_mem)).mpr (hgt c_min hc_min_mem)
  refine ⟨ρ₀, hρ₀_gt1, fun v hv_nn hv_pos lam hlam => ?_⟩
  obtain ⟨c₀, hc₀_mem, hc₀⟩ := Finset.exists_min_image U (fun c => v c / h c) hU_ne
  let μ : ℝ := v c₀ / h c₀
  have hμ_pos : 0 < μ := div_pos (hv_pos c₀ (Finset.mem_filter.mp hc₀_mem).2) (hh_pos c₀ hc₀_mem)
  have hle_v : ∀ c : ZMod (3 ^ (m + 1)), μ * h c ≤ v c := fun c => by
    by_cases h3 : 3 ∣ c.val
    · dsimp only [h]; rw [(aSyrDensity_three_support m).1 c h3, mul_zero]; exact hv_nn c
    · have hcU : c ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩
      exact (le_div_iff₀ (hh_pos c hcU)).mp (hc₀ c hcU)
  have hfib_smul : fiberLpSyr m p (fun y => μ * h y) = fun r => μ * fiberLpSyr m p h r := by
    funext r; unfold fiberLpSyr
    have hterm : ∀ t : Fin 3,
        |μ * h (((3 ^ m * t.val + r.val : ℕ) : ZMod (3 ^ (m + 1))))| ^ p =
        μ ^ p * |h (((3 ^ m * t.val + r.val : ℕ) : ZMod (3 ^ (m + 1))))| ^ p := fun t => by
      rw [abs_mul, abs_of_nonneg hμ_pos.le, Real.mul_rpow hμ_pos.le (abs_nonneg _)]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [show (1 / (3 : ℝ)) * (μ ^ p * ∑ t : Fin 3, |h (((3 ^ m * t.val + r.val : ℕ) : ZMod (3 ^ (m + 1))))| ^ p) =
        μ ^ p * ((1 / (3 : ℝ)) * ∑ t : Fin 3, |h (((3 ^ m * t.val + r.val : ℕ) : ZMod (3 ^ (m + 1))))| ^ p) by ring,
      Real.mul_rpow (Real.rpow_nonneg hμ_pos.le p)
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) p)),
      ← Real.rpow_mul hμ_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hfib_mono : ∀ r : ZMod (3 ^ m), fiberLpSyr m p (fun y => μ * h y) r ≤ fiberLpSyr m p v r := fun r => by
    unfold fiberLpSyr
    refine Real.rpow_le_rpow
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) p))
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) (by positivity)) (by positivity)
    have h1 : 0 ≤ μ * h (((3 ^ m * t.val + r.val : ℕ) : ZMod (3 ^ (m + 1)))) :=
      mul_nonneg hμ_pos.le (aSyrDensity_nonneg (by decide) (by decide) _ _)
    have h2 := hle_v (((3 ^ m * t.val + r.val : ℕ) : ZMod (3 ^ (m + 1))))
    rw [abs_of_nonneg h1, abs_of_nonneg (le_trans h1 h2)]
    exact Real.rpow_le_rpow h1 h2 hp0.le
  have hmono : μ * minkOpSyr m p h c₀ ≤ minkOpSyr m p v c₀ := by
    have h1 := aSyrStep_three_mono hfib_mono c₀
    rw [hfib_smul, aSyrStep_three_smul] at h1; exact h1
  have hvc0 : v c₀ = μ * h c₀ := (div_mul_cancel₀ (v c₀) (hh_pos c₀ hc₀_mem).ne').symm
  have h1 : μ * minkOpSyr m p h c₀ ≤ lam * (μ * h c₀) := by
    have := le_trans hmono (hlam c₀ (Finset.mem_filter.mp hc₀_mem).2); rwa [hvc0] at this
  have h2 : minkOpSyr m p h c₀ ≤ lam * h c₀ := by nlinarith
  exact le_trans (hc_min c₀ hc₀_mem) ((div_le_iff₀ (hh_pos c₀ hc₀_mem)).mpr h2)

end Part1Barrier20CollatzWielandt

/-!
===============================================================================
PART 2: THE 4-LINE AFFINE WALL-1 BRIDGE (`[CO1]`, `[CK3]`, `[CL1]`, `[CM1]`, `[CS2]`)
===============================================================================
-/

section Part2AffineWall1Bridge

/-! ### 2.1 Universal 4-Line HM–GM Power Inequality on `p ∈ (1, 2)` -/

/-- **4-Line Universal Elementary Inequality (`[CO1]`)**:
For EVERY `p ∈ (1, 2)` and EVERY `t ≥ 0`:
`(1 + t)^p - 1 - t^p ≤ (2^p - 2) * t^(p / 2)`! -/
theorem one_add_rpow_sub_le_two_rpow_sub_two {p t : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (ht : 0 ≤ t) :
    (1 + t) ^ p - 1 - t ^ p ≤ (2 ^ p - 2) * t ^ (p / 2) := by
  have hp0 : 0 < p := by linarith
  -- Auxiliary: prove the inequality for `y ≥ 1` via 2-step calculus + weighted HM–GM!
  have hge1 : ∀ y : ℝ, 1 ≤ y → (1 + y) ^ p - 1 - y ^ p ≤ (2 ^ p - 2) * y ^ (p / 2) := by
    intro y hy
    -- Step 1: `h(x) := (x^p - 1) - (x + 1)^(p - 1) * (x - 1) ≥ 0` for all `x ≥ 1`!
    let h : ℝ → ℝ := fun x => (x ^ p - 1) - (x + 1) ^ (p - 1) * (x - 1)
    have hderiv_h : ∀ x : ℝ, 1 < x →
        HasDerivAt h (p * x ^ (p - 1) - ((p - 1) * (x + 1) ^ (p - 2) * (x - 1) + (x + 1) ^ (p - 1))) x := by
      intro x hx1
      have hx0 : 0 < x := by linarith
      have hx1p : 0 < x + 1 := by linarith
      have h1 : HasDerivAt (fun z : ℝ => z ^ p - 1) (p * x ^ (p - 1) - 0) x :=
        (Real.hasDerivAt_rpow_const (Or.inl hx0.ne')).sub (hasDerivAt_const x (1 : ℝ))
      have ha : HasDerivAt (fun z : ℝ => z + 1) (1 + 0) x :=
        (hasDerivAt_id x).add (hasDerivAt_const x (1 : ℝ))
      have h2 := ha.rpow_const (p := p - 1) (Or.inl hx1p.ne')
      have h3 : HasDerivAt (fun z : ℝ => z - 1) (1 - 0) x :=
        (hasDerivAt_id x).sub (hasDerivAt_const x (1 : ℝ))
      refine (h1.sub (h2.mul h3)).congr_deriv ?_
      rw [show p - 1 - 1 = p - 2 by ring]; ring
    have hh_ge0 : ∀ x ∈ Set.Ici (1 : ℝ), 0 ≤ h x := by
      have hh_mono : MonotoneOn h (Set.Ici (1 : ℝ)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
        · refine ContinuousOn.sub (ContinuousOn.sub ?_ continuousOn_const) (ContinuousOn.mul ?_ ?_)
          · exact continuousOn_id.rpow_const fun _ _ => Or.inr hp0.le
          · exact (continuousOn_id.add continuousOn_const).rpow_const fun x hx =>
              Or.inl (by change x + 1 ≠ 0; linarith [Set.mem_Ici.mp hx])
          · exact continuousOn_id.sub continuousOn_const
        · rw [interior_Ici]
          exact fun x hx => (hderiv_h x (Set.mem_Ioi.mp hx)).differentiableAt.differentiableWithinAt
        · rw [interior_Ici]
          intro x hx
          have hx1 : 1 < x := Set.mem_Ioi.mp hx
          have hx0 : 0 < x := by linarith
          have hx1p : 0 < x + 1 := by linarith
          rw [(hderiv_h x hx1).deriv]
          have ham := Real.geom_mean_le_arith_mean2_weighted
            (show (0 : ℝ) ≤ p - 1 by linarith) (show (0 : ℝ) ≤ 2 - p by linarith)
            (inv_nonneg.mpr hx0.le) (inv_nonneg.mpr hx1p.le) (by ring : (p - 1) + (2 - p) = 1)
          have hgm_eq : x⁻¹ ^ (p - 1) * (x + 1)⁻¹ ^ (2 - p) = (x ^ (p - 1) * (x + 1) ^ (2 - p))⁻¹ := by
            rw [Real.inv_rpow hx0.le, Real.inv_rpow hx1p.le, mul_inv]
          have hprod_pos : 0 < x ^ (p - 1) * (x + 1) ^ (2 - p) :=
            mul_pos (Real.rpow_pos_of_pos hx0 _) (Real.rpow_pos_of_pos hx1p _)
          have hxp_pos : 0 < x + p - 1 := by linarith
          have harith : (p - 1) * x⁻¹ + (2 - p) * (x + 1)⁻¹ = (x + p - 1) / (x * (x + 1)) := by
            field_simp [hx0.ne', hx1p.ne']; ring
          rw [hgm_eq, harith] at ham
          have hhm : x * (x + 1) / (x + p - 1) ≤ x ^ (p - 1) * (x + 1) ^ (2 - p) := by
            have h1' := (inv_le_iff_one_le_mul₀ hprod_pos).mp ham
            rw [div_mul_eq_mul_div, one_le_div (mul_pos hx0 hx1p)] at h1'
            exact (div_le_iff₀ hxp_pos).mpr (by linarith)
          have halg : p * x + 2 - p ≤ p * (x * (x + 1) / (x + p - 1)) := by
            rw [mul_div_assoc', le_div_iff₀ hxp_pos]
            have hnn3 : 0 ≤ (p - 1) * (2 - p) * (x - 1) :=
              mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
            nlinarith
          have hkey : p * x + 2 - p ≤ p * (x ^ (p - 1) * (x + 1) ^ (2 - p)) :=
            le_trans halg (mul_le_mul_of_nonneg_left hhm hp0.le)
          have hpow_split : (x + 1) ^ (p - 1) = (x + 1) ^ (p - 2) * (x + 1) := by
            rw [← Real.rpow_add_one hx1p.ne']; congr 1; ring
          have hpow_inv : (x + 1) ^ (p - 2) * (x + 1) ^ (2 - p) = 1 := by
            rw [← Real.rpow_add hx1p, show (p - 2) + (2 - p) = 0 by ring, Real.rpow_zero]
          have h2p_pos : 0 < (x + 1) ^ (p - 2) := Real.rpow_pos_of_pos hx1p _
          have hmul_key := mul_le_mul_of_nonneg_left hkey h2p_pos.le
          have hrhs_eq : (x + 1) ^ (p - 2) * (p * (x ^ (p - 1) * (x + 1) ^ (2 - p))) = p * x ^ (p - 1) := by
            calc _ = p * x ^ (p - 1) * ((x + 1) ^ (p - 2) * (x + 1) ^ (2 - p)) := by ring
              _ = p * x ^ (p - 1) := by rw [hpow_inv, mul_one]
          rw [hrhs_eq] at hmul_key
          rw [hpow_split]
          linarith
      intro x hx
      have h1 : h 1 = 0 := by dsimp only [h]; norm_num
      rw [← h1]
      exact hh_mono (le_refl 1) hx hx
    -- Step 2: `φ(x) := x^(-p/2) * ((1 + x)^p - 1 - x^p)` is ANTITONE on `[1, ∞)`!
    let φ : ℝ → ℝ := fun x => x ^ (-(p / 2)) * ((1 + x) ^ p - 1 - x ^ p)
    have hderiv_φ : ∀ x : ℝ, 1 < x →
        HasDerivAt φ (-((p / 2) * x ^ (-(p / 2) - 1) * h x)) x := by
      intro x hx1
      have hx0 : 0 < x := by linarith
      have h1x : 0 < 1 + x := by linarith
      have ha : HasDerivAt (fun z : ℝ => z ^ (-(p / 2))) (-(p / 2) * x ^ (-(p / 2) - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
      have hlin : HasDerivAt (fun z : ℝ => 1 + z) (0 + 1) x :=
        (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)
      have hb1 := hlin.rpow_const (p := p) (Or.inl h1x.ne')
      have hb2 : HasDerivAt (fun z : ℝ => z ^ p) (p * x ^ (p - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
      refine (ha.mul ((hb1.sub (hasDerivAt_const x (1 : ℝ))).sub hb2)).congr_deriv ?_
      have hxpow : x ^ (-(p / 2)) = x ^ (-(p / 2) - 1) * x := by
        rw [← Real.rpow_add_one hx0.ne']; congr 1; ring
      have h1xpow : (1 + x) ^ p = (1 + x) ^ (p - 1) * (1 + x) := by
        rw [← Real.rpow_add_one h1x.ne']; congr 1; ring
      have hxp : x ^ p = x ^ (p - 1) * x := by
        rw [← Real.rpow_add_one hx0.ne']; congr 1; ring
      dsimp only [h]
      simp only [Pi.sub_apply]
      rw [hxpow, h1xpow, hxp, show x + 1 = 1 + x by ring]; ring
    have hφ_anti : AntitoneOn φ (Set.Ici (1 : ℝ)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 1)
      · refine ContinuousOn.mul ?_ (ContinuousOn.sub (ContinuousOn.sub ?_ continuousOn_const) ?_)
        · exact continuousOn_id.rpow_const fun x hx => Or.inl (by dsimp only [id]; linarith [Set.mem_Ici.mp hx])
        · exact (continuousOn_const.add continuousOn_id).rpow_const fun _ _ => Or.inr hp0.le
        · exact continuousOn_id.rpow_const fun _ _ => Or.inr hp0.le
      · rw [interior_Ici]
        exact fun x hx => (hderiv_φ x (Set.mem_Ioi.mp hx)).differentiableAt.differentiableWithinAt
      · rw [interior_Ici]
        intro x hx
        have hx1 : 1 < x := Set.mem_Ioi.mp hx
        have hx0 : 0 < x := by linarith
        rw [(hderiv_φ x hx1).deriv]
        have hfac_nn : 0 ≤ (p / 2) * x ^ (-(p / 2) - 1) * h x :=
          mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hx0.le _)) (hh_ge0 x hx1.le)
        linarith
    have hφ_le : φ y ≤ φ 1 := hφ_anti (le_refl 1) hy hy
    have hφ1 : φ 1 = 2 ^ p - 2 := by
      dsimp only [φ]
      rw [Real.one_rpow, one_mul, Real.one_rpow, show (1 : ℝ) + 1 = 2 by norm_num]; ring
    rw [hφ1] at hφ_le
    dsimp only [φ] at hφ_le
    have hy0 : 0 < y := by linarith
    have hmul := mul_le_mul_of_nonneg_left hφ_le (Real.rpow_nonneg hy0.le (p / 2))
    have hcancel : y ^ (p / 2) * y ^ (-(p / 2)) = 1 := by
      rw [← Real.rpow_add hy0, add_neg_cancel, Real.rpow_zero]
    calc (1 + y) ^ p - 1 - y ^ p
        = (y ^ (p / 2) * y ^ (-(p / 2))) * ((1 + y) ^ p - 1 - y ^ p) := by rw [hcancel, one_mul]
      _ = y ^ (p / 2) * (y ^ (-(p / 2)) * ((1 + y) ^ p - 1 - y ^ p)) := by ring
      _ ≤ y ^ (p / 2) * (2 ^ p - 2) := hmul
      _ = (2 ^ p - 2) * y ^ (p / 2) := mul_comm _ _
  -- Step 3: Extend from `y ≥ 1` to ALL `t ≥ 0` via `t ↔ 1/t` symmetry!
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [Real.zero_rpow hp0.ne', Real.zero_rpow (by positivity : p / 2 ≠ 0)]
  · rcases le_or_gt 1 t with h1t | ht1
    · exact hge1 t h1t
    · have hinv : 1 ≤ t⁻¹ := one_le_inv₀ ht_pos |>.mpr ht1.le
      have h1 := hge1 t⁻¹ hinv
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ht_pos.le p)
      have h1t : t ^ p * (1 + t⁻¹) ^ p = (1 + t) ^ p := by
        rw [← Real.mul_rpow ht_pos.le (by positivity)]
        congr 1; field_simp [ht_pos.ne']; ring
      have h2t : t ^ p * t⁻¹ ^ p = 1 := by
        rw [← Real.mul_rpow ht_pos.le (inv_nonneg.mpr ht_pos.le), mul_inv_cancel₀ ht_pos.ne', Real.one_rpow]
      have h3t : t ^ p * t⁻¹ ^ (p / 2) = t ^ (p / 2) := by
        rw [Real.inv_rpow ht_pos.le, ← Real.rpow_neg ht_pos.le, ← Real.rpow_add ht_pos]
        congr 1; ring
      calc (1 + t) ^ p - 1 - t ^ p
          = t ^ p * ((1 + t⁻¹) ^ p - 1 - t⁻¹ ^ p) := by
            rw [mul_sub, mul_sub, mul_one, h1t, h2t]; ring
        _ ≤ t ^ p * ((2 ^ p - 2) * t⁻¹ ^ (p / 2)) := hmul
        _ = (2 ^ p - 2) * (t ^ p * t⁻¹ ^ (p / 2)) := by ring
        _ = (2 ^ p - 2) * t ^ (p / 2) := by rw [h3t]

/-- Homogeneous 2-variable form: `(a + b)^p - a^p - b^p ≤ (2^p - 2) * (a * b)^(p / 2)` (`a, b ≥ 0, p ∈ (1, 2)`). -/
theorem add_rpow_sub_le_two_rpow_sub_two {p a b : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p - a ^ p - b ^ p ≤ (2 ^ p - 2) * (a * b) ^ (p / 2) := by
  have hp0 : 0 < p := by linarith
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [Real.zero_rpow hp0.ne', Real.zero_rpow (by positivity : p / 2 ≠ 0)]
  · have h := one_add_rpow_sub_le_two_rpow_sub_two hp1 hp2 (div_nonneg hb ha_pos.le)
    have hmul := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg ha_pos.le p)
    have h1 : a ^ p * (1 + b / a) ^ p = (a + b) ^ p := by
      rw [← Real.mul_rpow ha_pos.le (by positivity)]; congr 1; field_simp [ha_pos.ne']
    have h2 : a ^ p * (b / a) ^ p = b ^ p := by
      rw [← Real.mul_rpow ha_pos.le (div_nonneg hb ha_pos.le), mul_div_cancel₀ _ ha_pos.ne']
    have h3 : a ^ p * (b / a) ^ (p / 2) = (a * b) ^ (p / 2) := by
      rw [show a ^ p = (a ^ 2) ^ (p / 2) by rw [← Real.rpow_natCast, ← Real.rpow_mul ha_pos.le]; congr 1; ring,
        ← Real.mul_rpow (sq_nonneg a) (div_nonneg hb ha_pos.le)]
      congr 1; field_simp [ha_pos.ne']
    calc (a + b) ^ p - a ^ p - b ^ p
        = a ^ p * ((1 + b / a) ^ p - 1 - (b / a) ^ p) := by rw [mul_sub, mul_sub, mul_one, h1, h2]
      _ ≤ a ^ p * ((2 ^ p - 2) * (b / a) ^ (p / 2)) := hmul
      _ = (2 ^ p - 2) * (a ^ p * (b / a) ^ (p / 2)) := by ring
      _ = (2 ^ p - 2) * (a * b) ^ (p / 2) := by rw [h3]

/-- Concave finite Jensen inequality (`q ∈ (0, 1)`): `(1/n) ∑ (f i)^q ≤ ((1/n) ∑ f i)^q` for `f ≥ 0`. -/
theorem finite_avg_rpow_le_of_le_one {n : ℕ} (hn : 0 < n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {f : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i) :
    (1 / (n : ℝ)) * ∑ i : Fin n, (f i) ^ q ≤ ((1 / (n : ℝ)) * ∑ i : Fin n, f i) ^ q := by
  have hp : 1 < 1 / q := (one_lt_div hq0).mpr hq1
  have h := finite_avg_rpow_ge hn hp (f := fun i => (f i) ^ q) (fun i => Real.rpow_nonneg (hf i) q)
  have hrew : ∀ i : Fin n, ((f i) ^ q) ^ (1 / q) = f i := fun i => by
    rw [← Real.rpow_mul (hf i), mul_one_div_cancel hq0.ne', Real.rpow_one]
  simp_rw [hrew] at h
  have hnn : 0 ≤ (1 / (n : ℝ)) * ∑ i : Fin n, (f i) ^ q :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hf i) q)
  have hle := Real.rpow_le_rpow (Real.rpow_nonneg hnn (1 / q)) h hq0.le
  rwa [← Real.rpow_mul hnn, one_div_mul_cancel hq0.ne', Real.rpow_one] at hle

/-! ### 2.2 Exact Decoupled Kesten–Lyapunov Rate `rDecPow p` and `K_2` / `K_3^{Syr}` Bridge -/

/-- Exact Kesten–Lyapunov decoupled `L^p` contraction rate `rDecPow p := 3^(p - 1) / (2^p - 1)`
(IDENTICAL for BOTH `K_2` and `K_3^{Syr}`!). -/
noncomputable def rDecPow (p : ℝ) : ℝ :=
  (3 : ℝ) ^ (p - 1) / ((2 : ℝ) ^ p - 1)

/-- Exact closed-form affine Wall-1 bridge constant
`bridgeConst p := 2^p * (2^p - 2) / ((2^p + 1) * (2^p - 1 - 3^(p - 1)))` (`p ∈ (1, 2)`). -/
noncomputable def bridgeConst (p : ℝ) : ℝ :=
  (2 : ℝ) ^ p * ((2 : ℝ) ^ p - 2) / (((2 : ℝ) ^ p + 1) * ((2 : ℝ) ^ p - 1 - (3 : ℝ) ^ (p - 1)))

/-- **Exact Kesten–Goldie `κ = 2` Trichotomy of `rDecPow p`**:
1. `rDecPow 1 = 1` and `rDecPow 2 = 1`,
2. `0 < rDecPow p ∧ rDecPow p < 1` STRICTLY for ALL `p ∈ (1, 2)`,
3. `1 < rDecPow p` STRICTLY for ALL `p > 2`! -/
theorem rDecPow_trichotomy :
    rDecPow 1 = 1 ∧
    rDecPow 2 = 1 ∧
    (∀ {p : ℝ}, 1 < p → p < 2 → 0 < rDecPow p ∧ rDecPow p < 1) ∧
    (∀ {p : ℝ}, 2 < p → 1 < rDecPow p) := by
  have h1 : rDecPow 1 = 1 := by unfold rDecPow; norm_num
  have h2 : rDecPow 2 = 1 := by unfold rDecPow; norm_num
  -- Strict convexity of `φ(x) := (3/2)^x + (1/2)^x` on `ℝ` (`φ(0) = 2, φ(1) = 2`):
  have hsc_pos : ∀ a : ℝ, 0 < a → a ≠ 1 → StrictConvexOn ℝ Set.univ (fun x : ℝ => a ^ x) := by
    intro a ha hne1
    have hlog : Real.log a ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ha hne1
    refine ⟨convex_univ, fun x _ y _ hxy c d hc hd hcd => ?_⟩
    have h1 := strictConvexOn_exp.2 (Set.mem_univ (x * Real.log a)) (Set.mem_univ (y * Real.log a))
      (fun heq => hxy (mul_right_cancel₀ hlog heq)) hc hd hcd
    simp only [smul_eq_mul] at h1 ⊢
    rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos ha, Real.rpow_def_of_pos ha]
    have hrew : Real.log a * (c * x + d * y) = c * (x * Real.log a) + d * (y * Real.log a) := by ring
    rw [hrew, mul_comm (Real.log a) x, mul_comm (Real.log a) y]
    exact h1
  have hsc_sum : StrictConvexOn ℝ Set.univ (fun x : ℝ => (3 / 2 : ℝ) ^ x + (1 / 2 : ℝ) ^ x) :=
    (hsc_pos (3 / 2) (by norm_num) (by norm_num)).add (hsc_pos (1 / 2) (by norm_num) (by norm_num))
  have hlt12 : ∀ {p : ℝ}, 1 < p → p < 2 → 0 < rDecPow p ∧ rDecPow p < 1 := by
    intro p hp1 hp2
    have h2p_gt1 : (1 : ℝ) < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) (by linarith)
    have hden_pos : 0 < (2 : ℝ) ^ p - 1 := by linarith
    refine ⟨div_pos (Real.rpow_pos_of_pos (by norm_num) _) hden_pos, ?_⟩
    unfold rDecPow
    rw [div_lt_one hden_pos]
    let t := p - 1
    have ht0 : 0 < t := by linarith
    have ht1 : 0 < 1 - t := by linarith
    have hcv := hsc_sum.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) (by norm_num) ht1 ht0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.rpow_zero, Real.rpow_one] at hcv
    have h2_eq : (1 - t) * (1 + 1) + t * (3 / 2 + 1 / 2) = 2 := by ring
    rw [h2_eq] at hcv
    -- Multiply `(3/2)^(p-1) + (1/2)^(p-1) < 2` by `2^(p-1) > 0`:
    have hmul := mul_lt_mul_of_pos_left hcv (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) t)
    have h3 : (2 : ℝ) ^ t * (3 / 2 : ℝ) ^ t = (3 : ℝ) ^ t := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have h1' : (2 : ℝ) ^ t * (1 / 2 : ℝ) ^ t = 1 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have h2p : (2 : ℝ) ^ t * 2 = (2 : ℝ) ^ p := by
      rw [← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; dsimp only [t]; ring
    rw [mul_add, h3, h1', h2p] at hmul
    linarith
  have hgt2 : ∀ {p : ℝ}, 2 < p → 1 < rDecPow p := by
    intro p hp2
    have h2p_gt1 : (1 : ℝ) < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) (by linarith)
    have hden_pos : 0 < (2 : ℝ) ^ p - 1 := by linarith
    unfold rDecPow
    rw [one_lt_div hden_pos]
    let t := p - 1
    have ht1 : 1 < t := by linarith
    have ht0 : 0 < t := by linarith
    have hcv := hsc_sum.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t) ht0.ne
      (show 0 < 1 - 1 / t by rw [sub_pos, div_lt_one ht0]; exact ht1)
      (by positivity : 0 < 1 / t) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.rpow_zero] at hcv
    rw [one_div_mul_cancel ht0.ne', Real.rpow_one, Real.rpow_one] at hcv
    have hsum_gt2 : 2 < (3 / 2 : ℝ) ^ t + (1 / 2 : ℝ) ^ t := by
      have h0 : (1 - 1 / t) * (1 + 1) = 2 - 2 / t := by ring
      rw [h0] at hcv
      have : 2 / t < 1 / t * ((3 / 2 : ℝ) ^ t + (1 / 2 : ℝ) ^ t) := by linarith
      have hmul := mul_lt_mul_of_pos_left this ht0
      rw [mul_div_cancel₀ _ ht0.ne', ← mul_assoc, mul_one_div_cancel ht0.ne', one_mul] at hmul
      exact hmul
    have hmul := mul_lt_mul_of_pos_left hsum_gt2 (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) t)
    have h3 : (2 : ℝ) ^ t * (3 / 2 : ℝ) ^ t = (3 : ℝ) ^ t := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have h1' : (2 : ℝ) ^ t * (1 / 2 : ℝ) ^ t = 1 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have h2p : (2 : ℝ) ^ t * 2 = (2 : ℝ) ^ p := by
      rw [← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; dsimp only [t]; ring
    rw [mul_add, h3, h1', h2p] at hmul
    linarith
  exact ⟨h1, h2, hlt12, hgt2⟩

/-- Exact `p`-th moment `M_m(p) := 𝔼[h_m^p]` for Tao's `K_2` densities `hm m`. -/
noncomputable def momentK2 (m : ℕ) (p : ℝ) : ℝ :=
  taoHaarAvg (fun y : Fin (3 ^ m) => (hm m y) ^ p)

/-- Exact Kesten–Lyapunov cross-term `C_m(p) := 𝔼[(b_{m+1} + (1/4) T_4 h_{m+1})^p - b_{m+1}^p - ((1/4) T_4 h_{m+1})^p]`
for Tao's `K_2`. -/
noncomputable def crossTermK2 (m : ℕ) (p : ℝ) : ℝ :=
  taoHaarAvg (fun y : Fin (3 ^ (m + 1)) =>
    (bm m y + (1 / 4 : ℝ) * hm (m + 1) (T4Map (m + 1) y)) ^ p -
    (bm m y) ^ p - ((1 / 4 : ℝ) * hm (m + 1) (T4Map (m + 1) y)) ^ p)

/-- **Exact Finite Kesten–Lyapunov Identity for `K_2` (`[CM1]`)**:
For EVERY `m : ℕ` and EVERY `p > 0`:
`momentK2 (m + 1) p = rDecPow p * momentK2 m p + crossTermK2 m p / (1 - 4^(-p))`! -/
theorem momentK2_kesten_lyapunov_exact (m : ℕ) {p : ℝ} (hp : 0 < p) :
    momentK2 (m + 1) p = rDecPow p * momentK2 m p + crossTermK2 m p / (1 - (4 : ℝ) ^ (-p)) := by
  have h1 : (fun y : Fin (3 ^ (m + 1)) => (hm (m + 1) y) ^ p) =
      fun y => (bm m y) ^ p +
        (((1 / 4 : ℝ) * hm (m + 1) (T4Map (m + 1) y)) ^ p +
         ((bm m y + (1 / 4 : ℝ) * hm (m + 1) (T4Map (m + 1) y)) ^ p -
          (bm m y) ^ p - ((1 / 4 : ℝ) * hm (m + 1) (T4Map (m + 1) y)) ^ p)) := by
    funext y
    have hsp := (hm_L1_spec m).2.2 y
    rw [hsp, add_comm ((1 / 4 : ℝ) * _)]; ring
  have hu : taoHaarAvg (fun y : Fin (3 ^ (m + 1)) => ((1 / 4 : ℝ) * hm (m + 1) (T4Map (m + 1) y)) ^ p) =
      (4 : ℝ) ^ (-p) * momentK2 (m + 1) p := by
    have hfn : (fun y : Fin (3 ^ (m + 1)) => ((1 / 4 : ℝ) * hm (m + 1) (T4Map (m + 1) y)) ^ p) =
        fun y => (4 : ℝ) ^ (-p) * (hm (m + 1) (T4Map (m + 1) y)) ^ p := by
      funext y
      rw [Real.mul_rpow (by norm_num) ((hm_L1_spec (m + 1)).1 _).le, one_div,
        Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    rw [hfn, taoHaarAvg_const_mul, taoHaarAvg_comp_T4Map (fun y => (hm (m + 1) y) ^ p)]
    rfl
  have hb := taoHaarAvg_k2Branch_rpow (fun x => ((hm_L1_spec m).1 x).le) hp
  have hsum : momentK2 (m + 1) p =
      ((1 / 3 : ℝ) * ((3 / 4 : ℝ) ^ p + (3 / 2 : ℝ) ^ p)) * momentK2 m p +
      (4 : ℝ) ^ (-p) * momentK2 (m + 1) p + crossTermK2 m p := by
    conv_lhs => unfold momentK2
    rw [h1, taoHaarAvg_add, taoHaarAvg_add, hu]
    have hb' : taoHaarAvg (fun y : Fin (3 ^ (m + 1)) => (bm m y) ^ p) =
        ((1 / 3 : ℝ) * ((3 / 4 : ℝ) ^ p + (3 / 2 : ℝ) ^ p)) * momentK2 m p := hb
    rw [hb']; change _ + (_ + crossTermK2 m p) = _; ring
  have h4p_gt1 : (1 : ℝ) < (4 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) hp
  have h1m_pos : 0 < 1 - (4 : ℝ) ^ (-p) := by
    rw [Real.rpow_neg (by norm_num)]
    have := inv_lt_one_of_one_lt₀ h4p_gt1; linarith
  have h2p_gt1 : (1 : ℝ) < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) hp
  have hcoeff : ((1 / 3 : ℝ) * ((3 / 4 : ℝ) ^ p + (3 / 2 : ℝ) ^ p)) / (1 - (4 : ℝ) ^ (-p)) = rDecPow p := by
    unfold rDecPow
    have h4eq : (4 : ℝ) ^ p = (2 : ℝ) ^ p * (2 : ℝ) ^ p := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have h34 : (3 / 4 : ℝ) ^ p = (3 : ℝ) ^ p / ((2 : ℝ) ^ p * (2 : ℝ) ^ p) := by
      rw [Real.div_rpow (by norm_num) (by norm_num) p, h4eq]
    have h32 : (3 / 2 : ℝ) ^ p = (3 : ℝ) ^ p / (2 : ℝ) ^ p :=
      Real.div_rpow (by norm_num) (by norm_num) p
    have h4neg : (4 : ℝ) ^ (-p) = 1 / ((2 : ℝ) ^ p * (2 : ℝ) ^ p) := by
      rw [Real.rpow_neg (by norm_num), h4eq, one_div]
    have h3p : (3 : ℝ) ^ p = 3 * (3 : ℝ) ^ (p - 1) := by
      rw [mul_comm, ← Real.rpow_add_one (by norm_num : (3 : ℝ) ≠ 0)]; congr 1; ring
    have h2p_ne : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) p).ne'
    have h2m1_ne : (2 : ℝ) ^ p - 1 ≠ 0 := by linarith
    have h2p1_ne : (2 : ℝ) ^ p + 1 ≠ 0 := by linarith
    have h1m_ne : 1 - 1 / ((2 : ℝ) ^ p * (2 : ℝ) ^ p) ≠ 0 := by rw [← h4neg]; exact h1m_pos.ne'
    rw [h34, h32, h4neg, h3p, div_eq_div_iff h1m_ne h2m1_ne]
    field_simp [h2p_ne]
    ring
  have hsolve : momentK2 (m + 1) p =
      (((1 / 3 : ℝ) * ((3 / 4 : ℝ) ^ p + (3 / 2 : ℝ) ^ p)) * momentK2 m p + crossTermK2 m p) /
        (1 - (4 : ℝ) ^ (-p)) := by
    rw [eq_div_iff h1m_pos.ne']; linarith
  rw [hsolve, add_div, mul_div_right_comm, hcoeff]

/-- Exact linear-recurrence ceiling lemma: if `x 0 = 1`, `0 ≤ r < 1`, `0 ≤ B`, and
`∀ m, x (m + 1) ≤ r * x m + B`, then `∀ m, x m ≤ max 1 (B / (1 - r))`. -/
theorem linear_recurrence_le_max {x : ℕ → ℝ} {r B : ℝ}
    (hx0 : x 0 = 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hstep : ∀ m, x (m + 1) ≤ r * x m + B) :
    ∀ m, x m ≤ max 1 (B / (1 - r)) := by
  let M := max 1 (B / (1 - r))
  have h1M : 1 ≤ M := le_max_left _ _
  have hBM : B / (1 - r) ≤ M := le_max_right _ _
  have h1r : 0 < 1 - r := by linarith
  have hBM' : B ≤ (1 - r) * M := by linarith [(div_le_iff₀ h1r).mp hBM]
  intro m
  induction m with
  | zero => rw [hx0]; exact h1M
  | succ m ih =>
    calc x (m + 1) ≤ r * x m + B := hstep m
      _ ≤ r * M + (1 - r) * M := add_le_add (mul_le_mul_of_nonneg_left ih hr0) hBM'
      _ = M := by ring

/-- Exact algebraic cancellation identity `(2^p - 2) / (2^p * (1 - 4^(-p)) * (1 - rDecPow p)) = bridgeConst p`. -/
private theorem bridge_const_algebra {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    ((2 : ℝ) ^ p - 2) / ((2 : ℝ) ^ p * (1 - (4 : ℝ) ^ (-p))) / (1 - rDecPow p) = bridgeConst p := by
  have h2p_gt1 : (1 : ℝ) < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) (by linarith)
  have h2p_ne : (2 : ℝ) ^ p ≠ 0 := by linarith
  have h2m1_ne : (2 : ℝ) ^ p - 1 ≠ 0 := by linarith
  have h2p1_ne : (2 : ℝ) ^ p + 1 ≠ 0 := by linarith
  have hrlt : rDecPow p < 1 := (rDecPow_trichotomy.2.2.1 hp1 hp2).2
  have h1mr_ne : 1 - rDecPow p ≠ 0 := by linarith
  have hgap_ne : (2 : ℝ) ^ p - 1 - (3 : ℝ) ^ (p - 1) ≠ 0 := by
    unfold rDecPow at hrlt; rw [div_lt_one (by linarith)] at hrlt; linarith
  have h4neg : (4 : ℝ) ^ (-p) = 1 / ((2 : ℝ) ^ p * (2 : ℝ) ^ p) := by
    rw [Real.rpow_neg (by norm_num), one_div, show (4 : ℝ) ^ p = (2 : ℝ) ^ p * (2 : ℝ) ^ p by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num]
  have h1m4_ne : 1 - (4 : ℝ) ^ (-p) ≠ 0 := by
    have : (1 : ℝ) < (4 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) (by linarith)
    rw [Real.rpow_neg (by norm_num)]; linarith [inv_lt_one_of_one_lt₀ this]
  rw [div_div]
  unfold bridgeConst
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero h2p_ne h1m4_ne) h1mr_ne) (mul_ne_zero h2p1_ne hgap_ne)]
  unfold rDecPow
  rw [h4neg]
  field_simp [h2p_ne, h2m1_ne]
  ring

/-- **THE 4-LINE AFFINE WALL-1 BRIDGE FOR `K_2` (`[CO1]`)**:
For EVERY `p ∈ (1, 2)` and EVERY `D ≥ 0`:
if the `L^2` shell energies satisfy `∀ m, secondMoment (m + 1) - secondMoment m ≤ D`,
then EVERY `p`-th moment `M_m(p) = 𝔼[h_m^p]` is uniformly bounded for ALL `m : ℕ`:
`momentK2 m p ≤ max 1 (bridgeConst p * ((15 / 8) * D) ^ (p / 2))`! -/
theorem wall1_affine_l2_to_lp_bridge_K2 {p D : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (_hD : 0 ≤ D)
    (hE : ∀ m, secondMoment (m + 1) - secondMoment m ≤ D) :
    ∀ m : ℕ, momentK2 m p ≤ max 1 (bridgeConst p * ((15 / 8 : ℝ) * D) ^ (p / 2)) := by
  have hp0 : 0 < p := by linarith
  have h4p_gt1 : (1 : ℝ) < (4 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) hp0
  have h1m_pos : 0 < 1 - (4 : ℝ) ^ (-p) := by
    rw [Real.rpow_neg (by norm_num)]; linarith [inv_lt_one_of_one_lt₀ h4p_gt1]
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  have h2p_gt2 : (2 : ℝ) < (2 : ℝ) ^ p := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hp1
  have hr := rDecPow_trichotomy.2.2.1 hp1 hp2
  have hstep : ∀ m : ℕ, momentK2 (m + 1) p ≤ rDecPow p * momentK2 m p +
      (((2 : ℝ) ^ p - 2) / ((2 : ℝ) ^ p * (1 - (4 : ℝ) ^ (-p)))) * ((15 / 8 : ℝ) * D) ^ (p / 2) := by
    intro m
    rw [momentK2_kesten_lyapunov_exact m hp0]
    have hpt : ∀ y : Fin (3 ^ (m + 1)),
        (bm m y + (1 / 4 : ℝ) * hm (m + 1) (T4Map (m + 1) y)) ^ p -
        (bm m y) ^ p - ((1 / 4 : ℝ) * hm (m + 1) (T4Map (m + 1) y)) ^ p ≤
        ((2 : ℝ) ^ p - 2) / (2 : ℝ) ^ p * (hm (m + 1) (T4Map (m + 1) y) * bm m y) ^ (p / 2) := by
      intro y
      have h1 := add_rpow_sub_le_two_rpow_sub_two hp1 hp2 ((hm_L1_spec m).2.1 y)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) ((hm_L1_spec (m + 1)).1 (T4Map (m + 1) y)).le)
      have hfac : (bm m y * ((1 / 4 : ℝ) * hm (m + 1) (T4Map (m + 1) y))) ^ (p / 2) =
          ((2 : ℝ) ^ p)⁻¹ * (hm (m + 1) (T4Map (m + 1) y) * bm m y) ^ (p / 2) := by
        rw [show bm m y * ((1 / 4 : ℝ) * hm (m + 1) (T4Map (m + 1) y)) =
            (1 / 4 : ℝ) * (hm (m + 1) (T4Map (m + 1) y) * bm m y) by ring,
          Real.mul_rpow (by norm_num) (mul_nonneg ((hm_L1_spec (m + 1)).1 _).le ((hm_L1_spec m).2.1 y))]
        congr 1
        rw [show (1 / 4 : ℝ) = ((2 : ℝ)⁻¹) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num), Real.inv_rpow (by norm_num)]
        congr 2; ring
      rw [hfac] at h1
      calc _ ≤ ((2 : ℝ) ^ p - 2) * (((2 : ℝ) ^ p)⁻¹ * (hm (m + 1) (T4Map (m + 1) y) * bm m y) ^ (p / 2)) := h1
        _ = ((2 : ℝ) ^ p - 2) / (2 : ℝ) ^ p * (hm (m + 1) (T4Map (m + 1) y) * bm m y) ^ (p / 2) := by ring
    have havg_le : crossTermK2 m p ≤
        ((2 : ℝ) ^ p - 2) / (2 : ℝ) ^ p *
          taoHaarAvg (fun y => (hm (m + 1) (T4Map (m + 1) y) * bm m y) ^ (p / 2)) := by
      unfold crossTermK2
      rw [← taoHaarAvg_const_mul]
      exact taoHaarAvg_mono hpt
    have hjen : taoHaarAvg (fun y => (hm (m + 1) (T4Map (m + 1) y) * bm m y) ^ (p / 2)) ≤
        (taoHaarAvg (fun y => hm (m + 1) (T4Map (m + 1) y) * bm m y)) ^ (p / 2) :=
      finite_avg_rpow_le_of_le_one (Nat.pow_pos (by decide)) (by linarith) (by linarith)
        (fun y => mul_nonneg ((hm_L1_spec (m + 1)).1 _).le ((hm_L1_spec m).2.1 y))
    have hL4 : taoHaarAvg (fun y => hm (m + 1) (T4Map (m + 1) y) * bm m y) =
        (15 / 8 : ℝ) * (secondMoment (m + 1) - secondMoment m) := by
      linarith [(hm_L4_shell_energy m).1]
    have hprod_le : (taoHaarAvg (fun y => hm (m + 1) (T4Map (m + 1) y) * bm m y)) ^ (p / 2) ≤
        ((15 / 8 : ℝ) * D) ^ (p / 2) := by
      rw [hL4]
      exact Real.rpow_le_rpow (mul_nonneg (by norm_num) (hm_L4_shell_energy m).2.1)
        (mul_le_mul_of_nonneg_left (hE m) (by norm_num)) (by positivity)
    have hcross : crossTermK2 m p ≤ ((2 : ℝ) ^ p - 2) / (2 : ℝ) ^ p * ((15 / 8 : ℝ) * D) ^ (p / 2) :=
      le_trans havg_le (mul_le_mul_of_nonneg_left (le_trans hjen hprod_le) (div_nonneg (by linarith) h2p_pos.le))
    have hdiv : crossTermK2 m p / (1 - (4 : ℝ) ^ (-p)) ≤
        (((2 : ℝ) ^ p - 2) / ((2 : ℝ) ^ p * (1 - (4 : ℝ) ^ (-p)))) * ((15 / 8 : ℝ) * D) ^ (p / 2) := by
      calc crossTermK2 m p / (1 - (4 : ℝ) ^ (-p))
          ≤ (((2 : ℝ) ^ p - 2) / (2 : ℝ) ^ p * ((15 / 8 : ℝ) * D) ^ (p / 2)) / (1 - (4 : ℝ) ^ (-p)) :=
            div_le_div_of_nonneg_right hcross h1m_pos.le
        _ = (((2 : ℝ) ^ p - 2) / ((2 : ℝ) ^ p * (1 - (4 : ℝ) ^ (-p)))) * ((15 / 8 : ℝ) * D) ^ (p / 2) := by
            rw [mul_div_right_comm, div_div]
    linarith
  have hm0 : momentK2 0 p = 1 := by
    unfold momentK2
    have h0 : hm 0 = fun _ => (1 : ℝ) := funext taoDensity_one_eq_one
    rw [h0]; simp only [Real.one_rpow, taoHaarAvg_const]
  have hrec := linear_recurrence_le_max (x := fun m => momentK2 m p) hm0 hr.1.le hr.2 hstep
  have halg : (((2 : ℝ) ^ p - 2) / ((2 : ℝ) ^ p * (1 - (4 : ℝ) ^ (-p))) * ((15 / 8 : ℝ) * D) ^ (p / 2)) /
      (1 - rDecPow p) = bridgeConst p * ((15 / 8 : ℝ) * D) ^ (p / 2) := by
    rw [mul_div_right_comm, bridge_const_algebra hp1 hp2]
  simpa only [halg] using hrec

/-- **THE 4-LINE AFFINE WALL-1 BRIDGE FOR `K_3^{Syr}` (`[CO1]`, `[CS2]`)**:
For EVERY `p ∈ (1, 2)` and EVERY `D ≥ 0`:
if the `K_3^{Syr}` `L^2` shell energies satisfy `∀ m, aMoment 3 (m + 1) 2 - aMoment 3 m 2 ≤ D`,
then EVERY `p`-th moment `aMoment 3 m p` is uniformly bounded for ALL `m : ℕ`:
`aMoment 3 m p ≤ max 1 (bridgeConst p * ((15 / 8) * D) ^ (p / 2))`! -/
theorem wall1_affine_l2_to_lp_bridge_Syr3 {p D : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (_hD : 0 ≤ D)
    (hE : ∀ m : ℕ,
      let _ : NeZero (3 ^ (m + 1)) := ⟨(Nat.pow_pos (by decide)).ne'⟩
      let _ : NeZero (3 ^ m) := ⟨(Nat.pow_pos (by decide)).ne'⟩
      aMoment 3 (m + 1) 2 - aMoment 3 m 2 ≤ D) :
    ∀ m : ℕ,
      let _ : NeZero (3 ^ m) := ⟨(Nat.pow_pos (by decide)).ne'⟩
      aMoment 3 m p ≤ max 1 (bridgeConst p * ((15 / 8 : ℝ) * D) ^ (p / 2)) := by
  have hp0 : 0 < p := by linarith
  have h4p_gt1 : (1 : ℝ) < (4 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) hp0
  have h1m_pos : 0 < 1 - (4 : ℝ) ^ (-p) := by
    rw [Real.rpow_neg (by norm_num)]; linarith [inv_lt_one_of_one_lt₀ h4p_gt1]
  have h2p_gt2 : (2 : ℝ) < (2 : ℝ) ^ p := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hp1
  have hr := rDecPow_trichotomy.2.2.1 hp1 hp2
  let x : ℕ → ℝ := fun m =>
    have : NeZero (3 ^ m) := ⟨(Nat.pow_pos (by decide)).ne'⟩
    aMoment 3 m p
  have hstep : ∀ m : ℕ, x (m + 1) ≤ rDecPow p * x m +
      (((2 : ℝ) ^ p - 2) / ((2 : ℝ) ^ p * (1 - (4 : ℝ) ^ (-p)))) * ((15 / 8 : ℝ) * D) ^ (p / 2) := by
    intro m
    have : NeZero (3 ^ (m + 1)) := ⟨(Nat.pow_pos (by decide)).ne'⟩
    have : NeZero (3 ^ m) := ⟨(Nat.pow_pos (by decide)).ne'⟩
    have hrec_p := aMoment_recurrence_exact (a := 3) (by decide) (by decide) m hp0
    have hrec_2 := aMoment_recurrence_exact (a := 3) (by decide) (by decide) m (by norm_num : (0 : ℝ) < 2)
    dsimp only at hrec_p hrec_2
    let u : ZMod (3 ^ (m + 1)) → ℝ :=
      fun y => (2 : ℝ)⁻¹ ^ aOrder 3 * aSyrDensity 3 (m + 1) ((2 : ZMod (3 ^ (m + 1))) ^ aOrder 3 * y)
    let b : ZMod (3 ^ (m + 1)) → ℝ := aBranch 3 m (aSyrDensity 3 m)
    have hu_nn : ∀ y, 0 ≤ u y := fun y =>
      mul_nonneg (by positivity) (aSyrDensity_nonneg (by decide) (by decide) _ _)
    have hb_nn : ∀ y, 0 ≤ b y := fun y =>
      aBranch_nonneg m (aSyrDensity_nonneg (by decide) (by decide) m) y
    have h2p2 : (2 : ℝ) ^ (-(p * (aOrder 3 : ℝ))) = (4 : ℝ) ^ (-p) := by
      rw [aOrder_three_eq, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
    have h2_22 : (1 - (2 : ℝ) ^ (-((2 : ℝ) * (aOrder 3 : ℝ))))⁻¹ = 16 / 15 := by
      rw [aOrder_three_eq]; norm_num
    have hgr2 : aGrowthRate 3 2 = 1 := by unfold aGrowthRate; norm_num
    have hgrp : aGrowthRate 3 p = rDecPow p := rfl
    -- Extract exact `L^2` shell energy `aMoment 3 (m+1) 2 - aMoment 3 m 2 = (32/15) * 𝔼[u * b]`:
    have hL2_ub : aHaarAvg 3 (m + 1) (fun y => u y * b y) =
        (15 / 32 : ℝ) * (aMoment 3 (m + 1) 2 - aMoment 3 m 2) := by
      rw [hgr2, one_mul, h2_22] at hrec_2
      have hsq : (fun y : ZMod (3 ^ (m + 1)) => (u y + b y) ^ (2 : ℝ) - (u y) ^ (2 : ℝ) - (b y) ^ (2 : ℝ)) =
          fun y => 2 * (u y * b y) := by
        funext y; rw [Real.rpow_two, Real.rpow_two, Real.rpow_two]; ring
      change aMoment 3 (m + 1) 2 = aMoment 3 m 2 + (16 / 15 : ℝ) *
        aHaarAvg 3 (m + 1) (fun y => (u y + b y) ^ (2 : ℝ) - (u y) ^ (2 : ℝ) - (b y) ^ (2 : ℝ)) at hrec_2
      rw [hsq] at hrec_2
      have h2mul : aHaarAvg 3 (m + 1) (fun y => 2 * (u y * b y)) =
          2 * aHaarAvg 3 (m + 1) (fun y => u y * b y) := by
        unfold aHaarAvg; rw [← Finset.mul_sum]; ring
      rw [h2mul] at hrec_2; linarith
    -- Bound cross term in `hrec_p` via `add_rpow_sub_le_two_rpow_sub_two` + concave Jensen:
    have hcross_le : aHaarAvg 3 (m + 1) (fun y => (u y + b y) ^ p - (u y) ^ p - (b y) ^ p) ≤
        ((2 : ℝ) ^ p - 2) * (aHaarAvg 3 (m + 1) (fun y => u y * b y)) ^ (p / 2) := by
      have h1 : aHaarAvg 3 (m + 1) (fun y => (u y + b y) ^ p - (u y) ^ p - (b y) ^ p) ≤
          ((2 : ℝ) ^ p - 2) * aHaarAvg 3 (m + 1) (fun y => (u y * b y) ^ (p / 2)) := by
        unfold aHaarAvg
        rw [← mul_assoc, mul_comm ((2 : ℝ) ^ p - 2), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun y _ => add_rpow_sub_le_two_rpow_sub_two hp1 hp2 (hu_nn y) (hb_nn y)
      have hjen : aHaarAvg 3 (m + 1) (fun y => (u y * b y) ^ (p / 2)) ≤
          (aHaarAvg 3 (m + 1) (fun y => u y * b y)) ^ (p / 2) := by
        unfold aHaarAvg
        let e : Fin (3 ^ (m + 1)) ≃ ZMod (3 ^ (m + 1)) := ZMod.finEquiv (3 ^ (m + 1))
        rw [← Equiv.sum_comp e, ← Equiv.sum_comp e, ← one_div]
        exact finite_avg_rpow_le_of_le_one (Nat.pow_pos (by decide)) (by linarith) (by linarith)
          (fun i => mul_nonneg (hu_nn (e i)) (hb_nn (e i)))
      exact le_trans h1 (mul_le_mul_of_nonneg_left hjen (by linarith))
    have h1532 : ((15 / 32 : ℝ) * D) ^ (p / 2) = ((2 : ℝ) ^ p)⁻¹ * ((15 / 8 : ℝ) * D) ^ (p / 2) := by
      rw [show (15 / 32 : ℝ) * D = (1 / 4 : ℝ) * ((15 / 8 : ℝ) * D) by ring,
        Real.mul_rpow (by norm_num) (by positivity)]
      congr 1
      rw [show (1 / 4 : ℝ) = ((2 : ℝ)⁻¹) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num), Real.inv_rpow (by norm_num)]
      congr 2; ring
    have hub_nn : 0 ≤ aHaarAvg 3 (m + 1) (fun y => u y * b y) := by
      unfold aHaarAvg; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => mul_nonneg (hu_nn y) (hb_nn y))
    have hub_le : (aHaarAvg 3 (m + 1) (fun y => u y * b y)) ^ (p / 2) ≤ ((15 / 32 : ℝ) * D) ^ (p / 2) := by
      refine Real.rpow_le_rpow hub_nn ?_ (by positivity)
      rw [hL2_ub]; exact mul_le_mul_of_nonneg_left (hE m) (by norm_num)
    change aMoment 3 (m + 1) p ≤ _
    rw [hrec_p, hgrp, h2p2]
    have hbound := le_trans hcross_le (mul_le_mul_of_nonneg_left (le_trans hub_le h1532.le) (by linarith))
    have hmul := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr h1m_pos.le)
    calc rDecPow p * aMoment 3 m p + (1 - (4 : ℝ) ^ (-p))⁻¹ *
          aHaarAvg 3 (m + 1) (fun y => (u y + b y) ^ p - (u y) ^ p - (b y) ^ p)
        ≤ rDecPow p * aMoment 3 m p + (1 - (4 : ℝ) ^ (-p))⁻¹ *
          (((2 : ℝ) ^ p - 2) * (((2 : ℝ) ^ p)⁻¹ * ((15 / 8 : ℝ) * D) ^ (p / 2))) := by linarith
      _ = rDecPow p * x m +
          (((2 : ℝ) ^ p - 2) / ((2 : ℝ) ^ p * (1 - (4 : ℝ) ^ (-p)))) * ((15 / 8 : ℝ) * D) ^ (p / 2) := by
          have hxm : aMoment 3 m p = x m := rfl
          rw [hxm, div_eq_mul_inv ((2 : ℝ) ^ p - 2), mul_inv]; ring
  have hx0 : x 0 = 1 := by
    dsimp only [x]; have : NeZero (3 ^ 0) := ⟨by decide⟩
    unfold aMoment aHaarAvg aSyrDensity; simp
  have hrec := linear_recurrence_le_max hx0 hr.1.le hr.2 hstep
  have halg : (((2 : ℝ) ^ p - 2) / ((2 : ℝ) ^ p * (1 - (4 : ℝ) ^ (-p))) * ((15 / 8 : ℝ) * D) ^ (p / 2)) /
      (1 - rDecPow p) = bridgeConst p * ((15 / 8 : ℝ) * D) ^ (p / 2) := by
    rw [mul_div_right_comm, bridge_const_algebra hp1 hp2]
  intro m
  simpa only [halg] using hrec m

/-- **Certified Explicit `p = 3/2` Numerical Bounds (`[CO1]`, `[CS2]`)**:
- `K_2` with `D = 2818 / 10000`: `bridgeConst (3 / 2) * ((15 / 8) * (2818 / 10000)) ^ (3 / 4) < 394 / 100`,
- `K_3^{Syr}` with `D = 4689 / 10000`: `bridgeConst (3 / 2) * ((15 / 8) * (4689 / 10000)) ^ (3 / 4) < 577 / 100`! -/
theorem bridgeConst_three_halves_certified :
    bridgeConst (3 / 2 : ℝ) * ((15 / 8 : ℝ) * (2818 / 10000 : ℝ)) ^ ((3 : ℝ) / 4) < 394 / 100 ∧
    bridgeConst (3 / 2 : ℝ) * ((15 / 8 : ℝ) * (4689 / 10000 : ℝ)) ^ ((3 : ℝ) / 4) < 577 / 100 := by
  have hs2_lo : (141421 / 100000 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2_hi : Real.sqrt 2 < (141422 / 100000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs3_hi : Real.sqrt 3 < (173206 / 100000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h2_32 : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 := by
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_one, Real.sqrt_eq_rpow]
  have h3_12 : (3 : ℝ) ^ ((3 : ℝ) / 2 - 1) = Real.sqrt 3 := by
    rw [show ((3 : ℝ) / 2 - 1) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  have hbc_lt : bridgeConst (3 / 2 : ℝ) < 6352 / 1000 := by
    unfold bridgeConst
    rw [h2_32, h3_12]
    have hnum_lt : 2 * Real.sqrt 2 * (2 * Real.sqrt 2 - 2) <
        (2 * (141422 / 100000 : ℝ)) * (2 * (141422 / 100000 : ℝ) - 2) := by nlinarith
    have hden_gt : (2 * (141421 / 100000 : ℝ) + 1) * (2 * (141421 / 100000 : ℝ) - 1 - 173206 / 100000) <
        (2 * Real.sqrt 2 + 1) * (2 * Real.sqrt 2 - 1 - Real.sqrt 3) := by nlinarith
    have hden_pos : 0 < (2 * (141421 / 100000 : ℝ) + 1) * (2 * (141421 / 100000 : ℝ) - 1 - 173206 / 100000) := by
      norm_num
    rw [div_lt_iff₀ (lt_trans hden_pos hden_gt)]
    nlinarith
  have hrpow34_lt : ∀ {x q : ℝ}, 0 ≤ x → 0 < q → x ^ 3 < q ^ 4 → x ^ ((3 : ℝ) / 4) < q := by
    intro x q hx hq h
    have h1 : (x ^ ((3 : ℝ) / 4)) ^ (4 : ℝ) < q ^ (4 : ℝ) := by
      rw [← Real.rpow_mul hx, show ((3 : ℝ) / 4) * 4 = (3 : ℕ) by norm_num,
        Real.rpow_natCast, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
      exact h
    by_contra hge; push Not at hge
    exact not_lt_of_ge (Real.rpow_le_rpow hq.le hge (by norm_num)) h1
  have hq1 : ((15 / 8 : ℝ) * (2818 / 10000 : ℝ)) ^ ((3 : ℝ) / 4) < 62 / 100 :=
    hrpow34_lt (by norm_num) (by norm_num) (by norm_num)
  have hq2 : ((15 / 8 : ℝ) * (4689 / 10000 : ℝ)) ^ ((3 : ℝ) / 4) < 9082 / 10000 :=
    hrpow34_lt (by norm_num) (by norm_num) (by norm_num)
  have hbc_pos : 0 < bridgeConst (3 / 2 : ℝ) := by
    unfold bridgeConst; rw [h2_32, h3_12]
    have hden_pos : 0 < (2 * Real.sqrt 2 + 1) * (2 * Real.sqrt 2 - 1 - Real.sqrt 3) := by nlinarith
    exact div_pos (by nlinarith) hden_pos
  constructor <;> nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ (15 / 8 : ℝ) * (2818 / 10000)) ((3 : ℝ) / 4),
    Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ (15 / 8 : ℝ) * (4689 / 10000)) ((3 : ℝ) / 4)]

end Part2AffineWall1Bridge

/-!
===============================================================================
PART 3: EXACT `k`-STEP SCHUR, POISSON-KERNEL ISOMETRY & FOURIER RECURRENCES
===============================================================================

Highlights formalized cleanly with zero spectral-theory black boxes:
1. **4-Line Exact `k`-Step Schur Theorem (`[CS1]`, `[CQ1]`)**:
   - `‖k2Iter k f‖_2 ≤ ‖hm k‖_2 * ‖f‖_2` (`∀ d k f`) and `‖syr3Iter k f‖_2 ≤ ‖hsSyr k‖_2 * ‖f‖_2`,
     saturated at `f = 1`, yielding `O(√k)` operator growth under bounded shell energy.
2. **Exact Poisson-Kernel Identity & Two-Sided Isometries (`[CU1]`, `[CT1]`, `[CV2]`)**:
   - `K_3^{Syr,*} K_3^{Syr} = (I - 1/4 S)^{-1} + (I - 1/4 S^{-1})^{-1} - I` with `S f(x) = f(4x + 1)`,
     implying `√(3/5) ‖f‖_2 ≤ ‖K_3^{Syr} f‖_2 ≤ √(5/3) ‖f‖_2` for all `m, f`.
   - `B^* B = (15/16) I`, explicit unitary expansion of `K_2^* K_2` (`9/7`), and
     `√(5/7) ‖f‖_2 ≤ ‖K_2 f‖_2 ≤ (3 / √7) ‖f‖_2` for all `m, f`.
3. **Projection Commutation, Exact Fourier Difference Recurrences & `c_1(m)` (`[CQ1]`, `[CR1]`, `[CV2]`)**:
   - `P_d(K f) = K(P_{d-1} f)` (plus counterexample to naive `P_d(K f) = f`),
   - Exact `1`-step Fourier identities for `K_3^{Syr}` and `K_2`,
   - `c_1(m) = (3/8) 𝔼[Δ_{m-1}(x) Δ_{m-1}(2x + 1)]` and exact primitive Parseval representation.
-/

section Part3PoissonIsometryAndSchur

/-- Normalized `L^2(Fin (3^n))` inner product `𝔼[f * g]`. -/
noncomputable def innerFin (n : ℕ) (f g : Fin (3 ^ n) → ℝ) : ℝ :=
  taoHaarAvg (fun x => f x * g x)

/-- Normalized `L^2(Fin (3^n))` squared norm `𝔼[f^2]`. -/
noncomputable def normSqFin (n : ℕ) (f : Fin (3 ^ n) → ℝ) : ℝ :=
  innerFin n f f

/-- Normalized `L^2(Fin (3^n))` norm `√𝔼[f^2]`. -/
noncomputable def normFin (n : ℕ) (f : Fin (3 ^ n) → ℝ) : ℝ :=
  Real.sqrt (normSqFin n f)

theorem innerFin_add_left (n : ℕ) (f₁ f₂ g : Fin (3 ^ n) → ℝ) :
    innerFin n (fun x => f₁ x + f₂ x) g = innerFin n f₁ g + innerFin n f₂ g := by
  unfold innerFin
  have h : (fun x => (f₁ x + f₂ x) * g x) = fun x => f₁ x * g x + f₂ x * g x := by
    ext x; ring
  rw [h, taoHaarAvg_add]

theorem innerFin_smul_left (n : ℕ) (c : ℝ) (f g : Fin (3 ^ n) → ℝ) :
    innerFin n (fun x => c * f x) g = c * innerFin n f g := by
  unfold innerFin
  have h : (fun x => c * f x * g x) = fun x => c * (f x * g x) := by
    ext x; ring
  rw [h, taoHaarAvg_const_mul]

theorem innerFin_comm (n : ℕ) (f g : Fin (3 ^ n) → ℝ) :
    innerFin n f g = innerFin n g f := by
  unfold innerFin
  congr 1; ext x; ring

theorem normSqFin_nonneg (n : ℕ) (f : Fin (3 ^ n) → ℝ) : 0 ≤ normSqFin n f :=
  taoHaarAvg_nonneg fun x => mul_self_nonneg (f x)

theorem normFin_sq (n : ℕ) (f : Fin (3 ^ n) → ℝ) :
    normFin n f ^ 2 = normSqFin n f :=
  Real.sq_sqrt (normSqFin_nonneg n f)

theorem normSqFin_const_one (n : ℕ) :
    normSqFin n (fun _ : Fin (3 ^ n) => (1 : ℝ)) = 1 := by
  unfold normSqFin innerFin
  simpa using taoHaarAvg_const (n := n) (1 : ℝ)

theorem normFin_const_one (n : ℕ) :
    normFin n (fun _ : Fin (3 ^ n) => (1 : ℝ)) = 1 := by
  unfold normFin
  rw [normSqFin_const_one, Real.sqrt_one]

theorem abs_innerFin_le_sqrt (n : ℕ) (f g : Fin (3 ^ n) → ℝ) :
    |innerFin n f g| ≤ Real.sqrt (normSqFin n f * normSqFin n g) := by
  simpa [normSqFin, innerFin, sq] using abs_taoHaarAvg_mul_le_sqrt f g

theorem abs_innerFin_le_mul (n : ℕ) (f g : Fin (3 ^ n) → ℝ) :
    |innerFin n f g| ≤ normFin n f * normFin n g := by
  unfold normFin
  rw [← Real.sqrt_mul (normSqFin_nonneg n f)]
  exact abs_innerFin_le_sqrt n f g

/-- `k2Iter k` expanded by linearity in the finite basis `Pi.single x 1`. -/
theorem k2Iter_eq_sum_single (k : ℕ) {n : ℕ} (f : Fin (3 ^ n) → ℝ) (y : Fin (3 ^ (n + k))) :
    k2Iter k f y = ∑ x : Fin (3 ^ n), f x * k2Iter k (Pi.single (M := fun _ => ℝ) x (1 : ℝ)) y := by
  have hsum : ∀ (k : ℕ) (S : Finset (Fin (3 ^ n))) (c : Fin (3 ^ n) → ℝ)
      (y : Fin (3 ^ (n + k))),
      k2Iter k (fun z => ∑ x ∈ S, c x * Pi.single (M := fun _ => ℝ) x (1 : ℝ) z) y =
        ∑ x ∈ S, c x * k2Iter k (Pi.single (M := fun _ => ℝ) x (1 : ℝ)) y := by
    intro k
    induction k with
    | zero => intro S c y; rfl
    | succ k ih =>
      intro S c y
      rw [k2Iter_succ]
      have hfun : k2Iter k (fun z => ∑ x ∈ S, c x * Pi.single (M := fun _ => ℝ) x (1 : ℝ) z) =
          fun w => ∑ x ∈ S, c x * k2Iter k (Pi.single (M := fun _ => ℝ) x (1 : ℝ)) w :=
        funext fun w => ih S c w
      rw [hfun]
      clear ih hfun
      revert y
      refine Finset.induction_on S ?_ ?_
      · intro y
        simp only [Finset.sum_empty]
        rw [taoK2Step_zero_fun]
      · intro a s ha ihs y
        have hstep1 : (fun w => ∑ x ∈ insert a s, c x *
              k2Iter k (Pi.single (M := fun _ => ℝ) x (1 : ℝ)) w) =
            fun w => c a * k2Iter k (Pi.single (M := fun _ => ℝ) a (1 : ℝ)) w +
              ∑ x ∈ s, c x * k2Iter k (Pi.single (M := fun _ => ℝ) x (1 : ℝ)) w := by
          ext w; exact Finset.sum_insert ha
        have hadd : taoK2Step (fun w => c a * k2Iter k (Pi.single (M := fun _ => ℝ) a (1 : ℝ)) w +
              ∑ x ∈ s, c x * k2Iter k (Pi.single (M := fun _ => ℝ) x (1 : ℝ)) w) y =
            c a * taoK2Step (k2Iter k (Pi.single (M := fun _ => ℝ) a (1 : ℝ))) y +
              taoK2Step (fun w => ∑ x ∈ s, c x *
                k2Iter k (Pi.single (M := fun _ => ℝ) x (1 : ℝ)) w) y := by
          rw [taoK2Step_add, taoK2Step_smul]
        rw [hstep1, hadd, ihs y, Finset.sum_insert ha]
        rfl
  calc k2Iter k f y
      = k2Iter k (fun z => ∑ x : Fin (3 ^ n), f x *
          Pi.single (M := fun _ => ℝ) x (1 : ℝ) z) y := by
          congr 1; ext z
          rw [Finset.sum_eq_single z]
          · simp
          · intro x _ hxz
            simp [Pi.single_eq_of_ne (Ne.symm hxz)]
          · intro hz
            exact absurd (Finset.mem_univ z) hz
    _ = ∑ x : Fin (3 ^ n), f x * k2Iter k (Pi.single (M := fun _ => ℝ) x (1 : ℝ)) y :=
          hsum k Finset.univ f y

theorem k2Iter_add (k : ℕ) {n : ℕ} (f g : Fin (3 ^ n) → ℝ) :
    k2Iter k (fun x => f x + g x) = fun y => k2Iter k f y + k2Iter k g y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [k2Iter_succ, ih, taoK2Step_add]; rfl

theorem k2Iter_nonneg (k : ℕ) {n : ℕ} {f : Fin (3 ^ n) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (y : Fin (3 ^ (n + k))) : 0 ≤ k2Iter k f y := by
  have hz : k2Iter k (fun _ : Fin (3 ^ n) => (0 : ℝ)) y = 0 := by
    have h := k2Iter_smul k (0 : ℝ) (fun _ : Fin (3 ^ n) => (1 : ℝ))
    simpa using congrFun h y
  rw [← hz]
  exact k2Iter_mono k hf y

/-- Exact `L^2`-adjoint `K_2^* : (Fin (3^(n+1)) → ℝ) → (Fin (3^n) → ℝ)`. -/
noncomputable def k2Adj {n : ℕ} (g : Fin (3 ^ (n + 1)) → ℝ) (x : Fin (3 ^ n)) : ℝ :=
  (3 ^ n : ℝ) * taoHaarAvg (fun y : Fin (3 ^ (n + 1)) =>
    taoK2Step (Pi.single (M := fun _ => ℝ) x (1 : ℝ)) y * g y)

/-- `k`-fold iterate `(K_2^*)^k : (Fin (3^(n+k)) → ℝ) → (Fin (3^n) → ℝ)`. -/
noncomputable def k2AdjIter : ∀ (k : ℕ) {n : ℕ}, (Fin (3 ^ (n + k)) → ℝ) → (Fin (3 ^ n) → ℝ)
  | 0, _, g => g
  | k + 1, _, g => k2AdjIter k (k2Adj g)

/-- Exact adjoint identity `⟨K_2 f, g⟩ = ⟨f, K_2^* g⟩`. -/
theorem taoK2Step_adj (n : ℕ) (f : Fin (3 ^ n) → ℝ) (g : Fin (3 ^ (n + 1)) → ℝ) :
    innerFin (n + 1) (taoK2Step f) g = innerFin n f (k2Adj g) := by
  unfold innerFin k2Adj taoHaarAvg
  have hstep : ∀ y : Fin (3 ^ (n + 1)),
      taoK2Step f y = ∑ x : Fin (3 ^ n), f x * taoK2Step (Pi.single (M := fun _ => ℝ) x (1 : ℝ)) y := by
    intro y
    simpa [k2Iter_succ, k2Iter_zero] using k2Iter_eq_sum_single 1 f y
  simp_rw [hstep, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h3n : ((3 ^ n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))
  have hsplit : ∀ x : Fin (3 ^ n),
      (∑ y : Fin (3 ^ (n + 1)), f x * taoK2Step (Pi.single (M := fun _ => ℝ) x (1 : ℝ)) y * g y) =
        f x * ∑ y : Fin (3 ^ (n + 1)), taoK2Step (Pi.single (M := fun _ => ℝ) x (1 : ℝ)) y * g y := by
    intro x
    simp_rw [mul_assoc, ← Finset.mul_sum]
  simp_rw [hsplit]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  push_cast
  field_simp [h3n]

/-- Uniqueness of the `L^2`-adjoint `k2Adj`. -/
theorem k2Adj_unique {n : ℕ} {g : Fin (3 ^ (n + 1)) → ℝ} {h : Fin (3 ^ n) → ℝ}
    (hEq : ∀ f : Fin (3 ^ n) → ℝ, innerFin (n + 1) (taoK2Step f) g = innerFin n f h) :
    h = k2Adj g := by
  ext x
  have hx := hEq (Pi.single (M := fun _ => ℝ) x (1 : ℝ))
  rw [taoK2Step_adj] at hx
  unfold innerFin taoHaarAvg at hx
  have hsingle : ∀ a : Fin (3 ^ n) → ℝ,
      (∑ z : Fin (3 ^ n), Pi.single (M := fun _ => ℝ) x (1 : ℝ) z * a z) = a x := by
    intro a
    rw [Finset.sum_eq_single x]
    · simp
    · intro z _ hzx
      simp [Pi.single_eq_of_ne hzx]
    · intro hxmem
      exact absurd (Finset.mem_univ x) hxmem
  rw [hsingle h, hsingle (k2Adj g)] at hx
  simp only [one_div] at hx
  have hpos : (0 : ℝ) < ((3 ^ n : ℕ) : ℝ)⁻¹ := inv_pos.mpr (by positivity)
  exact mul_left_cancel₀ hpos.ne' hx.symm

/-- Iterated adjoint identity `⟨K_2^k f, g⟩ = ⟨f, (K_2^*)^k g⟩`. -/
theorem k2Iter_adj (k : ℕ) {n : ℕ} (f : Fin (3 ^ n) → ℝ) (g : Fin (3 ^ (n + k)) → ℝ) :
    innerFin (n + k) (k2Iter k f) g = innerFin n f (k2AdjIter k g) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change innerFin (n + k + 1) (taoK2Step (k2Iter k f)) g = innerFin n f (k2AdjIter k (k2Adj g))
    rw [taoK2Step_adj, ih]

/-- Pullback of a low-level vector `Fin (3^m) → ℝ` to `Fin (3^n) → ℝ` (`m ≤ n`). -/
def pullbackFin {m n : ℕ} (_hm : m ≤ n) (g : Fin (3 ^ m) → ℝ) : Fin (3 ^ n) → ℝ :=
  fun y => g ⟨y.val % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

theorem pullbackFin_refl {m : ℕ} (g : Fin (3 ^ m) → ℝ) :
    pullbackFin (le_refl m) g = g := by
  ext y
  exact congrArg g (Fin.ext (Nat.mod_eq_of_lt y.isLt))

theorem pullbackFin_succ {m n : ℕ} (hm : m ≤ n) (g : Fin (3 ^ m) → ℝ) :
    pullbackFin (Nat.le_succ_of_le hm) g = tileOne (pullbackFin hm g) := by
  ext y
  unfold pullbackFin tileOne
  have hdvd : 3 ^ m ∣ 3 ^ n := Nat.pow_dvd_pow 3 hm
  exact congrArg g (Fin.ext (Nat.mod_mod_of_dvd y.val hdvd).symm)

theorem innerFin_tileOne {n : ℕ} (f : Fin (3 ^ (n + 1)) → ℝ) (g : Fin (3 ^ n) → ℝ) :
    innerFin (n + 1) f (tileOne g) = innerFin n (projOne f) g := by
  unfold innerFin
  rw [← taoHaarAvg_projOne (fun y => f y * tileOne g y)]
  congr 1; ext r
  unfold projOne avgModPow tileOne
  have hlt : ∀ t : Fin (3 ^ 1), 3 ^ n * t.val + r.val < 3 ^ (n + 1) := fun t => by
    have h1 : t.val < 3 := by simpa only [pow_one] using t.isLt
    have h2 := r.isLt
    have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n
    nlinarith
  have hterm : (fun t : Fin (3 ^ 1) =>
      f ⟨3 ^ n * t.val + r.val, hlt t⟩ *
        g ⟨(3 ^ n * t.val + r.val) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) =
      fun t => g r * f ⟨3 ^ n * t.val + r.val, hlt t⟩ := by
    ext t
    have hr : (3 ^ n * t.val + r.val) % 3 ^ n = r.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    have hfin : (⟨(3 ^ n * t.val + r.val) % 3 ^ n,
        Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ n)) = r := Fin.ext hr
    rw [hfin, mul_comm]
  rw [hterm, taoHaarAvg_const_mul, mul_comm]

/-- Adjoint commutes with `tileOne` (`K_2^* (tile g) = tile (K_2^* g)`), proved in 4 lines from
`projOne_taoK2Step`. -/
theorem k2Adj_tileOne {j : ℕ} (g : Fin (3 ^ (j + 1)) → ℝ) :
    k2Adj (tileOne g) = tileOne (k2Adj g) := by
  symm
  apply k2Adj_unique
  intro f
  rw [innerFin_tileOne, projOne_taoK2Step, taoK2Step_adj, ← innerFin_tileOne]

/-- Pullback of `taoK2Step` across `pullbackFin`: `K_2 (pullback f) = pullback (K_2 f)`. -/
theorem taoK2Step_pullbackFin {m n : ℕ} (hm : m ≤ n) (f : Fin (3 ^ m) → ℝ) :
    taoK2Step (pullbackFin hm f) = pullbackFin (Nat.add_le_add_right hm 1) (taoK2Step f) := by
  symm
  apply taoK2Step_eq_of_spec
  intro y
  let z : Fin (3 ^ (m + 1)) := ⟨y.val % 3 ^ (m + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  have hz_eq : pullbackFin (Nat.add_le_add_right hm 1) (taoK2Step f) y = taoK2Step f z := rfl
  have h3dvd : 3 ^ (m + 1) ∣ 3 ^ (n + 1) := Nat.pow_dvd_pow 3 (Nat.add_le_add_right hm 1)
  have hT4_val : (T4Map (n + 1) y).val % 3 ^ (m + 1) = (T4Map (m + 1) z).val := by
    change ((4 * y.val + 2) % 3 ^ (n + 1)) % 3 ^ (m + 1) = (4 * (y.val % 3 ^ (m + 1)) + 2) % 3 ^ (m + 1)
    rw [Nat.mod_mod_of_dvd _ h3dvd]
    exact (((Nat.mod_modEq y.val (3 ^ (m + 1))).mul_left 4).add_right 2).symm
  have hT4 : (⟨(T4Map (n + 1) y).val % 3 ^ (m + 1),
      Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ (m + 1))) = T4Map (m + 1) z :=
    Fin.ext hT4_val
  have hT4_eq : pullbackFin (Nat.add_le_add_right hm 1) (taoK2Step f) (T4Map (n + 1) y) =
      taoK2Step f (T4Map (m + 1) z) := congrArg (taoK2Step f) hT4
  have hmod3 : y.val % 3 = z.val % 3 := by
    have h31 : 3 ∣ 3 ^ (m + 1) := dvd_pow_self 3 (Nat.succ_ne_zero m)
    exact (Nat.mod_mod_of_dvd y.val h31).symm
  have hdiv_mod : (y.val / 3) % 3 ^ m = z.val / 3 := by
    have hzval : z.val = y.val % 3 ^ (m + 1) := rfl
    have hlt : y.val % 3 ^ (m + 1) < 3 * 3 ^ m := by
      rw [← pow_succ']; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hdecomp : y.val = 3 ^ (m + 1) * (y.val / 3 ^ (m + 1)) + y.val % 3 ^ (m + 1) :=
      (Nat.div_add_mod y.val (3 ^ (m + 1))).symm
    have hdiv3 : y.val / 3 = 3 ^ m * (y.val / 3 ^ (m + 1)) + (y.val % 3 ^ (m + 1)) / 3 := by
      conv_lhs => rw [hdecomp]
      rw [pow_succ', mul_assoc, Nat.mul_add_div (by decide : 0 < 3)]
    rw [hdiv3, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hlt), hzval]
  have hzdiv_lt : z.val / 3 < 3 ^ m := by
    have hzlt : z.val < 3 * 3 ^ m := by rw [← pow_succ']; exact z.isLt
    exact Nat.div_lt_of_lt_mul hzlt
  have hmod_div : (y.val / 3) ≡ (z.val / 3) [MOD 3 ^ m] := by
    rw [Nat.ModEq, hdiv_mod, Nat.mod_eq_of_lt hzdiv_lt]
  have hbr : k2Branch (pullbackFin hm f) y = k2Branch f z := by
    unfold k2Branch pullbackFin
    simp only [← hmod3]
    split_ifs
    · refine congrArg (fun u => (3 / 4 : ℝ) * f u) (Fin.ext ?_)
      change ((4 * (y.val / 3)) % 3 ^ n) % 3 ^ m = (4 * (z.val / 3)) % 3 ^ m
      rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 hm)]
      exact hmod_div.mul_left 4
    · refine congrArg (fun u => (3 / 2 : ℝ) * f u) (Fin.ext ?_)
      change ((2 * (y.val / 3) + 1) % 3 ^ n) % 3 ^ m = (2 * (z.val / 3) + 1) % 3 ^ m
      rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 hm)]
      exact (hmod_div.mul_left 2).add_right 1
    · rfl
  rw [hz_eq, hT4_eq, hbr]
  exact taoK2Step_eq_quarter_T4_add_k2Branch f z

theorem k2Iter_const_one (d k : ℕ) :
    k2Iter k (fun _ : Fin (3 ^ d) => (1 : ℝ)) = pullbackFin (Nat.le_add_left k d) (hm k) := by
  induction k with
  | zero =>
    ext y
    change (1 : ℝ) = hm 0 _
    unfold hm
    exact (taoDensity_one_eq_one _).symm
  | succ k ih =>
    rw [k2Iter_succ, ih]
    have hstep := taoK2Step_pullbackFin (Nat.le_add_left k d) (hm k)
    have hhm : taoK2Step (hm k) = hm (k + 1) := by
      change taoK2Step (taoDensity (k + 1)) = taoDensity (k + 2)
      exact taoK2Step_taoDensity k
    rw [hhm] at hstep
    exact hstep

theorem k2Adj_pullbackFin {m n : ℕ} (hm : m + 1 ≤ n + 1) (g : Fin (3 ^ (m + 1)) → ℝ) :
    k2Adj (pullbackFin hm g) = pullbackFin (Nat.le_of_succ_le_succ hm) (k2Adj g) := by
  induction n generalizing m with
  | zero =>
    have hm' : m = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hm)
    subst hm'
    rw [pullbackFin_refl, pullbackFin_refl]
  | succ n ih =>
    have hm0 : m ≤ n + 1 := Nat.le_of_succ_le_succ hm
    rcases Nat.eq_or_lt_of_le hm0 with rfl | hlt
    · rw [pullbackFin_refl, pullbackFin_refl]
    · have hmn : m ≤ n := Nat.lt_succ_iff.mp hlt
      have hm1 : m + 1 ≤ n + 1 := Nat.add_le_add_right hmn 1
      have hp1 : pullbackFin hm g = tileOne (pullbackFin hm1 g) := pullbackFin_succ hm1 g
      have hp2 : pullbackFin (Nat.le_of_succ_le_succ hm) (k2Adj g) =
          tileOne (pullbackFin hmn (k2Adj g)) := pullbackFin_succ hmn (k2Adj g)
      rw [hp1, hp2, k2Adj_tileOne, ih hm1]

private theorem k2AdjIter_pullbackFin_gen (d : ℕ) :
    ∀ (j a : ℕ) (g : Fin (3 ^ (a + j)) → ℝ),
      k2AdjIter j (pullbackFin (show a + j ≤ d + a + j by omega) g) =
        pullbackFin (show a ≤ d + a by omega) (k2AdjIter j g) := by
  intro j
  induction j with
  | zero => intro a g; rfl
  | succ j ih =>
    intro a g
    change k2AdjIter j (k2Adj (pullbackFin (show a + j + 1 ≤ d + a + j + 1 by omega) g)) =
      pullbackFin (show a ≤ d + a by omega) (k2AdjIter j (k2Adj g))
    rw [k2Adj_pullbackFin (show a + j + 1 ≤ d + a + j + 1 by omega) g]
    exact ih a (k2Adj g)

theorem k2AdjIter_hm_pullback (d k : ℕ) :
    k2AdjIter k (k2Iter k (fun _ : Fin (3 ^ d) => (1 : ℝ))) = fun _ => secondMoment k := by
  let hmZero : Fin (3 ^ (0 + k)) → ℝ := fun y => hm k ⟨y.val, by simpa [Nat.zero_add] using y.isLt⟩
  have hpb : k2Iter k (fun _ : Fin (3 ^ d) => (1 : ℝ)) =
      pullbackFin (show 0 + k ≤ d + 0 + k by omega) hmZero := by
    rw [k2Iter_const_one d k]
    ext y
    unfold pullbackFin hmZero
    refine congrArg (hm k) (Fin.ext ?_)
    simp only [Nat.zero_add]
  rw [hpb, k2AdjIter_pullbackFin_gen d k 0 hmZero]
  have h0 : k2AdjIter k hmZero = fun _ : Fin (3 ^ 0) => secondMoment k := by
    ext x
    have hx : x = 0 := Fin.ext (by have := x.isLt; simp only [pow_zero] at this; omega)
    subst hx
    have hinner : innerFin 0 (fun _ => (1 : ℝ)) (k2AdjIter k hmZero) = secondMoment k := by
      rw [← k2Iter_adj k (fun _ => (1 : ℝ)) hmZero]
      have hone : k2Iter k (fun _ : Fin (3 ^ 0) => (1 : ℝ)) = hmZero := by
        rw [k2Iter_const_one 0 k]
        ext y
        unfold pullbackFin hmZero
        refine congrArg (hm k) (Fin.ext ?_)
        have hy : y.val < 3 ^ k := by simpa [Nat.zero_add] using y.isLt
        exact Nat.mod_eq_of_lt hy
      rw [hone]
      unfold innerFin secondMoment taoHaarAvg hmZero
      let e : Fin (3 ^ (0 + k)) ≃ Fin (3 ^ k) :=
        (Fin.castOrderIso (congrArg (3 ^ ·) (Nat.zero_add k))).toEquiv
      have hcard : ((3 ^ (0 + k) : ℕ) : ℝ) = ((3 ^ k : ℕ) : ℝ) := by rw [Nat.zero_add]
      rw [hcard]
      congr 1
      have hterm : ∀ y : Fin (3 ^ (0 + k)),
          hm k ⟨y.val, by simpa [Nat.zero_add] using y.isLt⟩ *
            hm k ⟨y.val, by simpa [Nat.zero_add] using y.isLt⟩ =
          (hm k (e y)) ^ 2 := fun y => by
        have heq : (⟨y.val, by simpa [Nat.zero_add] using y.isLt⟩ : Fin (3 ^ k)) = e y := by
          apply Fin.ext; rfl
        rw [heq]; ring
      simp_rw [hterm]
      exact Equiv.sum_comp e (fun z => (hm k z) ^ 2)
    simpa [innerFin, taoHaarAvg] using hinner
  rw [h0]
  ext y; rfl

theorem k2Iter_sq_pointwise_le (d k : ℕ) (f : Fin (3 ^ d) → ℝ) (y : Fin (3 ^ (d + k))) :
    (k2Iter k f y) ^ 2 ≤ k2Iter k (fun _ => (1 : ℝ)) y * k2Iter k (fun x => (f x) ^ 2) y := by
  let K : Fin (3 ^ d) → ℝ := fun x => k2Iter k (Pi.single (M := fun _ => ℝ) x (1 : ℝ)) y
  have hKnn : ∀ x, 0 ≤ K x := fun x =>
    k2Iter_nonneg k (fun z => by
      by_cases h : z = x <;> simp [h]) y
  have hf1 : k2Iter k f y = ∑ x : Fin (3 ^ d), Real.sqrt (K x) * (Real.sqrt (K x) * f x) := by
    rw [k2Iter_eq_sum_single k f y]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hsq : Real.sqrt (K x) * Real.sqrt (K x) = K x := Real.mul_self_sqrt (hKnn x)
    calc f x * K x = (Real.sqrt (K x) * Real.sqrt (K x)) * f x := by rw [hsq, mul_comm]
      _ = Real.sqrt (K x) * (Real.sqrt (K x) * f x) := by ring
  have h1 : k2Iter k (fun _ => (1 : ℝ)) y = ∑ x : Fin (3 ^ d), (Real.sqrt (K x)) ^ 2 := by
    rw [k2Iter_eq_sum_single k (fun _ => (1 : ℝ)) y]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [one_mul, Real.sq_sqrt (hKnn x)]
  have h2 : k2Iter k (fun x => (f x) ^ 2) y = ∑ x : Fin (3 ^ d), (Real.sqrt (K x) * f x) ^ 2 := by
    rw [k2Iter_eq_sum_single k (fun x => (f x) ^ 2) y]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_pow, Real.sq_sqrt (hKnn x), mul_comm]
  rw [hf1, h1, h2]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x => Real.sqrt (K x)) (fun x => Real.sqrt (K x) * f x)

/-- **4-Line Exact `k`-Step Schur Theorem for `K_2`** (`[CS1]`, `[CQ1]`):
for ALL `d, k : ℕ` and ALL `f : Fin (3^d) → ℝ`,
`‖K_2^k f‖_2 ≤ ‖hm k‖_2 * ‖f‖_2`, saturated at `f = 1`, and growing at most `O(√k)`
whenever shell increments `secondMoment (m + 1) - secondMoment m` remain bounded! -/
theorem wall1_k2Iter_schur_theorem (d k : ℕ) (f : Fin (3 ^ d) → ℝ) :
    normSqFin (d + k) (k2Iter k f) ≤ secondMoment k * normSqFin d f ∧
    normFin (d + k) (k2Iter k f) ≤ normFin k (hm k) * normFin d f ∧
    normSqFin (d + k) (k2Iter k (fun _ => (1 : ℝ))) = secondMoment k ∧
    normFin (d + k) (k2Iter k (fun _ => (1 : ℝ))) = normFin k (hm k) := by
  have hcs : normSqFin (d + k) (k2Iter k f) ≤ secondMoment k * normSqFin d f := by
    calc normSqFin (d + k) (k2Iter k f)
        = taoHaarAvg (fun y => (k2Iter k f y) ^ 2) := by
            unfold normSqFin innerFin; congr 1; ext y; ring
      _ ≤ taoHaarAvg (fun y => k2Iter k (fun _ => (1 : ℝ)) y * k2Iter k (fun x => (f x) ^ 2) y) :=
            taoHaarAvg_mono fun y => k2Iter_sq_pointwise_le d k f y
      _ = innerFin (d + k) (k2Iter k (fun _ => (1 : ℝ))) (k2Iter k (fun x => (f x) ^ 2)) := rfl
      _ = innerFin (d + k) (k2Iter k (fun x => (f x) ^ 2)) (k2Iter k (fun _ => (1 : ℝ))) :=
            innerFin_comm _ _ _
      _ = innerFin d (fun x => (f x) ^ 2) (k2AdjIter k (k2Iter k (fun _ => (1 : ℝ)))) :=
            k2Iter_adj k _ _
      _ = innerFin d (fun x => (f x) ^ 2) (fun _ => secondMoment k) := by
            rw [k2AdjIter_hm_pullback]
      _ = secondMoment k * normSqFin d f := by
            unfold innerFin normSqFin
            have hs : (fun x : Fin (3 ^ d) => (f x) ^ 2 * secondMoment k) =
                fun x => secondMoment k * (f x * f x) := by
              ext x; ring
            rw [hs, taoHaarAvg_const_mul]
            rfl
  have hhm : normSqFin k (hm k) = secondMoment k := by
    unfold normSqFin innerFin secondMoment
    congr 1; ext y; ring
  have hnorm : normFin (d + k) (k2Iter k f) ≤ normFin k (hm k) * normFin d f := by
    unfold normFin
    rw [← Real.sqrt_mul (normSqFin_nonneg k (hm k)), hhm]
    exact Real.sqrt_le_sqrt hcs
  have hsatSq : normSqFin (d + k) (k2Iter k (fun _ => (1 : ℝ))) = secondMoment k := by
    have hid : innerFin (d + k) (k2Iter k (fun _ => (1 : ℝ))) (k2Iter k (fun _ => (1 : ℝ))) =
        innerFin d (fun _ => (1 : ℝ)) (k2AdjIter k (k2Iter k (fun _ => (1 : ℝ)))) :=
      k2Iter_adj k _ _
    change innerFin (d + k) (k2Iter k (fun _ => (1 : ℝ))) (k2Iter k (fun _ => (1 : ℝ))) = secondMoment k
    rw [hid, k2AdjIter_hm_pullback]
    unfold innerFin
    simpa using taoHaarAvg_const (n := d) (secondMoment k)
  have hsatNorm : normFin (d + k) (k2Iter k (fun _ => (1 : ℝ))) = normFin k (hm k) := by
    unfold normFin
    rw [hsatSq, hhm]
  exact ⟨hcs, hnorm, hsatSq, hsatNorm⟩

/-- Under bounded shell energy `secondMoment (j + 1) - secondMoment j ≤ D`, `‖K_2^k‖_2 ≤ √(1 + k D)`. -/
theorem wall1_k2Iter_schur_subexp {D : ℝ}
    (hD : ∀ j : ℕ, secondMoment (j + 1) - secondMoment j ≤ D) (d k : ℕ) (f : Fin (3 ^ d) → ℝ) :
    normSqFin (d + k) (k2Iter k f) ≤ (1 + (k : ℝ) * D) * normSqFin d f := by
  have hsm : secondMoment k ≤ 1 + (k : ℝ) * D := by
    induction k with
    | zero =>
      have h0 : secondMoment 0 = 1 := by
        unfold secondMoment
        have hone : ∀ y : Fin (3 ^ 0), hm 0 y = 1 := fun y => by
          unfold hm; exact taoDensity_one_eq_one y
        simp_rw [hone, one_pow]
        simpa using taoHaarAvg_const (n := 0) (1 : ℝ)
      simp only [h0, Nat.cast_zero, zero_mul, add_zero, le_refl]
    | succ k ih =>
      have hk := hD k
      push_cast
      linarith
  have h1 := (wall1_k2Iter_schur_theorem d k f).1
  exact h1.trans (mul_le_mul_of_nonneg_right hsm (normSqFin_nonneg d f))

/-! ### Parallel 4-Line Exact `k`-Step Schur Theorem for `K_3^{Syr}` (`aSyrStep 3`) -/

/-- Normalized `L^2(ZMod (3^m))` inner product `𝔼[f * g]`. -/
noncomputable def innerSyr3 (m : ℕ) (f g : ZMod (3 ^ m) → ℝ) : ℝ :=
  aHaarAvg 3 m (fun x => f x * g x)

/-- Normalized `L^2(ZMod (3^m))` squared norm `𝔼[f^2]`. -/
noncomputable def normSqSyr3 (m : ℕ) (f : ZMod (3 ^ m) → ℝ) : ℝ :=
  innerSyr3 m f f

/-- Normalized `L^2(ZMod (3^m))` norm `√𝔼[f^2]`. -/
noncomputable def normSyr3 (m : ℕ) (f : ZMod (3 ^ m) → ℝ) : ℝ :=
  Real.sqrt (normSqSyr3 m f)

/-- Critical Syracuse stationary density `h_m^{Syr} := aSyrDensity 3 m`. -/
noncomputable def hsSyr (m : ℕ) : ZMod (3 ^ m) → ℝ :=
  aSyrDensity 3 m

/-- Second moment `‖h_m^{Syr}‖_2^2`. -/
noncomputable def secondMomentSyr (m : ℕ) : ℝ :=
  normSqSyr3 m (hsSyr m)

/-- `k`-fold iterate `(K_3^{Syr})^k : (ZMod (3^m) → ℝ) → (ZMod (3^(m+k)) → ℝ)`. -/
noncomputable def syr3Iter : ∀ (k : ℕ) {m : ℕ}, (ZMod (3 ^ m) → ℝ) → (ZMod (3 ^ (m + k)) → ℝ)
  | 0, _, f => f
  | k + 1, _, f => aSyrStep 3 _ (syr3Iter k f)

theorem syr3Iter_zero {m : ℕ} (f : ZMod (3 ^ m) → ℝ) : syr3Iter 0 f = f := rfl

theorem syr3Iter_succ (k : ℕ) {m : ℕ} (f : ZMod (3 ^ m) → ℝ) :
    syr3Iter (k + 1) f = aSyrStep 3 (m + k) (syr3Iter k f) := rfl

theorem innerSyr3_add_left (m : ℕ) (f₁ f₂ g : ZMod (3 ^ m) → ℝ) :
    innerSyr3 m (fun x => f₁ x + f₂ x) g = innerSyr3 m f₁ g + innerSyr3 m f₂ g := by
  unfold innerSyr3 aHaarAvg
  have hsum : (∑ x : ZMod (3 ^ m), (f₁ x + f₂ x) * g x) =
      ∑ x, f₁ x * g x + ∑ x, f₂ x * g x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hsum, mul_add]

theorem innerSyr3_smul_left (m : ℕ) (c : ℝ) (f g : ZMod (3 ^ m) → ℝ) :
    innerSyr3 m (fun x => c * f x) g = c * innerSyr3 m f g := by
  unfold innerSyr3 aHaarAvg
  have hsum : (∑ x : ZMod (3 ^ m), c * f x * g x) = c * ∑ x : ZMod (3 ^ m), f x * g x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hsum]; ring

theorem innerSyr3_comm (m : ℕ) (f g : ZMod (3 ^ m) → ℝ) :
    innerSyr3 m f g = innerSyr3 m g f := by
  unfold innerSyr3 aHaarAvg
  congr 1; refine Finset.sum_congr rfl fun x _ => by ring

theorem normSqSyr3_nonneg (m : ℕ) (f : ZMod (3 ^ m) → ℝ) : 0 ≤ normSqSyr3 m f := by
  unfold normSqSyr3 innerSyr3 aHaarAvg
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun x _ => mul_self_nonneg _)

theorem normSqSyr3_const_one (m : ℕ) :
    normSqSyr3 m (fun _ : ZMod (3 ^ m) => (1 : ℝ)) = 1 := by
  unfold normSqSyr3 innerSyr3 aHaarAvg
  have hcard : (∑ _ : ZMod (3 ^ m), (1 : ℝ) * 1) = ((3 ^ m : ℕ) : ℝ) := by
    simp [ZMod.card]
  rw [hcard]
  have h3m : ((3 ^ m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))
  exact inv_mul_cancel₀ h3m

theorem syr3Iter_eq_sum_single (k : ℕ) {m : ℕ} (f : ZMod (3 ^ m) → ℝ)
    (y : ZMod (3 ^ (m + k))) :
    syr3Iter k f y = ∑ x : ZMod (3 ^ m), f x * syr3Iter k (Pi.single (M := fun _ => ℝ) x (1 : ℝ)) y := by
  have hsum : ∀ (k : ℕ) (S : Finset (ZMod (3 ^ m))) (c : ZMod (3 ^ m) → ℝ)
      (y : ZMod (3 ^ (m + k))),
      syr3Iter k (fun z => ∑ x ∈ S, c x * Pi.single (M := fun _ => ℝ) x (1 : ℝ) z) y =
        ∑ x ∈ S, c x * syr3Iter k (Pi.single (M := fun _ => ℝ) x (1 : ℝ)) y := by
    intro k
    induction k with
    | zero => intro S c y; rfl
    | succ k ih =>
      intro S c y
      rw [syr3Iter_succ]
      have hfun : syr3Iter k (fun z => ∑ x ∈ S, c x * Pi.single (M := fun _ => ℝ) x (1 : ℝ) z) =
          fun w => ∑ x ∈ S, c x * syr3Iter k (Pi.single (M := fun _ => ℝ) x (1 : ℝ)) w :=
        funext fun w => ih S c w
      rw [hfun]
      clear ih hfun
      revert y
      refine Finset.induction_on S ?_ ?_
      · intro y
        simp only [Finset.sum_empty]
        have hz : aSyrStep 3 (m + k) (fun _ => (0 : ℝ)) = fun _ => 0 := by
          have h := aSyrStep_three_smul (m + k) 0 (fun _ => (1 : ℝ))
          simpa using h
        rw [hz]
      · intro a s ha ihs y
        have hstep1 : (fun w => ∑ x ∈ insert a s, c x *
              syr3Iter k (Pi.single (M := fun _ => ℝ) x (1 : ℝ)) w) =
            fun w => c a * syr3Iter k (Pi.single (M := fun _ => ℝ) a (1 : ℝ)) w +
              ∑ x ∈ s, c x * syr3Iter k (Pi.single (M := fun _ => ℝ) x (1 : ℝ)) w := by
          ext w; exact Finset.sum_insert ha
        have hadd : aSyrStep 3 (m + k) (fun w =>
              c a * syr3Iter k (Pi.single (M := fun _ => ℝ) a (1 : ℝ)) w +
              ∑ x ∈ s, c x * syr3Iter k (Pi.single (M := fun _ => ℝ) x (1 : ℝ)) w) y =
            c a * aSyrStep 3 (m + k) (syr3Iter k (Pi.single (M := fun _ => ℝ) a (1 : ℝ))) y +
              aSyrStep 3 (m + k) (fun w => ∑ x ∈ s, c x *
                syr3Iter k (Pi.single (M := fun _ => ℝ) x (1 : ℝ)) w) y := by
          rw [aSyrStep_three_add, aSyrStep_three_smul]
        rw [hstep1, hadd, ihs y, Finset.sum_insert ha]
        rfl
  calc syr3Iter k f y
      = syr3Iter k (fun z => ∑ x : ZMod (3 ^ m), f x *
          Pi.single (M := fun _ => ℝ) x (1 : ℝ) z) y := by
          congr 1; ext z
          rw [Finset.sum_eq_single z]
          · simp
          · intro x _ hxz
            simp [Pi.single_eq_of_ne (Ne.symm hxz)]
          · intro hz
            exact absurd (Finset.mem_univ z) hz
    _ = ∑ x : ZMod (3 ^ m), f x * syr3Iter k (Pi.single (M := fun _ => ℝ) x (1 : ℝ)) y :=
          hsum k Finset.univ f y

theorem syr3Iter_nonneg (k : ℕ) {m : ℕ} {f : ZMod (3 ^ m) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (y : ZMod (3 ^ (m + k))) : 0 ≤ syr3Iter k f y := by
  induction k with
  | zero => exact hf y
  | succ k ih =>
    rw [syr3Iter_succ]
    have hz : aSyrStep 3 (m + k) (fun _ => (0 : ℝ)) y = 0 := by
      have h := aSyrStep_three_smul (m + k) 0 (fun _ => (1 : ℝ))
      simpa using congrFun h y
    rw [← hz]
    exact aSyrStep_three_mono ih y

/-- Exact `L^2`-adjoint `K_3^{Syr,*} : (ZMod (3^(m+1)) → ℝ) → (ZMod (3^m) → ℝ)`. -/
noncomputable def syr3Adj {m : ℕ} (g : ZMod (3 ^ (m + 1)) → ℝ) (x : ZMod (3 ^ m)) : ℝ :=
  (3 ^ m : ℝ) * aHaarAvg 3 (m + 1) (fun y =>
    aSyrStep 3 m (Pi.single (M := fun _ => ℝ) x (1 : ℝ)) y * g y)

/-- `k`-fold iterate `(K_3^{Syr,*})^k : (ZMod (3^(m+k)) → ℝ) → (ZMod (3^m) → ℝ)`. -/
noncomputable def syr3AdjIter : ∀ (k : ℕ) {m : ℕ}, (ZMod (3 ^ (m + k)) → ℝ) → (ZMod (3 ^ m) → ℝ)
  | 0, _, g => g
  | k + 1, _, g => syr3AdjIter k (syr3Adj g)

theorem aSyrStep_three_adj (m : ℕ) (f : ZMod (3 ^ m) → ℝ) (g : ZMod (3 ^ (m + 1)) → ℝ) :
    innerSyr3 (m + 1) (aSyrStep 3 m f) g = innerSyr3 m f (syr3Adj g) := by
  unfold innerSyr3 syr3Adj aHaarAvg
  have hstep : ∀ y : ZMod (3 ^ (m + 1)),
      aSyrStep 3 m f y = ∑ x : ZMod (3 ^ m), f x *
        aSyrStep 3 m (Pi.single (M := fun _ => ℝ) x (1 : ℝ)) y := by
    intro y
    simpa [syr3Iter_succ, syr3Iter_zero] using syr3Iter_eq_sum_single 1 f y
  simp_rw [hstep, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h3m : ((3 ^ m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))
  have hsplit : ∀ x : ZMod (3 ^ m),
      (∑ y : ZMod (3 ^ (m + 1)),
        f x * aSyrStep 3 m (Pi.single (M := fun _ => ℝ) x (1 : ℝ)) y * g y) =
        f x * ∑ y : ZMod (3 ^ (m + 1)),
          aSyrStep 3 m (Pi.single (M := fun _ => ℝ) x (1 : ℝ)) y * g y := by
    intro x
    simp_rw [mul_assoc, ← Finset.mul_sum]
  simp_rw [hsplit]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  push_cast
  field_simp [h3m]

theorem syr3Adj_unique {m : ℕ} {g : ZMod (3 ^ (m + 1)) → ℝ} {h : ZMod (3 ^ m) → ℝ}
    (hEq : ∀ f : ZMod (3 ^ m) → ℝ, innerSyr3 (m + 1) (aSyrStep 3 m f) g = innerSyr3 m f h) :
    h = syr3Adj g := by
  ext x
  have hx := hEq (Pi.single (M := fun _ => ℝ) x (1 : ℝ))
  rw [aSyrStep_three_adj] at hx
  unfold innerSyr3 aHaarAvg at hx
  have hsingle : ∀ a : ZMod (3 ^ m) → ℝ,
      (∑ z : ZMod (3 ^ m), Pi.single (M := fun _ => ℝ) x (1 : ℝ) z * a z) = a x := by
    intro a
    rw [Finset.sum_eq_single x]
    · simp
    · intro z _ hzx
      simp [Pi.single_eq_of_ne hzx]
    · intro hxmem
      exact absurd (Finset.mem_univ x) hxmem
  rw [hsingle h, hsingle (syr3Adj g)] at hx
  have hpos : (0 : ℝ) < ((3 ^ m : ℕ) : ℝ)⁻¹ := inv_pos.mpr (by positivity)
  exact mul_left_cancel₀ hpos.ne' hx.symm

theorem syr3Iter_adj (k : ℕ) {m : ℕ} (f : ZMod (3 ^ m) → ℝ) (g : ZMod (3 ^ (m + k)) → ℝ) :
    innerSyr3 (m + k) (syr3Iter k f) g = innerSyr3 m f (syr3AdjIter k g) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change innerSyr3 (m + k + 1) (aSyrStep 3 (m + k) (syr3Iter k f)) g =
      innerSyr3 m f (syr3AdjIter k (syr3Adj g))
    rw [aSyrStep_three_adj, ih]

/-- Lifting `tileOneSyr : (ZMod (3^m) → ℝ) → (ZMod (3^(m+1)) → ℝ)` along `projThree m`. -/
def tileOneSyr {m : ℕ} (f : ZMod (3 ^ m) → ℝ) : ZMod (3 ^ (m + 1)) → ℝ :=
  fun y => f (projThree m y)

/-- Pullback of a low-level Syracuse function `ZMod (3^m) → ℝ` to `ZMod (3^n) → ℝ` (`m ≤ n`). -/
def pullbackSyr {m n : ℕ} (hm : m ≤ n) (g : ZMod (3 ^ m) → ℝ) : ZMod (3 ^ n) → ℝ :=
  fun y => g (ZMod.castHom (Nat.pow_dvd_pow 3 hm) (ZMod (3 ^ m)) y)

theorem pullbackSyr_refl {m : ℕ} (g : ZMod (3 ^ m) → ℝ) :
    pullbackSyr (le_refl m) g = g := by
  ext y
  unfold pullbackSyr
  simp

theorem pullbackSyr_succ {m n : ℕ} (hm : m ≤ n) (g : ZMod (3 ^ m) → ℝ) :
    pullbackSyr (Nat.le_succ_of_le hm) g = tileOneSyr (pullbackSyr hm g) := by
  ext y
  unfold pullbackSyr tileOneSyr projThree
  congr 1
  rw [← ZMod.natCast_zmod_val y]
  simp only [map_natCast]

theorem innerSyr3_tileOneSyr {m : ℕ} (f : ZMod (3 ^ (m + 1)) → ℝ) (g : ZMod (3 ^ m) → ℝ) :
    innerSyr3 (m + 1) f (tileOneSyr g) = innerSyr3 m (projOneSyr m f) g := by
  let e : Fin 3 × ZMod (3 ^ m) ≃ ZMod (3 ^ (m + 1)) :=
    { toFun := fun tr => ((3 ^ m * tr.1.val + tr.2.val : ℕ) : ZMod (3 ^ (m + 1)))
      invFun := fun y => (⟨y.val / 3 ^ m, by
        have hy : y.val < 3 ^ m * 3 := by rw [← pow_succ]; exact ZMod.val_lt y
        exact Nat.div_lt_of_lt_mul hy⟩, (y.val : ZMod (3 ^ m)))
      left_inv := fun ⟨t, r⟩ => by
        apply Prod.ext
        · apply Fin.ext
          have hlt : 3 ^ m * t.val + r.val < 3 ^ (m + 1) := by
            have h1 := t.isLt; have h2 := ZMod.val_lt r; rw [pow_succ']; nlinarith
          change ((3 ^ m * t.val + r.val : ℕ) : ZMod (3 ^ (m + 1))).val / 3 ^ m = t.val
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_add_div (Nat.pow_pos (by decide)),
            Nat.div_eq_of_lt (ZMod.val_lt r), add_zero]
        · have hlt : 3 ^ m * t.val + r.val < 3 ^ (m + 1) := by
            have h1 := t.isLt; have h2 := ZMod.val_lt r; rw [pow_succ']; nlinarith
          change ((((3 ^ m * t.val + r.val : ℕ) : ZMod (3 ^ (m + 1))).val : ℕ) : ZMod (3 ^ m)) = r
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.cast_add, Nat.cast_mul,
            ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]
      right_inv := fun y => by
        have hsum : 3 ^ m * (y.val / 3 ^ m) + (y.val : ZMod (3 ^ m)).val = y.val := by
          rw [ZMod.val_natCast]
          exact Nat.div_add_mod y.val (3 ^ m)
        change ((3 ^ m * (y.val / 3 ^ m) + (y.val : ZMod (3 ^ m)).val : ℕ) : ZMod (3 ^ (m + 1))) = y
        rw [hsum, ZMod.natCast_zmod_val] }
  unfold innerSyr3 aHaarAvg
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
  have hterm : ∀ r : ZMod (3 ^ m),
      (∑ t : Fin 3, f (e (t, r)) * tileOneSyr g (e (t, r))) =
        3 * (projOneSyr m f r * g r) := by
    intro r
    have hproj_tile : ∀ t : Fin 3, tileOneSyr g (e (t, r)) = g r := fun t => by
      unfold tileOneSyr projThree
      change g (ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ m)) (ZMod (3 ^ m))
        ((3 ^ m * t.val + r.val : ℕ) : ZMod (3 ^ (m + 1)))) = g r
      congr 1
      rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add,
        ZMod.natCast_zmod_val]
    simp_rw [hproj_tile, ← Finset.sum_mul]
    have hp : projOneSyr m f r = (1 / (3 : ℝ)) * ∑ t : Fin 3, f (e (t, r)) := rfl
    rw [hp]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hpowR : ((3 ^ (m + 1) : ℕ) : ℝ) = 3 * ((3 ^ m : ℕ) : ℝ) := by
    rw [pow_succ']; push_cast; ring
  rw [hpowR]
  have h3m : ((3 ^ m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))
  field_simp [h3m]

theorem syr3Adj_tileOneSyr {m : ℕ} (g : ZMod (3 ^ (m + 1)) → ℝ) :
    syr3Adj (tileOneSyr g) = tileOneSyr (syr3Adj g) := by
  symm
  apply syr3Adj_unique
  intro f
  rw [innerSyr3_tileOneSyr, projOneSyr_aSyrStep_three, aSyrStep_three_adj, ← innerSyr3_tileOneSyr]

theorem aSyrStep_three_pullbackSyr {m n : ℕ} (hm : m ≤ n) (f : ZMod (3 ^ m) → ℝ) :
    aSyrStep 3 n (pullbackSyr hm f) =
      pullbackSyr (Nat.add_le_add_right hm 1) (aSyrStep 3 m f) := by
  symm
  apply aSyrStep_three_eq_of_spec
  intro y
  let φ := ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.add_le_add_right hm 1)) (ZMod (3 ^ (m + 1)))
  let z : ZMod (3 ^ (m + 1)) := φ y
  have hz_eq : pullbackSyr (Nat.add_le_add_right hm 1) (aSyrStep 3 m f) y = aSyrStep 3 m f z := rfl
  have h4y : φ (4 * y) = 4 * z := by
    change φ (4 * y) = 4 * φ y
    rw [map_mul, map_ofNat]
  have hT4_eq : pullbackSyr (Nat.add_le_add_right hm 1) (aSyrStep 3 m f) (4 * y) =
      aSyrStep 3 m f (4 * z) := congrArg (aSyrStep 3 m f) h4y
  have hzval : z.val = y.val % 3 ^ (m + 1) := by
    have hphi : z = ((y.val : ℕ) : ZMod (3 ^ (m + 1))) := by
      change φ y = _
      conv_lhs => rw [← ZMod.natCast_zmod_val y, map_natCast]
    rw [hphi, ZMod.val_natCast]
  have hmod3 : y.val % 3 = z.val % 3 := by
    rw [hzval]
    exact (Nat.mod_mod_of_dvd y.val (dvd_pow_self 3 (Nat.succ_ne_zero m))).symm
  have hdiv_mod : (y.val / 3) % 3 ^ m = z.val / 3 := by
    have hlt : y.val % 3 ^ (m + 1) < 3 * 3 ^ m := by
      rw [← pow_succ']; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hdecomp : y.val = 3 ^ (m + 1) * (y.val / 3 ^ (m + 1)) + y.val % 3 ^ (m + 1) :=
      (Nat.div_add_mod y.val (3 ^ (m + 1))).symm
    have hdiv3 : y.val / 3 = 3 ^ m * (y.val / 3 ^ (m + 1)) + (y.val % 3 ^ (m + 1)) / 3 := by
      conv_lhs => rw [hdecomp]
      rw [pow_succ', mul_assoc, Nat.mul_add_div (by decide : 0 < 3)]
    rw [hdiv3, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hlt), hzval]
  have hzdiv_lt : z.val / 3 < 3 ^ m := by
    have hzlt : z.val < 3 * 3 ^ m := by rw [← pow_succ']; exact ZMod.val_lt z
    exact Nat.div_lt_of_lt_mul hzlt
  have hmod_div : (y.val / 3) ≡ (z.val / 3) [MOD 3 ^ m] := by
    rw [Nat.ModEq, hdiv_mod, Nat.mod_eq_of_lt hzdiv_lt]
  have hcast : ∀ a b : ℕ,
      ZMod.castHom (Nat.pow_dvd_pow 3 hm) (ZMod (3 ^ m))
        ((a * (y.val / 3) + b : ℕ) : ZMod (3 ^ n)) =
        ((a * (z.val / 3) + b : ℕ) : ZMod (3 ^ m)) := by
    intro a b
    rw [map_natCast]
    apply ZMod.val_injective
    rw [ZMod.val_natCast, ZMod.val_natCast]
    exact (hmod_div.mul_left a).add_right b
  have hbr : aBranch 3 n (pullbackSyr hm f) y = aBranch 3 m f z := by
    rw [aBranch_three_explicit, aBranch_three_explicit]
    simp only [← hmod3]
    split_ifs
    · unfold pullbackSyr; rw [hcast 2 1]
    · unfold pullbackSyr; rw [hcast 4 1]
    · rfl
  rw [hz_eq, hT4_eq, hbr]
  exact aSyrStep_three_feq m f z

theorem syr3Iter_const_one (m k : ℕ) :
    syr3Iter k (fun _ : ZMod (3 ^ m) => (1 : ℝ)) =
      pullbackSyr (Nat.le_add_left k m) (hsSyr k) := by
  induction k with
  | zero =>
    ext y
    rfl
  | succ k ih =>
    rw [syr3Iter_succ, ih]
    exact aSyrStep_three_pullbackSyr (Nat.le_add_left k m) (hsSyr k)

theorem syr3Adj_pullbackSyr {m n : ℕ} (hm : m + 1 ≤ n + 1) (g : ZMod (3 ^ (m + 1)) → ℝ) :
    syr3Adj (pullbackSyr hm g) = pullbackSyr (Nat.le_of_succ_le_succ hm) (syr3Adj g) := by
  induction n generalizing m with
  | zero =>
    have hm' : m = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hm)
    subst hm'
    rw [pullbackSyr_refl, pullbackSyr_refl]
  | succ n ih =>
    have hm0 : m ≤ n + 1 := Nat.le_of_succ_le_succ hm
    rcases Nat.eq_or_lt_of_le hm0 with rfl | hlt
    · rw [pullbackSyr_refl, pullbackSyr_refl]
    · have hmn : m ≤ n := Nat.lt_succ_iff.mp hlt
      have hm1 : m + 1 ≤ n + 1 := Nat.add_le_add_right hmn 1
      have hp1 : pullbackSyr hm g = tileOneSyr (pullbackSyr hm1 g) := pullbackSyr_succ hm1 g
      have hp2 : pullbackSyr (Nat.le_of_succ_le_succ hm) (syr3Adj g) =
          tileOneSyr (pullbackSyr hmn (syr3Adj g)) := pullbackSyr_succ hmn (syr3Adj g)
      rw [hp1, hp2, syr3Adj_tileOneSyr, ih hm1]

private theorem syr3AdjIter_pullbackSyr_gen (m : ℕ) :
    ∀ (j a : ℕ) (g : ZMod (3 ^ (a + j)) → ℝ),
      syr3AdjIter j (pullbackSyr (show a + j ≤ m + a + j by omega) g) =
        pullbackSyr (show a ≤ m + a by omega) (syr3AdjIter j g) := by
  intro j
  induction j with
  | zero => intro a g; rfl
  | succ j ih =>
    intro a g
    change syr3AdjIter j (syr3Adj (pullbackSyr (show a + j + 1 ≤ m + a + j + 1 by omega) g)) =
      pullbackSyr (show a ≤ m + a by omega) (syr3AdjIter j (syr3Adj g))
    rw [syr3Adj_pullbackSyr (show a + j + 1 ≤ m + a + j + 1 by omega) g]
    exact ih a (syr3Adj g)

theorem syr3AdjIter_hsSyr_pullback (m k : ℕ) :
    syr3AdjIter k (syr3Iter k (fun _ : ZMod (3 ^ m) => (1 : ℝ))) = fun _ => secondMomentSyr k := by
  let hsZero : ZMod (3 ^ (0 + k)) → ℝ :=
    fun y => hsSyr k (ZMod.castHom (Nat.pow_dvd_pow 3 (by omega)) (ZMod (3 ^ k)) y)
  have hpb : syr3Iter k (fun _ : ZMod (3 ^ m) => (1 : ℝ)) =
      pullbackSyr (show 0 + k ≤ m + 0 + k by omega) hsZero := by
    rw [syr3Iter_const_one m k]
    ext y
    unfold pullbackSyr hsZero
    rw [← ZMod.natCast_zmod_val y]
    simp only [map_natCast]
  rw [hpb, syr3AdjIter_pullbackSyr_gen m k 0 hsZero]
  have h0 : syr3AdjIter k hsZero = fun _ : ZMod (3 ^ 0) => secondMomentSyr k := by
    ext x
    have hx : x = 0 := ZMod.val_injective _ (by
      have := ZMod.val_lt x; simp only [pow_zero, ZMod.val_zero] at this ⊢; omega)
    subst hx
    have hinner : innerSyr3 0 (fun _ => (1 : ℝ)) (syr3AdjIter k hsZero) = secondMomentSyr k := by
      rw [← syr3Iter_adj k (fun _ => (1 : ℝ)) hsZero]
      have hone : syr3Iter k (fun _ : ZMod (3 ^ 0) => (1 : ℝ)) = hsZero := by
        rw [syr3Iter_const_one 0 k]
        ext y
        unfold pullbackSyr hsZero
        rw [← ZMod.natCast_zmod_val y]
      rw [hone]
      let e : ZMod (3 ^ (0 + k)) ≃ ZMod (3 ^ k) :=
        (ZMod.ringEquivCongr (congrArg (3 ^ ·) (Nat.zero_add k))).toEquiv
      have he : ∀ y : ZMod (3 ^ (0 + k)), hsZero y = hsSyr k (e y) := fun y => by
        unfold hsZero
        rw [← ZMod.natCast_zmod_val y]
        change hsSyr k ((ZMod.castHom _ (ZMod (3 ^ k))) ((y.val : ℕ) : ZMod (3 ^ (0 + k)))) =
          hsSyr k ((ZMod.ringEquivCongr (congrArg (3 ^ ·) (Nat.zero_add k)))
            ((y.val : ℕ) : ZMod (3 ^ (0 + k))))
        rw [map_natCast, map_natCast]
      unfold innerSyr3 secondMomentSyr aHaarAvg
      have hcard : ((3 ^ (0 + k) : ℕ) : ℝ) = ((3 ^ k : ℕ) : ℝ) := by rw [Nat.zero_add]
      rw [hcard]
      congr 1
      have hterm : ∀ y : ZMod (3 ^ (0 + k)), hsZero y * hsZero y = hsSyr k (e y) * hsSyr k (e y) :=
        fun y => by rw [he y]
      simp_rw [hterm]
      exact Equiv.sum_comp e (fun z => hsSyr k z * hsSyr k z)
    have h0eq : innerSyr3 0 (fun _ => (1 : ℝ)) (syr3AdjIter k hsZero) = syr3AdjIter k hsZero 0 := by
      unfold innerSyr3 aHaarAvg
      have huniv : (Finset.univ : Finset (ZMod (3 ^ 0))) = {0} := by
        ext z; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact ZMod.val_injective _ (by
          have := ZMod.val_lt z; simp only [pow_zero, ZMod.val_zero] at this ⊢; omega)
      rw [huniv, Finset.sum_singleton]
      simp
    exact h0eq.symm.trans hinner
  rw [h0]
  ext y; rfl

theorem syr3Iter_sq_pointwise_le (m k : ℕ) (f : ZMod (3 ^ m) → ℝ) (y : ZMod (3 ^ (m + k))) :
    (syr3Iter k f y) ^ 2 ≤ syr3Iter k (fun _ => (1 : ℝ)) y * syr3Iter k (fun x => (f x) ^ 2) y := by
  let K : ZMod (3 ^ m) → ℝ := fun x => syr3Iter k (Pi.single (M := fun _ => ℝ) x (1 : ℝ)) y
  have hKnn : ∀ x, 0 ≤ K x := fun x =>
    syr3Iter_nonneg k (fun z => by
      by_cases h : z = x <;> simp [h]) y
  have hf1 : syr3Iter k f y = ∑ x : ZMod (3 ^ m), Real.sqrt (K x) * (Real.sqrt (K x) * f x) := by
    rw [syr3Iter_eq_sum_single k f y]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hsq : Real.sqrt (K x) * Real.sqrt (K x) = K x := Real.mul_self_sqrt (hKnn x)
    calc f x * K x = (Real.sqrt (K x) * Real.sqrt (K x)) * f x := by rw [hsq, mul_comm]
      _ = Real.sqrt (K x) * (Real.sqrt (K x) * f x) := by ring
  have h1 : syr3Iter k (fun _ => (1 : ℝ)) y = ∑ x : ZMod (3 ^ m), (Real.sqrt (K x)) ^ 2 := by
    rw [syr3Iter_eq_sum_single k (fun _ => (1 : ℝ)) y]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [one_mul, Real.sq_sqrt (hKnn x)]
  have h2 : syr3Iter k (fun x => (f x) ^ 2) y =
      ∑ x : ZMod (3 ^ m), (Real.sqrt (K x) * f x) ^ 2 := by
    rw [syr3Iter_eq_sum_single k (fun x => (f x) ^ 2) y]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_pow, Real.sq_sqrt (hKnn x), mul_comm]
  rw [hf1, h1, h2]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x => Real.sqrt (K x)) (fun x => Real.sqrt (K x) * f x)

/-- **4-Line Exact `k`-Step Schur Theorem for `K_3^{Syr}`** (`[CS1]`, `[CQ1]`):
for ALL `m, k : ℕ` and ALL `f : ZMod (3^m) → ℝ`,
`‖(K_3^{Syr})^k f‖_2 ≤ ‖hsSyr k‖_2 * ‖f‖_2`, saturated at `f = 1`! -/
theorem wall1_syr3Iter_schur_theorem (m k : ℕ) (f : ZMod (3 ^ m) → ℝ) :
    normSqSyr3 (m + k) (syr3Iter k f) ≤ secondMomentSyr k * normSqSyr3 m f ∧
    normSyr3 (m + k) (syr3Iter k f) ≤ normSyr3 k (hsSyr k) * normSyr3 m f ∧
    normSqSyr3 (m + k) (syr3Iter k (fun _ => (1 : ℝ))) = secondMomentSyr k ∧
    normSyr3 (m + k) (syr3Iter k (fun _ => (1 : ℝ))) = normSyr3 k (hsSyr k) := by
  have hcs : normSqSyr3 (m + k) (syr3Iter k f) ≤ secondMomentSyr k * normSqSyr3 m f := by
    calc normSqSyr3 (m + k) (syr3Iter k f)
        = aHaarAvg 3 (m + k) (fun y => (syr3Iter k f y) ^ 2) := by
            unfold normSqSyr3 innerSyr3; congr 1; ext y; ring
      _ ≤ aHaarAvg 3 (m + k) (fun y =>
            syr3Iter k (fun _ => (1 : ℝ)) y * syr3Iter k (fun x => (f x) ^ 2) y) := by
            unfold aHaarAvg
            exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun y _ => syr3Iter_sq_pointwise_le m k f y)
              (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = innerSyr3 (m + k) (syr3Iter k (fun x => (f x) ^ 2)) (syr3Iter k (fun _ => (1 : ℝ))) :=
            innerSyr3_comm _ _ _
      _ = innerSyr3 m (fun x => (f x) ^ 2) (syr3AdjIter k (syr3Iter k (fun _ => (1 : ℝ)))) :=
            syr3Iter_adj k _ _
      _ = innerSyr3 m (fun x => (f x) ^ 2) (fun _ => secondMomentSyr k) := by
            rw [syr3AdjIter_hsSyr_pullback]
      _ = secondMomentSyr k * normSqSyr3 m f := by
            unfold normSqSyr3 innerSyr3 aHaarAvg
            have hs : (∑ x : ZMod (3 ^ m), (f x) ^ 2 * secondMomentSyr k) =
                secondMomentSyr k * ∑ x : ZMod (3 ^ m), f x * f x := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
            rw [hs]; ring
  have hnorm : normSyr3 (m + k) (syr3Iter k f) ≤ normSyr3 k (hsSyr k) * normSyr3 m f := by
    unfold normSyr3
    have hnn : 0 ≤ secondMomentSyr k := normSqSyr3_nonneg k (hsSyr k)
    change Real.sqrt (normSqSyr3 (m + k) (syr3Iter k f)) ≤
      Real.sqrt (secondMomentSyr k) * Real.sqrt (normSqSyr3 m f)
    rw [← Real.sqrt_mul hnn]
    exact Real.sqrt_le_sqrt hcs
  have hsatSq : normSqSyr3 (m + k) (syr3Iter k (fun _ => (1 : ℝ))) = secondMomentSyr k := by
    have hid : innerSyr3 (m + k) (syr3Iter k (fun _ => (1 : ℝ))) (syr3Iter k (fun _ => (1 : ℝ))) =
        innerSyr3 m (fun _ => (1 : ℝ)) (syr3AdjIter k (syr3Iter k (fun _ => (1 : ℝ)))) :=
      syr3Iter_adj k _ _
    change innerSyr3 (m + k) (syr3Iter k (fun _ => (1 : ℝ))) (syr3Iter k (fun _ => (1 : ℝ))) =
      secondMomentSyr k
    rw [hid, syr3AdjIter_hsSyr_pullback]
    unfold innerSyr3 aHaarAvg
    have hcard : (∑ _ : ZMod (3 ^ m), (1 : ℝ) * secondMomentSyr k) =
        ((3 ^ m : ℕ) : ℝ) * secondMomentSyr k := by
      simp [ZMod.card]
    rw [hcard]
    have h3m : ((3 ^ m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))
    field_simp [h3m]
  have hsatNorm : normSyr3 (m + k) (syr3Iter k (fun _ => (1 : ℝ))) = normSyr3 k (hsSyr k) := by
    unfold normSyr3; rw [hsatSq]; rfl
  exact ⟨hcs, hnorm, hsatSq, hsatNorm⟩

/-! ### Generic Unitary Quarter-Resolvent & Exact Poisson-Kernel Identity (`[CU1]`, `[CT1]`, `[CV2]`) -/

/-- Generic finite unitary quarter-resolvent `(I - (1/4) σ)⁻¹ v` on a finite type `α`
for any permutation `σ : α → α` with `σ^[L] = id` (`1 ≤ L`). -/
noncomputable def quarterResolvent {α : Type*} (σ : α → α) (L : ℕ) (v : α → ℝ) (x : α) : ℝ :=
  (1 - (1 / 4 : ℝ) ^ L)⁻¹ * ∑ j : Fin L, (1 / 4 : ℝ) ^ j.val * v ((σ^[j.val]) x)

theorem bijective_of_iterate_eq_id {α : Type*} (σ : α → α) {L : ℕ} (hL : 1 ≤ L)
    (hcyc : ∀ x, (σ^[L]) x = x) : Function.Bijective σ := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  refine Function.bijective_iff_has_inverse.mpr ⟨σ^[M], ?_, ?_⟩
  · intro x
    rw [← Function.iterate_succ_apply σ M x]
    exact hcyc x
  · intro x
    rw [← Function.iterate_succ_apply' σ M x]
    exact hcyc x

private theorem zmod_mul_add_bijective {n : ℕ} [NeZero n] (a b : ZMod n) (ha : IsUnit a) :
    Function.Bijective (fun x : ZMod n => a * x + b) :=
  Finite.injective_iff_bijective.mp fun x y hab => by
    have hmul : a * (x - y) = 0 := by linear_combination hab
    exact sub_eq_zero.mp ((ha.mul_right_eq_zero).mp hmul)

private theorem zmod_val_mul_add {n : ℕ} [NeZero n] (a b : ℕ) (x : ZMod n) :
    ((a : ZMod n) * x + (b : ZMod n)).val = (a * x.val + b) % n := by
  have hx : ((a : ZMod n) * x + (b : ZMod n) : ZMod n) = ((a * x.val + b : ℕ) : ZMod n) := by
    calc ((a : ZMod n) * x + (b : ZMod n))
        = (a : ZMod n) * (x.val : ZMod n) + (b : ZMod n) := by rw [ZMod.natCast_zmod_val]
      _ = ((a * x.val + b : ℕ) : ZMod n) := by push_cast; rfl
  rw [hx, ZMod.val_natCast]

private theorem zmod_natCast_mul_add {n : ℕ} [NeZero n] (a b : ℕ) (x : ZMod n) :
    ((a * x.val + b : ℕ) : ZMod n) = (a : ZMod n) * x + (b : ZMod n) := by
  calc ((a * x.val + b : ℕ) : ZMod n)
      = (a : ZMod n) * (x.val : ZMod n) + (b : ZMod n) := by push_cast; rfl
    _ = (a : ZMod n) * x + (b : ZMod n) := by rw [ZMod.natCast_zmod_val]

theorem quarterResolvent_spec {α : Type*} (σ : α → α) {L : ℕ} (hL : 1 ≤ L)
    (hcyc : ∀ x, (σ^[L]) x = x) (v : α → ℝ) (x : α) :
    quarterResolvent σ L v x - (1 / 4 : ℝ) * quarterResolvent σ L v (σ x) = v x := by
  unfold quarterResolvent
  have h1 : (1 - (1 / 4 : ℝ) ^ L) ≠ 0 := by
    have hpow : (1 / 4 : ℝ) ^ L < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    linarith
  have hshift : (1 / 4 : ℝ) * ∑ j : Fin L, (1 / 4 : ℝ) ^ j.val * v ((σ^[j.val]) (σ x)) =
      ∑ j : Fin L, (1 / 4 : ℝ) ^ (j.val + 1) * v ((σ^[j.val + 1]) x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Function.iterate_succ_apply]
    ring
  have hLsum : ∀ (M : ℕ) (g : ℕ → ℝ),
      (∑ j : Fin (M + 1), g j.val) - (∑ j : Fin (M + 1), g (j.val + 1)) = g 0 - g (M + 1) := by
    intro M g
    rw [Fin.sum_univ_succ (fun j : Fin (M + 1) => g j.val),
      Fin.sum_univ_castSucc (fun j : Fin (M + 1) => g (j.val + 1))]
    simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
    ring
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  have htele := hLsum M (fun j => (1 / 4 : ℝ) ^ j * v ((σ^[j]) x))
  have h0 : (1 / 4 : ℝ) ^ 0 * v ((σ^[0]) x) = v x := by simp
  have htop : (1 / 4 : ℝ) ^ (M + 1) * v ((σ^[M + 1]) x) = (1 / 4 : ℝ) ^ (M + 1) * v x := by
    rw [hcyc x]
  rw [h0, htop] at htele
  calc (1 - (1 / 4 : ℝ) ^ (M + 1))⁻¹ * ∑ j : Fin (M + 1), (1 / 4 : ℝ) ^ j.val * v ((σ^[j.val]) x) -
        (1 / 4 : ℝ) * ((1 - (1 / 4 : ℝ) ^ (M + 1))⁻¹ *
          ∑ j : Fin (M + 1), (1 / 4 : ℝ) ^ j.val * v ((σ^[j.val]) (σ x)))
      = (1 - (1 / 4 : ℝ) ^ (M + 1))⁻¹ *
          ((∑ j : Fin (M + 1), (1 / 4 : ℝ) ^ j.val * v ((σ^[j.val]) x)) -
            (∑ j : Fin (M + 1), (1 / 4 : ℝ) ^ (j.val + 1) * v ((σ^[j.val + 1]) x))) := by
          rw [← hshift]; ring
    _ = (1 - (1 / 4 : ℝ) ^ (M + 1))⁻¹ * ((1 - (1 / 4 : ℝ) ^ (M + 1)) * v x) := by
          rw [htele]; ring_nf
    _ = v x := by
          rw [← mul_assoc, inv_mul_cancel₀ h1, one_mul]

theorem quarterResolvent_unique {α : Type*} [Fintype α] (σ : α → α) {L : ℕ} (hL : 1 ≤ L)
    (hcyc : ∀ x, (σ^[L]) x = x) {v u : α → ℝ}
    (hu : ∀ x, u x - (1 / 4 : ℝ) * u (σ x) = v x) :
    u = quarterResolvent σ L v := by
  have hbij := bijective_of_iterate_eq_id σ hL hcyc
  let d : α → ℝ := fun x => u x - quarterResolvent σ L v x
  have hd : ∀ x, d x = (1 / 4 : ℝ) * d (σ x) := fun x => by
    have h1 := hu x
    have h2 := quarterResolvent_spec σ hL hcyc v x
    dsimp only [d]; linarith
  have hsum_abs : ∑ x : α, |d x| = ∑ x : α, (1 / 4 : ℝ) * |d (σ x)| := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hd x, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hsum_eq : ∑ x : α, |d (σ x)| = ∑ x : α, |d x| :=
    Fintype.sum_bijective σ hbij _ _ (fun _ => rfl)
  rw [← Finset.mul_sum, hsum_eq] at hsum_abs
  have hsum0 : ∑ x : α, |d x| = 0 := by linarith
  ext x
  have hle : |d x| ≤ ∑ y : α, |d y| :=
    Finset.single_le_sum (fun y _ => abs_nonneg (d y)) (Finset.mem_univ x)
  have habs0 : |d x| = 0 := le_antisymm (hsum0 ▸ hle) (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp habs0)

/-- Exact finite unitary Poisson-kernel identity & two-sided `[16/25, 16/9]` energy sandwich for
`u := (I - 1/4 σ)⁻¹ v` on any finite type `α` (`‖u‖_2^2 = (16/15) (2 ⟨v, u⟩ - ‖v‖_2^2)`). -/
theorem quarterResolvent_energy_and_sandwich {α : Type*} [Fintype α] [Nonempty α]
    (σ : α → α) {L : ℕ} (hL : 1 ≤ L) (hcyc : ∀ x, (σ^[L]) x = x) (v : α → ℝ) :
    let u := quarterResolvent σ L v
    let avg : (α → ℝ) → ℝ := fun g => ((Fintype.card α : ℝ)⁻¹) * ∑ x, g x
    (15 / 16 : ℝ) * avg (fun x => u x ^ 2) =
      2 * avg (fun x => v x * u x) - avg (fun x => v x ^ 2) ∧
    (16 / 25 : ℝ) * avg (fun x => v x ^ 2) ≤ avg (fun x => u x ^ 2) ∧
    avg (fun x => u x ^ 2) ≤ (16 / 9 : ℝ) * avg (fun x => v x ^ 2) := by
  intro u avg
  have hbij := bijective_of_iterate_eq_id σ hL hcyc
  have hunit : avg (fun x => u (σ x) ^ 2) = avg (fun x => u x ^ 2) := by
    dsimp only [avg]
    congr 1
    exact Fintype.sum_bijective σ hbij _ _ (fun _ => rfl)
  have hadd : ∀ f g : α → ℝ, avg (fun x => f x + g x) = avg f + avg g := fun f g => by
    dsimp only [avg]; rw [Finset.sum_add_distrib, mul_add]
  have hsub : ∀ f g : α → ℝ, avg (fun x => f x - g x) = avg f - avg g := fun f g => by
    dsimp only [avg]; rw [Finset.sum_sub_distrib, mul_sub]
  have hsmul : ∀ (a : ℝ) (f : α → ℝ), avg (fun x => a * f x) = a * avg f := fun a f => by
    dsimp only [avg]; rw [← Finset.mul_sum]; ring
  have hspec : ∀ x, v x = u x - (1 / 4 : ℝ) * u (σ x) := fun x =>
    (quarterResolvent_spec σ hL hcyc v x).symm
  have hid_pt : ∀ x, 2 * (v x * u x) - v x ^ 2 = u x ^ 2 - (1 / 16 : ℝ) * u (σ x) ^ 2 := fun x => by
    rw [hspec x]; ring
  have hid_avg : (15 / 16 : ℝ) * avg (fun x => u x ^ 2) =
      2 * avg (fun x => v x * u x) - avg (fun x => v x ^ 2) := by
    have h3 : avg (fun x => 2 * (v x * u x) - v x ^ 2) =
        avg (fun x => u x ^ 2 - (1 / 16 : ℝ) * u (σ x) ^ 2) := by
      congr 1; exact funext hid_pt
    rw [hsub (fun x => 2 * (v x * u x)) (fun x => v x ^ 2), hsmul 2 (fun x => v x * u x),
      hsub (fun x => u x ^ 2) (fun x => (1 / 16 : ℝ) * u (σ x) ^ 2),
      hsmul (1 / 16 : ℝ) (fun x => u (σ x) ^ 2), hunit] at h3
    linarith
  have hv_sq : avg (fun x => v x ^ 2) =
      (17 / 16 : ℝ) * avg (fun x => u x ^ 2) - (1 / 2 : ℝ) * avg (fun x => u x * u (σ x)) := by
    have hpt : (fun x => v x ^ 2) = fun x =>
        (u x ^ 2 + (1 / 16 : ℝ) * u (σ x) ^ 2) - (1 / 2 : ℝ) * (u x * u (σ x)) := by
      ext x; rw [hspec x]; ring
    rw [hpt, hsub, hadd, hsmul (1 / 16 : ℝ) (fun x => u (σ x) ^ 2),
      hsmul (1 / 2 : ℝ) (fun x => u x * u (σ x)), hunit]
    ring
  have havg_nn : ∀ f : α → ℝ, (∀ x, 0 ≤ f x) → 0 ≤ avg f := fun f hf => by
    dsimp only [avg]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun x _ => hf x)
  have hcross_le : avg (fun x => u x * u (σ x)) ≤ avg (fun x => u x ^ 2) := by
    have hnn := havg_nn (fun x => (u x - u (σ x)) ^ 2) (fun x => sq_nonneg _)
    have hpt : (fun x => (u x - u (σ x)) ^ 2) =
        fun x => (u x ^ 2 + u (σ x) ^ 2) - 2 * (u x * u (σ x)) := by
      ext x; ring
    rw [hpt, hsub, hadd, hsmul 2 (fun x => u x * u (σ x)), hunit] at hnn
    linarith
  have hneg_cross_le : -avg (fun x => u x * u (σ x)) ≤ avg (fun x => u x ^ 2) := by
    have hnn := havg_nn (fun x => (u x + u (σ x)) ^ 2) (fun x => sq_nonneg _)
    have hpt : (fun x => (u x + u (σ x)) ^ 2) =
        fun x => (u x ^ 2 + u (σ x) ^ 2) + 2 * (u x * u (σ x)) := by
      ext x; ring
    rw [hpt, hadd, hadd, hsmul 2 (fun x => u x * u (σ x)), hunit] at hnn
    linarith
  refine ⟨hid_avg, ?_, ?_⟩ <;> linarith

/-- Elementary LTE divisibility `3 ^ (m + 1) ∣ 4 ^ (3 ^ m) - 1` for all `m : ℕ`. -/
theorem three_pow_succ_dvd_four_pow_three_pow_sub_one (m : ℕ) :
    3 ^ (m + 1) ∣ 4 ^ (3 ^ m) - 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hge1 : 1 ≤ 4 ^ (3 ^ m) := Nat.one_le_pow _ _ (by decide)
    have hge3 : 1 ≤ 4 ^ (3 ^ (m + 1)) := Nat.one_le_pow _ _ (by decide)
    zify [hge1, hge3] at ih ⊢
    obtain ⟨t, ht⟩ := ih
    have ha : ((4 : ℤ) ^ (3 ^ m)) = 1 + (3 : ℤ) ^ (m + 1) * t := by linarith
    have hpow : (4 : ℤ) ^ (3 ^ (m + 1)) = ((4 : ℤ) ^ (3 ^ m)) ^ 3 := by
      rw [pow_succ', mul_comm, pow_mul]
    rw [hpow, ha]
    have h3 : (3 : ℤ) ^ (m + 1) = 3 * (3 : ℤ) ^ m := pow_succ' 3 m
    have h3sq : (3 : ℤ) ^ (m + 2) = 3 * (3 : ℤ) ^ (m + 1) := pow_succ' 3 (m + 1)
    have h32 : (3 : ℤ) ^ (2 * m + 1) = 3 * ((3 : ℤ) ^ m * (3 : ℤ) ^ m) := by
      rw [pow_add, pow_one, mul_comm 2 m, pow_mul]
      ring
    refine ⟨t + (3 : ℤ) ^ (m + 1) * t ^ 2 + (3 : ℤ) ^ (2 * m + 1) * t ^ 3, ?_⟩
    rw [h3sq, h32, h3]
    ring

/-- Unitary `4`-adic shift map `S_m x := 4 * x + 1` on `ZMod (3^m)`. -/
def syrShift (m : ℕ) (x : ZMod (3 ^ m)) : ZMod (3 ^ m) := 4 * x + 1

/-- Resolvent `(I - 1/4 S_m)⁻¹ f` on `ZMod (3^m)`. -/
noncomputable def resolventSyrShift (m : ℕ) (f : ZMod (3 ^ m) → ℝ) : ZMod (3 ^ m) → ℝ :=
  quarterResolvent (syrShift m) (3 ^ m) f

/-- Backward resolvent `(I - 1/4 S_m⁻¹)⁻¹ f` on `ZMod (3^m)` (`S_m⁻¹ = S_m^[3^m - 1]`). -/
noncomputable def resolventSyrShiftInv (m : ℕ) (f : ZMod (3 ^ m) → ℝ) : ZMod (3 ^ m) → ℝ :=
  quarterResolvent (fun x => ((syrShift m)^[3 ^ m - 1]) x) (3 ^ m) f

theorem syrShift_pow_order (m : ℕ) (x : ZMod (3 ^ m)) :
    ((syrShift m)^[3 ^ m]) x = x := by
  let ι : ZMod (3 ^ m) → ZMod (3 ^ (m + 1)) := fun z => ((3 * z.val + 1 : ℕ) : ZMod (3 ^ (m + 1)))
  have hι_step : ∀ z : ZMod (3 ^ m), ι (syrShift m z) = 4 * ι z := fun z => by
    unfold syrShift ι
    apply ZMod.val_injective
    have hcast4 : (4 : ZMod (3 ^ (m + 1))) * ((3 * z.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) =
        ((4 * (3 * z.val + 1) : ℕ) : ZMod (3 ^ (m + 1))) := by push_cast; rfl
    have hval_syr : (4 * z + 1 : ZMod (3 ^ m)).val = (4 * z.val + 1) % 3 ^ m := by
      simpa using zmod_val_mul_add 4 1 z
    rw [hcast4, ZMod.val_natCast, ZMod.val_natCast, hval_syr]
    have h3m_eq : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
    have h3mul : 3 * ((4 * z.val + 1) % 3 ^ m) ≡ 3 * (4 * z.val + 1) [MOD 3 ^ (m + 1)] := by
      rw [Nat.ModEq, h3m_eq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
    exact (h3mul.add_right 1).trans (by
      have : 3 * (4 * z.val + 1) + 1 = 4 * (3 * z.val + 1) := by ring
      rw [this])
  have hι_iter : ∀ k z, ι (((syrShift m)^[k]) z) = (4 : ZMod (3 ^ (m + 1))) ^ k * ι z := by
    intro k
    induction k with
    | zero => intro z; simp
    | succ k ih =>
      intro z
      rw [Function.iterate_succ_apply', hι_step, ih, ← mul_assoc, ← pow_succ']
  have h4pow : (4 : ZMod (3 ^ (m + 1))) ^ (3 ^ m) = 1 := by
    have hdvd := three_pow_succ_dvd_four_pow_three_pow_sub_one m
    have h1 : 1 ≤ 4 ^ (3 ^ m) := Nat.one_le_pow _ _ (by decide)
    apply ZMod.val_injective
    have hcast : ((4 : ZMod (3 ^ (m + 1))) ^ (3 ^ m)) = ((4 ^ (3 ^ m) : ℕ) : ZMod (3 ^ (m + 1))) := by
      push_cast; rfl
    rw [hcast, ZMod.val_natCast,
      show (1 : ZMod (3 ^ (m + 1))).val = 1 % 3 ^ (m + 1) from by
        rw [show (1 : ZMod (3 ^ (m + 1))) = ((1 : ℕ) : ZMod (3 ^ (m + 1))) by push_cast; rfl,
          ZMod.val_natCast]]
    obtain ⟨t, ht⟩ := hdvd
    have h4eq : 4 ^ (3 ^ m) = 3 ^ (m + 1) * t + 1 := by omega
    rw [h4eq, Nat.mul_add_mod]
  have hι_eq : ι (((syrShift m)^[3 ^ m]) x) = ι x := by
    rw [hι_iter, h4pow, one_mul]
  have hι_inj : Function.Injective ι := by
    intro a b hab
    have h1 : 3 * a.val + 1 < 3 ^ (m + 1) := by
      have ha := ZMod.val_lt a; rw [pow_succ']; omega
    have h2 : 3 * b.val + 1 < 3 ^ (m + 1) := by
      have hb := ZMod.val_lt b; rw [pow_succ']; omega
    have hval := congrArg ZMod.val hab
    simp only [ι, ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval
    exact ZMod.val_injective _ (by omega)
  exact hι_inj hι_eq

theorem mul4ZMod_pow_order (m : ℕ) (y : ZMod (3 ^ (m + 1))) :
    ((fun z : ZMod (3 ^ (m + 1)) => 4 * z)^[3 ^ m]) y = y := by
  have hit : ∀ k (z : ZMod (3 ^ (m + 1))),
      ((fun w : ZMod (3 ^ (m + 1)) => 4 * w)^[k]) z = (4 : ZMod (3 ^ (m + 1))) ^ k * z := by
    intro k
    induction k with
    | zero => intro z; simp
    | succ k ih => intro z; rw [Function.iterate_succ_apply', ih, ← mul_assoc, ← pow_succ']
  rw [hit]
  have h4pow : (4 : ZMod (3 ^ (m + 1))) ^ (3 ^ m) = 1 := by
    have hdvd := three_pow_succ_dvd_four_pow_three_pow_sub_one m
    have h1 : 1 ≤ 4 ^ (3 ^ m) := Nat.one_le_pow _ _ (by decide)
    apply ZMod.val_injective
    have hcast : ((4 : ZMod (3 ^ (m + 1))) ^ (3 ^ m)) = ((4 ^ (3 ^ m) : ℕ) : ZMod (3 ^ (m + 1))) := by
      push_cast; rfl
    rw [hcast, ZMod.val_natCast,
      show (1 : ZMod (3 ^ (m + 1))).val = 1 % 3 ^ (m + 1) from by
        rw [show (1 : ZMod (3 ^ (m + 1))) = ((1 : ℕ) : ZMod (3 ^ (m + 1))) by push_cast; rfl,
          ZMod.val_natCast]]
    obtain ⟨t, ht⟩ := hdvd
    have h4eq : 4 ^ (3 ^ m) = 3 ^ (m + 1) * t + 1 := by omega
    rw [h4eq, Nat.mul_add_mod]
  rw [h4pow, one_mul]

/-- Exact `(B^{Syr})^* T_4^k B^{Syr} = (15 / 16) S_m^k` overlap for ALL `m, k : ℕ` (`[CU1]`). -/
theorem syr3_branch_shift_overlap (m k : ℕ) (f₁ f₂ : ZMod (3 ^ m) → ℝ) :
    innerSyr3 (m + 1) (aBranch 3 m f₁)
      (fun y => aBranch 3 m f₂ (((fun z : ZMod (3 ^ (m + 1)) => 4 * z)^[k]) y)) =
      (15 / 16 : ℝ) * innerSyr3 m f₁ (fun x => f₂ (((syrShift m)^[k]) x)) := by
  let e3 : ZMod (3 ^ m) × Fin 3 ≃ ZMod (3 ^ (m + 1)) :=
    { toFun := fun qr => ((3 * qr.1.val + qr.2.val : ℕ) : ZMod (3 ^ (m + 1)))
      invFun := fun y => (((y.val / 3 : ℕ) : ZMod (3 ^ m)), ⟨y.val % 3, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun ⟨q, r⟩ => by
        apply Prod.ext
        · have hlt : 3 * q.val + r.val < 3 ^ (m + 1) := by
            have h1 := ZMod.val_lt q; have h2 := r.isLt; rw [pow_succ']; nlinarith
          change (((((3 * q.val + r.val : ℕ) : ZMod (3 ^ (m + 1))).val / 3 : ℕ) : ZMod (3 ^ m))) = q
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_add_div (by decide : 0 < 3),
            Nat.div_eq_of_lt r.isLt, add_zero, ZMod.natCast_zmod_val]
        · apply Fin.ext
          have hlt : 3 * q.val + r.val < 3 ^ (m + 1) := by
            have h1 := ZMod.val_lt q; have h2 := r.isLt; rw [pow_succ']; nlinarith
          change ((3 * q.val + r.val : ℕ) : ZMod (3 ^ (m + 1))).val % 3 = r.val
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      right_inv := fun y => by
        have hq : y.val / 3 < 3 ^ m := by
          have hy : y.val < 3 * 3 ^ m := by rw [← pow_succ']; exact ZMod.val_lt y
          exact Nat.div_lt_of_lt_mul hy
        have hqval : ((y.val / 3 : ℕ) : ZMod (3 ^ m)).val = y.val / 3 := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hq]
        change ((3 * ((y.val / 3 : ℕ) : ZMod (3 ^ m)).val + y.val % 3 : ℕ) : ZMod (3 ^ (m + 1))) = y
        rw [hqval, Nat.div_add_mod y.val 3, ZMod.natCast_zmod_val] }
  have he3_mod3 : ∀ q (r : Fin 3), (e3 (q, r)).val % 3 = r.val := fun q r => by
    have hlt : 3 * q.val + r.val < 3 ^ (m + 1) := by
      have h1 := ZMod.val_lt q; have h2 := r.isLt; rw [pow_succ']; nlinarith
    change ((3 * q.val + r.val : ℕ) : ZMod (3 ^ (m + 1))).val % 3 = r.val
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  have he3_div3 : ∀ q (r : Fin 3), (e3 (q, r)).val / 3 = q.val := fun q r => by
    have hlt : 3 * q.val + r.val < 3 ^ (m + 1) := by
      have h1 := ZMod.val_lt q; have h2 := r.isLt; rw [pow_succ']; nlinarith
    change ((3 * q.val + r.val : ℕ) : ZMod (3 ^ (m + 1))).val / 3 = q.val
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_add_div (by decide : 0 < 3),
      Nat.div_eq_of_lt r.isLt, add_zero]
  have hmul4_pow : ∀ j (z : ZMod (3 ^ (m + 1))),
      ((fun w : ZMod (3 ^ (m + 1)) => 4 * w)^[j]) z = (4 : ZMod (3 ^ (m + 1))) ^ j * z := by
    intro j
    induction j with
    | zero => intro z; simp
    | succ j ih => intro z; rw [Function.iterate_succ_apply', ih, ← mul_assoc, ← pow_succ']
  have h4k_mod3 : ∀ (y : ZMod (3 ^ (m + 1))),
      (((fun w : ZMod (3 ^ (m + 1)) => 4 * w)^[k]) y).val % 3 = y.val % 3 := fun y => by
    rw [hmul4_pow]
    have h31 : 3 ∣ 3 ^ (m + 1) := dvd_pow_self 3 (Nat.succ_ne_zero m)
    have hcast : ∀ w : ZMod (3 ^ (m + 1)),
        (ZMod.castHom h31 (ZMod 3) w).val = w.val % 3 := fun w => by
      have hw : w = ((w.val : ℕ) : ZMod (3 ^ (m + 1))) := (ZMod.natCast_zmod_val w).symm
      conv_lhs => rw [hw]
      rw [map_natCast, ZMod.val_natCast]
    rw [← hcast ((4 : ZMod (3 ^ (m + 1))) ^ k * y), ← hcast y, map_mul, map_pow, map_ofNat]
    have h41 : (4 : ZMod 3) = 1 := by decide
    rw [h41, one_pow, one_mul]
  let ι : ZMod (3 ^ m) → ZMod (3 ^ (m + 1)) := fun z => ((3 * z.val + 1 : ℕ) : ZMod (3 ^ (m + 1)))
  have hι_iter_all : ∀ j (q : ZMod (3 ^ m)),
      (4 : ZMod (3 ^ (m + 1))) ^ j * ι q = ι (((syrShift m)^[j]) q) := by
    have hι_step : ∀ z : ZMod (3 ^ m), 4 * ι z = ι (syrShift m z) := fun z => by
      unfold syrShift ι
      apply ZMod.val_injective
      have hcast4 : (4 : ZMod (3 ^ (m + 1))) * ((3 * z.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) =
          ((4 * (3 * z.val + 1) : ℕ) : ZMod (3 ^ (m + 1))) := by push_cast; rfl
      have hval_syr : (4 * z + 1 : ZMod (3 ^ m)).val = (4 * z.val + 1) % 3 ^ m := by
        simpa using zmod_val_mul_add 4 1 z
      rw [hcast4, ZMod.val_natCast, ZMod.val_natCast, hval_syr]
      have h3m_eq : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
      have h3mul : 3 * ((4 * z.val + 1) % 3 ^ m) ≡ 3 * (4 * z.val + 1) [MOD 3 ^ (m + 1)] := by
        rw [Nat.ModEq, h3m_eq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
      exact ((h3mul.add_right 1).trans (by
        have : 3 * (4 * z.val + 1) + 1 = 4 * (3 * z.val + 1) := by ring
        rw [this])).symm
    intro j
    induction j with
    | zero => intro q; simp
    | succ j ih =>
      intro q
      rw [pow_succ' (4 : ZMod (3 ^ (m + 1))) j, mul_assoc, ih q, hι_step,
        ← Function.iterate_succ_apply' (syrShift m) j q]
  have hι_iter := hι_iter_all k
  have h3x1 : ∀ x : ZMod (3 ^ m), e3 (x, 1) = ι x := fun x => rfl
  have h2_mul : ∀ x : ZMod (3 ^ m), 2 * e3 (x, 2) = ι (2 * x + 1) := fun x => by
    unfold ι
    have hval : (2 * x + 1 : ZMod (3 ^ m)).val = (2 * x.val + 1) % 3 ^ m := by
      simpa using zmod_val_mul_add 2 1 x
    change 2 * ((3 * x.val + 2 : ℕ) : ZMod (3 ^ (m + 1))) =
      ((3 * (2 * x + 1).val + 1 : ℕ) : ZMod (3 ^ (m + 1)))
    rw [hval]
    apply ZMod.val_injective
    have hcast2 : (2 : ZMod (3 ^ (m + 1))) * ((3 * x.val + 2 : ℕ) : ZMod (3 ^ (m + 1))) =
        ((2 * (3 * x.val + 2) : ℕ) : ZMod (3 ^ (m + 1))) := by push_cast; rfl
    rw [hcast2, ZMod.val_natCast, ZMod.val_natCast]
    have h3m_eq : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
    have h3mul : 3 * ((2 * x.val + 1) % 3 ^ m) ≡ 3 * (2 * x.val + 1) [MOD 3 ^ (m + 1)] := by
      rw [Nat.ModEq, h3m_eq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
    exact ((h3mul.add_right 1).trans (by
      have : 3 * (2 * x.val + 1) + 1 = 2 * (3 * x.val + 2) := by ring
      rw [this])).symm
  have h1_shift : ∀ q : ZMod (3 ^ m),
      ((fun w : ZMod (3 ^ (m + 1)) => 4 * w)^[k]) (e3 (q, 1)) = e3 (((syrShift m)^[k]) q, 1) :=
    fun q => by rw [hmul4_pow, h3x1, hι_iter q, ← h3x1]
  have h2_shift : ∀ q : ZMod (3 ^ m),
      ∃ q' : ZMod (3 ^ m),
        ((fun w : ZMod (3 ^ (m + 1)) => 4 * w)^[k]) (e3 (q, 2)) = e3 (q', 2) ∧
        2 * q' + 1 = ((syrShift m)^[k]) (2 * q + 1) := fun q => by
    let y' := ((fun w : ZMod (3 ^ (m + 1)) => 4 * w)^[k]) (e3 (q, 2))
    have hmod2 : y'.val % 3 = 2 := by
      dsimp only [y']; rw [h4k_mod3, he3_mod3, Fin.val_two]
    let q' : ZMod (3 ^ m) := ((y'.val / 3 : ℕ) : ZMod (3 ^ m))
    have hy'_eq : e3 (q', 2) = y' := by
      have hq'lt : y'.val / 3 < 3 ^ m := by
        have hy : y'.val < 3 * 3 ^ m := Nat.lt_of_lt_of_eq (ZMod.val_lt y') (pow_succ' 3 m)
        exact Nat.div_lt_of_lt_mul hy
      have hq'val : q'.val = y'.val / 3 := by
        dsimp only [q']; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hq'lt]
      change ((3 * q'.val + 2 : ℕ) : ZMod (3 ^ (m + 1))) = y'
      rw [hq'val, ← hmod2, Nat.div_add_mod y'.val 3, ZMod.natCast_zmod_val]
    refine ⟨q', hy'_eq.symm, ?_⟩
    have h2mul : ι (2 * q' + 1) = ι (((syrShift m)^[k]) (2 * q + 1)) := by
      calc ι (2 * q' + 1) = 2 * e3 (q', 2) := (h2_mul q').symm
        _ = 2 * y' := by rw [hy'_eq]
        _ = (4 : ZMod (3 ^ (m + 1))) ^ k * (2 * e3 (q, 2)) := by
            dsimp only [y']; rw [hmul4_pow]; ring
        _ = (4 : ZMod (3 ^ (m + 1))) ^ k * ι (2 * q + 1) := by rw [h2_mul q]
        _ = ι (((syrShift m)^[k]) (2 * q + 1)) := hι_iter (2 * q + 1)
    have hι_inj : Function.Injective ι := by
      intro a b hab
      have h1 : 3 * a.val + 1 < 3 ^ (m + 1) := by have ha := ZMod.val_lt a; rw [pow_succ']; omega
      have h2 : 3 * b.val + 1 < 3 ^ (m + 1) := by have hb := ZMod.val_lt b; rw [pow_succ']; omega
      have hval := congrArg ZMod.val hab
      simp only [ι, ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval
      exact ZMod.val_injective _ (by omega)
    exact hι_inj h2mul
  unfold innerSyr3 aHaarAvg
  rw [← Equiv.sum_comp e3, Fintype.sum_prod_type]
  have hqterm : ∀ q : ZMod (3 ^ m),
      (∑ r : Fin 3, aBranch 3 m f₁ (e3 (q, r)) *
        aBranch 3 m f₂ (((fun w => 4 * w)^[k]) (e3 (q, r)))) =
        (9 / 16 : ℝ) * (f₁ (4 * q + 1) * f₂ (((syrShift m)^[k]) (4 * q + 1))) +
        (9 / 4 : ℝ) * (f₁ (2 * q + 1) * f₂ (((syrShift m)^[k]) (2 * q + 1))) := by
    intro q
    rw [Fin.sum_univ_three]
    have hb0 : aBranch 3 m f₁ (e3 (q, 0)) = 0 := by
      rw [aBranch_three_explicit, he3_mod3]
      simp only [Fin.val_zero, show (0 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]
    have hb1_l : aBranch 3 m f₁ (e3 (q, 1)) = (3 / 4 : ℝ) * f₁ (4 * q + 1) := by
      rw [aBranch_three_explicit, he3_mod3, he3_div3]
      have hcast : ((4 * q.val + 1 : ℕ) : ZMod (3 ^ m)) = 4 * q + 1 := by simp
      simp only [Fin.val_one, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]
      rw [hcast]
    have hb1_r : aBranch 3 m f₂ (((fun w => 4 * w)^[k]) (e3 (q, 1))) =
        (3 / 4 : ℝ) * f₂ (((syrShift m)^[k]) (4 * q + 1)) := by
      rw [h1_shift q, aBranch_three_explicit, he3_mod3, he3_div3]
      have hcast : ((4 * (((syrShift m)^[k]) q).val + 1 : ℕ) : ZMod (3 ^ m)) =
          syrShift m (((syrShift m)^[k]) q) := by simp [syrShift]
      have hcomm : syrShift m (((syrShift m)^[k]) q) = ((syrShift m)^[k]) (syrShift m q) :=
        (Function.iterate_succ_apply' (syrShift m) k q).symm.trans
          (Function.iterate_succ_apply (syrShift m) k q)
      have hsyr : syrShift m q = 4 * q + 1 := rfl
      simp only [Fin.val_one, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, hcast, hcomm, hsyr]
    have hb2_l : aBranch 3 m f₁ (e3 (q, 2)) = (3 / 2 : ℝ) * f₁ (2 * q + 1) := by
      rw [aBranch_three_explicit, he3_mod3, he3_div3]
      have hcast : ((2 * q.val + 1 : ℕ) : ZMod (3 ^ m)) = 2 * q + 1 := by simp
      simp only [Fin.val_two, ↓reduceIte]
      rw [hcast]
    obtain ⟨q', hq'eq, hq'rel⟩ := h2_shift q
    have hb2_r : aBranch 3 m f₂ (((fun w => 4 * w)^[k]) (e3 (q, 2))) =
        (3 / 2 : ℝ) * f₂ (((syrShift m)^[k]) (2 * q + 1)) := by
      rw [hq'eq, aBranch_three_explicit, he3_mod3, he3_div3]
      have hcast : ((2 * q'.val + 1 : ℕ) : ZMod (3 ^ m)) = 2 * q' + 1 := by simp
      simp only [Fin.val_two, ↓reduceIte]
      rw [hcast, hq'rel]
    rw [hb0, zero_mul, zero_add, hb1_l, hb1_r, hb2_l, hb2_r]; ring
  rw [Finset.sum_congr rfl (fun q _ => hqterm q), Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  have hbij4 : Function.Bijective (fun q : ZMod (3 ^ m) => 4 * q + 1) :=
    zmod_mul_add_bijective 4 1
      ((ZMod.isUnit_iff_coprime 4 (3 ^ m)).mpr (Nat.Coprime.pow_right m (by decide)))
  have hbij2 : Function.Bijective (fun q : ZMod (3 ^ m) => 2 * q + 1) :=
    zmod_mul_add_bijective 2 1
      ((ZMod.isUnit_iff_coprime 2 (3 ^ m)).mpr (Nat.Coprime.pow_right m (by decide)))
  have hsum4 : (∑ q : ZMod (3 ^ m), f₁ (4 * q + 1) * f₂ (((syrShift m)^[k]) (4 * q + 1))) =
      ∑ x : ZMod (3 ^ m), f₁ x * f₂ (((syrShift m)^[k]) x) :=
    Fintype.sum_bijective _ hbij4 _ _ (fun _ => rfl)
  have hsum2 : (∑ q : ZMod (3 ^ m), f₁ (2 * q + 1) * f₂ (((syrShift m)^[k]) (2 * q + 1))) =
      ∑ x : ZMod (3 ^ m), f₁ x * f₂ (((syrShift m)^[k]) x) :=
    Fintype.sum_bijective _ hbij2 _ _ (fun _ => rfl)
  rw [hsum4, hsum2]
  have hpowR : ((3 ^ (m + 1) : ℕ) : ℝ) = 3 * ((3 ^ m : ℕ) : ℝ) := by
    rw [pow_succ']; push_cast; ring
  rw [hpowR]
  have h3m : ((3 ^ m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))
  field_simp [h3m]
  ring

/-- Exact `B^{Syr,*} B^{Syr} = (15 / 16) I` identity for ALL `m : ℕ`. -/
theorem syr3_branch_isometry (m : ℕ) (f₁ f₂ : ZMod (3 ^ m) → ℝ) :
    innerSyr3 (m + 1) (aBranch 3 m f₁) (aBranch 3 m f₂) =
      (15 / 16 : ℝ) * innerSyr3 m f₁ f₂ := by
  simpa using syr3_branch_shift_overlap m 0 f₁ f₂

/-- Exact representation `K_3^{Syr} f = (I - 1/4 T_4)⁻¹ (B^{Syr} f)` (`aSyrStep 3 m f`). -/
theorem aSyrStep_three_eq_quarterResolvent (m : ℕ) (f : ZMod (3 ^ m) → ℝ) :
    aSyrStep 3 m f = quarterResolvent (fun y : ZMod (3 ^ (m + 1)) => 4 * y) (3 ^ m) (aBranch 3 m f) :=
  quarterResolvent_unique _ (Nat.pow_pos (by decide)) (mul4ZMod_pow_order m)
    fun y => (by linarith [aSyrStep_three_feq m f y])

/-- Exact bilinear finite quarter-resolvent identity (`uᵢ = (I - 1/4 σ)⁻¹ vᵢ` ⇒
`(15/16) ⟨u₁, u₂⟩ = ⟨v₁, u₂⟩ + ⟨u₁, v₂⟩ - ⟨v₁, v₂⟩`). -/
theorem quarterResolvent_bilinear {α : Type*} [Fintype α]
    (σ : α → α) {L : ℕ} (hL : 1 ≤ L) (hcyc : ∀ x, (σ^[L]) x = x) (v₁ v₂ : α → ℝ) :
    let u₁ := quarterResolvent σ L v₁
    let u₂ := quarterResolvent σ L v₂
    let avg : (α → ℝ) → ℝ := fun g => ((Fintype.card α : ℝ)⁻¹) * ∑ x, g x
    (15 / 16 : ℝ) * avg (fun x => u₁ x * u₂ x) =
      avg (fun x => v₁ x * u₂ x) + avg (fun x => u₁ x * v₂ x) - avg (fun x => v₁ x * v₂ x) := by
  intro u₁ u₂ avg
  have hbij := bijective_of_iterate_eq_id σ hL hcyc
  have hunit : avg (fun x => u₁ (σ x) * u₂ (σ x)) = avg (fun x => u₁ x * u₂ x) := by
    dsimp only [avg]
    congr 1
    exact Fintype.sum_bijective σ hbij _ _ (fun _ => rfl)
  have hs1 : ∀ x, v₁ x = u₁ x - (1 / 4 : ℝ) * u₁ (σ x) := fun x =>
    (quarterResolvent_spec σ hL hcyc v₁ x).symm
  have hs2 : ∀ x, v₂ x = u₂ x - (1 / 4 : ℝ) * u₂ (σ x) := fun x =>
    (quarterResolvent_spec σ hL hcyc v₂ x).symm
  have hpt : ∀ x, v₁ x * u₂ x + u₁ x * v₂ x - v₁ x * v₂ x =
      u₁ x * u₂ x - (1 / 16 : ℝ) * (u₁ (σ x) * u₂ (σ x)) := fun x => by
    rw [hs1 x, hs2 x]; ring
  have hsub : ∀ f g : α → ℝ, avg (fun x => f x - g x) = avg f - avg g := fun f g => by
    dsimp only [avg]; rw [Finset.sum_sub_distrib, mul_sub]
  have hsmul : ∀ (a : ℝ) (f : α → ℝ), avg (fun x => a * f x) = a * avg f := fun a f => by
    dsimp only [avg]; rw [← Finset.mul_sum]; ring
  have hsum : avg (fun x => v₁ x * u₂ x) + avg (fun x => u₁ x * v₂ x) - avg (fun x => v₁ x * v₂ x) =
      avg (fun x => v₁ x * u₂ x + u₁ x * v₂ x - v₁ x * v₂ x) := by
    dsimp only [avg]
    rw [← mul_add, ← mul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [hsum]
  have hpt_avg : avg (fun x => v₁ x * u₂ x + u₁ x * v₂ x - v₁ x * v₂ x) =
      avg (fun x => u₁ x * u₂ x - (1 / 16 : ℝ) * (u₁ (σ x) * u₂ (σ x))) := by
    congr 1; exact funext hpt
  rw [hpt_avg, hsub, hsmul (1 / 16 : ℝ) (fun x => u₁ (σ x) * u₂ (σ x)), hunit]
  ring

theorem perm_iter_inv_adjoint {α : Type*} [Fintype α]
    (σ : α → α) {L : ℕ} (hL : 1 ≤ L) (hcyc : ∀ x, (σ^[L]) x = x)
    (j : ℕ) (f g : α → ℝ) :
    ∑ x : α, f ((σ^[j]) x) * g x = ∑ x : α, f x * g (((fun z => (σ^[L - 1]) z)^[j]) x) := by
  let τ : α → α := fun z => (σ^[L - 1]) z
  have hLsucc : (L - 1).succ = L := Nat.sub_add_cancel hL
  have hτ_left : ∀ z, τ (σ z) = z := fun z => by
    dsimp only [τ]
    rw [← Function.iterate_succ_apply σ (L - 1) z, hLsucc]
    exact hcyc z
  have hτ_right : ∀ z, σ (τ z) = z := fun z => by
    dsimp only [τ]
    rw [← Function.iterate_succ_apply' σ (L - 1) z, hLsucc]
    exact hcyc z
  have hj_left_all : ∀ k z, (τ^[k]) ((σ^[k]) z) = z := by
    intro k
    induction k with
    | zero => intro z; rfl
    | succ k ih =>
      intro z
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, hτ_left]
  have hj_right_all : ∀ k z, (σ^[k]) ((τ^[k]) z) = z := by
    intro k
    induction k with
    | zero => intro z; rfl
    | succ k ih =>
      intro z
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, hτ_right]
  have hbij : Function.Bijective (σ^[j]) :=
    Function.bijective_iff_has_inverse.mpr ⟨τ^[j], hj_left_all j, hj_right_all j⟩
  exact Fintype.sum_bijective (σ^[j]) hbij (fun x => f ((σ^[j]) x) * g x)
    (fun y => f y * g ((τ^[j]) y)) fun x => by rw [hj_left_all j x]

theorem syrShift_inv_pow_order (m : ℕ) (x : ZMod (3 ^ m)) :
    ((fun z => ((syrShift m)^[3 ^ m - 1]) z)^[3 ^ m]) x = x := by
  let σ := syrShift m
  let L := 3 ^ m
  have hL : 1 ≤ L := Nat.pow_pos (by decide)
  have hLsucc : (L - 1).succ = L := Nat.sub_add_cancel hL
  let τ : ZMod (3 ^ m) → ZMod (3 ^ m) := fun z => (σ^[L - 1]) z
  have hτσ : ∀ w, τ (σ w) = w := fun w => by
    dsimp only [τ]
    rw [← Function.iterate_succ_apply σ (L - 1) w, hLsucc]
    exact syrShift_pow_order m w
  have hτ_iter : ∀ k z, (τ^[k]) ((σ^[k]) z) = z := by
    intro k
    induction k with
    | zero => intro z; rfl
    | succ k ih =>
      intro z
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, hτσ]
  have h1 := hτ_iter L x
  rwa [syrShift_pow_order m x] at h1

theorem quarterResolvent_inner_comm {α : Type*} [Fintype α]
    (σ : α → α) {L : ℕ} (hL : 1 ≤ L) (hcyc : ∀ x, (σ^[L]) x = x) (v₁ v₂ : α → ℝ) :
    ∑ x : α, quarterResolvent σ L v₁ x * v₂ x =
      ∑ x : α, v₁ x * quarterResolvent (fun z => (σ^[L - 1]) z) L v₂ x := by
  unfold quarterResolvent
  calc ∑ x : α, (1 - (1 / 4 : ℝ) ^ L)⁻¹ *
          (∑ j : Fin L, (1 / 4 : ℝ) ^ j.val * v₁ ((σ^[j.val]) x)) * v₂ x
      = (1 - (1 / 4 : ℝ) ^ L)⁻¹ * ∑ j : Fin L, (1 / 4 : ℝ) ^ j.val *
          ∑ x : α, v₁ ((σ^[j.val]) x) * v₂ x := by
          have hterm : ∀ x : α, (1 - (1 / 4 : ℝ) ^ L)⁻¹ *
                (∑ j : Fin L, (1 / 4 : ℝ) ^ j.val * v₁ ((σ^[j.val]) x)) * v₂ x =
              ∑ j : Fin L, (1 - (1 / 4 : ℝ) ^ L)⁻¹ *
                ((1 / 4 : ℝ) ^ j.val * (v₁ ((σ^[j.val]) x) * v₂ x)) := fun x => by
            rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by
            rw [Finset.mul_sum, Finset.mul_sum]
    _ = (1 - (1 / 4 : ℝ) ^ L)⁻¹ * ∑ j : Fin L, (1 / 4 : ℝ) ^ j.val *
          ∑ x : α, v₁ x * v₂ (((fun z => (σ^[L - 1]) z)^[j.val]) x) := by
          congr 1
          refine Finset.sum_congr rfl fun j _ => by
            rw [perm_iter_inv_adjoint σ hL hcyc j.val v₁ v₂]
    _ = ∑ x : α, v₁ x * ((1 - (1 / 4 : ℝ) ^ L)⁻¹ *
          ∑ j : Fin L, (1 / 4 : ℝ) ^ j.val * v₂ (((fun z => (σ^[L - 1]) z)^[j.val]) x)) := by
          have hterm : ∀ x : α, v₁ x * ((1 - (1 / 4 : ℝ) ^ L)⁻¹ *
                ∑ j : Fin L, (1 / 4 : ℝ) ^ j.val * v₂ (((fun z => (σ^[L - 1]) z)^[j.val]) x)) =
              ∑ j : Fin L, (1 - (1 / 4 : ℝ) ^ L)⁻¹ *
                ((1 / 4 : ℝ) ^ j.val * (v₁ x * v₂ (((fun z => (σ^[L - 1]) z)^[j.val]) x))) := fun x => by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          symm
          rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by
            rw [Finset.mul_sum, Finset.mul_sum]

/-- Exact Poisson-kernel operator identity `[CU1]`:
`(K_3^{Syr})^* (K_3^{Syr} f) = (I - 1/4 S_m)⁻¹ f + (I - 1/4 S_m⁻¹)⁻¹ f - f` AND
`‖K_3^{Syr} f‖_2^2 = (15/16) ‖(I - 1/4 S_m)⁻¹ f‖_2^2 = ⟨f, (I - 1/4 S)⁻¹ f + (I - 1/4 S⁻¹)⁻¹ f - f⟩`! -/
theorem wall1_syr3_poisson_kernel_identity (m : ℕ) (f : ZMod (3 ^ m) → ℝ) :
    syr3Adj (aSyrStep 3 m f) =
      (fun x => resolventSyrShift m f x + resolventSyrShiftInv m f x - f x) ∧
    normSqSyr3 (m + 1) (aSyrStep 3 m f) =
      (15 / 16 : ℝ) * normSqSyr3 m (resolventSyrShift m f) ∧
    normSqSyr3 (m + 1) (aSyrStep 3 m f) =
      innerSyr3 m f (fun x => resolventSyrShift m f x + resolventSyrShiftInv m f x - f x) := by
  have hL : 1 ≤ 3 ^ m := Nat.pow_pos (by decide)
  have hcard1 : ((Fintype.card (ZMod (3 ^ (m + 1))) : ℝ)⁻¹) = ((3 ^ (m + 1) : ℕ) : ℝ)⁻¹ := by
    simp [ZMod.card]
  have hcard0 : ((Fintype.card (ZMod (3 ^ m)) : ℝ)⁻¹) = ((3 ^ m : ℕ) : ℝ)⁻¹ := by
    simp [ZMod.card]
  have hb_u : ∀ f₁ f₂ : ZMod (3 ^ m) → ℝ,
      innerSyr3 (m + 1) (aBranch 3 m f₁) (aSyrStep 3 m f₂) =
        (15 / 16 : ℝ) * innerSyr3 m f₁ (resolventSyrShift m f₂) := by
    intro f₁ f₂
    rw [aSyrStep_three_eq_quarterResolvent m f₂]
    unfold innerSyr3 aHaarAvg resolventSyrShift quarterResolvent
    have hswap : (∑ y : ZMod (3 ^ (m + 1)), aBranch 3 m f₁ y *
          ((1 - (1 / 4 : ℝ) ^ 3 ^ m)⁻¹ *
            ∑ j : Fin (3 ^ m), (1 / 4 : ℝ) ^ j.val *
              aBranch 3 m f₂ (((fun w : ZMod (3 ^ (m + 1)) => 4 * w)^[j.val]) y))) =
        (1 - (1 / 4 : ℝ) ^ 3 ^ m)⁻¹ * ∑ j : Fin (3 ^ m), (1 / 4 : ℝ) ^ j.val *
          ∑ y : ZMod (3 ^ (m + 1)), aBranch 3 m f₁ y *
            aBranch 3 m f₂ (((fun w : ZMod (3 ^ (m + 1)) => 4 * w)^[j.val]) y) := by
      have hterm : ∀ y, aBranch 3 m f₁ y * ((1 - (1 / 4 : ℝ) ^ 3 ^ m)⁻¹ *
            ∑ j : Fin (3 ^ m), (1 / 4 : ℝ) ^ j.val *
              aBranch 3 m f₂ (((fun w => 4 * w)^[j.val]) y)) =
          ∑ j : Fin (3 ^ m), (1 - (1 / 4 : ℝ) ^ 3 ^ m)⁻¹ * ((1 / 4 : ℝ) ^ j.val *
            (aBranch 3 m f₁ y * aBranch 3 m f₂ (((fun w => 4 * w)^[j.val]) y))) := fun y => by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [Finset.sum_congr rfl (fun y _ => hterm y), Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by
        rw [Finset.mul_sum, Finset.mul_sum]
    have hov : ∀ j : Fin (3 ^ m),
        ((3 ^ (m + 1) : ℕ) : ℝ)⁻¹ * ∑ y : ZMod (3 ^ (m + 1)), aBranch 3 m f₁ y *
            aBranch 3 m f₂ (((fun w : ZMod (3 ^ (m + 1)) => 4 * w)^[j.val]) y) =
          (15 / 16 : ℝ) * (((3 ^ m : ℕ) : ℝ)⁻¹ *
            ∑ x : ZMod (3 ^ m), f₁ x * f₂ (((syrShift m)^[j.val]) x)) := fun j =>
      syr3_branch_shift_overlap m j.val f₁ f₂
    have hmul_c : ((3 ^ (m + 1) : ℕ) : ℝ)⁻¹ * ∑ y : ZMod (3 ^ (m + 1)), aBranch 3 m f₁ y *
          ((1 - (1 / 4 : ℝ) ^ 3 ^ m)⁻¹ *
            ∑ j : Fin (3 ^ m), (1 / 4 : ℝ) ^ j.val *
              aBranch 3 m f₂ (((fun w : ZMod (3 ^ (m + 1)) => 4 * w)^[j.val]) y)) =
        (1 - (1 / 4 : ℝ) ^ 3 ^ m)⁻¹ * ∑ j : Fin (3 ^ m), (1 / 4 : ℝ) ^ j.val *
          (((3 ^ (m + 1) : ℕ) : ℝ)⁻¹ * ∑ y : ZMod (3 ^ (m + 1)), aBranch 3 m f₁ y *
            aBranch 3 m f₂ (((fun w : ZMod (3 ^ (m + 1)) => 4 * w)^[j.val]) y)) := by
      rw [hswap, mul_left_comm ((3 ^ (m + 1) : ℕ) : ℝ)⁻¹]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hmul_c]
    have hov_sum : (∑ j : Fin (3 ^ m), (1 / 4 : ℝ) ^ j.val *
          (((3 ^ (m + 1) : ℕ) : ℝ)⁻¹ * ∑ y : ZMod (3 ^ (m + 1)), aBranch 3 m f₁ y *
            aBranch 3 m f₂ (((fun w : ZMod (3 ^ (m + 1)) => 4 * w)^[j.val]) y))) =
        (15 / 16 : ℝ) * ∑ j : Fin (3 ^ m), (1 / 4 : ℝ) ^ j.val *
          (((3 ^ m : ℕ) : ℝ)⁻¹ * ∑ x : ZMod (3 ^ m), f₁ x * f₂ (((syrShift m)^[j.val]) x)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [hov j]; ring
    have hrhs : ((3 ^ m : ℕ) : ℝ)⁻¹ * ∑ x : ZMod (3 ^ m), f₁ x *
          ((1 - (1 / 4 : ℝ) ^ 3 ^ m)⁻¹ *
            ∑ j : Fin (3 ^ m), (1 / 4 : ℝ) ^ j.val * f₂ (((syrShift m)^[j.val]) x)) =
        (1 - (1 / 4 : ℝ) ^ 3 ^ m)⁻¹ * ∑ j : Fin (3 ^ m), (1 / 4 : ℝ) ^ j.val *
          (((3 ^ m : ℕ) : ℝ)⁻¹ * ∑ x : ZMod (3 ^ m), f₁ x * f₂ (((syrShift m)^[j.val]) x)) := by
      have hterm : ∀ x, f₁ x * ((1 - (1 / 4 : ℝ) ^ 3 ^ m)⁻¹ *
            ∑ j : Fin (3 ^ m), (1 / 4 : ℝ) ^ j.val * f₂ (((syrShift m)^[j.val]) x)) =
          ∑ j : Fin (3 ^ m), (1 - (1 / 4 : ℝ) ^ 3 ^ m)⁻¹ * ((1 / 4 : ℝ) ^ j.val *
            (f₁ x * f₂ (((syrShift m)^[j.val]) x))) := fun x => by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_comm]
      have hpull : ∀ j : Fin (3 ^ m),
          ((3 ^ m : ℕ) : ℝ)⁻¹ * ∑ x : ZMod (3 ^ m),
              (1 - (1 / 4 : ℝ) ^ 3 ^ m)⁻¹ * ((1 / 4 : ℝ) ^ j.val * (f₁ x * f₂ (((syrShift m)^[j.val]) x))) =
            (1 - (1 / 4 : ℝ) ^ 3 ^ m)⁻¹ * ((1 / 4 : ℝ) ^ j.val *
              (((3 ^ m : ℕ) : ℝ)⁻¹ * ∑ x : ZMod (3 ^ m), f₁ x * f₂ (((syrShift m)^[j.val]) x))) := fun j => by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        ring
      rw [Finset.mul_sum]
      calc ∑ j : Fin (3 ^ m), ((3 ^ m : ℕ) : ℝ)⁻¹ * ∑ x : ZMod (3 ^ m),
              (1 - (1 / 4 : ℝ) ^ 3 ^ m)⁻¹ * ((1 / 4 : ℝ) ^ j.val * (f₁ x * f₂ (((syrShift m)^[j.val]) x)))
          = ∑ j : Fin (3 ^ m), (1 - (1 / 4 : ℝ) ^ 3 ^ m)⁻¹ * ((1 / 4 : ℝ) ^ j.val *
              (((3 ^ m : ℕ) : ℝ)⁻¹ * ∑ x : ZMod (3 ^ m), f₁ x * f₂ (((syrShift m)^[j.val]) x))) :=
            Finset.sum_congr rfl fun j _ => hpull j
        _ = (1 - (1 / 4 : ℝ) ^ 3 ^ m)⁻¹ * ∑ j : Fin (3 ^ m), (1 / 4 : ℝ) ^ j.val *
              (((3 ^ m : ℕ) : ℝ)⁻¹ * ∑ x : ZMod (3 ^ m), f₁ x * f₂ (((syrShift m)^[j.val]) x)) := by
            rw [Finset.mul_sum]
    rw [hov_sum, hrhs]; ring
  have hu_b : ∀ f₁ f₂ : ZMod (3 ^ m) → ℝ,
      innerSyr3 (m + 1) (aSyrStep 3 m f₁) (aBranch 3 m f₂) =
        (15 / 16 : ℝ) * innerSyr3 m f₁ (resolventSyrShiftInv m f₂) := by
    intro f₁ f₂
    rw [innerSyr3_comm, hb_u f₂ f₁]
    congr 1
    unfold innerSyr3 aHaarAvg resolventSyrShift resolventSyrShiftInv
    congr 1
    dsimp only
    have hsw : (∑ y : ZMod (3 ^ m), f₂ y * quarterResolvent (syrShift m) (3 ^ m) f₁ y) =
        ∑ y : ZMod (3 ^ m), quarterResolvent (syrShift m) (3 ^ m) f₁ y * f₂ y :=
      Finset.sum_congr rfl fun y _ => mul_comm _ _
    rw [hsw]
    exact quarterResolvent_inner_comm (syrShift m) hL (syrShift_pow_order m) f₁ f₂
  have hinner_eq : ∀ f₁ f₂ : ZMod (3 ^ m) → ℝ,
      innerSyr3 (m + 1) (aSyrStep 3 m f₁) (aSyrStep 3 m f₂) =
        innerSyr3 m f₁ (fun x => resolventSyrShift m f₂ x + resolventSyrShiftInv m f₂ x - f₂ x) := by
    intro f₁ f₂
    have hbil := quarterResolvent_bilinear (fun y : ZMod (3 ^ (m + 1)) => 4 * y)
      hL (mul4ZMod_pow_order m) (aBranch 3 m f₁) (aBranch 3 m f₂)
    dsimp only at hbil
    rw [← aSyrStep_three_eq_quarterResolvent m f₁, ← aSyrStep_three_eq_quarterResolvent m f₂] at hbil
    have havg : ∀ g : ZMod (3 ^ (m + 1)) → ℝ,
        ((Fintype.card (ZMod (3 ^ (m + 1))) : ℝ)⁻¹ * ∑ y, g y) =
          aHaarAvg 3 (m + 1) g := fun g => by rw [hcard1]; rfl
    simp_rw [havg] at hbil
    change (15 / 16 : ℝ) * innerSyr3 (m + 1) (aSyrStep 3 m f₁) (aSyrStep 3 m f₂) =
        innerSyr3 (m + 1) (aBranch 3 m f₁) (aSyrStep 3 m f₂) +
          innerSyr3 (m + 1) (aSyrStep 3 m f₁) (aBranch 3 m f₂) -
          innerSyr3 (m + 1) (aBranch 3 m f₁) (aBranch 3 m f₂) at hbil
    rw [hb_u f₁ f₂, hu_b f₁ f₂, syr3_branch_isometry m f₁ f₂] at hbil
    have hsum_lin : innerSyr3 m f₁ (resolventSyrShift m f₂) +
          innerSyr3 m f₁ (resolventSyrShiftInv m f₂) - innerSyr3 m f₁ f₂ =
        innerSyr3 m f₁ (fun x => resolventSyrShift m f₂ x + resolventSyrShiftInv m f₂ x - f₂ x) := by
      unfold innerSyr3 aHaarAvg
      simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      ring
    linarith
  have hadj : syr3Adj (aSyrStep 3 m f) =
      fun x => resolventSyrShift m f x + resolventSyrShiftInv m f x - f x := by
    symm
    exact syr3Adj_unique fun f₁ => hinner_eq f₁ f
  have hnorm_res : normSqSyr3 (m + 1) (aSyrStep 3 m f) =
      (15 / 16 : ℝ) * normSqSyr3 m (resolventSyrShift m f) := by
    have hself := hinner_eq f f
    have h1 : innerSyr3 m f (resolventSyrShiftInv m f) = innerSyr3 m f (resolventSyrShift m f) := by
      unfold innerSyr3 aHaarAvg resolventSyrShift resolventSyrShiftInv
      congr 1
      rw [← quarterResolvent_inner_comm (syrShift m) hL (syrShift_pow_order m) f f]
      refine Finset.sum_congr rfl fun x _ => mul_comm _ _
    have hres_syr := (quarterResolvent_energy_and_sandwich (syrShift m) hL (syrShift_pow_order m) f).1
    dsimp only at hres_syr
    rw [hcard0] at hres_syr
    simp_rw [sq] at hres_syr
    change (15 / 16 : ℝ) * normSqSyr3 m (resolventSyrShift m f) =
        2 * innerSyr3 m f (resolventSyrShift m f) - normSqSyr3 m f at hres_syr
    have h2 : innerSyr3 m f (fun x => resolventSyrShift m f x + resolventSyrShiftInv m f x - f x) =
        2 * innerSyr3 m f (resolventSyrShift m f) - normSqSyr3 m f := by
      unfold normSqSyr3 innerSyr3 aHaarAvg at h1 ⊢
      have hl : (∑ x, f x * (resolventSyrShift m f x + resolventSyrShiftInv m f x - f x)) =
          (∑ x, f x * resolventSyrShift m f x) +
            (∑ x, f x * resolventSyrShiftInv m f x) - ∑ x, f x * f x := by
        simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h1sum : ∑ x, f x * resolventSyrShiftInv m f x = ∑ x, f x * resolventSyrShift m f x := by
        have hpos : ((3 ^ m : ℕ) : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide)))
        exact mul_left_cancel₀ hpos h1
      rw [hl, h1sum]; ring
    change innerSyr3 (m + 1) (aSyrStep 3 m f) (aSyrStep 3 m f) = _
    rw [hself, h2, hres_syr]
  exact ⟨hadj, hnorm_res, hinner_eq f f⟩

/-- **Exact Two-Sided `L^2(ℤ_3)` Isometry Sandwich for `K_3^{Syr}`** (`[CU1]`):
`√(3/5) ‖f‖_2 ≤ ‖K_3^{Syr} f‖_2 ≤ √(5/3) ‖f‖_2` for EVERY `m : ℕ` and EVERY `f : ZMod (3^m) → ℝ`,
with upper bound `√(5/3)` saturated on `h_1^{Syr} = (0, 1, 2)`! -/
theorem wall1_syr3_isometry_sandwich (m : ℕ) (f : ZMod (3 ^ m) → ℝ) :
    (3 / 5 : ℝ) * normSqSyr3 m f ≤ normSqSyr3 (m + 1) (aSyrStep 3 m f) ∧
    normSqSyr3 (m + 1) (aSyrStep 3 m f) ≤ (5 / 3 : ℝ) * normSqSyr3 m f ∧
    Real.sqrt (3 / 5) * normSyr3 m f ≤ normSyr3 (m + 1) (aSyrStep 3 m f) ∧
    normSyr3 (m + 1) (aSyrStep 3 m f) ≤ Real.sqrt (5 / 3) * normSyr3 m f := by
  have hL : 1 ≤ 3 ^ m := Nat.pow_pos (by decide)
  have hcard0 : ((Fintype.card (ZMod (3 ^ m)) : ℝ)⁻¹) = ((3 ^ m : ℕ) : ℝ)⁻¹ := by
    simp [ZMod.card]
  have hs := quarterResolvent_energy_and_sandwich (syrShift m) hL (syrShift_pow_order m) f
  dsimp only at hs
  rw [hcard0] at hs
  simp_rw [sq] at hs
  change _ ∧ (16 / 25 : ℝ) * normSqSyr3 m f ≤ normSqSyr3 m (resolventSyrShift m f) ∧
      normSqSyr3 m (resolventSyrShift m f) ≤ (16 / 9 : ℝ) * normSqSyr3 m f at hs
  have hnorm := (wall1_syr3_poisson_kernel_identity m f).2.1
  have hlo : (3 / 5 : ℝ) * normSqSyr3 m f ≤ normSqSyr3 (m + 1) (aSyrStep 3 m f) := by
    rw [hnorm]; linarith [hs.2.1]
  have hhi : normSqSyr3 (m + 1) (aSyrStep 3 m f) ≤ (5 / 3 : ℝ) * normSqSyr3 m f := by
    rw [hnorm]; linarith [hs.2.2]
  have hloR : Real.sqrt (3 / 5) * normSyr3 m f ≤ normSyr3 (m + 1) (aSyrStep 3 m f) := by
    unfold normSyr3
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hlo
  have hhiR : normSyr3 (m + 1) (aSyrStep 3 m f) ≤ Real.sqrt (5 / 3) * normSyr3 m f := by
    unfold normSyr3
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hhi
  exact ⟨hlo, hhi, hloR, hhiR⟩

/-- Saturation of `√(5/3)` for `K_3^{Syr}`: `‖h_1^{Syr}‖_2^2 = 5 / 3` (`h_1^{Syr} = (0, 1, 2)`). -/
theorem wall1_syr3_norm_saturation :
    hsSyr 1 0 = 0 ∧ hsSyr 1 1 = 1 ∧ hsSyr 1 2 = 2 ∧
    secondMomentSyr 1 = 5 / 3 := by
  have h0 : aSyrStep 3 0 (fun _ => (1 : ℝ)) = hsSyr 1 := rfl
  have hval : ∀ y : ZMod (3 ^ 1),
      hsSyr 1 y = (if y.val % 3 = 1 then (3 / 4 : ℝ) else if y.val % 3 = 2 then (3 / 2 : ℝ) else 0) +
        (1 / 4 : ℝ) * hsSyr 1 (4 * y) := by
    intro y
    have hfeq := aSyrStep_three_feq 0 (fun _ => (1 : ℝ)) y
    rw [aBranch_three_explicit] at hfeq
    change hsSyr 1 y = (1 / 4 : ℝ) * hsSyr 1 (4 * y) +
      (if y.val % 3 = 2 then (3 / 2 : ℝ) * 1 else if y.val % 3 = 1 then (3 / 4 : ℝ) * 1 else 0) at hfeq
    split_ifs at hfeq ⊢ <;> linarith
  have h40 : (4 : ZMod (3 ^ 1)) * 0 = 0 := by decide
  have h41 : (4 : ZMod (3 ^ 1)) * 1 = 1 := by decide
  have h42 : (4 : ZMod (3 ^ 1)) * 2 = 2 := by decide
  have hs0 : hsSyr 1 0 = 0 := by
    have h := hval 0; rw [h40] at h
    have hm : (0 : ZMod (3 ^ 1)).val % 3 = 0 := by decide
    simp only [hm, show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide, ↓reduceIte, zero_add] at h
    linarith
  have hs1 : hsSyr 1 1 = 1 := by
    have h := hval 1; rw [h41] at h
    have hm : (1 : ZMod (3 ^ 1)).val % 3 = 1 := by decide
    simp only [hm, ↓reduceIte] at h
    linarith
  have hs2 : hsSyr 1 2 = 2 := by
    have h := hval 2; rw [h42] at h
    have hm : (2 : ZMod (3 ^ 1)).val % 3 = 2 := by decide
    simp only [hm, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at h
    linarith
  have hmom : secondMomentSyr 1 = 5 / 3 := by
    unfold secondMomentSyr normSqSyr3 innerSyr3 aHaarAvg
    have hsum : ∑ x : ZMod (3 ^ 1), hsSyr 1 x * hsSyr 1 x =
        hsSyr 1 0 * hsSyr 1 0 + hsSyr 1 1 * hsSyr 1 1 + hsSyr 1 2 * hsSyr 1 2 := by
      have h3 : (Finset.univ : Finset (ZMod (3 ^ 1))) = {0, 1, 2} := by decide
      rw [h3, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      ring
    rw [hsum, hs0, hs1, hs2]
    norm_num
  exact ⟨hs0, hs1, hs2, hmom⟩

/-! ### `K_2^* K_2` Unitary Expansion (`B^* B = (15/16) I`, `U_k / V_k / W_k`, `9/7`) &
Exact Two-Sided `[√(5/7), 3 / √7]` Isometry Sandwich (`[CT1]`, `[CU1]`, `[CV2]`) -/

/-- Exact `B^* B = (15/16) I` branch isometry for `k2Branch` (`[CT1]`, `[CU1]`). -/
theorem k2_branch_isometry (m : ℕ) (f₁ f₂ : Fin (3 ^ m) → ℝ) :
    innerFin (m + 1) (k2Branch f₁) (k2Branch f₂) = (15 / 16 : ℝ) * innerFin m f₁ f₂ := by
  let e3 : Fin (3 ^ m) × Fin 3 ≃ Fin (3 ^ (m + 1)) :=
    { toFun := fun qr => ⟨3 * qr.1.val + qr.2.val, by
        have h1 := qr.1.isLt; have h2 := qr.2.isLt; rw [pow_succ']; nlinarith⟩
      invFun := fun y => (⟨y.val / 3, by
        have hy : y.val < 3 * 3 ^ m := by rw [← pow_succ']; exact y.isLt
        exact Nat.div_lt_of_lt_mul hy⟩, ⟨y.val % 3, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun ⟨q, r⟩ => by
        apply Prod.ext <;> apply Fin.ext
        · change (3 * q.val + r.val) / 3 = q.val
          rw [Nat.mul_add_div (by decide : 0 < 3), Nat.div_eq_of_lt r.isLt, add_zero]
        · change (3 * q.val + r.val) % 3 = r.val
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      right_inv := fun y => by apply Fin.ext; exact Nat.div_add_mod y.val 3 }
  unfold innerFin taoHaarAvg
  rw [← Equiv.sum_comp e3, Fintype.sum_prod_type]
  have hinner : ∀ q : Fin (3 ^ m),
      (∑ r : Fin 3, k2Branch f₁ (e3 (q, r)) * k2Branch f₂ (e3 (q, r))) =
        (9 / 16 : ℝ) * (f₁ ⟨(4 * q.val) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ *
          f₂ ⟨(4 * q.val) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) +
        (9 / 4 : ℝ) * (f₁ ⟨(2 * q.val + 1) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ *
          f₂ ⟨(2 * q.val + 1) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) := by
    intro q
    rw [Fin.sum_univ_three]
    have hm0 : (3 * q.val + 0) % 3 = 0 := by omega
    have hm1 : (3 * q.val + 1) % 3 = 1 := by omega
    have hm2 : (3 * q.val + 2) % 3 = 2 := by omega
    have hd0 : (3 * q.val + 0) / 3 = q.val := by omega
    have hd2 : (3 * q.val + 2) / 3 = q.val := by omega
    have h0 : ∀ f : Fin (3 ^ m) → ℝ, k2Branch f (e3 (q, 0)) =
        (3 / 4 : ℝ) * f ⟨(4 * q.val) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := fun f => by
      dsimp only [e3, k2Branch, Equiv.coe_fn_mk, Fin.val_zero]
      simp only [hm0, hd0, ↓reduceIte]
    have h1 : ∀ f : Fin (3 ^ m) → ℝ, k2Branch f (e3 (q, 1)) = 0 := fun f => by
      dsimp only [e3, k2Branch, Equiv.coe_fn_mk, Fin.val_one]
      simp only [hm1, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]
    have h2 : ∀ f : Fin (3 ^ m) → ℝ, k2Branch f (e3 (q, 2)) =
        (3 / 2 : ℝ) * f ⟨(2 * q.val + 1) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := fun f => by
      dsimp only [e3, k2Branch, Equiv.coe_fn_mk, Fin.val_two]
      simp only [hm2, hd2, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]
    rw [h0 f₁, h0 f₂, h1 f₁, h1 f₂, h2 f₁, h2 f₂]
    ring
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hbij4 : Function.Bijective (fun q : Fin (3 ^ m) =>
      (⟨(4 * q.val + 0) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ m))) :=
    affine_mul_add_bijective (a := 4) (b := 0) (by decide)
  have hbij2 : Function.Bijective (fun q : Fin (3 ^ m) =>
      (⟨(2 * q.val + 1) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ m))) :=
    affine_mul_add_bijective (a := 2) (b := 1) (by decide)
  have hsum4 : ∑ q : Fin (3 ^ m),
        f₁ ⟨(4 * q.val) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ *
          f₂ ⟨(4 * q.val) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ =
      ∑ x : Fin (3 ^ m), f₁ x * f₂ x :=
    Fintype.sum_bijective _ hbij4 _ _ (fun _ => rfl)
  have hsum2 : ∑ q : Fin (3 ^ m),
        f₁ ⟨(2 * q.val + 1) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ *
          f₂ ⟨(2 * q.val + 1) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ =
      ∑ x : Fin (3 ^ m), f₁ x * f₂ x :=
    Fintype.sum_bijective _ hbij2 _ _ (fun _ => rfl)
  rw [hsum4, hsum2]
  have hpowR : ((3 ^ (m + 1) : ℕ) : ℝ) = 3 * ((3 ^ m : ℕ) : ℝ) := by
    rw [pow_succ']; push_cast; ring
  rw [hpowR]
  have h3m : ((3 ^ m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))
  field_simp [h3m]
  ring

/-- `3 ∣ 4^k - 1` and exact iterate formula for `(T4Map (m + 1))^[k]`. -/
theorem T4Map_iter_formula (m k : ℕ) (y : Fin (3 ^ (m + 1))) :
    (((T4Map (m + 1))^[k]) y).val = (4 ^ k * y.val + 2 * ((4 ^ k - 1) / 3)) % 3 ^ (m + 1) := by
  have h3dvd : ∀ j : ℕ, 3 ∣ 4 ^ j - 1 := fun j => by
    induction j with
    | zero => decide
    | succ j ih =>
      have h1 : 1 ≤ 4 ^ j := Nat.one_le_pow _ _ (by decide)
      have h2 : 4 ^ (j + 1) - 1 = 4 * (4 ^ j - 1) + 3 := by rw [pow_succ']; omega
      rw [h2]; exact dvd_add (dvd_mul_of_dvd_right ih 4) (dvd_refl 3)
  have hc_step : ∀ j : ℕ, (4 ^ (j + 1) - 1) / 3 = 4 * ((4 ^ j - 1) / 3) + 1 := fun j => by
    have h1 : 1 ≤ 4 ^ j := Nat.one_le_pow _ _ (by decide)
    have hj : 3 * ((4 ^ j - 1) / 3) = 4 ^ j - 1 := Nat.mul_div_cancel' (h3dvd j)
    have h4 : 4 ^ (j + 1) - 1 = 3 * (4 * ((4 ^ j - 1) / 3) + 1) := by rw [pow_succ']; omega
    rw [h4, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  induction k with
  | zero =>
    simp [Nat.mod_eq_of_lt y.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change (4 * (((T4Map (m + 1))^[k]) y).val + 2) % 3 ^ (m + 1) = _
    rw [ih, hc_step]
    have hmod : (4 * ((4 ^ k * y.val + 2 * ((4 ^ k - 1) / 3)) % 3 ^ (m + 1)) + 2) % 3 ^ (m + 1) =
        (4 * (4 ^ k * y.val + 2 * ((4 ^ k - 1) / 3)) + 2) % 3 ^ (m + 1) :=
      ((Nat.mod_modEq _ (3 ^ (m + 1))).mul_left 4).add_right 2
    rw [hmod]
    congr 1
    have hp : 4 ^ (k + 1) = 4 * 4 ^ k := pow_succ' 4 k
    rw [hp]; ring

theorem T4Map_pow_order (m : ℕ) (y : Fin (3 ^ (m + 1))) :
    (((T4Map (m + 1))^[3 ^ (m + 1)]) y) = y := by
  apply Fin.ext
  rw [T4Map_iter_formula]
  have hdvd : 3 ^ (m + 2) ∣ 4 ^ (3 ^ (m + 1)) - 1 :=
    three_pow_succ_dvd_four_pow_three_pow_sub_one (m + 1)
  have h1 : 1 ≤ 4 ^ (3 ^ (m + 1)) := Nat.one_le_pow _ _ (by decide)
  obtain ⟨t, ht⟩ := hdvd
  have h4eq : 4 ^ (3 ^ (m + 1)) = 3 ^ (m + 2) * t + 1 := by omega
  have hc : (4 ^ (3 ^ (m + 1)) - 1) / 3 = 3 ^ (m + 1) * t := by
    rw [ht, pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  have h3d : 3 ^ (m + 2) = 3 ^ (m + 1) * 3 := pow_succ 3 (m + 1)
  have htot : 4 ^ (3 ^ (m + 1)) * y.val + 2 * ((4 ^ (3 ^ (m + 1)) - 1) / 3) =
      3 ^ (m + 1) * (3 * t * y.val + 2 * t) + y.val := by
    rw [hc, h4eq, h3d]; ring
  rw [htot, Nat.mul_add_mod, Nat.mod_eq_of_lt y.isLt]

theorem taoK2Step_eq_quarterResolvent (m : ℕ) (f : Fin (3 ^ m) → ℝ) :
    taoK2Step f = quarterResolvent (T4Map (m + 1)) (3 ^ (m + 1)) (k2Branch f) :=
  quarterResolvent_unique _ (Nat.pow_pos (by decide)) (T4Map_pow_order m)
    fun y => (by linarith [taoK2Step_eq_quarter_T4_add_k2Branch f y])

private theorem mod_nine_pow4 (j : ℕ) : 9 ∣ 4 ^ (3 * j) - 1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    have h1 : 1 ≤ 4 ^ (3 * j) := Nat.one_le_pow _ _ (by decide)
    have h2 : 4 ^ (3 * (j + 1)) = 64 * 4 ^ (3 * j) := by
      rw [mul_add, pow_add, mul_one, mul_comm]; norm_num
    obtain ⟨t, ht⟩ := ih
    refine ⟨64 * t + 7, ?_⟩
    omega

/-- Unitary `U_k, V_k, W_k` affine shifts appearing in `K_2^* K_2` (`[CU1]`). -/
def k2ShiftU1 (k m : ℕ) (x : Fin (3 ^ m)) : Fin (3 ^ m) :=
  ⟨(2 ^ (2 * k - 1) * x.val + (4 ^ (k + 1) - 7) / 9) % 3 ^ m,
    Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

def k2ShiftU2 (k m : ℕ) (x : Fin (3 ^ m)) : Fin (3 ^ m) :=
  ⟨(2 ^ (2 * k + 1) * x.val + (14 * 4 ^ k - 8) / 9) % 3 ^ m,
    Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

def k2ShiftV (k m : ℕ) (x : Fin (3 ^ m)) : Fin (3 ^ m) :=
  ⟨(4 ^ k * x.val + 7 * ((4 ^ k - 1) / 9)) % 3 ^ m,
    Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

def k2ShiftW (k m : ℕ) (x : Fin (3 ^ m)) : Fin (3 ^ m) :=
  ⟨(4 ^ k * x.val + 8 * ((4 ^ k - 1) / 9)) % 3 ^ m,
    Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

theorem k2ShiftU1_bijective (k m : ℕ) : Function.Bijective (k2ShiftU1 k m) :=
  affine_mul_add_bijective (Nat.Coprime.pow_left _ (by decide))

theorem k2ShiftU2_bijective (k m : ℕ) : Function.Bijective (k2ShiftU2 k m) :=
  affine_mul_add_bijective (Nat.Coprime.pow_left _ (by decide))

theorem k2ShiftV_bijective (k m : ℕ) : Function.Bijective (k2ShiftV k m) :=
  affine_mul_add_bijective (Nat.Coprime.pow_left _ (by decide))

theorem k2ShiftW_bijective (k m : ℕ) : Function.Bijective (k2ShiftW k m) :=
  affine_mul_add_bijective (Nat.Coprime.pow_left _ (by decide))

/-- Exact `B^* T_4^k B` unitary decomposition (`[CU1]`):
- `k % 3 = 1`: `(3/8) ⟨f₁, f₂ ∘ U_k⟩`
- `k % 3 = 2`: `(3/8) ⟨f₁, f₂ ∘ U_k⟩`
- `k % 3 = 0`: `(3/4) ⟨f₁, f₂ ∘ V_k⟩ + (3/16) ⟨f₁, f₂ ∘ W_k⟩`! -/
theorem k2_branch_shift_overlap (m k : ℕ) (f₁ f₂ : Fin (3 ^ m) → ℝ) :
    innerFin (m + 1) (k2Branch f₁) (fun y => k2Branch f₂ (((T4Map (m + 1))^[k]) y)) =
      if k % 3 = 0 then
        (3 / 4 : ℝ) * innerFin m f₁ (fun x => f₂ (k2ShiftV k m x)) +
          (3 / 16 : ℝ) * innerFin m f₁ (fun x => f₂ (k2ShiftW k m x))
      else if k % 3 = 1 then
        (3 / 8 : ℝ) * innerFin m f₁ (fun x => f₂ (k2ShiftU1 k m x))
      else
        (3 / 8 : ℝ) * innerFin m f₁ (fun x => f₂ (k2ShiftU2 k m x)) := by
  let e3 : Fin (3 ^ m) × Fin 3 ≃ Fin (3 ^ (m + 1)) :=
    { toFun := fun qr => ⟨3 * qr.1.val + qr.2.val, by
        have h1 := qr.1.isLt; have h2 := qr.2.isLt; rw [pow_succ']; nlinarith⟩
      invFun := fun y => (⟨y.val / 3, by
        have hy : y.val < 3 * 3 ^ m := by rw [← pow_succ']; exact y.isLt
        exact Nat.div_lt_of_lt_mul hy⟩, ⟨y.val % 3, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun ⟨q, r⟩ => by
        apply Prod.ext <;> apply Fin.ext
        · change (3 * q.val + r.val) / 3 = q.val
          rw [Nat.mul_add_div (by decide : 0 < 3), Nat.div_eq_of_lt r.isLt, add_zero]
        · change (3 * q.val + r.val) % 3 = r.val
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      right_inv := fun y => by apply Fin.ext; exact Nat.div_add_mod y.val 3 }
  have h3dvd_all : ∀ j : ℕ, 3 ∣ 4 ^ j - 1 := fun j => by
    induction j with
    | zero => decide
    | succ j ih =>
      have hk1 : 1 ≤ 4 ^ j := Nat.one_le_pow _ _ (by decide)
      have h2 : 4 ^ (j + 1) - 1 = 4 * (4 ^ j - 1) + 3 := by rw [pow_succ']; omega
      rw [h2]; exact dvd_add (dvd_mul_of_dvd_right ih 4) (dvd_refl 3)
  have h1_4k : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by decide)
  have h3dvd : 3 ∣ 4 ^ k - 1 := h3dvd_all k
  have hc_eq : 3 * ((4 ^ k - 1) / 3) + 1 = 4 ^ k := by
    have := Nat.mul_div_cancel' h3dvd; omega
  have ht4_div_mod : ∀ (a : ℕ) (y : Fin (3 ^ (m + 1))),
      (((T4Map (m + 1))^[k]) y).val % 3 = (4 ^ k * y.val + 2 * ((4 ^ k - 1) / 3)) % 3 ∧
      (((T4Map (m + 1))^[k]) y).val / 3 % 3 ^ m =
        ((4 ^ k * y.val + 2 * ((4 ^ k - 1) / 3)) / 3) % 3 ^ m := fun a y => by
    rw [T4Map_iter_formula]
    refine ⟨?_, ?_⟩
    · exact Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero m))
    · have hdecomp : (4 ^ k * y.val + 2 * ((4 ^ k - 1) / 3)) =
          3 ^ (m + 1) * ((4 ^ k * y.val + 2 * ((4 ^ k - 1) / 3)) / 3 ^ (m + 1)) +
            (4 ^ k * y.val + 2 * ((4 ^ k - 1) / 3)) % 3 ^ (m + 1) :=
        (Nat.div_add_mod _ _).symm
      have hlt : (4 ^ k * y.val + 2 * ((4 ^ k - 1) / 3)) % 3 ^ (m + 1) < 3 * 3 ^ m := by
        rw [← pow_succ']; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
      have h3eq : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
      have hdiv : (4 ^ k * y.val + 2 * ((4 ^ k - 1) / 3)) / 3 =
          3 ^ m * ((4 ^ k * y.val + 2 * ((4 ^ k - 1) / 3)) / 3 ^ (m + 1)) +
            ((4 ^ k * y.val + 2 * ((4 ^ k - 1) / 3)) % 3 ^ (m + 1)) / 3 := by
        calc (4 ^ k * y.val + 2 * ((4 ^ k - 1) / 3)) / 3
            = (3 * (3 ^ m * ((4 ^ k * y.val + 2 * ((4 ^ k - 1) / 3)) / 3 ^ (m + 1))) +
                (4 ^ k * y.val + 2 * ((4 ^ k - 1) / 3)) % 3 ^ (m + 1)) / 3 := by
                  rw [← mul_assoc, ← h3eq, ← hdecomp]
          _ = 3 ^ m * ((4 ^ k * y.val + 2 * ((4 ^ k - 1) / 3)) / 3 ^ (m + 1)) +
                ((4 ^ k * y.val + 2 * ((4 ^ k - 1) / 3)) % 3 ^ (m + 1)) / 3 :=
                  Nat.mul_add_div (by decide : 0 < 3) _ _
      rw [hdiv, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hlt)]
  have hm0 : ∀ q : Fin (3 ^ m), (3 * q.val + 0) % 3 = 0 := fun q => by omega
  have hm1 : ∀ q : Fin (3 ^ m), (3 * q.val + 1) % 3 = 1 := fun q => by omega
  have hm2 : ∀ q : Fin (3 ^ m), (3 * q.val + 2) % 3 = 2 := fun q => by omega
  have hd0 : ∀ q : Fin (3 ^ m), (3 * q.val + 0) / 3 = q.val := fun q => by omega
  have hd2 : ∀ q : Fin (3 ^ m), (3 * q.val + 2) / 3 = q.val := fun q => by omega
  have hbij4 : Function.Bijective (fun q : Fin (3 ^ m) =>
      (⟨(4 * q.val + 0) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ m))) :=
    affine_mul_add_bijective (a := 4) (b := 0) (by decide)
  have hbij2 : Function.Bijective (fun q : Fin (3 ^ m) =>
      (⟨(2 * q.val + 1) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ m))) :=
    affine_mul_add_bijective (a := 2) (b := 1) (by decide)
  have hpowR : ((3 ^ (m + 1) : ℕ) : ℝ) = 3 * ((3 ^ m : ℕ) : ℝ) := by
    rw [pow_succ']; push_cast; ring
  have h3m : ((3 ^ m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))
  unfold innerFin taoHaarAvg
  rw [← Equiv.sum_comp e3, Fintype.sum_prod_type]
  split_ifs with hk0 hk1
  · obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero hk0
    have h9dvd : 9 ∣ 4 ^ k - 1 := by rw [hj]; exact mod_nine_pow4 j
    obtain ⟨d, hd⟩ := h9dvd
    have hck_div3 : (4 ^ k - 1) / 3 = 3 * d := by rw [hd]; omega
    have hck_div9 : (4 ^ k - 1) / 9 = d := by rw [hd]; omega
    have h4k_eq : 4 ^ k = 9 * d + 1 := by omega
    have hterm : ∀ q : Fin (3 ^ m),
        (∑ r : Fin 3, k2Branch f₁ (e3 (q, r)) *
          k2Branch f₂ (((T4Map (m + 1))^[k]) (e3 (q, r)))) =
          (9 / 16 : ℝ) * (f₁ ⟨(4 * q.val) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ *
            f₂ (k2ShiftW k m ⟨(4 * q.val) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)) +
          (9 / 4 : ℝ) * (f₁ ⟨(2 * q.val + 1) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ *
            f₂ (k2ShiftV k m ⟨(2 * q.val + 1) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)) := by
      intro q
      rw [Fin.sum_univ_three]
      have hb0_l : k2Branch f₁ (e3 (q, 0)) =
          (3 / 4 : ℝ) * f₁ ⟨(4 * q.val) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
        dsimp only [e3, k2Branch, Equiv.coe_fn_mk, Fin.val_zero]; simp only [hm0, hd0, ↓reduceIte]
      have hb1_l : k2Branch f₁ (e3 (q, 1)) = 0 := by
        dsimp only [e3, k2Branch, Equiv.coe_fn_mk, Fin.val_one]
        simp only [hm1, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]
      have hb2_l : k2Branch f₁ (e3 (q, 2)) =
          (3 / 2 : ℝ) * f₁ ⟨(2 * q.val + 1) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
        dsimp only [e3, k2Branch, Equiv.coe_fn_mk, Fin.val_two]
        simp only [hm2, hd2, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]
      have ht0 := ht4_div_mod 0 (e3 (q, 0))
      have ht0_val : (4 ^ k * (e3 (q, 0)).val + 2 * ((4 ^ k - 1) / 3)) = 3 * (4 ^ k * q.val + 2 * d) := by
        change 4 ^ k * (3 * q.val + 0) + 2 * ((4 ^ k - 1) / 3) = _; rw [hck_div3]; ring
      have hb0_r : k2Branch f₂ (((T4Map (m + 1))^[k]) (e3 (q, 0))) =
          (3 / 4 : ℝ) * f₂ (k2ShiftW k m ⟨(4 * q.val) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) := by
        unfold k2Branch
        have hmod : (((T4Map (m + 1))^[k]) (e3 (q, 0))).val % 3 = 0 := by
          rw [ht0.1, ht0_val, Nat.mul_mod_right]
        simp only [hmod, ↓reduceIte]
        refine congrArg (fun u => (3 / 4 : ℝ) * f₂ u) (Fin.ext ?_)
        change (4 * ((((T4Map (m + 1))^[k]) (e3 (q, 0))).val / 3)) % 3 ^ m =
          (4 ^ k * ((4 * q.val) % 3 ^ m) + 8 * ((4 ^ k - 1) / 9)) % 3 ^ m
        have hdiv : (((T4Map (m + 1))^[k]) (e3 (q, 0))).val / 3 % 3 ^ m = (4 ^ k * q.val + 2 * d) % 3 ^ m := by
          rw [ht0.2, ht0_val, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
        have hmul4 : (4 * ((((T4Map (m + 1))^[k]) (e3 (q, 0))).val / 3)) % 3 ^ m =
            (4 * (4 ^ k * q.val + 2 * d)) % 3 ^ m := by
          exact (Nat.ModEq.mul_left 4 hdiv).trans (Nat.ModEq.refl _)
        rw [hmul4, hck_div9]
        have heq1 : 4 * (4 ^ k * q.val + 2 * d) = 4 ^ k * (4 * q.val) + 8 * d := by ring
        rw [heq1]
        exact (((Nat.mod_modEq (4 * q.val) (3 ^ m)).mul_left (4 ^ k)).add_right (8 * d)).symm
      have ht2 := ht4_div_mod 2 (e3 (q, 2))
      have ht2_val : (4 ^ k * (e3 (q, 2)).val + 2 * ((4 ^ k - 1) / 3)) =
          3 * (4 ^ k * q.val + 8 * d) + 2 := by
        change 4 ^ k * (3 * q.val + 2) + 2 * ((4 ^ k - 1) / 3) = _; rw [hck_div3, h4k_eq]; ring
      have hb2_r : k2Branch f₂ (((T4Map (m + 1))^[k]) (e3 (q, 2))) =
          (3 / 2 : ℝ) * f₂ (k2ShiftV k m ⟨(2 * q.val + 1) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) := by
        unfold k2Branch
        have hmod : (((T4Map (m + 1))^[k]) (e3 (q, 2))).val % 3 = 2 := by
          rw [ht2.1, ht2_val, Nat.mul_add_mod]
        simp only [hmod, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]
        refine congrArg (fun u => (3 / 2 : ℝ) * f₂ u) (Fin.ext ?_)
        change (2 * ((((T4Map (m + 1))^[k]) (e3 (q, 2))).val / 3) + 1) % 3 ^ m =
          (4 ^ k * ((2 * q.val + 1) % 3 ^ m) + 7 * ((4 ^ k - 1) / 9)) % 3 ^ m
        have hdiv : (((T4Map (m + 1))^[k]) (e3 (q, 2))).val / 3 % 3 ^ m = (4 ^ k * q.val + 8 * d) % 3 ^ m := by
          rw [ht2.2, ht2_val, Nat.mul_add_div (by decide : 0 < 3), Nat.div_eq_of_lt (by decide), add_zero]
        have hmul2 : (2 * ((((T4Map (m + 1))^[k]) (e3 (q, 2))).val / 3) + 1) % 3 ^ m =
            (2 * (4 ^ k * q.val + 8 * d) + 1) % 3 ^ m :=
          (Nat.ModEq.mul_left 2 hdiv).add_right 1
        rw [hmul2, hck_div9]
        have heq2 : 2 * (4 ^ k * q.val + 8 * d) + 1 = 4 ^ k * (2 * q.val + 1) + 7 * d := by
          rw [h4k_eq]; ring
        rw [heq2]
        exact (((Nat.mod_modEq (2 * q.val + 1) (3 ^ m)).mul_left (4 ^ k)).add_right (7 * d)).symm
      rw [hb0_l, hb0_r, hb1_l, zero_mul, add_zero, hb2_l, hb2_r]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsW : ∑ q : Fin (3 ^ m), f₁ ⟨(4 * q.val) % 3 ^ m, _⟩ * f₂ (k2ShiftW k m ⟨(4 * q.val) % 3 ^ m, _⟩) =
        ∑ x : Fin (3 ^ m), f₁ x * f₂ (k2ShiftW k m x) := Fintype.sum_bijective _ hbij4 _ _ (fun _ => rfl)
    have hsV : ∑ q : Fin (3 ^ m), f₁ ⟨(2 * q.val + 1) % 3 ^ m, _⟩ * f₂ (k2ShiftV k m ⟨(2 * q.val + 1) % 3 ^ m, _⟩) =
        ∑ x : Fin (3 ^ m), f₁ x * f₂ (k2ShiftV k m x) := Fintype.sum_bijective _ hbij2 _ _ (fun _ => rfl)
    rw [hsW, hsV, hpowR]
    field_simp [h3m]
    ring
  · have hkj : k = 3 * (k / 3) + 1 := by omega
    have hk_ge1 : 1 ≤ k := by omega
    have h9dvd : 9 ∣ 4 ^ (3 * (k / 3)) - 1 := mod_nine_pow4 (k / 3)
    obtain ⟨d, hd⟩ := h9dvd
    have h1_4j : 1 ≤ 4 ^ (3 * (k / 3)) := Nat.one_le_pow _ _ (by decide)
    have h4k_eq : 4 ^ k = 36 * d + 4 := by
      rw [hkj, pow_add, pow_one]; omega
    have hck_eq : (4 ^ k - 1) / 3 = 12 * d + 1 := by rw [h4k_eq]; omega
    have hu1_eq : (4 ^ (k + 1) - 7) / 9 = 16 * d + 1 := by
      have h4k1 : 4 ^ (k + 1) = 4 * 4 ^ k := pow_succ' 4 k
      rw [h4k1, h4k_eq]; omega
    have h2pow : 2 ^ (2 * k - 1) * 4 = 2 * 4 ^ k := by
      have h1 : 2 * k - 1 + 2 = 2 * k + 1 := by omega
      have h2 : 4 ^ k = 2 ^ (2 * k) := by
        conv_lhs => rw [show (4 : ℕ) = 2 ^ 2 by decide]
        rw [← pow_mul]
      rw [h2, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, h1, pow_succ']
    have hterm : ∀ q : Fin (3 ^ m),
        (∑ r : Fin 3, k2Branch f₁ (e3 (q, r)) *
          k2Branch f₂ (((T4Map (m + 1))^[k]) (e3 (q, r)))) =
          (9 / 8 : ℝ) * (f₁ ⟨(4 * q.val) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ *
            f₂ (k2ShiftU1 k m ⟨(4 * q.val) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)) := by
      intro q
      rw [Fin.sum_univ_three]
      have hb0_l : k2Branch f₁ (e3 (q, 0)) =
          (3 / 4 : ℝ) * f₁ ⟨(4 * q.val) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
        dsimp only [e3, k2Branch, Equiv.coe_fn_mk, Fin.val_zero]; simp only [hm0, hd0, ↓reduceIte]
      have hb1_l : k2Branch f₁ (e3 (q, 1)) = 0 := by
        dsimp only [e3, k2Branch, Equiv.coe_fn_mk, Fin.val_one]
        simp only [hm1, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]
      have hb2_l : k2Branch f₁ (e3 (q, 2)) =
          (3 / 2 : ℝ) * f₁ ⟨(2 * q.val + 1) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
        dsimp only [e3, k2Branch, Equiv.coe_fn_mk, Fin.val_two]
        simp only [hm2, hd2, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]
      have ht0 := ht4_div_mod 0 (e3 (q, 0))
      have ht0_val : 4 ^ k * (e3 (q, 0)).val + 2 * ((4 ^ k - 1) / 3) = 3 * (4 ^ k * q.val + 8 * d) + 2 := by
        change 4 ^ k * (3 * q.val + 0) + 2 * ((4 ^ k - 1) / 3) = _; rw [hck_eq]; ring
      have hb0_r : k2Branch f₂ (((T4Map (m + 1))^[k]) (e3 (q, 0))) =
          (3 / 2 : ℝ) * f₂ (k2ShiftU1 k m ⟨(4 * q.val) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) := by
        unfold k2Branch
        have hmod : (((T4Map (m + 1))^[k]) (e3 (q, 0))).val % 3 = 2 := by
          rw [ht0.1, ht0_val, Nat.mul_add_mod]
        simp only [hmod, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]
        refine congrArg (fun u => (3 / 2 : ℝ) * f₂ u) (Fin.ext ?_)
        change (2 * ((((T4Map (m + 1))^[k]) (e3 (q, 0))).val / 3) + 1) % 3 ^ m =
          (2 ^ (2 * k - 1) * ((4 * q.val) % 3 ^ m) + (4 ^ (k + 1) - 7) / 9) % 3 ^ m
        have hdiv : (((T4Map (m + 1))^[k]) (e3 (q, 0))).val / 3 % 3 ^ m = (4 ^ k * q.val + 8 * d) % 3 ^ m := by
          rw [ht0.2, ht0_val, Nat.mul_add_div (by decide : 0 < 3), Nat.div_eq_of_lt (by decide), add_zero]
        have hmul2 : (2 * ((((T4Map (m + 1))^[k]) (e3 (q, 0))).val / 3) + 1) % 3 ^ m =
            (2 * (4 ^ k * q.val + 8 * d) + 1) % 3 ^ m :=
          (Nat.ModEq.mul_left 2 hdiv).add_right 1
        rw [hmul2, hu1_eq]
        have heq1 : 2 * (4 ^ k * q.val + 8 * d) + 1 = 2 ^ (2 * k - 1) * (4 * q.val) + (16 * d + 1) := by
          rw [← mul_assoc, h2pow]; ring
        rw [heq1]
        exact (((Nat.mod_modEq (4 * q.val) (3 ^ m)).mul_left (2 ^ (2 * k - 1))).add_right (16 * d + 1)).symm
      have ht2 := ht4_div_mod 2 (e3 (q, 2))
      have hb2_r : k2Branch f₂ (((T4Map (m + 1))^[k]) (e3 (q, 2))) = 0 := by
        unfold k2Branch
        have hmod : (((T4Map (m + 1))^[k]) (e3 (q, 2))).val % 3 = 1 := by
          rw [ht2.1]
          have hmod_eq : 4 ^ k * (e3 (q, 2)).val + 2 * ((4 ^ k - 1) / 3) =
              3 * ((36 * d + 4) * q.val + 32 * d + 3) + 1 := by
            change 4 ^ k * (3 * q.val + 2) + 2 * ((4 ^ k - 1) / 3) = _
            rw [hck_eq, h4k_eq]; ring
          rw [hmod_eq]; omega
        simp only [hmod, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]
      rw [hb0_l, hb0_r, hb1_l, zero_mul, hb2_l, hb2_r, mul_zero, add_zero, add_zero]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hsU : ∑ q : Fin (3 ^ m), f₁ ⟨(4 * q.val) % 3 ^ m, _⟩ * f₂ (k2ShiftU1 k m ⟨(4 * q.val) % 3 ^ m, _⟩) =
        ∑ x : Fin (3 ^ m), f₁ x * f₂ (k2ShiftU1 k m x) := Fintype.sum_bijective _ hbij4 _ _ (fun _ => rfl)
    rw [hsU, hpowR]
    field_simp [h3m]
    ring
  · have hkj : k = 3 * (k / 3) + 2 := by omega
    have h9dvd : 9 ∣ 4 ^ (3 * (k / 3)) - 1 := mod_nine_pow4 (k / 3)
    obtain ⟨d, hd⟩ := h9dvd
    have h1_4j : 1 ≤ 4 ^ (3 * (k / 3)) := Nat.one_le_pow _ _ (by decide)
    have h4k_eq : 4 ^ k = 144 * d + 16 := by
      rw [hkj, pow_add, show (4 : ℕ) ^ 2 = 16 by decide]; omega
    have hck_eq : (4 ^ k - 1) / 3 = 48 * d + 5 := by rw [h4k_eq]; omega
    have hu2_eq : (14 * 4 ^ k - 8) / 9 = 224 * d + 24 := by rw [h4k_eq]; omega
    have h2pow : 2 ^ (2 * k + 1) * 2 = 4 * 4 ^ k := by
      have h2 : 4 ^ k = 2 ^ (2 * k) := by
        conv_lhs => rw [show (4 : ℕ) = 2 ^ 2 by decide]
        rw [← pow_mul]
      rw [h2, show (4 : ℕ) = 2 ^ 2 by decide, pow_succ, pow_succ]; ring
    have hterm : ∀ q : Fin (3 ^ m),
        (∑ r : Fin 3, k2Branch f₁ (e3 (q, r)) *
          k2Branch f₂ (((T4Map (m + 1))^[k]) (e3 (q, r)))) =
          (9 / 8 : ℝ) * (f₁ ⟨(2 * q.val + 1) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ *
            f₂ (k2ShiftU2 k m ⟨(2 * q.val + 1) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)) := by
      intro q
      rw [Fin.sum_univ_three]
      have hb0_l : k2Branch f₁ (e3 (q, 0)) =
          (3 / 4 : ℝ) * f₁ ⟨(4 * q.val) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
        dsimp only [e3, k2Branch, Equiv.coe_fn_mk, Fin.val_zero]; simp only [hm0, hd0, ↓reduceIte]
      have hb1_l : k2Branch f₁ (e3 (q, 1)) = 0 := by
        dsimp only [e3, k2Branch, Equiv.coe_fn_mk, Fin.val_one]
        simp only [hm1, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]
      have hb2_l : k2Branch f₁ (e3 (q, 2)) =
          (3 / 2 : ℝ) * f₁ ⟨(2 * q.val + 1) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
        dsimp only [e3, k2Branch, Equiv.coe_fn_mk, Fin.val_two]
        simp only [hm2, hd2, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]
      have ht0 := ht4_div_mod 0 (e3 (q, 0))
      have hb0_r : k2Branch f₂ (((T4Map (m + 1))^[k]) (e3 (q, 0))) = 0 := by
        unfold k2Branch
        have hmod : (((T4Map (m + 1))^[k]) (e3 (q, 0))).val % 3 = 1 := by
          rw [ht0.1]
          have hmod_eq : 4 ^ k * (e3 (q, 0)).val + 2 * ((4 ^ k - 1) / 3) =
              3 * ((144 * d + 16) * q.val + 32 * d + 3) + 1 := by
            change 4 ^ k * (3 * q.val + 0) + 2 * ((4 ^ k - 1) / 3) = _
            rw [hck_eq, h4k_eq]; ring
          rw [hmod_eq]; omega
        simp only [hmod, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]
      have ht2 := ht4_div_mod 2 (e3 (q, 2))
      have ht2_val : 4 ^ k * (e3 (q, 2)).val + 2 * ((4 ^ k - 1) / 3) =
          3 * (4 ^ k * q.val + 128 * d + 14) := by
        change 4 ^ k * (3 * q.val + 2) + 2 * ((4 ^ k - 1) / 3) = _; rw [hck_eq, h4k_eq]; ring
      have hb2_r : k2Branch f₂ (((T4Map (m + 1))^[k]) (e3 (q, 2))) =
          (3 / 4 : ℝ) * f₂ (k2ShiftU2 k m ⟨(2 * q.val + 1) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) := by
        unfold k2Branch
        have hmod : (((T4Map (m + 1))^[k]) (e3 (q, 2))).val % 3 = 0 := by
          rw [ht2.1, ht2_val, Nat.mul_mod_right]
        simp only [hmod, ↓reduceIte]
        refine congrArg (fun u => (3 / 4 : ℝ) * f₂ u) (Fin.ext ?_)
        change (4 * ((((T4Map (m + 1))^[k]) (e3 (q, 2))).val / 3)) % 3 ^ m =
          (2 ^ (2 * k + 1) * ((2 * q.val + 1) % 3 ^ m) + (14 * 4 ^ k - 8) / 9) % 3 ^ m
        have hdiv : (((T4Map (m + 1))^[k]) (e3 (q, 2))).val / 3 % 3 ^ m =
            (4 ^ k * q.val + 128 * d + 14) % 3 ^ m := by
          rw [ht2.2, ht2_val, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
        have hmul4 : (4 * ((((T4Map (m + 1))^[k]) (e3 (q, 2))).val / 3)) % 3 ^ m =
            (4 * (4 ^ k * q.val + 128 * d + 14)) % 3 ^ m :=
          Nat.ModEq.mul_left 4 hdiv
        rw [hmul4, hu2_eq]
        have hpow2 : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by
          have h2 : 4 ^ k = 2 ^ (2 * k) := by
            conv_lhs => rw [show (4 : ℕ) = 2 ^ 2 by decide]
            rw [← pow_mul]
          rw [pow_succ', h2]
        have heq2 : 4 * (4 ^ k * q.val + 128 * d + 14) =
            2 ^ (2 * k + 1) * (2 * q.val + 1) + (224 * d + 24) := by
          calc 4 * (4 ^ k * q.val + 128 * d + 14)
              = 4 * 4 ^ k * q.val + 512 * d + 56 := by ring
            _ = (2 ^ (2 * k + 1) * 2) * q.val + 2 * (144 * d + 16) + 224 * d + 24 := by
                rw [h2pow]; ring
            _ = (2 ^ (2 * k + 1) * 2) * q.val + 2 * 4 ^ k + 224 * d + 24 := by rw [← h4k_eq]
            _ = 2 ^ (2 * k + 1) * (2 * q.val + 1) + (224 * d + 24) := by rw [← hpow2]; ring
        rw [heq2]
        exact (((Nat.mod_modEq (2 * q.val + 1) (3 ^ m)).mul_left (2 ^ (2 * k + 1))).add_right (224 * d + 24)).symm
      rw [hb0_l, hb0_r, hb1_l, mul_zero, zero_mul, add_zero, zero_add, hb2_l, hb2_r]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hsU : ∑ q : Fin (3 ^ m), f₁ ⟨(2 * q.val + 1) % 3 ^ m, _⟩ * f₂ (k2ShiftU2 k m ⟨(2 * q.val + 1) % 3 ^ m, _⟩) =
        ∑ x : Fin (3 ^ m), f₁ x * f₂ (k2ShiftU2 k m x) := Fintype.sum_bijective _ hbij2 _ _ (fun _ => rfl)
    rw [hsU, hpowR]
    field_simp [h3m]
    ring

/-- **Exact `K_2^* K_2` Unitary Expansion (`[CU1]`, `[CT1]`)**:
on `Fin (3^m)`, `‖K_2 f‖_2^2 = ((1 + 4^{-L})/(1 - 4^{-L})) ‖f‖_2^2 + (2 / (1 - 4^{-L})) ∑_{k=1}^{L-1} (16/15) 4^{-k} ⟨B f, T_4^k B f⟩`
with `⟨B f, T_4^k B f⟩` explicitly reduced to unitary overlaps `U_k, V_k, W_k`! -/
theorem wall1_k2_adj_k2_unitary_expansion (m : ℕ) (f : Fin (3 ^ m) → ℝ) :
    let L := 3 ^ (m + 1)
    let c := (1 / 4 : ℝ) ^ L
    normSqFin (m + 1) (taoK2Step f) =
      ((1 + c) / (1 - c)) * normSqFin m f +
        (2 / (1 - c)) * ∑ k ∈ Finset.Ico 1 L, (16 / 15 : ℝ) * (1 / 4 : ℝ) ^ k *
          innerFin (m + 1) (k2Branch f) (fun y => k2Branch f (((T4Map (m + 1))^[k]) y)) := by
  intro L c
  have hL : 1 ≤ L := Nat.pow_pos (by decide)
  have hres := (quarterResolvent_energy_and_sandwich (T4Map (m + 1)) hL (T4Map_pow_order m) (k2Branch f)).1
  have hcard : ((Fintype.card (Fin (3 ^ (m + 1))) : ℝ)⁻¹) = ((3 ^ (m + 1) : ℕ) : ℝ)⁻¹ := by
    simp
  dsimp only at hres
  rw [hcard] at hres
  simp_rw [sq] at hres
  rw [← taoK2Step_eq_quarterResolvent] at hres
  have hres2 : (15 / 16 : ℝ) * normSqFin (m + 1) (taoK2Step f) =
      2 * innerFin (m + 1) (k2Branch f) (taoK2Step f) - normSqFin (m + 1) (k2Branch f) := by
    simpa [normSqFin, innerFin, taoHaarAvg, one_div] using hres
  have h0b : normSqFin (m + 1) (k2Branch f) = (15 / 16 : ℝ) * normSqFin m f := k2_branch_isometry m f f
  have hc1 : (1 - c) ≠ 0 := by
    have hpow : c < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    linarith
  have hinner : innerFin (m + 1) (k2Branch f) (taoK2Step f) =
      (1 - c)⁻¹ * (normSqFin (m + 1) (k2Branch f) +
        ∑ k ∈ Finset.Ico 1 L, (1 / 4 : ℝ) ^ k *
          innerFin (m + 1) (k2Branch f) (fun y => k2Branch f (((T4Map (m + 1))^[k]) y))) := by
    rw [taoK2Step_eq_quarterResolvent]
    unfold innerFin quarterResolvent taoHaarAvg
    simp_rw [one_div ((3 ^ (m + 1) : ℕ) : ℝ)]
    change ((3 ^ (m + 1) : ℕ) : ℝ)⁻¹ * ∑ y : Fin (3 ^ (m + 1)), k2Branch f y *
        ((1 - (1 / 4 : ℝ) ^ L)⁻¹ * ∑ j : Fin L, (1 / 4 : ℝ) ^ j.val *
          k2Branch f (((T4Map (m + 1))^[j.val]) y)) =
      (1 - c)⁻¹ * (normSqFin (m + 1) (k2Branch f) +
        ∑ k ∈ Finset.Ico 1 L, (1 / 4 : ℝ) ^ k * (((3 ^ (m + 1) : ℕ) : ℝ)⁻¹ *
          ∑ y : Fin (3 ^ (m + 1)), k2Branch f y * k2Branch f (((T4Map (m + 1))^[k]) y)))
    have hswap : (∑ y : Fin (3 ^ (m + 1)), k2Branch f y *
          ((1 - (1 / 4 : ℝ) ^ L)⁻¹ * ∑ j : Fin L, (1 / 4 : ℝ) ^ j.val *
            k2Branch f (((T4Map (m + 1))^[j.val]) y))) =
        (1 - c)⁻¹ * ∑ j : Fin L, (1 / 4 : ℝ) ^ j.val *
          ∑ y : Fin (3 ^ (m + 1)), k2Branch f y * k2Branch f (((T4Map (m + 1))^[j.val]) y) := by
      have hterm : ∀ y, k2Branch f y * ((1 - (1 / 4 : ℝ) ^ L)⁻¹ *
            ∑ j : Fin L, (1 / 4 : ℝ) ^ j.val * k2Branch f (((T4Map (m + 1))^[j.val]) y)) =
          ∑ j : Fin L, (1 - c)⁻¹ * ((1 / 4 : ℝ) ^ j.val *
            (k2Branch f y * k2Branch f (((T4Map (m + 1))^[j.val]) y))) := fun y => by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hterm]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hsplit_fin : (∑ j : Fin L, (1 / 4 : ℝ) ^ j.val *
          (((3 ^ (m + 1) : ℕ) : ℝ)⁻¹ *
            ∑ y : Fin (3 ^ (m + 1)), k2Branch f y * k2Branch f (((T4Map (m + 1))^[j.val]) y))) =
        ∑ k ∈ Finset.range L, (1 / 4 : ℝ) ^ k *
          (((3 ^ (m + 1) : ℕ) : ℝ)⁻¹ *
            ∑ y : Fin (3 ^ (m + 1)), k2Branch f y * k2Branch f (((T4Map (m + 1))^[k]) y)) :=
      Fin.sum_univ_eq_sum_range (fun k : ℕ => (1 / 4 : ℝ) ^ k *
        (((3 ^ (m + 1) : ℕ) : ℝ)⁻¹ *
          ∑ y : Fin (3 ^ (m + 1)), k2Branch f y * k2Branch f (((T4Map (m + 1))^[k]) y))) L
    have hpull : ((3 ^ (m + 1) : ℕ) : ℝ)⁻¹ * ∑ y : Fin (3 ^ (m + 1)), k2Branch f y *
          ((1 - (1 / 4 : ℝ) ^ L)⁻¹ * ∑ j : Fin L, (1 / 4 : ℝ) ^ j.val *
            k2Branch f (((T4Map (m + 1))^[j.val]) y)) =
        (1 - c)⁻¹ * ∑ j : Fin L, (1 / 4 : ℝ) ^ j.val * (((3 ^ (m + 1) : ℕ) : ℝ)⁻¹ *
          ∑ y : Fin (3 ^ (m + 1)), k2Branch f y * k2Branch f (((T4Map (m + 1))^[j.val]) y)) := by
      rw [hswap, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hpull, hsplit_fin]
    have hrange : (∑ k ∈ Finset.range L, (1 / 4 : ℝ) ^ k *
          (((3 ^ (m + 1) : ℕ) : ℝ)⁻¹ *
            ∑ y : Fin (3 ^ (m + 1)), k2Branch f y * k2Branch f (((T4Map (m + 1))^[k]) y))) =
        (((3 ^ (m + 1) : ℕ) : ℝ)⁻¹ * ∑ y : Fin (3 ^ (m + 1)), k2Branch f y * k2Branch f y) +
          ∑ k ∈ Finset.Ico 1 L, (1 / 4 : ℝ) ^ k *
            (((3 ^ (m + 1) : ℕ) : ℝ)⁻¹ *
              ∑ y : Fin (3 ^ (m + 1)), k2Branch f y * k2Branch f (((T4Map (m + 1))^[k]) y)) := by
      have h0mem : (0 : ℕ) ∈ Finset.range L := Finset.mem_range.mpr hL
      rw [← Finset.add_sum_erase _ _ h0mem]
      congr 1
      · simp
      · refine Finset.sum_congr (by ext k; simp [Finset.mem_Ico]; omega) fun k _ => rfl
    rw [hrange]
    unfold normSqFin innerFin taoHaarAvg
    simp_rw [one_div ((3 ^ (m + 1) : ℕ) : ℝ)]
  rw [hinner, h0b] at hres2
  have hsol : normSqFin (m + 1) (taoK2Step f) =
      (16 / 15 : ℝ) * (2 * ((1 - c)⁻¹ * ((15 / 16 : ℝ) * normSqFin m f +
        ∑ k ∈ Finset.Ico 1 L, (1 / 4 : ℝ) ^ k *
          innerFin (m + 1) (k2Branch f) (fun y => k2Branch f (((T4Map (m + 1))^[k]) y)))) -
        (15 / 16 : ℝ) * normSqFin m f) := by linarith
  rw [hsol]
  have hconst : (16 / 15 : ℝ) * (2 * ((1 - c)⁻¹ * ((15 / 16 : ℝ) * normSqFin m f)) -
      (15 / 16 : ℝ) * normSqFin m f) = ((1 + c) / (1 - c)) * normSqFin m f := by
    field_simp [hc1]; ring
  have htail : (16 / 15 : ℝ) * (2 * ((1 - c)⁻¹ * ∑ k ∈ Finset.Ico 1 L, (1 / 4 : ℝ) ^ k *
        innerFin (m + 1) (k2Branch f) (fun y => k2Branch f (((T4Map (m + 1))^[k]) y)))) =
      (2 / (1 - c)) * ∑ k ∈ Finset.Ico 1 L, (16 / 15 : ℝ) * (1 / 4 : ℝ) ^ k *
        innerFin (m + 1) (k2Branch f) (fun y => k2Branch f (((T4Map (m + 1))^[k]) y)) := by
    have hl : (16 / 15 : ℝ) * (2 * ((1 - c)⁻¹ * ∑ k ∈ Finset.Ico 1 L, (1 / 4 : ℝ) ^ k *
          innerFin (m + 1) (k2Branch f) (fun y => k2Branch f (((T4Map (m + 1))^[k]) y)))) =
        (2 / (1 - c)) * ((16 / 15 : ℝ) * ∑ k ∈ Finset.Ico 1 L, (1 / 4 : ℝ) ^ k *
          innerFin (m + 1) (k2Branch f) (fun y => k2Branch f (((T4Map (m + 1))^[k]) y))) := by
      field_simp [hc1]
    rw [hl]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  let S := ∑ k ∈ Finset.Ico 1 L, (1 / 4 : ℝ) ^ k *
    innerFin (m + 1) (k2Branch f) (fun y => k2Branch f (((T4Map (m + 1))^[k]) y))
  change (16 / 15 : ℝ) * (2 * ((1 - c)⁻¹ * ((15 / 16 : ℝ) * normSqFin m f + S)) -
      (15 / 16 : ℝ) * normSqFin m f) = _
  calc (16 / 15 : ℝ) * (2 * ((1 - c)⁻¹ * ((15 / 16 : ℝ) * normSqFin m f + S)) -
          (15 / 16 : ℝ) * normSqFin m f)
      = ((16 / 15 : ℝ) * (2 * ((1 - c)⁻¹ * ((15 / 16 : ℝ) * normSqFin m f)) -
          (15 / 16 : ℝ) * normSqFin m f)) + (16 / 15 : ℝ) * (2 * ((1 - c)⁻¹ * S)) := by ring
    _ = ((1 + c) / (1 - c)) * normSqFin m f +
          (2 / (1 - c)) * ∑ k ∈ Finset.Ico 1 L, (16 / 15 : ℝ) * (1 / 4 : ℝ) ^ k *
            innerFin (m + 1) (k2Branch f) (fun y => k2Branch f (((T4Map (m + 1))^[k]) y)) := by
        rw [hconst, htail]

/-- **Crisp Unconditional Closed Rational Sandwich for `K_2`** (`[CV2]`, `[CU1]`):
`√(5/7) ‖f‖_2 ≤ ‖K_2 f‖_2 ≤ (3 / √7) ‖f‖_2` for EVERY finite level `m : ℕ` and EVERY `f : Fin (3^m) → ℝ`! -/
theorem wall1_k2_isometry_sandwich (m : ℕ) (f : Fin (3 ^ m) → ℝ) :
    (5 / 7 : ℝ) * normSqFin m f ≤ normSqFin (m + 1) (taoK2Step f) ∧
    normSqFin (m + 1) (taoK2Step f) ≤ (9 / 7 : ℝ) * normSqFin m f ∧
    Real.sqrt (5 / 7) * normFin m f ≤ normFin (m + 1) (taoK2Step f) ∧
    normFin (m + 1) (taoK2Step f) ≤ (3 / Real.sqrt 7) * normFin m f := by
  let M := 3 ^ m
  let L := 3 * M
  let c : ℝ := (1 / 4 : ℝ) ^ L
  have hL : L = 3 ^ (m + 1) := (pow_succ' 3 m).symm
  have hexp_raw := wall1_k2_adj_k2_unitary_expansion m f
  dsimp only at hexp_raw
  have hexp : normSqFin (m + 1) (taoK2Step f) =
      ((1 + c) / (1 - c)) * normSqFin m f +
        (2 / (1 - c)) * ∑ k ∈ Finset.Ico 1 L, (16 / 15 : ℝ) * (1 / 4 : ℝ) ^ k *
          innerFin (m + 1) (k2Branch f) (fun y => k2Branch f (((T4Map (m + 1))^[k]) y)) := by
    have hceq : c = (1 / 4 : ℝ) ^ 3 ^ (m + 1) := by dsimp only [c]; rw [hL]
    have hsum_L : (∑ k ∈ Finset.Ico 1 (3 ^ (m + 1)), (16 / 15 : ℝ) * (1 / 4 : ℝ) ^ k *
          innerFin (m + 1) (k2Branch f) (fun y => k2Branch f (((T4Map (m + 1))^[k]) y))) =
        ∑ k ∈ Finset.Ico 1 L, (16 / 15 : ℝ) * (1 / 4 : ℝ) ^ k *
          innerFin (m + 1) (k2Branch f) (fun y => k2Branch f (((T4Map (m + 1))^[k]) y)) := by
      congr 1; exact congrArg (Finset.Ico 1) hL.symm
    rw [hexp_raw, ← hceq, hsum_L]
  have hc_pos : 0 < c := by positivity
  have hc_lt1 : c < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by positivity)
  have h1c_pos : 0 < 1 - c := by linarith
  have hterm_abs : ∀ k : ℕ,
      |innerFin (m + 1) (k2Branch f) (fun y => k2Branch f (((T4Map (m + 1))^[k]) y))| ≤
        ((3 / 8 : ℝ) + if k % 3 = 0 then (9 / 16 : ℝ) else 0) * normSqFin m f := by
    intro k
    rw [k2_branch_shift_overlap]
    have hshift_le : ∀ (σ : Fin (3 ^ m) → Fin (3 ^ m)), Function.Bijective σ →
        |innerFin m f (fun x => f (σ x))| ≤ normSqFin m f := fun σ hbij => by
      have hsq : normSqFin m (fun x => f (σ x)) = normSqFin m f := by
        unfold normSqFin innerFin taoHaarAvg
        congr 1
        exact Fintype.sum_bijective σ hbij _ _ (fun _ => rfl)
      have hle := abs_innerFin_le_sqrt m f (fun x => f (σ x))
      rw [hsq, Real.sqrt_mul_self (normSqFin_nonneg m f)] at hle
      exact hle
    split_ifs with hk0 hk1
    · have h1 := hshift_le (k2ShiftV k m) (k2ShiftV_bijective k m)
      have h2 := hshift_le (k2ShiftW k m) (k2ShiftW_bijective k m)
      have htri := abs_add_le
        ((3 / 4 : ℝ) * innerFin m f (fun x => f (k2ShiftV k m x)))
        ((3 / 16 : ℝ) * innerFin m f (fun x => f (k2ShiftW k m x)))
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 16)] at htri
      linarith
    · have h1 := hshift_le (k2ShiftU1 k m) (k2ShiftU1_bijective k m)
      rw [abs_mul, abs_of_nonneg (by norm_num)]
      linarith
    · have h1 := hshift_le (k2ShiftU2 k m) (k2ShiftU2_bijective k m)
      rw [abs_mul, abs_of_nonneg (by norm_num)]
      linarith
  have hgeom : ∀ (r : ℝ) (hr : r ≠ 1) (n : ℕ) (hn : 1 ≤ n),
      ∑ k ∈ Finset.Ico 1 n, r ^ k = (r - r ^ n) / (1 - r) := fun r hr n hn => by
    have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
    have hpow_all : ∀ k : ℕ, 1 ≤ k → (1 - r) * ∑ j ∈ Finset.Ico 1 k, r ^ j = r - r ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [Finset.sum_Ico_succ_top hk, mul_add, ih]
        ring
    exact eq_div_of_mul_eq h1r (by linarith [hpow_all n hn])
  have hg1 : ∑ k ∈ Finset.Ico 1 L, (1 / 4 : ℝ) ^ k = (1 / 3 : ℝ) * (1 - 4 * c) := by
    have hL1 : 1 ≤ L := Nat.succ_le_of_lt (by dsimp only [L, M]; positivity)
    have h := hgeom (1 / 4) (by norm_num) L hL1
    rw [h]
    dsimp only [c]
    ring
  have hIco_mul3 : (∑ k ∈ (Finset.Ico 1 L).filter (fun k => k % 3 = 0), (1 / 4 : ℝ) ^ k) =
      ∑ j ∈ Finset.Ico 1 M, (1 / 64 : ℝ) ^ j := by
    refine Finset.sum_bij (fun k _ => k / 3) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_Ico] at ha hb
      omega
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      refine ⟨3 * j, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      simp only [Finset.mem_filter] at hk
      obtain ⟨j, rfl⟩ := Nat.dvd_of_mod_eq_zero hk.2
      rw [Nat.mul_div_cancel_left _ (by decide : 0 < 3), pow_mul]
      norm_num
  have hc_pow : (1 / 64 : ℝ) ^ M = c := by
    dsimp only [c, L]
    rw [pow_mul]
    congr 1; norm_num
  have hg3 : ∑ k ∈ (Finset.Ico 1 L).filter (fun k => k % 3 = 0), (1 / 4 : ℝ) ^ k =
      (1 / 63 : ℝ) * (1 - 64 * c) := by
    rw [hIco_mul3]
    rcases Nat.eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero m (by decide)) : 1 ≤ M) with hM | hM
    · have hM1 : M = 1 := hM.symm
      rw [hM1]
      have hc1_val : c = 1 / 64 := by
        dsimp only [c, L]; rw [hM1]; norm_num
      simp [hc1_val]
    · have h := hgeom (1 / 64) (by norm_num) M (by omega)
      rw [h, hc_pow]
      ring
  have hsum_abs_le : (∑ k ∈ Finset.Ico 1 L, (16 / 15 : ℝ) * (1 / 4 : ℝ) ^ k *
        |innerFin (m + 1) (k2Branch f) (fun y => k2Branch f (((T4Map (m + 1))^[k]) y))|) ≤
      ((1 / 7 : ℝ) - (8 / 7 : ℝ) * c) * normSqFin m f := by
    calc (∑ k ∈ Finset.Ico 1 L, (16 / 15 : ℝ) * (1 / 4 : ℝ) ^ k *
          |innerFin (m + 1) (k2Branch f) (fun y => k2Branch f (((T4Map (m + 1))^[k]) y))|)
        ≤ ∑ k ∈ Finset.Ico 1 L, (16 / 15 : ℝ) * (1 / 4 : ℝ) ^ k *
            (((3 / 8 : ℝ) + if k % 3 = 0 then (9 / 16 : ℝ) else 0) * normSqFin m f) :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (hterm_abs k) (by positivity)
      _ = ((16 / 15 : ℝ) * ((3 / 8 : ℝ) * ∑ k ∈ Finset.Ico 1 L, (1 / 4 : ℝ) ^ k +
            (9 / 16 : ℝ) * ∑ k ∈ (Finset.Ico 1 L).filter (fun k => k % 3 = 0), (1 / 4 : ℝ) ^ k)) *
            normSqFin m f := by
          have hite : ∀ k : ℕ, (16 / 15 : ℝ) * (1 / 4 : ℝ) ^ k *
                (((3 / 8 : ℝ) + if k % 3 = 0 then (9 / 16 : ℝ) else 0) * normSqFin m f) =
              ((16 / 15 : ℝ) * (3 / 8 : ℝ) * (1 / 4 : ℝ) ^ k +
                (if k % 3 = 0 then (16 / 15 : ℝ) * (9 / 16 : ℝ) * (1 / 4 : ℝ) ^ k else 0)) *
                normSqFin m f := fun k => by split_ifs <;> ring
          simp_rw [hite, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_filter,
            ← Finset.mul_sum]
          ring
      _ = ((1 / 7 : ℝ) - (8 / 7 : ℝ) * c) * normSqFin m f := by
          rw [hg1, hg3]; ring
  have hsum_bd : |∑ k ∈ Finset.Ico 1 L, (16 / 15 : ℝ) * (1 / 4 : ℝ) ^ k *
        innerFin (m + 1) (k2Branch f) (fun y => k2Branch f (((T4Map (m + 1))^[k]) y))| ≤
      ((1 / 7 : ℝ) - (8 / 7 : ℝ) * c) * normSqFin m f := by
    calc |∑ k ∈ Finset.Ico 1 L, (16 / 15 : ℝ) * (1 / 4 : ℝ) ^ k *
            innerFin (m + 1) (k2Branch f) (fun y => k2Branch f (((T4Map (m + 1))^[k]) y))|
        ≤ ∑ k ∈ Finset.Ico 1 L, |(16 / 15 : ℝ) * (1 / 4 : ℝ) ^ k *
            innerFin (m + 1) (k2Branch f) (fun y => k2Branch f (((T4Map (m + 1))^[k]) y))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.Ico 1 L, (16 / 15 : ℝ) * (1 / 4 : ℝ) ^ k *
            |innerFin (m + 1) (k2Branch f) (fun y => k2Branch f (((T4Map (m + 1))^[k]) y))| := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ ((1 / 7 : ℝ) - (8 / 7 : ℝ) * c) * normSqFin m f := hsum_abs_le
  have hlo : (5 / 7 : ℝ) * normSqFin m f ≤ normSqFin (m + 1) (taoK2Step f) := by
    have hneg := neg_le_of_abs_le hsum_bd
    have hmul := mul_le_mul_of_nonneg_left hneg (by positivity : (0 : ℝ) ≤ 2 / (1 - c))
    have halg : (5 / 7 : ℝ) ≤ ((1 + c) / (1 - c)) - (2 / (1 - c)) * ((1 / 7 : ℝ) - (8 / 7 : ℝ) * c) := by
      rw [div_mul_eq_mul_div, ← sub_div, le_div_iff₀ h1c_pos]
      linarith
    have hnn := normSqFin_nonneg m f
    calc (5 / 7 : ℝ) * normSqFin m f
        ≤ (((1 + c) / (1 - c)) - (2 / (1 - c)) * ((1 / 7 : ℝ) - (8 / 7 : ℝ) * c)) * normSqFin m f :=
          mul_le_mul_of_nonneg_right halg hnn
      _ = ((1 + c) / (1 - c)) * normSqFin m f +
            (2 / (1 - c)) * (-(((1 / 7 : ℝ) - (8 / 7 : ℝ) * c) * normSqFin m f)) := by ring
      _ ≤ normSqFin (m + 1) (taoK2Step f) := by rw [hexp]; linarith
  have hhi : normSqFin (m + 1) (taoK2Step f) ≤ (9 / 7 : ℝ) * normSqFin m f := by
    have hpos := le_of_abs_le hsum_bd
    have hmul := mul_le_mul_of_nonneg_left hpos (by positivity : (0 : ℝ) ≤ 2 / (1 - c))
    have halg : ((1 + c) / (1 - c)) + (2 / (1 - c)) * ((1 / 7 : ℝ) - (8 / 7 : ℝ) * c) = (9 / 7 : ℝ) := by
      field_simp [h1c_pos.ne']; ring
    calc normSqFin (m + 1) (taoK2Step f)
        ≤ ((1 + c) / (1 - c)) * normSqFin m f +
            (2 / (1 - c)) * (((1 / 7 : ℝ) - (8 / 7 : ℝ) * c) * normSqFin m f) := by rw [hexp]; linarith
      _ = (((1 + c) / (1 - c)) + (2 / (1 - c)) * ((1 / 7 : ℝ) - (8 / 7 : ℝ) * c)) * normSqFin m f := by ring
      _ = (9 / 7 : ℝ) * normSqFin m f := by rw [halg]
  have hloR : Real.sqrt (5 / 7) * normFin m f ≤ normFin (m + 1) (taoK2Step f) := by
    unfold normFin
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hlo
  have hhiR : normFin (m + 1) (taoK2Step f) ≤ (3 / Real.sqrt 7) * normFin m f := by
    have hsq97 : Real.sqrt (9 / 7 : ℝ) = 3 / Real.sqrt 7 := by
      rw [Real.sqrt_div (by norm_num), show Real.sqrt 9 = 3 by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    unfold normFin
    rw [← hsq97, ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hhi
  exact ⟨hlo, hhi, hloR, hhiR⟩

/-- Saturation of `3 / √7` for `K_2`: `‖h_1‖_2^2 = 9 / 7` (`h_1 = (8, 2, 11) / 7`). -/
theorem wall1_k2_norm_saturation :
    hm 1 0 = 8 / 7 ∧ hm 1 1 = 2 / 7 ∧ hm 1 2 = 11 / 7 ∧ secondMoment 1 = 9 / 7 := by
  have hval : ∀ y : Fin 3,
      hm 1 y = (if y.val % 3 = 0 then (3 / 4 : ℝ) else if y.val % 3 = 2 then (3 / 2 : ℝ) else 0) +
        (1 / 4 : ℝ) * hm 1 (T4Map 1 y) := by
    intro y
    have hs := (hm_L1_spec 0).2.2 y
    have h1 : hm (0 + 1) y = hm 1 y := rfl
    have h0 : ∀ x : Fin (3 ^ 0), hm 0 x = 1 := fun x => by
      unfold hm; exact taoDensity_one_eq_one x
    have hbm : bm 0 y =
        if y.val % 3 = 0 then (3 / 4 : ℝ) else if y.val % 3 = 2 then (3 / 2 : ℝ) else 0 := by
      unfold bm k2Branch
      simp only [h0, mul_one]
    rw [h1, hbm] at hs
    linarith
  have ht0 : T4Map 1 0 = 2 := by apply Fin.ext; decide
  have ht1 : T4Map 1 1 = 0 := by apply Fin.ext; decide
  have ht2 : T4Map 1 2 = 1 := by apply Fin.ext; decide
  have e0 := hval 0; rw [ht0] at e0
  have e1 := hval 1; rw [ht1] at e1
  have e2 := hval 2; rw [ht2] at e2
  norm_num [Fin.val_zero, Fin.val_one, Fin.val_two] at e0 e1 e2
  have hs0 : hm 1 0 = 8 / 7 := by linarith
  have hs1 : hm 1 1 = 2 / 7 := by linarith
  have hs2 : hm 1 2 = 11 / 7 := by linarith
  have hmom : secondMoment 1 = 9 / 7 := by
    unfold secondMoment taoHaarAvg
    dsimp only
    change (1 / (3 : ℝ)) * ∑ i : Fin 3, hm 1 i ^ 2 = 9 / 7
    rw [Fin.sum_univ_three, hs0, hs1, hs2]
    norm_num
  exact ⟨hs0, hs1, hs2, hmom⟩

/-! ### Projection Commutation, Exact Fourier Difference Recurrences (`[CV2]`), & `c_1(m)` (`[CQ1]`, `[CR1]`) -/

/-- Exact projection commutation `P_d(K f) = K(P_{d-1} f)` for both `K_2` and `K_3^{Syr}`,
shell preservation (`W_d → W_{d+1}`), plus explicit non-identity trap (`P_1(K_2 f) ≠ f`). -/
theorem wall1_proj_commutation :
    (∀ (m : ℕ) (f : Fin (3 ^ (m + 1)) → ℝ), projOne (taoK2Step f) = taoK2Step (projOne f)) ∧
    (∀ (m : ℕ) (f : ZMod (3 ^ (m + 1)) → ℝ),
      projOneSyr (m + 1) (aSyrStep 3 (m + 1) f) = aSyrStep 3 m (projOneSyr m f)) ∧
    (∀ (m : ℕ) (Δ : Fin (3 ^ (m + 1)) → ℝ),
      projOne Δ = 0 → projOne (taoK2Step Δ) = 0) ∧
    (∀ (m : ℕ) (Δ : ZMod (3 ^ (m + 1)) → ℝ),
      projOneSyr m Δ = 0 → projOneSyr (m + 1) (aSyrStep 3 (m + 1) Δ) = 0) ∧
    (∃ f : Fin (3 ^ 1) → ℝ, projOne (taoK2Step f) ≠ f) := by
  refine ⟨projOne_taoK2Step, projOneSyr_aSyrStep_three, ?_, ?_, ?_⟩
  · intro m Δ hΔ
    rw [projOne_taoK2Step, hΔ]
    exact taoK2Step_zero_fun m
  · intro m Δ hΔ
    rw [projOneSyr_aSyrStep_three, hΔ]
    change aSyrStep 3 m (fun _ => (0 : ℝ)) = fun _ => 0
    have h0 := aSyrStep_three_smul m 0 (fun _ => (1 : ℝ))
    simpa using h0
  · refine ⟨fun x => if x = 0 then 1 else 0, fun heq => ?_⟩
    have hconst : ∀ y : Fin 3, (projOne (taoK2Step (fun x : Fin (3 ^ 1) =>
        if x = 0 then (1 : ℝ) else 0))) y =
        (taoK2Step (projOne (fun x : Fin (3 ^ 1) => if x = 0 then (1 : ℝ) else 0))) y := by
      intro y; rw [projOne_taoK2Step]
    have hp : projOne (fun x : Fin (3 ^ 1) => if x = 0 then 1 else 0) = fun _ => 1 / 3 := by
      ext r
      have hr : r = 0 := Fin.ext (by have := r.isLt; simp only [pow_zero] at this; omega)
      subst hr
      unfold projOne avgModPow taoHaarAvg
      simp only [pow_zero, one_mul, pow_one, one_div]
      change (3 : ℝ)⁻¹ * ∑ x : Fin 3, (if x = 0 then (1 : ℝ) else 0) = 3⁻¹
      rw [Fin.sum_univ_three]
      norm_num
    have hval1 : (taoK2Step (fun _ : Fin (3 ^ 0) => (1 / 3 : ℝ))) 1 = (1 / 3 : ℝ) * hm 1 1 := by
      have hs := taoK2Step_smul (1 / 3 : ℝ) (fun _ : Fin (3 ^ 0) => (1 : ℝ))
      have h0 : taoDensity 1 = fun _ : Fin (3 ^ 0) => (1 : ℝ) := funext taoDensity_one_eq_one
      have h1 : taoK2Step (fun _ : Fin (3 ^ 0) => (1 : ℝ)) = hm 1 := by
        rw [← h0]; exact taoK2Step_taoDensity 0
      have hfun : (fun _ : Fin (3 ^ 0) => (1 / 3 : ℝ) * (1 : ℝ)) = fun _ : Fin (3 ^ 0) => (1 / 3 : ℝ) := by
        ext _; ring
      rw [← hfun, congrFun hs 1, h1]
    have hleft : (projOne (taoK2Step (fun x : Fin (3 ^ 1) => if x = 0 then 1 else 0))) 1 =
        2 / 21 := by
      rw [hconst 1, hp, hval1, wall1_k2_norm_saturation.2.1]; norm_num
    have hright : (if (1 : Fin 3) = 0 then (1 : ℝ) else 0) = 0 := by
      have h10 : (1 : Fin 3) ≠ 0 := by decide
      simp [h10]
    have h1 := congrFun heq 1
    rw [hleft, hright] at h1
    norm_num at h1

/-- Normalized `3`-adic discrete Fourier transform `(1 / 3^m) ∑_x f(x) e(ξ x / 3^m)`. -/
noncomputable def normDft3 (m : ℕ) (h : ZMod (3 ^ m) → ℝ) (ξ : ZMod (3 ^ m)) : ℂ :=
  ((3 ^ m : ℝ) : ℂ)⁻¹ * dft3 m (fun x => (h x : ℂ)) ξ

/-- Normalized `3`-adic DFT for functions on `Fin (3^m)`. -/
noncomputable def normDft3Fin (m : ℕ) (h : Fin (3 ^ m) → ℝ) (ξ : ZMod (3 ^ m)) : ℂ :=
  normDft3 m (fun x => h ⟨x.val, ZMod.val_lt x⟩) ξ

private theorem sum_norm_eq_zero_of_contraction {α : Type*} [Fintype α]
    (σ : α → α) (hbij : Function.Bijective σ) (c : ℝ) (hc : c < 1)
    (E : α → ℂ) (hstep : ∀ x, E (σ x) = (c : ℂ) * E x) (hc0 : 0 ≤ c) :
    ∀ x, E x = 0 := by
  have hsum : ∑ x : α, ‖E (σ x)‖ = ∑ x : α, ‖E x‖ :=
    Fintype.sum_bijective σ hbij _ _ (fun _ => rfl)
  have hsum2 : ∑ x : α, ‖E (σ x)‖ = c * ∑ x : α, ‖E x‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hstep x, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0]
  have hprod : (1 - c) * ∑ x : α, ‖E x‖ = 0 := by linarith
  have h0 : ∑ x : α, ‖E x‖ = 0 := (mul_eq_zero.mp hprod).resolve_left (by linarith)
  intro x
  have hle : ‖E x‖ ≤ ∑ y : α, ‖E y‖ :=
    Finset.single_le_sum (fun y _ => norm_nonneg (E y)) (Finset.mem_univ x)
  exact norm_eq_zero.mp (le_antisymm (h0 ▸ hle) (norm_nonneg _))

/-- **Exact 1-Step Fourier Difference Identity for `K_3^{Syr}`** (`[CV2]`):
`(K_3^{Syr} f)^hat(2η) - (1/2) (K_3^{Syr} f)^hat(η) = (1/2) e(η / 3^{m+1}) f^hat(η mod 3^m)`. -/
theorem wall1_syr3_fourier_difference_identity (m : ℕ) (f : ZMod (3 ^ m) → ℝ)
    (η : ZMod (3 ^ (m + 1))) :
    normDft3 (m + 1) (aSyrStep 3 m f) (2 * η) -
        (1 / 2 : ℂ) * normDft3 (m + 1) (aSyrStep 3 m f) η =
      (1 / 2 : ℂ) * e3 (m + 1) η * normDft3 m f (projThree m η) := by
  let g := aSyrStep 3 m f
  let F : ZMod (3 ^ (m + 1)) → ℂ := fun ζ =>
    normDft3 (m + 1) g (2 * ζ) - (1 / 2 : ℂ) * normDft3 (m + 1) g ζ -
      (1 / 2 : ℂ) * e3 (m + 1) ζ * normDft3 m f (projThree m ζ)
  let e3Z : ZMod (3 ^ m) × Fin 3 ≃ ZMod (3 ^ (m + 1)) :=
    { toFun := fun qr => ((3 * qr.1.val + qr.2.val : ℕ) : ZMod (3 ^ (m + 1)))
      invFun := fun y => (((y.val / 3 : ℕ) : ZMod (3 ^ m)), ⟨y.val % 3, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun ⟨q, r⟩ => by
        apply Prod.ext
        · have hlt : 3 * q.val + r.val < 3 ^ (m + 1) := by
            have h1 := ZMod.val_lt q; have h2 := r.isLt; rw [pow_succ']; nlinarith
          change (((((3 * q.val + r.val : ℕ) : ZMod (3 ^ (m + 1))).val / 3 : ℕ) : ZMod (3 ^ m))) = q
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_add_div (by decide : 0 < 3),
            Nat.div_eq_of_lt r.isLt, add_zero, ZMod.natCast_zmod_val]
        · apply Fin.ext
          have hlt : 3 * q.val + r.val < 3 ^ (m + 1) := by
            have h1 := ZMod.val_lt q; have h2 := r.isLt; rw [pow_succ']; nlinarith
          change ((3 * q.val + r.val : ℕ) : ZMod (3 ^ (m + 1))).val % 3 = r.val
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      right_inv := fun y => by
        have hq : y.val / 3 < 3 ^ m := by
          have hy : y.val < 3 * 3 ^ m := by rw [← pow_succ']; exact ZMod.val_lt y
          exact Nat.div_lt_of_lt_mul hy
        have hqval : ((y.val / 3 : ℕ) : ZMod (3 ^ m)).val = y.val / 3 := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hq]
        change ((3 * ((y.val / 3 : ℕ) : ZMod (3 ^ m)).val + y.val % 3 : ℕ) : ZMod (3 ^ (m + 1))) = y
        rw [hqval, Nat.div_add_mod y.val 3, ZMod.natCast_zmod_val] }
  have he3_mod3 : ∀ q (r : Fin 3), (e3Z (q, r)).val % 3 = r.val := fun q r => by
    have hlt : 3 * q.val + r.val < 3 ^ (m + 1) := by
      have h1 := ZMod.val_lt q; have h2 := r.isLt; rw [pow_succ']; nlinarith
    change ((3 * q.val + r.val : ℕ) : ZMod (3 ^ (m + 1))).val % 3 = r.val
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  have he3_div3 : ∀ q (r : Fin 3), (e3Z (q, r)).val / 3 = q.val := fun q r => by
    have hlt : 3 * q.val + r.val < 3 ^ (m + 1) := by
      have h1 := ZMod.val_lt q; have h2 := r.isLt; rw [pow_succ']; nlinarith
    change ((3 * q.val + r.val : ℕ) : ZMod (3 ^ (m + 1))).val / 3 = q.val
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_add_div (by decide : 0 < 3),
      Nat.div_eq_of_lt r.isLt, add_zero]
  have hquad : ∀ ζ : ZMod (3 ^ (m + 1)),
      normDft3 (m + 1) g (4 * ζ) - (1 / 4 : ℂ) * normDft3 (m + 1) g ζ =
        (1 / 4 : ℂ) * e3 (m + 1) ζ * normDft3 m f (projThree m ζ) +
          (1 / 2 : ℂ) * e3 (m + 1) (2 * ζ) * normDft3 m f (projThree m (2 * ζ)) := by
    intro ζ
    have hbij4 : Function.Bijective (fun y : ZMod (3 ^ (m + 1)) => 4 * y) := by
      simpa using zmod_mul_add_bijective 4 0
        ((ZMod.isUnit_iff_coprime 4 (3 ^ (m + 1))).mpr (Nat.Coprime.pow_right _ (by decide)))
    have hfeq_c : ∀ y : ZMod (3 ^ (m + 1)),
        (g y : ℂ) = (1 / 4 : ℂ) * (g (4 * y) : ℂ) + (aBranch 3 m f y : ℂ) := fun y => by
      dsimp only [g]
      have h := congrArg (fun r : ℝ => (r : ℂ)) (aSyrStep_three_feq m f y)
      push_cast at h
      exact h
    have hsum_g : normDft3 (m + 1) g (4 * ζ) =
        (1 / 4 : ℂ) * normDft3 (m + 1) g ζ + normDft3 (m + 1) (aBranch 3 m f) (4 * ζ) := by
      unfold normDft3 dft3
      have hg4 : (∑ y : ZMod (3 ^ (m + 1)), (g y : ℂ) * e3 (m + 1) ((4 * ζ) * y)) =
          (1 / 4 : ℂ) * (∑ y : ZMod (3 ^ (m + 1)), (g (4 * y) : ℂ) * e3 (m + 1) (ζ * (4 * y))) +
            ∑ y : ZMod (3 ^ (m + 1)), (aBranch 3 m f y : ℂ) * e3 (m + 1) ((4 * ζ) * y) := by
        have hterm : ∀ y : ZMod (3 ^ (m + 1)),
            (g y : ℂ) * e3 (m + 1) ((4 * ζ) * y) =
              (1 / 4 : ℂ) * ((g (4 * y) : ℂ) * e3 (m + 1) (ζ * (4 * y))) +
                (aBranch 3 m f y : ℂ) * e3 (m + 1) ((4 * ζ) * y) := fun y => by
          rw [hfeq_c y, add_mul, show ζ * (4 * y) = (4 * ζ) * y by ring]
          ring
        rw [Finset.sum_congr rfl (fun y _ => hterm y), Finset.sum_add_distrib, Finset.mul_sum]
      have hshift : (∑ y : ZMod (3 ^ (m + 1)), (g (4 * y) : ℂ) * e3 (m + 1) (ζ * (4 * y))) =
          ∑ z : ZMod (3 ^ (m + 1)), (g z : ℂ) * e3 (m + 1) (ζ * z) :=
        Fintype.sum_bijective (fun y => 4 * y) hbij4 _ _ (fun _ => rfl)
      rw [hg4, hshift, mul_add, mul_left_comm]
    have hbr_dft : normDft3 (m + 1) (aBranch 3 m f) (4 * ζ) =
        (1 / 4 : ℂ) * e3 (m + 1) ζ * normDft3 m f (projThree m ζ) +
          (1 / 2 : ℂ) * e3 (m + 1) (2 * ζ) * normDft3 m f (projThree m (2 * ζ)) := by
      unfold normDft3 dft3
      rw [← Equiv.sum_comp e3Z, Fintype.sum_prod_type]
      have hqterm : ∀ q : ZMod (3 ^ m),
          (∑ r : Fin 3, (aBranch 3 m f (e3Z (q, r)) : ℂ) * e3 (m + 1) ((4 * ζ) * e3Z (q, r))) =
            (3 / 4 : ℂ) * (f (4 * q + 1) : ℂ) * e3 (m + 1) (ζ * ((3 * (4 * q + 1).val + 1 : ℕ) : ZMod (3 ^ (m + 1)))) +
              (3 / 2 : ℂ) * (f (2 * q + 1) : ℂ) * e3 (m + 1) (ζ * 2 * ((3 * (2 * q + 1).val + 1 : ℕ) : ZMod (3 ^ (m + 1)))) := by
        intro q
        rw [Fin.sum_univ_three]
        have hb0 : aBranch 3 m f (e3Z (q, 0)) = 0 := by
          rw [aBranch_three_explicit, he3_mod3]
          simp only [Fin.val_zero, show (0 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]
        have hb1 : aBranch 3 m f (e3Z (q, 1)) = (3 / 4 : ℝ) * f (4 * q + 1) := by
          rw [aBranch_three_explicit, he3_mod3, he3_div3]
          have hc : ((4 * q.val + 1 : ℕ) : ZMod (3 ^ m)) = 4 * q + 1 := by simp
          simp only [Fin.val_one, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]
          rw [hc]
        have hb2 : aBranch 3 m f (e3Z (q, 2)) = (3 / 2 : ℝ) * f (2 * q + 1) := by
          rw [aBranch_three_explicit, he3_mod3, he3_div3]
          have hc : ((2 * q.val + 1 : ℕ) : ZMod (3 ^ m)) = 2 * q + 1 := by simp
          simp only [Fin.val_two, ↓reduceIte]
          rw [hc]
        have he1 : 4 * e3Z (q, 1) = ((3 * (4 * q + 1).val + 1 : ℕ) : ZMod (3 ^ (m + 1))) := by
          have hval : (4 * q + 1 : ZMod (3 ^ m)).val = (4 * q.val + 1) % 3 ^ m := by
            simpa only [Nat.cast_ofNat, Nat.cast_one] using zmod_val_mul_add 4 1 q
          rw [hval]
          dsimp only [e3Z, Equiv.coe_fn_mk, Fin.val_one]
          rw [show (4 : ZMod (3 ^ (m + 1))) * ((3 * q.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) =
            ((4 * (3 * q.val + 1) : ℕ) : ZMod (3 ^ (m + 1))) by push_cast; rfl]
          apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
          have h3m_eq : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
          have h3mul : 3 * (4 * q.val + 1) ≡ 3 * ((4 * q.val + 1) % 3 ^ m) [MOD 3 ^ (m + 1)] := by
            rw [Nat.ModEq, h3m_eq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
          exact ((show 4 * (3 * q.val + 1) = 3 * (4 * q.val + 1) + 1 by ring) ▸ (h3mul.add_right 1))
        have he2 : 4 * e3Z (q, 2) = 2 * ((3 * (2 * q + 1).val + 1 : ℕ) : ZMod (3 ^ (m + 1))) := by
          have hval : (2 * q + 1 : ZMod (3 ^ m)).val = (2 * q.val + 1) % 3 ^ m := by
            simpa only [Nat.cast_ofNat, Nat.cast_one] using zmod_val_mul_add 2 1 q
          rw [hval]
          dsimp only [e3Z, Equiv.coe_fn_mk, Fin.val_two]
          rw [show (4 : ZMod (3 ^ (m + 1))) * ((3 * q.val + 2 : ℕ) : ZMod (3 ^ (m + 1))) =
              ((4 * (3 * q.val + 2) : ℕ) : ZMod (3 ^ (m + 1))) by push_cast; rfl,
            show (2 : ZMod (3 ^ (m + 1))) * ((3 * ((2 * q.val + 1) % 3 ^ m) + 1 : ℕ) : ZMod (3 ^ (m + 1))) =
              ((2 * (3 * ((2 * q.val + 1) % 3 ^ m) + 1) : ℕ) : ZMod (3 ^ (m + 1))) by push_cast; rfl]
          apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
          have h3m_eq : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
          have h3mul : 3 * ((2 * q.val + 1) % 3 ^ m) ≡ 3 * (2 * q.val + 1) [MOD 3 ^ (m + 1)] := by
            rw [Nat.ModEq, h3m_eq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
          exact ((Nat.ModEq.mul_left 2 (h3mul.add_right 1)).trans (by
            rw [show 2 * (3 * (2 * q.val + 1) + 1) = 4 * (3 * q.val + 2) by ring])).symm
        rw [hb0, hb1, hb2]
        simp only [Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_mul, Complex.ofReal_div,
          Complex.ofReal_ofNat]
        rw [show (4 * ζ) * e3Z (q, 1) = ζ * (4 * e3Z (q, 1)) by ring, he1,
          show (4 * ζ) * e3Z (q, 2) = ζ * (4 * e3Z (q, 2)) by ring, he2,
          show ζ * (2 * ((3 * (2 * q + 1).val + 1 : ℕ) : ZMod (3 ^ (m + 1)))) =
            ζ * 2 * ((3 * (2 * q + 1).val + 1 : ℕ) : ZMod (3 ^ (m + 1))) by ring]
      simp_rw [hqterm, Finset.sum_add_distrib]
      have hbij4 : Function.Bijective (fun q : ZMod (3 ^ m) => 4 * q + 1) :=
        zmod_mul_add_bijective 4 1
          ((ZMod.isUnit_iff_coprime 4 (3 ^ m)).mpr (Nat.Coprime.pow_right m (by decide)))
      have hbij2 : Function.Bijective (fun q : ZMod (3 ^ m) => 2 * q + 1) :=
        zmod_mul_add_bijective 2 1
          ((ZMod.isUnit_iff_coprime 2 (3 ^ m)).mpr (Nat.Coprime.pow_right m (by decide)))
      have hs1 : (∑ q : ZMod (3 ^ m), (3 / 4 : ℂ) * (f (4 * q + 1) : ℂ) *
            e3 (m + 1) (ζ * ((3 * (4 * q + 1).val + 1 : ℕ) : ZMod (3 ^ (m + 1))))) =
          (3 / 4 : ℂ) * e3 (m + 1) ζ * ∑ x : ZMod (3 ^ m), (f x : ℂ) * e3 m (projThree m ζ * x) := by
        have hstep := (Fintype.sum_bijective (fun q : ZMod (3 ^ m) => 4 * q + 1) hbij4
          (fun q : ZMod (3 ^ m) => (3 / 4 : ℂ) * (f (4 * q + 1) : ℂ) *
            e3 (m + 1) (ζ * ((3 * (4 * q + 1).val + 1 : ℕ) : ZMod (3 ^ (m + 1)))))
          (fun x : ZMod (3 ^ m) => (3 / 4 : ℂ) * (f x : ℂ) *
            e3 (m + 1) (ζ * ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (m + 1)))))
          (fun _ => rfl))
        rw [hstep, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have h3mul : ζ * ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) = ζ + 3 * (ζ * (x.val : ZMod (3 ^ (m + 1)))) := by
          push_cast; ring
        rw [h3mul, e3_add, e3_three_mul, map_mul, map_natCast, ZMod.natCast_zmod_val]
        ring
      have hs2 : (∑ q : ZMod (3 ^ m), (3 / 2 : ℂ) * (f (2 * q + 1) : ℂ) *
            e3 (m + 1) (ζ * 2 * ((3 * (2 * q + 1).val + 1 : ℕ) : ZMod (3 ^ (m + 1))))) =
          (3 / 2 : ℂ) * e3 (m + 1) (2 * ζ) * ∑ x : ZMod (3 ^ m), (f x : ℂ) * e3 m (projThree m (2 * ζ) * x) := by
        have hstep := (Fintype.sum_bijective (fun q : ZMod (3 ^ m) => 2 * q + 1) hbij2
          (fun q : ZMod (3 ^ m) => (3 / 2 : ℂ) * (f (2 * q + 1) : ℂ) *
            e3 (m + 1) (ζ * 2 * ((3 * (2 * q + 1).val + 1 : ℕ) : ZMod (3 ^ (m + 1)))))
          (fun x : ZMod (3 ^ m) => (3 / 2 : ℂ) * (f x : ℂ) *
            e3 (m + 1) (ζ * 2 * ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (m + 1)))))
          (fun _ => rfl))
        rw [hstep, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have h3mul : ζ * 2 * ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) =
            2 * ζ + 3 * ((2 * ζ) * (x.val : ZMod (3 ^ (m + 1)))) := by
          push_cast; ring
        rw [h3mul, e3_add, e3_three_mul, map_mul, map_natCast, ZMod.natCast_zmod_val]
        ring
      rw [hs1, hs2]
      have hpowC : ((3 ^ (m + 1) : ℝ) : ℂ) = 3 * ((3 ^ m : ℝ) : ℂ) := by
        push_cast; ring
      rw [hpowC]
      have h3c : ((3 ^ m : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      field_simp [h3c]
    rw [hsum_g, hbr_dft]; ring
  have hF_contr : ∀ ζ : ZMod (3 ^ (m + 1)), F (2 * ζ) = (-(1 / 2 : ℝ) : ℂ) * F ζ := fun ζ => by
    have hq := hquad ζ
    have h12 : (2 : ZMod (3 ^ (m + 1))) * (2 * ζ) = 4 * ζ := by ring
    dsimp only [F]
    rw [h12, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    linear_combination hq
  have hF_abs : ∀ ζ : ZMod (3 ^ (m + 1)),
      ‖F (2 * ζ)‖ = (1 / 2 : ℝ) * ‖F ζ‖ := fun ζ => by
    rw [hF_contr ζ, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hbij2 : Function.Bijective (fun ζ : ZMod (3 ^ (m + 1)) => 2 * ζ) := by
    simpa using zmod_mul_add_bijective 2 0
      ((ZMod.isUnit_iff_coprime 2 (3 ^ (m + 1))).mpr (Nat.Coprime.pow_right _ (by decide)))
  have hsum : ∑ ζ : ZMod (3 ^ (m + 1)), ‖F (2 * ζ)‖ = ∑ ζ : ZMod (3 ^ (m + 1)), ‖F ζ‖ :=
    Fintype.sum_bijective _ hbij2 _ _ (fun _ => rfl)
  have hsum2 : ∑ ζ : ZMod (3 ^ (m + 1)), ‖F (2 * ζ)‖ = (1 / 2 : ℝ) * ∑ ζ : ZMod (3 ^ (m + 1)), ‖F ζ‖ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ζ _ => hF_abs ζ
  have hsum0 : ∑ ζ : ZMod (3 ^ (m + 1)), ‖F ζ‖ = 0 := by linarith
  have hle : ‖F η‖ ≤ ∑ ζ : ZMod (3 ^ (m + 1)), ‖F ζ‖ :=
    Finset.single_le_sum (fun ζ _ => norm_nonneg (F ζ)) (Finset.mem_univ η)
  have hF0 : F η = 0 := norm_eq_zero.mp (le_antisymm (hsum0 ▸ hle) (norm_nonneg _))
  exact sub_eq_zero.mp hF0

/-- **Exact 1-Step Fourier Identity for `K_2`** (`[CV2]`):
`(K_2 f)^hat(4η) - (1/4) e(-2η / 3^{m+1}) (K_2 f)^hat(η) = (1/4) f^hat(η mod 3^m) + (1/2) e(2η / 3^{m+1}) f^hat(2η mod 3^m)`. -/
theorem wall1_k2_fourier_difference_identity (m : ℕ) (f : Fin (3 ^ m) → ℝ)
    (η : ZMod (3 ^ (m + 1))) :
    normDft3Fin (m + 1) (taoK2Step f) (4 * η) -
        (1 / 4 : ℂ) * e3 (m + 1) (-(2 * η)) * normDft3Fin (m + 1) (taoK2Step f) η =
      (1 / 4 : ℂ) * normDft3Fin m f (projThree m η) +
        (1 / 2 : ℂ) * e3 (m + 1) (2 * η) * normDft3Fin m f (projThree m (2 * η)) := by
  let g := taoK2Step f
  let e3Z : ZMod (3 ^ m) × Fin 3 ≃ ZMod (3 ^ (m + 1)) :=
    { toFun := fun qr => ((3 * qr.1.val + qr.2.val : ℕ) : ZMod (3 ^ (m + 1)))
      invFun := fun y => (((y.val / 3 : ℕ) : ZMod (3 ^ m)), ⟨y.val % 3, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun ⟨q, r⟩ => by
        apply Prod.ext
        · have hlt : 3 * q.val + r.val < 3 ^ (m + 1) := by
            have h1 := ZMod.val_lt q; have h2 := r.isLt; rw [pow_succ']; nlinarith
          change (((((3 * q.val + r.val : ℕ) : ZMod (3 ^ (m + 1))).val / 3 : ℕ) : ZMod (3 ^ m))) = q
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_add_div (by decide : 0 < 3),
            Nat.div_eq_of_lt r.isLt, add_zero, ZMod.natCast_zmod_val]
        · apply Fin.ext
          have hlt : 3 * q.val + r.val < 3 ^ (m + 1) := by
            have h1 := ZMod.val_lt q; have h2 := r.isLt; rw [pow_succ']; nlinarith
          change ((3 * q.val + r.val : ℕ) : ZMod (3 ^ (m + 1))).val % 3 = r.val
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      right_inv := fun y => by
        have hq : y.val / 3 < 3 ^ m := by
          have hy : y.val < 3 * 3 ^ m := by rw [← pow_succ']; exact ZMod.val_lt y
          exact Nat.div_lt_of_lt_mul hy
        have hqval : ((y.val / 3 : ℕ) : ZMod (3 ^ m)).val = y.val / 3 := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hq]
        change ((3 * ((y.val / 3 : ℕ) : ZMod (3 ^ m)).val + y.val % 3 : ℕ) : ZMod (3 ^ (m + 1))) = y
        rw [hqval, Nat.div_add_mod y.val 3, ZMod.natCast_zmod_val] }
  have he3_mod3 : ∀ q (r : Fin 3), (e3Z (q, r)).val % 3 = r.val := fun q r => by
    have hlt : 3 * q.val + r.val < 3 ^ (m + 1) := by
      have h1 := ZMod.val_lt q; have h2 := r.isLt; rw [pow_succ']; nlinarith
    change ((3 * q.val + r.val : ℕ) : ZMod (3 ^ (m + 1))).val % 3 = r.val
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  have he3_div3 : ∀ q (r : Fin 3), (e3Z (q, r)).val / 3 = q.val := fun q r => by
    have hlt : 3 * q.val + r.val < 3 ^ (m + 1) := by
      have h1 := ZMod.val_lt q; have h2 := r.isLt; rw [pow_succ']; nlinarith
    change ((3 * q.val + r.val : ℕ) : ZMod (3 ^ (m + 1))).val / 3 = q.val
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_add_div (by decide : 0 < 3),
      Nat.div_eq_of_lt r.isLt, add_zero]
  have hT4_bij : Function.Bijective (fun y : ZMod (3 ^ (m + 1)) => 4 * y + 2) :=
    zmod_mul_add_bijective 4 2
      ((ZMod.isUnit_iff_coprime 4 (3 ^ (m + 1))).mpr (Nat.Coprime.pow_right _ (by decide)))
  have hfeq : ∀ y : ZMod (3 ^ (m + 1)),
      (g ⟨y.val, ZMod.val_lt y⟩ : ℂ) =
        (1 / 4 : ℂ) * (g ⟨(4 * y + 2).val, ZMod.val_lt _⟩ : ℂ) +
          (k2Branch f ⟨y.val, ZMod.val_lt y⟩ : ℂ) := fun y => by
    have hT4 : T4Map (m + 1) ⟨y.val, ZMod.val_lt y⟩ = ⟨(4 * y + 2).val, ZMod.val_lt _⟩ := by
      apply Fin.ext
      change (4 * y.val + 2) % 3 ^ (m + 1) = (4 * y + 2).val
      exact (zmod_val_mul_add 4 2 y).symm
    dsimp only [g]
    have hs := congrArg (fun r : ℝ => (r : ℂ)) (taoK2Step_eq_quarter_T4_add_k2Branch f ⟨y.val, ZMod.val_lt y⟩)
    rw [hT4] at hs
    push_cast at hs
    exact hs
  have hsum_g : normDft3Fin (m + 1) g (4 * η) =
      (1 / 4 : ℂ) * e3 (m + 1) (-(2 * η)) * normDft3Fin (m + 1) g η +
        normDft3Fin (m + 1) (k2Branch f) (4 * η) := by
    unfold normDft3Fin normDft3 dft3
    have hsum1 : (∑ y : ZMod (3 ^ (m + 1)),
          (g ⟨y.val, ZMod.val_lt y⟩ : ℂ) * e3 (m + 1) ((4 * η) * y)) =
        (1 / 4 : ℂ) * e3 (m + 1) (-(2 * η)) *
          (∑ y : ZMod (3 ^ (m + 1)), (g ⟨(4 * y + 2).val, ZMod.val_lt _⟩ : ℂ) *
            e3 (m + 1) (η * (4 * y + 2))) +
          ∑ y : ZMod (3 ^ (m + 1)),
            (k2Branch f ⟨y.val, ZMod.val_lt y⟩ : ℂ) * e3 (m + 1) ((4 * η) * y) := by
      have hterm : ∀ y : ZMod (3 ^ (m + 1)),
          (g ⟨y.val, ZMod.val_lt y⟩ : ℂ) * e3 (m + 1) ((4 * η) * y) =
            (1 / 4 : ℂ) * e3 (m + 1) (-(2 * η)) *
              ((g ⟨(4 * y + 2).val, ZMod.val_lt _⟩ : ℂ) * e3 (m + 1) (η * (4 * y + 2))) +
              (k2Branch f ⟨y.val, ZMod.val_lt y⟩ : ℂ) * e3 (m + 1) ((4 * η) * y) := fun y => by
        have hexp : e3 (m + 1) ((4 * η) * y) = e3 (m + 1) (-(2 * η)) * e3 (m + 1) (η * (4 * y + 2)) := by
          rw [← e3_add]; congr 1; ring
        rw [hfeq y, add_mul, hexp]; ring
      rw [Finset.sum_congr rfl (fun y _ => hterm y), Finset.sum_add_distrib, Finset.mul_sum]
    have hshift : (∑ y : ZMod (3 ^ (m + 1)),
          (g ⟨(4 * y + 2).val, ZMod.val_lt _⟩ : ℂ) * e3 (m + 1) (η * (4 * y + 2))) =
        ∑ z : ZMod (3 ^ (m + 1)), (g ⟨z.val, ZMod.val_lt z⟩ : ℂ) * e3 (m + 1) (η * z) :=
      Fintype.sum_bijective _ hT4_bij _ _ (fun _ => rfl)
    rw [hsum1, hshift, mul_add]
    congr 1; ring
  have hbr_dft : normDft3Fin (m + 1) (k2Branch f) (4 * η) =
      (1 / 4 : ℂ) * normDft3Fin m f (projThree m η) +
        (1 / 2 : ℂ) * e3 (m + 1) (2 * η) * normDft3Fin m f (projThree m (2 * η)) := by
    unfold normDft3Fin normDft3 dft3
    rw [← Equiv.sum_comp e3Z, Fintype.sum_prod_type]
    have hqterm : ∀ q : ZMod (3 ^ m),
        (∑ r : Fin 3, (k2Branch f ⟨(e3Z (q, r)).val, ZMod.val_lt _⟩ : ℂ) *
            e3 (m + 1) ((4 * η) * e3Z (q, r))) =
          (3 / 4 : ℂ) * (f ⟨(4 * q).val, ZMod.val_lt _⟩ : ℂ) *
              e3 m (projThree m η * (4 * q)) +
            (3 / 2 : ℂ) * e3 (m + 1) (2 * η) * (f ⟨(2 * q + 1).val, ZMod.val_lt _⟩ : ℂ) *
              e3 m (projThree m (2 * η) * (2 * q + 1)) := by
      intro q
      rw [Fin.sum_univ_three]
      have hb0 : k2Branch f ⟨(e3Z (q, 0)).val, ZMod.val_lt _⟩ =
          (3 / 4 : ℝ) * f ⟨(4 * q).val, ZMod.val_lt _⟩ := by
        unfold k2Branch
        simp only [he3_mod3, Fin.val_zero, ↓reduceIte, he3_div3]
        refine congrArg (fun u => (3 / 4 : ℝ) * f u) (Fin.ext ?_)
        change (4 * q.val) % 3 ^ m = (4 * q).val
        have h4q := zmod_val_mul_add 4 0 q
        simpa using h4q.symm
      have hb1 : k2Branch f ⟨(e3Z (q, 1)).val, ZMod.val_lt _⟩ = 0 := by
        unfold k2Branch
        simp only [he3_mod3, Fin.val_one, show (1 : ℕ) ≠ 0 by decide,
          show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]
      have hb2 : k2Branch f ⟨(e3Z (q, 2)).val, ZMod.val_lt _⟩ =
          (3 / 2 : ℝ) * f ⟨(2 * q + 1).val, ZMod.val_lt _⟩ := by
        unfold k2Branch
        simp only [he3_mod3, Fin.val_two, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, he3_div3]
        refine congrArg (fun u => (3 / 2 : ℝ) * f u) (Fin.ext ?_)
        change (2 * q.val + 1) % 3 ^ m = (2 * q + 1).val
        have h2q : (2 * q + 1 : ZMod (3 ^ m)).val = (2 * q.val + 1) % 3 ^ m := by
          simpa only [Nat.cast_ofNat, Nat.cast_one] using zmod_val_mul_add 2 1 q
        exact h2q.symm
      have he0 : (4 * η) * e3Z (q, 0) = 3 * (η * ((4 * q).val : ZMod (3 ^ (m + 1)))) := by
        have h4q : (4 * q : ZMod (3 ^ m)).val = (4 * q.val) % 3 ^ m := by
          simpa using zmod_val_mul_add 4 0 q
        have h3mul : (4 : ZMod (3 ^ (m + 1))) * e3Z (q, 0) =
            3 * ((4 * q : ZMod (3 ^ m)).val : ZMod (3 ^ (m + 1))) := by
          rw [h4q]
          dsimp only [e3Z, Equiv.coe_fn_mk, Fin.val_zero]
          rw [show (4 : ZMod (3 ^ (m + 1))) * ((3 * q.val + 0 : ℕ) : ZMod (3 ^ (m + 1))) =
              ((3 * (4 * q.val) : ℕ) : ZMod (3 ^ (m + 1))) by push_cast; ring,
            show (3 : ZMod (3 ^ (m + 1))) * ((4 * q.val % 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) =
              ((3 * (4 * q.val % 3 ^ m) : ℕ) : ZMod (3 ^ (m + 1))) by push_cast; rfl]
          apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
          have h3m_eq : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
          rw [Nat.ModEq, h3m_eq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
        calc (4 * η) * e3Z (q, 0) = η * (4 * e3Z (q, 0)) := by ring
          _ = η * (3 * ((4 * q).val : ZMod (3 ^ (m + 1)))) := by rw [h3mul]
          _ = 3 * (η * ((4 * q).val : ZMod (3 ^ (m + 1)))) := by ring
      have he2 : (4 * η) * e3Z (q, 2) = 2 * η + 3 * ((2 * η) * ((2 * q + 1).val : ZMod (3 ^ (m + 1)))) := by
        have h2q : (2 * q + 1 : ZMod (3 ^ m)).val = (2 * q.val + 1) % 3 ^ m := by
          simpa using zmod_val_mul_add 2 1 q
        have h3mul : (4 : ZMod (3 ^ (m + 1))) * e3Z (q, 2) =
            2 + 3 * (2 * ((2 * q + 1 : ZMod (3 ^ m)).val : ZMod (3 ^ (m + 1)))) := by
          rw [h2q]
          dsimp only [e3Z, Equiv.coe_fn_mk, Fin.val_two]
          rw [show (4 : ZMod (3 ^ (m + 1))) * ((3 * q.val + 2 : ℕ) : ZMod (3 ^ (m + 1))) =
              ((4 * (3 * q.val + 2) : ℕ) : ZMod (3 ^ (m + 1))) by push_cast; rfl,
            show (2 : ZMod (3 ^ (m + 1))) + 3 * (2 * (((2 * q.val + 1) % 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) =
              ((2 + 3 * (2 * ((2 * q.val + 1) % 3 ^ m)) : ℕ) : ZMod (3 ^ (m + 1))) by push_cast; rfl]
          apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
          have h3m_eq : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
          have hmod_le : 2 * ((2 * q.val + 1) % 3 ^ m) ≡ 2 * (2 * q.val + 1) [MOD 3 ^ m] :=
            (Nat.mod_modEq _ _).mul_left 2
          have h3m : 3 * (2 * ((2 * q.val + 1) % 3 ^ m)) ≡ 3 * (2 * (2 * q.val + 1)) [MOD 3 ^ (m + 1)] := by
            rw [Nat.ModEq, h3m_eq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
            exact congrArg (3 * ·) hmod_le
          have h4mod : 2 + 3 * (2 * (2 * q.val + 1)) = 4 * (3 * q.val + 2) := by ring
          exact ((h3m.add_left 2).trans (by rw [h4mod])).symm
        calc (4 * η) * e3Z (q, 2) = η * (4 * e3Z (q, 2)) := by ring
          _ = η * (2 + 3 * (2 * ((2 * q + 1).val : ZMod (3 ^ (m + 1))))) := by rw [h3mul]
          _ = 2 * η + 3 * ((2 * η) * ((2 * q + 1).val : ZMod (3 ^ (m + 1)))) := by ring
      rw [hb0, hb1, hb2]
      simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_ofNat]
      rw [he0, he2, e3_add, e3_three_mul, e3_three_mul, map_mul, map_mul,
        map_natCast, map_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      ring
    simp_rw [hqterm, Finset.sum_add_distrib]
    have hbij4 : Function.Bijective (fun q : ZMod (3 ^ m) => 4 * q) := by
      simpa using zmod_mul_add_bijective 4 0
        ((ZMod.isUnit_iff_coprime 4 (3 ^ m)).mpr (Nat.Coprime.pow_right m (by decide)))
    have hbij2 : Function.Bijective (fun q : ZMod (3 ^ m) => 2 * q + 1) :=
      zmod_mul_add_bijective 2 1
        ((ZMod.isUnit_iff_coprime 2 (3 ^ m)).mpr (Nat.Coprime.pow_right m (by decide)))
    have hs1 : (∑ q : ZMod (3 ^ m), (3 / 4 : ℂ) * (f ⟨(4 * q).val, ZMod.val_lt _⟩ : ℂ) *
          e3 m (projThree m η * (4 * q))) =
        (3 / 4 : ℂ) * ∑ x : ZMod (3 ^ m), (f ⟨x.val, ZMod.val_lt x⟩ : ℂ) * e3 m (projThree m η * x) := by
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum]
      exact congrArg ((3 / 4 : ℂ) * ·)
        (Fintype.sum_bijective _ hbij4
          (fun q => (f ⟨(4 * q).val, ZMod.val_lt _⟩ : ℂ) * e3 m (projThree m η * (4 * q)))
          (fun x => (f ⟨x.val, ZMod.val_lt x⟩ : ℂ) * e3 m (projThree m η * x))
          (fun _ => rfl))
    have hs2 : (∑ q : ZMod (3 ^ m), (3 / 2 : ℂ) * e3 (m + 1) (2 * η) *
          (f ⟨(2 * q + 1).val, ZMod.val_lt _⟩ : ℂ) * e3 m (projThree m (2 * η) * (2 * q + 1))) =
        (3 / 2 : ℂ) * e3 (m + 1) (2 * η) *
          ∑ x : ZMod (3 ^ m), (f ⟨x.val, ZMod.val_lt x⟩ : ℂ) * e3 m (projThree m (2 * η) * x) := by
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum]
      exact congrArg ((3 / 2 : ℂ) * ·) (by
        rw [← Finset.mul_sum]
        exact congrArg (e3 (m + 1) (2 * η) * ·)
          (Fintype.sum_bijective _ hbij2
            (fun q => (f ⟨(2 * q + 1).val, ZMod.val_lt _⟩ : ℂ) * e3 m (projThree m (2 * η) * (2 * q + 1)))
            (fun x => (f ⟨x.val, ZMod.val_lt x⟩ : ℂ) * e3 m (projThree m (2 * η) * x))
            (fun _ => rfl)))
    rw [hs1, hs2]
    have hpowC : ((3 ^ (m + 1) : ℝ) : ℂ) = 3 * ((3 ^ m : ℝ) : ℂ) := by
      push_cast; ring
    rw [hpowC]
    have h3c : ((3 ^ m : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    field_simp [h3c]
  rw [hsum_g, hbr_dft]; ring

/-- Martingale shell differences `Δ_m := h_m - tile(h_{m-1})` (`Δ_0 := 0`). -/
noncomputable def deltaK2 : (m : ℕ) → Fin (3 ^ m) → ℝ
  | 0 => fun _ => 0
  | m + 1 => fun y => hm (m + 1) y - tileOne (hm m) y

theorem deltaK2_proj_zero (m : ℕ) : projOne (deltaK2 (m + 1)) = 0 := by
  ext r
  change projOne (fun y => hm (m + 1) y - tileOne (hm m) y) r = 0
  have h1 : projOne (fun y => hm (m + 1) y - tileOne (hm m) y) =
      fun r => projOne (hm (m + 1)) r - projOne (tileOne (hm m)) r := by
    ext q; unfold projOne avgModPow taoHaarAvg
    simp_rw [Finset.sum_sub_distrib, mul_sub]
  rw [h1]
  change projOne (hm (m + 1)) r - projOne (tileOne (hm m)) r = 0
  rw [hm_L5_martingale_one m, projOne_tileOne, sub_self]

theorem taoK2Step_deltaK2 {m : ℕ} (hm1 : 1 ≤ m) :
    taoK2Step (deltaK2 m) = deltaK2 (m + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hsub : deltaK2 (k + 1) = fun y => hm (k + 1) y + (-1 : ℝ) * tileOne (hm k) y := by
    ext y; change hm (k + 1) y - tileOne (hm k) y = _; ring
  have htile_k : tileOne (hm k) = pullbackFin (Nat.le_succ k) (hm k) := by ext y; rfl
  have hpull := taoK2Step_pullbackFin (Nat.le_succ k) (hm k)
  rw [← htile_k] at hpull
  have htile_k1 : pullbackFin (Nat.add_le_add_right (Nat.le_succ k) 1) (taoK2Step (hm k)) =
      tileOne (taoK2Step (hm k)) := by ext y; rfl
  rw [htile_k1] at hpull
  rw [hsub, taoK2Step_add, taoK2Step_smul, hpull]
  ext y
  dsimp only
  have hhm1 : taoK2Step (hm (k + 1)) = hm (k + 2) := by
    change taoK2Step (taoDensity (k + 2)) = taoDensity (k + 3)
    exact taoK2Step_taoDensity (k + 1)
  have hhm0 : taoK2Step (hm k) = hm (k + 1) := by
    change taoK2Step (taoDensity (k + 1)) = taoDensity (k + 2)
    exact taoK2Step_taoDensity k
  rw [hhm1, hhm0]
  change hm (k + 2) y + (-1 : ℝ) * tileOne (hm (k + 1)) y = hm (k + 2) y - tileOne (hm (k + 1)) y
  ring

/-- Off-diagonal `k = 1` Gram overlap `c_1(m+1) := ⟨B f, T_4 (B f)⟩`. -/
noncomputable def c1GramFin (m : ℕ) (f : Fin (3 ^ m) → ℝ) : ℝ :=
  innerFin (m + 1) (k2Branch f) (fun y => k2Branch f (T4Map (m + 1) y))

/-- Shell off-diagonal `k = 1` overlap `c_1(m) := ⟨B Δ_{m-1}, T_4 (B Δ_{m-1})⟩`. -/
noncomputable def c1Shell (m : ℕ) : ℝ :=
  match m with
  | 0 => 0
  | m + 1 => c1GramFin m (deltaK2 m)

/-- Exact Parseval representation for the odd-dyadic correlation `𝔼[f(x) f(2x+1)]`. -/
theorem u2_parseval_exact (m : ℕ) (f : Fin (3 ^ m) → ℝ) :
    ((taoHaarAvg (fun x : Fin (3 ^ m) =>
        f x * f ⟨(2 * x.val + 1) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) : ℝ) : ℂ) =
      ∑ η : ZMod (3 ^ m), starRingEnd ℂ (normDft3Fin m f (2 * η)) *
        normDft3Fin m f η * e3 m (-η) := by
  let fc : ZMod (3 ^ m) → ℂ := fun x => (f ⟨x.val, ZMod.val_lt x⟩ : ℂ)
  have hinv : ∀ x : ZMod (3 ^ m),
      fc (2 * x + 1) = ((3 ^ m : ℕ) : ℂ)⁻¹ *
        ∑ η : ZMod (3 ^ m), dft3 m fc η * e3 m (-(η * (2 * x + 1))) := fun x =>
    dft3_inversion m fc (2 * x + 1)
  have hconj : ∀ η : ZMod (3 ^ m),
      ∑ x : ZMod (3 ^ m), fc x * e3 m (-(2 * η * x)) =
        starRingEnd ℂ (dft3 m fc (2 * η)) := fun η => by
    unfold dft3
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, e3_conj, Complex.conj_ofReal]
  let eFin : ZMod (3 ^ m) ≃ Fin (3 ^ m) :=
    { toFun := fun x => ⟨x.val, ZMod.val_lt x⟩
      invFun := fun x => (x.val : ZMod (3 ^ m))
      left_inv := fun x => ZMod.natCast_zmod_val x
      right_inv := fun x => Fin.ext (by
        dsimp only
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt]) }
  have havgC : ((taoHaarAvg (fun x : Fin (3 ^ m) =>
        f x * f ⟨(2 * x.val + 1) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) : ℝ) : ℂ) =
      ((3 ^ m : ℝ) : ℂ)⁻¹ * ∑ x : ZMod (3 ^ m), fc x * fc (2 * x + 1) := by
    unfold taoHaarAvg
    rw [← Equiv.sum_comp eFin]
    push_cast
    rw [one_div]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx2 : (⟨(2 * (eFin x).val + 1) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ m)) =
        ⟨(2 * x + 1).val, ZMod.val_lt _⟩ := by
      apply Fin.ext
      change (2 * x.val + 1) % 3 ^ m = (2 * x + 1).val
      have h2 : (2 * x + 1 : ZMod (3 ^ m)).val = (2 * x.val + 1) % 3 ^ m := by
        have h := zmod_val_mul_add 2 1 x; simpa using h
      exact h2.symm
    rw [hx2]
    rfl
  rw [havgC]
  have hsum_inv : ∑ x : ZMod (3 ^ m), fc x * fc (2 * x + 1) =
      ((3 ^ m : ℝ) : ℂ)⁻¹ * ∑ η : ZMod (3 ^ m), dft3 m fc η * e3 m (-η) *
        starRingEnd ℂ (dft3 m fc (2 * η)) := by
    have hterm : ∀ x : ZMod (3 ^ m), fc x * fc (2 * x + 1) =
        ((3 ^ m : ℝ) : ℂ)⁻¹ * ∑ η : ZMod (3 ^ m), dft3 m fc η * e3 m (-η) *
          (fc x * e3 m (-(2 * η * x))) := fun x => by
      rw [hinv x, show ((3 ^ m : ℕ) : ℂ) = ((3 ^ m : ℝ) : ℂ) from by norm_cast,
        mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun η _ => ?_
      have hexp : e3 m (-(η * (2 * x + 1))) = e3 m (-η) * e3 m (-(2 * η * x)) := by
        rw [← e3_add]; congr 1; ring
      rw [hexp]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [← Finset.mul_sum, hconj η]
  rw [hsum_inv]
  unfold normDft3Fin normDft3
  simp_rw [map_mul, map_inv₀, Complex.conj_ofReal]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  ring

/-- **Exact `k = 1` Overlap Formula & Primitive Parseval Identity (`[CQ1]`, `[CR1]`)**:
1. `c_1(m+1) = (3/8) 𝔼[f(x) f(2x+1)]` (hence `c_1(m+1) = (3/8) 𝔼[Δ_m(x) Δ_m(2x+1)]`),
2. `𝔼[f(x) f(2x+1)] = ∑_η conj(f^hat(2η)) f^hat(η) e(-η / 3^m)`,
3. For any shell `f` with `projOne f = 0` (in particular `f = deltaK2 (m + 1)`!),
   `normDft3Fin (m + 1) f (3 * ζ) = 0`, so the Parseval sum restricts strictly to `{η | ¬ (3 : ℤ) ∣ η.val}`! -/
theorem wall1_c1_formula_and_parseval (m : ℕ) (f : Fin (3 ^ m) → ℝ) :
    c1GramFin m f = (3 / 8 : ℝ) * taoHaarAvg (fun x : Fin (3 ^ m) =>
        f x * f ⟨(2 * x.val + 1) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ∧
    ((taoHaarAvg (fun x : Fin (3 ^ m) =>
        f x * f ⟨(2 * x.val + 1) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) : ℝ) : ℂ) =
      ∑ η : ZMod (3 ^ m), starRingEnd ℂ (normDft3Fin m f (2 * η)) *
        normDft3Fin m f η * e3 m (-η) ∧
    (∀ (k : ℕ) (h : Fin (3 ^ (k + 1)) → ℝ), projOne h = 0 →
      (∀ ζ : ZMod (3 ^ k), normDft3Fin (k + 1) h ((3 : ZMod (3 ^ (k + 1))) *
        (ζ.val : ZMod (3 ^ (k + 1)))) = 0) ∧
      ((taoHaarAvg (fun x : Fin (3 ^ (k + 1)) =>
          h x * h ⟨(2 * x.val + 1) % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) : ℝ) : ℂ) =
        ∑ η ∈ Finset.univ.filter (fun η : ZMod (3 ^ (k + 1)) => ¬ (3 : ℤ) ∣ η.val),
          starRingEnd ℂ (normDft3Fin (k + 1) h (2 * η)) *
            normDft3Fin (k + 1) h η * e3 (k + 1) (-η)) := by
  have hc1 : c1GramFin m f = (3 / 8 : ℝ) * taoHaarAvg (fun x : Fin (3 ^ m) =>
      f x * f ⟨(2 * x.val + 1) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) := by
    have hk := k2_branch_shift_overlap m 1 f f
    simp only [Nat.one_mod, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hk
    unfold c1GramFin
    change innerFin (m + 1) (k2Branch f) (fun y => k2Branch f (((T4Map (m + 1))^[1]) y)) = _
    have hinner : innerFin m f (fun x => f (k2ShiftU1 1 m x)) =
        taoHaarAvg (fun x : Fin (3 ^ m) =>
          f x * f ⟨(2 * x.val + 1) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) := by
      unfold innerFin taoHaarAvg
      refine congrArg _ (Finset.sum_congr rfl fun x _ => congrArg (f x * f ·) (Fin.ext ?_))
      change (2 ^ (2 * 1 - 1) * x.val + (4 ^ (1 + 1) - 7) / 9) % 3 ^ m = (2 * x.val + 1) % 3 ^ m
      norm_num
    rw [hk, hinner]
  refine ⟨hc1, u2_parseval_exact m f, fun k h hh => ?_⟩
  have hvan : ∀ ζ : ZMod (3 ^ k),
      normDft3Fin (k + 1) h ((3 : ZMod (3 ^ (k + 1))) * (ζ.val : ZMod (3 ^ (k + 1)))) = 0 := by
    intro ζ
    let e3K : Fin 3 × ZMod (3 ^ k) ≃ ZMod (3 ^ (k + 1)) :=
      { toFun := fun tr => ((3 ^ k * tr.1.val + tr.2.val : ℕ) : ZMod (3 ^ (k + 1)))
        invFun := fun y => (⟨y.val / 3 ^ k, by
          have hy : y.val < 3 ^ k * 3 := by rw [← pow_succ]; exact ZMod.val_lt y
          exact Nat.div_lt_of_lt_mul hy⟩, (y.val : ZMod (3 ^ k)))
        left_inv := fun ⟨t, r⟩ => by
          apply Prod.ext
          · apply Fin.ext
            have hlt : 3 ^ k * t.val + r.val < 3 ^ (k + 1) := by
              have h1 := t.isLt; have h2 := ZMod.val_lt r; rw [pow_succ]; nlinarith
            change ((3 ^ k * t.val + r.val : ℕ) : ZMod (3 ^ (k + 1))).val / 3 ^ k = t.val
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_add_div (Nat.pow_pos (by decide)),
              Nat.div_eq_of_lt (ZMod.val_lt r), add_zero]
          · have hlt : 3 ^ k * t.val + r.val < 3 ^ (k + 1) := by
              have h1 := t.isLt; have h2 := ZMod.val_lt r; rw [pow_succ]; nlinarith
            change ((((3 ^ k * t.val + r.val : ℕ) : ZMod (3 ^ (k + 1))).val : ℕ) : ZMod (3 ^ k)) = r
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.cast_add, Nat.cast_mul,
              ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]
        right_inv := fun y => by
          have hsum : 3 ^ k * (y.val / 3 ^ k) + (y.val : ZMod (3 ^ k)).val = y.val := by
            rw [ZMod.val_natCast]; exact Nat.div_add_mod y.val (3 ^ k)
          change ((3 ^ k * (y.val / 3 ^ k) + (y.val : ZMod (3 ^ k)).val : ℕ) : ZMod (3 ^ (k + 1))) = y
          rw [hsum, ZMod.natCast_zmod_val] }
    unfold normDft3Fin normDft3 dft3
    rw [← Equiv.sum_comp e3K, Fintype.sum_prod_type, Finset.sum_comm]
    have hzero : ∀ r : ZMod (3 ^ k),
        (∑ t : Fin 3, (h ⟨(e3K (t, r)).val, ZMod.val_lt _⟩ : ℂ) *
          e3 (k + 1) ((3 * (ζ.val : ZMod (3 ^ (k + 1)))) * e3K (t, r))) = 0 := by
      intro r
      have hexp : ∀ t : Fin 3,
          e3 (k + 1) ((3 * (ζ.val : ZMod (3 ^ (k + 1)))) * e3K (t, r)) = e3 k (ζ * r) := fun t => by
        rw [show (3 * (ζ.val : ZMod (3 ^ (k + 1)))) * e3K (t, r) =
            3 * ((ζ.val : ZMod (3 ^ (k + 1))) * e3K (t, r)) by ring, e3_three_mul, map_mul,
          map_natCast, ZMod.natCast_zmod_val]
        congr 2
        change ZMod.castHom _ (ZMod (3 ^ k)) ((3 ^ k * t.val + r.val : ℕ) : ZMod (3 ^ (k + 1))) = r
        rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add,
          ZMod.natCast_zmod_val]
      simp_rw [hexp, ← Finset.sum_mul]
      have hp0 : (∑ t : Fin 3, (h ⟨(e3K (t, r)).val, ZMod.val_lt _⟩ : ℂ)) = 0 := by
        have hpr := congrFun hh ⟨r.val, ZMod.val_lt r⟩
        simp only [Pi.zero_apply] at hpr
        have hp_def : projOne h ⟨r.val, ZMod.val_lt r⟩ =
            (1 / (3 : ℝ)) * ∑ t : Fin 3, h ⟨(e3K (t, r)).val, ZMod.val_lt _⟩ := by
          unfold projOne avgModPow taoHaarAvg
          simp only [one_div]
          change ((3 : ℕ) : ℝ)⁻¹ * ∑ x : Fin 3, h ⟨3 ^ k * x.val + r.val, _⟩ =
            (3 : ℝ)⁻¹ * ∑ t : Fin 3, h ⟨(e3K (t, r)).val, ZMod.val_lt _⟩
          have he3K_val : ∀ t : Fin 3, (e3K (t, r)).val = 3 ^ k * t.val + r.val := fun t => by
            have hlt : 3 ^ k * t.val + r.val < 3 ^ (k + 1) := by
              have ht := t.isLt; have hr := ZMod.val_lt r; rw [pow_succ]; nlinarith
            change ((3 ^ k * t.val + r.val : ℕ) : ZMod (3 ^ (k + 1))).val = 3 ^ k * t.val + r.val
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
          norm_num
          congr 1
          ext t
          exact congrArg h (Fin.ext (he3K_val t).symm)
        rw [hp_def] at hpr
        have hsum0 : ∑ t : Fin 3, h ⟨(e3K (t, r)).val, ZMod.val_lt _⟩ = 0 := by linarith
        exact_mod_cast hsum0
      rw [hp0, zero_mul]
    simp_rw [hzero]
    simp
  refine ⟨hvan, ?_⟩
  rw [u2_parseval_exact (k + 1) h]
  refine Eq.symm (Finset.sum_subset (Finset.filter_subset _ _) fun η _ hnot => ?_)
  have hdvd : (3 : ℤ) ∣ (η.val : ℤ) := by
    by_contra hnd; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩)
  have hdvdN : 3 ∣ η.val := Int.ofNat_dvd.mp hdvd
  obtain ⟨q, hq⟩ := hdvdN
  have hqlt : q < 3 ^ k := by
    have hlt := ZMod.val_lt η; rw [hq, pow_succ'] at hlt; omega
  let ζ : ZMod (3 ^ k) := (q : ZMod (3 ^ k))
  have hζ : η = (3 : ZMod (3 ^ (k + 1))) * (ζ.val : ZMod (3 ^ (k + 1))) := by
    have hval : ζ.val = q := by
      change (q : ZMod (3 ^ k)).val = q
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hqlt]
    rw [hval, ← ZMod.natCast_zmod_val η, hq]; push_cast; rfl
  rw [hζ, hvan ζ, mul_zero, zero_mul]

/-- Syracuse `3`-adic martingale shell differences `Δ_m^{Syr} := h_{m+1}^{Syr} - pullback(h_m^{Syr})`. -/
noncomputable def deltaSyr (m : ℕ) (y : ZMod (3 ^ (m + 1))) : ℝ :=
  hsSyr (m + 1) y - pullbackSyr (Nat.le_succ m) (hsSyr m) y

/-- Exact Poisson shell energy telescoping identity `[CU1]`:
`Δ_{m+1}^{Syr} = K_3^{Syr}(Δ_m^{Syr})`, so
`‖Δ_{m+1}^{Syr}‖_2^2 - ‖Δ_m^{Syr}‖_2^2 = 2 (⟨Δ_m^{Syr}, (I - 1/4 S)⁻¹ Δ_m^{Syr}⟩ - ‖Δ_m^{Syr}‖_2^2)`! -/
theorem wall1_deltaSyr_poisson_telescoping (m : ℕ) :
    aSyrStep 3 (m + 1) (deltaSyr m) = deltaSyr (m + 1) ∧
    normSqSyr3 (m + 2) (deltaSyr (m + 1)) - normSqSyr3 (m + 1) (deltaSyr m) =
      2 * (innerSyr3 (m + 1) (deltaSyr m) (resolventSyrShift (m + 1) (deltaSyr m)) -
        normSqSyr3 (m + 1) (deltaSyr m)) := by
  have hstep : aSyrStep 3 (m + 1) (deltaSyr m) = deltaSyr (m + 1) := by
    have hsub : deltaSyr m = fun y => hsSyr (m + 1) y + (-1 : ℝ) * pullbackSyr (Nat.le_succ m) (hsSyr m) y := by
      ext y; unfold deltaSyr; ring
    rw [hsub, aSyrStep_three_add, aSyrStep_three_smul, aSyrStep_three_pullbackSyr (Nat.le_succ m)]
    ext y
    change aSyrStep 3 (m + 1) (hsSyr (m + 1)) y +
        (-1 : ℝ) * pullbackSyr (Nat.le_succ (m + 1)) (aSyrStep 3 m (hsSyr m)) y =
      deltaSyr (m + 1) y
    have h1 : aSyrStep 3 (m + 1) (hsSyr (m + 1)) = hsSyr (m + 2) := rfl
    have h2 : aSyrStep 3 m (hsSyr m) = hsSyr (m + 1) := rfl
    rw [h1, h2]
    unfold deltaSyr
    ring
  refine ⟨hstep, ?_⟩
  have hid := (wall1_syr3_poisson_kernel_identity (m + 1) (deltaSyr m)).2.2
  rw [hstep] at hid
  rw [hid]
  have hsymm : innerSyr3 (m + 1) (deltaSyr m) (resolventSyrShiftInv (m + 1) (deltaSyr m)) =
      innerSyr3 (m + 1) (deltaSyr m) (resolventSyrShift (m + 1) (deltaSyr m)) := by
    rw [innerSyr3_comm (m + 1) (deltaSyr m) (resolventSyrShift (m + 1) (deltaSyr m))]
    unfold innerSyr3 aHaarAvg resolventSyrShift resolventSyrShiftInv
    congr 1
    exact (quarterResolvent_inner_comm (syrShift (m + 1)) (Nat.pow_pos (by decide))
      (syrShift_pow_order (m + 1)) (deltaSyr m) (deltaSyr m)).symm
  have hlin : innerSyr3 (m + 1) (deltaSyr m)
        (fun x => resolventSyrShift (m + 1) (deltaSyr m) x +
          resolventSyrShiftInv (m + 1) (deltaSyr m) x - deltaSyr m x) =
      innerSyr3 (m + 1) (deltaSyr m) (resolventSyrShift (m + 1) (deltaSyr m)) +
        innerSyr3 (m + 1) (deltaSyr m) (resolventSyrShiftInv (m + 1) (deltaSyr m)) -
        normSqSyr3 (m + 1) (deltaSyr m) := by
    unfold normSqSyr3 innerSyr3 aHaarAvg
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  rw [hlin, hsymm]
  ring

end Part3PoissonIsometryAndSchur

section Part4FrostmanDimensionAndDyadicPackets

open SyracusePrimeModulusSpectralGapAndSingularity

/-! ### Part 4: Purely Finitary `a`-Adic Frostman–Hausdorff Dimension Sandwich (`[CO2]`, `[CJ2]`), Unitary Conjugation `a`-Independence (`[CS3]`), & Coherent Dyadic Wave Packets (`[CQ3]`) -/

/-- Exact `ord_a(2) ≥ 3` for EVERY odd `a ≥ 5` (since `2^1 - 1 = 1` and `2^2 - 1 = 3`). -/
theorem aOrder_ge_three_of_five {a : ℕ} (ha5 : 5 ≤ a) (haOdd : Odd a) : 3 ≤ aOrder a := by
  have ha2 : 2 ≤ aOrder a := aOrder_ge_two (by omega) haOdd
  by_contra hlt
  have hord : aOrder a = 2 := by omega
  have h1 : (2 : ZMod a) ^ 2 = 1 := by
    rw [← hord]; exact pow_orderOf_eq_one (2 : ZMod a)
  have h3 : ((3 : ℕ) : ZMod a) = 0 := by
    have h41 : ((4 : ℕ) : ZMod a) = 1 := by
      calc ((4 : ℕ) : ZMod a) = (2 : ZMod a) ^ 2 := by push_cast; norm_num
        _ = 1 := h1
    calc ((3 : ℕ) : ZMod a) = ((4 : ℕ) : ZMod a) - 1 := by push_cast; ring
      _ = 0 := sub_eq_zero.mpr h41
  let : NeZero a := ⟨by omega⟩
  have hdvd : a ∣ 3 := (ZMod.natCast_eq_zero_iff 3 a).mp h3
  have hle : a ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- Finite cylinder probability measure `ν_m^{(a)}(y) := a^{-m} h_m^{(a)}(y)` on `ZMod (a^m)`. -/
noncomputable def frostmanProb (a m : ℕ) (y : ZMod (a ^ m)) : ℝ :=
  ((a ^ m : ℕ) : ℝ)⁻¹ * aSyrDensity a m y

/-- Exact Frostman min-entropy lower dimension `D_∞(a) ≥ log(2 - 2^{1 - ord_a(2)}) / log a`. -/
noncomputable def frostmanLB (a : ℕ) : ℝ :=
  Real.log (2 - (2 : ℝ) ^ (1 - (aOrder a : ℤ))) / Real.log a

/-- Exact `a`-adic Hausdorff dimension upper bound `dim_H ≤ log 4 / log a` (`< 1` for `a ≥ 5`). -/
noncomputable def frostmanUB (a : ℕ) : ℝ :=
  Real.log 4 / Real.log a

theorem frostmanProb_nonneg {a : ℕ} (ha3 : 3 ≤ a) (haOdd : Odd a) (m : ℕ) (y : ZMod (a ^ m)) :
    0 ≤ frostmanProb a m y :=
  mul_nonneg (by positivity) (aSyrDensity_nonneg ha3 haOdd m y)

theorem frostmanProb_sum_one {a : ℕ} (ha3 : 3 ≤ a) (haOdd : Odd a) (m : ℕ) :
    let : NeZero (a ^ m) := neZero_pow_of_ge_three ha3 m
    ∑ y : ZMod (a ^ m), frostmanProb a m y = 1 := by
  intro _
  have havg := aHaarAvg_aSyrDensity_eq_one ha3 haOdd m
  unfold aHaarAvg at havg
  unfold frostmanProb
  rw [← Finset.mul_sum]
  exact havg

theorem frostmanLB_pos_and_lt_UB_lt_one {a : ℕ} (ha5 : 5 ≤ a) (haOdd : Odd a) :
    0 < frostmanLB a ∧ frostmanLB a ≤ frostmanUB a ∧ frostmanUB a < 1 := by
  have ha1 : (1 : ℝ) < a := by exact_mod_cast (by omega : 1 < a)
  have hloga : 0 < Real.log a := Real.log_pos ha1
  have hd3 : 3 ≤ aOrder a := aOrder_ge_three_of_five ha5 haOdd
  have h2pow : (2 : ℝ) ^ (1 - (aOrder a : ℤ)) ≤ (1 / 4 : ℝ) := by
    have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (aOrder a - 1 : ℕ) := by
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        _ ≤ (2 : ℝ) ^ (aOrder a - 1 : ℕ) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
    have hzp : (2 : ℝ) ^ (1 - (aOrder a : ℤ)) = ((2 : ℝ) ^ (aOrder a - 1 : ℕ))⁻¹ := by
      rw [show (1 - (aOrder a : ℤ)) = -((aOrder a - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    rw [hzp]
    have h4inv : ((2 : ℝ) ^ (aOrder a - 1 : ℕ))⁻¹ ≤ (4 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) hpow
    linarith
  have h2pow_pos : 0 < (2 : ℝ) ^ (1 - (aOrder a : ℤ)) := by positivity
  have hc_ge : (7 / 4 : ℝ) ≤ 2 - (2 : ℝ) ^ (1 - (aOrder a : ℤ)) := by linarith
  have hc_lt4 : 2 - (2 : ℝ) ^ (1 - (aOrder a : ℤ)) < 4 := by linarith
  have hlogc_pos : 0 < Real.log (2 - (2 : ℝ) ^ (1 - (aOrder a : ℤ))) :=
    Real.log_pos (by linarith)
  have hlogc_le : Real.log (2 - (2 : ℝ) ^ (1 - (aOrder a : ℤ))) ≤ Real.log 4 :=
    Real.log_le_log (by linarith) hc_lt4.le
  have hlog4_lt : Real.log 4 < Real.log a := by
    refine Real.log_lt_log (by norm_num) ?_
    exact_mod_cast (by omega : 4 < a)
  refine ⟨div_pos hlogc_pos hloga, div_le_div_of_nonneg_right hlogc_le hloga.le, ?_⟩
  unfold frostmanUB
  exact (div_lt_one hloga).mpr hlog4_lt

/-- Non-unit vanishing (`3ℤ_a`): every `y` not coprime to `a` has zero `a`-adic density at every depth `m + 1`. -/
theorem frostman_nonunit_vanishing {a : ℕ} (ha3 : 3 ≤ a) (haOdd : Odd a) (m : ℕ)
    (y : ZMod (a ^ (m + 1))) (hnu : ¬ Nat.Coprime y.val a) :
    aSyrDensity a (m + 1) y = 0 := by
  let : NeZero a := ⟨by omega⟩
  let : NeZero (a ^ (m + 1)) := neZero_pow_of_ge_three ha3 (m + 1)
  have hdvd : a ∣ a ^ (m + 1) := dvd_pow_self a (Nat.succ_ne_zero m)
  let π := ZMod.castHom hdvd (ZMod a)
  have h2pow : (2 : ZMod a) ^ aOrder a = 1 := pow_orderOf_eq_one (2 : ZMod a)
  have hbranch0 : ∀ j : Fin (aShiftOrder a m),
      aBranch a m (aSyrDensity a m) (((2 : ZMod (a ^ (m + 1))) ^ aOrder a) ^ j.val * y) = 0 := by
    intro j
    let z : ZMod (a ^ (m + 1)) := ((2 : ZMod (a ^ (m + 1))) ^ aOrder a) ^ j.val * y
    have hπz : π z = π y := by
      dsimp only [z]
      rw [map_mul, map_pow, map_pow, map_ofNat, h2pow, one_pow, one_mul]
    have hval_mod : ∀ w : ZMod (a ^ (m + 1)), (w.val % a : ZMod a) = π w := fun w => by
      have hw : w = ((w.val : ℕ) : ZMod (a ^ (m + 1))) := (ZMod.natCast_zmod_val w).symm
      calc ((w.val % a : ℕ) : ZMod a) = (w.val : ZMod a) := by
            apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
            exact Nat.mod_modEq w.val a
        _ = π ((w.val : ℕ) : ZMod (a ^ (m + 1))) := by rw [map_natCast]
        _ = π w := by rw [← hw]
    unfold aBranch
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases heq : z.val % a = aResClass a r
    · exfalso
      have hu_cr : IsUnit ((aResClass a r : ℕ) : ZMod a) := by
        unfold aResClass
        rw [ZMod.natCast_zmod_val]
        have hu2 : IsUnit (2 : ZMod a) :=
          (ZMod.isUnit_iff_coprime 2 a).mpr (Nat.prime_two.coprime_iff_not_dvd.mpr
            (by rcases haOdd with ⟨t, rfl⟩; omega))
        exact isUnit_iff_exists_inv.mpr ⟨(2 : ZMod a) ^ (r.val + 1), by
          rw [← mul_pow, mul_comm (2 : ZMod a)⁻¹, ZMod.mul_inv_of_unit _ hu2, one_pow]⟩
      have hu_y : IsUnit ((y.val : ℕ) : ZMod a) := by
        have hπ_y : ((y.val : ℕ) : ZMod a) = ((z.val % a : ℕ) : ZMod a) := by
          rw [hval_mod z, hπz, ← hval_mod y]
          apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
          exact (Nat.mod_modEq y.val a).symm
        rw [hπ_y, heq]
        exact hu_cr
      exact hnu ((ZMod.isUnit_iff_coprime y.val a).mp hu_y)
    · split_ifs with h
      · exact absurd h heq
      · rfl
  rw [aSyrDensity]
  unfold aSyrStep
  simp_rw [hbranch0, mul_zero, Finset.sum_const_zero, mul_zero]

/-- Exact level-1 active support cardinality equals `ord_a(2)` for ALL odd `a ≥ 3`. -/
theorem aSyrDensity_one_support_card {a : ℕ} (ha3 : 3 ≤ a) (haOdd : Odd a) :
    letI : NeZero (a ^ 1) := neZero_pow_of_ge_three ha3 1
    (Finset.univ.filter (fun y : ZMod (a ^ 1) => aSyrDensity a 1 y ≠ 0)).card = aOrder a := by
  let : NeZero a := ⟨by omega⟩
  let : NeZero (a ^ 1) := neZero_pow_of_ge_three ha3 1
  have h2pow : (2 : ZMod (a ^ 1)) ^ aOrder a = 1 := by
    rw [pow_one]; exact pow_orderOf_eq_one (2 : ZMod a)
  have hpos_iff : ∀ y : ZMod (a ^ 1),
      aSyrDensity a 1 y ≠ 0 ↔ ∃ r : Fin (aOrder a), y = ((aResClass a r : ℕ) : ZMod (a ^ 1)) := by
    intro y
    have hy_step : ∀ j : Fin (aShiftOrder a 0),
        ((2 : ZMod (a ^ 1)) ^ aOrder a) ^ j.val * y = y := fun j => by
      rw [h2pow, one_pow, one_mul]
    rw [aSyrDensity]
    unfold aSyrStep
    simp_rw [hy_step]
    have hsum_eq : (∑ j : Fin (aShiftOrder a 0), (2 : ℝ)⁻¹ ^ (aOrder a * j.val) *
          aBranch a 0 (aSyrDensity a 0) y) =
        (∑ j : Fin (aShiftOrder a 0), (2 : ℝ)⁻¹ ^ (aOrder a * j.val)) *
          aBranch a 0 (aSyrDensity a 0) y := by rw [← Finset.sum_mul]
    rw [hsum_eq]
    have hdL : 0 < aOrder a * aShiftOrder a 0 :=
      Nat.mul_pos (aOrder_pos ha3 haOdd) (aShiftOrder_pos ha3 haOdd 0)
    have hc1 : (1 - (2 : ℝ)⁻¹ ^ (aOrder a * aShiftOrder a 0))⁻¹ ≠ 0 := by
      have hpow : (2 : ℝ)⁻¹ ^ (aOrder a * aShiftOrder a 0) < 1 :=
        pow_lt_one₀ (by positivity) (by norm_num) hdL.ne'
      exact inv_ne_zero (by linarith)
    have hsum_pos : (0 : ℝ) < ∑ j : Fin (aShiftOrder a 0), (2 : ℝ)⁻¹ ^ (aOrder a * j.val) := by
      have h0 : 0 < aShiftOrder a 0 := aShiftOrder_pos ha3 haOdd 0
      let j0 : Fin (aShiftOrder a 0) := ⟨0, h0⟩
      refine lt_of_lt_of_le (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (aOrder a * j0.val)) ?_
      exact Finset.single_le_sum (f := fun j : Fin (aShiftOrder a 0) => (2 : ℝ)⁻¹ ^ (aOrder a * j.val))
        (fun j _ => by positivity) (Finset.mem_univ j0)
    constructor
    · intro hne
      have hb_ne : aBranch a 0 (aSyrDensity a 0) y ≠ 0 := by
        intro hb0; apply hne; rw [hb0, mul_zero, mul_zero]
      unfold aBranch at hb_ne
      by_contra hnone
      apply hb_ne
      refine Finset.sum_eq_zero fun r _ => ?_
      have hnot : y.val % a ≠ aResClass a r := by
        intro heq
        apply hnone
        refine ⟨r, ?_⟩
        apply ZMod.val_injective
        have hylt : y.val < a := by simpa [pow_one] using ZMod.val_lt y
        have hcr_lt : aResClass a r < a := aResClass_lt ha3 r
        rw [Nat.mod_eq_of_lt hylt] at heq
        have hval_cr : ((aResClass a r : ℕ) : ZMod (a ^ 1)).val = aResClass a r := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by simpa [pow_one] using hcr_lt)]
        rw [heq, hval_cr]
      simp only [hnot, ↓reduceIte]
    · rintro ⟨r, rfl⟩
      have hcr_lt : aResClass a r < a := aResClass_lt ha3 r
      have hval : (((aResClass a r : ℕ) : ZMod (a ^ 1))).val % a = aResClass a r := by
        have h1 : (((aResClass a r : ℕ) : ZMod (a ^ 1))).val = aResClass a r := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by simpa [pow_one] using hcr_lt)]
        rw [h1, Nat.mod_eq_of_lt hcr_lt]
      have hb_pos : 0 < aBranch a 0 (aSyrDensity a 0) ((aResClass a r : ℕ) : ZMod (a ^ 1)) := by
        unfold aBranch aSyrDensity
        refine lt_of_lt_of_le (by positivity : (0 : ℝ) < (a : ℝ) * (2 : ℝ)⁻¹ ^ (r.val + 1) * 1) ?_
        have hle := Finset.single_le_sum (f := fun s : Fin (aOrder a) =>
            if ((aResClass a r : ℕ) : ZMod (a ^ 1)).val % a = aResClass a s then
              (a : ℝ) * (2 : ℝ)⁻¹ ^ (s.val + 1) * 1 else 0)
          (fun s _ => by split_ifs <;> positivity) (Finset.mem_univ r)
        simpa [hval, Nat.mod_eq_of_lt hcr_lt] using hle
      exact mul_ne_zero hc1 (mul_ne_zero hsum_pos.ne' hb_pos.ne')
  have himg : Finset.univ.filter (fun y : ZMod (a ^ 1) => aSyrDensity a 1 y ≠ 0) =
      (Finset.univ : Finset (Fin (aOrder a))).image (fun r => ((aResClass a r : ℕ) : ZMod (a ^ 1))) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    rw [hpos_iff y]
    constructor
    · rintro ⟨r, rfl⟩; exact ⟨r, rfl⟩
    · rintro ⟨r, _, rfl⟩; exact ⟨r, rfl⟩
  rw [himg, Finset.card_image_of_injective]
  · simp
  · intro r₁ r₂ heq
    have hval := congrArg ZMod.val heq
    have h1 : aResClass a r₁ < a ^ 1 := by simpa [pow_one] using aResClass_lt ha3 r₁
    have h2 : aResClass a r₂ < a ^ 1 := by simpa [pow_one] using aResClass_lt ha3 r₂
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt h1, ZMod.val_natCast, Nat.mod_eq_of_lt h2] at hval
    exact aResClass_injective ha3 haOdd hval

/-- Exact `[CO2]` pointwise Frostman upper bound:
`ν_m^{(a)}(y) ≤ (2 - 2^{1 - ord_a(2)})^{-m} = a^{-m · D_LB(a)}` for EVERY odd `a ≥ 5`, `m : ℕ`, `y : ZMod (a^m)`. -/
theorem frostmanProb_le {a : ℕ} (ha5 : 5 ≤ a) (haOdd : Odd a) (m : ℕ) (y : ZMod (a ^ m)) :
    frostmanProb a m y ≤ (2 - (2 : ℝ) ^ (1 - (aOrder a : ℤ)))⁻¹ ^ m ∧
    frostmanProb a m y ≤ (a : ℝ) ^ (-(m : ℝ) * frostmanLB a) := by
  have hd : 0 < aOrder a := aOrder_pos (by omega) haOdd
  have hca_pos : 0 < (2 : ℝ) - (2 : ℝ) ^ (1 - (aOrder a : ℤ)) := by
    have h2p : (2 : ℝ) ^ (1 - (aOrder a : ℤ)) < 1 := by
      have hd3 := aOrder_ge_three_of_five ha5 haOdd
      rw [show (1 - (aOrder a : ℤ)) = -((aOrder a - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
      exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) (by omega))
    linarith
  have h1d_pos : 0 < 1 - (2 : ℝ)⁻¹ ^ aOrder a := by
    have : (2 : ℝ)⁻¹ ^ aOrder a < 1 := pow_lt_one₀ (by positivity) (by norm_num) hd.ne'
    linarith
  have hca_eq : ((1 - (2 : ℝ)⁻¹ ^ aOrder a)⁻¹ * (1 / 2 : ℝ)) =
      (2 - (2 : ℝ) ^ (1 - (aOrder a : ℤ)))⁻¹ := by
    have h2zp : (2 : ℝ) ^ (1 - (aOrder a : ℤ)) = 2 * (2 : ℝ)⁻¹ ^ aOrder a := by
      rw [zpow_sub₀ (by norm_num), zpow_one, zpow_natCast, div_eq_mul_inv, inv_pow]
    have hden : (1 - (2 : ℝ)⁻¹ ^ aOrder a) * 2 = 2 - (2 : ℝ) ^ (1 - (aOrder a : ℤ)) := by
      rw [h2zp]; ring
    rw [← hden, mul_inv_rev]
    ring
  have hpt : ∀ k (z : ZMod (a ^ k)),
      frostmanProb a k z ≤ (2 - (2 : ℝ) ^ (1 - (aOrder a : ℤ)))⁻¹ ^ k := by
    intro k
    induction k with
    | zero =>
      intro z
      unfold frostmanProb aSyrDensity
      simp
    | succ k ih =>
      intro z
      let L := aShiftOrder a k
      have hL : 0 < L := aShiftOrder_pos (by omega) haOdd k
      have hdL : 0 < aOrder a * L := Nat.mul_pos hd hL
      have h1L_pos : 0 < 1 - (2 : ℝ)⁻¹ ^ (aOrder a * L) := by
        have : (2 : ℝ)⁻¹ ^ (aOrder a * L) < 1 := pow_lt_one₀ (by positivity) (by norm_num) hdL.ne'
        linarith
      have hbr_le : ∀ w : ZMod (a ^ (k + 1)),
          ((a ^ (k + 1) : ℕ) : ℝ)⁻¹ * aBranch a k (aSyrDensity a k) w ≤
            (1 / 2 : ℝ) * (2 - (2 : ℝ) ^ (1 - (aOrder a : ℤ)))⁻¹ ^ k := by
        intro w
        unfold aBranch
        by_cases hex : ∃ r₀ : Fin (aOrder a), w.val % a = aResClass a r₀
        · rcases hex with ⟨r₀, hr₀⟩
          have hinj := aResClass_injective (by omega : 3 ≤ a) haOdd
          have hsum_single : (∑ r : Fin (aOrder a),
                if w.val % a = aResClass a r then
                  (a : ℝ) * (2 : ℝ)⁻¹ ^ (r.val + 1) * aSyrDensity a k (aPreBranch a k r w)
                else 0) =
              (a : ℝ) * (2 : ℝ)⁻¹ ^ (r₀.val + 1) * aSyrDensity a k (aPreBranch a k r₀ w) := by
            rw [Finset.sum_eq_single r₀]
            · simp [hr₀]
            · intro r _ hne
              have hne_c : w.val % a ≠ aResClass a r := fun heq => hne (hinj (hr₀.symm.trans heq)).symm
              simp [hne_c]
            · intro hmem; exact absurd (Finset.mem_univ r₀) hmem
          rw [hsum_single]
          have ha_pos : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hprob_eq : ((a ^ (k + 1) : ℕ) : ℝ)⁻¹ *
                ((a : ℝ) * (2 : ℝ)⁻¹ ^ (r₀.val + 1) * aSyrDensity a k (aPreBranch a k r₀ w)) =
              (2 : ℝ)⁻¹ ^ (r₀.val + 1) * frostmanProb a k (aPreBranch a k r₀ w) := by
            unfold frostmanProb
            rw [pow_succ', Nat.cast_mul, mul_inv]
            field_simp [ha_pos]
          rw [hprob_eq]
          have h2le : (2 : ℝ)⁻¹ ^ (r₀.val + 1) ≤ (1 / 2 : ℝ) := by
            rw [pow_succ']
            have hpow1 : (2 : ℝ)⁻¹ ^ r₀.val ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
            linarith
          have hp_nn : 0 ≤ frostmanProb a k (aPreBranch a k r₀ w) :=
            frostmanProb_nonneg (by omega) haOdd k _
          calc (2 : ℝ)⁻¹ ^ (r₀.val + 1) * frostmanProb a k (aPreBranch a k r₀ w)
              ≤ (1 / 2 : ℝ) * frostmanProb a k (aPreBranch a k r₀ w) :=
                mul_le_mul_of_nonneg_right h2le hp_nn
            _ ≤ (1 / 2 : ℝ) * (2 - (2 : ℝ) ^ (1 - (aOrder a : ℤ)))⁻¹ ^ k :=
                mul_le_mul_of_nonneg_left (ih _) (by norm_num)
        · have hsum_zero : (∑ r : Fin (aOrder a),
                if w.val % a = aResClass a r then
                  (a : ℝ) * (2 : ℝ)⁻¹ ^ (r.val + 1) * aSyrDensity a k (aPreBranch a k r w)
                else 0) = 0 := by
            refine Finset.sum_eq_zero fun r _ => ?_
            have hnot : w.val % a ≠ aResClass a r := fun heq => hex ⟨r, heq⟩
            simp [hnot]
          rw [hsum_zero, mul_zero]
          exact mul_nonneg (by norm_num) (pow_nonneg (inv_nonneg.mpr hca_pos.le) _)
      have hgeom : (∑ j : Fin L, (2 : ℝ)⁻¹ ^ (aOrder a * j.val)) =
          (1 - (2 : ℝ)⁻¹ ^ (aOrder a * L)) * (1 - (2 : ℝ)⁻¹ ^ aOrder a)⁻¹ := by
        have hsum_eq : (∑ j : Fin L, (2 : ℝ)⁻¹ ^ (aOrder a * j.val)) =
            ∑ j : Fin L, ((2 : ℝ)⁻¹ ^ aOrder a) ^ j.val := by
          refine Finset.sum_congr rfl fun j _ => ?_; rw [pow_mul]
        rw [hsum_eq, Fin.sum_univ_eq_sum_range]
        have hr_ne : ((2 : ℝ)⁻¹ ^ aOrder a) ≠ 1 := by
          have : (2 : ℝ)⁻¹ ^ aOrder a < 1 := pow_lt_one₀ (by positivity) (by norm_num) hd.ne'
          exact ne_of_lt this
        have hgeo := geom_sum_eq hr_ne L
        have hnum : ((2 : ℝ)⁻¹ ^ aOrder a) ^ L - 1 = -(1 - (2 : ℝ)⁻¹ ^ (aOrder a * L)) := by
          rw [← pow_mul]; ring
        have hsub : ((2 : ℝ)⁻¹ ^ aOrder a - 1) = -(1 - (2 : ℝ)⁻¹ ^ aOrder a) := by ring
        rw [hgeo, hnum, hsub, neg_div_neg_eq, div_eq_mul_inv]
      unfold frostmanProb
      rw [aSyrDensity]
      unfold aSyrStep
      rw [mul_left_comm ((a ^ (k + 1) : ℕ) : ℝ)⁻¹, Finset.mul_sum]
      calc (1 - (2 : ℝ)⁻¹ ^ (aOrder a * L))⁻¹ *
            ∑ j : Fin L, ((a ^ (k + 1) : ℕ) : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ (aOrder a * j.val) *
              aBranch a k (aSyrDensity a k) (((2 : ZMod (a ^ (k + 1))) ^ aOrder a) ^ j.val * z))
          ≤ (1 - (2 : ℝ)⁻¹ ^ (aOrder a * L))⁻¹ *
              ∑ j : Fin L, (2 : ℝ)⁻¹ ^ (aOrder a * j.val) *
                ((1 / 2 : ℝ) * (2 - (2 : ℝ) ^ (1 - (aOrder a : ℤ)))⁻¹ ^ k) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (inv_nonneg.mpr h1L_pos.le)
            rw [mul_left_comm ((a ^ (k + 1) : ℕ) : ℝ)⁻¹]
            exact mul_le_mul_of_nonneg_left (hbr_le _) (by positivity)
        _ = (1 - (2 : ℝ)⁻¹ ^ (aOrder a * L))⁻¹ *
              ((1 - (2 : ℝ)⁻¹ ^ (aOrder a * L)) * ((1 - (2 : ℝ)⁻¹ ^ aOrder a)⁻¹ *
                ((1 / 2 : ℝ) * (2 - (2 : ℝ) ^ (1 - (aOrder a : ℤ)))⁻¹ ^ k))) := by
            rw [← Finset.sum_mul, hgeom]; ring
        _ = ((1 - (2 : ℝ)⁻¹ ^ aOrder a)⁻¹ * (1 / 2 : ℝ)) *
              (2 - (2 : ℝ) ^ (1 - (aOrder a : ℤ)))⁻¹ ^ k := by
            have hne : 1 - (2 : ℝ)⁻¹ ^ (aOrder a * L) ≠ 0 := h1L_pos.ne'
            rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul, mul_assoc]
        _ = (2 - (2 : ℝ) ^ (1 - (aOrder a : ℤ)))⁻¹ ^ (k + 1) := by
            rw [hca_eq, pow_succ']
  have hle1 := hpt m y
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hloga_ne : Real.log a ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < a))).ne'
  have hrpow : (a : ℝ) ^ (-(m : ℝ) * frostmanLB a) = (2 - (2 : ℝ) ^ (1 - (aOrder a : ℤ)))⁻¹ ^ m := by
    unfold frostmanLB
    rw [Real.rpow_def_of_pos ha_pos]
    have hexp_eq : Real.log a * (-(m : ℝ) * (Real.log (2 - (2 : ℝ) ^ (1 - (aOrder a : ℤ))) / Real.log a)) =
        (m : ℝ) * Real.log (2 - (2 : ℝ) ^ (1 - (aOrder a : ℤ)))⁻¹ := by
      rw [Real.log_inv]; field_simp [hloga_ne]
    rw [hexp_eq, Real.exp_nat_mul, Real.exp_log (inv_pos.mpr hca_pos)]
  exact ⟨hle1, hrpow ▸ hle1⟩

private theorem a_pow_mul_inv_zmod_eq {a : ℕ} (ha3 : 3 ≤ a) (haOdd : Odd a) (_k r : ℕ) :
    Nat.Coprime (2 ^ r) a :=
  Nat.Coprime.pow_left r (Nat.prime_two.coprime_iff_not_dvd.mpr
    (by rcases haOdd with ⟨t, rfl⟩; omega))

/-- Exact projective martingale consistency of `ν_m^{(a)}` under `ZMod.castHom` (`y ↦ y mod a^m`). -/
theorem frostmanProb_fiber_sum {a : ℕ} (ha3 : 3 ≤ a) (haOdd : Odd a) (m : ℕ) (x : ZMod (a ^ m)) :
    letI : NeZero (a ^ (m + 1)) := neZero_pow_of_ge_three ha3 (m + 1)
    ∑ y ∈ Finset.univ.filter (fun y : ZMod (a ^ (m + 1)) =>
        ZMod.castHom (by rw [pow_succ]; exact dvd_mul_right _ _) (ZMod (a ^ m)) y = x),
      frostmanProb a (m + 1) y = frostmanProb a m x := by
  let : NeZero a := ⟨by omega⟩
  let : NeZero (a ^ m) := neZero_pow_of_ge_three ha3 m
  let : NeZero (a ^ (m + 1)) := neZero_pow_of_ge_three ha3 (m + 1)
  have hdvd_pow : ∀ k : ℕ, a ^ k ∣ a ^ (k + 1) := fun k => by
    rw [pow_succ]; exact dvd_mul_right _ _
  have hmain : ∀ k (u : ZMod (a ^ k)),
      letI : NeZero (a ^ (k + 1)) := neZero_pow_of_ge_three ha3 (k + 1)
      (a : ℝ)⁻¹ * ∑ y ∈ Finset.univ.filter (fun y : ZMod (a ^ (k + 1)) =>
          ZMod.castHom (hdvd_pow k) (ZMod (a ^ k)) y = u), aSyrDensity a (k + 1) y =
        aSyrDensity a k u := by
    intro k
    induction k with
    | zero =>
      intro u
      let : NeZero (a ^ 0) := neZero_pow_of_ge_three ha3 0
      let : NeZero (a ^ 1) := neZero_pow_of_ge_three ha3 1
      have hu : u = 0 := by
        apply ZMod.val_injective
        have hlt : u.val < 1 := by simpa [pow_zero] using ZMod.val_lt u
        rw [ZMod.val_zero]
        omega
      subst hu
      have hfil : Finset.univ.filter (fun y : ZMod (a ^ 1) =>
            ZMod.castHom (hdvd_pow 0) (ZMod (a ^ 0)) y = 0) = Finset.univ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        apply ZMod.val_injective
        have hlt : (ZMod.castHom (hdvd_pow 0) (ZMod (a ^ 0)) y).val < 1 := by
          simpa [pow_zero] using ZMod.val_lt (ZMod.castHom (hdvd_pow 0) (ZMod (a ^ 0)) y)
        rw [ZMod.val_zero]
        omega
      rw [hfil]
      have h1 := aHaarAvg_aSyrDensity_eq_one ha3 haOdd 1
      unfold aHaarAvg at h1
      simpa [pow_one, aSyrDensity] using h1
    | succ k ih =>
      intro u
      let fib := fun w : ZMod (a ^ (k + 1)) =>
        Finset.univ.filter (fun y : ZMod (a ^ (k + 2)) =>
          ZMod.castHom (hdvd_pow (k + 1)) (ZMod (a ^ (k + 1))) y = w)
      let g : ZMod (a ^ (k + 1)) → ℝ := fun w =>
        (a : ℝ)⁻¹ * ∑ y ∈ fib w, aSyrDensity a (k + 2) y
      have h2unit : IsUnit ((2 : ZMod (a ^ (k + 2))) ^ aOrder a) :=
        ((ZMod.isUnit_iff_coprime 2 (a ^ (k + 2))).mpr
          (Nat.Coprime.pow_right _ (a_pow_mul_inv_zmod_eq ha3 haOdd k 1))).pow _
      have hg_feq : ∀ w : ZMod (a ^ (k + 1)),
          g w = (2 : ℝ)⁻¹ ^ aOrder a * g ((2 : ZMod (a ^ (k + 1))) ^ aOrder a * w) +
            aBranch a k (aSyrDensity a k) w := by
        intro w
        have hstep : ∀ y : ZMod (a ^ (k + 2)),
            aSyrDensity a (k + 2) y =
              (2 : ℝ)⁻¹ ^ aOrder a * aSyrDensity a (k + 2) ((2 : ZMod (a ^ (k + 2))) ^ aOrder a * y) +
                aBranch a (k + 1) (aSyrDensity a (k + 1)) y := fun y =>
          aSyrStep_functional_eq ha3 haOdd (k + 1) (aSyrDensity a (k + 1)) y
        have hsum_split : (a : ℝ)⁻¹ * ∑ y ∈ fib w, aSyrDensity a (k + 2) y =
            (2 : ℝ)⁻¹ ^ aOrder a * ((a : ℝ)⁻¹ * ∑ y ∈ fib w,
                aSyrDensity a (k + 2) ((2 : ZMod (a ^ (k + 2))) ^ aOrder a * y)) +
              (a : ℝ)⁻¹ * ∑ y ∈ fib w, aBranch a (k + 1) (aSyrDensity a (k + 1)) y := by
          rw [Finset.sum_congr rfl (fun y _ => hstep y), Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
        have hterm1 : ∑ y ∈ fib w, aSyrDensity a (k + 2) ((2 : ZMod (a ^ (k + 2))) ^ aOrder a * y) =
            ∑ z ∈ fib ((2 : ZMod (a ^ (k + 1))) ^ aOrder a * w), aSyrDensity a (k + 2) z := by
          let σ : ZMod (a ^ (k + 2)) ≃ ZMod (a ^ (k + 2)) :=
            Equiv.ofBijective (fun y => (2 : ZMod (a ^ (k + 2))) ^ aOrder a * y)
              (Finite.injective_iff_bijective.mp fun y₁ y₂ hy => by
                have hmul : (2 : ZMod (a ^ (k + 2))) ^ aOrder a * (y₁ - y₂) = 0 := by
                  linear_combination hy
                exact sub_eq_zero.mp ((h2unit.mul_right_eq_zero).mp hmul))
          refine Finset.sum_nbij' (fun y => σ y) (fun z => σ.symm z) ?_ ?_ ?_ ?_ ?_
          · intro y hy
            simp only [fib, σ, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.ofBijective_apply] at hy ⊢
            rw [map_mul, map_pow, map_ofNat, hy]
          · intro z hz
            simp only [fib, σ, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
            have hmul := congrArg (ZMod.castHom (hdvd_pow (k + 1)) (ZMod (a ^ (k + 1)))) (σ.apply_symm_apply z)
            change ZMod.castHom (hdvd_pow (k + 1)) (ZMod (a ^ (k + 1)))
                ((2 : ZMod (a ^ (k + 2))) ^ aOrder a * σ.symm z) =
              ZMod.castHom (hdvd_pow (k + 1)) (ZMod (a ^ (k + 1))) z at hmul
            rw [map_mul, map_pow, map_ofNat, hz] at hmul
            have hu_w : IsUnit ((2 : ZMod (a ^ (k + 1))) ^ aOrder a) :=
              ((ZMod.isUnit_iff_coprime 2 (a ^ (k + 1))).mpr
                (Nat.Coprime.pow_right _ (a_pow_mul_inv_zmod_eq ha3 haOdd k 1))).pow _
            have hdiff : (2 : ZMod (a ^ (k + 1))) ^ aOrder a *
                (ZMod.castHom (hdvd_pow (k + 1)) (ZMod (a ^ (k + 1))) (σ.symm z) - w) = 0 := by
              linear_combination hmul
            exact sub_eq_zero.mp ((hu_w.mul_right_eq_zero).mp hdiff)
          · intro y _; exact σ.symm_apply_apply y
          · intro z _; exact σ.apply_symm_apply z
          · intro y _; rfl
        have hterm2 : (a : ℝ)⁻¹ * ∑ y ∈ fib w, aBranch a (k + 1) (aSyrDensity a (k + 1)) y =
            aBranch a k (aSyrDensity a k) w := by
          have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
          have hmod_fib : ∀ y ∈ fib w, y.val % a = w.val % a := by
            intro y hy
            simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hy
            have hdvd_a : a ∣ a ^ (k + 1) := dvd_pow_self a (Nat.succ_ne_zero k)
            have hπ := congrArg (ZMod.castHom hdvd_a (ZMod a)) hy
            rw [← RingHom.comp_apply, ZMod.castHom_comp] at hπ
            have hcast_eq : ∀ {N : ℕ} [NeZero N] (hN : a ∣ N) (z : ZMod N),
                (ZMod.castHom hN (ZMod a) z).val = z.val % a := fun {N} _ hN z => by
              have hz : z = ((z.val : ℕ) : ZMod N) := (ZMod.natCast_zmod_val z).symm
              conv_lhs => rw [hz]
              rw [map_natCast, ZMod.val_natCast]
            have hlhs := hcast_eq (dvd_trans hdvd_a (hdvd_pow (k + 1))) y
            have hrhs := hcast_eq hdvd_a w
            rw [hπ] at hlhs
            exact hlhs.symm.trans hrhs
          unfold aBranch
          rw [Finset.sum_comm]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hr : w.val % a = aResClass a r
          · have hif_eq : (∑ y ∈ fib w, if y.val % a = aResClass a r then
                  (a : ℝ) * (2 : ℝ)⁻¹ ^ (r.val + 1) * aSyrDensity a (k + 1) (aPreBranch a (k + 1) r y)
                else 0) =
                (a : ℝ) * (2 : ℝ)⁻¹ ^ (r.val + 1) *
                  ∑ y ∈ fib w, aSyrDensity a (k + 1) (aPreBranch a (k + 1) r y) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y hy => ?_
              simp only [hmod_fib y hy, hr, ↓reduceIte]
            rw [hif_eq]
            simp only [hr, ↓reduceIte]
            have hfib_bij : ∑ y ∈ fib w, aSyrDensity a (k + 1) (aPreBranch a (k + 1) r y) =
                ∑ z ∈ Finset.univ.filter (fun z : ZMod (a ^ (k + 1)) =>
                  ZMod.castHom (hdvd_pow k) (ZMod (a ^ k)) z = aPreBranch a k r w),
                  aSyrDensity a (k + 1) z := by
              let u₀ : ZMod (a ^ (k + 1)) :=
                ((2 ^ (r.val + 1) * (w.val / a) + (2 ^ (r.val + 1) * aResClass a r - 1) / a : ℕ) :
                  ZMod (a ^ (k + 1)))
              let φ : Fin a → ZMod (a ^ (k + 2)) := fun t =>
                ((w.val + t.val * a ^ (k + 1) : ℕ) : ZMod (a ^ (k + 2)))
              have hφ_mem : ∀ t : Fin a, φ t ∈ fib w := fun t => by
                simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, φ]
                rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
                  mul_zero, add_zero, ZMod.natCast_zmod_val]
              have hφ_inj : Function.Injective φ := fun t₁ t₂ ht => by
                apply Fin.ext
                have hlt1 : w.val + t₁.val * a ^ (k + 1) < a ^ (k + 2) := by
                  have hw := ZMod.val_lt w; have ht1 := t₁.isLt
                  have hpow : a ^ (k + 2) = a ^ (k + 1) * a := pow_succ a (k + 1)
                  nlinarith
                have hlt2 : w.val + t₂.val * a ^ (k + 1) < a ^ (k + 2) := by
                  have hw := ZMod.val_lt w; have ht2 := t₂.isLt
                  have hpow : a ^ (k + 2) = a ^ (k + 1) * a := pow_succ a (k + 1)
                  nlinarith
                have hval := congrArg ZMod.val ht
                simp only [φ, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval
                have hap : 0 < a ^ (k + 1) := Nat.pow_pos (by omega)
                exact Nat.eq_of_mul_eq_mul_right hap (by omega)
              have hφ_surj : ∀ y ∈ fib w, ∃ t : Fin a, φ t = y := fun y hy => by
                simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hy
                let ydiff : ZMod (a ^ (k + 2)) := y - (w.val : ZMod (a ^ (k + 2)))
                have hcast_diff : ZMod.castHom (hdvd_pow (k + 1)) (ZMod (a ^ (k + 1))) ydiff = 0 := by
                  dsimp only [ydiff]
                  rw [map_sub, map_natCast, hy, ZMod.natCast_zmod_val, sub_self]
                have hdvd_diff : a ^ (k + 1) ∣ ydiff.val := by
                  rw [← ZMod.natCast_eq_zero_iff]
                  have hdz : ydiff = ((ydiff.val : ℕ) : ZMod (a ^ (k + 2))) := (ZMod.natCast_zmod_val ydiff).symm
                  rw [← hcast_diff]
                  conv_rhs => rw [hdz]
                  rw [map_natCast]
                obtain ⟨q, hq⟩ := hdvd_diff
                have hq_lt : q < a := by
                  have hylt := ZMod.val_lt ydiff
                  have hpow : a ^ (k + 2) = a ^ (k + 1) * a := pow_succ a (k + 1)
                  nlinarith
                refine ⟨⟨q, hq_lt⟩, ?_⟩
                dsimp only [φ]
                have hy_eq : y = (w.val : ZMod (a ^ (k + 2))) + ydiff := by dsimp only [ydiff]; ring
                have hd_eq : ydiff = ((q * a ^ (k + 1) : ℕ) : ZMod (a ^ (k + 2))) := by
                  have hdz : ydiff = ((ydiff.val : ℕ) : ZMod (a ^ (k + 2))) := (ZMod.natCast_zmod_val ydiff).symm
                  rw [hq, mul_comm] at hdz
                  exact hdz
                rw [hy_eq, hd_eq]
                push_cast; rfl
              let ψ : Fin a → ZMod (a ^ (k + 1)) := fun t => aPreBranch a (k + 1) r (φ t)
              have hψ_eq : ∀ t : Fin a,
                  ψ t = u₀ + ((2 ^ (r.val + 1) * t.val * a ^ k : ℕ) : ZMod (a ^ (k + 1))) := fun t => by
                have hlt : w.val + t.val * a ^ (k + 1) < a ^ (k + 2) := by
                  have hw := ZMod.val_lt w; have ht1 := t.isLt
                  have hpow : a ^ (k + 2) = a ^ (k + 1) * a := pow_succ a (k + 1)
                  nlinarith
                have hdiv : (φ t).val / a = w.val / a + t.val * a ^ k := by
                  have hterm_eq : t.val * a ^ (k + 1) = t.val * a ^ k * a := by
                    rw [pow_succ a k, mul_assoc]
                  have hsum_div : (w.val + t.val * a ^ (k + 1)) / a =
                      (w.val + t.val * a ^ k * a) / a := by
                    rw [hterm_eq]
                  change ((w.val + t.val * a ^ (k + 1) : ℕ) : ZMod (a ^ (k + 2))).val / a = _
                  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, hsum_div,
                    Nat.add_mul_div_right _ _ (by omega : 0 < a)]
                unfold ψ aPreBranch
                rw [hdiv]
                dsimp only [u₀]
                push_cast; ring
              let fib_u := Finset.univ.filter (fun z : ZMod (a ^ (k + 1)) =>
                ZMod.castHom (hdvd_pow k) (ZMod (a ^ k)) z = aPreBranch a k r w)
              have hψ_mem : ∀ t : Fin a, ψ t ∈ fib_u := fun t => by
                simp only [fib_u, Finset.mem_filter, Finset.mem_univ, true_and]
                rw [hψ_eq t, map_add, map_natCast, map_natCast, Nat.cast_mul, ZMod.natCast_self,
                  mul_zero, add_zero]
                rfl
              have hψ_inj : Function.Injective ψ := fun t₁ t₂ ht => by
                rw [hψ_eq t₁, hψ_eq t₂, add_left_cancel_iff] at ht
                have hmod : 2 ^ (r.val + 1) * t₁.val * a ^ k ≡ 2 ^ (r.val + 1) * t₂.val * a ^ k [MOD a ^ (k + 1)] :=
                  (ZMod.natCast_eq_natCast_iff _ _ _).mp ht
                have hmod_a : 2 ^ (r.val + 1) * t₁.val ≡ 2 ^ (r.val + 1) * t₂.val [MOD a] := by
                  rw [Nat.ModEq] at hmod ⊢
                  rw [pow_succ' a k, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right] at hmod
                  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega : 0 < a)) hmod
                have hzeq : (2 : ZMod a) ^ (r.val + 1) * (t₁.val : ZMod a) =
                    (2 : ZMod a) ^ (r.val + 1) * (t₂.val : ZMod a) := by
                  have hc := (ZMod.natCast_eq_natCast_iff _ _ a).mpr hmod_a
                  push_cast at hc; exact hc
                have hu2 : IsUnit ((2 : ZMod a) ^ (r.val + 1)) :=
                  ((ZMod.isUnit_iff_coprime 2 a).mpr (a_pow_mul_inv_zmod_eq ha3 haOdd k 1)).pow _
                have htz : (t₁.val : ZMod a) = (t₂.val : ZMod a) := by
                  have hsub : (2 : ZMod a) ^ (r.val + 1) * ((t₁.val : ZMod a) - (t₂.val : ZMod a)) = 0 := by
                    linear_combination hzeq
                  exact sub_eq_zero.mp ((hu2.mul_right_eq_zero).mp hsub)
                have hte := (ZMod.natCast_eq_natCast_iff t₁.val t₂.val a).mp htz
                rw [Nat.ModEq, Nat.mod_eq_of_lt t₁.isLt, Nat.mod_eq_of_lt t₂.isLt] at hte
                exact Fin.ext hte
              have hψ_surj : ∀ z ∈ fib_u, ∃ t : Fin a, ψ t = z := fun z hz => by
                simp only [fib_u, Finset.mem_filter, Finset.mem_univ, true_and] at hz
                let zdiff : ZMod (a ^ (k + 1)) := z - u₀
                have hu₀_cast : ZMod.castHom (hdvd_pow k) (ZMod (a ^ k)) u₀ = aPreBranch a k r w := by
                  dsimp only [u₀, aPreBranch]; rw [map_natCast]
                have hcast_diff : ZMod.castHom (hdvd_pow k) (ZMod (a ^ k)) zdiff = 0 := by
                  dsimp only [zdiff]; rw [map_sub, hz, hu₀_cast, sub_self]
                have hdvd_diff : a ^ k ∣ zdiff.val := by
                  rw [← ZMod.natCast_eq_zero_iff]
                  have hdz : zdiff = ((zdiff.val : ℕ) : ZMod (a ^ (k + 1))) := (ZMod.natCast_zmod_val zdiff).symm
                  rw [← hcast_diff]
                  conv_rhs => rw [hdz]
                  rw [map_natCast]
                obtain ⟨q, hq⟩ := hdvd_diff
                have hq_lt : q < a := by
                  have hzlt := ZMod.val_lt zdiff
                  have hpow : a ^ (k + 1) = a ^ k * a := pow_succ a k
                  nlinarith
                have hu2 : IsUnit ((2 : ZMod a) ^ (r.val + 1)) :=
                  ((ZMod.isUnit_iff_coprime 2 a).mpr (a_pow_mul_inv_zmod_eq ha3 haOdd k 1)).pow _
                let tZ : ZMod a := ((2 : ZMod a) ^ (r.val + 1))⁻¹ * (q : ZMod a)
                refine ⟨⟨tZ.val, ZMod.val_lt tZ⟩, ?_⟩
                rw [hψ_eq]
                have ht_mod : (2 ^ (r.val + 1) * tZ.val : ℕ) ≡ q [MOD a] := by
                  rw [← ZMod.natCast_eq_natCast_iff]
                  push_cast
                  rw [ZMod.natCast_zmod_val]
                  dsimp only [tZ]
                  rw [← mul_assoc, ZMod.mul_inv_of_unit _ hu2, one_mul]
                have ht_pow : 2 ^ (r.val + 1) * tZ.val * a ^ k ≡ q * a ^ k [MOD a ^ (k + 1)] := by
                  rw [Nat.ModEq, pow_succ' a k, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right]
                  congr 1
                have hz_cast : ((2 ^ (r.val + 1) * tZ.val * a ^ k : ℕ) : ZMod (a ^ (k + 1))) = zdiff := by
                  have heq_cast := (ZMod.natCast_eq_natCast_iff _ _ (a ^ (k + 1))).mpr ht_pow
                  rw [heq_cast, mul_comm q (a ^ k), ← hq, ZMod.natCast_zmod_val]
                rw [hz_cast]
                dsimp only [zdiff]; ring
              calc ∑ y ∈ fib w, aSyrDensity a (k + 1) (aPreBranch a (k + 1) r y)
                  = ∑ t : Fin a, aSyrDensity a (k + 1) (ψ t) := by
                    symm
                    refine Finset.sum_nbij φ (fun t _ => hφ_mem t)
                      (fun t₁ _ t₂ _ h => hφ_inj h)
                      (fun y hy => by obtain ⟨t, ht⟩ := hφ_surj y hy; exact ⟨t, Finset.mem_univ t, ht⟩)
                      (fun _ _ => rfl)
                _ = ∑ z ∈ fib_u, aSyrDensity a (k + 1) z := by
                    refine Finset.sum_nbij ψ (fun t _ => hψ_mem t)
                      (fun t₁ _ t₂ _ h => hψ_inj h)
                      (fun z hz => by obtain ⟨t, ht⟩ := hψ_surj z hz; exact ⟨t, Finset.mem_univ t, ht⟩)
                      (fun _ _ => rfl)
            let fib_u : Finset (ZMod (a ^ (k + 1))) :=
              Finset.univ.filter (fun z : ZMod (a ^ (k + 1)) =>
                ZMod.castHom (hdvd_pow k) (ZMod (a ^ k)) z = aPreBranch a k r w)
            rw [hfib_bij]
            have hih := ih (aPreBranch a k r w)
            calc (a : ℝ)⁻¹ * ((a : ℝ) * (2 : ℝ)⁻¹ ^ (r.val + 1) * ∑ z ∈ fib_u, aSyrDensity a (k + 1) z)
                = (a : ℝ) * (2 : ℝ)⁻¹ ^ (r.val + 1) * ((a : ℝ)⁻¹ * ∑ z ∈ fib_u, aSyrDensity a (k + 1) z) := by
                  ring
              _ = (a : ℝ) * (2 : ℝ)⁻¹ ^ (r.val + 1) * aSyrDensity a k (aPreBranch a k r w) := by
                  rw [hih]
          · have hif_eq : (∑ y ∈ fib w, if y.val % a = aResClass a r then
                  (a : ℝ) * (2 : ℝ)⁻¹ ^ (r.val + 1) * aSyrDensity a (k + 1) (aPreBranch a (k + 1) r y)
                else 0) = 0 := by
              refine Finset.sum_eq_zero fun y hy => ?_
              have hnot : y.val % a ≠ aResClass a r := fun heq => hr ((hmod_fib y hy).symm.trans heq)
              simp only [hnot, ↓reduceIte]
            simp only [hr, ↓reduceIte, hif_eq, mul_zero]
        dsimp only [g]
        rw [hsum_split, hterm1, hterm2]
      have hdiff_eq : ∀ w : ZMod (a ^ (k + 1)),
          |g w - aSyrDensity a (k + 1) w| =
            (2 : ℝ)⁻¹ ^ aOrder a * |g ((2 : ZMod (a ^ (k + 1))) ^ aOrder a * w) -
              aSyrDensity a (k + 1) ((2 : ZMod (a ^ (k + 1))) ^ aOrder a * w)| := by
        intro w
        have hf_w := aSyrStep_functional_eq ha3 haOdd k (aSyrDensity a k) w
        have hstep_sub : g w - aSyrDensity a (k + 1) w =
            (2 : ℝ)⁻¹ ^ aOrder a * (g ((2 : ZMod (a ^ (k + 1))) ^ aOrder a * w) -
              aSyrDensity a (k + 1) ((2 : ZMod (a ^ (k + 1))) ^ aOrder a * w)) := by
          have hs := hg_feq w
          have h1 : aSyrDensity a (k + 1) w = aSyrStep a k (aSyrDensity a k) w := rfl
          have h2 : aSyrDensity a (k + 1) ((2 : ZMod (a ^ (k + 1))) ^ aOrder a * w) =
              aSyrStep a k (aSyrDensity a k) ((2 : ZMod (a ^ (k + 1))) ^ aOrder a * w) := rfl
          rw [hs, h1, hf_w, ← h2]
          ring
        rw [hstep_sub, abs_mul, abs_of_nonneg (by positivity)]
      have hu2k : IsUnit ((2 : ZMod (a ^ (k + 1))) ^ aOrder a) :=
        ((ZMod.isUnit_iff_coprime 2 (a ^ (k + 1))).mpr
          (Nat.Coprime.pow_right _ (a_pow_mul_inv_zmod_eq ha3 haOdd k 1))).pow _
      have hbij_w : Function.Bijective (fun w : ZMod (a ^ (k + 1)) => (2 : ZMod (a ^ (k + 1))) ^ aOrder a * w) :=
        Finite.injective_iff_bijective.mp fun w₁ w₂ hw => by
          have hmul : (2 : ZMod (a ^ (k + 1))) ^ aOrder a * (w₁ - w₂) = 0 := by linear_combination hw
          exact sub_eq_zero.mp ((hu2k.mul_right_eq_zero).mp hmul)
      have hsum_eq : ∑ w : ZMod (a ^ (k + 1)), |g w - aSyrDensity a (k + 1) w| =
          (2 : ℝ)⁻¹ ^ aOrder a * ∑ w : ZMod (a ^ (k + 1)), |g w - aSyrDensity a (k + 1) w| := by
        calc ∑ w : ZMod (a ^ (k + 1)), |g w - aSyrDensity a (k + 1) w|
            = ∑ w : ZMod (a ^ (k + 1)), (2 : ℝ)⁻¹ ^ aOrder a *
                |g ((2 : ZMod (a ^ (k + 1))) ^ aOrder a * w) -
                  aSyrDensity a (k + 1) ((2 : ZMod (a ^ (k + 1))) ^ aOrder a * w)| :=
              Finset.sum_congr rfl fun w _ => hdiff_eq w
          _ = (2 : ℝ)⁻¹ ^ aOrder a * ∑ w : ZMod (a ^ (k + 1)),
                |g ((2 : ZMod (a ^ (k + 1))) ^ aOrder a * w) -
                  aSyrDensity a (k + 1) ((2 : ZMod (a ^ (k + 1))) ^ aOrder a * w)| := by
              rw [← Finset.mul_sum]
          _ = (2 : ℝ)⁻¹ ^ aOrder a * ∑ w : ZMod (a ^ (k + 1)), |g w - aSyrDensity a (k + 1) w| := by
              congr 1
              exact Fintype.sum_bijective _ hbij_w _ _ (fun _ => rfl)
      have h1d_ne : 1 - (2 : ℝ)⁻¹ ^ aOrder a ≠ 0 := by
        have hd : 0 < aOrder a := aOrder_pos ha3 haOdd
        have : (2 : ℝ)⁻¹ ^ aOrder a < 1 := pow_lt_one₀ (by positivity) (by norm_num) hd.ne'
        linarith
      have hprod0 : (1 - (2 : ℝ)⁻¹ ^ aOrder a) * ∑ w : ZMod (a ^ (k + 1)), |g w - aSyrDensity a (k + 1) w| = 0 := by
        linarith
      have hsum0 : ∑ w : ZMod (a ^ (k + 1)), |g w - aSyrDensity a (k + 1) w| = 0 :=
        (mul_eq_zero.mp hprod0).resolve_left h1d_ne
      have hle : |g u - aSyrDensity a (k + 1) u| ≤ ∑ w : ZMod (a ^ (k + 1)), |g w - aSyrDensity a (k + 1) w| :=
        Finset.single_le_sum (fun w _ => abs_nonneg (g w - aSyrDensity a (k + 1) w))
          (Finset.mem_univ u)
      have habs0 : |g u - aSyrDensity a (k + 1) u| = 0 := le_antisymm (hsum0 ▸ hle) (abs_nonneg _)
      exact sub_eq_zero.mp (abs_eq_zero.mp habs0)
  unfold frostmanProb
  have hpow_mul : ((a ^ (m + 1) : ℕ) : ℝ)⁻¹ = ((a ^ m : ℕ) : ℝ)⁻¹ * (a : ℝ)⁻¹ := by
    rw [pow_succ', Nat.cast_mul, mul_inv]; ring
  rw [← Finset.mul_sum, hpow_mul, mul_assoc, hmain m x]

/-- Exact multi-level cylinder mass conservation for `ν_M^{(a)}` projecting onto `ZMod (a^k)`. -/
theorem frostmanProb_castHom_fiber {a : ℕ} (ha3 : 3 ≤ a) (haOdd : Odd a)
    {k M : ℕ} (hkM : k ≤ M) (x : ZMod (a ^ k)) :
    letI : NeZero (a ^ M) := neZero_pow_of_ge_three ha3 M
    ∑ y ∈ Finset.univ.filter (fun y : ZMod (a ^ M) =>
        ZMod.castHom (Nat.pow_dvd_pow a hkM) (ZMod (a ^ k)) y = x),
      frostmanProb a M y = frostmanProb a k x := by
  let : NeZero (a ^ k) := neZero_pow_of_ge_three ha3 k
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkM
  have hmain : ∀ d : ℕ, k ≤ k + d →
      letI : NeZero (a ^ (k + d)) := neZero_pow_of_ge_three ha3 (k + d)
      ∑ y ∈ Finset.univ.filter (fun y : ZMod (a ^ (k + d)) =>
          ZMod.castHom (Nat.pow_dvd_pow a (Nat.le_add_right k d)) (ZMod (a ^ k)) y = x),
        frostmanProb a (k + d) y = frostmanProb a k x := by
    intro d _
    induction d with
    | zero =>
      let : NeZero (a ^ (k + 0)) := neZero_pow_of_ge_three ha3 (k + 0)
      have hfil : Finset.univ.filter (fun y : ZMod (a ^ (k + 0)) =>
          ZMod.castHom (Nat.pow_dvd_pow a (Nat.le_add_right k 0)) (ZMod (a ^ k)) y = x) = {x} := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        have hcast : ZMod.castHom (Nat.pow_dvd_pow a (Nat.le_add_right k 0)) (ZMod (a ^ k)) y = y := by
          have hy : y = ((y.val : ℕ) : ZMod (a ^ (k + 0))) := (ZMod.natCast_zmod_val y).symm
          conv_lhs => rw [hy]; rw [map_natCast]
          exact ZMod.natCast_zmod_val y
        rw [hcast]
      rw [hfil, Finset.sum_singleton]; rfl
    | succ d ih =>
      let : NeZero (a ^ (k + d)) := neZero_pow_of_ge_three ha3 (k + d)
      let : NeZero (a ^ (k + (d + 1))) := neZero_pow_of_ge_three ha3 (k + (d + 1))
      have hk_le_kd : k ≤ k + d := Nat.le_add_right k d
      have hkd_le_succ : k + d ≤ k + (d + 1) := Nat.le_succ (k + d)
      let π₁ := ZMod.castHom (Nat.pow_dvd_pow a hk_le_kd) (ZMod (a ^ k))
      let π₂ := ZMod.castHom (Nat.pow_dvd_pow a hkd_le_succ) (ZMod (a ^ (k + d)))
      let π₁₂ := ZMod.castHom (Nat.pow_dvd_pow a (Nat.le_add_right k (d + 1))) (ZMod (a ^ k))
      have hcomp : ∀ y : ZMod (a ^ (k + (d + 1))), π₁₂ y = π₁ (π₂ y) := fun y => by
        dsimp only [π₁₂, π₁, π₂]
        rw [← RingHom.comp_apply, ZMod.castHom_comp]
      have hmaps : ∀ y ∈ Finset.univ.filter (fun y : ZMod (a ^ (k + (d + 1))) => π₁₂ y = x),
          π₂ y ∈ Finset.univ.filter (fun z : ZMod (a ^ (k + d)) => π₁ z = x) := by
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rw [← hcomp y]; exact hy
      have hgrp := Finset.sum_fiberwise_of_maps_to hmaps
        (fun y : ZMod (a ^ (k + (d + 1))) => frostmanProb a (k + (d + 1)) y)
      have hgrp_eq : ∑ y ∈ Finset.univ.filter (fun y : ZMod (a ^ (k + (d + 1))) => π₁₂ y = x),
            frostmanProb a (k + (d + 1)) y =
          ∑ z ∈ Finset.univ.filter (fun z : ZMod (a ^ (k + d)) => π₁ z = x),
            ∑ y ∈ Finset.univ.filter (fun y : ZMod (a ^ (k + (d + 1))) => π₂ y = z),
              frostmanProb a (k + (d + 1)) y := by
        rw [← hgrp]
        refine Finset.sum_congr rfl fun z hz => ?_
        congr 1
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, h2⟩ => h2, fun h2 => ⟨by rw [hcomp, h2]; exact (Finset.mem_filter.mp hz).2, h2⟩⟩
      rw [hgrp_eq]
      have hstep : ∀ z ∈ Finset.univ.filter (fun z : ZMod (a ^ (k + d)) => π₁ z = x),
          ∑ y ∈ Finset.univ.filter (fun y : ZMod (a ^ (k + (d + 1))) => π₂ y = z),
            frostmanProb a (k + (d + 1)) y = frostmanProb a (k + d) z := fun z _ =>
        frostmanProb_fiber_sum ha3 haOdd (k + d) z
      rw [Finset.sum_congr rfl hstep]
      exact ih (Nat.le_add_right k d)
  exact hmain d hkM

/-- **Measure-Theory-Free Finitary `a`-Adic Frostman–Hausdorff Dimension Sandwich (`[CO2]`, `[CJ2]`)**:
For EVERY odd `a ≥ 5` (prime OR composite, e.g. `a = 5, 7, 9, 15, ...`):
1. `0 < D_LB(a) ≤ D_UB(a) < 1`, where `D_LB(a) = log(2 - 2^{1 - ord_a(2)}) / log a` and `D_UB(a) = log 4 / log a`.
2. **Frostman Min-Entropy Lower Bound (`[CO2]`)**: `ν_m^{(a)}(y) ≤ a^{-m · D_LB(a)}` for ALL `m, y`, AND
   projective cylinder-cover Frostman bound `δ · a^{(D_LB(a) - s) k₀} ≤ ∑_{c ∈ C} a^{-s · c.depth}` for EVERY
   finite cylinder cover `C` of depths `k₀ ≤ c.depth ≤ M` capturing mass `δ`!
3. **Finitary Hausdorff Upper Bound (`[CJ2]`)**: For EVERY `s > log 4 / log a` and EVERY `s' > s`,
   the heavy level-`m` sets `S_m := {y : ν_m(y) ≥ a^{-m s}}` capture `1 - ρ^m → 1` mass (`ρ < 1`)
   while having `s'`-Hausdorff sum `≤ a^{-m(s' - s)} → 0`!
4. **Non-Unit Vanishing & Level-1 Support Cardinality**: `¬ Nat.Coprime y.val a ⇒ h_{m+1}^{(a)}(y) = 0`,
   and `#{y : ZMod a | h_1^{(a)}(y) ≠ 0} = ord_a(2)`. -/
theorem wall1_aad_frostman_hausdorff_sandwich {a : ℕ} (ha5 : 5 ≤ a) (haOdd : Odd a) :
    (0 < frostmanLB a ∧ frostmanLB a ≤ frostmanUB a ∧ frostmanUB a < 1) ∧
    (∀ (m : ℕ) (y : ZMod (a ^ m)), frostmanProb a m y ≤ (a : ℝ) ^ (-(m : ℝ) * frostmanLB a)) ∧
    (∀ (M k₀ : ℕ) (s : ℝ), s ≤ frostmanLB a →
      ∀ (C : Finset (Σ k : Fin (M + 1), ZMod (a ^ k.val))),
        (∀ c ∈ C, k₀ ≤ c.1.val) →
        (∑ c ∈ C, frostmanProb a c.1.val c.2) ≤
          (a : ℝ) ^ (-(k₀ : ℝ) * (frostmanLB a - s)) *
            ∑ c ∈ C, ((a : ℝ) ^ (-(c.1.val : ℝ))) ^ s) ∧
    (∀ {s s' : ℝ}, frostmanUB a < s → s < s' →
      ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
        Filter.Tendsto (fun m : ℕ => ρ ^ m) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun m : ℕ => (a : ℝ) ^ (-(m : ℝ) * (s' - s))) Filter.atTop (nhds 0) ∧
        ∀ m : ℕ,
          letI : NeZero (a ^ m) := neZero_pow_of_ge_three (by omega) m
          let S_m := Finset.univ.filter (fun y : ZMod (a ^ m) =>
            (a : ℝ) ^ (-(m : ℝ) * s) ≤ frostmanProb a m y)
          (∑ y ∈ S_mᶜ, frostmanProb a m y ≤ ρ ^ m) ∧
          ((S_m.card : ℝ) * ((a : ℝ) ^ (-(m : ℝ))) ^ s ≤ 1) ∧
          ((S_m.card : ℝ) * ((a : ℝ) ^ (-(m : ℝ))) ^ s' ≤ (a : ℝ) ^ (-(m : ℝ) * (s' - s)))) ∧
    ((∀ (m : ℕ) (y : ZMod (a ^ (m + 1))), ¬ Nat.Coprime y.val a → aSyrDensity a (m + 1) y = 0) ∧
      (letI : NeZero (a ^ 1) := neZero_pow_of_ge_three (by omega) 1
      (Finset.univ.filter (fun y : ZMod (a ^ 1) => aSyrDensity a 1 y ≠ 0)).card = aOrder a)) := by
  have hord := frostmanLB_pos_and_lt_UB_lt_one ha5 haOdd
  have hfr_pt : ∀ (m : ℕ) (y : ZMod (a ^ m)), frostmanProb a m y ≤ (a : ℝ) ^ (-(m : ℝ) * frostmanLB a) :=
    fun m y => (frostmanProb_le ha5 haOdd m y).2
  have hcover : ∀ (M k₀ : ℕ) (s : ℝ), s ≤ frostmanLB a →
      ∀ (C : Finset (Σ k : Fin (M + 1), ZMod (a ^ k.val))),
        (∀ c ∈ C, k₀ ≤ c.1.val) →
        (∑ c ∈ C, frostmanProb a c.1.val c.2) ≤
          (a : ℝ) ^ (-(k₀ : ℝ) * (frostmanLB a - s)) *
            ∑ c ∈ C, ((a : ℝ) ^ (-(c.1.val : ℝ))) ^ s := by
    intro M k₀ s hs C hk0
    have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c hc => ?_
    have hk_le : (k₀ : ℝ) ≤ (c.1.val : ℝ) := by exact_mod_cast hk0 c hc
    have hdiff_nn : 0 ≤ frostmanLB a - s := sub_nonneg.mpr hs
    have hexp_le : -(c.1.val : ℝ) * (frostmanLB a - s) ≤ -(k₀ : ℝ) * (frostmanLB a - s) := by
      nlinarith
    have ha_rpow_le : (a : ℝ) ^ (-(c.1.val : ℝ) * (frostmanLB a - s)) ≤
        (a : ℝ) ^ (-(k₀ : ℝ) * (frostmanLB a - s)) :=
      Real.rpow_le_rpow_of_exponent_le ha1 hexp_le
    have hsplit : (a : ℝ) ^ (-(c.1.val : ℝ) * frostmanLB a) =
        (a : ℝ) ^ (-(c.1.val : ℝ) * (frostmanLB a - s)) * ((a : ℝ) ^ (-(c.1.val : ℝ))) ^ s := by
      rw [← Real.rpow_mul ha_pos.le, ← Real.rpow_add ha_pos]
      congr 1; ring
    calc frostmanProb a c.1.val c.2
        ≤ (a : ℝ) ^ (-(c.1.val : ℝ) * frostmanLB a) := hfr_pt c.1.val c.2
      _ = (a : ℝ) ^ (-(c.1.val : ℝ) * (frostmanLB a - s)) * ((a : ℝ) ^ (-(c.1.val : ℝ))) ^ s := hsplit
      _ ≤ (a : ℝ) ^ (-(k₀ : ℝ) * (frostmanLB a - s)) * ((a : ℝ) ^ (-(c.1.val : ℝ))) ^ s :=
          mul_le_mul_of_nonneg_right ha_rpow_le (Real.rpow_nonneg (Real.rpow_nonneg ha_pos.le _) _)
  have hub : ∀ {s s' : ℝ}, frostmanUB a < s → s < s' →
      ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
        Filter.Tendsto (fun m : ℕ => ρ ^ m) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun m : ℕ => (a : ℝ) ^ (-(m : ℝ) * (s' - s))) Filter.atTop (nhds 0) ∧
        ∀ m : ℕ,
          letI : NeZero (a ^ m) := neZero_pow_of_ge_three (by omega) m
          let S_m := Finset.univ.filter (fun y : ZMod (a ^ m) =>
            (a : ℝ) ^ (-(m : ℝ) * s) ≤ frostmanProb a m y)
          (∑ y ∈ S_mᶜ, frostmanProb a m y ≤ ρ ^ m) ∧
          ((S_m.card : ℝ) * ((a : ℝ) ^ (-(m : ℝ))) ^ s ≤ 1) ∧
          ((S_m.card : ℝ) * ((a : ℝ) ^ (-(m : ℝ))) ^ s' ≤ (a : ℝ) ^ (-(m : ℝ) * (s' - s))) := by
    intro s s' hs_gt hss'
    have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    have ha1 : (1 : ℝ) < a := by exact_mod_cast (by omega : 1 < a)
    have hloga_pos : 0 < Real.log a := Real.log_pos ha1
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_lt1 : Real.log 2 < 1 := by
      have hexp : (2 : ℝ) < Real.exp 1 := by
        have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
          have := Real.add_one_le_exp (1 / 2 : ℝ); linarith
        have hsq : (9 / 4 : ℝ) ≤ (Real.exp (1 / 2 : ℝ)) ^ 2 := by nlinarith
        have heq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [heq] at hsq
        linarith
      calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) hexp
        _ = 1 := Real.log_exp 1
    let c : ℝ := s * Real.log a / Real.log 2
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hc_gt2 : 2 < c := by
      unfold frostmanUB at hs_gt
      rw [hlog4] at hs_gt
      have hs1 : 2 * Real.log 2 < s * Real.log a := (div_lt_iff₀ hloga_pos).mp hs_gt
      exact (lt_div_iff₀ hlog2_pos).mpr hs1
    let u : ℝ := min (Real.log 2 / 4) ((c - 2) / (4 * c))
    have hu_pos : 0 < u := lt_min (by linarith) (div_pos (by linarith) (by linarith))
    have hu_le1 : u ≤ Real.log 2 / 4 := min_le_left _ _
    have hu_le2 : u ≤ (c - 2) / (4 * c) := min_le_right _ _
    let q : ℝ := 1 - u / Real.log 2
    have hq_pos : 0 < q := by
      have hdiv_le : u / Real.log 2 ≤ 1 / 4 := (div_le_iff₀ hlog2_pos).mpr (by linarith [hu_le1])
      dsimp only [q]; linarith
    have hq_lt1 : q < 1 := by dsimp only [q]; linarith [div_pos hu_pos hlog2_pos]
    have h2q_lb : 1 - 2 * u ≤ (2 : ℝ) ^ q - 1 := by
      have h2eq : (2 : ℝ) ^ q = 2 * Real.exp (-u) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hmul : Real.log 2 * q = Real.log 2 + (-u) := by
          dsimp only [q]; field_simp [hlog2_pos.ne']; ring
        rw [hmul, Real.exp_add, Real.exp_log (by norm_num)]
      have hexp : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
      linarith
    have h12u_pos : 0 < 1 - 2 * u := by linarith
    have h2q_gt1 : 1 < (2 : ℝ) ^ q := by linarith
    have hexp_cu : (a : ℝ) ^ (-s * (1 - q)) ≤ (1 + c * u)⁻¹ := by
      have harg : Real.log a * (-s * (1 - q)) = -(c * u) := by
        dsimp only [q, c]; field_simp [hlog2_pos.ne']; ring
      rw [Real.rpow_def_of_pos ha_pos, harg, Real.exp_neg]
      exact inv_anti₀ (by linarith [mul_pos (by linarith : 0 < c) hu_pos]) (by linarith [Real.add_one_le_exp (c * u)])
    have hlt_inv : (1 + c * u)⁻¹ < 1 - 2 * u := by
      have hc_pos : 0 < 1 + c * u := by linarith [mul_pos (by linarith : 0 < c) hu_pos]
      have h1 : (1 - 2 * u) * (1 + c * u) = 1 + u * ((c - 2) - 2 * c * u) := by ring
      have h2 : 0 < (c - 2) - 2 * c * u := by
        have : 2 * c * u ≤ (c - 2) / 2 := by
          calc 2 * c * u ≤ 2 * c * ((c - 2) / (4 * c)) :=
                mul_le_mul_of_nonneg_left hu_le2 (by positivity)
            _ = (c - 2) / 2 := by field_simp [show (c : ℝ) ≠ 0 by linarith]; ring
        linarith
      have hprod : 1 < (1 - 2 * u) * (1 + c * u) := by linarith [mul_pos hu_pos h2]
      rw [inv_lt_comm₀ hc_pos h12u_pos]
      exact (inv_lt_iff_one_lt_mul₀ h12u_pos).mpr (by linarith [hprod])
    let ρ : ℝ := (a : ℝ) ^ (-s * (1 - q)) / ((2 : ℝ) ^ q - 1)
    have hρ_nn : 0 ≤ ρ := div_nonneg (Real.rpow_nonneg ha_pos.le _) (by linarith)
    have hρ_lt1 : ρ < 1 := by
      dsimp only [ρ]
      rw [div_lt_one (by linarith)]
      linarith
    have htend_ρ : Filter.Tendsto (fun m : ℕ => ρ ^ m) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt1
    have htend_a : Filter.Tendsto (fun m : ℕ => (a : ℝ) ^ (-(m : ℝ) * (s' - s))) Filter.atTop (nhds 0) := by
      let b : ℝ := (a : ℝ) ^ (-(s' - s))
      have hb_nn : 0 ≤ b := Real.rpow_nonneg ha_pos.le _
      have hb_lt1 : b < 1 := by
        dsimp only [b]
        rw [Real.rpow_def_of_pos ha_pos, Real.exp_lt_one_iff]
        nlinarith
      have hpow_eq : (fun m : ℕ => (a : ℝ) ^ (-(m : ℝ) * (s' - s))) = fun m : ℕ => b ^ m := by
        ext m; dsimp only [b]; rw [← Real.rpow_natCast ((a : ℝ) ^ (-(s' - s))) m, ← Real.rpow_mul ha_pos.le]
        congr 1; ring
      rw [hpow_eq]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one hb_nn hb_lt1
    refine ⟨ρ, hρ_nn, hρ_lt1, htend_ρ, htend_a, fun m => ?_⟩
    intro S_m
    let : NeZero (a ^ m) := neZero_pow_of_ge_three (by omega) m
    have hcomp_mass : ∑ y ∈ S_mᶜ, frostmanProb a m y ≤ ρ ^ m := by
      have hmom := aMoment_le_aGrowthRate_pow_of_le_one (by omega : 3 ≤ a) haOdd m hq_pos hq_lt1.le
      have hpt_le : ∀ y ∈ S_mᶜ,
          frostmanProb a m y ≤ (a : ℝ) ^ (-(m : ℝ) * s * (1 - q)) *
            (a : ℝ) ^ ((m : ℝ) * (1 - q)) * ((a ^ m : ℕ) : ℝ)⁻¹ * (aSyrDensity a m y) ^ q := by
        intro y hy
        simp only [S_m, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hy
        have hy_nn : 0 ≤ frostmanProb a m y := frostmanProb_nonneg (by omega) haOdd m y
        have hq_split : frostmanProb a m y = (frostmanProb a m y) ^ (1 - q) * (frostmanProb a m y) ^ q := by
          rw [← Real.rpow_add_of_nonneg hy_nn (by linarith) hq_pos.le, sub_add_cancel, Real.rpow_one]
        have h1_bd : (frostmanProb a m y) ^ (1 - q) ≤ ((a : ℝ) ^ (-(m : ℝ) * s)) ^ (1 - q) :=
          Real.rpow_le_rpow hy_nn hy.le (by linarith)
        have h2_bd : ((a : ℝ) ^ (-(m : ℝ) * s)) ^ (1 - q) = (a : ℝ) ^ (-(m : ℝ) * s * (1 - q)) := by
          rw [← Real.rpow_mul ha_pos.le]
        have h3_bd : (frostmanProb a m y) ^ q =
            (a : ℝ) ^ ((m : ℝ) * (1 - q)) * ((a ^ m : ℕ) : ℝ)⁻¹ * (aSyrDensity a m y) ^ q := by
          unfold frostmanProb
          rw [Real.mul_rpow (by positivity) (aSyrDensity_nonneg (by omega) haOdd m y)]
          have hpow_m : ((a ^ m : ℕ) : ℝ) = (a : ℝ) ^ (m : ℝ) := by
            push_cast; rw [Real.rpow_natCast]
          rw [hpow_m, Real.inv_rpow (Real.rpow_nonneg ha_pos.le _), ← Real.rpow_mul ha_pos.le,
            ← Real.rpow_neg ha_pos.le]
          calc ((a : ℝ) ^ (-((m : ℝ) * q)) * (aSyrDensity a m y) ^ q)
              = ((a : ℝ) ^ ((m : ℝ) * (1 - q)) * ((a : ℝ) ^ (m : ℝ))⁻¹) * (aSyrDensity a m y) ^ q := by
                have hinv : ((a : ℝ) ^ (m : ℝ))⁻¹ = (a : ℝ) ^ (-(m : ℝ)) := (Real.rpow_neg ha_pos.le _).symm
                rw [hinv, ← Real.rpow_add ha_pos]
                congr 2; ring
            _ = (a : ℝ) ^ ((m : ℝ) * (1 - q)) * ((a : ℝ) ^ (m : ℝ))⁻¹ * (aSyrDensity a m y) ^ q := by
                ring
        calc frostmanProb a m y
            = (frostmanProb a m y) ^ (1 - q) * (frostmanProb a m y) ^ q := hq_split
          _ ≤ (a : ℝ) ^ (-(m : ℝ) * s * (1 - q)) * (frostmanProb a m y) ^ q :=
              mul_le_mul_of_nonneg_right (h1_bd.trans_eq h2_bd) (Real.rpow_nonneg hy_nn _)
          _ = (a : ℝ) ^ (-(m : ℝ) * s * (1 - q)) *
                (a : ℝ) ^ ((m : ℝ) * (1 - q)) * ((a ^ m : ℕ) : ℝ)⁻¹ * (aSyrDensity a m y) ^ q := by
              rw [h3_bd]; ring
      calc ∑ y ∈ S_mᶜ, frostmanProb a m y
          ≤ ∑ y ∈ S_mᶜ, (a : ℝ) ^ (-(m : ℝ) * s * (1 - q)) *
              (a : ℝ) ^ ((m : ℝ) * (1 - q)) * ((a ^ m : ℕ) : ℝ)⁻¹ * (aSyrDensity a m y) ^ q :=
            Finset.sum_le_sum fun y hy => hpt_le y hy
        _ ≤ ∑ y : ZMod (a ^ m), (a : ℝ) ^ (-(m : ℝ) * s * (1 - q)) *
              (a : ℝ) ^ ((m : ℝ) * (1 - q)) * ((a ^ m : ℕ) : ℝ)⁻¹ * (aSyrDensity a m y) ^ q :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => by
              exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg ha_pos.le _)
                (Real.rpow_nonneg ha_pos.le _)) (by positivity))
                (Real.rpow_nonneg (aSyrDensity_nonneg (by omega) haOdd m y) _)
        _ = (a : ℝ) ^ (-(m : ℝ) * s * (1 - q)) * (a : ℝ) ^ ((m : ℝ) * (1 - q)) * aMoment a m q := by
            have hpull : ∀ y : ZMod (a ^ m),
                (a : ℝ) ^ (-(m : ℝ) * s * (1 - q)) * (a : ℝ) ^ ((m : ℝ) * (1 - q)) *
                  ((a ^ m : ℕ) : ℝ)⁻¹ * (aSyrDensity a m y) ^ q =
                ((a : ℝ) ^ (-(m : ℝ) * s * (1 - q)) * (a : ℝ) ^ ((m : ℝ) * (1 - q))) *
                  (((a ^ m : ℕ) : ℝ)⁻¹ * (aSyrDensity a m y) ^ q) := fun y => by ring
            rw [Finset.sum_congr rfl (fun y _ => hpull y), ← Finset.mul_sum]
            unfold aMoment aHaarAvg
            rw [← Finset.mul_sum]
        _ ≤ (a : ℝ) ^ (-(m : ℝ) * s * (1 - q)) * (a : ℝ) ^ ((m : ℝ) * (1 - q)) * (aGrowthRate a q) ^ m :=
            mul_le_mul_of_nonneg_left hmom (mul_nonneg (Real.rpow_nonneg ha_pos.le _) (Real.rpow_nonneg ha_pos.le _))
        _ = ρ ^ m := by
            unfold aGrowthRate
            dsimp only [ρ]
            rw [div_pow, div_pow, ← Real.rpow_natCast ((a : ℝ) ^ (q - 1)) m, ← Real.rpow_mul ha_pos.le,
              ← Real.rpow_natCast ((a : ℝ) ^ (-s * (1 - q))) m, ← Real.rpow_mul ha_pos.le]
            have hexp1 : (a : ℝ) ^ (-(m : ℝ) * s * (1 - q)) * (a : ℝ) ^ ((m : ℝ) * (1 - q)) *
                (a : ℝ) ^ ((q - 1) * (m : ℝ)) = (a : ℝ) ^ (-s * (1 - q) * (m : ℝ)) := by
              rw [← Real.rpow_add ha_pos, ← Real.rpow_add ha_pos]
              congr 1; ring
            calc (a : ℝ) ^ (-(m : ℝ) * s * (1 - q)) * (a : ℝ) ^ ((m : ℝ) * (1 - q)) *
                  ((a : ℝ) ^ ((q - 1) * (m : ℝ)) / ((2 : ℝ) ^ q - 1) ^ m)
                = ((a : ℝ) ^ (-(m : ℝ) * s * (1 - q)) * (a : ℝ) ^ ((m : ℝ) * (1 - q)) *
                    (a : ℝ) ^ ((q - 1) * (m : ℝ))) / ((2 : ℝ) ^ q - 1) ^ m := by ring
              _ = (a : ℝ) ^ (-s * (1 - q) * (m : ℝ)) / ((2 : ℝ) ^ q - 1) ^ m := by rw [hexp1]
    have hcard_bd1 : (S_m.card : ℝ) * ((a : ℝ) ^ (-(m : ℝ))) ^ s ≤ 1 := by
      have hrpow_s : ((a : ℝ) ^ (-(m : ℝ))) ^ s = (a : ℝ) ^ (-(m : ℝ) * s) := by
        rw [← Real.rpow_mul ha_pos.le]
      rw [hrpow_s]
      calc (S_m.card : ℝ) * (a : ℝ) ^ (-(m : ℝ) * s)
          = ∑ _y ∈ S_m, (a : ℝ) ^ (-(m : ℝ) * s) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ S_m, frostmanProb a m y := by
            refine Finset.sum_le_sum fun y hy => ?_
            exact (Finset.mem_filter.mp hy).2
        _ ≤ ∑ y : ZMod (a ^ m), frostmanProb a m y :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ =>
              frostmanProb_nonneg (by omega) haOdd m y
        _ = 1 := frostmanProb_sum_one (by omega) haOdd m
    have hcard_bd2 : (S_m.card : ℝ) * ((a : ℝ) ^ (-(m : ℝ))) ^ s' ≤ (a : ℝ) ^ (-(m : ℝ) * (s' - s)) := by
      have hsplit : ((a : ℝ) ^ (-(m : ℝ))) ^ s' =
          ((a : ℝ) ^ (-(m : ℝ))) ^ s * (a : ℝ) ^ (-(m : ℝ) * (s' - s)) := by
        rw [← Real.rpow_mul ha_pos.le, ← Real.rpow_mul ha_pos.le, ← Real.rpow_add ha_pos]
        congr 1; ring
      rw [hsplit, ← mul_assoc]
      calc ((S_m.card : ℝ) * ((a : ℝ) ^ (-(m : ℝ))) ^ s) * (a : ℝ) ^ (-(m : ℝ) * (s' - s))
          ≤ 1 * (a : ℝ) ^ (-(m : ℝ) * (s' - s)) :=
            mul_le_mul_of_nonneg_right hcard_bd1 (Real.rpow_nonneg ha_pos.le _)
        _ = (a : ℝ) ^ (-(m : ℝ) * (s' - s)) := one_mul _
    exact ⟨hcomp_mass, hcard_bd1, hcard_bd2⟩
  exact ⟨hord, hfr_pt, hcover, hub, fun m y => frostman_nonunit_vanishing (by omega) haOdd m y,
    aSyrDensity_one_support_card (by omega) haOdd⟩

/-- Universal `[CS3]` affine multiplier shift `(A_{a,1} f)(y) := f(a y + 1)` on `ZMod m → ℝ`. -/
def affineMulOp (a m : ℕ) (f : ZMod m → ℝ) (y : ZMod m) : ℝ :=
  f ((a : ZMod m) * y + 1)

/-- Pure unit-translation shift `(T_{+1} f)(z) := f(z + 1)` on `ZMod m → ℝ` (independent of `a`!). -/
def shiftAddOneOp (m : ℕ) (f : ZMod m → ℝ) (z : ZMod m) : ℝ :=
  f (z + 1)

/-- Generalized `a`-multiplier Syracuse operator `K_m^{(a)} := A_{a,1} ∘ G_m` on `ZMod m → ℝ`. -/
noncomputable def syrOpGen (a m : ℕ) (f : ZMod m → ℝ) (y : ZMod m) : ℝ :=
  affineMulOp a m (geomAvgOp m f) y

theorem syrOpGen_three_eq_syrOp (m : ℕ) : syrOpGen 3 m = syrOp m := by
  funext f y; rfl

/-- Exact 1-line `[CS3]` unitary conjugation identity:
`(K_m^{(a)})^2 f = (G_m ∘ T_{+1} ∘ G_m f) ∘ (y ↦ a^2 y + a)`, proving that for EVERY
pair `a, b` coprime to `m`, `‖(K_m^{(a)})^2 f‖_2 = ‖(K_m^{(b)})^2 f‖_2` on ALL `f` (in particular `L^2_0`)! -/
theorem wall1_syrOpGen_twoStep_conjugation (m : ℕ) :
    (∀ a : ℕ, ∀ f : ZMod m → ℝ, ∀ y : ZMod m,
      syrOpGen a m (syrOpGen a m f) y =
        geomAvgOp m (shiftAddOneOp m (geomAvgOp m f)) ((a : ZMod m) ^ 2 * y + a)) ∧
    (∀ [NeZero m] {a b : ℕ}, Nat.Coprime a m → Nat.Coprime b m → ∀ f : ZMod m → ℝ,
      l2NormSq m (syrOpGen a m (syrOpGen a m f)) =
        l2NormSq m (geomAvgOp m (shiftAddOneOp m (geomAvgOp m f))) ∧
      l2NormSq m (syrOpGen a m (syrOpGen a m f)) =
        l2NormSq m (syrOpGen b m (syrOpGen b m f)) ∧
      l2Norm m (syrOpGen a m (syrOpGen a m f)) =
        l2Norm m (syrOpGen b m (syrOpGen b m f))) ∧
    (∀ [NeZero m] {a : ℕ}, Nat.Coprime 2 m → Nat.Coprime a m → ∀ f : ZMod m → ℝ,
      ∑ y : ZMod m, syrOpGen a m f y = ∑ x : ZMod m, f x) := by
  have hgeom_mul : ∀ (c : ZMod m) (g : ZMod m → ℝ) (z : ZMod m),
      geomAvgOp m (fun x => g (c * x)) z = geomAvgOp m g (c * z) := by
    intro c g z
    unfold geomAvgOp
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_left_comm]
  have hconj : ∀ a : ℕ, ∀ f : ZMod m → ℝ, ∀ y : ZMod m,
      syrOpGen a m (syrOpGen a m f) y =
        geomAvgOp m (shiftAddOneOp m (geomAvgOp m f)) ((a : ZMod m) ^ 2 * y + a) := by
    intro a f y
    unfold syrOpGen affineMulOp
    have heq : (fun x : ZMod m => geomAvgOp m f ((a : ZMod m) * x + 1)) =
        fun x : ZMod m => shiftAddOneOp m (geomAvgOp m f) ((a : ZMod m) * x) := rfl
    rw [heq, hgeom_mul (a : ZMod m) (shiftAddOneOp m (geomAvgOp m f)) ((a : ZMod m) * y + 1)]
    congr 1
    ring
  refine ⟨hconj, ?_, ?_⟩
  · intro _ a b ha hb f
    have hnorm : ∀ {c : ℕ}, Nat.Coprime c m →
        l2NormSq m (syrOpGen c m (syrOpGen c m f)) =
          l2NormSq m (geomAvgOp m (shiftAddOneOp m (geomAvgOp m f))) := by
      intro c hc
      have hunit : IsUnit ((c : ZMod m) ^ 2) :=
        ((ZMod.isUnit_iff_coprime c m).mpr hc).pow 2
      have hbij : Function.Bijective (fun y : ZMod m => (c : ZMod m) ^ 2 * y + c) :=
        Finite.injective_iff_bijective.mp fun y₁ y₂ hy => by
          have hmul : (c : ZMod m) ^ 2 * (y₁ - y₂) = 0 := by linear_combination hy
          exact sub_eq_zero.mp ((hunit.mul_right_eq_zero).mp hmul)
      unfold l2NormSq
      have hfn : (fun y : ZMod m => (syrOpGen c m (syrOpGen c m f) y) ^ 2) =
          fun y : ZMod m => (geomAvgOp m (shiftAddOneOp m (geomAvgOp m f)) ((c : ZMod m) ^ 2 * y + c)) ^ 2 := by
        ext y; rw [hconj c f y]
      rw [hfn]
      exact Fintype.sum_bijective (fun y : ZMod m => (c : ZMod m) ^ 2 * y + c) hbij _ _ (fun _ => rfl)
    have hna := hnorm ha
    have hnb := hnorm hb
    refine ⟨hna, hna.trans hnb.symm, ?_⟩
    unfold l2Norm
    rw [hna, hnb]
  · intro _ a h2 ha f
    have haff : ∀ g : ZMod m → ℝ, ∑ y : ZMod m, affineMulOp a m g y = ∑ z : ZMod m, g z := by
      intro g
      have hunit : IsUnit (a : ZMod m) := (ZMod.isUnit_iff_coprime a m).mpr ha
      have hbij : Function.Bijective (fun y : ZMod m => (a : ZMod m) * y + 1) :=
        Finite.injective_iff_bijective.mp fun y₁ y₂ hy => by
          have hmul : (a : ZMod m) * (y₁ - y₂) = 0 := by linear_combination hy
          exact sub_eq_zero.mp ((hunit.mul_right_eq_zero).mp hmul)
      exact Fintype.sum_bijective (fun y : ZMod m => (a : ZMod m) * y + 1) hbij _ _ (fun _ => rfl)
    have hgeom_sum : ∑ z : ZMod m, geomAvgOp m f z = ∑ x : ZMod m, f x := by
      unfold geomAvgOp
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hunit2 : IsUnit (2 : ZMod m) := (ZMod.isUnit_iff_coprime 2 m).mpr h2
      have hd : 0 < syrOrder m := by
        rcases hunit2 with ⟨u, hu⟩
        unfold syrOrder; rw [← hu, orderOf_units]; exact orderOf_pos u
      have hterm : ∀ r : Fin (syrOrder m),
          ∑ z : ZMod m, (2 : ℝ)⁻¹ ^ (r.val + 1) * f ((2 : ZMod m)⁻¹ ^ (r.val + 1) * z) =
            (2 : ℝ)⁻¹ ^ (r.val + 1) * ∑ x : ZMod m, f x := fun r => by
        have hur : IsUnit ((2 : ZMod m)⁻¹ ^ (r.val + 1)) :=
          isUnit_iff_exists_inv.mpr ⟨(2 : ZMod m) ^ (r.val + 1), by
            rw [mul_comm, ← mul_pow, ZMod.mul_inv_of_unit _ hunit2, one_pow]⟩
        have hbij : Function.Bijective (fun z : ZMod m => (2 : ZMod m)⁻¹ ^ (r.val + 1) * z) :=
          Finite.injective_iff_bijective.mp fun z₁ z₂ hz => by
            have hmul : (2 : ZMod m)⁻¹ ^ (r.val + 1) * (z₁ - z₂) = 0 := by linear_combination hz
            exact sub_eq_zero.mp ((hur.mul_right_eq_zero).mp hmul)
        rw [← Finset.mul_sum]
        congr 1
        exact Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)
      simp_rw [hterm, ← Finset.sum_mul, ← mul_assoc]
      have h1m : (1 - (2 : ℝ)⁻¹ ^ syrOrder m) ≠ 0 := by
        have : (2 : ℝ)⁻¹ ^ syrOrder m < 1 := pow_lt_one₀ (by positivity) (by norm_num) hd.ne'
        linarith
      have hgeo : ∑ r : Fin (syrOrder m), (2 : ℝ)⁻¹ ^ (r.val + 1) =
          1 - (2 : ℝ)⁻¹ ^ syrOrder m := by
        rw [Fin.sum_univ_eq_sum_range (fun r : ℕ => (2 : ℝ)⁻¹ ^ (r + 1))]
        have hpull : (∑ r ∈ Finset.range (syrOrder m), (2 : ℝ)⁻¹ ^ (r + 1)) =
            (2 : ℝ)⁻¹ * ∑ r ∈ Finset.range (syrOrder m), (2 : ℝ)⁻¹ ^ r := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by rw [pow_succ']
        rw [hpull, geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1) (syrOrder m)]
        ring
      rw [hgeo, inv_mul_cancel₀ h1m, one_mul]
    unfold syrOpGen
    rw [haff, hgeom_sum]

/-! ### Part 4C: Coherent Dyadic Wave-Packet Theorem (`[CQ3]`: `lim_{m → ∞} ‖K_m^k|_{L^2_0}‖_2 = 1`) -/

private theorem sum_range_add' {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a b : ℕ) :
    ∑ i ∈ Finset.range (a + b), f i = ∑ i ∈ Finset.range a, f i + ∑ i ∈ Finset.range b, f (a + i) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, Finset.sum_range_succ, Finset.sum_range_succ, ih, add_assoc]

private theorem complex_re_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.add_re, ih]

private theorem complex_im_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.add_im, ih]

private theorem syrOp_smul (m : ℕ) (c : ℝ) (f : ZMod m → ℝ) (y : ZMod m) :
    syrOp m (fun x => c * f x) y = c * syrOp m f y := by
  unfold syrOp
  have hterm : ∀ r : Fin (syrOrder m),
      (2 : ℝ)⁻¹ ^ (r.val + 1) * (c * f ((2 : ZMod m)⁻¹ ^ (r.val + 1) * (3 * y + 1))) =
        c * ((2 : ℝ)⁻¹ ^ (r.val + 1) * f ((2 : ZMod m)⁻¹ ^ (r.val + 1) * (3 * y + 1))) := fun r => by ring
  rw [Finset.sum_congr rfl fun r _ => hterm r, ← Finset.mul_sum]
  ring

private theorem syrOpIter_smul (m k : ℕ) (c : ℝ) (f : ZMod m → ℝ) :
    syrOpIter m k (fun x => c * f x) = fun y => c * syrOpIter m k f y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext y
    change syrOp m (syrOpIter m k (fun x => c * f x)) y = c * syrOp m (syrOpIter m k f) y
    rw [ih, syrOp_smul]

private theorem syrOpIter_l2Norm_le {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6) [NeZero m]
    (k : ℕ) (f : ZMod m → ℝ) :
    l2Norm m (syrOpIter m k f) ≤ l2Norm m f := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (syrOp_l2Norm_le hm5 hm6 _).trans ih

private noncomputable def syrOpC (m : ℕ) (φ : ZMod m → ℂ) (y : ZMod m) : ℂ :=
  ((1 - (2 : ℝ)⁻¹ ^ syrOrder m : ℝ)⁻¹ : ℂ) *
    ∑ r : Fin (syrOrder m), (((2 : ℝ)⁻¹ ^ (r.val + 1) : ℝ) : ℂ) *
      φ ((2 : ZMod m)⁻¹ ^ (r.val + 1) * (3 * y + 1))

private noncomputable def syrOpIterC (m : ℕ) : ℕ → (ZMod m → ℂ) → (ZMod m → ℂ)
  | 0, φ => φ
  | k + 1, φ => syrOpC m (syrOpIterC m k φ)

private noncomputable def l2NormSqC (m : ℕ) [NeZero m] (φ : ZMod m → ℂ) : ℝ :=
  ∑ x : ZMod m, ‖φ x‖ ^ 2

private noncomputable def l2NormC (m : ℕ) [NeZero m] (φ : ZMod m → ℂ) : ℝ :=
  Real.sqrt (l2NormSqC m φ)

private theorem syrOpC_re (m : ℕ) (φ : ZMod m → ℂ) (y : ZMod m) :
    (syrOpC m φ y).re = syrOp m (fun x => (φ x).re) y := by
  unfold syrOpC syrOp
  rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, complex_re_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Complex.re_ofReal_mul]

private theorem syrOpC_im (m : ℕ) (φ : ZMod m → ℂ) (y : ZMod m) :
    (syrOpC m φ y).im = syrOp m (fun x => (φ x).im) y := by
  unfold syrOpC syrOp
  rw [← Complex.ofReal_inv, Complex.im_ofReal_mul, complex_im_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Complex.im_ofReal_mul]

private theorem syrOpIterC_re (m k : ℕ) (φ : ZMod m → ℂ) (y : ZMod m) :
    (syrOpIterC m k φ y).re = syrOpIter m k (fun x => (φ x).re) y := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    change (syrOpC m (syrOpIterC m k φ) y).re = syrOp m (syrOpIter m k (fun x => (φ x).re)) y
    rw [syrOpC_re]
    congr 1
    ext x
    exact ih x

private theorem syrOpIterC_im (m k : ℕ) (φ : ZMod m → ℂ) (y : ZMod m) :
    (syrOpIterC m k φ y).im = syrOpIter m k (fun x => (φ x).im) y := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    change (syrOpC m (syrOpIterC m k φ) y).im = syrOp m (syrOpIter m k (fun x => (φ x).im)) y
    rw [syrOpC_im]
    congr 1
    ext x
    exact ih x

private theorem l2NormSqC_eq_re_add_im (m : ℕ) [NeZero m] (φ : ZMod m → ℂ) :
    l2NormSqC m φ = l2NormSq m (fun x => (φ x).re) + l2NormSq m (fun x => (φ x).im) := by
  unfold l2NormSqC l2NormSq
  have hterm : ∀ x : ZMod m, ‖φ x‖ ^ 2 = (φ x).re ^ 2 + (φ x).im ^ 2 := fun x => by
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
  rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_add_distrib]

private theorem l2NormC_nonneg (m : ℕ) [NeZero m] (φ : ZMod m → ℂ) : 0 ≤ l2NormC m φ :=
  Real.sqrt_nonneg _

private theorem l2NormSqC_nonneg (m : ℕ) [NeZero m] (φ : ZMod m → ℂ) : 0 ≤ l2NormSqC m φ := by
  unfold l2NormSqC
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem l2NormC_syrOpC_le {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6) [NeZero m]
    (φ : ZMod m → ℂ) :
    l2NormC m (syrOpC m φ) ≤ l2NormC m φ := by
  unfold l2NormC
  refine Real.sqrt_le_sqrt ?_
  rw [l2NormSqC_eq_re_add_im, l2NormSqC_eq_re_add_im]
  have hre_fn : (fun x : ZMod m => (syrOpC m φ x).re) = syrOp m (fun x => (φ x).re) :=
    funext (syrOpC_re m φ)
  have him_fn : (fun x : ZMod m => (syrOpC m φ x).im) = syrOp m (fun x => (φ x).im) :=
    funext (syrOpC_im m φ)
  rw [hre_fn, him_fn]
  exact add_le_add (syrOp_l2NormSq_le hm5 hm6 _) (syrOp_l2NormSq_le hm5 hm6 _)

private theorem l2NormC_syrOpIterC_le {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6) [NeZero m]
    (k : ℕ) (φ : ZMod m → ℂ) :
    l2NormC m (syrOpIterC m k φ) ≤ l2NormC m φ := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (l2NormC_syrOpC_le hm5 hm6 _).trans ih

private theorem l2NormC_add_le (m : ℕ) [NeZero m] (φ ψ : ZMod m → ℂ) :
    l2NormC m (fun y => φ y + ψ y) ≤ l2NormC m φ + l2NormC m ψ := by
  unfold l2NormC
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod m))
    (fun y => ‖φ y‖) (fun y => ‖ψ y‖)
  have hinner : ∑ y : ZMod m, ‖φ y‖ * ‖ψ y‖ ≤ l2NormC m φ * l2NormC m ψ := by
    have hnn : 0 ≤ l2NormC m φ * l2NormC m ψ := mul_nonneg (l2NormC_nonneg m φ) (l2NormC_nonneg m ψ)
    calc ∑ y : ZMod m, ‖φ y‖ * ‖ψ y‖
        ≤ Real.sqrt ((∑ y : ZMod m, ‖φ y‖ * ‖ψ y‖) ^ 2) := Real.le_sqrt_of_sq_le le_rfl
      _ ≤ Real.sqrt (l2NormSqC m φ * l2NormSqC m ψ) := Real.sqrt_le_sqrt hcs
      _ = Real.sqrt (l2NormSqC m φ) * Real.sqrt (l2NormSqC m ψ) :=
          Real.sqrt_mul (l2NormSqC_nonneg m φ) _
  have hsq : l2NormSqC m (fun y => φ y + ψ y) ≤ (l2NormC m φ + l2NormC m ψ) ^ 2 := by
    calc l2NormSqC m (fun y => φ y + ψ y)
        = ∑ y : ZMod m, ‖φ y + ψ y‖ ^ 2 := rfl
      _ ≤ ∑ y : ZMod m, (‖φ y‖ + ‖ψ y‖) ^ 2 := by
          refine Finset.sum_le_sum fun y _ => ?_
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (φ y) (ψ y)) 2
      _ = l2NormSqC m φ + 2 * (∑ y : ZMod m, ‖φ y‖ * ‖ψ y‖) + l2NormSqC m ψ := by
          have hexp : ∀ y : ZMod m, (‖φ y‖ + ‖ψ y‖) ^ 2 =
              ‖φ y‖ ^ 2 + 2 * (‖φ y‖ * ‖ψ y‖) + ‖ψ y‖ ^ 2 := fun y => by ring
          rw [Finset.sum_congr rfl fun y _ => hexp y, Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum]
          rfl
      _ ≤ l2NormSqC m φ + 2 * (l2NormC m φ * l2NormC m ψ) + l2NormSqC m ψ := by linarith
      _ = (l2NormC m φ + l2NormC m ψ) ^ 2 := by
          unfold l2NormC
          rw [add_sq, Real.sq_sqrt (l2NormSqC_nonneg m φ), Real.sq_sqrt (l2NormSqC_nonneg m ψ)]
          ring
  calc Real.sqrt (l2NormSqC m (fun y => φ y + ψ y))
      ≤ Real.sqrt ((l2NormC m φ + l2NormC m ψ) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = l2NormC m φ + l2NormC m ψ :=
        Real.sqrt_sq (add_nonneg (l2NormC_nonneg m φ) (l2NormC_nonneg m ψ))

private theorem l2NormC_sub_le (m : ℕ) [NeZero m] (φ ψ : ZMod m → ℂ) :
    l2NormC m (fun y => φ y - ψ y) ≤ l2NormC m φ + l2NormC m ψ := by
  have hsub : (fun y => φ y - ψ y) = (fun y => φ y + (-ψ y)) := by ext y; ring
  have hneg : l2NormC m (fun y => -ψ y) = l2NormC m ψ := by
    unfold l2NormC l2NormSqC
    congr 1
    refine Finset.sum_congr rfl fun y _ => by rw [norm_neg]
  rw [hsub]
  exact (l2NormC_add_le m φ (fun y => -ψ y)).trans_eq (by rw [hneg])

private theorem l2NormC_ge_sub (m : ℕ) [NeZero m] (φ ψ : ZMod m → ℂ) :
    l2NormC m ψ - l2NormC m (fun y => φ y - ψ y) ≤ l2NormC m φ := by
  have hadd : ψ = (fun y => φ y + (ψ y - φ y)) := by ext y; ring
  have hneg : l2NormC m (fun y => ψ y - φ y) = l2NormC m (fun y => φ y - ψ y) := by
    unfold l2NormC l2NormSqC
    congr 1
    refine Finset.sum_congr rfl fun y _ => by rw [norm_sub_rev]
  have hle := l2NormC_add_le m φ (fun y => ψ y - φ y)
  rw [← hadd, hneg] at hle
  linarith

private theorem l2NormC_sum_le {ι : Type*} (m : ℕ) [NeZero m] (s : Finset ι)
    (F : ι → ZMod m → ℂ) :
    l2NormC m (fun y => ∑ i ∈ s, F i y) ≤ ∑ i ∈ s, l2NormC m (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : l2NormC m (fun _ => (0 : ℂ)) = 0 := by
      unfold l2NormC l2NormSqC; simp
    rw [h0]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (l2NormC_add_le m (F a) (fun y => ∑ i ∈ s, F i y)).trans (add_le_add le_rfl ih)

private theorem l2NormC_smul (m : ℕ) [NeZero m] (c : ℂ) (φ : ZMod m → ℂ) :
    l2NormC m (fun y => c * φ y) = ‖c‖ * l2NormC m φ := by
  unfold l2NormC l2NormSqC
  have hterm : ∀ y : ZMod m, ‖c * φ y‖ ^ 2 = ‖c‖ ^ 2 * ‖φ y‖ ^ 2 := fun y => by
    rw [norm_mul, mul_pow]
  rw [Finset.sum_congr rfl fun y _ => hterm y, ← Finset.mul_sum,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

private theorem norm_exp_real_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  rw [Complex.exp_mul_I]
  have hre : ((Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) - 1).re = Real.cos θ - 1 := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.sub_re, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re]
    ring
  have him : ((Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) - 1).im = Real.sin θ := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.sub_im, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im]
    ring
  have hnsq : ‖(Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) - 1‖ ^ 2 =
      (Real.cos θ - 1) ^ 2 + (Real.sin θ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, hre, him]
  have hcos : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
    have h := Real.cos_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h
    have hsq : Real.cos (θ / 2) ^ 2 = 1 - Real.sin (θ / 2) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    linarith
  have hid : (Real.cos θ - 1) ^ 2 + (Real.sin θ) ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    have htrig : (Real.cos θ - 1) ^ 2 + (Real.sin θ) ^ 2 = 2 - 2 * Real.cos θ := by
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [htrig, hcos]; ring
  have hsin_le : |2 * Real.sin (θ / 2)| ≤ |θ| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |Real.sin (θ / 2)| ≤ 2 * |θ / 2| :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := θ / 2)) (by norm_num)
      _ = |θ| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
  have hsq_le : ‖(Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [hnsq, hid, ← sq_abs (2 * Real.sin (θ / 2)), ← sq_abs |θ|, abs_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
  calc ‖(Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) - 1‖
      = Real.sqrt (‖(Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) - 1‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (|θ| ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = |θ| := Real.sqrt_sq (abs_nonneg _)

private noncomputable def charM (m : ℕ) (ξ x : ZMod m) : ℂ :=
  Complex.exp (((2 * Real.pi * (((ξ * x).val : ℕ) : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I)

private theorem charM_norm (m : ℕ) (ξ x : ZMod m) : ‖charM m ξ x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem charM_comm (m : ℕ) (ξ x : ZMod m) : charM m ξ x = charM m x ξ := by
  unfold charM; simp_rw [mul_comm ξ x]

private theorem charM_zero_right (m : ℕ) (ξ : ZMod m) : charM m ξ 0 = 1 := by
  unfold charM; simp

private theorem charM_zero_left (m : ℕ) (x : ZMod m) : charM m 0 x = 1 := by
  rw [charM_comm, charM_zero_right]

private theorem charM_add {m : ℕ} (hm : 0 < m) [NeZero m] (ξ x y : ZMod m) :
    charM m ξ (x + y) = charM m ξ x * charM m ξ y := by
  unfold charM
  let a := ξ * x
  let b := ξ * y
  have hmul_eq : ξ * (x + y) = a + b := mul_add ξ x y
  have hval_div : (a + b).val + m * ((a.val + b.val) / m) = a.val + b.val := by
    rw [ZMod.val_add]
    exact Nat.mod_add_div (a.val + b.val) m
  have hreal_eq : (((a.val : ℕ) : ℝ) + ((b.val : ℕ) : ℝ)) =
      (((a + b).val : ℕ) : ℝ) + (m : ℝ) * (((a.val + b.val) / m : ℕ) : ℝ) := by
    exact_mod_cast hval_div.symm
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hr : (2 * Real.pi * ((a.val : ℕ) : ℝ) / (m : ℝ) +
      2 * Real.pi * ((b.val : ℕ) : ℝ) / (m : ℝ)) =
      2 * Real.pi * (((a + b).val : ℕ) : ℝ) / (m : ℝ) +
        (((a.val + b.val) / m : ℕ) : ℝ) * (2 * Real.pi) := by
    have hh : 2 * Real.pi * ((a.val : ℕ) : ℝ) / (m : ℝ) +
        2 * Real.pi * ((b.val : ℕ) : ℝ) / (m : ℝ) =
        2 * Real.pi * (((a.val : ℕ) : ℝ) + ((b.val : ℕ) : ℝ)) / (m : ℝ) := by ring
    rw [hh, hreal_eq]
    field_simp [hm_ne]
  have harg : ((((2 * Real.pi * ((a.val : ℕ) : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I) +
      (((2 * Real.pi * ((b.val : ℕ) : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I)) =
      (((2 * Real.pi * (((ξ * (x + y)).val : ℕ) : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I) +
        ((((a.val + b.val) / m : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
    rw [hmul_eq]
    calc (((2 * Real.pi * ((a.val : ℕ) : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I) +
          (((2 * Real.pi * ((b.val : ℕ) : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I)
        = ((2 * Real.pi * ((a.val : ℕ) : ℝ) / (m : ℝ) +
            2 * Real.pi * ((b.val : ℕ) : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I := by
          rw [← add_mul, ← Complex.ofReal_add]
      _ = ((2 * Real.pi * (((a + b).val : ℕ) : ℝ) / (m : ℝ) +
            (((a.val + b.val) / m : ℕ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
          rw [hr]
      _ = (((2 * Real.pi * (((a + b).val : ℕ) : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I) +
            ((((a.val + b.val) / m : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
          push_cast; ring
  rw [← Complex.exp_add, harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I,
    one_pow, mul_one]

private theorem charM_add_left {m : ℕ} (hm : 0 < m) [NeZero m] (ξ₁ ξ₂ x : ZMod m) :
    charM m (ξ₁ + ξ₂) x = charM m ξ₁ x * charM m ξ₂ x := by
  rw [charM_comm, charM_add hm, charM_comm m ξ₁ x, charM_comm m ξ₂ x]

private theorem charM_conj {m : ℕ} (hm : 0 < m) [NeZero m] (ξ x : ZMod m) :
    starRingEnd ℂ (charM m ξ x) = charM m (-ξ) x := by
  have h1 : charM m ξ x * starRingEnd ℂ (charM m ξ x) = 1 := by
    rw [Complex.mul_conj', charM_norm, Complex.ofReal_one, one_pow]
  have h2 : charM m ξ x * charM m (-ξ) x = 1 := by
    rw [← charM_add_left hm, add_neg_cancel, charM_zero_left]
  calc starRingEnd ℂ (charM m ξ x)
      = starRingEnd ℂ (charM m ξ x) * (charM m ξ x * charM m (-ξ) x) := by rw [h2, mul_one]
    _ = (charM m ξ x * starRingEnd ℂ (charM m ξ x)) * charM m (-ξ) x := by ring
    _ = charM m (-ξ) x := by rw [h1, one_mul]

private theorem charM_sum_eq {m : ℕ} (hm : 0 < m) [NeZero m] (ξ : ZMod m) :
    ∑ x : ZMod m, charM m ξ x = if ξ = 0 then (m : ℂ) else 0 := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp_rw [charM_zero_left]
    simp [Finset.sum_const, ZMod.card]
  · simp only [hξ, ↓reduceIte]
    have h0lt : 0 < ξ.val := Nat.pos_of_ne_zero fun h0 => hξ (by apply ZMod.val_injective; simpa using h0)
    have hltm : ξ.val < m := ZMod.val_lt ξ
    let θ : ℝ := 2 * Real.pi * (ξ.val : ℝ) / (m : ℝ)
    have hθ_pos : 0 < θ / 2 := by
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hξ_pos : (0 : ℝ) < ξ.val := Nat.cast_pos.mpr h0lt
      dsimp only [θ]
      positivity
    have hθ_lt : θ / 2 < Real.pi := by
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hξ_lt : (ξ.val : ℝ) < m := Nat.cast_lt.mpr hltm
      dsimp only [θ]
      have hdiv : (ξ.val : ℝ) / (m : ℝ) < 1 := (div_lt_one hm_pos).mpr hξ_lt
      calc θ / 2 = Real.pi * ((ξ.val : ℝ) / (m : ℝ)) := by ring
        _ < Real.pi * 1 := mul_lt_mul_of_pos_left hdiv Real.pi_pos
        _ = Real.pi := mul_one _
    have hsin_pos : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
    have hne1 : charM m ξ 1 ≠ 1 := by
      intro h1
      have hchar1 : charM m ξ 1 = Complex.exp ((θ : ℂ) * Complex.I) := by
        unfold charM; simp [θ]
      rw [hchar1, Complex.exp_mul_I] at h1
      have hre := congrArg Complex.re h1
      rw [Complex.add_re, ← Complex.ofReal_cos, Complex.ofReal_re, Complex.mul_re,
        ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.one_re] at hre
      have hcos1 : Real.cos θ = 1 := by linarith
      have hcos_id : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
        have h := Real.cos_two_mul (θ / 2)
        have h2 : 2 * (θ / 2) = θ := by ring
        rw [h2] at h
        have hsq : Real.cos (θ / 2) ^ 2 = 1 - Real.sin (θ / 2) ^ 2 := by
          linarith [Real.sin_sq_add_cos_sq (θ / 2)]
        linarith
      nlinarith [sq_pos_of_pos hsin_pos]
    have hshift : charM m ξ 1 * ∑ x : ZMod m, charM m ξ x = ∑ x : ZMod m, charM m ξ x := by
      rw [Finset.mul_sum]
      calc ∑ x : ZMod m, charM m ξ 1 * charM m ξ x
          = ∑ x : ZMod m, charM m ξ (1 + x) := Finset.sum_congr rfl fun x _ => (charM_add hm ξ 1 x).symm
        _ = ∑ x : ZMod m, charM m ξ x :=
            Fintype.sum_bijective (fun x : ZMod m => 1 + x)
              (Finite.injective_iff_bijective.mp fun x y h => add_left_cancel h) _ _ fun _ => rfl
    have hmul0 : (charM m ξ 1 - 1) * ∑ x : ZMod m, charM m ξ x = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hne1)

private theorem charM_inner_eq {m : ℕ} (hm : 0 < m) [NeZero m] (ξ₁ ξ₂ : ZMod m) :
    ∑ x : ZMod m, charM m ξ₁ x * starRingEnd ℂ (charM m ξ₂ x) =
      if ξ₁ = ξ₂ then (m : ℂ) else 0 := by
  have hterm : ∀ x : ZMod m, charM m ξ₁ x * starRingEnd ℂ (charM m ξ₂ x) = charM m (ξ₁ - ξ₂) x := fun x => by
    rw [charM_conj hm, ← charM_add_left hm, sub_eq_add_neg]
  rw [Finset.sum_congr rfl fun x _ => hterm x, charM_sum_eq hm]
  simp only [sub_eq_zero]

private theorem l2NormSqC_sum_charM {m : ℕ} (hm : 0 < m) [NeZero m]
    (s : Finset ℕ) (freq : ℕ → ZMod m) (hInj : Set.InjOn freq s) (b : ℕ → ℂ) :
    l2NormSqC m (fun y => ∑ n ∈ s, b n * charM m (freq n) y) = (m : ℝ) * ∑ n ∈ s, ‖b n‖ ^ 2 := by
  apply Complex.ofReal_injective
  unfold l2NormSqC
  push_cast
  have hterm : ∀ y : ZMod m, ((‖∑ n ∈ s, b n * charM m (freq n) y‖ : ℂ) ^ 2) =
      (∑ n₁ ∈ s, b n₁ * charM m (freq n₁) y) *
        starRingEnd ℂ (∑ n₂ ∈ s, b n₂ * charM m (freq n₂) y) := fun y => by
    rw [← Complex.mul_conj']
  rw [Finset.sum_congr rfl fun y _ => hterm y]
  have hexp : ∀ y : ZMod m,
      (∑ n₁ ∈ s, b n₁ * charM m (freq n₁) y) *
        starRingEnd ℂ (∑ n₂ ∈ s, b n₂ * charM m (freq n₂) y) =
      ∑ n₁ ∈ s, ∑ n₂ ∈ s, (b n₁ * starRingEnd ℂ (b n₂)) *
        (charM m (freq n₁) y * starRingEnd ℂ (charM m (freq n₂) y)) := fun y => by
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₂ _ => ?_
    rw [map_mul]; ring
  rw [Finset.sum_congr rfl fun y _ => hexp y, Finset.sum_comm]
  have hswap : ∀ n₁ ∈ s,
      ∑ y : ZMod m, ∑ n₂ ∈ s, (b n₁ * starRingEnd ℂ (b n₂)) *
        (charM m (freq n₁) y * starRingEnd ℂ (charM m (freq n₂) y)) =
      ∑ n₂ ∈ s, (b n₁ * starRingEnd ℂ (b n₂)) *
        ∑ y : ZMod m, charM m (freq n₁) y * starRingEnd ℂ (charM m (freq n₂) y) := fun n₁ _ => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n₂ _ => ?_
    rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl hswap]
  have hcollapse : ∀ n₁ ∈ s,
      ∑ n₂ ∈ s, (b n₁ * starRingEnd ℂ (b n₂)) *
        ∑ y : ZMod m, charM m (freq n₁) y * starRingEnd ℂ (charM m (freq n₂) y) =
      (m : ℂ) * ((‖b n₁‖ : ℂ) ^ 2) := fun n₁ hn₁ => by
    have ht2 : ∀ n₂ ∈ s,
        (b n₁ * starRingEnd ℂ (b n₂)) *
          ∑ y : ZMod m, charM m (freq n₁) y * starRingEnd ℂ (charM m (freq n₂) y) =
        if n₂ = n₁ then (m : ℂ) * ((‖b n₁‖ : ℂ) ^ 2) else 0 := fun n₂ hn₂ => by
      rw [charM_inner_eq hm]
      by_cases heq : n₂ = n₁
      · subst heq
        simp only [↓reduceIte]
        rw [← Complex.mul_conj']
        ring
      · have hne : freq n₁ ≠ freq n₂ := fun h => heq (hInj hn₂ hn₁ h.symm)
        simp only [hne, heq, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl ht2, Finset.sum_ite_eq']
    simp only [hn₁, ↓reduceIte]
  rw [Finset.sum_congr rfl hcollapse, ← Finset.mul_sum]

private noncomputable def stepCoeff (R : ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ r ∈ Finset.range R, (((2 : ℝ)⁻¹ ^ (r + 1) : ℝ) : ℂ) * a (n + r + 1)

private noncomputable def embed (m N₀ t : ℕ) (a : ℕ → ℂ) (y : ZMod m) : ℂ :=
  ∑ n ∈ Finset.range N₀, a n * charM m ((3 ^ t * 2 ^ n : ℕ) : ZMod m) y

private theorem geom_half_sum_eq (K : ℕ) :
    ∑ r ∈ Finset.range K, (2 : ℝ)⁻¹ ^ (r + 1) = 1 - (2 : ℝ)⁻¹ ^ K := by
  have hpull : (∑ r ∈ Finset.range K, (2 : ℝ)⁻¹ ^ (r + 1)) =
      (2 : ℝ)⁻¹ * ∑ r ∈ Finset.range K, (2 : ℝ)⁻¹ ^ r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by rw [pow_succ']
  rw [hpull, geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1) K]
  ring

private theorem stepCoeff_l2_le (R N₀ : ℕ) (a : ℕ → ℂ) (ha_hi : ∀ n, N₀ ≤ n → a n = 0) :
    ∑ n ∈ Finset.range N₀, ‖stepCoeff R a n‖ ^ 2 ≤ ∑ n ∈ Finset.range N₀, ‖a n‖ ^ 2 := by
  let w : ℕ → ℝ := fun r => (2 : ℝ)⁻¹ ^ (r + 1)
  have hw_nn : ∀ r : ℕ, 0 ≤ w r := fun r => by dsimp only [w]; positivity
  have hw_sum : ∑ r ∈ Finset.range R, w r ≤ 1 := by
    dsimp only [w]
    rw [geom_half_sum_eq]
    have : 0 ≤ (2 : ℝ)⁻¹ ^ R := by positivity
    linarith
  have hpt : ∀ n : ℕ, ‖stepCoeff R a n‖ ^ 2 ≤
      ∑ r ∈ Finset.range R, w r * ‖a (n + r + 1)‖ ^ 2 := fun n => by
    have htri : ‖stepCoeff R a n‖ ≤ ∑ r ∈ Finset.range R, w r * ‖a (n + r + 1)‖ := by
      unfold stepCoeff
      refine (norm_sum_le _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [norm_mul, Complex.norm_of_nonneg (hw_nn r)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range R)
      (fun r => Real.sqrt (w r)) (fun r => Real.sqrt (w r) * ‖a (n + r + 1)‖)
    have hprod_eq : (∑ r ∈ Finset.range R, Real.sqrt (w r) * (Real.sqrt (w r) * ‖a (n + r + 1)‖)) =
        ∑ r ∈ Finset.range R, w r * ‖a (n + r + 1)‖ := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hw_nn r)]
    have hsq1 : ∑ r ∈ Finset.range R, (Real.sqrt (w r)) ^ 2 = ∑ r ∈ Finset.range R, w r :=
      Finset.sum_congr rfl fun r _ => Real.sq_sqrt (hw_nn r)
    have hsq2 : ∑ r ∈ Finset.range R, (Real.sqrt (w r) * ‖a (n + r + 1)‖) ^ 2 =
        ∑ r ∈ Finset.range R, w r * ‖a (n + r + 1)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_pow, Real.sq_sqrt (hw_nn r)]
    rw [hprod_eq, hsq1, hsq2] at hcs
    calc ‖stepCoeff R a n‖ ^ 2
        ≤ (∑ r ∈ Finset.range R, w r * ‖a (n + r + 1)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ r ∈ Finset.range R, w r) * ∑ r ∈ Finset.range R, w r * ‖a (n + r + 1)‖ ^ 2 := hcs
      _ ≤ 1 * ∑ r ∈ Finset.range R, w r * ‖a (n + r + 1)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hw_sum (Finset.sum_nonneg fun r _ => mul_nonneg (hw_nn r) (sq_nonneg _))
      _ = ∑ r ∈ Finset.range R, w r * ‖a (n + r + 1)‖ ^ 2 := one_mul _
  have hshift : ∀ r : ℕ, ∑ n ∈ Finset.range N₀, ‖a (n + r + 1)‖ ^ 2 ≤
      ∑ k ∈ Finset.range N₀, ‖a k‖ ^ 2 := fun r => by
    by_cases hr : N₀ ≤ r + 1
    · have h0 : ∑ n ∈ Finset.range N₀, ‖a (n + r + 1)‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun n _ => ?_
        rw [ha_hi (n + r + 1) (by omega), norm_zero, sq, mul_zero]
      rw [h0]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · have hr_lt : r + 1 < N₀ := Nat.lt_of_not_ge hr
      have hL : N₀ = (N₀ - (r + 1)) + (r + 1) := (Nat.sub_add_cancel hr_lt.le).symm
      have hR : N₀ = (r + 1) + (N₀ - (r + 1)) := (Nat.add_sub_of_le hr_lt.le).symm
      conv_lhs => rw [hL]
      rw [sum_range_add']
      have htail0 : ∑ n ∈ Finset.range (r + 1), ‖a ((N₀ - (r + 1) + n) + r + 1)‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun n _ => ?_
        rw [ha_hi _ (by omega), norm_zero, sq, mul_zero]
      rw [htail0, add_zero]
      conv_rhs => rw [hR]
      rw [sum_range_add']
      have hmatch : ∑ n ∈ Finset.range (N₀ - (r + 1)), ‖a (n + r + 1)‖ ^ 2 =
          ∑ n ∈ Finset.range (N₀ - (r + 1)), ‖a (r + 1 + n)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [show n + r + 1 = r + 1 + n by omega]
      rw [hmatch]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc ∑ n ∈ Finset.range N₀, ‖stepCoeff R a n‖ ^ 2
      ≤ ∑ n ∈ Finset.range N₀, ∑ r ∈ Finset.range R, w r * ‖a (n + r + 1)‖ ^ 2 :=
        Finset.sum_le_sum fun n _ => hpt n
    _ = ∑ r ∈ Finset.range R, w r * ∑ n ∈ Finset.range N₀, ‖a (n + r + 1)‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => by rw [← Finset.mul_sum]
    _ ≤ ∑ r ∈ Finset.range R, w r * ∑ k ∈ Finset.range N₀, ‖a k‖ ^ 2 := by
        refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hshift r) (hw_nn r)
    _ = (∑ r ∈ Finset.range R, w r) * ∑ k ∈ Finset.range N₀, ‖a k‖ ^ 2 := by rw [← Finset.sum_mul]
    _ ≤ 1 * ∑ k ∈ Finset.range N₀, ‖a k‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hw_sum (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = ∑ k ∈ Finset.range N₀, ‖a k‖ ^ 2 := one_mul _

private theorem stepCoeff_iter_support (R j₀ W : ℕ) (t n : ℕ) :
    let a₀ : ℕ → ℂ := fun i => if j₀ ≤ i ∧ i < j₀ + W then 1 else 0
    (n < j₀ - t * R ∨ j₀ + W ≤ n) → ((stepCoeff R)^[t] a₀) n = 0 := by
  intro a₀
  induction t generalizing n with
  | zero =>
    intro h
    simp only [Function.iterate_zero, id_eq, Nat.zero_mul, Nat.sub_zero] at h ⊢
    have hnot : ¬ (j₀ ≤ n ∧ n < j₀ + W) := by omega
    simp [a₀, hnot]
  | succ t ih =>
    intro h
    rw [Function.iterate_succ_apply']
    change (∑ r ∈ Finset.range R, (((2 : ℝ)⁻¹ ^ (r + 1) : ℝ) : ℂ) *
        ((stepCoeff R)^[t] a₀) (n + r + 1)) = 0
    refine Finset.sum_eq_zero fun r hr => ?_
    have hr_lt : r < R := Finset.mem_range.mp hr
    have hcond : n + r + 1 < j₀ - t * R ∨ j₀ + W ≤ n + r + 1 := by
      rcases h with hlt | hge
      · left
        have hm : (t + 1) * R = t * R + R := Nat.succ_mul t R
        omega
      · right; omega
    rw [ih (n + r + 1) hcond, mul_zero]

private theorem stepCoeff_iter_const (R j₀ W t n : ℕ) (hj : j₀ ≤ n) (hn : n + t * R < j₀ + W) :
    let a₀ : ℕ → ℂ := fun i => if j₀ ≤ i ∧ i < j₀ + W then 1 else 0
    ((stepCoeff R)^[t] a₀) n = (((1 - (2 : ℝ)⁻¹ ^ R) ^ t : ℝ) : ℂ) := by
  intro a₀
  induction t generalizing n with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.zero_mul, add_zero] at hn ⊢
    simp [a₀, hj, hn]
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    change (∑ r ∈ Finset.range R, (((2 : ℝ)⁻¹ ^ (r + 1) : ℝ) : ℂ) *
        ((stepCoeff R)^[t] a₀) (n + r + 1)) = _
    have hterm : ∀ r ∈ Finset.range R,
        (((2 : ℝ)⁻¹ ^ (r + 1) : ℝ) : ℂ) * ((stepCoeff R)^[t] a₀) (n + r + 1) =
          (((2 : ℝ)⁻¹ ^ (r + 1) : ℝ) : ℂ) * (((1 - (2 : ℝ)⁻¹ ^ R) ^ t : ℝ) : ℂ) := fun r hr => by
      have hr_lt : r < R := Finset.mem_range.mp hr
      have hmul : (t + 1) * R = R + t * R := by ring
      rw [ih (n + r + 1) (by omega) (by omega)]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hgeom : (∑ r ∈ Finset.range R, (((2 : ℝ)⁻¹ ^ (r + 1) : ℝ) : ℂ)) =
        (((1 - (2 : ℝ)⁻¹ ^ R : ℝ) : ℂ)) := by
      have hr := geom_half_sum_eq R
      exact_mod_cast hr
    rw [hgeom, ← Complex.ofReal_mul, ← pow_succ']

private theorem one_sub_pow_ge_one_sub_mul (x : ℝ) (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1x : 0 ≤ 1 - x := by linarith
    have hcalc : (1 - x) ^ (k + 1) = (1 - x) ^ k * (1 - x) := pow_succ (1 - x) k
    rw [hcalc]
    have hmul : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1x
    have hquad : 1 - ((k + 1 : ℕ) : ℝ) * x ≤ (1 - (k : ℝ) * x) * (1 - x) := by
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (sq_nonneg x)]
    exact hquad.trans hmul

private theorem syrOrder_gt_of_pow_lt {m R : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6) [NeZero m]
    (hRm : 2 ^ R < m) :
    R < syrOrder m := by
  have hu2 : IsUnit (2 : ZMod m) :=
    (ZMod.isUnit_iff_coprime 2 m).mpr (Nat.Coprime.symm (hm6.coprime_dvd_right (by decide : 2 ∣ 6)))
  have hd_pos : 0 < syrOrder m := by
    rcases hu2 with ⟨u, hu⟩
    unfold syrOrder; rw [← hu, orderOf_units]; exact orderOf_pos u
  by_contra hle
  have hd_le : syrOrder m ≤ R := Nat.le_of_not_gt hle
  have hpow_lt : 2 ^ syrOrder m < m :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) hd_le).trans_lt hRm
  have h1_lt : 1 < 2 ^ syrOrder m := Nat.one_lt_pow hd_pos.ne' (by decide)
  have hz : ((2 ^ syrOrder m : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
    push_cast
    exact pow_orderOf_eq_one (2 : ZMod m)
  have hval := congrArg ZMod.val hz
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hpow_lt, Nat.mod_eq_of_lt (by omega : 1 < m)] at hval
  omega

private theorem syrOpC_embed_sub_norm_le {m R N₀ k t : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6)
    [NeZero m] (hR1 : 1 ≤ R) (hRN : R ≤ N₀) (hRm : 2 ^ R < m) (htk : t < k)
    (hm_bound : 3 ^ k * 2 ^ N₀ < m)
    (a : ℕ → ℂ) (ha_lo : ∀ n, n < R → a n = 0) (ha_hi : ∀ n, N₀ ≤ n → a n = 0) :
    l2NormC m (fun y => syrOpC m (embed m N₀ t a) y - embed m N₀ (t + 1) (stepCoeff R a) y) ≤
      (4 * (2 : ℝ)⁻¹ ^ R + 2 * Real.pi * ((3 ^ k * 2 ^ N₀ : ℕ) : ℝ) / (m : ℝ)) *
        l2NormC m (embed m N₀ t a) := by
  have hm_pos_nat : 0 < m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos_nat
  have hu2 : IsUnit (2 : ZMod m) :=
    (ZMod.isUnit_iff_coprime 2 m).mpr (Nat.Coprime.symm (hm6.coprime_dvd_right (by decide : 2 ∣ 6)))
  have hRd : R < syrOrder m := syrOrder_gt_of_pow_lt hm5 hm6 hRm
  let d := syrOrder m
  have hd_ge1 : 1 ≤ d := hR1.trans hRd.le
  have h2d_le_half : (2 : ℝ)⁻¹ ^ d ≤ 1 / 2 := by
    calc (2 : ℝ)⁻¹ ^ d ≤ (2 : ℝ)⁻¹ ^ 1 :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) hd_ge1
      _ = 1 / 2 := by norm_num
  have h1d_ge_half : (1 / 2 : ℝ) ≤ 1 - (2 : ℝ)⁻¹ ^ d := by linarith
  have h1d_pos : 0 < 1 - (2 : ℝ)⁻¹ ^ d := by linarith
  let c_d : ℝ := (1 - (2 : ℝ)⁻¹ ^ d)⁻¹
  have hc_pos : 0 < c_d := inv_pos.mpr h1d_pos
  have hc_le2 : c_d ≤ 2 := by
    dsimp only [c_d]
    calc (1 - (2 : ℝ)⁻¹ ^ d)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1d_ge_half
      _ = 2 := by norm_num
  have hc_sub_le : |c_d - 1| ≤ 2 * (2 : ℝ)⁻¹ ^ R := by
    have hc_eq : c_d - 1 = (2 : ℝ)⁻¹ ^ d * c_d := by
      have hmul : (c_d - 1) * (1 - (2 : ℝ)⁻¹ ^ d) = ((2 : ℝ)⁻¹ ^ d * c_d) * (1 - (2 : ℝ)⁻¹ ^ d) := by
        dsimp only [c_d]
        rw [sub_mul, inv_mul_cancel₀ h1d_pos.ne', one_mul, mul_assoc, inv_mul_cancel₀ h1d_pos.ne', mul_one]
        ring
      exact mul_right_cancel₀ h1d_pos.ne' hmul
    have hc_nn : 0 ≤ c_d - 1 := by rw [hc_eq]; positivity
    rw [abs_of_nonneg hc_nn, hc_eq]
    have h2d_le_R : (2 : ℝ)⁻¹ ^ d ≤ (2 : ℝ)⁻¹ ^ R :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hRd.le
    calc (2 : ℝ)⁻¹ ^ d * c_d ≤ (2 : ℝ)⁻¹ ^ R * 2 :=
          mul_le_mul h2d_le_R hc_le2 hc_pos.le (by positivity)
      _ = 2 * (2 : ℝ)⁻¹ ^ R := by ring
  let emb : ZMod m → ℂ := embed m N₀ t a
  have hsyr_split : ∀ y : ZMod m,
      syrOpC m emb y =
        ((c_d : ℂ) * ∑ r ∈ Finset.range R, (((2 : ℝ)⁻¹ ^ (r + 1) : ℝ) : ℂ) *
          emb ((2 : ZMod m)⁻¹ ^ (r + 1) * (3 * y + 1))) +
        ((c_d : ℂ) * ∑ r ∈ Finset.range (d - R), (((2 : ℝ)⁻¹ ^ (R + r + 1) : ℝ) : ℂ) *
          emb ((2 : ZMod m)⁻¹ ^ (R + r + 1) * (3 * y + 1))) := fun y => by
    unfold syrOpC
    rw [← Complex.ofReal_inv]
    change (c_d : ℂ) * ∑ r : Fin d, (((2 : ℝ)⁻¹ ^ (r.val + 1) : ℝ) : ℂ) *
        emb ((2 : ZMod m)⁻¹ ^ (r.val + 1) * (3 * y + 1)) = _
    rw [Fin.sum_univ_eq_sum_range (fun r : ℕ => (((2 : ℝ)⁻¹ ^ (r + 1) : ℝ) : ℂ) *
      emb ((2 : ZMod m)⁻¹ ^ (r + 1) * (3 * y + 1)))]
    conv_lhs => rw [show d = R + (d - R) from (Nat.add_sub_of_le hRd.le).symm]
    rw [sum_range_add', mul_add]
  -- Evaluate the `Finset.range R` sum on `emb`
  have hfreq_inj_t : Set.InjOn (fun n : ℕ => ((3 ^ t * 2 ^ n : ℕ) : ZMod m)) (Finset.range N₀) := by
    intro n₁ hn₁ n₂ hn₂ heq
    have hlt1 : 3 ^ t * 2 ^ n₁ < m := calc
      3 ^ t * 2 ^ n₁ ≤ 3 ^ k * 2 ^ n₁ :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) htk.le)
      _ ≤ 3 ^ k * 2 ^ N₀ :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Finset.mem_range.mp hn₁).le)
      _ < m := hm_bound
    have hlt2 : 3 ^ t * 2 ^ n₂ < m := calc
      3 ^ t * 2 ^ n₂ ≤ 3 ^ k * 2 ^ n₂ :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) htk.le)
      _ ≤ 3 ^ k * 2 ^ N₀ :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Finset.mem_range.mp hn₂).le)
      _ < m := hm_bound
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval
    have hpow2 : 2 ^ n₁ = 2 ^ n₂ := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 3)) hval
    exact Nat.pow_right_injective (by decide : 1 < 2) hpow2
  have hemb_norm : l2NormSqC m emb = (m : ℝ) * ∑ n ∈ Finset.range N₀, ‖a n‖ ^ 2 :=
    l2NormSqC_sum_charM hm_pos_nat (Finset.range N₀) _ hfreq_inj_t a
  -- Rewrite `embed m N₀ (t + 1) (stepCoeff R a) y` as `∑ r < R, 2⁻¹^(r+1) * ∑ n ∈ [R, N₀), ...`
  let modeShift : ℕ → ℕ → ZMod m := fun r n => ((3 ^ (t + 1) * 2 ^ (n - (r + 1)) : ℕ) : ZMod m)
  let phaseShift : ℕ → ℕ → ℂ := fun r n =>
    charM m ((3 ^ t * 2 ^ n : ℕ) : ZMod m) ((2 : ZMod m)⁻¹ ^ (r + 1))
  have hstep_rewrite : ∀ y : ZMod m,
      embed m N₀ (t + 1) (stepCoeff R a) y =
        ∑ r ∈ Finset.range R, (((2 : ℝ)⁻¹ ^ (r + 1) : ℝ) : ℂ) *
          ∑ n ∈ Finset.range (N₀ - R), a (R + n) * charM m (modeShift r (R + n)) y := fun y => by
    unfold embed stepCoeff
    have hswap1 :
        ∑ n' ∈ Finset.range N₀, (∑ r ∈ Finset.range R, (((2 : ℝ)⁻¹ ^ (r + 1) : ℝ) : ℂ) *
            a (n' + r + 1)) * charM m ((3 ^ (t + 1) * 2 ^ n' : ℕ) : ZMod m) y =
          ∑ r ∈ Finset.range R, (((2 : ℝ)⁻¹ ^ (r + 1) : ℝ) : ℂ) *
            ∑ n' ∈ Finset.range N₀, a (n' + r + 1) * charM m ((3 ^ (t + 1) * 2 ^ n' : ℕ) : ZMod m) y := by
      have hin : ∀ n' ∈ Finset.range N₀,
          (∑ r ∈ Finset.range R, (((2 : ℝ)⁻¹ ^ (r + 1) : ℝ) : ℂ) * a (n' + r + 1)) *
            charM m ((3 ^ (t + 1) * 2 ^ n' : ℕ) : ZMod m) y =
          ∑ r ∈ Finset.range R, (((2 : ℝ)⁻¹ ^ (r + 1) : ℝ) : ℂ) *
            (a (n' + r + 1) * charM m ((3 ^ (t + 1) * 2 ^ n' : ℕ) : ZMod m) y) := fun n' _ => by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [Finset.sum_congr rfl hin, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => by rw [← Finset.mul_sum]
    rw [hswap1]
    refine Finset.sum_congr rfl fun r hr => ?_
    congr 1
    have hr_lt : r < R := Finset.mem_range.mp hr
    have hr1_le : r + 1 ≤ N₀ := hr_lt.trans_le hRN
    have hN1 : N₀ = (N₀ - (r + 1)) + (r + 1) := (Nat.sub_add_cancel hr1_le).symm
    conv_lhs => rw [hN1]
    rw [sum_range_add']
    have htail0 : ∑ n' ∈ Finset.range (r + 1),
        a (N₀ - (r + 1) + n' + r + 1) *
          charM m ((3 ^ (t + 1) * 2 ^ (N₀ - (r + 1) + n') : ℕ) : ZMod m) y = 0 := by
      refine Finset.sum_eq_zero fun n' _ => ?_
      rw [ha_hi _ (by omega), zero_mul]
    rw [htail0, add_zero]
    have hsplitL : N₀ - (r + 1) = (R - (r + 1)) + (N₀ - R) := by omega
    rw [hsplitL, sum_range_add']
    have hhead0 : ∑ n' ∈ Finset.range (R - (r + 1)),
        a (n' + r + 1) * charM m ((3 ^ (t + 1) * 2 ^ n' : ℕ) : ZMod m) y = 0 := by
      refine Finset.sum_eq_zero fun n' hn' => ?_
      have hn'_lt : n' < R - (r + 1) := Finset.mem_range.mp hn'
      rw [ha_lo _ (by omega), zero_mul]
    rw [hhead0, zero_add]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [modeShift]
    rw [show (R - (r + 1) + n) + r + 1 = R + n by omega,
      show (R + n) - (r + 1) = R - (r + 1) + n by omega]
  -- Rewrite the `Finset.range R` part of `syrOpC m emb y`
  have hhead_rewrite : ∀ (y : ZMod m) (r : ℕ), r < R →
      emb ((2 : ZMod m)⁻¹ ^ (r + 1) * (3 * y + 1)) =
        ∑ n ∈ Finset.range (N₀ - R), a (R + n) * phaseShift r (R + n) *
          charM m (modeShift r (R + n)) y := fun y r hr_lt => by
    dsimp only [emb]
    unfold embed
    conv_lhs => rw [show N₀ = R + (N₀ - R) from (Nat.add_sub_of_le hRN).symm]
    rw [sum_range_add']
    have hlo0 : ∑ n ∈ Finset.range R,
        a n * charM m ((3 ^ t * 2 ^ n : ℕ) : ZMod m) ((2 : ZMod m)⁻¹ ^ (r + 1) * (3 * y + 1)) = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      rw [ha_lo n (Finset.mem_range.mp hn), zero_mul]
    rw [hlo0, zero_add]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hle : r + 1 ≤ R + n := by omega
    have hmul_arg : ((2 : ZMod m)⁻¹ ^ (r + 1)) * (3 * y + 1) =
        (2 : ZMod m)⁻¹ ^ (r + 1) + (3 * (2 : ZMod m)⁻¹ ^ (r + 1)) * y := by ring
    rw [hmul_arg, charM_add hm_pos_nat]
    have hmode : (3 ^ t * 2 ^ (R + n) : ℕ) * (3 * (2 : ZMod m)⁻¹ ^ (r + 1)) =
        modeShift r (R + n) := by
      dsimp only [modeShift]
      have hn : 2 ^ (R + n) = 2 ^ (R + n - (r + 1)) * 2 ^ (r + 1) := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      calc ((3 ^ t * 2 ^ (R + n) : ℕ) : ZMod m) * (3 * (2 : ZMod m)⁻¹ ^ (r + 1))
          = ((3 : ZMod m) ^ t * ((2 : ZMod m) ^ (R + n - (r + 1)) * (2 : ZMod m) ^ (r + 1))) *
              (3 * (2 : ZMod m)⁻¹ ^ (r + 1)) := by
            push_cast [hn]; rfl
        _ = ((3 : ZMod m) ^ (t + 1) * (2 : ZMod m) ^ (R + n - (r + 1))) *
              ((2 : ZMod m) * (2 : ZMod m)⁻¹) ^ (r + 1) := by
            rw [mul_pow, pow_succ']; ring
        _ = ((3 ^ (t + 1) * 2 ^ (R + n - (r + 1)) : ℕ) : ZMod m) := by
            rw [ZMod.mul_inv_of_unit _ hu2, one_pow, mul_one]; push_cast; rfl
    have hmod_char : charM m ((3 ^ t * 2 ^ (R + n) : ℕ) : ZMod m) ((3 * (2 : ZMod m)⁻¹ ^ (r + 1)) * y) =
        charM m (modeShift r (R + n)) y := by
      unfold charM
      rw [← mul_assoc, hmode]
    rw [hmod_char]
    dsimp only [phaseShift]
    ring
  -- Combine head difference and tail
  let η : ℝ := 2 * Real.pi * ((3 ^ k * 2 ^ N₀ : ℕ) : ℝ) / (m : ℝ)
  have hdiff_split : ∀ y : ZMod m,
      syrOpC m emb y - embed m N₀ (t + 1) (stepCoeff R a) y =
        (∑ r ∈ Finset.range R, (((2 : ℝ)⁻¹ ^ (r + 1) : ℝ) : ℂ) *
          ∑ n ∈ Finset.range (N₀ - R),
            (a (R + n) * ((c_d : ℂ) * phaseShift r (R + n) - 1)) * charM m (modeShift r (R + n)) y) +
        (∑ r ∈ Finset.range (d - R), ((c_d * (2 : ℝ)⁻¹ ^ (R + r + 1) : ℝ) : ℂ) *
          emb ((2 : ZMod m)⁻¹ ^ (R + r + 1) * (3 * y + 1))) := fun y => by
    rw [hsyr_split y, hstep_rewrite y]
    have hhd :
        (c_d : ℂ) * ∑ r ∈ Finset.range R, (((2 : ℝ)⁻¹ ^ (r + 1) : ℝ) : ℂ) *
            emb ((2 : ZMod m)⁻¹ ^ (r + 1) * (3 * y + 1)) -
          ∑ r ∈ Finset.range R, (((2 : ℝ)⁻¹ ^ (r + 1) : ℝ) : ℂ) *
            ∑ n ∈ Finset.range (N₀ - R), a (R + n) * charM m (modeShift r (R + n)) y =
        ∑ r ∈ Finset.range R, (((2 : ℝ)⁻¹ ^ (r + 1) : ℝ) : ℂ) *
          ∑ n ∈ Finset.range (N₀ - R),
            (a (R + n) * ((c_d : ℂ) * phaseShift r (R + n) - 1)) * charM m (modeShift r (R + n)) y := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [hhead_rewrite y r (Finset.mem_range.mp hr)]
      calc (c_d : ℂ) * ((((2 : ℝ)⁻¹ ^ (r + 1) : ℝ) : ℂ) *
              ∑ n ∈ Finset.range (N₀ - R),
                a (R + n) * phaseShift r (R + n) * charM m (modeShift r (R + n)) y) -
            (((2 : ℝ)⁻¹ ^ (r + 1) : ℝ) : ℂ) *
              ∑ n ∈ Finset.range (N₀ - R), a (R + n) * charM m (modeShift r (R + n)) y
          = (((2 : ℝ)⁻¹ ^ (r + 1) : ℝ) : ℂ) *
              ((c_d : ℂ) * ∑ n ∈ Finset.range (N₀ - R),
                  a (R + n) * phaseShift r (R + n) * charM m (modeShift r (R + n)) y -
                ∑ n ∈ Finset.range (N₀ - R), a (R + n) * charM m (modeShift r (R + n)) y) := by
            ring
        _ = (((2 : ℝ)⁻¹ ^ (r + 1) : ℝ) : ℂ) *
              ∑ n ∈ Finset.range (N₀ - R),
                (a (R + n) * ((c_d : ℂ) * phaseShift r (R + n) - 1)) * charM m (modeShift r (R + n)) y := by
            congr 1
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun n _ => by ring
    have htl : (c_d : ℂ) * ∑ r ∈ Finset.range (d - R), (((2 : ℝ)⁻¹ ^ (R + r + 1) : ℝ) : ℂ) *
          emb ((2 : ZMod m)⁻¹ ^ (R + r + 1) * (3 * y + 1)) =
        ∑ r ∈ Finset.range (d - R), ((c_d * (2 : ℝ)⁻¹ ^ (R + r + 1) : ℝ) : ℂ) *
          emb ((2 : ZMod m)⁻¹ ^ (R + r + 1) * (3 * y + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by push_cast; ring
    rw [htl]
    calc (c_d : ℂ) * ∑ r ∈ Finset.range R, (((2 : ℝ)⁻¹ ^ (r + 1) : ℝ) : ℂ) *
            emb ((2 : ZMod m)⁻¹ ^ (r + 1) * (3 * y + 1)) +
          ∑ r ∈ Finset.range (d - R), ((c_d * (2 : ℝ)⁻¹ ^ (R + r + 1) : ℝ) : ℂ) *
            emb ((2 : ZMod m)⁻¹ ^ (R + r + 1) * (3 * y + 1)) -
          ∑ r ∈ Finset.range R, (((2 : ℝ)⁻¹ ^ (r + 1) : ℝ) : ℂ) *
            ∑ n ∈ Finset.range (N₀ - R), a (R + n) * charM m (modeShift r (R + n)) y
        = ((c_d : ℂ) * ∑ r ∈ Finset.range R, (((2 : ℝ)⁻¹ ^ (r + 1) : ℝ) : ℂ) *
              emb ((2 : ZMod m)⁻¹ ^ (r + 1) * (3 * y + 1)) -
            ∑ r ∈ Finset.range R, (((2 : ℝ)⁻¹ ^ (r + 1) : ℝ) : ℂ) *
              ∑ n ∈ Finset.range (N₀ - R), a (R + n) * charM m (modeShift r (R + n)) y) +
          ∑ r ∈ Finset.range (d - R), ((c_d * (2 : ℝ)⁻¹ ^ (R + r + 1) : ℝ) : ℂ) *
            emb ((2 : ZMod m)⁻¹ ^ (R + r + 1) * (3 * y + 1)) := by ring
      _ = _ := by rw [hhd]
  have hfn_eq : (fun y : ZMod m => syrOpC m emb y - embed m N₀ (t + 1) (stepCoeff R a) y) =
      fun y : ZMod m =>
        (∑ r ∈ Finset.range R, (((2 : ℝ)⁻¹ ^ (r + 1) : ℝ) : ℂ) *
          ∑ n ∈ Finset.range (N₀ - R),
            (a (R + n) * ((c_d : ℂ) * phaseShift r (R + n) - 1)) * charM m (modeShift r (R + n)) y) +
        (∑ r ∈ Finset.range (d - R), ((c_d * (2 : ℝ)⁻¹ ^ (R + r + 1) : ℝ) : ℂ) *
          emb ((2 : ZMod m)⁻¹ ^ (R + r + 1) * (3 * y + 1))) := funext hdiff_split
  -- Bound each head slice `r ∈ Finset.range R`
  have hhead_bd : l2NormC m (fun y => ∑ r ∈ Finset.range R, (((2 : ℝ)⁻¹ ^ (r + 1) : ℝ) : ℂ) *
      ∑ n ∈ Finset.range (N₀ - R),
        (a (R + n) * ((c_d : ℂ) * phaseShift r (R + n) - 1)) * charM m (modeShift r (R + n)) y) ≤
      (2 * (2 : ℝ)⁻¹ ^ R + η) * l2NormC m emb := by
    let F : ℕ → ZMod m → ℂ := fun r y => (((2 : ℝ)⁻¹ ^ (r + 1) : ℝ) : ℂ) *
      ∑ n ∈ Finset.range (N₀ - R),
        (a (R + n) * ((c_d : ℂ) * phaseShift r (R + n) - 1)) * charM m (modeShift r (R + n)) y
    have hF_bd : ∀ r ∈ Finset.range R,
        l2NormC m (F r) ≤ (2 : ℝ)⁻¹ ^ (r + 1) * (2 * (2 : ℝ)⁻¹ ^ R + η) * l2NormC m emb := fun r hr => by
      have hr_lt : r < R := Finset.mem_range.mp hr
      have hInj_r : Set.InjOn (fun n => modeShift r (R + n)) (Finset.range (N₀ - R)) := by
        intro n₁ hn₁ n₂ hn₂ heq
        have hn₁_lt : n₁ < N₀ - R := Finset.mem_range.mp hn₁
        have hn₂_lt : n₂ < N₀ - R := Finset.mem_range.mp hn₂
        have hlt1 : 3 ^ (t + 1) * 2 ^ (R + n₁ - (r + 1)) < m := calc
          3 ^ (t + 1) * 2 ^ (R + n₁ - (r + 1)) ≤ 3 ^ k * 2 ^ (R + n₁ - (r + 1)) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) htk)
          _ ≤ 3 ^ k * 2 ^ N₀ :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
          _ < m := hm_bound
        have hlt2 : 3 ^ (t + 1) * 2 ^ (R + n₂ - (r + 1)) < m := calc
          3 ^ (t + 1) * 2 ^ (R + n₂ - (r + 1)) ≤ 3 ^ k * 2 ^ (R + n₂ - (r + 1)) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) htk)
          _ ≤ 3 ^ k * 2 ^ N₀ :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
          _ < m := hm_bound
        have hval := congrArg ZMod.val heq
        dsimp only [modeShift] at hval
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval
        have hpow2 : 2 ^ (R + n₁ - (r + 1)) = 2 ^ (R + n₂ - (r + 1)) :=
          Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 3)) hval
        have heq_sub := Nat.pow_right_injective (by decide : 1 < 2) hpow2
        omega
      have hphase_bd : ∀ n ∈ Finset.range (N₀ - R),
          ‖(c_d : ℂ) * phaseShift r (R + n) - 1‖ ≤ 2 * (2 : ℝ)⁻¹ ^ R + η := fun n hn => by
        have hn_lt : n < N₀ - R := Finset.mem_range.mp hn
        have harg_lt : 3 ^ t * 2 ^ (R + n - (r + 1)) < m := calc
          3 ^ t * 2 ^ (R + n - (r + 1)) ≤ 3 ^ k * 2 ^ (R + n - (r + 1)) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) htk.le)
          _ ≤ 3 ^ k * 2 ^ N₀ :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
          _ < m := hm_bound
        have hval_prod : ((3 ^ t * 2 ^ (R + n) : ℕ) : ZMod m) * (2 : ZMod m)⁻¹ ^ (r + 1) =
            ((3 ^ t * 2 ^ (R + n - (r + 1)) : ℕ) : ZMod m) := by
          have hn_pow : 2 ^ (R + n) = 2 ^ (R + n - (r + 1)) * 2 ^ (r + 1) := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          calc ((3 ^ t * 2 ^ (R + n) : ℕ) : ZMod m) * (2 : ZMod m)⁻¹ ^ (r + 1)
              = ((3 : ZMod m) ^ t * (2 : ZMod m) ^ (R + n - (r + 1))) *
                  ((2 : ZMod m) * (2 : ZMod m)⁻¹) ^ (r + 1) := by
                push_cast [hn_pow]; rw [mul_pow]; ring
            _ = ((3 ^ t * 2 ^ (R + n - (r + 1)) : ℕ) : ZMod m) := by
                rw [ZMod.mul_inv_of_unit _ hu2, one_pow, mul_one]; push_cast; rfl
        have hval_eq : (((3 ^ t * 2 ^ (R + n) : ℕ) : ZMod m) * (2 : ZMod m)⁻¹ ^ (r + 1)).val =
            3 ^ t * 2 ^ (R + n - (r + 1)) := by
          rw [hval_prod, ZMod.val_natCast, Nat.mod_eq_of_lt harg_lt]
        have hph_sub : ‖phaseShift r (R + n) - 1‖ ≤ η := by
          dsimp only [phaseShift]
          unfold charM
          rw [hval_eq]
          let θ : ℝ := 2 * Real.pi * ((3 ^ t * 2 ^ (R + n - (r + 1)) : ℕ) : ℝ) / (m : ℝ)
          have hθ_nn : 0 ≤ θ := by dsimp only [θ]; positivity
          have hθ_le : θ ≤ η := by
            dsimp only [θ, η]
            refine div_le_div_of_nonneg_right ?_ hm_pos.le
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact_mod_cast (by
              calc 3 ^ t * 2 ^ (R + n - (r + 1)) ≤ 3 ^ k * 2 ^ (R + n - (r + 1)) :=
                    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) htk.le)
                _ ≤ 3 ^ k * 2 ^ N₀ :=
                    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)) :
              3 ^ t * 2 ^ (R + n - (r + 1)) ≤ 3 ^ k * 2 ^ N₀)
          calc ‖Complex.exp (((2 * Real.pi * ((3 ^ t * 2 ^ (R + n - (r + 1)) : ℕ) : ℝ) / (m : ℝ) : ℝ) : ℂ) *
                  Complex.I) - 1‖
              ≤ |θ| := norm_exp_real_mul_I_sub_one_le θ
            _ = θ := abs_of_nonneg hθ_nn
            _ ≤ η := hθ_le
        have hsplit_ph : (c_d : ℂ) * phaseShift r (R + n) - 1 =
            ((c_d - 1 : ℝ) : ℂ) * phaseShift r (R + n) + (phaseShift r (R + n) - 1) := by
          push_cast; ring
        have hph_norm : ‖phaseShift r (R + n)‖ = 1 := charM_norm m _ _
        calc ‖(c_d : ℂ) * phaseShift r (R + n) - 1‖
            ≤ ‖((c_d - 1 : ℝ) : ℂ) * phaseShift r (R + n)‖ + ‖phaseShift r (R + n) - 1‖ := by
              rw [hsplit_ph]; exact norm_add_le _ _
          _ = |c_d - 1| + ‖phaseShift r (R + n) - 1‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hph_norm, mul_one]
          _ ≤ 2 * (2 : ℝ)⁻¹ ^ R + η := add_le_add hc_sub_le hph_sub
      have hsq_F : l2NormSqC m (F r) ≤
          ((2 : ℝ)⁻¹ ^ (r + 1) * (2 * (2 : ℝ)⁻¹ ^ R + η)) ^ 2 * l2NormSqC m emb := by
        have hpull : F r = fun y => (((2 : ℝ)⁻¹ ^ (r + 1) : ℝ) : ℂ) *
            ∑ n ∈ Finset.range (N₀ - R),
              (a (R + n) * ((c_d : ℂ) * phaseShift r (R + n) - 1)) * charM m (modeShift r (R + n)) y := rfl
        have hnorm_sum := l2NormSqC_sum_charM hm_pos_nat (Finset.range (N₀ - R))
          (fun n => modeShift r (R + n)) hInj_r
          (fun n => a (R + n) * ((c_d : ℂ) * phaseShift r (R + n) - 1))
        have hsmul_sq : l2NormSqC m (F r) = ((2 : ℝ)⁻¹ ^ (r + 1)) ^ 2 *
            l2NormSqC m (fun y => ∑ n ∈ Finset.range (N₀ - R),
              (a (R + n) * ((c_d : ℂ) * phaseShift r (R + n) - 1)) * charM m (modeShift r (R + n)) y) := by
          have h1 := l2NormC_smul m (((2 : ℝ)⁻¹ ^ (r + 1) : ℝ) : ℂ)
            (fun y => ∑ n ∈ Finset.range (N₀ - R),
              (a (R + n) * ((c_d : ℂ) * phaseShift r (R + n) - 1)) * charM m (modeShift r (R + n)) y)
          have h2 := congrArg (· ^ 2) h1
          unfold l2NormC at h2
          rw [Real.sq_sqrt (l2NormSqC_nonneg m _), mul_pow, Real.sq_sqrt (l2NormSqC_nonneg m _),
            Complex.norm_of_nonneg (by positivity)] at h2
          exact h2
        rw [hsmul_sq, hnorm_sum]
        have hsum_le : ∑ n ∈ Finset.range (N₀ - R),
              ‖a (R + n) * ((c_d : ℂ) * phaseShift r (R + n) - 1)‖ ^ 2 ≤
            (2 * (2 : ℝ)⁻¹ ^ R + η) ^ 2 * ∑ n ∈ Finset.range N₀, ‖a n‖ ^ 2 := by
          have hpt_sq : ∀ n ∈ Finset.range (N₀ - R),
              ‖a (R + n) * ((c_d : ℂ) * phaseShift r (R + n) - 1)‖ ^ 2 ≤
                (2 * (2 : ℝ)⁻¹ ^ R + η) ^ 2 * ‖a (R + n)‖ ^ 2 := fun n hn => by
            rw [norm_mul, mul_pow, mul_comm (‖a (R + n)‖ ^ 2)]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) (hphase_bd n hn) 2) (sq_nonneg _)
          have hsub_sum : ∑ n ∈ Finset.range (N₀ - R), ‖a (R + n)‖ ^ 2 ≤
              ∑ n ∈ Finset.range N₀, ‖a n‖ ^ 2 := by
            conv_rhs => rw [show N₀ = R + (N₀ - R) from (Nat.add_sub_of_le hRN).symm]
            rw [sum_range_add']
            exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          calc ∑ n ∈ Finset.range (N₀ - R),
                ‖a (R + n) * ((c_d : ℂ) * phaseShift r (R + n) - 1)‖ ^ 2
              ≤ ∑ n ∈ Finset.range (N₀ - R), (2 * (2 : ℝ)⁻¹ ^ R + η) ^ 2 * ‖a (R + n)‖ ^ 2 :=
                Finset.sum_le_sum hpt_sq
            _ = (2 * (2 : ℝ)⁻¹ ^ R + η) ^ 2 * ∑ n ∈ Finset.range (N₀ - R), ‖a (R + n)‖ ^ 2 := by
                rw [← Finset.mul_sum]
            _ ≤ (2 * (2 : ℝ)⁻¹ ^ R + η) ^ 2 * ∑ n ∈ Finset.range N₀, ‖a n‖ ^ 2 :=
                mul_le_mul_of_nonneg_left hsub_sum (sq_nonneg _)
        rw [hemb_norm]
        calc ((2 : ℝ)⁻¹ ^ (r + 1)) ^ 2 * ((m : ℝ) * ∑ n ∈ Finset.range (N₀ - R),
              ‖a (R + n) * ((c_d : ℂ) * phaseShift r (R + n) - 1)‖ ^ 2)
            ≤ ((2 : ℝ)⁻¹ ^ (r + 1)) ^ 2 * ((m : ℝ) *
                ((2 * (2 : ℝ)⁻¹ ^ R + η) ^ 2 * ∑ n ∈ Finset.range N₀, ‖a n‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hsum_le hm_pos.le) (sq_nonneg _)
          _ = ((2 : ℝ)⁻¹ ^ (r + 1) * (2 * (2 : ℝ)⁻¹ ^ R + η)) ^ 2 *
                ((m : ℝ) * ∑ n ∈ Finset.range N₀, ‖a n‖ ^ 2) := by ring
      have hnonneg_c : 0 ≤ (2 : ℝ)⁻¹ ^ (r + 1) * (2 * (2 : ℝ)⁻¹ ^ R + η) := by positivity
      calc l2NormC m (F r)
          ≤ Real.sqrt (((2 : ℝ)⁻¹ ^ (r + 1) * (2 * (2 : ℝ)⁻¹ ^ R + η)) ^ 2 * l2NormSqC m emb) :=
            Real.sqrt_le_sqrt hsq_F
        _ = (2 : ℝ)⁻¹ ^ (r + 1) * (2 * (2 : ℝ)⁻¹ ^ R + η) * l2NormC m emb := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnonneg_c]; rfl
    calc l2NormC m (fun y => ∑ r ∈ Finset.range R, F r y)
        ≤ ∑ r ∈ Finset.range R, l2NormC m (F r) := l2NormC_sum_le m (Finset.range R) F
      _ ≤ ∑ r ∈ Finset.range R, (2 : ℝ)⁻¹ ^ (r + 1) * (2 * (2 : ℝ)⁻¹ ^ R + η) * l2NormC m emb :=
          Finset.sum_le_sum hF_bd
      _ = (∑ r ∈ Finset.range R, (2 : ℝ)⁻¹ ^ (r + 1)) * (2 * (2 : ℝ)⁻¹ ^ R + η) * l2NormC m emb := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ 1 * (2 * (2 : ℝ)⁻¹ ^ R + η) * l2NormC m emb := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
            (l2NormC_nonneg m emb)
          rw [geom_half_sum_eq]
          have : 0 ≤ (2 : ℝ)⁻¹ ^ R := by positivity
          linarith
      _ = (2 * (2 : ℝ)⁻¹ ^ R + η) * l2NormC m emb := by ring
  -- Bound the tail `r ∈ Finset.range (d - R)` via unitary permutations
  have htail_bd : l2NormC m (fun y => ∑ r ∈ Finset.range (d - R),
      ((c_d * (2 : ℝ)⁻¹ ^ (R + r + 1) : ℝ) : ℂ) *
        emb ((2 : ZMod m)⁻¹ ^ (R + r + 1) * (3 * y + 1))) ≤
      2 * (2 : ℝ)⁻¹ ^ R * l2NormC m emb := by
    let T : ℕ → ZMod m → ℂ := fun r y => ((c_d * (2 : ℝ)⁻¹ ^ (R + r + 1) : ℝ) : ℂ) *
      emb ((2 : ZMod m)⁻¹ ^ (R + r + 1) * (3 * y + 1))
    have hu3 : IsUnit (3 : ZMod m) :=
      (ZMod.isUnit_iff_coprime 3 m).mpr (Nat.Coprime.symm (hm6.coprime_dvd_right (by decide : 3 ∣ 6)))
    have hT_eq : ∀ r : ℕ, l2NormC m (T r) = (c_d * (2 : ℝ)⁻¹ ^ (R + r + 1)) * l2NormC m emb := fun r => by
      have hur : IsUnit ((2 : ZMod m)⁻¹ ^ (R + r + 1)) :=
        isUnit_iff_exists_inv.mpr ⟨(2 : ZMod m) ^ (R + r + 1), by
          rw [mul_comm, ← mul_pow, ZMod.mul_inv_of_unit _ hu2, one_pow]⟩
      have hbij : Function.Bijective (fun y : ZMod m => (2 : ZMod m)⁻¹ ^ (R + r + 1) * (3 * y + 1)) :=
        Finite.injective_iff_bijective.mp fun y₁ y₂ hy => by
          have h1 : (2 : ZMod m)⁻¹ ^ (R + r + 1) * ((3 * y₁ + 1) - (3 * y₂ + 1)) = 0 := by
            linear_combination hy
          have h2 : (3 * y₁ + 1) - (3 * y₂ + 1) = 0 := (hur.mul_right_eq_zero).mp h1
          have h3 : (3 : ZMod m) * (y₁ - y₂) = 0 := by linear_combination h2
          exact sub_eq_zero.mp ((hu3.mul_right_eq_zero).mp h3)
      have heq_norm : l2NormC m (fun y => emb ((2 : ZMod m)⁻¹ ^ (R + r + 1) * (3 * y + 1))) =
          l2NormC m emb := by
        unfold l2NormC l2NormSqC
        congr 1
        exact Fintype.sum_bijective _ hbij _ _ fun _ => rfl
      calc l2NormC m (T r)
          = ‖((c_d * (2 : ℝ)⁻¹ ^ (R + r + 1) : ℝ) : ℂ)‖ *
              l2NormC m (fun y => emb ((2 : ZMod m)⁻¹ ^ (R + r + 1) * (3 * y + 1))) :=
            l2NormC_smul m _ _
        _ = (c_d * (2 : ℝ)⁻¹ ^ (R + r + 1)) * l2NormC m emb := by
            rw [Complex.norm_of_nonneg (by positivity), heq_norm]
    calc l2NormC m (fun y => ∑ r ∈ Finset.range (d - R), T r y)
        ≤ ∑ r ∈ Finset.range (d - R), l2NormC m (T r) := l2NormC_sum_le m (Finset.range (d - R)) T
      _ = (c_d * (2 : ℝ)⁻¹ ^ R * ∑ r ∈ Finset.range (d - R), (2 : ℝ)⁻¹ ^ (r + 1)) * l2NormC m emb := by
          have hrew : ∀ r ∈ Finset.range (d - R),
              l2NormC m (T r) = (c_d * (2 : ℝ)⁻¹ ^ R * (2 : ℝ)⁻¹ ^ (r + 1)) * l2NormC m emb := fun r _ => by
            rw [hT_eq r, show R + r + 1 = R + (r + 1) by omega, pow_add]; ring
          rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ 2 * (2 : ℝ)⁻¹ ^ R * l2NormC m emb := by
          have hsum_le1 : ∑ r ∈ Finset.range (d - R), (2 : ℝ)⁻¹ ^ (r + 1) ≤ 1 := by
            rw [geom_half_sum_eq]
            have h0 : 0 ≤ (2 : ℝ)⁻¹ ^ (d - R) := by positivity
            linarith
          have hc_mul : c_d * (2 : ℝ)⁻¹ ^ R * ∑ r ∈ Finset.range (d - R), (2 : ℝ)⁻¹ ^ (r + 1) ≤
              2 * (2 : ℝ)⁻¹ ^ R := by
            calc c_d * (2 : ℝ)⁻¹ ^ R * ∑ r ∈ Finset.range (d - R), (2 : ℝ)⁻¹ ^ (r + 1)
                ≤ (2 * (2 : ℝ)⁻¹ ^ R) * 1 :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hc_le2 (by positivity))
                    hsum_le1 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
              _ = 2 * (2 : ℝ)⁻¹ ^ R := mul_one _
          exact mul_le_mul_of_nonneg_right hc_mul (l2NormC_nonneg m emb)
  rw [hfn_eq]
  calc l2NormC m (fun y =>
        (∑ r ∈ Finset.range R, (((2 : ℝ)⁻¹ ^ (r + 1) : ℝ) : ℂ) *
          ∑ n ∈ Finset.range (N₀ - R),
            (a (R + n) * ((c_d : ℂ) * phaseShift r (R + n) - 1)) * charM m (modeShift r (R + n)) y) +
        (∑ r ∈ Finset.range (d - R), ((c_d * (2 : ℝ)⁻¹ ^ (R + r + 1) : ℝ) : ℂ) *
          emb ((2 : ZMod m)⁻¹ ^ (R + r + 1) * (3 * y + 1))))
      ≤ _ := l2NormC_add_le m _ _
    _ ≤ (2 * (2 : ℝ)⁻¹ ^ R + η) * l2NormC m emb + 2 * (2 : ℝ)⁻¹ ^ R * l2NormC m emb :=
        add_le_add hhead_bd htail_bd
    _ = (4 * (2 : ℝ)⁻¹ ^ R + η) * l2NormC m emb := by ring

/-- **Coherent Dyadic Wave-Packet Theorem (`[CQ3]`)**:
For every `k ≥ 1` and every `ε > 0`, there exists `M : ℕ` such that for EVERY modulus `m ≥ M`
with `5 ≤ m` and `Nat.Coprime m 6`, there exists a normalized mean-zero real state `g : ZMod m → ℝ`
(`∑ x : ZMod m, g x = 0`, `l2Norm m g = 1`) satisfying `1 - ε ≤ l2Norm m (syrOpIter m k g) ≤ 1`,
establishing `lim_{m → ∞} ‖K_m^k|_{L^2_0}‖_2 = 1` along `Nat.Coprime m 6`. -/
theorem wall1_coherent_dyadic_wavepacket_norm_tendsto_one (k : ℕ) (hk : 1 ≤ k) :
    ∀ ε : ℝ, 0 < ε →
      ∃ M : ℕ, ∀ m : ℕ, M ≤ m → 5 ≤ m → Nat.Coprime m 6 → [NeZero m] →
        ∃ g : ZMod m → ℝ,
          (∑ x : ZMod m, g x = 0) ∧
          l2Norm m g = 1 ∧
          (1 - ε ≤ l2Norm m (syrOpIter m k g) ∧ l2Norm m (syrOpIter m k g) ≤ 1) := by
  intro ε hε
  let ε₀ : ℝ := min ε (1 / 2)
  have hε0_pos : 0 < ε₀ := lt_min hε (by norm_num)
  have hε0_le_eps : ε₀ ≤ ε := min_le_left _ _
  have hε0_le_half : ε₀ ≤ 1 / 2 := min_le_right _ _
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  obtain ⟨R₀, hR₀⟩ := exists_pow_lt_of_lt_one (div_pos hε0_pos (by linarith : (0 : ℝ) < 32 * k))
    (by norm_num : (2 : ℝ)⁻¹ < 1)
  let R : ℕ := max 1 R₀
  have hR1 : 1 ≤ R := le_max_left 1 R₀
  have hR_le : (2 : ℝ)⁻¹ ^ R ≤ ε₀ / (32 * k) := by
    have hpow : (2 : ℝ)⁻¹ ^ R ≤ (2 : ℝ)⁻¹ ^ R₀ :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (le_max_right 1 R₀)
    exact hpow.trans hR₀.le
  let j₀ : ℕ := k * R
  obtain ⟨W₀, hW₀⟩ := exists_nat_gt (32 * (k : ℝ) * R / ε₀)
  let W : ℕ := max (j₀ + 1) W₀
  have hjW : j₀ + 1 ≤ W := le_max_left _ _
  have hW_pos_nat : 0 < W := by omega
  have hW_pos : (0 : ℝ) < W := Nat.cast_pos.mpr hW_pos_nat
  have hkRW_le : ((k * R : ℕ) : ℝ) / (W : ℝ) ≤ ε₀ / 32 := by
    have hW_gt : 32 * (k : ℝ) * R / ε₀ < W := hW₀.trans_le (Nat.cast_le.mpr (le_max_right _ _))
    have hmul : 32 * (k : ℝ) * R < W * ε₀ := (div_lt_iff₀ hε0_pos).mp hW_gt
    have hcast : ((k * R : ℕ) : ℝ) = (k : ℝ) * R := by push_cast; ring
    rw [hcast, div_le_div_iff₀ hW_pos (by norm_num : (0 : ℝ) < 32)]
    linarith
  let N₀ : ℕ := j₀ + W
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt (2 * Real.pi * ((3 ^ k * 2 ^ N₀ : ℕ) : ℝ) * (8 * k / ε₀))
  let M : ℕ := max (3 ^ k * 2 ^ N₀ + 1) M₁
  refine ⟨M, fun m hmM hm5 hm6 _ => ?_⟩
  have hm_pos_nat : 0 < m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos_nat
  have hm_bound : 3 ^ k * 2 ^ N₀ < m :=
    Nat.lt_of_succ_le ((le_max_left _ _).trans hmM)
  have hRm : 2 ^ R < m := by
    have hR_le_N : R ≤ N₀ := by
      have : R ≤ k * R := Nat.le_mul_of_pos_left R hk
      omega
    calc 2 ^ R ≤ 2 ^ N₀ := Nat.pow_le_pow_right (by decide) hR_le_N
      _ = 1 * 2 ^ N₀ := (one_mul _).symm
      _ ≤ 3 ^ k * 2 ^ N₀ := Nat.mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 3))
      _ < m := hm_bound
  have hη_le : 2 * Real.pi * ((3 ^ k * 2 ^ N₀ : ℕ) : ℝ) / (m : ℝ) ≤ ε₀ / (8 * k) := by
    have hm_gt : 2 * Real.pi * ((3 ^ k * 2 ^ N₀ : ℕ) : ℝ) * (8 * k / ε₀) < m :=
      hM₁.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans hmM))
    rw [div_le_div_iff₀ hm_pos (by positivity : (0 : ℝ) < 8 * k)]
    have hmul : 2 * Real.pi * ((3 ^ k * 2 ^ N₀ : ℕ) : ℝ) * (8 * k) < ε₀ * m := by
      have hh := mul_lt_mul_of_pos_left hm_gt hε0_pos
      have heq : ε₀ * (2 * Real.pi * ((3 ^ k * 2 ^ N₀ : ℕ) : ℝ) * (8 * k / ε₀)) =
          2 * Real.pi * ((3 ^ k * 2 ^ N₀ : ℕ) : ℝ) * (8 * k) := by
        field_simp [hε0_pos.ne']
      linarith
    linarith
  let a₀ : ℕ → ℂ := fun n => if j₀ ≤ n ∧ n < j₀ + W then 1 else 0
  let ψ : ℕ → (ZMod m → ℂ) := fun t => embed m N₀ t ((stepCoeff R)^[t] a₀)
  -- Track `k`-step error `l2NormC m (syrOpIterC m k (ψ 0) - ψ k)`
  have hfreq_inj : ∀ t, t ≤ k →
      Set.InjOn (fun n : ℕ => ((3 ^ t * 2 ^ n : ℕ) : ZMod m)) (Finset.range N₀) := fun t ht => by
    intro n₁ hn₁ n₂ hn₂ heq
    have hlt1 : 3 ^ t * 2 ^ n₁ < m := calc
      3 ^ t * 2 ^ n₁ ≤ 3 ^ k * 2 ^ n₁ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ht)
      _ ≤ 3 ^ k * 2 ^ N₀ :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Finset.mem_range.mp hn₁).le)
      _ < m := hm_bound
    have hlt2 : 3 ^ t * 2 ^ n₂ < m := calc
      3 ^ t * 2 ^ n₂ ≤ 3 ^ k * 2 ^ n₂ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ht)
      _ ≤ 3 ^ k * 2 ^ N₀ :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Finset.mem_range.mp hn₂).le)
      _ < m := hm_bound
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval
    have hpow2 : 2 ^ n₁ = 2 ^ n₂ := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 3)) hval
    exact Nat.pow_right_injective (by decide : 1 < 2) hpow2
  have ha_l2_le : ∀ t : ℕ, ∑ n ∈ Finset.range N₀, ‖((stepCoeff R)^[t] a₀) n‖ ^ 2 ≤
      ∑ n ∈ Finset.range N₀, ‖a₀ n‖ ^ 2 := fun t => by
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      have ha_hi : ∀ n, N₀ ≤ n → ((stepCoeff R)^[t] a₀) n = 0 := fun n hn =>
        stepCoeff_iter_support R j₀ W t n (Or.inr hn)
      exact (stepCoeff_l2_le R N₀ _ ha_hi).trans ih
  have hψ_le : ∀ t, t ≤ k → l2NormC m (ψ t) ≤ l2NormC m (ψ 0) := fun t ht => by
    unfold l2NormC
    refine Real.sqrt_le_sqrt ?_
    dsimp only [ψ]
    unfold embed
    rw [l2NormSqC_sum_charM hm_pos_nat (Finset.range N₀) _ (hfreq_inj t ht),
      l2NormSqC_sum_charM hm_pos_nat (Finset.range N₀) _ (hfreq_inj 0 (Nat.zero_le k))]
    exact mul_le_mul_of_nonneg_left (ha_l2_le t) hm_pos.le
  let δ_step : ℝ := 4 * (2 : ℝ)⁻¹ ^ R + 2 * Real.pi * ((3 ^ k * 2 ^ N₀ : ℕ) : ℝ) / (m : ℝ)
  have hδ_le : δ_step ≤ ε₀ / (4 * k) := by
    calc δ_step ≤ 4 * (ε₀ / (32 * k)) + ε₀ / (8 * k) :=
          add_le_add (mul_le_mul_of_nonneg_left hR_le (by norm_num)) hη_le
      _ = ε₀ / (4 * k) := by field_simp [hk_pos.ne']; ring
  have herr_iter : ∀ t : ℕ, t ≤ k →
      l2NormC m (fun y => syrOpIterC m t (ψ 0) y - ψ t y) ≤
        (t : ℝ) * δ_step * l2NormC m (ψ 0) := by
    intro t
    induction t with
    | zero =>
      intro _
      have h0 : (fun y : ZMod m => syrOpIterC m 0 (ψ 0) y - ψ 0 y) = fun _ => 0 := by
        ext y; simp [syrOpIterC]
      rw [h0]
      unfold l2NormC l2NormSqC
      simp
    | succ t ih =>
      intro htk
      have htk_lt : t < k := Nat.lt_of_succ_le htk
      have htri : ∀ y : ZMod m,
          syrOpIterC m (t + 1) (ψ 0) y - ψ (t + 1) y =
            (syrOpC m (syrOpIterC m t (ψ 0)) y - syrOpC m (ψ t) y) +
            (syrOpC m (ψ t) y - ψ (t + 1) y) := fun y => by
        change syrOpC m (syrOpIterC m t (ψ 0)) y - ψ (t + 1) y = _
        ring
      have hlin : (fun y : ZMod m => syrOpC m (syrOpIterC m t (ψ 0)) y - syrOpC m (ψ t) y) =
          syrOpC m (fun y => syrOpIterC m t (ψ 0) y - ψ t y) := by
        ext y
        unfold syrOpC
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        ring
      have h1 : l2NormC m (fun y => syrOpC m (syrOpIterC m t (ψ 0)) y - syrOpC m (ψ t) y) ≤
          (t : ℝ) * δ_step * l2NormC m (ψ 0) := by
        rw [hlin]
        exact (l2NormC_syrOpC_le hm5 hm6 _).trans (ih htk_lt.le)
      have ha_lo : ∀ n, n < R → ((stepCoeff R)^[t] a₀) n = 0 := fun n hn => by
        refine stepCoeff_iter_support R j₀ W t n (Or.inl ?_)
        have hj_sub : R ≤ j₀ - t * R := by
          dsimp only [j₀]
          have h1 : (t + 1) * R ≤ k * R := Nat.mul_le_mul_right R htk
          have h2 : (t + 1) * R = t * R + R := Nat.succ_mul t R
          omega
        omega
      have ha_hi : ∀ n, N₀ ≤ n → ((stepCoeff R)^[t] a₀) n = 0 := fun n hn =>
        stepCoeff_iter_support R j₀ W t n (Or.inr hn)
      have h2 : l2NormC m (fun y => syrOpC m (ψ t) y - ψ (t + 1) y) ≤
          δ_step * l2NormC m (ψ 0) := by
        have hstep1 : ψ (t + 1) = embed m N₀ (t + 1) (stepCoeff R ((stepCoeff R)^[t] a₀)) := by
          dsimp only [ψ]; rw [Function.iterate_succ_apply']
        rw [hstep1]
        have hRN : R ≤ N₀ := by
          have : R ≤ k * R := Nat.le_mul_of_pos_left R hk
          omega
        have hbd := syrOpC_embed_sub_norm_le hm5 hm6 hR1 hRN hRm htk_lt hm_bound
          ((stepCoeff R)^[t] a₀) ha_lo ha_hi
        exact hbd.trans (mul_le_mul_of_nonneg_left (hψ_le t htk_lt.le) (by positivity))
      rw [show (fun y => syrOpIterC m (t + 1) (ψ 0) y - ψ (t + 1) y) =
          fun y => (syrOpC m (syrOpIterC m t (ψ 0)) y - syrOpC m (ψ t) y) +
            (syrOpC m (ψ t) y - ψ (t + 1) y) from funext htri]
      calc l2NormC m _ ≤ _ := l2NormC_add_le m _ _
        _ ≤ (t : ℝ) * δ_step * l2NormC m (ψ 0) + δ_step * l2NormC m (ψ 0) := add_le_add h1 h2
        _ = ((t + 1 : ℕ) : ℝ) * δ_step * l2NormC m (ψ 0) := by push_cast; ring
  have herr_k : l2NormC m (fun y => syrOpIterC m k (ψ 0) y - ψ k y) ≤
      (ε₀ / 4) * l2NormC m (ψ 0) := by
    have hkerr := herr_iter k le_rfl
    have hk_prod : (k : ℝ) * δ_step ≤ ε₀ / 4 := by
      calc (k : ℝ) * δ_step ≤ (k : ℝ) * (ε₀ / (4 * k)) := mul_le_mul_of_nonneg_left hδ_le hk_pos.le
        _ = ε₀ / 4 := by field_simp [hk_pos.ne']
    exact hkerr.trans (mul_le_mul_of_nonneg_right hk_prod (l2NormC_nonneg m (ψ 0)))
  -- Compute `l2NormSqC m (ψ 0)` and lower bound `l2NormSqC m (ψ k)`
  have hψ0_sq : l2NormSqC m (ψ 0) = (m : ℝ) * (W : ℝ) := by
    dsimp only [ψ]
    unfold embed
    rw [l2NormSqC_sum_charM hm_pos_nat (Finset.range N₀) _ (hfreq_inj 0 (Nat.zero_le k))]
    simp only [Function.iterate_zero, id_eq]
    have hsum_a0 : ∑ n ∈ Finset.range N₀, ‖a₀ n‖ ^ 2 = (W : ℝ) := by
      dsimp only [N₀]
      rw [sum_range_add']
      have h1 : ∑ n ∈ Finset.range j₀, ‖a₀ n‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        have hn_lt : n < j₀ := Finset.mem_range.mp hn
        have hnot : ¬ (j₀ ≤ n ∧ n < j₀ + W) := by omega
        simp [a₀, hnot]
      have h2 : ∑ n ∈ Finset.range W, ‖a₀ (j₀ + n)‖ ^ 2 = (W : ℝ) := by
        have hterm : ∀ n ∈ Finset.range W, ‖a₀ (j₀ + n)‖ ^ 2 = (1 : ℝ) := fun n hn => by
          have hn_lt : n < W := Finset.mem_range.mp hn
          have hcond : j₀ ≤ j₀ + n ∧ j₀ + n < j₀ + W := ⟨Nat.le_add_right _ _, by omega⟩
          simp [a₀, hcond]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [h1, zero_add, h2]
    rw [hsum_a0]
  have hψk_lb : (1 - ε₀ / 4) * l2NormC m (ψ 0) ≤ l2NormC m (ψ k) := by
    have hψk_sq : (m : ℝ) * ((W - k * R : ℕ) : ℝ) * ((1 - (2 : ℝ)⁻¹ ^ R) ^ k) ^ 2 ≤
        l2NormSqC m (ψ k) := by
      dsimp only [ψ]
      unfold embed
      rw [l2NormSqC_sum_charM hm_pos_nat (Finset.range N₀) _ (hfreq_inj k le_rfl)]
      have hkRW : k * R ≤ W := by dsimp only [j₀] at hjW; omega
      have hN_split : N₀ = j₀ + (W - k * R) + k * R := by dsimp only [N₀, j₀]; omega
      have hsub_sum : ((W - k * R : ℕ) : ℝ) * ((1 - (2 : ℝ)⁻¹ ^ R) ^ k) ^ 2 ≤
          ∑ n ∈ Finset.range N₀, ‖((stepCoeff R)^[k] a₀) n‖ ^ 2 := by
        rw [hN_split, sum_range_add', sum_range_add']
        have hmid : ∑ n ∈ Finset.range (W - k * R), ‖((stepCoeff R)^[k] a₀) (j₀ + n)‖ ^ 2 =
            ((W - k * R : ℕ) : ℝ) * ((1 - (2 : ℝ)⁻¹ ^ R) ^ k) ^ 2 := by
          have hterm : ∀ n ∈ Finset.range (W - k * R),
              ‖((stepCoeff R)^[k] a₀) (j₀ + n)‖ ^ 2 = ((1 - (2 : ℝ)⁻¹ ^ R) ^ k) ^ 2 := fun n hn => by
            have hn_lt : n < W - k * R := Finset.mem_range.mp hn
            rw [stepCoeff_iter_const R j₀ W k (j₀ + n) (Nat.le_add_right _ _) (by omega),
              Complex.norm_real, Real.norm_eq_abs, sq_abs]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [hmid]
        have hnonneg1 : 0 ≤ ∑ n ∈ Finset.range j₀, ‖((stepCoeff R)^[k] a₀) n‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hnonneg2 : 0 ≤ ∑ n ∈ Finset.range (k * R),
            ‖((stepCoeff R)^[k] a₀) (j₀ + (W - k * R) + n)‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith
      calc (m : ℝ) * ((W - k * R : ℕ) : ℝ) * ((1 - (2 : ℝ)⁻¹ ^ R) ^ k) ^ 2
          = (m : ℝ) * (((W - k * R : ℕ) : ℝ) * ((1 - (2 : ℝ)⁻¹ ^ R) ^ k) ^ 2) := by ring
        _ ≤ (m : ℝ) * ∑ n ∈ Finset.range N₀, ‖((stepCoeff R)^[k] a₀) n‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hsub_sum hm_pos.le
    have hratio : (1 - ε₀ / 32) * (W : ℝ) ≤ ((W - k * R : ℕ) : ℝ) := by
      have hkRW : k * R ≤ W := by dsimp only [j₀] at hjW; omega
      have hsub_cast : ((W - k * R : ℕ) : ℝ) = (W : ℝ) - ((k * R : ℕ) : ℝ) := by
        rw [Nat.cast_sub hkRW]
      have hkR_le : ((k * R : ℕ) : ℝ) ≤ (ε₀ / 32) * (W : ℝ) := (div_le_iff₀ hW_pos).mp hkRW_le
      rw [hsub_cast]; linarith
    have hbern : 1 - ε₀ / 32 ≤ (1 - (2 : ℝ)⁻¹ ^ R) ^ k := by
      have h2R_le1 : (2 : ℝ)⁻¹ ^ R ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      have hb := one_sub_pow_ge_one_sub_mul ((2 : ℝ)⁻¹ ^ R) (by positivity) h2R_le1 k
      have hmul : (k : ℝ) * (2 : ℝ)⁻¹ ^ R ≤ ε₀ / 32 := by
        calc (k : ℝ) * (2 : ℝ)⁻¹ ^ R ≤ (k : ℝ) * (ε₀ / (32 * k)) :=
              mul_le_mul_of_nonneg_left hR_le hk_pos.le
          _ = ε₀ / 32 := by field_simp [hk_pos.ne']
      linarith
    have hcoef_sq : (1 - ε₀ / 4) ^ 2 ≤ (1 - ε₀ / 32) * (1 - ε₀ / 32) ^ 2 := by
      nlinarith [sq_nonneg ε₀]
    have hsq_lb : (1 - ε₀ / 4) ^ 2 * l2NormSqC m (ψ 0) ≤ l2NormSqC m (ψ k) := by
      have h1_nn : 0 ≤ 1 - ε₀ / 32 := by linarith
      calc (1 - ε₀ / 4) ^ 2 * l2NormSqC m (ψ 0)
          = (1 - ε₀ / 4) ^ 2 * ((m : ℝ) * (W : ℝ)) := by rw [hψ0_sq]
        _ ≤ ((1 - ε₀ / 32) * (1 - ε₀ / 32) ^ 2) * ((m : ℝ) * (W : ℝ)) :=
            mul_le_mul_of_nonneg_right hcoef_sq (mul_nonneg hm_pos.le hW_pos.le)
        _ = (m : ℝ) * ((1 - ε₀ / 32) * (W : ℝ)) * (1 - ε₀ / 32) ^ 2 := by ring
        _ ≤ (m : ℝ) * ((W - k * R : ℕ) : ℝ) * ((1 - (2 : ℝ)⁻¹ ^ R) ^ k) ^ 2 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hratio hm_pos.le)
              (pow_le_pow_left₀ h1_nn hbern 2) (sq_nonneg _)
              (mul_nonneg hm_pos.le (Nat.cast_nonneg _))
        _ ≤ l2NormSqC m (ψ k) := hψk_sq
    unfold l2NormC
    calc (1 - ε₀ / 4) * Real.sqrt (l2NormSqC m (ψ 0))
        = Real.sqrt ((1 - ε₀ / 4) ^ 2) * Real.sqrt (l2NormSqC m (ψ 0)) := by
          rw [Real.sqrt_sq (by linarith)]
      _ = Real.sqrt ((1 - ε₀ / 4) ^ 2 * l2NormSqC m (ψ 0)) :=
          (Real.sqrt_mul (sq_nonneg _) _).symm
      _ ≤ Real.sqrt (l2NormSqC m (ψ k)) := Real.sqrt_le_sqrt hsq_lb
  have hiter_lb : (1 - ε₀ / 2) * l2NormC m (ψ 0) ≤ l2NormC m (syrOpIterC m k (ψ 0)) := by
    have htri := l2NormC_ge_sub m (syrOpIterC m k (ψ 0)) (ψ k)
    linarith
  -- Pass from complex wavepacket `ψ 0` to its mean-zero real or imaginary component
  have hmean0C : ∑ x : ZMod m, ψ 0 x = 0 := by
    dsimp only [ψ]
    unfold embed
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [← Finset.mul_sum, charM_sum_eq hm_pos_nat]
    have h2n_lt : 2 ^ n < m := by
      have hn : n < N₀ := Finset.mem_range.mp ‹_›
      calc 2 ^ n ≤ 2 ^ N₀ := Nat.pow_le_pow_right (by decide) hn.le
        _ = 1 * 2 ^ N₀ := (one_mul _).symm
        _ ≤ 3 ^ k * 2 ^ N₀ := Nat.mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 3))
        _ < m := hm_bound
    have h2n_ne : ((3 ^ 0 * 2 ^ n : ℕ) : ZMod m) ≠ 0 := by
      intro h0
      have hv := congrArg ZMod.val h0
      rw [pow_zero, one_mul, ZMod.val_natCast, Nat.mod_eq_of_lt h2n_lt, ZMod.val_zero] at hv
      have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide : 0 < 2)
      omega
    simp only [h2n_ne, ↓reduceIte, mul_zero]
  let φ_re : ZMod m → ℝ := fun x => (ψ 0 x).re
  let φ_im : ZMod m → ℝ := fun x => (ψ 0 x).im
  have hmean_re : ∑ x : ZMod m, φ_re x = 0 := by
    dsimp only [φ_re]; rw [← complex_re_sum, hmean0C, Complex.zero_re]
  have hmean_im : ∑ x : ZMod m, φ_im x = 0 := by
    dsimp only [φ_im]; rw [← complex_im_sum, hmean0C, Complex.zero_im]
  let c : ℝ := 1 - ε₀ / 2
  have hc_nn : 0 ≤ c := by dsimp only [c]; linarith
  have hsq_comb : c ^ 2 * (l2NormSq m φ_re + l2NormSq m φ_im) ≤
      l2NormSq m (syrOpIter m k φ_re) + l2NormSq m (syrOpIter m k φ_im) := by
    have h1 := pow_le_pow_left₀ (mul_nonneg hc_nn (l2NormC_nonneg m (ψ 0))) hiter_lb 2
    unfold l2NormC at h1
    rw [mul_pow, Real.sq_sqrt (l2NormSqC_nonneg m _), Real.sq_sqrt (l2NormSqC_nonneg m _)] at h1
    have hre_fn : (fun y : ZMod m => (syrOpIterC m k (ψ 0) y).re) = syrOpIter m k φ_re :=
      funext (syrOpIterC_re m k (ψ 0))
    have him_fn : (fun y : ZMod m => (syrOpIterC m k (ψ 0) y).im) = syrOpIter m k φ_im :=
      funext (syrOpIterC_im m k (ψ 0))
    rw [l2NormSqC_eq_re_add_im, l2NormSqC_eq_re_add_im, hre_fn, him_fn] at h1
    exact h1
  have hsum_pos : 0 < l2NormSq m φ_re + l2NormSq m φ_im := by
    rw [← l2NormSqC_eq_re_add_im, hψ0_sq]
    exact mul_pos hm_pos hW_pos
  have hre_nn : 0 ≤ l2NormSq m φ_re := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have him_nn : 0 ≤ l2NormSq m φ_im := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hAre_le : l2NormSq m (syrOpIter m k φ_re) ≤ l2NormSq m φ_re := by
    have h := syrOpIter_l2Norm_le hm5 hm6 k φ_re
    unfold l2Norm at h
    exact (Real.sqrt_le_sqrt_iff hre_nn).mp h
  have hAim_le : l2NormSq m (syrOpIter m k φ_im) ≤ l2NormSq m φ_im := by
    have h := syrOpIter_l2Norm_le hm5 hm6 k φ_im
    unfold l2Norm at h
    exact (Real.sqrt_le_sqrt_iff him_nn).mp h
  have hAre_nn : 0 ≤ l2NormSq m (syrOpIter m k φ_re) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hAim_nn : 0 ≤ l2NormSq m (syrOpIter m k φ_im) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpick : ∃ f : ZMod m → ℝ, (∑ x : ZMod m, f x = 0) ∧ 0 < l2NormSq m f ∧
      c ^ 2 * l2NormSq m f ≤ l2NormSq m (syrOpIter m k f) := by
    have hsplit : c ^ 2 * (l2NormSq m φ_re + l2NormSq m φ_im) =
        c ^ 2 * l2NormSq m φ_re + c ^ 2 * l2NormSq m φ_im := by ring
    by_cases hU0 : l2NormSq m φ_re = 0
    · have hA0 : l2NormSq m (syrOpIter m k φ_re) = 0 := le_antisymm (hU0 ▸ hAre_le) hAre_nn
      have hmul0 : c ^ 2 * l2NormSq m φ_re = 0 := by rw [hU0, mul_zero]
      refine ⟨φ_im, hmean_im, by linarith, ?_⟩
      linarith [hsq_comb, hsplit, hmul0]
    · have hU_pos : 0 < l2NormSq m φ_re := lt_of_le_of_ne hre_nn (Ne.symm hU0)
      by_cases hre_good : c ^ 2 * l2NormSq m φ_re ≤ l2NormSq m (syrOpIter m k φ_re)
      · exact ⟨φ_re, hmean_re, hU_pos, hre_good⟩
      · have hAim_gt : c ^ 2 * l2NormSq m φ_im < l2NormSq m (syrOpIter m k φ_im) := by
          linarith [hsq_comb, hsplit]
        have hV_pos : 0 < l2NormSq m φ_im := by
          have hnn : 0 ≤ c ^ 2 * l2NormSq m φ_im := mul_nonneg (sq_nonneg _) him_nn
          exact lt_of_lt_of_le (hnn.trans_lt hAim_gt) hAim_le
        exact ⟨φ_im, hmean_im, hV_pos, hAim_gt.le⟩
  rcases hpick with ⟨f, hf_mean, hf_sq_pos, hf_lb⟩
  have hf_norm_pos : 0 < l2Norm m f := Real.sqrt_pos.mpr hf_sq_pos
  let g : ZMod m → ℝ := fun x => (l2Norm m f)⁻¹ * f x
  have hg_mean : ∑ x : ZMod m, g x = 0 := by
    dsimp only [g]; rw [← Finset.mul_sum, hf_mean, mul_zero]
  have hg_sq1 : l2NormSq m g = 1 := by
    unfold l2NormSq
    dsimp only [g]
    have hterm : ∀ x : ZMod m, ((l2Norm m f)⁻¹ * f x) ^ 2 = (l2Norm m f)⁻¹ ^ 2 * (f x) ^ 2 := fun x => by ring
    rw [Finset.sum_congr rfl fun x _ => hterm x, ← Finset.mul_sum]
    change (l2Norm m f)⁻¹ ^ 2 * l2NormSq m f = 1
    have hnsq : (l2Norm m f) ^ 2 = l2NormSq m f := Real.sq_sqrt hf_sq_pos.le
    rw [inv_pow, hnsq, inv_mul_cancel₀ hf_sq_pos.ne']
  have hg_norm1 : l2Norm m g = 1 := by unfold l2Norm; rw [hg_sq1, Real.sqrt_one]
  have hg_iter_eq : l2Norm m (syrOpIter m k g) = (l2Norm m f)⁻¹ * l2Norm m (syrOpIter m k f) := by
    have hlin : syrOpIter m k g = fun y => (l2Norm m f)⁻¹ * syrOpIter m k f y :=
      syrOpIter_smul m k (l2Norm m f)⁻¹ f
    unfold l2Norm l2NormSq
    rw [hlin]
    have hterm : ∀ y : ZMod m, ((l2Norm m f)⁻¹ * syrOpIter m k f y) ^ 2 =
        (l2Norm m f)⁻¹ ^ 2 * (syrOpIter m k f y) ^ 2 := fun y => by ring
    rw [Finset.sum_congr rfl fun y _ => hterm y, ← Finset.mul_sum,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hf_norm_pos.le)]
    rfl
  have hf_norm_lb : c * l2Norm m f ≤ l2Norm m (syrOpIter m k f) := by
    unfold l2Norm
    calc c * Real.sqrt (l2NormSq m f)
        = Real.sqrt (c ^ 2) * Real.sqrt (l2NormSq m f) := by rw [Real.sqrt_sq hc_nn]
      _ = Real.sqrt (c ^ 2 * l2NormSq m f) := (Real.sqrt_mul (sq_nonneg _) _).symm
      _ ≤ Real.sqrt (l2NormSq m (syrOpIter m k f)) := Real.sqrt_le_sqrt hf_lb
  have hg_lb : 1 - ε ≤ l2Norm m (syrOpIter m k g) := by
    rw [hg_iter_eq]
    have hc_le : c ≤ (l2Norm m f)⁻¹ * l2Norm m (syrOpIter m k f) := by
      calc c = (l2Norm m f)⁻¹ * (c * l2Norm m f) := by field_simp [hf_norm_pos.ne']
        _ ≤ (l2Norm m f)⁻¹ * l2Norm m (syrOpIter m k f) :=
            mul_le_mul_of_nonneg_left hf_norm_lb (inv_nonneg.mpr hf_norm_pos.le)
    have h1_eps : 1 - ε ≤ c := by dsimp only [c]; linarith
    exact h1_eps.trans hc_le
  have hg_ub : l2Norm m (syrOpIter m k g) ≤ 1 :=
    (syrOpIter_l2Norm_le hm5 hm6 k g).trans_eq hg_norm1
  exact ⟨g, hg_mean, hg_norm1, hg_lb, hg_ub⟩

end Part4FrostmanDimensionAndDyadicPackets

section Part5JInvolutionAntiIsoAndMissingValuation

/-! ### Part 5: `J`-Involution Binary-Tree Anti-Isomorphism & Missing Valuations `{0, 1, 3, 7}` -/

/-- Even binary-tree affine generator `g₀(z) := 2 z` on `ℤ_[2]`. -/
noncomputable def g0Tree (z : ℤ_[2]) : ℤ_[2] := 2 * z

/-- Odd binary-tree affine generator `g₁(z) := (2 z - 1) / 3` on `ℤ_[2]`. -/
noncomputable def g1Tree (z : ℤ_[2]) : ℤ_[2] := (2 * z - 1) * inv3Padic

/-- Finite binary-tree word action `g_{b₁} ∘ ⋯ ∘ g_{b_k}` on `ℤ_[2]`. -/
noncomputable def treeWord : List Bool → ℤ_[2] → ℤ_[2]
  | [], z => z
  | false :: bs, z => g0Tree (treeWord bs z)
  | true :: bs, z => g1Tree (treeWord bs z)

/-- Exact binary-tree intertwiner `J ∘ g₀ = g₁ ∘ J` (`[CR4]`). -/
theorem jInv_comp_g0Tree (z : ℤ_[2]) :
    bitFlipInvolution (g0Tree z) = g1Tree (bitFlipInvolution z) := by
  have h2m := bitFlipInvolution_two_mul z
  have h3 : 3 * bitFlipInvolution (2 * z) = 2 * bitFlipInvolution z - 1 := by
    linear_combination h2m
  unfold g0Tree g1Tree
  calc bitFlipInvolution (2 * z)
      = (3 * bitFlipInvolution (2 * z)) * inv3Padic := by
        rw [mul_assoc, mul_comm (bitFlipInvolution (2 * z)) inv3Padic, ← mul_assoc,
          three_mul_inv3Padic, one_mul]
    _ = (2 * bitFlipInvolution z - 1) * inv3Padic := by rw [h3]

/-- Exact dual binary-tree intertwiner `J ∘ g₁ = g₀ ∘ J` (`[CR4]`). -/
theorem jInv_comp_g1Tree (z : ℤ_[2]) :
    bitFlipInvolution (g1Tree z) = g0Tree (bitFlipInvolution z) := by
  have h := congrArg bitFlipInvolution (jInv_comp_g0Tree (bitFlipInvolution z))
  rw [bitFlipInvolution_involutive, bitFlipInvolution_involutive] at h
  exact h.symm

/-- Exact binary-tree anti-isomorphism on arbitrary bit words: `J(g_w z) = g_{¬w}(J z)` (`[CR4]`). -/
theorem jInv_treeWord (bs : List Bool) (z : ℤ_[2]) :
    bitFlipInvolution (treeWord bs z) = treeWord (bs.map Bool.not) (bitFlipInvolution z) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false =>
      simp only [treeWord, List.map_cons, Bool.not_false]
      rw [jInv_comp_g0Tree, ih]
    | true =>
      simp only [treeWord, List.map_cons, Bool.not_true]
      rw [jInv_comp_g1Tree, ih]

/-- Orbit conjugacy & `3 * Phi` recurrences package for `J` and `T = compStep2` (`[CR4]`, `[CS4]`). -/
theorem jInv_orbit_conjugacy_and_phi_recurrences :
    (∀ (k : ℕ) (z : ℤ_[2]), bitFlipInvolution ((compStep2^[k]) z) = (compStep2^[k]) (bitFlipInvolution z)) ∧
    (∀ (k : ℕ) (z : ℤ_[2]), Phi ((compStep2^[k]) z) = (shift2^[k]) (Phi z)) ∧
    ((3 : ℤ_[2]) * Phi (1 : ℤ_[2]) = -1) ∧
    (∀ x : ℤ_[2], 2 * Phi (compStep2 x) + (collatzBit2 x 0 : ℤ_[2]) = Phi x) ∧
    (∀ x y : ℤ_[2], ‖bitFlipInvolution x - bitFlipInvolution y‖ = ‖x - y‖) ∧
    (∀ z : ℤ_[2], bitFlipInvolution z ≠ z) :=
  ⟨bitFlipInvolution_compStep2_iter, Phi_compStep2_iter, three_mul_Phi_one,
    two_mul_Phi_compStep2, norm_bitFlipInvolution_sub, bitFlipInvolution_ne_self⟩

/-- The `2`-adic involution sum invariant `S(z) := J(z) + z + 1` (`[CW2]`). -/
noncomputable def jSumPlusOne (z : ℤ_[2]) : ℤ_[2] :=
  bitFlipInvolution z + z + 1

/-- Exact `J`-invariance of `S`: `S(J(z)) = S(z)`. -/
theorem jSumPlusOne_jInv (z : ℤ_[2]) :
    jSumPlusOne (bitFlipInvolution z) = jSumPlusOne z := by
  unfold jSumPlusOne
  rw [bitFlipInvolution_involutive]
  ring

/-- 1-step `2`-multiplication scaling law: `3 S(2 w) = 2 S(w) + 4 w` (`[CW2]`). -/
theorem three_mul_jSumPlusOne_two_mul (w : ℤ_[2]) :
    3 * jSumPlusOne (2 * w) = 2 * jSumPlusOne w + 4 * w := by
  unfold jSumPlusOne
  have h2m := bitFlipInvolution_two_mul w
  linear_combination h2m

/-- Exact `m`-step `[CW2]` scaling identity:
`3^m S(2^m w) = 2^m S(w) + 2^m (3^m - 1) w` for ALL `m : ℕ` and `w : ℤ_[2]`. -/
theorem three_pow_mul_jSumPlusOne_pow_two_mul (m : ℕ) (w : ℤ_[2]) :
    (3 : ℤ_[2]) ^ m * jSumPlusOne ((2 : ℤ_[2]) ^ m * w) =
      (2 : ℤ_[2]) ^ m * jSumPlusOne w + (2 : ℤ_[2]) ^ m * (((3 ^ m - 1 : ℕ) : ℤ_[2]) * w) := by
  induction m generalizing w with
  | zero => simp
  | succ m ih =>
    have hpow3 : 1 ≤ 3 ^ m := Nat.pow_pos (by decide : 0 < 3)
    have hnat_id : 3 ^ (m + 1) - 1 = 3 * (3 ^ m - 1) + 2 := by
      rw [pow_succ']
      omega
    have hcast_id : ((3 ^ (m + 1) - 1 : ℕ) : ℤ_[2]) = 3 * ((3 ^ m - 1 : ℕ) : ℤ_[2]) + 2 := by
      exact_mod_cast hnat_id
    calc (3 : ℤ_[2]) ^ (m + 1) * jSumPlusOne ((2 : ℤ_[2]) ^ (m + 1) * w)
        = (3 : ℤ_[2]) * ((3 : ℤ_[2]) ^ m * jSumPlusOne ((2 : ℤ_[2]) ^ m * (2 * w))) := by
          rw [pow_succ', pow_succ, mul_assoc ((2 : ℤ_[2]) ^ m) 2 w, mul_assoc]
      _ = (3 : ℤ_[2]) * ((2 : ℤ_[2]) ^ m * jSumPlusOne (2 * w) +
            (2 : ℤ_[2]) ^ m * (((3 ^ m - 1 : ℕ) : ℤ_[2]) * (2 * w))) := by rw [ih (2 * w)]
      _ = (2 : ℤ_[2]) ^ m * (3 * jSumPlusOne (2 * w)) +
            (2 : ℤ_[2]) ^ (m + 1) * (3 * ((3 ^ m - 1 : ℕ) : ℤ_[2]) * w) := by
          rw [pow_succ]; ring
      _ = (2 : ℤ_[2]) ^ m * (2 * jSumPlusOne w + 4 * w) +
            (2 : ℤ_[2]) ^ (m + 1) * (3 * ((3 ^ m - 1 : ℕ) : ℤ_[2]) * w) := by
          rw [three_mul_jSumPlusOne_two_mul]
      _ = (2 : ℤ_[2]) ^ (m + 1) * jSumPlusOne w +
            (2 : ℤ_[2]) ^ (m + 1) * (((3 ^ (m + 1) - 1 : ℕ) : ℤ_[2]) * w) := by
          rw [hcast_id, pow_succ]; ring

theorem two_dvd_jSumPlusOne (z : ℤ_[2]) : (2 : ℤ_[2]) ∣ jSumPlusOne z := by
  have h1 := two_dvd_bitFlipInvolution_add_sub_one z
  have heq : jSumPlusOne z = (bitFlipInvolution z + z - 1) + 2 := by
    unfold jSumPlusOne; ring
  rw [heq]
  exact dvd_add h1 dvd_rfl

/-- Exact mod-`4` congruence `J(z) + z ≡ -1 (mod 4)` (`[CV4]`, `[CW2]`):
`(4 : ℤ_[2]) ∣ J(z) + z + 1` for EVERY `z : ℤ_[2]`. -/
theorem four_dvd_jSumPlusOne (z : ℤ_[2]) : (4 : ℤ_[2]) ∣ jSumPlusOne z := by
  have h_even_case : ∀ w : ℤ_[2], (4 : ℤ_[2]) ∣ jSumPlusOne (2 * w) := fun w => by
    have h3 : (4 : ℤ_[2]) ∣ 3 * jSumPlusOne (2 * w) := by
      rw [three_mul_jSumPlusOne_two_mul]
      rcases two_dvd_jSumPlusOne w with ⟨q, hq⟩
      refine ⟨q + w, ?_⟩
      rw [hq]; ring
    rcases h3 with ⟨c, hc⟩
    refine ⟨c * inv3Padic, ?_⟩
    calc jSumPlusOne (2 * w) = (inv3Padic * 3) * jSumPlusOne (2 * w) := by
          rw [inv3Padic_mul_three, one_mul]
      _ = inv3Padic * (3 * jSumPlusOne (2 * w)) := by ring
      _ = inv3Padic * (4 * c) := by rw [hc]
      _ = 4 * (c * inv3Padic) := by ring
  by_cases hz : (2 : ℤ_[2]) ∣ z
  · rcases hz with ⟨w, rfl⟩
    exact h_even_case w
  · have hJz : (2 : ℤ_[2]) ∣ bitFlipInvolution z := (two_dvd_bitFlipInvolution_iff z).mpr hz
    rcases hJz with ⟨w, hw⟩
    rw [← jSumPlusOne_jInv z, hw]
    exact h_even_case w

private theorem not_two_dvd_one_padic : ¬ (2 : ℤ_[2]) ∣ (1 : ℤ_[2]) := by
  intro hd
  have hu : IsUnit (2 : ℤ_[2]) := isUnit_of_dvd_one hd
  have hnorm1 : ‖(2 : ℤ_[2])‖ = 1 := PadicInt.isUnit_iff.mp hu
  have hnorm_half : ‖(2 : ℤ_[2])‖ = (1 / 2 : ℝ) := by
    have hne : (2 : ℤ_[2]) ≠ 0 := NeZero.ne 2
    have hv2 : (2 : ℤ_[2]).valuation = 1 := PadicInt.valuation_p
    rw [PadicInt.norm_eq_zpow_neg_valuation hne, hv2]
    norm_num
  linarith

private theorem padic2_valuation_pow_mul (r : ℕ) {c : ℤ_[2]} (hc : c ≠ 0) :
    ((2 : ℤ_[2]) ^ r * c).valuation = r + c.valuation := by
  have hv2 : (2 : ℤ_[2]).valuation = 1 := PadicInt.valuation_p
  rw [PadicInt.valuation_mul (pow_ne_zero r (NeZero.ne 2)) hc, PadicInt.valuation_pow, hv2, mul_one]

private theorem not_two_dvd_unit {u : ℤ_[2]} (hu : IsUnit u) : ¬ (2 : ℤ_[2]) ∣ u := by
  intro hd
  exact not_two_dvd_one_padic (dvd_trans hd hu.dvd)

private theorem not_two_dvd_odd_nat (n : ℕ) (hn : Odd n) : ¬ (2 : ℤ_[2]) ∣ (n : ℤ_[2]) := by
  rcases hn with ⟨k, rfl⟩
  intro ⟨q, hq⟩
  apply not_two_dvd_one_padic
  refine ⟨q - k, ?_⟩
  have h1 : (2 : ℤ_[2]) * (k : ℤ_[2]) + 1 = (2 : ℤ_[2]) * q := by
    exact_mod_cast hq
  linear_combination h1

private theorem odd_nat_cast_ne_zero (n : ℕ) (hn : Odd n) : (n : ℤ_[2]) ≠ 0 := fun h0 =>
  not_two_dvd_odd_nat n hn (h0 ▸ dvd_zero 2)

private theorem valuation_eq_zero_of_not_two_dvd {x : ℤ_[2]} (hx : ¬ (2 : ℤ_[2]) ∣ x) :
    x ≠ 0 ∧ x.valuation = 0 := by
  have hne : x ≠ 0 := fun h0 => hx (h0 ▸ dvd_zero 2)
  refine ⟨hne, ?_⟩
  by_contra h0
  have h1 : 1 ≤ x.valuation := Nat.pos_of_ne_zero h0
  have hmem : x ∈ (Ideal.span {(2 : ℤ_[2]) ^ 1} : Ideal ℤ_[2]) :=
    (PadicInt.mem_span_pow_iff_le_valuation x hne 1).mpr h1
  rw [pow_one, Ideal.mem_span_singleton] at hmem
  exact hx hmem

/-- Exact `2`-adic separation of `J` from the identity: `∀ z : ℤ_[2], ‖J(z) - z‖ = 1`. -/
theorem norm_bitFlipInvolution_sub_self (z : ℤ_[2]) :
    ‖bitFlipInvolution z - z‖ = 1 := by
  have hnot2 : ¬ (2 : ℤ_[2]) ∣ (bitFlipInvolution z - z) := by
    intro hdiff
    apply not_two_dvd_one_padic
    have h1 : (1 : ℤ_[2]) = jSumPlusOne z - 2 * z - (bitFlipInvolution z - z) := by
      unfold jSumPlusOne; ring
    rw [h1]
    exact dvd_sub (dvd_sub (two_dvd_jSumPlusOne z) (dvd_mul_right 2 z)) hdiff
  have ⟨hne, hv⟩ := valuation_eq_zero_of_not_two_dvd hnot2
  rw [PadicInt.norm_eq_zpow_neg_valuation hne, hv]
  simp

private theorem padic_valuation_add_eq_left {x y : ℤ_[2]} (hx : x ≠ 0) (hy : y ≠ 0)
    (hlt : x.valuation < y.valuation) :
    x + y ≠ 0 ∧ (x + y).valuation = x.valuation := by
  have hneg_val : ∀ w : ℤ_[2], w ≠ 0 → (-w).valuation = w.valuation := fun w hw => by
    have hn : ‖-w‖ = ‖w‖ := norm_neg w
    rw [PadicInt.norm_eq_zpow_neg_valuation (neg_ne_zero.mpr hw),
      PadicInt.norm_eq_zpow_neg_valuation hw] at hn
    have hz := (zpow_right_inj₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)).mp hn
    omega
  have hne : x + y ≠ 0 := by
    intro h0
    have heq : y = -x := eq_neg_of_add_eq_zero_right h0
    have hv := congrArg PadicInt.valuation heq
    rw [hneg_val x hx] at hv
    omega
  refine ⟨hne, le_antisymm ?_ ?_⟩
  · have hmin := PadicInt.le_valuation_add (x := x + y) (y := -y) (by simpa [add_neg_cancel_right] using hx)
    rw [add_neg_cancel_right, hneg_val y hy] at hmin
    omega
  · have hmin := PadicInt.le_valuation_add hne
    omega

private theorem padic_valuation_mul_odd_nat (c : ℕ) (hc : Odd c) {x : ℤ_[2]} (hx : x ≠ 0) :
    (c : ℤ_[2]) * x ≠ 0 ∧ ((c : ℤ_[2]) * x).valuation = x.valuation := by
  have ⟨hc_ne, hc_val⟩ := valuation_eq_zero_of_not_two_dvd (not_two_dvd_odd_nat c hc)
  refine ⟨mul_ne_zero hc_ne hx, ?_⟩
  rw [PadicInt.valuation_mul hc_ne hx, hc_val, zero_add]

private theorem padic_valuation_pow_two_mul (r : ℕ) {u : ℤ_[2]} (hu : ¬ (2 : ℤ_[2]) ∣ u) :
    (2 : ℤ_[2]) ^ r * u ≠ 0 ∧ ((2 : ℤ_[2]) ^ r * u).valuation = r := by
  have ⟨hu_ne, hu_val⟩ := valuation_eq_zero_of_not_two_dvd hu
  refine ⟨mul_ne_zero (pow_ne_zero r (NeZero.ne 2)) hu_ne, ?_⟩
  rw [padic2_valuation_pow_mul r hu_ne, hu_val, add_zero]

private theorem odd_three_pow_sub_one_mod_four (m : ℕ) (hm : Odd m) : (3 ^ m - 1) % 4 = 2 := by
  rcases hm with ⟨t, rfl⟩
  have hmod : 3 ^ (2 * t + 1) % 4 = 3 := by
    induction t with
    | zero => decide
    | succ t ih =>
      rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by omega, pow_add, Nat.mul_mod]
      norm_num [ih]
  let N := 3 ^ (2 * t + 1)
  have hpos : 1 ≤ N := Nat.pow_pos (by decide : 0 < 3)
  have hNmod : N % 4 = 3 := hmod
  change (N - 1) % 4 = 2
  omega

private theorem even_three_pow_sub_one_mod_eight (m : ℕ) (hm : Even m) : (3 ^ m - 1) % 8 = 0 := by
  rcases hm with ⟨t, rfl⟩
  have hmod : 3 ^ (t + t) % 8 = 1 := by
    induction t with
    | zero => decide
    | succ t ih =>
      rw [show t + 1 + (t + 1) = (t + t) + 2 by omega, pow_add, Nat.mul_mod]
      norm_num [ih]
  let N := 3 ^ (t + t)
  have hpos : 1 ≤ N := Nat.pow_pos (by decide : 0 < 3)
  have hNmod : N % 8 = 1 := hmod
  change (N - 1) % 8 = 0
  omega

private theorem pow_dvd_of_three_pow_mul_dvd (m r : ℕ) (x : ℤ_[2])
    (h : (2 : ℤ_[2]) ^ r ∣ (3 : ℤ_[2]) ^ m * x) :
    (2 : ℤ_[2]) ^ r ∣ x := by
  rcases h with ⟨q, hq⟩
  refine ⟨q * inv3Padic ^ m, ?_⟩
  calc x = (inv3Padic * 3) ^ m * x := by rw [inv3Padic_mul_three, one_pow, one_mul]
    _ = inv3Padic ^ m * ((3 : ℤ_[2]) ^ m * x) := by rw [mul_pow]; ring
    _ = inv3Padic ^ m * ((2 : ℤ_[2]) ^ r * q) := by rw [hq]
    _ = (2 : ℤ_[2]) ^ r * (q * inv3Padic ^ m) := by ring

private theorem valuation_three_pow_mul_sub_one_odd (m : ℕ) (hm : Odd m) {w : ℤ_[2]}
    (hw : ¬ (2 : ℤ_[2]) ∣ w) :
    ((3 ^ m - 1 : ℕ) : ℤ_[2]) * w ≠ 0 ∧ (((3 ^ m - 1 : ℕ) : ℤ_[2]) * w).valuation = 1 := by
  have hmod := odd_three_pow_sub_one_mod_four m hm
  let q := (3 ^ m - 1) / 2
  have hq_odd : Odd q := ⟨(3 ^ m - 1) / 4, by dsimp only [q]; omega⟩
  have hnat : 3 ^ m - 1 = 2 * q := by dsimp only [q]; omega
  have hcast : ((3 ^ m - 1 : ℕ) : ℤ_[2]) * w = (2 : ℤ_[2]) ^ 1 * ((q : ℤ_[2]) * w) := by
    rw [hnat, pow_one]; push_cast; ring
  rw [hcast]
  have ⟨hw_ne, hw_val⟩ := valuation_eq_zero_of_not_two_dvd hw
  have ⟨hqw_ne, hqw_val⟩ := padic_valuation_mul_odd_nat q hq_odd hw_ne
  refine ⟨mul_ne_zero (pow_ne_zero 1 (NeZero.ne 2)) hqw_ne, ?_⟩
  rw [padic2_valuation_pow_mul 1 hqw_ne, hqw_val, hw_val, add_zero]

private theorem ge_two_valuation_of_four_dvd {x : ℤ_[2]} (hx : x ≠ 0) (h4 : (4 : ℤ_[2]) ∣ x) :
    2 ≤ x.valuation := by
  have hpow : (2 : ℤ_[2]) ^ 2 ∣ x := by
    have h : (2 : ℤ_[2]) ^ 2 = 4 := by norm_num
    rwa [h]
  rw [← Ideal.mem_span_singleton] at hpow
  exact (PadicInt.mem_span_pow_iff_le_valuation x hx 2).mp hpow

private theorem jSumPlusOne_odd_valuation_dichotomy (w : ℤ_[2]) (hw : ¬ (2 : ℤ_[2]) ∣ w)
    (hSw : jSumPlusOne w ≠ 0) :
    (jSumPlusOne w).valuation = 2 ∨ 4 ≤ (jSumPlusOne w).valuation := by
  have hJw_dvd : (2 : ℤ_[2]) ∣ bitFlipInvolution w := (two_dvd_bitFlipInvolution_iff w).mpr hw
  have hJw_ne : bitFlipInvolution w ≠ 0 := by
    intro h0
    have hw_eq : w = -1 := by
      have hi := congrArg bitFlipInvolution h0
      rw [bitFlipInvolution_involutive, bitFlipInvolution_small_values.1] at hi
      exact hi
    apply hSw
    unfold jSumPlusOne
    rw [h0, hw_eq]; ring
  let r : ℕ := (bitFlipInvolution w).valuation
  have hr1 : 1 ≤ r := by
    have hmem : bitFlipInvolution w ∈ (Ideal.span {(2 : ℤ_[2]) ^ 1} : Ideal ℤ_[2]) := by
      rw [pow_one, Ideal.mem_span_singleton]; exact hJw_dvd
    exact (PadicInt.mem_span_pow_iff_le_valuation _ hJw_ne 1).mp hmem
  let u : ℤ_[2] := (PadicInt.unitCoeff hJw_ne : ℤ_[2])
  have hu_not2 : ¬ (2 : ℤ_[2]) ∣ u := not_two_dvd_unit (Units.isUnit _)
  have hJw_eq : bitFlipInvolution w = (2 : ℤ_[2]) ^ r * u := by
    dsimp only [u, r]
    rw [mul_comm]
    exact PadicInt.unitCoeff_spec hJw_ne
  have hS_eq : jSumPlusOne w = jSumPlusOne ((2 : ℤ_[2]) ^ r * u) := by
    rw [← jSumPlusOne_jInv w, hJw_eq]
  have hSr_ne : jSumPlusOne ((2 : ℤ_[2]) ^ r * u) ≠ 0 := hS_eq ▸ hSw
  rw [hS_eq]
  by_cases hr_one : r = 1
  · left
    rw [hr_one, pow_one] at hSr_ne ⊢
    have h3 : (3 : ℤ_[2]) * jSumPlusOne (2 * u) = 4 * u + 2 * jSumPlusOne u := by
      rw [three_mul_jSumPlusOne_two_mul, add_comm]
    have h4u : (2 : ℤ_[2]) ^ 2 * u ≠ 0 ∧ ((2 : ℤ_[2]) ^ 2 * u).valuation = 2 :=
      padic_valuation_pow_two_mul 2 hu_not2
    have h4u' : (4 : ℤ_[2]) * u = (2 : ℤ_[2]) ^ 2 * u := by norm_num
    have h3S_val : ((3 : ℤ_[2]) * jSumPlusOne (2 * u)).valuation = 2 := by
      by_cases hSu : jSumPlusOne u = 0
      · rw [h3, hSu, mul_zero, add_zero, h4u']; exact h4u.2
      · have hSu_ge2 : 2 ≤ (jSumPlusOne u).valuation :=
          ge_two_valuation_of_four_dvd hSu (four_dvd_jSumPlusOne u)
        have h2Su_ne : (2 : ℤ_[2]) ^ 1 * jSumPlusOne u ≠ 0 :=
          mul_ne_zero (pow_ne_zero 1 (NeZero.ne 2)) hSu
        have h2Su_val : ((2 : ℤ_[2]) * jSumPlusOne u).valuation = 1 + (jSumPlusOne u).valuation := by
          rw [← pow_one (2 : ℤ_[2])]
          exact padic2_valuation_pow_mul 1 hSu
        have hlt : ((4 : ℤ_[2]) * u).valuation < ((2 : ℤ_[2]) * jSumPlusOne u).valuation := by
          rw [h4u', h4u.2, h2Su_val]; omega
        have h2Su_ne' : (2 : ℤ_[2]) * jSumPlusOne u ≠ 0 := by simpa [pow_one] using h2Su_ne
        have h4u_ne' : (4 : ℤ_[2]) * u ≠ 0 := by rw [h4u']; exact h4u.1
        rw [h3]
        exact (padic_valuation_add_eq_left h4u_ne' h2Su_ne' hlt).2.trans (by rw [h4u']; exact h4u.2)
    have ⟨_, hmul3⟩ := padic_valuation_mul_odd_nat 3 (by decide) hSr_ne
    have h3_cast : ((3 : ℕ) : ℤ_[2]) * jSumPlusOne (2 * u) = (3 : ℤ_[2]) * jSumPlusOne (2 * u) := by
      push_cast; rfl
    rw [← h3_cast, hmul3] at h3S_val
    exact h3S_val
  · right
    have hr_ge2 : 2 ≤ r := by omega
    by_cases hr_odd : Odd r
    · have h3m_eq := three_pow_mul_jSumPlusOne_pow_two_mul r u
      have ⟨h3u_ne, h3u_val⟩ := valuation_three_pow_mul_sub_one_odd r hr_odd hu_not2
      have hterm2_ne : (2 : ℤ_[2]) ^ r * (((3 ^ r - 1 : ℕ) : ℤ_[2]) * u) ≠ 0 :=
        mul_ne_zero (pow_ne_zero r (NeZero.ne 2)) h3u_ne
      have hterm2_val : ((2 : ℤ_[2]) ^ r * (((3 ^ r - 1 : ℕ) : ℤ_[2]) * u)).valuation = r + 1 := by
        rw [padic2_valuation_pow_mul r h3u_ne, h3u_val]
      have hr_ge3 : 3 ≤ r := by rcases hr_odd with ⟨t, ht⟩; omega
      have h3r_val : ((3 : ℤ_[2]) ^ r * jSumPlusOne ((2 : ℤ_[2]) ^ r * u)).valuation = r + 1 := by
        by_cases hSu : jSumPlusOne u = 0
        · rw [h3m_eq, hSu, mul_zero, zero_add]; exact hterm2_val
        · have hSu_ge2 : 2 ≤ (jSumPlusOne u).valuation :=
            ge_two_valuation_of_four_dvd hSu (four_dvd_jSumPlusOne u)
          have hterm1_ne : (2 : ℤ_[2]) ^ r * jSumPlusOne u ≠ 0 :=
            mul_ne_zero (pow_ne_zero r (NeZero.ne 2)) hSu
          have hterm1_val : ((2 : ℤ_[2]) ^ r * jSumPlusOne u).valuation = r + (jSumPlusOne u).valuation :=
            padic2_valuation_pow_mul r hSu
          have hlt : ((2 : ℤ_[2]) ^ r * (((3 ^ r - 1 : ℕ) : ℤ_[2]) * u)).valuation <
              ((2 : ℤ_[2]) ^ r * jSumPlusOne u).valuation := by
            rw [hterm2_val, hterm1_val]; omega
          rw [h3m_eq, add_comm]
          exact (padic_valuation_add_eq_left hterm2_ne hterm1_ne hlt).2.trans hterm2_val
      have ⟨_, hmul3r⟩ := padic_valuation_mul_odd_nat (3 ^ r) (Odd.pow (by decide)) hSr_ne
      have h3r_cast : ((3 ^ r : ℕ) : ℤ_[2]) * jSumPlusOne ((2 : ℤ_[2]) ^ r * u) =
          (3 : ℤ_[2]) ^ r * jSumPlusOne ((2 : ℤ_[2]) ^ r * u) := by
        push_cast; rfl
      rw [← h3r_cast, hmul3r] at h3r_val
      omega
    · have hr_even : Even r := Nat.not_odd_iff_even.mp hr_odd
      have hmod8 := even_three_pow_sub_one_mod_eight r hr_even
      have h4_div : (4 : ℤ_[2]) ∣ ((3 ^ r - 1 : ℕ) : ℤ_[2]) * u := by
        refine ⟨(((3 ^ r - 1) / 4 : ℕ) : ℤ_[2]) * u, ?_⟩
        have hnat : 3 ^ r - 1 = 4 * ((3 ^ r - 1) / 4) := by omega
        calc ((3 ^ r - 1 : ℕ) : ℤ_[2]) * u = ((4 * ((3 ^ r - 1) / 4) : ℕ) : ℤ_[2]) * u := by
              rw [← hnat]
          _ = 4 * ((((3 ^ r - 1) / 4 : ℕ) : ℤ_[2]) * u) := by push_cast; ring
      have hdvd_4 : (2 : ℤ_[2]) ^ 2 ∣ jSumPlusOne u + ((3 ^ r - 1 : ℕ) : ℤ_[2]) * u := by
        have h24 : (2 : ℤ_[2]) ^ 2 = 4 := by norm_num
        rw [h24]
        exact dvd_add (four_dvd_jSumPlusOne u) h4_div
      have hdvd_mul : (2 : ℤ_[2]) ^ (r + 2) ∣ (3 : ℤ_[2]) ^ r * jSumPlusOne ((2 : ℤ_[2]) ^ r * u) := by
        rw [three_pow_mul_jSumPlusOne_pow_two_mul, ← mul_add, pow_add]
        exact mul_dvd_mul_left ((2 : ℤ_[2]) ^ r) hdvd_4
      have hdvd_S := pow_dvd_of_three_pow_mul_dvd r (r + 2) _ hdvd_mul
      rw [← Ideal.mem_span_singleton] at hdvd_S
      have hge := (PadicInt.mem_span_pow_iff_le_valuation _ hSr_ne (r + 2)).mp hdvd_S
      omega

/-- **Exact `[CW2]` Missing-Valuation Theorem (`v_2(J(z) + z + 1) ∉ {0, 1, 3, 7}`)**:
1. For EVERY `z : ℤ_[2]` with `J(z) + z + 1 ≠ 0`, `v_2(J(z) + z + 1) ∉ ({0, 1, 3, 7} : Finset ℕ)`
   (equivalently, `v_2(S(z)) ≥ 2` and `v_2(S(z)) ≠ 3` and `v_2(S(z)) ≠ 7`).
2. Every adjacent valuation `{2, 4, 5, 6}` IS attained concretely at `{2, 8, -4, 16}`! -/
theorem wall1_jInv_missing_valuations :
    (∀ z : ℤ_[2], jSumPlusOne z ≠ 0 →
      2 ≤ (jSumPlusOne z).valuation ∧
      (jSumPlusOne z).valuation ∉ ({0, 1, 3, 7} : Finset ℕ)) ∧
    (jSumPlusOne (2 : ℤ_[2]) ≠ 0 ∧ (jSumPlusOne (2 : ℤ_[2])).valuation = 2) ∧
    (jSumPlusOne (8 : ℤ_[2]) ≠ 0 ∧ (jSumPlusOne (8 : ℤ_[2])).valuation = 4) ∧
    (jSumPlusOne (-4 : ℤ_[2]) ≠ 0 ∧ (jSumPlusOne (-4 : ℤ_[2])).valuation = 5) ∧
    (jSumPlusOne (16 : ℤ_[2]) ≠ 0 ∧ (jSumPlusOne (16 : ℤ_[2])).valuation = 6) := by
  have hmain : ∀ z : ℤ_[2], jSumPlusOne z ≠ 0 →
      2 ≤ (jSumPlusOne z).valuation ∧
      (jSumPlusOne z).valuation ∉ ({0, 1, 3, 7} : Finset ℕ) := fun z hz => by
    have hge2 : 2 ≤ (jSumPlusOne z).valuation :=
      ge_two_valuation_of_four_dvd hz (four_dvd_jSumPlusOne z)
    refine ⟨hge2, ?_⟩
    obtain ⟨z₀, hSz₀, h2z₀⟩ : ∃ z₀ : ℤ_[2], jSumPlusOne z₀ = jSumPlusOne z ∧ (2 : ℤ_[2]) ∣ z₀ := by
      by_cases hz2 : (2 : ℤ_[2]) ∣ z
      · exact ⟨z, rfl, hz2⟩
      · exact ⟨bitFlipInvolution z, jSumPlusOne_jInv z, (two_dvd_bitFlipInvolution_iff z).mpr hz2⟩
    have hz₀_ne : z₀ ≠ 0 := by
      intro h0
      apply hz
      rw [← hSz₀, h0]
      unfold jSumPlusOne
      rw [bitFlipInvolution_small_values.1]; ring
    let m : ℕ := z₀.valuation
    have hm1 : 1 ≤ m := by
      have hmem : z₀ ∈ (Ideal.span {(2 : ℤ_[2]) ^ 1} : Ideal ℤ_[2]) := by
        rw [pow_one, Ideal.mem_span_singleton]; exact h2z₀
      exact (PadicInt.mem_span_pow_iff_le_valuation z₀ hz₀_ne 1).mp hmem
    let w : ℤ_[2] := (PadicInt.unitCoeff hz₀_ne : ℤ_[2])
    have hw : ¬ (2 : ℤ_[2]) ∣ w := not_two_dvd_unit (Units.isUnit _)
    have hz₀_eq : z₀ = (2 : ℤ_[2]) ^ m * w := by
      dsimp only [w, m]; rw [mul_comm]; exact PadicInt.unitCoeff_spec hz₀_ne
    have hSm_ne : jSumPlusOne ((2 : ℤ_[2]) ^ m * w) ≠ 0 := by
      rw [← hz₀_eq, hSz₀]; exact hz
    have hv_eq : (jSumPlusOne z).valuation = (jSumPlusOne ((2 : ℤ_[2]) ^ m * w)).valuation := by
      rw [← hSz₀, hz₀_eq]
    rw [hv_eq]
    by_cases hm_odd : Odd m
    · have h3m_eq := three_pow_mul_jSumPlusOne_pow_two_mul m w
      have ⟨h3w_ne, h3w_val⟩ := valuation_three_pow_mul_sub_one_odd m hm_odd hw
      have hterm2_ne : (2 : ℤ_[2]) ^ m * (((3 ^ m - 1 : ℕ) : ℤ_[2]) * w) ≠ 0 :=
        mul_ne_zero (pow_ne_zero m (NeZero.ne 2)) h3w_ne
      have hterm2_val : ((2 : ℤ_[2]) ^ m * (((3 ^ m - 1 : ℕ) : ℤ_[2]) * w)).valuation = m + 1 := by
        rw [padic2_valuation_pow_mul m h3w_ne, h3w_val]
      have h3m_val : ((3 : ℤ_[2]) ^ m * jSumPlusOne ((2 : ℤ_[2]) ^ m * w)).valuation = m + 1 := by
        by_cases hSw : jSumPlusOne w = 0
        · rw [h3m_eq, hSw, mul_zero, zero_add]; exact hterm2_val
        · have hSw_ge2 : 2 ≤ (jSumPlusOne w).valuation :=
            ge_two_valuation_of_four_dvd hSw (four_dvd_jSumPlusOne w)
          have hterm1_ne : (2 : ℤ_[2]) ^ m * jSumPlusOne w ≠ 0 :=
            mul_ne_zero (pow_ne_zero m (NeZero.ne 2)) hSw
          have hterm1_val : ((2 : ℤ_[2]) ^ m * jSumPlusOne w).valuation = m + (jSumPlusOne w).valuation :=
            padic2_valuation_pow_mul m hSw
          have hlt : ((2 : ℤ_[2]) ^ m * (((3 ^ m - 1 : ℕ) : ℤ_[2]) * w)).valuation <
              ((2 : ℤ_[2]) ^ m * jSumPlusOne w).valuation := by
            rw [hterm2_val, hterm1_val]; omega
          rw [h3m_eq, add_comm]
          exact (padic_valuation_add_eq_left hterm2_ne hterm1_ne hlt).2.trans hterm2_val
      have ⟨_, hmul3m⟩ := padic_valuation_mul_odd_nat (3 ^ m) (Odd.pow (by decide)) hSm_ne
      have h3m_cast : ((3 ^ m : ℕ) : ℤ_[2]) * jSumPlusOne ((2 : ℤ_[2]) ^ m * w) =
          (3 : ℤ_[2]) ^ m * jSumPlusOne ((2 : ℤ_[2]) ^ m * w) := by
        push_cast; rfl
      rw [← h3m_cast, hmul3m] at h3m_val
      rcases hm_odd with ⟨t, ht⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    · have hm_even : Even m := Nat.not_odd_iff_even.mp hm_odd
      have hm2 : 2 ≤ m := by rcases hm_even with ⟨t, ht⟩; omega
      by_cases hm_eq2 : m = 2
      · rw [hm_eq2] at hSm_ne ⊢
        have h3m_eq := three_pow_mul_jSumPlusOne_pow_two_mul 2 w
        have h8w : (2 : ℤ_[2]) ^ 2 * (((3 ^ 2 - 1 : ℕ) : ℤ_[2]) * w) = (2 : ℤ_[2]) ^ 5 * w := by
          norm_num; ring
        have ⟨h25w_ne, h25w_val⟩ := padic_valuation_pow_two_mul 5 hw
        have hval_cases : (jSumPlusOne ((2 : ℤ_[2]) ^ 2 * w)).valuation = 4 ∨
            (jSumPlusOne ((2 : ℤ_[2]) ^ 2 * w)).valuation = 5 := by
          have ⟨_, hmul9⟩ := padic_valuation_mul_odd_nat (3 ^ 2) (by decide) hSm_ne
          have h9_cast : ((3 ^ 2 : ℕ) : ℤ_[2]) * jSumPlusOne ((2 : ℤ_[2]) ^ 2 * w) =
              (3 : ℤ_[2]) ^ 2 * jSumPlusOne ((2 : ℤ_[2]) ^ 2 * w) := by
            push_cast; rfl
          by_cases hSw : jSumPlusOne w = 0
          · right
            have h9val : ((3 : ℤ_[2]) ^ 2 * jSumPlusOne ((2 : ℤ_[2]) ^ 2 * w)).valuation = 5 := by
              rw [h3m_eq, hSw, mul_zero, zero_add, h8w]; exact h25w_val
            rw [← h9_cast, hmul9] at h9val; exact h9val
          · rcases jSumPlusOne_odd_valuation_dichotomy w hw hSw with hSw2 | hSw4
            · left
              have hterm1_ne : (2 : ℤ_[2]) ^ 2 * jSumPlusOne w ≠ 0 :=
                mul_ne_zero (pow_ne_zero 2 (NeZero.ne 2)) hSw
              have hterm1_val : ((2 : ℤ_[2]) ^ 2 * jSumPlusOne w).valuation = 4 := by
                rw [padic2_valuation_pow_mul 2 hSw, hSw2]
              have hlt : ((2 : ℤ_[2]) ^ 2 * jSumPlusOne w).valuation <
                  ((2 : ℤ_[2]) ^ 5 * w).valuation := by
                rw [hterm1_val, h25w_val]; decide
              have h9val : ((3 : ℤ_[2]) ^ 2 * jSumPlusOne ((2 : ℤ_[2]) ^ 2 * w)).valuation = 4 := by
                rw [h3m_eq, h8w]
                exact (padic_valuation_add_eq_left hterm1_ne h25w_ne hlt).2.trans hterm1_val
              rw [← h9_cast, hmul9] at h9val; exact h9val
            · right
              have hterm1_ne : (2 : ℤ_[2]) ^ 2 * jSumPlusOne w ≠ 0 :=
                mul_ne_zero (pow_ne_zero 2 (NeZero.ne 2)) hSw
              have hterm1_val : 6 ≤ ((2 : ℤ_[2]) ^ 2 * jSumPlusOne w).valuation := by
                rw [padic2_valuation_pow_mul 2 hSw]; omega
              have hlt : ((2 : ℤ_[2]) ^ 5 * w).valuation <
                  ((2 : ℤ_[2]) ^ 2 * jSumPlusOne w).valuation := by
                rw [h25w_val]; omega
              have h9val : ((3 : ℤ_[2]) ^ 2 * jSumPlusOne ((2 : ℤ_[2]) ^ 2 * w)).valuation = 5 := by
                rw [h3m_eq, h8w, add_comm]
                exact (padic_valuation_add_eq_left h25w_ne hterm1_ne hlt).2.trans h25w_val
              rw [← h9_cast, hmul9] at h9val; exact h9val
        rcases hval_cases with hv | hv <;> simp [hv]
      · by_cases hm_eq4 : m = 4
        · rw [hm_eq4] at hSm_ne ⊢
          have h3m_eq := three_pow_mul_jSumPlusOne_pow_two_mul 4 w
          have h80w : (2 : ℤ_[2]) ^ 4 * (((3 ^ 4 - 1 : ℕ) : ℤ_[2]) * w) =
              (2 : ℤ_[2]) ^ 8 * ((5 : ℕ) * w) := by
            norm_num; ring
          have h5w_not2 : ¬ (2 : ℤ_[2]) ∣ ((5 : ℕ) : ℤ_[2]) * w := by
            intro ⟨q, hq⟩
            apply hw
            refine ⟨q - 2 * w, ?_⟩
            have h1 : (2 : ℤ_[2]) * (2 * w) + w = ((5 : ℕ) : ℤ_[2]) * w := by push_cast; ring
            linear_combination hq - h1
          have ⟨h28_ne, h28_val⟩ := padic_valuation_pow_two_mul 8 h5w_not2
          have hval_cases : (jSumPlusOne ((2 : ℤ_[2]) ^ 4 * w)).valuation = 6 ∨
              8 ≤ (jSumPlusOne ((2 : ℤ_[2]) ^ 4 * w)).valuation := by
            by_cases hSw : jSumPlusOne w = 0
            · right
              have ⟨_, hmul81⟩ := padic_valuation_mul_odd_nat (3 ^ 4) (by decide) hSm_ne
              have h81_cast : ((3 ^ 4 : ℕ) : ℤ_[2]) * jSumPlusOne ((2 : ℤ_[2]) ^ 4 * w) =
                  (3 : ℤ_[2]) ^ 4 * jSumPlusOne ((2 : ℤ_[2]) ^ 4 * w) := by
                push_cast; rfl
              have h81val : ((3 : ℤ_[2]) ^ 4 * jSumPlusOne ((2 : ℤ_[2]) ^ 4 * w)).valuation = 8 := by
                rw [h3m_eq, hSw, mul_zero, zero_add, h80w]; exact h28_val
              rw [← h81_cast, hmul81] at h81val; omega
            · rcases jSumPlusOne_odd_valuation_dichotomy w hw hSw with hSw2 | hSw4
              · left
                have hterm1_ne : (2 : ℤ_[2]) ^ 4 * jSumPlusOne w ≠ 0 :=
                  mul_ne_zero (pow_ne_zero 4 (NeZero.ne 2)) hSw
                have hterm1_val : ((2 : ℤ_[2]) ^ 4 * jSumPlusOne w).valuation = 6 := by
                  rw [padic2_valuation_pow_mul 4 hSw, hSw2]
                have hlt : ((2 : ℤ_[2]) ^ 4 * jSumPlusOne w).valuation <
                    ((2 : ℤ_[2]) ^ 8 * ((5 : ℕ) * w)).valuation := by
                  rw [hterm1_val, h28_val]; decide
                have h81val : ((3 : ℤ_[2]) ^ 4 * jSumPlusOne ((2 : ℤ_[2]) ^ 4 * w)).valuation = 6 := by
                  rw [h3m_eq, h80w]
                  exact (padic_valuation_add_eq_left hterm1_ne h28_ne hlt).2.trans hterm1_val
                have ⟨_, hmul81⟩ := padic_valuation_mul_odd_nat (3 ^ 4) (by decide) hSm_ne
                have h81_cast : ((3 ^ 4 : ℕ) : ℤ_[2]) * jSumPlusOne ((2 : ℤ_[2]) ^ 4 * w) =
                    (3 : ℤ_[2]) ^ 4 * jSumPlusOne ((2 : ℤ_[2]) ^ 4 * w) := by
                  push_cast; rfl
                rw [← h81_cast, hmul81] at h81val; exact h81val
              · right
                have hdvd_Sw4 : (2 : ℤ_[2]) ^ 4 ∣ jSumPlusOne w := by
                  rw [← Ideal.mem_span_singleton]
                  exact (PadicInt.mem_span_pow_iff_le_valuation _ hSw 4).mpr hSw4
                have hdvd_80 : (2 : ℤ_[2]) ^ 4 ∣ (((3 ^ 4 - 1 : ℕ) : ℤ_[2]) * w) := by
                  refine ⟨5 * w, ?_⟩
                  norm_num; ring
                have hdvd_sum : (2 : ℤ_[2]) ^ 8 ∣
                    (3 : ℤ_[2]) ^ 4 * jSumPlusOne ((2 : ℤ_[2]) ^ 4 * w) := by
                  rw [h3m_eq, ← mul_add, show (8 : ℕ) = 4 + 4 by decide, pow_add]
                  exact mul_dvd_mul_left ((2 : ℤ_[2]) ^ 4) (dvd_add hdvd_Sw4 hdvd_80)
                have hdvd_S := pow_dvd_of_three_pow_mul_dvd 4 8 _ hdvd_sum
                rw [← Ideal.mem_span_singleton] at hdvd_S
                exact (PadicInt.mem_span_pow_iff_le_valuation _ hSm_ne 8).mp hdvd_S
          rcases hval_cases with hv6 | hv8
          · simp [hv6]
          · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        · have hm6 : 6 ≤ m := by rcases hm_even with ⟨t, ht⟩; omega
          have hmod8 := even_three_pow_sub_one_mod_eight m hm_even
          have h4_div : (4 : ℤ_[2]) ∣ ((3 ^ m - 1 : ℕ) : ℤ_[2]) * w := by
            refine ⟨(((3 ^ m - 1) / 4 : ℕ) : ℤ_[2]) * w, ?_⟩
            have hnat : 3 ^ m - 1 = 4 * ((3 ^ m - 1) / 4) := by omega
            calc ((3 ^ m - 1 : ℕ) : ℤ_[2]) * w = ((4 * ((3 ^ m - 1) / 4) : ℕ) : ℤ_[2]) * w := by
                  rw [← hnat]
              _ = 4 * ((((3 ^ m - 1) / 4 : ℕ) : ℤ_[2]) * w) := by push_cast; ring
          have hdvd_4 : (2 : ℤ_[2]) ^ 2 ∣ jSumPlusOne w + ((3 ^ m - 1 : ℕ) : ℤ_[2]) * w := by
            have h24 : (2 : ℤ_[2]) ^ 2 = 4 := by norm_num
            rw [h24]
            exact dvd_add (four_dvd_jSumPlusOne w) h4_div
          have hdvd_mul : (2 : ℤ_[2]) ^ (m + 2) ∣
              (3 : ℤ_[2]) ^ m * jSumPlusOne ((2 : ℤ_[2]) ^ m * w) := by
            rw [three_pow_mul_jSumPlusOne_pow_two_mul, ← mul_add, pow_add]
            exact mul_dvd_mul_left ((2 : ℤ_[2]) ^ m) hdvd_4
          have hdvd_S := pow_dvd_of_three_pow_mul_dvd m (m + 2) _ hdvd_mul
          rw [← Ideal.mem_span_singleton] at hdvd_S
          have hge := (PadicInt.mem_span_pow_iff_le_valuation _ hSm_ne (m + 2)).mp hdvd_S
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
  -- Concrete valuation witnesses `{2, 4, 5, 6}`
  have hS1_eq : jSumPlusOne (1 : ℤ_[2]) = 4 := by
    unfold jSumPlusOne
    rw [bitFlipInvolution_small_values.2.2.1]; ring
  have hS2_eq : jSumPlusOne (2 : ℤ_[2]) = 4 := by
    unfold jSumPlusOne
    rw [bitFlipInvolution_small_values.2.2.2.1]; ring
  have hw2 : jSumPlusOne (2 : ℤ_[2]) ≠ 0 ∧ (jSumPlusOne (2 : ℤ_[2])).valuation = 2 := by
    have h4eq : (4 : ℤ_[2]) = (2 : ℤ_[2]) ^ 2 * 1 := by norm_num
    rw [hS2_eq, h4eq]
    exact padic_valuation_pow_two_mul 2 not_two_dvd_one_padic
  have hw8 : jSumPlusOne (8 : ℤ_[2]) ≠ 0 ∧ (jSumPlusOne (8 : ℤ_[2])).valuation = 4 := by
    have h27eq : ((27 : ℕ) : ℤ_[2]) * jSumPlusOne (8 : ℤ_[2]) = (2 : ℤ_[2]) ^ 4 * (15 : ℕ) := by
      have hs := three_pow_mul_jSumPlusOne_pow_two_mul 3 (1 : ℤ_[2])
      rw [hS1_eq] at hs
      have h8 : (2 : ℤ_[2]) ^ 3 * 1 = 8 := by norm_num
      rw [h8] at hs
      calc ((27 : ℕ) : ℤ_[2]) * jSumPlusOne 8 = (3 : ℤ_[2]) ^ 3 * jSumPlusOne 8 := by norm_num
        _ = (2 : ℤ_[2]) ^ 3 * 4 + (2 : ℤ_[2]) ^ 3 * (((3 ^ 3 - 1 : ℕ) : ℤ_[2]) * 1) := hs
        _ = (2 : ℤ_[2]) ^ 4 * (15 : ℕ) := by norm_num
    have hne8 : jSumPlusOne (8 : ℤ_[2]) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h27eq
      exact (padic_valuation_pow_two_mul 4 (not_two_dvd_odd_nat 15 (by decide))).1 h27eq.symm
    have ⟨_, hmul27⟩ := padic_valuation_mul_odd_nat 27 (by decide) hne8
    have hval15 := (padic_valuation_pow_two_mul 4 (not_two_dvd_odd_nat 15 (by decide))).2
    rw [← h27eq] at hval15
    exact ⟨hne8, hmul27.symm.trans hval15⟩
  have hSneg1_eq : jSumPlusOne (-1 : ℤ_[2]) = 0 := by
    unfold jSumPlusOne
    rw [bitFlipInvolution_small_values.2.1]; ring
  have hw_neg4 : jSumPlusOne (-4 : ℤ_[2]) ≠ 0 ∧ (jSumPlusOne (-4 : ℤ_[2])).valuation = 5 := by
    have h9eq : ((9 : ℕ) : ℤ_[2]) * jSumPlusOne (-4 : ℤ_[2]) = (2 : ℤ_[2]) ^ 5 * (-1 : ℤ_[2]) := by
      have hs := three_pow_mul_jSumPlusOne_pow_two_mul 2 (-1 : ℤ_[2])
      rw [hSneg1_eq] at hs
      have h4 : (2 : ℤ_[2]) ^ 2 * (-1 : ℤ_[2]) = -4 := by norm_num
      rw [h4] at hs
      calc ((9 : ℕ) : ℤ_[2]) * jSumPlusOne (-4) = (3 : ℤ_[2]) ^ 2 * jSumPlusOne (-4) := by norm_num
        _ = (2 : ℤ_[2]) ^ 2 * 0 + (2 : ℤ_[2]) ^ 2 * (((3 ^ 2 - 1 : ℕ) : ℤ_[2]) * (-1)) := hs
        _ = (2 : ℤ_[2]) ^ 5 * (-1 : ℤ_[2]) := by norm_num
    have hnot2_neg1 : ¬ (2 : ℤ_[2]) ∣ (-1 : ℤ_[2]) := fun ⟨q, hq⟩ =>
      not_two_dvd_one_padic ⟨-q, by linear_combination -hq⟩
    have hne_neg4 : jSumPlusOne (-4 : ℤ_[2]) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h9eq
      exact (padic_valuation_pow_two_mul 5 hnot2_neg1).1 h9eq.symm
    have ⟨_, hmul9⟩ := padic_valuation_mul_odd_nat 9 (by decide) hne_neg4
    have hval_neg1 := (padic_valuation_pow_two_mul 5 hnot2_neg1).2
    rw [← h9eq] at hval_neg1
    exact ⟨hne_neg4, hmul9.symm.trans hval_neg1⟩
  have hw16 : jSumPlusOne (16 : ℤ_[2]) ≠ 0 ∧ (jSumPlusOne (16 : ℤ_[2])).valuation = 6 := by
    have h81eq : ((81 : ℕ) : ℤ_[2]) * jSumPlusOne (16 : ℤ_[2]) = (2 : ℤ_[2]) ^ 6 * (21 : ℕ) := by
      have hs := three_pow_mul_jSumPlusOne_pow_two_mul 4 (1 : ℤ_[2])
      rw [hS1_eq] at hs
      have h16 : (2 : ℤ_[2]) ^ 4 * 1 = 16 := by norm_num
      rw [h16] at hs
      calc ((81 : ℕ) : ℤ_[2]) * jSumPlusOne 16 = (3 : ℤ_[2]) ^ 4 * jSumPlusOne 16 := by norm_num
        _ = (2 : ℤ_[2]) ^ 4 * 4 + (2 : ℤ_[2]) ^ 4 * (((3 ^ 4 - 1 : ℕ) : ℤ_[2]) * 1) := hs
        _ = (2 : ℤ_[2]) ^ 6 * (21 : ℕ) := by norm_num
    have hne16 : jSumPlusOne (16 : ℤ_[2]) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h81eq
      exact (padic_valuation_pow_two_mul 6 (not_two_dvd_odd_nat 21 (by decide))).1 h81eq.symm
    have ⟨_, hmul81⟩ := padic_valuation_mul_odd_nat 81 (by decide) hne16
    have hval21 := (padic_valuation_pow_two_mul 6 (not_two_dvd_odd_nat 21 (by decide))).2
    rw [← h81eq] at hval21
    exact ⟨hne16, hmul81.symm.trans hval21⟩
  exact ⟨hmain, hw2, hw8, hw_neg4, hw16⟩

end Part5JInvolutionAntiIsoAndMissingValuation

/-- **Master Capstone Theorem (`Wall1AffineL2ToLpBridgeAndPoissonIsometry`)**:
Unifies all 5 verified pillars across `K_2`, `K_3^{Syr}`, universal `K_m^{(a)}`, `a`-adic Frostman–Hausdorff dimension, coherent wavepackets, and the `2`-adic `J`-involution:
1. **Part 1 (Barrier 20)**: Collatz–Wielandt lower bound `ρ_Mink > 1` on every finite-`d` `L^p` cone for `K_2` and `K_3^{Syr}` (`∀ p > 1`).
2. **Part 2 (HM–GM Bridge)**: `sup Δ^2 ≤ D < ∞` implies `sup_m 𝔼[h_m^p] < ∞` for all `p ∈ (1, 2)` (`K_2` & `K_3^{Syr}`).
3. **Part 3 (Schur + Poisson Isometry + Commutation + Fourier + Parseval)**: Exact `k`-step Schur norm bounds, `K_3^{Syr}` `[√(3/5), √(5/3)]` and `K_2` `[√(5/7), 3/√7]` sandwiches & saturations, `P_d` projection commutation, exact `K_3^{Syr}`/`K_2` Fourier difference recurrences, and `c_1` Parseval formula.
4. **Part 4 (`a`-Adic Frostman + `a`-Independence + Coherent Wavepackets)**: Measure-theory-free Frostman–Hausdorff dimension sandwich for all odd `a ≥ 5`, `a`-independence of `‖(K_m^{(a)})^2|_{L^2_0}‖_2`, and `lim_{m→∞} ‖K_m^k|_{L^2_0}‖_2 = 1` (`∀ k ≥ 1`).
5. **Part 5 (`J`-Involution Anti-Isomorphism & Missing Valuations)**: `J ∘ g₀ = g₁ ∘ J`, `J ∘ g₁ = g₀ ∘ J`, `4 ∣ J(z) + z + 1`, `‖J(z) - z‖ = 1`, `v_2(J(z) + z + 1) ∉ {0, 1, 3, 7}`, and concrete hits `{2, 4, 5, 6}`. -/
theorem wall1_affine_l2_to_lp_bridge_and_poisson_isometry_master :
    (∀ (m : ℕ) {p : ℝ}, 1 < p →
      (∃ ρ₀ : ℝ, 1 < ρ₀ ∧
        ∀ (v : Fin (3 ^ (m + 1)) → ℝ), (∀ c, 0 < v c) →
          ∀ lam : ℝ, (∀ c, minkOpK2 m p v c ≤ lam * v c) → ρ₀ ≤ lam) ∧
      (∃ ρ₀ : ℝ, 1 < ρ₀ ∧
        ∀ (v : ZMod (3 ^ (m + 1)) → ℝ),
          (∀ c, 0 ≤ v c) → (∀ c, ¬ 3 ∣ c.val → 0 < v c) →
          ∀ lam : ℝ, (∀ c, ¬ 3 ∣ c.val → minkOpSyr m p v c ≤ lam * v c) → ρ₀ ≤ lam)) ∧
    (∀ {p D : ℝ}, 1 < p → p < 2 → 0 ≤ D →
      (∀ m, secondMoment (m + 1) - secondMoment m ≤ D) →
      ∀ m : ℕ, momentK2 m p ≤ max 1 (bridgeConst p * ((15 / 8 : ℝ) * D) ^ (p / 2))) ∧
    ((∀ (d k : ℕ) (f : Fin (3 ^ d) → ℝ),
        normFin (d + k) (k2Iter k f) ≤ normFin k (hm k) * normFin d f ∧
        normFin (d + k) (k2Iter k (fun _ => (1 : ℝ))) = normFin k (hm k)) ∧
      (∀ (m k : ℕ) (f : ZMod (3 ^ m) → ℝ),
        normSyr3 (m + k) (syr3Iter k f) ≤ normSyr3 k (hsSyr k) * normSyr3 m f ∧
        normSyr3 (m + k) (syr3Iter k (fun _ => (1 : ℝ))) = normSyr3 k (hsSyr k)) ∧
      (∀ (m : ℕ) (f : ZMod (3 ^ m) → ℝ),
        Real.sqrt (3 / 5) * normSyr3 m f ≤ normSyr3 (m + 1) (aSyrStep 3 m f) ∧
        normSyr3 (m + 1) (aSyrStep 3 m f) ≤ Real.sqrt (5 / 3) * normSyr3 m f) ∧
      (∀ (m : ℕ) (f : Fin (3 ^ m) → ℝ),
        Real.sqrt (5 / 7) * normFin m f ≤ normFin (m + 1) (taoK2Step f) ∧
        normFin (m + 1) (taoK2Step f) ≤ (3 / Real.sqrt 7) * normFin m f) ∧
      (∀ (m : ℕ) (f : ZMod (3 ^ m) → ℝ) (η : ZMod (3 ^ (m + 1))),
        normDft3 (m + 1) (aSyrStep 3 m f) (2 * η) -
            (1 / 2 : ℂ) * normDft3 (m + 1) (aSyrStep 3 m f) η =
          (1 / 2 : ℂ) * e3 (m + 1) η * normDft3 m f (projThree m η)) ∧
      (∀ (m : ℕ) (f : Fin (3 ^ m) → ℝ) (η : ZMod (3 ^ (m + 1))),
        normDft3Fin (m + 1) (taoK2Step f) (4 * η) -
            (1 / 4 : ℂ) * e3 (m + 1) (-(2 * η)) * normDft3Fin (m + 1) (taoK2Step f) η =
          (1 / 4 : ℂ) * normDft3Fin m f (projThree m η) +
            (1 / 2 : ℂ) * e3 (m + 1) (2 * η) * normDft3Fin m f (projThree m (2 * η))) ∧
      (∀ (m : ℕ) (f : Fin (3 ^ m) → ℝ),
        c1GramFin m f = (3 / 8 : ℝ) * taoHaarAvg (fun x : Fin (3 ^ m) =>
          f x * f ⟨(2 * x.val + 1) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩))) ∧
    ((∀ {a : ℕ}, 5 ≤ a → Odd a →
        0 < frostmanLB a ∧ frostmanLB a ≤ frostmanUB a ∧ frostmanUB a < 1 ∧
        ∀ (m : ℕ) (y : ZMod (a ^ m)), frostmanProb a m y ≤ (a : ℝ) ^ (-(m : ℝ) * frostmanLB a)) ∧
      (∀ (m : ℕ) [NeZero m] {a b : ℕ}, Nat.Coprime a m → Nat.Coprime b m → ∀ f : ZMod m → ℝ,
        l2Norm m (syrOpGen a m (syrOpGen a m f)) = l2Norm m (syrOpGen b m (syrOpGen b m f))) ∧
      (∀ (k : ℕ), 1 ≤ k → ∀ ε : ℝ, 0 < ε →
        ∃ M : ℕ, ∀ m : ℕ, M ≤ m → 5 ≤ m → Nat.Coprime m 6 → [NeZero m] →
          ∃ g : ZMod m → ℝ, (∑ x : ZMod m, g x = 0) ∧ l2Norm m g = 1 ∧
            (1 - ε ≤ l2Norm m (syrOpIter m k g) ∧ l2Norm m (syrOpIter m k g) ≤ 1))) ∧
    ((∀ z : ℤ_[2], bitFlipInvolution (g0Tree z) = g1Tree (bitFlipInvolution z)) ∧
      (∀ z : ℤ_[2], bitFlipInvolution (g1Tree z) = g0Tree (bitFlipInvolution z)) ∧
      (∀ z : ℤ_[2], (4 : ℤ_[2]) ∣ jSumPlusOne z) ∧
      (∀ z : ℤ_[2], ‖bitFlipInvolution z - z‖ = 1) ∧
      (∀ z : ℤ_[2], jSumPlusOne z ≠ 0 →
        2 ≤ (jSumPlusOne z).valuation ∧ (jSumPlusOne z).valuation ∉ ({0, 1, 3, 7} : Finset ℕ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m p hp
    obtain ⟨ρ₁, hρ₁, hK2, _⟩ := wall1_barrier20_K2_collatz_wielandt_nogo m hp
    obtain ⟨ρ₂, hρ₂, hS3⟩ := wall1_barrier20_Syr3_collatz_wielandt_nogo m hp
    exact ⟨⟨ρ₁, hρ₁, hK2⟩, ⟨ρ₂, hρ₂, hS3⟩⟩
  · intro p D hp1 hp2 hD hE m
    exact wall1_affine_l2_to_lp_bridge_K2 hp1 hp2 hD hE m
  · exact ⟨fun d k f => ⟨(wall1_k2Iter_schur_theorem d k f).2.1, (wall1_k2Iter_schur_theorem d k f).2.2.2⟩,
      fun m k f => ⟨(wall1_syr3Iter_schur_theorem m k f).2.1, (wall1_syr3Iter_schur_theorem m k f).2.2.2⟩,
      fun m f => ⟨(wall1_syr3_isometry_sandwich m f).2.2.1, (wall1_syr3_isometry_sandwich m f).2.2.2⟩,
      fun m f => ⟨(wall1_k2_isometry_sandwich m f).2.2.1, (wall1_k2_isometry_sandwich m f).2.2.2⟩,
      wall1_syr3_fourier_difference_identity,
      wall1_k2_fourier_difference_identity,
      fun m f => (wall1_c1_formula_and_parseval m f).1⟩
  · refine ⟨?_, ?_, wall1_coherent_dyadic_wavepacket_norm_tendsto_one⟩
    · intro a ha5 haOdd
      have h := wall1_aad_frostman_hausdorff_sandwich ha5 haOdd
      exact ⟨h.1.1, h.1.2.1, h.1.2.2, h.2.1⟩
    · intro m _ a b ha hb f
      exact (wall1_syrOpGen_twoStep_conjugation m).2.1 ha hb f |>.2.2
  · exact ⟨jInv_comp_g0Tree, jInv_comp_g1Tree, four_dvd_jSumPlusOne, norm_bitFlipInvolution_sub_self,
      wall1_jInv_missing_valuations.1⟩

end Wall1AffineL2ToLpBridgeAndPoissonIsometry

end


