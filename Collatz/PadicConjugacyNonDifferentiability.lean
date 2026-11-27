module

public import Collatz.TwoAdic
public import Collatz.MatthewsWattsMaps
public import Collatz.PadicMatthewsWattsErgodicity
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.ProperSpace

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# Global Nowhere-Differentiability of the `2`-Adic & `p`-Adic Collatz Conjugacies `Φ_M` and `Φ_M⁻¹`,
# Universal Compactness-Rigidity Classification, Quantitative Jump Laws, & Mahler Valuation Bounds

This self-contained module develops the complete `p`-adic differentiability and non-differentiability
theory of the Bernstein–Lagarias conjugacy `Φ` (and its universal `p`-adic Matthews–Watts
generalizations `Φ_M` and inverses `Φ_M⁻¹`) using strictly standard Lean foundations
(`{propext, Classical.choice, Quot.sound}`), purely finite sums/products, and default compiler limits:

1. **Part 1 — Universal Compactness-Rigidity Theorem (ALL Primes `p` & ALL Coprime Matthews–Watts Maps `M`)**:
   - Intrinsic `p`-adic differentiability `HasPadicDerivAt` / `PadicDifferentiableAt` on `ℤ_[p]`,
     proved equivalent (`hasPadicDerivAt_iff_hasDerivAt`, `padicDifferentiableAt_iff_differentiableAt`)
     to Mathlib's `HasDerivAt` / `DifferentiableAt ℚ_[p]` on the canonical extension `padicExt f : ℚ_[p] → ℚ_[p]`.
   - Isometric inverse differentiability equivalence (`hasPadicDerivAt_inv_iff_of_isometry`,
     `differentiableAt_inv_iff_of_isometry`): every `p`-adic isometry differentiable at `x` has
     unit-norm derivative `‖L‖ = 1`, and its inverse is differentiable at `f x` iff `f` is at `x`.
   - Exact rescaled difference-quotient identity (`mwPadicConj_rescaled_diffQuot`) and compactness
     extraction (`mwPadicConj_affine_of_differentiableAt`): differentiability of `Φ_M` at EVEN ONE
     point forces `Φ_M` to be globally affine (`z ↦ c₀ + c * z` with `IsUnit c`)!
   - **Exact Sharp IFF Classification (`mwPadicConj_differentiable_iff`)** for ALL primes `p` and
     ALL coprime Matthews–Watts maps `M`:
     `(∃ x, DifferentiableAt Φ_M x) ↔ (∀ x, DifferentiableAt Φ_M x) ↔ (Φ_M globally affine) ↔
      (∀ i, M.m i = 1) ∧ (∃ c ∈ ℤ_[p]ˣ, ∀ i, c * (M.r i - M.r 0) = i)`.
   - **Critical `p = 3` Counterexample Contrast**: `mw3Linear` (`m = (1, 1, 1), b = (0, 2, 4)`) is
     globally linear `(-1/2) z` and everywhere differentiable, whereas `mw3Nonlinear`
     (`m = (1, 1, 1), b = (0, 2, 1)`, all slopes `1` yet nonlinear offsets!) is **nowhere differentiable**!
2. **Part 2 — Exact `p = 2` (`T_{a, b}`) `a = 1` Rigidity Dichotomy & Global Nowhere-Differentiability of Collatz `Φ` and `Φ⁻¹`**:
   - Exact `p = 2` classification (`affPhi_differentiable_iff`): for all odd `a, b : ℤ`,
     `(∃ x, DifferentiableAt Φ_{a,b} x) ↔ (∀ x, Φ_{a,b} x = -b⁻¹ * x) ↔ a = 1`.
   - Global nowhere-differentiability of `affPhi` and `affPsi` for every odd `a ≠ 1` (`3x+1`, `5x+1`,
     `7x+1`, `-x+1`, `3x-1`, ...), specialized directly to `Collatz.TwoAdic.Phi` and `Collatz.TwoAdic.Psi`!
3. **Part 3 — Exact Quantitative `2`-Adic Difference-Quotient Jump Laws**:
   - Exact `2`-adic defect recurrence for `g(z) = Φ_{a,b}(z) + b⁻¹ z`, proving exact `mod 2^{v_2(a-1)+1}`
     step jumps on EVERY odd step (`‖D_{n+1}(x) - D_n(x)‖_2 = 2^{-v_2(a - 1)}`), exact Collatz congruence
     `D_n(x) ≡ 1 + 2 * o_n(x) (mod 4)`, and exact two-direction origin gap
     `‖Φ_{a,b}(b) + Φ_{a,b}(-b)‖_2 = 2^{-(v_2(a - 1) + 1)}` (`‖Φ(1) + Φ(-1)‖_2 = 1/4` for Collatz).
4. **Part 4 — Exact `2`-Adic Mahler Coefficients `c_n(Φ)` & Unconditional Schikhof Violation**:
   - Finite-difference Mahler coefficients `mahlerCoeff f n` and exact finite Mahler interpolation
     identity `f(m) = ∑_{n=0}^m C(m, n) * mahlerCoeff f n` (pure finite sums).
   - Universal `1`-Lipschitz Mahler decay bound (`mahlerCoeff_norm_le_of_lipschitz`):
     `∀ n ≥ 1, (2 : ℝ) ^ (Nat.log 2 n) * ‖mahlerCoeff f n‖ ≤ 1`.
   - Exact Collatz Mahler coefficients (`c_0 = 0`, `c_1 = -1/3`, `c_2 = 0` identically, and exact
     valuations `v_2(c_3) = 2, v_2(c_4) = 4, v_2(c_6) = 3, v_2(c_8) = 5, v_2(c_{12}) = 4, v_2(c_{16}) = 6`).
   - **Unconditional Infinite-Sequence Schikhof Violation (`collatz_Phi_mahler_schikhof_violation`)**:
     `∀ N : ℕ, ∃ n ≥ N, (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n) * ‖mahlerCoeff Phi n‖` (refuting
     `2^{⌊log_2 n⌋} ‖c_n(Φ)‖_2 → 0` and proving `S_k(f) / 2^k → 0` under differentiability at `0`).
5. **Part 5 — Master Capstone**: `padic_conjugacy_non_differentiability_master` bundling Parts 1–4.
-/

@[expose] public section

open scoped BigOperators Classical

/-!
===============================================================================
PART 1: UNIVERSAL `p`-ADIC COMPACTNESS-RIGIDITY THEOREM (ALL PRIMES `p` &
        ALL COPRIME MATTHEWS–WATTS MAPS `M`)
===============================================================================
-/

section UniversalCompactnessRigidity

variable {p : ℕ} [Fact (Nat.Prime p)]

/-! ### `p`-Adic Differentiability on `ℤ_[p]` & Equivalence with Mathlib's `HasDerivAt` / `DifferentiableAt` -/

/-- Canonical extension of a map `f : ℤ_[p] → ℤ_[p]` to `ℚ_[p] → ℚ_[p]` (agreeing with `f` on the
clopen unit ball `ℤ_[p] = {z : ℚ_[p] | ‖z‖ ≤ 1}` and `0` outside). -/
noncomputable def padicExt (f : ℤ_[p] → ℤ_[p]) (z : ℚ_[p]) : ℚ_[p] :=
  if h : ‖z‖ ≤ 1 then (f ⟨z, h⟩ : ℚ_[p]) else 0

theorem padicExt_coe (f : ℤ_[p] → ℤ_[p]) (x : ℤ_[p]) :
    padicExt f (x : ℚ_[p]) = (f x : ℚ_[p]) := by
  unfold padicExt
  have hx : ‖(x : ℚ_[p])‖ ≤ 1 := by
    rw [← PadicInt.norm_def]; exact PadicInt.norm_le_one x
  simp only [hx, ↓reduceDIte]
  rfl

/-- Intrinsic `p`-adic differentiability of `f : ℤ_[p] → ℤ_[p]` at `x : ℤ_[p]` with derivative `L : ℚ_[p]`:
the difference quotient `(f(x + h) - f(x)) / h` tends to `L` as `h → 0` (`h ≠ 0`) in `ℤ_[p]`. -/
def HasPadicDerivAt (f : ℤ_[p] → ℤ_[p]) (L : ℚ_[p]) (x : ℤ_[p]) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ h : ℤ_[p], h ≠ 0 → ‖h‖ < δ →
      ‖((f (x + h) - f x : ℤ_[p]) : ℚ_[p]) / (h : ℚ_[p]) - L‖ < ε

/-- Intrinsic `p`-adic differentiability predicate on `ℤ_[p]`. -/
def PadicDifferentiableAt (f : ℤ_[p] → ℤ_[p]) (x : ℤ_[p]) : Prop :=
  ∃ L : ℚ_[p], HasPadicDerivAt f L x

private theorem padic_norm_sub_le_max_p (x y : ℚ_[p]) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  have h := IsUltrametricDist.dist_triangle_max x 0 y
  simpa only [dist_eq_norm, sub_zero, zero_sub, norm_neg] using h

private theorem padic_norm_add_le_max_p (x y : ℚ_[p]) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa only [sub_neg_eq_add, norm_neg] using padic_norm_sub_le_max_p x (-y)

/-- **Exact Equivalence with Mathlib's `HasDerivAt`**:
because `ℤ_[p]` is an open ball in `ℚ_[p]`, intrinsic `HasPadicDerivAt f L x` is equivalent to
Mathlib's `HasDerivAt (padicExt f) L (x : ℚ_[p])`! -/
theorem hasPadicDerivAt_iff_hasDerivAt (f : ℤ_[p] → ℤ_[p]) (L : ℚ_[p]) (x : ℤ_[p]) :
    HasPadicDerivAt f L x ↔ HasDerivAt (padicExt f) L (x : ℚ_[p]) := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
  constructor
  · intro hderiv ε hε
    rcases hderiv ε hε with ⟨δ, hδ, hbound⟩
    refine ⟨min δ 1, lt_min hδ zero_lt_one, fun t ht_ne ht_dist => ?_⟩
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at ht_ne
    rw [dist_zero_right] at ht_dist
    have ht_lt1 : ‖t‖ < 1 := lt_of_lt_of_le ht_dist (min_le_right _ _)
    have ht_ltδ : ‖t‖ < δ := lt_of_lt_of_le ht_dist (min_le_left _ _)
    let h : ℤ_[p] := ⟨t, ht_lt1.le⟩
    have hh_ne : h ≠ 0 := fun h0 => ht_ne (congrArg Subtype.val h0)
    have hh_norm : ‖h‖ < δ := by rwa [PadicInt.norm_def]
    have hsum_coe : ((x + h : ℤ_[p]) : ℚ_[p]) = (x : ℚ_[p]) + t := rfl
    rw [dist_eq_norm, smul_eq_mul, ← div_eq_inv_mul, ← hsum_coe, padicExt_coe, padicExt_coe]
    have hsub_coe : (f (x + h) : ℚ_[p]) - (f x : ℚ_[p]) = ((f (x + h) - f x : ℤ_[p]) : ℚ_[p]) := by
      simp
    rw [hsub_coe]
    exact hbound h hh_ne hh_norm
  · intro hderiv ε hε
    rcases hderiv ε hε with ⟨δ, hδ, hbound⟩
    refine ⟨min δ 1, lt_min hδ zero_lt_one, fun h hh_ne hh_norm => ?_⟩
    have ht_ne : ((h : ℚ_[p]) : ℚ_[p]) ∈ ({(0 : ℚ_[p])}ᶜ : Set ℚ_[p]) := by
      rw [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h0
      exact hh_ne (PadicInt.coe_inj.mp h0)
    have ht_dist : dist (h : ℚ_[p]) 0 < δ := by
      rw [dist_zero_right, ← PadicInt.norm_def]
      exact lt_of_lt_of_le hh_norm (min_le_left _ _)
    have hres := hbound ht_ne ht_dist
    rw [dist_eq_norm, smul_eq_mul, ← div_eq_inv_mul] at hres
    have hsum_coe : (x : ℚ_[p]) + (h : ℚ_[p]) = ((x + h : ℤ_[p]) : ℚ_[p]) := rfl
    rw [hsum_coe, padicExt_coe, padicExt_coe] at hres
    simpa only [PadicInt.coe_sub] using hres

/-- **Exact Equivalence with Mathlib's `DifferentiableAt ℚ_[p]`**! -/
theorem padicDifferentiableAt_iff_differentiableAt (f : ℤ_[p] → ℤ_[p]) (x : ℤ_[p]) :
    PadicDifferentiableAt f x ↔ DifferentiableAt ℚ_[p] (padicExt f) (x : ℚ_[p]) := by
  constructor
  · rintro ⟨L, hL⟩
    exact ((hasPadicDerivAt_iff_hasDerivAt f L x).mp hL).differentiableAt
  · intro hd
    exact ⟨deriv (padicExt f) (x : ℚ_[p]),
      (hasPadicDerivAt_iff_hasDerivAt f _ x).mpr hd.hasDerivAt⟩

/-- **Automatic Unit-Norm Derivative for `p`-Adic Isometries**:
any `p`-adic isometry `f : ℤ_[p] → ℤ_[p]` differentiable at `x` with derivative `L` satisfies
`‖L‖ = 1` (in particular `L ≠ 0`)! -/
theorem hasPadicDerivAt_norm_one_of_isometry {f : ℤ_[p] → ℤ_[p]}
    (hiso : ∀ u v : ℤ_[p], ‖f u - f v‖ = ‖u - v‖)
    {L : ℚ_[p]} {x : ℤ_[p]} (hL : HasPadicDerivAt f L x) :
    ‖L‖ = 1 := by
  have hdiff_lt : ∀ ε : ℝ, 0 < ε → |‖L‖ - 1| < ε := by
    intro ε hε
    rcases hL ε hε with ⟨δ, hδ, hbound⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr prime_pos_padic
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by
      exact_mod_cast (by have := prime_ge_two_padic (p := p); omega : 1 < p)
    have htend : Filter.Tendsto (fun k : ℕ => ((1 / (p : ℝ)) ^ k)) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hp_pos).mpr hp_gt1)
    rw [Metric.tendsto_atTop] at htend
    rcases htend δ hδ with ⟨k, hk⟩
    have hpk_lt : (1 / (p : ℝ)) ^ k < δ := by
      have hspec := hk k le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hspec
      exact hspec
    let h : ℤ_[p] := (p : ℤ_[p]) ^ k
    have hh_ne : h ≠ 0 := pow_ne_zero k prime_ne_zero_padic
    have hh_norm : ‖h‖ = (1 / (p : ℝ)) ^ k := by
      dsimp only [h]
      rw [norm_pow, PadicInt.norm_p, one_div]
    have hq_norm : ‖((f (x + h) - f x : ℤ_[p]) : ℚ_[p]) / (h : ℚ_[p])‖ = 1 := by
      rw [norm_div, ← PadicInt.norm_def, ← PadicInt.norm_def, hiso (x + h) x, add_sub_cancel_left]
      exact div_self (norm_ne_zero_iff.mpr hh_ne)
    have hclose := hbound h hh_ne (by rwa [hh_norm])
    have habs : |‖((f (x + h) - f x : ℤ_[p]) : ℚ_[p]) / (h : ℚ_[p])‖ - ‖L‖| ≤
        ‖((f (x + h) - f x : ℤ_[p]) : ℚ_[p]) / (h : ℚ_[p]) - L‖ :=
      abs_norm_sub_norm_le _ _
    rw [hq_norm, abs_sub_comm] at habs
    exact lt_of_le_of_lt habs hclose
  by_contra hne
  have hpos : 0 < |‖L‖ - 1| := abs_pos.mpr (sub_ne_zero.mpr hne)
  exact lt_irrefl _ (hdiff_lt _ hpos)

/-- **Isometric Inverse Differentiability Equivalence (`hasPadicDerivAt_inv_iff_of_isometry`)**:
for ANY bijective `p`-adic isometry `f` with inverse `g`, `g` is differentiable at `f x` with
derivative `L⁻¹` iff `f` is differentiable at `x` with derivative `L`! -/
theorem hasPadicDerivAt_inv_of_isometry {f g : ℤ_[p] → ℤ_[p]}
    (hfg : ∀ y : ℤ_[p], f (g y) = y) (hgf : ∀ x : ℤ_[p], g (f x) = x)
    (hiso : ∀ u v : ℤ_[p], ‖f u - f v‖ = ‖u - v‖)
    {L : ℚ_[p]} {x : ℤ_[p]} (hL : HasPadicDerivAt f L x) :
    HasPadicDerivAt g L⁻¹ (f x) := by
  have hL_norm : ‖L‖ = 1 := hasPadicDerivAt_norm_one_of_isometry hiso hL
  have hL_ne : L ≠ 0 := norm_ne_zero_iff.mp (by rw [hL_norm]; norm_num)
  intro ε hε
  rcases hL ε hε with ⟨δ, hδ, hbound⟩
  refine ⟨δ, hδ, fun k hk_ne hk_norm => ?_⟩
  let h : ℤ_[p] := g (f x + k) - x
  have hfh : f (x + h) - f x = k := by
    have hx : x + h = g (f x + k) := by dsimp only [h]; ring
    rw [hx, hfg]; ring
  have hh_norm : ‖h‖ = ‖k‖ := by
    have := hiso (x + h) x
    rw [add_sub_cancel_left, hfh] at this
    exact this.symm
  have hh_ne : h ≠ 0 := fun h0 => hk_ne (by rw [← hfh, h0, add_zero, sub_self])
  have hk_coe_ne : (k : ℚ_[p]) ≠ 0 := fun h0 => hk_ne (PadicInt.coe_inj.mp h0)
  have hh_coe_ne : (h : ℚ_[p]) ≠ 0 := fun h0 => hh_ne (PadicInt.coe_inj.mp h0)
  have hgx : g (f x + k) - g (f x) = h := by rw [hgf]
  have hident : ((g (f x + k) - g (f x) : ℤ_[p]) : ℚ_[p]) / (k : ℚ_[p]) - L⁻¹ =
      -((((f (x + h) - f x : ℤ_[p]) : ℚ_[p]) / (h : ℚ_[p]) - L) *
        L⁻¹ * ((h : ℚ_[p]) / (k : ℚ_[p]))) := by
    rw [hgx, hfh]
    field_simp [hk_coe_ne, hh_coe_ne, hL_ne]
    ring
  rw [hident, norm_neg, norm_mul, norm_mul, norm_inv, hL_norm, inv_one, mul_one,
    norm_div, ← PadicInt.norm_def, ← PadicInt.norm_def, hh_norm,
    div_self (norm_ne_zero_iff.mpr hk_ne), mul_one]
  exact hbound h hh_ne (by rwa [hh_norm])

theorem padicDifferentiableAt_inv_iff_of_isometry {f g : ℤ_[p] → ℤ_[p]}
    (hfg : ∀ y : ℤ_[p], f (g y) = y) (hgf : ∀ x : ℤ_[p], g (f x) = x)
    (hiso : ∀ u v : ℤ_[p], ‖f u - f v‖ = ‖u - v‖) (x : ℤ_[p]) :
    PadicDifferentiableAt g (f x) ↔ PadicDifferentiableAt f x := by
  have hiso_g : ∀ u v : ℤ_[p], ‖g u - g v‖ = ‖u - v‖ := fun u v => by
    rw [← hiso (g u) (g v), hfg, hfg]
  constructor
  · rintro ⟨L, hL⟩
    have h := hasPadicDerivAt_inv_of_isometry hgf hfg hiso_g hL
    rw [hgf] at h
    exact ⟨L⁻¹, h⟩
  · rintro ⟨L, hL⟩
    exact ⟨L⁻¹, hasPadicDerivAt_inv_of_isometry hfg hgf hiso hL⟩

theorem differentiableAt_inv_iff_of_isometry {f g : ℤ_[p] → ℤ_[p]}
    (hfg : ∀ y : ℤ_[p], f (g y) = y) (hgf : ∀ x : ℤ_[p], g (f x) = x)
    (hiso : ∀ u v : ℤ_[p], ‖f u - f v‖ = ‖u - v‖) (x : ℤ_[p]) :
    DifferentiableAt ℚ_[p] (padicExt g) (f x : ℚ_[p]) ↔
      DifferentiableAt ℚ_[p] (padicExt f) (x : ℚ_[p]) := by
  rw [← padicDifferentiableAt_iff_differentiableAt,
    ← padicDifferentiableAt_iff_differentiableAt]
  exact padicDifferentiableAt_inv_iff_of_isometry hfg hgf hiso x

/-! ### Exact Rescaled Difference-Quotient Identity for `mwPadicConj` (`Φ_M`) -/

/-- `n`-step branch-slope product `P_n(x) = ∏_{j < n} M.m (branch(M^j x)) ∈ ℤ_[p]` along the
`mwPadic M hdp`-orbit of `x : ℤ_[p]`. -/
noncomputable def mwOrbitProd (M : MatthewsWattsMap) {p : ℕ} [Fact (Nat.Prime p)]
    (hdp : M.d = p) (x : ℤ_[p]) (n : ℕ) : ℤ_[p] :=
  ∏ j ∈ Finset.range n, (M.m (mwBranchPadic M hdp (((mwPadic M hdp)^[j]) x)) : ℤ_[p])

theorem mwOrbitProd_zero (M : MatthewsWattsMap) (hdp : M.d = p) (x : ℤ_[p]) :
    mwOrbitProd M hdp x 0 = 1 := by
  simp [mwOrbitProd]

theorem mwOrbitProd_succ (M : MatthewsWattsMap) (hdp : M.d = p) (x : ℤ_[p]) (n : ℕ) :
    mwOrbitProd M hdp x (n + 1) =
      (M.m (mwBranchPadic M hdp x) : ℤ_[p]) * mwOrbitProd M hdp (mwPadic M hdp x) n := by
  unfold mwOrbitProd
  rw [Finset.prod_range_succ']
  simp only [Function.iterate_zero, id_eq, Function.iterate_succ_apply, mul_comm]

theorem mwOrbitProd_isUnit (M : MatthewsWattsMap) (hdp : M.d = p) (hcop : M.IsCoprime)
    (x : ℤ_[p]) (n : ℕ) :
    IsUnit (mwOrbitProd M hdp x n) := by
  induction n generalizing x with
  | zero => rw [mwOrbitProd_zero]; exact isUnit_one
  | succ n ih =>
    rw [mwOrbitProd_succ]
    have hci : Nat.Coprime (M.m (mwBranchPadic M hdp x)).natAbs p :=
      hdp ▸ M.coprime_natAbs hcop (mwBranchPadic M hdp x)
    exact (isUnit_intCast_of_coprime_p hci).mul (ih (mwPadic M hdp x))

theorem mwOrbitProd_norm (M : MatthewsWattsMap) (hdp : M.d = p) (hcop : M.IsCoprime)
    (x : ℤ_[p]) (n : ℕ) :
    ‖mwOrbitProd M hdp x n‖ = 1 :=
  (PadicInt.isUnit_iff).mp (mwOrbitProd_isUnit M hdp hcop x n)

/-- Exact 1-step perturbation identity: `M(x + p * v) = M(x) + m_{branch(x)} * v`. -/
theorem mwPadic_add_p_mul (M : MatthewsWattsMap) (hdp : M.d = p) (x v : ℤ_[p]) :
    mwPadic M hdp (x + (p : ℤ_[p]) * v) =
      mwPadic M hdp x + (M.m (mwBranchPadic M hdp x) : ℤ_[p]) * v := by
  have hbr : mwBranchPadic M hdp (x + (p : ℤ_[p]) * v) = mwBranchPadic M hdp x := by
    apply Fin.ext
    change (padicDigit p (x + (p : ℤ_[p]) * v)).val = (padicDigit p x).val
    exact congrArg Fin.val ((padicDigit_eq_iff _ _).mpr ⟨v, by ring⟩)
  apply mul_left_cancel₀ prime_ne_zero_padic
  rw [mul_add, p_mul_mwPadic, p_mul_mwPadic, hbr]
  ring

/-- Exact `n`-step perturbation identity:
`M^n(x + p^n * v) = M^n(x) + P_n(x) * v` for ALL `n : ℕ` and ALL `x, v : ℤ_[p]`! -/
theorem mwPadic_iter_add_p_pow_mul (M : MatthewsWattsMap) (hdp : M.d = p) (n : ℕ) (x v : ℤ_[p]) :
    ((mwPadic M hdp)^[n]) (x + (p : ℤ_[p]) ^ n * v) =
      ((mwPadic M hdp)^[n]) x + mwOrbitProd M hdp x n * v := by
  induction n generalizing x v with
  | zero => simp [mwOrbitProd_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, mwOrbitProd_succ]
    have hsplit : x + (p : ℤ_[p]) ^ (n + 1) * v = x + (p : ℤ_[p]) * ((p : ℤ_[p]) ^ n * v) := by
      rw [pow_succ']; ring
    rw [hsplit, mwPadic_add_p_mul]
    have hcomm : (M.m (mwBranchPadic M hdp x) : ℤ_[p]) * ((p : ℤ_[p]) ^ n * v) =
        (p : ℤ_[p]) ^ n * ((M.m (mwBranchPadic M hdp x) : ℤ_[p]) * v) := by ring
    rw [hcomm, ih]
    ring

/-- **Exact `n`-Step Conjugacy Shift Difference Identity**:
`Φ_M(x + p^n * v) - Φ_M(x) = p^n * (Φ_M(M^n(x) + P_n(x) * v) - Φ_M(M^n(x)))`! -/
theorem mwPadicConj_sub_of_p_pow_mul (M : MatthewsWattsMap) (hdp : M.d = p) (hcop : M.IsCoprime)
    (n : ℕ) (x v : ℤ_[p]) :
    mwPadicConj M hdp (x + (p : ℤ_[p]) ^ n * v) - mwPadicConj M hdp x =
      (p : ℤ_[p]) ^ n *
        (mwPadicConj M hdp (((mwPadic M hdp)^[n]) x + mwOrbitProd M hdp x n * v) -
          mwPadicConj M hdp (((mwPadic M hdp)^[n]) x)) := by
  set y₁ : ℤ_[p] := mwPadicConj M hdp (x + (p : ℤ_[p]) ^ n * v)
  set y₂ : ℤ_[p] := mwPadicConj M hdp x
  have hdvd : (p : ℤ_[p]) ^ n ∣ (y₁ - y₂) :=
    (mwPadicConj_dvd_iff M hdp hcop n _ _).mpr ⟨v, by ring⟩
  have happr : y₁.appr n = y₂.appr n :=
    appr_eq_iff_toZModPow_p.mpr (p_pow_dvd_iff_toZModPow.mp hdvd)
  have hd1 := p_pow_mul_padicShift_iter_add_appr y₁ n
  have hd2 := p_pow_mul_padicShift_iter_add_appr y₂ n
  have hsub : y₁ - y₂ = (p : ℤ_[p]) ^ n * (((padicShift p)^[n]) y₁ - ((padicShift p)^[n]) y₂) := by
    rw [happr] at hd1
    linear_combination -hd1 + hd2
  rw [hsub]
  dsimp only [y₁, y₂]
  rw [← mwPadicConj_semiconj_iter M hdp n, ← mwPadicConj_semiconj_iter M hdp n,
    mwPadic_iter_add_p_pow_mul]

/-- **Exact Rescaled Difference-Quotient Identity (`mwPadicConj_rescaled_diffQuot`)**:
setting `h_n(w) := P_n(x)⁻¹ * w * p^n`, for EVERY `w ∈ ℤ_[p] \ {0}` and EVERY `n : ℕ`:
`(Φ_M(x + h_n(w)) - Φ_M(x)) / h_n(w) = P_n(x) * (Φ_M(M^n(x) + w) - Φ_M(M^n(x))) / w`! -/
theorem mwPadicConj_rescaled_diffQuot (M : MatthewsWattsMap) (hdp : M.d = p) (hcop : M.IsCoprime)
    (n : ℕ) (x : ℤ_[p]) {w : ℤ_[p]} (hw : w ≠ 0) :
    let uP : (ℤ_[p])ˣ := (mwOrbitProd_isUnit M hdp hcop x n).unit
    let h : ℤ_[p] := (uP⁻¹ : (ℤ_[p])ˣ) * w * (p : ℤ_[p]) ^ n
    h ≠ 0 ∧ ‖h‖ = ‖w‖ * (1 / (p : ℝ)) ^ n ∧
    ((mwPadicConj M hdp (x + h) - mwPadicConj M hdp x : ℤ_[p]) : ℚ_[p]) / (h : ℚ_[p]) =
      (mwOrbitProd M hdp x n : ℚ_[p]) *
        (((mwPadicConj M hdp (((mwPadic M hdp)^[n]) x + w) -
            mwPadicConj M hdp (((mwPadic M hdp)^[n]) x) : ℤ_[p]) : ℚ_[p]) / (w : ℚ_[p])) := by
  intro uP h
  have huP_spec : ((uP : ℤ_[p])) = mwOrbitProd M hdp x n := (mwOrbitProd_isUnit M hdp hcop x n).unit_spec
  have huP_inv_mul : mwOrbitProd M hdp x n * ((uP⁻¹ : (ℤ_[p])ˣ) : ℤ_[p]) = 1 := by
    simpa only [huP_spec] using Units.mul_inv uP
  have huP_inv_norm : ‖((uP⁻¹ : (ℤ_[p])ˣ) : ℤ_[p])‖ = 1 :=
    (PadicInt.isUnit_iff).mp (uP⁻¹).isUnit
  have hpn_ne : (p : ℤ_[p]) ^ n ≠ 0 := pow_ne_zero n prime_ne_zero_padic
  have hh_ne : h ≠ 0 := by
    dsimp only [h]
    exact mul_ne_zero (mul_ne_zero (uP⁻¹).ne_zero hw) hpn_ne
  have hh_norm : ‖h‖ = ‖w‖ * (1 / (p : ℝ)) ^ n := by
    dsimp only [h]
    rw [norm_mul, norm_mul, huP_inv_norm, one_mul, norm_pow, PadicInt.norm_p, one_div]
  refine ⟨hh_ne, hh_norm, ?_⟩
  let v : ℤ_[p] := ((uP⁻¹ : (ℤ_[p])ˣ) : ℤ_[p]) * w
  have hh_eq : h = (p : ℤ_[p]) ^ n * v := by dsimp only [h, v]; ring
  have hPv : mwOrbitProd M hdp x n * v = w := by
    dsimp only [v]; rw [← mul_assoc, huP_inv_mul, one_mul]
  have hsub := mwPadicConj_sub_of_p_pow_mul M hdp hcop n x v
  rw [← hh_eq, hPv] at hsub
  have hh_q_ne : (h : ℚ_[p]) ≠ 0 := fun h0 => hh_ne (PadicInt.coe_inj.mp h0)
  have hw_q_ne : (w : ℚ_[p]) ≠ 0 := fun h0 => hw (PadicInt.coe_inj.mp h0)
  have hPn_mul_h : (mwOrbitProd M hdp x n : ℚ_[p]) * (h : ℚ_[p]) =
      (((p : ℤ_[p]) ^ n : ℤ_[p]) : ℚ_[p]) * (w : ℚ_[p]) := by
    have hZ : mwOrbitProd M hdp x n * h = (p : ℤ_[p]) ^ n * w := by
      rw [hh_eq]; linear_combination (p : ℤ_[p]) ^ n * hPv
    rw [← PadicInt.coe_mul, ← PadicInt.coe_mul, hZ]
  rw [hsub, PadicInt.coe_mul]
  field_simp [hh_q_ne, hw_q_ne]
  linear_combination -((mwPadicConj M hdp (((mwPadic M hdp)^[n]) x + w) -
    mwPadicConj M hdp (((mwPadic M hdp)^[n]) x) : ℤ_[p]) : ℚ_[p]) * hPn_mul_h

/-! ### The 6-Line Universal Compactness-Rigidity Theorem & Exact Sharp IFF Classification -/

/-- **Universal Compactness-Rigidity Theorem (`mwPadicConj_affine_of_differentiableAt`)**:
for EVERY prime `p` and EVERY coprime `p`-branch Matthews–Watts map `M`, if `Φ_M = mwPadicConj M hdp`
is differentiable at EVEN ONE point `x ∈ ℤ_[p]`, then `Φ_M` is **GLOBALLY AFFINE** on `ℤ_[p]`
(`∃ c₀ c : ℤ_[p], IsUnit c ∧ ∀ z : ℤ_[p], Φ_M z = c₀ + c * z`)! -/
theorem mwPadicConj_affine_of_differentiableAt (M : MatthewsWattsMap) (hdp : M.d = p)
    (hcop : M.IsCoprime) {x : ℤ_[p]} (hdiff : PadicDifferentiableAt (mwPadicConj M hdp) x) :
    ∃ c₀ c : ℤ_[p], IsUnit c ∧ ∀ z : ℤ_[p], mwPadicConj M hdp z = c₀ + c * z := by
  rcases hdiff with ⟨L, hL⟩
  have hL_norm : ‖L‖ = 1 :=
    hasPadicDerivAt_norm_one_of_isometry (norm_mwPadicConj_sub M hdp hcop) hL
  -- Extract a convergent subsequence `(M^{φ k} x, P_{φ k} x) → (u_*, α)` in compact `ℤ_[p] × ℤ_[p]`
  let seq : ℕ → ℤ_[p] × ℤ_[p] := fun n => (((mwPadic M hdp)^[n]) x, mwOrbitProd M hdp x n)
  rcases isCompact_univ.tendsto_subseq (x := seq) (fun _ => Set.mem_univ _) with
    ⟨⟨uStar, α⟩, _, φ, hφ_mono, hφ_tend⟩
  have hu_tend : Filter.Tendsto (fun k => ((mwPadic M hdp)^[φ k]) x) Filter.atTop (nhds uStar) :=
    (continuous_fst.tendsto _).comp hφ_tend
  have hα_tend : Filter.Tendsto (fun k => mwOrbitProd M hdp x (φ k)) Filter.atTop (nhds α) :=
    (continuous_snd.tendsto _).comp hφ_tend
  have hα_norm : ‖α‖ = 1 := by
    have hnorm_tend : Filter.Tendsto (fun k => ‖mwOrbitProd M hdp x (φ k)‖) Filter.atTop (nhds ‖α‖) :=
      (continuous_norm.tendsto _).comp hα_tend
    have hconst : (fun k => ‖mwOrbitProd M hdp x (φ k)‖) = fun _ => (1 : ℝ) := by
      funext k; exact mwOrbitProd_norm M hdp hcop x (φ k)
    rw [hconst] at hnorm_tend
    exact tendsto_nhds_unique hnorm_tend tendsto_const_nhds
  have hα_ne : (α : ℚ_[p]) ≠ 0 := by
    rw [← norm_ne_zero_iff, ← PadicInt.norm_def, hα_norm]; norm_num
  have hPhi_cont : Continuous (mwPadicConj M hdp) := (mwPadicConj_isometry M hdp hcop).continuous
  -- For every `w : ℤ_[p]`, show `(Φ_M(u_* + w) - Φ_M(u_*) : ℚ_[p]) = (α⁻¹ * L) * w`
  have hlin_Q : ∀ w : ℤ_[p],
      ((mwPadicConj M hdp (uStar + w) - mwPadicConj M hdp uStar : ℤ_[p]) : ℚ_[p]) =
        ((α : ℚ_[p])⁻¹ * L) * (w : ℚ_[p]) := by
    intro w
    by_cases hw : w = 0
    · subst hw; simp
    · have hw_q_ne : (w : ℚ_[p]) ≠ 0 := fun h0 => hw (PadicInt.coe_inj.mp h0)
      let fseq : ℕ → ℚ_[p] := fun k =>
        (mwOrbitProd M hdp x (φ k) : ℚ_[p]) *
          (((mwPadicConj M hdp (((mwPadic M hdp)^[φ k]) x + w) -
              mwPadicConj M hdp (((mwPadic M hdp)^[φ k]) x) : ℤ_[p]) : ℚ_[p]) / (w : ℚ_[p]))
      -- Limit 1: `fseq k → L` by differentiability at `x`
      have hlim1 : Filter.Tendsto fseq Filter.atTop (nhds L) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        rcases hL ε hε with ⟨δ, hδ, hbound⟩
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr prime_pos_padic
        have hp_gt1 : (1 : ℝ) < (p : ℝ) := by
          exact_mod_cast (by have := prime_ge_two_padic (p := p); omega : 1 < p)
        have hpow_tend : Filter.Tendsto (fun k : ℕ => ‖w‖ * (1 / (p : ℝ)) ^ k) Filter.atTop (nhds 0) := by
          simpa only [mul_zero] using
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hp_pos).mpr hp_gt1)).const_mul ‖w‖
        rw [Metric.tendsto_atTop] at hpow_tend
        rcases hpow_tend δ hδ with ⟨N, hN⟩
        refine ⟨N, fun k hk => ?_⟩
        have hφk_ge : N ≤ φ k := le_trans hk (hφ_mono.id_le k)
        have hspec := mwPadicConj_rescaled_diffQuot M hdp hcop (φ k) x hw
        rcases hspec with ⟨hh_ne, hh_norm, hq_eq⟩
        have hnorm_lt : ‖w‖ * (1 / (p : ℝ)) ^ (φ k) < δ := by
          have := hN (φ k) hφk_ge
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
        rw [dist_eq_norm]
        dsimp only [fseq]
        rw [← hq_eq]
        exact hbound _ hh_ne (by rwa [hh_norm])
      -- Limit 2: `fseq k → α * (Φ_M(u_* + w) - Φ_M(u_*)) / w` by continuity of `Φ_M`
      have hcoe_cont : Continuous (fun z : ℤ_[p] => (z : ℚ_[p])) := continuous_subtype_val
      have hlim2 : Filter.Tendsto fseq Filter.atTop
          (nhds ((α : ℚ_[p]) *
            (((mwPadicConj M hdp (uStar + w) - mwPadicConj M hdp uStar : ℤ_[p]) : ℚ_[p]) /
              (w : ℚ_[p])))) := by
        have h1 : Filter.Tendsto (fun k => (mwOrbitProd M hdp x (φ k) : ℚ_[p]))
            Filter.atTop (nhds (α : ℚ_[p])) := (hcoe_cont.tendsto _).comp hα_tend
        have h2 : Filter.Tendsto (fun k => mwPadicConj M hdp (((mwPadic M hdp)^[φ k]) x + w))
            Filter.atTop (nhds (mwPadicConj M hdp (uStar + w))) :=
          (hPhi_cont.tendsto _).comp (hu_tend.add tendsto_const_nhds)
        have h3 : Filter.Tendsto (fun k => mwPadicConj M hdp (((mwPadic M hdp)^[φ k]) x))
            Filter.atTop (nhds (mwPadicConj M hdp uStar)) :=
          (hPhi_cont.tendsto _).comp hu_tend
        have h4 : Filter.Tendsto
            (fun k => ((mwPadicConj M hdp (((mwPadic M hdp)^[φ k]) x + w) -
              mwPadicConj M hdp (((mwPadic M hdp)^[φ k]) x) : ℤ_[p]) : ℚ_[p]))
            Filter.atTop
            (nhds ((mwPadicConj M hdp (uStar + w) - mwPadicConj M hdp uStar : ℤ_[p]) : ℚ_[p])) :=
          (hcoe_cont.tendsto _).comp (h2.sub h3)
        exact h1.mul (h4.div_const (w : ℚ_[p]))
      have heq := tendsto_nhds_unique hlim2 hlim1
      field_simp [hα_ne, hw_q_ne] at heq ⊢
      linear_combination heq
  -- Promote `c_Q = α⁻¹ * L` to a unit `c ∈ ℤ_[p]ˣ`
  have hc_norm : ‖(α : ℚ_[p])⁻¹ * L‖ = 1 := by
    rw [norm_mul, norm_inv, ← PadicInt.norm_def, hα_norm, inv_one, hL_norm, one_mul]
  let c : ℤ_[p] := ⟨(α : ℚ_[p])⁻¹ * L, le_of_eq hc_norm⟩
  have hc_unit : IsUnit c := (PadicInt.isUnit_iff).mpr (by rw [PadicInt.norm_def]; exact hc_norm)
  let c₀ : ℤ_[p] := mwPadicConj M hdp uStar - c * uStar
  refine ⟨c₀, c, hc_unit, fun z => ?_⟩
  apply PadicInt.coe_inj.mp
  have hzw := hlin_Q (z - uStar)
  have hu_add : uStar + (z - uStar) = z := by ring
  rw [hu_add, PadicInt.coe_sub, PadicInt.coe_sub] at hzw
  have hc_val : (c : ℚ_[p]) = (α : ℚ_[p])⁻¹ * L := rfl
  rw [PadicInt.coe_add, PadicInt.coe_mul]
  dsimp only [c₀]
  rw [PadicInt.coe_sub, PadicInt.coe_mul, hc_val]
  linear_combination hzw

/-- 1-step functional equation of `mwPadicConj`:
`p * Φ_M(M z) + (padicDigit p z).val = Φ_M z`. -/
theorem p_mul_mwPadicConj_mwPadic (M : MatthewsWattsMap) (hdp : M.d = p) (z : ℤ_[p]) :
    (p : ℤ_[p]) * mwPadicConj M hdp (mwPadic M hdp z) + ((padicDigit p z).val : ℤ_[p]) =
      mwPadicConj M hdp z := by
  have hsh := p_mul_padicShift_add_digit (mwPadicConj M hdp z)
  rw [← mwPadicConj_semiconj M hdp z] at hsh
  have hdig : padicDigit p (mwPadicConj M hdp z) = padicDigit p z := by
    have h0 := padicDigit_padicShift_iter_padicOfDigits (mwOrbitDigit M hdp z) 0
    simpa [mwPadicConj, mwOrbitDigit] using h0
  rwa [hdig] at hsh

/-- **Exact Sharp 4-Way IFF Classification for ALL Primes `p` & ALL Coprime Matthews–Watts Maps `M`**:
1. `Φ_M` is differentiable at SOME `x : ℤ_[p]` (in Mathlib's `DifferentiableAt ℚ_[p]`)
2. `Φ_M` is differentiable at EVERY `x : ℤ_[p]`
3. `Φ_M` is globally affine on `ℤ_[p]` (`z ↦ c₀ + c * z` with `IsUnit c`)
4. Every branch slope equals `1` (`∀ i, M.m i = 1`) AND the branch offsets `M.r i` are linearly
   spaced in `ℤ_[p]` (`∃ c ∈ ℤ_[p]ˣ, ∀ i, c * (M.r i - M.r 0) = i`)! -/
theorem mwPadicConj_differentiable_iff (M : MatthewsWattsMap) (hdp : M.d = p) (hcop : M.IsCoprime) :
    ((∃ x : ℤ_[p], DifferentiableAt ℚ_[p] (padicExt (mwPadicConj M hdp)) (x : ℚ_[p])) ↔
      (∃ c₀ c : ℤ_[p], IsUnit c ∧ ∀ z : ℤ_[p], mwPadicConj M hdp z = c₀ + c * z)) ∧
    ((∃ c₀ c : ℤ_[p], IsUnit c ∧ ∀ z : ℤ_[p], mwPadicConj M hdp z = c₀ + c * z) ↔
      ((∀ i : Fin M.d, M.m i = 1) ∧
       ∃ c : ℤ_[p], IsUnit c ∧
         ∀ i : Fin M.d, c * ((M.r i - M.r ⟨0, M.d_pos⟩ : ℤ) : ℤ_[p]) = (i.val : ℤ_[p]))) ∧
    ((∃ x : ℤ_[p], DifferentiableAt ℚ_[p] (padicExt (mwPadicConj M hdp)) (x : ℚ_[p])) ↔
      (∀ x : ℤ_[p], DifferentiableAt ℚ_[p] (padicExt (mwPadicConj M hdp)) (x : ℚ_[p]))) := by
  have haff_to_all : (∃ c₀ c : ℤ_[p], IsUnit c ∧ ∀ z : ℤ_[p], mwPadicConj M hdp z = c₀ + c * z) →
      ∀ x : ℤ_[p], DifferentiableAt ℚ_[p] (padicExt (mwPadicConj M hdp)) (x : ℚ_[p]) := by
    rintro ⟨c₀, c, _, haff⟩ x
    rw [← padicDifferentiableAt_iff_differentiableAt]
    refine ⟨(c : ℚ_[p]), fun ε hε => ⟨1, zero_lt_one, fun h hh_ne _ => ?_⟩⟩
    have hh_q_ne : (h : ℚ_[p]) ≠ 0 := fun h0 => hh_ne (PadicInt.coe_inj.mp h0)
    have hdiff : mwPadicConj M hdp (x + h) - mwPadicConj M hdp x = c * h := by
      rw [haff (x + h), haff x]; ring
    rw [hdiff, PadicInt.coe_mul, mul_div_cancel_right₀ _ hh_q_ne, sub_self, norm_zero]
    exact hε
  have h12 : (∃ x : ℤ_[p], DifferentiableAt ℚ_[p] (padicExt (mwPadicConj M hdp)) (x : ℚ_[p])) ↔
      (∃ c₀ c : ℤ_[p], IsUnit c ∧ ∀ z : ℤ_[p], mwPadicConj M hdp z = c₀ + c * z) := by
    constructor
    · rintro ⟨x, hx⟩
      exact mwPadicConj_affine_of_differentiableAt M hdp hcop
        ((padicDifferentiableAt_iff_differentiableAt _ _).mpr hx)
    · intro haff; exact ⟨0, haff_to_all haff 0⟩
  have h23 : (∃ c₀ c : ℤ_[p], IsUnit c ∧ ∀ z : ℤ_[p], mwPadicConj M hdp z = c₀ + c * z) ↔
      ((∀ i : Fin M.d, M.m i = 1) ∧
       ∃ c : ℤ_[p], IsUnit c ∧
         ∀ i : Fin M.d, c * ((M.r i - M.r ⟨0, M.d_pos⟩ : ℤ) : ℤ_[p]) = (i.val : ℤ_[p])) := by
    constructor
    · rintro ⟨c₀, c, hc_unit, haff⟩
      have hc_ne : c ≠ 0 := hc_unit.ne_zero
      have hstep_eq : ∀ (i : Fin M.d) (q : ℤ_[p]),
          ((p : ℤ_[p]) * c₀ + c * (M.m i : ℤ_[p]) * (i.val : ℤ_[p]) - c * (M.r i : ℤ_[p]) + (i.val : ℤ_[p])) +
            ((p : ℤ_[p]) * c * (M.m i : ℤ_[p])) * q =
          (c₀ + c * (i.val : ℤ_[p])) + ((p : ℤ_[p]) * c) * q := by
        intro i q
        let z : ℤ_[p] := (i.val : ℤ_[p]) + (p : ℤ_[p]) * q
        have hdig : padicDigit p z = Fin.cast hdp i := padicDigit_add_p_mul (Fin.cast hdp i) q
        have hbr : mwBranchPadic M hdp z = i := by
          apply Fin.ext
          change (padicDigit p z).val = i.val
          exact congrArg Fin.val hdig
        have hfunc := p_mul_mwPadicConj_mwPadic M hdp z
        rw [haff (mwPadic M hdp z), haff z, mul_add, ← mul_assoc, mul_comm (p : ℤ_[p]) c,
          mul_assoc, p_mul_mwPadic M hdp z, hbr] at hfunc
        have hdig_val : (padicDigit p z).val = i.val := congrArg Fin.val hdig
        rw [hdig_val] at hfunc
        dsimp only [z] at hfunc
        linear_combination hfunc
      have hm1 : ∀ i : Fin M.d, M.m i = 1 := by
        intro i
        have h0 := hstep_eq i 0
        have h1 := hstep_eq i 1
        have hpc : (p : ℤ_[p]) * c * (M.m i : ℤ_[p]) = (p : ℤ_[p]) * c * 1 := by
          linear_combination h1 - h0
        have hm_pad : (M.m i : ℤ_[p]) = (1 : ℤ) := by
          have h := mul_left_cancel₀ (mul_ne_zero prime_ne_zero_padic hc_ne) hpc
          simpa using h
        exact Int.cast_injective hm_pad
      refine ⟨hm1, c, hc_unit, fun i => ?_⟩
      have hconst : ∀ j : Fin M.d, c * (M.r j : ℤ_[p]) = ((p : ℤ_[p]) - 1) * c₀ + (j.val : ℤ_[p]) := by
        intro j
        have h0 := hstep_eq j 0
        rw [hm1 j] at h0
        simp only [Int.cast_one, mul_one, mul_zero, add_zero] at h0
        linear_combination -h0
      have hi := hconst i
      have h0 := hconst ⟨0, M.d_pos⟩
      simp only [Nat.cast_zero, add_zero] at h0
      rw [Int.cast_sub, mul_sub]
      linear_combination hi - h0
    · rintro ⟨hm1, c, hc_unit, hroff⟩
      have hp1_cop : Nat.Coprime ((p : ℤ) - 1).natAbs p := by
        have hp2 := prime_ge_two_padic (p := p)
        have hnat : ((p : ℤ) - 1).natAbs = p - 1 := by omega
        rw [hnat]
        exact (Nat.coprime_self_sub_left (by omega : 1 ≤ p)).mpr (Nat.coprime_one_left p)
      have hp1_unit : IsUnit ((p : ℤ_[p]) - 1) := by
        simpa using isUnit_intCast_of_coprime_p (p := p) hp1_cop
      let c₀ : ℤ_[p] := ((hp1_unit.unit⁻¹ : (ℤ_[p])ˣ) : ℤ_[p]) * (c * (M.r ⟨0, M.d_pos⟩ : ℤ_[p]))
      have hp1_c₀ : ((p : ℤ_[p]) - 1) * c₀ = c * (M.r ⟨0, M.d_pos⟩ : ℤ_[p]) := by
        dsimp only [c₀]
        rw [← mul_assoc]
        have hmul : ((p : ℤ_[p]) - 1) * ((hp1_unit.unit⁻¹ : (ℤ_[p])ˣ) : ℤ_[p]) = 1 := by
          simpa only [hp1_unit.unit_spec] using Units.mul_inv hp1_unit.unit
        rw [hmul, one_mul]
      have hconst_all : ∀ i : Fin M.d,
          ((p : ℤ_[p]) - 1) * c₀ - c * (M.r i : ℤ_[p]) + (i.val : ℤ_[p]) = 0 := by
        intro i
        have hi := hroff i
        rw [Int.cast_sub, mul_sub] at hi
        linear_combination hp1_c₀ - hi
      -- Show `p ∣ c₀` and `p ∣ (c - 1)`, so `padicDigit p (c₀ + c * z) = padicDigit p z`!
      have hp_dvd_r : ∀ i : Fin M.d, (p : ℤ_[p]) ∣ ((i.val : ℤ_[p]) - (M.r i : ℤ_[p])) := by
        intro i
        have hcong : ((i.val : ℤ) - M.r i) % (p : ℤ) = 0 := by
          have h0 := M.hcong i
          rw [hm1 i, one_mul] at h0
          have hdpZ : (M.d : ℤ) = (p : ℤ) := by exact_mod_cast hdp
          exact hdpZ ▸ h0
        rcases Int.dvd_of_emod_eq_zero hcong with ⟨q, hq⟩
        refine ⟨(q : ℤ_[p]), ?_⟩
        have hq' : (((i.val : ℤ) - M.r i : ℤ) : ℤ_[p]) = (((p : ℤ) * q : ℤ) : ℤ_[p]) :=
          congrArg Int.cast hq
        simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] using hq'
      have hp_dvd_c₀ : (p : ℤ_[p]) ∣ c₀ := by
        have h0 := hp_dvd_r ⟨0, M.d_pos⟩
        simp only [Nat.cast_zero, zero_sub, dvd_neg] at h0
        have hmul : (p : ℤ_[p]) ∣ ((p : ℤ_[p]) - 1) * c₀ := by
          rw [hp1_c₀]; exact dvd_mul_of_dvd_right h0 c
        have hsplit : c₀ = (p : ℤ_[p]) * c₀ - ((p : ℤ_[p]) - 1) * c₀ := by ring
        rw [hsplit]
        exact dvd_sub (dvd_mul_right _ _) hmul
      have hp_dvd_c1 : (p : ℤ_[p]) ∣ (c - 1) := by
        have hp2 := prime_ge_two_padic (p := p)
        let i1 : Fin M.d := ⟨1, by omega⟩
        have h1_r := hp_dvd_r i1
        have h1_eq := hconst_all i1
        have h1_val : (i1.val : ℤ_[p]) = 1 := by simp [i1]
        rw [h1_val] at h1_r h1_eq
        have hsplit : c - 1 = c * (1 - (M.r i1 : ℤ_[p])) + ((p : ℤ_[p]) - 1) * c₀ := by
          linear_combination -h1_eq
        rw [hsplit]
        exact dvd_add (dvd_mul_of_dvd_right h1_r c) (dvd_mul_of_dvd_right hp_dvd_c₀ _)
      let A : ℤ_[p] → ℤ_[p] := fun z => c₀ + c * z
      have hA_dig : ∀ z : ℤ_[p], padicDigit p (A z) = padicDigit p z := fun z => by
        rw [padicDigit_eq_iff]
        have hsub : A z - z = c₀ + (c - 1) * z := by dsimp only [A]; ring
        rw [hsub]
        exact dvd_add hp_dvd_c₀ (dvd_mul_of_dvd_left hp_dvd_c1 z)
      have hA_semi : ∀ z : ℤ_[p], A (mwPadic M hdp z) = padicShift p (A z) := fun z => by
        apply mul_left_cancel₀ prime_ne_zero_padic
        have hsh := p_mul_padicShift_add_digit (A z)
        rw [hA_dig z] at hsh
        let i := mwBranchPadic M hdp z
        have hi_val : (padicDigit p z).val = i.val := rfl
        have hmul_M := p_mul_mwPadic M hdp z
        rw [hm1 i, Int.cast_one, one_mul] at hmul_M
        have hc_i := hconst_all i
        dsimp only [A] at hsh ⊢
        rw [hi_val] at hsh
        linear_combination -hsh + c * hmul_M + hc_i
      have hA_iter : ∀ j z, A (((mwPadic M hdp)^[j]) z) = ((padicShift p)^[j]) (A z) := by
        intro j
        induction j with
        | zero => intro z; rfl
        | succ j ih =>
          intro z
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, hA_semi]
      refine ⟨c₀, c, hc_unit, fun z => ?_⟩
      -- Show `mwPadicConj M hdp z = A z` by matching all `p`-adic digits via `toZModPow`!
      apply PadicInt.ext_of_toZModPow.mp
      intro k
      rw [← appr_eq_iff_toZModPow_p]
      have hdigits_eq : ∀ j, padicDigit p (((padicShift p)^[j]) (mwPadicConj M hdp z)) =
          padicDigit p (((padicShift p)^[j]) (A z)) := fun j => by
        rw [← hA_iter j z, hA_dig, ← mwPadicConj_semiconj_iter M hdp j z]
        have h0 := padicDigit_padicShift_iter_padicOfDigits (mwOrbitDigit M hdp (((mwPadic M hdp)^[j]) z)) 0
        simpa [mwPadicConj, mwOrbitDigit] using h0
      have happr_eq : ∀ m : ℕ, (mwPadicConj M hdp z).appr m = (A z).appr m := by
        intro m
        have hrec : ∀ u v : ℤ_[p],
            (∀ j < m, padicDigit p (((padicShift p)^[j]) u) = padicDigit p (((padicShift p)^[j]) v)) →
            u.appr m = v.appr m := by
          induction m with
          | zero =>
            intro u v _
            have hu0 : u.appr 0 < 1 := by simpa using PadicInt.appr_lt u 0
            have hv0 : v.appr 0 < 1 := by simpa using PadicInt.appr_lt v 0
            omega
          | succ m ihm =>
            intro u v hdigs
            have hu := p_pow_mul_padicShift_iter_add_appr u (m + 1)
            have hv := p_pow_mul_padicShift_iter_add_appr v (m + 1)
            have h0 : padicDigit p u = padicDigit p v := by
              simpa using hdigs 0 (Nat.succ_pos m)
            have htail : (padicShift p u).appr m = (padicShift p v).appr m :=
              ihm (padicShift p u) (padicShift p v) fun j hj => by
                simpa [Function.iterate_succ_apply] using hdigs (j + 1) (Nat.succ_lt_succ hj)
            have hu1 := p_mul_padicShift_add_digit u
            have hv1 := p_mul_padicShift_add_digit v
            have hum := p_pow_mul_padicShift_iter_add_appr (padicShift p u) m
            have hvm := p_pow_mul_padicShift_iter_add_appr (padicShift p v) m
            have hu_split : u.appr (m + 1) = (padicDigit p u).val + p * (padicShift p u).appr m := by
              have hdvd : (p : ℤ_[p]) ^ (m + 1) ∣
                  (u - (((padicDigit p u).val + p * (padicShift p u).appr m : ℕ) : ℤ_[p])) := by
                refine ⟨((padicShift p)^[m]) (padicShift p u), ?_⟩
                push_cast
                rw [pow_succ']
                linear_combination -hu1 - (p : ℤ_[p]) * hum
              have hmod := p_pow_dvd_iff_toZModPow.mp hdvd
              rw [toZModPow_appr_p, map_natCast] at hmod
              have hlt : (padicDigit p u).val + p * (padicShift p u).appr m < p ^ (m + 1) := by
                have h1 := (padicDigit p u).isLt
                have h2 := PadicInt.appr_lt (padicShift p u) m
                rw [pow_succ']
                nlinarith
              have hm := (ZMod.natCast_eq_natCast_iff' (u.appr (m + 1)) _ (p ^ (m + 1))).mp hmod
              rwa [Nat.mod_eq_of_lt (PadicInt.appr_lt u (m + 1)), Nat.mod_eq_of_lt hlt] at hm
            have hv_split : v.appr (m + 1) = (padicDigit p v).val + p * (padicShift p v).appr m := by
              have hdvd : (p : ℤ_[p]) ^ (m + 1) ∣
                  (v - (((padicDigit p v).val + p * (padicShift p v).appr m : ℕ) : ℤ_[p])) := by
                refine ⟨((padicShift p)^[m]) (padicShift p v), ?_⟩
                push_cast
                rw [pow_succ']
                linear_combination -hv1 - (p : ℤ_[p]) * hvm
              have hmod := p_pow_dvd_iff_toZModPow.mp hdvd
              rw [toZModPow_appr_p, map_natCast] at hmod
              have hlt : (padicDigit p v).val + p * (padicShift p v).appr m < p ^ (m + 1) := by
                have h1 := (padicDigit p v).isLt
                have h2 := PadicInt.appr_lt (padicShift p v) m
                rw [pow_succ']
                nlinarith
              have hm := (ZMod.natCast_eq_natCast_iff' (v.appr (m + 1)) _ (p ^ (m + 1))).mp hmod
              rwa [Nat.mod_eq_of_lt (PadicInt.appr_lt v (m + 1)), Nat.mod_eq_of_lt hlt] at hm
            rw [hu_split, hv_split, h0, htail]
        exact hrec _ _ fun j _ => hdigits_eq j
      exact happr_eq k
  refine ⟨h12, h23, ?_⟩
  constructor
  · intro hex; exact haff_to_all (h12.mp hex)
  · intro hall; exact ⟨0, hall 0⟩

/-- **Inverse Universal Rigidity (`mwPadicConjInv_differentiable_iff`)**:
`Φ_M⁻¹ = mwPadicConjInv M hdp hcop` is differentiable at SOME point `y ∈ ℤ_[p]` IFF `Φ_M` is
differentiable at SOME point (and IFF `Φ_M` is globally affine)! -/
theorem mwPadicConjInv_differentiable_iff (M : MatthewsWattsMap) (hdp : M.d = p) (hcop : M.IsCoprime) :
    (∃ y : ℤ_[p], DifferentiableAt ℚ_[p] (padicExt (mwPadicConjInv M hdp hcop)) (y : ℚ_[p])) ↔
      ((∀ i : Fin M.d, M.m i = 1) ∧
       ∃ c : ℤ_[p], IsUnit c ∧
         ∀ i : Fin M.d, c * ((M.r i - M.r ⟨0, M.d_pos⟩ : ℤ) : ℤ_[p]) = (i.val : ℤ_[p])) := by
  have hiff := mwPadicConj_differentiable_iff M hdp hcop
  rw [← hiff.2.1, ← hiff.1]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨mwPadicConjInv M hdp hcop y, ?_⟩
    have h := (differentiableAt_inv_iff_of_isometry
      (mwPadicConj_comp_inv M hdp hcop) (mwPadicConjInv_comp M hdp hcop)
      (norm_mwPadicConj_sub M hdp hcop) (mwPadicConjInv M hdp hcop y)).mp
    rw [mwPadicConj_comp_inv M hdp hcop] at h
    exact h hy
  · rintro ⟨x, hx⟩
    exact ⟨mwPadicConj M hdp x,
      (differentiableAt_inv_iff_of_isometry
        (mwPadicConj_comp_inv M hdp hcop) (mwPadicConjInv_comp M hdp hcop)
        (norm_mwPadicConj_sub M hdp hcop) x).mpr hx⟩

/-! ### Critical `p = 3` Counterexample Contrast (`m = (1, 1, 1)` Is NOT Sufficient!) -/

/-- Linear `p = 3` Matthews–Watts map: `m = (1, 1, 1)`, `b = (0, 2, 4)` (`r = (0, -2, -4)`),
whose `3`-adic conjugacy is globally linear `z ↦ (-1/2) * z` and everywhere differentiable! -/
def mw3Linear : MatthewsWattsMap where
  d := 3
  hd := by decide
  m := fun _ => 1
  hm_ne := fun _ => by decide
  r := fun i => -(2 * (i.val : ℤ))
  hcong := fun i => by fin_cases i <;> decide

theorem mw3Linear_isCoprime : mw3Linear.IsCoprime := by
  intro i; fin_cases i <;> decide

/-- Nonlinear-offset `p = 3` Matthews–Watts map: `m = (1, 1, 1)`, `b = (0, 2, 1)` (`r = (0, -2, -1)`).
All branch slopes equal `1`, YET `Φ_{mw3Nonlinear}` is **NOWHERE DIFFERENTIABLE** on `ℤ_[3]`! -/
def mw3Nonlinear : MatthewsWattsMap where
  d := 3
  hd := by decide
  m := fun _ => 1
  hm_ne := fun _ => by decide
  r := fun i => match i.val with | 0 => 0 | 1 => -2 | _ => -1
  hcong := fun i => by fin_cases i <;> decide

theorem mw3Nonlinear_isCoprime : mw3Nonlinear.IsCoprime := by
  intro i; fin_cases i <;> decide

private instance fact_prime_three : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- **Critical `p = 3` Counterexample Contrast Theorem**:
1. `mw3Linear` (`m = (1, 1, 1), b = (0, 2, 4)`) has EVERYWHERE differentiable `3`-adic conjugacy
   `Φ(z) = (-2)⁻¹ * z`.
2. `mw3Nonlinear` (`m = (1, 1, 1), b = (0, 2, 1)`) has all slopes `m_i = 1`, yet BOTH `Φ` and `Φ⁻¹`
   are **NOWHERE DIFFERENTIABLE** on `ℤ_[3]` — proving the offset-linearity condition in
   `mwPadicConj_differentiable_iff` is genuinely sharp for primes `p ≥ 3`! -/
theorem mw3_all_slopes_one_contrast :
    (∀ x : ℤ_[3], DifferentiableAt ℚ_[3] (padicExt (mwPadicConj mw3Linear (p := 3) rfl)) (x : ℚ_[3])) ∧
    (∀ x : ℤ_[3], ¬ DifferentiableAt ℚ_[3] (padicExt (mwPadicConj mw3Nonlinear (p := 3) rfl)) (x : ℚ_[3])) ∧
    (∀ y : ℤ_[3], ¬ DifferentiableAt ℚ_[3]
      (padicExt (mwPadicConjInv mw3Nonlinear (p := 3) rfl mw3Nonlinear_isCoprime)) (y : ℚ_[3])) := by
  have hlin_iff := mwPadicConj_differentiable_iff mw3Linear (p := 3) rfl mw3Linear_isCoprime
  have hnon_iff := mwPadicConj_differentiable_iff mw3Nonlinear (p := 3) rfl mw3Nonlinear_isCoprime
  have hnon_inv := mwPadicConjInv_differentiable_iff mw3Nonlinear (p := 3) rfl mw3Nonlinear_isCoprime
  have hnon_false : ¬ ((∀ i : Fin mw3Nonlinear.d, mw3Nonlinear.m i = 1) ∧
      ∃ c : ℤ_[3], IsUnit c ∧
        ∀ i : Fin mw3Nonlinear.d,
          c * ((mw3Nonlinear.r i - mw3Nonlinear.r ⟨0, mw3Nonlinear.d_pos⟩ : ℤ) : ℤ_[3]) = (i.val : ℤ_[3])) := by
    rintro ⟨_, c, _, hc⟩
    have h1 := hc ⟨1, by decide⟩
    have h2 := hc ⟨2, by decide⟩
    change c * ((-2 - 0 : ℤ) : ℤ_[3]) = 1 at h1
    change c * ((-1 - 0 : ℤ) : ℤ_[3]) = 2 at h2
    have h3 : (3 : ℤ_[3]) = 0 := by
      have h1' : c * (-2 : ℤ_[3]) = 1 := by simpa using h1
      have h2' : c * (-1 : ℤ_[3]) = 2 := by simpa using h2
      linear_combination h1' - 2 * h2'
    exact prime_ne_zero_padic (p := 3) h3
  refine ⟨?_, ?_, ?_⟩
  · apply hlin_iff.2.2.mp
    apply hlin_iff.1.mpr
    apply hlin_iff.2.1.mpr
    refine ⟨fun _ => rfl, ?_⟩
    have hu2 : IsUnit ((-2 : ℤ) : ℤ_[3]) := isUnit_intCast_of_coprime_p (p := 3) (by decide)
    refine ⟨((hu2.unit⁻¹ : (ℤ_[3])ˣ) : ℤ_[3]), (hu2.unit⁻¹).isUnit, fun i => ?_⟩
    have hmul : ((hu2.unit⁻¹ : (ℤ_[3])ˣ) : ℤ_[3]) * (-2 : ℤ_[3]) = 1 := by
      have hspec : ((hu2.unit : (ℤ_[3])ˣ) : ℤ_[3]) = (-2 : ℤ_[3]) := by simp
      rw [← hspec]
      exact Units.inv_mul hu2.unit
    change ((hu2.unit⁻¹ : (ℤ_[3])ˣ) : ℤ_[3]) * ((-(2 * (i.val : ℤ)) - 0 : ℤ) : ℤ_[3]) = (i.val : ℤ_[3])
    have hrew : ((-(2 * (i.val : ℤ)) - 0 : ℤ) : ℤ_[3]) = (-2 : ℤ_[3]) * (i.val : ℤ_[3]) := by
      push_cast; ring
    rw [hrew, ← mul_assoc, hmul, one_mul]
  · intro x hx
    exact hnon_false (hnon_iff.2.1.mp (hnon_iff.1.mp ⟨x, hx⟩))
  · intro y hy
    exact hnon_false (hnon_inv.mp ⟨y, hy⟩)

end UniversalCompactnessRigidity

/-!
===============================================================================
PART 2: EXACT `p = 2` (`T_{a, b}`) RIGIDITY DICHOTOMY & GLOBAL
        NOWHERE-DIFFERENTIABILITY OF COLLATZ `Φ` AND `Φ⁻¹`
===============================================================================
-/

section TwoAdicDichotomyAndCollatzNowhereDiff

private instance fact_prime_two_nd : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- General `p = 2` odd-affine compressed map `T_{a, b}(x) = x / 2` (even) or `(a * x + b) / 2`
(odd) packaged as a coprime `2`-branch `MatthewsWattsMap`. -/
def affTwoMW (a b : ℤ) (ha : Odd a) (hb : Odd b) : MatthewsWattsMap where
  d := 2
  hd := by decide
  m := fun i => if i.val = 0 then 1 else a
  hm_ne := fun i => by
    split_ifs
    · decide
    · rcases ha with ⟨k, rfl⟩; omega
  r := fun i => if i.val = 0 then 0 else -b
  hcong := fun i => by
    fin_cases i
    · simp
    · rcases ha with ⟨ka, rfl⟩
      rcases hb with ⟨kb, rfl⟩
      simp only [one_ne_zero, ↓reduceIte, Nat.cast_one, mul_one, sub_neg_eq_add]
      omega

theorem odd_int_coprime_two {a : ℤ} (ha : Odd a) : Nat.Coprime a.natAbs 2 := by
  rcases ha with ⟨k, rfl⟩
  have hodd : (2 * k + 1).natAbs % 2 = 1 := by omega
  rw [Nat.coprime_comm]
  exact Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (by omega)

theorem affTwoMW_isCoprime {a b : ℤ} (ha : Odd a) (hb : Odd b) :
    (affTwoMW a b ha hb).IsCoprime := by
  intro i
  fin_cases i
  · change Nat.Coprime (1 : ℤ).natAbs 2; decide
  · change Nat.Coprime a.natAbs 2; exact odd_int_coprime_two ha

/-- `2`-adic lift of `T_{a, b}` (`x / 2` if even, `(a * x + b) / 2` if odd). -/
noncomputable def affStep2 (a b : ℤ) (ha : Odd a) (hb : Odd b) : ℤ_[2] → ℤ_[2] :=
  mwPadic (affTwoMW a b ha hb) (p := 2) rfl

/-- `2`-adic conjugacy `Φ_{a, b} : ℤ_[2] → ℤ_[2]` of `T_{a, b}` to the binary shift `padicShift 2`. -/
noncomputable def affPhi (a b : ℤ) (ha : Odd a) (hb : Odd b) : ℤ_[2] → ℤ_[2] :=
  mwPadicConj (affTwoMW a b ha hb) (p := 2) rfl

/-- Exact inverse `Ψ_{a, b} = Φ_{a, b}⁻¹ : ℤ_[2] → ℤ_[2]`. -/
noncomputable def affPsi (a b : ℤ) (ha : Odd a) (hb : Odd b) : ℤ_[2] → ℤ_[2] :=
  mwPadicConjInv (affTwoMW a b ha hb) (p := 2) rfl (affTwoMW_isCoprime ha hb)

private theorem padicDigit_two_eq_zero_iff (x : ℤ_[2]) :
    (padicDigit 2 x).val = 0 ↔ (2 : ℤ_[2]) ∣ x := by
  change x.appr 1 = 0 ↔ (2 : ℤ_[2]) ∣ x
  exact (two_dvd_iff_appr_one x).symm

theorem affStep2_even {a b : ℤ} (ha : Odd a) (hb : Odd b) {x : ℤ_[2]} (hx : (2 : ℤ_[2]) ∣ x) :
    2 * affStep2 a b ha hb x = x := by
  have hmul := p_mul_mwPadic (affTwoMW a b ha hb) (p := 2) rfl x
  have h0 : (mwBranchPadic (affTwoMW a b ha hb) (p := 2) rfl x).val = 0 :=
    (padicDigit_two_eq_zero_iff x).mpr hx
  have hbr : mwBranchPadic (affTwoMW a b ha hb) (p := 2) rfl x = ⟨0, Nat.zero_lt_two⟩ := Fin.ext h0
  rw [hbr] at hmul
  simpa [affStep2, affTwoMW] using hmul

theorem affStep2_odd {a b : ℤ} (ha : Odd a) (hb : Odd b) {x : ℤ_[2]} (hx : ¬ (2 : ℤ_[2]) ∣ x) :
    2 * affStep2 a b ha hb x = (a : ℤ_[2]) * x + (b : ℤ_[2]) := by
  have hmul := p_mul_mwPadic (affTwoMW a b ha hb) (p := 2) rfl x
  have hne0 : (mwBranchPadic (affTwoMW a b ha hb) (p := 2) rfl x).val ≠ 0 :=
    mt (padicDigit_two_eq_zero_iff x).mp hx
  have hlt : (mwBranchPadic (affTwoMW a b ha hb) (p := 2) rfl x).val < 2 :=
    (mwBranchPadic (affTwoMW a b ha hb) (p := 2) rfl x).isLt
  have hbr : mwBranchPadic (affTwoMW a b ha hb) (p := 2) rfl x = ⟨1, Nat.one_lt_two⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hbr] at hmul
  simpa [affStep2, affTwoMW, sub_neg_eq_add] using hmul

theorem affPhi_step_even {a b : ℤ} (ha : Odd a) (hb : Odd b) {x : ℤ_[2]} (hx : (2 : ℤ_[2]) ∣ x) :
    affPhi a b ha hb x = 2 * affPhi a b ha hb (affStep2 a b ha hb x) := by
  have h := p_mul_mwPadicConj_mwPadic (affTwoMW a b ha hb) (p := 2) rfl x
  have h0 : (padicDigit 2 x).val = 0 := (padicDigit_two_eq_zero_iff x).mpr hx
  rw [h0, Nat.cast_zero, add_zero] at h
  exact h.symm

theorem affPhi_step_odd {a b : ℤ} (ha : Odd a) (hb : Odd b) {x : ℤ_[2]} (hx : ¬ (2 : ℤ_[2]) ∣ x) :
    affPhi a b ha hb x = 1 + 2 * affPhi a b ha hb (affStep2 a b ha hb x) := by
  have h := p_mul_mwPadicConj_mwPadic (affTwoMW a b ha hb) (p := 2) rfl x
  have hne0 : (padicDigit 2 x).val ≠ 0 := mt (padicDigit_two_eq_zero_iff x).mp hx
  have hlt : (padicDigit 2 x).val < 2 := (padicDigit 2 x).isLt
  have h1 : (padicDigit 2 x).val = 1 := by omega
  rw [h1, Nat.cast_one] at h
  change 2 * affPhi a b ha hb (affStep2 a b ha hb x) + 1 = affPhi a b ha hb x at h
  linear_combination -h

/-- Exact agreement of `affStep2 3 1` with `Collatz.TwoAdic.compStep2`. -/
theorem affStep2_three_one_eq_compStep2 (x : ℤ_[2]) :
    affStep2 3 1 (by decide) (by decide) x = compStep2 x := by
  apply mul_left_cancel₀ two_ne_zero_padic
  by_cases hx : (2 : ℤ_[2]) ∣ x
  · rw [affStep2_even _ _ hx, two_mul_compStep2_even hx]
  · rw [affStep2_odd _ _ hx, two_mul_compStep2_odd hx]
    push_cast; ring

/-- Exact agreement of `affPhi 3 1` with `Collatz.TwoAdic.Phi`! -/
theorem affPhi_three_one_eq_Phi :
    affPhi 3 1 (by decide) (by decide) = Phi := by
  funext x
  have hiter_all : ∀ j : ℕ, ((affStep2 3 1 (by decide) (by decide))^[j]) x = (compStep2^[j]) x := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        affStep2_three_one_eq_compStep2]
  apply PadicInt.ext_of_toZModPow.mp
  intro k
  unfold affPhi mwPadicConj
  rw [toZModPow_padicOfDigits, toZModPow_Phi]
  congr 1
  unfold digitsPrefixNat phiNat
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  change (padicDigit 2 (((affStep2 3 1 (by decide) (by decide))^[j]) x)).val = collatzBit2 x j
  rw [hiter_all j]
  unfold collatzBit2
  by_cases h2 : (2 : ℤ_[2]) ∣ (compStep2^[j]) x
  · have h0 : (padicDigit 2 ((compStep2^[j]) x)).val = 0 := (padicDigit_two_eq_zero_iff _).mpr h2
    simp [h2, h0]
  · have hne0 : (padicDigit 2 ((compStep2^[j]) x)).val ≠ 0 := mt (padicDigit_two_eq_zero_iff _).mp h2
    have hlt : (padicDigit 2 ((compStep2^[j]) x)).val < 2 := (padicDigit 2 ((compStep2^[j]) x)).isLt
    have h1 : (padicDigit 2 ((compStep2^[j]) x)).val = 1 := by omega
    simp [h2, h1]

/-- Exact agreement of `affPsi 3 1` with `Collatz.TwoAdic.Psi`! -/
theorem affPsi_three_one_eq_Psi :
    affPsi 3 1 (by decide) (by decide) = Psi := by
  funext y
  apply Phi_bijective.1
  rw [Phi_Psi, ← affPhi_three_one_eq_Phi]
  exact mwPadicConj_comp_inv (affTwoMW 3 1 (by decide) (by decide)) (p := 2) rfl
    (affTwoMW_isCoprime (by decide) (by decide)) y

/-- **Exact `p = 2` (`T_{a, b}`) `a = 1` Rigidity Dichotomy (`affPhi_differentiable_iff`)**:
for EVERY odd `a, b : ℤ`, letting `u_b := (b : ℤ_[2])` (a `2`-adic unit):
1. `(∃ x : ℤ_[2], DifferentiableAt ℚ_[2] (padicExt (affPhi a b ha hb)) (x : ℚ_[2])) ↔ a = 1`
2. `(∀ x : ℤ_[2], affPhi a b ha hb x = -u_b⁻¹ * x) ↔ a = 1`
3. `(∃ y : ℤ_[2], DifferentiableAt ℚ_[2] (padicExt (affPsi a b ha hb)) (y : ℚ_[2])) ↔ a = 1`! -/
theorem affPhi_differentiable_iff {a b : ℤ} (ha : Odd a) (hb : Odd b) :
    let ub : IsUnit (b : ℤ_[2]) := isUnit_intCast_of_coprime_p (p := 2) (odd_int_coprime_two hb)
    ((∃ x : ℤ_[2], DifferentiableAt ℚ_[2] (padicExt (affPhi a b ha hb)) (x : ℚ_[2])) ↔ a = 1) ∧
    ((∀ x : ℤ_[2], affPhi a b ha hb x = -((ub.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * x) ↔ a = 1) ∧
    ((∃ y : ℤ_[2], DifferentiableAt ℚ_[2] (padicExt (affPsi a b ha hb)) (y : ℚ_[2])) ↔ a = 1) := by
  intro ub
  have hiff := mwPadicConj_differentiable_iff (affTwoMW a b ha hb) (p := 2) rfl (affTwoMW_isCoprime ha hb)
  have hinv := mwPadicConjInv_differentiable_iff (affTwoMW a b ha hb) (p := 2) rfl (affTwoMW_isCoprime ha hb)
  have hub_mul : (b : ℤ_[2]) * ((ub.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) = 1 := by
    simpa only [ub.unit_spec] using Units.mul_inv ub.unit
  have hcond_iff :
      ((∀ i : Fin (affTwoMW a b ha hb).d, (affTwoMW a b ha hb).m i = 1) ∧
       ∃ c : ℤ_[2], IsUnit c ∧
         ∀ i : Fin (affTwoMW a b ha hb).d,
           c * (((affTwoMW a b ha hb).r i - (affTwoMW a b ha hb).r ⟨0, (affTwoMW a b ha hb).d_pos⟩ : ℤ) : ℤ_[2]) =
             (i.val : ℤ_[2])) ↔ a = 1 := by
    constructor
    · rintro ⟨hm1, _⟩
      exact hm1 ⟨1, Nat.one_lt_two⟩
    · intro ha1
      refine ⟨fun i => by fin_cases i <;> simp [affTwoMW, ha1],
        -((ub.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]), (ub.unit⁻¹).isUnit.neg, fun i => ?_⟩
      fin_cases i
      · simp [affTwoMW]
      · change -((ub.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * ((-b - 0 : ℤ) : ℤ_[2]) = 1
        push_cast
        linear_combination hub_mul
  have h1 : (∃ x : ℤ_[2], DifferentiableAt ℚ_[2] (padicExt (affPhi a b ha hb)) (x : ℚ_[2])) ↔ a = 1 := by
    unfold affPhi
    exact hiff.1.trans (hiff.2.1.trans hcond_iff)
  have h3 : (∃ y : ℤ_[2], DifferentiableAt ℚ_[2] (padicExt (affPsi a b ha hb)) (y : ℚ_[2])) ↔ a = 1 := by
    unfold affPsi
    exact hinv.trans hcond_iff
  have h2 : (∀ x : ℤ_[2], affPhi a b ha hb x = -((ub.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * x) ↔ a = 1 := by
    constructor
    · intro hlin
      apply h1.mp
      apply hiff.1.mpr
      exact ⟨0, -((ub.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]), (ub.unit⁻¹).isUnit.neg, fun z => by
        rw [zero_add]; exact hlin z⟩
    · intro ha1
      rcases hiff.1.mp (h1.mpr ha1) with ⟨c₀, c, _, haff⟩
      have h0 : affPhi a b ha hb 0 = 0 := by
        have hstep := affPhi_step_even ha hb (x := 0) (dvd_zero _)
        have hm0 : affStep2 a b ha hb 0 = 0 := by
          apply mul_left_cancel₀ two_ne_zero_padic
          rw [affStep2_even ha hb (dvd_zero _), mul_zero]
        rw [hm0] at hstep
        linear_combination -hstep
      have hc0 : c₀ = 0 := by
        have h := haff 0
        change affPhi a b ha hb 0 = c₀ + c * 0 at h
        rw [h0, mul_zero, add_zero] at h
        exact h.symm
      have hlin_c : ∀ x : ℤ_[2], affPhi a b ha hb x = c * x := fun x => by
        change mwPadicConj (affTwoMW a b ha hb) (p := 2) rfl x = c * x
        rw [haff x, hc0, zero_add]
      have hodd_b : ¬ (2 : ℤ_[2]) ∣ (b : ℤ_[2]) :=
        mt (PadicInt.norm_lt_one_iff_dvd (b : ℤ_[2])).mpr (by
          rw [(PadicInt.isUnit_iff).mp ub]; norm_num)
      have hstep_b : 2 * affStep2 a b ha hb (b : ℤ_[2]) = 2 * (b : ℤ_[2]) := by
        rw [affStep2_odd ha hb hodd_b, ha1]; push_cast; ring
      have hTb : affStep2 a b ha hb (b : ℤ_[2]) = (b : ℤ_[2]) :=
        mul_left_cancel₀ two_ne_zero_padic hstep_b
      have hPhi_b := affPhi_step_odd ha hb hodd_b
      rw [hTb, hlin_c (b : ℤ_[2])] at hPhi_b
      have hcb : c * (b : ℤ_[2]) = -1 := by linear_combination -hPhi_b
      have hc_eq : c = -((ub.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) := by
        calc c = c * ((b : ℤ_[2]) * ((ub.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2])) := by rw [hub_mul, mul_one]
          _ = (c * (b : ℤ_[2])) * ((ub.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) := by ring
          _ = -((ub.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) := by rw [hcb]; ring
      intro x; rw [hlin_c x, hc_eq]
  exact ⟨h1, h2, h3⟩

/-- **Global Nowhere-Differentiability of `Φ_{a, b}` for EVERY odd `a ≠ 1` and odd `b`**
(`3x+1`, `5x+1`, `7x+1`, `-x+1`, `3x-1`, ...)! -/
theorem affPhi_nowhere_differentiable {a b : ℤ} (ha : Odd a) (hb : Odd b) (ha1 : a ≠ 1) :
    ∀ x : ℤ_[2], ¬ DifferentiableAt ℚ_[2] (padicExt (affPhi a b ha hb)) (x : ℚ_[2]) := by
  intro x hx
  exact ha1 ((affPhi_differentiable_iff ha hb).1.mp ⟨x, hx⟩)

/-- **Global Nowhere-Differentiability of `Ψ_{a, b} = Φ_{a, b}⁻¹` for EVERY odd `a ≠ 1` and odd `b`**! -/
theorem affPsi_nowhere_differentiable {a b : ℤ} (ha : Odd a) (hb : Odd b) (ha1 : a ≠ 1) :
    ∀ y : ℤ_[2], ¬ DifferentiableAt ℚ_[2] (padicExt (affPsi a b ha hb)) (y : ℚ_[2]) := by
  intro y hy
  exact ha1 ((affPhi_differentiable_iff ha hb).2.2.mp ⟨y, hy⟩)

/-- **Global Nowhere-Differentiability of the Bernstein–Lagarias Collatz Conjugacy `Phi : ℤ_[2] → ℤ_[2]`**! -/
theorem collatz_Phi_nowhere_differentiable :
    ∀ x : ℤ_[2], ¬ DifferentiableAt ℚ_[2] (padicExt Phi) (x : ℚ_[2]) := by
  rw [← affPhi_three_one_eq_Phi]
  exact affPhi_nowhere_differentiable (by decide) (by decide) (by decide)

/-- **Global Nowhere-Differentiability of the Inverse Bernstein–Lagarias Conjugacy `Psi = Phi⁻¹ : ℤ_[2] → ℤ_[2]`**! -/
theorem collatz_Psi_nowhere_differentiable :
    ∀ y : ℤ_[2], ¬ DifferentiableAt ℚ_[2] (padicExt Psi) (y : ℚ_[2]) := by
  rw [← affPsi_three_one_eq_Psi]
  exact affPsi_nowhere_differentiable (by decide) (by decide) (by decide)

end TwoAdicDichotomyAndCollatzNowhereDiff

/-!
===============================================================================
PART 3: EXACT QUANTITATIVE `2`-ADIC DIFFERENCE-QUOTIENT JUMP LAWS
===============================================================================
-/

section QuantitativeJumpLaws

/-- Number of odd steps among the first `n` iterates of `affStep2 a b` starting at `x : ℤ_[2]`. -/
noncomputable def affOddCount2 (a b : ℤ) (ha : Odd a) (hb : Odd b) (x : ℤ_[2]) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun j => ¬ (2 : ℤ_[2]) ∣ ((affStep2 a b ha hb)^[j]) x).card

theorem affOddCount2_zero (a b : ℤ) (ha : Odd a) (hb : Odd b) (x : ℤ_[2]) :
    affOddCount2 a b ha hb x 0 = 0 := by
  simp [affOddCount2]

theorem affOddCount2_succ (a b : ℤ) (ha : Odd a) (hb : Odd b) (x : ℤ_[2]) (n : ℕ) :
    affOddCount2 a b ha hb x (n + 1) =
      affOddCount2 a b ha hb x n + if (2 : ℤ_[2]) ∣ ((affStep2 a b ha hb)^[n]) x then 0 else 1 := by
  unfold affOddCount2
  rw [Finset.range_add_one, Finset.filter_insert]
  have hnotmem : n ∉ Finset.range n := Finset.notMem_range_self
  by_cases h2 : (2 : ℤ_[2]) ∣ ((affStep2 a b ha hb)^[n]) x
  · simp [h2]
  · simp [h2, Finset.card_insert_of_notMem (fun h => hnotmem (Finset.mem_filter.mp h).1)]

theorem mwOrbitProd_affTwoMW {a b : ℤ} (ha : Odd a) (hb : Odd b) (x : ℤ_[2]) (n : ℕ) :
    mwOrbitProd (affTwoMW a b ha hb) (p := 2) rfl x n =
      (a : ℤ_[2]) ^ (affOddCount2 a b ha hb x n) := by
  induction n with
  | zero => simp [mwOrbitProd, affOddCount2_zero]
  | succ n ih =>
    unfold mwOrbitProd at ih ⊢
    rw [Finset.prod_range_succ, ih, affOddCount2_succ]
    change (a : ℤ_[2]) ^ (affOddCount2 a b ha hb x n) *
        ((affTwoMW a b ha hb).m (mwBranchPadic (affTwoMW a b ha hb) (p := 2) rfl
          (((affStep2 a b ha hb)^[n]) x)) : ℤ_[2]) = _
    by_cases h2 : (2 : ℤ_[2]) ∣ ((affStep2 a b ha hb)^[n]) x
    · have h0 : (mwBranchPadic (affTwoMW a b ha hb) (p := 2) rfl (((affStep2 a b ha hb)^[n]) x)).val = 0 :=
        (padicDigit_two_eq_zero_iff _).mpr h2
      have hbr : mwBranchPadic (affTwoMW a b ha hb) (p := 2) rfl (((affStep2 a b ha hb)^[n]) x) =
          ⟨0, Nat.zero_lt_two⟩ := Fin.ext h0
      rw [hbr]
      simp [affTwoMW, h2]
    · have hne0 : (mwBranchPadic (affTwoMW a b ha hb) (p := 2) rfl (((affStep2 a b ha hb)^[n]) x)).val ≠ 0 :=
        mt (padicDigit_two_eq_zero_iff _).mp h2
      have hlt : (mwBranchPadic (affTwoMW a b ha hb) (p := 2) rfl (((affStep2 a b ha hb)^[n]) x)).val < 2 :=
        (mwBranchPadic (affTwoMW a b ha hb) (p := 2) rfl (((affStep2 a b ha hb)^[n]) x)).isLt
      have hbr : mwBranchPadic (affTwoMW a b ha hb) (p := 2) rfl (((affStep2 a b ha hb)^[n]) x) =
          ⟨1, Nat.one_lt_two⟩ := Fin.ext (by dsimp; omega)
      rw [hbr]
      simp [affTwoMW, h2, pow_succ]

/-- Exact integral `2`-adic difference quotient `D_n^{(a, b)}(x) = (Φ_{a,b}(x + 2^n) - Φ_{a,b}(x)) / 2^n ∈ ℤ_[2]`. -/
noncomputable def diffQuot2 (a b : ℤ) (ha : Odd a) (hb : Odd b) (x : ℤ_[2]) (n : ℕ) : ℤ_[2] :=
  affPhi a b ha hb (((affStep2 a b ha hb)^[n]) x + (a : ℤ_[2]) ^ (affOddCount2 a b ha hb x n)) -
    affPhi a b ha hb (((affStep2 a b ha hb)^[n]) x)

theorem diffQuot2_eq_div {a b : ℤ} (ha : Odd a) (hb : Odd b) (x : ℤ_[2]) (n : ℕ) :
    ((affPhi a b ha hb (x + (2 : ℤ_[2]) ^ n) - affPhi a b ha hb x : ℤ_[2]) : ℚ_[2]) /
        ((2 : ℚ_[2]) ^ n) = (diffQuot2 a b ha hb x n : ℚ_[2]) := by
  have hsub := mwPadicConj_sub_of_p_pow_mul (affTwoMW a b ha hb) (p := 2) rfl
    (affTwoMW_isCoprime ha hb) n x 1
  rw [mul_one, mul_one, mwOrbitProd_affTwoMW ha hb x n] at hsub
  change ((affPhi a b ha hb (x + (2 : ℤ_[2]) ^ n) - affPhi a b ha hb x : ℤ_[2]) : ℚ_[2]) /
      ((2 : ℚ_[2]) ^ n) = _
  have hsub' : affPhi a b ha hb (x + (2 : ℤ_[2]) ^ n) - affPhi a b ha hb x =
      (2 : ℤ_[2]) ^ n * diffQuot2 a b ha hb x n := hsub
  have h2n_ne : (2 : ℚ_[2]) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  rw [hsub', PadicInt.coe_mul]
  have hcast : (((2 : ℤ_[2]) ^ n : ℤ_[2]) : ℚ_[2]) = (2 : ℚ_[2]) ^ n := by push_cast; rfl
  rw [hcast, mul_div_cancel_left₀ _ h2n_ne]

/-- Exact linear-comparison defect `g_{a, b}(z) = Φ_{a, b}(z) + b⁻¹ * z ∈ ℤ_[2]` measuring the
departure of `Φ_{a, b}` from the unique linear conjugacy `Φ_{1, b}(z) = -b⁻¹ * z`. -/
noncomputable def affDefect (a b : ℤ) (ha : Odd a) (hb : Odd b) (z : ℤ_[2]) : ℤ_[2] :=
  let ub : IsUnit (b : ℤ_[2]) := isUnit_intCast_of_coprime_p (p := 2) (odd_int_coprime_two hb)
  affPhi a b ha hb z + ((ub.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * z

/-- **Exact 1-Step Defect Recurrence**:
- On even `z`: `g(z) = 2 * g(T z)`.
- On odd `z`: `g(z) = 2 * g(T z) - b⁻¹ * (a - 1) * z`. -/
theorem affDefect_step {a b : ℤ} (ha : Odd a) (hb : Odd b) (z : ℤ_[2]) :
    let ub : IsUnit (b : ℤ_[2]) := isUnit_intCast_of_coprime_p (p := 2) (odd_int_coprime_two hb)
    ((2 : ℤ_[2]) ∣ z → affDefect a b ha hb z = 2 * affDefect a b ha hb (affStep2 a b ha hb z)) ∧
    (¬ (2 : ℤ_[2]) ∣ z →
      affDefect a b ha hb z =
        2 * affDefect a b ha hb (affStep2 a b ha hb z) -
          ((ub.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * ((a - 1 : ℤ) : ℤ_[2]) * z) := by
  intro ub
  have hub_mul : ((ub.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * (b : ℤ_[2]) = 1 := by
    simpa only [ub.unit_spec] using Units.inv_mul ub.unit
  constructor
  · intro hz
    unfold affDefect
    rw [affPhi_step_even ha hb hz]
    have hT := affStep2_even ha hb hz
    linear_combination -((ub.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * hT
  · intro hz
    unfold affDefect
    rw [affPhi_step_odd ha hb hz]
    have hT := affStep2_odd ha hb hz
    rw [Int.cast_sub, Int.cast_one]
    linear_combination -((ub.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * hT - hub_mul

private theorem two_pow_dvd_intCast_iff (m : ℕ) (n : ℤ) :
    (2 : ℤ_[2]) ^ m ∣ (n : ℤ_[2]) ↔ 2 ^ m ∣ n.natAbs := by
  have h := PadicInt.pow_p_dvd_int_iff (p := 2) m n
  simp only [Nat.cast_ofNat] at h
  rw [h]
  exact Int.natCast_dvd

private theorem two_pow_exact_sub_one {a : ℤ} (ha1 : a ≠ 1) :
    let k := multiplicity 2 (a - 1).natAbs
    (2 : ℤ_[2]) ^ k ∣ ((a - 1 : ℤ) : ℤ_[2]) ∧ ¬ (2 : ℤ_[2]) ^ (k + 1) ∣ ((a - 1 : ℤ) : ℤ_[2]) := by
  intro k
  have hne0 : (a - 1).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr ha1)
  rw [two_pow_dvd_intCast_iff, two_pow_dvd_intCast_iff]
  constructor
  · exact (multiplicity_dvd_iff_le hne0).mpr le_rfl
  · intro hd
    have hle := (multiplicity_dvd_iff_le hne0).mp hd
    omega

/-- **Exact `2`-Adic Defect Valuation Theorem (`affDefect_dvd_exact`)**:
for EVERY odd `a ≠ 1`, odd `b`, letting `k = multiplicity 2 (a - 1).natAbs`:
- `2^k ∣ g_{a,b}(z)` for ALL `z ∈ ℤ_[2]`,
- `2^{k+1} ∣ g_{a,b}(z)` for ALL EVEN `z ∈ ℤ_[2]`,
- `¬ 2^{k+1} ∣ g_{a,b}(z)` (hence `g_{a,b}(z) ≡ 2^k mod 2^{k+1}`) for ALL ODD `z ∈ ℤ_[2]`! -/
theorem affDefect_dvd_exact {a b : ℤ} (ha : Odd a) (hb : Odd b) (ha1 : a ≠ 1) :
    let k := multiplicity 2 (a - 1).natAbs
    (∀ z : ℤ_[2], (2 : ℤ_[2]) ^ k ∣ affDefect a b ha hb z) ∧
    (∀ z : ℤ_[2], (2 : ℤ_[2]) ∣ z → (2 : ℤ_[2]) ^ (k + 1) ∣ affDefect a b ha hb z) ∧
    (∀ z : ℤ_[2], ¬ (2 : ℤ_[2]) ∣ z → ¬ (2 : ℤ_[2]) ^ (k + 1) ∣ affDefect a b ha hb z) := by
  intro k
  have ⟨hdvd_k, hndvd_k1⟩ := two_pow_exact_sub_one ha1
  have hall_le : ∀ j : ℕ, j ≤ k → ∀ z : ℤ_[2], (2 : ℤ_[2]) ^ j ∣ affDefect a b ha hb z := by
    intro j
    induction j with
    | zero => intro _ z; simp
    | succ j ih =>
      intro hjk z
      have hih := ih (by omega) (affStep2 a b ha hb z)
      have h2g : (2 : ℤ_[2]) ^ (j + 1) ∣ 2 * affDefect a b ha hb (affStep2 a b ha hb z) := by
        rcases hih with ⟨q, hq⟩
        exact ⟨q, by rw [hq, pow_succ']; ring⟩
      by_cases hz : (2 : ℤ_[2]) ∣ z
      · rw [(affDefect_step ha hb z).1 hz]; exact h2g
      · rw [(affDefect_step ha hb z).2 hz]
        have ha_j1 : (2 : ℤ_[2]) ^ (j + 1) ∣ ((a - 1 : ℤ) : ℤ_[2]) :=
          dvd_trans (pow_dvd_pow (2 : ℤ_[2]) hjk) hdvd_k
        exact dvd_sub h2g (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha_j1 _) z)
  have hall_k : ∀ z : ℤ_[2], (2 : ℤ_[2]) ^ k ∣ affDefect a b ha hb z := hall_le k le_rfl
  refine ⟨hall_k, ?_, ?_⟩
  · intro z hz
    rw [(affDefect_step ha hb z).1 hz]
    rcases hall_k (affStep2 a b ha hb z) with ⟨q, hq⟩
    exact ⟨q, by rw [hq, pow_succ']; ring⟩
  · intro z hz hbad
    rw [(affDefect_step ha hb z).2 hz] at hbad
    have h2g : (2 : ℤ_[2]) ^ (k + 1) ∣ 2 * affDefect a b ha hb (affStep2 a b ha hb z) := by
      rcases hall_k (affStep2 a b ha hb z) with ⟨q, hq⟩
      exact ⟨q, by rw [hq, pow_succ']; ring⟩
    let ub : IsUnit (b : ℤ_[2]) := isUnit_intCast_of_coprime_p (p := 2) (odd_int_coprime_two hb)
    have hterm : (2 : ℤ_[2]) ^ (k + 1) ∣
        ((ub.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * ((a - 1 : ℤ) : ℤ_[2]) * z := by
      have hsub := dvd_sub h2g hbad
      simpa using hsub
    have hz_unit : IsUnit z := by
      rw [PadicInt.isUnit_iff]
      have hle : ‖z‖ ≤ 1 := PadicInt.norm_le_one z
      have hnotlt : ¬ ‖z‖ < 1 := mt (PadicInt.norm_lt_one_iff_dvd z).mp hz
      linarith only [hle, hnotlt]
    have hmul_unit : IsUnit (((ub.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * z) := (ub.unit⁻¹).isUnit.mul hz_unit
    have ha_dvd : (2 : ℤ_[2]) ^ (k + 1) ∣ ((a - 1 : ℤ) : ℤ_[2]) := by
      rcases hterm with ⟨q, hq⟩
      refine ⟨((hmul_unit.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * q, ?_⟩
      have hspec : (((ub.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * z) * ((hmul_unit.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) = 1 := by
        simpa only [hmul_unit.unit_spec] using Units.mul_inv hmul_unit.unit
      calc ((a - 1 : ℤ) : ℤ_[2])
          = ((a - 1 : ℤ) : ℤ_[2]) * ((((ub.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * z) *
              ((hmul_unit.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2])) := by rw [hspec, mul_one]
        _ = (((ub.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * ((a - 1 : ℤ) : ℤ_[2]) * z) *
              ((hmul_unit.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) := by ring
        _ = ((2 : ℤ_[2]) ^ (k + 1) * q) * ((hmul_unit.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) := by rw [hq]
        _ = (2 : ℤ_[2]) ^ (k + 1) * (((hmul_unit.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * q) := by ring
    exact hndvd_k1 ha_dvd

private theorem two_pow_dvd_sub_of_exact {k : ℕ} {x y : ℤ_[2]}
    (hx1 : (2 : ℤ_[2]) ^ k ∣ x) (hx2 : ¬ (2 : ℤ_[2]) ^ (k + 1) ∣ x)
    (hy1 : (2 : ℤ_[2]) ^ k ∣ y) (hy2 : ¬ (2 : ℤ_[2]) ^ (k + 1) ∣ y) :
    (2 : ℤ_[2]) ^ (k + 1) ∣ (x - y) := by
  rcases hx1 with ⟨ux, hux⟩
  rcases hy1 with ⟨uy, huy⟩
  have hux_odd : ¬ (2 : ℤ_[2]) ∣ ux := by
    rintro ⟨q, rfl⟩; apply hx2; exact ⟨q, by rw [hux, pow_succ]; ring⟩
  have huy_odd : ¬ (2 : ℤ_[2]) ∣ uy := by
    rintro ⟨q, rfl⟩; apply hy2; exact ⟨q, by rw [huy, pow_succ]; ring⟩
  have hdiff_even : (2 : ℤ_[2]) ∣ (ux - uy) := by
    have h1 := two_dvd_sub_one_of_not_dvd hux_odd
    have h2 := two_dvd_sub_one_of_not_dvd huy_odd
    have : ux - uy = (ux - 1) - (uy - 1) := by ring
    rw [this]; exact dvd_sub h1 h2
  rcases hdiff_even with ⟨q, hq⟩
  exact ⟨q, by rw [hux, huy, ← mul_sub, hq, pow_succ]; ring⟩

private theorem norm_eq_half_pow_of_exact_dvd {k : ℕ} {z : ℤ_[2]}
    (hdvd : (2 : ℤ_[2]) ^ k ∣ z) (hndvd : ¬ (2 : ℤ_[2]) ^ (k + 1) ∣ z) :
    ‖z‖ = (1 / 2 : ℝ) ^ k := by
  have hz0 : z ≠ 0 := fun h0 => hndvd (h0 ▸ dvd_zero _)
  have hle : ‖z‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
    have h := (norm_sub_le_p_pow_iff (p := 2) k z 0).mpr
      (p_pow_dvd_iff_toZModPow.mp (by simpa using hdvd))
    simpa using h
  have hnotle : ¬ ‖z‖ ≤ (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
    intro h
    have hd := p_pow_dvd_iff_toZModPow.mpr
      ((norm_sub_le_p_pow_iff (p := 2) (k + 1) z 0).mp (by simpa using h))
    exact hndvd (by simpa using hd)
  rw [PadicInt.norm_eq_zpow_neg_valuation hz0] at hle hnotle ⊢
  norm_cast at hle hnotle ⊢
  have hv_ge : k ≤ z.valuation := by
    by_contra hlt
    have hgt : (2 : ℝ) ^ (-(k : ℤ)) < (2 : ℝ) ^ (-(z.valuation : ℤ)) :=
      zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
    linarith only [hle, hgt]
  have hv_lt : z.valuation < k + 1 := by
    by_contra hge
    have hle' : (2 : ℝ) ^ (-(z.valuation : ℤ)) ≤ (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    exact hnotle hle'
  have hv_eq : z.valuation = k := by omega
  rw [hv_eq, zpow_neg, zpow_natCast, one_div, inv_pow]

/-- **Exact General Odd-`a ≠ 1` Difference-Quotient Jump Valuation Law (`diffQuot2_jump_valuation`)**:
letting `k = multiplicity 2 (a - 1).natAbs` (`1` for `a = 3, 7, -1`; `2` for `a = 5, -3`; `3` for `a = 9`):
1. On EVERY **odd step** (`¬ 2 ∣ T^n x`):
   `‖D_{n+1}^{(a,b)}(x) - D_n^{(a,b)}(x)‖_2 = (1 / 2)^k` EXACTLY!
2. On EVERY **even step** (`2 ∣ T^n x`):
   `2^{k+1} ∣ (D_{n+1}^{(a,b)}(x) - D_n^{(a,b)}(x))` (hence `‖D_{n+1} - D_n‖_2 ≤ (1 / 2)^{k+1}`)! -/
theorem diffQuot2_jump_valuation {a b : ℤ} (ha : Odd a) (hb : Odd b) (ha1 : a ≠ 1)
    (x : ℤ_[2]) (n : ℕ) :
    let k := multiplicity 2 (a - 1).natAbs
    (¬ (2 : ℤ_[2]) ∣ ((affStep2 a b ha hb)^[n]) x →
      (2 : ℤ_[2]) ^ k ∣ (diffQuot2 a b ha hb x (n + 1) - diffQuot2 a b ha hb x n) ∧
      ¬ (2 : ℤ_[2]) ^ (k + 1) ∣ (diffQuot2 a b ha hb x (n + 1) - diffQuot2 a b ha hb x n) ∧
      ‖diffQuot2 a b ha hb x (n + 1) - diffQuot2 a b ha hb x n‖ = (1 / 2 : ℝ) ^ k) ∧
    ((2 : ℤ_[2]) ∣ ((affStep2 a b ha hb)^[n]) x →
      (2 : ℤ_[2]) ^ (k + 1) ∣ (diffQuot2 a b ha hb x (n + 1) - diffQuot2 a b ha hb x n)) := by
  intro k
  let ub : IsUnit (b : ℤ_[2]) := isUnit_intCast_of_coprime_p (p := 2) (odd_int_coprime_two hb)
  have ⟨hdef_k, hdef_even, hdef_odd⟩ := affDefect_dvd_exact ha hb ha1
  have ⟨ha_k, ha_k1⟩ := two_pow_exact_sub_one ha1
  have ha_unit : IsUnit (a : ℤ_[2]) := isUnit_intCast_of_coprime_p (p := 2) (odd_int_coprime_two ha)
  -- For ANY `u, A` with `A` odd, `g(u + A) - g(u)` has exact valuation `k` (`2^k ∣ ·`, `¬ 2^{k+1} ∣ ·`).
  have hdef_diff_exact : ∀ (u A : ℤ_[2]), ¬ (2 : ℤ_[2]) ∣ A →
      (2 : ℤ_[2]) ^ k ∣ (affDefect a b ha hb (u + A) - affDefect a b ha hb u) ∧
      ¬ (2 : ℤ_[2]) ^ (k + 1) ∣ (affDefect a b ha hb (u + A) - affDefect a b ha hb u) := by
    intro u A hAodd
    refine ⟨dvd_sub (hdef_k _) (hdef_k _), ?_⟩
    by_cases hu : (2 : ℤ_[2]) ∣ u
    · have huA_odd : ¬ (2 : ℤ_[2]) ∣ (u + A) := by
        intro hd
        have hA : A = (u + A) - u := by ring
        exact hAodd (hA ▸ dvd_sub hd hu)
      intro hbad
      have : (2 : ℤ_[2]) ^ (k + 1) ∣ affDefect a b ha hb (u + A) := by
        have := dvd_add hbad (hdef_even u hu); simpa using this
      exact hdef_odd (u + A) huA_odd this
    · have huA_even : (2 : ℤ_[2]) ∣ (u + A) := by
        have h1 := two_dvd_sub_one_of_not_dvd hu
        have h2 := two_dvd_sub_one_of_not_dvd hAodd
        have : u + A = (u - 1) + (A - 1) + 2 := by ring
        rw [this]; exact dvd_add (dvd_add h1 h2) (dvd_refl _)
      intro hbad
      have : (2 : ℤ_[2]) ^ (k + 1) ∣ affDefect a b ha hb u := by
        have := dvd_sub (hdef_even (u + A) huA_even) hbad; simpa using this
      exact hdef_odd u hu this
  set u : ℤ_[2] := ((affStep2 a b ha hb)^[n]) x
  set u' : ℤ_[2] := ((affStep2 a b ha hb)^[n + 1]) x
  set A : ℤ_[2] := (a : ℤ_[2]) ^ (affOddCount2 a b ha hb x n)
  set A' : ℤ_[2] := (a : ℤ_[2]) ^ (affOddCount2 a b ha hb x (n + 1))
  have hA_unit : IsUnit A := ha_unit.pow _
  have hA'_unit : IsUnit A' := ha_unit.pow _
  have hA_odd : ¬ (2 : ℤ_[2]) ∣ A :=
    mt (PadicInt.norm_lt_one_iff_dvd A).mpr (by rw [(PadicInt.isUnit_iff).mp hA_unit]; norm_num)
  have hA'_odd : ¬ (2 : ℤ_[2]) ∣ A' :=
    mt (PadicInt.norm_lt_one_iff_dvd A').mpr (by rw [(PadicInt.isUnit_iff).mp hA'_unit]; norm_num)
  have hdecomp : diffQuot2 a b ha hb x (n + 1) - diffQuot2 a b ha hb x n =
      -((ub.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * (A' - A) +
        ((affDefect a b ha hb (u' + A') - affDefect a b ha hb u') -
          (affDefect a b ha hb (u + A) - affDefect a b ha hb u)) := by
    unfold diffQuot2 affDefect
    change (affPhi a b ha hb (u' + A') - affPhi a b ha hb u') -
        (affPhi a b ha hb (u + A) - affPhi a b ha hb u) = _
    ring
  have ⟨hd1, hnd1⟩ := hdef_diff_exact u' A' hA'_odd
  have ⟨hd0, hnd0⟩ := hdef_diff_exact u A hA_odd
  have hcancel : (2 : ℤ_[2]) ^ (k + 1) ∣
      ((affDefect a b ha hb (u' + A') - affDefect a b ha hb u') -
        (affDefect a b ha hb (u + A) - affDefect a b ha hb u)) :=
    two_pow_dvd_sub_of_exact hd1 hnd1 hd0 hnd0
  constructor
  · intro hu_odd
    have hA'_eq : A' - A = ((a - 1 : ℤ) : ℤ_[2]) * A := by
      dsimp only [A', A]
      rw [affOddCount2_succ]
      change (a : ℤ_[2]) ^ (affOddCount2 a b ha hb x n + if (2 : ℤ_[2]) ∣ u then 0 else 1) - _ = _
      simp only [hu_odd, ↓reduceIte, pow_succ, Int.cast_sub, Int.cast_one]
      ring
    have hmain_k : (2 : ℤ_[2]) ^ k ∣ -((ub.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * (A' - A) := by
      rw [hA'_eq]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ha_k A) _
    have hmain_k1 : ¬ (2 : ℤ_[2]) ^ (k + 1) ∣ -((ub.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * (A' - A) := by
      rw [hA'_eq]
      intro hbad
      have hunit : IsUnit (-((ub.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * A) := (ub.unit⁻¹).isUnit.neg.mul hA_unit
      rcases hbad with ⟨q, hq⟩
      have hinv_mul : (-((ub.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * A) *
          ((hunit.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) = 1 := by
        simpa only [hunit.unit_spec] using Units.mul_inv hunit.unit
      apply ha_k1
      refine ⟨((hunit.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * q, ?_⟩
      calc ((a - 1 : ℤ) : ℤ_[2])
          = ((a - 1 : ℤ) : ℤ_[2]) * ((-((ub.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * A) *
              ((hunit.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2])) := by rw [hinv_mul, mul_one]
        _ = (-((ub.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * (((a - 1 : ℤ) : ℤ_[2]) * A)) *
              ((hunit.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) := by ring
        _ = ((2 : ℤ_[2]) ^ (k + 1) * q) * ((hunit.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) := by rw [hq]
        _ = (2 : ℤ_[2]) ^ (k + 1) * (((hunit.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * q) := by ring
    have hd_all : (2 : ℤ_[2]) ^ k ∣ (diffQuot2 a b ha hb x (n + 1) - diffQuot2 a b ha hb x n) := by
      rw [hdecomp]
      exact dvd_add hmain_k (dvd_trans (pow_dvd_pow (2 : ℤ_[2]) (Nat.le_succ k)) hcancel)
    have hnd_all : ¬ (2 : ℤ_[2]) ^ (k + 1) ∣ (diffQuot2 a b ha hb x (n + 1) - diffQuot2 a b ha hb x n) := by
      rw [hdecomp]
      intro hbad
      have := dvd_sub hbad hcancel
      rw [add_sub_cancel_right] at this
      exact hmain_k1 this
    exact ⟨hd_all, hnd_all, norm_eq_half_pow_of_exact_dvd hd_all hnd_all⟩
  · intro hu_even
    have hA'_eq : A' - A = 0 := by
      dsimp only [A', A]
      rw [affOddCount2_succ]
      change (a : ℤ_[2]) ^ (affOddCount2 a b ha hb x n + if (2 : ℤ_[2]) ∣ u then 0 else 1) - _ = 0
      simp [hu_even]
    rw [hdecomp, hA'_eq, mul_zero, zero_add]
    exact hcancel

/-- **Exact Collatz Mod-4 Difference-Quotient Formula (`D_n(x) ≡ 1 + 2 * o_n(x) mod 4`)**
and exact jump `‖D_{n+1}(x) - D_n(x)‖_2 = 1 / 2` on every odd step! -/
theorem collatz_diffQuot2_mod4 (x : ℤ_[2]) (n : ℕ) :
    (4 : ℤ_[2]) ∣
      (diffQuot2 3 1 (by decide) (by decide) x n -
        (1 + 2 * (affOddCount2 3 1 (by decide) (by decide) x n : ℤ_[2]))) ∧
    (¬ (2 : ℤ_[2]) ∣ ((compStep2^[n]) x) →
      ‖diffQuot2 3 1 (by decide) (by decide) x (n + 1) -
        diffQuot2 3 1 (by decide) (by decide) x n‖ = 1 / 2) := by
  have ha3 : Odd (3 : ℤ) := by decide
  have hb1 : Odd (1 : ℤ) := by decide
  have hmult2 : multiplicity 2 ((3 : ℤ) - 1).natAbs = 1 := by
    have : ((3 : ℤ) - 1).natAbs = 2 ^ 1 := by decide
    rw [this, Nat.multiplicity_prime_pow]
  have hmod4 : (4 : ℤ_[2]) ∣
      (diffQuot2 3 1 ha3 hb1 x n - (1 + 2 * (affOddCount2 3 1 ha3 hb1 x n : ℤ_[2]))) := by
    induction n with
    | zero =>
      rw [affOddCount2_zero, Nat.cast_zero, mul_zero, add_zero]
      have h0 : diffQuot2 3 1 ha3 hb1 x 0 = affPhi 3 1 ha3 hb1 (x + 1) - affPhi 3 1 ha3 hb1 x := by
        simp [diffQuot2, affOddCount2_zero]
      have hdef_ex := affDefect_dvd_exact ha3 hb1 (by decide : (3 : ℤ) ≠ 1)
      rw [hmult2] at hdef_ex
      have hub1 : ((isUnit_intCast_of_coprime_p (p := 2) (odd_int_coprime_two hb1)).unit⁻¹ : (ℤ_[2])ˣ) = 1 := by
        apply Units.ext
        have hspec := (isUnit_intCast_of_coprime_p (p := 2) (odd_int_coprime_two hb1)).unit_spec
        have hm := Units.mul_inv (isUnit_intCast_of_coprime_p (p := 2) (odd_int_coprime_two hb1)).unit
        rw [hspec] at hm
        simpa only [Int.cast_one, one_mul, Units.val_one] using hm
      have hdef_val : ∀ z : ℤ_[2], affDefect 3 1 ha3 hb1 z = affPhi 3 1 ha3 hb1 z + z := fun z => by
        unfold affDefect; dsimp only; rw [hub1]; simp
      have hdiff_eq : diffQuot2 3 1 ha3 hb1 x 0 - 1 =
          (affDefect 3 1 ha3 hb1 (x + 1) - affDefect 3 1 ha3 hb1 x) - 2 := by
        rw [h0, hdef_val (x + 1), hdef_val x]; ring
      rw [hdiff_eq]
      have h1_odd : ¬ (2 : ℤ_[2]) ∣ (1 : ℤ_[2]) :=
        mt (PadicInt.norm_lt_one_iff_dvd (1 : ℤ_[2])).mpr (by rw [norm_one]; norm_num)
      have hx_opp : (2 : ℤ_[2]) ^ 1 ∣ (affDefect 3 1 ha3 hb1 (x + 1) - affDefect 3 1 ha3 hb1 x) ∧
          ¬ (2 : ℤ_[2]) ^ 2 ∣ (affDefect 3 1 ha3 hb1 (x + 1) - affDefect 3 1 ha3 hb1 x) := by
        refine ⟨dvd_sub (hdef_ex.1 _) (hdef_ex.1 _), ?_⟩
        by_cases hx : (2 : ℤ_[2]) ∣ x
        · have hx1 : ¬ (2 : ℤ_[2]) ∣ (x + 1) := by
            intro hd
            have h1eq : (1 : ℤ_[2]) = (x + 1) - x := by ring
            exact h1_odd (h1eq ▸ dvd_sub hd hx)
          intro hbad
          exact hdef_ex.2.2 (x + 1) hx1 (by simpa using dvd_add hbad (hdef_ex.2.1 x hx))
        · have hx1 : (2 : ℤ_[2]) ∣ (x + 1) := by
            have h := two_dvd_sub_one_of_not_dvd hx
            have : x + 1 = (x - 1) + 2 := by ring
            rw [this]; exact dvd_add h (dvd_refl _)
          intro hbad
          exact hdef_ex.2.2 x hx (by simpa using dvd_sub (hdef_ex.2.1 (x + 1) hx1) hbad)
      have h2_exact : (2 : ℤ_[2]) ^ 1 ∣ (2 : ℤ_[2]) ∧ ¬ (2 : ℤ_[2]) ^ 2 ∣ (2 : ℤ_[2]) := by
        refine ⟨by simp, ?_⟩
        intro hd
        have := (two_pow_dvd_intCast_iff 2 2).mp (by simpa using hd)
        norm_num at this
      have h4 := two_pow_dvd_sub_of_exact hx_opp.1 hx_opp.2 h2_exact.1 h2_exact.2
      rw [show (4 : ℤ_[2]) = (2 : ℤ_[2]) ^ 2 by norm_num]
      exact h4
    | succ n ih =>
      have hjump := diffQuot2_jump_valuation ha3 hb1 (by decide : (3 : ℤ) ≠ 1) x n
      rw [hmult2] at hjump
      rw [affOddCount2_succ]
      by_cases h2 : (2 : ℤ_[2]) ∣ ((affStep2 3 1 ha3 hb1)^[n]) x
      · simp only [h2, ↓reduceIte, add_zero]
        have hstep4 : (4 : ℤ_[2]) ∣ (diffQuot2 3 1 ha3 hb1 x (n + 1) - diffQuot2 3 1 ha3 hb1 x n) := by
          rw [show (4 : ℤ_[2]) = (2 : ℤ_[2]) ^ 2 by norm_num]
          exact hjump.2 h2
        have hsplit : diffQuot2 3 1 ha3 hb1 x (n + 1) -
              (1 + 2 * (affOddCount2 3 1 ha3 hb1 x n : ℤ_[2])) =
            (diffQuot2 3 1 ha3 hb1 x (n + 1) - diffQuot2 3 1 ha3 hb1 x n) +
            (diffQuot2 3 1 ha3 hb1 x n - (1 + 2 * (affOddCount2 3 1 ha3 hb1 x n : ℤ_[2]))) := by ring
        rw [hsplit]; exact dvd_add hstep4 ih
      · simp only [h2, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        have ⟨h2d, h4nd, _⟩ := hjump.1 h2
        have h2_exact : (2 : ℤ_[2]) ^ 1 ∣ (2 : ℤ_[2]) ∧ ¬ (2 : ℤ_[2]) ^ 2 ∣ (2 : ℤ_[2]) := by
          refine ⟨by simp, fun hd => ?_⟩
          have := (two_pow_dvd_intCast_iff 2 2).mp (by simpa using hd)
          norm_num at this
        have hstep4 : (4 : ℤ_[2]) ∣
            ((diffQuot2 3 1 ha3 hb1 x (n + 1) - diffQuot2 3 1 ha3 hb1 x n) - 2) := by
          rw [show (4 : ℤ_[2]) = (2 : ℤ_[2]) ^ 2 by norm_num]
          exact two_pow_dvd_sub_of_exact h2d h4nd h2_exact.1 h2_exact.2
        have hsplit : diffQuot2 3 1 ha3 hb1 x (n + 1) -
              (1 + 2 * ((affOddCount2 3 1 ha3 hb1 x n : ℤ_[2]) + 1)) =
            ((diffQuot2 3 1 ha3 hb1 x (n + 1) - diffQuot2 3 1 ha3 hb1 x n) - 2) +
            (diffQuot2 3 1 ha3 hb1 x n - (1 + 2 * (affOddCount2 3 1 ha3 hb1 x n : ℤ_[2]))) := by ring
        rw [hsplit]; exact dvd_add hstep4 ih
  have hiter_all : ∀ m : ℕ, ((affStep2 3 1 ha3 hb1)^[m]) x = (compStep2^[m]) x := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        affStep2_three_one_eq_compStep2]
  refine ⟨hmod4, fun hodd => ?_⟩
  have hjump := ((diffQuot2_jump_valuation ha3 hb1 (by decide : (3 : ℤ) ≠ 1) x n).1 (by rwa [hiter_all n])).2.2
  rw [hmult2, pow_one] at hjump
  exact hjump

/-- **Exact Two-Direction Origin Gap Law (`affPhi_two_direction_gap`)**:
for EVERY odd `a ≠ 1`, odd `b`, letting `k = multiplicity 2 (a - 1).natAbs`:
`‖Φ_{a,b}(b) + Φ_{a,b}(-b)‖_2 = (1 / 2)^(k + 1)` EXACTLY (`1/4` for `3, 7, -1`; `1/8` for `5, -3`; `1/16` for `9`)! -/
theorem affPhi_two_direction_gap {a b : ℤ} (ha : Odd a) (hb : Odd b) (ha1 : a ≠ 1) :
    let k := multiplicity 2 (a - 1).natAbs
    (2 : ℤ_[2]) ^ (k + 1) ∣ (affPhi a b ha hb (b : ℤ_[2]) + affPhi a b ha hb ((-b : ℤ) : ℤ_[2])) ∧
    ¬ (2 : ℤ_[2]) ^ (k + 2) ∣ (affPhi a b ha hb (b : ℤ_[2]) + affPhi a b ha hb ((-b : ℤ) : ℤ_[2])) ∧
    ‖affPhi a b ha hb (b : ℤ_[2]) + affPhi a b ha hb ((-b : ℤ) : ℤ_[2])‖ = (1 / 2 : ℝ) ^ (k + 1) := by
  intro k
  have ub : IsUnit (b : ℤ_[2]) := isUnit_intCast_of_coprime_p (p := 2) (odd_int_coprime_two hb)
  have hb_odd : ¬ (2 : ℤ_[2]) ∣ (b : ℤ_[2]) :=
    mt (PadicInt.norm_lt_one_iff_dvd (b : ℤ_[2])).mpr (by rw [(PadicInt.isUnit_iff).mp ub]; norm_num)
  have hnb_odd : ¬ (2 : ℤ_[2]) ∣ ((-b : ℤ) : ℤ_[2]) := by
    rw [Int.cast_neg, dvd_neg]; exact hb_odd
  have hsum_def : affPhi a b ha hb (b : ℤ_[2]) + affPhi a b ha hb ((-b : ℤ) : ℤ_[2]) =
      affDefect a b ha hb (b : ℤ_[2]) + affDefect a b ha hb ((-b : ℤ) : ℤ_[2]) := by
    unfold affDefect; rw [Int.cast_neg]; ring
  have hstep_sum : affDefect a b ha hb (b : ℤ_[2]) + affDefect a b ha hb ((-b : ℤ) : ℤ_[2]) =
      2 * (affDefect a b ha hb (affStep2 a b ha hb (b : ℤ_[2])) +
        affDefect a b ha hb (affStep2 a b ha hb ((-b : ℤ) : ℤ_[2]))) := by
    rw [(affDefect_step ha hb (b : ℤ_[2])).2 hb_odd,
      (affDefect_step ha hb ((-b : ℤ) : ℤ_[2])).2 hnb_odd, Int.cast_neg]
    ring
  -- `T(b) - T(-b) = a * b` is ODD, so `T(b)` and `T(-b)` have OPPOSITE parity!
  have hdiff_Tb : affStep2 a b ha hb (b : ℤ_[2]) - affStep2 a b ha hb ((-b : ℤ) : ℤ_[2]) =
      (a : ℤ_[2]) * (b : ℤ_[2]) := by
    apply mul_left_cancel₀ two_ne_zero_padic
    rw [mul_sub, affStep2_odd ha hb hb_odd, affStep2_odd ha hb hnb_odd, Int.cast_neg]
    ring
  have hab_odd : ¬ (2 : ℤ_[2]) ∣ ((a : ℤ_[2]) * (b : ℤ_[2])) := by
    have hu : IsUnit ((a : ℤ_[2]) * (b : ℤ_[2])) :=
      (isUnit_intCast_of_coprime_p (p := 2) (odd_int_coprime_two ha)).mul ub
    exact mt (PadicInt.norm_lt_one_iff_dvd _).mpr (by rw [(PadicInt.isUnit_iff).mp hu]; norm_num)
  have ⟨hdef_k, hdef_even, hdef_odd⟩ := affDefect_dvd_exact ha hb ha1
  have hinner_k : (2 : ℤ_[2]) ^ k ∣
      (affDefect a b ha hb (affStep2 a b ha hb (b : ℤ_[2])) +
        affDefect a b ha hb (affStep2 a b ha hb ((-b : ℤ) : ℤ_[2]))) :=
    dvd_add (hdef_k _) (hdef_k _)
  have hinner_k1 : ¬ (2 : ℤ_[2]) ^ (k + 1) ∣
      (affDefect a b ha hb (affStep2 a b ha hb (b : ℤ_[2])) +
        affDefect a b ha hb (affStep2 a b ha hb ((-b : ℤ) : ℤ_[2]))) := by
    by_cases h1 : (2 : ℤ_[2]) ∣ affStep2 a b ha hb (b : ℤ_[2])
    · have h2 : ¬ (2 : ℤ_[2]) ∣ affStep2 a b ha hb ((-b : ℤ) : ℤ_[2]) := by
        intro hd
        apply hab_odd; rw [← hdiff_Tb]; exact dvd_sub h1 hd
      intro hbad
      exact hdef_odd _ h2 (by simpa using dvd_sub hbad (hdef_even _ h1))
    · have h2 : (2 : ℤ_[2]) ∣ affStep2 a b ha hb ((-b : ℤ) : ℤ_[2]) := by
        by_contra h2odd
        apply hab_odd; rw [← hdiff_Tb]
        have ha1' := two_dvd_sub_one_of_not_dvd h1
        have ha2' := two_dvd_sub_one_of_not_dvd h2odd
        have : affStep2 a b ha hb (b : ℤ_[2]) - affStep2 a b ha hb ((-b : ℤ) : ℤ_[2]) =
            (affStep2 a b ha hb (b : ℤ_[2]) - 1) - (affStep2 a b ha hb ((-b : ℤ) : ℤ_[2]) - 1) := by ring
        rw [this]; exact dvd_sub ha1' ha2'
      intro hbad
      exact hdef_odd _ h1 (by simpa using dvd_sub hbad (hdef_even _ h2))
  have hdvd_k1 : (2 : ℤ_[2]) ^ (k + 1) ∣
      (affPhi a b ha hb (b : ℤ_[2]) + affPhi a b ha hb ((-b : ℤ) : ℤ_[2])) := by
    rw [hsum_def, hstep_sum]
    rcases hinner_k with ⟨q, hq⟩
    exact ⟨q, by rw [hq, pow_succ']; ring⟩
  have hndvd_k2 : ¬ (2 : ℤ_[2]) ^ (k + 2) ∣
      (affPhi a b ha hb (b : ℤ_[2]) + affPhi a b ha hb ((-b : ℤ) : ℤ_[2])) := by
    rw [hsum_def, hstep_sum]
    rintro ⟨q, hq⟩
    apply hinner_k1
    refine ⟨q, mul_left_cancel₀ two_ne_zero_padic ?_⟩
    rw [hq, pow_succ']; ring
  exact ⟨hdvd_k1, hndvd_k2, norm_eq_half_pow_of_exact_dvd hdvd_k1 hndvd_k2⟩

/-- **Exact Collatz Origin Two-Direction Gap (`Phi(1) = -1/3, Phi(-1) = -1, ‖Phi(1) + Phi(-1)‖_2 = 1/4`)**! -/
theorem collatz_Phi_two_direction_gap :
    Phi 0 = 0 ∧
    3 * Phi 1 = -1 ∧
    Phi (-1) = -1 ∧
    3 * (Phi 1 + Phi (-1)) = -4 ∧
    ‖Phi 1 + Phi (-1)‖ = 1 / 4 := by
  have h0 : Phi 0 = 0 := by
    rw [← affPhi_three_one_eq_Phi]
    have hstep := affPhi_step_even (a := 3) (b := 1) (by decide) (by decide) (x := 0) (dvd_zero _)
    have hm0 : affStep2 3 1 (by decide) (by decide) 0 = 0 := by
      apply mul_left_cancel₀ two_ne_zero_padic
      rw [affStep2_even _ _ (dvd_zero _), mul_zero]
    rw [hm0] at hstep
    linear_combination -hstep
  have hneg1 : Phi (-1) = -1 := by
    rw [← affPhi_three_one_eq_Phi]
    have hodd : ¬ (2 : ℤ_[2]) ∣ (-1 : ℤ_[2]) := by
      rw [dvd_neg]
      exact mt (PadicInt.norm_lt_one_iff_dvd (1 : ℤ_[2])).mpr (by rw [norm_one]; norm_num)
    have hm : affStep2 3 1 (by decide) (by decide) (-1) = -1 := by
      apply mul_left_cancel₀ two_ne_zero_padic
      rw [affStep2_odd _ _ hodd]; push_cast; ring
    have hstep := affPhi_step_odd (a := 3) (b := 1) (by decide) (by decide) hodd
    rw [hm] at hstep
    linear_combination -hstep
  have h31 : 3 * Phi 1 = -1 := three_mul_Phi_one
  have h3sum : 3 * (Phi 1 + Phi (-1)) = -4 := by linear_combination h31 + 3 * hneg1
  have hnorm : ‖Phi 1 + Phi (-1)‖ = 1 / 4 := by
    have hgap := (affPhi_two_direction_gap (a := 3) (b := 1) (by decide) (by decide) (by decide)).2.2
    have hmult2 : multiplicity 2 ((3 : ℤ) - 1).natAbs = 1 := by
      have : ((3 : ℤ) - 1).natAbs = 2 ^ 1 := by decide
      rw [this, Nat.multiplicity_prime_pow]
    rw [affPhi_three_one_eq_Phi, hmult2] at hgap
    push_cast at hgap
    rw [hgap]
    norm_num
  exact ⟨h0, h31, hneg1, h3sum, hnorm⟩

end QuantitativeJumpLaws

/-!
===============================================================================
PART 4: EXACT `2`-ADIC MAHLER COEFFICIENTS `c_n(Φ)`, UNIVERSAL `1`-LIPSCHITZ
        DECAY BOUND, & UNCONDITIONAL SCHIKHOF VIOLATION
===============================================================================
-/

section MahlerCoefficientsAndSchikhof

/-- The `n`-th finite-difference Mahler coefficient of `f : ℤ_[p] → ℤ_[p]`:
`mahlerCoeff f n = ∑_{j=0}^n (-1)^{n-j} C(n, j) f(j)`. -/
noncomputable def mahlerCoeff {p : ℕ} [Fact (Nat.Prime p)] (f : ℤ_[p] → ℤ_[p]) (n : ℕ) : ℤ_[p] :=
  ∑ j ∈ Finset.range (n + 1), (-1 : ℤ_[p]) ^ (n - j) * (Nat.choose n j : ℤ_[p]) * f (j : ℤ_[p])

theorem mahlerCoeff_zero {p : ℕ} [Fact (Nat.Prime p)] (f : ℤ_[p] → ℤ_[p]) :
    mahlerCoeff f 0 = f 0 := by
  simp [mahlerCoeff]

theorem mahlerCoeff_one {p : ℕ} [Fact (Nat.Prime p)] (f : ℤ_[p] → ℤ_[p]) :
    mahlerCoeff f 1 = f 1 - f 0 := by
  unfold mahlerCoeff
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp; ring

theorem mahlerCoeff_two {p : ℕ} [Fact (Nat.Prime p)] (f : ℤ_[p] → ℤ_[p]) :
    mahlerCoeff f 2 = f 2 - 2 * f 1 + f 0 := by
  unfold mahlerCoeff
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp; ring

/-- Exact forward-difference Pascal recurrence:
`mahlerCoeff f (n + 1) = mahlerCoeff (fun x => f (x + 1)) n - mahlerCoeff f n`. -/
theorem mahlerCoeff_succ {p : ℕ} [Fact (Nat.Prime p)] (f : ℤ_[p] → ℤ_[p]) (n : ℕ) :
    mahlerCoeff f (n + 1) = mahlerCoeff (fun x => f (x + 1)) n - mahlerCoeff f n := by
  unfold mahlerCoeff
  rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero]
  have hmid :
      (∑ j ∈ Finset.range (n + 1),
          (-1 : ℤ_[p]) ^ (n + 1 - (j + 1)) * (Nat.choose (n + 1) (j + 1) : ℤ_[p]) * f ((j + 1 : ℕ) : ℤ_[p])) =
      (∑ j ∈ Finset.range (n + 1),
          (-1 : ℤ_[p]) ^ (n - j) * (Nat.choose n j : ℤ_[p]) * f ((j : ℤ_[p]) + 1)) +
      (∑ j ∈ Finset.range (n + 1),
          (-1 : ℤ_[p]) ^ (n - j) * (Nat.choose n (j + 1) : ℤ_[p]) * f ((j + 1 : ℕ) : ℤ_[p])) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.add_sub_add_right, Nat.choose_succ_succ, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    ring
  rw [hmid]
  have hshift :
      (∑ j ∈ Finset.range (n + 1),
          (-1 : ℤ_[p]) ^ (n - j) * (Nat.choose n (j + 1) : ℤ_[p]) * f ((j + 1 : ℕ) : ℤ_[p])) +
        (-1 : ℤ_[p]) ^ (n + 1) * f 0 =
      -(∑ j ∈ Finset.range (n + 1),
          (-1 : ℤ_[p]) ^ (n - j) * (Nat.choose n j : ℤ_[p]) * f (j : ℤ_[p])) := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero,
      mul_zero, zero_mul, add_zero]
    rw [Finset.sum_range_succ' (fun j => (-1 : ℤ_[p]) ^ (n - j) * (Nat.choose n j : ℤ_[p]) * f (j : ℤ_[p])) n]
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero,
      neg_add, ← Finset.sum_neg_distrib]
    have h0 : (-1 : ℤ_[p]) ^ (n + 1) * f 0 = -((-1 : ℤ_[p]) ^ n * f 0) := by
      rw [pow_succ]; ring
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j < n := Finset.mem_range.mp hj
    have hpow : (-1 : ℤ_[p]) ^ (n - j) = -((-1 : ℤ_[p]) ^ (n - (j + 1))) := by
      rw [show n - j = (n - (j + 1)) + 1 by omega, pow_succ]; ring
    rw [hpow]; ring
  linear_combination hshift

/-- Every globally affine map `x ↦ c₀ + c * x` on `ℤ_[p]` has ZERO Mahler coefficients for ALL `n ≥ 2`! -/
theorem mahlerCoeff_affine_eq_zero {p : ℕ} [Fact (Nat.Prime p)] (c₀ c : ℤ_[p]) :
    ∀ {n : ℕ}, 2 ≤ n → mahlerCoeff (fun x : ℤ_[p] => c₀ + c * x) n = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  clear hn
  induction m generalizing c₀ with
  | zero =>
    rw [mahlerCoeff_two]
    ring
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, mahlerCoeff_succ]
    have hshift : (fun x : ℤ_[p] => c₀ + c * (x + 1)) = fun x : ℤ_[p] => (c₀ + c) + c * x := by
      funext x; ring
    rw [hshift, ih (c₀ + c), ih c₀, sub_self]

/-- **Exact Finite Mahler Interpolation Identity (Pure Finite Sums)**:
for EVERY `f : ℤ_[p] → ℤ_[p]` and EVERY `m : ℕ`:
`f(m) = ∑_{n=0}^m C(m, n) * mahlerCoeff f n`! -/
theorem mahler_finite_interpolation {p : ℕ} [Fact (Nat.Prime p)] (f : ℤ_[p] → ℤ_[p]) (m : ℕ) :
    f (m : ℤ_[p]) =
      ∑ n ∈ Finset.range (m + 1), (Nat.choose m n : ℤ_[p]) * mahlerCoeff f n := by
  induction m generalizing f with
  | zero =>
    simp [mahlerCoeff_zero]
  | succ m ih =>
    have hrec := ih (fun x => f (x + 1))
    rw [Nat.cast_add, Nat.cast_one, hrec]
    have hrew : ∀ n : ℕ, mahlerCoeff (fun x => f (x + 1)) n =
        mahlerCoeff f (n + 1) + mahlerCoeff f n := fun n => by
      linear_combination -(mahlerCoeff_succ f n)
    simp_rw [hrew, mul_add]
    rw [Finset.sum_add_distrib]
    -- Recombine via Pascal's identity:
    rw [Finset.sum_range_succ' (fun n => (Nat.choose (m + 1) n : ℤ_[p]) * mahlerCoeff f n) (m + 1)]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
    have hsplit :
        (∑ n ∈ Finset.range (m + 1), (Nat.choose (m + 1) (n + 1) : ℤ_[p]) * mahlerCoeff f (n + 1)) =
        (∑ n ∈ Finset.range (m + 1), (Nat.choose m n : ℤ_[p]) * mahlerCoeff f (n + 1)) +
        (∑ n ∈ Finset.range (m + 1), (Nat.choose m (n + 1) : ℤ_[p]) * mahlerCoeff f (n + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]; ring
    rw [hsplit]
    have htail :
        (∑ n ∈ Finset.range (m + 1), (Nat.choose m (n + 1) : ℤ_[p]) * mahlerCoeff f (n + 1)) +
          mahlerCoeff f 0 =
        ∑ n ∈ Finset.range (m + 1), (Nat.choose m n : ℤ_[p]) * mahlerCoeff f n := by
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m), Nat.cast_zero,
        zero_mul, add_zero]
      rw [Finset.sum_range_succ' (fun n => (Nat.choose m n : ℤ_[p]) * mahlerCoeff f n) m]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
    linear_combination -htail

/-! ### Universal `1`-Lipschitz `2`-Adic Mahler Decay Theorem -/

private theorem norm_two_padicInt : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
  simpa using (PadicInt.norm_p (p := 2))

private theorem padicInt_norm_add_le_max (x y : ℤ_[2]) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [PadicInt.norm_def, PadicInt.norm_def, PadicInt.norm_def, PadicInt.coe_add]
  exact padic_norm_add_le_max_p (p := 2) (x : ℚ_[2]) (y : ℚ_[2])

private theorem padicInt_norm_sub_le_max (x y : ℤ_[2]) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [PadicInt.norm_def, PadicInt.norm_def, PadicInt.norm_def, PadicInt.coe_sub]
  exact padic_norm_sub_le_max_p (p := 2) (x : ℚ_[2]) (y : ℚ_[2])

private theorem padicInt_norm_sum_le {ι : Type*} (s : Finset ι) (g : ι → ℤ_[2])
    {B : ℝ} (hB : 0 ≤ B) (hg : ∀ i ∈ s, ‖g i‖ ≤ B) :
    ‖∑ i ∈ s, g i‖ ≤ B := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (padicInt_norm_add_le_max _ _).trans
      (max_le (hg a (Finset.mem_insert_self a s))
        (ih fun i hi => hg i (Finset.mem_insert_of_mem hi)))

private theorem padicInt_exists_term_ge_of_sum {ι : Type*} (s : Finset ι) (g : ι → ℤ_[2])
    {c : ℝ} (hc : 0 < c) (hsum : c ≤ ‖∑ i ∈ s, g i‖) :
    ∃ i ∈ s, c ≤ ‖g i‖ := by
  by_contra hall
  have hlt : ∀ i ∈ s, ‖g i‖ < c := fun i hi => by
    by_contra hge
    exact hall ⟨i, hi, le_of_not_gt hge⟩
  have hgen : ∀ t : Finset ι, (∀ i ∈ t, ‖g i‖ < c) → ‖∑ i ∈ t, g i‖ < c := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simpa using hc
    | insert a t ha ih =>
      intro ht
      rw [Finset.sum_insert ha]
      exact lt_of_le_of_lt (padicInt_norm_add_le_max _ _)
        (max_lt (ht a (Finset.mem_insert_self a t))
          (ih fun i hi => ht i (Finset.mem_insert_of_mem hi)))
  have hle : ‖∑ i ∈ s, g i‖ < c := hgen s hlt
  linarith only [hsum, hle]

private theorem padic_choose_two_pow_norm_mul_le (k j : ℕ) (hj1 : 1 ≤ j) :
    ‖(Nat.choose (2 ^ k) j : ℤ_[2])‖ * ‖(j : ℤ_[2])‖ ≤ (1 / 2 : ℝ) ^ k := by
  have hchoose : j * Nat.choose (2 ^ k) j = 2 ^ k * Nat.choose (2 ^ k - 1) (j - 1) := by
    have hk1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have h := Nat.add_one_mul_choose_eq (2 ^ k - 1) (j - 1)
    rw [Nat.sub_add_cancel hk1, Nat.sub_add_cancel hj1] at h
    rw [mul_comm, ← h, mul_comm]
  have hcast : (Nat.choose (2 ^ k) j : ℤ_[2]) * (j : ℤ_[2]) =
      (2 : ℤ_[2]) ^ k * (Nat.choose (2 ^ k - 1) (j - 1) : ℤ_[2]) := by
    have : ((j * Nat.choose (2 ^ k) j : ℕ) : ℤ_[2]) =
        ((2 ^ k * Nat.choose (2 ^ k - 1) (j - 1) : ℕ) : ℤ_[2]) := congrArg Nat.cast hchoose
    push_cast at this
    linear_combination this
  rw [← norm_mul, hcast, norm_mul, norm_pow, norm_two_padicInt, one_div]
  have hle1 : ‖(Nat.choose (2 ^ k - 1) (j - 1) : ℤ_[2])‖ ≤ 1 := PadicInt.norm_le_one _
  calc ((2 : ℝ)⁻¹) ^ k * ‖(Nat.choose (2 ^ k - 1) (j - 1) : ℤ_[2])‖
      ≤ ((2 : ℝ)⁻¹) ^ k * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
    _ = ((2 : ℝ)⁻¹) ^ k := mul_one _

/-- **Universal `1`-Lipschitz `2`-Adic Mahler Decay Theorem (`mahlerCoeff_norm_le_of_lipschitz`)**:
for EVERY `1`-Lipschitz map `f : ℤ_[2] → ℤ_[2]` (`∀ x y, ‖f x - f y‖ ≤ ‖x - y‖`) and EVERY `n ≥ 1`:
`‖mahlerCoeff f n‖ ≤ (1 / 2) ^ (Nat.log 2 n)` (equivalently `(2 : ℝ) ^ (Nat.log 2 n) * ‖mahlerCoeff f n‖ ≤ 1`)! -/
theorem mahlerCoeff_norm_le_of_lipschitz {f : ℤ_[2] → ℤ_[2]}
    (hlip : ∀ x y : ℤ_[2], ‖f x - f y‖ ≤ ‖x - y‖) {n : ℕ} (hn : 1 ≤ n) :
    ‖mahlerCoeff f n‖ ≤ (1 / 2 : ℝ) ^ (Nat.log 2 n) ∧
    (2 : ℝ) ^ (Nat.log 2 n) * ‖mahlerCoeff f n‖ ≤ 1 := by
  have hpow2 : ∀ (g : ℤ_[2] → ℤ_[2]), (∀ x y, ‖g x - g y‖ ≤ ‖x - y‖) →
      ∀ k : ℕ, ‖mahlerCoeff g (2 ^ k)‖ ≤ (1 / 2 : ℝ) ^ k := by
    intro g hglip k
    cases k with
    | zero =>
      rw [pow_zero, mahlerCoeff_one, pow_zero]
      have h := hglip 1 0
      simpa using h
    | succ k =>
      have halt : (∑ j ∈ Finset.range (2 ^ (k + 1) + 1),
          (-1 : ℤ_[2]) ^ (2 ^ (k + 1) - j) * (Nat.choose (2 ^ (k + 1)) j : ℤ_[2])) = 0 := by
        have hbin := add_pow (1 : ℤ_[2]) (-1 : ℤ_[2]) (2 ^ (k + 1))
        rw [add_neg_cancel, zero_pow (by positivity)] at hbin
        rw [hbin]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [one_pow, one_mul]
      have hrew : mahlerCoeff g (2 ^ (k + 1)) =
          ∑ j ∈ Finset.range (2 ^ (k + 1) + 1),
            (-1 : ℤ_[2]) ^ (2 ^ (k + 1) - j) * (Nat.choose (2 ^ (k + 1)) j : ℤ_[2]) *
              (g (j : ℤ_[2]) - g 0) := by
        unfold mahlerCoeff
        have hsub :
            (∑ j ∈ Finset.range (2 ^ (k + 1) + 1),
              (-1 : ℤ_[2]) ^ (2 ^ (k + 1) - j) * (Nat.choose (2 ^ (k + 1)) j : ℤ_[2]) *
                (g (j : ℤ_[2]) - g 0)) =
            (∑ j ∈ Finset.range (2 ^ (k + 1) + 1),
              (-1 : ℤ_[2]) ^ (2 ^ (k + 1) - j) * (Nat.choose (2 ^ (k + 1)) j : ℤ_[2]) * g (j : ℤ_[2])) -
            (∑ j ∈ Finset.range (2 ^ (k + 1) + 1),
              (-1 : ℤ_[2]) ^ (2 ^ (k + 1) - j) * (Nat.choose (2 ^ (k + 1)) j : ℤ_[2])) * g 0 := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_; ring
        rw [hsub, halt, zero_mul, sub_zero]
      rw [hrew]
      refine padicInt_norm_sum_le _ _ (by positivity) fun j _ => ?_
      by_cases hj0 : j = 0
      · subst hj0; simp
      · rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        have hgl := hglip (j : ℤ_[2]) 0
        rw [sub_zero] at hgl
        calc ‖(Nat.choose (2 ^ (k + 1)) j : ℤ_[2])‖ * ‖g (j : ℤ_[2]) - g 0‖
            ≤ ‖(Nat.choose (2 ^ (k + 1)) j : ℤ_[2])‖ * ‖(j : ℤ_[2])‖ :=
              mul_le_mul_of_nonneg_left hgl (norm_nonneg _)
          _ ≤ (1 / 2 : ℝ) ^ (k + 1) :=
              padic_choose_two_pow_norm_mul_le (k + 1) j (Nat.pos_of_ne_zero hj0)
  have hshift : ∀ (r k : ℕ) (g : ℤ_[2] → ℤ_[2]), (∀ x y, ‖g x - g y‖ ≤ ‖x - y‖) →
      ‖mahlerCoeff g (2 ^ k + r)‖ ≤ (1 / 2 : ℝ) ^ k := by
    intro r
    induction r with
    | zero => intro k g hgl; simpa using hpow2 g hgl k
    | succ r ih =>
      intro k g hgl
      rw [show 2 ^ k + (r + 1) = (2 ^ k + r) + 1 by omega, mahlerCoeff_succ]
      have hgl1 : ∀ x y : ℤ_[2], ‖g (x + 1) - g (y + 1)‖ ≤ ‖x - y‖ := fun x y => by
        have := hgl (x + 1) (y + 1)
        simpa only [add_sub_add_right_eq_sub] using this
      exact (padicInt_norm_sub_le_max _ _).trans (max_le (ih k _ hgl1) (ih k g hgl))
  have hle_n : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hbound : ‖mahlerCoeff f n‖ ≤ (1 / 2 : ℝ) ^ (Nat.log 2 n) := by
    have := hshift (n - 2 ^ Nat.log 2 n) (Nat.log 2 n) f hlip
    rwa [Nat.add_sub_cancel' hle_n] at this
  refine ⟨hbound, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hbound (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n))
  have hcancel : (2 : ℝ) ^ (Nat.log 2 n) * (1 / 2 : ℝ) ^ (Nat.log 2 n) = 1 := by
    rw [← mul_pow]; norm_num
  rwa [hcancel] at hmul

/-! ### Exact Collatz Mahler Coefficients (`n = 0, 1, 2, 3, 4, 6, 8, 12, 16`) -/

private def reachesOneWithin : ℕ → ℕ → Bool
  | 0, n => decide (n ≤ 1)
  | fuel + 1, n => decide (n ≤ 1) || reachesOneWithin fuel (compStep n)

private def phi3Eval : ℕ → ℕ → ℤ
  | 0, n => if n = 1 then -1 else 0
  | _ + 1, 0 => 0
  | _ + 1, 1 => -1
  | fuel + 1, n =>
      if n % 2 = 0 then 2 * phi3Eval fuel (n / 2)
      else 3 + 2 * phi3Eval fuel ((3 * n + 1) / 2)

private theorem three_mul_Phi_eq_phi3Eval (fuel n : ℕ) (h : reachesOneWithin fuel n = true) :
    3 * Phi (n : ℤ_[2]) = (phi3Eval fuel n : ℤ_[2]) := by
  induction fuel generalizing n with
  | zero =>
    have hle : n ≤ 1 := of_decide_eq_true h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl
    · simp [phi3Eval, collatz_Phi_two_direction_gap.1]
    · simp [phi3Eval, three_mul_Phi_one]
  | succ fuel ih =>
    match n with
    | 0 => simp [phi3Eval, collatz_Phi_two_direction_gap.1]
    | 1 => simp [phi3Eval, three_mul_Phi_one]
    | m + 2 =>
      have hgt : ¬ (m + 2 ≤ 1) := by omega
      have hrec : reachesOneWithin fuel (compStep (m + 2)) = true := by
        simpa [reachesOneWithin, hgt] using h
      have hih := ih (compStep (m + 2)) hrec
      by_cases hev : (m + 2) % 2 = 0
      · have h2dvd : (2 : ℤ_[2]) ∣ ((m + 2 : ℕ) : ℤ_[2]) := (two_dvd_natCast_iff _).mpr hev
        have hstep_eq : compStep (m + 2) = (m + 2) / 2 := by unfold compStep; simp [hev]
        have hcomp_eq : compStep2 ((m + 2 : ℕ) : ℤ_[2]) = (((m + 2) / 2 : ℕ) : ℤ_[2]) := by
          rw [compStep2_natCast, hstep_eq]
        have hPhi_eq : Phi ((m + 2 : ℕ) : ℤ_[2]) = 2 * Phi (((m + 2) / 2 : ℕ) : ℤ_[2]) := by
          rw [← affPhi_three_one_eq_Phi, affPhi_step_even (by decide) (by decide) h2dvd,
            affStep2_three_one_eq_compStep2, hcomp_eq]
        rw [hstep_eq] at hih
        simp only [phi3Eval, hev, ↓reduceIte, Int.cast_mul, Int.cast_ofNat]
        rw [hPhi_eq]
        linear_combination 2 * hih
      · have h2ndvd : ¬ (2 : ℤ_[2]) ∣ ((m + 2 : ℕ) : ℤ_[2]) := by
          rw [two_dvd_natCast_iff]; exact hev
        have hstep_eq : compStep (m + 2) = (3 * (m + 2) + 1) / 2 := by
          unfold compStep; simp only [hev, ↓reduceIte]
        have hcomp_eq : compStep2 ((m + 2 : ℕ) : ℤ_[2]) = (((3 * (m + 2) + 1) / 2 : ℕ) : ℤ_[2]) := by
          rw [compStep2_natCast, hstep_eq]
        have hPhi_eq : Phi ((m + 2 : ℕ) : ℤ_[2]) = 1 + 2 * Phi (((3 * (m + 2) + 1) / 2 : ℕ) : ℤ_[2]) := by
          rw [← affPhi_three_one_eq_Phi, affPhi_step_odd (by decide) (by decide) h2ndvd,
            affStep2_three_one_eq_compStep2, hcomp_eq]
        rw [hstep_eq] at hih
        simp only [phi3Eval, hev, ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
        rw [hPhi_eq]
        linear_combination 2 * hih

private def mahlerPhi3Eval (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - j) * (Nat.choose n j : ℤ) * phi3Eval 14 j

private theorem three_mul_mahlerCoeff_Phi_eq {n : ℕ} (hn : n ≤ 16) :
    3 * mahlerCoeff Phi n = (mahlerPhi3Eval n : ℤ_[2]) := by
  have hall : ∀ j ≤ 16, reachesOneWithin 14 j = true := by decide
  unfold mahlerCoeff mahlerPhi3Eval
  rw [Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj16 : j ≤ 16 := by have := Finset.mem_range.mp hj; omega
  have h3 := three_mul_Phi_eq_phi3Eval 14 j (hall j hj16)
  push_cast
  linear_combination ((-1 : ℤ_[2]) ^ (n - j) * (Nat.choose n j : ℤ_[2])) * h3

private theorem norm_mahlerCoeff_Phi_of_exact {n k : ℕ} {val : ℤ}
    (hval : 3 * mahlerCoeff Phi n = (val : ℤ_[2]))
    (hdvd : 2 ^ k ∣ val.natAbs) (hndvd : ¬ 2 ^ (k + 1) ∣ val.natAbs) :
    ‖mahlerCoeff Phi n‖ = (1 / 2 : ℝ) ^ k := by
  have h3norm : ‖(3 : ℤ_[2])‖ = 1 :=
    (PadicInt.isUnit_iff).mp (isUnit_intCast_of_coprime_p (p := 2) (by decide))
  have hnorm_eq : ‖mahlerCoeff Phi n‖ = ‖(val : ℤ_[2])‖ := by
    rw [← hval, norm_mul, h3norm, one_mul]
  rw [hnorm_eq]
  exact norm_eq_half_pow_of_exact_dvd ((two_pow_dvd_intCast_iff k val).mpr hdvd)
    (mt (two_pow_dvd_intCast_iff (k + 1) val).mp hndvd)

/-- **Exact Collatz Mahler Coefficients & Valuations (`n = 0, 1, 2, 3, 4, 6, 8, 12, 16`)**:
- `c_0(Φ) = 0`, `c_1(Φ) = -1/3`, **`c_2(Φ) = 0` IDENTICALLY**!
- Exact `2`-adic norms matching Report BE `[BE2]`:
  `v_2(c_3) = 2, v_2(c_4) = 4, v_2(c_6) = 3, v_2(c_8) = 5, v_2(c_{12}) = 4, v_2(c_{16}) = 6`! -/
theorem collatz_Phi_mahler_exact_values :
    mahlerCoeff Phi 0 = 0 ∧
    3 * mahlerCoeff Phi 1 = -1 ∧
    mahlerCoeff Phi 2 = 0 ∧
    (3 * mahlerCoeff Phi 3 = -20 ∧ ‖mahlerCoeff Phi 3‖ = (1 / 2 : ℝ) ^ 2) ∧
    (3 * mahlerCoeff Phi 4 = 80 ∧ ‖mahlerCoeff Phi 4‖ = (1 / 2 : ℝ) ^ 4) ∧
    (3 * mahlerCoeff Phi 6 = 408 ∧ ‖mahlerCoeff Phi 6‖ = (1 / 2 : ℝ) ^ 3) ∧
    (3 * mahlerCoeff Phi 8 = 13152 ∧ ‖mahlerCoeff Phi 8‖ = (1 / 2 : ℝ) ^ 5) ∧
    (3 * mahlerCoeff Phi 12 = 2640752 ∧ ‖mahlerCoeff Phi 12‖ = (1 / 2 : ℝ) ^ 4) ∧
    (3 * mahlerCoeff Phi 16 = 93631168 ∧ ‖mahlerCoeff Phi 16‖ = (1 / 2 : ℝ) ^ 6) := by
  have h3ne : (3 : ℤ_[2]) ≠ 0 :=
    (isUnit_intCast_of_coprime_p (p := 2) (by decide : Nat.Coprime (3 : ℤ).natAbs 2)).ne_zero
  have hc0 : mahlerCoeff Phi 0 = 0 := by rw [mahlerCoeff_zero]; exact collatz_Phi_two_direction_gap.1
  have hc1 : 3 * mahlerCoeff Phi 1 = -1 := by
    have h := three_mul_mahlerCoeff_Phi_eq (n := 1) (by decide)
    have hv : mahlerPhi3Eval 1 = -1 := by decide
    rw [hv] at h; simpa using h
  have hc2 : mahlerCoeff Phi 2 = 0 := by
    apply mul_left_cancel₀ h3ne
    rw [mul_zero, three_mul_mahlerCoeff_Phi_eq (n := 2) (by decide)]
    have hv : mahlerPhi3Eval 2 = 0 := by decide
    rw [hv]; simp
  have hc3 : 3 * mahlerCoeff Phi 3 = -20 := by
    have h := three_mul_mahlerCoeff_Phi_eq (n := 3) (by decide)
    have hv : mahlerPhi3Eval 3 = -20 := by decide
    rw [hv] at h; simpa using h
  have hc4 : 3 * mahlerCoeff Phi 4 = 80 := by
    have h := three_mul_mahlerCoeff_Phi_eq (n := 4) (by decide)
    have hv : mahlerPhi3Eval 4 = 80 := by decide
    rw [hv] at h; simpa using h
  have hc6 : 3 * mahlerCoeff Phi 6 = 408 := by
    have h := three_mul_mahlerCoeff_Phi_eq (n := 6) (by decide)
    have hv : mahlerPhi3Eval 6 = 408 := by decide
    rw [hv] at h; simpa using h
  have hc8 : 3 * mahlerCoeff Phi 8 = 13152 := by
    have h := three_mul_mahlerCoeff_Phi_eq (n := 8) (by decide)
    have hv : mahlerPhi3Eval 8 = 13152 := by decide
    rw [hv] at h; simpa using h
  have hc12 : 3 * mahlerCoeff Phi 12 = 2640752 := by
    have h := three_mul_mahlerCoeff_Phi_eq (n := 12) (by decide)
    have hv : mahlerPhi3Eval 12 = 2640752 := by decide
    rw [hv] at h; simpa using h
  have hc16 : 3 * mahlerCoeff Phi 16 = 93631168 := by
    have h := three_mul_mahlerCoeff_Phi_eq (n := 16) (by decide)
    have hv : mahlerPhi3Eval 16 = 93631168 := by decide
    rw [hv] at h; simpa using h
  refine ⟨hc0, hc1, hc2,
    ⟨hc3, norm_mahlerCoeff_Phi_of_exact (val := -20) (by simpa using hc3) (by decide) (by decide)⟩,
    ⟨hc4, norm_mahlerCoeff_Phi_of_exact (val := 80) (by simpa using hc4) (by decide) (by decide)⟩,
    ⟨hc6, norm_mahlerCoeff_Phi_of_exact (val := 408) (by simpa using hc6) (by decide) (by decide)⟩,
    ⟨hc8, norm_mahlerCoeff_Phi_of_exact (val := 13152) (by simpa using hc8) (by decide) (by decide)⟩,
    ⟨hc12, norm_mahlerCoeff_Phi_of_exact (val := 2640752) (by simpa using hc12) (by decide) (by decide)⟩,
    ⟨hc16, norm_mahlerCoeff_Phi_of_exact (val := 93631168) (by simpa using hc16) (by decide) (by decide)⟩⟩

/-! ### Dyadic 3rd Difference & Unconditional Infinite-Sequence Schikhof Violation -/

/-- `k`-th dyadic third difference `S_k(f) = f(3 * 2^k) - 3 f(2 * 2^k) + 3 f(2^k) - f(0)`. -/
noncomputable def dyadicDiff3 (f : ℤ_[2] → ℤ_[2]) (k : ℕ) : ℤ_[2] :=
  f ((3 * 2 ^ k : ℕ) : ℤ_[2]) - 3 * f ((2 * 2 ^ k : ℕ) : ℤ_[2]) +
    3 * f ((2 ^ k : ℕ) : ℤ_[2]) - f 0

/-- Exact norm of the `k`-th dyadic third difference of Collatz `Phi`:
`‖dyadicDiff3 Phi k‖ = (1 / 2)^(k + 2)` (so `2^k * ‖dyadicDiff3 Phi k‖ = 1 / 4` for ALL `k`!)! -/
theorem dyadicDiff3_Phi_norm (k : ℕ) :
    dyadicDiff3 Phi k = (2 : ℤ_[2]) ^ k * mahlerCoeff Phi 3 ∧
    ‖dyadicDiff3 Phi k‖ = (1 / 2 : ℝ) ^ (k + 2) := by
  have heq : dyadicDiff3 Phi k = (2 : ℤ_[2]) ^ k * mahlerCoeff Phi 3 := by
    unfold dyadicDiff3 mahlerCoeff
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h3 : Phi ((3 * 2 ^ k : ℕ) : ℤ_[2]) = (2 : ℤ_[2]) ^ k * Phi 3 := by
      have : ((3 * 2 ^ k : ℕ) : ℤ_[2]) = (2 : ℤ_[2]) ^ k * 3 := by push_cast; ring
      rw [this, Phi_two_pow_mul]
    have h2 : Phi ((2 * 2 ^ k : ℕ) : ℤ_[2]) = (2 : ℤ_[2]) ^ k * Phi 2 := by
      have : ((2 * 2 ^ k : ℕ) : ℤ_[2]) = (2 : ℤ_[2]) ^ k * 2 := by push_cast; ring
      rw [this, Phi_two_pow_mul]
    have h1 : Phi ((2 ^ k : ℕ) : ℤ_[2]) = (2 : ℤ_[2]) ^ k * Phi 1 := by
      have : ((2 ^ k : ℕ) : ℤ_[2]) = (2 : ℤ_[2]) ^ k * 1 := by push_cast; ring
      rw [this, Phi_two_pow_mul]
    rw [h3, h2, h1]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, collatz_Phi_two_direction_gap.1]
    norm_num
    ring
  refine ⟨heq, ?_⟩
  rw [heq, norm_mul, norm_pow, norm_two_padicInt, collatz_Phi_mahler_exact_values.2.2.2.1.2,
    one_div, ← pow_add]

/-- **Differentiability-at-`0` Necessity on Dyadic 3rd Differences**:
if `HasPadicDerivAt f L 0`, then `(2 : ℝ)^k * ‖dyadicDiff3 f k‖ → 0` as `k → ∞`! -/
theorem dyadicDiff3_tendsto_zero_of_hasPadicDerivAt_zero {f : ℤ_[2] → ℤ_[2]} {L : ℚ_[2]}
    (hL : HasPadicDerivAt f L 0) :
    Filter.Tendsto (fun k : ℕ => (2 : ℝ) ^ k * ‖dyadicDiff3 f k‖) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases hL (ε / 7) (by linarith only [hε]) with ⟨δ, hδ, hbound⟩
  have htend : Filter.Tendsto (fun k : ℕ => ((1 / 2 : ℝ) ^ k)) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [Metric.tendsto_atTop] at htend
  rcases htend δ hδ with ⟨N, hN⟩
  refine ⟨N, fun k hk => ?_⟩
  have h2k_lt : (1 / 2 : ℝ) ^ k < δ := by
    have := hN k hk
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
  have h1_norm : ‖((2 ^ k : ℕ) : ℤ_[2])‖ < δ := by
    rw [Nat.cast_pow, Nat.cast_ofNat, norm_pow, norm_two_padicInt, ← one_div]; exact h2k_lt
  have h2_norm : ‖((2 * 2 ^ k : ℕ) : ℤ_[2])‖ < δ := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, norm_mul, norm_pow, norm_two_padicInt]
    have hle : (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ k ≤ ((2 : ℝ)⁻¹) ^ k :=
      mul_le_of_le_one_left (by positivity) (by norm_num)
    rw [one_div] at h2k_lt
    exact lt_of_le_of_lt hle h2k_lt
  have h3_norm : ‖((3 * 2 ^ k : ℕ) : ℤ_[2])‖ < δ := by
    have h3u : ‖(3 : ℤ_[2])‖ = 1 :=
      (PadicInt.isUnit_iff).mp (isUnit_intCast_of_coprime_p (p := 2) (by decide))
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [norm_mul, h3u, one_mul, norm_pow, norm_two_padicInt, ← one_div]
    exact h2k_lt
  have h1_ne : ((2 ^ k : ℕ) : ℤ_[2]) ≠ 0 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]; exact pow_ne_zero k two_ne_zero_padic
  have h2_ne : ((2 * 2 ^ k : ℕ) : ℤ_[2]) ≠ 0 := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_ne_zero two_ne_zero_padic (pow_ne_zero k two_ne_zero_padic)
  have h3_ne : ((3 * 2 ^ k : ℕ) : ℤ_[2]) ≠ 0 := by
    have h30 : (3 : ℤ_[2]) ≠ 0 := (isUnit_intCast_of_coprime_p (p := 2) (by decide)).ne_zero
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_ne_zero h30 (pow_ne_zero k two_ne_zero_padic)
  have hb1 := hbound _ h1_ne h1_norm
  have hb2 := hbound _ h2_ne h2_norm
  have hb3 := hbound _ h3_ne h3_norm
  simp only [zero_add] at hb1 hb2 hb3
  have h2k_q_ne : (2 : ℚ_[2]) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have h2_q_ne : (2 : ℚ_[2]) ≠ 0 := by norm_num
  have h3_q_ne : (3 : ℚ_[2]) ≠ 0 := by norm_num
  have hcomb : ((dyadicDiff3 f k : ℤ_[2]) : ℚ_[2]) / (2 : ℚ_[2]) ^ k =
      3 * (((f ((3 * 2 ^ k : ℕ) : ℤ_[2]) - f 0 : ℤ_[2]) : ℚ_[2]) / (((3 * 2 ^ k : ℕ) : ℤ_[2]) : ℚ_[2]) - L) -
      6 * (((f ((2 * 2 ^ k : ℕ) : ℤ_[2]) - f 0 : ℤ_[2]) : ℚ_[2]) / (((2 * 2 ^ k : ℕ) : ℤ_[2]) : ℚ_[2]) - L) +
      3 * (((f ((2 ^ k : ℕ) : ℤ_[2]) - f 0 : ℤ_[2]) : ℚ_[2]) / (((2 ^ k : ℕ) : ℤ_[2]) : ℚ_[2]) - L) := by
    have hc1 : (((2 ^ k : ℕ) : ℤ_[2]) : ℚ_[2]) = (2 : ℚ_[2]) ^ k := by norm_cast
    have hc2 : (((2 * 2 ^ k : ℕ) : ℤ_[2]) : ℚ_[2]) = 2 * (2 : ℚ_[2]) ^ k := by norm_cast
    have hc3 : (((3 * 2 ^ k : ℕ) : ℤ_[2]) : ℚ_[2]) = 3 * (2 : ℚ_[2]) ^ k := by norm_cast
    have h3c : ((3 : ℤ_[2]) : ℚ_[2]) = 3 := by norm_cast
    rw [hc1, hc2, hc3]
    unfold dyadicDiff3
    simp only [PadicInt.coe_sub, PadicInt.coe_add, PadicInt.coe_mul, h3c]
    field_simp [h2k_q_ne, h2_q_ne, h3_q_ne]
    ring
  have hnorm_div : (2 : ℝ) ^ k * ‖dyadicDiff3 f k‖ =
      ‖((dyadicDiff3 f k : ℤ_[2]) : ℚ_[2]) / (2 : ℚ_[2]) ^ k‖ := by
    rw [norm_div, ← PadicInt.norm_def, norm_pow]
    have h2q : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by
      have : (2 : ℚ_[2]) = ((2 : ℤ_[2]) : ℚ_[2]) := rfl
      rw [this, ← PadicInt.norm_def, norm_two_padicInt]
    rw [h2q, inv_pow, div_inv_eq_mul, mul_comm]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), hnorm_div, hcomb]
  have h3n : ‖(3 : ℚ_[2])‖ = 1 := by
    have : (3 : ℚ_[2]) = ((3 : ℤ_[2]) : ℚ_[2]) := rfl
    rw [this, ← PadicInt.norm_def]
    exact (PadicInt.isUnit_iff).mp (isUnit_intCast_of_coprime_p (p := 2) (by decide))
  have h6n : ‖(6 : ℚ_[2])‖ ≤ 1 := by
    have : (6 : ℚ_[2]) = ((6 : ℤ_[2]) : ℚ_[2]) := rfl
    rw [this, ← PadicInt.norm_def]
    exact PadicInt.norm_le_one 6
  calc ‖3 * (((f ((3 * 2 ^ k : ℕ) : ℤ_[2]) - f 0 : ℤ_[2]) : ℚ_[2]) / (((3 * 2 ^ k : ℕ) : ℤ_[2]) : ℚ_[2]) - L) -
        6 * (((f ((2 * 2 ^ k : ℕ) : ℤ_[2]) - f 0 : ℤ_[2]) : ℚ_[2]) / (((2 * 2 ^ k : ℕ) : ℤ_[2]) : ℚ_[2]) - L) +
        3 * (((f ((2 ^ k : ℕ) : ℤ_[2]) - f 0 : ℤ_[2]) : ℚ_[2]) / (((2 ^ k : ℕ) : ℤ_[2]) : ℚ_[2]) - L)‖
      ≤ ‖3 * (((f ((3 * 2 ^ k : ℕ) : ℤ_[2]) - f 0 : ℤ_[2]) : ℚ_[2]) / (((3 * 2 ^ k : ℕ) : ℤ_[2]) : ℚ_[2]) - L) -
          6 * (((f ((2 * 2 ^ k : ℕ) : ℤ_[2]) - f 0 : ℤ_[2]) : ℚ_[2]) / (((2 * 2 ^ k : ℕ) : ℤ_[2]) : ℚ_[2]) - L)‖ +
        ‖3 * (((f ((2 ^ k : ℕ) : ℤ_[2]) - f 0 : ℤ_[2]) : ℚ_[2]) / (((2 ^ k : ℕ) : ℤ_[2]) : ℚ_[2]) - L)‖ :=
        norm_add_le _ _
    _ ≤ (‖3 * (((f ((3 * 2 ^ k : ℕ) : ℤ_[2]) - f 0 : ℤ_[2]) : ℚ_[2]) / (((3 * 2 ^ k : ℕ) : ℤ_[2]) : ℚ_[2]) - L)‖ +
          ‖6 * (((f ((2 * 2 ^ k : ℕ) : ℤ_[2]) - f 0 : ℤ_[2]) : ℚ_[2]) / (((2 * 2 ^ k : ℕ) : ℤ_[2]) : ℚ_[2]) - L)‖) +
        ‖3 * (((f ((2 ^ k : ℕ) : ℤ_[2]) - f 0 : ℤ_[2]) : ℚ_[2]) / (((2 ^ k : ℕ) : ℤ_[2]) : ℚ_[2]) - L)‖ := by
        linarith only [norm_sub_le
          (3 * (((f ((3 * 2 ^ k : ℕ) : ℤ_[2]) - f 0 : ℤ_[2]) : ℚ_[2]) / (((3 * 2 ^ k : ℕ) : ℤ_[2]) : ℚ_[2]) - L))
          (6 * (((f ((2 * 2 ^ k : ℕ) : ℤ_[2]) - f 0 : ℤ_[2]) : ℚ_[2]) / (((2 * 2 ^ k : ℕ) : ℤ_[2]) : ℚ_[2]) - L))]
    _ < ε := by
        rw [norm_mul, norm_mul, norm_mul, h3n, one_mul, one_mul]
        have hmid : ‖(6 : ℚ_[2])‖ *
            ‖((f ((2 * 2 ^ k : ℕ) : ℤ_[2]) - f 0 : ℤ_[2]) : ℚ_[2]) / (((2 * 2 ^ k : ℕ) : ℤ_[2]) : ℚ_[2]) - L‖ ≤
            ‖((f ((2 * 2 ^ k : ℕ) : ℤ_[2]) - f 0 : ℤ_[2]) : ℚ_[2]) / (((2 * 2 ^ k : ℕ) : ℤ_[2]) : ℚ_[2]) - L‖ :=
          mul_le_of_le_one_left (norm_nonneg _) h6n
        linarith only [hb1, hb2, hb3, hmid, hε]

private def alpha3 (k n : ℕ) : ℤ :=
  (Nat.choose (3 * 2 ^ k) n : ℤ) - 3 * (Nat.choose (2 * 2 ^ k) n : ℤ) +
    3 * (Nat.choose (2 ^ k) n : ℤ) - (Nat.choose 0 n : ℤ)

private theorem alpha3_eq_poly_coeff (k n : ℕ) :
    alpha3 k n = (((1 + Polynomial.X : Polynomial ℤ) ^ (2 ^ k) - 1) ^ 3).coeff n := by
  have hexp : ((1 + Polynomial.X : Polynomial ℤ) ^ (2 ^ k) - 1) ^ 3 =
      (1 + Polynomial.X) ^ (3 * 2 ^ k) - 3 * (1 + Polynomial.X) ^ (2 * 2 ^ k) +
        3 * (1 + Polynomial.X) ^ (2 ^ k) - 1 := by
    have h3 : (1 + Polynomial.X : Polynomial ℤ) ^ (3 * 2 ^ k) =
        ((1 + Polynomial.X : Polynomial ℤ) ^ (2 ^ k)) ^ 3 := by
      rw [← pow_mul, mul_comm]
    have h2 : (1 + Polynomial.X : Polynomial ℤ) ^ (2 * 2 ^ k) =
        ((1 + Polynomial.X : Polynomial ℤ) ^ (2 ^ k)) ^ 2 := by
      rw [← pow_mul, mul_comm]
    rw [h3, h2]; ring
  have hbin_coeff : ∀ M m : ℕ, ((1 + Polynomial.X : Polynomial ℤ) ^ M).coeff m = (Nat.choose M m : ℤ) := by
    intro M m
    rw [add_pow]
    have hsum : (∑ j ∈ Finset.range (M + 1),
        (1 : Polynomial ℤ) ^ j * Polynomial.X ^ (M - j) * (Nat.choose M j : Polynomial ℤ)).coeff m =
        ∑ j ∈ Finset.range (M + 1),
          ((1 : Polynomial ℤ) ^ j * Polynomial.X ^ (M - j) * (Nat.choose M j : Polynomial ℤ)).coeff m :=
      map_sum (Polynomial.lcoeff ℤ m) _ _
    rw [hsum]
    by_cases hm : m ≤ M
    · rw [Finset.sum_eq_single (M - m)]
      · rw [one_pow, one_mul, show M - (M - m) = m by omega, mul_comm,
          ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        simp [Nat.choose_symm hm]
      · intro j hj hne
        have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [one_pow, one_mul, mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow]
        have hne' : m ≠ M - j := by omega
        simp [hne']
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      apply Finset.sum_eq_zero
      intro j hj
      have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [one_pow, one_mul, mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      have hne' : m ≠ M - j := by omega
      simp [hne']
  rw [hexp]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add,
    show (3 : Polynomial ℤ) = Polynomial.C 3 from rfl, Polynomial.coeff_C_mul,
    hbin_coeff, Polynomial.coeff_one]
  unfold alpha3
  cases n <;> simp

private theorem dyadicDiff3_eq_sum_mahler (f : ℤ_[2] → ℤ_[2]) (k : ℕ) :
    dyadicDiff3 f k =
      ∑ n ∈ Finset.Icc 3 (3 * 2 ^ k), (alpha3 k n : ℤ_[2]) * mahlerCoeff f n := by
  have h1 := mahler_finite_interpolation f (3 * 2 ^ k)
  have h2 := mahler_finite_interpolation f (2 * 2 ^ k)
  have h3 := mahler_finite_interpolation f (2 ^ k)
  have h0 : f 0 = ∑ n ∈ Finset.range (0 + 1), (Nat.choose 0 n : ℤ_[2]) * mahlerCoeff f n := by
    simpa only [Nat.cast_zero] using mahler_finite_interpolation f 0
  have hext : ∀ M : ℕ, M ≤ 3 * 2 ^ k →
      (∑ n ∈ Finset.range (M + 1), (Nat.choose M n : ℤ_[2]) * mahlerCoeff f n) =
      ∑ n ∈ Finset.range (3 * 2 ^ k + 1), (Nat.choose M n : ℤ_[2]) * mahlerCoeff f n := by
    intro M hM
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hnot => ?_
    have hlt : M < n := by simp only [Finset.mem_range] at hnot; omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
  have hpow_ge : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  rw [dyadicDiff3, h1, h2, h3, h0, hext (2 * 2 ^ k) (by omega), hext (2 ^ k) (by omega),
    hext 0 (by omega)]
  have hcomb :
      (∑ n ∈ Finset.range (3 * 2 ^ k + 1), (Nat.choose (3 * 2 ^ k) n : ℤ_[2]) * mahlerCoeff f n) -
      3 * (∑ n ∈ Finset.range (3 * 2 ^ k + 1), (Nat.choose (2 * 2 ^ k) n : ℤ_[2]) * mahlerCoeff f n) +
      3 * (∑ n ∈ Finset.range (3 * 2 ^ k + 1), (Nat.choose (2 ^ k) n : ℤ_[2]) * mahlerCoeff f n) -
      (∑ n ∈ Finset.range (3 * 2 ^ k + 1), (Nat.choose 0 n : ℤ_[2]) * mahlerCoeff f n) =
      ∑ n ∈ Finset.range (3 * 2 ^ k + 1), (alpha3 k n : ℤ_[2]) * mahlerCoeff f n := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold alpha3; push_cast; ring
  rw [hcomb]
  have hzero_lt3 : ∀ n < 3, alpha3 k n = 0 := by
    intro n hn
    rw [alpha3_eq_poly_coeff]
    set Q : Polynomial ℤ := (1 + Polynomial.X : Polynomial ℤ) ^ (2 ^ k) - 1
    have hQ0 : Q.coeff 0 = 0 := by
      dsimp only [Q]
      rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_zero_eq_eval_zero,
        Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
      simp
    have hQ3 : (Q ^ 3).coeff n = 0 := by
      rw [pow_three, Polynomial.coeff_mul]
      apply Finset.sum_eq_zero
      intro ab hab
      have hsum_ab : ab.1 + ab.2 = n := Finset.mem_antidiagonal.mp hab
      rw [Polynomial.coeff_mul, Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro cd hcd
      have hsum_cd : cd.1 + cd.2 = ab.2 := Finset.mem_antidiagonal.mp hcd
      have hzero_one : ab.1 = 0 ∨ cd.1 = 0 ∨ cd.2 = 0 := by omega
      rcases hzero_one with h | h | h <;> simp [h, hQ0]
    exact hQ3
  symm
  refine Finset.sum_subset (fun n hn => ?_) fun n hn hnot => ?_
  · simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢; omega
  · simp only [Finset.mem_range, Finset.mem_Icc] at hn hnot
    have hlt3 : n < 3 := by omega
    rw [hzero_lt3 n hlt3, Int.cast_zero, zero_mul]

private theorem alpha3_norm_bounds (k n : ℕ) (hn3 : 3 ≤ n) :
    ‖(alpha3 k n : ℤ_[2])‖ ≤ (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ (Nat.log 2 n) ∧
    ‖(alpha3 k n : ℤ_[2])‖ ≤ ((1 / 2 : ℝ) ^ k * (n : ℝ)) ^ 3 := by
  set Q : Polynomial ℤ := (1 + Polynomial.X : Polynomial ℤ) ^ (2 ^ k) - 1
  have hQ0 : Q.coeff 0 = 0 := by
    dsimp only [Q]
    rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
    simp
  have hQ_coeff : ∀ j : ℕ, 1 ≤ j → Q.coeff j = (Nat.choose (2 ^ k) j : ℤ) := by
    intro j hj
    dsimp only [Q]
    rw [Polynomial.coeff_sub, Polynomial.coeff_one]
    simp only [show ¬ (j = 0) by omega, ↓reduceIte, sub_zero]
    rw [add_pow]
    have hsum : (∑ i ∈ Finset.range (2 ^ k + 1),
        (1 : Polynomial ℤ) ^ i * Polynomial.X ^ (2 ^ k - i) * (Nat.choose (2 ^ k) i : Polynomial ℤ)).coeff j =
        ∑ i ∈ Finset.range (2 ^ k + 1),
          ((1 : Polynomial ℤ) ^ i * Polynomial.X ^ (2 ^ k - i) * (Nat.choose (2 ^ k) i : Polynomial ℤ)).coeff j :=
      map_sum (Polynomial.lcoeff ℤ j) _ _
    rw [hsum]
    by_cases hjk : j ≤ 2 ^ k
    · rw [Finset.sum_eq_single (2 ^ k - j)]
      · rw [one_pow, one_mul, show 2 ^ k - (2 ^ k - j) = j by omega, mul_comm,
          ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        simp [Nat.choose_symm hjk]
      · intro i hi hne
        have hiM : i ≤ 2 ^ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [one_pow, one_mul, mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow]
        simp [show j ≠ 2 ^ k - i by omega]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      apply Finset.sum_eq_zero
      intro i hi
      have hiM : i ≤ 2 ^ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [one_pow, one_mul, mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      simp [show j ≠ 2 ^ k - i by omega]
  have hQ_norm_log : ∀ j : ℕ, j ≤ n →
      ‖(Q.coeff j : ℤ_[2])‖ ≤ (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ (Nat.log 2 n) := by
    intro j hjn
    by_cases hj0 : j = 0
    · subst hj0; rw [hQ0, Int.cast_zero, norm_zero]; positivity
    · rw [hQ_coeff j (Nat.pos_of_ne_zero hj0), Int.cast_natCast]
      by_cases hjk : j ≤ 2 ^ k
      · have hprod := padic_choose_two_pow_norm_mul_le k j (Nat.pos_of_ne_zero hj0)
        have hj_norm : ‖(j : ℤ_[2])‖ = (2 : ℝ) ^ (-(multiplicity 2 j : ℤ)) := by
          have hmult_dvd : 2 ^ multiplicity 2 j ∣ j := (multiplicity_dvd_iff_le hj0).mpr le_rfl
          have hmult_ndvd : ¬ 2 ^ (multiplicity 2 j + 1) ∣ j := fun hd => by
            have := (multiplicity_dvd_iff_le hj0).mp hd; omega
          have h := norm_eq_half_pow_of_exact_dvd
            (by simpa [two_pow_dvd_intCast_iff] using (two_pow_dvd_intCast_iff (multiplicity 2 j) j).mpr hmult_dvd)
            (by intro hd; exact hmult_ndvd ((two_pow_dvd_intCast_iff (multiplicity 2 j + 1) j).mp (by simpa using hd)))
          rw [h, one_div, inv_pow, zpow_neg, zpow_natCast]
        have hv_le_log : multiplicity 2 j ≤ Nat.log 2 n := by
          have hdvd : 2 ^ multiplicity 2 j ∣ j := (multiplicity_dvd_iff_le hj0).mpr le_rfl
          have hle_j : 2 ^ multiplicity 2 j ≤ j := Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hdvd
          have hle_n : 2 ^ multiplicity 2 j ≤ n := le_trans hle_j hjn
          exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hle_n
        have hj_lb : (1 / 2 : ℝ) ^ (Nat.log 2 n) ≤ ‖(j : ℤ_[2])‖ := by
          rw [hj_norm, one_div, inv_pow, ← zpow_natCast, ← zpow_neg]
          exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        have hmul1 : ‖(Nat.choose (2 ^ k) j : ℤ_[2])‖ * (1 / 2 : ℝ) ^ (Nat.log 2 n) ≤ (1 / 2 : ℝ) ^ k :=
          le_trans (mul_le_mul_of_nonneg_left hj_lb (norm_nonneg _)) hprod
        have hmul2 := mul_le_mul_of_nonneg_right hmul1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n))
        have hcan : (1 / 2 : ℝ) ^ (Nat.log 2 n) * (2 : ℝ) ^ (Nat.log 2 n) = 1 := by
          rw [← mul_pow]; norm_num
        rw [mul_assoc, hcan, mul_one] at hmul2
        exact hmul2
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, norm_zero]; positivity
  have hlog_le_n : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hQ_norm_n : ∀ j : ℕ, j ≤ n → ‖(Q.coeff j : ℤ_[2])‖ ≤ (1 / 2 : ℝ) ^ k * (n : ℝ) := fun j hj =>
    (hQ_norm_log j hj).trans (mul_le_mul_of_nonneg_left hlog_le_n (by positivity))
  have halpha_sum : (alpha3 k n : ℤ_[2]) =
      ∑ ab ∈ Finset.antidiagonal n,
        ∑ cd ∈ Finset.antidiagonal ab.2,
          (Q.coeff ab.1 : ℤ_[2]) * (Q.coeff cd.1 : ℤ_[2]) * (Q.coeff cd.2 : ℤ_[2]) := by
    rw [alpha3_eq_poly_coeff]
    change (((Q ^ 3).coeff n : ℤ) : ℤ_[2]) = _
    rw [pow_three, Polynomial.coeff_mul, Int.cast_sum]
    refine Finset.sum_congr rfl fun ab _ => ?_
    rw [Polynomial.coeff_mul, Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun cd _ => ?_
    push_cast; ring
  rw [halpha_sum]
  constructor
  · refine padicInt_norm_sum_le _ _ (by positivity) fun ab hab => ?_
    refine padicInt_norm_sum_le _ _ (by positivity) fun cd hcd => ?_
    have hab_le : ab.1 ≤ n := by have := Finset.mem_antidiagonal.mp hab; omega
    rw [norm_mul, norm_mul]
    calc ‖(Q.coeff ab.1 : ℤ_[2])‖ * ‖(Q.coeff cd.1 : ℤ_[2])‖ * ‖(Q.coeff cd.2 : ℤ_[2])‖
        ≤ ((1 / 2 : ℝ) ^ k * (2 : ℝ) ^ (Nat.log 2 n)) * 1 * 1 := by
          have h1 := hQ_norm_log ab.1 hab_le
          have h2 : ‖(Q.coeff cd.1 : ℤ_[2])‖ ≤ 1 := PadicInt.norm_le_one _
          have h3 : ‖(Q.coeff cd.2 : ℤ_[2])‖ ≤ 1 := PadicInt.norm_le_one _
          have h12 : ‖(Q.coeff ab.1 : ℤ_[2])‖ * ‖(Q.coeff cd.1 : ℤ_[2])‖ ≤
              ((1 / 2 : ℝ) ^ k * (2 : ℝ) ^ (Nat.log 2 n)) * 1 :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          exact mul_le_mul h12 h3 (norm_nonneg _) (by positivity)
      _ = (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ (Nat.log 2 n) := by ring
  · refine padicInt_norm_sum_le _ _ (by positivity) fun ab hab => ?_
    refine padicInt_norm_sum_le _ _ (by positivity) fun cd hcd => ?_
    have hab_sum := Finset.mem_antidiagonal.mp hab
    have hcd_sum := Finset.mem_antidiagonal.mp hcd
    have h1 := hQ_norm_n ab.1 (by omega)
    have h2 := hQ_norm_n cd.1 (by omega)
    have h3 := hQ_norm_n cd.2 (by omega)
    rw [norm_mul, norm_mul, pow_three]
    have h12 : ‖(Q.coeff ab.1 : ℤ_[2])‖ * ‖(Q.coeff cd.1 : ℤ_[2])‖ ≤
        ((1 / 2 : ℝ) ^ k * (n : ℝ)) * ((1 / 2 : ℝ) ^ k * (n : ℝ)) :=
      mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    exact (mul_le_mul h12 h3 (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- **Unconditional Infinite-Sequence Schikhof Violation for Collatz `Phi`**:
combining the universal `1`-Lipschitz upper bound `2^{⌊log_2 n⌋} ‖c_n(Φ)‖_2 ≤ 1` with the
exact dyadic third-difference identity `S_k(Φ) = 2^k c_3(Φ)` (`‖S_k‖_2 = 2^{-(k+2)}`),
there exist ARBITRARILY LARGE `n ≥ N` where:
  `1 / 4 ≤ 2^{Nat.log 2 n} * ‖mahlerCoeff Phi n‖ ≤ 1`
(hence `1 / 4 ≤ n * ‖mahlerCoeff Phi n‖` infinitely often, unconditionally refuting Schikhof's
`C^1` Mahler decay `2^{⌊log_2 n⌋} ‖c_n(Φ)‖_2 → 0` and `n ‖c_n(Φ)‖_2 → 0`)! -/
theorem collatz_Phi_mahler_schikhof_violation :
    (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n) * ‖mahlerCoeff Phi n‖ ∧
      (2 : ℝ) ^ (Nat.log 2 n) * ‖mahlerCoeff Phi n‖ ≤ 1) ∧
    (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ (1 / 4 : ℝ) ≤ (n : ℝ) * ‖mahlerCoeff Phi n‖) ∧
    ¬ Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ (Nat.log 2 n) * ‖mahlerCoeff Phi n‖) Filter.atTop (nhds 0) ∧
    ¬ Filter.Tendsto (fun n : ℕ => (n : ℝ) * ‖mahlerCoeff Phi n‖) Filter.atTop (nhds 0) := by
  have hinf : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n) * ‖mahlerCoeff Phi n‖ ∧
      (2 : ℝ) ^ (Nat.log 2 n) * ‖mahlerCoeff Phi n‖ ≤ 1 := by
    intro N
    -- Pick `k` large enough that `4 * N^3 < 2^(2 * k)` (forces `n ≥ N`!)
    set k : ℕ := 2 * N + 2
    have hpow_big : 4 * N ^ 3 < 2 ^ (2 * k) := by
      have h1 : ∀ m : ℕ, m ^ 3 < 2 ^ (3 * m + 1) := by
        intro m
        have hm : m < 2 ^ m := Nat.lt_two_pow_self
        have h3 : m ^ 3 < (2 ^ m) ^ 3 := Nat.pow_lt_pow_left hm (by decide)
        rw [← pow_mul] at h3
        have hle : 2 ^ (m * 3) ≤ 2 ^ (3 * m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        exact lt_of_lt_of_le h3 hle
      have hlt := h1 N
      have h4 : 4 * N ^ 3 < 4 * 2 ^ (3 * N + 1) := Nat.mul_lt_mul_of_pos_left hlt (by decide)
      have hpow4 : 4 * 2 ^ (3 * N + 1) = 2 ^ (3 * N + 3) := by
        rw [show 4 = 2 ^ 2 by decide, ← pow_add]; congr 1; omega
      rw [hpow4] at h4
      have hle : 2 ^ (3 * N + 3) ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
      exact lt_of_lt_of_le h4 hle
    have hsum_norm : (1 / 2 : ℝ) ^ (k + 2) ≤
        ‖∑ n ∈ Finset.Icc 3 (3 * 2 ^ k), (alpha3 k n : ℤ_[2]) * mahlerCoeff Phi n‖ := by
      rw [← dyadicDiff3_eq_sum_mahler Phi k, (dyadicDiff3_Phi_norm k).2]
    rcases padicInt_exists_term_ge_of_sum _ _ (by positivity) hsum_norm with ⟨n, hn_mem, hn_ge⟩
    have hn3 : 3 ≤ n := (Finset.mem_Icc.mp hn_mem).1
    rw [norm_mul] at hn_ge
    have ⟨hα_log, hα_cub⟩ := alpha3_norm_bounds k n hn3
    have hc_le1 : ‖mahlerCoeff Phi n‖ ≤ 1 := PadicInt.norm_le_one _
    -- Deduce `N ≤ n` from `(1/2)^(k+2) ≤ ((1/2)^k * n)^3 * 1`:
    have hN_le_n : N ≤ n := by
      by_contra hlt
      have hn_lt_N : n < N := by omega
      have h1 : (1 / 2 : ℝ) ^ (k + 2) ≤ ((1 / 2 : ℝ) ^ k * (n : ℝ)) ^ 3 :=
        le_trans hn_ge (le_trans (mul_le_mul_of_nonneg_left hc_le1 (norm_nonneg _))
          (by rwa [mul_one]))
      have h2 : ((1 / 2 : ℝ) ^ k * (n : ℝ)) ^ 3 ≤ ((1 / 2 : ℝ) ^ k * (N : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hn_lt_N.le) (by positivity)) 3
      have h3 : (1 / 2 : ℝ) ^ (k + 2) ≤ ((1 / 2 : ℝ) ^ k * (N : ℝ)) ^ 3 := le_trans h1 h2
      have hpow_rw : ((1 / 2 : ℝ) ^ k * (N : ℝ)) ^ 3 = (1 / 2 : ℝ) ^ (3 * k) * (N : ℝ) ^ 3 := by
        rw [mul_pow, ← pow_mul, mul_comm k 3]
      rw [hpow_rw] at h3
      have hmul_pos := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (3 * k) * 4)
      have hlhs : (2 : ℝ) ^ (3 * k) * 4 * (1 / 2 : ℝ) ^ (k + 2) = (2 : ℝ) ^ (2 * k) := by
        have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        have h2k2 : (2 : ℝ) ^ (k + 2) ≠ 0 := by positivity
        rw [h4, one_div, inv_pow]
        field_simp [h2k2]
        rw [← pow_add, ← pow_add]
        congr 1; omega
      have hrhs : (2 : ℝ) ^ (3 * k) * 4 * ((1 / 2 : ℝ) ^ (3 * k) * (N : ℝ) ^ 3) = 4 * (N : ℝ) ^ 3 := by
        have hcan : (2 : ℝ) ^ (3 * k) * (1 / 2 : ℝ) ^ (3 * k) = 1 := by
          rw [← mul_pow]; norm_num
        calc (2 : ℝ) ^ (3 * k) * 4 * ((1 / 2 : ℝ) ^ (3 * k) * (N : ℝ) ^ 3)
            = 4 * ((2 : ℝ) ^ (3 * k) * (1 / 2 : ℝ) ^ (3 * k)) * (N : ℝ) ^ 3 := by ring
          _ = 4 * (N : ℝ) ^ 3 := by rw [hcan, mul_one]
      rw [hlhs, hrhs] at hmul_pos
      have hbig_R : (4 : ℝ) * (N : ℝ) ^ 3 < (2 : ℝ) ^ (2 * k) := by exact_mod_cast hpow_big
      linarith only [hmul_pos, hbig_R]
    -- Deduce `1 / 4 ≤ 2^(Nat.log 2 n) * ‖mahlerCoeff Phi n‖` from `(1/2)^(k+2) ≤ (1/2)^k * 2^(log n) * ‖c_n‖`:
    have hlb : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n) * ‖mahlerCoeff Phi n‖ := by
      have h1 : (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ k * ((2 : ℝ) ^ (Nat.log 2 n) * ‖mahlerCoeff Phi n‖) := by
        calc (1 / 2 : ℝ) ^ (k + 2)
            ≤ ‖(alpha3 k n : ℤ_[2])‖ * ‖mahlerCoeff Phi n‖ := hn_ge
          _ ≤ ((1 / 2 : ℝ) ^ k * (2 : ℝ) ^ (Nat.log 2 n)) * ‖mahlerCoeff Phi n‖ :=
              mul_le_mul_of_nonneg_right hα_log (norm_nonneg _)
          _ = (1 / 2 : ℝ) ^ k * ((2 : ℝ) ^ (Nat.log 2 n) * ‖mahlerCoeff Phi n‖) := by ring
      have hsplit : (1 / 2 : ℝ) ^ (k + 2) = (1 / 2 : ℝ) ^ k * (1 / 4 : ℝ) := by
        rw [pow_add]; norm_num
      rw [hsplit] at h1
      exact le_of_mul_le_mul_left h1 (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ k)
    have hub : (2 : ℝ) ^ (Nat.log 2 n) * ‖mahlerCoeff Phi n‖ ≤ 1 :=
      (mahlerCoeff_norm_le_of_lipschitz (fun x y => le_of_eq (norm_Phi_sub x y)) (by omega)).2
    exact ⟨n, hN_le_n, hlb, hub⟩
  have hinf_n : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ (1 / 4 : ℝ) ≤ (n : ℝ) * ‖mahlerCoeff Phi n‖ := by
    intro N
    rcases hinf (max 1 N) with ⟨n, hn_ge, hlb, _⟩
    have hlog_le : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    refine ⟨n, le_trans (le_max_right 1 N) hn_ge, ?_⟩
    exact le_trans hlb (mul_le_mul_of_nonneg_right hlog_le (norm_nonneg _))
  refine ⟨hinf, hinf_n, ?_, ?_⟩
  · intro htend
    rw [Metric.tendsto_atTop] at htend
    rcases htend (1 / 4) (by norm_num) with ⟨N, hN⟩
    rcases hinf N with ⟨n, hn_ge, hlb, _⟩
    have hlt := hN n hn_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    linarith only [hlb, hlt]
  · intro htend
    rw [Metric.tendsto_atTop] at htend
    rcases htend (1 / 4) (by norm_num) with ⟨N, hN⟩
    rcases hinf_n N with ⟨n, hn_ge, hlb⟩
    have hlt := hN n hn_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    linarith only [hlb, hlt]

end MahlerCoefficientsAndSchikhof

/-!
===============================================================================
PART 5: MASTER CAPSTONE THEOREM
===============================================================================
-/

section MasterCapstone

/-- **Master Capstone Theorem (`padic_conjugacy_non_differentiability_master`)**:
Unifies all four pillars of the `p`-adic conjugacy non-differentiability theory:
1. **Universal `p`-Adic Compactness-Rigidity Classification** (all primes `p`, all coprime
   Matthews–Watts maps `M`) + critical `p = 3` counterexample (`m = (1, 1, 1), b = (0, 2, 1)`
   is nowhere differentiable despite all slopes equal to `1`).
2. **Exact `p = 2` `a = 1` Rigidity Dichotomy** and **Global Nowhere-Differentiability of
   Collatz `Phi` and `Psi = Phi⁻¹`** (in Mathlib's `DifferentiableAt ℚ_[2]`).
3. **Exact Quantitative `2`-Adic Jump Valuation Laws**: `D_n(x) ≡ 1 + 2 * o_n(x) (mod 4)`,
   `‖D_{n+1}(x) - D_n(x)‖_2 = 1 / 2` on every odd step, general `2^{-v_2(a - 1)}` odd-step jumps,
   and exact origin two-direction gap `‖Phi(1) + Phi(-1)‖_2 = 1 / 4`.
4. **Exact Collatz Mahler Coefficients** (`c_0 = 0, c_1 = -1/3, c_2 = 0`, exact valuations for
   `n = 3, 4, 6, 8, 12, 16`), universal `1`-Lipschitz Mahler decay `2^{⌊log_2 n⌋} ‖c_n‖_2 ≤ 1`,
   and **Unconditional Infinite-Sequence Schikhof Violation** `1 / 4 ≤ 2^{⌊log_2 n⌋} ‖c_n(Φ)‖_2`
   for arbitrarily large `n`! -/
theorem padic_conjugacy_non_differentiability_master :
    -- Part 1: Universal `p`-adic compactness-rigidity & critical `p = 3` counterexample
    ((∀ x : ℤ_[3], DifferentiableAt ℚ_[3] (padicExt (mwPadicConj mw3Linear (p := 3) rfl)) (x : ℚ_[3])) ∧
     (∀ x : ℤ_[3], ¬ DifferentiableAt ℚ_[3] (padicExt (mwPadicConj mw3Nonlinear (p := 3) rfl)) (x : ℚ_[3])) ∧
     (∀ y : ℤ_[3], ¬ DifferentiableAt ℚ_[3]
       (padicExt (mwPadicConjInv mw3Nonlinear (p := 3) rfl mw3Nonlinear_isCoprime)) (y : ℚ_[3]))) ∧
    -- Part 2: Global nowhere-differentiability of Collatz `Phi`, `Psi`, and every odd `a ≠ 1`
    ((∀ x : ℤ_[2], ¬ DifferentiableAt ℚ_[2] (padicExt Phi) (x : ℚ_[2])) ∧
     (∀ y : ℤ_[2], ¬ DifferentiableAt ℚ_[2] (padicExt Psi) (y : ℚ_[2])) ∧
     (∀ {a b : ℤ} (ha : Odd a) (hb : Odd b), a ≠ 1 →
       ∀ x : ℤ_[2], ¬ DifferentiableAt ℚ_[2] (padicExt (affPhi a b ha hb)) (x : ℚ_[2]))) ∧
    -- Part 3: Exact quantitative Collatz mod-4 jump law & origin gap `‖Phi(1) + Phi(-1)‖ = 1/4`
    ((∀ x : ℤ_[2], ∀ n : ℕ,
       (4 : ℤ_[2]) ∣
         (diffQuot2 3 1 (by decide) (by decide) x n -
           (1 + 2 * (affOddCount2 3 1 (by decide) (by decide) x n : ℤ_[2]))) ∧
       (¬ (2 : ℤ_[2]) ∣ ((compStep2^[n]) x) →
         ‖diffQuot2 3 1 (by decide) (by decide) x (n + 1) -
           diffQuot2 3 1 (by decide) (by decide) x n‖ = 1 / 2)) ∧
     ‖Phi 1 + Phi (-1)‖ = 1 / 4) ∧
    -- Part 4: Exact Mahler cancellation `c_2(Φ) = 0`, exact valuations, & infinite Schikhof violation
    ((mahlerCoeff Phi 0 = 0 ∧ 3 * mahlerCoeff Phi 1 = -1 ∧ mahlerCoeff Phi 2 = 0) ∧
     (‖mahlerCoeff Phi 3‖ = (1 / 2 : ℝ) ^ 2 ∧
      ‖mahlerCoeff Phi 4‖ = (1 / 2 : ℝ) ^ 4 ∧
      ‖mahlerCoeff Phi 6‖ = (1 / 2 : ℝ) ^ 3 ∧
      ‖mahlerCoeff Phi 8‖ = (1 / 2 : ℝ) ^ 5 ∧
      ‖mahlerCoeff Phi 12‖ = (1 / 2 : ℝ) ^ 4 ∧
      ‖mahlerCoeff Phi 16‖ = (1 / 2 : ℝ) ^ 6) ∧
     (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
       (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n) * ‖mahlerCoeff Phi n‖ ∧
       (2 : ℝ) ^ (Nat.log 2 n) * ‖mahlerCoeff Phi n‖ ≤ 1) ∧
     ¬ Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ (Nat.log 2 n) * ‖mahlerCoeff Phi n‖)
       Filter.atTop (nhds 0)) :=
  ⟨mw3_all_slopes_one_contrast,
   ⟨collatz_Phi_nowhere_differentiable, collatz_Psi_nowhere_differentiable,
    fun ha hb ha1 => affPhi_nowhere_differentiable ha hb ha1⟩,
   ⟨collatz_diffQuot2_mod4, collatz_Phi_two_direction_gap.2.2.2.2⟩,
   ⟨⟨collatz_Phi_mahler_exact_values.1, collatz_Phi_mahler_exact_values.2.1,
     collatz_Phi_mahler_exact_values.2.2.1⟩,
    ⟨collatz_Phi_mahler_exact_values.2.2.2.1.2,
     collatz_Phi_mahler_exact_values.2.2.2.2.1.2,
     collatz_Phi_mahler_exact_values.2.2.2.2.2.1.2,
     collatz_Phi_mahler_exact_values.2.2.2.2.2.2.1.2,
     collatz_Phi_mahler_exact_values.2.2.2.2.2.2.2.1.2,
     collatz_Phi_mahler_exact_values.2.2.2.2.2.2.2.2.2⟩,
    collatz_Phi_mahler_schikhof_violation.1,
    collatz_Phi_mahler_schikhof_violation.2.2.1⟩⟩

end MasterCapstone

end
