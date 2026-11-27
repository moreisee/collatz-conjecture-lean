module

public import Collatz.CollatzDonskerTightness
public import Collatz.CollatzMultiBlockTV
public import Collatz.CollatzCLT

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Two-Sided Collatz Law of the Iterated Logarithm (`LIL`) `4.82×` Past Terras

Building directly on `Collatz.CollatzDonskerTightness`, `Collatz.CollatzMultiBlockTV`, and
`Collatz.CollatzCLT` with pure finite sums and elementary real analysis, this module establishes
the **unconditional two-sided Law of the Iterated Logarithm (LIL)** for the Collatz Syracuse
dynamics across EVERY horizon `0 < c < 1 / log(4/3) ≈ 3.476` (`4.82×` past Terras's `2`-adic
barrier `1 / log 4 ≈ 0.721`):

1. **§1 Sharp-Variance Sub-Gaussian MGF, Ottaviani Maximal Inequality, & Gaussian Mills Ratio**:
   - Proves the exact global upper-tail MGF bound `exp(2λ) / (2 exp(λ) - 1) ≤ exp(λ^2)` for ALL
     `λ ≥ 0`, yielding the sharp-variance upper tail `syrSumLaw k (2k - S ≥ x) ≤ exp(-x^2 / (4k))`
     with ZERO `η` loss and ZERO restriction on `x ≥ 0`.
   - Proves the exact local lower-tail MGF bound `1 / (exp(λ) (2 - exp(λ))) ≤ exp((1 + η) λ^2)`
     for `λ ≤ min (1/8) (η/8)`, yielding `syrSumLaw k (S - 2k ≥ x) ≤ exp(-(1 - η) x^2 / (4k))`
     for all `0 ≤ x ≤ min (1/4) (η/4) * k`, plus a global sub-exponential lower tail
     `syrSumLaw k (S - 2k ≥ x) ≤ exp(-min(x^2 / (8k), x / 16))` for ALL `x ≥ 0`.
   - Proves the finite-sum **Ottaviani Maximal Inequality** (`syrTupleLaw_ottaviani_upper`,
     `syrTupleLaw_ottaviani_lower`, `syrTupleLaw_ottaviani_abs`) with sharp constant `1` on the
     threshold (shift `16 √m`): `syrTupleLaw m (∃ j ∈ [1, m], a + 16 √m ≤ |2j - S_j|) ≤ 4 P(2m - S ≥ a) + 4 P(S - 2m ≥ a)`.
   - Proves the elementary Gaussian Mills ratio lower bound `1 / (27 (z + 1)) * exp(-z^2 / 2) ≤ 1 - Φ(z)`
     for all `z ≥ 0` directly from `hasDerivAt_gaussianCDF` via the Mean Value Theorem.
2. **§2 Unconditional Upper LIL (`≤ 1 + ε`) All the Way to `⌊c log X⌋` (`0 < c < 1 / log(4/3)`)**:
   - Proves `tv_tuple_base_odd_Icc`: lifts single-shot `2`-adic CRT coupling `tv_tuple_base_dyadicOddMod3`
     across `O(log log X)` dyadic shells onto all of `oddIcc X` up to `⌊(1/6) log X / log 2⌋₊`.
   - Covers the base `2`-adic piece `[m₀, m_base]` by geometric blocks `(1 + δ)^r` + Ottaviani +
     telescoping `∑ r^{-p}` bound (zero `η` loss).
   - Covers the top Tao piece `[m_base, ⌊c log X⌋]` by a FIXED number `O_{c, ε}(1)` of macroscopic
     cells via `tv_fixed_horizon_odd_Icc` + `collatz_donsker_tightness_walk`.
   - Absorbs the deterministic positive drift via `probOddIcc_log_orbit_approx` to prove the
     unconditional Upper LIL on `oddIcc X`.
3. **§3 Unconditional Lower LIL (`≥ 1 - ε`) via Exact Block Independence & Berry–Esseen**:
   - Proves `syrTupleLaw_block_all_le_prod`: exact multi-block independence upper bound for
     disjoint increment blocks under `syrTupleLaw`.
   - Places `K = r₁ - r₀` disjoint geometric blocks `(R^{r-1}, R^r]` inside `[m₀, m_base]`:
     `syrSumLaw_berry_esseen` + Mills ratio gives `p_r ≥ (1/2) r^{-(1 - ε/4)}` per block,
     forcing `∏ (1 - p_r) ≤ exp(-(1/6) r₁^{ε/4}) → 0`, which combined with the base Upper LIL
     yields the unconditional Lower LIL (`≥ 1 - ε`) for BOTH `+D_j` and `-D_j`.
4. **§4 Master Two-Sided Collatz LIL Headlines (`oddIcc X`, `Icc 1 X`, & `HasNatDensityOne`)**:
   - Proves `collatz_syracuse_lil_upper_odd_Icc`, `collatz_syracuse_lil_lower_odd_Icc`, and
     `collatz_syracuse_lil_two_sided_odd_Icc` for arbitrary windows `m₀(X) → ∞`, `m₀(X) ≤ (log X)^(1/2)`.
   - Proves `collatz_syracuse_lil_two_sided_Icc` (full `[1, X]` via `2^v`-shell lift) and
     **`collatz_syracuse_lil_natDensityOne`**: for EVERY `0 < c < 1 / log(4/3)` and EVERY `ε > 0`,
     `HasNatDensityOne` holds for the simultaneous two-sided LIL event
     `|syrLILMax ⌊(log n)^(1/4)⌋₊ ⌊c log n⌋₊ n - 1| ≤ ε ∧ |-syrLILMin ... - 1| ≤ ε ∧ |syrLILAbsMax ... - 1| ≤ ε`!
-/

@[expose] public section

open scoped BigOperators Classical

/-!
## 1. Sharp-Variance Sub-Gaussian MGF, Ottaviani Maximal Inequality, & Gaussian Mills Ratio
-/

section SharpMGFAndOttaviani

/-- Elementary sharp upper-tail MGF inequality: for EVERY `λ ≥ 0`,
`exp(2λ) / (2 exp(λ) - 1) ≤ exp(λ^2)`. -/
theorem mgf_geom_upper_le_exp_sq {lam : ℝ} (hlam : 0 ≤ lam) :
    Real.exp (2 * lam) / (2 * Real.exp lam - 1) ≤ Real.exp (lam ^ 2) := by
  have he_ge1 : 1 ≤ Real.exp lam := Real.one_le_exp hlam
  have hden_pos : 0 < 2 * Real.exp lam - 1 := by linarith only [he_ge1]
  rw [div_le_iff₀ hden_pos]
  -- Equivalently `0 ≤ g(lam) := lam^2 - 2*lam + log(2*exp(lam) - 1)`.
  let h : ℝ → ℝ := fun x => (2 * Real.exp x - 1) * x - (Real.exp x - 1)
  have hh_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ h x := by
    have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt h (2 * x * Real.exp x + (Real.exp x - 1)) x := by
      intro x _
      have h1 : HasDerivAt (fun t => 2 * Real.exp t - 1) (2 * Real.exp x) x := by
        simpa using ((Real.hasDerivAt_exp x).const_mul 2).sub_const 1
      have h2 : HasDerivAt (fun t => (2 * Real.exp t - 1) * t)
          ((2 * Real.exp x) * x + (2 * Real.exp x - 1) * 1) x := h1.mul (hasDerivAt_id x)
      have h3 : HasDerivAt (fun t => Real.exp t - 1) (Real.exp x) x :=
        (Real.hasDerivAt_exp x).sub_const 1
      convert h2.sub h3 using 1; ring
    have hmono : MonotoneOn h (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          have hx0 : 0 ≤ x := interior_subset hx
          rw [(hderiv x hx0).deriv]
          have hex : 1 ≤ Real.exp x := Real.one_le_exp hx0
          have h1 : 0 ≤ 2 * x * Real.exp x := by positivity
          linarith only [h1, hex])
    intro x hx
    have h0 : h 0 = 0 := by simp [h]
    rw [← h0]
    exact hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
  let g : ℝ → ℝ := fun x => x ^ 2 - 2 * x + Real.log (2 * Real.exp x - 1)
  have hg_deriv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt g (2 * h x / (2 * Real.exp x - 1)) x := by
    intro x hx
    have hx0 : 0 ≤ x := hx
    have hd_pos : 0 < 2 * Real.exp x - 1 := by linarith only [Real.one_le_exp hx0]
    have h1 : HasDerivAt (fun t => t ^ 2 - 2 * t) (2 * x - 2) x := by
      have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x ^ 1) x := hasDerivAt_pow 2 x
      have hl : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
      convert hp.sub hl using 1; ring
    have h2 : HasDerivAt (fun t => 2 * Real.exp t - 1) (2 * Real.exp x) x := by
      simpa using ((Real.hasDerivAt_exp x).const_mul 2).sub_const 1
    have h3 : HasDerivAt (fun t => Real.log (2 * Real.exp t - 1))
        (2 * Real.exp x / (2 * Real.exp x - 1)) x := h2.log hd_pos.ne'
    convert h1.add h3 using 1
    dsimp only [h]; field_simp [hd_pos.ne']; ring
  have hg_mono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx0 : 0 ≤ x := interior_subset hx
        rw [(hg_deriv x hx0).deriv]
        have hd_pos : 0 < 2 * Real.exp x - 1 := by linarith only [Real.one_le_exp hx0]
        exact div_nonneg (mul_nonneg (by norm_num) (hh_nonneg x hx0)) hd_pos.le)
  have hg_nn : 0 ≤ g lam := by
    have hg0 : g 0 = 0 := by dsimp only [g]; norm_num
    rw [← hg0]; exact hg_mono (by simp : (0 : ℝ) ∈ Set.Ici 0) hlam hlam
  have hlog_ineq : 2 * lam ≤ lam ^ 2 + Real.log (2 * Real.exp lam - 1) := by
    dsimp only [g] at hg_nn; linarith only [hg_nn]
  calc Real.exp (2 * lam)
      ≤ Real.exp (lam ^ 2 + Real.log (2 * Real.exp lam - 1)) := Real.exp_le_exp.mpr hlog_ineq
    _ = Real.exp (lam ^ 2) * Real.exp (Real.log (2 * Real.exp lam - 1)) := Real.exp_add _ _
    _ = Real.exp (lam ^ 2) * (2 * Real.exp lam - 1) := by rw [Real.exp_log hden_pos]

private theorem exp_le_one_add_sq_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  let f : ℝ → ℝ := fun t => 1 + t + t ^ 2 - Real.exp t
  let f' : ℝ → ℝ := fun t => 1 + 2 * t - Real.exp t
  have hf'_nn : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ f' t := by
    have hd2 : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt f' (2 - Real.exp t) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => 1 + 2 * s) 2 t := by
        simpa using ((hasDerivAt_id t).const_mul 2).const_add 1
      exact h1.sub (Real.hasDerivAt_exp t)
    have hmono : MonotoneOn f' (Set.Icc 0 (1 / 2)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        (fun t ht => (hd2 t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hd2 t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have htI := interior_subset ht
          rw [(hd2 t htI).deriv]
          have he : Real.exp t ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr htI.2
          have he2 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
            rw [sq, ← Real.exp_add]; norm_num
          have he1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
          have he_lt2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ), he2, he1]
          linarith only [he, he_lt2])
    intro t ht
    have h0 : f' 0 = 0 := by simp [f']
    rw [← h0]; exact hmono ⟨le_rfl, by norm_num⟩ ht ht.1
  have hd1 : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt f (f' t) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => 1 + s + s ^ 2) (1 + 2 * t) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
      have hb : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t ^ 1) t := hasDerivAt_pow 2 t
      convert ha.add hb using 1; ring
    exact h1.sub (Real.hasDerivAt_exp t)
  have hmono : MonotoneOn f (Set.Icc 0 (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun t ht => (hd1 t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd1 t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hd1 t (interior_subset ht)).deriv]; exact hf'_nn t (interior_subset ht))
  have hf_nn : 0 ≤ f x := by
    have h0 : f 0 = 0 := by simp [f]
    rw [← h0]; exact hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  dsimp only [f] at hf_nn; linarith only [hf_nn]

/-- Elementary sharp local lower-tail MGF inequality: for EVERY `η ∈ (0, 1]` and
EVERY `λ ∈ [0, min (1/8) (η/8)]`, `1 / (exp(λ) * (2 - exp(λ))) ≤ exp((1 + η) * λ^2)`. -/
theorem mgf_geom_lower_le_exp_sq {η lam : ℝ} (_hη0 : 0 < η) (hη1 : η ≤ 1)
    (hlam0 : 0 ≤ lam) (hlam_hi : lam ≤ min (1 / 8 : ℝ) (η / 8)) :
    1 / (Real.exp lam * (2 - Real.exp lam)) ≤ Real.exp ((1 + η) * lam ^ 2) := by
  have hlam8 : lam ≤ 1 / 8 := le_trans hlam_hi (min_le_left _ _)
  have hlamη : lam ≤ η / 8 := le_trans hlam_hi (min_le_right _ _)
  set u : ℝ := Real.exp lam - 1
  have hu0 : 0 ≤ u := by linarith only [Real.one_le_exp hlam0]
  have hu_le : u ≤ lam + lam ^ 2 := by
    have h := exp_le_one_add_sq_half hlam0 (by linarith only [hlam8])
    dsimp only [u]; linarith only [h]
  have hu_lt1 : u ≤ 1 / 4 := by nlinarith only [hu_le, hlam0, hlam8]
  have hprod_eq : Real.exp lam * (2 - Real.exp lam) = 1 - u ^ 2 := by dsimp only [u]; ring
  have hden_pos : 0 < Real.exp lam * (2 - Real.exp lam) := by
    rw [hprod_eq]; nlinarith only [hu0, hu_lt1]
  rw [div_le_iff₀ hden_pos]
  have hexp_ge : 1 + (1 + η) * lam ^ 2 ≤ Real.exp ((1 + η) * lam ^ 2) :=
    by linarith only [Real.add_one_le_exp ((1 + η) * lam ^ 2)]
  have hu2_le : u ^ 2 ≤ lam ^ 2 * (1 + 3 * lam) := by
    have h1 : u ^ 2 ≤ (lam + lam ^ 2) ^ 2 := by nlinarith only [hu0, hu_le]
    have h2 : (lam + lam ^ 2) ^ 2 = lam ^ 2 * (1 + 2 * lam + lam ^ 2) := by ring
    have h3 : lam ^ 2 ≤ lam := by nlinarith only [hlam0, hlam8]
    have h4 : 0 ≤ lam ^ 2 := sq_nonneg lam
    have h5 : lam ^ 2 * (1 + 2 * lam + lam ^ 2) ≤ lam ^ 2 * (1 + 3 * lam) :=
      mul_le_mul_of_nonneg_left (by linarith only [h3]) h4
    linarith only [h1, h2, h5]
  have hmul_ge : 1 ≤ (1 + (1 + η) * lam ^ 2) * (1 - u ^ 2) := by
    have h2 : u ^ 2 ≤ 2 * lam ^ 2 := by nlinarith only [hu2_le, hlam0, hlam8]
    have h3 : (1 + η) * lam ^ 2 * u ^ 2 ≤ 4 * lam ^ 4 := by
      have h12 : 1 + η ≤ 2 := by linarith only [hη1]
      have hlam2 : 0 ≤ lam ^ 2 := sq_nonneg lam
      have h4 : (1 + η) * lam ^ 2 ≤ 2 * lam ^ 2 := by nlinarith only [h12, hlam2]
      have h5 : (1 + η) * lam ^ 2 * u ^ 2 ≤ (2 * lam ^ 2) * (2 * lam ^ 2) :=
        mul_le_mul h4 h2 (sq_nonneg u) (by positivity)
      linarith only [h5, show (2 * lam ^ 2) * (2 * lam ^ 2) = 4 * lam ^ 4 by ring]
    have h4 : 4 * lam ^ 4 ≤ lam ^ 2 * (4 * lam) := by
      have hlam2 : 0 ≤ lam ^ 2 := sq_nonneg lam
      have hlt : lam ^ 2 ≤ lam := by nlinarith only [hlam0, hlam8]
      nlinarith only [hlam2, hlt]
    have hexp_alg : (1 + (1 + η) * lam ^ 2) * (1 - u ^ 2) =
        1 + (1 + η) * lam ^ 2 - u ^ 2 - (1 + η) * lam ^ 2 * u ^ 2 := by ring
    have hη_dom : lam ^ 2 * (7 * lam) ≤ η * lam ^ 2 := by
      have hlam2 : 0 ≤ lam ^ 2 := sq_nonneg lam
      have h7 : 7 * lam ≤ η := by linarith only [hlamη, hlam0]
      have hm := mul_le_mul_of_nonneg_left h7 hlam2
      linarith only [hm]
    linarith only [hexp_alg, hu2_le, h3, h4, hη_dom]
  rw [hprod_eq]
  exact le_trans hmul_ge (mul_le_mul_of_nonneg_right hexp_ge (by nlinarith only [hu0, hu_lt1]))

/-- Finite-sum negative-binomial MGF upper bound: for EVERY `k ≥ 1`, EVERY `L : ℕ`, and EVERY
`t < log 2`, `∑_{S < L} syrSumProb k S * exp(t * S) ≤ (exp(t) / (2 - exp(t)))^k`. -/
theorem sum_syrSumProb_mul_exp_le {k : ℕ} (hk : 1 ≤ k) (L : ℕ) {t : ℝ} (ht : t < Real.log 2) :
    ∑ S ∈ Finset.range L, syrSumProb k S * Real.exp (t * (S : ℝ)) ≤
      (Real.exp t / (2 - Real.exp t)) ^ k := by
  have he_lt2 : Real.exp t < 2 := by
    calc Real.exp t < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr ht
      _ = 2 := Real.exp_log (by norm_num)
  have hr_pos : 0 < Real.exp t / 2 := by positivity
  have hr_lt1 : Real.exp t / 2 < 1 := by linarith only [he_lt2]
  have h1r_pos : 0 < 1 - Real.exp t / 2 := by linarith only [hr_lt1]
  -- Evaluate the finite geometric sum `∑_{j=0}^{L-1} (e^t / 2)^(j+1) ≤ e^t / (2 - e^t)`:
  have hgeom1 : ∑ j : Fin L, (1 / 2 : ℝ) ^ (j.val + 1) * Real.exp (t * ((j.val + 1 : ℕ) : ℝ)) ≤
      Real.exp t / (2 - Real.exp t) := by
    have hterm : ∀ j : Fin L,
        (1 / 2 : ℝ) ^ (j.val + 1) * Real.exp (t * ((j.val + 1 : ℕ) : ℝ)) =
        (Real.exp t / 2) * (Real.exp t / 2) ^ j.val := by
      intro j
      rw [mul_comm t ((j.val + 1 : ℕ) : ℝ), Real.exp_nat_mul, ← mul_pow, pow_succ']
      congr 1 <;> ring
    simp_rw [hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
    have hgs := geom_sum_eq (ne_of_lt hr_lt1) L
    rw [hgs]
    have hnum_le : ((Real.exp t / 2) ^ L - 1) / (Real.exp t / 2 - 1) ≤ 1 / (1 - Real.exp t / 2) := by
      have hneg_eq : ((Real.exp t / 2) ^ L - 1) / (Real.exp t / 2 - 1) =
          (1 - (Real.exp t / 2) ^ L) / (1 - Real.exp t / 2) := by
        rw [div_eq_div_iff (ne_of_lt (by linarith only [hr_lt1])) h1r_pos.ne']; ring
      rw [hneg_eq]
      exact div_le_div_of_nonneg_right (by linarith only [pow_nonneg hr_pos.le L]) h1r_pos.le
    calc (Real.exp t / 2) * (((Real.exp t / 2) ^ L - 1) / (Real.exp t / 2 - 1))
        ≤ (Real.exp t / 2) * (1 / (1 - Real.exp t / 2)) := mul_le_mul_of_nonneg_left hnum_le hr_pos.le
      _ = Real.exp t / (2 - Real.exp t) := by field_simp [h1r_pos.ne', (show 2 - Real.exp t ≠ 0 by linarith only [he_lt2])]
  -- Rewrite LHS via tuple decomposition `syrSumProb_eq_trunc` inside the box `Fin k → Fin L`!
  have hwt_exp : ∀ (u : Fin k → Fin L),
      geomTupleWeight u * Real.exp (t * ((∑ i : Fin k, ((u i).val + 1) : ℕ) : ℝ)) =
      ∏ i : Fin k, ((1 / 2 : ℝ) ^ ((u i).val + 1) * Real.exp (t * (((u i).val + 1 : ℕ) : ℝ))) := by
    intro u
    unfold geomTupleWeight
    rw [Finset.prod_mul_distrib, Nat.cast_sum, Finset.mul_sum, Real.exp_sum,
        ← Finset.prod_pow_eq_pow_sum]
  have hbox_prod :
      ∑ u : Fin k → Fin L,
        geomTupleWeight u * Real.exp (t * ((∑ i : Fin k, ((u i).val + 1) : ℕ) : ℝ)) =
      (∑ j : Fin L, (1 / 2 : ℝ) ^ (j.val + 1) * Real.exp (t * ((j.val + 1 : ℕ) : ℝ))) ^ k := by
    simp_rw [hwt_exp]
    have hps := Fintype.prod_sum (fun (_ : Fin k) (j : Fin L) =>
      (1 / 2 : ℝ) ^ (j.val + 1) * Real.exp (t * ((j.val + 1 : ℕ) : ℝ)))
    rw [← hps, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hlhs_le_box :
      ∑ S ∈ Finset.range L, syrSumProb k S * Real.exp (t * (S : ℝ)) ≤
      ∑ u : Fin k → Fin L,
        geomTupleWeight u * Real.exp (t * ((∑ i : Fin k, ((u i).val + 1) : ℕ) : ℝ)) := by
    have hstep : ∀ S ∈ Finset.range L,
        syrSumProb k S * Real.exp (t * (S : ℝ)) =
        ∑ u ∈ (Finset.univ : Finset (Fin k → Fin L)).filter (fun u => (∑ i : Fin k, ((u i).val + 1)) = S),
          geomTupleWeight u * Real.exp (t * ((∑ i : Fin k, ((u i).val + 1) : ℕ) : ℝ)) := by
      intro S hS
      have hSL : S ≤ L := le_of_lt (Finset.mem_range.mp hS)
      rw [syrSumProb_eq_trunc hk hSL, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [(Finset.mem_filter.mp hu).2]
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_biUnion]
    · exact Finset.sum_le_univ_sum_of_nonneg fun u =>
        mul_nonneg (by unfold geomTupleWeight; positivity) (Real.exp_pos _).le
    · intro S₁ _ S₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  exact le_trans hlhs_le_box (by
    rw [hbox_prod]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hgeom1 k)

/-- **Exact Sharp-Variance Upper Tail of `2k - S_k` (`syrSumLaw_upper_sharp`)**:
for EVERY `k ≥ 1` and EVERY `x ≥ 0`:
`syrSumLaw k (fun S => x ≤ 2 * k - S) ≤ exp(-x^2 / (4 * k))` (ZERO `η` loss!). -/
theorem syrSumLaw_upper_sharp {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 ≤ x) :
    syrSumLaw k (fun S => x ≤ 2 * (k : ℝ) - (S : ℝ)) ≤ Real.exp (-(x ^ 2 / (4 * (k : ℝ)))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  set lam : ℝ := x / (2 * (k : ℝ))
  have hlam0 : 0 ≤ lam := div_nonneg hx (by positivity)
  have hneg_lt : -lam < Real.log 2 := by
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith only [hlam0, hl2]
  unfold syrSumLaw
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨L, rfl⟩
  unfold syrSumLawTrunc
  have hmarkov : ∀ S ∈ (Finset.range L).filter (fun S : ℕ => x ≤ 2 * (k : ℝ) - (S : ℝ)),
      syrSumProb k S ≤ Real.exp (-lam * x + 2 * lam * (k : ℝ)) * (syrSumProb k S * Real.exp ((-lam) * (S : ℝ))) := by
    intro S hS
    have hSx : x ≤ 2 * (k : ℝ) - (S : ℝ) := (Finset.mem_filter.mp hS).2
    have hexp_ge1 : 1 ≤ Real.exp (lam * (2 * (k : ℝ) - (S : ℝ) - x)) :=
      Real.one_le_exp (mul_nonneg hlam0 (by linarith only [hSx]))
    have hsplit : Real.exp (lam * (2 * (k : ℝ) - (S : ℝ) - x)) =
        Real.exp (-lam * x + 2 * lam * (k : ℝ)) * Real.exp ((-lam) * (S : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit] at hexp_ge1
    have hmul := mul_le_mul_of_nonneg_left hexp_ge1 (syrSumProb_nonneg k S)
    linarith only [hmul, show syrSumProb k S * (Real.exp (-lam * x + 2 * lam * (k : ℝ)) * Real.exp ((-lam) * (S : ℝ))) =
      Real.exp (-lam * x + 2 * lam * (k : ℝ)) * (syrSumProb k S * Real.exp ((-lam) * (S : ℝ))) by ring]
  have hmgf_base : Real.exp (2 * lam) * (Real.exp (-lam) / (2 - Real.exp (-lam))) =
      Real.exp (2 * lam) / (2 * Real.exp lam - 1) := by
    have hne1 : 2 - Real.exp (-lam) ≠ 0 := by
      have : Real.exp (-lam) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hlam0])
      linarith only [this]
    have hne2 : 2 * Real.exp lam - 1 ≠ 0 := by linarith only [Real.one_le_exp hlam0]
    rw [mul_div_assoc', div_eq_div_iff hne1 hne2]
    have he1 : Real.exp (-lam) * Real.exp lam = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc Real.exp (2 * lam) * Real.exp (-lam) * (2 * Real.exp lam - 1)
        = Real.exp (2 * lam) * (2 * (Real.exp (-lam) * Real.exp lam) - Real.exp (-lam)) := by ring
      _ = Real.exp (2 * lam) * (2 - Real.exp (-lam)) := by rw [he1]; ring
  calc ∑ S ∈ (Finset.range L).filter (fun S : ℕ => x ≤ 2 * (k : ℝ) - (S : ℝ)), syrSumProb k S
      ≤ ∑ S ∈ (Finset.range L).filter (fun S : ℕ => x ≤ 2 * (k : ℝ) - (S : ℝ)),
          Real.exp (-lam * x + 2 * lam * (k : ℝ)) * (syrSumProb k S * Real.exp ((-lam) * (S : ℝ))) :=
        Finset.sum_le_sum hmarkov
    _ = Real.exp (-lam * x + 2 * lam * (k : ℝ)) *
          ∑ S ∈ (Finset.range L).filter (fun S : ℕ => x ≤ 2 * (k : ℝ) - (S : ℝ)),
            syrSumProb k S * Real.exp ((-lam) * (S : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (-lam * x + 2 * lam * (k : ℝ)) *
          ∑ S ∈ Finset.range L, syrSumProb k S * Real.exp ((-lam) * (S : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => mul_nonneg (syrSumProb_nonneg k _) (Real.exp_pos _).le)
          (Real.exp_pos _).le
    _ ≤ Real.exp (-lam * x + 2 * lam * (k : ℝ)) * (Real.exp (-lam) / (2 - Real.exp (-lam))) ^ k :=
        mul_le_mul_of_nonneg_left (sum_syrSumProb_mul_exp_le hk L hneg_lt) (Real.exp_pos _).le
    _ = Real.exp (-lam * x) * (Real.exp (2 * lam) / (2 * Real.exp lam - 1)) ^ k := by
        rw [Real.exp_add, mul_assoc,
            show 2 * lam * (k : ℝ) = (k : ℝ) * (2 * lam) by ring,
            Real.exp_nat_mul, ← mul_pow, hmgf_base]
    _ ≤ Real.exp (-lam * x) * (Real.exp (lam ^ 2)) ^ k :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (div_nonneg (Real.exp_pos _).le (by linarith only [Real.one_le_exp hlam0]))
            (mgf_geom_upper_le_exp_sq hlam0) k)
          (Real.exp_pos _).le
    _ = Real.exp (-(x ^ 2 / (4 * (k : ℝ)))) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; dsimp only [lam]; field_simp [hk_pos.ne']; ring

/-- **Exact Sharp Local Lower Tail of `2k - S_k` (`syrSumLaw_lower_sharp`)**:
for EVERY `η ∈ (0, 1]`, EVERY `k ≥ 1`, and EVERY `0 ≤ x ≤ min (1/4) (η/4) * k`:
`syrSumLaw k (fun S => x ≤ S - 2 * k) ≤ exp(-(1 - η) * x^2 / (4 * k))`! -/
theorem syrSumLaw_lower_sharp {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx0 : 0 ≤ x) (hx_hi : x ≤ min (1 / 4 : ℝ) (η / 4) * (k : ℝ)) :
    syrSumLaw k (fun S => x ≤ (S : ℝ) - 2 * (k : ℝ)) ≤
      Real.exp (-(1 - η) * x ^ 2 / (4 * (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  set lam : ℝ := x / (2 * (1 + η) * (k : ℝ))
  have hlam0 : 0 ≤ lam := div_nonneg hx0 (by positivity)
  have hlam_hi : lam ≤ min (1 / 8 : ℝ) (η / 8) := by
    dsimp only [lam]
    rw [div_le_iff₀ (by positivity)]
    have h1 : min (1 / 4 : ℝ) (η / 4) = 2 * min (1 / 8 : ℝ) (η / 8) := by
      rw [mul_min_of_nonneg _ _ (by norm_num)]; congr 1 <;> ring
    have h2 : min (1 / 4 : ℝ) (η / 4) * (k : ℝ) ≤ min (1 / 8 : ℝ) (η / 8) * (2 * (1 + η) * (k : ℝ)) := by
      rw [h1]
      have hmin_nn : 0 ≤ min (1 / 8 : ℝ) (η / 8) := le_min (by norm_num) (by positivity)
      have hdiff : min (1 / 8 : ℝ) (η / 8) * (2 * (1 + η) * (k : ℝ)) - 2 * min (1 / 8 : ℝ) (η / 8) * (k : ℝ) =
          2 * η * min (1 / 8 : ℝ) (η / 8) * (k : ℝ) := by ring
      have hnn : 0 ≤ 2 * η * min (1 / 8 : ℝ) (η / 8) * (k : ℝ) := by positivity
      linarith only [hdiff, hnn]
    linarith only [hx_hi, h2]
  have hlam_lt_log2 : lam < Real.log 2 := by
    have hl2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h8 : lam ≤ 1 / 8 := le_trans hlam_hi (min_le_left _ _)
    linarith only [hl2, h8]
  have hmgf_base : Real.exp (-2 * lam) * (Real.exp lam / (2 - Real.exp lam)) =
      1 / (Real.exp lam * (2 - Real.exp lam)) := by
    have hne : 2 - Real.exp lam ≠ 0 := by
      have : Real.exp lam < 2 := by
        calc Real.exp lam < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hlam_lt_log2
          _ = 2 := Real.exp_log (by norm_num)
      linarith only [this]
    rw [mul_div_assoc', div_eq_div_iff hne (mul_ne_zero (Real.exp_pos _).ne' hne)]
    have he : Real.exp (-2 * lam) * Real.exp lam * Real.exp lam = 1 := by
      rw [← Real.exp_add, ← Real.exp_add, show -2 * lam + lam + lam = 0 by ring, Real.exp_zero]
    calc Real.exp (-2 * lam) * Real.exp lam * (Real.exp lam * (2 - Real.exp lam))
        = (Real.exp (-2 * lam) * Real.exp lam * Real.exp lam) * (2 - Real.exp lam) := by ring
      _ = 1 * (2 - Real.exp lam) := by rw [he]
  unfold syrSumLaw
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨L, rfl⟩
  unfold syrSumLawTrunc
  have hmarkov : ∀ S ∈ (Finset.range L).filter (fun S : ℕ => x ≤ (S : ℝ) - 2 * (k : ℝ)),
      syrSumProb k S ≤ Real.exp (-lam * x - 2 * lam * (k : ℝ)) * (syrSumProb k S * Real.exp (lam * (S : ℝ))) := by
    intro S hS
    have hSx : x ≤ (S : ℝ) - 2 * (k : ℝ) := (Finset.mem_filter.mp hS).2
    have hexp_ge1 : 1 ≤ Real.exp (lam * ((S : ℝ) - 2 * (k : ℝ) - x)) :=
      Real.one_le_exp (mul_nonneg hlam0 (by linarith only [hSx]))
    have hsplit : Real.exp (lam * ((S : ℝ) - 2 * (k : ℝ) - x)) =
        Real.exp (-lam * x - 2 * lam * (k : ℝ)) * Real.exp (lam * (S : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit] at hexp_ge1
    have hmul := mul_le_mul_of_nonneg_left hexp_ge1 (syrSumProb_nonneg k S)
    linarith only [hmul, show syrSumProb k S * (Real.exp (-lam * x - 2 * lam * (k : ℝ)) * Real.exp (lam * (S : ℝ))) =
      Real.exp (-lam * x - 2 * lam * (k : ℝ)) * (syrSumProb k S * Real.exp (lam * (S : ℝ))) by ring]
  have hden_pos : 0 < Real.exp lam * (2 - Real.exp lam) := by
    have : Real.exp lam < 2 := by
      calc Real.exp lam < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hlam_lt_log2
        _ = 2 := Real.exp_log (by norm_num)
    exact mul_pos (Real.exp_pos _) (by linarith only [this])
  calc ∑ S ∈ (Finset.range L).filter (fun S : ℕ => x ≤ (S : ℝ) - 2 * (k : ℝ)), syrSumProb k S
      ≤ ∑ S ∈ (Finset.range L).filter (fun S : ℕ => x ≤ (S : ℝ) - 2 * (k : ℝ)),
          Real.exp (-lam * x - 2 * lam * (k : ℝ)) * (syrSumProb k S * Real.exp (lam * (S : ℝ))) :=
        Finset.sum_le_sum hmarkov
    _ = Real.exp (-lam * x - 2 * lam * (k : ℝ)) *
          ∑ S ∈ (Finset.range L).filter (fun S : ℕ => x ≤ (S : ℝ) - 2 * (k : ℝ)),
            syrSumProb k S * Real.exp (lam * (S : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (-lam * x - 2 * lam * (k : ℝ)) *
          ∑ S ∈ Finset.range L, syrSumProb k S * Real.exp (lam * (S : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => mul_nonneg (syrSumProb_nonneg k _) (Real.exp_pos _).le)
          (Real.exp_pos _).le
    _ ≤ Real.exp (-lam * x - 2 * lam * (k : ℝ)) * (Real.exp lam / (2 - Real.exp lam)) ^ k :=
        mul_le_mul_of_nonneg_left (sum_syrSumProb_mul_exp_le hk L hlam_lt_log2) (Real.exp_pos _).le
    _ = Real.exp (-lam * x) * (1 / (Real.exp lam * (2 - Real.exp lam))) ^ k := by
        rw [show -lam * x - 2 * lam * (k : ℝ) = -lam * x + (k : ℝ) * (-2 * lam) by ring,
            Real.exp_add, mul_assoc, Real.exp_nat_mul, ← mul_pow, hmgf_base]
    _ ≤ Real.exp (-lam * x) * (Real.exp ((1 + η) * lam ^ 2)) ^ k :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (div_nonneg zero_le_one hden_pos.le)
            (mgf_geom_lower_le_exp_sq hη0 hη1 hlam0 hlam_hi) k)
          (Real.exp_pos _).le
    _ = Real.exp (-(x ^ 2 / (4 * (1 + η) * (k : ℝ)))) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; dsimp only [lam]; field_simp [hk_pos.ne', (show 1 + η ≠ 0 by linarith only [hη0])]; ring
    _ ≤ Real.exp (-(1 - η) * x ^ 2 / (4 * (k : ℝ))) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : (1 - η) * (1 + η) ≤ 1 := by nlinarith only [sq_nonneg η]
        have h2 : (1 - η) / (4 * (k : ℝ)) ≤ 1 / (4 * (1 + η) * (k : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [h1, hk_pos]
        have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
        have h3 := mul_le_mul_of_nonneg_right h2 hx2
        have hl : -(x ^ 2 / (4 * (1 + η) * (k : ℝ))) = -(1 / (4 * (1 + η) * (k : ℝ)) * x ^ 2) := by ring
        have hr : -(1 - η) * x ^ 2 / (4 * (k : ℝ)) = -((1 - η) / (4 * (k : ℝ)) * x ^ 2) := by ring
        linarith only [h3, hl, hr]

/-- Global sub-exponential lower tail of `2k - S_k` (valid for ALL `k ≥ 1` and ALL `x ≥ 0`,
used for the `16 √m` Ottaviani shift even when `r ≪ m`!). -/
theorem syrSumLaw_lower_global {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx0 : 0 ≤ x) :
    syrSumLaw k (fun S => x ≤ (S : ℝ) - 2 * (k : ℝ)) ≤
      Real.exp (-min (x ^ 2 / (8 * (k : ℝ))) (x / 16)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hmarkov_lam : ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 / 8 →
      syrSumLaw k (fun S => x ≤ (S : ℝ) - 2 * (k : ℝ)) ≤
        Real.exp (-lam * x + 2 * (k : ℝ) * lam ^ 2) := by
    intro lam hlam0 hlam8
    have hlam_hi : lam ≤ min (1 / 8 : ℝ) (1 / 8 : ℝ) := by simpa using hlam8
    have hlam_lt : lam < Real.log 2 := by linarith only [hlam8, Real.log_two_gt_d9]
    have he_lt2 : Real.exp lam < 2 := by
      calc Real.exp lam < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hlam_lt
        _ = 2 := Real.exp_log (by norm_num)
    have hmgf_base : Real.exp (-2 * lam) * (Real.exp lam / (2 - Real.exp lam)) =
        1 / (Real.exp lam * (2 - Real.exp lam)) := by
      have hne : 2 - Real.exp lam ≠ 0 := by linarith only [he_lt2]
      rw [mul_div_assoc', div_eq_div_iff hne (mul_ne_zero (Real.exp_pos _).ne' hne)]
      have he : Real.exp (-2 * lam) * Real.exp lam * Real.exp lam = 1 := by
        rw [← Real.exp_add, ← Real.exp_add, show -2 * lam + lam + lam = 0 by ring, Real.exp_zero]
      calc Real.exp (-2 * lam) * Real.exp lam * (Real.exp lam * (2 - Real.exp lam))
          = (Real.exp (-2 * lam) * Real.exp lam * Real.exp lam) * (2 - Real.exp lam) := by ring
        _ = 1 * (2 - Real.exp lam) := by rw [he]
    have hden_pos : 0 < Real.exp lam * (2 - Real.exp lam) :=
      mul_pos (Real.exp_pos _) (by linarith only [he_lt2])
    unfold syrSumLaw
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨L, rfl⟩
    unfold syrSumLawTrunc
    have hmarkov : ∀ S ∈ (Finset.range L).filter (fun S : ℕ => x ≤ (S : ℝ) - 2 * (k : ℝ)),
        syrSumProb k S ≤ Real.exp (-lam * x - 2 * lam * (k : ℝ)) * (syrSumProb k S * Real.exp (lam * (S : ℝ))) := by
      intro S hS
      have hSx : x ≤ (S : ℝ) - 2 * (k : ℝ) := (Finset.mem_filter.mp hS).2
      have hexp_ge1 : 1 ≤ Real.exp (lam * ((S : ℝ) - 2 * (k : ℝ) - x)) :=
        Real.one_le_exp (mul_nonneg hlam0 (by linarith only [hSx]))
      have hsplit : Real.exp (lam * ((S : ℝ) - 2 * (k : ℝ) - x)) =
          Real.exp (-lam * x - 2 * lam * (k : ℝ)) * Real.exp (lam * (S : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsplit] at hexp_ge1
      have hmul := mul_le_mul_of_nonneg_left hexp_ge1 (syrSumProb_nonneg k S)
      linarith only [hmul, show syrSumProb k S * (Real.exp (-lam * x - 2 * lam * (k : ℝ)) * Real.exp (lam * (S : ℝ))) =
        Real.exp (-lam * x - 2 * lam * (k : ℝ)) * (syrSumProb k S * Real.exp (lam * (S : ℝ))) by ring]
    calc ∑ S ∈ (Finset.range L).filter (fun S : ℕ => x ≤ (S : ℝ) - 2 * (k : ℝ)), syrSumProb k S
        ≤ Real.exp (-lam * x - 2 * lam * (k : ℝ)) *
            ∑ S ∈ Finset.range L, syrSumProb k S * Real.exp (lam * (S : ℝ)) := by
          rw [Finset.mul_sum]
          exact le_trans (Finset.sum_le_sum hmarkov)
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => mul_nonneg (Real.exp_pos _).le
                (mul_nonneg (syrSumProb_nonneg k _) (Real.exp_pos _).le))
      _ ≤ Real.exp (-lam * x - 2 * lam * (k : ℝ)) * (Real.exp lam / (2 - Real.exp lam)) ^ k :=
          mul_le_mul_of_nonneg_left (sum_syrSumProb_mul_exp_le hk L hlam_lt) (Real.exp_pos _).le
      _ = Real.exp (-lam * x) * (1 / (Real.exp lam * (2 - Real.exp lam))) ^ k := by
          rw [show -lam * x - 2 * lam * (k : ℝ) = -lam * x + (k : ℝ) * (-2 * lam) by ring,
              Real.exp_add, mul_assoc, Real.exp_nat_mul, ← mul_pow, hmgf_base]
      _ ≤ Real.exp (-lam * x) * (Real.exp ((1 + 1) * lam ^ 2)) ^ k :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (div_nonneg zero_le_one hden_pos.le)
              (mgf_geom_lower_le_exp_sq zero_lt_one le_rfl hlam0 hlam_hi) k)
            (Real.exp_pos _).le
      _ = Real.exp (-lam * x + 2 * (k : ℝ) * lam ^ 2) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  by_cases hx_small : x ≤ (k : ℝ) / 2
  · have h := hmarkov_lam (x / (4 * (k : ℝ))) (div_nonneg hx0 (by positivity))
      (by rw [div_le_iff₀ (by positivity)]; linarith only [hx_small])
    refine le_trans h (Real.exp_le_exp.mpr ?_)
    have heq : -(x / (4 * (k : ℝ))) * x + 2 * (k : ℝ) * (x / (4 * (k : ℝ))) ^ 2 = -(x ^ 2 / (8 * (k : ℝ))) := by
      field_simp [hk_pos.ne']; ring
    linarith only [heq, min_le_left (x ^ 2 / (8 * (k : ℝ))) (x / 16)]
  · push Not at hx_small
    have h := hmarkov_lam (1 / 8) (by norm_num) le_rfl
    refine le_trans h (Real.exp_le_exp.mpr ?_)
    have hle : -(1 / 8 : ℝ) * x + 2 * (k : ℝ) * (1 / 8 : ℝ) ^ 2 ≤ -(x / 16) := by linarith only [hx_small]
    linarith only [hle, min_le_right (x ^ 2 / (8 * (k : ℝ))) (x / 16)]

private theorem sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (A B : Finset α)
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ A ∪ B, f x ≤ ∑ x ∈ A, f x + ∑ x ∈ B, f x := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  have hnn : 0 ≤ ∑ x ∈ A ∩ B, f x := Finset.sum_nonneg fun x _ => hf x
  linarith only [h, hnn]

/-- Sharp two-sided `syrSumLaw` tail bound: for EVERY `η ∈ (0, 1]`, `k ≥ 1`, and
`0 ≤ x ≤ min (1/4) (η/4) * k`, `syrSumLaw k (|2k - S| ≥ x) ≤ 2 * exp(-(1 - η) * x^2 / (4 * k))`. -/
theorem syrSumLaw_abs_sharp {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx0 : 0 ≤ x) (hx_hi : x ≤ min (1 / 4 : ℝ) (η / 4) * (k : ℝ)) :
    syrSumLaw k (fun S => x ≤ |2 * (k : ℝ) - (S : ℝ)|) ≤
      2 * Real.exp (-(1 - η) * x ^ 2 / (4 * (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hup := syrSumLaw_upper_sharp hk hx0
  have hlo := syrSumLaw_lower_sharp hη0 hη1 hk hx0 hx_hi
  have hup_le : Real.exp (-(x ^ 2 / (4 * (k : ℝ)))) ≤ Real.exp (-(1 - η) * x ^ 2 / (4 * (k : ℝ))) := by
    refine Real.exp_le_exp.mpr ?_
    have hdiff : -(1 - η) * x ^ 2 / (4 * (k : ℝ)) - -(x ^ 2 / (4 * (k : ℝ))) =
        η * x ^ 2 / (4 * (k : ℝ)) := by ring
    have hnn : 0 ≤ η * x ^ 2 / (4 * (k : ℝ)) := by positivity
    linarith only [hdiff, hnn]
  have hsplit : syrSumLaw k (fun S => x ≤ |2 * (k : ℝ) - (S : ℝ)|) ≤
      syrSumLaw k (fun S => x ≤ 2 * (k : ℝ) - (S : ℝ)) +
      syrSumLaw k (fun S => x ≤ (S : ℝ) - 2 * (k : ℝ)) := by
    conv_lhs => unfold syrSumLaw
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨L, rfl⟩
    have h1 := syrSumLawTrunc_le_syrSumLaw k (fun S : ℕ => x ≤ 2 * (k : ℝ) - (S : ℝ)) L
    have h2 := syrSumLawTrunc_le_syrSumLaw k (fun S : ℕ => x ≤ (S : ℝ) - 2 * (k : ℝ)) L
    unfold syrSumLawTrunc at h1 h2 ⊢
    have hsub : (Finset.range L).filter (fun S : ℕ => x ≤ |2 * (k : ℝ) - (S : ℝ)|) ⊆
        (Finset.range L).filter (fun S : ℕ => x ≤ 2 * (k : ℝ) - (S : ℝ)) ∪
        (Finset.range L).filter (fun S : ℕ => x ≤ (S : ℝ) - 2 * (k : ℝ)) := by
      intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hR, habs⟩
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases le_abs.mp habs with hpos | hneg
      · left; exact ⟨hR, hpos⟩
      · right; exact ⟨hR, by linarith only [hneg]⟩
    have hsum_le : ∑ S ∈ (Finset.range L).filter (fun S : ℕ => x ≤ |2 * (k : ℝ) - (S : ℝ)|), syrSumProb k S ≤
        ∑ S ∈ (Finset.range L).filter (fun S : ℕ => x ≤ 2 * (k : ℝ) - (S : ℝ)), syrSumProb k S +
        ∑ S ∈ (Finset.range L).filter (fun S : ℕ => x ≤ (S : ℝ) - 2 * (k : ℝ)), syrSumProb k S :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => syrSumProb_nonneg k _)
        (sum_union_le_of_nonneg _ _ (syrSumProb_nonneg k))
    linarith only [hsum_le, h1, h2]
  linarith only [hsplit, hup, hup_le, hlo]

/-- Finite-box total weight identity: `∑_{u : Fin k → Fin R} geomTupleWeight u = (1 - (1/2)^R)^k`. -/
private theorem sum_geomTupleWeight_univ (k R : ℕ) :
    ∑ u : Fin k → Fin R, geomTupleWeight u = (1 - (1 / 2 : ℝ) ^ R) ^ k := by
  have hwt : ∀ u : Fin k → Fin R, geomTupleWeight u = ∏ i : Fin k, (1 / 2 : ℝ) ^ ((u i).val + 1) := by
    intro u; unfold geomTupleWeight; rw [Finset.prod_pow_eq_pow_sum]
  simp_rw [hwt]
  have hps := Fintype.prod_sum (fun (_ : Fin k) (j : Fin R) => (1 / 2 : ℝ) ^ (j.val + 1))
  rw [← hps, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1))]
  have h1 : ∀ j : ℕ, (1 / 2 : ℝ) ^ (j + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j := fun j => pow_succ' _ j
  simp_rw [h1, ← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  ring

/-- Finite-box predicate sum upper bound by `syrSumLaw`. -/
private theorem sum_geomTupleWeight_filter_le_syrSumLaw {k : ℕ} (hk : 1 ≤ k) (R : ℕ) (E : ℕ → Prop) :
    ∑ u ∈ (Finset.univ : Finset (Fin k → Fin R)).filter (fun u => E (∑ i : Fin k, ((u i).val + 1))),
      geomTupleWeight u ≤ syrSumLaw k E := by
  set Fset := (Finset.univ : Finset (Fin k → Fin R)).filter (fun u => E (∑ i : Fin k, ((u i).val + 1)))
  have hpart : Fset = ((Finset.range (k * R + 1)).filter E).biUnion
      (fun S => (Finset.univ : Finset (Fin k → Fin R)).filter (fun u => (∑ i : Fin k, ((u i).val + 1)) = S)) := by
    ext u; simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · intro hEu; refine ⟨∑ i : Fin k, ((u i).val + 1), ⟨?_, hEu⟩, rfl⟩
      have hle : ∑ i : Fin k, ((u i).val + 1) ≤ ∑ _i : Fin k, R := Finset.sum_le_sum fun i _ => (u i).isLt
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle; omega
    · rintro ⟨S, ⟨_, hES⟩, hsum⟩; rwa [hsum]
  rw [hpart, Finset.sum_biUnion]
  · refine le_trans ?_ (syrSumLawTrunc_le_syrSumLaw k E (k * R + 1))
    unfold syrSumLawTrunc
    apply Finset.sum_le_sum; intro S _
    set P_big := max R S
    rw [syrSumProb_eq_trunc hk (le_max_right R S)]
    let emb : (Fin k → Fin R) → (Fin k → Fin P_big) :=
      fun u i => ⟨(u i).val, lt_of_lt_of_le (u i).isLt (le_max_left R S)⟩
    have hinj : Function.Injective emb := fun u₁ u₂ h => funext fun i => by
      have hv : (emb u₁ i).val = (emb u₂ i).val := congrArg Fin.val (congrFun h i)
      exact Fin.ext hv
    have hwt_eq : ∀ u : Fin k → Fin R, geomTupleWeight (emb u) = geomTupleWeight u := fun _ => rfl
    have hsub : ((Finset.univ : Finset (Fin k → Fin R)).filter (fun u => (∑ i : Fin k, ((u i).val + 1)) = S)).image emb ⊆
        (Finset.univ : Finset (Fin k → Fin P_big)).filter (fun u => (∑ i : Fin k, ((u i).val + 1)) = S) := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
    calc ∑ u ∈ (Finset.univ : Finset (Fin k → Fin R)).filter (fun u => (∑ i : Fin k, ((u i).val + 1)) = S),
            geomTupleWeight u
        = ∑ v ∈ ((Finset.univ : Finset (Fin k → Fin R)).filter (fun u => (∑ i : Fin k, ((u i).val + 1)) = S)).image emb,
            geomTupleWeight v := by
          rw [Finset.sum_image (fun x _ y _ hxy => hinj hxy)]
          exact Finset.sum_congr rfl fun u _ => (hwt_eq u).symm
      _ ≤ ∑ v ∈ (Finset.univ : Finset (Fin k → Fin P_big)).filter (fun u => (∑ i : Fin k, ((u i).val + 1)) = S),
            geomTupleWeight v :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by unfold geomTupleWeight; positivity
  · intro S₁ _ S₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro u h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

/-- Split `Fin (a + b) → Fin R` into `(Fin a → Fin R) × (Fin b → Fin R)` preserving `geomTupleWeight`
as an exact product! -/
private theorem sum_geomTupleWeight_split (a b R : ℕ)
    (P : (Fin a → Fin R) → Prop) (Q : (Fin b → Fin R) → Prop)
    [DecidablePred P] [DecidablePred Q] :
    ∑ u ∈ (Finset.univ : Finset (Fin (a + b) → Fin R)).filter (fun u =>
        P (fun i : Fin a => u ⟨i.val, by omega⟩) ∧ Q (fun j : Fin b => u ⟨a + j.val, by omega⟩)),
      geomTupleWeight u =
    (∑ u₁ ∈ (Finset.univ : Finset (Fin a → Fin R)).filter P, geomTupleWeight u₁) *
    (∑ u₂ ∈ (Finset.univ : Finset (Fin b → Fin R)).filter Q, geomTupleWeight u₂) := by
  let splitEquiv : (Fin (a + b) → Fin R) ≃ (Fin a → Fin R) × (Fin b → Fin R) :=
    { toFun := fun u => (fun i => u ⟨i.val, by omega⟩, fun j => u ⟨a + j.val, by omega⟩)
      invFun := fun p k => if hk : k.val < a then p.1 ⟨k.val, hk⟩ else p.2 ⟨k.val - a, by omega⟩
      left_inv := fun u => by
        funext k; dsimp only
        split_ifs with hk
        · rfl
        · congr 1; exact Fin.ext (by dsimp only; omega)
      right_inv := fun p => by
        ext i
        · dsimp only; simp [i.isLt]
        · dsimp only; have hna : ¬ (a + i.val < a) := by omega
          simp only [hna, ↓reduceDIte]
          have hfin : (⟨a + i.val - a, by omega⟩ : Fin b) = i := Fin.ext (by dsimp only; omega)
          rw [hfin] }
  have hwt : ∀ u : Fin (a + b) → Fin R,
      geomTupleWeight u =
        geomTupleWeight (splitEquiv u).1 * geomTupleWeight (splitEquiv u).2 := by
    intro u
    unfold geomTupleWeight
    rw [← pow_add]
    congr 1
    rw [Fin.sum_univ_add]
    rfl
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij (fun u _ => splitEquiv u) ?_ ?_ ?_ ?_
  · intro u hu
    rcases Finset.mem_filter.mp hu with ⟨_, hP, hQ⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ⟩⟩
  · intro u₁ _ u₂ _ h; exact splitEquiv.injective h
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    refine ⟨splitEquiv.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, splitEquiv.apply_symm_apply p⟩
    · have := splitEquiv.apply_symm_apply p
      change P (splitEquiv (splitEquiv.symm p)).1
      rw [this]; exact (Finset.mem_filter.mp h1).2
    · have := splitEquiv.apply_symm_apply p
      change Q (splitEquiv (splitEquiv.symm p)).2
      rw [this]; exact (Finset.mem_filter.mp h2).2
  · intro u _; exact hwt u

/-- Prefix sum of `List.ofFn (fun i : Fin m => (u i).val + 1)` equals `∑ i : Fin j, ((u ⟨i, _⟩).val + 1)`. -/
private theorem list_take_ofFn_sum_eq {m j : ℕ} (hj : j ≤ m) (u : Fin m → ℕ) :
    ((List.ofFn u).take j).sum = ∑ i : Fin j, u ⟨i.val, by omega⟩ := by
  have htake : (List.ofFn u).take j = List.ofFn (fun i : Fin j => u ⟨i.val, by omega⟩) := by
    refine List.ext_getElem ?_ fun i h1 h2 => ?_
    · simp [hj]
    · simp
  rw [htake]
  have hsum : ∀ {k : ℕ} (f : Fin k → ℕ), (List.ofFn f).sum = ∑ i : Fin k, f i := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih => intro f; rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]
  exact hsum _

/-- Helper: `syrTupleLawTrunc m P L` is bounded above by the finite-box sum on `Fin m → Fin L` (`m ≥ 1`). -/
private theorem syrTupleLawTrunc_le_box {m : ℕ} (hm : 1 ≤ m) (P : List ℕ → Prop) (L R : ℕ) (hLR : L ≤ R) :
    syrTupleLawTrunc m P L ≤
      ∑ u ∈ (Finset.univ : Finset (Fin m → Fin R)).filter (fun u => P (List.ofFn (fun i : Fin m => (u i).val + 1))),
        geomTupleWeight u := by
  unfold syrTupleLawTrunc
  have hm0 : m ≠ 0 := by omega
  simp only [hm0, ↓reduceIte]
  have hstep : ∀ S ∈ Finset.range L,
      ∑ _u ∈ (Finset.univ : Finset (Fin m → Fin S)).filter
          (fun u => (∑ i : Fin m, ((u i).val + 1)) = S ∧ P (List.ofFn (fun i : Fin m => (u i).val + 1))),
        (1 / 2 : ℝ) ^ S ≤
      ∑ u ∈ (Finset.univ : Finset (Fin m → Fin R)).filter
          (fun u => (∑ i : Fin m, ((u i).val + 1)) = S ∧ P (List.ofFn (fun i : Fin m => (u i).val + 1))),
        geomTupleWeight u := by
    intro S hS
    have hSR : S ≤ R := le_trans (le_of_lt (Finset.mem_range.mp hS)) hLR
    let emb : (Fin m → Fin S) → (Fin m → Fin R) := fun u i => ⟨(u i).val, lt_of_lt_of_le (u i).isLt hSR⟩
    have hinj : Function.Injective emb := fun u₁ u₂ h => funext fun i => by
      have hv : (emb u₁ i).val = (emb u₂ i).val := congrArg Fin.val (congrFun h i)
      exact Fin.ext hv
    have hrew : ∀ u ∈ (Finset.univ : Finset (Fin m → Fin S)).filter
        (fun u => (∑ i : Fin m, ((u i).val + 1)) = S ∧ P (List.ofFn (fun i : Fin m => (u i).val + 1))),
        (1 / 2 : ℝ) ^ S = geomTupleWeight (emb u) := by
      intro u hu; unfold geomTupleWeight; rw [(Finset.mem_filter.mp hu).2.1]
    rw [Finset.sum_congr rfl hrew, ← Finset.sum_image (f := geomTupleWeight) (fun x _ y _ hxy => hinj hxy)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by unfold geomTupleWeight; positivity
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
  refine le_trans (Finset.sum_le_sum hstep) ?_
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by unfold geomTupleWeight; positivity
    intro u hu
    rcases Finset.mem_biUnion.mp hu with ⟨S, _, hSu⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hSu).2.2⟩
  · intro S₁ _ S₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro u h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)

/-- **Core One-Sided Finite-Sum Ottaviani Maximal Inequality (General Sign `sgn ∈ {1, -1}`)**:
for EVERY `m ≥ 1`, `a : ℝ`, and `sgn : ℝ` with `sgn = 1 ∨ sgn = -1`:
`syrTupleLaw m (∃ j ∈ [1, m], a + 16 √m ≤ sgn * (2j - (u.take j).sum))`
`≤ 4 * syrSumLaw m (a ≤ sgn * (2m - S))`! -/
private theorem syrTupleLaw_ottaviani_signed {m : ℕ} (hm : 1 ≤ m) (a : ℝ) {sgn : ℝ}
    (hsgn : sgn = 1 ∨ sgn = -1) :
    syrTupleLaw m (fun u => ∃ j ∈ Finset.Icc 1 m,
        a + 16 * Real.sqrt (m : ℝ) ≤ sgn * (2 * (j : ℝ) - ((u.take j).sum : ℝ))) ≤
      4 * syrSumLaw m (fun S => a ≤ sgn * (2 * (m : ℝ) - (S : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  set b : ℝ := 16 * Real.sqrt (m : ℝ)
  have hb_pos : 0 < b := by positivity
  -- Tail probability of `sgn * (2 r - S_r) < -b` is `≤ 1 / 2` for EVERY `1 ≤ r ≤ m`!
  have htail_half : ∀ r : ℕ, 1 ≤ r → r ≤ m →
      syrSumLaw r (fun S => sgn * (2 * (r : ℝ) - (S : ℝ)) < -b) ≤ 1 / 2 := by
    intro r hr1 hrm
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
    have hrmR : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hrm
    have he_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
    have hexp_neg1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) he_ge2
    rcases hsgn with rfl | rfl
    · have hmono : syrSumLaw r (fun S => 1 * (2 * (r : ℝ) - (S : ℝ)) < -b) ≤
          syrSumLaw r (fun S => b ≤ (S : ℝ) - 2 * (r : ℝ)) :=
        syrSumLaw_mono r fun S hS => by linarith only [hS]
      refine le_trans hmono (le_trans (syrSumLaw_lower_global hr1 hb_pos.le) (le_trans ?_ hexp_neg1))
      refine Real.exp_le_exp.mpr ?_
      have h1 : 1 ≤ b ^ 2 / (8 * (r : ℝ)) := by
        rw [one_le_div (by positivity)]
        have hb2 : b ^ 2 = 256 * (m : ℝ) := by dsimp only [b]; rw [mul_pow, Real.sq_sqrt hm_pos.le]; norm_num
        linarith only [hb2, hrmR, hr_pos]
      have h2 : 1 ≤ b / 16 := by
        dsimp only [b]; rw [show 16 * Real.sqrt (m : ℝ) / 16 = Real.sqrt (m : ℝ) by ring]
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hm)
      have hmin : 1 ≤ min (b ^ 2 / (8 * (r : ℝ))) (b / 16) := le_min h1 h2
      linarith only [hmin]
    · have hmono : syrSumLaw r (fun S => (-1) * (2 * (r : ℝ) - (S : ℝ)) < -b) ≤
          syrSumLaw r (fun S => b ≤ 2 * (r : ℝ) - (S : ℝ)) :=
        syrSumLaw_mono r fun S hS => by linarith only [hS]
      refine le_trans hmono (le_trans (syrSumLaw_upper_sharp hr1 hb_pos.le) (le_trans ?_ hexp_neg1))
      refine Real.exp_le_exp.mpr ?_
      have h1 : 1 ≤ b ^ 2 / (4 * (r : ℝ)) := by
        rw [one_le_div (by positivity)]
        have hb2 : b ^ 2 = 256 * (m : ℝ) := by dsimp only [b]; rw [mul_pow, Real.sq_sqrt hm_pos.le]; norm_num
        linarith only [hb2, hrmR, hr_pos]
      linarith only [h1]
  unfold syrTupleLaw
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨L, rfl⟩
  -- Pick `R ≥ L` large enough that `(1 - (1/2)^R)^m ≥ 3 / 4` (e.g. `R = max L (4 * m + 4)`):
  set R : ℕ := max L (4 * m + 4)
  have hLR : L ≤ R := le_max_left _ _
  have hpow_ge : (3 / 4 : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ R) ^ m := by
    have h2R : 4 * (m : ℝ) ≤ (2 : ℝ) ^ R := by
      have hnat : 4 * m ≤ 2 ^ R := by
        have hlt : R < 2 ^ R := Nat.lt_two_pow_self
        have : 4 * m + 4 ≤ R := le_max_right _ _
        omega
      exact_mod_cast hnat
    have hinv : (1 / 2 : ℝ) ^ R ≤ 1 / (4 * (m : ℝ)) := by
      rw [one_div_pow, one_div_le_one_div (by positivity) (by positivity)]
      exact h2R
    have hhalf_le1 : (1 / 2 : ℝ) ^ R ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hbern := one_add_mul_le_pow (by linarith only [hhalf_le1] : (-2 : ℝ) ≤ -((1 / 2 : ℝ) ^ R)) m
    have hmul : (m : ℝ) * ((1 / 2 : ℝ) ^ R) ≤ 1 / 4 := by
      calc (m : ℝ) * ((1 / 2 : ℝ) ^ R) ≤ (m : ℝ) * (1 / (4 * (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hinv hm_pos.le
        _ = 1 / 4 := by field_simp [hm_pos.ne']
    have hrew : (1 : ℝ) + -((1 / 2 : ℝ) ^ R) = 1 - (1 / 2 : ℝ) ^ R := by ring
    rw [hrew] at hbern
    linarith only [hbern, hmul]
  -- Bound `syrTupleLawTrunc` by the finite-box probability on `Fin m → Fin R`:
  refine le_trans (syrTupleLawTrunc_le_box hm _ L R hLR) ?_
  -- Partition the box event `G` by the FIRST hitting time `j ∈ Finset.Icc 1 m`:
  let G : Finset (Fin m → Fin R) := (Finset.univ : Finset (Fin m → Fin R)).filter (fun u =>
    ∃ j ∈ Finset.Icc 1 m, a + b ≤ sgn * (2 * (j : ℝ) - ((List.ofFn (fun i : Fin m => (u i).val + 1)).take j).sum))
  let F : ℕ → Finset (Fin m → Fin R) := fun j =>
    (Finset.univ : Finset (Fin m → Fin R)).filter (fun u =>
      (∀ i ∈ Finset.Ico 1 j, sgn * (2 * (i : ℝ) - ((List.ofFn (fun t : Fin m => (u t).val + 1)).take i).sum) < a + b) ∧
      a + b ≤ sgn * (2 * (j : ℝ) - ((List.ofFn (fun t : Fin m => (u t).val + 1)).take j).sum))
  have hG_eq : G = (Finset.Icc 1 m).biUnion F := by
    ext u; simp only [G, F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨j₀, hj₀, hhit⟩
      have hex : ∃ j : ℕ, 1 ≤ j ∧ j ≤ m ∧
          a + b ≤ sgn * (2 * (j : ℝ) - ((List.ofFn (fun t : Fin m => (u t).val + 1)).take j).sum) :=
        ⟨j₀, (Finset.mem_Icc.mp hj₀).1, (Finset.mem_Icc.mp hj₀).2, hhit⟩
      let j := Nat.find hex
      have hj_spec := Nat.find_spec hex
      refine ⟨j, Finset.mem_Icc.mpr ⟨hj_spec.1, hj_spec.2.1⟩, ?_, hj_spec.2.2⟩
      intro i hi
      rcases Finset.mem_Ico.mp hi with ⟨hi1, hij⟩
      by_contra hge; push Not at hge
      exact Nat.find_min hex hij ⟨hi1, by omega, hge⟩
    · rintro ⟨j, hj, _, hhit⟩; exact ⟨j, hj, hhit⟩
  have hF_disj : Set.PairwiseDisjoint (Finset.Icc 1 m : Set ℕ) F := by
    intro j₁ hj₁ j₂ hj₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨hmin1, hhit1⟩
    rcases h2 with ⟨hmin2, hhit2⟩
    have hj1_lo : 1 ≤ j₁ := (Finset.mem_Icc.mp (Finset.mem_coe.mp hj₁)).1
    have hj2_lo : 1 ≤ j₂ := (Finset.mem_Icc.mp (Finset.mem_coe.mp hj₂)).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith only [hhit1, hmin2 j₁ (Finset.mem_Ico.mpr ⟨hj1_lo, hlt⟩)]
    · linarith only [hhit2, hmin1 j₂ (Finset.mem_Ico.mpr ⟨hj2_lo, hgt⟩)]
  -- For each `j ∈ Icc 1 m`, `(1/4) * ∑_{u ∈ F j} w(u) ≤ ∑_{u ∈ F j ∩ {W_m ≥ a}} w(u)`!
  let Mset : Finset (Fin m → Fin R) := (Finset.univ : Finset (Fin m → Fin R)).filter (fun u =>
    a ≤ sgn * (2 * (m : ℝ) - ((∑ i : Fin m, ((u i).val + 1) : ℕ) : ℝ)))
  have hstep_j : ∀ j ∈ Finset.Icc 1 m,
      (1 / 4 : ℝ) * ∑ u ∈ F j, geomTupleWeight u ≤
      ∑ u ∈ F j ∩ Mset, geomTupleWeight u := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
    set r : ℕ := m - j
    have hjr : j + r = m := by omega
    -- Transport `Fin m → Fin R` to `Fin (j + r) → Fin R` via `Fin.cast`:
    let castEquiv : (Fin (j + r) → Fin R) ≃ (Fin m → Fin R) :=
      Equiv.arrowCongr (finCongr hjr) (Equiv.refl (Fin R))
    have hcast_wt : ∀ v : Fin (j + r) → Fin R, geomTupleWeight (castEquiv v) = geomTupleWeight v := by
      intro v; unfold geomTupleWeight; congr 1
      exact Fintype.sum_equiv (finCongr hjr).symm _ _ (fun _ => rfl)
    let P_pref : (Fin j → Fin R) → Prop := fun u₁ =>
      (∀ (i : ℕ) (hi : i ∈ Finset.Ico 1 j),
        sgn * (2 * (i : ℝ) - ((∑ t : Fin i, ((u₁ ⟨t.val, lt_trans t.isLt (Finset.mem_Ico.mp hi).2⟩).val + 1) : ℕ) : ℝ)) < a + b) ∧
      a + b ≤ sgn * (2 * (j : ℝ) - ((∑ t : Fin j, ((u₁ t).val + 1) : ℕ) : ℝ))
    let Q_tail : (Fin r → Fin R) → Prop := fun u₂ =>
      -b ≤ sgn * (2 * (r : ℝ) - ((∑ t : Fin r, ((u₂ t).val + 1) : ℕ) : ℝ))
    -- Exact match between `F j` and `P_pref × True`, and subset of `F j ∩ Mset` containing `P_pref × Q_tail`!
    have hFj_eq : ∑ u ∈ F j, geomTupleWeight u =
        (∑ u₁ ∈ (Finset.univ : Finset (Fin j → Fin R)).filter P_pref, geomTupleWeight u₁) *
        (1 - (1 / 2 : ℝ) ^ R) ^ r := by
      rw [← sum_geomTupleWeight_univ r R]
      have htrue : (Finset.univ : Finset (Fin r → Fin R)) = (Finset.univ : Finset (Fin r → Fin R)).filter (fun _ => True) := by
        ext; simp
      rw [htrue, ← sum_geomTupleWeight_split j r R P_pref (fun _ => True)]
      refine Finset.sum_bij (fun u _ => castEquiv.symm u) ?_ ?_ ?_ ?_
      · intro u hu
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        rcases hu with ⟨hmin, hhit⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_⟩, trivial⟩
        · intro i hi
          have him : i ≤ m := by have := (Finset.mem_Ico.mp hi).2; omega
          have hsum := list_take_ofFn_sum_eq him (fun t : Fin m => (u t).val + 1)
          have h0 := hmin i hi
          rw [hsum] at h0; exact h0
        · have hsum := list_take_ofFn_sum_eq hjm (fun t : Fin m => (u t).val + 1)
          rw [hsum] at hhit; exact hhit
      · intro u₁ _ u₂ _ h; exact castEquiv.symm.injective h
      · intro v hv
        rcases Finset.mem_filter.mp hv with ⟨_, ⟨hmin, hhit⟩, _⟩
        refine ⟨castEquiv v, ?_, castEquiv.symm_apply_apply v⟩
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · intro i hi
          have him : i ≤ m := by have := (Finset.mem_Ico.mp hi).2; omega
          rw [list_take_ofFn_sum_eq him]; exact hmin i hi
        · rw [list_take_ofFn_sum_eq hjm]; exact hhit
      · intro u _
        have := hcast_wt (castEquiv.symm u)
        rw [castEquiv.apply_symm_apply] at this; exact this
    have hFjM_ge :
        (∑ u₁ ∈ (Finset.univ : Finset (Fin j → Fin R)).filter P_pref, geomTupleWeight u₁) *
        (∑ u₂ ∈ (Finset.univ : Finset (Fin r → Fin R)).filter Q_tail, geomTupleWeight u₂) ≤
        ∑ u ∈ F j ∩ Mset, geomTupleWeight u := by
      rw [← sum_geomTupleWeight_split j r R P_pref Q_tail]
      let S_PQ := (Finset.univ : Finset (Fin (j + r) → Fin R)).filter (fun v =>
        P_pref (fun i : Fin j => v ⟨i.val, by omega⟩) ∧ Q_tail (fun t : Fin r => v ⟨j + t.val, by omega⟩))
      have himg_sub : S_PQ.image castEquiv ⊆ F j ∩ Mset := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
        rcases Finset.mem_filter.mp hv with ⟨_, ⟨hmin, hhit⟩, htail⟩
        refine Finset.mem_inter.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, ?_⟩
          · intro i hi
            have him : i ≤ m := by have := (Finset.mem_Ico.mp hi).2; omega
            rw [list_take_ofFn_sum_eq him]; exact hmin i hi
          · rw [list_take_ofFn_sum_eq hjm]; exact hhit
        · -- Show `∑_{Fin m} = ∑_{Fin j} + ∑_{Fin r}`!
          have hsum_split : (∑ i : Fin m, ((castEquiv v i).val + 1)) =
              (∑ i : Fin j, ((v ⟨i.val, by omega⟩).val + 1)) +
              (∑ t : Fin r, ((v ⟨j + t.val, by omega⟩).val + 1)) := by
            have h1 : (∑ i : Fin m, ((castEquiv v i).val + 1)) =
                ∑ i : Fin (j + r), ((v i).val + 1) :=
              Fintype.sum_equiv (finCongr hjr).symm _ _ (fun _ => rfl)
            rw [h1, Fin.sum_univ_add]; rfl
          rw [hsum_split, Nat.cast_add]
          have hm_cast : (m : ℝ) = (j : ℝ) + (r : ℝ) := by exact_mod_cast hjr.symm
          rw [hm_cast]
          have halg : sgn * (2 * ((j : ℝ) + (r : ℝ)) -
              (((∑ i : Fin j, ((v ⟨i.val, by omega⟩).val + 1) : ℕ) : ℝ) +
               ((∑ t : Fin r, ((v ⟨j + t.val, by omega⟩).val + 1) : ℕ) : ℝ))) =
              sgn * (2 * (j : ℝ) - ((∑ i : Fin j, ((v ⟨i.val, by omega⟩).val + 1) : ℕ) : ℝ)) +
              sgn * (2 * (r : ℝ) - ((∑ t : Fin r, ((v ⟨j + t.val, by omega⟩).val + 1) : ℕ) : ℝ)) := by ring
          linarith only [hhit, htail, halg]
      calc ∑ v ∈ S_PQ, geomTupleWeight v
          = ∑ u ∈ S_PQ.image castEquiv, geomTupleWeight u := by
            rw [Finset.sum_image (fun x _ y _ h => castEquiv.injective h)]
            exact Finset.sum_congr rfl fun v _ => (hcast_wt v).symm
        _ ≤ ∑ u ∈ F j ∩ Mset, geomTupleWeight u :=
            Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => by unfold geomTupleWeight; positivity
    -- Bound the second factor `∑_{u₂ ∈ Q_tail} w(u₂) ≥ (1 / 4) * (1 - (1/2)^R)^r`!
    have hQ_ge : (1 / 4 : ℝ) * (1 - (1 / 2 : ℝ) ^ R) ^ r ≤
        ∑ u₂ ∈ (Finset.univ : Finset (Fin r → Fin R)).filter Q_tail, geomTupleWeight u₂ := by
      have h1r_ge : (3 / 4 : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ R) ^ r := by
        have hbase_le1 : 1 - (1 / 2 : ℝ) ^ R ≤ 1 := by linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) R]
        have hbase_nn : 0 ≤ 1 - (1 / 2 : ℝ) ^ R := by
          have : (1 / 2 : ℝ) ^ R ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          linarith only [this]
        exact le_trans hpow_ge (pow_le_pow_of_le_one hbase_nn hbase_le1 (by omega : r ≤ m))
      have h1r_le1 : (1 - (1 / 2 : ℝ) ^ R) ^ r ≤ 1 :=
        pow_le_one₀ (by linarith only [show (1 / 2 : ℝ) ^ R ≤ 1 from pow_le_one₀ (by norm_num) (by norm_num)])
          (by linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) R])
      rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
      · have hallQ : (Finset.univ : Finset (Fin r → Fin R)).filter Q_tail = Finset.univ := by
          ext u₂
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Q_tail]
          have hsum0 : (∑ t : Fin r, ((u₂ t).val + 1)) = 0 :=
            Finset.sum_eq_zero fun t _ => absurd t.isLt (by omega)
          rw [hsum0, hr0]; norm_num; linarith only [hb_pos]
        rw [hallQ, sum_geomTupleWeight_univ]
        have hnn : 0 ≤ (1 - (1 / 2 : ℝ) ^ R) ^ r := by linarith only [h1r_ge]
        linarith only [hnn]
      · have hcompl :
            ∑ u₂ ∈ (Finset.univ : Finset (Fin r → Fin R)).filter Q_tail, geomTupleWeight u₂ +
            ∑ u₂ ∈ (Finset.univ : Finset (Fin r → Fin R)).filter (fun u₂ => ¬ Q_tail u₂), geomTupleWeight u₂ =
            (1 - (1 / 2 : ℝ) ^ R) ^ r := by
          rw [← sum_geomTupleWeight_univ r R, Finset.sum_filter_add_sum_filter_not]
        have hbad_le :
            ∑ u₂ ∈ (Finset.univ : Finset (Fin r → Fin R)).filter (fun u₂ => ¬ Q_tail u₂), geomTupleWeight u₂ ≤ 1 / 2 := by
          have hfilt : (Finset.univ : Finset (Fin r → Fin R)).filter (fun u₂ => ¬ Q_tail u₂) =
              (Finset.univ : Finset (Fin r → Fin R)).filter (fun u₂ =>
                sgn * (2 * (r : ℝ) - ((∑ t : Fin r, ((u₂ t).val + 1) : ℕ) : ℝ)) < -b) := by
            ext u₂; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q_tail, not_le]
          rw [hfilt]
          exact le_trans (sum_geomTupleWeight_filter_le_syrSumLaw hr_pos R
            (fun S => sgn * (2 * (r : ℝ) - (S : ℝ)) < -b)) (htail_half r hr_pos (by omega))
        linarith only [hcompl, hbad_le, h1r_ge, h1r_le1]
    rw [hFj_eq]
    have hP_nn : 0 ≤ ∑ u₁ ∈ (Finset.univ : Finset (Fin j → Fin R)).filter P_pref, geomTupleWeight u₁ :=
      Finset.sum_nonneg fun _ _ => by unfold geomTupleWeight; positivity
    have hmul := mul_le_mul_of_nonneg_left hQ_ge hP_nn
    linarith only [hmul, hFjM_ge]
  -- Sum over `j ∈ Finset.Icc 1 m`!
  have hsum_all : (1 / 4 : ℝ) * ∑ u ∈ G, geomTupleWeight u ≤ ∑ u ∈ Mset, geomTupleWeight u := by
    rw [hG_eq, Finset.sum_biUnion hF_disj, Finset.mul_sum]
    have h1 : ∑ j ∈ Finset.Icc 1 m, (1 / 4 : ℝ) * ∑ u ∈ F j, geomTupleWeight u ≤
        ∑ j ∈ Finset.Icc 1 m, ∑ u ∈ F j ∩ Mset, geomTupleWeight u :=
      Finset.sum_le_sum hstep_j
    have hdisjM : Set.PairwiseDisjoint (Finset.Icc 1 m : Set ℕ) (fun j => F j ∩ Mset) :=
      fun j₁ hj₁ j₂ hj₂ hne =>
        Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hF_disj hj₁ hj₂ hne)
    rw [← Finset.sum_biUnion hdisjM] at h1
    refine le_trans h1 (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by unfold geomTupleWeight; positivity)
    intro u hu
    rcases Finset.mem_biUnion.mp hu with ⟨_, _, h2⟩
    exact (Finset.mem_inter.mp h2).2
  have hM_le : ∑ u ∈ Mset, geomTupleWeight u ≤ syrSumLaw m (fun S => a ≤ sgn * (2 * (m : ℝ) - (S : ℝ))) :=
    sum_geomTupleWeight_filter_le_syrSumLaw hm R (fun S => a ≤ sgn * (2 * (m : ℝ) - (S : ℝ)))
  linarith only [hsum_all, hM_le]

/-- **Sharp-Constant Ottaviani Maximal Inequality (Upper Tail)**:
`syrTupleLaw m (∃ j ∈ [1, m], a + 16 √m ≤ 2j - (u.take j).sum) ≤ 4 * syrSumLaw m (a ≤ 2m - S)`. -/
theorem syrTupleLaw_ottaviani_upper {m : ℕ} (hm : 1 ≤ m) (a : ℝ) :
    syrTupleLaw m (fun u => ∃ j ∈ Finset.Icc 1 m,
        a + 16 * Real.sqrt (m : ℝ) ≤ 2 * (j : ℝ) - ((u.take j).sum : ℝ)) ≤
      4 * syrSumLaw m (fun S => a ≤ 2 * (m : ℝ) - (S : ℝ)) := by
  simpa only [one_mul] using syrTupleLaw_ottaviani_signed hm a (Or.inl rfl)

/-- **Sharp-Constant Ottaviani Maximal Inequality (Lower Tail)**:
`syrTupleLaw m (∃ j ∈ [1, m], a + 16 √m ≤ (u.take j).sum - 2j) ≤ 4 * syrSumLaw m (a ≤ S - 2m)`. -/
theorem syrTupleLaw_ottaviani_lower {m : ℕ} (hm : 1 ≤ m) (a : ℝ) :
    syrTupleLaw m (fun u => ∃ j ∈ Finset.Icc 1 m,
        a + 16 * Real.sqrt (m : ℝ) ≤ ((u.take j).sum : ℝ) - 2 * (j : ℝ)) ≤
      4 * syrSumLaw m (fun S => a ≤ (S : ℝ) - 2 * (m : ℝ)) := by
  have h := syrTupleLaw_ottaviani_signed hm a (Or.inr rfl)
  have hrew : ∀ x y : ℝ, (-1 : ℝ) * (x - y) = y - x := fun _ _ => by ring
  simpa only [hrew] using h

/-- Finite union bound for `syrTupleLaw`: `syrTupleLaw m (P ∨ Q) ≤ syrTupleLaw m P + syrTupleLaw m Q`. -/
theorem syrTupleLaw_or_le_add {m : ℕ} (hm : 1 ≤ m) (P Q : List ℕ → Prop) :
    syrTupleLaw m (fun u => P u ∨ Q u) ≤ syrTupleLaw m P + syrTupleLaw m Q := by
  have hbdd : ∀ R : List ℕ → Prop, BddAbove (Set.range (syrTupleLawTrunc m R)) := by
    intro R
    refine ⟨1, ?_⟩
    rintro _ ⟨K, rfl⟩
    unfold syrTupleLawTrunc
    have hm0 : m ≠ 0 := by omega
    simp only [hm0, ↓reduceIte]
    refine le_trans (Finset.sum_le_sum fun S _ => ?_) (sum_syrSumProb_le_one m K)
    rw [syrSumProb_eq_trunc hm (le_refl S)]
    have hwt : ∀ u ∈ (Finset.univ : Finset (Fin m → Fin S)).filter
        (fun u => (∑ i : Fin m, ((u i).val + 1)) = S ∧ R (List.ofFn (fun i : Fin m => (u i).val + 1))),
        (1 / 2 : ℝ) ^ S = geomTupleWeight u := fun u hu => by
      unfold geomTupleWeight; rw [(Finset.mem_filter.mp hu).2.1]
    rw [Finset.sum_congr rfl hwt]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.1⟩)
      fun _ _ _ => by unfold geomTupleWeight; positivity
  unfold syrTupleLaw
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨L, rfl⟩
  have hle1 : syrTupleLawTrunc m P L ≤ sSup (Set.range (syrTupleLawTrunc m P)) := le_csSup (hbdd P) ⟨L, rfl⟩
  have hle2 : syrTupleLawTrunc m Q L ≤ sSup (Set.range (syrTupleLawTrunc m Q)) := le_csSup (hbdd Q) ⟨L, rfl⟩
  have htrunc : syrTupleLawTrunc m (fun u => P u ∨ Q u) L ≤
      syrTupleLawTrunc m P L + syrTupleLawTrunc m Q L := by
    unfold syrTupleLawTrunc
    have hm0 : m ≠ 0 := by omega
    simp only [hm0, ↓reduceIte, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun S _ => ?_
    have hsub : (Finset.univ : Finset (Fin m → Fin S)).filter
        (fun u => (∑ i : Fin m, ((u i).val + 1)) = S ∧ (P (List.ofFn (fun i : Fin m => (u i).val + 1)) ∨
          Q (List.ofFn (fun i : Fin m => (u i).val + 1)))) ⊆
        (Finset.univ : Finset (Fin m → Fin S)).filter
          (fun u => (∑ i : Fin m, ((u i).val + 1)) = S ∧ P (List.ofFn (fun i : Fin m => (u i).val + 1))) ∪
        (Finset.univ : Finset (Fin m → Fin S)).filter
          (fun u => (∑ i : Fin m, ((u i).val + 1)) = S ∧ Q (List.ofFn (fun i : Fin m => (u i).val + 1))) := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨_, hsum, hP | hQ⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum, hP⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum, hQ⟩)
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
      (sum_union_le_of_nonneg _ _ (fun _ => by positivity))
  linarith only [htrunc, hle1, hle2]

/-- **Sharp-Constant Two-Sided Ottaviani Maximal Inequality**:
`syrTupleLaw m (∃ j ∈ [1, m], a + 16 √m ≤ |2j - (u.take j).sum|) ≤ 4 P(2m - S ≥ a) + 4 P(S - 2m ≥ a)`. -/
theorem syrTupleLaw_ottaviani_abs {m : ℕ} (hm : 1 ≤ m) (a : ℝ) :
    syrTupleLaw m (fun u => ∃ j ∈ Finset.Icc 1 m,
        a + 16 * Real.sqrt (m : ℝ) ≤ |2 * (j : ℝ) - ((u.take j).sum : ℝ)|) ≤
      4 * syrSumLaw m (fun S => a ≤ 2 * (m : ℝ) - (S : ℝ)) +
      4 * syrSumLaw m (fun S => a ≤ (S : ℝ) - 2 * (m : ℝ)) := by
  have hmono : syrTupleLaw m (fun u => ∃ j ∈ Finset.Icc 1 m,
        a + 16 * Real.sqrt (m : ℝ) ≤ |2 * (j : ℝ) - ((u.take j).sum : ℝ)|) ≤
      syrTupleLaw m (fun u =>
        (∃ j ∈ Finset.Icc 1 m, a + 16 * Real.sqrt (m : ℝ) ≤ 2 * (j : ℝ) - ((u.take j).sum : ℝ)) ∨
        (∃ j ∈ Finset.Icc 1 m, a + 16 * Real.sqrt (m : ℝ) ≤ ((u.take j).sum : ℝ) - 2 * (j : ℝ))) := by
    refine syrTupleLaw_mono m fun u hu => ?_
    rcases hu with ⟨j, hj, habs⟩
    rcases le_abs.mp habs with hpos | hneg
    · exact Or.inl ⟨j, hj, hpos⟩
    · exact Or.inr ⟨j, hj, by linarith only [hneg]⟩
  have hor := syrTupleLaw_or_le_add hm
    (fun u => ∃ j ∈ Finset.Icc 1 m, a + 16 * Real.sqrt (m : ℝ) ≤ 2 * (j : ℝ) - ((u.take j).sum : ℝ))
    (fun u => ∃ j ∈ Finset.Icc 1 m, a + 16 * Real.sqrt (m : ℝ) ≤ ((u.take j).sum : ℝ) - 2 * (j : ℝ))
  linarith only [hmono, hor, syrTupleLaw_ottaviani_upper hm a, syrTupleLaw_ottaviani_lower hm a]

/-- **Elementary Gaussian Mills Ratio Lower Bound (`one_sub_gaussianCDF_ge`)**:
for EVERY `z ≥ 0`, `(1 / (27 * (z + 1))) * exp(-z^2 / 2) ≤ 1 - gaussianCDF z`! -/
theorem one_sub_gaussianCDF_ge {z : ℝ} (hz : 0 ≤ z) :
    (1 / (27 * (z + 1))) * Real.exp (-(z ^ 2 / 2)) ≤ 1 - gaussianCDF z := by
  set h : ℝ := 1 / (z + 1)
  have hh_pos : 0 < h := div_pos one_pos (by linarith only [hz])
  have hz_lt : z < z + h := by linarith only [hh_pos]
  have hcont : ContinuousOn gaussianCDF (Set.Icc z (z + h)) := gaussianCDF_continuous.continuousOn
  have hdiff : ∀ x ∈ Set.Ioo z (z + h), HasDerivAt gaussianCDF (gaussianPDF x) x :=
    fun x _ => hasDerivAt_gaussianCDF x
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope gaussianCDF gaussianPDF hz_lt hcont hdiff
  have hdiff_eq : gaussianCDF (z + h) - gaussianCDF z = h * gaussianPDF ξ := by
    have h1 : z + h - z = h := by ring
    rw [h1] at hslope
    field_simp [hh_pos.ne'] at hslope ⊢
    linarith only [hslope]
  have hcdf_le1 : gaussianCDF (z + h) ≤ 1 := (gaussianCDF_pos_and_lt_one (z + h)).2.le
  have hξ_nn : 0 ≤ ξ := by linarith only [hz, hξ.1]
  have hξ_le : ξ ≤ z + h := hξ.2.le
  have hpdf_ge : gaussianPDF (z + h) ≤ gaussianPDF ξ := by
    unfold gaussianPDF
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith only [hξ_nn, hξ_le]
  have hsq_le : (z + h) ^ 2 / 2 ≤ z ^ 2 / 2 + 2 := by
    have hzh : z * h ≤ 1 := by
      dsimp only [h]; rw [mul_one_div, div_le_one (by linarith only [hz])]; linarith only [hz]
    have hh2 : h ^ 2 ≤ 1 := by
      have hh1 : h ≤ 1 := by dsimp only [h]; rw [div_le_one (by linarith only [hz])]; linarith only [hz]
      nlinarith only [hh_pos, hh1]
    nlinarith only [hzh, hh2]
  have hrt2pi_le3 : Real.sqrt (2 * Real.pi) ≤ 3 := by
    rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith only [Real.pi_lt_four])
  have he2_le9 : Real.exp 2 ≤ 9 := by
    have he1 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith only [he1, he2, Real.exp_pos 1]
  have hexp_ge : (1 / 9 : ℝ) * Real.exp (-(z ^ 2 / 2)) ≤ Real.exp (-((z + h) ^ 2 / 2)) := by
    have h1 : Real.exp (-(z ^ 2 / 2) - 2) ≤ Real.exp (-((z + h) ^ 2 / 2)) :=
      Real.exp_le_exp.mpr (by linarith only [hsq_le])
    have h2 : Real.exp (-(z ^ 2 / 2) - 2) = (Real.exp 2)⁻¹ * Real.exp (-(z ^ 2 / 2)) := by
      rw [sub_eq_add_neg, Real.exp_add, mul_comm, Real.exp_neg 2]
    have h3 : (1 / 9 : ℝ) ≤ (Real.exp 2)⁻¹ := by
      rw [one_div]; exact inv_anti₀ (Real.exp_pos 2) he2_le9
    linarith only [h1, h2, mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-(z ^ 2 / 2))).le]
  have hpdf_lb : (1 / 27 : ℝ) * Real.exp (-(z ^ 2 / 2)) ≤ gaussianPDF (z + h) := by
    unfold gaussianPDF
    have hinv3 : (1 / 3 : ℝ) ≤ 1 / Real.sqrt (2 * Real.pi) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) hrt2pi_le3
    have hmul := mul_le_mul hinv3 hexp_ge (by positivity) (by positivity)
    linarith only [hmul]
  have hstep : h * ((1 / 27 : ℝ) * Real.exp (-(z ^ 2 / 2))) ≤ 1 - gaussianCDF z := by
    have h1 : h * ((1 / 27 : ℝ) * Real.exp (-(z ^ 2 / 2))) ≤ h * gaussianPDF ξ :=
      mul_le_mul_of_nonneg_left (le_trans hpdf_lb hpdf_ge) hh_pos.le
    linarith only [h1, hdiff_eq, hcdf_le1]
  have hrew : h * ((1 / 27 : ℝ) * Real.exp (-(z ^ 2 / 2))) =
      (1 / (27 * (z + 1))) * Real.exp (-(z ^ 2 / 2)) := by
    dsimp only [h]; field_simp [(show z + 1 ≠ 0 by linarith only [hz])]
  linarith only [hstep, hrew]

/-- Symmetric lower-tail Mills ratio bound: for EVERY `z ≥ 0`,
`(1 / (27 * (z + 1))) * exp(-z^2 / 2) ≤ gaussianCDF (-z)`. -/
theorem gaussianCDF_neg_ge {z : ℝ} (hz : 0 ≤ z) :
    (1 / (27 * (z + 1))) * Real.exp (-(z ^ 2 / 2)) ≤ gaussianCDF (-z) := by
  rw [gaussianCDF_neg]; exact one_sub_gaussianCDF_ge hz

end SharpMGFAndOttaviani


/-!
## 2. Unconditional Upper LIL (`≤ 1 + ε`) All the Way to `⌊c log X⌋` (`0 < c < 1 / log(4/3)`)
-/

section UpperLIL

/-- Centered Syracuse walk LIL normalization `√(4 j log(log j))` (`Var(2 - G) = 2`). -/
noncomputable def walkLILScale (j : ℕ) : ℝ :=
  Real.sqrt (4 * (j : ℝ) * Real.log (Real.log (j : ℝ)))

/-- Log-orbit Syracuse LIL normalization `σ_syr * √(2 j log(log j))` with `σ_syr = √2 * log 2`. -/
noncomputable def syrLILScale (j : ℕ) : ℝ :=
  Real.sqrt 2 * Real.log 2 * Real.sqrt (2 * (j : ℝ) * Real.log (Real.log (j : ℝ)))

/-- Centered Syracuse log-orbit drift `log(Syr^j(stripTwos n)) - log n + j * log(4/3)`. -/
noncomputable def syrDrift (j n : ℕ) : ℝ :=
  Real.log (syracuseIter j (stripTwos n) : ℝ) - Real.log (n : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)

/-- Normalized LIL ratio `syrDrift j n / syrLILScale j`. -/
noncomputable def syrLILRatio (j n : ℕ) : ℝ :=
  syrDrift j n / syrLILScale j

/-- Maximum LIL ratio over `j ∈ [m₀, m₁]`. -/
noncomputable def syrLILMax (m₀ m₁ n : ℕ) : ℝ :=
  if h : m₀ ≤ m₁ then
    (Finset.Icc m₀ m₁).sup' ⟨m₀, Finset.mem_Icc.mpr ⟨le_rfl, h⟩⟩ (fun j => syrLILRatio j n)
  else 0

/-- Minimum LIL ratio over `j ∈ [m₀, m₁]`. -/
noncomputable def syrLILMin (m₀ m₁ n : ℕ) : ℝ :=
  if h : m₀ ≤ m₁ then
    (Finset.Icc m₀ m₁).inf' ⟨m₀, Finset.mem_Icc.mpr ⟨le_rfl, h⟩⟩ (fun j => syrLILRatio j n)
  else 0

/-- Maximum absolute LIL ratio over `j ∈ [m₀, m₁]`. -/
noncomputable def syrLILAbsMax (m₀ m₁ n : ℕ) : ℝ :=
  if h : m₀ ≤ m₁ then
    (Finset.Icc m₀ m₁).sup' ⟨m₀, Finset.mem_Icc.mpr ⟨le_rfl, h⟩⟩ (fun j => |syrLILRatio j n|)
  else 0

theorem syrLILScale_eq_log2_mul_walkLILScale (j : ℕ) :
    syrLILScale j = Real.log 2 * walkLILScale j := by
  unfold syrLILScale walkLILScale
  have h1 : Real.sqrt (4 * (j : ℝ) * Real.log (Real.log (j : ℝ))) =
      Real.sqrt 2 * Real.sqrt (2 * (j : ℝ) * Real.log (Real.log (j : ℝ))) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  rw [h1]; ring

theorem syrDrift_of_odd {j n : ℕ} (hodd : Odd n) :
    syrDrift j n = Real.log (syracuseIter j n : ℝ) - Real.log (n : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ) := by
  unfold syrDrift
  have hst : stripTwos n = n := by
    have hv : twoVal n = 0 := by
      rcases hodd with ⟨k, rfl⟩
      have hne : ¬ (2 ∣ 2 * k + 1) := by omega
      have h2 := twoVal_mul_stripTwos (2 * k + 1)
      by_contra hpos
      have h1 : 1 ≤ twoVal (2 * k + 1) := by omega
      have hdvd : 2 ∣ 2 ^ twoVal (2 * k + 1) := dvd_pow_self 2 (by omega)
      exact hne (dvd_trans hdvd ⟨stripTwos (2 * k + 1), h2.symm⟩)
    have h2 := twoVal_mul_stripTwos n
    rw [hv, pow_zero, one_mul] at h2
    exact h2
  rw [hst]

private theorem log_four_thirds_pos_lil : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
private theorem log_two_pos_lil : 0 < Real.log 2 := Real.log_pos (by norm_num)
private theorem log_two_lt_one_lil : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]

private theorem log_log_pos_of_ge_sixteen {j : ℕ} (hj : 16 ≤ j) :
    0 < Real.log (Real.log (j : ℝ)) := by
  have he : Real.exp 1 < 3 := by linarith only [Real.exp_one_lt_d9]
  have h16 : Real.exp (Real.exp 1) < (j : ℝ) := by
    have h3 : Real.exp (Real.exp 1) < Real.exp 3 := Real.exp_lt_exp.mpr he
    have he3 : Real.exp 3 < 27 := by
      have : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add, ← Real.exp_add]; norm_num
      have hp := Real.exp_pos 1
      nlinarith only [he, this, hp]
    -- Even tighter: `e < 2.72 < 2.75`, `e^(2.75) < e^2.75`: use `16 ≥ 16`: wait `e^e ≈ 15.15 < 16`!
    -- Verify `e^e < 16` via `e < 2.72` and `2.72 < 11/4` and `e^(11/4) < 16` ↔ `e^11 < 16^4 = 65536`:
    have he_lt : Real.exp 1 < 272 / 100 := by linarith only [Real.exp_one_lt_d9]
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hpow11 : (Real.exp 1) ^ 11 < 65536 := by
      have h2 : (Real.exp 1) ^ 2 < (272 / 100 : ℝ) ^ 2 := pow_lt_pow_left₀ he_lt he_pos.le (by decide)
      have h4 : (Real.exp 1) ^ 4 < ((272 / 100 : ℝ) ^ 2) ^ 2 := by nlinarith only [h2, sq_nonneg (Real.exp 1)]
      have h8 : (Real.exp 1) ^ 8 < (((272 / 100 : ℝ) ^ 2) ^ 2) ^ 2 := by nlinarith only [h4, pow_nonneg he_pos.le 4]
      have h3' : (Real.exp 1) ^ 3 < (272 / 100 : ℝ) ^ 3 := pow_lt_pow_left₀ he_lt he_pos.le (by decide)
      have h11 : (Real.exp 1) ^ 11 = (Real.exp 1) ^ 8 * (Real.exp 1) ^ 3 := by ring
      have hnum : (((272 / 100 : ℝ) ^ 2) ^ 2) ^ 2 * (272 / 100 : ℝ) ^ 3 < 65536 := by norm_num
      have hmul : (Real.exp 1) ^ 8 * (Real.exp 1) ^ 3 <
          (((272 / 100 : ℝ) ^ 2) ^ 2) ^ 2 * (272 / 100 : ℝ) ^ 3 :=
        mul_lt_mul'' h8 h3' (pow_nonneg he_pos.le 8) (pow_nonneg he_pos.le 3)
      linarith only [h11, hmul, hnum]
    have hlt16 : Real.exp (Real.exp 1) < 16 := by
      have h1 : Real.exp (Real.exp 1) < Real.exp (11 / 4 : ℝ) :=
        Real.exp_lt_exp.mpr (by linarith only [he_lt])
      have h4eq : (Real.exp (11 / 4 : ℝ)) ^ 4 = (Real.exp 1) ^ 11 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
      have hlt4 : (Real.exp (11 / 4 : ℝ)) ^ 4 < (16 : ℝ) ^ 4 := by
        rw [h4eq]; linarith only [hpow11, show (16 : ℝ) ^ 4 = 65536 by norm_num]
      have hlt_114 : Real.exp (11 / 4 : ℝ) < 16 := by
        by_contra hge; push Not at hge
        have : (16 : ℝ) ^ 4 ≤ (Real.exp (11 / 4 : ℝ)) ^ 4 := pow_le_pow_left₀ (by norm_num) hge 4
        linarith only [this, hlt4]
      linarith only [h1, hlt_114]
    have hjR : (16 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith only [hlt16, hjR]
  have hlog_gt1 : 1 < Real.log (j : ℝ) := by
    have h1 := Real.log_lt_log (Real.exp_pos _) h16
    rw [Real.log_exp] at h1
    linarith only [h1, Real.add_one_le_exp (1 : ℝ)]
  exact Real.log_pos hlog_gt1

private theorem walkLILScale_pos {j : ℕ} (hj : 16 ≤ j) : 0 < walkLILScale j := by
  unfold walkLILScale
  exact Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega)))
    (log_log_pos_of_ge_sixteen hj))

private theorem walkLILScale_mono {i j : ℕ} (hi : 16 ≤ i) (hij : i ≤ j) :
    walkLILScale i ≤ walkLILScale j := by
  unfold walkLILScale
  refine Real.sqrt_le_sqrt ?_
  have hiR : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_le : Real.log (i : ℝ) ≤ Real.log (j : ℝ) := Real.log_le_log hi_pos hiR
  have hlog_pos : 0 < Real.log (i : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < i by omega))
  have hll_le : Real.log (Real.log (i : ℝ)) ≤ Real.log (Real.log (j : ℝ)) :=
    Real.log_le_log hlog_pos hlog_le
  have hll_nn : 0 ≤ Real.log (Real.log (i : ℝ)) := (log_log_pos_of_ge_sixteen hi).le
  exact mul_le_mul (by linarith only [hiR]) hll_le hll_nn (by positivity)

private theorem syrLILScale_pos {j : ℕ} (hj : 16 ≤ j) : 0 < syrLILScale j := by
  rw [syrLILScale_eq_log2_mul_walkLILScale]
  exact mul_pos log_two_pos_lil (walkLILScale_pos hj)

private theorem syrLILScale_mono {i j : ℕ} (hi : 16 ≤ i) (hij : i ≤ j) :
    syrLILScale i ≤ syrLILScale j := by
  rw [syrLILScale_eq_log2_mul_walkLILScale, syrLILScale_eq_log2_mul_walkLILScale]
  exact mul_le_mul_of_nonneg_left (walkLILScale_mono hi hij) log_two_pos_lil.le

/-- Helper: `log y ≤ y / 20` for every `y ≥ 1000`. -/
private theorem log_le_div_twenty {y : ℝ} (hy : 1000 ≤ y) : Real.log y ≤ y / 20 := by
  have hy_pos : 0 < y := by linarith only [hy]
  have h2 := Real.sum_le_exp_of_nonneg (show 0 ≤ y / 20 by positivity) 3
  simp [Finset.sum_range_succ, Nat.factorial] at h2
  have hsq : y ≤ (y / 20) ^ 2 / 2 := by nlinarith only [hy]
  have hexp : y ≤ Real.exp (y / 20) := by linarith only [h2, hsq, show (0 : ℝ) ≤ y / 20 by positivity]
  have hlog := Real.log_le_log hy_pos hexp
  rwa [Real.log_exp] at hlog

/-- Complement identity for `probOddIcc` (handles `Classical.propDecidable` cleanly). -/
private theorem probOddIcc_compl {X : ℕ} (hX : 1 ≤ X) (P : ℕ → Prop) :
    1 - probOddIcc X P = probOddIcc X (fun N => ¬ P N) := by
  have hcard_pos : (0 : ℝ) < ((oddIcc X).card : ℝ) := by
    rw [oddIcc_card_eq]; exact Nat.cast_pos.mpr (by omega)
  unfold probOddIcc
  have hadd : (@Finset.filter ℕ P (fun a => Classical.propDecidable (P a)) (oddIcc X)).card +
      (@Finset.filter ℕ (fun N => ¬ P N) (fun a => Classical.propDecidable (¬ P a)) (oddIcc X)).card =
      (oddIcc X).card := by
    have h := Finset.card_filter_add_card_filter_not (s := oddIcc X) P
    convert h using 2
    congr 1; ext N; simp
  have hR : (((@Finset.filter ℕ P (fun a => Classical.propDecidable (P a)) (oddIcc X)).card : ℝ) +
      ((@Finset.filter ℕ (fun N => ¬ P N) (fun a => Classical.propDecidable (¬ P a)) (oddIcc X)).card : ℝ)) =
      ((oddIcc X).card : ℝ) := by exact_mod_cast hadd
  have hdiv := congrArg (· / ((oddIcc X).card : ℝ)) hR
  rw [add_div, div_self hcard_pos.ne'] at hdiv
  linarith only [hdiv]

/-- Finite binary union bound for `probOddIcc`. -/
private theorem probOddIcc_or_le (X : ℕ) (P Q : ℕ → Prop) :
    probOddIcc X (fun N => P N ∨ Q N) ≤ probOddIcc X P + probOddIcc X Q := by
  unfold probOddIcc
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← Nat.cast_add]
  refine Nat.cast_le.mpr ?_
  refine le_trans (Finset.card_le_card (t :=
      @Finset.filter ℕ P (fun a => Classical.propDecidable (P a)) (oddIcc X) ∪
      @Finset.filter ℕ Q (fun a => Classical.propDecidable (Q a)) (oddIcc X)) ?_)
    (Finset.card_union_le _ _)
  intro N hN
  simp only [Finset.mem_filter, Finset.mem_union] at hN ⊢
  rcases hN with ⟨hO, hP | hQ⟩
  · exact Or.inl ⟨hO, hP⟩
  · exact Or.inr ⟨hO, hQ⟩

/-- **Single-Shot `2`-Adic Base Tuple Coupling on ALL `oddIcc X` (`tv_tuple_base_odd_Icc`)**:
for EVERY `X : ℕ` with `1000 ≤ log X`, EVERY `m ≤ ⌊(1 / 6) * log X / log 2⌋₊`, and EVERY
tuple predicate `P : List ℕ → Prop`,
`|probOddIcc X (P ∘ syracuseVals m) - syrTupleLaw m P| ≤ 34 * exp(-(9/1000) * log X) + 4 / log X`. -/
theorem tv_tuple_base_odd_Icc {X m : ℕ} (hlogX : 1000 ≤ Real.log (X : ℝ))
    (hm : m ≤ ⌊(1 / 6 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊) (P : List ℕ → Prop) :
    |probOddIcc X (fun N => P (syracuseVals m N)) - syrTupleLaw m P| ≤
      34 * Real.exp (-(9 / 1000 : ℝ) * Real.log (X : ℝ)) + 4 / Real.log (X : ℝ) := by
  set L : ℝ := Real.log (X : ℝ)
  have hL_pos : 0 < L := by linarith only [hlogX]
  have hX1 : 1 ≤ X := by
    rcases Nat.eq_zero_or_pos X with rfl | hp
    · simp [L] at hlogX; linarith
    · exact hp
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  set K : ℕ := ⌊Real.log L / Real.log 2⌋₊ + 1
  have hK_lo : L ≤ (2 : ℝ) ^ K := by
    have hfl := Nat.lt_floor_add_one (Real.log L / Real.log 2)
    have h1 : Real.log L / Real.log 2 ≤ (K : ℝ) := by dsimp only [K]; push_cast; linarith only [hfl]
    have h2 : Real.log L ≤ (K : ℝ) * Real.log 2 := (div_le_iff₀ log_two_pos_lil).mp h1
    calc L = Real.exp (Real.log L) := (Real.exp_log hL_pos).symm
      _ ≤ Real.exp ((K : ℝ) * Real.log 2) := Real.exp_le_exp.mpr h2
      _ = (2 : ℝ) ^ K := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hK_hi : (K : ℝ) * Real.log 2 + 2 ≤ (1 / 10 : ℝ) * L := by
    have hfl : (⌊Real.log L / Real.log 2⌋₊ : ℝ) ≤ Real.log L / Real.log 2 :=
      Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith only [hlogX])) log_two_pos_lil.le)
    have h1 : (K : ℝ) * Real.log 2 ≤ Real.log L + Real.log 2 := by
      dsimp only [K]; push_cast
      have hm := mul_le_mul_of_nonneg_right hfl log_two_pos_lil.le
      rw [div_mul_cancel₀ _ log_two_pos_lil.ne'] at hm
      linarith only [hm]
    have h2 := log_le_div_twenty hlogX
    linarith only [h1, h2, log_two_lt_one_lil, hlogX]
  have hshells : ∀ k < K,
      |probDyadicOddMod3 (X / 2 ^ k) 0 0 (fun N => P (syracuseVals m N)) - syrTupleLaw m P| ≤
        34 * Real.exp (-(9 / 1000 : ℝ) * L) := by
    intro k hk
    have hkK : (k : ℝ) * Real.log 2 ≤ (K : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk.le) log_two_pos_lil.le
    have h2k_le : (2 : ℝ) ^ k ≤ (X : ℝ) / 2 := by
      have hlog2k : Real.log ((2 : ℝ) ^ k) ≤ (1 / 10 : ℝ) * L := by
        rw [Real.log_pow]; linarith only [hkK, hK_hi]
      have hlogX2 : (1 / 10 : ℝ) * L ≤ Real.log ((X : ℝ) / 2) := by
        rw [Real.log_div hX_pos.ne' (by norm_num)]
        linarith only [hlogX, log_two_lt_one_lil]
      calc (2 : ℝ) ^ k = Real.exp (Real.log ((2 : ℝ) ^ k)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (Real.log ((X : ℝ) / 2)) := Real.exp_le_exp.mpr (le_trans hlog2k hlogX2)
        _ = (X : ℝ) / 2 := Real.exp_log (by positivity)
    have hdiv_ge : (X : ℝ) / (2 * (2 : ℝ) ^ k) ≤ ((X / 2 ^ k : ℕ) : ℝ) := by
      have hnat : 1 ≤ X / 2 ^ k := by
        rw [Nat.le_div_iff_mul_le (by positivity), one_mul]
        have : (2 : ℝ) ^ k ≤ (X : ℝ) := by linarith only [h2k_le, hX_pos]
        exact_mod_cast (by simpa using this : ((2 ^ k : ℕ) : ℝ) ≤ (X : ℝ))
      have h1 : (X : ℝ) - (2 : ℝ) ^ k ≤ ((X / 2 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ k := by
        have hlt := Nat.lt_div_mul_add (a := X) (b := 2 ^ k) (by positivity)
        have hR : (X : ℝ) < ((X / 2 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ k + (2 : ℝ) ^ k := by exact_mod_cast hlt
        linarith only [hR]
      have h2 : (X : ℝ) / 2 ≤ (X : ℝ) - (2 : ℝ) ^ k := by linarith only [h2k_le]
      rw [div_le_iff₀ (by positivity)]
      linarith only [h1, h2, show ((X / 2 ^ k : ℕ) : ℝ) * (2 * (2 : ℝ) ^ k) =
        2 * (((X / 2 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ k) by ring]
    have hlogYk_ge : (9 / 10 : ℝ) * L ≤ Real.log ((X / 2 ^ k : ℕ) : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hdiv_ge
      rw [Real.log_div hX_pos.ne' (by positivity), Real.log_mul (by norm_num) (by positivity),
          Real.log_pow] at h1
      linarith only [h1, hkK, hK_hi, log_two_lt_one_lil]
    have hlogYk_400 : 400 ≤ Real.log ((X / 2 ^ k : ℕ) : ℝ) := by linarith only [hlogYk_ge, hlogX]
    have hm_Yk : m ≤ ⌊(1 / 5 : ℝ) * Real.log ((X / 2 ^ k : ℕ) : ℝ) / Real.log 2⌋₊ := by
      refine le_trans hm (Nat.floor_mono ?_)
      refine div_le_div_of_nonneg_right ?_ log_two_pos_lil.le
      linarith only [hlogYk_ge, hL_pos]
    have htv := tv_tuple_base_dyadicOddMod3 hlogYk_400 hm_Yk (Nat.zero_le _) (0 : ZMod (3 ^ 0)) P
    have hYk_pos : (0 : ℝ) < ((X / 2 ^ k : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hdiv_ge
    have hpow_le : ((X / 2 ^ k : ℕ) : ℝ) ^ (-(1 / 100 : ℝ)) ≤ Real.exp (-(9 / 1000 : ℝ) * L) := by
      rw [Real.rpow_def_of_pos hYk_pos]
      exact Real.exp_le_exp.mpr (by linarith only [hlogYk_ge])
    linarith only [htv, mul_le_mul_of_nonneg_left hpow_le (by norm_num : (0 : ℝ) ≤ 34)]
  have hlift := probOddIcc_sub_le_of_dyadic (X := X) (K := K) hX1
    (fun N => P (syracuseVals m N)) (syrTupleLaw_nonneg m P) (syrTupleLaw_le_one m P)
    (by positivity) hshells
  have hcore_le : ((oddIcc (X / 2 ^ K)).card : ℝ) / ((oddIcc X).card : ℝ) ≤ 4 / L := by
    rw [oddIcc_card_eq, oddIcc_card_eq]
    have hden_pos : (0 : ℝ) < (((X + 1) / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden_ge : (X : ℝ) / 2 ≤ (((X + 1) / 2 : ℕ) : ℝ) := by
      have hnat : X ≤ 2 * ((X + 1) / 2) := by omega
      have hR : (X : ℝ) ≤ 2 * (((X + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith only [hR]
    have hnum_le : (((X / 2 ^ K + 1) / 2 : ℕ) : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ K + 1 := by
      have h1 : (((X / 2 ^ K + 1) / 2 : ℕ) : ℝ) ≤ ((X / 2 ^ K : ℕ) : ℝ) + 1 := by
        exact_mod_cast Nat.div_le_self (X / 2 ^ K + 1) 2
      have h2 : ((X / 2 ^ K : ℕ) : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ K := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self X (2 ^ K)
      linarith only [h1, h2]
    have h1_le_X2K : (1 : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ K := by
      rw [one_le_div (by positivity)]
      have hlog2K : Real.log ((2 : ℝ) ^ K) ≤ L := by
        rw [Real.log_pow]; linarith only [hK_hi, hL_pos]
      calc (2 : ℝ) ^ K = Real.exp (Real.log ((2 : ℝ) ^ K)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp L := Real.exp_le_exp.mpr hlog2K
        _ = (X : ℝ) := Real.exp_log hX_pos
    have hnum2 : (((X / 2 ^ K + 1) / 2 : ℕ) : ℝ) ≤ 2 * ((X : ℝ) / (2 : ℝ) ^ K) := by
      linarith only [hnum_le, h1_le_X2K]
    have hdiv1 : (((X / 2 ^ K + 1) / 2 : ℕ) : ℝ) / (((X + 1) / 2 : ℕ) : ℝ) ≤ 4 / (2 : ℝ) ^ K := by
      rw [div_le_div_iff₀ hden_pos (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hden_ge (by norm_num : (0 : ℝ) ≤ 4)
      have hmul2 := mul_le_mul_of_nonneg_right hnum2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ K)
      rw [mul_assoc, div_mul_cancel₀ _ (by positivity)] at hmul2
      linarith only [hmul, hmul2]
    exact le_trans hdiv1 (div_le_div_of_nonneg_left (by norm_num) hL_pos hK_lo)
  linarith only [hlift, hcore_le]

/-- Elementary telescoping `p`-series bound (`p > 1`, purely finite sums & MVT):
for every `p > 1` and every `2 ≤ r_lo`, `r_hi : ℕ`,
`∑ r ∈ Icc r_lo r_hi, r^(-p) ≤ (r_lo - 1)^(-(p - 1)) / (p - 1)`. -/
private theorem sum_rpow_neg_le_telescoping {p : ℝ} (hp : 1 < p) {r_lo r_hi : ℕ} (hlo : 2 ≤ r_lo) :
    ∑ r ∈ Finset.Icc r_lo r_hi, (r : ℝ) ^ (-p) ≤
      ((r_lo - 1 : ℝ) ^ (-(p - 1))) / (p - 1) := by
  have hp1_pos : 0 < p - 1 := by linarith only [hp]
  let f : ℝ → ℝ := fun x => -(x ^ (-(p - 1))) / (p - 1)
  have hstep : ∀ r : ℕ, 2 ≤ r → (r : ℝ) ^ (-p) ≤ f (r : ℝ) - f ((r - 1 : ℕ) : ℝ) := by
    intro r hr
    have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlt : ((r - 1 : ℕ) : ℝ) < (r : ℝ) := Nat.cast_lt.mpr (by omega)
    have hsub1 : (r : ℝ) - ((r - 1 : ℕ) : ℝ) = 1 := by
      have : (r : ℝ) = ((r - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show r = (r - 1) + 1 by omega)
      linarith only [this]
    have hderiv : ∀ x ∈ Set.Icc ((r - 1 : ℕ) : ℝ) (r : ℝ), HasDerivAt f (x ^ (-p)) x := by
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le hr1_pos hx.1
      have h1 : HasDerivAt (fun t : ℝ => t ^ (-(p - 1))) ((-(p - 1)) * x ^ (-(p - 1) - 1)) x := by
        have heq : (fun t : ℝ => t ^ (-(p - 1))) =ᶠ[nhds x] (fun t : ℝ => Real.exp (Real.log t * -(p - 1))) := by
          filter_upwards [lt_mem_nhds hx_pos] with t ht
          exact Real.rpow_def_of_pos ht _
        have hd : HasDerivAt (fun t : ℝ => Real.exp (Real.log t * -(p - 1)))
            (Real.exp (Real.log x * -(p - 1)) * (x⁻¹ * -(p - 1))) x :=
          ((Real.hasDerivAt_log hx_pos.ne').mul_const _).exp
        refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
        rw [← Real.rpow_def_of_pos hx_pos, Real.rpow_sub hx_pos, Real.rpow_one]
        field_simp [hx_pos.ne']
      have h2 : HasDerivAt f (-((-(p - 1)) * x ^ (-(p - 1) - 1)) / (p - 1)) x :=
        (h1.neg).div_const (p - 1)
      convert h2 using 1
      rw [show -(p - 1) - 1 = -p by ring]
      field_simp [hp1_pos.ne']
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f (fun x => x ^ (-p)) hlt
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx => hderiv x (Set.Ioo_subset_Icc_self hx))
    rw [hsub1, div_one] at hslope
    rw [← hslope]
    have hξ_pos : 0 < ξ := lt_trans hr1_pos hξ.1
    exact Real.rpow_le_rpow_of_nonpos hξ_pos hξ.2.le (by linarith only [hp])
  have htele : ∀ n : ℕ, ∑ r ∈ Finset.Icc r_lo n, (r : ℝ) ^ (-p) ≤
      if r_lo ≤ n then f (n : ℝ) - f ((r_lo - 1 : ℕ) : ℝ) else 0 := by
    intro n
    induction n with
    | zero =>
      have hlt : ¬ (r_lo ≤ 0) := by omega
      simp only [hlt, ↓reduceIte]
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    | succ n ih =>
      by_cases hn : r_lo ≤ n
      · have hn1 : r_lo ≤ n + 1 := by omega
        simp only [hn, hn1, ↓reduceIte] at ih ⊢
        have hIcc : Finset.Icc r_lo (n + 1) = insert (n + 1) (Finset.Icc r_lo n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : n + 1 ∉ Finset.Icc r_lo n := by simp
        rw [hIcc, Finset.sum_insert hnot]
        have hs := hstep (n + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hs
        linarith only [ih, hs]
      · by_cases heq : r_lo = n + 1
        · subst heq
          simp only [le_refl, ↓reduceIte]
          rw [Finset.Icc_self, Finset.sum_singleton]
          exact hstep (n + 1) hlo
        · have hnot1 : ¬ (r_lo ≤ n + 1) := by omega
          simp only [hnot1, ↓reduceIte]
          have hemp : Finset.Icc r_lo (n + 1) = ∅ := Finset.Icc_eq_empty (by omega)
          rw [hemp, Finset.sum_empty]
  have ht := htele r_hi
  have hrlo_cast : ((r_lo - 1 : ℕ) : ℝ) = (r_lo : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hrhs_nn : 0 ≤ ((r_lo - 1 : ℝ) ^ (-(p - 1))) / (p - 1) := by
    have : 0 < (r_lo : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (r_lo : ℝ) := by exact_mod_cast hlo
      linarith only [this]
    positivity
  split_ifs at ht with hle
  · have hfn_nonpos : f (r_hi : ℝ) ≤ 0 := by
      dsimp only [f]
      have : 0 ≤ (r_hi : ℝ) ^ (-(p - 1)) := Real.rpow_nonneg (Nat.cast_nonneg r_hi) _
      exact div_nonpos_of_nonpos_of_nonneg (by linarith only [this]) hp1_pos.le
    have hneg_f : -f ((r_lo - 1 : ℕ) : ℝ) = ((r_lo - 1 : ℝ) ^ (-(p - 1))) / (p - 1) := by
      dsimp only [f]; rw [hrlo_cast]; ring
    linarith only [ht, hfn_nonpos, hneg_f]
  · linarith only [ht, hrhs_nn]

/-- Finite union bound for `syrTupleLaw` over a `Finset`. -/
theorem syrTupleLaw_exists_le_sum {ι : Type*} [DecidableEq ι] {m : ℕ} (hm : 1 ≤ m)
    (s : Finset ι) (P : ι → List ℕ → Prop) :
    syrTupleLaw m (fun u => ∃ i ∈ s, P i u) ≤ ∑ i ∈ s, syrTupleLaw m (P i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, false_and, exists_false, Finset.sum_empty]
    unfold syrTupleLaw
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨L, rfl⟩
    unfold syrTupleLawTrunc
    have hm0 : m ≠ 0 := by omega
    simp [hm0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hmono : syrTupleLaw m (fun u => ∃ i ∈ insert a s, P i u) ≤
        syrTupleLaw m (fun u => P a u ∨ ∃ i ∈ s, P i u) := by
      refine syrTupleLaw_mono m fun u hu => ?_
      rcases hu with ⟨i, hi, hPi⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact Or.inl hPi
      · exact Or.inr ⟨i, his, hPi⟩
    exact le_trans hmono (le_trans (syrTupleLaw_or_le_add hm _ _) (add_le_add le_rfl ih))

/-- Prefix-projection monotonicity of `syrTupleLaw`: for `1 ≤ m' ≤ m`,
`syrTupleLaw m (fun u => P (u.take m')) ≤ syrTupleLaw m' P`. -/
theorem syrTupleLaw_take_le {m' m : ℕ} (hm' : 1 ≤ m') (hle : m' ≤ m) (P : List ℕ → Prop) :
    syrTupleLaw m (fun u => P (u.take m')) ≤ syrTupleLaw m' P := by
  have hm : 1 ≤ m := le_trans hm' hle
  set r : ℕ := m - m'
  have hmr : m' + r = m := by omega
  unfold syrTupleLaw
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨L, rfl⟩
  refine le_trans (syrTupleLawTrunc_le_box hm _ L L le_rfl) ?_
  let castEquiv : (Fin (m' + r) → Fin L) ≃ (Fin m → Fin L) :=
    Equiv.arrowCongr (finCongr hmr) (Equiv.refl (Fin L))
  have hcast_wt : ∀ v : Fin (m' + r) → Fin L, geomTupleWeight (castEquiv v) = geomTupleWeight v := by
    intro v; unfold geomTupleWeight; congr 1
    exact Fintype.sum_equiv (finCongr hmr).symm _ _ (fun _ => rfl)
  let P_box : (Fin m' → Fin L) → Prop := fun u₁ => P (List.ofFn (fun i : Fin m' => (u₁ i).val + 1))
  have htake_eq : ∀ u : Fin m → Fin L,
      (List.ofFn (fun i : Fin m => (u i).val + 1)).take m' =
      List.ofFn (fun i : Fin m' => (castEquiv.symm u ⟨i.val, by omega⟩).val + 1) := by
    intro u
    refine List.ext_getElem ?_ fun i h1 h2 => ?_
    · simp [hle]
    · simp [castEquiv, finCongr]
  have hbox_eq :
      ∑ u ∈ (Finset.univ : Finset (Fin m → Fin L)).filter (fun u =>
          P ((List.ofFn (fun i : Fin m => (u i).val + 1)).take m')), geomTupleWeight u =
      (∑ u₁ ∈ (Finset.univ : Finset (Fin m' → Fin L)).filter P_box, geomTupleWeight u₁) *
      (1 - (1 / 2 : ℝ) ^ L) ^ r := by
    rw [← sum_geomTupleWeight_univ r L]
    have htrue : (Finset.univ : Finset (Fin r → Fin L)) =
        (Finset.univ : Finset (Fin r → Fin L)).filter (fun _ => True) := by ext; simp
    rw [htrue, ← sum_geomTupleWeight_split m' r L P_box (fun _ => True)]
    refine Finset.sum_bij (fun u _ => castEquiv.symm u) ?_ ?_ ?_ ?_
    · intro u hu
      have hP := (Finset.mem_filter.mp hu).2
      rw [htake_eq u] at hP
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP, trivial⟩
    · intro u₁ _ u₂ _ h; exact castEquiv.symm.injective h
    · intro v hv
      have hP := (Finset.mem_filter.mp hv).2.1
      refine ⟨castEquiv v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, castEquiv.symm_apply_apply v⟩
      rw [htake_eq (castEquiv v), castEquiv.symm_apply_apply]; exact hP
    · intro u _
      have := hcast_wt (castEquiv.symm u); rwa [castEquiv.apply_symm_apply] at this
  rw [hbox_eq]
  have hfac_le1 : (1 - (1 / 2 : ℝ) ^ L) ^ r ≤ 1 :=
    pow_le_one₀ (by linarith only [show (1 / 2 : ℝ) ^ L ≤ 1 from pow_le_one₀ (by norm_num) (by norm_num)])
      (by linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) L])
  have hsum_nn : 0 ≤ ∑ u₁ ∈ (Finset.univ : Finset (Fin m' → Fin L)).filter P_box, geomTupleWeight u₁ :=
    Finset.sum_nonneg fun _ _ => by unfold geomTupleWeight; positivity
  have hle_box' :
      ∑ u₁ ∈ (Finset.univ : Finset (Fin m' → Fin L)).filter P_box, geomTupleWeight u₁ ≤
      syrTupleLawTrunc m' P (m' * L + 1) := by
    unfold syrTupleLawTrunc
    have hm'0 : m' ≠ 0 := by omega
    simp only [hm'0, ↓reduceIte]
    have hpart : (Finset.univ : Finset (Fin m' → Fin L)).filter P_box =
        (Finset.range (m' * L + 1)).biUnion (fun S =>
          (Finset.univ : Finset (Fin m' → Fin L)).filter (fun u₁ => (∑ i : Fin m', ((u₁ i).val + 1)) = S ∧ P_box u₁)) := by
      ext u₁; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · intro hP; refine ⟨∑ i : Fin m', ((u₁ i).val + 1), ?_, rfl, hP⟩
        have hle : ∑ i : Fin m', ((u₁ i).val + 1) ≤ ∑ _i : Fin m', L := Finset.sum_le_sum fun i _ => (u₁ i).isLt
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle; omega
      · rintro ⟨_, _, _, hP⟩; exact hP
    rw [hpart, Finset.sum_biUnion]
    · refine Finset.sum_le_sum fun S _ => ?_
      by_cases hS0 : 0 < S
      · -- Direct `Finset.card` comparison (every element has constant weight `(1/2)^S`!):
        have hwt_const : ∀ u₁ ∈ (Finset.univ : Finset (Fin m' → Fin L)).filter
            (fun u₁ => (∑ i : Fin m', ((u₁ i).val + 1)) = S ∧ P_box u₁),
            geomTupleWeight u₁ = (1 / 2 : ℝ) ^ S := fun u₁ hu => by
          unfold geomTupleWeight; rw [(Finset.mem_filter.mp hu).2.1]
        rw [Finset.sum_congr rfl hwt_const, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast Finset.card_le_card_of_injOn
          (f := fun u₁ : Fin m' → Fin L => fun i : Fin m' =>
            if h : (u₁ i).val < S then (⟨(u₁ i).val, h⟩ : Fin S) else ⟨0, hS0⟩)
          (by
            intro u₁ hu₁
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ ⊢
            have hltS : ∀ i : Fin m', (u₁ i).val < S := by
              intro i
              have hsingle := Finset.single_le_sum (f := fun j : Fin m' => (u₁ j).val + 1)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              omega
            have hval : ∀ i : Fin m',
                (if h : (u₁ i).val < S then (⟨(u₁ i).val, h⟩ : Fin S) else ⟨0, hS0⟩).val = (u₁ i).val :=
              fun i => by simp [hltS i]
            constructor
            · trans (∑ i : Fin m', ((u₁ i).val + 1))
              · exact Finset.sum_congr rfl fun i _ => by rw [hval i]
              · exact hu₁.1
            · have hof : List.ofFn (fun i : Fin m' =>
                  (if h : (u₁ i).val < S then (⟨(u₁ i).val, h⟩ : Fin S) else ⟨0, hS0⟩).val + 1) =
                  List.ofFn (fun i : Fin m' => (u₁ i).val + 1) := by
                congr 1; funext i; rw [hval i]
              rw [hof]; exact hu₁.2)
          (by
            intro u₁ hu₁ u₂ hu₂ hEq
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
            have hlt1 : ∀ i : Fin m', (u₁ i).val < S := fun i => by
              have := Finset.single_le_sum (f := fun j : Fin m' => (u₁ j).val + 1)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i); omega
            have hlt2 : ∀ i : Fin m', (u₂ i).val < S := fun i => by
              have := Finset.single_le_sum (f := fun j : Fin m' => (u₂ j).val + 1)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i); omega
            funext i
            have hv := congrArg Fin.val (congrFun hEq i)
            simp only [hlt1 i, hlt2 i, ↓reduceDIte] at hv
            exact Fin.ext hv)
      · have hemp : (Finset.univ : Finset (Fin m' → Fin L)).filter
            (fun u₁ => (∑ i : Fin m', ((u₁ i).val + 1)) = S ∧ P_box u₁) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro u₁ _ h
          have hge : 1 ≤ ∑ i : Fin m', ((u₁ i).val + 1) := by
            have := Finset.single_le_sum (f := fun j : Fin m' => (u₁ j).val + 1)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, hm'⟩ : Fin m'))
            omega
          omega
        rw [hemp, Finset.sum_empty]
        exact Finset.sum_nonneg fun _ _ => by positivity
    · intro S₁ _ S₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro u₁ h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
  have hbdd : BddAbove (Set.range (syrTupleLawTrunc m' P)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨K, rfl⟩
    unfold syrTupleLawTrunc
    have hm'0 : m' ≠ 0 := by omega
    simp only [hm'0, ↓reduceIte]
    refine le_trans (Finset.sum_le_sum fun S _ => ?_) (sum_syrSumProb_le_one m' K)
    rw [syrSumProb_eq_trunc hm' (le_refl S)]
    have hwt : ∀ u ∈ (Finset.univ : Finset (Fin m' → Fin S)).filter
        (fun u => (∑ i : Fin m', ((u i).val + 1)) = S ∧ P (List.ofFn (fun i : Fin m' => (u i).val + 1))),
        (1 / 2 : ℝ) ^ S = geomTupleWeight u := fun u hu => by
      unfold geomTupleWeight; rw [(Finset.mem_filter.mp hu).2.1]
    rw [Finset.sum_congr rfl hwt]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.1⟩)
      fun _ _ _ => by unfold geomTupleWeight; positivity
  calc (∑ u₁ ∈ (Finset.univ : Finset (Fin m' → Fin L)).filter P_box, geomTupleWeight u₁) *
          (1 - (1 / 2 : ℝ) ^ L) ^ r
      ≤ (∑ u₁ ∈ (Finset.univ : Finset (Fin m' → Fin L)).filter P_box, geomTupleWeight u₁) * 1 :=
        mul_le_mul_of_nonneg_left hfac_le1 hsum_nn
    _ = ∑ u₁ ∈ (Finset.univ : Finset (Fin m' → Fin L)).filter P_box, geomTupleWeight u₁ := mul_one _
    _ ≤ syrTupleLawTrunc m' P (m' * L + 1) := hle_box'
    _ ≤ sSup (Set.range (syrTupleLawTrunc m' P)) := le_csSup hbdd ⟨m' * L + 1, rfl⟩

/-- **Pure-`syrTupleLaw` Upper LIL (`syrTupleLaw_upper_lil`)**:
for EVERY `ε ∈ (0, 1]` and EVERY `γ > 0`, there exists `M₀ ≥ 16` such that for ALL `M₀ ≤ m₀ ≤ m`:
`syrTupleLaw m (∃ j ∈ Icc m₀ m, (1 + ε) * √(4 j log log j) ≤ |2 j - (u.take j).sum|) ≤ γ`! -/
theorem syrTupleLaw_upper_lil {ε γ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hγ : 0 < γ) :
    ∃ M₀ : ℕ, 16 ≤ M₀ ∧ ∀ {m₀ m : ℕ}, M₀ ≤ m₀ → m₀ ≤ m →
      syrTupleLaw m (fun u => ∃ j ∈ Finset.Icc m₀ m,
        (1 + ε) * walkLILScale j ≤ |2 * (j : ℝ) - ((u.take j).sum : ℝ)|) ≤ γ := by
  set δ : ℝ := ε / 16
  have hδ0 : 0 < δ := by dsimp only [δ]; positivity
  have hδ1 : δ ≤ 1 / 16 := by dsimp only [δ]; linarith only [hε1]
  set q : ℝ := 1 + δ
  have hq1 : 1 < q := by dsimp only [q]; linarith only [hδ0]
  have hlogq_pos : 0 < Real.log q := Real.log_pos hq1
  set p : ℝ := 1 + 3 * ε / 4
  have hp1 : 1 < p := by dsimp only [p]; linarith only [hε0]
  have hp_sub : p - 1 = 3 * ε / 4 := by dsimp only [p]; ring
  set C_ser : ℝ := 8 * (Real.log q) ^ (-p) / (p - 1)
  have hCser_pos : 0 < C_ser := by
    have : 0 < p - 1 := by linarith only [hp1]
    positivity
  -- Pick `R₀ ≥ 4` large enough for EVERY block `r ≥ R₀` to satisfy all 4 elementary inequalities:
  -- (1) `C_ser * (R₀ - 1)^(-(p - 1)) ≤ γ`
  -- (2) `q^R₀ ≥ max 100 (1 / δ)` and `R₀ * log q ≥ max (Real.exp (256 / δ^2)) (16 / δ)`
  -- (3) `4 * log(log x) / x ≤ (δ / 8)^2` for all `x ≥ q^R₀` (just need `x ≥ (32 / δ)^2 * ...`)
  set A_shift : ℝ := Real.exp ((64 / δ) ^ 2)
  set A_tail : ℝ := ((C_ser / γ + 1) ^ (1 / (p - 1))) + 4
  set A_small : ℝ := (128 / δ) ^ 4 + 100
  set R₀ : ℕ := max 4 (max (⌈A_tail⌉₊ + 2)
    (max (⌈(Real.log (max A_shift A_small) + 1) / Real.log q⌉₊ + 2)
         (⌈(A_shift + 4) / Real.log q⌉₊ + 2)))
  set M₀ : ℕ := max 16 (⌈q ^ (R₀ + 1)⌉₊ + 2)
  refine ⟨M₀, le_max_left _ _, fun {m₀ m} hm₀ hm₀m => ?_⟩
  have hm1 : 1 ≤ m := by omega
  have hm₀16 : 16 ≤ m₀ := le_trans (le_max_left _ _) hm₀
  have hqR0_le_m0 : q ^ (R₀ + 1) ≤ (m₀ : ℝ) := by
    have h1 : q ^ (R₀ + 1) ≤ (⌈q ^ (R₀ + 1)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈q ^ (R₀ + 1)⌉₊ : ℝ) ≤ (m₀ : ℝ) := by
      exact_mod_cast (show ⌈q ^ (R₀ + 1)⌉₊ ≤ m₀ by omega)
    linarith only [h1, h2]
  set r_lo : ℕ := ⌊Real.log (m₀ : ℝ) / Real.log q⌋₊
  set r_hi : ℕ := ⌊Real.log (m : ℝ) / Real.log q⌋₊
  have hrlo_ge : R₀ + 1 ≤ r_lo := by
    dsimp only [r_lo]
    rw [Nat.le_floor_iff (div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ m₀ by omega))) hlogq_pos.le)]
    rw [le_div_iff₀ hlogq_pos]
    have hlog := Real.log_le_log (pow_pos (by linarith only [hq1]) (R₀ + 1)) hqR0_le_m0
    rwa [Real.log_pow] at hlog
  have hrlo_ge2 : 2 ≤ r_lo := by dsimp only [R₀] at hrlo_ge; omega
  -- Cover `[m₀, m]` by geometric blocks `r ∈ Finset.Icc r_lo r_hi`, top index `m_r := min m (⌊q^(r+1)⌋₊ + 1)`:
  let m_blk : ℕ → ℕ := fun r => min m (⌊q ^ (r + 1)⌋₊ + 1)
  have hcover : syrTupleLaw m (fun u => ∃ j ∈ Finset.Icc m₀ m,
        (1 + ε) * walkLILScale j ≤ |2 * (j : ℝ) - ((u.take j).sum : ℝ)|) ≤
      syrTupleLaw m (fun u => ∃ r ∈ Finset.Icc r_lo r_hi,
        ∃ j ∈ Finset.Icc 1 (m_blk r),
          (1 + ε / 2) * walkLILScale (m_blk r) + 16 * Real.sqrt (m_blk r : ℝ) ≤
            |2 * (j : ℝ) - (((u.take (m_blk r)).take j).sum : ℝ)|) := by
    refine syrTupleLaw_mono m fun u hu => ?_
    rcases hu with ⟨j, hjIcc, hdev⟩
    rcases Finset.mem_Icc.mp hjIcc with ⟨hj_lo, hj_hi⟩
    set r : ℕ := ⌊Real.log (j : ℝ) / Real.log q⌋₊
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr_lo_le : r_lo ≤ r := Nat.floor_mono (div_le_div_of_nonneg_right
      (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hj_lo)) hlogq_pos.le)
    have hr_le_hi : r ≤ r_hi := Nat.floor_mono (div_le_div_of_nonneg_right
      (Real.log_le_log hj_pos (Nat.cast_le.mpr hj_hi)) hlogq_pos.le)
    have hqr_le_j : q ^ r ≤ (j : ℝ) := by
      have hfl : (r : ℝ) ≤ Real.log (j : ℝ) / Real.log q :=
        Nat.floor_le (div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ j by omega))) hlogq_pos.le)
      have hmul : (r : ℝ) * Real.log q ≤ Real.log (j : ℝ) := (le_div_iff₀ hlogq_pos).mp hfl
      calc q ^ r = Real.exp ((r : ℝ) * Real.log q) := by rw [Real.exp_nat_mul, Real.exp_log (by linarith only [hq1])]
        _ ≤ Real.exp (Real.log (j : ℝ)) := Real.exp_le_exp.mpr hmul
        _ = (j : ℝ) := Real.exp_log hj_pos
    have hj_lt_qr1 : (j : ℝ) < q ^ (r + 1) := by
      have hfl := Nat.lt_floor_add_one (Real.log (j : ℝ) / Real.log q)
      have hmul : Real.log (j : ℝ) < ((r : ℝ) + 1) * Real.log q := (div_lt_iff₀ hlogq_pos).mp hfl
      calc (j : ℝ) = Real.exp (Real.log (j : ℝ)) := (Real.exp_log hj_pos).symm
        _ < Real.exp (((r : ℝ) + 1) * Real.log q) := Real.exp_lt_exp.mpr hmul
        _ = q ^ (r + 1) := by
            rw [show ((r : ℝ) + 1) = ((r + 1 : ℕ) : ℝ) by push_cast; ring,
                Real.exp_nat_mul, Real.exp_log (by linarith only [hq1])]
    have hj_le_mblk : j ≤ m_blk r := by
      refine le_min hj_hi ?_
      have h1 : (j : ℝ) < (⌊q ^ (r + 1)⌋₊ : ℝ) + 1 := lt_trans hj_lt_qr1 (Nat.lt_floor_add_one _)
      have hlt : j < ⌊q ^ (r + 1)⌋₊ + 1 := by
        exact_mod_cast (by push_cast; exact h1 : (j : ℝ) < ((⌊q ^ (r + 1)⌋₊ + 1 : ℕ) : ℝ))
      omega
    refine ⟨r, Finset.mem_Icc.mpr ⟨hr_lo_le, hr_le_hi⟩, j, Finset.mem_Icc.mpr ⟨by omega, hj_le_mblk⟩, ?_⟩
    rw [List.take_take, min_eq_left hj_le_mblk]
    -- Show `(1 + ε/2) * walkLILScale (m_blk r) + 16 * √(m_blk r) ≤ (1 + ε) * walkLILScale j`!
    have hr_ge_R0 : R₀ ≤ r := by omega
    have hqr_ge_small : A_small ≤ q ^ r := by
      have h1 : (Real.log (max A_shift A_small) + 1) / Real.log q ≤ (r : ℝ) := by
        have hnat : ⌈(Real.log (max A_shift A_small) + 1) / Real.log q⌉₊ ≤ r := by
          have : ⌈(Real.log (max A_shift A_small) + 1) / Real.log q⌉₊ + 2 ≤ R₀ :=
            le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
          omega
        exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hnat)
      have hmul : Real.log (max A_shift A_small) + 1 ≤ (r : ℝ) * Real.log q := (div_le_iff₀ hlogq_pos).mp h1
      have hmax_pos : 0 < max A_shift A_small := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
      calc A_small ≤ max A_shift A_small := le_max_right _ _
        _ = Real.exp (Real.log (max A_shift A_small)) := (Real.exp_log hmax_pos).symm
        _ ≤ Real.exp ((r : ℝ) * Real.log q) := Real.exp_le_exp.mpr (by linarith only [hmul])
        _ = q ^ r := by rw [Real.exp_nat_mul, Real.exp_log (by linarith only [hq1])]
    have hqr_ge_shift : A_shift ≤ (r : ℝ) * Real.log q := by
      have h1 : (A_shift + 4) / Real.log q ≤ (r : ℝ) := by
        have hnat : ⌈(A_shift + 4) / Real.log q⌉₊ ≤ r := by
          have : ⌈(A_shift + 4) / Real.log q⌉₊ + 2 ≤ R₀ :=
            le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
          omega
        exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hnat)
      have hmul : A_shift + 4 ≤ (r : ℝ) * Real.log q := (div_le_iff₀ hlogq_pos).mp h1
      linarith only [hmul]
    have hmr_le_q2j : (m_blk r : ℝ) ≤ (1 + 2 * δ) * (j : ℝ) := by
      have h1 : (m_blk r : ℝ) ≤ q ^ (r + 1) + 1 := by
        have hle : m_blk r ≤ ⌊q ^ (r + 1)⌋₊ + 1 := min_le_right _ _
        have hfl : (⌊q ^ (r + 1)⌋₊ : ℝ) ≤ q ^ (r + 1) := Nat.floor_le (by positivity)
        have hR : (m_blk r : ℝ) ≤ (⌊q ^ (r + 1)⌋₊ : ℝ) + 1 := by exact_mod_cast hle
        linarith only [hR, hfl]
      have h2 : q ^ (r + 1) = (1 + δ) * q ^ r := by rw [pow_succ']
      have h3 : 1 ≤ δ * q ^ r := by
        have h128 : 1 / δ ≤ A_small := by
          dsimp only [A_small]
          have h128_ge1 : 1 ≤ 128 / δ := by rw [one_le_div hδ0]; linarith only [hδ1]
          have hp4 : 128 / δ ≤ (128 / δ) ^ 4 := by
            calc 128 / δ = (128 / δ) ^ 1 := (pow_one _).symm
              _ ≤ (128 / δ) ^ 4 := pow_le_pow_right₀ h128_ge1 (by decide)
          have h1δ : 1 / δ ≤ 128 / δ := div_le_div_of_nonneg_right (by norm_num) hδ0.le
          linarith only [h1δ, hp4]
        have hle : 1 / δ ≤ q ^ r := le_trans h128 hqr_ge_small
        have := (div_le_iff₀ hδ0).mp hle
        linarith only [this]
      have h4 : (1 + 2 * δ) * q ^ r ≤ (1 + 2 * δ) * (j : ℝ) :=
        mul_le_mul_of_nonneg_left hqr_le_j (by positivity)
      linarith only [h1, h2, h3, h4]
    have hlogj_ge_A : A_shift ≤ Real.log (j : ℝ) := by
      have h1 := Real.log_le_log (pow_pos (by linarith only [hq1]) r) hqr_le_j
      rw [Real.log_pow] at h1
      linarith only [h1, hqr_ge_shift]
    have hll_j_ge : (64 / δ) ^ 2 ≤ Real.log (Real.log (j : ℝ)) := by
      have h1 := Real.log_le_log (Real.exp_pos _) hlogj_ge_A
      rwa [Real.log_exp] at h1
    have hll_mr_le : Real.log (Real.log (m_blk r : ℝ)) ≤ (1 + δ) * Real.log (Real.log (j : ℝ)) := by
      have hmr_pos : (0 : ℝ) < (m_blk r : ℝ) := lt_of_lt_of_le hj_pos (Nat.cast_le.mpr hj_le_mblk)
      have hlog_mr : Real.log (m_blk r : ℝ) ≤ Real.log (j : ℝ) + 1 := by
        have h1 : Real.log (m_blk r : ℝ) ≤ Real.log ((1 + 2 * δ) * (j : ℝ)) :=
          Real.log_le_log hmr_pos hmr_le_q2j
        rw [Real.log_mul (by positivity) hj_pos.ne'] at h1
        have h2 : Real.log (1 + 2 * δ) ≤ 1 := by
          have : 1 + 2 * δ ≤ Real.exp 1 := by linarith only [hδ1, Real.add_one_le_exp (1 : ℝ)]
          have hl := Real.log_le_log (by positivity) this
          rwa [Real.log_exp] at hl
        linarith only [h1, h2]
      have hlogj_ge2 : 2 ≤ Real.log (j : ℝ) := by
        have h1 : 2 ≤ A_shift := by
          dsimp only [A_shift]
          have : (1 : ℝ) ≤ (64 / δ) ^ 2 := by
            have : 1 ≤ 64 / δ := by rw [one_le_div hδ0]; linarith only [hδ1]
            nlinarith only [this]
          linarith only [Real.add_one_le_exp ((64 / δ) ^ 2), this]
        linarith only [h1, hlogj_ge_A]
      have hlog_mr_le2 : Real.log (m_blk r : ℝ) ≤ 2 * Real.log (j : ℝ) := by linarith only [hlog_mr, hlogj_ge2]
      have hll1 : Real.log (Real.log (m_blk r : ℝ)) ≤ Real.log (Real.log (j : ℝ)) + 1 := by
        have hlogmr_pos : 0 < Real.log (m_blk r : ℝ) := lt_of_lt_of_le (by linarith only [hlogj_ge2])
          (Real.log_le_log hj_pos (Nat.cast_le.mpr hj_le_mblk))
        have h1 := Real.log_le_log hlogmr_pos hlog_mr_le2
        rw [Real.log_mul (by norm_num) (by linarith only [hlogj_ge2])] at h1
        linarith only [h1, log_two_lt_one_lil]
      have h1_le_δll : 1 ≤ δ * Real.log (Real.log (j : ℝ)) := by
        have h64 : 1 / δ ≤ (64 / δ) ^ 2 := by
          have hge1 : 1 ≤ 64 / δ := by rw [one_le_div hδ0]; linarith only [hδ1]
          have h1 : 1 / δ ≤ 64 / δ := div_le_div_of_nonneg_right (by norm_num) hδ0.le
          nlinarith only [hge1, h1]
        have := (div_le_iff₀ hδ0).mp (le_trans h64 hll_j_ge)
        linarith only [this]
      linarith only [hll1, h1_le_δll]
    have hshift_le : 16 * Real.sqrt (m_blk r : ℝ) ≤ δ * walkLILScale (m_blk r) := by
      unfold walkLILScale
      have hmr_pos : (0 : ℝ) < (m_blk r : ℝ) := lt_of_lt_of_le hj_pos (Nat.cast_le.mpr hj_le_mblk)
      have hll_mr_ge : (64 / δ) ^ 2 ≤ Real.log (Real.log (m_blk r : ℝ)) := by
        have hlog_le : Real.log (j : ℝ) ≤ Real.log (m_blk r : ℝ) := Real.log_le_log hj_pos (Nat.cast_le.mpr hj_le_mblk)
        have hlogj_pos : 0 < Real.log (j : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hlogj_ge_A
        exact le_trans hll_j_ge (Real.log_le_log hlogj_pos hlog_le)
      have hrt : 64 / δ ≤ Real.sqrt (Real.log (Real.log (m_blk r : ℝ))) := by
        have h := Real.sqrt_le_sqrt hll_mr_ge
        rwa [Real.sqrt_sq (by positivity)] at h
      have h16 : 16 ≤ δ * Real.sqrt (4 * Real.log (Real.log (m_blk r : ℝ))) := by
        have h4 : Real.sqrt (4 * Real.log (Real.log (m_blk r : ℝ))) = 2 * Real.sqrt (Real.log (Real.log (m_blk r : ℝ))) := by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        rw [h4]
        have hmul := mul_le_mul_of_nonneg_left hrt hδ0.le
        rw [mul_div_cancel₀ _ hδ0.ne'] at hmul
        linarith only [hmul]
      have hsplit : Real.sqrt (4 * (m_blk r : ℝ) * Real.log (Real.log (m_blk r : ℝ))) =
          Real.sqrt (m_blk r : ℝ) * Real.sqrt (4 * Real.log (Real.log (m_blk r : ℝ))) := by
        rw [← Real.sqrt_mul hmr_pos.le]; congr 1; ring
      rw [hsplit]
      have hmul := mul_le_mul_of_nonneg_right h16 (Real.sqrt_nonneg (m_blk r : ℝ))
      linarith only [hmul]
    have hscale_cmp : walkLILScale (m_blk r) ≤ (1 + 2 * δ) * walkLILScale j := by
      unfold walkLILScale
      have hprod : 4 * (m_blk r : ℝ) * Real.log (Real.log (m_blk r : ℝ)) ≤
          (1 + 2 * δ) ^ 2 * (4 * (j : ℝ) * Real.log (Real.log (j : ℝ))) := by
        have h1 : (m_blk r : ℝ) * Real.log (Real.log (m_blk r : ℝ)) ≤
            ((1 + 2 * δ) * (j : ℝ)) * ((1 + δ) * Real.log (Real.log (j : ℝ))) :=
          mul_le_mul hmr_le_q2j hll_mr_le
            (le_trans (by positivity) (le_trans hll_j_ge (Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) hlogj_ge_A)
              (Real.log_le_log hj_pos (Nat.cast_le.mpr hj_le_mblk)))))
            (by positivity)
        have h2 : (1 + 2 * δ) * (1 + δ) ≤ (1 + 2 * δ) ^ 2 := by nlinarith only [hδ0]
        have h3 : 0 ≤ 4 * (j : ℝ) * Real.log (Real.log (j : ℝ)) := by
          have : 0 ≤ Real.log (Real.log (j : ℝ)) := le_trans (by positivity) hll_j_ge
          positivity
        nlinarith only [h1, h2, h3]
      calc Real.sqrt (4 * (m_blk r : ℝ) * Real.log (Real.log (m_blk r : ℝ)))
          ≤ Real.sqrt ((1 + 2 * δ) ^ 2 * (4 * (j : ℝ) * Real.log (Real.log (j : ℝ)))) := Real.sqrt_le_sqrt hprod
        _ = (1 + 2 * δ) * Real.sqrt (4 * (j : ℝ) * Real.log (Real.log (j : ℝ))) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hcoef_le : (1 + ε / 2 + δ) * (1 + 2 * δ) ≤ 1 + ε := by
      dsimp only [δ]; nlinarith only [hε0, hε1]
    have hw_nn : 0 ≤ walkLILScale j := Real.sqrt_nonneg _
    have htot_le : (1 + ε / 2) * walkLILScale (m_blk r) + 16 * Real.sqrt (m_blk r : ℝ) ≤
        (1 + ε) * walkLILScale j := by
      have h1 : (1 + ε / 2) * walkLILScale (m_blk r) + 16 * Real.sqrt (m_blk r : ℝ) ≤
          (1 + ε / 2 + δ) * walkLILScale (m_blk r) := by linarith only [hshift_le]
      have h2 : (1 + ε / 2 + δ) * walkLILScale (m_blk r) ≤
          (1 + ε / 2 + δ) * ((1 + 2 * δ) * walkLILScale j) :=
        mul_le_mul_of_nonneg_left hscale_cmp (by positivity)
      have h3 : (1 + ε / 2 + δ) * (1 + 2 * δ) * walkLILScale j ≤ (1 + ε) * walkLILScale j :=
        mul_le_mul_of_nonneg_right hcoef_le hw_nn
      linarith only [h1, h2, h3]
    linarith only [htot_le, hdev]
  -- Apply finite union bound over `r ∈ Icc r_lo r_hi`, then prefix projection + Ottaviani + sharp tail!
  refine le_trans hcover (le_trans (syrTupleLaw_exists_le_sum hm1 (Finset.Icc r_lo r_hi) _) ?_)
  have hblk_bd : ∀ r ∈ Finset.Icc r_lo r_hi,
      syrTupleLaw m (fun u => ∃ j ∈ Finset.Icc 1 (m_blk r),
          (1 + ε / 2) * walkLILScale (m_blk r) + 16 * Real.sqrt (m_blk r : ℝ) ≤
            |2 * (j : ℝ) - (((u.take (m_blk r)).take j).sum : ℝ)|) ≤
      8 * (Real.log q) ^ (-p) * (r : ℝ) ^ (-p) := by
    intro r hr
    rcases Finset.mem_Icc.mp hr with ⟨hr_lo_le, hr_le_hi⟩
    have hmblk_le_m : m_blk r ≤ m := min_le_left _ _
    have hqr_le_mblk : q ^ r ≤ (m_blk r : ℝ) := by
      have h1 : q ^ r ≤ (m : ℝ) := by
        have hfl : (r : ℝ) ≤ Real.log (m : ℝ) / Real.log q :=
          le_trans (Nat.cast_le.mpr hr_le_hi) (Nat.floor_le (div_nonneg
            (Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))) hlogq_pos.le))
        have hmul : (r : ℝ) * Real.log q ≤ Real.log (m : ℝ) := (le_div_iff₀ hlogq_pos).mp hfl
        calc q ^ r = Real.exp ((r : ℝ) * Real.log q) := by rw [Real.exp_nat_mul, Real.exp_log (by linarith only [hq1])]
          _ ≤ Real.exp (Real.log (m : ℝ)) := Real.exp_le_exp.mpr hmul
          _ = (m : ℝ) := Real.exp_log (Nat.cast_pos.mpr hm1)
      have h2 : q ^ r ≤ (⌊q ^ (r + 1)⌋₊ + 1 : ℝ) := by
        have hqr1 : q ^ r ≤ q ^ (r + 1) := pow_le_pow_right₀ hq1.le (by omega)
        linarith only [hqr1, Nat.lt_floor_add_one (q ^ (r + 1))]
      dsimp only [m_blk]
      rcases le_total m (⌊q ^ (r + 1)⌋₊ + 1) with hle | hge
      · rw [min_eq_left hle]; exact h1
      · rw [min_eq_right hge]; exact_mod_cast h2
    have hqr_ge_small : A_small ≤ q ^ r := by
      have h1 : (Real.log (max A_shift A_small) + 1) / Real.log q ≤ (r : ℝ) := by
        have hnat : ⌈(Real.log (max A_shift A_small) + 1) / Real.log q⌉₊ ≤ r := by
          have : ⌈(Real.log (max A_shift A_small) + 1) / Real.log q⌉₊ + 2 ≤ R₀ :=
            le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
          omega
        exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hnat)
      have hmul : Real.log (max A_shift A_small) + 1 ≤ (r : ℝ) * Real.log q := (div_le_iff₀ hlogq_pos).mp h1
      have hmax_pos : 0 < max A_shift A_small := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
      calc A_small ≤ max A_shift A_small := le_max_right _ _
        _ = Real.exp (Real.log (max A_shift A_small)) := (Real.exp_log hmax_pos).symm
        _ ≤ Real.exp ((r : ℝ) * Real.log q) := Real.exp_le_exp.mpr (by linarith only [hmul])
        _ = q ^ r := by rw [Real.exp_nat_mul, Real.exp_log (by linarith only [hq1])]
    have hmblk_ge16 : 16 ≤ m_blk r := by
      have h100 : (100 : ℝ) ≤ (m_blk r : ℝ) := le_trans (by dsimp only [A_small]; linarith only [pow_nonneg (by positivity : (0 : ℝ) ≤ 128 / δ) 4]) (le_trans hqr_ge_small hqr_le_mblk)
      exact_mod_cast (by linarith only [h100] : (16 : ℝ) ≤ (m_blk r : ℝ))
    have hmblk_pos : (0 : ℝ) < (m_blk r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hproj := syrTupleLaw_take_le (by omega : 1 ≤ m_blk r) hmblk_le_m
      (fun v => ∃ j ∈ Finset.Icc 1 (m_blk r),
        (1 + ε / 2) * walkLILScale (m_blk r) + 16 * Real.sqrt (m_blk r : ℝ) ≤
          |2 * (j : ℝ) - ((v.take j).sum : ℝ)|)
    have hott := syrTupleLaw_ottaviani_abs (by omega : 1 ≤ m_blk r) ((1 + ε / 2) * walkLILScale (m_blk r))
    set a_r : ℝ := (1 + ε / 2) * walkLILScale (m_blk r)
    have har_nn : 0 ≤ a_r := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
    -- Check `a_r ≤ min (1/4) (δ / 4) * m_blk r`:
    have har_small : a_r ≤ min (1 / 4 : ℝ) (δ / 4) * (m_blk r : ℝ) := by
      have hmin_eq : min (1 / 4 : ℝ) (δ / 4) = δ / 4 := min_eq_right (by linarith only [hδ1])
      rw [hmin_eq]
      -- Need `(1 + ε/2)^2 * 4 * log(log m_r) * m_r ≤ (δ / 4)^2 * m_r^2`, i.e., `16 * log(log m_r) ≤ (δ/4)^2 * m_r`!
      have hll_le_rt : Real.log (Real.log (m_blk r : ℝ)) ≤ Real.sqrt (m_blk r : ℝ) := by
        have h1 : Real.log (m_blk r : ℝ) ≤ Real.sqrt (m_blk r : ℝ) := by
          have h2 := Real.add_one_le_exp (Real.sqrt (m_blk r : ℝ) / 2)
          have hsq : Real.sqrt (m_blk r : ℝ) ≤ Real.exp (Real.sqrt (m_blk r : ℝ) / 2) := by
            have := Real.sum_le_exp_of_nonneg (show 0 ≤ Real.sqrt (m_blk r : ℝ) / 2 by positivity) 3
            simp [Finset.sum_range_succ, Nat.factorial] at this
            have hrt_ge10 : 10 ≤ Real.sqrt (m_blk r : ℝ) := by
              rw [show (10 : ℝ) = Real.sqrt (10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
              exact Real.sqrt_le_sqrt (by
                have h100 : (100 : ℝ) ≤ A_small := by dsimp only [A_small]; linarith only [pow_nonneg (by positivity : (0 : ℝ) ≤ 128 / δ) 4]
                linarith only [h100, hqr_ge_small, hqr_le_mblk])
            nlinarith only [this, hrt_ge10]
          have hsq2 : (m_blk r : ℝ) ≤ Real.exp (Real.sqrt (m_blk r : ℝ)) := by
            have := mul_le_mul hsq hsq (Real.sqrt_nonneg _) (Real.exp_pos _).le
            rw [Real.mul_self_sqrt hmblk_pos.le, ← Real.exp_add,
                show Real.sqrt (m_blk r : ℝ) / 2 + Real.sqrt (m_blk r : ℝ) / 2 = Real.sqrt (m_blk r : ℝ) by ring] at this
            exact this
          have hlog := Real.log_le_log hmblk_pos hsq2
          rwa [Real.log_exp] at hlog
        have hlog_pos : 0 < Real.log (m_blk r : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < m_blk r by omega))
        have h2 : Real.log (Real.log (m_blk r : ℝ)) ≤ Real.log (m_blk r : ℝ) :=
          by linarith only [Real.log_le_sub_one_of_pos hlog_pos]
        exact le_trans h2 h1
      have hrt_ge : (128 / δ) ^ 2 ≤ Real.sqrt (m_blk r : ℝ) := by
        have hle : ((128 / δ) ^ 2) ^ 2 ≤ (m_blk r : ℝ) := by
          have : ((128 / δ) ^ 2) ^ 2 = (128 / δ) ^ 4 := by ring
          rw [this]
          have : (128 / δ) ^ 4 ≤ A_small := by dsimp only [A_small]; linarith
          exact le_trans this (le_trans hqr_ge_small hqr_le_mblk)
        have hsq := Real.sqrt_le_sqrt hle
        rwa [Real.sqrt_sq (by positivity)] at hsq
      have hsq_ineq : a_r ^ 2 ≤ (δ / 4 * (m_blk r : ℝ)) ^ 2 := by
        have ha2 : a_r ^ 2 = (1 + ε / 2) ^ 2 * (4 * (m_blk r : ℝ) * Real.log (Real.log (m_blk r : ℝ))) := by
          dsimp only [a_r, walkLILScale]
          rw [mul_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) hmblk_pos.le) (log_log_pos_of_ge_sixteen hmblk_ge16).le)]
        have h12 : (1 + ε / 2) ^ 2 ≤ 4 := by nlinarith only [hε0, hε1]
        have h16 : 16 * Real.sqrt (m_blk r : ℝ) ≤ (δ / 4) ^ 2 * (m_blk r : ℝ) := by
          have h1 : 256 / δ ^ 2 ≤ (128 / δ) ^ 2 := by
            conv_rhs => rw [div_pow]
            exact div_le_div_of_nonneg_right (by norm_num : (256 : ℝ) ≤ 128 ^ 2) (sq_nonneg δ)
          have h2 : 256 / δ ^ 2 ≤ Real.sqrt (m_blk r : ℝ) := le_trans h1 hrt_ge
          have h3 : 256 ≤ Real.sqrt (m_blk r : ℝ) * δ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hδ0)).mp h2
          have h4 := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg (m_blk r : ℝ))
          have hrew : Real.sqrt (m_blk r : ℝ) * δ ^ 2 * Real.sqrt (m_blk r : ℝ) = δ ^ 2 * (m_blk r : ℝ) := by
            rw [mul_right_comm, Real.mul_self_sqrt hmblk_pos.le]; ring
          rw [hrew] at h4
          linarith only [h4, show (δ / 4) ^ 2 * (m_blk r : ℝ) = (δ ^ 2 * (m_blk r : ℝ)) / 16 by ring]
        rw [ha2]
        have hstep1 : (1 + ε / 2) ^ 2 * (4 * (m_blk r : ℝ) * Real.log (Real.log (m_blk r : ℝ))) ≤
            16 * (m_blk r : ℝ) * Real.sqrt (m_blk r : ℝ) := by
          have hnn : 0 ≤ 4 * (m_blk r : ℝ) * Real.log (Real.log (m_blk r : ℝ)) :=
            mul_nonneg (by positivity) (log_log_pos_of_ge_sixteen hmblk_ge16).le
          have hm1' := mul_le_mul_of_nonneg_right h12 hnn
          have hm2' := mul_le_mul_of_nonneg_left hll_le_rt (by positivity : 0 ≤ 16 * (m_blk r : ℝ))
          linarith only [hm1', hm2']
        have hstep2 : 16 * (m_blk r : ℝ) * Real.sqrt (m_blk r : ℝ) ≤ ((δ / 4) ^ 2 * (m_blk r : ℝ)) * (m_blk r : ℝ) := by
          have hm' := mul_le_mul_of_nonneg_right h16 hmblk_pos.le
          linarith only [hm', show 16 * (m_blk r : ℝ) * Real.sqrt (m_blk r : ℝ) =
            16 * Real.sqrt (m_blk r : ℝ) * (m_blk r : ℝ) by ring]
        linarith only [hstep1, hstep2, show ((δ / 4) ^ 2 * (m_blk r : ℝ)) * (m_blk r : ℝ) = (δ / 4 * (m_blk r : ℝ)) ^ 2 by ring]
      have hrhs_nn : 0 ≤ δ / 4 * (m_blk r : ℝ) := by positivity
      nlinarith only [hsq_ineq, har_nn, hrhs_nn]
    have hup := syrSumLaw_upper_sharp (by omega : 1 ≤ m_blk r) har_nn
    have hlo := syrSumLaw_lower_sharp hδ0 (by linarith only [hδ1]) (by omega : 1 ≤ m_blk r) har_nn har_small
    have hexp_eq : a_r ^ 2 / (4 * (m_blk r : ℝ)) = (1 + ε / 2) ^ 2 * Real.log (Real.log (m_blk r : ℝ)) := by
      dsimp only [a_r, walkLILScale]
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) hmblk_pos.le) (log_log_pos_of_ge_sixteen hmblk_ge16).le)]
      field_simp [hmblk_pos.ne']
    have hexp_ge_p : p * Real.log (Real.log (m_blk r : ℝ)) ≤ (1 - δ) * (a_r ^ 2 / (4 * (m_blk r : ℝ))) := by
      rw [hexp_eq, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (log_log_pos_of_ge_sixteen hmblk_ge16).le
      dsimp only [p, δ]
      have hdiff : (1 - ε / 16) * (1 + ε / 2) ^ 2 - (1 + 3 * ε / 4) =
          3 * ε / 16 + ε ^ 2 * (12 - ε) / 64 := by ring
      have hnn : 0 ≤ 3 * ε / 16 + ε ^ 2 * (12 - ε) / 64 := by
        have h12' : 0 ≤ 12 - ε := by linarith only [hε1]
        positivity
      linarith only [hdiff, hnn]
    have hlog_mr_ge : (r : ℝ) * Real.log q ≤ Real.log (m_blk r : ℝ) := by
      have h1 := Real.log_le_log (pow_pos (by linarith only [hq1]) r) hqr_le_mblk
      rwa [Real.log_pow] at h1
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrq_pos : 0 < (r : ℝ) * Real.log q := mul_pos hr_pos hlogq_pos
    have hexp_r : Real.exp (-(p * Real.log (Real.log (m_blk r : ℝ)))) ≤ (Real.log q) ^ (-p) * (r : ℝ) ^ (-p) := by
      have hll_ge : Real.log ((r : ℝ) * Real.log q) ≤ Real.log (Real.log (m_blk r : ℝ)) :=
        Real.log_le_log hrq_pos hlog_mr_ge
      calc Real.exp (-(p * Real.log (Real.log (m_blk r : ℝ))))
          ≤ Real.exp (-(p * Real.log ((r : ℝ) * Real.log q))) :=
            Real.exp_le_exp.mpr (by nlinarith only [hll_ge, hp1])
        _ = ((r : ℝ) * Real.log q) ^ (-p) := by
            rw [Real.rpow_def_of_pos hrq_pos]; congr 1; ring
        _ = (Real.log q) ^ (-p) * (r : ℝ) ^ (-p) := by
            rw [Real.mul_rpow hr_pos.le hlogq_pos.le, mul_comm]
    have hup_bd : syrSumLaw (m_blk r) (fun S => a_r ≤ 2 * (m_blk r : ℝ) - (S : ℝ)) ≤
        (Real.log q) ^ (-p) * (r : ℝ) ^ (-p) := by
      refine le_trans hup (le_trans (Real.exp_le_exp.mpr ?_) hexp_r)
      have h1 : (1 - δ) * (a_r ^ 2 / (4 * (m_blk r : ℝ))) ≤ a_r ^ 2 / (4 * (m_blk r : ℝ)) := by
        have hnn : 0 ≤ a_r ^ 2 / (4 * (m_blk r : ℝ)) := by positivity
        nlinarith only [hδ0, hnn]
      linarith only [hexp_ge_p, h1]
    have hlo_bd : syrSumLaw (m_blk r) (fun S => a_r ≤ (S : ℝ) - 2 * (m_blk r : ℝ)) ≤
        (Real.log q) ^ (-p) * (r : ℝ) ^ (-p) := by
      refine le_trans hlo (le_trans (Real.exp_le_exp.mpr ?_) hexp_r)
      rw [show -(1 - δ) * a_r ^ 2 / (4 * (m_blk r : ℝ)) = -((1 - δ) * (a_r ^ 2 / (4 * (m_blk r : ℝ)))) by ring]
      linarith only [hexp_ge_p]
    linarith only [hproj, hott, hup_bd, hlo_bd]
  have hsum_le : ∑ r ∈ Finset.Icc r_lo r_hi,
      syrTupleLaw m (fun u => ∃ j ∈ Finset.Icc 1 (m_blk r),
          (1 + ε / 2) * walkLILScale (m_blk r) + 16 * Real.sqrt (m_blk r : ℝ) ≤
            |2 * (j : ℝ) - (((u.take (m_blk r)).take j).sum : ℝ)|) ≤
      C_ser * ((r_lo - 1 : ℝ) ^ (-(p - 1))) := by
    calc ∑ r ∈ Finset.Icc r_lo r_hi, _
        ≤ ∑ r ∈ Finset.Icc r_lo r_hi, (8 * (Real.log q) ^ (-p) * (r : ℝ) ^ (-p)) :=
          Finset.sum_le_sum hblk_bd
      _ = 8 * (Real.log q) ^ (-p) * ∑ r ∈ Finset.Icc r_lo r_hi, (r : ℝ) ^ (-p) := (Finset.mul_sum _ _ _).symm
      _ ≤ 8 * (Real.log q) ^ (-p) * (((r_lo - 1 : ℝ) ^ (-(p - 1))) / (p - 1)) :=
          mul_le_mul_of_nonneg_left (sum_rpow_neg_le_telescoping hp1 hrlo_ge2) (by positivity)
      _ = C_ser * ((r_lo - 1 : ℝ) ^ (-(p - 1))) := by dsimp only [C_ser]; ring
  -- Finally `C_ser * (r_lo - 1)^(-(p - 1)) ≤ γ` from `r_lo ≥ R₀ + 1 ≥ A_tail`!
  have hrlo_sub_ge : (C_ser / γ + 1) ^ (1 / (p - 1)) ≤ (r_lo : ℝ) - 1 := by
    have h1 : A_tail ≤ (R₀ : ℝ) := by
      have hnat : ⌈A_tail⌉₊ ≤ R₀ := by
        have : ⌈A_tail⌉₊ + 2 ≤ R₀ := le_trans (le_max_left _ _) (le_max_right _ _)
        omega
      exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hnat)
    have h2 : (R₀ : ℝ) ≤ (r_lo : ℝ) - 1 := by
      have hR : (R₀ : ℝ) + 1 ≤ (r_lo : ℝ) := by exact_mod_cast hrlo_ge
      linarith only [hR]
    dsimp only [A_tail] at h1; linarith only [h1, h2]
  have hrlo_pos : 0 < (r_lo : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r_lo : ℝ) := by exact_mod_cast hrlo_ge2
    linarith only [this]
  have hp1_pos : 0 < p - 1 := by linarith only [hp1]
  have hpow_ge : C_ser / γ + 1 ≤ ((r_lo : ℝ) - 1) ^ (p - 1) := by
    have h := Real.rpow_le_rpow (by positivity) hrlo_sub_ge hp1_pos.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hp1_pos.ne', Real.rpow_one] at h
  have hfinal : C_ser * ((r_lo : ℝ) - 1) ^ (-(p - 1)) ≤ γ := by
    rw [Real.rpow_neg hrlo_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hrlo_pos _)]
    have h1 : C_ser / γ ≤ ((r_lo : ℝ) - 1) ^ (p - 1) := by linarith only [hpow_ge]
    have h2 := (div_le_iff₀ hγ).mp h1
    linarith only [h2]
  exact le_trans hsum_le hfinal

/-- **Top Tao Piece `[m_base, ⌊c log X⌋]` Walk Upper LIL (`collatz_walk_upper_lil_top_odd_Icc`)**:
covers `[⌊(1/6) log X / log 2⌋₊, ⌊c log X⌋₊]` with a FIXED `O_{c, ε}(1)` macroscopic grid via
`tv_fixed_horizon_odd_Icc` + `syrSumLaw_abs_sharp` + `collatz_donsker_tightness_walk`! -/
theorem collatz_walk_upper_lil_top_odd_Icc {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {ε γ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hγ : 0 < γ) :
    ∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∀ {X : ℕ}, X₀ ≤ X →
      probOddIcc X (fun N =>
        ∃ j ∈ Finset.Icc ⌊(1 / 6 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊ ⌊c * Real.log (X : ℝ)⌋₊,
          (1 + ε) * walkLILScale j ≤ |2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)|) ≤ γ := by
  -- Fixed macroscopic grid parameter `K_grid` independent of `X`!
  set K_grid : ℕ := ⌈25 * c * Real.log 2 / (1 - c * Real.log (4 / 3 : ℝ))⌉₊ + 2
  have hKg_pos : (0 : ℝ) < (K_grid : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨K_tv, hKtv_pos, htv⟩ := tv_fixed_horizon_odd_Icc 1 le_rfl hc0 hc1
  obtain ⟨C_tw, hCtw_pos, htw⟩ := collatz_donsker_tightness_walk hc0 hc1 1 le_rfl
  set M_pts : ℕ := 2 * K_grid + 2
  have hMpts_pos : (0 : ℝ) < (M_pts : ℝ) := Nat.cast_pos.mpr (by omega)
  set η_tail : ℝ := ε / 4
  have hη0 : 0 < η_tail := by dsimp only [η_tail]; positivity
  have hη1 : η_tail ≤ 1 := by dsimp only [η_tail]; linarith only [hε1]
  -- Choose `L₀` large enough so EVERY error term is `≤ γ / 4`:
  set c_base : ℝ := 1 / (6 * Real.log 2)
  have hcbase_pos : 0 < c_base := div_pos one_pos (mul_pos (by norm_num) log_two_pos_lil)
  -- Need:
  -- 1. `c_base * L ≥ max 200 (exp(exp(100)))` and `(c / K_grid) * L ≥ 2`
  -- 2. `M_pts * (2 * (log(c_base * L / 2))^(-(1 + ε/4)) + K_tv / L) ≤ γ / 2`
  -- 3. `12 * K_grid * exp(-min(η_X^2 * K_grid / (972 * c), η_X * √L / 54)) + C_tw * K_grid / L ≤ γ / 2`
  set B_log : ℝ := max (Real.exp 4) ((8 * (M_pts : ℝ) / γ + 1) ^ (4 / ε))
  set B_osc : ℝ := Real.log (48 * (K_grid : ℝ) / γ + 2)
  set L_req : ℝ := max (max 1000 (4 * (K_grid : ℝ) / c))
    (max (max (2 * Real.exp B_log / c_base + 4) (2 * Real.exp (Real.exp (max (972 * c * B_osc / ((ε / 2) ^ 2 * c_base * (K_grid : ℝ)) + 1) (54 * B_osc / ((ε / 2) * Real.sqrt c_base) + 4))) / c_base + 4))
         (max (8 * (M_pts : ℝ) * K_tv / γ + 4)
              (max (4 * C_tw * (K_grid : ℝ) / γ + 4)
                   ((128 / η_tail) ^ 4 / c_base + 100))))
  set X₀ : ℕ := ⌈Real.exp L_req⌉₊ + 2
  refine ⟨X₀, by omega, fun {X} hX => ?_⟩
  set L : ℝ := Real.log (X : ℝ)
  have hX2 : 2 ≤ X := by omega
  have hL_ge : L_req ≤ L := by
    have h1 : Real.exp L_req ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈Real.exp L_req⌉₊ ≤ X by omega))
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hL1000 : 1000 ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL_ge)
  have hL_pos : 0 < L := by linarith only [hL1000]
  set m_base : ℕ := ⌊(1 / 6 : ℝ) * L / Real.log 2⌋₊
  set m₁ : ℕ := ⌊c * L⌋₊
  by_cases hemp : m₁ < m_base
  · have hev : probOddIcc X (fun N => ∃ j ∈ Finset.Icc m_base m₁,
        (1 + ε) * walkLILScale j ≤ |2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)|) = 0 := by
      unfold probOddIcc; rw [div_eq_zero_iff]; left
      rw [Nat.cast_eq_zero, Finset.card_eq_zero]
      ext N; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      rintro _ ⟨j, hj, _⟩
      have := Finset.mem_Icc.mp hj; omega
    rw [hev]; exact hγ.le
  · push Not at hemp
    have hmbase_eq : (1 / 6 : ℝ) * L / Real.log 2 = c_base * L := by dsimp only [c_base]; ring
    have hmbase_ge : c_base * L / 2 ≤ (m_base : ℝ) := by
      have hfl := Nat.lt_floor_add_one (c_base * L)
      have hcL_ge2 : 2 ≤ c_base * L := by
        have h1 : 2 * Real.exp B_log / c_base ≤ L := by
          have hle : 2 * Real.exp B_log / c_base + 4 ≤ L_req :=
            le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
          linarith only [hle, hL_ge]
        have h2 : 2 * Real.exp B_log ≤ c_base * L := by linarith only [(div_le_iff₀ hcbase_pos).mp h1]
        have h3 : 1 ≤ Real.exp B_log := Real.one_le_exp (le_trans (Real.exp_pos 4).le (le_max_left _ _))
        linarith only [h2, h3]
      dsimp only [m_base]; rw [hmbase_eq]; linarith only [hfl, hcL_ge2]
    have hmbase_ge16 : 16 ≤ m_base := by
      have h1 : 2 * Real.exp B_log ≤ c_base * L := by
        have hL1 : 2 * Real.exp B_log / c_base ≤ L := by
          have hle : 2 * Real.exp B_log / c_base + 4 ≤ L_req :=
            le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
          linarith only [hle, hL_ge]
        linarith only [(div_le_iff₀ hcbase_pos).mp hL1]
      have h2 : 32 ≤ Real.exp B_log := by
        have h4 : 4 ≤ B_log := le_trans (by linarith only [Real.add_one_le_exp (4 : ℝ)]) (le_max_left _ _)
        have h5 : (32 : ℝ) ≤ Real.exp 4 := by
          have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 5
          simp [Finset.sum_range_succ, Nat.factorial] at this
          linarith only [this]
        exact le_trans h5 (Real.exp_le_exp.mpr h4)
      have h16 : (16 : ℝ) ≤ (m_base : ℝ) := by linarith only [hmbase_ge, h1, h2]
      exact_mod_cast h16
    set Δ : ℕ := ⌊(c / (K_grid : ℝ)) * L⌋₊
    have hΔ_ge2 : 2 ≤ Δ := by
      have h1 : 4 * (K_grid : ℝ) / c ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL_ge)
      have h2 : 4 ≤ (c / (K_grid : ℝ)) * L := by
        have h3 : 4 * (K_grid : ℝ) ≤ c * L := by linarith only [(div_le_iff₀ hc0).mp h1]
        rw [div_mul_eq_mul_div, le_div_iff₀ hKg_pos]; linarith only [h3]
      have hfl := Nat.lt_floor_add_one ((c / (K_grid : ℝ)) * L)
      have hlt : 2 < Δ + 1 := by
        exact_mod_cast (show (2 : ℝ) < ((Δ + 1 : ℕ) : ℝ) by push_cast; linarith only [h2, hfl])
      omega
    have hΔ_ge1 : 1 ≤ Δ := by omega
    -- Grid points `u r := min m₁ (m_base + r * Δ)` for `r ∈ Finset.range M_pts`!
    let u_pt : ℕ → ℕ := fun r => min m₁ (m_base + r * Δ)
    have hgrid_cover : ∀ j ∈ Finset.Icc m_base m₁,
        ∃ r ∈ Finset.range M_pts, u_pt r ≤ j ∧ j ≤ u_pt r + Δ := by
      intro j hj
      rcases Finset.mem_Icc.mp hj with ⟨hj_lo, hj_hi⟩
      set r : ℕ := (j - m_base) / Δ
      have hr_lt : r < M_pts := by
        have hΔ_gt : (c / (K_grid : ℝ)) * L / 2 ≤ (Δ : ℝ) := by
          have hfl := Nat.lt_floor_add_one ((c / (K_grid : ℝ)) * L)
          have h4 : 4 ≤ (c / (K_grid : ℝ)) * L := by
            have h1 : 4 * (K_grid : ℝ) / c ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL_ge)
            have h3 : 4 * (K_grid : ℝ) ≤ c * L := by linarith only [(div_le_iff₀ hc0).mp h1]
            rw [div_mul_eq_mul_div, le_div_iff₀ hKg_pos]; linarith only [h3]
          linarith only [hfl, h4]
        have hrΔ : (r : ℝ) * (Δ : ℝ) ≤ c * L := by
          have h1 : r * Δ ≤ j - m_base := Nat.div_mul_le_self (j - m_base) Δ
          have h2 : (j : ℝ) ≤ c * L := le_trans (Nat.cast_le.mpr hj_hi) (Nat.floor_le (by positivity))
          have h3 : ((r * Δ : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (by omega)
          push_cast at h3; linarith only [h3, h2]
        have hr_le : (r : ℝ) ≤ 2 * (K_grid : ℝ) := by
          have h1 : (r : ℝ) * ((c / (K_grid : ℝ)) * L / 2) ≤ c * L :=
            le_trans (mul_le_mul_of_nonneg_left hΔ_gt (Nat.cast_nonneg r)) hrΔ
          have hpos : 0 < c * L / (2 * (K_grid : ℝ)) := by positivity
          have hrew : (r : ℝ) * ((c / (K_grid : ℝ)) * L / 2) = (r : ℝ) * (c * L / (2 * (K_grid : ℝ))) := by ring
          rw [hrew] at h1
          have h2 : (r : ℝ) ≤ (c * L) / (c * L / (2 * (K_grid : ℝ))) := (le_div_iff₀ hpos).mpr h1
          have h3 : (c * L) / (c * L / (2 * (K_grid : ℝ))) = 2 * (K_grid : ℝ) := by
            field_simp [hc0.ne', hL_pos.ne', hKg_pos.ne']
          linarith only [h2, h3]
        have hr_nat : r ≤ 2 * K_grid := by exact_mod_cast (by push_cast; exact hr_le : (r : ℝ) ≤ ((2 * K_grid : ℕ) : ℝ))
        dsimp only [M_pts]; omega
      have hmul_le : m_base + r * Δ ≤ j := by
        have hdiv : r * Δ ≤ j - m_base := Nat.div_mul_le_self (j - m_base) Δ
        omega
      have hmul_lt : j ≤ m_base + r * Δ + Δ := by
        have hdiv : j - m_base < r * Δ + Δ := Nat.lt_div_mul_add (a := j - m_base) (b := Δ) hΔ_ge1
        omega
      have hu_eq : u_pt r = m_base + r * Δ := min_eq_right (le_trans hmul_le hj_hi)
      exact ⟨r, Finset.mem_range.mpr hr_lt, by rw [hu_eq]; exact hmul_le, by rw [hu_eq]; exact hmul_lt⟩
    -- Split the top event into: (1) any grid point `u_pt r` exceeds `(1 + ε/2) * walkLILScale (u_pt r)`
    -- OR (2) oscillation `|W_j - W_{u_pt r}| ≥ (ε/2) * walkLILScale m_base`!
    set η_osc : ℝ := (ε / 2) * walkLILScale m_base / Real.sqrt (2 * L)
    have hηosc_pos : 0 < η_osc := div_pos (mul_pos (by positivity) (walkLILScale_pos hmbase_ge16)) (by positivity)
    have hsplit_ev : ∀ N : ℕ,
        (∃ j ∈ Finset.Icc m_base m₁, (1 + ε) * walkLILScale j ≤ |2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)|) →
        (∃ r ∈ Finset.range M_pts, (1 + ε / 2) * walkLILScale (u_pt r) ≤
            |2 * (u_pt r : ℝ) - ((syracuseVals (u_pt r) N).sum : ℝ)|) ∨
        (∃ i j : ℕ, i ≤ m₁ ∧ j ≤ m₁ ∧ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ Δ ∧
            η_osc ≤ |(2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) / Real.sqrt (2 * L) -
                     (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) / Real.sqrt (2 * L)|) := by
      intro N ⟨j, hj, hdev⟩
      obtain ⟨r, hr, hu_le_j, hj_le_uΔ⟩ := hgrid_cover j hj
      have hj_lo : m_base ≤ j := (Finset.mem_Icc.mp hj).1
      have hj_hi : j ≤ m₁ := (Finset.mem_Icc.mp hj).2
      have hu_ge_base : m_base ≤ u_pt r := le_min hemp (Nat.le_add_right _ _)
      have hu_le_m1 : u_pt r ≤ m₁ := min_le_left _ _
      by_cases hgrid : (1 + ε / 2) * walkLILScale (u_pt r) ≤
          |2 * (u_pt r : ℝ) - ((syracuseVals (u_pt r) N).sum : ℝ)|
      · exact Or.inl ⟨r, hr, hgrid⟩
      · right; push Not at hgrid
        refine ⟨j, u_pt r, hj_hi, hu_le_m1, ?_, ?_⟩
        · omega
        · have hw_mono1 : walkLILScale (u_pt r) ≤ walkLILScale j := walkLILScale_mono (by omega) hu_le_j
          have hw_mono2 : walkLILScale m_base ≤ walkLILScale j := walkLILScale_mono hmbase_ge16 hj_lo
          have htri : |2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)| ≤
              |2 * (u_pt r : ℝ) - ((syracuseVals (u_pt r) N).sum : ℝ)| +
              |(2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) -
               (2 * (u_pt r : ℝ) - ((syracuseVals (u_pt r) N).sum : ℝ))| := by
            have h := abs_add_le (2 * (u_pt r : ℝ) - ((syracuseVals (u_pt r) N).sum : ℝ))
              ((2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) - (2 * (u_pt r : ℝ) - ((syracuseVals (u_pt r) N).sum : ℝ)))
            simpa only [add_sub_cancel] using h
          have hdiff_ge : (ε / 2) * walkLILScale m_base ≤
              |(2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) -
               (2 * (u_pt r : ℝ) - ((syracuseVals (u_pt r) N).sum : ℝ))| := by
            nlinarith only [hdev, hgrid, hw_mono1, hw_mono2, htri, hε0]
          rw [← sub_div, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity : 0 < 2 * L))]
          exact div_le_div_of_nonneg_right hdiff_ge (Real.sqrt_nonneg _)
    -- Helper: finite union bound on `probOddIcc`:
    have hprob_exists : ∀ (s : Finset ℕ) (P : ℕ → ℕ → Prop),
        probOddIcc X (fun N => ∃ r ∈ s, P r N) ≤ ∑ r ∈ s, probOddIcc X (P r) := by
      intro s P
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.notMem_empty, false_and, exists_false, Finset.sum_empty]
        unfold probOddIcc; simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        have h1 : probOddIcc X (fun N => ∃ r ∈ insert a s, P r N) ≤
            probOddIcc X (fun N => P a N ∨ ∃ r ∈ s, P r N) :=
          probOddIcc_mono X fun N _ ⟨r, hr, hP⟩ => by
            rcases Finset.mem_insert.mp hr with rfl | hrs
            · exact Or.inl hP
            · exact Or.inr ⟨r, hrs, hP⟩
        exact le_trans h1 (le_trans (probOddIcc_or_le X _ _) (add_le_add le_rfl ih))
    have hstep1 := le_trans (probOddIcc_mono X fun N _ hN => hsplit_ev N hN) (probOddIcc_or_le X _ _)
    -- Part A: Bound each fixed grid point `r < M_pts` via `tv_fixed_horizon_odd_Icc` + `syrSumLaw_abs_sharp`!
    have hPartA : probOddIcc X (fun N => ∃ r ∈ Finset.range M_pts,
          (1 + ε / 2) * walkLILScale (u_pt r) ≤ |2 * (u_pt r : ℝ) - ((syracuseVals (u_pt r) N).sum : ℝ)|) ≤
        γ / 2 := by
      refine le_trans (hprob_exists (Finset.range M_pts) _) ?_
      have hpt : ∀ r ∈ Finset.range M_pts,
          probOddIcc X (fun N => (1 + ε / 2) * walkLILScale (u_pt r) ≤
              |2 * (u_pt r : ℝ) - ((syracuseVals (u_pt r) N).sum : ℝ)|) ≤
            γ / (2 * (M_pts : ℝ)) := by
        intro r _
        have hu_ge_base : m_base ≤ u_pt r := le_min hemp (Nat.le_add_right _ _)
        have hu_le_m1 : u_pt r ≤ m₁ := min_le_left _ _
        have hu_ge16 : 16 ≤ u_pt r := le_trans hmbase_ge16 hu_ge_base
        have hu_pos : (0 : ℝ) < (u_pt r : ℝ) := Nat.cast_pos.mpr (by omega)
        have htv_r := htv hX2 hu_le_m1 (fun S => (1 + ε / 2) * walkLILScale (u_pt r) ≤ |2 * (u_pt r : ℝ) - (S : ℝ)|)
        have htv_le : probOddIcc X (fun N => (1 + ε / 2) * walkLILScale (u_pt r) ≤
            |2 * (u_pt r : ℝ) - ((syracuseVals (u_pt r) N).sum : ℝ)|) ≤
            syrSumLaw (u_pt r) (fun S => (1 + ε / 2) * walkLILScale (u_pt r) ≤ |2 * (u_pt r : ℝ) - (S : ℝ)|) +
            K_tv / L := by
          have h1 := (abs_le.mp htv_r).2
          rw [Nat.cast_one, Real.rpow_neg_one, ← div_eq_mul_inv] at h1
          linarith only [h1]
        -- Check `x_r := (1 + ε/2) * walkLILScale (u_pt r) ≤ min (1/4) (η_tail / 4) * (u_pt r)`:
        set x_r : ℝ := (1 + ε / 2) * walkLILScale (u_pt r)
        have hxr_nn : 0 ≤ x_r := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
        have hxr_small : x_r ≤ min (1 / 4 : ℝ) (η_tail / 4) * (u_pt r : ℝ) := by
          have hmin_eq : min (1 / 4 : ℝ) (η_tail / 4) = η_tail / 4 := min_eq_right (by dsimp only [η_tail]; linarith only [hε1])
          rw [hmin_eq]
          have hu_ge_big : (128 / η_tail) ^ 4 / 2 ≤ (u_pt r : ℝ) := by
            have hL_big : (128 / η_tail) ^ 4 / c_base ≤ L := by
              have h1 : (128 / η_tail) ^ 4 / c_base + 100 ≤ L_req :=
                le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
              linarith only [h1, hL_ge]
            have hcL : (128 / η_tail) ^ 4 ≤ c_base * L := by linarith only [(div_le_iff₀ hcbase_pos).mp hL_big]
            have huR : (m_base : ℝ) ≤ (u_pt r : ℝ) := Nat.cast_le.mpr hu_ge_base
            linarith only [hcL, hmbase_ge, huR]
          have hrt_ge : (64 / η_tail) ^ 2 ≤ Real.sqrt (u_pt r : ℝ) := by
            have hle : ((64 / η_tail) ^ 2) ^ 2 ≤ (u_pt r : ℝ) := by
              have h1 : ((64 / η_tail) ^ 2) ^ 2 ≤ (128 / η_tail) ^ 4 / 2 := by
                have hrew1 : ((64 / η_tail) ^ 2) ^ 2 = (64 : ℝ) ^ 4 / η_tail ^ 4 := by ring
                have hrew2 : (128 / η_tail) ^ 4 / 2 = ((128 : ℝ) ^ 4 / 2) / η_tail ^ 4 := by ring
                rw [hrew1, hrew2]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
              exact le_trans h1 hu_ge_big
            have hsq := Real.sqrt_le_sqrt hle
            rwa [Real.sqrt_sq (by positivity)] at hsq
          have hll_le_rt : Real.log (Real.log (u_pt r : ℝ)) ≤ Real.sqrt (u_pt r : ℝ) := by
            have hrt_ge10 : 10 ≤ Real.sqrt (u_pt r : ℝ) := by
              have h1 : (10 : ℝ) ≤ (64 / η_tail) ^ 2 := by
                have : 64 ≤ 64 / η_tail := by rw [le_div_iff₀ hη0]; linarith only [hη1]
                nlinarith only [this]
              linarith only [h1, hrt_ge]
            have hsq : Real.sqrt (u_pt r : ℝ) ≤ Real.exp (Real.sqrt (u_pt r : ℝ) / 2) := by
              have := Real.sum_le_exp_of_nonneg (show 0 ≤ Real.sqrt (u_pt r : ℝ) / 2 by positivity) 3
              simp [Finset.sum_range_succ, Nat.factorial] at this
              nlinarith only [this, hrt_ge10]
            have hsq2 : (u_pt r : ℝ) ≤ Real.exp (Real.sqrt (u_pt r : ℝ)) := by
              have := mul_le_mul hsq hsq (Real.sqrt_nonneg _) (Real.exp_pos _).le
              rw [Real.mul_self_sqrt hu_pos.le, ← Real.exp_add,
                  show Real.sqrt (u_pt r : ℝ) / 2 + Real.sqrt (u_pt r : ℝ) / 2 = Real.sqrt (u_pt r : ℝ) by ring] at this
              exact this
            have hlog := Real.log_le_log hu_pos hsq2
            rw [Real.log_exp] at hlog
            have hlog_pos : 0 < Real.log (u_pt r : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < u_pt r by omega))
            linarith only [hlog, Real.log_le_sub_one_of_pos hlog_pos]
          have hsq_ineq : x_r ^ 2 ≤ (η_tail / 4 * (u_pt r : ℝ)) ^ 2 := by
            have hx2 : x_r ^ 2 = (1 + ε / 2) ^ 2 * (4 * (u_pt r : ℝ) * Real.log (Real.log (u_pt r : ℝ))) := by
              dsimp only [x_r, walkLILScale]
              rw [mul_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) hu_pos.le) (log_log_pos_of_ge_sixteen hu_ge16).le)]
            have h12 : (1 + ε / 2) ^ 2 ≤ 4 := by nlinarith only [hε0, hε1]
            have h16 : 16 * Real.sqrt (u_pt r : ℝ) ≤ (η_tail / 4) ^ 2 * (u_pt r : ℝ) := by
              have h1 : 256 / η_tail ^ 2 ≤ (64 / η_tail) ^ 2 := by
                conv_rhs => rw [div_pow]
                exact div_le_div_of_nonneg_right (by norm_num : (256 : ℝ) ≤ 64 ^ 2) (sq_nonneg η_tail)
              have h2 : 256 ≤ Real.sqrt (u_pt r : ℝ) * η_tail ^ 2 := (div_le_iff₀ (sq_pos_of_pos hη0)).mp (le_trans h1 hrt_ge)
              have h3 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg (u_pt r : ℝ))
              have hrew : Real.sqrt (u_pt r : ℝ) * η_tail ^ 2 * Real.sqrt (u_pt r : ℝ) = η_tail ^ 2 * (u_pt r : ℝ) := by
                rw [mul_right_comm, Real.mul_self_sqrt hu_pos.le]; ring
              rw [hrew] at h3
              linarith only [h3, show (η_tail / 4) ^ 2 * (u_pt r : ℝ) = (η_tail ^ 2 * (u_pt r : ℝ)) / 16 by ring]
            rw [hx2]
            have hnn : 0 ≤ 4 * (u_pt r : ℝ) * Real.log (Real.log (u_pt r : ℝ)) :=
              mul_nonneg (by positivity) (log_log_pos_of_ge_sixteen hu_ge16).le
            have hs1 : (1 + ε / 2) ^ 2 * (4 * (u_pt r : ℝ) * Real.log (Real.log (u_pt r : ℝ))) ≤
                16 * (u_pt r : ℝ) * Real.sqrt (u_pt r : ℝ) := by
              have hm1' := mul_le_mul_of_nonneg_right h12 hnn
              have hm2' := mul_le_mul_of_nonneg_left hll_le_rt (by positivity : 0 ≤ 16 * (u_pt r : ℝ))
              linarith only [hm1', hm2']
            have hs2 : 16 * (u_pt r : ℝ) * Real.sqrt (u_pt r : ℝ) ≤ ((η_tail / 4) ^ 2 * (u_pt r : ℝ)) * (u_pt r : ℝ) := by
              have hm' := mul_le_mul_of_nonneg_right h16 hu_pos.le
              linarith only [hm', show 16 * (u_pt r : ℝ) * Real.sqrt (u_pt r : ℝ) =
                16 * Real.sqrt (u_pt r : ℝ) * (u_pt r : ℝ) by ring]
            linarith only [hs1, hs2, show ((η_tail / 4) ^ 2 * (u_pt r : ℝ)) * (u_pt r : ℝ) = (η_tail / 4 * (u_pt r : ℝ)) ^ 2 by ring]
          have hrhs_nn : 0 ≤ η_tail / 4 * (u_pt r : ℝ) := by positivity
          nlinarith only [hsq_ineq, hxr_nn, hrhs_nn]
        have htail := syrSumLaw_abs_sharp hη0 hη1 (by omega : 1 ≤ u_pt r) hxr_nn hxr_small
        have hexp_eq : (1 - η_tail) * x_r ^ 2 / (4 * (u_pt r : ℝ)) =
            (1 - η_tail) * (1 + ε / 2) ^ 2 * Real.log (Real.log (u_pt r : ℝ)) := by
          dsimp only [x_r, walkLILScale]
          rw [mul_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) hu_pos.le) (log_log_pos_of_ge_sixteen hu_ge16).le)]
          field_simp [hu_pos.ne']
        have hcoef_ge : ε / 4 ≤ (1 - η_tail) * (1 + ε / 2) ^ 2 := by
          dsimp only [η_tail]
          have h1 : 1 - ε / 4 ≥ 3 / 4 := by linarith only [hε1]
          have h2 : (1 + ε / 2) ^ 2 ≥ 1 := by nlinarith only [hε0]
          nlinarith only [h1, h2, hε1]
        have hlog_u_ge : Real.exp B_log ≤ (u_pt r : ℝ) := by
          have h1 : 2 * Real.exp B_log / c_base ≤ L := by
            have hle : 2 * Real.exp B_log / c_base + 4 ≤ L_req :=
              le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
            linarith only [hle, hL_ge]
          have h2 : 2 * Real.exp B_log ≤ c_base * L := by linarith only [(div_le_iff₀ hcbase_pos).mp h1]
          have h3 : (m_base : ℝ) ≤ (u_pt r : ℝ) := Nat.cast_le.mpr hu_ge_base
          linarith only [h2, hmbase_ge, h3]
        have hlog_u_geB : B_log ≤ Real.log (u_pt r : ℝ) := by
          have h1 := Real.log_le_log (Real.exp_pos _) hlog_u_ge
          rwa [Real.log_exp] at h1
        have hB_pos : 0 < B_log := lt_of_lt_of_le (Real.exp_pos 4) (le_max_left _ _)
        have htail_bd : 2 * Real.exp (-(1 - η_tail) * x_r ^ 2 / (4 * (u_pt r : ℝ))) ≤ γ / (4 * (M_pts : ℝ)) := by
          rw [show -(1 - η_tail) * x_r ^ 2 / (4 * (u_pt r : ℝ)) = -((1 - η_tail) * x_r ^ 2 / (4 * (u_pt r : ℝ))) by ring,
              hexp_eq]
          have h1 : (ε / 4) * Real.log B_log ≤ (1 - η_tail) * (1 + ε / 2) ^ 2 * Real.log (Real.log (u_pt r : ℝ)) :=
            mul_le_mul hcoef_ge (Real.log_le_log hB_pos hlog_u_geB)
              (Real.log_nonneg (by
                have : 1 ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
                exact le_trans this (le_max_left _ _)))
              (by dsimp only [η_tail]; positivity)
          have h2 : Real.exp (-((1 - η_tail) * (1 + ε / 2) ^ 2 * Real.log (Real.log (u_pt r : ℝ)))) ≤ B_log ^ (-(ε / 4)) := by
            rw [Real.rpow_def_of_pos hB_pos, show Real.log B_log * -(ε / 4) = -((ε / 4) * Real.log B_log) by ring]
            exact Real.exp_le_exp.mpr (by linarith only [h1])
          have h3 : (8 * (M_pts : ℝ) / γ + 1) ≤ B_log ^ (ε / 4) := by
            have hle : (8 * (M_pts : ℝ) / γ + 1) ^ (4 / ε) ≤ B_log := le_max_right _ _
            have hpow := Real.rpow_le_rpow (by positivity) hle (by positivity : (0 : ℝ) ≤ ε / 4)
            rwa [← Real.rpow_mul (by positivity), show (4 / ε) * (ε / 4) = 1 by field_simp [hε0.ne'], Real.rpow_one] at hpow
          have h4 : 2 * B_log ^ (-(ε / 4)) ≤ γ / (4 * (M_pts : ℝ)) := by
            rw [Real.rpow_neg hB_pos.le, ← div_eq_mul_inv, div_le_div_iff₀ (Real.rpow_pos_of_pos hB_pos _) (by positivity)]
            have h5 : 8 * (M_pts : ℝ) / γ ≤ B_log ^ (ε / 4) := by linarith only [h3]
            have h6 := (div_le_iff₀ hγ).mp h5
            linarith only [h6]
          linarith only [h2, h4, mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2)]
        have hKtv_bd : K_tv / L ≤ γ / (4 * (M_pts : ℝ)) := by
          have hL_tv : 8 * (M_pts : ℝ) * K_tv / γ ≤ L := by
            have h1 : 8 * (M_pts : ℝ) * K_tv / γ + 4 ≤ L_req :=
              le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
            linarith only [h1, hL_ge]
          rw [div_le_div_iff₀ hL_pos (by positivity)]
          have h2 := (div_le_iff₀ hγ).mp hL_tv
          nlinarith only [h2, hMpts_pos, hKtv_pos]
        have hadd : γ / (4 * (M_pts : ℝ)) + γ / (4 * (M_pts : ℝ)) = γ / (2 * (M_pts : ℝ)) := by ring
        linarith only [htv_le, htail, htail_bd, hKtv_bd, hadd]
      calc ∑ r ∈ Finset.range M_pts, _
          ≤ ∑ _r ∈ Finset.range M_pts, (γ / (2 * (M_pts : ℝ))) := Finset.sum_le_sum hpt
        _ = (M_pts : ℝ) * (γ / (2 * (M_pts : ℝ))) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = γ / 2 := by field_simp [hMpts_pos.ne']
    -- Part B: Bound oscillation via `collatz_donsker_tightness_walk` at `K_grid` and growing `η_osc`!
    have hPartB : probOddIcc X (fun N => ∃ i j : ℕ, i ≤ m₁ ∧ j ≤ m₁ ∧ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ Δ ∧
          η_osc ≤ |(2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) / Real.sqrt (2 * L) -
                   (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) / Real.sqrt (2 * L)|) ≤
        γ / 2 := by
      have htw_app := htw hX2 (le_rfl : ⌈25 * c * Real.log 2 / (1 - c * Real.log (4 / 3 : ℝ))⌉₊ + 2 ≤ K_grid) hηosc_pos
      have hLeq : Real.log (X : ℝ) = L := rfl
      rw [hLeq, Nat.cast_one, Real.rpow_neg_one] at htw_app
      -- Show BOTH `η_osc^2 * K_grid / (972 * c) ≥ B_osc` AND `η_osc * √L / 54 ≥ B_osc`!
      set R_osc : ℝ := max (972 * c * B_osc / ((ε / 2) ^ 2 * c_base * (K_grid : ℝ)) + 1)
                           (54 * B_osc / ((ε / 2) * Real.sqrt c_base) + 4)
      have hll_mbase : R_osc ≤ Real.log (Real.log (m_base : ℝ)) := by
        have hL_osc : 2 * Real.exp (Real.exp R_osc) / c_base ≤ L := by
          have h1 : 2 * Real.exp (Real.exp R_osc) / c_base + 4 ≤ L_req :=
            le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
          linarith only [h1, hL_ge]
        have hm_ge : Real.exp (Real.exp R_osc) ≤ (m_base : ℝ) := by
          have h2 : 2 * Real.exp (Real.exp R_osc) ≤ c_base * L := by linarith only [(div_le_iff₀ hcbase_pos).mp hL_osc]
          linarith only [h2, hmbase_ge]
        have h1 := Real.log_le_log (Real.exp_pos _) hm_ge
        rw [Real.log_exp] at h1
        have h2 := Real.log_le_log (Real.exp_pos _) h1
        rwa [Real.log_exp] at h2
      have hηosc_sq : (ε / 2) ^ 2 * c_base * R_osc ≤ η_osc ^ 2 := by
        dsimp only [η_osc, walkLILScale]
        conv_rhs =>
          rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg m_base))
                (log_log_pos_of_ge_sixteen hmbase_ge16).le),
              Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * L)]
        have h1 : (ε / 2) ^ 2 * c_base * R_osc * (2 * L) ≤
            (ε / 2) ^ 2 * (4 * (m_base : ℝ) * Real.log (Real.log (m_base : ℝ))) := by
          have hm1' : c_base * L * 2 ≤ 4 * (m_base : ℝ) := by linarith only [hmbase_ge]
          have hBnn : 0 ≤ B_osc := Real.log_nonneg (by linarith only [show (0 : ℝ) ≤ 48 * (K_grid : ℝ) / γ by positivity])
          have hR_nn : 0 ≤ R_osc := le_trans (by positivity : (0 : ℝ) ≤ 54 * B_osc / ((ε / 2) * Real.sqrt c_base) + 4) (le_max_right _ _)
          have hm2' := mul_le_mul hm1' hll_mbase hR_nn (by positivity)
          have hmul := mul_le_mul_of_nonneg_left hm2' (sq_nonneg (ε / 2))
          linarith only [hmul, show (ε / 2) ^ 2 * (c_base * L * 2 * R_osc) = (ε / 2) ^ 2 * c_base * R_osc * (2 * L) by ring]
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * L)]
        exact h1
      have hterm1 : B_osc ≤ η_osc ^ 2 * (K_grid : ℝ) / (972 * c) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : 972 * c * B_osc / ((ε / 2) ^ 2 * c_base * (K_grid : ℝ)) ≤ R_osc :=
          le_trans (by linarith) (le_max_left _ _)
        have h2 : 972 * c * B_osc ≤ R_osc * ((ε / 2) ^ 2 * c_base * (K_grid : ℝ)) :=
          (div_le_iff₀ (by positivity)).mp h1
        have h3 := mul_le_mul_of_nonneg_right hηosc_sq hKg_pos.le
        linarith only [h2, h3]
      have hterm2 : B_osc ≤ η_osc * Real.sqrt L / 54 := by
        rw [le_div_iff₀ (by norm_num)]
        have hR_ge : 54 * B_osc / ((ε / 2) * Real.sqrt c_base) ≤ R_osc :=
          le_trans (by linarith) (le_max_right _ _)
        have hR_ge1 : 1 ≤ R_osc := le_trans (by
          have hBnn : 0 ≤ B_osc := Real.log_nonneg (by linarith only [show (0 : ℝ) ≤ 48 * (K_grid : ℝ) / γ by positivity])
          have : 0 ≤ 54 * B_osc / ((ε / 2) * Real.sqrt c_base) := by positivity
          linarith only [this]) (le_max_right _ _)
        have hrtR_ge : 54 * B_osc / ((ε / 2) * Real.sqrt c_base) ≤ Real.sqrt R_osc * Real.sqrt L := by
          have hrtL_ge_rtR : Real.sqrt R_osc ≤ Real.sqrt L := by
            have hR_le_L : R_osc ≤ L := by
              have h1 : 2 * Real.exp (Real.exp R_osc) / c_base ≤ L := by
                have hle : 2 * Real.exp (Real.exp R_osc) / c_base + 4 ≤ L_req :=
                  le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
                linarith only [hle, hL_ge]
              have h2 : R_osc ≤ Real.exp R_osc := by linarith only [Real.add_one_le_exp R_osc]
              have h3 : Real.exp R_osc ≤ Real.exp (Real.exp R_osc) := Real.exp_le_exp.mpr h2
              have h4 : c_base ≤ 1 := by
                dsimp only [c_base]; rw [div_le_one (by positivity)]
                linarith only [Real.log_two_gt_d9]
              have h5 : 2 * Real.exp (Real.exp R_osc) ≤ 2 * Real.exp (Real.exp R_osc) / c_base := by
                rw [le_div_iff₀ hcbase_pos]; nlinarith only [h4, Real.exp_pos (Real.exp R_osc)]
              linarith only [h1, h2, h3, h5, Real.exp_pos (Real.exp R_osc)]
            exact Real.sqrt_le_sqrt hR_le_L
          have hmul : R_osc ≤ Real.sqrt R_osc * Real.sqrt L := by
            have := mul_le_mul_of_nonneg_left hrtL_ge_rtR (Real.sqrt_nonneg R_osc)
            rwa [Real.mul_self_sqrt (by linarith only [hR_ge1])] at this
          exact le_trans hR_ge hmul
        have hη_lb : (ε / 2) * Real.sqrt c_base * Real.sqrt R_osc ≤ η_osc := by
          have hsq := Real.sqrt_le_sqrt hηosc_sq
          rw [Real.sqrt_sq hηosc_pos.le, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
              Real.sqrt_sq (by positivity)] at hsq
          exact hsq
        have h1 : 54 * B_osc ≤ (ε / 2) * Real.sqrt c_base * (Real.sqrt R_osc * Real.sqrt L) := by
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < (ε / 2) * Real.sqrt c_base)).mp hrtR_ge
          linarith only [this]
        have h2 := mul_le_mul_of_nonneg_right hη_lb (Real.sqrt_nonneg L)
        linarith only [h1, h2]
      have hexp_bd : 12 * (K_grid : ℝ) * Real.exp (-min (η_osc ^ 2 * (K_grid : ℝ) / (972 * c)) (η_osc * Real.sqrt L / 54)) ≤ γ / 4 := by
        have hmin_ge : B_osc ≤ min (η_osc ^ 2 * (K_grid : ℝ) / (972 * c)) (η_osc * Real.sqrt L / 54) :=
          le_min hterm1 hterm2
        have he1 : Real.exp (-min (η_osc ^ 2 * (K_grid : ℝ) / (972 * c)) (η_osc * Real.sqrt L / 54)) ≤ Real.exp (-B_osc) :=
          Real.exp_le_exp.mpr (by linarith only [hmin_ge])
        have he2 : Real.exp (-B_osc) = 1 / (48 * (K_grid : ℝ) / γ + 2) := by
          dsimp only [B_osc]; rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
        have he3 : 12 * (K_grid : ℝ) * (1 / (48 * (K_grid : ℝ) / γ + 2)) ≤ γ / 4 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          have hrew : γ * (48 * (K_grid : ℝ) / γ + 2) = 48 * (K_grid : ℝ) + 2 * γ := by field_simp [hγ.ne']
          linarith only [hrew, hγ]
        calc 12 * (K_grid : ℝ) * Real.exp (-min (η_osc ^ 2 * (K_grid : ℝ) / (972 * c)) (η_osc * Real.sqrt L / 54))
            ≤ 12 * (K_grid : ℝ) * Real.exp (-B_osc) := mul_le_mul_of_nonneg_left he1 (by positivity)
          _ = 12 * (K_grid : ℝ) * (1 / (48 * (K_grid : ℝ) / γ + 2)) := by rw [he2]
          _ ≤ γ / 4 := he3
      have hCtw_bd : C_tw * (K_grid : ℝ) * L⁻¹ ≤ γ / 4 := by
        have hL_tw : 4 * C_tw * (K_grid : ℝ) / γ ≤ L := by
          have h1 : 4 * C_tw * (K_grid : ℝ) / γ + 4 ≤ L_req :=
            le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
          linarith only [h1, hL_ge]
        rw [← div_eq_mul_inv, div_le_div_iff₀ hL_pos (by norm_num)]
        have h2 := (div_le_iff₀ hγ).mp hL_tw
        linarith only [h2]
      linarith only [htw_app, hexp_bd, hCtw_bd]
    linarith only [hstep1, hPartA, hPartB]

/-- **Combined Unconditional Walk Upper LIL on `oddIcc X` (`collatz_walk_upper_lil_odd_Icc`)**:
for EVERY `0 < c < 1 / log(4/3)`, EVERY diverging `m₀ : ℕ → ℕ` (`m₀(X) → ∞`), and EVERY `ε > 0`:
`probOddIcc X (fun N => ∀ j ∈ Icc (m₀ X) ⌊c log X⌋₊, |2j - S_j(N)| ≤ (1 + ε) √(4 j log log j)) → 1`! -/
theorem collatz_walk_upper_lil_odd_Icc {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {m₀ : ℕ → ℕ} (hm₀ : Filter.Tendsto m₀ Filter.atTop Filter.atTop) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun X : ℕ =>
      probOddIcc X (fun N => ∀ j ∈ Finset.Icc (m₀ X) ⌊c * Real.log (X : ℝ)⌋₊,
        |2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)| ≤ (1 + ε) * walkLILScale j))
      Filter.atTop (nhds 1) := by
  set ε' : ℝ := min ε 1
  have hε'0 : 0 < ε' := lt_min hε zero_lt_one
  have hε'1 : ε' ≤ 1 := min_le_right _ _
  have hε'_le : ε' ≤ ε := min_le_left _ _
  rw [Metric.tendsto_atTop]
  intro γ hγ
  obtain ⟨M₀, hM₀16, hbase_law⟩ := syrTupleLaw_upper_lil hε'0 hε'1 (show 0 < γ / 4 by positivity)
  obtain ⟨X_top, hXtop2, htop⟩ := collatz_walk_upper_lil_top_odd_Icc hc0 hc1 hε'0 hε'1 (show 0 < γ / 4 by positivity)
  obtain ⟨X_m0, hXm0⟩ := Filter.eventually_atTop.mp (hm₀.eventually_ge_atTop M₀)
  set L_err : ℝ := max 1000 (max (1000 * Real.log (136 / γ + 2) / 9 + 1) (16 / γ + 1))
  set X₀ : ℕ := max (max X_top X_m0) (⌈Real.exp L_err⌉₊ + 2)
  refine ⟨X₀, fun X hX => ?_⟩
  have hX2 : 2 ≤ X := le_trans hXtop2 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX))
  have hL_ge : L_err ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp L_err ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈Real.exp L_err⌉₊ ≤ X by omega))
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hL1000 : 1000 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hL_ge
  have hL_pos : 0 < Real.log (X : ℝ) := by linarith only [hL1000]
  have hm0_ge : M₀ ≤ m₀ X := hXm0 X (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX))
  set m_base : ℕ := ⌊(1 / 6 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊
  set m₁ : ℕ := ⌊c * Real.log (X : ℝ)⌋₊
  set Good : ℕ → Prop := fun N => ∀ j ∈ Finset.Icc (m₀ X) m₁,
    |2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)| ≤ (1 + ε) * walkLILScale j
  -- Complement bound: `1 - probOddIcc X Good = probOddIcc X (¬ Good)`!
  have hcompl : 1 - probOddIcc X Good = probOddIcc X (fun N => ¬ Good N) :=
    probOddIcc_compl (by omega) Good
  -- Split `¬ Good N` into base piece `[m₀ X, min m_base m₁]` and top piece `[m_base, m₁]`!
  set m_b : ℕ := min m_base m₁
  have hsplit_notG : probOddIcc X (fun N => ¬ Good N) ≤
      probOddIcc X (fun N => ∃ j ∈ Finset.Icc (m₀ X) m_b,
        (1 + ε') * walkLILScale j ≤ |2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)|) +
      probOddIcc X (fun N => ∃ j ∈ Finset.Icc m_base m₁,
        (1 + ε') * walkLILScale j ≤ |2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)|) := by
    refine le_trans (probOddIcc_mono X fun N _ hnotG => ?_) (probOddIcc_or_le X _ _)
    simp only [Good, not_forall, not_le] at hnotG
    rcases hnotG with ⟨j, hj, hgt⟩
    have hj_lo : m₀ X ≤ j := (Finset.mem_Icc.mp hj).1
    have hj_hi : j ≤ m₁ := (Finset.mem_Icc.mp hj).2
    have hgt' : (1 + ε') * walkLILScale j ≤ |2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)| := by
      have hw_nn : 0 ≤ walkLILScale j := Real.sqrt_nonneg _
      have hm := mul_le_mul_of_nonneg_right (by linarith only [hε'_le] : 1 + ε' ≤ 1 + ε) hw_nn
      linarith only [hm, hgt]
    by_cases hjb : j ≤ m_base
    · exact Or.inl ⟨j, Finset.mem_Icc.mpr ⟨hj_lo, le_min hjb hj_hi⟩, hgt'⟩
    · exact Or.inr ⟨j, Finset.mem_Icc.mpr ⟨by omega, hj_hi⟩, hgt'⟩
  -- Bound the base piece via `tv_tuple_base_odd_Icc` + `hbase_law`, and top piece via `htop`:
  have htop_bd := htop (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX))
  have hnotG_lt : probOddIcc X (fun N => ¬ Good N) < γ := by
    by_cases hmb : m₀ X ≤ m_b
    · have hbase_lt : probOddIcc X (fun N => ∃ j ∈ Finset.Icc (m₀ X) m_b,
            (1 + ε') * walkLILScale j ≤ |2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)|) < 3 * γ / 4 := by
        have htk : ∀ (N k d : ℕ), k ≤ d → (syracuseVals d N).take k = syracuseVals k N := by
          intro N k; induction k generalizing N with
          | zero => intro _ _; simp [syracuseVals]
          | succ k ih =>
            intro d hk'
            have hd' : d = (d - 1) + 1 := by omega
            rw [hd']
            change (syracuseVal N :: syracuseVals (d - 1) (syracuseStep N)).take (k + 1) =
              syracuseVal N :: syracuseVals k (syracuseStep N)
            rw [List.take_succ_cons, ih (syracuseStep N) (d - 1) (by omega)]
        have hcongr : probOddIcc X (fun N => ∃ j ∈ Finset.Icc (m₀ X) m_b,
              (1 + ε') * walkLILScale j ≤ |2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)|) =
            probOddIcc X (fun N => ∃ j ∈ Finset.Icc (m₀ X) m_b,
              (1 + ε') * walkLILScale j ≤ |2 * (j : ℝ) - (((syracuseVals m_b N).take j).sum : ℝ)|) := by
          refine probOddIcc_congr X fun N _ => ?_
          constructor <;> rintro ⟨j, hj, hdev⟩ <;> refine ⟨j, hj, ?_⟩
          · rwa [htk N j m_b (Finset.mem_Icc.mp hj).2]
          · rwa [htk N j m_b (Finset.mem_Icc.mp hj).2] at hdev
        rw [hcongr]
        have htv := tv_tuple_base_odd_Icc hL1000 (min_le_left _ _ : m_b ≤ m_base)
          (fun u => ∃ j ∈ Finset.Icc (m₀ X) m_b, (1 + ε') * walkLILScale j ≤ |2 * (j : ℝ) - ((u.take j).sum : ℝ)|)
        have hlaw := hbase_law hm0_ge hmb
        have herr1 : 34 * Real.exp (-(9 / 1000 : ℝ) * Real.log (X : ℝ)) < γ / 4 := by
          have hL1 : 1000 * Real.log (136 / γ + 2) / 9 ≤ Real.log (X : ℝ) := by
            have hle : 1000 * Real.log (136 / γ + 2) / 9 + 1 ≤ L_err :=
              le_trans (le_max_left _ _) (le_max_right _ _)
            linarith only [hle, hL_ge]
          have hmul : Real.log (136 / γ + 2) ≤ (9 / 1000 : ℝ) * Real.log (X : ℝ) := by linarith only [hL1]
          have he1 : Real.exp (-(9 / 1000 : ℝ) * Real.log (X : ℝ)) ≤ 1 / (136 / γ + 2) := by
            rw [show -(9 / 1000 : ℝ) * Real.log (X : ℝ) = -((9 / 1000 : ℝ) * Real.log (X : ℝ)) by ring,
                Real.exp_neg, one_div]
            exact inv_anti₀ (by positivity) (by
              calc 136 / γ + 2 = Real.exp (Real.log (136 / γ + 2)) := (Real.exp_log (by positivity)).symm
                _ ≤ Real.exp ((9 / 1000 : ℝ) * Real.log (X : ℝ)) := Real.exp_le_exp.mpr hmul)
          have he2 : 34 * (1 / (136 / γ + 2)) < γ / 4 := by
            rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
            have hrew : γ * (136 / γ + 2) = 136 + 2 * γ := by field_simp [hγ.ne']
            linarith only [hrew, hγ]
          linarith only [he1, he2, mul_le_mul_of_nonneg_left he1 (by norm_num : (0 : ℝ) ≤ 34)]
        have herr2 : 4 / Real.log (X : ℝ) < γ / 4 := by
          have hL2 : 16 / γ < Real.log (X : ℝ) := by
            have hle : 16 / γ + 1 ≤ L_err := le_trans (le_max_right _ _) (le_max_right _ _)
            linarith only [hle, hL_ge]
          rw [div_lt_div_iff₀ hL_pos (by norm_num)]
          have := (div_lt_iff₀ hγ).mp hL2; linarith only [this]
        linarith only [(abs_le.mp htv).2, hlaw, herr1, herr2]
      linarith only [hsplit_notG, hbase_lt, htop_bd]
    · push Not at hmb
      have hzero : probOddIcc X (fun N => ∃ j ∈ Finset.Icc (m₀ X) m_b,
          (1 + ε') * walkLILScale j ≤ |2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)|) = 0 := by
        unfold probOddIcc; rw [div_eq_zero_iff]; left
        rw [Nat.cast_eq_zero, Finset.card_eq_zero]
        ext N; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        rintro _ ⟨j, hj, _⟩; have := Finset.mem_Icc.mp hj; omega
      linarith only [hsplit_notG, hzero, htop_bd, hγ]
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith only [probOddIcc_le_one X Good])]
  linarith only [hcompl, hnotG_lt]

/-- **Unconditional Log-Orbit Upper LIL on `oddIcc X` (`collatz_syracuse_lil_upper_odd_Icc`)**:
for EVERY `0 < c < 1 / log(4/3)`, EVERY diverging `m₀ : ℕ → ℕ` (`m₀(X) → ∞`), and EVERY `ε > 0`:
`probOddIcc X (fun N => syrLILAbsMax (m₀ X) ⌊c log X⌋₊ N ≤ 1 + ε) → 1`! -/
theorem collatz_syracuse_lil_upper_odd_Icc {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {m₀ : ℕ → ℕ} (hm₀ : Filter.Tendsto m₀ Filter.atTop Filter.atTop) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun X : ℕ =>
      probOddIcc X (fun N => syrLILAbsMax (m₀ X) ⌊c * Real.log (X : ℝ)⌋₊ N ≤ 1 + ε))
      Filter.atTop (nhds 1) := by
  have hwalk := collatz_walk_upper_lil_odd_Icc hc0 hc1 hm₀ (show 0 < ε / 2 by positivity)
  obtain ⟨K_lin, hKlin_pos, hlin⟩ := probOddIcc_log_orbit_approx 1 le_rfl hc0 hc1
  set ε_c : ℝ := 1 - c * Real.log (4 / 3 : ℝ)
  have hεc_pos : 0 < ε_c := by
    dsimp only [ε_c]; have := (lt_div_iff₀ log_four_thirds_pos_lil).mp hc1; linarith only [this]
  rw [Metric.tendsto_atTop] at hwalk ⊢
  intro γ hγ
  obtain ⟨X_w, hXw⟩ := hwalk (γ / 2) (by positivity)
  obtain ⟨X_m, hXm⟩ := Filter.eventually_atTop.mp (hm₀.eventually_ge_atTop 16)
  set L_req : ℝ := max (2 * K_lin / γ + 2)
    (4 * Real.log (2 / (ε * syrLILScale 16) + 2) / ε_c + 2)
  set X₀ : ℕ := max (max X_w X_m) (⌈Real.exp L_req⌉₊ + 2)
  refine ⟨X₀, fun X hX => ?_⟩
  have hX2 : 2 ≤ X := by omega
  have hL_ge : L_req ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp L_req ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈Real.exp L_req⌉₊ ≤ X by omega))
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hL_pos : 0 < Real.log (X : ℝ) := by
    have : 2 ≤ L_req := le_trans (by linarith only [show (0 : ℝ) ≤ 2 * K_lin / γ by positivity]) (le_max_left _ _)
    linarith only [this, hL_ge]
  have hm0_16 : 16 ≤ m₀ X := hXm X (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX))
  set m₁ : ℕ := ⌊c * Real.log (X : ℝ)⌋₊
  have herr_le : (X : ℝ) ^ (-(ε_c / 4)) ≤ (ε / 2) * syrLILScale 16 := by
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hs16_pos : 0 < syrLILScale 16 := syrLILScale_pos le_rfl
    have hL2 : 4 * Real.log (2 / (ε * syrLILScale 16) + 2) / ε_c ≤ Real.log (X : ℝ) := by
      have := le_max_right (2 * K_lin / γ + 2) (4 * Real.log (2 / (ε * syrLILScale 16) + 2) / ε_c + 2)
      linarith only [this, hL_ge]
    have hmul : Real.log (2 / (ε * syrLILScale 16) + 2) ≤ (ε_c / 4) * Real.log (X : ℝ) := by
      have h1 := (div_le_iff₀ hεc_pos).mp hL2; linarith only [h1]
    rw [Real.rpow_def_of_pos hX_pos,
        show Real.log (X : ℝ) * -(ε_c / 4) = -((ε_c / 4) * Real.log (X : ℝ)) by ring,
        Real.exp_neg]
    have hinv : (Real.exp ((ε_c / 4) * Real.log (X : ℝ)))⁻¹ ≤ (2 / (ε * syrLILScale 16) + 2)⁻¹ :=
      inv_anti₀ (by positivity) (by
        calc 2 / (ε * syrLILScale 16) + 2 = Real.exp (Real.log (2 / (ε * syrLILScale 16) + 2)) :=
              (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp ((ε_c / 4) * Real.log (X : ℝ)) := Real.exp_le_exp.mpr hmul)
    have hle : (2 / (ε * syrLILScale 16) + 2)⁻¹ ≤ (ε / 2) * syrLILScale 16 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      have hrew : (ε / 2) * syrLILScale 16 * (2 / (ε * syrLILScale 16) + 2) =
          1 + ε * syrLILScale 16 := by field_simp [hε.ne', hs16_pos.ne']
      linarith only [hrew, mul_pos hε hs16_pos]
    exact le_trans hinv hle
  set GoodL : ℕ → Prop := fun N => syrLILAbsMax (m₀ X) m₁ N ≤ 1 + ε
  set GoodW : ℕ → Prop := fun N => ∀ j ∈ Finset.Icc (m₀ X) m₁,
    |2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)| ≤ (1 + ε / 2) * walkLILScale j
  set BadE : ℕ → Prop := fun N => ∃ j ≤ m₁,
    (X : ℝ) ^ (-(ε_c / 4)) < Real.log (syracuseIter j N : ℝ) -
      (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)
  have hcompl : ∀ P : ℕ → Prop, 1 - probOddIcc X P = probOddIcc X (fun N => ¬ P N) :=
    fun P => probOddIcc_compl (by omega) P
  have hnot_sub : probOddIcc X (fun N => ¬ GoodL N) ≤
      probOddIcc X (fun N => ¬ GoodW N) + probOddIcc X BadE := by
    refine le_trans (probOddIcc_mono X fun N hN hnotL => ?_) (probOddIcc_or_le X _ _)
    by_cases hW : GoodW N
    · right
      by_contra hnotE
      apply hnotL
      have hodd : Odd N := (Finset.mem_filter.mp hN).2
      dsimp only [GoodL, syrLILAbsMax]
      split_ifs with hle
      · refine Finset.sup'_le _ _ fun j hj => ?_
        have hj16 : 16 ≤ j := le_trans hm0_16 (Finset.mem_Icc.mp hj).1
        have hs_pos : 0 < syrLILScale j := syrLILScale_pos hj16
        dsimp only [syrLILRatio]
        rw [abs_div, abs_of_pos hs_pos, div_le_iff₀ hs_pos, syrDrift_of_odd hodd]
        have hlo := log_syracuseIter_ge_linear (k := j) hodd
        have hhi : Real.log (syracuseIter j N : ℝ) -
            (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2) ≤
            (X : ℝ) ^ (-(ε_c / 4)) := by
          by_contra hgt; push Not at hgt; exact hnotE ⟨j, (Finset.mem_Icc.mp hj).2, hgt⟩
        have hlog43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
          rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          norm_num
        have hdecomp : Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ) =
            Real.log 2 * (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) +
            (Real.log (syracuseIter j N : ℝ) -
              (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) := by
          rw [hlog43]; ring
        rw [hdecomp]
        have htri := abs_add_le (Real.log 2 * (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)))
          (Real.log (syracuseIter j N : ℝ) -
            (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2))
        have herr_abs : |Real.log (syracuseIter j N : ℝ) -
            (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)| =
            Real.log (syracuseIter j N : ℝ) -
              (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2) :=
          abs_of_nonneg (by linarith only [hlo])
        rw [abs_mul, abs_of_pos log_two_pos_lil, herr_abs] at htri
        have hwj := mul_le_mul_of_nonneg_left (hW j hj) log_two_pos_lil.le
        rw [show Real.log 2 * ((1 + ε / 2) * walkLILScale j) = (1 + ε / 2) * syrLILScale j by
          rw [syrLILScale_eq_log2_mul_walkLILScale]; ring] at hwj
        have hs_mono : syrLILScale 16 ≤ syrLILScale j := syrLILScale_mono le_rfl hj16
        have herr_j : (X : ℝ) ^ (-(ε_c / 4)) ≤ (ε / 2) * syrLILScale j :=
          le_trans herr_le (mul_le_mul_of_nonneg_left hs_mono (by positivity))
        linarith only [htri, hwj, hhi, herr_j]
      · linarith only [hε]
    · exact Or.inl hW
  have hW_lt : probOddIcc X (fun N => ¬ GoodW N) < γ / 2 := by
    have h1 := hXw X (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX))
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith only [probOddIcc_le_one X GoodW]), hcompl] at h1
    exact h1
  have hE_le : probOddIcc X BadE ≤ γ / 2 := by
    have h1 := hlin hX2 (le_rfl : m₁ ≤ ⌊c * Real.log (X : ℝ)⌋₊)
    rw [Nat.cast_one, Real.rpow_neg_one, ← div_eq_mul_inv] at h1
    have hL1 : 2 * K_lin / γ ≤ Real.log (X : ℝ) := by
      have := le_max_left (2 * K_lin / γ + 2) (4 * Real.log (2 / (ε * syrLILScale 16) + 2) / ε_c + 2)
      linarith only [this, hL_ge]
    have h2 : K_lin / Real.log (X : ℝ) ≤ γ / 2 := by
      rw [div_le_div_iff₀ hL_pos (by norm_num)]
      have := (div_le_iff₀ hγ).mp hL1; linarith only [this]
    exact le_trans h1 h2
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith only [probOddIcc_le_one X GoodL]), hcompl]
  linarith only [hnot_sub, hW_lt, hE_le]

end UpperLIL


/-!
## §3. Unconditional Lower LIL (`≥ 1 - ε`) via Exact Block Independence & Berry–Esseen

Using pure finite-sum `Finset` block independence (`syrTupleLaw_block_all_le_prod`, purely
finite sums), `CollatzCLT.syrSumLaw_berry_esseen`, `syrSumLaw_add_compl`,
and the elementary Mills ratio lower bound (`gaussianCDF_neg_ge` from §1), we prove that BOTH
`syrLILMax (m₀ X) ⌊c log X⌋₊ N ≥ 1 - ε` AND `-syrLILMin (m₀ X) ⌊c log X⌋₊ N ≥ 1 - ε` hold with
probability `→ 1` on `oddIcc X` for EVERY `0 < c < 1 / log(4/3)` and EVERY `m₀(X) → ∞` with
`m₀(X) ≤ (log X)^(1/2)`.
-/

section LowerLIL

/-- Exact finite-box block-sum identity for `List.ofFn`: for `a ≤ b ≤ m`,
`(((List.ofFn f).drop a).take (b - a)).sum = ∑ i : Fin (b - a), f ⟨a + i.val, _⟩`. -/
private theorem list_drop_take_ofFn_sum_eq {m L a b : ℕ} (hab : a ≤ b) (hbm : b ≤ m) (u : Fin m → Fin L) :
    (((List.ofFn (fun i : Fin m => (u i).val + 1)).drop a).take (b - a)).sum =
    ∑ i : Fin (b - a), ((u ⟨a + i.val, by omega⟩).val + 1) := by
  have hlist : ((List.ofFn (fun i : Fin m => (u i).val + 1)).drop a).take (b - a) =
      List.ofFn (fun i : Fin (b - a) => (u ⟨a + i.val, by omega⟩).val + 1) := by
    refine List.ext_getElem ?_ ?_
    · simp only [List.length_take, List.length_drop, List.length_ofFn]; omega
    · intro i h1 h2
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
  rw [hlist, List.sum_ofFn]

/-- Exact finite-box `K`-block independence upper bound for `geomTupleWeight` (pure `Finset` induction). -/
private theorem sum_geomTupleWeight_blocks_le (L : ℕ) :
    ∀ (K m : ℕ) (t : ℕ → ℕ), (∀ s < K, t s < t (s + 1)) → t K ≤ m → (E : ℕ → ℕ → Prop) →
      ∑ u ∈ (Finset.univ : Finset (Fin m → Fin L)).filter (fun u =>
          ∀ s < K, E s (((List.ofFn (fun i : Fin m => (u i).val + 1)).drop (t s)).take (t (s + 1) - t s)).sum),
        geomTupleWeight u ≤
      ∏ s ∈ Finset.range K, syrSumLaw (t (s + 1) - t s) (E s) := by
  intro K
  induction K with
  | zero =>
    intro m t _ _ E
    simp only [Finset.prod_range_zero]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => by unfold geomTupleWeight; positivity) ?_
    rw [sum_geomTupleWeight_univ]
    exact pow_le_one₀ (by linarith only [show (1 / 2 : ℝ) ^ L ≤ 1 from pow_le_one₀ (by norm_num) (by norm_num)])
      (by linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) L])
  | succ K ih =>
    intro m t ht_inc ht_le E
    -- Monotonicity of `t` on `0 .. K + 1`:
    have ht_mono : ∀ {i j : ℕ}, i ≤ j → j ≤ K + 1 → t i ≤ t j := by
      intro i j hij hj
      induction j with
      | zero => have hi : i = 0 := by omega
                rw [hi]
      | succ j ihj =>
        by_cases h : i ≤ j
        · exact le_trans (ihj h (by omega)) (le_of_lt (ht_inc j (by omega)))
        · have hi : i = j + 1 := by omega
          rw [hi]
    set a : ℕ := t K
    set d : ℕ := t (K + 1) - t K
    set r : ℕ := m - a
    have hd_pos : 1 ≤ d := by have := ht_inc K (Nat.lt_succ_self K); omega
    have ha_le : a ≤ m := le_trans (le_of_lt (ht_inc K (Nat.lt_succ_self K))) ht_le
    have har : a + r = m := by omega
    have hd_le_r : d ≤ r := by omega
    let castEquiv : (Fin (a + r) → Fin L) ≃ (Fin m → Fin L) :=
      Equiv.arrowCongr (finCongr har) (Equiv.refl (Fin L))
    have hcast_wt : ∀ v : Fin (a + r) → Fin L, geomTupleWeight (castEquiv v) = geomTupleWeight v := by
      intro v; unfold geomTupleWeight; congr 1
      refine Fintype.sum_equiv (finCongr har).symm _ _ fun i => ?_
      simp [castEquiv, finCongr]
    -- Split predicate on `Fin (a + r) → Fin L` into prefix `P₁` on `Fin a → Fin L` and block `K` predicate `P₂` on `Fin r → Fin L`:
    let P₁ : (Fin a → Fin L) → Prop := fun u₁ =>
      ∀ s < K, E s (((List.ofFn (fun i : Fin a => (u₁ i).val + 1)).drop (t s)).take (t (s + 1) - t s)).sum
    let P₂ : (Fin r → Fin L) → Prop := fun u₂ =>
      E K (∑ i : Fin d, ((u₂ ⟨i.val, by omega⟩).val + 1))
    -- Equivalence of the combined predicate on `castEquiv v` with `P₁ (prefix v) ∧ P₂ (suffix v)`:
    have hpred_iff : ∀ v : Fin (a + r) → Fin L,
        (∀ s < K + 1, E s (((List.ofFn (fun i : Fin m => (castEquiv v i).val + 1)).drop (t s)).take (t (s + 1) - t s)).sum) ↔
        (P₁ (fun i : Fin a => v ⟨i.val, by omega⟩) ∧ P₂ (fun j : Fin r => v ⟨a + j.val, by omega⟩)) := by
      intro v
      have hcast_val : ∀ k : ℕ, (hk : k < m) → castEquiv v ⟨k, hk⟩ = v ⟨k, by omega⟩ := by
        intro k hk; simp [castEquiv, finCongr]
      constructor
      · intro h
        refine ⟨fun s hs => ?_, ?_⟩
        · have hs1 : t s ≤ t (s + 1) := le_of_lt (ht_inc s (by omega))
          have hs_le_a : t (s + 1) ≤ a := ht_mono (by omega) (by omega)
          have hEq := h s (by omega)
          rw [list_drop_take_ofFn_sum_eq hs1 (le_trans hs_le_a ha_le)] at hEq
          rw [list_drop_take_ofFn_sum_eq hs1 hs_le_a]
          convert hEq using 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hcast_val (t s + i.val) (by omega)]
        · have hEq := h K (Nat.lt_succ_self K)
          rw [list_drop_take_ofFn_sum_eq (le_of_lt (ht_inc K (Nat.lt_succ_self K))) ht_le] at hEq
          dsimp only [P₂]
          convert hEq using 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hcast_val (t K + i.val) (by omega)]
      · rintro ⟨h1, h2⟩ s hs
        by_cases hsK : s < K
        · have hs1 : t s ≤ t (s + 1) := le_of_lt (ht_inc s (by omega))
          have hs_le_a : t (s + 1) ≤ a := ht_mono (by omega) (by omega)
          have hEq := h1 s hsK
          rw [list_drop_take_ofFn_sum_eq hs1 hs_le_a] at hEq
          rw [list_drop_take_ofFn_sum_eq hs1 (le_trans hs_le_a ha_le)]
          convert hEq using 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hcast_val (t s + i.val) (by omega)]
        · have hs_eq : s = K := by omega
          rw [hs_eq]
          rw [list_drop_take_ofFn_sum_eq (le_of_lt (ht_inc K (Nat.lt_succ_self K))) ht_le]
          dsimp only [P₂] at h2
          convert h2 using 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hcast_val (t K + i.val) (by omega)]
    -- Rewrite LHS as product over `Fin a → Fin L` and `Fin r → Fin L` via `sum_geomTupleWeight_split`:
    have hsplit :
        ∑ u ∈ (Finset.univ : Finset (Fin m → Fin L)).filter (fun u =>
            ∀ s < K + 1, E s (((List.ofFn (fun i : Fin m => (u i).val + 1)).drop (t s)).take (t (s + 1) - t s)).sum),
          geomTupleWeight u =
        (∑ u₁ ∈ (Finset.univ : Finset (Fin a → Fin L)).filter P₁, geomTupleWeight u₁) *
        (∑ u₂ ∈ (Finset.univ : Finset (Fin r → Fin L)).filter P₂, geomTupleWeight u₂) := by
      rw [← sum_geomTupleWeight_split a r L P₁ P₂]
      refine Finset.sum_bij (fun u _ => castEquiv.symm u) ?_ ?_ ?_ ?_
      · intro u hu
        have hP := (Finset.mem_filter.mp hu).2
        have hP' : ∀ s < K + 1, E s (((List.ofFn (fun i : Fin m => (castEquiv (castEquiv.symm u) i).val + 1)).drop (t s)).take (t (s + 1) - t s)).sum := by
          simpa only [castEquiv.apply_symm_apply] using hP
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpred_iff (castEquiv.symm u)).mp hP'⟩
      · intro u₁ _ u₂ _ h; exact castEquiv.symm.injective h
      · intro v hv
        refine ⟨castEquiv v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpred_iff v).mpr (Finset.mem_filter.mp hv).2⟩,
          castEquiv.symm_apply_apply v⟩
      · intro u _
        have := hcast_wt (castEquiv.symm u); rwa [castEquiv.apply_symm_apply] at this
    -- Bound factor 1 by the induction hypothesis:
    have hfac1 : ∑ u₁ ∈ (Finset.univ : Finset (Fin a → Fin L)).filter P₁, geomTupleWeight u₁ ≤
        ∏ s ∈ Finset.range K, syrSumLaw (t (s + 1) - t s) (E s) :=
      ih a t (fun s hs => ht_inc s (by omega)) le_rfl E
    -- Bound factor 2 by `syrSumLaw d (E K)` via splitting `r = d + (r - d)`:
    have hfac2 : ∑ u₂ ∈ (Finset.univ : Finset (Fin r → Fin L)).filter P₂, geomTupleWeight u₂ ≤
        syrSumLaw d (E K) := by
      set q : ℕ := r - d
      have hdq : d + q = r := by omega
      let castR : (Fin (d + q) → Fin L) ≃ (Fin r → Fin L) :=
        Equiv.arrowCongr (finCongr hdq) (Equiv.refl (Fin L))
      have hcastR_wt : ∀ w : Fin (d + q) → Fin L, geomTupleWeight (castR w) = geomTupleWeight w := by
        intro w; unfold geomTupleWeight; congr 1
        refine Fintype.sum_equiv (finCongr hdq).symm _ _ fun i => ?_
        simp [castR, finCongr]
      let Q₁ : (Fin d → Fin L) → Prop := fun w₁ => E K (∑ i : Fin d, ((w₁ i).val + 1))
      have hsplit2 : ∑ u₂ ∈ (Finset.univ : Finset (Fin r → Fin L)).filter P₂, geomTupleWeight u₂ =
          (∑ w₁ ∈ (Finset.univ : Finset (Fin d → Fin L)).filter Q₁, geomTupleWeight w₁) *
          (1 - (1 / 2 : ℝ) ^ L) ^ q := by
        rw [← sum_geomTupleWeight_univ q L]
        have htrue : (Finset.univ : Finset (Fin q → Fin L)) =
            (Finset.univ : Finset (Fin q → Fin L)).filter (fun _ => True) := by ext; simp
        rw [htrue, ← sum_geomTupleWeight_split d q L Q₁ (fun _ => True)]
        refine Finset.sum_bij (fun u₂ _ => castR.symm u₂) ?_ ?_ ?_ ?_
        · intro u₂ hu₂
          have hP := (Finset.mem_filter.mp hu₂).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, trivial⟩
          dsimp only [Q₁]; dsimp only [P₂] at hP
          convert hP using 1
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [castR, finCongr]
        · intro u₁ _ u₂ _ h; exact castR.symm.injective h
        · intro w hw
          have hQ := (Finset.mem_filter.mp hw).2.1
          refine ⟨castR w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, castR.symm_apply_apply w⟩
          dsimp only [P₂]; dsimp only [Q₁] at hQ
          convert hQ using 1
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [castR, finCongr]
        · intro u₂ _
          have := hcastR_wt (castR.symm u₂); rwa [castR.apply_symm_apply] at this
      rw [hsplit2]
      have hq_le1 : (1 - (1 / 2 : ℝ) ^ L) ^ q ≤ 1 :=
        pow_le_one₀ (by linarith only [show (1 / 2 : ℝ) ^ L ≤ 1 from pow_le_one₀ (by norm_num) (by norm_num)])
          (by linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) L])
      have hsum_nn : 0 ≤ ∑ w₁ ∈ (Finset.univ : Finset (Fin d → Fin L)).filter Q₁, geomTupleWeight w₁ :=
        Finset.sum_nonneg fun _ _ => by unfold geomTupleWeight; positivity
      have hle_law : ∑ w₁ ∈ (Finset.univ : Finset (Fin d → Fin L)).filter Q₁, geomTupleWeight w₁ ≤
          syrSumLaw d (E K) :=
        sum_geomTupleWeight_filter_le_syrSumLaw hd_pos L (E K)
      calc _ ≤ (∑ w₁ ∈ (Finset.univ : Finset (Fin d → Fin L)).filter Q₁, geomTupleWeight w₁) * 1 :=
            mul_le_mul_of_nonneg_left hq_le1 hsum_nn
        _ = ∑ w₁ ∈ (Finset.univ : Finset (Fin d → Fin L)).filter Q₁, geomTupleWeight w₁ := mul_one _
        _ ≤ syrSumLaw d (E K) := hle_law
    rw [hsplit, Finset.prod_range_succ]
    exact mul_le_mul hfac1 hfac2
      (Finset.sum_nonneg fun _ _ => by unfold geomTupleWeight; positivity)
      (Finset.prod_nonneg fun _ _ => syrSumLaw_nonneg _ _)

/-- **Exact `K`-Block Independence Upper Bound for `syrTupleLaw` (`syrTupleLaw_block_all_le_prod`)**:
for any strictly increasing checkpoints `t 0 < t 1 < ... < t K ≤ m` (`1 ≤ m`) and block-sum
predicates `E 0, ..., E (K - 1)`, the joint probability under `syrTupleLaw m` that ALL `K`
disjoint blocks satisfy `E s` is at most `∏ s < K, syrSumLaw (t (s + 1) - t s) (E s)`! -/
theorem syrTupleLaw_block_all_le_prod {K m : ℕ} (hm : 1 ≤ m) {t : ℕ → ℕ}
    (ht_inc : ∀ s < K, t s < t (s + 1)) (ht_le : t K ≤ m) (E : ℕ → ℕ → Prop) :
    syrTupleLaw m (fun u => ∀ s < K, E s (((u.drop (t s)).take (t (s + 1) - t s)).sum)) ≤
    ∏ s ∈ Finset.range K, syrSumLaw (t (s + 1) - t s) (E s) := by
  unfold syrTupleLaw
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨L, rfl⟩
  refine le_trans (syrTupleLawTrunc_le_box hm _ L L le_rfl) ?_
  convert sum_geomTupleWeight_blocks_le L K m t ht_inc ht_le E

/-- Elementary finite-product monotonicity for nonnegative real factors. -/
private theorem finset_prod_le_prod_lil {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    refine mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

/-- Exact elementary log-power bound: for every `α > 0` and `y > 0`, `Real.log y ≤ y ^ α / α`. -/
private theorem log_le_rpow_div {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    Real.log y ≤ y ^ α / α := by
  have h1 : Real.log (y ^ α) ≤ y ^ α := by
    linarith only [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy α)]
  rw [Real.log_rpow hy] at h1
  rw [le_div_iff₀ hα]
  linarith only [h1]

/-- **Per-Block Berry–Esseen + Mills Ratio Lower Bound (`block_hit_prob_ge`)**:
for `ε ∈ (0, 1]` and `R := ⌈25 / ε ^ 2⌉₊ + 4`, there exists `r_min ≥ 2` such that for ALL `r ≥ r_min`
(with `d_r := R ^ r - R ^ (r - 1)` and `z_r := (1 - ε / 3) * √(2 * log (log (R ^ r)))`), BOTH signs
of the `r`-th block increment hit with probability `≥ (1 / 2) * r ^ (-(1 - ε / 4))`! -/
private theorem block_hit_prob_ge {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let R : ℕ := ⌈25 / ε ^ 2⌉₊ + 4
    ∃ r_min : ℕ, 2 ≤ r_min ∧ ∀ r : ℕ, r_min ≤ r →
      let d_r : ℕ := R ^ r - R ^ (r - 1)
      let z_r : ℝ := (1 - ε / 3) * Real.sqrt (2 * Real.log (Real.log ((R ^ r : ℕ) : ℝ)))
      (1 / 2 : ℝ) * (r : ℝ) ^ (-(1 - ε / 4)) ≤
        syrSumLaw d_r (fun S => z_r * Real.sqrt (2 * (d_r : ℝ)) ≤ 2 * (d_r : ℝ) - (S : ℝ)) ∧
      (1 / 2 : ℝ) * (r : ℝ) ^ (-(1 - ε / 4)) ≤
        syrSumLaw d_r (fun S => z_r * Real.sqrt (2 * (d_r : ℝ)) ≤ (S : ℝ) - 2 * (d_r : ℝ)) := by
  intro R
  obtain ⟨C_BE, hCBE_pos, hBE⟩ := syrSumLaw_berry_esseen
  have hR_ge29 : 29 ≤ R := by
    have h25 : 25 ≤ ⌈25 / ε ^ 2⌉₊ := by
      have hsq : ε ^ 2 ≤ 1 := by nlinarith only [hε0, hε1]
      have hle : (25 : ℝ) ≤ 25 / ε ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos hε0)]; nlinarith only [hsq]
      exact_mod_cast le_trans hle (Nat.le_ceil _)
    dsimp only [R]; omega
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogR_ge1 : 1 ≤ Real.log (R : ℝ) := by
    have hR_ge_e : Real.exp 1 ≤ (R : ℝ) := by
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h29 : (29 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge29
      linarith only [he, h29]
    have h1 := Real.log_le_log (Real.exp_pos 1) hR_ge_e
    rwa [Real.log_exp] at h1
  have hlogR_pos : 0 < Real.log (R : ℝ) := by linarith only [hlogR_ge1]
  -- Thresholds for `r`:
  -- (1) `r^(ε / 6) ≥ 864 * (Real.log R)^2 / ε`
  -- (2) `r ≥ 192 * C_BE ^ 2 + 10` (so `C_BE / √d_r ≤ (1/2) * r^(-(1 - ε/4))`)
  set r₁ : ℕ := ⌈(864 * (Real.log (R : ℝ)) ^ 2 / ε + 1) ^ (6 / ε)⌉₊ + 2
  set r₂ : ℕ := ⌈192 * C_BE ^ 2⌉₊ + 10
  refine ⟨max 4 (max r₁ r₂), by omega, fun r hr => ?_⟩
  intro d_r z_r
  have hr4 : 4 ≤ r := le_trans (le_max_left _ _) hr
  have hr_r1 : r₁ ≤ r := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hr)
  have hr_r2 : r₂ ≤ r := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hr)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hRr_ge16 : 16 ≤ R ^ r := by
    calc 16 ≤ R := by omega
      _ = R ^ 1 := (pow_one R).symm
      _ ≤ R ^ r := Nat.pow_le_pow_right (by omega) (by omega)
  have hd_eq : d_r = (R - 1) * R ^ (r - 1) := by
    have hpow : R ^ r = R * R ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
    dsimp only [d_r]; rw [hpow, Nat.sub_mul, one_mul]
  have hd_ge1 : 1 ≤ d_r := by
    rw [hd_eq]; exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hd_pos : (0 : ℝ) < (d_r : ℝ) := Nat.cast_pos.mpr hd_ge1
  have hz_nn : 0 ≤ z_r := by
    dsimp only [z_r]
    exact mul_nonneg (by linarith only [hε1]) (Real.sqrt_nonneg _)
  -- Step A: Gaussian Mills ratio lower bound `r^(-(1 - ε / 4)) ≤ gaussianCDF (-z_r)`!
  have hgauss_lb : (r : ℝ) ^ (-(1 - ε / 4)) ≤ gaussianCDF (-z_r) := by
    have hmills := gaussianCDF_neg_ge hz_nn
    have hlog_Rr : Real.log ((R ^ r : ℕ) : ℝ) = (r : ℝ) * Real.log (R : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]
    have hrlogR_ge1 : 1 ≤ (r : ℝ) * Real.log (R : ℝ) := by nlinarith only [hr_ge1, hlogR_ge1]
    have hrlogR_pos : 0 < (r : ℝ) * Real.log (R : ℝ) := by linarith only [hrlogR_ge1]
    have hll_nn : 0 ≤ Real.log ((r : ℝ) * Real.log (R : ℝ)) := Real.log_nonneg hrlogR_ge1
    -- `z_r ^ 2 / 2 = (1 - ε / 3)^2 * log(r * log R)`:
    have hz_sq : z_r ^ 2 / 2 = (1 - ε / 3) ^ 2 * Real.log ((r : ℝ) * Real.log (R : ℝ)) := by
      dsimp only [z_r]
      rw [hlog_Rr, mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) hll_nn)]
      ring
    -- `exp(-(z_r^2 / 2)) = (r * log R)^(-(1 - ε/3)^2)`:
    have hexp_eq : Real.exp (-(z_r ^ 2 / 2)) =
        (Real.log (R : ℝ)) ^ (-((1 - ε / 3) ^ 2)) * (r : ℝ) ^ (-((1 - ε / 3) ^ 2)) := by
      rw [hz_sq, show -((1 - ε / 3) ^ 2 * Real.log ((r : ℝ) * Real.log (R : ℝ))) =
            Real.log ((r : ℝ) * Real.log (R : ℝ)) * (-((1 - ε / 3) ^ 2)) by ring,
          ← Real.rpow_def_of_pos hrlogR_pos, Real.mul_rpow hr_pos.le hlogR_pos.le, mul_comm]
    -- Upper bound `z_r + 1 ≤ (32 / ε) * Real.log R * r ^ (ε / 8)`:
    have hz1_ub : z_r + 1 ≤ (32 / ε) * Real.log (R : ℝ) * (r : ℝ) ^ (ε / 8) := by
      have hz_le_sqrt : z_r ≤ Real.sqrt (2 * Real.log ((r : ℝ) * Real.log (R : ℝ))) := by
        dsimp only [z_r]; rw [hlog_Rr]
        have h1 : 1 - ε / 3 ≤ 1 := by linarith only [hε0]
        calc (1 - ε / 3) * Real.sqrt (2 * Real.log ((r : ℝ) * Real.log (R : ℝ)))
            ≤ 1 * Real.sqrt (2 * Real.log ((r : ℝ) * Real.log (R : ℝ))) :=
              mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
          _ = _ := one_mul _
      have hsqrt_le : Real.sqrt (2 * Real.log ((r : ℝ) * Real.log (R : ℝ))) ≤
          1 + Real.log ((r : ℝ) * Real.log (R : ℝ)) := by
        have hsq : 2 * Real.log ((r : ℝ) * Real.log (R : ℝ)) ≤ (1 + Real.log ((r : ℝ) * Real.log (R : ℝ))) ^ 2 := by
          nlinarith only [hll_nn]
        calc Real.sqrt (2 * Real.log ((r : ℝ) * Real.log (R : ℝ)))
            ≤ Real.sqrt ((1 + Real.log ((r : ℝ) * Real.log (R : ℝ))) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = 1 + Real.log ((r : ℝ) * Real.log (R : ℝ)) := Real.sqrt_sq (by linarith only [hll_nn])
      have hlog_pow : Real.log ((r : ℝ) * Real.log (R : ℝ)) ≤ ((r : ℝ) * Real.log (R : ℝ)) ^ (ε / 8) / (ε / 8) :=
        log_le_rpow_div (by positivity) hrlogR_pos
      have hpow_ge1 : 1 ≤ ((r : ℝ) * Real.log (R : ℝ)) ^ (ε / 8) := Real.one_le_rpow hrlogR_ge1 (by positivity)
      have h2_le : 2 ≤ (16 / ε) * ((r : ℝ) * Real.log (R : ℝ)) ^ (ε / 8) := by
        have h1 : 2 ≤ 16 / ε := by rw [le_div_iff₀ hε0]; linarith only [hε1]
        nlinarith only [h1, hpow_ge1]
      have hlogR_pow : (Real.log (R : ℝ)) ^ (ε / 8) ≤ Real.log (R : ℝ) := by
        calc (Real.log (R : ℝ)) ^ (ε / 8) ≤ (Real.log (R : ℝ)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hlogR_ge1 (by linarith only [hε1])
          _ = Real.log (R : ℝ) := Real.rpow_one _
      have hmul_pow : ((r : ℝ) * Real.log (R : ℝ)) ^ (ε / 8) ≤ Real.log (R : ℝ) * (r : ℝ) ^ (ε / 8) := by
        rw [Real.mul_rpow hr_pos.le hlogR_pos.le, mul_comm]
        exact mul_le_mul_of_nonneg_right hlogR_pow (Real.rpow_nonneg hr_pos.le _)
      have hrew : ((r : ℝ) * Real.log (R : ℝ)) ^ (ε / 8) / (ε / 8) = (8 / ε) * ((r : ℝ) * Real.log (R : ℝ)) ^ (ε / 8) := by ring
      have hsum24 : (16 / ε) * ((r : ℝ) * Real.log (R : ℝ)) ^ (ε / 8) +
          (8 / ε) * ((r : ℝ) * Real.log (R : ℝ)) ^ (ε / 8) =
          (24 / ε) * ((r : ℝ) * Real.log (R : ℝ)) ^ (ε / 8) := by ring
      have hstep : z_r + 1 ≤ (24 / ε) * ((r : ℝ) * Real.log (R : ℝ)) ^ (ε / 8) := by
        linarith only [hz_le_sqrt, hsqrt_le, hlog_pow, hrew, h2_le, hsum24]
      have hstep2 : (24 / ε) * ((r : ℝ) * Real.log (R : ℝ)) ^ (ε / 8) ≤ (32 / ε) * (Real.log (R : ℝ) * (r : ℝ) ^ (ε / 8)) := by
        have h1 : (24 / ε) * ((r : ℝ) * Real.log (R : ℝ)) ^ (ε / 8) ≤ (24 / ε) * (Real.log (R : ℝ) * (r : ℝ) ^ (ε / 8)) :=
          mul_le_mul_of_nonneg_left hmul_pow (by positivity)
        have h2 : (24 / ε) ≤ 32 / ε := div_le_div_of_nonneg_right (by norm_num) hε0.le
        have hnn : 0 ≤ Real.log (R : ℝ) * (r : ℝ) ^ (ε / 8) := by positivity
        nlinarith only [h1, h2, hnn]
      linarith only [hstep, hstep2]
    -- Also `(Real.log R)^((1 - ε/3)^2) ≤ Real.log R`:
    have hlogR_sq_le : (Real.log (R : ℝ)) ^ ((1 - ε / 3) ^ 2) ≤ Real.log (R : ℝ) := by
      calc (Real.log (R : ℝ)) ^ ((1 - ε / 3) ^ 2) ≤ (Real.log (R : ℝ)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hlogR_ge1 (by nlinarith only [hε0, hε1])
        _ = Real.log (R : ℝ) := Real.rpow_one _
    -- Combine into `27 * (z_r + 1) * (Real.log R)^((1 - ε/3)^2) ≤ 864 * (Real.log R)^2 / ε * r^(ε / 8)`:
    have hden_ub : 27 * (z_r + 1) * (Real.log (R : ℝ)) ^ ((1 - ε / 3) ^ 2) ≤
        (864 * (Real.log (R : ℝ)) ^ 2 / ε) * (r : ℝ) ^ (ε / 8) := by
      have h1 := mul_le_mul hz1_ub hlogR_sq_le (Real.rpow_nonneg hlogR_pos.le _) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 27)
      linarith only [h2, show 27 * ((32 / ε) * Real.log (R : ℝ) * (r : ℝ) ^ (ε / 8) * Real.log (R : ℝ)) =
        (864 * (Real.log (R : ℝ)) ^ 2 / ε) * (r : ℝ) ^ (ε / 8) by ring]
    -- From `r ≥ r₁`: `864 * (Real.log R)^2 / ε ≤ r^(ε / 6)`:
    have hr_pow_ge : 864 * (Real.log (R : ℝ)) ^ 2 / ε ≤ (r : ℝ) ^ (ε / 6) := by
      have hceil : (864 * (Real.log (R : ℝ)) ^ 2 / ε + 1) ^ (6 / ε) ≤ (r : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈(864 * (Real.log (R : ℝ)) ^ 2 / ε + 1) ^ (6 / ε)⌉₊ ≤ r by omega))
      have hpow := Real.rpow_le_rpow (by positivity) hceil (by positivity : (0 : ℝ) ≤ ε / 6)
      rw [← Real.rpow_mul (by positivity), show (6 / ε) * (ε / 6) = 1 by field_simp [hε0.ne'], Real.rpow_one] at hpow
      linarith only [hpow]
    -- Exponent gap: `(1 - ε / 3)^2 + ε / 8 + ε / 6 ≤ 1 - ε / 4`!
    have hexp_gap : (1 - ε / 3) ^ 2 + ε / 8 + ε / 6 ≤ 1 - ε / 4 := by
      have hdiff : (1 - ε / 4) - ((1 - ε / 3) ^ 2 + ε / 8 + ε / 6) = ε * (9 - 8 * ε) / 72 := by ring
      have hnn : 0 ≤ ε * (9 - 8 * ε) / 72 := by
        have : 0 ≤ 9 - 8 * ε := by linarith only [hε1]
        positivity
      linarith only [hdiff, hnn]
    -- Conclude `(r : ℝ)^(-(1 - ε/4)) ≤ (1 / (27 * (z_r + 1))) * exp(-(z_r^2 / 2))`:
    have hmain : (r : ℝ) ^ (-(1 - ε / 4)) ≤ (1 / (27 * (z_r + 1))) * Real.exp (-(z_r ^ 2 / 2)) := by
      rw [hexp_eq, one_div, Real.rpow_neg hlogR_pos.le, ← mul_assoc, ← mul_inv,
          ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      calc (r : ℝ) ^ (-(1 - ε / 4)) * (27 * (z_r + 1) * (Real.log (R : ℝ)) ^ ((1 - ε / 3) ^ 2))
          ≤ (r : ℝ) ^ (-(1 - ε / 4)) * ((864 * (Real.log (R : ℝ)) ^ 2 / ε) * (r : ℝ) ^ (ε / 8)) :=
            mul_le_mul_of_nonneg_left hden_ub (Real.rpow_nonneg hr_pos.le _)
        _ ≤ (r : ℝ) ^ (-(1 - ε / 4)) * ((r : ℝ) ^ (ε / 6) * (r : ℝ) ^ (ε / 8)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr_pow_ge (Real.rpow_nonneg hr_pos.le _))
              (Real.rpow_nonneg hr_pos.le _)
        _ = (r : ℝ) ^ (-(1 - ε / 4) + ε / 6 + ε / 8) := by
            rw [← mul_assoc, ← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]
        _ ≤ (r : ℝ) ^ (-((1 - ε / 3) ^ 2)) :=
            Real.rpow_le_rpow_of_exponent_le hr_ge1 (by linarith only [hexp_gap])
    exact le_trans hmain hmills
  -- Step B: Berry–Esseen error `C_BE / √d_r ≤ (1 / 2) * r ^ (-(1 - ε / 4))`!
  have hbe_ub : C_BE / Real.sqrt (d_r : ℝ) ≤ (1 / 2 : ℝ) * (r : ℝ) ^ (-(1 - ε / 4)) := by
    -- Enough to show `2 * C_BE * r ≤ √d_r`, i.e., `4 * C_BE^2 * r^2 ≤ d_r`!
    have hd_ge_4pow : (4 : ℝ) ^ (r - 1) ≤ (d_r : ℝ) := by
      have hnat : 4 ^ (r - 1) ≤ d_r := by
        rw [hd_eq]
        calc 4 ^ (r - 1) = 1 * 4 ^ (r - 1) := (one_mul _).symm
          _ ≤ (R - 1) * R ^ (r - 1) := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
      exact_mod_cast hnat
    have h4pow_ge_cube : ((r - 1 : ℕ) : ℝ) ^ 3 / 6 ≤ (4 : ℝ) ^ (r - 1) := by
      have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
        have h1 : Real.exp 1 ≤ (4 : ℝ) := by linarith only [Real.exp_one_lt_d9]
        have h2 := Real.log_le_log (Real.exp_pos 1) h1
        rwa [Real.log_exp] at h2
      have h1 : ((r - 1 : ℕ) : ℝ) ≤ ((r - 1 : ℕ) : ℝ) * Real.log 4 :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) hlog4
      have h2 := Real.sum_le_exp_of_nonneg (show 0 ≤ ((r - 1 : ℕ) : ℝ) * Real.log 4 by positivity) 4
      simp [Finset.sum_range_succ, Nat.factorial] at h2
      have hexp : Real.exp (((r - 1 : ℕ) : ℝ) * Real.log 4) = (4 : ℝ) ^ (r - 1) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [hexp] at h2
      have hcube : ((r - 1 : ℕ) : ℝ) ^ 3 ≤ (((r - 1 : ℕ) : ℝ) * Real.log 4) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) h1 3
      have hnn1 : 0 ≤ ((r - 1 : ℕ) : ℝ) * Real.log 4 := by positivity
      have hnn2 : 0 ≤ (((r - 1 : ℕ) : ℝ) * Real.log 4) ^ 2 / 2 := by positivity
      linarith only [h2, hcube, hnn1, hnn2]
    have hr_half : (r : ℝ) / 2 ≤ ((r - 1 : ℕ) : ℝ) := by
      have hnat : r ≤ 2 * (r - 1) := by omega
      have hR : (r : ℝ) ≤ 2 * ((r - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith only [hR]
    have hd_ge_r3 : (r : ℝ) ^ 3 / 48 ≤ (d_r : ℝ) := by
      have hc : ((r : ℝ) / 2) ^ 3 ≤ ((r - 1 : ℕ) : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hr_half 3
      linarith only [hc, h4pow_ge_cube, hd_ge_4pow, show ((r : ℝ) / 2) ^ 3 / 6 = (r : ℝ) ^ 3 / 48 by ring]
    have hr_ge_cbe : 192 * C_BE ^ 2 ≤ (r : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈192 * C_BE ^ 2⌉₊ ≤ r by omega))
    have hsq_le : (2 * C_BE * (r : ℝ)) ^ 2 ≤ (d_r : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hr_ge_cbe (sq_nonneg (r : ℝ))
      linarith only [hmul, hd_ge_r3, show (2 * C_BE * (r : ℝ)) ^ 2 = (192 * C_BE ^ 2 * (r : ℝ) ^ 2) / 48 by ring,
        show (r : ℝ) ^ 3 = (r : ℝ) * (r : ℝ) ^ 2 by ring]
    have hrt_ge : 2 * C_BE * (r : ℝ) ≤ Real.sqrt (d_r : ℝ) := by
      have h := Real.sqrt_le_sqrt hsq_le
      rwa [Real.sqrt_sq (by positivity)] at h
    have hr_pow_le : (r : ℝ) ^ (1 - ε / 4) ≤ (r : ℝ) := by
      calc (r : ℝ) ^ (1 - ε / 4) ≤ (r : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hr_ge1 (by linarith only [hε0])
        _ = (r : ℝ) := Real.rpow_one _
    have hmul : 2 * C_BE * (r : ℝ) ^ (1 - ε / 4) ≤ Real.sqrt (d_r : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hr_pow_le (by positivity)) hrt_ge
    rw [Real.rpow_neg hr_pos.le, one_div, ← mul_inv, ← one_div,
        div_le_div_iff₀ (Real.sqrt_pos.mpr hd_pos) (by positivity)]
    linarith only [hmul]
  -- Step C: Apply `syrSumLaw_berry_esseen` to BOTH signs!
  constructor
  · have hbe_pos := hBE hd_ge1 (-z_r)
    have hcongr : syrSumLaw d_r (fun S => (S : ℝ) ≤ 2 * (d_r : ℝ) + (-z_r) * Real.sqrt (2 * (d_r : ℝ))) =
        syrSumLaw d_r (fun S => z_r * Real.sqrt (2 * (d_r : ℝ)) ≤ 2 * (d_r : ℝ) - (S : ℝ)) := by
      refine syrSumLaw_congr d_r fun S => ?_
      constructor <;> intro h <;> linarith only [h]
    rw [hcongr] at hbe_pos
    linarith only [(abs_le.mp hbe_pos).1, hgauss_lb, hbe_ub]
  · have hbe_neg := hBE hd_ge1 z_r
    have hcompl := syrSumLaw_add_compl d_r (fun S => (S : ℝ) ≤ 2 * (d_r : ℝ) + z_r * Real.sqrt (2 * (d_r : ℝ)))
    have hmono : syrSumLaw d_r (fun S => ¬ ((S : ℝ) ≤ 2 * (d_r : ℝ) + z_r * Real.sqrt (2 * (d_r : ℝ)))) ≤
        syrSumLaw d_r (fun S => z_r * Real.sqrt (2 * (d_r : ℝ)) ≤ (S : ℝ) - 2 * (d_r : ℝ)) := by
      refine syrSumLaw_mono d_r fun S hS => ?_
      push Not at hS; linarith only [hS]
    have hgn := gaussianCDF_neg z_r
    linarith only [(abs_le.mp hbe_neg).2, hcompl, hmono, hgn, hgauss_lb, hbe_ub]

/-- **Pure-`syrTupleLaw` Two-Sided Lower LIL (`syrTupleLaw_lower_lil_two_sided`)**:
for EVERY `ε ∈ (0, 1]` and `γ > 0`, letting `R := ⌈25 / ε ^ 2⌉₊ + 4`, there exist `M_low ≥ 16`
and `r_low ≥ 4` such that for ALL `M_low ≤ m₀ ≤ m` whose block indices
`r₀ := ⌈log m₀ / log R⌉₊` and `r₁ := ⌊log m / log R⌋₊` satisfy `r_low ≤ r₀`, `3 * r₀ ≤ 2 * r₁`,
and `r_low ≤ r₁`:
BOTH the failure of the upper lower-LIL (`∃ j ∈ Icc m₀ m, (1 - ε) walkLILScale j ≤ 2 j - S_j`)
AND the failure of the lower lower-LIL (`∃ j ∈ Icc m₀ m, (1 - ε) walkLILScale j ≤ S_j - 2 j`)
have probability `≤ γ` under `syrTupleLaw m`! -/
theorem syrTupleLaw_lower_lil_two_sided {ε γ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hγ : 0 < γ) :
    let R : ℕ := ⌈25 / ε ^ 2⌉₊ + 4
    ∃ M_low r_low : ℕ, 16 ≤ M_low ∧ 4 ≤ r_low ∧
      ∀ {m₀ m : ℕ}, M_low ≤ m₀ → m₀ ≤ m →
        let r₀ : ℕ := ⌈Real.log (m₀ : ℝ) / Real.log (R : ℝ)⌉₊
        let r₁ : ℕ := ⌊Real.log (m : ℝ) / Real.log (R : ℝ)⌋₊
        r_low ≤ r₀ → 3 * r₀ ≤ 2 * r₁ →
          syrTupleLaw m (fun u => ¬ ∃ j ∈ Finset.Icc m₀ m,
            (1 - ε) * walkLILScale j ≤ 2 * (j : ℝ) - ((u.take j).sum : ℝ)) ≤ γ ∧
          syrTupleLaw m (fun u => ¬ ∃ j ∈ Finset.Icc m₀ m,
            (1 - ε) * walkLILScale j ≤ ((u.take j).sum : ℝ) - 2 * (j : ℝ)) ≤ γ := by
  intro R
  obtain ⟨M_up, hMup16, hup_law⟩ := syrTupleLaw_upper_lil zero_lt_one le_rfl (show 0 < γ / 2 by positivity)
  obtain ⟨r_min, hrmin2, hhit⟩ := block_hit_prob_ge hε0 hε1
  have hR_ge29 : 29 ≤ R := by
    have h25 : 25 ≤ ⌈25 / ε ^ 2⌉₊ := by
      have hsq : ε ^ 2 ≤ 1 := by nlinarith only [hε0, hε1]
      have hle : (25 : ℝ) ≤ 25 / ε ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos hε0)]; nlinarith only [hsq]
      exact_mod_cast le_trans hle (Nat.le_ceil _)
    dsimp only [R]; omega
  have hR_ge_inv : 25 / ε ^ 2 ≤ (R : ℝ) := by
    have h1 : 25 / ε ^ 2 ≤ (⌈25 / ε ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈25 / ε ^ 2⌉₊ : ℝ) ≤ (R : ℝ) := by dsimp only [R]; exact_mod_cast Nat.le_add_right _ 4
    linarith only [h1, h2]
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  -- Need `exp(-(1/6) * r₁ ^ (ε / 4)) ≤ γ / 2`, i.e., `r₁ ≥ (6 * log (2 / γ + 2)) ^ (4 / ε)`!
  set r_exp : ℕ := ⌈(6 * Real.log (2 / γ + 2) + 1) ^ (4 / ε)⌉₊ + 4
  set r_low : ℕ := max 4 (max r_min r_exp)
  refine ⟨M_up, r_low, hMup16, le_max_left _ _, fun {m₀ m} hm₀ hm₀m hr₀_ge h32 => ?_⟩
  set r₀ : ℕ := ⌈Real.log (m₀ : ℝ) / Real.log (R : ℝ)⌉₊
  set r₁ : ℕ := ⌊Real.log (m : ℝ) / Real.log (R : ℝ)⌋₊
  have hm1 : 1 ≤ m := by omega
  have hr₁_ge_low : r_low ≤ r₁ := by omega
  have hr₀_lt_r₁ : r₀ < r₁ := by omega
  set K : ℕ := r₁ - r₀
  have hK_ge1 : 1 ≤ K := by omega
  -- Check `m₀ ≤ R ^ r₀` and `R ^ r₁ ≤ m`:
  have hm₀_le_Rr0 : m₀ ≤ R ^ r₀ := by
    have h1 : Real.log (m₀ : ℝ) / Real.log (R : ℝ) ≤ (r₀ : ℝ) := Nat.le_ceil _
    have h2 : Real.log (m₀ : ℝ) ≤ (r₀ : ℝ) * Real.log (R : ℝ) := (div_le_iff₀ hlogR_pos).mp h1
    have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hR_le : (m₀ : ℝ) ≤ (R : ℝ) ^ r₀ := by
      calc (m₀ : ℝ) = Real.exp (Real.log (m₀ : ℝ)) := (Real.exp_log hm₀_pos).symm
        _ ≤ Real.exp ((r₀ : ℝ) * Real.log (R : ℝ)) := Real.exp_le_exp.mpr h2
        _ = (R : ℝ) ^ r₀ := by rw [Real.exp_nat_mul, Real.exp_log hR_pos]
    exact_mod_cast hR_le
  have hRr1_le_m : R ^ r₁ ≤ m := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : (r₁ : ℝ) ≤ Real.log (m : ℝ) / Real.log (R : ℝ) :=
      Nat.floor_le (div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))) hlogR_pos.le)
    have h2 : (r₁ : ℝ) * Real.log (R : ℝ) ≤ Real.log (m : ℝ) := (le_div_iff₀ hlogR_pos).mp h1
    have hR_le : (R : ℝ) ^ r₁ ≤ (m : ℝ) := by
      calc (R : ℝ) ^ r₁ = Real.exp ((r₁ : ℝ) * Real.log (R : ℝ)) := by rw [Real.exp_nat_mul, Real.exp_log hR_pos]
        _ ≤ Real.exp (Real.log (m : ℝ)) := Real.exp_le_exp.mpr h2
        _ = (m : ℝ) := Real.exp_log hm_pos
    exact_mod_cast hR_le
  -- Geometric checkpoints `t s := R ^ (r₀ + s)`:
  let t : ℕ → ℕ := fun s => R ^ (r₀ + s)
  have ht_inc : ∀ s < K, t s < t (s + 1) := by
    intro s _; dsimp only [t]
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  have ht_le : t K ≤ m := by
    dsimp only [t, K]; rw [show r₀ + (r₁ - r₀) = r₁ by omega]; exact hRr1_le_m
  -- Algebraic margin `(1 - ε / 3) * √(1 - 1 / R) - 2 / √R ≥ 1 - ε`:
  have hmargin : 1 - ε ≤ (1 - ε / 3) * Real.sqrt (1 - 1 / (R : ℝ)) - 2 / Real.sqrt (R : ℝ) := by
    have hrtR_ge : 5 / ε ≤ Real.sqrt (R : ℝ) := by
      have h := Real.sqrt_le_sqrt hR_ge_inv
      rw [Real.sqrt_div (by norm_num), Real.sqrt_sq hε0.le,
          show Real.sqrt 25 = 5 by rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
      exact h
    have h3_le : 3 / Real.sqrt (R : ℝ) ≤ 3 * ε / 5 := by
      have hrtR_pos : 0 < Real.sqrt (R : ℝ) := Real.sqrt_pos.mpr hR_pos
      rw [div_le_div_iff₀ hrtR_pos (by norm_num)]
      have hmul := mul_le_mul_of_nonneg_left hrtR_ge hε0.le
      rw [mul_div_cancel₀ _ hε0.ne'] at hmul
      linarith only [hmul]
    have h1R_le : 1 / (R : ℝ) ≤ 1 / Real.sqrt (R : ℝ) := by
      have hrtR_ge1 : 1 ≤ Real.sqrt (R : ℝ) := by
        have h1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (R : ℝ) := Real.sqrt_le_sqrt h1
      have hrtR_le_R : Real.sqrt (R : ℝ) ≤ (R : ℝ) := by
        have := mul_le_mul_of_nonneg_left hrtR_ge1 (Real.sqrt_nonneg (R : ℝ))
        rwa [mul_one, Real.mul_self_sqrt hR_pos.le] at this
      exact div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr hR_pos) hrtR_le_R
    have hsqrt_lb : 1 - 1 / (R : ℝ) ≤ Real.sqrt (1 - 1 / (R : ℝ)) := by
      have hnn : 0 ≤ 1 - 1 / (R : ℝ) := by
        have : 1 / (R : ℝ) ≤ 1 := by rw [div_le_one hR_pos]; exact_mod_cast (show 1 ≤ R by omega)
        linarith only [this]
      have hle1 : 1 - 1 / (R : ℝ) ≤ 1 := by linarith only [show (0 : ℝ) ≤ 1 / (R : ℝ) by positivity]
      have hsq : (1 - 1 / (R : ℝ)) ^ 2 ≤ 1 - 1 / (R : ℝ) := by nlinarith only [hnn, hle1]
      calc 1 - 1 / (R : ℝ) = Real.sqrt ((1 - 1 / (R : ℝ)) ^ 2) := (Real.sqrt_sq hnn).symm
        _ ≤ Real.sqrt (1 - 1 / (R : ℝ)) := Real.sqrt_le_sqrt hsq
    have hmul : (1 - ε / 3) * (1 - 1 / (R : ℝ)) ≤ (1 - ε / 3) * Real.sqrt (1 - 1 / (R : ℝ)) :=
      mul_le_mul_of_nonneg_left hsqrt_lb (by linarith only [hε1])
    have h1R_nn : 0 ≤ 1 / (R : ℝ) := by positivity
    have hsplit3 : 3 / Real.sqrt (R : ℝ) = 1 / Real.sqrt (R : ℝ) + 2 / Real.sqrt (R : ℝ) := by ring
    nlinarith only [hmul, h1R_le, h3_le, hsplit3, hε0, hε1, h1R_nn]
  -- Shared exponential collapse bound `∏ s < K, (1 - (1/2) * (r₀ + s + 1)^(-(1 - ε/4))) ≤ γ / 2`:
  have hprod_collapse :
      ∏ s ∈ Finset.range K, (1 - (1 / 2 : ℝ) * ((r₀ + s + 1 : ℕ) : ℝ) ^ (-(1 - ε / 4))) ≤ γ / 2 := by
    have hstep_le : ∀ s ∈ Finset.range K,
        1 - (1 / 2 : ℝ) * ((r₀ + s + 1 : ℕ) : ℝ) ^ (-(1 - ε / 4)) ≤
        Real.exp (-((1 / 2 : ℝ) * ((r₀ + s + 1 : ℕ) : ℝ) ^ (-(1 - ε / 4)))) := by
      intro s _
      linarith only [Real.add_one_le_exp (-((1 / 2 : ℝ) * ((r₀ + s + 1 : ℕ) : ℝ) ^ (-(1 - ε / 4))))]
    have hterm_nn : ∀ s ∈ Finset.range K,
        0 ≤ 1 - (1 / 2 : ℝ) * ((r₀ + s + 1 : ℕ) : ℝ) ^ (-(1 - ε / 4)) := by
      intro s _
      have hge1 : (1 : ℝ) ≤ ((r₀ + s + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ r₀ + s + 1 by omega)
      have hpow_le1 : ((r₀ + s + 1 : ℕ) : ℝ) ^ (-(1 - ε / 4)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hge1 (by linarith only [hε1])
      linarith only [hpow_le1]
    have hprod_exp :
        ∏ s ∈ Finset.range K, (1 - (1 / 2 : ℝ) * ((r₀ + s + 1 : ℕ) : ℝ) ^ (-(1 - ε / 4))) ≤
        Real.exp (-(∑ s ∈ Finset.range K, (1 / 2 : ℝ) * ((r₀ + s + 1 : ℕ) : ℝ) ^ (-(1 - ε / 4)))) := by
      calc ∏ s ∈ Finset.range K, (1 - (1 / 2 : ℝ) * ((r₀ + s + 1 : ℕ) : ℝ) ^ (-(1 - ε / 4)))
          ≤ ∏ s ∈ Finset.range K, Real.exp (-((1 / 2 : ℝ) * ((r₀ + s + 1 : ℕ) : ℝ) ^ (-(1 - ε / 4)))) :=
            finset_prod_le_prod_lil _ _ _ hterm_nn hstep_le
        _ = Real.exp (∑ s ∈ Finset.range K, -((1 / 2 : ℝ) * ((r₀ + s + 1 : ℕ) : ℝ) ^ (-(1 - ε / 4)))) :=
            (Real.exp_sum _ _).symm
        _ = Real.exp (-(∑ s ∈ Finset.range K, (1 / 2 : ℝ) * ((r₀ + s + 1 : ℕ) : ℝ) ^ (-(1 - ε / 4)))) := by
            rw [Finset.sum_neg_distrib]
    have hsum_lb : (1 / 6 : ℝ) * (r₁ : ℝ) ^ (ε / 4) ≤
        ∑ s ∈ Finset.range K, (1 / 2 : ℝ) * ((r₀ + s + 1 : ℕ) : ℝ) ^ (-(1 - ε / 4)) := by
      have hr₁_pos : (0 : ℝ) < (r₁ : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : ∑ _s ∈ Finset.range K, ((1 / 2 : ℝ) * (r₁ : ℝ) ^ (-(1 - ε / 4))) ≤
          ∑ s ∈ Finset.range K, (1 / 2 : ℝ) * ((r₀ + s + 1 : ℕ) : ℝ) ^ (-(1 - ε / 4)) := by
        refine Finset.sum_le_sum fun s hs => ?_
        have hsK : s < K := Finset.mem_range.mp hs
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (by omega))
          (by exact_mod_cast (show r₀ + s + 1 ≤ r₁ by omega)) (by linarith only [hε1])
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
      have hK_lb : (r₁ : ℝ) / 3 ≤ (K : ℝ) := by
        have hnat : r₁ ≤ 3 * K := by dsimp only [K]; omega
        have hR : (r₁ : ℝ) ≤ 3 * (K : ℝ) := by exact_mod_cast hnat
        linarith only [hR]
      have hprod_eq : (r₁ : ℝ) * (r₁ : ℝ) ^ (-(1 - ε / 4)) = (r₁ : ℝ) ^ (ε / 4) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (r₁ : ℝ)]
        rw [← Real.rpow_add hr₁_pos]; congr 1; ring
      have h2 := mul_le_mul_of_nonneg_right hK_lb (show 0 ≤ (1 / 2 : ℝ) * (r₁ : ℝ) ^ (-(1 - ε / 4)) by positivity)
      linarith only [h1, h2, hprod_eq, show (r₁ : ℝ) / 3 * ((1 / 2 : ℝ) * (r₁ : ℝ) ^ (-(1 - ε / 4))) =
        (1 / 6 : ℝ) * ((r₁ : ℝ) * (r₁ : ℝ) ^ (-(1 - ε / 4))) by ring]
    have hr₁_exp : Real.log (2 / γ + 2) ≤ (1 / 6 : ℝ) * (r₁ : ℝ) ^ (ε / 4) := by
      have hceil : (6 * Real.log (2 / γ + 2) + 1) ^ (4 / ε) ≤ (r₁ : ℝ) := by
        have hre : r_exp ≤ r₁ := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hr₁_ge_low)
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈(6 * Real.log (2 / γ + 2) + 1) ^ (4 / ε)⌉₊ ≤ r₁ by omega))
      have hBnn : 0 ≤ 6 * Real.log (2 / γ + 2) + 1 := by
        have hlog_nn : 0 ≤ Real.log (2 / γ + 2) := Real.log_nonneg (by linarith only [show (0 : ℝ) < 2 / γ by positivity])
        linarith only [hlog_nn]
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hBnn _) hceil (by positivity : (0 : ℝ) ≤ ε / 4)
      rw [← Real.rpow_mul hBnn, show (4 / ε) * (ε / 4) = 1 by field_simp [hε0.ne'], Real.rpow_one] at hpow
      linarith only [hpow]
    calc _ ≤ Real.exp (-(∑ s ∈ Finset.range K, (1 / 2 : ℝ) * ((r₀ + s + 1 : ℕ) : ℝ) ^ (-(1 - ε / 4)))) := hprod_exp
      _ ≤ Real.exp (-Real.log (2 / γ + 2)) := Real.exp_le_exp.mpr (by linarith only [hsum_lb, hr₁_exp])
      _ = 1 / (2 / γ + 2) := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
      _ ≤ γ / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have hrew : γ * (2 / γ + 2) = 2 + 2 * γ := by field_simp [hγ.ne']
          linarith only [hrew, hγ]
  -- Shared deterministic implication from (Upper-LIL at ε=1) + (Block s hit) to (signed Lower-LIL hit):
  have hscale_rel : ∀ s < K,
      let j_prev := t s
      let j_curr := t (s + 1)
      let d_s := j_curr - j_prev
      let z_s := (1 - ε / 3) * Real.sqrt (2 * Real.log (Real.log ((R ^ (r₀ + s + 1) : ℕ) : ℝ)))
      (1 - ε) * walkLILScale j_curr ≤ z_s * Real.sqrt (2 * (d_s : ℝ)) - 2 * walkLILScale j_prev := by
    intro s hs j_prev j_curr d_s z_s
    have hj_prev16 : 16 ≤ j_prev := by
      have : m₀ ≤ j_prev := le_trans hm₀_le_Rr0 (Nat.pow_le_pow_right (by omega) (Nat.le_add_right r₀ s))
      omega
    have hj_curr_eq : j_curr = R ^ (r₀ + s + 1) := by dsimp only [j_curr, t]; rw [add_assoc]
    have hj_curr16 : 16 ≤ j_curr := by have := ht_inc s hs; omega
    have hj_prev_pos : (0 : ℝ) < (j_prev : ℝ) := Nat.cast_pos.mpr (by omega)
    have hj_curr_pos : (0 : ℝ) < (j_curr : ℝ) := Nat.cast_pos.mpr (by omega)
    have hll_curr_pos : 0 < Real.log (Real.log (j_curr : ℝ)) := log_log_pos_of_ge_sixteen hj_curr16
    have hd_cast : (d_s : ℝ) = (1 - 1 / (R : ℝ)) * (j_curr : ℝ) := by
      have h1 : j_prev ≤ j_curr := le_of_lt (ht_inc s hs)
      have h2 : j_curr = R * j_prev := by dsimp only [j_curr, j_prev, t]; rw [show r₀ + (s + 1) = (r₀ + s) + 1 by omega, pow_succ']
      have h3 : (d_s : ℝ) = (j_curr : ℝ) - (j_prev : ℝ) := Nat.cast_sub h1
      have h4 : (j_curr : ℝ) = (R : ℝ) * (j_prev : ℝ) := by exact_mod_cast h2
      rw [h3, h4]; field_simp [hR_pos.ne']
    have hz_eq : z_s * Real.sqrt (2 * (d_s : ℝ)) =
        (1 - ε / 3) * Real.sqrt (1 - 1 / (R : ℝ)) * walkLILScale j_curr := by
      dsimp only [z_s, walkLILScale]
      rw [← hj_curr_eq, hd_cast, mul_assoc, ← Real.sqrt_mul (by positivity)]
      have hrew : 2 * Real.log (Real.log (j_curr : ℝ)) * (2 * ((1 - 1 / (R : ℝ)) * (j_curr : ℝ))) =
          (1 - 1 / (R : ℝ)) * (4 * (j_curr : ℝ) * Real.log (Real.log (j_curr : ℝ))) := by ring
      rw [hrew, Real.sqrt_mul (by
        have : 1 / (R : ℝ) ≤ 1 := by rw [div_le_one hR_pos]; exact_mod_cast (show 1 ≤ R by omega)
        linarith only [this]), ← mul_assoc]
    have hprev_le : walkLILScale j_prev ≤ (1 / Real.sqrt (R : ℝ)) * walkLILScale j_curr := by
      unfold walkLILScale
      have hjp : (j_prev : ℝ) = (j_curr : ℝ) / (R : ℝ) := by
        have h2 : j_curr = R * j_prev := by dsimp only [j_curr, j_prev, t]; rw [show r₀ + (s + 1) = (r₀ + s) + 1 by omega, pow_succ']
        have h4 : (j_curr : ℝ) = (R : ℝ) * (j_prev : ℝ) := by exact_mod_cast h2
        rw [eq_div_iff hR_pos.ne']; linarith only [h4]
      have hll_le : Real.log (Real.log (j_prev : ℝ)) ≤ Real.log (Real.log (j_curr : ℝ)) := by
        have h1 : Real.log (j_prev : ℝ) ≤ Real.log (j_curr : ℝ) :=
          Real.log_le_log hj_prev_pos (Nat.cast_le.mpr (le_of_lt (ht_inc s hs)))
        have hlp : 0 < Real.log (j_prev : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < j_prev by omega))
        exact Real.log_le_log hlp h1
      have hprod : 4 * (j_prev : ℝ) * Real.log (Real.log (j_prev : ℝ)) ≤
          (1 / (R : ℝ)) * (4 * (j_curr : ℝ) * Real.log (Real.log (j_curr : ℝ))) := by
        conv_lhs => arg 1; rw [hjp]
        have h1 : 4 * ((j_curr : ℝ) / (R : ℝ)) * Real.log (Real.log (j_prev : ℝ)) ≤
            4 * ((j_curr : ℝ) / (R : ℝ)) * Real.log (Real.log (j_curr : ℝ)) :=
          mul_le_mul_of_nonneg_left hll_le (by positivity)
        linarith only [h1, show 4 * ((j_curr : ℝ) / (R : ℝ)) * Real.log (Real.log (j_curr : ℝ)) =
          (1 / (R : ℝ)) * (4 * (j_curr : ℝ) * Real.log (Real.log (j_curr : ℝ))) by ring]
      calc Real.sqrt (4 * (j_prev : ℝ) * Real.log (Real.log (j_prev : ℝ)))
          ≤ Real.sqrt ((1 / (R : ℝ)) * (4 * (j_curr : ℝ) * Real.log (Real.log (j_curr : ℝ)))) := Real.sqrt_le_sqrt hprod
        _ = (1 / Real.sqrt (R : ℝ)) * Real.sqrt (4 * (j_curr : ℝ) * Real.log (Real.log (j_curr : ℝ))) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one]
    rw [hz_eq]
    have hw_nn : 0 ≤ walkLILScale j_curr := Real.sqrt_nonneg _
    have hm1 := mul_le_mul_of_nonneg_right hmargin hw_nn
    have h2prev : 2 * walkLILScale j_prev ≤ (2 / Real.sqrt (R : ℝ)) * walkLILScale j_curr := by
      have := mul_le_mul_of_nonneg_left hprev_le (by norm_num : (0 : ℝ) ≤ 2)
      linarith only [this, show 2 * ((1 / Real.sqrt (R : ℝ)) * walkLILScale j_curr) =
        (2 / Real.sqrt (R : ℝ)) * walkLILScale j_curr by ring]
    linarith only [hm1, h2prev]
  -- Upper LIL at `ε = 1` bound `≤ γ / 2`:
  have hup_bd : syrTupleLaw m (fun u => ∃ j ∈ Finset.Icc m₀ m,
      2 * walkLILScale j ≤ |2 * (j : ℝ) - ((u.take j).sum : ℝ)|) ≤ γ / 2 :=
    le_trans (syrTupleLaw_mono m fun _ ⟨j, hj, h⟩ => ⟨j, hj, by linarith only [h]⟩) (hup_law hm₀ hm₀m)
  -- Helper: block-sum telescoping on `List ℕ`:
  have htake_split : ∀ (u : List ℕ) (a b : ℕ), a ≤ b →
      ((u.take b).sum : ℝ) = ((u.take a).sum : ℝ) + (((u.drop a).take (b - a)).sum : ℝ) := by
    intro u a b hab
    have h1 : u.take b = u.take a ++ (u.drop a).take (b - a) := by
      conv_lhs => rw [show b = a + (b - a) by omega]
      exact List.take_add
    rw [h1, List.sum_append, Nat.cast_add]
  -- Prove BOTH signs cleanly using `syrTupleLaw_block_all_le_prod` + `syrSumLaw_add_compl` + `hup_bd` + `hprod_collapse`!
  constructor
  · -- Sign `+1` (`2 * j - S_j`):
    let E_fail : ℕ → ℕ → Prop := fun s S =>
      ¬ ((1 - ε / 3) * Real.sqrt (2 * Real.log (Real.log ((R ^ (r₀ + s + 1) : ℕ) : ℝ))) *
          Real.sqrt (2 * ((t (s + 1) - t s : ℕ) : ℝ)) ≤ 2 * ((t (s + 1) - t s : ℕ) : ℝ) - (S : ℝ))
    have hsub : syrTupleLaw m (fun u => ¬ ∃ j ∈ Finset.Icc m₀ m,
          (1 - ε) * walkLILScale j ≤ 2 * (j : ℝ) - ((u.take j).sum : ℝ)) ≤
        syrTupleLaw m (fun u => ∃ j ∈ Finset.Icc m₀ m, 2 * walkLILScale j ≤ |2 * (j : ℝ) - ((u.take j).sum : ℝ)|) +
        syrTupleLaw m (fun u => ∀ s < K, E_fail s (((u.drop (t s)).take (t (s + 1) - t s)).sum)) := by
      refine le_trans (syrTupleLaw_mono m fun u hu => ?_) (syrTupleLaw_or_le_add hm1 _ _)
      by_cases hbad : ∃ j ∈ Finset.Icc m₀ m, 2 * walkLILScale j ≤ |2 * (j : ℝ) - ((u.take j).sum : ℝ)|
      · exact Or.inl hbad
      · right; push Not at hbad
        intro s hs hhit_s
        apply hu
        have hjp_mem : t s ∈ Finset.Icc m₀ m := Finset.mem_Icc.mpr
          ⟨le_trans hm₀_le_Rr0 (Nat.pow_le_pow_right (by omega) (Nat.le_add_right r₀ s)),
           le_trans (le_of_lt (ht_inc s hs)) (le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hRr1_le_m)⟩
        have hjc_mem : t (s + 1) ∈ Finset.Icc m₀ m := Finset.mem_Icc.mpr
          ⟨le_trans (Finset.mem_Icc.mp hjp_mem).1 (le_of_lt (ht_inc s hs)),
           le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hRr1_le_m⟩
        refine ⟨t (s + 1), hjc_mem, ?_⟩
        have hprev := (abs_le.mp (le_of_lt (hbad (t s) hjp_mem))).1
        have hsp := htake_split u (t s) (t (s + 1)) (le_of_lt (ht_inc s hs))
        have hdiff : ((t (s + 1) - t s : ℕ) : ℝ) = (t (s + 1) : ℝ) - (t s : ℝ) :=
          Nat.cast_sub (le_of_lt (ht_inc s hs))
        have hsc := hscale_rel s hs
        dsimp only at hsc hhit_s
        linarith only [hprev, hsp, hdiff, hsc, hhit_s]
    have hind : syrTupleLaw m (fun u => ∀ s < K, E_fail s (((u.drop (t s)).take (t (s + 1) - t s)).sum)) ≤
        ∏ s ∈ Finset.range K, (1 - (1 / 2 : ℝ) * ((r₀ + s + 1 : ℕ) : ℝ) ^ (-(1 - ε / 4))) := by
      refine le_trans (syrTupleLaw_block_all_le_prod hm1 ht_inc ht_le E_fail) ?_
      refine finset_prod_le_prod_lil _ _ _ (fun _ _ => syrSumLaw_nonneg _ _) fun s hs => ?_
      have hr_ge : r_min ≤ r₀ + s + 1 := by
        have : r_min ≤ r_low := le_trans (le_max_left _ _) (le_max_right _ _)
        omega
      have hd_eq : t (s + 1) - t s = R ^ (r₀ + s + 1) - R ^ (r₀ + s + 1 - 1) := by
        dsimp only [t]; rw [Nat.add_sub_cancel, add_assoc]
      have hhit_bd := (hhit (r₀ + s + 1) hr_ge).1
      rw [← hd_eq] at hhit_bd
      have hcompl := syrSumLaw_add_compl (t (s + 1) - t s) (fun S =>
        (1 - ε / 3) * Real.sqrt (2 * Real.log (Real.log ((R ^ (r₀ + s + 1) : ℕ) : ℝ))) *
          Real.sqrt (2 * ((t (s + 1) - t s : ℕ) : ℝ)) ≤ 2 * ((t (s + 1) - t s : ℕ) : ℝ) - (S : ℝ))
      dsimp only [E_fail]
      linarith only [hcompl, hhit_bd]
    linarith only [hsub, hup_bd, hind, hprod_collapse]
  · -- Sign `-1` (`S_j - 2 * j`):
    let E_fail : ℕ → ℕ → Prop := fun s S =>
      ¬ ((1 - ε / 3) * Real.sqrt (2 * Real.log (Real.log ((R ^ (r₀ + s + 1) : ℕ) : ℝ))) *
          Real.sqrt (2 * ((t (s + 1) - t s : ℕ) : ℝ)) ≤ (S : ℝ) - 2 * ((t (s + 1) - t s : ℕ) : ℝ))
    have hsub : syrTupleLaw m (fun u => ¬ ∃ j ∈ Finset.Icc m₀ m,
          (1 - ε) * walkLILScale j ≤ ((u.take j).sum : ℝ) - 2 * (j : ℝ)) ≤
        syrTupleLaw m (fun u => ∃ j ∈ Finset.Icc m₀ m, 2 * walkLILScale j ≤ |2 * (j : ℝ) - ((u.take j).sum : ℝ)|) +
        syrTupleLaw m (fun u => ∀ s < K, E_fail s (((u.drop (t s)).take (t (s + 1) - t s)).sum)) := by
      refine le_trans (syrTupleLaw_mono m fun u hu => ?_) (syrTupleLaw_or_le_add hm1 _ _)
      by_cases hbad : ∃ j ∈ Finset.Icc m₀ m, 2 * walkLILScale j ≤ |2 * (j : ℝ) - ((u.take j).sum : ℝ)|
      · exact Or.inl hbad
      · right; push Not at hbad
        intro s hs hhit_s
        apply hu
        have hjp_mem : t s ∈ Finset.Icc m₀ m := Finset.mem_Icc.mpr
          ⟨le_trans hm₀_le_Rr0 (Nat.pow_le_pow_right (by omega) (Nat.le_add_right r₀ s)),
           le_trans (le_of_lt (ht_inc s hs)) (le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hRr1_le_m)⟩
        have hjc_mem : t (s + 1) ∈ Finset.Icc m₀ m := Finset.mem_Icc.mpr
          ⟨le_trans (Finset.mem_Icc.mp hjp_mem).1 (le_of_lt (ht_inc s hs)),
           le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hRr1_le_m⟩
        refine ⟨t (s + 1), hjc_mem, ?_⟩
        have hprev := (abs_le.mp (le_of_lt (hbad (t s) hjp_mem))).2
        have hsp := htake_split u (t s) (t (s + 1)) (le_of_lt (ht_inc s hs))
        have hdiff : ((t (s + 1) - t s : ℕ) : ℝ) = (t (s + 1) : ℝ) - (t s : ℝ) :=
          Nat.cast_sub (le_of_lt (ht_inc s hs))
        have hsc := hscale_rel s hs
        dsimp only at hsc hhit_s
        linarith only [hprev, hsp, hdiff, hsc, hhit_s]
    have hind : syrTupleLaw m (fun u => ∀ s < K, E_fail s (((u.drop (t s)).take (t (s + 1) - t s)).sum)) ≤
        ∏ s ∈ Finset.range K, (1 - (1 / 2 : ℝ) * ((r₀ + s + 1 : ℕ) : ℝ) ^ (-(1 - ε / 4))) := by
      refine le_trans (syrTupleLaw_block_all_le_prod hm1 ht_inc ht_le E_fail) ?_
      refine finset_prod_le_prod_lil _ _ _ (fun _ _ => syrSumLaw_nonneg _ _) fun s hs => ?_
      have hr_ge : r_min ≤ r₀ + s + 1 := by
        have : r_min ≤ r_low := le_trans (le_max_left _ _) (le_max_right _ _)
        omega
      have hd_eq : t (s + 1) - t s = R ^ (r₀ + s + 1) - R ^ (r₀ + s + 1 - 1) := by
        dsimp only [t]; rw [Nat.add_sub_cancel, add_assoc]
      have hhit_bd := (hhit (r₀ + s + 1) hr_ge).2
      rw [← hd_eq] at hhit_bd
      have hcompl := syrSumLaw_add_compl (t (s + 1) - t s) (fun S =>
        (1 - ε / 3) * Real.sqrt (2 * Real.log (Real.log ((R ^ (r₀ + s + 1) : ℕ) : ℝ))) *
          Real.sqrt (2 * ((t (s + 1) - t s : ℕ) : ℝ)) ≤ (S : ℝ) - 2 * ((t (s + 1) - t s : ℕ) : ℝ))
      dsimp only [E_fail]
      linarith only [hcompl, hhit_bd]
    linarith only [hsub, hup_bd, hind, hprod_collapse]

/-- **Unconditional Walk Two-Sided Lower LIL on `oddIcc X` (`collatz_walk_lower_lil_odd_Icc`)**:
for EVERY `0 < c < 1 / log(4/3)`, EVERY `m₀ : ℕ → ℕ` with `m₀(X) → ∞` and eventually
`m₀(X) ≤ (log X)^(1/2)`, and EVERY `ε > 0`:
BOTH `∃ j ∈ Icc (m₀ X) ⌊c log X⌋₊, (1 - ε) √(4 j log log j) ≤ 2 j - S_j(N)`
AND `∃ j ∈ Icc (m₀ X) ⌊c log X⌋₊, (1 - ε) √(4 j log log j) ≤ S_j(N) - 2 j`
hold simultaneously with probability `→ 1` on `oddIcc X`! -/
theorem collatz_walk_lower_lil_odd_Icc {c : ℝ} (hc0 : 0 < c) (_hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {m₀ : ℕ → ℕ} (hm₀ : Filter.Tendsto m₀ Filter.atTop Filter.atTop)
    (hm₀_ub : ∀ᶠ X : ℕ in Filter.atTop, (m₀ X : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 / 2 : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun X : ℕ =>
      probOddIcc X (fun N =>
        (∃ j ∈ Finset.Icc (m₀ X) ⌊c * Real.log (X : ℝ)⌋₊,
          (1 - ε) * walkLILScale j ≤ 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) ∧
        (∃ j ∈ Finset.Icc (m₀ X) ⌊c * Real.log (X : ℝ)⌋₊,
          (1 - ε) * walkLILScale j ≤ ((syracuseVals j N).sum : ℝ) - 2 * (j : ℝ))))
      Filter.atTop (nhds 1) := by
  set ε' : ℝ := min ε 1
  have hε'0 : 0 < ε' := lt_min hε zero_lt_one
  have hε'1 : ε' ≤ 1 := min_le_right ε 1
  have hε'_le : ε' ≤ ε := min_le_left ε 1
  set R : ℕ := ⌈25 / ε' ^ 2⌉₊ + 4
  have hR_ge29 : 29 ≤ R := by
    have h25 : 25 ≤ ⌈25 / ε' ^ 2⌉₊ := by
      have hsq : ε' ^ 2 ≤ 1 := by nlinarith only [hε'0, hε'1]
      have hle : (25 : ℝ) ≤ 25 / ε' ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos hε'0)]; nlinarith only [hsq]
      exact_mod_cast le_trans hle (Nat.le_ceil _)
    dsimp only [R]; omega
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  set a_c : ℝ := min (1 / (6 * Real.log 2)) c
  have hac_pos : 0 < a_c := lt_min (div_pos one_pos (mul_pos (by norm_num) log_two_pos_lil)) hc0
  rw [Metric.tendsto_atTop]
  intro γ hγ
  obtain ⟨M_low, r_low, hMlow16, hrlow4, hlow_law⟩ := syrTupleLaw_lower_lil_two_sided hε'0 hε'1 (show 0 < γ / 4 by positivity)
  obtain ⟨X_m1, hXm1⟩ := Filter.eventually_atTop.mp (hm₀.eventually_ge_atTop (max M_low (R ^ r_low)))
  obtain ⟨X_ub, hXub⟩ := Filter.eventually_atTop.mp hm₀_ub
  -- Pick `L_req` large enough so:
  -- (1) `L ≥ 1000`, `34 * exp(-(9/1000) L) < γ / 8`, `4 / L < γ / 8`
  -- (2) `a_c * L ≥ 4`, `m_b ≥ a_c * L / 2`, `(m₀ X : ℝ) ≤ m_b`
  -- (3) `3 * r₀ ≤ 2 * r₁` (`(1/2) * log L / log R ≥ 8 + 2 * |log(a_c / 2)| / log R`)
  set B_gap : ℝ := 2 * (8 + 2 * |Real.log (a_c / 2)| / Real.log (R : ℝ)) * Real.log (R : ℝ)
  set L_req : ℝ := max (max 1000 (max (1000 * Real.log (272 / γ + 2) / 9 + 1) (32 / γ + 1)))
    (max (max (4 / a_c + 4) (4 / a_c ^ 2 + 4)) (Real.exp B_gap + 4))
  set X₀ : ℕ := max (max X_m1 X_ub) (⌈Real.exp L_req⌉₊ + 2)
  refine ⟨X₀, fun X hX => ?_⟩
  have hX2 : 2 ≤ X := by omega
  set L : ℝ := Real.log (X : ℝ)
  have hL_ge : L_req ≤ L := by
    have h1 : Real.exp L_req ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈Real.exp L_req⌉₊ ≤ X by omega))
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hL1000 : 1000 ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL_ge)
  have hL_pos : 0 < L := by linarith only [hL1000]
  have hm₀_ge_max : max M_low (R ^ r_low) ≤ m₀ X := hXm1 X (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX))
  have hm₀_ge_M : M_low ≤ m₀ X := le_trans (le_max_left _ _) hm₀_ge_max
  have hm₀_ge_R : R ^ r_low ≤ m₀ X := le_trans (le_max_right _ _) hm₀_ge_max
  have hm₀_le_Lhalf : (m₀ X : ℝ) ≤ L ^ (1 / 2 : ℝ) := hXub X (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX))
  set m_base : ℕ := ⌊(1 / 6 : ℝ) * L / Real.log 2⌋₊
  set m₁ : ℕ := ⌊c * L⌋₊
  set m_b : ℕ := min m_base m₁
  have hmb_ge_ac : a_c * L / 2 ≤ (m_b : ℝ) := by
    have hac_le1 : a_c * L ≤ (1 / 6 : ℝ) * L / Real.log 2 := by
      have h1 : a_c ≤ 1 / (6 * Real.log 2) := min_le_left _ _
      have h2 := mul_le_mul_of_nonneg_right h1 hL_pos.le
      linarith only [h2, show 1 / (6 * Real.log 2) * L = (1 / 6 : ℝ) * L / Real.log 2 by ring]
    have hac_le2 : a_c * L ≤ c * L := mul_le_mul_of_nonneg_right (min_le_right _ _) hL_pos.le
    have hfl : ⌊a_c * L⌋₊ ≤ m_b := le_min (Nat.floor_mono hac_le1) (Nat.floor_mono hac_le2)
    have h4 : 4 ≤ a_c * L := by
      have hL1 : 4 / a_c + 4 ≤ L_req :=
        le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      have h1 : 4 / a_c ≤ L := by linarith only [hL1, hL_ge]
      linarith only [(div_le_iff₀ hac_pos).mp h1]
    have hlt := Nat.lt_floor_add_one (a_c * L)
    have hR : (⌊a_c * L⌋₊ : ℝ) ≤ (m_b : ℝ) := Nat.cast_le.mpr hfl
    linarith only [h4, hlt, hR]
  have hm₀_le_mb : m₀ X ≤ m_b := by
    have hL2 : 4 / a_c ^ 2 ≤ L := by
      have hle : 4 / a_c ^ 2 + 4 ≤ L_req :=
        le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      linarith only [hle, hL_ge]
    have h4 : 4 ≤ a_c ^ 2 * L := by linarith only [(div_le_iff₀ (sq_pos_of_pos hac_pos)).mp hL2]
    have hsq : (L ^ (1 / 2 : ℝ)) ^ 2 ≤ (a_c * L / 2) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
      have hmul := mul_le_mul_of_nonneg_right h4 hL_pos.le
      linarith only [hmul, show (a_c * L / 2) ^ 2 = a_c ^ 2 * L * L / 4 by ring]
    have hhalf_le : L ^ (1 / 2 : ℝ) ≤ a_c * L / 2 := by
      have hnn1 : 0 ≤ L ^ (1 / 2 : ℝ) := Real.rpow_nonneg hL_pos.le _
      have hnn2 : 0 ≤ a_c * L / 2 := by positivity
      nlinarith only [hsq, hnn1, hnn2]
    exact_mod_cast (le_trans hm₀_le_Lhalf (le_trans hhalf_le hmb_ge_ac))
  -- Check `r_low ≤ r₀` and `3 * r₀ ≤ 2 * r₁`:
  set r₀ : ℕ := ⌈Real.log (m₀ X : ℝ) / Real.log (R : ℝ)⌉₊
  set r₁ : ℕ := ⌊Real.log (m_b : ℝ) / Real.log (R : ℝ)⌋₊
  have hr₀_ge : r_low ≤ r₀ := by
    have h1 : (r_low : ℝ) ≤ Real.log (m₀ X : ℝ) / Real.log (R : ℝ) := by
      rw [le_div_iff₀ hlogR_pos]
      have hR_le : (R : ℝ) ^ r_low ≤ (m₀ X : ℝ) := by exact_mod_cast hm₀_ge_R
      have hlog := Real.log_le_log (pow_pos hR_pos r_low) hR_le
      rwa [Real.log_pow] at hlog
    have h2 : (r_low : ℝ) ≤ (r₀ : ℝ) := le_trans h1 (Nat.le_ceil _)
    exact_mod_cast h2
  have h32 : 3 * r₀ ≤ 2 * r₁ := by
    have hr₀_ub : (r₀ : ℝ) ≤ (1 / 2 : ℝ) * (Real.log L / Real.log (R : ℝ)) + 1 := by
      have hlt : (r₀ : ℝ) < Real.log (m₀ X : ℝ) / Real.log (R : ℝ) + 1 :=
        Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ m₀ X by omega))) hlogR_pos.le)
      have hlog_ub : Real.log (m₀ X : ℝ) ≤ (1 / 2 : ℝ) * Real.log L := by
        have h := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hm₀_le_Lhalf
        rwa [Real.log_rpow hL_pos] at h
      have hdiv := div_le_div_of_nonneg_right hlog_ub hlogR_pos.le
      linarith only [hlt, hdiv, show (1 / 2 : ℝ) * Real.log L / Real.log (R : ℝ) = (1 / 2 : ℝ) * (Real.log L / Real.log (R : ℝ)) by ring]
    have hr₁_lb : Real.log L / Real.log (R : ℝ) - |Real.log (a_c / 2)| / Real.log (R : ℝ) - 1 ≤ (r₁ : ℝ) := by
      have hlt := Nat.lt_floor_add_one (Real.log (m_b : ℝ) / Real.log (R : ℝ))
      have hlog_lb : Real.log (a_c / 2) + Real.log L ≤ Real.log (m_b : ℝ) := by
        have h := Real.log_le_log (by positivity) hmb_ge_ac
        rw [show a_c * L / 2 = (a_c / 2) * L by ring, Real.log_mul (by positivity) hL_pos.ne'] at h
        exact h
      have habs : -|Real.log (a_c / 2)| ≤ Real.log (a_c / 2) := neg_abs_le _
      have hdiv := div_le_div_of_nonneg_right (by linarith only [hlog_lb, habs] :
        Real.log L - |Real.log (a_c / 2)| ≤ Real.log (m_b : ℝ)) hlogR_pos.le
      rw [sub_div] at hdiv
      linarith only [hlt, hdiv]
    have hlogL_ge : B_gap ≤ Real.log L := by
      have h1 : Real.exp B_gap ≤ L := by
        have hle : Real.exp B_gap + 4 ≤ L_req := le_trans (le_max_right _ _) (le_max_right _ _)
        linarith only [hle, hL_ge]
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at h2
    have hdiv_gap : 16 + 4 * (|Real.log (a_c / 2)| / Real.log (R : ℝ)) ≤ Real.log L / Real.log (R : ℝ) := by
      rw [le_div_iff₀ hlogR_pos]; dsimp only [B_gap] at hlogL_ge
      linarith only [hlogL_ge, show (16 + 4 * (|Real.log (a_c / 2)| / Real.log (R : ℝ))) * Real.log (R : ℝ) =
        2 * (8 + 2 * |Real.log (a_c / 2)| / Real.log (R : ℝ)) * Real.log (R : ℝ) by ring]
    have hR_ineq : 3 * (r₀ : ℝ) ≤ 2 * (r₁ : ℝ) := by linarith only [hr₀_ub, hr₁_lb, hdiv_gap]
    exact_mod_cast (by push_cast; exact hR_ineq : ((3 * r₀ : ℕ) : ℝ) ≤ ((2 * r₁ : ℕ) : ℝ))
  -- Now bound `probOddIcc X (¬ Good)` via `tv_tuple_base_odd_Icc` + `hlow_law`!
  set Good : ℕ → Prop := fun N =>
    (∃ j ∈ Finset.Icc (m₀ X) m₁, (1 - ε) * walkLILScale j ≤ 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) ∧
    (∃ j ∈ Finset.Icc (m₀ X) m₁, (1 - ε) * walkLILScale j ≤ ((syracuseVals j N).sum : ℝ) - 2 * (j : ℝ))
  have htk : ∀ (N k d : ℕ), k ≤ d → (syracuseVals d N).take k = syracuseVals k N := by
    intro N k; induction k generalizing N with
    | zero => intro _ _; simp [syracuseVals]
    | succ k ih =>
      intro d hk'
      have hd' : d = (d - 1) + 1 := by omega
      rw [hd']
      change (syracuseVal N :: syracuseVals (d - 1) (syracuseStep N)).take (k + 1) =
        syracuseVal N :: syracuseVals k (syracuseStep N)
      rw [List.take_succ_cons, ih (syracuseStep N) (d - 1) (by omega)]
  have hnotG_le : probOddIcc X (fun N => ¬ Good N) ≤
      probOddIcc X (fun N => ¬ ∃ j ∈ Finset.Icc (m₀ X) m_b,
        (1 - ε') * walkLILScale j ≤ 2 * (j : ℝ) - (((syracuseVals m_b N).take j).sum : ℝ)) +
      probOddIcc X (fun N => ¬ ∃ j ∈ Finset.Icc (m₀ X) m_b,
        (1 - ε') * walkLILScale j ≤ (((syracuseVals m_b N).take j).sum : ℝ) - 2 * (j : ℝ)) := by
    refine le_trans (probOddIcc_mono X fun N _ hnotG => ?_) (probOddIcc_or_le X _ _)
    by_contra hboth; push Not at hboth
    rcases hboth with ⟨⟨j₁, hj₁, h1⟩, ⟨j₂, hj₂, h2⟩⟩
    apply hnotG
    have hmb_le_m1 : m_b ≤ m₁ := min_le_right _ _
    rw [htk N j₁ m_b (Finset.mem_Icc.mp hj₁).2] at h1
    rw [htk N j₂ m_b (Finset.mem_Icc.mp hj₂).2] at h2
    refine ⟨⟨j₁, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj₁).1, le_trans (Finset.mem_Icc.mp hj₁).2 hmb_le_m1⟩, ?_⟩,
            ⟨j₂, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj₂).1, le_trans (Finset.mem_Icc.mp hj₂).2 hmb_le_m1⟩, ?_⟩⟩
    · have hm := mul_le_mul_of_nonneg_right (by linarith only [hε'_le] : 1 - ε ≤ 1 - ε') (show 0 ≤ walkLILScale j₁ from Real.sqrt_nonneg _)
      linarith only [hm, h1]
    · have hm := mul_le_mul_of_nonneg_right (by linarith only [hε'_le] : 1 - ε ≤ 1 - ε') (show 0 ≤ walkLILScale j₂ from Real.sqrt_nonneg _)
      linarith only [hm, h2]
  have herr1 : 34 * Real.exp (-(9 / 1000 : ℝ) * L) < γ / 8 := by
    have hL1 : 1000 * Real.log (272 / γ + 2) / 9 ≤ L := by
      have hle : 1000 * Real.log (272 / γ + 2) / 9 + 1 ≤ L_req :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
      linarith only [hle, hL_ge]
    have hmul : Real.log (272 / γ + 2) ≤ (9 / 1000 : ℝ) * L := by linarith only [hL1]
    have he1 : Real.exp (-(9 / 1000 : ℝ) * L) ≤ 1 / (272 / γ + 2) := by
      rw [show -(9 / 1000 : ℝ) * L = -((9 / 1000 : ℝ) * L) by ring, Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) (by
        calc 272 / γ + 2 = Real.exp (Real.log (272 / γ + 2)) := (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp ((9 / 1000 : ℝ) * L) := Real.exp_le_exp.mpr hmul)
    have he2 : 34 * (1 / (272 / γ + 2)) < γ / 8 := by
      rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hrew : γ * (272 / γ + 2) = 272 + 2 * γ := by field_simp [hγ.ne']
      linarith only [hrew, hγ]
    linarith only [he1, he2, mul_le_mul_of_nonneg_left he1 (by norm_num : (0 : ℝ) ≤ 34)]
  have herr2 : 4 / L < γ / 8 := by
    have hL2 : 32 / γ < L := by
      have hle : 32 / γ + 1 ≤ L_req := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
      linarith only [hle, hL_ge]
    rw [div_lt_div_iff₀ hL_pos (by norm_num)]
    have := (div_lt_iff₀ hγ).mp hL2; linarith only [this]
  have hlaw := hlow_law hm₀_ge_M hm₀_le_mb hr₀_ge h32
  have htv1 := tv_tuple_base_odd_Icc hL1000 (min_le_left _ _ : m_b ≤ m_base)
    (fun u => ¬ ∃ j ∈ Finset.Icc (m₀ X) m_b, (1 - ε') * walkLILScale j ≤ 2 * (j : ℝ) - ((u.take j).sum : ℝ))
  have htv2 := tv_tuple_base_odd_Icc hL1000 (min_le_left _ _ : m_b ≤ m_base)
    (fun u => ¬ ∃ j ∈ Finset.Icc (m₀ X) m_b, (1 - ε') * walkLILScale j ≤ ((u.take j).sum : ℝ) - 2 * (j : ℝ))
  have hcompl := probOddIcc_compl (by omega : 1 ≤ X) Good
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith only [probOddIcc_le_one X Good])]
  linarith only [hcompl, hnotG_le, (abs_le.mp htv1).2, (abs_le.mp htv2).2, hlaw.1, hlaw.2, herr1, herr2]

/-- **Unconditional Log-Orbit Two-Sided Lower LIL on `oddIcc X` (`collatz_syracuse_lil_lower_odd_Icc`)**:
for EVERY `0 < c < 1 / log(4/3)`, EVERY `m₀ : ℕ → ℕ` with `m₀(X) → ∞` and eventually
`m₀(X) ≤ (log X)^(1/2)`, and EVERY `ε > 0`:
`probOddIcc X (fun N => 1 - ε ≤ syrLILMax (m₀ X) ⌊c log X⌋₊ N ∧ 1 - ε ≤ -syrLILMin (m₀ X) ⌊c log X⌋₊ N) → 1`! -/
theorem collatz_syracuse_lil_lower_odd_Icc {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {m₀ : ℕ → ℕ} (hm₀ : Filter.Tendsto m₀ Filter.atTop Filter.atTop)
    (hm₀_ub : ∀ᶠ X : ℕ in Filter.atTop, (m₀ X : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 / 2 : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun X : ℕ =>
      probOddIcc X (fun N =>
        1 - ε ≤ syrLILMax (m₀ X) ⌊c * Real.log (X : ℝ)⌋₊ N ∧
        1 - ε ≤ -syrLILMin (m₀ X) ⌊c * Real.log (X : ℝ)⌋₊ N))
      Filter.atTop (nhds 1) := by
  have hwalk := collatz_walk_lower_lil_odd_Icc hc0 hc1 hm₀ hm₀_ub (show 0 < ε / 2 by positivity)
  obtain ⟨K_lin, hKlin_pos, hlin⟩ := probOddIcc_log_orbit_approx 1 le_rfl hc0 hc1
  set ε_c : ℝ := 1 - c * Real.log (4 / 3 : ℝ)
  have hεc_pos : 0 < ε_c := by
    dsimp only [ε_c]; have := (lt_div_iff₀ log_four_thirds_pos_lil).mp hc1; linarith only [this]
  rw [Metric.tendsto_atTop] at hwalk ⊢
  intro γ hγ
  obtain ⟨X_w, hXw⟩ := hwalk (γ / 2) (by positivity)
  obtain ⟨X_m, hXm⟩ := Filter.eventually_atTop.mp (hm₀.eventually_ge_atTop 16)
  set L_req : ℝ := max (2 * K_lin / γ + 2)
    (4 * Real.log (2 / (ε * syrLILScale 16) + 2) / ε_c + 2)
  set X₀ : ℕ := max (max X_w X_m) (⌈Real.exp L_req⌉₊ + 2)
  refine ⟨X₀, fun X hX => ?_⟩
  have hX2 : 2 ≤ X := by omega
  have hL_ge : L_req ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp L_req ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈Real.exp L_req⌉₊ ≤ X by omega))
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hL_pos : 0 < Real.log (X : ℝ) := by
    have : 2 ≤ L_req := le_trans (by linarith only [show (0 : ℝ) ≤ 2 * K_lin / γ by positivity]) (le_max_left _ _)
    linarith only [this, hL_ge]
  have hm0_16 : 16 ≤ m₀ X := hXm X (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX))
  set m₁ : ℕ := ⌊c * Real.log (X : ℝ)⌋₊
  have herr_le : (X : ℝ) ^ (-(ε_c / 4)) ≤ (ε / 2) * syrLILScale 16 := by
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hs16_pos : 0 < syrLILScale 16 := syrLILScale_pos le_rfl
    have hL2 : 4 * Real.log (2 / (ε * syrLILScale 16) + 2) / ε_c ≤ Real.log (X : ℝ) := by
      have := le_max_right (2 * K_lin / γ + 2) (4 * Real.log (2 / (ε * syrLILScale 16) + 2) / ε_c + 2)
      linarith only [this, hL_ge]
    have hmul : Real.log (2 / (ε * syrLILScale 16) + 2) ≤ (ε_c / 4) * Real.log (X : ℝ) := by
      have h1 := (div_le_iff₀ hεc_pos).mp hL2; linarith only [h1]
    rw [Real.rpow_def_of_pos hX_pos,
        show Real.log (X : ℝ) * -(ε_c / 4) = -((ε_c / 4) * Real.log (X : ℝ)) by ring,
        Real.exp_neg]
    have hinv : (Real.exp ((ε_c / 4) * Real.log (X : ℝ)))⁻¹ ≤ (2 / (ε * syrLILScale 16) + 2)⁻¹ :=
      inv_anti₀ (by positivity) (by
        calc 2 / (ε * syrLILScale 16) + 2 = Real.exp (Real.log (2 / (ε * syrLILScale 16) + 2)) :=
              (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp ((ε_c / 4) * Real.log (X : ℝ)) := Real.exp_le_exp.mpr hmul)
    have hle : (2 / (ε * syrLILScale 16) + 2)⁻¹ ≤ (ε / 2) * syrLILScale 16 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      have hrew : (ε / 2) * syrLILScale 16 * (2 / (ε * syrLILScale 16) + 2) =
          1 + ε * syrLILScale 16 := by field_simp [hε.ne', hs16_pos.ne']
      linarith only [hrew, mul_pos hε hs16_pos]
    exact le_trans hinv hle
  set GoodL : ℕ → Prop := fun N =>
    1 - ε ≤ syrLILMax (m₀ X) m₁ N ∧ 1 - ε ≤ -syrLILMin (m₀ X) m₁ N
  set GoodW : ℕ → Prop := fun N =>
    (∃ j ∈ Finset.Icc (m₀ X) m₁, (1 - ε / 2) * walkLILScale j ≤ 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) ∧
    (∃ j ∈ Finset.Icc (m₀ X) m₁, (1 - ε / 2) * walkLILScale j ≤ ((syracuseVals j N).sum : ℝ) - 2 * (j : ℝ))
  set BadE : ℕ → Prop := fun N => ∃ j ≤ m₁,
    (X : ℝ) ^ (-(ε_c / 4)) < Real.log (syracuseIter j N : ℝ) -
      (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)
  have hlog43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hnot_sub : probOddIcc X (fun N => ¬ GoodL N) ≤
      probOddIcc X (fun N => ¬ GoodW N) + probOddIcc X BadE := by
    refine le_trans (probOddIcc_mono X fun N hN hnotL => ?_) (probOddIcc_or_le X _ _)
    by_cases hW : GoodW N
    · right; by_contra hnotE; apply hnotL
      have hodd : Odd N := (Finset.mem_filter.mp hN).2
      rcases hW with ⟨⟨j₁, hj₁, h1⟩, ⟨j₂, hj₂, h2⟩⟩
      have hle_m : m₀ X ≤ m₁ := le_trans (Finset.mem_Icc.mp hj₁).1 (Finset.mem_Icc.mp hj₁).2
      constructor
      · -- Upper lower-LIL: `1 - ε ≤ syrLILMax (m₀ X) m₁ N`
        dsimp only [syrLILMax]; simp only [hle_m, ↓reduceDIte]
        refine le_trans ?_ (Finset.le_sup' (fun j => syrLILRatio j N) hj₁)
        have hj16 : 16 ≤ j₁ := le_trans hm0_16 (Finset.mem_Icc.mp hj₁).1
        have hs_pos : 0 < syrLILScale j₁ := syrLILScale_pos hj16
        dsimp only [syrLILRatio]; rw [le_div_iff₀ hs_pos, syrDrift_of_odd hodd]
        have hlo := log_syracuseIter_ge_linear (k := j₁) hodd
        have hdecomp : Real.log (syracuseIter j₁ N : ℝ) - Real.log (N : ℝ) + (j₁ : ℝ) * Real.log (4 / 3 : ℝ) =
            Real.log 2 * (2 * (j₁ : ℝ) - ((syracuseVals j₁ N).sum : ℝ)) +
            (Real.log (syracuseIter j₁ N : ℝ) -
              (Real.log (N : ℝ) + (j₁ : ℝ) * Real.log 3 - ((syracuseVals j₁ N).sum : ℝ) * Real.log 2)) := by
          rw [hlog43]; ring
        have hw1 := mul_le_mul_of_nonneg_left h1 log_two_pos_lil.le
        rw [show Real.log 2 * ((1 - ε / 2) * walkLILScale j₁) = (1 - ε / 2) * syrLILScale j₁ by
          rw [syrLILScale_eq_log2_mul_walkLILScale]; ring] at hw1
        have hεs : 0 ≤ (ε / 2) * syrLILScale j₁ := by positivity
        linarith only [hdecomp, hlo, hw1, hεs]
      · -- Lower lower-LIL: `1 - ε ≤ -syrLILMin (m₀ X) m₁ N`
        dsimp only [syrLILMin]; simp only [hle_m, ↓reduceDIte]
        have hinf_le := Finset.inf'_le (fun j => syrLILRatio j N) hj₂
        have hj16 : 16 ≤ j₂ := le_trans hm0_16 (Finset.mem_Icc.mp hj₂).1
        have hs_pos : 0 < syrLILScale j₂ := syrLILScale_pos hj16
        have hrat_le : syrLILRatio j₂ N ≤ -(1 - ε) := by
          dsimp only [syrLILRatio]; rw [div_le_iff₀ hs_pos, syrDrift_of_odd hodd]
          have hhi : Real.log (syracuseIter j₂ N : ℝ) -
              (Real.log (N : ℝ) + (j₂ : ℝ) * Real.log 3 - ((syracuseVals j₂ N).sum : ℝ) * Real.log 2) ≤
              (X : ℝ) ^ (-(ε_c / 4)) := by
            by_contra hgt; push Not at hgt; exact hnotE ⟨j₂, (Finset.mem_Icc.mp hj₂).2, hgt⟩
          have hdecomp : Real.log (syracuseIter j₂ N : ℝ) - Real.log (N : ℝ) + (j₂ : ℝ) * Real.log (4 / 3 : ℝ) =
              -(Real.log 2 * (((syracuseVals j₂ N).sum : ℝ) - 2 * (j₂ : ℝ))) +
              (Real.log (syracuseIter j₂ N : ℝ) -
                (Real.log (N : ℝ) + (j₂ : ℝ) * Real.log 3 - ((syracuseVals j₂ N).sum : ℝ) * Real.log 2)) := by
            rw [hlog43]; ring
          have hw2 := mul_le_mul_of_nonneg_left h2 log_two_pos_lil.le
          rw [show Real.log 2 * ((1 - ε / 2) * walkLILScale j₂) = (1 - ε / 2) * syrLILScale j₂ by
            rw [syrLILScale_eq_log2_mul_walkLILScale]; ring] at hw2
          have herr_j : (X : ℝ) ^ (-(ε_c / 4)) ≤ (ε / 2) * syrLILScale j₂ :=
            le_trans herr_le (mul_le_mul_of_nonneg_left (syrLILScale_mono le_rfl hj16) (by positivity))
          linarith only [hdecomp, hhi, hw2, herr_j]
        linarith only [hinf_le, hrat_le]
    · exact Or.inl hW
  have hW_lt : probOddIcc X (fun N => ¬ GoodW N) < γ / 2 := by
    have h1 := hXw X (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX))
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith only [probOddIcc_le_one X GoodW]),
        probOddIcc_compl (by omega : 1 ≤ X) GoodW] at h1
    exact h1
  have hE_le : probOddIcc X BadE ≤ γ / 2 := by
    have h1 := hlin hX2 (le_rfl : m₁ ≤ ⌊c * Real.log (X : ℝ)⌋₊)
    rw [Nat.cast_one, Real.rpow_neg_one, ← div_eq_mul_inv] at h1
    have hL1 : 2 * K_lin / γ ≤ Real.log (X : ℝ) := by
      have := le_max_left (2 * K_lin / γ + 2) (4 * Real.log (2 / (ε * syrLILScale 16) + 2) / ε_c + 2)
      linarith only [this, hL_ge]
    have h2 : K_lin / Real.log (X : ℝ) ≤ γ / 2 := by
      rw [div_le_div_iff₀ hL_pos (by norm_num)]
      have := (div_le_iff₀ hγ).mp hL1; linarith only [this]
    exact le_trans h1 h2
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith only [probOddIcc_le_one X GoodL]),
      probOddIcc_compl (by omega : 1 ≤ X) GoodL]
  linarith only [hnot_sub, hW_lt, hE_le]

end LowerLIL


/-!
## §4. Master Two-Sided Collatz LIL Headlines (`oddIcc X`, `Icc 1 X`, & `HasNatDensityOne` on ALL `ℕ`)

Combining §2 (`collatz_syracuse_lil_upper_odd_Icc`) and §3 (`collatz_syracuse_lil_lower_odd_Icc`),
we establish the complete unconditional two-sided Collatz Law of the Iterated Logarithm across
EVERY horizon `0 < c < 1 / log(4/3) ≈ 3.476` (`4.82×` past Terras's barrier):
1. `collatz_syracuse_lil_two_sided_odd_Icc` (arbitrary window `[m₀(X), ⌊c log X⌋₊]` on `oddIcc X`),
2. `collatz_syracuse_lil_two_sided_odd_Icc_selfWindow` (canonical `N`-window `[⌊(log N)^(1/4)⌋₊, ⌊c log N⌋₊]` on `oddIcc X`),
3. `collatz_syracuse_lil_natDensityOne` (canonical `HasNatDensityOne` on ALL `ℕ`),
4. `collatz_syracuse_lil_two_sided_Icc` (`probIcc X → 1` on ALL `[1, X]`), and
5. `collatz_syracuse_lil_oscillation_natDensityOne` (unnormalized raw-Collatz oscillation & envelope in `HasNatDensityOne` on ALL `ℕ`).
-/

section TwoSidedLILHeadlines

/-- Algebraic sandwich: if `syrLILAbsMax ≤ 1 + ε`, `1 - ε ≤ syrLILMax`, and `1 - ε ≤ -syrLILMin`
on a nonempty window `[m₀, m₁]`, then ALL THREE normalized extrema lie within `ε` of `1`. -/
private theorem lil_two_sided_of_upper_lower {m₀ m₁ n : ℕ} {ε : ℝ} (hle : m₀ ≤ m₁)
    (hup : syrLILAbsMax m₀ m₁ n ≤ 1 + ε) (hlo_max : 1 - ε ≤ syrLILMax m₀ m₁ n)
    (hlo_min : 1 - ε ≤ -syrLILMin m₀ m₁ n) :
    |syrLILMax m₀ m₁ n - 1| ≤ ε ∧
    |-syrLILMin m₀ m₁ n - 1| ≤ ε ∧
    |syrLILAbsMax m₀ m₁ n - 1| ≤ ε := by
  have hmax_le_abs : syrLILMax m₀ m₁ n ≤ syrLILAbsMax m₀ m₁ n := by
    unfold syrLILMax syrLILAbsMax; simp only [hle, ↓reduceDIte]
    refine Finset.sup'_le _ _ fun j hj =>
      le_trans (le_abs_self (syrLILRatio j n)) (Finset.le_sup' (fun k => |syrLILRatio k n|) hj)
  have hnegmin_le_abs : -syrLILMin m₀ m₁ n ≤ syrLILAbsMax m₀ m₁ n := by
    unfold syrLILMin syrLILAbsMax; simp only [hle, ↓reduceDIte]
    have hinf_ge : -(Finset.Icc m₀ m₁).sup' ⟨m₀, Finset.mem_Icc.mpr ⟨le_rfl, hle⟩⟩ (fun k => |syrLILRatio k n|) ≤
        (Finset.Icc m₀ m₁).inf' ⟨m₀, Finset.mem_Icc.mpr ⟨le_rfl, hle⟩⟩ (fun k => syrLILRatio k n) := by
      refine Finset.le_inf' _ _ fun j hj => ?_
      have h1 : -syrLILRatio j n ≤ |syrLILRatio j n| := neg_le_abs _
      have h2 : |syrLILRatio j n| ≤
          (Finset.Icc m₀ m₁).sup' ⟨m₀, Finset.mem_Icc.mpr ⟨le_rfl, hle⟩⟩ (fun k => |syrLILRatio k n|) :=
        Finset.le_sup' (fun k => |syrLILRatio k n|) hj
      linarith only [h1, h2]
    linarith only [hinf_ge]
  refine ⟨abs_sub_le_iff.mpr ⟨by linarith only [hmax_le_abs, hup], by linarith only [hlo_max]⟩,
          abs_sub_le_iff.mpr ⟨by linarith only [hnegmin_le_abs, hup], by linarith only [hlo_min]⟩,
          abs_sub_le_iff.mpr ⟨by linarith only [hup], by linarith only [hlo_max, hmax_le_abs]⟩⟩

/-- Sub-interval monotonicity of `syrLILMax`, `syrLILMin`, and `syrLILAbsMax`. -/
private theorem syrLIL_window_mono {a_out a_in b_in b_out n : ℕ}
    (ha : a_out ≤ a_in) (hb : b_in ≤ b_out) (hin : a_in ≤ b_in) :
    syrLILAbsMax a_in b_in n ≤ syrLILAbsMax a_out b_out n ∧
    syrLILMax a_in b_in n ≤ syrLILMax a_out b_out n ∧
    -syrLILMin a_in b_in n ≤ -syrLILMin a_out b_out n := by
  have hout : a_out ≤ b_out := le_trans ha (le_trans hin hb)
  have hsub : Finset.Icc a_in b_in ⊆ Finset.Icc a_out b_out :=
    Finset.Icc_subset_Icc ha hb
  refine ⟨?_, ?_, ?_⟩
  · unfold syrLILAbsMax; simp only [hin, hout, ↓reduceDIte]
    exact Finset.sup'_le _ _ fun j hj => Finset.le_sup' (fun k => |syrLILRatio k n|) (hsub hj)
  · unfold syrLILMax; simp only [hin, hout, ↓reduceDIte]
    exact Finset.sup'_le _ _ fun j hj => Finset.le_sup' (fun k => syrLILRatio k n) (hsub hj)
  · unfold syrLILMin; simp only [hin, hout, ↓reduceDIte]
    have hinf : (Finset.Icc a_out b_out).inf' ⟨a_out, Finset.mem_Icc.mpr ⟨le_rfl, hout⟩⟩ (fun k => syrLILRatio k n) ≤
        (Finset.Icc a_in b_in).inf' ⟨a_in, Finset.mem_Icc.mpr ⟨le_rfl, hin⟩⟩ (fun k => syrLILRatio k n) :=
      Finset.le_inf' _ _ fun j hj => Finset.inf'_le (fun k => syrLILRatio k n) (hsub hj)
    linarith only [hinf]

/-- **Theorem 4.1 (`collatz_syracuse_lil_two_sided_odd_Icc`) — Unconditional Two-Sided Collatz LIL
on `oddIcc X` (`4.82×` Past Terras)**:
for EVERY `0 < c < 1 / log(4/3)`, EVERY `m₀ : ℕ → ℕ` with `m₀(X) → ∞` and eventually
`m₀(X) ≤ (log X)^(1/2)`, and EVERY `ε > 0`, ALL THREE normalized LIL extrema converge in
probability to `1` on `oddIcc X`! -/
theorem collatz_syracuse_lil_two_sided_odd_Icc {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {m₀ : ℕ → ℕ} (hm₀ : Filter.Tendsto m₀ Filter.atTop Filter.atTop)
    (hm₀_ub : ∀ᶠ X : ℕ in Filter.atTop, (m₀ X : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 / 2 : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun X : ℕ =>
      probOddIcc X (fun N =>
        |syrLILMax (m₀ X) ⌊c * Real.log (X : ℝ)⌋₊ N - 1| ≤ ε ∧
        |-syrLILMin (m₀ X) ⌊c * Real.log (X : ℝ)⌋₊ N - 1| ≤ ε ∧
        |syrLILAbsMax (m₀ X) ⌊c * Real.log (X : ℝ)⌋₊ N - 1| ≤ ε))
      Filter.atTop (nhds 1) := by
  have hup := collatz_syracuse_lil_upper_odd_Icc hc0 hc1 hm₀ hε
  have hlo := collatz_syracuse_lil_lower_odd_Icc hc0 hc1 hm₀ hm₀_ub hε
  rw [Metric.tendsto_atTop] at hup hlo ⊢
  intro γ hγ
  obtain ⟨X_u, hXu⟩ := hup (γ / 2) (by positivity)
  obtain ⟨X_l, hXl⟩ := hlo (γ / 2) (by positivity)
  obtain ⟨X_ub, hXub⟩ := Filter.eventually_atTop.mp hm₀_ub
  set L_req : ℝ := max 4 (max (4 / c + 4) (4 / c ^ 2 + 4))
  set X₀ : ℕ := max (max X_u X_l) (max X_ub (⌈Real.exp L_req⌉₊ + 2))
  refine ⟨X₀, fun X hX => ?_⟩
  have hX1 : 1 ≤ X := by omega
  have hL_ge : L_req ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp L_req ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈Real.exp L_req⌉₊ ≤ X by omega))
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hL_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4)
    (le_trans (le_max_left _ _) hL_ge)
  have hm0_le_m1 : m₀ X ≤ ⌊c * Real.log (X : ℝ)⌋₊ := by
    have hub := hXub X (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX))
    have hL1 : 4 / c ≤ Real.log (X : ℝ) := by
      have hle : 4 / c + 4 ≤ L_req := le_trans (le_max_left _ _) (le_max_right _ _)
      linarith only [hle, hL_ge]
    have hL2 : 4 / c ^ 2 ≤ Real.log (X : ℝ) := by
      have hle : 4 / c ^ 2 + 4 ≤ L_req := le_trans (le_max_right _ _) (le_max_right _ _)
      linarith only [hle, hL_ge]
    have h4c : 4 ≤ c * Real.log (X : ℝ) := by linarith only [(div_le_iff₀ hc0).mp hL1]
    have h4c2 : 4 ≤ c ^ 2 * Real.log (X : ℝ) := by linarith only [(div_le_iff₀ (sq_pos_of_pos hc0)).mp hL2]
    have hsq : ((Real.log (X : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 ≤ (c * Real.log (X : ℝ) / 2) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
      have hmul := mul_le_mul_of_nonneg_right h4c2 hL_pos.le
      linarith only [hmul, show (c * Real.log (X : ℝ) / 2) ^ 2 = c ^ 2 * Real.log (X : ℝ) * Real.log (X : ℝ) / 4 by ring]
    have hhalf : (Real.log (X : ℝ)) ^ (1 / 2 : ℝ) ≤ c * Real.log (X : ℝ) / 2 := by
      have hnn1 : 0 ≤ (Real.log (X : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hL_pos.le _
      have hnn2 : 0 ≤ c * Real.log (X : ℝ) / 2 := by positivity
      nlinarith only [hsq, hnn1, hnn2]
    have hfl := Nat.lt_floor_add_one (c * Real.log (X : ℝ))
    have hleR : (m₀ X : ℝ) ≤ (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) := by linarith only [hub, hhalf, h4c, hfl]
    exact_mod_cast hleR
  set m₁ : ℕ := ⌊c * Real.log (X : ℝ)⌋₊
  set P_all : ℕ → Prop := fun N =>
    |syrLILMax (m₀ X) m₁ N - 1| ≤ ε ∧ |-syrLILMin (m₀ X) m₁ N - 1| ≤ ε ∧ |syrLILAbsMax (m₀ X) m₁ N - 1| ≤ ε
  set P_up : ℕ → Prop := fun N => syrLILAbsMax (m₀ X) m₁ N ≤ 1 + ε
  set P_lo : ℕ → Prop := fun N => 1 - ε ≤ syrLILMax (m₀ X) m₁ N ∧ 1 - ε ≤ -syrLILMin (m₀ X) m₁ N
  have hsub : probOddIcc X (fun N => ¬ P_all N) ≤
      probOddIcc X (fun N => ¬ P_up N) + probOddIcc X (fun N => ¬ P_lo N) := by
    refine le_trans (probOddIcc_mono X fun N _ hnot => ?_) (probOddIcc_or_le X _ _)
    by_contra hboth; push Not at hboth
    exact hnot (lil_two_sided_of_upper_lower hm0_le_m1 hboth.1 hboth.2.1 hboth.2.2)
  have hu_lt : probOddIcc X (fun N => ¬ P_up N) < γ / 2 := by
    have h := hXu X (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX))
    rwa [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith only [probOddIcc_le_one X P_up]),
         probOddIcc_compl hX1 P_up] at h
  have hl_lt : probOddIcc X (fun N => ¬ P_lo N) < γ / 2 := by
    have h := hXl X (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX))
    rwa [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith only [probOddIcc_le_one X P_lo]),
         probOddIcc_compl hX1 P_lo] at h
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith only [probOddIcc_le_one X P_all]),
      probOddIcc_compl hX1 P_all]
  linarith only [hsub, hu_lt, hl_lt]

/-- Helper: `⌊(α * Real.log X) ^ (1 / 4 : ℝ)⌋₊ + d → ∞` as `X → ∞` for any `α > 0`. -/
private theorem tendsto_floor_log_rpow_quarter_add {α : ℝ} (hα : 0 < α) (d : ℕ) :
    Filter.Tendsto (fun X : ℕ => ⌊(α * Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ + d)
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  set X₀ : ℕ := ⌈Real.exp ((M : ℝ) ^ 4 / α + 1)⌉₊ + 2
  refine ⟨X₀, fun X hX => ?_⟩
  have hL : (M : ℝ) ^ 4 / α ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp ((M : ℝ) ^ 4 / α + 1) ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈Real.exp ((M : ℝ) ^ 4 / α + 1)⌉₊ ≤ X by omega))
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2; linarith only [h2]
  have hmul : (M : ℝ) ^ 4 ≤ α * Real.log (X : ℝ) := by linarith only [(div_le_iff₀ hα).mp hL]
  have hpow : (M : ℝ) ≤ (α * Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hmul (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg M),
         show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h
  have hfl : M ≤ ⌊(α * Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ :=
    (Nat.le_floor_iff (Real.rpow_nonneg (by linarith only [hmul, show (0 : ℝ) ≤ (M : ℝ) ^ 4 by positivity]) _)).mpr hpow
  omega

/-- Helper: eventually `(⌊(Real.log X) ^ (1 / 4 : ℝ)⌋₊ + d : ℝ) ≤ (Real.log X) ^ (1 / 2 : ℝ)`. -/
private theorem eventually_floor_log_quarter_add_le_half (d : ℕ) :
    ∀ᶠ X : ℕ in Filter.atTop,
      ((⌊(Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ + d : ℕ) : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 / 2 : ℝ) := by
  rw [Filter.eventually_atTop]
  set L₀ : ℝ := ((d : ℝ) + 2) ^ 4
  refine ⟨⌈Real.exp L₀⌉₊ + 2, fun X hX => ?_⟩
  have hL_ge : L₀ ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp L₀ ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈Real.exp L₀⌉₊ ≤ X by omega))
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hL_ge1 : 1 ≤ Real.log (X : ℝ) := by
    have : (1 : ℝ) ≤ L₀ := by
      dsimp only [L₀]; have h2 : (2 : ℝ) ≤ (d : ℝ) + 2 := by linarith only [Nat.cast_nonneg (α := ℝ) d]
      have hpow : (2 : ℝ) ^ 4 ≤ ((d : ℝ) + 2) ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
      linarith only [hpow]
    linarith only [this, hL_ge]
  have hL_pos : 0 < Real.log (X : ℝ) := by linarith only [hL_ge1]
  have hq_ge : (d : ℝ) + 2 ≤ (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hL_ge (by norm_num : (0 : ℝ) ≤ 1 / 4)
    dsimp only [L₀] at h
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
         show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h
  have hfl : (⌊(Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hL_pos.le _)
  have hsq : ((Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) ^ 2 = (Real.log (X : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; congr 1; norm_num
  have h2q : 2 * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) ≤ ((Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) ^ 2 := by
    have h2 : (2 : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by linarith only [hq_ge, Nat.cast_nonneg (α := ℝ) d]
    nlinarith only [h2]
  push_cast
  linarith only [hfl, hq_ge, h2q, hsq]

/-- Shifted self-window two-sided LIL on `oddIcc X`: for EVERY `0 < c < 1 / log(4/3)`,
EVERY shift `d : ℕ`, and EVERY `ε > 0`, the `N`-dependent window `[⌊(log N)^(1/4)⌋₊ + d, ⌊c log N⌋₊]`
satisfies the full two-sided LIL with probability `→ 1` on `oddIcc X`! -/
private theorem collatz_syracuse_lil_two_sided_odd_Icc_shifted {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1 / Real.log (4 / 3 : ℝ)) (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun X : ℕ =>
      probOddIcc X (fun N =>
        |syrLILMax (⌊(Real.log (N : ℝ)) ^ (1 / 4 : ℝ)⌋₊ + d) ⌊c * Real.log (N : ℝ)⌋₊ N - 1| ≤ ε ∧
        |-syrLILMin (⌊(Real.log (N : ℝ)) ^ (1 / 4 : ℝ)⌋₊ + d) ⌊c * Real.log (N : ℝ)⌋₊ N - 1| ≤ ε ∧
        |syrLILAbsMax (⌊(Real.log (N : ℝ)) ^ (1 / 4 : ℝ)⌋₊ + d) ⌊c * Real.log (N : ℝ)⌋₊ N - 1| ≤ ε))
      Filter.atTop (nhds 1) := by
  let m_out : ℕ → ℕ := fun X => ⌊((1 / 2 : ℝ) * Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ + d
  let m_in : ℕ → ℕ := fun X => ⌊(Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ + d
  have hm_out : Filter.Tendsto m_out Filter.atTop Filter.atTop :=
    tendsto_floor_log_rpow_quarter_add (by norm_num) d
  have hm_in : Filter.Tendsto m_in Filter.atTop Filter.atTop := by
    have h := tendsto_floor_log_rpow_quarter_add zero_lt_one d
    simpa only [one_mul] using h
  have hm_in_ub : ∀ᶠ X : ℕ in Filter.atTop, (m_in X : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 / 2 : ℝ) :=
    eventually_floor_log_quarter_add_le_half d
  have hup := collatz_syracuse_lil_upper_odd_Icc hc0 hc1 hm_out hε
  have hlo := collatz_syracuse_lil_lower_odd_Icc (c := c / 2) (by positivity) (by linarith only [hc0, hc1]) hm_in hm_in_ub hε
  rw [Metric.tendsto_atTop] at hup hlo ⊢
  intro γ hγ
  obtain ⟨X_u, hXu⟩ := hup (γ / 4) (by positivity)
  obtain ⟨X_l, hXl⟩ := hlo (γ / 4) (by positivity)
  obtain ⟨X_ub, hXub⟩ := Filter.eventually_atTop.mp hm_in_ub
  set M_cut : ℕ := ⌈8 / γ⌉₊ + 4
  have hMcut_pos : (0 : ℝ) < (M_cut : ℝ) := Nat.cast_pos.mpr (by omega)
  set L_req : ℝ := max (2 * Real.log (M_cut : ℝ) + 4) (max (8 / c + 4) (16 / c ^ 2 + 4))
  set X₀ : ℕ := max (max X_u X_l) (max X_ub (max (4 * M_cut) (⌈Real.exp L_req⌉₊ + 2)))
  refine ⟨X₀, fun X hX => ?_⟩
  have hX1 : 1 ≤ X := by omega
  have hX_cut : 4 * M_cut ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX))
  have hL_ge : L_req ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp L_req ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈Real.exp L_req⌉₊ ≤ X by omega))
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hL_ge4 : 4 ≤ Real.log (X : ℝ) := by
    have h1 : 2 * Real.log (M_cut : ℝ) + 4 ≤ L_req := le_max_left _ _
    have h2 : 0 ≤ Real.log (M_cut : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M_cut by omega))
    linarith only [h1, h2, hL_ge]
  have hL_pos : 0 < Real.log (X : ℝ) := by linarith only [hL_ge4]
  have hmin_le_mid : m_in X ≤ ⌊(c / 2) * Real.log (X : ℝ)⌋₊ := by
    have hub := hXub X (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX))
    have hL1 : 8 / c ≤ Real.log (X : ℝ) := by
      have hle : 8 / c + 4 ≤ L_req := le_trans (le_max_left _ _) (le_max_right _ _)
      linarith only [hle, hL_ge]
    have hL2 : 16 / c ^ 2 ≤ Real.log (X : ℝ) := by
      have hle : 16 / c ^ 2 + 4 ≤ L_req := le_trans (le_max_right _ _) (le_max_right _ _)
      linarith only [hle, hL_ge]
    have h4c : 4 ≤ (c / 2) * Real.log (X : ℝ) := by linarith only [(div_le_iff₀ hc0).mp hL1]
    have h4c2 : 16 ≤ c ^ 2 * Real.log (X : ℝ) := by linarith only [(div_le_iff₀ (sq_pos_of_pos hc0)).mp hL2]
    have hsq : ((Real.log (X : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 ≤ ((c / 2) * Real.log (X : ℝ) / 2) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
      have hmul := mul_le_mul_of_nonneg_right h4c2 hL_pos.le
      linarith only [hmul, show ((c / 2) * Real.log (X : ℝ) / 2) ^ 2 = c ^ 2 * Real.log (X : ℝ) * Real.log (X : ℝ) / 16 by ring]
    have hhalf : (Real.log (X : ℝ)) ^ (1 / 2 : ℝ) ≤ (c / 2) * Real.log (X : ℝ) / 2 := by
      have hnn1 : 0 ≤ (Real.log (X : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hL_pos.le _
      have hnn2 : 0 ≤ (c / 2) * Real.log (X : ℝ) / 2 := by positivity
      nlinarith only [hsq, hnn1, hnn2]
    have hfl := Nat.lt_floor_add_one ((c / 2) * Real.log (X : ℝ))
    have hleR : (m_in X : ℝ) ≤ (⌊(c / 2) * Real.log (X : ℝ)⌋₊ : ℝ) := by linarith only [hub, hhalf, h4c, hfl]
    exact_mod_cast hleR
  set P_self : ℕ → Prop := fun N =>
    |syrLILMax (⌊(Real.log (N : ℝ)) ^ (1 / 4 : ℝ)⌋₊ + d) ⌊c * Real.log (N : ℝ)⌋₊ N - 1| ≤ ε ∧
    |-syrLILMin (⌊(Real.log (N : ℝ)) ^ (1 / 4 : ℝ)⌋₊ + d) ⌊c * Real.log (N : ℝ)⌋₊ N - 1| ≤ ε ∧
    |syrLILAbsMax (⌊(Real.log (N : ℝ)) ^ (1 / 4 : ℝ)⌋₊ + d) ⌊c * Real.log (N : ℝ)⌋₊ N - 1| ≤ ε
  set P_up : ℕ → Prop := fun N => syrLILAbsMax (m_out X) ⌊c * Real.log (X : ℝ)⌋₊ N ≤ 1 + ε
  set P_lo : ℕ → Prop := fun N =>
    1 - ε ≤ syrLILMax (m_in X) ⌊(c / 2) * Real.log (X : ℝ)⌋₊ N ∧
    1 - ε ≤ -syrLILMin (m_in X) ⌊(c / 2) * Real.log (X : ℝ)⌋₊ N
  set Small : ℕ → Prop := fun N => N ≤ X / M_cut
  have hsub : probOddIcc X (fun N => ¬ P_self N) ≤
      probOddIcc X Small + (probOddIcc X (fun N => ¬ P_up N) + probOddIcc X (fun N => ¬ P_lo N)) := by
    refine le_trans (probOddIcc_mono X fun N hN hnot => ?_) (le_trans (probOddIcc_or_le X _ _) (add_le_add le_rfl (probOddIcc_or_le X _ _)))
    by_cases hsm : Small N
    · exact Or.inl hsm
    · right; dsimp only [Small] at hsm; push Not at hsm
      by_contra hboth; push Not at hboth
      apply hnot
      have hN1 : 1 ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hN).1).1
      have hNX : N ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hN).1).2
      have hN_ge_div : (X : ℝ) / (M_cut : ℝ) ≤ (N : ℝ) := by
        have hlt : X < (X / M_cut + 1) * M_cut := by
          have := Nat.lt_div_mul_add (a := X) (b := M_cut) (by omega)
          linarith only [this, show (X / M_cut + 1) * M_cut = X / M_cut * M_cut + M_cut by ring]
        have hle : X / M_cut + 1 ≤ N := by omega
        have hmul : X ≤ N * M_cut := le_trans (le_of_lt hlt) (Nat.mul_le_mul_right M_cut hle)
        rw [div_le_iff₀ hMcut_pos]; exact_mod_cast hmul
      have hlogN_lb : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log (N : ℝ) := by
        have h1 := Real.log_le_log (by positivity) hN_ge_div
        rw [Real.log_div (Nat.cast_ne_zero.mpr (by omega)) hMcut_pos.ne'] at h1
        have h2 : 2 * Real.log (M_cut : ℝ) ≤ Real.log (X : ℝ) := by
          have hle : 2 * Real.log (M_cut : ℝ) + 4 ≤ L_req := le_max_left _ _
          linarith only [hle, hL_ge]
        linarith only [h1, h2]
      have hlogN_ub : Real.log (N : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hNX)
      have ha1 : m_out X ≤ ⌊(Real.log (N : ℝ)) ^ (1 / 4 : ℝ)⌋₊ + d :=
        Nat.add_le_add_right (Nat.floor_mono (Real.rpow_le_rpow (by positivity) hlogN_lb (by norm_num))) d
      have ha2 : ⌊(Real.log (N : ℝ)) ^ (1 / 4 : ℝ)⌋₊ + d ≤ m_in X :=
        Nat.add_le_add_right (Nat.floor_mono (Real.rpow_le_rpow (by linarith only [hlogN_lb, hL_pos]) hlogN_ub (by norm_num))) d
      have hb1 : ⌊(c / 2) * Real.log (X : ℝ)⌋₊ ≤ ⌊c * Real.log (N : ℝ)⌋₊ :=
        Nat.floor_mono (by nlinarith only [hc0, hlogN_lb])
      have hb2 : ⌊c * Real.log (N : ℝ)⌋₊ ≤ ⌊c * Real.log (X : ℝ)⌋₊ :=
        Nat.floor_mono (mul_le_mul_of_nonneg_left hlogN_ub hc0.le)
      have hnonemp : ⌊(Real.log (N : ℝ)) ^ (1 / 4 : ℝ)⌋₊ + d ≤ ⌊c * Real.log (N : ℝ)⌋₊ :=
        le_trans ha2 (le_trans hmin_le_mid hb1)
      have hmono_out := (syrLIL_window_mono (n := N) ha1 hb2 hnonemp).1
      have hmono_in := syrLIL_window_mono (n := N) ha2 hb1 hmin_le_mid
      exact lil_two_sided_of_upper_lower hnonemp
        (le_trans hmono_out hboth.1)
        (le_trans hboth.2.1 hmono_in.2.1)
        (le_trans hboth.2.2 hmono_in.2.2)
  have hsm_lt : probOddIcc X Small < γ / 2 := by
    unfold probOddIcc
    have hsub_sm : (@Finset.filter ℕ Small (fun a => Classical.propDecidable (Small a)) (oddIcc X)) ⊆
        oddIcc (X / M_cut) := by
      intro N hN
      simp only [Finset.mem_filter, oddIcc, Finset.mem_Icc] at hN ⊢
      exact ⟨⟨hN.1.1.1, hN.2⟩, hN.1.2⟩
    have hcard_le : ((@Finset.filter ℕ Small (fun a => Classical.propDecidable (Small a)) (oddIcc X)).card : ℝ) ≤
        ((oddIcc (X / M_cut)).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub_sm)
    have hden_pos : (0 : ℝ) < ((oddIcc X).card : ℝ) := by rw [oddIcc_card_eq]; exact Nat.cast_pos.mpr (by omega)
    have hnum_le : ((oddIcc (X / M_cut)).card : ℝ) ≤ (X : ℝ) / (M_cut : ℝ) + 1 := by
      rw [oddIcc_card_eq]
      have h1 : (((X / M_cut + 1) / 2 : ℕ) : ℝ) ≤ ((X / M_cut : ℕ) : ℝ) + 1 := by
        exact_mod_cast Nat.div_le_self (X / M_cut + 1) 2
      have h2 : ((X / M_cut : ℕ) : ℝ) ≤ (X : ℝ) / (M_cut : ℝ) := by
        rw [le_div_iff₀ hMcut_pos]; exact_mod_cast Nat.div_mul_le_self X M_cut
      linarith only [h1, h2]
    have hden_ge : (X : ℝ) / 2 ≤ ((oddIcc X).card : ℝ) := by
      rw [oddIcc_card_eq]
      have hnat : X ≤ 2 * ((X + 1) / 2) := by omega
      have hR : (X : ℝ) ≤ 2 * (((X + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith only [hR]
    have h1_le_XM : (1 : ℝ) ≤ (X : ℝ) / (M_cut : ℝ) := by
      rw [one_le_div hMcut_pos]; exact_mod_cast (show M_cut ≤ X by omega)
    have hnum2 : ((oddIcc (X / M_cut)).card : ℝ) ≤ 2 * ((X : ℝ) / (M_cut : ℝ)) := by
      linarith only [hnum_le, h1_le_XM]
    have hdiv_le : ((oddIcc (X / M_cut)).card : ℝ) / ((oddIcc X).card : ℝ) ≤ 4 / (M_cut : ℝ) := by
      rw [div_le_div_iff₀ hden_pos hMcut_pos]
      have hm1 := mul_le_mul_of_nonneg_right hnum2 hMcut_pos.le
      rw [mul_assoc, div_mul_cancel₀ _ hMcut_pos.ne'] at hm1
      linarith only [hm1, hden_ge]
    have h4M_lt : 4 / (M_cut : ℝ) < γ / 2 := by
      have h8 : 8 / γ < (M_cut : ℝ) := by
        have h1 : 8 / γ ≤ (⌈8 / γ⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈8 / γ⌉₊ : ℝ) + 4 = (M_cut : ℝ) := by dsimp only [M_cut]; push_cast; ring
        linarith only [h1, h2]
      rw [div_lt_div_iff₀ hMcut_pos (by norm_num)]
      have := (div_lt_iff₀ hγ).mp h8; linarith only [this]
    exact lt_of_le_of_lt (le_trans (div_le_div_of_nonneg_right hcard_le hden_pos.le) hdiv_le) h4M_lt
  have hu_lt : probOddIcc X (fun N => ¬ P_up N) < γ / 4 := by
    have h := hXu X (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX))
    rwa [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith only [probOddIcc_le_one X P_up]),
         probOddIcc_compl hX1 P_up] at h
  have hl_lt : probOddIcc X (fun N => ¬ P_lo N) < γ / 4 := by
    have h := hXl X (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX))
    rwa [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith only [probOddIcc_le_one X P_lo]),
         probOddIcc_compl hX1 P_lo] at h
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith only [probOddIcc_le_one X P_self]),
      probOddIcc_compl hX1 P_self]
  linarith only [hsub, hsm_lt, hu_lt, hl_lt]

/-- **Theorem 4.2 (`collatz_syracuse_lil_two_sided_odd_Icc_selfWindow`) — Canonical `N`-Dependent
Window Two-Sided Collatz LIL on `oddIcc X` (`4.82×` Past Terras)**:
for EVERY `0 < c < 1 / log(4/3)` and EVERY `ε > 0`, ALL THREE normalized LIL extrema on the
canonical `N`-window `[⌊(log N)^(1/4)⌋₊, ⌊c log N⌋₊]` converge in probability to `1` on `oddIcc X`! -/
theorem collatz_syracuse_lil_two_sided_odd_Icc_selfWindow {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1 / Real.log (4 / 3 : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun X : ℕ =>
      probOddIcc X (fun N =>
        |syrLILMax ⌊(Real.log (N : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (N : ℝ)⌋₊ N - 1| ≤ ε ∧
        |-syrLILMin ⌊(Real.log (N : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (N : ℝ)⌋₊ N - 1| ≤ ε ∧
        |syrLILAbsMax ⌊(Real.log (N : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (N : ℝ)⌋₊ N - 1| ≤ ε))
      Filter.atTop (nhds 1) := by
  simpa only [Nat.add_zero] using collatz_syracuse_lil_two_sided_odd_Icc_shifted hc0 hc1 0 hε

/-- **Theorem 4.3 (`collatz_syracuse_lil_natDensityOne`) — Unconditional Two-Sided Collatz Law
of the Iterated Logarithm in Natural Density `1` on ALL `ℕ` (`4.82×` Past Terras)**:
for EVERY `0 < c < 1 / log(4/3)` and EVERY `ε > 0`, the set of ALL natural numbers `n : ℕ`
satisfying
  `|syrLILMax ⌊(log n)^(1/4)⌋₊ ⌊c log n⌋₊ n - 1| ≤ ε ∧`
  `|-syrLILMin ⌊(log n)^(1/4)⌋₊ ⌊c log n⌋₊ n - 1| ≤ ε ∧`
  `|syrLILAbsMax ⌊(log n)^(1/4)⌋₊ ⌊c log n⌋₊ n - 1| ≤ ε`
has natural density `1` (`HasNatDensityOne`)! -/
theorem collatz_syracuse_lil_natDensityOne {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    HasNatDensityOne (fun n : ℕ =>
      |syrLILMax ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊ n - 1| ≤ ε ∧
      |-syrLILMin ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊ n - 1| ≤ ε ∧
      |syrLILAbsMax ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊ n - 1| ≤ ε) := by
  set P : ℕ → Prop := fun n =>
    |syrLILMax ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊ n - 1| ≤ ε ∧
    |-syrLILMin ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊ n - 1| ≤ ε ∧
    |syrLILAbsMax ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊ n - 1| ≤ ε
  set c_hi : ℝ := (c + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hchi0 : 0 < c_hi := by dsimp only [c_hi]; have := div_pos one_pos log_four_thirds_pos_lil; linarith only [hc0, this]
  have hchi1 : c_hi < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c_hi]; linarith only [hc1]
  have hc_lt_hi : c < c_hi := by dsimp only [c_hi]; linarith only [hc1]
  have hodd0 := collatz_syracuse_lil_two_sided_odd_Icc_shifted hchi0 hchi1 0 (show 0 < ε / 2 by positivity)
  have hodd1 := collatz_syracuse_lil_two_sided_odd_Icc_shifted hc0 hc1 1 (show 0 < ε / 2 by positivity)
  intro M hM
  set K₂ : ℕ := 2 * M + 1
  have h2K₂ : 2 * M ≤ 2 ^ K₂ := by have hlt : K₂ < 2 ^ K₂ := Nat.lt_two_pow_self; omega
  set δ : ℝ := 1 / (8 * (M : ℝ))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨Y₀, hY₀⟩ := Metric.tendsto_atTop.mp hodd0 δ hδ_pos
  obtain ⟨Y₁, hY₁⟩ := Metric.tendsto_atTop.mp hodd1 δ hδ_pos
  -- Threshold `m_thr` for odd `m` on fixed `2^v`-shells (`v < K₂`):
  -- (1) `j_req ≤ ⌊(log m)^(1/4)⌋₊` so `(K₂ * log 2) / syrLILScale j ≤ ε / 2` for ALL `j ≥ ⌊(log m)^(1/4)⌋₊`,
  -- (2) `c * (log m + K₂ * log 2) ≤ c_hi * log m`,
  -- (3) `(log m + K₂ * log 2) ≤ ((log m)^(1/4) + 1)^4` so `⌊(log(2^v * m))^(1/4)⌋₊ ≤ ⌊(log m)^(1/4)⌋₊ + 1`,
  -- (4) `⌊(log m)^(1/4)⌋₊ + 1 ≤ ⌊c * log m⌋₊`.
  have hll16_pos : 0 < Real.log (Real.log (16 : ℝ)) := log_log_pos_of_ge_sixteen le_rfl
  set j_req : ℕ := max 16 (⌈(2 * (K₂ : ℝ) / ε) ^ 2 / (4 * Real.log (Real.log (16 : ℝ)))⌉₊ + 1)
  set L_thr : ℝ := max (max ((j_req : ℝ) ^ 4 + 16) (c * (K₂ : ℝ) * Real.log 2 / (c_hi - c) + 4))
    (max (((K₂ : ℝ) * Real.log 2) ^ 4 + 16) (max (8 / c + 4) (16 / c ^ 2 + 16)))
  set m_thr : ℕ := max 16 (⌈Real.exp L_thr⌉₊ + 2)
  set X₀ : ℕ := max (2 ^ K₂ * max (max Y₀ Y₁) 2) (8 * M * K₂ * (m_thr + 2) + 8 * M)
  refine ⟨X₀, fun X hX => ?_⟩
  -- Decompose `(Icc 1 X).filter (¬ P)` into `v ≥ K₂` (`≤ X / 2^K₂`) and `v < K₂` (odd `m ∈ oddIcc (X / 2^v)`):
  have hsub_tot : (Finset.Icc 1 X).filter (fun n => ¬ P n) ⊆
      ((Finset.Icc 1 X).filter (fun n => K₂ ≤ twoVal n)) ∪
      (Finset.range K₂).biUnion (fun v =>
        ((oddIcc (X / 2 ^ v)).filter (fun m => ¬ P (2 ^ v * m))).image (fun m => 2 ^ v * m)) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn1, hnX⟩, hnotP⟩
    by_cases hv : K₂ ≤ twoVal n
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hnX⟩, hv⟩)
    · push Not at hv
      apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨twoVal n, Finset.mem_range.mpr hv,
        Finset.mem_image.mpr ⟨stripTwos n, ?_, twoVal_mul_stripTwos n⟩⟩
      simp only [Finset.mem_filter, oddIcc, Finset.mem_Icc]
      refine ⟨⟨⟨stripTwos_pos (by omega), ?_⟩, Nat.odd_iff.mpr (stripTwos_mod_two (by omega))⟩, ?_⟩
      · rw [Nat.le_div_iff_mul_le (by positivity), Nat.mul_comm, twoVal_mul_stripTwos n]; exact hnX
      · rwa [twoVal_mul_stripTwos n]
  have htail_card : ((Finset.Icc 1 X).filter (fun n => K₂ ≤ twoVal n)).card ≤ X / 2 ^ K₂ := by
    have hcardIcc : (Finset.Icc 1 (X / 2 ^ K₂)).card = X / 2 ^ K₂ := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    rw [← hcardIcc]
    refine Finset.card_le_card_of_injOn (fun n => n / 2 ^ K₂) ?_ ?_
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      have hdvd : 2 ^ K₂ ∣ n := by
        rw [← twoVal_mul_stripTwos n]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hn.2) _
      rcases hdvd with ⟨q, hq⟩
      have hq_pos : 1 ≤ q := by
        by_contra h0; have hq0 : q = 0 := by omega
        rw [hq0, mul_zero] at hq; omega
      have hdiv : n / 2 ^ K₂ = q := by rw [hq, Nat.mul_div_cancel_left _ (by positivity)]
      rw [hdiv]; exact ⟨hq_pos, by rw [Nat.le_div_iff_mul_le (by positivity), mul_comm, ← hq]; exact hn.1.2⟩
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
      have hd1 : 2 ^ K₂ ∣ n₁ := by rw [← twoVal_mul_stripTwos n₁]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hn₁.2) _
      have hd2 : 2 ^ K₂ ∣ n₂ := by rw [← twoVal_mul_stripTwos n₂]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hn₂.2) _
      have h1 := Nat.mul_div_cancel' hd1; have h2 := Nat.mul_div_cancel' hd2
      dsimp only at heq; rw [← h1, ← h2, heq]
  -- Bound each shell `v < K₂`:
  have hshell_card : ∀ v ∈ Finset.range K₂,
      (((oddIcc (X / 2 ^ v)).filter (fun m => ¬ P (2 ^ v * m))).card : ℝ) ≤
        (m_thr : ℝ) + (2 * δ) * ((oddIcc (X / 2 ^ v)).card : ℝ) := by
    intro v hv
    have hvlt : v < K₂ := Finset.mem_range.mp hv
    set Yv : ℕ := X / 2 ^ v
    have hYv_ge0 : Y₀ ≤ Yv := by
      have h2v : 2 ^ v ≤ 2 ^ K₂ := Nat.pow_le_pow_right (by decide) hvlt.le
      have hmul : 2 ^ v * Y₀ ≤ X := calc
        2 ^ v * Y₀ ≤ 2 ^ K₂ * max (max Y₀ Y₁) 2 := Nat.mul_le_mul h2v (le_trans (le_max_left _ _) (le_max_left _ _))
        _ ≤ X₀ := le_max_left _ _
        _ ≤ X := hX
      exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm]; exact hmul)
    have hYv_ge1 : Y₁ ≤ Yv := by
      have h2v : 2 ^ v ≤ 2 ^ K₂ := Nat.pow_le_pow_right (by decide) hvlt.le
      have hmul : 2 ^ v * Y₁ ≤ X := calc
        2 ^ v * Y₁ ≤ 2 ^ K₂ * max (max Y₀ Y₁) 2 := Nat.mul_le_mul h2v (le_trans (le_max_right _ _) (le_max_left _ _))
        _ ≤ X₀ := le_max_left _ _
        _ ≤ X := hX
      exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm]; exact hmul)
    have hYv_pos : 1 ≤ Yv := by
      have h2v : 2 ^ v ≤ 2 ^ K₂ := Nat.pow_le_pow_right (by decide) hvlt.le
      have hmul : 2 ^ v * 2 ≤ X := calc
        2 ^ v * 2 ≤ 2 ^ K₂ * max (max Y₀ Y₁) 2 := Nat.mul_le_mul h2v (le_max_right _ _)
        _ ≤ X₀ := le_max_left _ _
        _ ≤ X := hX
      have : 2 ≤ Yv := (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm]; exact hmul)
      omega
    set G0 : ℕ → Prop := fun m =>
      |syrLILMax (⌊(Real.log (m : ℝ)) ^ (1 / 4 : ℝ)⌋₊ + 0) ⌊c_hi * Real.log (m : ℝ)⌋₊ m - 1| ≤ ε / 2 ∧
      |-syrLILMin (⌊(Real.log (m : ℝ)) ^ (1 / 4 : ℝ)⌋₊ + 0) ⌊c_hi * Real.log (m : ℝ)⌋₊ m - 1| ≤ ε / 2 ∧
      |syrLILAbsMax (⌊(Real.log (m : ℝ)) ^ (1 / 4 : ℝ)⌋₊ + 0) ⌊c_hi * Real.log (m : ℝ)⌋₊ m - 1| ≤ ε / 2
    set G1 : ℕ → Prop := fun m =>
      |syrLILMax (⌊(Real.log (m : ℝ)) ^ (1 / 4 : ℝ)⌋₊ + 1) ⌊c * Real.log (m : ℝ)⌋₊ m - 1| ≤ ε / 2 ∧
      |-syrLILMin (⌊(Real.log (m : ℝ)) ^ (1 / 4 : ℝ)⌋₊ + 1) ⌊c * Real.log (m : ℝ)⌋₊ m - 1| ≤ ε / 2 ∧
      |syrLILAbsMax (⌊(Real.log (m : ℝ)) ^ (1 / 4 : ℝ)⌋₊ + 1) ⌊c * Real.log (m : ℝ)⌋₊ m - 1| ≤ ε / 2
    -- Deterministic implication: `m ≥ m_thr ∧ G0 m ∧ G1 m ⇒ P (2 ^ v * m)`!
    have hsub_v : (oddIcc Yv).filter (fun m => ¬ P (2 ^ v * m)) ⊆
        Finset.range m_thr ∪
        ((@Finset.filter ℕ (fun m => ¬ G0 m) (fun a => Classical.propDecidable _) (oddIcc Yv)) ∪
         (@Finset.filter ℕ (fun m => ¬ G1 m) (fun a => Classical.propDecidable _) (oddIcc Yv))) := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmI, hnotP⟩
      by_cases hsm : m < m_thr
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr hsm)
      · push Not at hsm
        apply Finset.mem_union_right
        by_contra hboth
        simp only [Finset.mem_union, Finset.mem_filter, not_or] at hboth
        have hG0 : G0 m := by by_contra h0; exact hboth.1 ⟨hmI, h0⟩
        have hG1 : G1 m := by by_contra h1; exact hboth.2 ⟨hmI, h1⟩
        apply hnotP
        have hm_odd : Odd m := (Finset.mem_filter.mp hmI).2
        have hm_mod2 : m % 2 = 1 := Nat.odd_iff.mp hm_odd
        have hst_eq : stripTwos (2 ^ v * m) = m := by
          have hst_pow : ∀ k : ℕ, stripTwos (2 ^ k * m) = m := by
            intro k; induction k with
            | zero => simp [stripTwos_odd_self hm_mod2]
            | succ k ih =>
              have hne : 2 ^ (k + 1) * m ≠ 0 := by
                have hmpos : 0 < m := by omega
                positivity
              have hev : (2 ^ (k + 1) * m) % 2 = 0 := by
                rw [pow_succ, mul_assoc, mul_left_comm]; exact Nat.mul_mod_right 2 _
              rw [stripTwos_even hne hev, show 2 ^ (k + 1) * m / 2 = 2 ^ k * m by
                rw [pow_succ, mul_assoc, mul_left_comm, Nat.mul_div_cancel_left _ (by norm_num)]]
              exact ih
          exact hst_pow v
        have hlogm_ge : L_thr ≤ Real.log (m : ℝ) := by
          have h1 : Real.exp L_thr ≤ (m : ℝ) :=
            le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈Real.exp L_thr⌉₊ ≤ m by omega))
          have h2 := Real.log_le_log (Real.exp_pos _) h1
          rwa [Real.log_exp] at h2
        have hlogm_ge16 : 16 ≤ Real.log (m : ℝ) := by
          have h1 : (j_req : ℝ) ^ 4 + 16 ≤ L_thr := le_trans (le_max_left _ _) (le_max_left _ _)
          linarith only [h1, hlogm_ge, show (0 : ℝ) ≤ (j_req : ℝ) ^ 4 by positivity]
        have hlogm_pos : 0 < Real.log (m : ℝ) := by linarith only [hlogm_ge16]
        have hlog_eq : Real.log ((2 ^ v * m : ℕ) : ℝ) = (v : ℝ) * Real.log 2 + Real.log (m : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
              Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (by omega)), Real.log_pow]
        -- Shift bound: for every `j ≥ j_req`, `|syrLILRatio j (2^v * m) - syrLILRatio j m| ≤ ε / 2`!
        have hratio_shift : ∀ j : ℕ, j_req ≤ j →
            |syrLILRatio j (2 ^ v * m) - syrLILRatio j m| ≤ ε / 2 := by
          intro j hj
          have hj16 : 16 ≤ j := le_trans (le_max_left _ _) hj
          have hs_pos : 0 < syrLILScale j := syrLILScale_pos hj16
          have hdrift_diff : syrDrift j (2 ^ v * m) - syrDrift j m = -((v : ℝ) * Real.log 2) := by
            unfold syrDrift; rw [hst_eq, stripTwos_odd_self hm_mod2, hlog_eq]; ring
          have hdiff_eq : syrLILRatio j (2 ^ v * m) - syrLILRatio j m = -((v : ℝ) * Real.log 2) / syrLILScale j := by
            unfold syrLILRatio; rw [← sub_div, hdrift_diff]
          rw [hdiff_eq, abs_div, abs_neg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg v) log_two_pos_lil.le),
              abs_of_pos hs_pos, syrLILScale_eq_log2_mul_walkLILScale,
              mul_comm (Real.log 2) (walkLILScale j), mul_div_mul_right _ _ log_two_pos_lil.ne']
          have hv_le : (v : ℝ) ≤ (K₂ : ℝ) := Nat.cast_le.mpr hvlt.le
          have hw_ge : 2 * (K₂ : ℝ) / ε ≤ walkLILScale j := by
            unfold walkLILScale
            have hll_ge : Real.log (Real.log (16 : ℝ)) ≤ Real.log (Real.log (j : ℝ)) := by
              have h1 : Real.log (16 : ℝ) ≤ Real.log (j : ℝ) :=
                Real.log_le_log (by norm_num) (by exact_mod_cast hj16)
              exact Real.log_le_log (Real.log_pos (by norm_num)) h1
            have hj_ge_ceil : (2 * (K₂ : ℝ) / ε) ^ 2 / (4 * Real.log (Real.log (16 : ℝ))) ≤ (j : ℝ) := by
              have h1 : ⌈(2 * (K₂ : ℝ) / ε) ^ 2 / (4 * Real.log (Real.log (16 : ℝ)))⌉₊ ≤ j := by
                have : ⌈(2 * (K₂ : ℝ) / ε) ^ 2 / (4 * Real.log (Real.log (16 : ℝ)))⌉₊ + 1 ≤ j_req := le_max_right _ _
                omega
              exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
            have hsq : (2 * (K₂ : ℝ) / ε) ^ 2 ≤ 4 * (j : ℝ) * Real.log (Real.log (j : ℝ)) := by
              have h1 : (2 * (K₂ : ℝ) / ε) ^ 2 ≤ 4 * (j : ℝ) * Real.log (Real.log (16 : ℝ)) := by
                have := (div_le_iff₀ (by positivity : 0 < 4 * Real.log (Real.log (16 : ℝ)))).mp hj_ge_ceil
                linarith only [this]
              have h2 : 4 * (j : ℝ) * Real.log (Real.log (16 : ℝ)) ≤ 4 * (j : ℝ) * Real.log (Real.log (j : ℝ)) :=
                mul_le_mul_of_nonneg_left hll_ge (by positivity)
              linarith only [h1, h2]
            calc 2 * (K₂ : ℝ) / ε = Real.sqrt ((2 * (K₂ : ℝ) / ε) ^ 2) := (Real.sqrt_sq (by positivity)).symm
              _ ≤ Real.sqrt (4 * (j : ℝ) * Real.log (Real.log (j : ℝ))) := Real.sqrt_le_sqrt hsq
          have hw_pos : 0 < walkLILScale j := walkLILScale_pos hj16
          rw [div_le_div_iff₀ hw_pos (by norm_num)]
          have h1 : 2 * (K₂ : ℝ) ≤ ε * walkLILScale j := by
            have := (div_le_iff₀ hε).mp hw_ge; linarith only [this]
          linarith only [hv_le, h1]
        -- Window containments for `n = 2^v * m`:
        set a_m : ℕ := ⌊(Real.log (m : ℝ)) ^ (1 / 4 : ℝ)⌋₊
        set a_n : ℕ := ⌊(Real.log ((2 ^ v * m : ℕ) : ℝ)) ^ (1 / 4 : ℝ)⌋₊
        set b_m : ℕ := ⌊c * Real.log (m : ℝ)⌋₊
        set b_n : ℕ := ⌊c * Real.log ((2 ^ v * m : ℕ) : ℝ)⌋₊
        set b_hi : ℕ := ⌊c_hi * Real.log (m : ℝ)⌋₊
        have hjreq_le_am : j_req ≤ a_m := by
          have h1 : (j_req : ℝ) ^ 4 ≤ Real.log (m : ℝ) := by
            have hle : (j_req : ℝ) ^ 4 + 16 ≤ L_thr := le_trans (le_max_left _ _) (le_max_left _ _)
            linarith only [hle, hlogm_ge]
          have hpow := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg j_req),
              show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
          exact (Nat.le_floor_iff (Real.rpow_nonneg hlogm_pos.le _)).mpr hpow
        have ham_le_an : a_m ≤ a_n :=
          Nat.floor_mono (Real.rpow_le_rpow hlogm_pos.le (by
            rw [hlog_eq]; linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) v) log_two_pos_lil.le]) (by norm_num))
        have han_le_am1 : a_n ≤ a_m + 1 := by
          set qm : ℝ := (Real.log (m : ℝ)) ^ (1 / 4 : ℝ)
          have hqm_pos : 0 < qm := Real.rpow_pos_of_pos hlogm_pos _
          have hqm4 : qm ^ 4 = Real.log (m : ℝ) := by
            dsimp only [qm]; rw [← Real.rpow_natCast, ← Real.rpow_mul hlogm_pos.le]
            norm_num
          have hqm_ge : (K₂ : ℝ) * Real.log 2 ≤ qm := by
            have h1 : ((K₂ : ℝ) * Real.log 2) ^ 4 ≤ Real.log (m : ℝ) := by
              have hle : ((K₂ : ℝ) * Real.log 2) ^ 4 + 16 ≤ L_thr := le_trans (le_max_left _ _) (le_max_right _ _)
              linarith only [hle, hlogm_ge]
            have hpow := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
                show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
            exact hpow
          have hlog_le_p4 : Real.log ((2 ^ v * m : ℕ) : ℝ) ≤ (qm + 1) ^ 4 := by
            rw [hlog_eq]
            have hv_le : (v : ℝ) * Real.log 2 ≤ (K₂ : ℝ) * Real.log 2 :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hvlt.le) log_two_pos_lil.le
            have hexp : (qm + 1) ^ 4 = qm ^ 4 + 4 * qm ^ 3 + 6 * qm ^ 2 + 4 * qm + 1 := by ring
            have hnn3 : 0 ≤ 4 * qm ^ 3 + 6 * qm ^ 2 := by positivity
            linarith only [hv_le, hqm_ge, hqm4, hexp, hnn3, hqm_pos]
          have hpow := Real.rpow_le_rpow (by rw [hlog_eq]; positivity) hlog_le_p4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
          have hfl := Nat.lt_floor_add_one qm
          have hlt : (Real.log ((2 ^ v * m : ℕ) : ℝ)) ^ (1 / 4 : ℝ) < ((a_m + 1 + 1 : ℕ) : ℝ) := by
            rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
            dsimp only [a_m, qm] at hfl ⊢; linarith only [hpow, hfl]
          have hlt_nat : a_n < a_m + 1 + 1 := (Nat.floor_lt (Real.rpow_nonneg (by rw [hlog_eq]; positivity) _)).mpr hlt
          omega
        have hbm_le_bn : b_m ≤ b_n :=
          Nat.floor_mono (mul_le_mul_of_nonneg_left (by
            rw [hlog_eq]; linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) v) log_two_pos_lil.le]) hc0.le)
        have hbn_le_bhi : b_n ≤ b_hi := by
          refine Nat.floor_mono ?_
          rw [hlog_eq]
          have h1 : c * (K₂ : ℝ) * Real.log 2 / (c_hi - c) ≤ Real.log (m : ℝ) := by
            have hle : c * (K₂ : ℝ) * Real.log 2 / (c_hi - c) + 4 ≤ L_thr := le_trans (le_max_right _ _) (le_max_left _ _)
            linarith only [hle, hlogm_ge]
          have h2 : c * (K₂ : ℝ) * Real.log 2 ≤ (c_hi - c) * Real.log (m : ℝ) := by
            linarith only [(div_le_iff₀ (by linarith only [hc_lt_hi])).mp h1]
          have h3 : c * ((v : ℝ) * Real.log 2) ≤ c * (K₂ : ℝ) * Real.log 2 := by
            have hv_le : (v : ℝ) * Real.log 2 ≤ (K₂ : ℝ) * Real.log 2 :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hvlt.le) log_two_pos_lil.le
            have hm := mul_le_mul_of_nonneg_left hv_le hc0.le
            linarith only [hm]
          linarith only [h2, h3]
        have ham1_le_bm : a_m + 1 ≤ b_m := by
          have hL1 : 8 / c ≤ Real.log (m : ℝ) := by
            have hle : 8 / c + 4 ≤ L_thr := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
            linarith only [hle, hlogm_ge]
          have hL2 : 16 / c ^ 2 ≤ Real.log (m : ℝ) := by
            have hle : 16 / c ^ 2 + 16 ≤ L_thr := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
            linarith only [hle, hlogm_ge]
          have h4c : 8 ≤ c * Real.log (m : ℝ) := by linarith only [(div_le_iff₀ hc0).mp hL1]
          have h4c2 : 16 ≤ c ^ 2 * Real.log (m : ℝ) := by linarith only [(div_le_iff₀ (sq_pos_of_pos hc0)).mp hL2]
          have hq_le_h : (Real.log (m : ℝ)) ^ (1 / 4 : ℝ) ≤ (Real.log (m : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogm_ge16]) (by norm_num)
          have hsq : ((Real.log (m : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 ≤ (c * Real.log (m : ℝ) / 4) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hlogm_pos.le, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
            have hmul := mul_le_mul_of_nonneg_right h4c2 hlogm_pos.le
            linarith only [hmul, show (c * Real.log (m : ℝ) / 4) ^ 2 = c ^ 2 * Real.log (m : ℝ) * Real.log (m : ℝ) / 16 by ring]
          have hhalf : (Real.log (m : ℝ)) ^ (1 / 2 : ℝ) ≤ c * Real.log (m : ℝ) / 4 := by
            have hnn1 : 0 ≤ (Real.log (m : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hlogm_pos.le _
            have hnn2 : 0 ≤ c * Real.log (m : ℝ) / 4 := by positivity
            nlinarith only [hsq, hnn1, hnn2]
          have hfl1 : (a_m : ℝ) ≤ (Real.log (m : ℝ)) ^ (1 / 4 : ℝ) := Nat.floor_le (Real.rpow_nonneg hlogm_pos.le _)
          have hfl2 := Nat.lt_floor_add_one (c * Real.log (m : ℝ))
          have hR : ((a_m + 1 : ℕ) : ℝ) ≤ (b_m : ℝ) := by push_cast; linarith only [hfl1, hq_le_h, hhalf, h4c, hfl2]
          exact_mod_cast hR
        have han_le_bn : a_n ≤ b_n := le_trans han_le_am1 (le_trans ham1_le_bm hbm_le_bn)
        -- Transfer upper & lower bounds from `m` to `2^v * m`!
        have hup_n : syrLILAbsMax a_n b_n (2 ^ v * m) ≤ 1 + ε := by
          unfold syrLILAbsMax; simp only [han_le_bn, ↓reduceDIte]
          refine Finset.sup'_le _ _ fun j hj => ?_
          have hj_am : a_m ≤ j := le_trans ham_le_an (Finset.mem_Icc.mp hj).1
          have hj_bhi : j ≤ b_hi := le_trans (Finset.mem_Icc.mp hj).2 hbn_le_bhi
          have hsh := hratio_shift j (le_trans hjreq_le_am hj_am)
          have htri : |syrLILRatio j (2 ^ v * m)| ≤ |syrLILRatio j m| + ε / 2 := by
            have h := abs_add_le (syrLILRatio j m) (syrLILRatio j (2 ^ v * m) - syrLILRatio j m)
            rw [add_sub_cancel] at h; linarith only [h, hsh]
          have hG0_abs : syrLILAbsMax a_m b_hi m ≤ 1 + ε / 2 := by
            have := (abs_le.mp hG0.2.2).2; simp only [Nat.add_zero] at this; linarith only [this]
          have hj_le : |syrLILRatio j m| ≤ syrLILAbsMax a_m b_hi m := by
            unfold syrLILAbsMax
            have hle : a_m ≤ b_hi := le_trans hj_am hj_bhi
            simp only [hle, ↓reduceDIte]
            exact Finset.le_sup' (fun k => |syrLILRatio k m|) (Finset.mem_Icc.mpr ⟨hj_am, hj_bhi⟩)
          linarith only [htri, hj_le, hG0_abs]
        have hlo_max_n : 1 - ε ≤ syrLILMax a_n b_n (2 ^ v * m) := by
          have hG1_max : 1 - ε / 2 ≤ syrLILMax (a_m + 1) b_m m := by
            have := (abs_le.mp hG1.1).1; linarith only [this]
          unfold syrLILMax at hG1_max ⊢; simp only [ham1_le_bm, han_le_bn, ↓reduceDIte] at hG1_max ⊢
          obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup' ⟨a_m + 1, Finset.mem_Icc.mpr ⟨le_rfl, ham1_le_bm⟩⟩
            (fun k => syrLILRatio k m)
          have hj_in : j ∈ Finset.Icc a_n b_n := Finset.mem_Icc.mpr
            ⟨le_trans han_le_am1 (Finset.mem_Icc.mp hj).1, le_trans (Finset.mem_Icc.mp hj).2 hbm_le_bn⟩
          have hsh := (abs_le.mp (hratio_shift j (by have := (Finset.mem_Icc.mp hj).1; omega))).1
          have hle_sup := Finset.le_sup' (fun k => syrLILRatio k (2 ^ v * m)) hj_in
          linarith only [hG1_max, hjeq, hsh, hle_sup]
        have hlo_min_n : 1 - ε ≤ -syrLILMin a_n b_n (2 ^ v * m) := by
          have hG1_min : 1 - ε / 2 ≤ -syrLILMin (a_m + 1) b_m m := by
            have := (abs_le.mp hG1.2.1).1; linarith only [this]
          unfold syrLILMin at hG1_min ⊢; simp only [ham1_le_bm, han_le_bn, ↓reduceDIte] at hG1_min ⊢
          obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_inf' ⟨a_m + 1, Finset.mem_Icc.mpr ⟨le_rfl, ham1_le_bm⟩⟩
            (fun k => syrLILRatio k m)
          have hj_in : j ∈ Finset.Icc a_n b_n := Finset.mem_Icc.mpr
            ⟨le_trans han_le_am1 (Finset.mem_Icc.mp hj).1, le_trans (Finset.mem_Icc.mp hj).2 hbm_le_bn⟩
          have hsh := (abs_le.mp (hratio_shift j (by have := (Finset.mem_Icc.mp hj).1; omega))).2
          have hinf_le := Finset.inf'_le (fun k => syrLILRatio k (2 ^ v * m)) hj_in
          linarith only [hG1_min, hjeq, hsh, hinf_le]
        exact lil_two_sided_of_upper_lower han_le_bn hup_n hlo_max_n hlo_min_n
    -- Cardinality bound on shell `v`:
    have hcard_v : ((oddIcc Yv).filter (fun m => ¬ P (2 ^ v * m))).card ≤
        m_thr +
        ((@Finset.filter ℕ (fun m => ¬ G0 m) (fun a => Classical.propDecidable _) (oddIcc Yv)).card +
         (@Finset.filter ℕ (fun m => ¬ G1 m) (fun a => Classical.propDecidable _) (oddIcc Yv)).card) := by
      calc _ ≤ (Finset.range m_thr).card +
              ((@Finset.filter ℕ (fun m => ¬ G0 m) (fun a => Classical.propDecidable _) (oddIcc Yv)) ∪
               (@Finset.filter ℕ (fun m => ¬ G1 m) (fun a => Classical.propDecidable _) (oddIcc Yv))).card :=
            le_trans (Finset.card_le_card hsub_v) (Finset.card_union_le _ _)
        _ ≤ m_thr +
              ((@Finset.filter ℕ (fun m => ¬ G0 m) (fun a => Classical.propDecidable _) (oddIcc Yv)).card +
               (@Finset.filter ℕ (fun m => ¬ G1 m) (fun a => Classical.propDecidable _) (oddIcc Yv)).card) := by
            rw [Finset.card_range]; exact Nat.add_le_add_left (Finset.card_union_le _ _) _
    have hden_pos : (0 : ℝ) < ((oddIcc Yv).card : ℝ) := by rw [oddIcc_card_eq]; exact Nat.cast_pos.mpr (by omega)
    have hG0_bd : ((@Finset.filter ℕ (fun m => ¬ G0 m) (fun a => Classical.propDecidable _) (oddIcc Yv)).card : ℝ) ≤
        δ * ((oddIcc Yv).card : ℝ) := by
      have h := hY₀ Yv hYv_ge0
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith only [probOddIcc_le_one Yv G0]),
          probOddIcc_compl hYv_pos G0] at h
      unfold probOddIcc at h
      exact le_of_lt ((div_lt_iff₀ hden_pos).mp h)
    have hG1_bd : ((@Finset.filter ℕ (fun m => ¬ G1 m) (fun a => Classical.propDecidable _) (oddIcc Yv)).card : ℝ) ≤
        δ * ((oddIcc Yv).card : ℝ) := by
      have h := hY₁ Yv hYv_ge1
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith only [probOddIcc_le_one Yv G1]),
          probOddIcc_compl hYv_pos G1] at h
      unfold probOddIcc at h
      exact le_of_lt ((div_lt_iff₀ hden_pos).mp h)
    have hcardR : (((oddIcc Yv).filter (fun m => ¬ P (2 ^ v * m))).card : ℝ) ≤
        (m_thr : ℝ) +
        (((@Finset.filter ℕ (fun m => ¬ G0 m) (fun a => Classical.propDecidable _) (oddIcc Yv)).card : ℝ) +
         ((@Finset.filter ℕ (fun m => ¬ G1 m) (fun a => Classical.propDecidable _) (oddIcc Yv)).card : ℝ)) := by
      exact_mod_cast hcard_v
    linarith only [hcardR, hG0_bd, hG1_bd]
  -- Sum over all shells `v < K₂` and combine with `htail_card`:
  have hcard_tot : (((Finset.Icc 1 X).filter (fun n => ¬ P n)).card : ℝ) ≤
      (X : ℝ) / (2 : ℝ) ^ K₂ + (K₂ : ℝ) * (m_thr : ℝ) +
      (2 * δ) * ∑ v ∈ Finset.range K₂, ((oddIcc (X / 2 ^ v)).card : ℝ) := by
    have hnat1 : ((Finset.Icc 1 X).filter (fun n => ¬ P n)).card ≤
        X / 2 ^ K₂ + ∑ v ∈ Finset.range K₂, ((oddIcc (X / 2 ^ v)).filter (fun m => ¬ P (2 ^ v * m))).card := by
      calc _ ≤ ((Finset.Icc 1 X).filter (fun n => K₂ ≤ twoVal n)).card +
              ((Finset.range K₂).biUnion (fun v =>
                ((oddIcc (X / 2 ^ v)).filter (fun m => ¬ P (2 ^ v * m))).image (fun m => 2 ^ v * m))).card :=
            le_trans (Finset.card_le_card hsub_tot) (Finset.card_union_le _ _)
        _ ≤ X / 2 ^ K₂ + ∑ v ∈ Finset.range K₂,
              (((oddIcc (X / 2 ^ v)).filter (fun m => ¬ P (2 ^ v * m))).image (fun m => 2 ^ v * m)).card :=
            Nat.add_le_add htail_card Finset.card_biUnion_le
        _ ≤ X / 2 ^ K₂ + ∑ v ∈ Finset.range K₂, ((oddIcc (X / 2 ^ v)).filter (fun m => ¬ P (2 ^ v * m))).card :=
            Nat.add_le_add_left (Finset.sum_le_sum fun _ _ => Finset.card_image_le) _
    have hR1 : (((Finset.Icc 1 X).filter (fun n => ¬ P n)).card : ℝ) ≤
        ((X / 2 ^ K₂ : ℕ) : ℝ) + ∑ v ∈ Finset.range K₂, (((oddIcc (X / 2 ^ v)).filter (fun m => ¬ P (2 ^ v * m))).card : ℝ) := by
      exact_mod_cast hnat1
    have hdiv_le : ((X / 2 ^ K₂ : ℕ) : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ K₂ := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self X (2 ^ K₂)
    have hsum_sh : ∑ v ∈ Finset.range K₂, (((oddIcc (X / 2 ^ v)).filter (fun m => ¬ P (2 ^ v * m))).card : ℝ) ≤
        (K₂ : ℝ) * (m_thr : ℝ) + (2 * δ) * ∑ v ∈ Finset.range K₂, ((oddIcc (X / 2 ^ v)).card : ℝ) := by
      calc _ ≤ ∑ v ∈ Finset.range K₂, ((m_thr : ℝ) + (2 * δ) * ((oddIcc (X / 2 ^ v)).card : ℝ)) :=
            Finset.sum_le_sum hshell_card
        _ = (∑ _v ∈ Finset.range K₂, (m_thr : ℝ)) +
            ∑ v ∈ Finset.range K₂, (2 * δ) * ((oddIcc (X / 2 ^ v)).card : ℝ) := Finset.sum_add_distrib
        _ = (K₂ : ℝ) * (m_thr : ℝ) + (2 * δ) * ∑ v ∈ Finset.range K₂, ((oddIcc (X / 2 ^ v)).card : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
    linarith only [hR1, hdiv_le, hsum_sh]
  -- Bound `∑_{v < K₂} (oddIcc (X / 2^v)).card ≤ X + K₂` via geometric sum `∑_{v < K₂} (1/2)^(v+1) ≤ 1`:
  have hodd_sum : ∑ v ∈ Finset.range K₂, ((oddIcc (X / 2 ^ v)).card : ℝ) ≤ (X : ℝ) + (K₂ : ℝ) := by
    have hterm : ∀ v ∈ Finset.range K₂, ((oddIcc (X / 2 ^ v)).card : ℝ) ≤ (X : ℝ) * (1 / 2 : ℝ) ^ (v + 1) + 1 := by
      intro v _
      rw [oddIcc_card_eq]
      have h1 : (((X / 2 ^ v + 1) / 2 : ℕ) : ℝ) ≤ ((X / 2 ^ v : ℕ) : ℝ) / 2 + 1 := by
        have hnat : 2 * ((X / 2 ^ v + 1) / 2) ≤ X / 2 ^ v + 1 := Nat.mul_div_le _ 2
        have hR : 2 * (((X / 2 ^ v + 1) / 2 : ℕ) : ℝ) ≤ ((X / 2 ^ v : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
        linarith only [hR]
      have h2 : ((X / 2 ^ v : ℕ) : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ v := by
        rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self X (2 ^ v)
      have h3 : (X : ℝ) / (2 : ℝ) ^ v / 2 = (X : ℝ) * (1 / 2 : ℝ) ^ (v + 1) := by
        rw [pow_succ, one_div_pow]; ring
      linarith only [h1, h2, h3]
    have hgeom : ∑ v ∈ Finset.range K₂, (1 / 2 : ℝ) ^ (v + 1) ≤ 1 := by
      have hsum : ∑ v ∈ Finset.range K₂, (1 / 2 : ℝ) ^ (v + 1) = 1 - (1 / 2 : ℝ) ^ K₂ := by
        induction K₂ with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
      linarith only [hsum, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) K₂]
    calc ∑ v ∈ Finset.range K₂, ((oddIcc (X / 2 ^ v)).card : ℝ)
        ≤ ∑ v ∈ Finset.range K₂, ((X : ℝ) * (1 / 2 : ℝ) ^ (v + 1) + 1) := Finset.sum_le_sum hterm
      _ = (X : ℝ) * (∑ v ∈ Finset.range K₂, (1 / 2 : ℝ) ^ (v + 1)) + (K₂ : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      _ ≤ (X : ℝ) * 1 + (K₂ : ℝ) := add_le_add (mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg X)) le_rfl
      _ = (X : ℝ) + (K₂ : ℝ) := by rw [mul_one]
  -- Multiply by `M` and close `M * card ≤ X`!
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have h1 : (M : ℝ) * ((X : ℝ) / (2 : ℝ) ^ K₂) ≤ (X : ℝ) / 2 := by
    have h2K₂R : 2 * (M : ℝ) ≤ (2 : ℝ) ^ K₂ := by exact_mod_cast h2K₂
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    have := mul_le_mul_of_nonneg_left h2K₂R (Nat.cast_nonneg X)
    linarith only [this]
  have h2 : (M : ℝ) * ((2 * δ) * ((X : ℝ) + (K₂ : ℝ))) = (X : ℝ) / 4 + (K₂ : ℝ) / 4 := by
    dsimp only [δ]; field_simp [hM_pos.ne']; ring
  have h3 : (M : ℝ) * ((K₂ : ℝ) * (m_thr : ℝ)) + (K₂ : ℝ) / 4 ≤ (X : ℝ) / 4 := by
    have hX_big : 8 * M * K₂ * (m_thr + 2) ≤ X :=
      le_trans (Nat.le_add_right _ _) (le_trans (le_max_right _ _) hX)
    have hR : 8 * (M : ℝ) * (K₂ : ℝ) * ((m_thr : ℝ) + 2) ≤ (X : ℝ) := by exact_mod_cast hX_big
    have hMK : (K₂ : ℝ) ≤ (M : ℝ) * (K₂ : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg K₂) (by exact_mod_cast hM)
    linarith only [hR, hMK, show 8 * (M : ℝ) * (K₂ : ℝ) * ((m_thr : ℝ) + 2) =
      8 * ((M : ℝ) * ((K₂ : ℝ) * (m_thr : ℝ))) + 16 * ((M : ℝ) * (K₂ : ℝ)) by ring]
  have hfinal_R : (M : ℝ) * (((Finset.Icc 1 X).filter (fun n => ¬ P n)).card : ℝ) ≤ (X : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hcard_tot hM_pos.le
    have hmul2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hodd_sum (by positivity : (0 : ℝ) ≤ 2 * δ)) hM_pos.le
    linarith only [hmul, hmul2, h1, h2, h3]
  have hfinal_N : M * ((Finset.Icc 1 X).filter (fun n => ¬ P n)).card ≤ X := by
    rw [← Nat.cast_mul] at hfinal_R
    exact_mod_cast hfinal_R
  convert hfinal_N

/-- **Theorem 4.4 (`collatz_syracuse_lil_two_sided_Icc`) — Unconditional Two-Sided Collatz LIL
on ALL `[1, X]` (`probIcc X → 1`, `4.82×` Past Terras)**:
for EVERY `0 < c < 1 / log(4/3)` and EVERY `ε > 0`, `probIcc X` of the full two-sided LIL event
converges to `1` as `X → ∞`! -/
theorem collatz_syracuse_lil_two_sided_Icc {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun X : ℕ =>
      probIcc X (fun n =>
        |syrLILMax ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊ n - 1| ≤ ε ∧
        |-syrLILMin ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊ n - 1| ≤ ε ∧
        |syrLILAbsMax ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊ n - 1| ≤ ε))
      Filter.atTop (nhds 1) := by
  have h := (hasNatDensityOne_iff_tendsto_one _).mp (collatz_syracuse_lil_natDensityOne hc0 hc1 hε)
  refine h.congr fun X => ?_
  unfold probIcc
  congr 2

/-- **Theorem 4.5 (`collatz_syracuse_lil_oscillation_natDensityOne`) — Unnormalized Raw-Collatz
Two-Sided LIL Envelope & Oscillation in Natural Density `1` on ALL `ℕ`**:
directly unfolded onto raw `syracuseIter`, `stripTwos`, `Real.log`, and `Real.sqrt`: for EVERY
`0 < c < 1 / log(4/3)` and EVERY `ε > 0`, a set of natural density `1` of ALL `n : ℕ` satisfies:
1. **Uniform upper LIL envelope**: for ALL `j ∈ [⌊(log n)^(1/4)⌋₊, ⌊c log n⌋₊]`,
   `|log(S^j(stripTwos n)) - log n + j log(4/3)| ≤ (1 + ε) * (√2 log 2) * √(2 j log log j)`,
2. **Upper LIL attainment**: `∃ j₁ ∈ [⌊(log n)^(1/4)⌋₊, ⌊c log n⌋₊]` with
   `(1 - ε) * (√2 log 2) * √(2 j₁ log log j₁) ≤ log(S^{j₁}(stripTwos n)) - log n + j₁ log(4/3)`,
3. **Lower LIL attainment**: `∃ j₂ ∈ [⌊(log n)^(1/4)⌋₊, ⌊c log n⌋₊]` with
   `(1 - ε) * (√2 log 2) * √(2 j₂ log log j₂) ≤ -(log(S^{j₂}(stripTwos n)) - log n + j₂ log(4/3))`! -/
theorem collatz_syracuse_lil_oscillation_natDensityOne {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1 / Real.log (4 / 3 : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    HasNatDensityOne (fun n : ℕ =>
      (∀ j ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
        |Real.log (syracuseIter j (stripTwos n) : ℝ) - Real.log (n : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)| ≤
          (1 + ε) * (Real.sqrt 2 * Real.log 2 * Real.sqrt (2 * (j : ℝ) * Real.log (Real.log (j : ℝ))))) ∧
      (∃ j₁ ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
        (1 - ε) * (Real.sqrt 2 * Real.log 2 * Real.sqrt (2 * (j₁ : ℝ) * Real.log (Real.log (j₁ : ℝ)))) ≤
          Real.log (syracuseIter j₁ (stripTwos n) : ℝ) - Real.log (n : ℝ) + (j₁ : ℝ) * Real.log (4 / 3 : ℝ)) ∧
      (∃ j₂ ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
        (1 - ε) * (Real.sqrt 2 * Real.log 2 * Real.sqrt (2 * (j₂ : ℝ) * Real.log (Real.log (j₂ : ℝ)))) ≤
          -(Real.log (syracuseIter j₂ (stripTwos n) : ℝ) - Real.log (n : ℝ) + (j₂ : ℝ) * Real.log (4 / 3 : ℝ)))) := by
  have hd := collatz_syracuse_lil_natDensityOne hc0 hc1 hε
  set Q : ℕ → Prop := fun n =>
    (∀ j ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
      |Real.log (syracuseIter j (stripTwos n) : ℝ) - Real.log (n : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)| ≤
        (1 + ε) * (Real.sqrt 2 * Real.log 2 * Real.sqrt (2 * (j : ℝ) * Real.log (Real.log (j : ℝ))))) ∧
    (∃ j₁ ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
      (1 - ε) * (Real.sqrt 2 * Real.log 2 * Real.sqrt (2 * (j₁ : ℝ) * Real.log (Real.log (j₁ : ℝ)))) ≤
        Real.log (syracuseIter j₁ (stripTwos n) : ℝ) - Real.log (n : ℝ) + (j₁ : ℝ) * Real.log (4 / 3 : ℝ)) ∧
    (∃ j₂ ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
      (1 - ε) * (Real.sqrt 2 * Real.log 2 * Real.sqrt (2 * (j₂ : ℝ) * Real.log (Real.log (j₂ : ℝ)))) ≤
        -(Real.log (syracuseIter j₂ (stripTwos n) : ℝ) - Real.log (n : ℝ) + (j₂ : ℝ) * Real.log (4 / 3 : ℝ)))
  set P : ℕ → Prop := fun n =>
    |syrLILMax ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊ n - 1| ≤ ε ∧
    |-syrLILMin ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊ n - 1| ≤ ε ∧
    |syrLILAbsMax ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊ n - 1| ≤ ε
  -- Threshold `n_thr` so `16 ≤ ⌊(log n)^(1/4)⌋₊ ≤ ⌊c * log n⌋₊`:
  set L_thr : ℝ := max (16 ^ 4 + 16) (max (8 / c + 4) (16 / c ^ 2 + 16))
  set n_thr : ℕ := max 16 (⌈Real.exp L_thr⌉₊ + 2)
  intro M hM
  obtain ⟨N₀, hN₀⟩ := hd (2 * M) (by omega)
  refine ⟨max N₀ (2 * M * n_thr + 1), fun N hN => ?_⟩
  have hsub : (Finset.Icc 1 N).filter (fun n => ¬ Q n) ⊆
      Finset.range n_thr ∪ (Finset.Icc 1 N).filter (fun n => ¬ P n) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    by_cases hsm : n < n_thr
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hsm)
    · push Not at hsm
      apply Finset.mem_union_right
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨hn.1, fun hP => hn.2 ?_⟩
      have hlogn_ge : L_thr ≤ Real.log (n : ℝ) := by
        have h1 : Real.exp L_thr ≤ (n : ℝ) :=
          le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈Real.exp L_thr⌉₊ ≤ n by omega))
        have h2 := Real.log_le_log (Real.exp_pos _) h1
        rwa [Real.log_exp] at h2
      have hlogn_ge16 : 16 ≤ Real.log (n : ℝ) := by
        have : (16 : ℝ) ^ 4 + 16 ≤ L_thr := le_max_left _ _
        linarith only [this, hlogn_ge]
      have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn_ge16]
      set a_n : ℕ := ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊
      set b_n : ℕ := ⌊c * Real.log (n : ℝ)⌋₊
      have ha_ge16 : 16 ≤ a_n := by
        have h1 : (16 : ℝ) ^ 4 ≤ Real.log (n : ℝ) := by
          have : (16 : ℝ) ^ 4 + 16 ≤ L_thr := le_max_left _ _
          linarith only [this, hlogn_ge]
        have hpow := Real.rpow_le_rpow (by norm_num) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
        exact (Nat.le_floor_iff (Real.rpow_nonneg hlogn_pos.le _)).mpr hpow
      have hab : a_n ≤ b_n := by
        have hL1 : 8 / c ≤ Real.log (n : ℝ) := by
          have hle : 8 / c + 4 ≤ L_thr := le_trans (le_max_left _ _) (le_max_right _ _)
          linarith only [hle, hlogn_ge]
        have hL2 : 16 / c ^ 2 ≤ Real.log (n : ℝ) := by
          have hle : 16 / c ^ 2 + 16 ≤ L_thr := le_trans (le_max_right _ _) (le_max_right _ _)
          linarith only [hle, hlogn_ge]
        have h4c : 8 ≤ c * Real.log (n : ℝ) := by linarith only [(div_le_iff₀ hc0).mp hL1]
        have h4c2 : 16 ≤ c ^ 2 * Real.log (n : ℝ) := by linarith only [(div_le_iff₀ (sq_pos_of_pos hc0)).mp hL2]
        have hq_le_h : (Real.log (n : ℝ)) ^ (1 / 4 : ℝ) ≤ (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogn_ge16]) (by norm_num)
        have hsq : ((Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 ≤ (c * Real.log (n : ℝ) / 4) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hlogn_pos.le, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
          have hmul := mul_le_mul_of_nonneg_right h4c2 hlogn_pos.le
          linarith only [hmul, show (c * Real.log (n : ℝ) / 4) ^ 2 = c ^ 2 * Real.log (n : ℝ) * Real.log (n : ℝ) / 16 by ring]
        have hhalf : (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) ≤ c * Real.log (n : ℝ) / 4 := by
          have hnn1 : 0 ≤ (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hlogn_pos.le _
          have hnn2 : 0 ≤ c * Real.log (n : ℝ) / 4 := by positivity
          nlinarith only [hsq, hnn1, hnn2]
        have hfl1 : (a_n : ℝ) ≤ (Real.log (n : ℝ)) ^ (1 / 4 : ℝ) := Nat.floor_le (Real.rpow_nonneg hlogn_pos.le _)
        have hfl2 := Nat.lt_floor_add_one (c * Real.log (n : ℝ))
        have hR : (a_n : ℝ) ≤ (b_n : ℝ) := by linarith only [hfl1, hq_le_h, hhalf, h4c, hfl2]
        exact_mod_cast hR
      have hscale_raw : ∀ j : ℕ, syrLILScale j =
          Real.sqrt 2 * Real.log 2 * Real.sqrt (2 * (j : ℝ) * Real.log (Real.log (j : ℝ))) := fun j => rfl
      refine ⟨?_, ?_, ?_⟩
      · intro j hj
        have hj16 : 16 ≤ j := le_trans ha_ge16 (Finset.mem_Icc.mp hj).1
        have hs_pos : 0 < syrLILScale j := syrLILScale_pos hj16
        have hup : syrLILAbsMax a_n b_n n ≤ 1 + ε := by linarith only [(abs_le.mp hP.2.2).2]
        unfold syrLILAbsMax at hup; simp only [hab, ↓reduceDIte] at hup
        have hrat : |syrLILRatio j n| ≤ 1 + ε :=
          le_trans (Finset.le_sup' (fun k => |syrLILRatio k n|) hj) hup
        unfold syrLILRatio at hrat
        rw [abs_div, abs_of_pos hs_pos, div_le_iff₀ hs_pos] at hrat
        simpa only [syrDrift, hscale_raw] using hrat
      · have hmax : 1 - ε ≤ syrLILMax a_n b_n n := by linarith only [(abs_le.mp hP.1).1]
        unfold syrLILMax at hmax; simp only [hab, ↓reduceDIte] at hmax
        obtain ⟨j₁, hj₁, hjeq⟩ := Finset.exists_mem_eq_sup' ⟨a_n, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩
          (fun k => syrLILRatio k n)
        have hj16 : 16 ≤ j₁ := le_trans ha_ge16 (Finset.mem_Icc.mp hj₁).1
        have hs_pos : 0 < syrLILScale j₁ := syrLILScale_pos hj16
        have hrat : 1 - ε ≤ syrLILRatio j₁ n := by linarith only [hmax, hjeq]
        unfold syrLILRatio at hrat
        rw [le_div_iff₀ hs_pos] at hrat
        exact ⟨j₁, hj₁, by simpa only [syrDrift, hscale_raw] using hrat⟩
      · have hmin : 1 - ε ≤ -syrLILMin a_n b_n n := by linarith only [(abs_le.mp hP.2.1).1]
        unfold syrLILMin at hmin; simp only [hab, ↓reduceDIte] at hmin
        obtain ⟨j₂, hj₂, hjeq⟩ := Finset.exists_mem_eq_inf' ⟨a_n, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩
          (fun k => syrLILRatio k n)
        have hj16 : 16 ≤ j₂ := le_trans ha_ge16 (Finset.mem_Icc.mp hj₂).1
        have hs_pos : 0 < syrLILScale j₂ := syrLILScale_pos hj16
        have hrat : syrLILRatio j₂ n ≤ -(1 - ε) := by linarith only [hmin, hjeq]
        unfold syrLILRatio at hrat
        rw [div_le_iff₀ hs_pos] at hrat
        refine ⟨j₂, hj₂, ?_⟩
        have h1 : (1 - ε) * syrLILScale j₂ ≤ -syrDrift j₂ n := by linarith only [hrat]
        simpa only [syrDrift, hscale_raw] using h1
  have hcard : ((Finset.Icc 1 N).filter (fun n => ¬ Q n)).card ≤
      n_thr + ((Finset.Icc 1 N).filter (fun n => ¬ P n)).card := by
    calc _ ≤ (Finset.range n_thr).card + ((Finset.Icc 1 N).filter (fun n => ¬ P n)).card :=
          le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      _ = n_thr + ((Finset.Icc 1 N).filter (fun n => ¬ P n)).card := by rw [Finset.card_range]
  have h1 : 2 * M * ((Finset.Icc 1 N).filter (fun n => ¬ P n)).card ≤ N := by
    have h := hN₀ N (le_trans (le_max_left _ _) hN)
    convert h
  have h2 : 2 * M * n_thr ≤ N := le_trans (Nat.le_add_right _ 1) (le_trans (le_max_right _ _) hN)
  have h3 : 2 * (M * ((Finset.Icc 1 N).filter (fun n => ¬ Q n)).card) ≤ 2 * N := by
    have hmul := Nat.mul_le_mul_left (2 * M) hcard
    rw [mul_add, mul_assoc] at hmul
    omega
  have hfinal : M * ((Finset.Icc 1 N).filter (fun n => ¬ Q n)).card ≤ N := by omega
  convert hfinal

end TwoSidedLILHeadlines
