module

public import Collatz.ChebyshevLcm
public import Collatz.RhinLog23
public import Collatz.SmoothChebyshevLcm
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# Effective `{1, log 2, log 3, log 5}` Rhin Measure & Unconditional `1`-Cycle Classification for `3x ± 1, 5x ± 1`

This module formalizes four pillars with zero Prime Number Theorem, zero complex analysis,
and strictly elementary real-variable calculus + `SmoothChebyshevLcm` (`lcm(1..N) ≤ exp(1.046 N)`):

1. **Part 1 (`UniversalStrictSignNonVanishing`) — Universal Strict-Sign `(k + 1) × (k + 1)` Non-Vanishing Theorem**:
   For ANY `k ≥ 1`, ANY strictly increasing positive nodes `0 < r₀ < r₁ < ... < r_k`, ANY polynomial
   `P(X) = ∏_{i=0}^k (X - r_i)^{e_i}`, ANY degree `D ≤ k + ∑ e_i`, and ANY shift center `c ∈ ℝ`,
   the `(k + 1) × (k + 1)` approximation matrix of `R_s(X) := (X - c)^s * P(X)` (`s = 0..k`) has
   strictly nonzero determinant (`det ≠ 0`) via Rolle's theorem on the `k` disjoint lobes and
   strict sign alternation of polynomials with all strictly positive roots.
2. **Part 2 (`FourNodeRhinLog235`) — 4-Node `{2, 3, 5}`-Smooth Rhin Integral (`[15, 16, 18, 20]`, `(4, 5, 8, 6)`, `D = 10n`, `M = 13n`)**:
   - Exact prime-power clearing `v_2 ≥ 4(10n - m)`, `v_3 ≥ 2(10n - m)`, `v_5 ≥ 10n - m` giving zero
     extra denominators after `lcmUpTo (13n + s)`.
   - Exact unimodular `SL_3(ℤ)` log basis (`det = +1`):
     `log 2 = 2 L₁ + 3 L₂ + 2 L₃`, `log 3 = 3 L₁ + 5 L₂ + 3 L₃`, `log 5 = 4 L₁ + 7 L₂ + 5 L₃`.
   - Strict log-concavity on all 3 lobes (`M_rat = 601 / 10^10`) and positive-coefficient saddle bound
     at `t = 27 / 2` (`Q_rat = 101 * 10^21`), yielding unconditional explicit effective measures:
     `(10 : ℝ)^(-94 : ℤ) / (k : ℝ)^22 ≤ |S * Real.log 2 - k * Real.log 5|` (`∀ k ≥ 1, S : ℕ`),
     `(10 : ℝ)^(-85 : ℤ) / (k : ℝ)^22 ≤ |S * Real.log 2 - k * Real.log 5|` (`∀ k ≥ 10, S : ℕ`),
     `(10 : ℝ)^(-112 : ℤ) / H^22 ≤ |u0 + u1 * log 2 + u2 * log 3 + u3 * log 5|`,
     and explicit `1`-cycle cutoffs `k ≤ 479` (`5x ± 1`) and `k ≤ 138` (`3x ± 1`).
3. **Part 3 (`OneCycleDiophantineAndFarey`) — Exact `q x ± 1` `1`-Cycle Reduction & Single-Bracket Farey Elimination**:
   - Exact compressed map `compStepPM q ε`, `IsOneCyclePM`, `IsPrimitiveOneCyclePM`.
   - Exact Diophantine identities `(2^S - q^k) * ((q - 2) * x₀) = ε * (q^k - 2^k)` and
     `(2^S - q^k) * ((q - 2) * x₀ + ε) = ε * 2^k * (2^(S - k) - 1)`,
     coprime divisibility `(2^S - q^k) ∣ (2^(S - k) - 1)`, and exponential linear-form bounds
     `0 < k log q - S log 2 < 2^(-k)` (`ε = -1`, `S > k`) and `0 < S log 2 - k log q < 2^(1 - k)` (`ε = +1`).
   - Elementary single-bracket Farey elimination eliminating ALL `k ∈ [9, 146]` (`q = 3`, bracket `(84/53, 149/94)`)
     and ALL `k ∈ [10, 496]` (`q = 5`, bracket `(339/146, 815/351)`).
4. **Part 4 (`FourMapOneCycleClassification`) — Complete Unconditional `1`-Cycle Classification in `ℕ^+`**:
   - `3x + 1`: ONLY `(k = 1, S = 2, x₀ = 1)`.
   - `3x - 1`: ONLY `(k = 1, S = 1, x₀ = 1)` and `(k = 2, S = 3, x₀ = 5)`.
   - `5x + 1`: ONLY `(k = 2, S = 5, x₀ = 1)` and `(k = 3, S = 7, x₀ = 13)`.
   - `5x - 1`: ONLY `(k = 1, S = 2, x₀ = 1)`.
   - Plus certified nontrivial `2`-cycles: `3x - 1` at `x₀ = 17` (`k = 7, S = 11`) and
     `5x + 1` at `x₀ = 17` (`k = 3, S = 7`).
5. **Part 5 (`EffectiveLog235Master`)**: Master Capstone `effective_log235_and_five_x_one_cycles_master`.
-/

@[expose] public section

open scoped BigOperators
open Polynomial

/-! ## Part 1: Universal Strict-Sign `(k + 1) × (k + 1)` Non-Vanishing Theorem -/

section UniversalStrictSignNonVanishing

/-- Pure-algebra rational-evaluation difference for `∫_a^b Q(w) / w^(D+1) dw` (the non-logarithmic terms). -/
noncomputable def polyRatPart (Q : ℝ[X]) (D : ℕ) (a b : ℝ) : ℝ :=
  ∑ m ∈ (Finset.range (Q.natDegree + 1)).erase D,
    Q.coeff m * (b ^ ((m : ℤ) - (D : ℤ)) - a ^ ((m : ℤ) - (D : ℤ))) / (((m : ℤ) - (D : ℤ) : ℤ) : ℝ)

/-- Elementary closed-form antiderivative of `Q(w) / w^(D + 1)` on `(0, ∞)`. -/
noncomputable def polyAntideriv (Q : ℝ[X]) (D : ℕ) (w : ℝ) : ℝ :=
  Q.coeff D * Real.log w +
    ∑ m ∈ (Finset.range (Q.natDegree + 1)).erase D,
      Q.coeff m * w ^ ((m : ℤ) - (D : ℤ)) / (((m : ℤ) - (D : ℤ) : ℤ) : ℝ)

/-- Elementary definite lobe integral `∫_a^b Q(w) / w^(D + 1) dw := polyAntideriv Q D b - polyAntideriv Q D a`. -/
noncomputable def polyLobInt (Q : ℝ[X]) (D : ℕ) (a b : ℝ) : ℝ :=
  polyAntideriv Q D b - polyAntideriv Q D a

/-- Expanding `polyRatPart` over any larger range `N ≥ Q.natDegree`. -/
theorem polyRatPart_eq_sum_range {Q : ℝ[X]} {N : ℕ} (hN : Q.natDegree ≤ N) (D : ℕ) (a b : ℝ) :
    polyRatPart Q D a b =
      ∑ m ∈ (Finset.range (N + 1)).erase D,
        Q.coeff m * (b ^ ((m : ℤ) - (D : ℤ)) - a ^ ((m : ℤ) - (D : ℤ))) / (((m : ℤ) - (D : ℤ) : ℤ) : ℝ) := by
  unfold polyRatPart
  refine Finset.sum_subset (Finset.erase_subset_erase D (Finset.range_mono (Nat.succ_le_succ hN))) ?_
  intro m hm hnot
  have hgt : Q.natDegree < m := by
    by_contra hle
    exact hnot (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hm).1, Finset.mem_range.mpr (by omega)⟩)
  rw [coeff_eq_zero_of_natDegree_lt hgt, zero_mul, zero_div]

/-- Expanding `polyAntideriv` over any larger range `N ≥ Q.natDegree`. -/
theorem polyAntideriv_eq_sum_range {Q : ℝ[X]} {N : ℕ} (hN : Q.natDegree ≤ N) (D : ℕ) (w : ℝ) :
    polyAntideriv Q D w =
      Q.coeff D * Real.log w +
        ∑ m ∈ (Finset.range (N + 1)).erase D,
          Q.coeff m * w ^ ((m : ℤ) - (D : ℤ)) / (((m : ℤ) - (D : ℤ) : ℤ) : ℝ) := by
  unfold polyAntideriv
  congr 1
  refine Finset.sum_subset (Finset.erase_subset_erase D (Finset.range_mono (Nat.succ_le_succ hN))) ?_
  intro m hm hnot
  have hgt : Q.natDegree < m := by
    by_contra hle
    exact hnot (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hm).1, Finset.mem_range.mpr (by omega)⟩)
  rw [coeff_eq_zero_of_natDegree_lt hgt, zero_mul, zero_div]

/-- Fundamental decomposition `polyLobInt Q D a b = Q.coeff D * log(b / a) + polyRatPart Q D a b`. -/
theorem polyLobInt_eq (Q : ℝ[X]) (D : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    polyLobInt Q D a b = Q.coeff D * Real.log (b / a) + polyRatPart Q D a b := by
  unfold polyLobInt polyAntideriv polyRatPart
  rw [Real.log_div hb.ne' ha.ne']
  have hsum :
      (∑ m ∈ (Finset.range (Q.natDegree + 1)).erase D,
        Q.coeff m * b ^ ((m : ℤ) - (D : ℤ)) / (((m : ℤ) - (D : ℤ) : ℤ) : ℝ)) -
      (∑ m ∈ (Finset.range (Q.natDegree + 1)).erase D,
        Q.coeff m * a ^ ((m : ℤ) - (D : ℤ)) / (((m : ℤ) - (D : ℤ) : ℤ) : ℝ)) =
      ∑ m ∈ (Finset.range (Q.natDegree + 1)).erase D,
        Q.coeff m * (b ^ ((m : ℤ) - (D : ℤ)) - a ^ ((m : ℤ) - (D : ℤ))) / (((m : ℤ) - (D : ℤ) : ℤ) : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  linarith only [hsum, mul_sub (Q.coeff D) (Real.log b) (Real.log a)]

/-- Derivative of `polyAntideriv Q D` at any `w > 0` is `Q.eval w / w ^ (D + 1)`. -/
theorem hasDerivAt_polyAntideriv (Q : ℝ[X]) (D : ℕ) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (polyAntideriv Q D) (Q.eval w / w ^ (D + 1)) w := by
  set N : ℕ := max Q.natDegree D
  have hQ_le : Q.natDegree ≤ N := le_max_left _ _
  have hD_le : D ≤ N := le_max_right _ _
  have hfn : polyAntideriv Q D = fun u =>
      Q.coeff D * Real.log u +
        ∑ m ∈ (Finset.range (N + 1)).erase D,
          Q.coeff m * u ^ ((m : ℤ) - (D : ℤ)) / (((m : ℤ) - (D : ℤ) : ℤ) : ℝ) := by
    funext u; exact polyAntideriv_eq_sum_range hQ_le D u
  rw [hfn]
  have hlog : HasDerivAt (fun u : ℝ => Q.coeff D * Real.log u) (Q.coeff D * w ^ D / w ^ (D + 1)) w := by
    have h1 := (Real.hasDerivAt_log hw.ne').const_mul (Q.coeff D)
    have hrew : Q.coeff D * w⁻¹ = Q.coeff D * w ^ D / w ^ (D + 1) := by
      rw [pow_succ]; field_simp [hw.ne']
    rwa [hrew] at h1
  have hsum : HasDerivAt
      (fun u : ℝ => ∑ m ∈ (Finset.range (N + 1)).erase D,
        Q.coeff m * u ^ ((m : ℤ) - (D : ℤ)) / (((m : ℤ) - (D : ℤ) : ℤ) : ℝ))
      (∑ m ∈ (Finset.range (N + 1)).erase D, Q.coeff m * w ^ m / w ^ (D + 1)) w := by
    have hterm : ∀ m ∈ (Finset.range (N + 1)).erase D,
        HasDerivAt (fun u : ℝ => Q.coeff m * u ^ ((m : ℤ) - (D : ℤ)) / (((m : ℤ) - (D : ℤ) : ℤ) : ℝ))
          (Q.coeff m * w ^ m / w ^ (D + 1)) w := by
      intro m hm
      have hne_nat : m ≠ D := (Finset.mem_erase.mp hm).1
      have hne_int : ((m : ℤ) - (D : ℤ) : ℤ) ≠ 0 := by omega
      have hne_real : (((m : ℤ) - (D : ℤ) : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hne_int
      have hzp := (hasDerivAt_zpow ((m : ℤ) - (D : ℤ)) w (Or.inl hw.ne')).const_mul (Q.coeff m) |>.div_const
        (((m : ℤ) - (D : ℤ) : ℤ) : ℝ)
      have hrew : Q.coeff m * ((((m : ℤ) - (D : ℤ) : ℤ) : ℝ) * w ^ (((m : ℤ) - (D : ℤ)) - 1)) /
            (((m : ℤ) - (D : ℤ) : ℤ) : ℝ) = Q.coeff m * w ^ m / w ^ (D + 1) := by
        have hzpow : w ^ (((m : ℤ) - (D : ℤ)) - 1) = w ^ m / w ^ (D + 1) := by
          rw [show ((m : ℤ) - (D : ℤ)) - 1 = (m : ℤ) - ((D + 1 : ℕ) : ℤ) by push_cast; ring,
            zpow_sub₀ hw.ne', zpow_natCast, zpow_natCast]
        rw [hzpow]; field_simp [hne_real, hw.ne']
      rwa [hrew] at hzp
    simpa only [Finset.sum_apply] using HasDerivAt.fun_sum hterm
  have hcomb := hlog.add hsum
  have hD_mem : D ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hD_le)
  have hsum_full : Q.coeff D * w ^ D / w ^ (D + 1) +
      ∑ m ∈ (Finset.range (N + 1)).erase D, Q.coeff m * w ^ m / w ^ (D + 1) =
      Q.eval w / w ^ (D + 1) := by
    rw [Finset.add_sum_erase (Finset.range (N + 1)) (fun m => Q.coeff m * w ^ m / w ^ (D + 1)) hD_mem,
      ← Finset.sum_div, ← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ_le)]
  rwa [hsum_full] at hcomb

private theorem finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]

/-- Linearity of `polyLobInt` in finite linear combinations of polynomials. -/
theorem polyLobInt_sum_smul {ι : Type*} (s : Finset ι) (u : ι → ℝ) (R : ι → ℝ[X])
    (D : ℕ) (a b : ℝ) :
    polyLobInt (∑ i ∈ s, C (u i) * R i) D a b = ∑ i ∈ s, u i * polyLobInt (R i) D a b := by
  set Q : ℝ[X] := ∑ i ∈ s, C (u i) * R i
  set N : ℕ := max Q.natDegree (s.sup (fun i => (R i).natDegree))
  have hQ_le : Q.natDegree ≤ N := le_max_left _ _
  have hR_le : ∀ i ∈ s, (R i).natDegree ≤ N := fun i hi =>
    le_trans (Finset.le_sup (f := fun j => (R j).natDegree) hi) (le_max_right _ _)
  have hanti : ∀ w : ℝ, polyAntideriv Q D w = ∑ i ∈ s, u i * polyAntideriv (R i) D w := by
    intro w
    rw [polyAntideriv_eq_sum_range hQ_le D w]
    have hcoeff : ∀ m : ℕ, Q.coeff m = ∑ i ∈ s, u i * (R i).coeff m := fun m => by
      dsimp only [Q]
      rw [finset_sum_coeff]
      exact Finset.sum_congr rfl fun i _ => coeff_C_mul (R i)
    rw [hcoeff D, Finset.sum_mul]
    have hsum_swap :
        ∑ m ∈ (Finset.range (N + 1)).erase D,
          Q.coeff m * w ^ ((m : ℤ) - (D : ℤ)) / (((m : ℤ) - (D : ℤ) : ℤ) : ℝ) =
        ∑ i ∈ s, u i * ∑ m ∈ (Finset.range (N + 1)).erase D,
          (R i).coeff m * w ^ ((m : ℤ) - (D : ℤ)) / (((m : ℤ) - (D : ℤ) : ℤ) : ℝ) := by
      have h1 : ∀ m ∈ (Finset.range (N + 1)).erase D,
          Q.coeff m * w ^ ((m : ℤ) - (D : ℤ)) / (((m : ℤ) - (D : ℤ) : ℤ) : ℝ) =
          ∑ i ∈ s, u i * ((R i).coeff m * w ^ ((m : ℤ) - (D : ℤ)) / (((m : ℤ) - (D : ℤ) : ℤ) : ℝ)) := by
        intro m _
        rw [hcoeff m, Finset.sum_mul, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    rw [hsum_swap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [polyAntideriv_eq_sum_range (hR_le i hi) D w, mul_add, mul_assoc]
  unfold polyLobInt
  rw [hanti b, hanti a, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **3-Line Rolle / MVT Lobe Root-Forcing Lemma**:
if `0 < a < b`, `polyLobInt (R * P) D a b = 0`, and `P` has no zeros in `(a, b)`,
then `R` has a root `ξ ∈ (a, b)`. -/
theorem exists_root_of_polyLobInt_eq_zero {R P : ℝ[X]} {D : ℕ} {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hP_ne : ∀ w ∈ Set.Ioo a b, P.eval w ≠ 0)
    (hzero : polyLobInt (R * P) D a b = 0) :
    ∃ ξ ∈ Set.Ioo a b, R.eval ξ = 0 := by
  have hcont : ContinuousOn (polyAntideriv (R * P) D) (Set.Icc a b) := fun w hw =>
    (hasDerivAt_polyAntideriv (R * P) D (lt_of_lt_of_le ha hw.1)).continuousAt.continuousWithinAt
  have hderiv : ∀ w ∈ Set.Ioo a b, HasDerivAt (polyAntideriv (R * P) D) ((R * P).eval w / w ^ (D + 1)) w :=
    fun w hw => hasDerivAt_polyAntideriv (R * P) D (lt_trans ha hw.1)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (polyAntideriv (R * P) D) _ hab hcont hderiv
  have hnum0 : polyAntideriv (R * P) D b - polyAntideriv (R * P) D a = 0 := hzero
  rw [hnum0, zero_div] at hslope
  have hξ_pos : 0 < ξ := lt_trans ha hξ.1
  have hpow_ne : ξ ^ (D + 1) ≠ 0 := pow_ne_zero _ hξ_pos.ne'
  have hmul0 : (R * P).eval ξ = 0 := by
    have := (div_eq_zero_iff.mp hslope).resolve_right hpow_ne
    exact this
  rw [eval_mul] at hmul0
  exact ⟨ξ, hξ, (mul_eq_zero.mp hmul0).resolve_right (hP_ne ξ hξ)⟩

/-- Product `∏_{x ∈ L} (X - C x)` for a list of positive real roots. -/
noncomputable def posRootPoly : List ℝ → ℝ[X]
  | [] => 1
  | x :: xs => (X - C x) * posRootPoly xs

/-- Matching positive-coefficient polynomial `∏_{x ∈ L} (X + C x)`. -/
noncomputable def posAddPoly : List ℝ → ℝ[X]
  | [] => 1
  | x :: xs => (X + C x) * posAddPoly xs

private theorem posAddPoly_natDegree_le : ∀ L : List ℝ, (posAddPoly L).natDegree ≤ L.length
  | [] => by simp [posAddPoly]
  | x :: xs => by
      simp only [posAddPoly, List.length_cons]
      have h1 : (X + C x).natDegree ≤ 1 := le_trans (natDegree_add_le _ _) (by simp)
      have h2 := posAddPoly_natDegree_le xs
      exact le_trans natDegree_mul_le (by omega)

private theorem posAddPoly_coeff_nonneg : ∀ {L : List ℝ}, (∀ x ∈ L, 0 < x) → ∀ d : ℕ, 0 ≤ (posAddPoly L).coeff d
  | [], _, d => by
      simp only [posAddPoly, coeff_one]
      split_ifs <;> norm_num
  | x :: xs, hpos, d => by
      have hx : 0 < x := hpos x (List.mem_cons_self ..)
      have hxs : ∀ y ∈ xs, 0 < y := fun y hy => hpos y (List.mem_cons_of_mem _ hy)
      simp only [posAddPoly, add_mul, coeff_add, coeff_C_mul]
      cases d with
      | zero =>
          simp only [coeff_X_mul_zero, zero_add]
          exact mul_nonneg hx.le (posAddPoly_coeff_nonneg hxs 0)
      | succ d' =>
          rw [coeff_X_mul]
          exact add_nonneg (posAddPoly_coeff_nonneg hxs d') (mul_nonneg hx.le (posAddPoly_coeff_nonneg hxs (d' + 1)))

/-- Every coefficient `d ≤ L.length` of `∏_{x ∈ L} (X + C x)` (`x > 0`) is strictly positive. -/
theorem posAddPoly_coeff_pos : ∀ {L : List ℝ}, (∀ x ∈ L, 0 < x) → ∀ {d : ℕ}, d ≤ L.length →
    0 < (posAddPoly L).coeff d
  | [], _, d, hd => by
      have hd0 : d = 0 := by simp at hd; omega
      subst hd0; simp [posAddPoly]
  | x :: xs, hpos, d, hd => by
      have hx : 0 < x := hpos x (List.mem_cons_self ..)
      have hxs : ∀ y ∈ xs, 0 < y := fun y hy => hpos y (List.mem_cons_of_mem _ hy)
      simp only [List.length_cons] at hd
      simp only [posAddPoly, add_mul, coeff_add, coeff_C_mul]
      cases d with
      | zero =>
          rw [coeff_X_mul_zero, zero_add]
          exact mul_pos hx (posAddPoly_coeff_pos hxs (Nat.zero_le _))
      | succ d' =>
          rw [coeff_X_mul]
          have h1 : 0 < (posAddPoly xs).coeff d' := posAddPoly_coeff_pos hxs (by omega)
          have h2 : 0 ≤ x * (posAddPoly xs).coeff (d' + 1) := mul_nonneg hx.le (posAddPoly_coeff_nonneg hxs _)
          linarith only [h1, h2]

private theorem coeff_comp_neg_X (p : ℝ[X]) (d : ℕ) :
    (p.comp (-X)).coeff d = (-1 : ℝ) ^ d * p.coeff d := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [add_comp, coeff_add, hp, hq]; ring
  | monomial n r =>
      have hneg : (-X : ℝ[X]) = C (-1 : ℝ) * X := by simp
      rw [hneg, monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
      split_ifs with h
      · subst h; simp [coeff_monomial]; ring
      · simp [coeff_monomial, Ne.symm h]

private theorem posRootPoly_comp_neg_X : ∀ L : List ℝ,
    (posRootPoly L).comp (-X) = C ((-1 : ℝ) ^ L.length) * posAddPoly L
  | [] => by simp [posRootPoly, posAddPoly]
  | x :: xs => by
      simp only [posRootPoly, posAddPoly, List.length_cons, mul_comp, sub_comp, X_comp, C_comp,
        posRootPoly_comp_neg_X xs, pow_succ, C_mul]
      have hlin : (-X - C x : ℝ[X]) = C (-1 : ℝ) * (X + C x) := by
        rw [map_neg, map_one]; ring
      rw [hlin]; ring

/-- **All-Positive-Roots Coefficient Strict-Sign Theorem**:
for ANY finite list `L` of strictly positive reals and ANY `D ≤ L.length`,
`0 < (-1)^(L.length - D) * (posRootPoly L).coeff D` (hence `(posRootPoly L).coeff D ≠ 0`). -/
theorem posRootPoly_coeff_sign {L : List ℝ} (hpos : ∀ x ∈ L, 0 < x) {D : ℕ} (hD : D ≤ L.length) :
    0 < (-1 : ℝ) ^ (L.length - D) * (posRootPoly L).coeff D := by
  have hcomp := congrArg (fun p : ℝ[X] => p.coeff D) (posRootPoly_comp_neg_X L)
  rw [coeff_comp_neg_X, coeff_C_mul] at hcomp
  have hmul := congrArg (fun z : ℝ => (-1 : ℝ) ^ L.length * z) hcomp
  have hsq : (-1 : ℝ) ^ L.length * (-1 : ℝ) ^ L.length = 1 := by rw [← mul_pow]; norm_num
  have hlhs : (-1 : ℝ) ^ L.length * ((-1 : ℝ) ^ D * (posRootPoly L).coeff D) =
      (-1 : ℝ) ^ (L.length - D) * (posRootPoly L).coeff D := by
    rw [← mul_assoc, ← pow_add]
    congr 1
    have hsplit : L.length + D = (L.length - D) + 2 * D := by omega
    rw [hsplit, pow_add, pow_mul]; norm_num
  rw [hlhs, ← mul_assoc, hsq, one_mul] at hmul
  rw [hmul]
  exact posAddPoly_coeff_pos hpos hD

private theorem posRootPoly_append (L₁ L₂ : List ℝ) :
    posRootPoly (L₁ ++ L₂) = posRootPoly L₁ * posRootPoly L₂ := by
  induction L₁ with
  | nil => simp [posRootPoly]
  | cons x xs ih => simp only [List.cons_append, posRootPoly, ih, mul_assoc]

private theorem posRootPoly_replicate (n : ℕ) (x : ℝ) :
    posRootPoly (List.replicate n x) = (X - C x) ^ n := by
  induction n with
  | zero => simp [posRootPoly]
  | succ n ih => simp only [List.replicate_succ, posRootPoly, ih, pow_succ']

/-- Elementary factorization of a nonzero polynomial of degree `≤ m` possessing `m` strictly increasing roots. -/
private theorem eq_C_mul_posRootPoly_of_roots : ∀ {m : ℕ} {R : ℝ[X]} {ξ : Fin m → ℝ},
    R ≠ 0 → R.natDegree ≤ m → StrictMono ξ → (∀ j : Fin m, R.eval (ξ j) = 0) →
    ∃ a : ℝ, a ≠ 0 ∧ R = C a * posRootPoly (List.ofFn ξ)
  | 0, R, _, hne, hdeg, _, _ => by
      have h0 : R.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
      refine ⟨R.coeff 0, ?_, ?_⟩
      · intro hc0
        exact hne (by rw [eq_C_of_natDegree_eq_zero h0, hc0, map_zero])
      · simp only [List.ofFn_zero, posRootPoly, mul_one]
        exact eq_C_of_natDegree_eq_zero h0
  | m + 1, R, ξ, hne, hdeg, hmono, hroots => by
      have hdvd : (X - C (ξ 0)) ∣ R := dvd_iff_isRoot.mpr (hroots 0)
      rcases hdvd with ⟨Q, hQ⟩
      have hQ_ne : Q ≠ 0 := by intro h0; rw [h0, mul_zero] at hQ; exact hne hQ
      have hlin_ne : (X - C (ξ 0) : ℝ[X]) ≠ 0 := X_sub_C_ne_zero (ξ 0)
      have hQ_deg : Q.natDegree ≤ m := by
        have hdm := natDegree_mul hlin_ne hQ_ne
        rw [← hQ, natDegree_X_sub_C] at hdm
        omega
      let ξ' : Fin m → ℝ := fun j => ξ j.succ
      have hmono' : StrictMono ξ' := fun a b hab => hmono (Fin.succ_lt_succ_iff.mpr hab)
      have hroots' : ∀ j : Fin m, Q.eval (ξ' j) = 0 := by
        intro j
        have hev := hroots j.succ
        rw [hQ, eval_mul, eval_sub, eval_X, eval_C] at hev
        have hdiff : ξ j.succ - ξ 0 ≠ 0 := sub_ne_zero.mpr (hmono (Fin.succ_pos j)).ne'
        exact (mul_eq_zero.mp hev).resolve_left hdiff
      obtain ⟨a, ha_ne, hQ_eq⟩ := eq_C_mul_posRootPoly_of_roots hQ_ne hQ_deg hmono' hroots'
      refine ⟨a, ha_ne, ?_⟩
      rw [hQ, hQ_eq, List.ofFn_succ, posRootPoly]
      ring

private theorem posRootPoly_fin_prod : ∀ {n : ℕ} (r : Fin n → ℝ) (e : Fin n → ℕ),
    ∃ L : List ℝ, L.length = ∑ i : Fin n, e i ∧
      (∀ x ∈ L, ∃ i : Fin n, x = r i) ∧
      posRootPoly L = ∏ i : Fin n, (X - C (r i)) ^ e i
  | 0, _, _ => ⟨[], by simp, by simp, by simp [posRootPoly]⟩
  | n + 1, r, e => by
      obtain ⟨L', hlen', hmem', hprod'⟩ := posRootPoly_fin_prod (fun i : Fin n => r i.succ) (fun i : Fin n => e i.succ)
      refine ⟨List.replicate (e 0) (r 0) ++ L', ?_, ?_, ?_⟩
      · rw [List.length_append, List.length_replicate, hlen', Fin.sum_univ_succ]
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact ⟨0, List.eq_of_mem_replicate h1⟩
        · rcases hmem' x h2 with ⟨i, rfl⟩; exact ⟨i.succ, rfl⟩
      · rw [posRootPoly_append, posRootPoly_replicate, hprod', Fin.prod_univ_succ]

/-- Shifted node polynomial `R_s(X) := (X - C c)^s * ∏_{i : Fin (k + 1)} (X - C (r i))^(e i)`. -/
noncomputable def shiftedNodePoly {k : ℕ} (r : Fin (k + 1) → ℝ) (e : Fin (k + 1) → ℕ)
    (c : ℝ) (s : Fin (k + 1)) : ℝ[X] :=
  (X - C c) ^ s.1 * ∏ i : Fin (k + 1), (X - C (r i)) ^ e i

/-- The `(k + 1) × (k + 1)` rational-part approximation matrix:
col `0` is `q_s = (R_s).coeff D`; col `j.succ` (`j : Fin k`) is `polyRatPart (R_s) D (r j) (r (j+1))`. -/
noncomputable def approxRatMatrix {k : ℕ} (r : Fin (k + 1) → ℝ) (e : Fin (k + 1) → ℕ)
    (D : ℕ) (c : ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  fun s col =>
    Fin.cases ((shiftedNodePoly r e c s).coeff D)
      (fun j => polyRatPart (shiftedNodePoly r e c s) D (r j.castSucc) (r j.succ)) col

/-- The `(k + 1) × (k + 1)` lobe-integral matrix:
col `0` is `q_s = (R_s).coeff D`; col `j.succ` (`j : Fin k`) is `polyLobInt (R_s) D (r j) (r (j+1))`. -/
noncomputable def approxIntMatrix {k : ℕ} (r : Fin (k + 1) → ℝ) (e : Fin (k + 1) → ℕ)
    (D : ℕ) (c : ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  fun s col =>
    Fin.cases ((shiftedNodePoly r e c s).coeff D)
      (fun j => polyLobInt (shiftedNodePoly r e c s) D (r j.castSucc) (r j.succ)) col

/-- **Theorem 1.1 (`universal_strict_sign_kernel_trivial`) — The 6-Line Strict-Sign Kernel Triviality**:
for ANY `k ≥ 1`, ANY strictly increasing positive nodes `0 < r 0 < r 1 < ... < r k`,
ANY exponents `e`, ANY `D ≤ k + ∑ i, e i`, and ANY shift center `c ∈ ℝ`,
the left kernel of `approxIntMatrix r e D c` is `{0}`. -/
theorem universal_strict_sign_kernel_trivial {k : ℕ} (r : Fin (k + 1) → ℝ) (e : Fin (k + 1) → ℕ)
    (D : ℕ) (c : ℝ) (hr_pos : 0 < r 0) (hr_mono : StrictMono r)
    (hD : D ≤ k + ∑ i : Fin (k + 1), e i) {u : Fin (k + 1) → ℝ}
    (hq0 : ∑ s : Fin (k + 1), u s * (shiftedNodePoly r e c s).coeff D = 0)
    (hint0 : ∀ j : Fin k,
      ∑ s : Fin (k + 1), u s * polyLobInt (shiftedNodePoly r e c s) D (r j.castSucc) (r j.succ) = 0) :
    u = 0 := by
  by_contra hu_ne
  set P : ℝ[X] := ∏ i : Fin (k + 1), (X - C (r i)) ^ e i
  set R : ℝ[X] := ∑ s : Fin (k + 1), C (u s) * (X - C c) ^ s.1
  -- Step 1: `R ≠ 0` and `R.natDegree ≤ k` (via `X ↦ X + C c`):
  have hR_ne : R ≠ 0 := by
    intro hR0
    have hcomp0 : R.comp (X + C c) = 0 := by rw [hR0, zero_comp]
    have hcomp_eq : R.comp (X + C c) = ∑ s : Fin (k + 1), C (u s) * X ^ s.1 := by
      dsimp only [R]
      rw [sum_comp]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp [mul_comp, pow_comp, sub_comp, add_sub_cancel_right]
    apply hu_ne; funext s
    have hcs := congrArg (fun p : ℝ[X] => p.coeff s.1) (hcomp_eq.symm.trans hcomp0)
    rw [finset_sum_coeff, coeff_zero] at hcs
    have hterm : ∀ t : Fin (k + 1), (C (u t) * X ^ t.1).coeff s.1 = if t = s then u s else 0 := by
      intro t
      rw [coeff_C_mul, coeff_X_pow]
      by_cases hts : t = s
      · subst hts; simp
      · have hne : s.1 ≠ t.1 := fun h => hts (Fin.ext h.symm)
        simp [hts, hne]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcs
    exact hcs
  have hR_deg : R.natDegree ≤ k := by
    refine le_trans (natDegree_sum_le Finset.univ _) (Finset.sup_le fun s _ => ?_)
    have h1 : (C (u s) * (X - C c) ^ s.1).natDegree ≤ ((X - C c) ^ s.1).natDegree :=
      natDegree_C_mul_le (u s) _
    have h2 : ((X - C c) ^ s.1).natDegree ≤ s.1 := by
      calc ((X - C c) ^ s.1).natDegree ≤ s.1 * (X - C c).natDegree := natDegree_pow_le
        _ = s.1 := by rw [natDegree_X_sub_C, mul_one]
    have hs : s.1 ≤ k := Nat.le_of_lt_succ s.isLt
    dsimp only [Function.comp]
    omega
  have hRP_eq : R * P = ∑ s : Fin (k + 1), C (u s) * shiftedNodePoly r e c s := by
    dsimp only [R, P, shiftedNodePoly]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by ring
  -- Step 2: Rolle/MVT forces a root `ξ j ∈ (r j.castSucc, r j.succ)` on every lobe `j : Fin k`:
  have hex_root : ∀ j : Fin k, ∃ ξ ∈ Set.Ioo (r j.castSucc) (r j.succ), R.eval ξ = 0 := by
    intro j
    have hr_pos_j : 0 < r j.castSucc :=
      lt_of_lt_of_le hr_pos (hr_mono.monotone (Fin.zero_le j.castSucc))
    have hlt_j : r j.castSucc < r j.succ := hr_mono Fin.castSucc_lt_succ
    have hP_ne : ∀ w ∈ Set.Ioo (r j.castSucc) (r j.succ), P.eval w ≠ 0 := by
      intro w hw
      dsimp only [P]
      rw [eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      rw [eval_pow, eval_sub, eval_X, eval_C]
      refine pow_ne_zero (e i) (sub_ne_zero.mpr fun hwi => ?_)
      subst hwi
      by_cases hi : i ≤ j.castSucc
      · exact absurd (hr_mono.monotone hi) (not_le.mpr hw.1)
      · have hge : j.succ ≤ i := by
          have : j.1 < i.1 := not_le.mp hi
          exact Fin.mk_le_mk.mpr (Nat.succ_le_of_lt this)
        exact absurd (hr_mono.monotone hge) (not_le.mpr hw.2)
    have hzero : polyLobInt (R * P) D (r j.castSucc) (r j.succ) = 0 := by
      rw [hRP_eq, polyLobInt_sum_smul]
      exact hint0 j
    exact exists_root_of_polyLobInt_eq_zero hr_pos_j hlt_j hP_ne hzero
  choose ξ hξ_mem hξ_root using hex_root
  have hξ_mono : StrictMono ξ := fun j₁ j₂ hlt => by
    have h1 : ξ j₁ < r j₁.succ := (hξ_mem j₁).2
    have h2 : r j₁.succ ≤ r j₂.castSucc := hr_mono.monotone (by
      exact Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hlt))
    have h3 : r j₂.castSucc < ξ j₂ := (hξ_mem j₂).1
    linarith only [h1, h2, h3]
  -- Step 3: Factor `R * P = C a * posRootPoly L` with all roots strictly positive:
  obtain ⟨a, ha_ne, hR_fac⟩ := eq_C_mul_posRootPoly_of_roots hR_ne hR_deg hξ_mono hξ_root
  obtain ⟨L_P, hLP_len, hLP_mem, hLP_prod⟩ := posRootPoly_fin_prod r e
  set L : List ℝ := List.ofFn ξ ++ L_P
  have hL_pos : ∀ x ∈ L, 0 < x := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · rcases List.mem_ofFn.mp h1 with ⟨j, rfl⟩
      exact lt_trans (lt_of_lt_of_le hr_pos (hr_mono.monotone (Fin.zero_le _))) (hξ_mem j).1
    · rcases hLP_mem x h2 with ⟨i, rfl⟩
      exact lt_of_lt_of_le hr_pos (hr_mono.monotone (Fin.zero_le i))
  have hL_len : L.length = k + ∑ i : Fin (k + 1), e i := by
    dsimp only [L]
    rw [List.length_append, List.length_ofFn, hLP_len]
  have hRP_fac : R * P = C a * posRootPoly L := by
    dsimp only [L, P]
    rw [hR_fac, ← hLP_prod, posRootPoly_append, mul_assoc]
  -- Step 4: Strict sign forces `(R * P).coeff D ≠ 0`, contradicting `hq0`!
  have hcoeff_ne : (R * P).coeff D ≠ 0 := by
    rw [hRP_fac, coeff_C_mul]
    refine mul_ne_zero ha_ne ?_
    have hpos := posRootPoly_coeff_sign hL_pos (by omega : D ≤ L.length)
    intro h0
    rw [h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hcoeff_zero : (R * P).coeff D = 0 := by
    rw [hRP_eq, finset_sum_coeff]
    have hrew : ∀ s : Fin (k + 1), (C (u s) * shiftedNodePoly r e c s).coeff D =
        u s * (shiftedNodePoly r e c s).coeff D := fun s => coeff_C_mul _
    simp only [hrew]
    exact hq0
  exact hcoeff_ne hcoeff_zero

/-- **Theorem 1.2 (`universal_approx_matrix_det_ne_zero`) — Universal Invertibility (`det ≠ 0`)**:
BOTH `approxRatMatrix r e D c` and `approxIntMatrix r e D c` have strictly nonzero determinant! -/
theorem universal_approx_matrix_det_ne_zero {k : ℕ} (r : Fin (k + 1) → ℝ) (e : Fin (k + 1) → ℕ)
    (D : ℕ) (c : ℝ) (hr_pos : 0 < r 0) (hr_mono : StrictMono r)
    (hD : D ≤ k + ∑ i : Fin (k + 1), e i) :
    (approxRatMatrix r e D c).det ≠ 0 ∧ (approxIntMatrix r e D c).det ≠ 0 := by
  have hInt_ker : ∀ u : Fin (k + 1) → ℝ, Matrix.vecMul u (approxIntMatrix r e D c) = 0 → u = 0 := by
    intro u hu
    refine universal_strict_sign_kernel_trivial r e D c hr_pos hr_mono hD ?_ ?_
    · have h0 := congrFun hu 0
      simpa [Matrix.vecMul, dotProduct, approxIntMatrix] using h0
    · intro j
      have hj := congrFun hu j.succ
      simpa [Matrix.vecMul, dotProduct, approxIntMatrix] using hj
  have hRat_ker : ∀ u : Fin (k + 1) → ℝ, Matrix.vecMul u (approxRatMatrix r e D c) = 0 → u = 0 := by
    intro u hu
    refine hInt_ker u ?_
    funext col
    refine Fin.cases ?_ ?_ col
    · exact congrFun hu 0
    · intro j
      have h0 : ∑ s : Fin (k + 1), u s * (shiftedNodePoly r e c s).coeff D = 0 := by
        simpa [Matrix.vecMul, dotProduct, approxRatMatrix] using congrFun hu 0
      have hj : ∑ s : Fin (k + 1), u s * polyRatPart (shiftedNodePoly r e c s) D (r j.castSucc) (r j.succ) = 0 := by
        simpa [Matrix.vecMul, dotProduct, approxRatMatrix] using congrFun hu j.succ
      have ha : 0 < r j.castSucc := lt_of_lt_of_le hr_pos (hr_mono.monotone (Fin.zero_le _))
      have hb : 0 < r j.succ := lt_trans ha (hr_mono Fin.castSucc_lt_succ)
      change ∑ s : Fin (k + 1), u s * polyLobInt (shiftedNodePoly r e c s) D (r j.castSucc) (r j.succ) = 0
      have hrew : ∀ s : Fin (k + 1),
          u s * polyLobInt (shiftedNodePoly r e c s) D (r j.castSucc) (r j.succ) =
          (u s * (shiftedNodePoly r e c s).coeff D) * Real.log (r j.succ / r j.castSucc) +
            u s * polyRatPart (shiftedNodePoly r e c s) D (r j.castSucc) (r j.succ) := fun s => by
        rw [polyLobInt_eq _ D ha hb]; ring
      simp only [hrew, Finset.sum_add_distrib, ← Finset.sum_mul, h0, zero_mul, hj, add_zero]
  constructor
  · intro hdet
    obtain ⟨u, hu_ne, hu0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
    exact hu_ne (hRat_ker u hu0)
  · intro hdet
    obtain ⟨u, hu_ne, hu0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
    exact hu_ne (hInt_ker u hu0)

/-- **Theorem 1.3 (`universal_exists_nonzero_combination`)**:
for ANY nonzero target vector `(u₀, v₁, ..., v_k) ∈ ℝ^{k+1}`, there exists a shift `s : Fin (k + 1)`
such that `u₀ * q_s + ∑ j : Fin k, v_j * B_{s, j} ≠ 0`! -/
theorem universal_exists_nonzero_combination {k : ℕ} (r : Fin (k + 1) → ℝ) (e : Fin (k + 1) → ℕ)
    (D : ℕ) (c : ℝ) (hr_pos : 0 < r 0) (hr_mono : StrictMono r)
    (hD : D ≤ k + ∑ i : Fin (k + 1), e i)
    {w : Fin (k + 1) → ℝ} (hw : w ≠ 0) :
    ∃ s : Fin (k + 1),
      w 0 * (shiftedNodePoly r e c s).coeff D +
        ∑ j : Fin k, w j.succ * polyRatPart (shiftedNodePoly r e c s) D (r j.castSucc) (r j.succ) ≠ 0 := by
  have hdet := (universal_approx_matrix_det_ne_zero r e D c hr_pos hr_mono hD).1
  have hmul_ne : Matrix.mulVec (approxRatMatrix r e D c) w ≠ 0 := by
    intro h0
    exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw, h0⟩)
  have hex : ∃ s : Fin (k + 1), Matrix.mulVec (approxRatMatrix r e D c) w s ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hmul_ne (funext hall)
  rcases hex with ⟨s, hs⟩
  refine ⟨s, ?_⟩
  have hrew : Matrix.mulVec (approxRatMatrix r e D c) w s =
      w 0 * (shiftedNodePoly r e c s).coeff D +
        ∑ j : Fin k, w j.succ * polyRatPart (shiftedNodePoly r e c s) D (r j.castSucc) (r j.succ) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, approxRatMatrix, Fin.cases_zero, Fin.cases_succ]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  rwa [← hrew]

end UniversalStrictSignNonVanishing

/-! ## Part 2: 4-Node `{2, 3, 5}`-Smooth Rhin Integral (`[15, 16, 18, 20]`, `(4, 5, 8, 6)`, `D = 10n`, `M = 13n`) -/

section FourNodeRhinLog235

/-- The 4 `{2, 3, 5}`-smooth nodes `15 < 16 < 18 < 20`. -/
def rhin5Nodes : Fin 4 → ℝ := ![15, 16, 18, 20]

/-- Exponent profile `(4n, 5n, 8n, 6n)` (`deg = 23n`, `D = 10n`, `M = 13n`). -/
def rhin5Exps (n : ℕ) : Fin 4 → ℕ := ![4 * n, 5 * n, 8 * n, 6 * n]

/-- Core shifted integer polynomial `R_{n, s}(X) := (X - 18)^s * (X - 15)^{4n} (X - 16)^{5n} (X - 18)^{8n} (X - 20)^{6n}`. -/
noncomputable def rhin5Poly (n s : ℕ) : ℤ[X] :=
  (X - C 18) ^ s * ((X - C 15) ^ (4 * n) * (X - C 16) ^ (5 * n) * (X - C 18) ^ (8 * n) * (X - C 20) ^ (6 * n))

/-- Common integer coefficient `q_{n, s} := [X^{10n}] R_{n, s}(X)`. -/
noncomputable def rhin5Q (n s : ℕ) : ℤ :=
  (rhin5Poly n s).coeff (10 * n)

/-- Exact rational evaluation difference for `∫_a^b R_{n, s}(w) / w^{10n + 1} dw`. -/
noncomputable def rhin5RatPart (n s : ℕ) (a b : ℚ) : ℚ :=
  ∑ m ∈ (Finset.range (23 * n + s + 1)).erase (10 * n),
    ((rhin5Poly n s).coeff m : ℚ) *
      (b ^ ((m : ℤ) - (10 * n : ℤ)) - a ^ ((m : ℤ) - (10 * n : ℤ))) /
      (((m : ℤ) - (10 * n : ℤ) : ℤ) : ℚ)

/-- The 3 rational lobe parts `B_{n, s, 0}, B_{n, s, 1}, B_{n, s, 2}` on `[15, 16], [16, 18], [18, 20]`. -/
noncomputable def rhin5B (n s : ℕ) : Fin 3 → ℚ :=
  ![rhin5RatPart n s 15 16, rhin5RatPart n s 16 18, rhin5RatPart n s 18 20]

/-- The 3 real lobe integrals `I_{n, s, j} = ∫_{r_j}^{r_{j+1}} R_{n, s}(w) / w^{10n + 1} dw`. -/
noncomputable def rhin5Int (n s : ℕ) (j : Fin 3) : ℝ :=
  polyLobInt ((rhin5Poly n s).map (Int.castRingHom ℝ)) (10 * n)
    (rhin5Nodes j.castSucc) (rhin5Nodes j.succ)

private theorem rhin5Nodes_pos0 : (0 : ℝ) < rhin5Nodes 0 := by
  dsimp only [rhin5Nodes]; norm_num

private theorem rhin5Nodes_strictMono : StrictMono rhin5Nodes := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [rhin5Nodes] <;> norm_num

private theorem rhin5Poly_natDegree_le (n s : ℕ) : (rhin5Poly n s).natDegree ≤ 23 * n + s := by
  have hlin : ∀ (r : ℤ) (e : ℕ), ((X - C r) ^ e).natDegree ≤ e := fun r e =>
    le_trans natDegree_pow_le (by simpa using Nat.mul_le_mul_left e (natDegree_X_sub_C_le r))
  unfold rhin5Poly
  have h1 := le_trans natDegree_mul_le (Nat.add_le_add (hlin 18 s) (le_trans natDegree_mul_le
    (Nat.add_le_add (le_trans natDegree_mul_le (Nat.add_le_add (le_trans natDegree_mul_le
      (Nat.add_le_add (hlin 15 (4 * n)) (hlin 16 (5 * n)))) (hlin 18 (8 * n)))) (hlin 20 (6 * n)))))
  omega

private theorem rhin5Poly_map_eq_shifted (n : ℕ) (s : Fin 4) :
    (rhin5Poly n s.1).map (Int.castRingHom ℝ) = shiftedNodePoly rhin5Nodes (rhin5Exps n) 18 s := by
  unfold rhin5Poly shiftedNodePoly
  rw [Fin.prod_univ_four]
  simp only [rhin5Nodes, rhin5Exps, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X, Polynomial.map_ofNat, map_ofNat]

private theorem rhin5B_cast_eq_polyRatPart (n s : ℕ) (j : Fin 3) :
    (rhin5B n s j : ℝ) =
      polyRatPart ((rhin5Poly n s).map (Int.castRingHom ℝ)) (10 * n)
        (rhin5Nodes j.castSucc) (rhin5Nodes j.succ) := by
  have hdeg : ((rhin5Poly n s).map (Int.castRingHom ℝ)).natDegree ≤ 23 * n + s :=
    le_trans natDegree_map_le (rhin5Poly_natDegree_le n s)
  rw [polyRatPart_eq_sum_range hdeg]
  have hgen : ∀ (a b : ℚ),
      (rhin5RatPart n s a b : ℝ) =
        ∑ m ∈ (Finset.range (23 * n + s + 1)).erase (10 * n),
          ((rhin5Poly n s).map (Int.castRingHom ℝ)).coeff m *
            ((b : ℝ) ^ ((m : ℤ) - (10 * n : ℤ)) - (a : ℝ) ^ ((m : ℤ) - (10 * n : ℤ))) /
            (((m : ℤ) - (10 * n : ℤ) : ℤ) : ℝ) := by
    intro a b
    unfold rhin5RatPart
    rw [Rat.cast_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Polynomial.coeff_map]
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  rcases hj with rfl | rfl | rfl
  · change (rhin5RatPart n s 15 16 : ℝ) = _
    rw [hgen 15 16]
    have h0 : rhin5Nodes (0 : Fin 3).castSucc = 15 ∧ rhin5Nodes (0 : Fin 3).succ = 16 := by simp [rhin5Nodes]
    rw [h0.1, h0.2]; norm_num
  · change (rhin5RatPart n s 16 18 : ℝ) = _
    rw [hgen 16 18]
    have h1 : rhin5Nodes (1 : Fin 3).castSucc = 16 ∧ rhin5Nodes (1 : Fin 3).succ = 18 := by simp [rhin5Nodes]
    rw [h1.1, h1.2]; norm_num
  · change (rhin5RatPart n s 18 20 : ℝ) = _
    rw [hgen 18 20]
    have h2 : rhin5Nodes (2 : Fin 3).castSucc = 18 ∧ rhin5Nodes (2 : Fin 3).succ = 20 := by simp [rhin5Nodes]
    rw [h2.1, h2.2]; norm_num

/-- Exact decomposition `rhin5Int n s j = rhin5Q n s * log(r_{j+1} / r_j) + rhin5B n s j`. -/
theorem rhin5Int_eq (n s : ℕ) (j : Fin 3) :
    rhin5Int n s j =
      (rhin5Q n s : ℝ) * Real.log (rhin5Nodes j.succ / rhin5Nodes j.castSucc) + (rhin5B n s j : ℝ) := by
  have ha : 0 < rhin5Nodes j.castSucc :=
    lt_of_lt_of_le rhin5Nodes_pos0 (rhin5Nodes_strictMono.monotone (Fin.zero_le _))
  have hb : 0 < rhin5Nodes j.succ := lt_trans ha (rhin5Nodes_strictMono Fin.castSucc_lt_succ)
  unfold rhin5Int
  rw [polyLobInt_eq _ (10 * n) ha hb, Polynomial.coeff_map, eq_intCast, ← rhin5B_cast_eq_polyRatPart]
  rfl

/-! #### 2A. Exact Prime-Power Clearing & Zero-Extra-Denominator Integrality -/

/-- Elementary `p`-adic valuation lower bound on coefficients of `(X - C r)^e`:
if `p ^ v ∣ r`, then `p ^ (v * (e - j)) ∣ ((X - C r) ^ e).coeff j` for all `j : ℕ`. -/
private theorem pow_dvd_coeff_X_sub_C_pow {p r : ℤ} {v : ℕ} (hpr : p ^ v ∣ r) :
    ∀ (e j : ℕ), p ^ (v * (e - j)) ∣ ((X - C r) ^ e).coeff j
  | 0, j => by simp
  | e + 1, j => by
      rw [pow_succ', sub_mul, coeff_sub, coeff_C_mul]
      cases j with
      | zero =>
          rw [coeff_X_mul_zero, zero_sub, dvd_neg]
          have ih0 := pow_dvd_coeff_X_sub_C_pow hpr e 0
          have hmul := mul_dvd_mul hpr ih0
          rw [← pow_add] at hmul
          have hexp : v * (e + 1 - 0) = v + v * (e - 0) := by
            rw [Nat.sub_zero, Nat.sub_zero, Nat.mul_succ]; omega
          rwa [hexp]
      | succ j' =>
          rw [coeff_X_mul]
          have h1 : p ^ (v * (e + 1 - (j' + 1))) ∣ ((X - C r) ^ e).coeff j' := by
            have := pow_dvd_coeff_X_sub_C_pow hpr e j'
            rwa [show e + 1 - (j' + 1) = e - j' by omega]
          have h2 : p ^ (v * (e + 1 - (j' + 1))) ∣ r * ((X - C r) ^ e).coeff (j' + 1) := by
            have ih1 := pow_dvd_coeff_X_sub_C_pow hpr e (j' + 1)
            have hmul := mul_dvd_mul hpr ih1
            rw [← pow_add] at hmul
            refine dvd_trans (pow_dvd_pow p ?_) hmul
            by_cases hle : j' + 1 ≤ e
            · have : v * (e + 1 - (j' + 1)) = v + v * (e - (j' + 1)) := by
                have heq : e - j' = 1 + (e - (j' + 1)) := by omega
                rw [show e + 1 - (j' + 1) = e - j' by omega, heq, mul_add, mul_one]
              omega
            · have : e - j' ≤ 1 := by omega
              rw [show e + 1 - (j' + 1) = e - j' by omega]
              calc v * (e - j') ≤ v * 1 := Nat.mul_le_mul_left v this
                _ = v := Nat.mul_one v
                _ ≤ v + v * (e - (j' + 1)) := Nat.le_add_right _ _
          exact dvd_sub h1 h2

/-- Weighted convolution lemma: if `p^(E₁ - w₁*j) ∣ f.coeff j` and `p^(E₂ - w₂*j) ∣ g.coeff j`
with `w₁, w₂ ≤ W`, then `p^((E₁ + E₂) - W*m) ∣ (f * g).coeff m`. -/
private theorem pow_dvd_coeff_mul_weighted {p : ℤ} {f g : ℤ[X]} {E₁ E₂ w₁ w₂ W : ℕ}
    (hw₁ : w₁ ≤ W) (hw₂ : w₂ ≤ W)
    (hf : ∀ j, p ^ (E₁ - w₁ * j) ∣ f.coeff j) (hg : ∀ j, p ^ (E₂ - w₂ * j) ∣ g.coeff j)
    (m : ℕ) : p ^ (E₁ + E₂ - W * m) ∣ (f * g).coeff m := by
  rw [coeff_mul]
  refine Finset.dvd_sum fun ab hab => ?_
  have hsum : ab.1 + ab.2 = m := Finset.mem_antidiagonal.mp hab
  have hmul := mul_dvd_mul (hf ab.1) (hg ab.2)
  rw [← pow_add] at hmul
  refine dvd_trans (pow_dvd_pow p ?_) hmul
  have h1 : w₁ * ab.1 ≤ W * ab.1 := Nat.mul_le_mul_right ab.1 hw₁
  have h2 : w₂ * ab.2 ≤ W * ab.2 := Nat.mul_le_mul_right ab.2 hw₂
  have h3 : W * m = W * ab.1 + W * ab.2 := by rw [← hsum, mul_add]
  omega

/-- Exact `2, 3, 5`-adic clearing on every coefficient `m ≤ 10 * n` of `rhin5Poly n s`:
`2^(4*(10n - m))`, `3^(2*(10n - m))`, and `5^(10n - m)` all divide `(rhin5Poly n s).coeff m`. -/
theorem rhin5Poly_coeff_prime_pow_dvd (n s m : ℕ) (hm : m ≤ 10 * n) :
    (2 : ℤ) ^ (4 * (10 * n - m)) ∣ (rhin5Poly n s).coeff m ∧
    (3 : ℤ) ^ (2 * (10 * n - m)) ∣ (rhin5Poly n s).coeff m ∧
    (5 : ℤ) ^ (10 * n - m) ∣ (rhin5Poly n s).coeff m := by
  have hpoly : rhin5Poly n s =
      ((X - C 15) ^ (4 * n) * (X - C 16) ^ (5 * n)) * ((X - C 18) ^ (8 * n + s) * (X - C 20) ^ (6 * n)) := by
    unfold rhin5Poly; rw [pow_add]; ring
  rw [hpoly]
  have hlin : ∀ (p r : ℤ) (v e j : ℕ), p ^ v ∣ r → p ^ (v * e - v * j) ∣ ((X - C r) ^ e).coeff j := by
    intro p r v e j hpr
    have h := pow_dvd_coeff_X_sub_C_pow hpr e j
    rwa [Nat.mul_sub_left_distrib] at h
  refine ⟨?_, ?_, ?_⟩
  · -- `p = 2, W = 4`: weights `(0, 4, 1, 2)`, total `0 + 20n + (8n + s) + 12n = 40n + s`!
    have h15 : ∀ j, (2 : ℤ) ^ (0 - 0 * j) ∣ ((X - C (15 : ℤ)) ^ (4 * n)).coeff j := fun j => by simp
    have h16 : ∀ j, (2 : ℤ) ^ (20 * n - 4 * j) ∣ ((X - C (16 : ℤ)) ^ (5 * n)).coeff j := fun j => by
      have := hlin 2 16 4 (5 * n) j (by norm_num)
      rwa [show 4 * (5 * n) = 20 * n by omega] at this
    have h18 : ∀ j, (2 : ℤ) ^ ((8 * n + s) - 1 * j) ∣ ((X - C (18 : ℤ)) ^ (8 * n + s)).coeff j := fun j => by
      have := hlin 2 18 1 (8 * n + s) j (by norm_num)
      rwa [one_mul] at this
    have h20 : ∀ j, (2 : ℤ) ^ (12 * n - 2 * j) ∣ ((X - C (20 : ℤ)) ^ (6 * n)).coeff j := fun j => by
      have := hlin 2 20 2 (6 * n) j (by norm_num)
      rwa [show 2 * (6 * n) = 12 * n by omega] at this
    have hL := pow_dvd_coeff_mul_weighted (W := 4) (by omega) (by omega) h15 h16
    have hR := pow_dvd_coeff_mul_weighted (W := 4) (by omega) (by omega) h18 h20
    have hAll := pow_dvd_coeff_mul_weighted (W := 4) le_rfl le_rfl hL hR m
    exact dvd_trans (pow_dvd_pow 2 (by omega)) hAll
  · -- `p = 3, W = 2`: weights `(1, 0, 2, 0)`, total `4n + 0 + (16n + 2s) + 0 = 20n + 2s`!
    have h15 : ∀ j, (3 : ℤ) ^ (4 * n - 1 * j) ∣ ((X - C (15 : ℤ)) ^ (4 * n)).coeff j := fun j => by
      have := hlin 3 15 1 (4 * n) j (by norm_num)
      rwa [one_mul] at this
    have h16 : ∀ j, (3 : ℤ) ^ (0 - 0 * j) ∣ ((X - C (16 : ℤ)) ^ (5 * n)).coeff j := fun j => by simp
    have h18 : ∀ j, (3 : ℤ) ^ (2 * (8 * n + s) - 2 * j) ∣ ((X - C (18 : ℤ)) ^ (8 * n + s)).coeff j := fun j =>
      hlin 3 18 2 (8 * n + s) j (by norm_num)
    have h20 : ∀ j, (3 : ℤ) ^ (0 - 0 * j) ∣ ((X - C (20 : ℤ)) ^ (6 * n)).coeff j := fun j => by simp
    have hL := pow_dvd_coeff_mul_weighted (W := 2) (by omega) (by omega) h15 h16
    have hR := pow_dvd_coeff_mul_weighted (W := 2) (by omega) (by omega) h18 h20
    have hAll := pow_dvd_coeff_mul_weighted (W := 2) le_rfl le_rfl hL hR m
    exact dvd_trans (pow_dvd_pow 3 (by omega)) hAll
  · -- `p = 5, W = 1`: weights `(1, 0, 0, 1)`, total `4n + 0 + 0 + 6n = 10n`!
    have h15 : ∀ j, (5 : ℤ) ^ (4 * n - 1 * j) ∣ ((X - C (15 : ℤ)) ^ (4 * n)).coeff j := fun j => by
      have := hlin 5 15 1 (4 * n) j (by norm_num)
      rwa [one_mul] at this
    have h16 : ∀ j, (5 : ℤ) ^ (0 - 0 * j) ∣ ((X - C (16 : ℤ)) ^ (5 * n)).coeff j := fun j => by simp
    have h18 : ∀ j, (5 : ℤ) ^ (0 - 0 * j) ∣ ((X - C (18 : ℤ)) ^ (8 * n + s)).coeff j := fun j => by simp
    have h20 : ∀ j, (5 : ℤ) ^ (6 * n - 1 * j) ∣ ((X - C (20 : ℤ)) ^ (6 * n)).coeff j := fun j => by
      have := hlin 5 20 1 (6 * n) j (by norm_num)
      rwa [one_mul] at this
    have hL := pow_dvd_coeff_mul_weighted (W := 1) le_rfl (by omega) h15 h16
    have hR := pow_dvd_coeff_mul_weighted (W := 1) (by omega) le_rfl h18 h20
    have hAll := pow_dvd_coeff_mul_weighted (W := 1) le_rfl le_rfl hL hR m
    exact dvd_trans (pow_dvd_pow 5 (by omega)) hAll

private theorem rhin5Poly_coeff_node_pow_dvd (n s m : ℕ) (hm : m ≤ 10 * n) :
    (15 : ℤ) ^ (10 * n - m) ∣ (rhin5Poly n s).coeff m ∧
    (16 : ℤ) ^ (10 * n - m) ∣ (rhin5Poly n s).coeff m ∧
    (18 : ℤ) ^ (10 * n - m) ∣ (rhin5Poly n s).coeff m ∧
    (20 : ℤ) ^ (10 * n - m) ∣ (rhin5Poly n s).coeff m := by
  obtain ⟨h2, h3, h5⟩ := rhin5Poly_coeff_prime_pow_dvd n s m hm
  set k : ℕ := 10 * n - m
  have hcop23 : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
  have hcop25 : IsCoprime (2 : ℤ) 5 := ⟨-2, 1, by norm_num⟩
  have hcop35 : IsCoprime (3 : ℤ) 5 := ⟨2, -1, by norm_num⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h3' : (3 : ℤ) ^ k ∣ (rhin5Poly n s).coeff m := dvd_trans (pow_dvd_pow 3 (by omega)) h3
    have hmul := (hcop35.pow (m := k) (n := k)).mul_dvd h3' h5
    rwa [← mul_pow, show (3 : ℤ) * 5 = 15 by norm_num] at hmul
  · rwa [show (16 : ℤ) ^ k = (2 : ℤ) ^ (4 * k) by rw [pow_mul]; norm_num]
  · have h2' : (2 : ℤ) ^ k ∣ (rhin5Poly n s).coeff m := dvd_trans (pow_dvd_pow 2 (by omega)) h2
    have hmul := (hcop23.pow (m := k) (n := 2 * k)).mul_dvd h2' h3
    have h18 : (2 : ℤ) ^ k * (3 : ℤ) ^ (2 * k) = (18 : ℤ) ^ k := by
      rw [pow_mul, ← mul_pow]; norm_num
    rwa [h18] at hmul
  · have h2' : (2 : ℤ) ^ (2 * k) ∣ (rhin5Poly n s).coeff m := dvd_trans (pow_dvd_pow 2 (by omega)) h2
    have hmul := (hcop25.pow (m := 2 * k) (n := k)).mul_dvd h2' h5
    have h20 : (2 : ℤ) ^ (2 * k) * (5 : ℤ) ^ k = (20 : ℤ) ^ k := by
      rw [pow_mul, ← mul_pow]; norm_num
    rwa [h20] at hmul

/-- **Theorem 2.1 (`lcmUpTo_mul_rhin5B_int`) — Exact Zero-Extra-Denominator Integrality**:
for EVERY `n, s : ℕ` and EVERY lobe `j : Fin 3`, `lcmUpTo (13 * n + s) * rhin5B n s j` is an EXACT INTEGER! -/
theorem lcmUpTo_mul_rhin5B_int (n s : ℕ) (j : Fin 3) :
    ∃ z : ℤ, (lcmUpTo (13 * n + s) : ℚ) * rhin5B n s j = (z : ℚ) := by
  have hterm_int : ∀ (a b : ℤ),
      (a = 15 ∨ a = 16 ∨ a = 18 ∨ a = 20) →
      (b = 15 ∨ b = 16 ∨ b = 18 ∨ b = 20) →
      ∃ z : ℤ, (lcmUpTo (13 * n + s) : ℚ) * rhin5RatPart n s a b = (z : ℚ) := by
    intro a b ha hb
    unfold rhin5RatPart
    rw [Finset.mul_sum]
    suffices hall : ∀ m ∈ (Finset.range (23 * n + s + 1)).erase (10 * n),
        ∃ z : ℤ, (lcmUpTo (13 * n + s) : ℚ) *
          (((rhin5Poly n s).coeff m : ℚ) *
            ((b : ℚ) ^ ((m : ℤ) - (10 * n : ℤ)) - (a : ℚ) ^ ((m : ℤ) - (10 * n : ℤ))) /
            (((m : ℤ) - (10 * n : ℤ) : ℤ) : ℚ)) = (z : ℚ) by
      choose f hf using hall
      refine ⟨∑ m ∈ (Finset.range (23 * n + s + 1)).erase (10 * n),
        if hm : m ∈ (Finset.range (23 * n + s + 1)).erase (10 * n) then f m hm else 0, ?_⟩
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      simp only [hm, ↓reduceDIte]
      exact hf m hm
    intro m hm
    have hne : m ≠ 10 * n := (Finset.mem_erase.mp hm).1
    have hlt : m ≤ 23 * n + s := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hm).2)
    have hnode_dvd : ∀ (r : ℤ), (r = 15 ∨ r = 16 ∨ r = 18 ∨ r = 20) → m ≤ 10 * n →
        r ^ (10 * n - m) ∣ (rhin5Poly n s).coeff m := by
      intro r hr hmle
      obtain ⟨h15, h16, h18, h20⟩ := rhin5Poly_coeff_node_pow_dvd n s m hmle
      rcases hr with rfl | rfl | rfl | rfl <;> assumption
    have hnode_ne : ∀ (r : ℤ), (r = 15 ∨ r = 16 ∨ r = 18 ∨ r = 20) → (r : ℚ) ≠ 0 := by
      intro r hr; rcases hr with rfl | rfl | rfl | rfl <;> norm_num
    by_cases hgt : 10 * n < m
    · set d : ℕ := m - 10 * n
      have hd1 : 1 ≤ d := by omega
      have hdM : d ≤ 13 * n + s := by omega
      obtain ⟨q, hq⟩ := dvd_lcmUpTo hd1 hdM
      have hexp : (m : ℤ) - (10 * n : ℤ) = (d : ℤ) := by omega
      refine ⟨(q : ℤ) * ((rhin5Poly n s).coeff m * (b ^ d - a ^ d)), ?_⟩
      rw [hexp, zpow_natCast, zpow_natCast]
      have hqQ : (lcmUpTo (13 * n + s) : ℚ) = (d : ℚ) * (q : ℚ) := by exact_mod_cast hq
      have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hqQ]; push_cast; field_simp [hdQ]
    · have hmle : m < 10 * n := by omega
      set d : ℕ := 10 * n - m
      have hd1 : 1 ≤ d := by omega
      have hdM : d ≤ 13 * n + s := by omega
      obtain ⟨q, hq⟩ := dvd_lcmUpTo hd1 hdM
      obtain ⟨qa, hqa⟩ := hnode_dvd a ha hmle.le
      obtain ⟨qb, hqb⟩ := hnode_dvd b hb hmle.le
      have hexp : (m : ℤ) - (10 * n : ℤ) = -(d : ℤ) := by omega
      refine ⟨-((q : ℤ) * (qb - qa)), ?_⟩
      rw [hexp, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      have hqQ : (lcmUpTo (13 * n + s) : ℚ) = (d : ℚ) * (q : ℚ) := by exact_mod_cast hq
      have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have haQ : (a : ℚ) ^ d ≠ 0 := pow_ne_zero d (hnode_ne a ha)
      have hbQ : (b : ℚ) ^ d ≠ 0 := pow_ne_zero d (hnode_ne b hb)
      have hqaQ : ((rhin5Poly n s).coeff m : ℚ) = (a : ℚ) ^ d * (qa : ℚ) := by exact_mod_cast hqa
      have hqbQ : ((rhin5Poly n s).coeff m : ℚ) = (b : ℚ) ^ d * (qb : ℚ) := by exact_mod_cast hqb
      have hdiff : ((rhin5Poly n s).coeff m : ℚ) * (((b : ℚ) ^ d)⁻¹ - ((a : ℚ) ^ d)⁻¹) = (qb : ℚ) - (qa : ℚ) := by
        rw [mul_sub]
        have h1 : ((rhin5Poly n s).coeff m : ℚ) * ((b : ℚ) ^ d)⁻¹ = (qb : ℚ) := by
          rw [hqbQ, mul_comm ((b : ℚ) ^ d) (qb : ℚ), mul_assoc, mul_inv_cancel₀ hbQ, mul_one]
        have h2 : ((rhin5Poly n s).coeff m : ℚ) * ((a : ℚ) ^ d)⁻¹ = (qa : ℚ) := by
          rw [hqaQ, mul_comm ((a : ℚ) ^ d) (qa : ℚ), mul_assoc, mul_inv_cancel₀ haQ, mul_one]
        linarith only [h1, h2]
      rw [hdiff, hqQ]; push_cast; field_simp [hdQ]
  fin_cases j
  · exact hterm_int 15 16 (by omega) (by omega)
  · exact hterm_int 16 18 (by omega) (by omega)
  · exact hterm_int 18 20 (by omega) (by omega)

/-! #### 2B. Exact Unimodular `SL_3(ℤ)` Log Basis -/

/-- **Theorem 2.2 (`sl3_log235_basis`) — Unimodular `SL_3(ℤ)` Basis Relating `L₁, L₂, L₃` and `log 2, log 3, log 5`**:
with `L₁ = log(16/15)`, `L₂ = log(18/16)`, `L₃ = log(20/18)`:
`log 2 = 2 L₁ + 3 L₂ + 2 L₃`, `log 3 = 3 L₁ + 5 L₂ + 3 L₃`, `log 5 = 4 L₁ + 7 L₂ + 5 L₃`,
and the transition matrix has determinant `+1`. -/
theorem sl3_log235_basis :
    (2 * Real.log (16 / 15 : ℝ) + 3 * Real.log (18 / 16 : ℝ) + 2 * Real.log (20 / 18 : ℝ) = Real.log 2) ∧
    (3 * Real.log (16 / 15 : ℝ) + 5 * Real.log (18 / 16 : ℝ) + 3 * Real.log (20 / 18 : ℝ) = Real.log 3) ∧
    (4 * Real.log (16 / 15 : ℝ) + 7 * Real.log (18 / 16 : ℝ) + 5 * Real.log (20 / 18 : ℝ) = Real.log 5) ∧
    (Matrix.det (Matrix.of ![![(2 : ℤ), 3, 2], ![3, 5, 3], ![4, 7, 5]]) = 1) := by
  have h15 : Real.log 15 = Real.log 3 + Real.log 5 := by
    rw [show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have h18 : Real.log 18 = Real.log 2 + 2 * Real.log 3 := by
    rw [show (18 : ℝ) = 2 * 3 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have h20 : Real.log 20 = 2 * Real.log 2 + Real.log 5 := by
    rw [show (20 : ℝ) = 2 ^ 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have hL1 : Real.log (16 / 15 : ℝ) = 4 * Real.log 2 - Real.log 3 - Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num), h16, h15]; ring
  have hL2 : Real.log (18 / 16 : ℝ) = -3 * Real.log 2 + 2 * Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), h18, h16]; ring
  have hL3 : Real.log (20 / 18 : ℝ) = Real.log 2 - 2 * Real.log 3 + Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num), h20, h18]; ring
  refine ⟨by rw [hL1, hL2, hL3]; ring, by rw [hL1, hL2, hL3]; ring, by rw [hL1, hL2, hL3]; ring, ?_⟩
  rw [Matrix.det_fin_three]; norm_num

/-! #### 2C. Strict Concavity, Lobe Maxima (`M_rat = 601 / 10^10`), & MVT Integral Bounds -/

/-- Exact rational upper bound `M_rat := 601 / 10^10` (`6.01 × 10^(-8)`, beats `e^(-16.6308)`). -/
def rhin5MRat : ℚ := 601 / 10 ^ 10

/-- Exact rational saddle upper bound `Q_rat := 101 * 10^21` (`1.01 × 10^23`, at `t = 27 / 2`). -/
def rhin5QRat : ℚ := 101 * 10 ^ 21

/-- Strict concavity helper: `g₅(x) = 4/(x-15) + 5/(x-16) + 8/(x-18) + 6/(x-20) - 10/x`
is strictly decreasing on each of the 3 open lobes `(15, 16)`, `(16, 18)`, `(18, 20)`. -/
private theorem rhin5_g_strictAnti {a b x y : ℝ}
    (hcase : (a = 15 ∧ b = 16) ∨ (a = 16 ∧ b = 18) ∨ (a = 18 ∧ b = 20))
    (hx : a < x) (hxy : x < y) (hy : y < b) :
    (4 / (y - 15) + 5 / (y - 16) + 8 / (y - 18) + 6 / (y - 20) - 10 / y) <
      (4 / (x - 15) + 5 / (x - 16) + 8 / (x - 18) + 6 / (x - 20) - 10 / x) := by
  have hx15 : x - 15 ≠ 0 := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  have hy15 : y - 15 ≠ 0 := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  have hx16 : x - 16 ≠ 0 := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  have hy16 : y - 16 ≠ 0 := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  have hx18 : x - 18 ≠ 0 := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  have hy18 : y - 18 ≠ 0 := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  have hx20 : x - 20 ≠ 0 := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  have hy20 : y - 20 ≠ 0 := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  have hx0 : x ≠ 0 := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  have hy0 : y ≠ 0 := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  have hdiff : (4 / (x - 15) + 5 / (x - 16) + 8 / (x - 18) + 6 / (x - 20) - 10 / x) -
      (4 / (y - 15) + 5 / (y - 16) + 8 / (y - 18) + 6 / (y - 20) - 10 / y) =
      (y - x) * (4 / ((x - 15) * (y - 15)) + 5 / ((x - 16) * (y - 16)) +
        8 / ((x - 18) * (y - 18)) + 6 / ((x - 20) * (y - 20)) - 10 / (x * y)) := by
    field_simp [hx15, hy15, hx16, hy16, hx18, hy18, hx20, hy20, hx0, hy0]; ring
  have hbr : 0 < 4 / ((x - 15) * (y - 15)) + 5 / ((x - 16) * (y - 16)) +
      8 / ((x - 18) * (y - 18)) + 6 / ((x - 20) * (y - 20)) - 10 / (x * y) := by
    have h15p : 0 < (x - 15) * (y - 15) := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> nlinarith
    have h16p : 0 < (x - 16) * (y - 16) := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> nlinarith
    have h18p : 0 < (x - 18) * (y - 18) := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> nlinarith
    have h20p : 0 < (x - 20) * (y - 20) := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> nlinarith
    have hxy_p : 0 < x * y := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> nlinarith
    have h10 : 10 / (x * y) < 1 := by
      rw [div_lt_iff₀ hxy_p]; rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> nlinarith
    have ht1 : 0 < 4 / ((x - 15) * (y - 15)) := div_pos (by norm_num) h15p
    have ht2 : 0 < 5 / ((x - 16) * (y - 16)) := div_pos (by norm_num) h16p
    have ht3 : 0 < 8 / ((x - 18) * (y - 18)) := div_pos (by norm_num) h18p
    have ht4 : 0 < 6 / ((x - 20) * (y - 20)) := div_pos (by norm_num) h20p
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hdom : 4 < 4 / ((x - 15) * (y - 15)) := by rw [lt_div_iff₀ h15p]; nlinarith
      linarith only [hdom, ht2, ht3, ht4, h10]
    · have hdom : 5 / 4 < 5 / ((x - 16) * (y - 16)) := by
        rw [div_lt_div_iff₀ (by norm_num) h16p]; nlinarith
      linarith only [ht1, hdom, ht3, ht4, h10]
    · have hdom : 2 < 8 / ((x - 18) * (y - 18)) := by rw [lt_div_iff₀ h18p]; nlinarith
      linarith only [ht1, ht2, hdom, ht4, h10]
  have hpos : 0 < (4 / (x - 15) + 5 / (x - 16) + 8 / (x - 18) + 6 / (x - 20) - 10 / x) -
      (4 / (y - 15) + 5 / (y - 16) + 8 / (y - 18) + 6 / (y - 20) - 10 / y) := by
    rw [hdiff]; exact mul_pos (by linarith only [hxy]) hbr
  linarith only [hpos]

/-- Helper: log-concavity maximum reduction on any open lobe `(a, b)` with bracket `a < w₁ < w₂ < b`. -/
private theorem rhin5_lobe_bound_of_bracket {a b w₁ w₂ : ℝ}
    (hcase : (a = 15 ∧ b = 16) ∨ (a = 16 ∧ b = 18) ∨ (a = 18 ∧ b = 20))
    (haw₁ : a < w₁) (hw₁₂ : w₁ < w₂) (hw₂b : w₂ < b)
    (hg1 : 0 < 4 / (w₁ - 15) + 5 / (w₁ - 16) + 8 / (w₁ - 18) + 6 / (w₁ - 20) - 10 / w₁)
    (hg2 : 4 / (w₂ - 15) + 5 / (w₂ - 16) + 8 / (w₂ - 18) + 6 / (w₂ - 20) - 10 / w₂ < 0)
    (hbox : ∀ w : ℝ, w₁ ≤ w → w ≤ w₂ →
      |w - 15| ^ 4 * |w - 16| ^ 5 * |w - 18| ^ 8 * |w - 20| ^ 6 / w ^ 10 ≤ (rhin5MRat : ℝ)) :
    ∀ {w : ℝ}, a ≤ w → w ≤ b →
      |w - 15| ^ 4 * |w - 16| ^ 5 * |w - 18| ^ 8 * |w - 20| ^ 6 / w ^ 10 ≤ (rhin5MRat : ℝ) := by
  intro w haw hwb
  by_cases hbd : w = a ∨ w = b
  · rcases hbd with rfl | rfl <;> rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (unfold rhin5MRat; push_cast; norm_num)
  have haw' : a < w := lt_of_le_of_ne haw (Ne.symm (mt Or.inl hbd))
  have hwb' : w < b := lt_of_le_of_ne hwb (mt Or.inr hbd)
  set L : ℝ → ℝ := fun x =>
    4 * Real.log |x - 15| + 5 * Real.log |x - 16| + 8 * Real.log |x - 18| + 6 * Real.log |x - 20| - 10 * Real.log x
  set g : ℝ → ℝ := fun x => 4 / (x - 15) + 5 / (x - 16) + 8 / (x - 18) + 6 / (x - 20) - 10 / x
  have hL_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt L (g x) x := by
    intro x hx
    have hlog_abs : ∀ (r c : ℝ), x - r ≠ 0 → HasDerivAt (fun u : ℝ => c * Real.log |u - r|) (c / (x - r)) x := by
      intro r c hne
      have hd : HasDerivAt (fun u : ℝ => u - r) 1 x := (hasDerivAt_id x).sub_const r
      have h1 : HasDerivAt (fun u : ℝ => Real.log (u - r)) (1 / (x - r)) x := by
        simpa using hd.log hne
      have heq : (fun u : ℝ => c * Real.log |u - r|) = (fun u : ℝ => c * Real.log (u - r)) := by
        funext u; simp [Real.log_abs]
      rw [heq]
      have h2 := h1.const_mul c
      convert h2 using 1; ring
    have h15 : x - 15 ≠ 0 := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith [hx.1, hx.2]
    have h16 : x - 16 ≠ 0 := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith [hx.1, hx.2]
    have h18 : x - 18 ≠ 0 := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith [hx.1, hx.2]
    have h20 : x - 20 ≠ 0 := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith [hx.1, hx.2]
    have h0 : x ≠ 0 := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith [hx.1, hx.2]
    have hlog0 : HasDerivAt (fun u : ℝ => 10 * Real.log u) (10 / x) x := by
      have := (Real.hasDerivAt_log h0).const_mul 10; convert this using 1; ring
    exact ((((hlog_abs 15 4 h15).add (hlog_abs 16 5 h16)).add (hlog_abs 18 8 h18)).add
      (hlog_abs 20 6 h20)).sub hlog0
  have hexpL : ∀ x ∈ Set.Ioo a b,
      Real.exp (L x) = |x - 15| ^ 4 * |x - 16| ^ 5 * |x - 18| ^ 8 * |x - 20| ^ 6 / x ^ 10 := by
    intro x hx
    have h15 : 0 < |x - 15| := abs_pos.mpr (by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith [hx.1, hx.2])
    have h16 : 0 < |x - 16| := abs_pos.mpr (by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith [hx.1, hx.2])
    have h18 : 0 < |x - 18| := abs_pos.mpr (by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith [hx.1, hx.2])
    have h20 : 0 < |x - 20| := abs_pos.mpr (by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith [hx.1, hx.2])
    have h0 : 0 < x := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith [hx.1, hx.2]
    dsimp only [L]
    rw [Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_add,
      show (4 : ℝ) * Real.log |x - 15| = ((4 : ℕ) : ℝ) * Real.log |x - 15| by norm_num,
      show (5 : ℝ) * Real.log |x - 16| = ((5 : ℕ) : ℝ) * Real.log |x - 16| by norm_num,
      show (8 : ℝ) * Real.log |x - 18| = ((8 : ℕ) : ℝ) * Real.log |x - 18| by norm_num,
      show (6 : ℝ) * Real.log |x - 20| = ((6 : ℕ) : ℝ) * Real.log |x - 20| by norm_num,
      show (10 : ℝ) * Real.log x = ((10 : ℕ) : ℝ) * Real.log x by norm_num,
      Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log h15, Real.exp_log h16, Real.exp_log h18, Real.exp_log h20, Real.exp_log h0]
  by_cases hw1 : w < w₁
  · have hcont : ContinuousOn L (Set.Icc w w₁) := fun x hx =>
      (hL_deriv x ⟨lt_of_lt_of_le haw' hx.1, lt_of_le_of_lt hx.2 (lt_trans hw₁₂ hw₂b)⟩).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope L g hw1 hcont fun x hx =>
      hL_deriv x ⟨lt_trans haw' hx.1, lt_trans hx.2 (lt_trans hw₁₂ hw₂b)⟩
    have hgξ : 0 < g ξ := lt_trans hg1 (rhin5_g_strictAnti hcase (lt_trans haw' hξ.1) hξ.2 (lt_trans hw₁₂ hw₂b))
    have hLle : L w ≤ L w₁ := by
      have hpos : 0 < (L w₁ - L w) / (w₁ - w) := hslope.symm ▸ hgξ
      have := (div_pos_iff_of_pos_right (by linarith only [hw1])).mp hpos
      linarith only [this]
    rw [← hexpL w ⟨haw', hwb'⟩]
    refine le_trans (Real.exp_le_exp.mpr hLle) ?_
    rw [hexpL w₁ ⟨haw₁, lt_trans hw₁₂ hw₂b⟩]
    exact hbox w₁ le_rfl hw₁₂.le
  · push Not at hw1
    by_cases hw2 : w₂ < w
    · have hcont : ContinuousOn L (Set.Icc w₂ w) := fun x hx =>
        (hL_deriv x ⟨lt_of_lt_of_le (lt_trans haw₁ hw₁₂) hx.1, lt_of_le_of_lt hx.2 hwb'⟩).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope L g hw2 hcont fun x hx =>
        hL_deriv x ⟨lt_trans (lt_trans haw₁ hw₁₂) hx.1, lt_trans hx.2 hwb'⟩
      have hgξ : g ξ < 0 := lt_trans (rhin5_g_strictAnti hcase (lt_trans haw₁ hw₁₂) hξ.1 (lt_trans hξ.2 hwb')) hg2
      have hLle : L w ≤ L w₂ := by
        have hneg : (L w - L w₂) / (w - w₂) < 0 := hslope.symm ▸ hgξ
        have := (div_neg_iff.mp hneg).resolve_left (by intro h; linarith only [h.2, hw2])
        linarith only [this.1]
      rw [← hexpL w ⟨haw', hwb'⟩]
      refine le_trans (Real.exp_le_exp.mpr hLle) ?_
      rw [hexpL w₂ ⟨lt_trans haw₁ hw₁₂, hw₂b⟩]
      exact hbox w₂ hw₁₂.le le_rfl
    · push Not at hw2
      exact hbox w hw1 hw2

/-- **Theorem 2.3 (`rhin5_lobe_bound`) — Uniform Global Supremum Bound `≤ 601 / 10^10` on ALL 3 Lobes `[15, 20]`**. -/
theorem rhin5_lobe_bound {w : ℝ} (hw15 : 15 ≤ w) (hw20 : w ≤ 20) :
    |w - 15| ^ 4 * |w - 16| ^ 5 * |w - 18| ^ 8 * |w - 20| ^ 6 / w ^ 10 ≤ (rhin5MRat : ℝ) := by
  by_cases h16 : w ≤ 16
  · refine rhin5_lobe_bound_of_bracket (Or.inl ⟨rfl, rfl⟩)
      (w₁ := 153244 / 10000) (w₂ := 153246 / 10000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ hw15 h16
    intro x hx1 hx2
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    have hnn1 : 0 ≤ x - 15 := by linarith
    have hnn2 : 0 ≤ -(x - 16) := by linarith
    have hnn3 : 0 ≤ -(x - 18) := by linarith
    have hnn4 : 0 ≤ -(x - 20) := by linarith
    have hnum : (x - 15) ^ 4 * (-(x - 16)) ^ 5 * (-(x - 18)) ^ 8 * (-(x - 20)) ^ 6 ≤
        ((153246 / 10000 : ℝ) - 15) ^ 4 * (16 - 153244 / 10000) ^ 5 *
          (18 - 153244 / 10000) ^ 8 * (20 - 153244 / 10000) ^ 6 := by
      gcongr <;> linarith
    have hden : (153244 / 10000 : ℝ) ^ 10 ≤ x ^ 10 := by gcongr
    have hdiv : (x - 15) ^ 4 * (-(x - 16)) ^ 5 * (-(x - 18)) ^ 8 * (-(x - 20)) ^ 6 / x ^ 10 ≤
        ((153246 / 10000 : ℝ) - 15) ^ 4 * (16 - 153244 / 10000) ^ 5 *
          (18 - 153244 / 10000) ^ 8 * (20 - 153244 / 10000) ^ 6 / (153244 / 10000) ^ 10 :=
      div_le_div₀ (by positivity) hnum (by positivity) hden
    exact le_trans hdiv (by unfold rhin5MRat; push_cast; norm_num)
  · by_cases h18 : w ≤ 18
    · refine rhin5_lobe_bound_of_bracket (Or.inr (Or.inl ⟨rfl, rfl⟩))
        (w₁ := 167 / 10) (w₂ := 168 / 10) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) ?_ (le_of_not_ge h16) h18
      intro x hx1 hx2
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      have hnn1 : 0 ≤ x - 15 := by linarith
      have hnn2 : 0 ≤ x - 16 := by linarith
      have hnn3 : 0 ≤ -(x - 18) := by linarith
      have hnn4 : 0 ≤ -(x - 20) := by linarith
      have hnum : (x - 15) ^ 4 * (x - 16) ^ 5 * (-(x - 18)) ^ 8 * (-(x - 20)) ^ 6 ≤
          ((168 / 10 : ℝ) - 15) ^ 4 * (168 / 10 - 16) ^ 5 *
            (18 - 167 / 10) ^ 8 * (20 - 167 / 10) ^ 6 := by
        gcongr <;> linarith
      have hden : (167 / 10 : ℝ) ^ 10 ≤ x ^ 10 := by gcongr
      have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hden
      exact le_trans hdiv (by unfold rhin5MRat; push_cast; norm_num)
    · refine rhin5_lobe_bound_of_bracket (Or.inr (Or.inr ⟨rfl, rfl⟩))
        (w₁ := 192 / 10) (w₂ := 193 / 10) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) ?_ (le_of_not_ge h18) hw20
      intro x hx1 hx2
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
        abs_of_nonpos (by linarith)]
      have hnn1 : 0 ≤ x - 15 := by linarith
      have hnn2 : 0 ≤ x - 16 := by linarith
      have hnn3 : 0 ≤ x - 18 := by linarith
      have hnn4 : 0 ≤ -(x - 20) := by linarith
      have hnum : (x - 15) ^ 4 * (x - 16) ^ 5 * (x - 18) ^ 8 * (-(x - 20)) ^ 6 ≤
          ((193 / 10 : ℝ) - 15) ^ 4 * (193 / 10 - 16) ^ 5 *
            (193 / 10 - 18) ^ 8 * (20 - 192 / 10) ^ 6 := by
        gcongr; linarith
      have hden : (192 / 10 : ℝ) ^ 10 ≤ x ^ 10 := by gcongr
      have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hden
      exact le_trans hdiv (by unfold rhin5MRat; push_cast; norm_num)

/-- **MVT Lobe Integral Exponential Decay Bound**:
for EVERY `n : ℕ`, EVERY `s ≤ 3`, and EVERY lobe `j : Fin 3`,
`|rhin5Int n s j| ≤ (9 / 5 : ℝ) * (rhin5MRat : ℝ) ^ n`. -/
theorem rhin5Int_abs_le (n : ℕ) {s : ℕ} (hs : s ≤ 3) (j : Fin 3) :
    |rhin5Int n s j| ≤ (9 / 5 : ℝ) * (rhin5MRat : ℝ) ^ n := by
  set Q : ℝ[X] := (rhin5Poly n s).map (Int.castRingHom ℝ)
  set a : ℝ := rhin5Nodes j.castSucc
  set b : ℝ := rhin5Nodes j.succ
  have ha15 : 15 ≤ a := by fin_cases j <;> (dsimp only [a, rhin5Nodes]; norm_num)
  have hb20 : b ≤ 20 := by fin_cases j <;> (dsimp only [b, rhin5Nodes]; norm_num)
  have hab : a < b := rhin5Nodes_strictMono Fin.castSucc_lt_succ
  have hcont : ContinuousOn (polyAntideriv Q (10 * n)) (Set.Icc a b) := fun w hw =>
    (hasDerivAt_polyAntideriv Q (10 * n) (by linarith only [ha15, hw.1])).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (polyAntideriv Q (10 * n)) _ hab hcont
    fun w hw => hasDerivAt_polyAntideriv Q (10 * n) (by linarith only [ha15, hw.1])
  have hInt_eq : rhin5Int n s j = (b - a) * (Q.eval ξ / ξ ^ (10 * n + 1)) := by
    unfold rhin5Int polyLobInt
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    have := (eq_div_iff hne).mp hslope
    linarith only [this]
  have hQ_eval : Q.eval ξ =
      (ξ - 18) ^ s * ((ξ - 15) ^ (4 * n) * (ξ - 16) ^ (5 * n) * (ξ - 18) ^ (8 * n) * (ξ - 20) ^ (6 * n)) := by
    dsimp only [Q, rhin5Poly]
    simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, eval_mul, eval_pow, eval_sub]
  have hξ_pos : 0 < ξ := by linarith only [ha15, hξ.1]
  have hfac_abs : |Q.eval ξ / ξ ^ (10 * n + 1)| =
      (|ξ - 18| ^ s / ξ) * (|ξ - 15| ^ 4 * |ξ - 16| ^ 5 * |ξ - 18| ^ 8 * |ξ - 20| ^ 6 / ξ ^ 10) ^ n := by
    rw [hQ_eval, abs_div, abs_pow, abs_of_pos hξ_pos, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_pow, abs_pow, abs_pow, abs_pow, abs_pow, pow_succ, div_pow, mul_pow, mul_pow, mul_pow,
      ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    field_simp [hξ_pos.ne']
  have hξ15 : 15 ≤ ξ := by linarith only [ha15, hξ.1]
  have hξ20 : ξ ≤ 20 := by linarith only [hb20, hξ.2]
  have hlobe := rhin5_lobe_bound hξ15 hξ20
  have hpow_le : (|ξ - 15| ^ 4 * |ξ - 16| ^ 5 * |ξ - 18| ^ 8 * |ξ - 20| ^ 6 / ξ ^ 10) ^ n ≤
      (rhin5MRat : ℝ) ^ n := pow_le_pow_left₀ (by positivity) hlobe n
  have hpref : (b - a) * (|ξ - 18| ^ s / ξ) ≤ 9 / 5 := by
    fin_cases j
    · -- `[15, 16]`: `b - a = 1`, `|ξ - 18| ≤ 3`, `ξ ≥ 15`, `3^s / 15 ≤ 27 / 15 = 9 / 5`
      have ha_eq : a = 15 := by dsimp only [a, rhin5Nodes]; norm_num
      have hb_eq : b = 16 := by dsimp only [b, rhin5Nodes]; norm_num
      rw [ha_eq, hb_eq] at hξ ⊢
      have h18 : |ξ - 18| ≤ 3 := by rw [abs_le]; constructor <;> linarith [hξ.1, hξ.2]
      have h3s : |ξ - 18| ^ s ≤ 3 ^ 3 :=
        le_trans (pow_le_pow_left₀ (abs_nonneg _) h18 s) (pow_le_pow_right₀ (by norm_num) hs)
      have hdiv : |ξ - 18| ^ s / ξ ≤ 27 / 15 :=
        div_le_div₀ (by norm_num) (by linarith only [h3s]) (by norm_num) (by linarith [hξ.1])
      linarith only [hdiv]
    · -- `[16, 18]`: `b - a = 2`, `|ξ - 18| ≤ 2`, `ξ ≥ 16`, `2 * (2^s / 16) ≤ 1 ≤ 9 / 5`
      have ha_eq : a = 16 := by dsimp only [a, rhin5Nodes]; norm_num
      have hb_eq : b = 18 := by dsimp only [b, rhin5Nodes]; norm_num
      rw [ha_eq, hb_eq] at hξ ⊢
      have h18 : |ξ - 18| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hξ.1, hξ.2]
      have h2s : |ξ - 18| ^ s ≤ 2 ^ 3 :=
        le_trans (pow_le_pow_left₀ (abs_nonneg _) h18 s) (pow_le_pow_right₀ (by norm_num) hs)
      have hdiv : |ξ - 18| ^ s / ξ ≤ 8 / 16 :=
        div_le_div₀ (by norm_num) (by linarith only [h2s]) (by norm_num) (by linarith [hξ.1])
      linarith only [hdiv]
    · -- `[18, 20]`: `b - a = 2`, `|ξ - 18| ≤ 2`, `ξ ≥ 18`, `2 * (2^s / 18) ≤ 8 / 9 ≤ 9 / 5`
      have ha_eq : a = 18 := by dsimp only [a, rhin5Nodes]; norm_num
      have hb_eq : b = 20 := by dsimp only [b, rhin5Nodes]; norm_num
      rw [ha_eq, hb_eq] at hξ ⊢
      have h18 : |ξ - 18| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hξ.1, hξ.2]
      have h2s : |ξ - 18| ^ s ≤ 2 ^ 3 :=
        le_trans (pow_le_pow_left₀ (abs_nonneg _) h18 s) (pow_le_pow_right₀ (by norm_num) hs)
      have hdiv : |ξ - 18| ^ s / ξ ≤ 8 / 18 :=
        div_le_div₀ (by norm_num) (by linarith only [h2s]) (by norm_num) (by linarith [hξ.1])
      linarith only [hdiv]
  rw [hInt_eq, abs_mul, abs_of_pos (sub_pos.mpr hab), hfac_abs, ← mul_assoc]
  exact mul_le_mul hpref hpow_le (by positivity) (by norm_num)

/-! #### 2D. Positive-Coefficient Saddle Bound on `|rhin5Q n s|` -/

/-- **Theorem 2.4 (`rhin5Q_abs_le`) — Positive-Coefficient Saddle Bound at `t = 27 / 2`**:
for EVERY `n : ℕ` and EVERY `s ≤ 3`, `|(rhin5Q n s : ℝ)| ≤ (63 / 2)^3 * (rhin5QRat : ℝ) ^ n`. -/
theorem rhin5Q_abs_le (n : ℕ) {s : ℕ} (hs : s ≤ 3) :
    |(rhin5Q n s : ℝ)| ≤ (63 / 2 : ℝ) ^ 3 * (rhin5QRat : ℝ) ^ n := by
  set L : List ℝ :=
    List.replicate s 18 ++ List.replicate (4 * n) 15 ++ List.replicate (5 * n) 16 ++
      List.replicate (8 * n) 18 ++ List.replicate (6 * n) 20
  have hL_pos : ∀ x ∈ L, 0 < x := by
    intro x hx
    simp only [L, List.mem_append, List.mem_replicate] at hx
    rcases hx with ((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;> norm_num
  have hL_len : L.length = 23 * n + s := by
    simp only [L, List.length_append, List.length_replicate]; omega
  have hL_root : posRootPoly L = (rhin5Poly n s).map (Int.castRingHom ℝ) := by
    dsimp only [L, rhin5Poly]
    simp only [posRootPoly_append, posRootPoly_replicate, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_sub, map_X, Polynomial.map_ofNat, map_ofNat]
    ring
  have hL_add_eval : ∀ t : ℝ, (posAddPoly L).eval t =
      (t + 18) ^ s * ((t + 15) ^ (4 * n) * (t + 16) ^ (5 * n) * (t + 18) ^ (8 * n) * (t + 20) ^ (6 * n)) := by
    intro t
    have hpa_app : ∀ A B : List ℝ, posAddPoly (A ++ B) = posAddPoly A * posAddPoly B := by
      intro A B; induction A with
      | nil => simp [posAddPoly]
      | cons x xs ih => simp only [List.cons_append, posAddPoly, ih, mul_assoc]
    have hpa_rep : ∀ (k : ℕ) (x : ℝ), posAddPoly (List.replicate k x) = (X + C x) ^ k := by
      intro k x; induction k with
      | zero => simp [posAddPoly]
      | succ k ih => simp only [List.replicate_succ, posAddPoly, ih, pow_succ']
    dsimp only [L]
    simp only [hpa_app, hpa_rep, eval_mul, eval_pow, eval_add, eval_X, eval_C]; ring
  have habs_eq : |(rhin5Q n s : ℝ)| = (posAddPoly L).coeff (10 * n) := by
    have hcomp := congrArg (fun p : ℝ[X] => p.coeff (10 * n)) (posRootPoly_comp_neg_X L)
    rw [coeff_comp_neg_X, coeff_C_mul] at hcomp
    have hcoeff_q : (posRootPoly L).coeff (10 * n) = (rhin5Q n s : ℝ) := by
      rw [hL_root, Polynomial.coeff_map, eq_intCast]; rfl
    rw [hcoeff_q] at hcomp
    have hnn : 0 ≤ (posAddPoly L).coeff (10 * n) := posAddPoly_coeff_nonneg hL_pos _
    have h1 := congrArg abs hcomp
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hnn] at h1
    exact h1
  set t : ℝ := 27 / 2
  have ht_pos : 0 < t := by dsimp only [t]; norm_num
  have hsingle : (posAddPoly L).coeff (10 * n) * t ^ (10 * n) ≤ (posAddPoly L).eval t := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (le_trans (posAddPoly_natDegree_le L) (by omega : L.length ≤ 23 * n + s)))]
    exact Finset.single_le_sum
      (fun m _ => mul_nonneg (posAddPoly_coeff_nonneg hL_pos m) (pow_nonneg ht_pos.le m))
      (Finset.mem_range.mpr (by omega))
  rw [habs_eq]
  have hdiv_le : (posAddPoly L).coeff (10 * n) ≤ (posAddPoly L).eval t / t ^ (10 * n) :=
    (le_div_iff₀ (pow_pos ht_pos (10 * n))).mpr hsingle
  refine le_trans hdiv_le ?_
  rw [hL_add_eval t]
  have hrew : (t + 18) ^ s * ((t + 15) ^ (4 * n) * (t + 16) ^ (5 * n) * (t + 18) ^ (8 * n) * (t + 20) ^ (6 * n)) / t ^ (10 * n) =
      (t + 18) ^ s * ((t + 15) ^ 4 * (t + 16) ^ 5 * (t + 18) ^ 8 * (t + 20) ^ 6 / t ^ 10) ^ n := by
    conv_rhs => rw [div_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    field_simp [ht_pos.ne']
  rw [hrew]
  have hs_le : (t + 18) ^ s ≤ (63 / 2 : ℝ) ^ 3 := by
    rw [show t + 18 = 63 / 2 by dsimp only [t]; norm_num]
    exact pow_le_pow_right₀ (by norm_num) hs
  have hQ0 : (t + 15) ^ 4 * (t + 16) ^ 5 * (t + 18) ^ 8 * (t + 20) ^ 6 / t ^ 10 ≤ (rhin5QRat : ℝ) := by
    dsimp only [t, rhin5QRat]; push_cast; norm_num
  exact mul_le_mul hs_le (pow_le_pow_left₀ (by positivity) hQ0 n) (by positivity) (by positivity)

/-! #### 2E. Unconditional Explicit Effective Linear Forms via `SmoothChebyshevLcm` (`κ = 22`) -/

/-- Exact rational upper bound `exp(1046 / 1000) < 28463 / 10000` (via `Real.exp_one_lt_d9` + 5-term `Real.exp_bound`). -/
private theorem exp_1046_lt : Real.exp (1046 / 1000 : ℝ) < (28463 / 10000 : ℝ) := by
  have he1 : Real.exp 1 < (27182818286 / 10 ^ 10 : ℝ) := by
    have := Real.exp_one_lt_d9; linarith
  have hx : |(23 / 500 : ℝ)| ≤ 1 := by norm_num
  have hbd := Real.exp_bound hx (n := 5) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 5, (23 / 500 : ℝ) ^ m / (m.factorial : ℝ) =
      1 + 23 / 500 + (23 / 500) ^ 2 / 2 + (23 / 500) ^ 3 / 6 + (23 / 500) ^ 4 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum, abs_sub_le_iff] at hbd
  have he046 : Real.exp (23 / 500 : ℝ) ≤
      1 + 23 / 500 + (23 / 500) ^ 2 / 2 + (23 / 500) ^ 3 / 6 + (23 / 500) ^ 4 / 24 +
        |(23 / 500 : ℝ)| ^ 5 * ((Nat.succ 5 : ℝ) / ((Nat.factorial 5 : ℝ) * 5)) := by
    linarith only [hbd.1]
  have hsplit : Real.exp (1046 / 1000 : ℝ) = Real.exp 1 * Real.exp (23 / 500 : ℝ) := by
    rw [← Real.exp_add]; congr 1; norm_num
  rw [hsplit]
  have hmul' : Real.exp 1 * Real.exp (23 / 500 : ℝ) <
      (27182818286 / 10 ^ 10 : ℝ) *
        (1 + 23 / 500 + (23 / 500) ^ 2 / 2 + (23 / 500) ^ 3 / 6 + (23 / 500) ^ 4 / 24 +
          |(23 / 500 : ℝ)| ^ 5 * ((Nat.succ 5 : ℝ) / ((Nat.factorial 5 : ℝ) * 5))) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right he1 (Real.exp_pos _))
      (mul_le_mul_of_nonneg_left he046 (by norm_num))
  exact lt_of_lt_of_le hmul' (by norm_num [Nat.factorial])

/-- Core effective linear-form engine on `u₀ + v₁ L₁ + v₂ L₂ + v₃ L₃`:
for ANY `(u₀, v₁, v₂, v₃) ∈ ℤ⁴` with `(v₁, v₂, v₃) ≠ 0`, setting `V := |v₁| + |v₂| + |v₃| ≥ 1`:
`1 / (2 * 800000 * Q_base * (88 * V)^22) ≤ |u₀ + v₁ L₁ + v₂ L₂ + v₃ L₃|`. -/
private theorem effective_linear_form_L123_core (u0 v1 v2 v3 : ℤ)
    (hv : v1 ≠ 0 ∨ v2 ≠ 0 ∨ v3 ≠ 0) :
    let Q_base : ℝ := (rhin5QRat : ℝ) * 804728
    let V : ℝ := (v1.natAbs + v2.natAbs + v3.natAbs : ℕ)
    (1 : ℝ) / (2 * 800000 * Q_base * (88 * V) ^ 22) ≤
      |(u0 : ℝ) + (v1 : ℝ) * Real.log (16 / 15 : ℝ) +
        (v2 : ℝ) * Real.log (18 / 16 : ℝ) + (v3 : ℝ) * Real.log (20 / 18 : ℝ)| := by
  intro Q_base V
  set E_base : ℝ := (rhin5MRat : ℝ) * 804728
  have hE_pos : 0 < E_base := by dsimp only [E_base, rhin5MRat]; push_cast; norm_num
  have hE_lt1 : E_base < 1 := by dsimp only [E_base, rhin5MRat]; push_cast; norm_num
  have hQ_pos : 0 < Q_base := by dsimp only [Q_base, rhin5QRat]; push_cast; norm_num
  have hQE22 : Q_base * E_base ^ 22 < 1 := by
    dsimp only [Q_base, E_base, rhin5QRat, rhin5MRat]; push_cast; norm_num
  have hV_ge1 : (1 : ℝ) ≤ V := by
    have hnat : 1 ≤ v1.natAbs + v2.natAbs + v3.natAbs := by
      rcases hv with h | h | h <;> have := Int.natAbs_pos.mpr h <;> omega
    dsimp only [V]; exact_mod_cast hnat
  have hV_pos : 0 < V := by linarith only [hV_ge1]
  -- Pick minimal `n ≥ 1` such that `88 * V * E_base ^ n < 1`:
  have hex_n : ∃ n : ℕ, 1 ≤ n ∧ 88 * V * E_base ^ n < 1 := by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos one_pos (by positivity : 0 < 88 * V)) hE_lt1
    refine ⟨m + 1, by omega, ?_⟩
    have h1 : E_base ^ (m + 1) ≤ E_base ^ m := pow_le_pow_of_le_one hE_pos.le hE_lt1.le (by omega)
    have h2 : E_base ^ (m + 1) < 1 / (88 * V) := lt_of_le_of_lt h1 hm
    have h3 := (lt_div_iff₀' (by positivity : 0 < 88 * V)).mp h2
    linarith only [h3]
  classical
  set n : ℕ := Nat.find hex_n
  have hn1 : 1 ≤ n := (Nat.find_spec hex_n).1
  have hn_lt : 88 * V * E_base ^ n < 1 := (Nat.find_spec hex_n).2
  have hprev_ge : 1 ≤ 88 * V * E_base ^ (n - 1) := by
    by_cases hn_eq1 : n = 1
    · rw [hn_eq1, Nat.sub_self, pow_zero, mul_one]; linarith only [hV_ge1]
    · have hnot := Nat.find_min hex_n (show n - 1 < n by omega)
      push Not at hnot
      exact hnot (by omega)
  -- Apply Part 1 (`universal_exists_nonzero_combination`) to `w := ![u0, -v1, -v2, -v3] ≠ 0`:
  let w : Fin 4 → ℝ := ![(u0 : ℝ), -(v1 : ℝ), -(v2 : ℝ), -(v3 : ℝ)]
  have hw_ne : w ≠ 0 := by
    intro h0
    rcases hv with h | h | h
    · have := congrFun h0 1; simp [w] at this; exact h (Int.cast_eq_zero.mp this)
    · have := congrFun h0 2; simp [w] at this; exact h (Int.cast_eq_zero.mp this)
    · have := congrFun h0 3; simp [w] at this; exact h (Int.cast_eq_zero.mp this)
  have hD_le : 10 * n ≤ 3 + ∑ i : Fin 4, rhin5Exps n i := by
    rw [Fin.sum_univ_four]; simp only [rhin5Exps, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
  obtain ⟨s, hs_ne⟩ := universal_exists_nonzero_combination rhin5Nodes (rhin5Exps n) (10 * n) 18
    rhin5Nodes_pos0 rhin5Nodes_strictMono hD_le hw_ne
  -- Convert the nonzero linear combination to an integer after multiplying by `D_s := lcmUpTo (13 * n + s.1)`:
  set D_s : ℕ := lcmUpTo (13 * n + s.1)
  have hDs_pos : (0 : ℝ) < (D_s : ℝ) := Nat.cast_pos.mpr (lcmUpTo_pos _)
  have hs_ne' : (u0 : ℝ) * (rhin5Q n s.1 : ℝ) - (v1 : ℝ) * (rhin5B n s.1 0 : ℝ) -
      (v2 : ℝ) * (rhin5B n s.1 1 : ℝ) - (v3 : ℝ) * (rhin5B n s.1 2 : ℝ) ≠ 0 := by
    have hrew : w 0 * (shiftedNodePoly rhin5Nodes (rhin5Exps n) 18 s).coeff (10 * n) +
        ∑ j : Fin 3, w j.succ * polyRatPart (shiftedNodePoly rhin5Nodes (rhin5Exps n) 18 s) (10 * n)
          (rhin5Nodes j.castSucc) (rhin5Nodes j.succ) =
        (u0 : ℝ) * (rhin5Q n s.1 : ℝ) - (v1 : ℝ) * (rhin5B n s.1 0 : ℝ) -
          (v2 : ℝ) * (rhin5B n s.1 1 : ℝ) - (v3 : ℝ) * (rhin5B n s.1 2 : ℝ) := by
      rw [← rhin5Poly_map_eq_shifted n s, Fin.sum_univ_three]
      have hw0 : w 0 = (u0 : ℝ) := rfl
      have hw1 : w (0 : Fin 3).succ = -(v1 : ℝ) := rfl
      have hw2 : w (1 : Fin 3).succ = -(v2 : ℝ) := rfl
      have hw3 : w (2 : Fin 3).succ = -(v3 : ℝ) := rfl
      rw [hw0, hw1, hw2, hw3]
      simp only [Polynomial.coeff_map, eq_intCast, ← rhin5B_cast_eq_polyRatPart]
      unfold rhin5Q; ring
    rwa [← hrew]
  -- Integrality gives `1 ≤ |D_s * (u0 * q - ∑ v_j * B_j)|`:
  obtain ⟨z0, hz0⟩ := lcmUpTo_mul_rhin5B_int n s.1 0
  obtain ⟨z1, hz1⟩ := lcmUpTo_mul_rhin5B_int n s.1 1
  obtain ⟨z2, hz2⟩ := lcmUpTo_mul_rhin5B_int n s.1 2
  set N_int : ℤ := (D_s : ℤ) * u0 * rhin5Q n s.1 - v1 * z0 - v2 * z1 - v3 * z2
  have hN_eq : (N_int : ℝ) = (D_s : ℝ) * ((u0 : ℝ) * (rhin5Q n s.1 : ℝ) -
      (v1 : ℝ) * (rhin5B n s.1 0 : ℝ) - (v2 : ℝ) * (rhin5B n s.1 1 : ℝ) - (v3 : ℝ) * (rhin5B n s.1 2 : ℝ)) := by
    have hz0R : (D_s : ℝ) * (rhin5B n s.1 0 : ℝ) = (z0 : ℝ) := by exact_mod_cast hz0
    have hz1R : (D_s : ℝ) * (rhin5B n s.1 1 : ℝ) = (z1 : ℝ) := by exact_mod_cast hz1
    have hz2R : (D_s : ℝ) * (rhin5B n s.1 2 : ℝ) = (z2 : ℝ) := by exact_mod_cast hz2
    dsimp only [N_int]; push_cast
    rw [← hz0R, ← hz1R, ← hz2R]; ring
  have hN_ne : N_int ≠ 0 := by
    intro h0; have : (N_int : ℝ) = 0 := by exact_mod_cast h0
    rw [hN_eq] at this
    exact (mul_ne_zero hDs_pos.ne' hs_ne') this
  have hN_ge1 : (1 : ℝ) ≤ |(N_int : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |N_int| := Int.one_le_abs hN_ne
    exact_mod_cast h1
  -- Rewrite `N_int` using `rhin5Int_eq`:
  set L_val : ℝ := (u0 : ℝ) + (v1 : ℝ) * Real.log (16 / 15 : ℝ) +
      (v2 : ℝ) * Real.log (18 / 16 : ℝ) + (v3 : ℝ) * Real.log (20 / 18 : ℝ)
  have hN_split : (N_int : ℝ) =
      (D_s : ℝ) * (rhin5Q n s.1 : ℝ) * L_val -
      (D_s : ℝ) * ((v1 : ℝ) * rhin5Int n s.1 0 + (v2 : ℝ) * rhin5Int n s.1 1 + (v3 : ℝ) * rhin5Int n s.1 2) := by
    have hI0 := rhin5Int_eq n s.1 0
    have hI1 := rhin5Int_eq n s.1 1
    have hI2 := rhin5Int_eq n s.1 2
    have h0' : rhin5Nodes (0 : Fin 3).castSucc = 15 ∧ rhin5Nodes (0 : Fin 3).succ = 16 := by
      simp [rhin5Nodes]
    have h1' : rhin5Nodes (1 : Fin 3).castSucc = 16 ∧ rhin5Nodes (1 : Fin 3).succ = 18 := by
      simp [rhin5Nodes]
    have h2' : rhin5Nodes (2 : Fin 3).castSucc = 18 ∧ rhin5Nodes (2 : Fin 3).succ = 20 := by
      simp [rhin5Nodes]
    rw [h0'.1, h0'.2] at hI0
    rw [h1'.1, h1'.2] at hI1
    rw [h2'.1, h2'.2] at hI2
    rw [hN_eq, hI0, hI1, hI2]
    dsimp only [L_val]; ring
  -- Bound `D_s ≤ 24 * 804728 ^ n` via `smooth27720_lcm_le_exp` (`Collatz/SmoothChebyshevLcm`):
  have hDs_le : (D_s : ℝ) ≤ 24 * (804728 : ℝ) ^ n := by
    have h1 := smooth27720_lcm_le_exp (13 * n + s.1) (by omega)
    change (D_s : ℝ) ≤ Real.exp ((1046 / 1000 : ℝ) * ((13 * n + s.1 : ℕ) : ℝ)) at h1
    have hsplit : (1046 / 1000 : ℝ) * ((13 * n + s.1 : ℕ) : ℝ) =
        ((13 * n : ℕ) : ℝ) * (1046 / 1000 : ℝ) + (s.1 : ℝ) * (1046 / 1000 : ℝ) := by push_cast; ring
    rw [hsplit, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul] at h1
    have hs3 : s.1 ≤ 3 := Nat.le_of_lt_succ s.isLt
    have he13 : (Real.exp (1046 / 1000 : ℝ)) ^ (13 * n) ≤ (804728 : ℝ) ^ n := by
      rw [pow_mul]
      refine pow_le_pow_left₀ (by positivity) ?_ n
      refine le_trans (pow_le_pow_left₀ (Real.exp_pos _).le exp_1046_lt.le 13) (by norm_num)
    have hes : (Real.exp (1046 / 1000 : ℝ)) ^ s.1 ≤ 24 := by
      refine le_trans (pow_le_pow_left₀ (Real.exp_pos _).le exp_1046_lt.le s.1) ?_
      exact le_trans (pow_le_pow_right₀ (by norm_num) hs3) (by norm_num)
    have hmul := mul_le_mul he13 hes (by positivity) (by positivity)
    linarith only [h1, hmul]
  -- Bound integral error `≤ 44 * V * E_base ^ n < 1 / 2`:
  have hI_err : |(D_s : ℝ) * ((v1 : ℝ) * rhin5Int n s.1 0 + (v2 : ℝ) * rhin5Int n s.1 1 +
      (v3 : ℝ) * rhin5Int n s.1 2)| ≤ 44 * V * E_base ^ n := by
    have hs3 : s.1 ≤ 3 := Nat.le_of_lt_succ s.isLt
    have h0 := rhin5Int_abs_le n hs3 0
    have h1 := rhin5Int_abs_le n hs3 1
    have h2 := rhin5Int_abs_le n hs3 2
    have htri : |(v1 : ℝ) * rhin5Int n s.1 0 + (v2 : ℝ) * rhin5Int n s.1 1 + (v3 : ℝ) * rhin5Int n s.1 2| ≤
        V * ((9 / 5 : ℝ) * (rhin5MRat : ℝ) ^ n) := by
      have h1' := abs_add_le ((v1 : ℝ) * rhin5Int n s.1 0 + (v2 : ℝ) * rhin5Int n s.1 1)
        ((v3 : ℝ) * rhin5Int n s.1 2)
      have h2' := abs_add_le ((v1 : ℝ) * rhin5Int n s.1 0) ((v2 : ℝ) * rhin5Int n s.1 1)
      rw [abs_mul] at h1'
      rw [abs_mul, abs_mul] at h2'
      have ha1 : |(v1 : ℝ)| = (v1.natAbs : ℝ) := by
        rw [← Int.cast_natCast v1.natAbs, Int.natCast_natAbs, Int.cast_abs]
      have ha2 : |(v2 : ℝ)| = (v2.natAbs : ℝ) := by
        rw [← Int.cast_natCast v2.natAbs, Int.natCast_natAbs, Int.cast_abs]
      have ha3 : |(v3 : ℝ)| = (v3.natAbs : ℝ) := by
        rw [← Int.cast_natCast v3.natAbs, Int.natCast_natAbs, Int.cast_abs]
      have hm1 := mul_le_mul_of_nonneg_left h0 (abs_nonneg (v1 : ℝ))
      have hm2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (v2 : ℝ))
      have hm3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (v3 : ℝ))
      rw [ha3] at h1'; rw [ha1, ha2] at h2'
      rw [ha1] at hm1; rw [ha2] at hm2; rw [ha3] at hm3
      dsimp only [V]; push_cast; linarith only [h1', h2', hm1, hm2, hm3]
    rw [abs_mul, abs_of_pos hDs_pos]
    have hmul := mul_le_mul hDs_le htri (abs_nonneg _) (by positivity)
    have hrew : 24 * (804728 : ℝ) ^ n * (V * (9 / 5 * (rhin5MRat : ℝ) ^ n)) =
        (24 * (9 / 5)) * V * E_base ^ n := by dsimp only [E_base]; rw [mul_pow]; ring
    have h44 : (24 * (9 / 5) : ℝ) * V * E_base ^ n ≤ 44 * V * E_base ^ n := by
      have hVE : 0 ≤ V * E_base ^ n := by positivity
      nlinarith only [hVE]
    linarith only [hmul, hrew, h44]
  -- Bound `D_s * |q| ≤ 800000 * Q_base ^ n`:
  have hQ_bd : (D_s : ℝ) * |(rhin5Q n s.1 : ℝ)| ≤ 800000 * Q_base ^ n := by
    have hq := rhin5Q_abs_le n (Nat.le_of_lt_succ s.isLt)
    have hmul := mul_le_mul hDs_le hq (abs_nonneg _) (by positivity)
    have hrew : 24 * (804728 : ℝ) ^ n * ((63 / 2 : ℝ) ^ 3 * (rhin5QRat : ℝ) ^ n) =
        (24 * (63 / 2 : ℝ) ^ 3) * Q_base ^ n := by dsimp only [Q_base]; rw [mul_pow]; ring
    have h8 : (24 * (63 / 2 : ℝ) ^ 3 : ℝ) * Q_base ^ n ≤ 800000 * Q_base ^ n :=
      mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hQ_pos.le n)
    linarith only [hmul, hrew, h8]
  -- Triangle inequality: `1 / 2 ≤ 800000 * Q_base ^ n * |L_val|`:
  have hhalf : (1 / 2 : ℝ) ≤ 800000 * Q_base ^ n * |L_val| := by
    have htri : |(N_int : ℝ)| ≤ (D_s : ℝ) * |(rhin5Q n s.1 : ℝ)| * |L_val| +
        |(D_s : ℝ) * ((v1 : ℝ) * rhin5Int n s.1 0 + (v2 : ℝ) * rhin5Int n s.1 1 + (v3 : ℝ) * rhin5Int n s.1 2)| := by
      rw [hN_split]
      have h1 := abs_sub ((D_s : ℝ) * (rhin5Q n s.1 : ℝ) * L_val)
        ((D_s : ℝ) * ((v1 : ℝ) * rhin5Int n s.1 0 + (v2 : ℝ) * rhin5Int n s.1 1 + (v3 : ℝ) * rhin5Int n s.1 2))
      rw [abs_mul, abs_mul, abs_of_pos hDs_pos] at h1
      exact h1
    have hmulQ := mul_le_mul_of_nonneg_right hQ_bd (abs_nonneg L_val)
    linarith only [hN_ge1, htri, hmulQ, hI_err, hn_lt]
  -- Eliminate `n` using `Q_base * E_base ^ 22 < 1` and `1 ≤ 88 * V * E_base ^ (n - 1)`:
  have hQpow_le : Q_base ^ n ≤ Q_base * (88 * V) ^ 22 := by
    have hsplit : Q_base ^ n = Q_base * Q_base ^ (n - 1) := by
      conv_lhs => rw [show n = 1 + (n - 1) by omega, pow_add, pow_one]
    rw [hsplit]
    refine mul_le_mul_of_nonneg_left ?_ hQ_pos.le
    have hQE_pow : Q_base ^ (n - 1) * (E_base ^ (n - 1)) ^ 22 ≤ 1 := by
      rw [← pow_mul, mul_comm (n - 1) 22, pow_mul, ← mul_pow]
      exact pow_le_one₀ (by positivity) hQE22.le
    have hprev22 : 1 ≤ (88 * V) ^ 22 * (E_base ^ (n - 1)) ^ 22 := by
      rw [← mul_pow]; exact one_le_pow₀ hprev_ge
    have hEp : 0 < (E_base ^ (n - 1)) ^ 22 := by positivity
    have h1 : Q_base ^ (n - 1) * (E_base ^ (n - 1)) ^ 22 ≤ (88 * V) ^ 22 * (E_base ^ (n - 1)) ^ 22 :=
      le_trans hQE_pow hprev22
    exact le_of_mul_le_mul_right h1 hEp
  have hdenom_pos : 0 < 2 * 800000 * Q_base * (88 * V) ^ 22 := by positivity
  rw [div_le_iff₀ hdenom_pos]
  have hmul_L := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQpow_le (by norm_num : (0 : ℝ) ≤ 800000))
    (abs_nonneg L_val)
  linarith only [hhalf, hmul_L]

private theorem log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by
      rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
      have := Real.exp_one_lt_d9; linarith
    by_contra hge; push Not at hge
    have := pow_le_pow_left₀ (by norm_num) hge 2; linarith
  have := Real.log_lt_log (Real.exp_pos _) h1
  rwa [Real.log_exp] at this

private theorem log5_div_log2_bounds :
    (23 / 10 : ℝ) * Real.log 2 < Real.log 5 ∧ Real.log 5 < (24 / 10 : ℝ) * Real.log 2 := by
  have hlo : (2 : ℝ) ^ 23 < (5 : ℝ) ^ 10 := by norm_num
  have hhi : (5 : ℝ) ^ 10 < (2 : ℝ) ^ 24 := by norm_num
  have h1 := Real.log_lt_log (by positivity) hlo
  have h2 := Real.log_lt_log (by positivity) hhi
  rw [Real.log_pow, Real.log_pow] at h1 h2
  push_cast at h1 h2
  constructor <;> linarith only [h1, h2]

/-- **Theorem 2.5 (`effective_linear_form_log2_log5`) — Unconditional Zero-PNT Effective Measure for `|S log 2 - k log 5|`**
(ALL `k ≥ 1, S : ℕ`, pure integer exponent `22`, `C₅ = 10^(-94)`). -/
theorem effective_linear_form_log2_log5 {k : ℕ} (hk : 1 ≤ k) (S : ℕ) :
    (10 : ℝ) ^ (-94 : ℤ) / (k : ℝ) ^ 22 ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 5| := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  by_cases hbig : (1 / 4 : ℝ) ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 5|
  · refine le_trans ?_ hbig
    rw [div_le_iff₀ (pow_pos hk_pos 22)]
    have hk22 : (1 : ℝ) ≤ (k : ℝ) ^ 22 := one_le_pow₀ hk1
    have h10 : (10 : ℝ) ^ (-94 : ℤ) ≤ 1 / 4 := by norm_num
    nlinarith only [hk22, h10]
  · push Not at hbig
    set v1 : ℤ := 2 * (S : ℤ) - 4 * (k : ℤ)
    set v2 : ℤ := 3 * (S : ℤ) - 7 * (k : ℤ)
    set v3 : ℤ := 2 * (S : ℤ) - 5 * (k : ℤ)
    have hlin_eq : (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 5 =
        (0 : ℤ) + (v1 : ℝ) * Real.log (16 / 15 : ℝ) +
        (v2 : ℝ) * Real.log (18 / 16 : ℝ) + (v3 : ℝ) * Real.log (20 / 18 : ℝ) := by
      obtain ⟨h2, _, h5, _⟩ := sl3_log235_basis
      dsimp only [v1, v2, v3]; push_cast
      rw [← h2, ← h5]; ring
    have hv_ne : v1 ≠ 0 ∨ v2 ≠ 0 ∨ v3 ≠ 0 := by
      by_contra hall; push Not at hall
      rcases hall with ⟨h1, h2, h3⟩
      have hk0 : (k : ℤ) = 0 := by omega
      omega
    have hS_bd : (23 / 10 : ℝ) * (k : ℝ) - 1 / 2 < (S : ℝ) ∧ (S : ℝ) < (24 / 10 : ℝ) * (k : ℝ) + 1 / 2 := by
      have hlt := abs_lt.mp hbig
      have hlog2 := log_two_gt_half
      obtain ⟨hl5_lo, hl5_hi⟩ := log5_div_log2_bounds
      have hlog2_pos : 0 < Real.log 2 := by linarith only [hlog2]
      constructor
      · have h1 : (23 / 10 : ℝ) * (k : ℝ) * Real.log 2 - 1 / 4 < (S : ℝ) * Real.log 2 := by
          have := mul_lt_mul_of_pos_left hl5_lo hk_pos
          linarith only [hlt.1, this]
        have h2 : ((23 / 10 : ℝ) * (k : ℝ) - 1 / 2) * Real.log 2 < (S : ℝ) * Real.log 2 := by
          nlinarith only [h1, hlog2]
        exact lt_of_mul_lt_mul_right h2 hlog2_pos.le
      · have h1 : (S : ℝ) * Real.log 2 < (24 / 10 : ℝ) * (k : ℝ) * Real.log 2 + 1 / 4 := by
          have := mul_lt_mul_of_pos_left hl5_hi hk_pos
          linarith only [hlt.2, this]
        have h2 : (S : ℝ) * Real.log 2 < ((24 / 10 : ℝ) * (k : ℝ) + 1 / 2) * Real.log 2 := by
          nlinarith only [h1, hlog2]
        exact lt_of_mul_lt_mul_right h2 hlog2_pos.le
    have hV_le : ((v1.natAbs + v2.natAbs + v3.natAbs : ℕ) : ℝ) ≤ 5 * (k : ℝ) := by
      have hcast_abs : ∀ z : ℤ, (z.natAbs : ℝ) = |(z : ℝ)| := fun z => by
        rw [← Int.cast_natCast z.natAbs, Int.natCast_natAbs, Int.cast_abs]
      have ha1 : (v1.natAbs : ℝ) ≤ (8 / 10 : ℝ) * (k : ℝ) + 1 := by
        rw [hcast_abs v1, abs_le]
        dsimp only [v1]; push_cast; constructor <;> linarith only [hS_bd.1, hS_bd.2, hk_pos]
      have ha2 : (v2.natAbs : ℝ) ≤ (2 / 10 : ℝ) * (k : ℝ) + 3 / 2 := by
        rw [hcast_abs v2, abs_le]
        dsimp only [v2]; push_cast; constructor <;> linarith only [hS_bd.1, hS_bd.2, hk_pos]
      have ha3 : (v3.natAbs : ℝ) ≤ (4 / 10 : ℝ) * (k : ℝ) + 1 := by
        rw [hcast_abs v3, abs_le]
        dsimp only [v3]; push_cast; constructor <;> linarith only [hS_bd.1, hS_bd.2, hk_pos]
      push_cast; linarith only [ha1, ha2, ha3, hk1]
    have hcore := effective_linear_form_L123_core 0 v1 v2 v3 hv_ne
    rw [← hlin_eq] at hcore
    refine le_trans ?_ hcore
    set Q_base : ℝ := (rhin5QRat : ℝ) * 804728
    have hQ_pos : 0 < Q_base := by dsimp only [Q_base, rhin5QRat]; push_cast; norm_num
    have hV_pos : (0 : ℝ) < ((v1.natAbs + v2.natAbs + v3.natAbs : ℕ) : ℝ) := by
      have : 1 ≤ v1.natAbs + v2.natAbs + v3.natAbs := by
        rcases hv_ne with h | h | h <;> have := Int.natAbs_pos.mpr h <;> omega
      exact_mod_cast this
    have hconst : 2 * 800000 * Q_base * (440 : ℝ) ^ 22 ≤ (10 : ℝ) ^ (94 : ℕ) := by
      dsimp only [Q_base, rhin5QRat]; push_cast; norm_num
    have hden_le : 2 * 800000 * Q_base * (88 * ((v1.natAbs + v2.natAbs + v3.natAbs : ℕ) : ℝ)) ^ 22 ≤
        (10 : ℝ) ^ (94 : ℕ) * (k : ℝ) ^ 22 := by
      have h88 : (88 * ((v1.natAbs + v2.natAbs + v3.natAbs : ℕ) : ℝ)) ^ 22 ≤ (440 : ℝ) ^ 22 * (k : ℝ) ^ 22 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by linarith only [hV_le]) 22
      have hmul := mul_le_mul_of_nonneg_left h88 (by positivity : 0 ≤ 2 * 800000 * Q_base)
      have hmul2 := mul_le_mul_of_nonneg_right hconst (pow_nonneg hk_pos.le 22)
      linarith only [hmul, hmul2]
    have h10eq : (10 : ℝ) ^ (-94 : ℤ) / (k : ℝ) ^ 22 = 1 / ((10 : ℝ) ^ (94 : ℕ) * (k : ℝ) ^ 22) := by
      rw [show (10 : ℝ) ^ (-94 : ℤ) = ((10 : ℝ) ^ (94 : ℕ))⁻¹ by norm_num, div_eq_mul_inv, one_div, mul_inv]
    rw [h10eq]
    exact one_div_le_one_div_of_le (by positivity) hden_le

/-- **Sharpened `k ≥ 10` Version (`effective_linear_form_log2_log5_ge10`)**:
for ALL `k ≥ 10, S : ℕ`, `(10 : ℝ) ^ (-85 : ℤ) / (k : ℝ) ^ 22 ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 5|`. -/
theorem effective_linear_form_log2_log5_ge10 {k : ℕ} (hk : 10 ≤ k) (S : ℕ) :
    (10 : ℝ) ^ (-85 : ℤ) / (k : ℝ) ^ 22 ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 5| := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk10 : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  by_cases hbig : (1 / 4 : ℝ) ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 5|
  · refine le_trans ?_ hbig
    rw [div_le_iff₀ (pow_pos hk_pos 22)]
    have hk22 : (1 : ℝ) ≤ (k : ℝ) ^ 22 := one_le_pow₀ (by linarith only [hk10])
    have h10 : (10 : ℝ) ^ (-85 : ℤ) ≤ 1 / 4 := by norm_num
    nlinarith only [hk22, h10]
  · push Not at hbig
    set v1 : ℤ := 2 * (S : ℤ) - 4 * (k : ℤ)
    set v2 : ℤ := 3 * (S : ℤ) - 7 * (k : ℤ)
    set v3 : ℤ := 2 * (S : ℤ) - 5 * (k : ℤ)
    have hlin_eq : (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 5 =
        (0 : ℤ) + (v1 : ℝ) * Real.log (16 / 15 : ℝ) +
        (v2 : ℝ) * Real.log (18 / 16 : ℝ) + (v3 : ℝ) * Real.log (20 / 18 : ℝ) := by
      obtain ⟨h2, _, h5, _⟩ := sl3_log235_basis
      dsimp only [v1, v2, v3]; push_cast
      rw [← h2, ← h5]; ring
    have hv_ne : v1 ≠ 0 ∨ v2 ≠ 0 ∨ v3 ≠ 0 := by
      by_contra hall; push Not at hall
      rcases hall with ⟨h1, h2, h3⟩; omega
    have hS_bd : (23 / 10 : ℝ) * (k : ℝ) - 1 / 2 < (S : ℝ) ∧ (S : ℝ) < (24 / 10 : ℝ) * (k : ℝ) + 1 / 2 := by
      have hlt := abs_lt.mp hbig
      have hlog2 := log_two_gt_half
      obtain ⟨hl5_lo, hl5_hi⟩ := log5_div_log2_bounds
      have hlog2_pos : 0 < Real.log 2 := by linarith only [hlog2]
      constructor
      · have h1 : (23 / 10 : ℝ) * (k : ℝ) * Real.log 2 - 1 / 4 < (S : ℝ) * Real.log 2 := by
          have := mul_lt_mul_of_pos_left hl5_lo hk_pos; linarith only [hlt.1, this]
        exact lt_of_mul_lt_mul_right (by nlinarith only [h1, hlog2]) hlog2_pos.le
      · have h1 : (S : ℝ) * Real.log 2 < (24 / 10 : ℝ) * (k : ℝ) * Real.log 2 + 1 / 4 := by
          have := mul_lt_mul_of_pos_left hl5_hi hk_pos; linarith only [hlt.2, this]
        exact lt_of_mul_lt_mul_right (by nlinarith only [h1, hlog2]) hlog2_pos.le
    have hV_le : ((v1.natAbs + v2.natAbs + v3.natAbs : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
      have hcast_abs : ∀ z : ℤ, (z.natAbs : ℝ) = |(z : ℝ)| := fun z => by
        rw [← Int.cast_natCast z.natAbs, Int.natCast_natAbs, Int.cast_abs]
      have ha1 : (v1.natAbs : ℝ) ≤ (8 / 10 : ℝ) * (k : ℝ) + 1 := by
        rw [hcast_abs v1, abs_le]
        dsimp only [v1]; push_cast; constructor <;> linarith only [hS_bd.1, hS_bd.2, hk_pos]
      have ha2 : (v2.natAbs : ℝ) ≤ (2 / 10 : ℝ) * (k : ℝ) + 3 / 2 := by
        rw [hcast_abs v2, abs_le]
        dsimp only [v2]; push_cast; constructor <;> linarith only [hS_bd.1, hS_bd.2, hk_pos]
      have ha3 : (v3.natAbs : ℝ) ≤ (4 / 10 : ℝ) * (k : ℝ) + 1 := by
        rw [hcast_abs v3, abs_le]
        dsimp only [v3]; push_cast; constructor <;> linarith only [hS_bd.1, hS_bd.2, hk_pos]
      push_cast; linarith only [ha1, ha2, ha3, hk10]
    have hcore := effective_linear_form_L123_core 0 v1 v2 v3 hv_ne
    rw [← hlin_eq] at hcore
    refine le_trans ?_ hcore
    set Q_base : ℝ := (rhin5QRat : ℝ) * 804728
    have hQ_pos : 0 < Q_base := by dsimp only [Q_base, rhin5QRat]; push_cast; norm_num
    have hV_pos : (0 : ℝ) < ((v1.natAbs + v2.natAbs + v3.natAbs : ℕ) : ℝ) := by
      have : 1 ≤ v1.natAbs + v2.natAbs + v3.natAbs := by
        rcases hv_ne with h | h | h <;> have := Int.natAbs_pos.mpr h <;> omega
      exact_mod_cast this
    have hconst : 2 * 800000 * Q_base * (176 : ℝ) ^ 22 ≤ (10 : ℝ) ^ (85 : ℕ) := by
      dsimp only [Q_base, rhin5QRat]; push_cast; norm_num
    have hden_le : 2 * 800000 * Q_base * (88 * ((v1.natAbs + v2.natAbs + v3.natAbs : ℕ) : ℝ)) ^ 22 ≤
        (10 : ℝ) ^ (85 : ℕ) * (k : ℝ) ^ 22 := by
      have h88 : (88 * ((v1.natAbs + v2.natAbs + v3.natAbs : ℕ) : ℝ)) ^ 22 ≤ (176 : ℝ) ^ 22 * (k : ℝ) ^ 22 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by linarith only [hV_le]) 22
      have hmul := mul_le_mul_of_nonneg_left h88 (by positivity : 0 ≤ 2 * 800000 * Q_base)
      have hmul2 := mul_le_mul_of_nonneg_right hconst (pow_nonneg hk_pos.le 22)
      linarith only [hmul, hmul2]
    have h10eq : (10 : ℝ) ^ (-85 : ℤ) / (k : ℝ) ^ 22 = 1 / ((10 : ℝ) ^ (85 : ℕ) * (k : ℝ) ^ 22) := by
      rw [show (10 : ℝ) ^ (-85 : ℤ) = ((10 : ℝ) ^ (85 : ℕ))⁻¹ by norm_num, div_eq_mul_inv, one_div, mul_inv]
    rw [h10eq]
    exact one_div_le_one_div_of_le (by positivity) hden_le

/-- **Theorem 2.6 (`effective_linear_independence_1_log2_log3_log5`) — Full `{1, log 2, log 3, log 5}`
Unconditional Zero-PNT Linear Independence Measure**:
for ALL `(u₀, u₁, u₂, u₃) ∈ ℤ⁴` with `u₁ ≠ 0 ∨ u₂ ≠ 0 ∨ u₃ ≠ 0` and `H := max |u₁| (max |u₂| |u₃|)`:
`(10 : ℝ) ^ (-112 : ℤ) / (H : ℝ) ^ 22 ≤ |u₀ + u₁ log 2 + u₂ log 3 + u₃ log 5|`. -/
theorem effective_linear_independence_1_log2_log3_log5 (u0 u1 u2 u3 : ℤ)
    (hne : u1 ≠ 0 ∨ u2 ≠ 0 ∨ u3 ≠ 0) :
    (10 : ℝ) ^ (-112 : ℤ) / ((max u1.natAbs (max u2.natAbs u3.natAbs) : ℕ) : ℝ) ^ 22 ≤
      |(u0 : ℝ) + (u1 : ℝ) * Real.log 2 + (u2 : ℝ) * Real.log 3 + (u3 : ℝ) * Real.log 5| := by
  set H : ℕ := max u1.natAbs (max u2.natAbs u3.natAbs)
  have hH1 : 1 ≤ H := by
    rcases hne with h | h | h <;> have := Int.natAbs_pos.mpr h <;> dsimp only [H] <;> omega
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH1
  set v1 : ℤ := 2 * u1 + 3 * u2 + 4 * u3
  set v2 : ℤ := 3 * u1 + 5 * u2 + 7 * u3
  set v3 : ℤ := 2 * u1 + 3 * u2 + 5 * u3
  have hv_ne : v1 ≠ 0 ∨ v2 ≠ 0 ∨ v3 ≠ 0 := by
    by_contra hall; push Not at hall
    rcases hall with ⟨h1, h2, h3⟩
    have hu3 : u3 = 0 := by omega
    have hu2 : u2 = 0 := by omega
    have hu1 : u1 = 0 := by omega
    rcases hne with h | h | h <;> contradiction
  have hlin_eq : (u0 : ℝ) + (u1 : ℝ) * Real.log 2 + (u2 : ℝ) * Real.log 3 + (u3 : ℝ) * Real.log 5 =
      (u0 : ℝ) + (v1 : ℝ) * Real.log (16 / 15 : ℝ) +
      (v2 : ℝ) * Real.log (18 / 16 : ℝ) + (v3 : ℝ) * Real.log (20 / 18 : ℝ) := by
    obtain ⟨h2, h3, h5, _⟩ := sl3_log235_basis
    dsimp only [v1, v2, v3]; push_cast
    rw [← h2, ← h3, ← h5]; ring
  have hV_le : ((v1.natAbs + v2.natAbs + v3.natAbs : ℕ) : ℝ) ≤ 34 * (H : ℝ) := by
    have hnat : v1.natAbs + v2.natAbs + v3.natAbs ≤ 34 * H := by
      have hu1 : u1.natAbs ≤ H := le_max_left _ _
      have hu2 : u2.natAbs ≤ H := le_trans (le_max_left _ _) (le_max_right _ _)
      have hu3 : u3.natAbs ≤ H := le_trans (le_max_right _ _) (le_max_right _ _)
      have h1 : (v1.natAbs : ℤ) ≤ 2 * (u1.natAbs : ℤ) + 3 * (u2.natAbs : ℤ) + 4 * (u3.natAbs : ℤ) := by
        dsimp only [v1]; omega
      have h2 : (v2.natAbs : ℤ) ≤ 3 * (u1.natAbs : ℤ) + 5 * (u2.natAbs : ℤ) + 7 * (u3.natAbs : ℤ) := by
        dsimp only [v2]; omega
      have h3 : (v3.natAbs : ℤ) ≤ 2 * (u1.natAbs : ℤ) + 3 * (u2.natAbs : ℤ) + 5 * (u3.natAbs : ℤ) := by
        dsimp only [v3]; omega
      omega
    exact_mod_cast hnat
  have hcore := effective_linear_form_L123_core u0 v1 v2 v3 hv_ne
  rw [← hlin_eq] at hcore
  refine le_trans ?_ hcore
  set Q_base : ℝ := (rhin5QRat : ℝ) * 804728
  have hQ_pos : 0 < Q_base := by dsimp only [Q_base, rhin5QRat]; push_cast; norm_num
  have hV_pos : (0 : ℝ) < ((v1.natAbs + v2.natAbs + v3.natAbs : ℕ) : ℝ) := by
    have : 1 ≤ v1.natAbs + v2.natAbs + v3.natAbs := by
      rcases hv_ne with h | h | h <;> have := Int.natAbs_pos.mpr h <;> omega
    exact_mod_cast this
  have hconst : 2 * 800000 * Q_base * (2992 : ℝ) ^ 22 ≤ (10 : ℝ) ^ (112 : ℕ) := by
    dsimp only [Q_base, rhin5QRat]; push_cast; norm_num
  have hden_le : 2 * 800000 * Q_base * (88 * ((v1.natAbs + v2.natAbs + v3.natAbs : ℕ) : ℝ)) ^ 22 ≤
      (10 : ℝ) ^ (112 : ℕ) * (H : ℝ) ^ 22 := by
    have h88 : (88 * ((v1.natAbs + v2.natAbs + v3.natAbs : ℕ) : ℝ)) ^ 22 ≤ (2992 : ℝ) ^ 22 * (H : ℝ) ^ 22 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith only [hV_le]) 22
    have hmul := mul_le_mul_of_nonneg_left h88 (by positivity : 0 ≤ 2 * 800000 * Q_base)
    have hmul2 := mul_le_mul_of_nonneg_right hconst (pow_nonneg hH_pos.le 22)
    linarith only [hmul, hmul2]
  have h10eq : (10 : ℝ) ^ (-112 : ℤ) / (H : ℝ) ^ 22 = 1 / ((10 : ℝ) ^ (112 : ℕ) * (H : ℝ) ^ 22) := by
    rw [show (10 : ℝ) ^ (-112 : ℤ) = ((10 : ℝ) ^ (112 : ℕ))⁻¹ by norm_num, div_eq_mul_inv, one_div, mul_inv]
  rw [h10eq]
  exact one_div_le_one_div_of_le (by positivity) hden_le

/-- **Explicit `5x ± 1` Cutoff (`five_x_pm_one_k_le_479`)**:
if `1 ≤ k` and `|S * Real.log 2 - k * Real.log 5| < 2 ^ (1 - k)`, then `k ≤ 479`! -/
theorem five_x_pm_one_k_le_479 {k S : ℕ} (hk : 1 ≤ k)
    (hlt : |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 5| < (2 : ℝ) ^ (1 - (k : ℤ))) :
    k ≤ 479 := by
  by_contra hbig
  have hk480 : 480 ≤ k := by omega
  have hlb := effective_linear_form_log2_log5_ge10 (by omega : 10 ≤ k) S
  have hpow_nat : ∀ m : ℕ, 480 ≤ m → 10 ^ 85 * m ^ 22 < 2 ^ (m - 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
        rw [show 2 ^ (480 - 1) = 2 ^ 200 * 2 ^ 200 * 2 ^ 79 by rw [← pow_add, ← pow_add]]
        norm_num
    | succ m hm ih =>
        have hstep : (m + 1) ^ 22 ≤ 2 * m ^ 22 := by
          have h1 : 480 * (m + 1) ≤ 481 * m := by omega
          have h2 : (480 * (m + 1)) ^ 22 ≤ (481 * m) ^ 22 := Nat.pow_le_pow_left h1 22
          rw [mul_pow, mul_pow] at h2
          have h3 : 481 ^ 22 ≤ 2 * 480 ^ 22 := by norm_num
          have h4 : 480 ^ 22 * (m + 1) ^ 22 ≤ 480 ^ 22 * (2 * m ^ 22) :=
            le_trans h2 (by calc 481 ^ 22 * m ^ 22 ≤ (2 * 480 ^ 22) * m ^ 22 := Nat.mul_le_mul_right _ h3
              _ = 480 ^ 22 * (2 * m ^ 22) := by ring)
          exact Nat.le_of_mul_le_mul_left h4 (by positivity)
        have hpow2 : 2 ^ (m + 1 - 1) = 2 * 2 ^ (m - 1) := by
          rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ']
        rw [hpow2]
        calc 10 ^ 85 * (m + 1) ^ 22 ≤ 10 ^ 85 * (2 * m ^ 22) := Nat.mul_le_mul_left _ hstep
          _ = 2 * (10 ^ 85 * m ^ 22) := by ring
          _ < 2 * 2 ^ (m - 1) := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
  have hnat := hpow_nat k hk480
  have hR : (10 : ℝ) ^ (85 : ℕ) * (k : ℝ) ^ 22 < (2 : ℝ) ^ (k - 1) := by exact_mod_cast hnat
  have hge : (2 : ℝ) ^ (1 - (k : ℤ)) < (10 : ℝ) ^ (-85 : ℤ) / (k : ℝ) ^ 22 := by
    have h2eq : (2 : ℝ) ^ (1 - (k : ℤ)) = 1 / (2 : ℝ) ^ (k - 1) := by
      rw [show (1 : ℤ) - (k : ℤ) = -((k - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, one_div]
    have h10eq : (10 : ℝ) ^ (-85 : ℤ) / (k : ℝ) ^ 22 = 1 / ((10 : ℝ) ^ (85 : ℕ) * (k : ℝ) ^ 22) := by
      rw [show (10 : ℝ) ^ (-85 : ℤ) = ((10 : ℝ) ^ (85 : ℕ))⁻¹ by norm_num, div_eq_mul_inv, one_div, mul_inv]
    rw [h2eq, h10eq]
    exact one_div_lt_one_div_of_lt (by positivity) hR
  linarith only [hlb, hlt, hge]

/-- **Explicit `3x ± 1` Cutoff (`three_x_pm_one_k_le_138`)** via `Collatz.RhinLog23`:
if `1 ≤ k`, `1 ≤ S`, and `|S * Real.log 2 - k * Real.log 3| < 2 ^ (1 - k)`, then `k ≤ 138`! -/
theorem three_x_pm_one_k_le_138 {k S : ℕ} (hk : 1 ≤ k) (hS : 1 ≤ S)
    (hlt : |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| < (2 : ℝ) ^ (1 - (k : ℤ))) :
    k ≤ 138 := by
  by_contra hbig
  have hk139 : 139 ≤ k := by omega
  have hlb := rhin_linear_form_log2_log3 k S hk hS
  have hpow_nat : ∀ m : ℕ, 139 ≤ m → 10 ^ 130 * m ^ 133 < (2 ^ (m - 1)) ^ 10 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
        have hstep : (m + 1) ^ 133 ≤ 2 ^ 10 * m ^ 133 := by
          have h1 : 139 * (m + 1) ≤ 140 * m := by omega
          have h2 : (139 * (m + 1)) ^ 133 ≤ (140 * m) ^ 133 := Nat.pow_le_pow_left h1 133
          rw [mul_pow, mul_pow] at h2
          have h3 : 140 ^ 133 ≤ 2 ^ 10 * 139 ^ 133 := by norm_num
          have h4 : 139 ^ 133 * (m + 1) ^ 133 ≤ 139 ^ 133 * (2 ^ 10 * m ^ 133) :=
            le_trans h2 (by calc 140 ^ 133 * m ^ 133 ≤ (2 ^ 10 * 139 ^ 133) * m ^ 133 := Nat.mul_le_mul_right _ h3
              _ = 139 ^ 133 * (2 ^ 10 * m ^ 133) := by ring)
          exact Nat.le_of_mul_le_mul_left h4 (by positivity)
        have hpow2 : (2 ^ (m + 1 - 1)) ^ 10 = 2 ^ 10 * (2 ^ (m - 1)) ^ 10 := by
          rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ' 2 (m - 1), mul_pow]
        rw [hpow2]
        calc 10 ^ 130 * (m + 1) ^ 133 ≤ 10 ^ 130 * (2 ^ 10 * m ^ 133) := Nat.mul_le_mul_left _ hstep
          _ = 2 ^ 10 * (10 ^ 130 * m ^ 133) := by ring
          _ < 2 ^ 10 * (2 ^ (m - 1)) ^ 10 := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
  have hR : (10 : ℝ) ^ (130 : ℕ) * (k : ℝ) ^ 133 < ((2 : ℝ) ^ (k - 1)) ^ 10 := by
    exact_mod_cast hpow_nat k hk139
  have h10_lt : ((2 : ℝ) ^ (1 - (k : ℤ))) ^ 10 < ((10 : ℝ) ^ (-13 : ℤ) * (k : ℝ) ^ (-(133 / 10 : ℝ))) ^ 10 := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hL : ((2 : ℝ) ^ (1 - (k : ℤ))) ^ 10 = 1 / ((2 : ℝ) ^ (k - 1)) ^ 10 := by
      rw [show (1 : ℤ) - (k : ℤ) = -((k - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, one_div, inv_pow]
    have hRHS : ((10 : ℝ) ^ (-13 : ℤ) * (k : ℝ) ^ (-(133 / 10 : ℝ))) ^ 10 =
        1 / ((10 : ℝ) ^ (130 : ℕ) * (k : ℝ) ^ 133) := by
      rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ _) 10, ← Real.rpow_mul hk_pos.le,
        show -(133 / 10 : ℝ) * (10 : ℕ) = -((133 : ℕ) : ℝ) by norm_num, Real.rpow_neg hk_pos.le,
        Real.rpow_natCast, show (10 : ℝ) ^ (-13 : ℤ) = ((10 : ℝ) ^ (13 : ℕ))⁻¹ by norm_num,
        inv_pow, ← pow_mul, show 13 * 10 = 130 by norm_num, one_div, mul_inv]
    rw [hL, hRHS]
    exact one_div_lt_one_div_of_lt (by positivity) hR
  have hge : (2 : ℝ) ^ (1 - (k : ℤ)) < (10 : ℝ) ^ (-13 : ℤ) * (k : ℝ) ^ (-(133 / 10 : ℝ)) := by
    by_contra hle; push Not at hle
    have := pow_le_pow_left₀ (by positivity) hle 10
    linarith only [this, h10_lt]
  linarith only [hlb, hlt, hge]

end FourNodeRhinLog235

/-! ## Part 3: Generalized `q x ± 1` `1`-Cycle Diophantine Engine and Single-Bracket Farey Elimination -/

section OneCycleDiophantineAndFarey

/-- Generalized compressed Collatz step for `q * x + ε` on `ℕ` (intended for odd `q ≥ 3` and
`ε ∈ {1, -1}`):
- even `n`: `n / 2`,
- odd `n` with `ε ≥ 0`: `(q * n + ε.toNat) / 2`,
- odd `n` with `ε < 0`: `(q * n - (-ε).toNat) / 2`.
In particular `compStepPM 3 1` is the standard compressed `3x + 1` Collatz map. -/
def compStepPM (q : ℕ) (ε : ℤ) (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2
  else if 0 ≤ ε then (q * n + ε.toNat) / 2
  else (q * n - (-ε).toNat) / 2

/-- `t`-fold iteration of the generalized compressed step `compStepPM q ε`. -/
def compIterPM (q : ℕ) (ε : ℤ) (t n : ℕ) : ℕ :=
  (compStepPM q ε)^[t] n

/-- A positive `1`-cycle (Steiner circuit) of `compStepPM q ε` with `k ≥ 1` consecutive odd
(ascending) steps followed by `S - k` consecutive even (descending) steps returning to `x₀ ≥ 1`. -/
def IsOneCyclePM (q : ℕ) (ε : ℤ) (k S x₀ : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ S ∧ 1 ≤ x₀ ∧
  (∀ i, i < k → compIterPM q ε i x₀ % 2 = 1) ∧
  (∀ i, k ≤ i → i < S → compIterPM q ε i x₀ % 2 = 0) ∧
  compIterPM q ε S x₀ = x₀

/-- A primitive positive `1`-cycle of `compStepPM q ε`: a `1`-cycle whose total length `S` is the
minimal positive period of `x₀`. This excludes non-primitive `k`-fold repeats `(k, k, 1)` of the
fixed point `{1}` of `3x - 1`. -/
def IsPrimitiveOneCyclePM (q : ℕ) (ε : ℤ) (k S x₀ : ℕ) : Prop :=
  IsOneCyclePM q ε k S x₀ ∧ ∀ t, 0 < t → t < S → compIterPM q ε t x₀ ≠ x₀

theorem compIterPM_zero (q : ℕ) (ε : ℤ) (n : ℕ) : compIterPM q ε 0 n = n := rfl

theorem compIterPM_succ (q : ℕ) (ε : ℤ) (t n : ℕ) :
    compIterPM q ε (t + 1) n = compStepPM q ε (compIterPM q ε t n) := by
  simp only [compIterPM, Function.iterate_succ_apply']

theorem compIterPM_add (q : ℕ) (ε : ℤ) (a b n : ℕ) :
    compIterPM q ε (a + b) n = compIterPM q ε b (compIterPM q ε a n) := by
  simp only [compIterPM, Nat.add_comm a b, Function.iterate_add_apply]

theorem compStepPM_even {q n : ℕ} (ε : ℤ) (he : n % 2 = 0) :
    compStepPM q ε n = n / 2 := by
  simp only [compStepPM, he, ↓reduceIte]

theorem compStepPM_odd_int {q n : ℕ} {ε : ℤ} (hq : q % 2 = 1) (hn : n % 2 = 1)
    (hε : ε = 1 ∨ ε = -1) :
    2 * (compStepPM q ε n : ℤ) = (q : ℤ) * (n : ℤ) + ε := by
  have hn0 : n % 2 ≠ 0 := by omega
  have hqn_odd : (q * n) % 2 = 1 := by
    rw [Nat.mul_mod, hq, hn]
  have hqn_ge1 : 1 ≤ q * n := Nat.mul_pos (by omega) (by omega)
  rcases hε with rfl | rfl
  · have hstep : compStepPM q 1 n = (q * n + 1) / 2 := by
      simp only [compStepPM, hn0, ↓reduceIte]
      norm_num
    rw [hstep]
    have hnat : 2 * ((q * n + 1) / 2) = q * n + 1 := by omega
    exact_mod_cast hnat
  · have hstep : compStepPM q (-1) n = (q * n - 1) / 2 := by
      simp only [compStepPM, hn0, ↓reduceIte]
      norm_num
    rw [hstep]
    have hnat : 2 * ((q * n - 1) / 2) + 1 = q * n := by omega
    have hZ : (2 : ℤ) * (((q * n - 1) / 2 : ℕ) : ℤ) + 1 = (q : ℤ) * (n : ℤ) := by exact_mod_cast hnat
    linarith only [hZ]

/-- Exact ascending-orbit invariant along the `k` consecutive odd steps of a `1`-cycle:
`2^i * ((q - 2) * compIterPM q ε i x₀ + ε) = q^i * ((q - 2) * x₀ + ε)` for all `i ≤ k`. -/
theorem oneCyclePM_ascending_orbit {q k S x₀ : ℕ} {ε : ℤ}
    (hq_odd : q % 2 = 1) (hε : ε = 1 ∨ ε = -1)
    (hc : IsOneCyclePM q ε k S x₀) :
    ∀ i, i ≤ k →
      (2 : ℤ) ^ i * (((q : ℤ) - 2) * (compIterPM q ε i x₀ : ℤ) + ε) =
        (q : ℤ) ^ i * (((q : ℤ) - 2) * (x₀ : ℤ) + ε) := by
  intro i hi
  induction i with
  | zero => simp [compIterPM_zero]
  | succ j ih =>
      have hj_lt : j < k := by omega
      have hodd : compIterPM q ε j x₀ % 2 = 1 := hc.2.2.2.1 j hj_lt
      have hstep := compStepPM_odd_int hq_odd hodd hε
      rw [compIterPM_succ]
      have hlin : (2 : ℤ) * (((q : ℤ) - 2) * (compStepPM q ε (compIterPM q ε j x₀) : ℤ) + ε) =
          (q : ℤ) * (((q : ℤ) - 2) * (compIterPM q ε j x₀ : ℤ) + ε) := by
        linear_combination ((q : ℤ) - 2) * hstep
      calc (2 : ℤ) ^ (j + 1) * (((q : ℤ) - 2) * (compStepPM q ε (compIterPM q ε j x₀) : ℤ) + ε)
          = (2 : ℤ) ^ j * ((2 : ℤ) * (((q : ℤ) - 2) * (compStepPM q ε (compIterPM q ε j x₀) : ℤ) + ε)) := by
              rw [pow_succ]; ring
        _ = (2 : ℤ) ^ j * ((q : ℤ) * (((q : ℤ) - 2) * (compIterPM q ε j x₀ : ℤ) + ε)) := by rw [hlin]
        _ = (q : ℤ) * ((2 : ℤ) ^ j * (((q : ℤ) - 2) * (compIterPM q ε j x₀ : ℤ) + ε)) := by ring
        _ = (q : ℤ) * ((q : ℤ) ^ j * (((q : ℤ) - 2) * (x₀ : ℤ) + ε)) := by rw [ih (by omega)]
        _ = (q : ℤ) ^ (j + 1) * (((q : ℤ) - 2) * (x₀ : ℤ) + ε) := by rw [pow_succ]; ring

/-- Exact descending-orbit invariant along the `S - k` consecutive even steps of a `1`-cycle:
`2^j * compIterPM q ε (k + j) x₀ = compIterPM q ε k x₀` for all `j ≤ S - k`. -/
theorem oneCyclePM_descending_orbit {q k S x₀ : ℕ} {ε : ℤ}
    (hc : IsOneCyclePM q ε k S x₀) :
    ∀ j, j ≤ S - k →
      2 ^ j * compIterPM q ε (k + j) x₀ = compIterPM q ε k x₀ := by
  intro j hj
  induction j with
  | zero => simp
  | succ m ih =>
      have hm_lt : k + m < S := by omega
      have heven : compIterPM q ε (k + m) x₀ % 2 = 0 := hc.2.2.2.2.1 (k + m) (by omega) hm_lt
      have hstep : 2 * compIterPM q ε (k + (m + 1)) x₀ = compIterPM q ε (k + m) x₀ := by
        rw [show k + (m + 1) = (k + m) + 1 by omega, compIterPM_succ, compStepPM_even ε heven]
        omega
      calc 2 ^ (m + 1) * compIterPM q ε (k + (m + 1)) x₀
          = 2 ^ m * (2 * compIterPM q ε (k + (m + 1)) x₀) := by rw [pow_succ]; ring
        _ = 2 ^ m * compIterPM q ε (k + m) x₀ := by rw [hstep]
        _ = compIterPM q ε k x₀ := ih (by omega)

/-- **Theorem 3.1 (`oneCyclePM_diophantine`) — Exact `1`-Cycle Diophantine Identities & Divisibility**:
For any positive `1`-cycle `(k, S, x₀)` of `compStepPM q ε` (`q ≥ 3` odd, `ε ∈ {1, -1}`):
1. `((2 : ℤ) ^ S - (q : ℤ) ^ k) * (((q : ℤ) - 2) * (x₀ : ℤ)) = ε * ((q : ℤ) ^ k - (2 : ℤ) ^ k)`,
2. `((2 : ℤ) ^ S - (q : ℤ) ^ k) * (((q : ℤ) - 2) * (x₀ : ℤ) + ε) = ε * (2 : ℤ) ^ k * ((2 : ℤ) ^ (S - k) - 1)`,
3. `(2 : ℤ) ^ k ∣ (((q : ℤ) - 2) * (x₀ : ℤ) + ε)`,
4. if `k < S`, then `((2 : ℤ) ^ S - (q : ℤ) ^ k) ∣ ((2 : ℤ) ^ (S - k) - 1)`. -/
theorem oneCyclePM_diophantine {q k S x₀ : ℕ} {ε : ℤ}
    (hq_odd : q % 2 = 1) (hε : ε = 1 ∨ ε = -1)
    (hc : IsOneCyclePM q ε k S x₀) :
    (((2 : ℤ) ^ S - (q : ℤ) ^ k) * (((q : ℤ) - 2) * (x₀ : ℤ)) = ε * ((q : ℤ) ^ k - (2 : ℤ) ^ k)) ∧
    (((2 : ℤ) ^ S - (q : ℤ) ^ k) * (((q : ℤ) - 2) * (x₀ : ℤ) + ε) =
      ε * (2 : ℤ) ^ k * ((2 : ℤ) ^ (S - k) - 1)) ∧
    ((2 : ℤ) ^ k ∣ (((q : ℤ) - 2) * (x₀ : ℤ) + ε)) ∧
    (k < S → ((2 : ℤ) ^ S - (q : ℤ) ^ k) ∣ ((2 : ℤ) ^ (S - k) - 1)) := by
  have hk1 : 1 ≤ k := hc.1
  have hkS : k ≤ S := hc.2.1
  have hasc := oneCyclePM_ascending_orbit hq_odd hε hc k le_rfl
  have hdesc_nat : 2 ^ (S - k) * x₀ = compIterPM q ε k x₀ := by
    have h := oneCyclePM_descending_orbit hc (S - k) le_rfl
    rwa [show k + (S - k) = S by omega, hc.2.2.2.2.2] at h
  have hdesc : (2 : ℤ) ^ (S - k) * (x₀ : ℤ) = (compIterPM q ε k x₀ : ℤ) := by
    exact_mod_cast hdesc_nat
  have h2pow : (2 : ℤ) ^ k * (2 : ℤ) ^ (S - k) = (2 : ℤ) ^ S := by
    rw [← pow_add, show k + (S - k) = S by omega]
  have hid1 : ((2 : ℤ) ^ S - (q : ℤ) ^ k) * (((q : ℤ) - 2) * (x₀ : ℤ)) =
      ε * ((q : ℤ) ^ k - (2 : ℤ) ^ k) := by
    rw [← hdesc] at hasc
    linear_combination hasc - (((q : ℤ) - 2) * (x₀ : ℤ)) * h2pow
  have hid2 : ((2 : ℤ) ^ S - (q : ℤ) ^ k) * (((q : ℤ) - 2) * (x₀ : ℤ) + ε) =
      ε * (2 : ℤ) ^ k * ((2 : ℤ) ^ (S - k) - 1) := by
    linear_combination hid1 - ε * h2pow
  have hdvd2k : (2 : ℤ) ^ k ∣ (((q : ℤ) - 2) * (x₀ : ℤ) + ε) := by
    have hcop_nat : Nat.Coprime (2 ^ k) (q ^ k) :=
      (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hq_odd)).pow k k
    have hcop : IsCoprime ((2 : ℤ) ^ k) ((q : ℤ) ^ k) := by
      exact_mod_cast hcop_nat.isCoprime
    have hmul : (2 : ℤ) ^ k ∣ (q : ℤ) ^ k * (((q : ℤ) - 2) * (x₀ : ℤ) + ε) :=
      ⟨((q : ℤ) - 2) * (compIterPM q ε k x₀ : ℤ) + ε, hasc.symm⟩
    exact hcop.dvd_of_dvd_mul_left hmul
  refine ⟨hid1, hid2, hdvd2k, ?_⟩
  intro hklt
  have hdvd_prod : ((2 : ℤ) ^ S - (q : ℤ) ^ k) ∣ (2 : ℤ) ^ k * ((2 : ℤ) ^ (S - k) - 1) := by
    refine ⟨ε * (((q : ℤ) - 2) * (x₀ : ℤ) + ε), ?_⟩
    rcases hε with rfl | rfl
    · linear_combination -hid2
    · linear_combination hid2
  have hodd_diff : Odd (((2 : ℤ) ^ S - (q : ℤ) ^ k).natAbs) := by
    have hS1 : 1 ≤ S := by omega
    have h2ev : (2 : ℤ) ∣ (2 : ℤ) ^ S := dvd_pow_self 2 (by omega)
    have hqodd : (q : ℤ) ^ k % 2 = 1 := by
      have hqnat : (q ^ k) % 2 = 1 := by
        simp [Nat.pow_mod, hq_odd]
      exact_mod_cast hqnat
    have hmod : ((2 : ℤ) ^ S - (q : ℤ) ^ k) % 2 = 1 := by
      obtain ⟨t, ht⟩ := h2ev
      rw [ht]; omega
    rw [Nat.odd_iff]
    omega
  have hcop_nat : Nat.Coprime (((2 : ℤ) ^ S - (q : ℤ) ^ k).natAbs) (2 ^ k) :=
    (Nat.coprime_two_right.mpr hodd_diff).pow_right k
  have hcop : IsCoprime ((2 : ℤ) ^ S - (q : ℤ) ^ k) ((2 : ℤ) ^ k) := by
    have h1 : IsCoprime ((((2 : ℤ) ^ S - (q : ℤ) ^ k).natAbs : ℕ) : ℤ) ((2 : ℤ) ^ k) := by
      exact_mod_cast hcop_nat.isCoprime
    rcases Int.natAbs_eq ((2 : ℤ) ^ S - (q : ℤ) ^ k) with hpos | hneg
    · rwa [← hpos] at h1
    · rw [← IsCoprime.neg_left_iff, hneg, neg_neg]; exact h1
  exact hcop.dvd_of_dvd_mul_left hdvd_prod

/-- **Theorem 3.2 (`oneCyclePM_eq_k_classification`)**:
Any `1`-cycle with `S = k` (no descending even steps) must have `q = 3`, `ε = -1`, and `x₀ = 1`
(the fixed point `{1}` of `3x - 1`, repeated `k` times). If primitive, then `k = S = 1`. -/
theorem oneCyclePM_eq_k_classification {q k S x₀ : ℕ} {ε : ℤ}
    (hq3 : 3 ≤ q) (hq_odd : q % 2 = 1) (hε : ε = 1 ∨ ε = -1)
    (hc : IsOneCyclePM q ε k S x₀) (hSk : S = k) :
    q = 3 ∧ ε = -1 ∧ x₀ = 1 := by
  obtain ⟨hid1, _, _, _⟩ := oneCyclePM_diophantine hq_odd hε hc
  rw [hSk] at hid1
  have hqk_gt : (2 : ℤ) ^ k < (q : ℤ) ^ k := by
    have hk1 : 1 ≤ k := hc.1
    have hnat : 2 ^ k < q ^ k := Nat.pow_lt_pow_left (by omega) (by omega : k ≠ 0)
    exact_mod_cast hnat
  have hdiff_neg : (2 : ℤ) ^ k - (q : ℤ) ^ k < 0 := by linarith only [hqk_gt]
  have hqx_pos : 0 < ((q : ℤ) - 2) * (x₀ : ℤ) := by
    have : 1 ≤ (q - 2) * x₀ := Nat.mul_pos (by omega) hc.2.2.1
    have hZ : (1 : ℤ) ≤ ((q - 2 : ℕ) : ℤ) * (x₀ : ℤ) := by exact_mod_cast this
    have hsub : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := by omega
    rw [hsub] at hZ; omega
  have hε_neg : ε = -1 := by
    rcases hε with rfl | rfl
    · nlinarith only [hid1, hdiff_neg, hqx_pos]
    · rfl
  subst hε_neg
  have hqx_eq1 : ((q : ℤ) - 2) * (x₀ : ℤ) = 1 := by
    have hfact : ((2 : ℤ) ^ k - (q : ℤ) ^ k) * (((q : ℤ) - 2) * (x₀ : ℤ) - 1) = 0 := by
      linear_combination hid1
    rcases mul_eq_zero.mp hfact with h0 | h0
    · omega
    · omega
  have hqx_nat : (q - 2) * x₀ = 1 := by
    have hsub : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := by omega
    rw [← hsub] at hqx_eq1
    exact_mod_cast hqx_eq1
  have hmul1 := mul_eq_one.mp hqx_nat
  exact ⟨by omega, rfl, hmul1.2⟩

theorem primitiveOneCyclePM_eq_k_classification {q k S x₀ : ℕ} {ε : ℤ}
    (hq3 : 3 ≤ q) (hq_odd : q % 2 = 1) (hε : ε = 1 ∨ ε = -1)
    (hc : IsPrimitiveOneCyclePM q ε k S x₀) (hSk : S = k) :
    q = 3 ∧ ε = -1 ∧ k = 1 ∧ S = 1 ∧ x₀ = 1 := by
  obtain ⟨rfl, rfl, rfl⟩ := oneCyclePM_eq_k_classification hq3 hq_odd hε hc.1 hSk
  have hk1 : k = 1 := by
    by_contra hne
    have h1lt : 1 < S := by have := hc.1.1; omega
    have hstep1 : compIterPM 3 (-1) 1 1 = 1 := by
      simp [compIterPM, compStepPM]
    exact hc.2 1 (by omega) h1lt hstep1
  exact ⟨rfl, rfl, hk1, by omega, rfl⟩

/-- **Theorem 3.3 (`oneCyclePM_dyadic_and_exp_linear_form`) — Exact Dyadic Bracket & Exponential
Linear-Form Upper Bound**:
For ANY positive `1`-cycle `(k, S, x₀)` of `compStepPM q ε` (`q ≥ 3` odd, `ε ∈ {1, -1}`) with `k < S`:
- If `ε = 1`: `q^k < 2^S < 2 * q^k`, `(2^S - q^k) * ((q - 2) * x₀) = q^k - 2^k`, and
  `0 < S * log 2 - k * log q < 2^(1 - k)`.
- If `ε = -1`: `2^S < q^k < 2^(S + 1)`, `(q^k - 2^S) * ((q - 2) * x₀) = q^k - 2^k`, and
  `0 < k * log q - S * log 2 < 2^(-k)`. -/
theorem oneCyclePM_dyadic_and_exp_linear_form {q k S x₀ : ℕ} {ε : ℤ}
    (hq3 : 3 ≤ q) (hq_odd : q % 2 = 1) (hε : ε = 1 ∨ ε = -1)
    (hc : IsOneCyclePM q ε k S x₀) (hklt : k < S) :
    (ε = 1 →
      q ^ k < 2 ^ S ∧ 2 ^ S < 2 * q ^ k ∧
      (2 ^ S - q ^ k) * ((q - 2) * x₀) = q ^ k - 2 ^ k ∧
      0 < (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log (q : ℝ) ∧
      (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log (q : ℝ) < (2 : ℝ) ^ (1 - (k : ℤ))) ∧
    (ε = -1 →
      2 ^ S < q ^ k ∧ q ^ k < 2 ^ (S + 1) ∧
      (q ^ k - 2 ^ S) * ((q - 2) * x₀) = q ^ k - 2 ^ k ∧
      0 < (k : ℝ) * Real.log (q : ℝ) - (S : ℝ) * Real.log 2 ∧
      (k : ℝ) * Real.log (q : ℝ) - (S : ℝ) * Real.log 2 < (2 : ℝ) ^ (-(k : ℤ))) := by
  obtain ⟨hid1, hid2, hdvd2k, _⟩ := oneCyclePM_diophantine hq_odd hε hc
  have hk1 : 1 ≤ k := hc.1
  have hx1 : 1 ≤ x₀ := hc.2.2.1
  have hqk_gt_2k : 2 ^ k < q ^ k := Nat.pow_lt_pow_left (by omega) (by omega : k ≠ 0)
  have hqk_gt_2kZ : (2 : ℤ) ^ k < (q : ℤ) ^ k := by exact_mod_cast hqk_gt_2k
  have hqx_ge1 : (1 : ℤ) ≤ ((q : ℤ) - 2) * (x₀ : ℤ) := by
    have : 1 ≤ (q - 2) * x₀ := Nat.mul_pos (by omega) hx1
    have hZ : (1 : ℤ) ≤ ((q - 2 : ℕ) : ℤ) * (x₀ : ℤ) := by exact_mod_cast this
    have hsub : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := by omega
    rw [hsub] at hZ; exact hZ
  have h2pow_eq : (2 : ℤ) ^ k * ((2 : ℤ) ^ (S - k) - 1) = (2 : ℤ) ^ S - (2 : ℤ) ^ k := by
    rw [mul_sub, mul_one, ← pow_add, show k + (S - k) = S by omega]
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by positivity
  constructor
  · intro h1; subst h1
    have hdiff_pos : (0 : ℤ) < (2 : ℤ) ^ S - (q : ℤ) ^ k := by nlinarith only [hid1, hqk_gt_2kZ, hqx_ge1]
    have hqk_lt_2S : q ^ k < 2 ^ S := by
      have : (q : ℤ) ^ k < (2 : ℤ) ^ S := by omega
      exact_mod_cast this
    -- `2^k ∣ ((q - 2) * x₀ + 1)` and positive implies `2^k ≤ (q - 2) * x₀ + 1`:
    have h2k_le : (2 : ℤ) ^ k ≤ ((q : ℤ) - 2) * (x₀ : ℤ) + 1 :=
      Int.le_of_dvd (by omega) hdvd2k
    have hmul_le : ((2 : ℤ) ^ S - (q : ℤ) ^ k) * (2 : ℤ) ^ k ≤ (2 : ℤ) ^ S - (2 : ℤ) ^ k := by
      have h1 : ((2 : ℤ) ^ S - (q : ℤ) ^ k) * (2 : ℤ) ^ k ≤
          ((2 : ℤ) ^ S - (q : ℤ) ^ k) * (((q : ℤ) - 2) * (x₀ : ℤ) + 1) :=
        mul_le_mul_of_nonneg_left h2k_le hdiff_pos.le
      rw [hid2, one_mul, h2pow_eq] at h1
      exact h1
    have h2k_ge2 : (2 : ℤ) ≤ (2 : ℤ) ^ k := by
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk1
      exact_mod_cast this
    have h2S_lt_2qk : 2 ^ S < 2 * q ^ k := by
      have h1 : ((2 : ℤ) ^ S - (q : ℤ) ^ k) * 2 ≤ ((2 : ℤ) ^ S - (q : ℤ) ^ k) * (2 : ℤ) ^ k :=
        mul_le_mul_of_nonneg_left h2k_ge2 hdiff_pos.le
      have h2k_pos : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
      have hZ : (2 : ℤ) ^ S < 2 * (q : ℤ) ^ k := by linarith only [h1, hmul_le, h2k_pos]
      exact_mod_cast hZ
    have hdio_nat : (2 ^ S - q ^ k) * ((q - 2) * x₀) = q ^ k - 2 ^ k := by
      have hZ : (((2 ^ S - q ^ k) * ((q - 2) * x₀) : ℕ) : ℤ) = ((q ^ k - 2 ^ k : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hqk_lt_2S.le, Nat.cast_sub (by omega : 2 ≤ q),
          Nat.cast_sub hqk_gt_2k.le]
        push_cast; linarith only [hid1]
      exact_mod_cast hZ
    have hlog_pos : 0 < (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log (q : ℝ) := by
      have hR : (q : ℝ) ^ k < (2 : ℝ) ^ S := by exact_mod_cast hqk_lt_2S
      have hl := Real.log_lt_log (by positivity) hR
      rw [Real.log_pow, Real.log_pow] at hl
      linarith only [hl]
    have hlog_lt : (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log (q : ℝ) < (2 : ℝ) ^ (1 - (k : ℤ)) := by
      have hlog_eq : (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log (q : ℝ) =
          Real.log ((2 : ℝ) ^ S / (q : ℝ) ^ k) := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      have hle_sub := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ) ^ S / (q : ℝ) ^ k by positivity)
      rw [← hlog_eq] at hle_sub
      have hsub_eq : (2 : ℝ) ^ S / (q : ℝ) ^ k - 1 = ((2 : ℝ) ^ S - (q : ℝ) ^ k) / (q : ℝ) ^ k := by
        field_simp
      rw [hsub_eq] at hle_sub
      have h2z : (2 : ℝ) ^ (1 - (k : ℤ)) = 1 / (2 : ℝ) ^ (k - 1) := by
        rw [show (1 : ℤ) - (k : ℤ) = -((k - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, one_div]
      rw [h2z]
      refine lt_of_le_of_lt hle_sub ?_
      rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
      have h2k_split : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      have hmulR : ((2 : ℝ) ^ S - (q : ℝ) ^ k) * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ S - (2 : ℝ) ^ k := by
        exact_mod_cast hmul_le
      rw [h2k_split] at hmulR
      have h2S_ltR : (2 : ℝ) ^ S < 2 * (q : ℝ) ^ k := by exact_mod_cast h2S_lt_2qk
      have h2k_posR : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
      linarith only [hmulR, h2S_ltR, h2k_posR]
    exact ⟨hqk_lt_2S, h2S_lt_2qk, hdio_nat, hlog_pos, hlog_lt⟩
  · intro hm1; subst hm1
    have hdiff_neg : (2 : ℤ) ^ S - (q : ℤ) ^ k < 0 := by nlinarith only [hid1, hqk_gt_2kZ, hqx_ge1]
    have h2S_lt_qk : 2 ^ S < q ^ k := by
      have : (2 : ℤ) ^ S < (q : ℤ) ^ k := by omega
      exact_mod_cast this
    -- Since `S > k`, `2^(S - k) - 1 > 0`, so `(q - 2) * x₀ - 1 > 0`!
    have h2Sk_gt1 : (1 : ℤ) < (2 : ℤ) ^ (S - k) := by
      have : 1 < 2 ^ (S - k) := Nat.one_lt_pow (by omega : S - k ≠ 0) (by omega)
      exact_mod_cast this
    have hqx_sub1_pos : (0 : ℤ) < ((q : ℤ) - 2) * (x₀ : ℤ) - 1 := by
      have h2k_pos : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
      have hrhs_neg : (-1 : ℤ) * (2 : ℤ) ^ k * ((2 : ℤ) ^ (S - k) - 1) < 0 := by nlinarith only [h2k_pos, h2Sk_gt1]
      nlinarith only [hid2, hdiff_neg, hrhs_neg]
    have h2k_le : (2 : ℤ) ^ k ≤ ((q : ℤ) - 2) * (x₀ : ℤ) - 1 :=
      Int.le_of_dvd hqx_sub1_pos hdvd2k
    have hmul_le : ((q : ℤ) ^ k - (2 : ℤ) ^ S) * (2 : ℤ) ^ k ≤ (2 : ℤ) ^ S - (2 : ℤ) ^ k := by
      have h1 : ((q : ℤ) ^ k - (2 : ℤ) ^ S) * (2 : ℤ) ^ k ≤
          ((q : ℤ) ^ k - (2 : ℤ) ^ S) * (((q : ℤ) - 2) * (x₀ : ℤ) - 1) :=
        mul_le_mul_of_nonneg_left h2k_le (by omega)
      have h2 : ((q : ℤ) ^ k - (2 : ℤ) ^ S) * (((q : ℤ) - 2) * (x₀ : ℤ) - 1) = (2 : ℤ) ^ S - (2 : ℤ) ^ k := by
        linear_combination -hid2 + h2pow_eq
      linarith only [h1, h2]
    have hqk_lt_2S1 : q ^ k < 2 ^ (S + 1) := by
      have h2k_ge1 : (1 : ℤ) ≤ (2 : ℤ) ^ k := by
        have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
        exact_mod_cast this
      have h1 : ((q : ℤ) ^ k - (2 : ℤ) ^ S) * 1 ≤ ((q : ℤ) ^ k - (2 : ℤ) ^ S) * (2 : ℤ) ^ k :=
        mul_le_mul_of_nonneg_left h2k_ge1 (by omega)
      have hZ : (q : ℤ) ^ k < (2 : ℤ) ^ (S + 1) := by
        rw [pow_succ']
        linarith only [h1, hmul_le, h2k_ge1]
      exact_mod_cast hZ
    have hdio_nat : (q ^ k - 2 ^ S) * ((q - 2) * x₀) = q ^ k - 2 ^ k := by
      have hZ : (((q ^ k - 2 ^ S) * ((q - 2) * x₀) : ℕ) : ℤ) = ((q ^ k - 2 ^ k : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h2S_lt_qk.le, Nat.cast_sub (by omega : 2 ≤ q),
          Nat.cast_sub hqk_gt_2k.le]
        push_cast; linarith only [hid1]
      exact_mod_cast hZ
    have hlog_pos : 0 < (k : ℝ) * Real.log (q : ℝ) - (S : ℝ) * Real.log 2 := by
      have hR : (2 : ℝ) ^ S < (q : ℝ) ^ k := by exact_mod_cast h2S_lt_qk
      have hl := Real.log_lt_log (by positivity) hR
      rw [Real.log_pow, Real.log_pow] at hl
      linarith only [hl]
    have hlog_lt : (k : ℝ) * Real.log (q : ℝ) - (S : ℝ) * Real.log 2 < (2 : ℝ) ^ (-(k : ℤ)) := by
      have hlog_eq : (k : ℝ) * Real.log (q : ℝ) - (S : ℝ) * Real.log 2 =
          Real.log ((q : ℝ) ^ k / (2 : ℝ) ^ S) := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      have hle_sub := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (q : ℝ) ^ k / (2 : ℝ) ^ S by positivity)
      rw [← hlog_eq] at hle_sub
      have hsub_eq : (q : ℝ) ^ k / (2 : ℝ) ^ S - 1 = ((q : ℝ) ^ k - (2 : ℝ) ^ S) / (2 : ℝ) ^ S := by
        field_simp
      rw [hsub_eq] at hle_sub
      have h2z : (2 : ℝ) ^ (-(k : ℤ)) = 1 / (2 : ℝ) ^ k := by
        rw [zpow_neg, zpow_natCast, one_div]
      rw [h2z]
      refine lt_of_le_of_lt hle_sub ?_
      rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
      have hmulR : ((q : ℝ) ^ k - (2 : ℝ) ^ S) * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ S - (2 : ℝ) ^ k := by
        exact_mod_cast hmul_le
      have h2k_posR : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      linarith only [hmulR, h2k_posR]
    exact ⟨h2S_lt_qk, hqk_lt_2S1, hdio_nat, hlog_pos, hlog_lt⟩

/-- Unified exponential linear-form bound for BOTH `ε = 1` and `ε = -1` (`k < S`):
`|(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log (q : ℝ)| < (2 : ℝ) ^ (1 - (k : ℤ))`. -/
theorem oneCyclePM_abs_linear_form_lt {q k S x₀ : ℕ} {ε : ℤ}
    (hq3 : 3 ≤ q) (hq_odd : q % 2 = 1) (hε : ε = 1 ∨ ε = -1)
    (hc : IsOneCyclePM q ε k S x₀) (hklt : k < S) :
    |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log (q : ℝ)| < (2 : ℝ) ^ (1 - (k : ℤ)) := by
  have h := oneCyclePM_dyadic_and_exp_linear_form hq3 hq_odd hε hc hklt
  rcases hε with rfl | rfl
  · obtain ⟨_, _, _, hpos, hlt⟩ := h.1 rfl
    rwa [abs_of_pos hpos]
  · obtain ⟨_, _, _, hpos, hlt⟩ := h.2 rfl
    rw [abs_sub_comm, abs_of_pos hpos]
    have hle : (2 : ℝ) ^ (-(k : ℤ)) < (2 : ℝ) ^ (1 - (k : ℤ)) := by
      have hk1 : 1 ≤ k := hc.1
      rw [zpow_neg, zpow_natCast, show (1 : ℤ) - (k : ℤ) = -((k - 1 : ℕ) : ℤ) by omega,
        zpow_neg, zpow_natCast]
      have hpow : (2 : ℝ) ^ (k - 1) < (2 : ℝ) ^ k := by
        conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
        linarith only [hpos]
      exact inv_strictAnti₀ (by positivity) hpow
    exact lt_trans hlt hle

/-- Elementary 4-term Taylor bound: `(69 / 100 : ℝ) < Real.log 2`. -/
theorem log_two_gt_69_div_100 : (69 / 100 : ℝ) < Real.log 2 := by
  have hexp : Real.exp (69 / 100 : ℝ) < 2 := by
    have hb := Real.exp_bound (x := (69 / 100 : ℝ)) (n := 4)
      (by norm_num) (by norm_num)
    have habs := (abs_sub_le_iff.mp hb).1
    have hsum : ∑ m ∈ Finset.range 4, (69 / 100 : ℝ) ^ m / (m.factorial : ℝ) =
        1 + 69 / 100 + (69 / 100) ^ 2 / 2 + (69 / 100) ^ 3 / 6 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [hsum] at habs
    have hnum : 1 + (69 / 100 : ℝ) + (69 / 100) ^ 2 / 2 + (69 / 100) ^ 3 / 6 +
        |(69 / 100 : ℝ)| ^ 4 * ((Nat.succ 4 : ℝ) / ((Nat.factorial 4 : ℝ) * 4)) < 2 := by
      norm_num [Nat.factorial]
    linarith only [habs, hnum]
  have hlog := Real.log_lt_log (Real.exp_pos _) hexp
  rwa [Real.log_exp] at hlog

/-- **Theorem 3.4 (`farey_bracket_eliminates_range`) — General Single-Bracket Farey Elimination**:
For ANY integer `q ≥ 2` and unimodular Farey bracket `(p_L / q_L, p_R / q_R)` around `log₂ q`:
- `p_R * q_L = p_L * q_R + 1`, `2 ^ p_L < q ^ q_L`, `q ^ q_R < 2 ^ p_R`,
- `100 * max q_L q_R < 69 * 2 ^ (k₀ - 1)` (non-endpoint lower bound),
- `q ^ q_L < 2 ^ (q_L - 1) * (q ^ q_L - 2 ^ p_L)` (left endpoint `S/k = p_L/q_L`),
- `2 ^ p_R < 2 ^ (q_R - 1) * (2 ^ p_R - q ^ q_R)` (right endpoint `S/k = p_R/q_R`),
EVERY `(k, S)` with `k₀ ≤ k < q_L + q_R` satisfies
`(2 : ℝ) ^ (1 - (k : ℤ)) ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log (q : ℝ)|`. -/
theorem farey_bracket_eliminates_range {q p_L q_L p_R q_R k₀ k S : ℕ}
    (hq : 2 ≤ q) (hqL : 1 ≤ q_L) (hqR : 1 ≤ q_R) (hk0 : 1 ≤ k₀)
    (hunim : p_R * q_L = p_L * q_R + 1)
    (hL : 2 ^ p_L < q ^ q_L) (hR : q ^ q_R < 2 ^ p_R)
    (hstrict : 100 * max q_L q_R < 69 * 2 ^ (k₀ - 1))
    (hendL : q ^ q_L < 2 ^ (q_L - 1) * (q ^ q_L - 2 ^ p_L))
    (hendR : 2 ^ p_R < 2 ^ (q_R - 1) * (2 ^ p_R - q ^ q_R))
    (hk_lo : k₀ ≤ k) (hk_hi : k < q_L + q_R) :
    (2 : ℝ) ^ (1 - (k : ℤ)) ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log (q : ℝ)| := by
  have hk1 : 1 ≤ k := by omega
  have h2z : (2 : ℝ) ^ (1 - (k : ℤ)) = 1 / (2 : ℝ) ^ (k - 1) := by
    rw [show (1 : ℤ) - (k : ℤ) = -((k - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, one_div]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hqL_pos : (0 : ℝ) < (q_L : ℝ) := Nat.cast_pos.mpr hqL
  have hqR_pos : (0 : ℝ) < (q_R : ℝ) := Nat.cast_pos.mpr hqR
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := log_two_gt_69_div_100
  have hlog_L : (p_L : ℝ) * Real.log 2 < (q_L : ℝ) * Real.log (q : ℝ) := by
    have h1 : (2 : ℝ) ^ p_L < (q : ℝ) ^ q_L := by exact_mod_cast hL
    have hl := Real.log_lt_log (by positivity) h1
    rwa [Real.log_pow, Real.log_pow] at hl
  have hlog_R : (q_R : ℝ) * Real.log (q : ℝ) < (p_R : ℝ) * Real.log 2 := by
    have h1 : (q : ℝ) ^ q_R < (2 : ℝ) ^ p_R := by exact_mod_cast hR
    have hl := Real.log_lt_log (by positivity) h1
    rwa [Real.log_pow, Real.log_pow] at hl
  -- Unimodularity rules out `p_L / q_L < S / k < p_R / q_R` for all `k < q_L + q_R`:
  have hside : S * q_L ≤ p_L * k ∨ p_R * k ≤ S * q_R := by
    by_contra hnot
    push Not at hnot
    have h1 : p_L * k + 1 ≤ S * q_L := hnot.1
    have h2 : S * q_R + 1 ≤ p_R * k := hnot.2
    have h3 : (p_L * k + 1) * q_R ≤ (S * q_L) * q_R := Nat.mul_le_mul_right q_R h1
    have h4 : (S * q_R + 1) * q_L ≤ (p_R * k) * q_L := Nat.mul_le_mul_right q_L h2
    have h5 : p_L * q_R * k + q_R + q_L ≤ p_R * q_L * k := by linarith only [h3, h4]
    rw [hunim] at h5
    nlinarith only [h5, hk_hi]
  rcases hside with hleL | hleR
  · -- Case 1: `S / k ≤ p_L / q_L < log₂ q`
    rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self ((k : ℝ) * Real.log (q : ℝ) - (S : ℝ) * Real.log 2))
    rw [h2z]
    by_cases heq : S * q_L = p_L * k
    · -- Subcase 1a: exact left endpoint `S / k = p_L / q_L` ⇒ `q_L ∣ k` ⇒ `q_L ≤ k`
      have hcop : Nat.Coprime p_L q_L := by
        refine Nat.coprime_iff_gcd_eq_one.mpr ?_
        have hd1 : Nat.gcd p_L q_L ∣ p_R * q_L := dvd_mul_of_dvd_right (Nat.gcd_dvd_right p_L q_L) p_R
        have hd2 : Nat.gcd p_L q_L ∣ p_L * q_R := dvd_mul_of_dvd_left (Nat.gcd_dvd_left p_L q_L) q_R
        rw [hunim] at hd1
        exact Nat.dvd_one.mp ((Nat.dvd_add_right hd2).mp hd1)
      have hqL_dvd_k : q_L ∣ k := hcop.symm.dvd_of_dvd_mul_left ⟨S, by linarith only [heq]⟩
      have hqL_le_k : q_L ≤ k := Nat.le_of_dvd hk1 hqL_dvd_k
      have hheqR : (S : ℝ) * (q_L : ℝ) = (p_L : ℝ) * (k : ℝ) := by exact_mod_cast heq
      have hscale : (q_L : ℝ) * Real.log (q : ℝ) - (p_L : ℝ) * Real.log 2 ≤
          (k : ℝ) * Real.log (q : ℝ) - (S : ℝ) * Real.log 2 := by
        have hqL_leR : (q_L : ℝ) ≤ (k : ℝ) := by exact_mod_cast hqL_le_k
        have hmul : (q_L : ℝ) * ((q_L : ℝ) * Real.log (q : ℝ) - (p_L : ℝ) * Real.log 2) ≤
            (q_L : ℝ) * ((k : ℝ) * Real.log (q : ℝ) - (S : ℝ) * Real.log 2) := by
          have hid : (q_L : ℝ) * ((k : ℝ) * Real.log (q : ℝ) - (S : ℝ) * Real.log 2) =
              (k : ℝ) * ((q_L : ℝ) * Real.log (q : ℝ) - (p_L : ℝ) * Real.log 2) := by
            linear_combination -(Real.log 2) * hheqR
          rw [hid]
          exact mul_le_mul_of_nonneg_right hqL_leR (by linarith only [hlog_L])
        exact le_of_mul_le_mul_left hmul hqL_pos
      have hlog_lb : ((q : ℝ) ^ q_L - (2 : ℝ) ^ p_L) / (q : ℝ) ^ q_L ≤
          (q_L : ℝ) * Real.log (q : ℝ) - (p_L : ℝ) * Real.log 2 := by
        have hsub := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ) ^ p_L / (q : ℝ) ^ q_L by positivity)
        rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hsub
        have hrew : 1 - (2 : ℝ) ^ p_L / (q : ℝ) ^ q_L = ((q : ℝ) ^ q_L - (2 : ℝ) ^ p_L) / (q : ℝ) ^ q_L := by
          field_simp
        linarith only [hsub, hrew]
      have hendLR : (q : ℝ) ^ q_L < (2 : ℝ) ^ (q_L - 1) * ((q : ℝ) ^ q_L - (2 : ℝ) ^ p_L) := by
        have hcast : ((2 ^ (q_L - 1) * (q ^ q_L - 2 ^ p_L) : ℕ) : ℝ) =
            (2 : ℝ) ^ (q_L - 1) * ((q : ℝ) ^ q_L - (2 : ℝ) ^ p_L) := by
          rw [Nat.cast_mul, Nat.cast_sub hL.le]; push_cast; rfl
        rw [← hcast]; exact_mod_cast hendL
      have hfrac : 1 / (2 : ℝ) ^ (k - 1) ≤ ((q : ℝ) ^ q_L - (2 : ℝ) ^ p_L) / (q : ℝ) ^ q_L := by
        have hpow_le : (2 : ℝ) ^ (q_L - 1) ≤ (2 : ℝ) ^ (k - 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have h1 : 1 / (2 : ℝ) ^ (k - 1) ≤ 1 / (2 : ℝ) ^ (q_L - 1) :=
          one_div_le_one_div_of_le (by positivity) hpow_le
        have h2 : 1 / (2 : ℝ) ^ (q_L - 1) ≤ ((q : ℝ) ^ q_L - (2 : ℝ) ^ p_L) / (q : ℝ) ^ q_L := by
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          linarith only [hendLR]
        exact le_trans h1 h2
      linarith only [hfrac, hlog_lb, hscale]
    · -- Subcase 1b: strict `S * q_L + 1 ≤ p_L * k`
      have hlt_nat : S * q_L + 1 ≤ p_L * k := by omega
      have hlt_R : (1 : ℝ) ≤ (p_L : ℝ) * (k : ℝ) - (S : ℝ) * (q_L : ℝ) := by
        have : ((S * q_L + 1 : ℕ) : ℝ) ≤ ((p_L * k : ℕ) : ℝ) := by exact_mod_cast hlt_nat
        push_cast at this; linarith only [this]
      have hmul_gt : (69 / 100 : ℝ) < (q_L : ℝ) * ((k : ℝ) * Real.log (q : ℝ) - (S : ℝ) * Real.log 2) := by
        have h1 : (p_L : ℝ) * (k : ℝ) * Real.log 2 < (k : ℝ) * ((q_L : ℝ) * Real.log (q : ℝ)) := by
          have := mul_lt_mul_of_pos_left hlog_L hk_pos
          linarith only [this]
        have h2 : (1 : ℝ) * Real.log 2 ≤ ((p_L : ℝ) * (k : ℝ) - (S : ℝ) * (q_L : ℝ)) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hlt_R (by linarith only [hlog2_gt])
        linarith only [h1, h2, hlog2_gt]
      have hstrictL : 100 * (q_L : ℝ) < 69 * (2 : ℝ) ^ (k - 1) := by
        have hmax : 100 * q_L < 69 * 2 ^ (k - 1) :=
          lt_of_le_of_lt (Nat.mul_le_mul_left 100 (le_max_left q_L q_R))
            (lt_of_lt_of_le hstrict (Nat.mul_le_mul_left 69 (Nat.pow_le_pow_right (by omega) (by omega))))
        exact_mod_cast hmax
      have hqL_div : (q_L : ℝ) * (1 / (2 : ℝ) ^ (k - 1)) < (69 / 100 : ℝ) := by
        rw [mul_one_div, div_lt_iff₀ (by positivity)]
        linarith only [hstrictL]
      exact (lt_of_mul_lt_mul_left (lt_trans hqL_div hmul_gt) hqL_pos.le).le
  · -- Case 2: `log₂ q < p_R / q_R ≤ S / k`
    refine le_trans ?_ (le_abs_self ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log (q : ℝ)))
    rw [h2z]
    by_cases heq : p_R * k = S * q_R
    · -- Subcase 2a: exact right endpoint `S / k = p_R / q_R` ⇒ `q_R ∣ k` ⇒ `q_R ≤ k`
      have hcop : Nat.Coprime p_R q_R := by
        refine Nat.coprime_iff_gcd_eq_one.mpr ?_
        have hd1 : Nat.gcd p_R q_R ∣ p_R * q_L := dvd_mul_of_dvd_left (Nat.gcd_dvd_left p_R q_R) q_L
        have hd2 : Nat.gcd p_R q_R ∣ p_L * q_R := dvd_mul_of_dvd_right (Nat.gcd_dvd_right p_R q_R) p_L
        rw [hunim] at hd1
        exact Nat.dvd_one.mp ((Nat.dvd_add_right hd2).mp hd1)
      have hqR_dvd_k : q_R ∣ k := hcop.symm.dvd_of_dvd_mul_left ⟨S, by linarith only [heq]⟩
      have hqR_le_k : q_R ≤ k := Nat.le_of_dvd hk1 hqR_dvd_k
      have hheqR : (p_R : ℝ) * (k : ℝ) = (S : ℝ) * (q_R : ℝ) := by exact_mod_cast heq
      have hscale : (p_R : ℝ) * Real.log 2 - (q_R : ℝ) * Real.log (q : ℝ) ≤
          (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log (q : ℝ) := by
        have hqR_leR : (q_R : ℝ) ≤ (k : ℝ) := by exact_mod_cast hqR_le_k
        have hmul : (q_R : ℝ) * ((p_R : ℝ) * Real.log 2 - (q_R : ℝ) * Real.log (q : ℝ)) ≤
            (q_R : ℝ) * ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log (q : ℝ)) := by
          have hid : (q_R : ℝ) * ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log (q : ℝ)) =
              (k : ℝ) * ((p_R : ℝ) * Real.log 2 - (q_R : ℝ) * Real.log (q : ℝ)) := by
            linear_combination -(Real.log 2) * hheqR
          rw [hid]
          exact mul_le_mul_of_nonneg_right hqR_leR (by linarith only [hlog_R])
        exact le_of_mul_le_mul_left hmul hqR_pos
      have hlog_lb : ((2 : ℝ) ^ p_R - (q : ℝ) ^ q_R) / (2 : ℝ) ^ p_R ≤
          (p_R : ℝ) * Real.log 2 - (q_R : ℝ) * Real.log (q : ℝ) := by
        have hsub := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (q : ℝ) ^ q_R / (2 : ℝ) ^ p_R by positivity)
        rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hsub
        have hrew : 1 - (q : ℝ) ^ q_R / (2 : ℝ) ^ p_R = ((2 : ℝ) ^ p_R - (q : ℝ) ^ q_R) / (2 : ℝ) ^ p_R := by
          field_simp
        linarith only [hsub, hrew]
      have hendRR : (2 : ℝ) ^ p_R < (2 : ℝ) ^ (q_R - 1) * ((2 : ℝ) ^ p_R - (q : ℝ) ^ q_R) := by
        have hcast : ((2 ^ (q_R - 1) * (2 ^ p_R - q ^ q_R) : ℕ) : ℝ) =
            (2 : ℝ) ^ (q_R - 1) * ((2 : ℝ) ^ p_R - (q : ℝ) ^ q_R) := by
          rw [Nat.cast_mul, Nat.cast_sub hR.le]; push_cast; rfl
        rw [← hcast]; exact_mod_cast hendR
      have hfrac : 1 / (2 : ℝ) ^ (k - 1) ≤ ((2 : ℝ) ^ p_R - (q : ℝ) ^ q_R) / (2 : ℝ) ^ p_R := by
        have hpow_le : (2 : ℝ) ^ (q_R - 1) ≤ (2 : ℝ) ^ (k - 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have h1 : 1 / (2 : ℝ) ^ (k - 1) ≤ 1 / (2 : ℝ) ^ (q_R - 1) :=
          one_div_le_one_div_of_le (by positivity) hpow_le
        have h2 : 1 / (2 : ℝ) ^ (q_R - 1) ≤ ((2 : ℝ) ^ p_R - (q : ℝ) ^ q_R) / (2 : ℝ) ^ p_R := by
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          linarith only [hendRR]
        exact le_trans h1 h2
      linarith only [hfrac, hlog_lb, hscale]
    · -- Subcase 2b: strict `p_R * k + 1 ≤ S * q_R`
      have hlt_nat : p_R * k + 1 ≤ S * q_R := by omega
      have hlt_R : (1 : ℝ) ≤ (S : ℝ) * (q_R : ℝ) - (p_R : ℝ) * (k : ℝ) := by
        have : ((p_R * k + 1 : ℕ) : ℝ) ≤ ((S * q_R : ℕ) : ℝ) := by exact_mod_cast hlt_nat
        push_cast at this; linarith only [this]
      have hmul_gt : (69 / 100 : ℝ) < (q_R : ℝ) * ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log (q : ℝ)) := by
        have h1 : (k : ℝ) * ((q_R : ℝ) * Real.log (q : ℝ)) < (p_R : ℝ) * (k : ℝ) * Real.log 2 := by
          have := mul_lt_mul_of_pos_left hlog_R hk_pos
          linarith only [this]
        have h2 : (1 : ℝ) * Real.log 2 ≤ ((S : ℝ) * (q_R : ℝ) - (p_R : ℝ) * (k : ℝ)) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hlt_R (by linarith only [hlog2_gt])
        linarith only [h1, h2, hlog2_gt]
      have hstrictR : 100 * (q_R : ℝ) < 69 * (2 : ℝ) ^ (k - 1) := by
        have hmax : 100 * q_R < 69 * 2 ^ (k - 1) :=
          lt_of_le_of_lt (Nat.mul_le_mul_left 100 (le_max_right q_L q_R))
            (lt_of_lt_of_le hstrict (Nat.mul_le_mul_left 69 (Nat.pow_le_pow_right (by omega) (by omega))))
        exact_mod_cast hmax
      have hqR_div : (q_R : ℝ) * (1 / (2 : ℝ) ^ (k - 1)) < (69 / 100 : ℝ) := by
        rw [mul_one_div, div_lt_iff₀ (by positivity)]
        linarith only [hstrictR]
      exact (lt_of_mul_lt_mul_left (lt_trans hqR_div hmul_gt) hqR_pos.le).le

/-- **Corollary 3.5 (`farey_elim_log23_9_146`)**:
Single Farey bracket `(84/53, 149/94)` eliminates ALL `k ∈ [9, 146]` (`> K_max(3) = 138`)
for `3x ± 1` in ONE call! -/
theorem farey_elim_log23_9_146 {k S : ℕ} (hk_lo : 9 ≤ k) (hk_hi : k ≤ 146) :
    (2 : ℝ) ^ (1 - (k : ℤ)) ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| := by
  have h := farey_bracket_eliminates_range (q := 3) (p_L := 84) (q_L := 53) (p_R := 149) (q_R := 94)
    (k₀ := 9) (k := k) (S := S)
    (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hk_lo (by omega)
  simpa only [Nat.cast_ofNat] using h

/-- **Corollary 3.6 (`farey_elim_log25_10_496`)**:
Single Farey bracket `(339/146, 815/351)` eliminates ALL `k ∈ [10, 496]` (`> K_max(5) = 479`)
for `5x ± 1` in ONE call! (Powers `> 256` split into chunks `≤ 200` for zero warnings.) -/
theorem farey_elim_log25_10_496 {k S : ℕ} (hk_lo : 10 ≤ k) (hk_hi : k ≤ 496) :
    (2 : ℝ) ^ (1 - (k : ℤ)) ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 5| := by
  have hL : 2 ^ 339 < 5 ^ 146 := by
    rw [show 2 ^ 339 = 2 ^ 200 * 2 ^ 139 by rw [← pow_add]]
    norm_num
  have hR : 5 ^ 351 < 2 ^ 815 := by
    rw [show 5 ^ 351 = 5 ^ 200 * 5 ^ 151 by rw [← pow_add],
      show 2 ^ 815 = 2 ^ 200 * 2 ^ 200 * 2 ^ 200 * 2 ^ 200 * 2 ^ 15 by
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]]
    norm_num
  have hendL : 5 ^ 146 < 2 ^ (146 - 1) * (5 ^ 146 - 2 ^ 339) := by
    rw [show 2 ^ 339 = 2 ^ 200 * 2 ^ 139 by rw [← pow_add]]
    norm_num
  have hendR : 2 ^ 815 < 2 ^ (351 - 1) * (2 ^ 815 - 5 ^ 351) := by
    rw [show 5 ^ 351 = 5 ^ 200 * 5 ^ 151 by rw [← pow_add],
      show 2 ^ 815 = 2 ^ 200 * 2 ^ 200 * 2 ^ 200 * 2 ^ 200 * 2 ^ 15 by
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_add],
      show 2 ^ (351 - 1) = 2 ^ 200 * 2 ^ 150 by rw [← pow_add]]
    norm_num
  have h := farey_bracket_eliminates_range (q := 5) (p_L := 339) (q_L := 146) (p_R := 815) (q_R := 351)
    (k₀ := 10) (k := k) (S := S)
    (by omega) (by omega) (by omega) (by omega)
    (by norm_num) hL hR (by norm_num) hendL hendR
    hk_lo (by omega)
  simpa only [Nat.cast_ofNat] using h

/-- Uniqueness of the power of `2` inside any dyadic interval `(a, 2 * a)`. -/
theorem unique_pow_two_in_dyadic {a S S' : ℕ}
    (h1 : a < 2 ^ S) (h2 : 2 ^ S < 2 * a) (h3 : a < 2 ^ S') (h4 : 2 ^ S' < 2 * a) :
    S = S' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : 2 ^ (S + 1) ≤ 2 ^ S' := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_succ'] at this; omega
  · have : 2 ^ (S' + 1) ≤ 2 ^ S := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_succ'] at this; omega

end OneCycleDiophantineAndFarey

/-! ## Part 4: Complete Unconditional `1`-Cycle Classification for `3x ± 1, 5x ± 1` & Certified `2`-Cycles -/

section FourMapOneCycleClassification

/-- Existence of the trivial `3x + 1` primitive `1`-cycle `(k = 1, S = 2, x₀ = 1)` (`{1, 2}`). -/
theorem isPrimitiveOneCyclePM_3p1_1 : IsPrimitiveOneCyclePM 3 1 1 2 1 := by
  refine ⟨⟨by omega, by omega, by omega, ?_, ?_, rfl⟩, ?_⟩
  · intro i hi; interval_cases i; rfl
  · intro i hi1 hi2; interval_cases i; rfl
  · intro t ht1 ht2; interval_cases t; norm_num [compIterPM, compStepPM]

/-- Existence of the `3x - 1` fixed-point `k`-fold `1`-cycle `(k, k, 1)` for any `k ≥ 1`. -/
theorem isOneCyclePM_3m1_1 {k : ℕ} (hk : 1 ≤ k) : IsOneCyclePM 3 (-1) k k 1 := by
  have hfix : ∀ t : ℕ, compIterPM 3 (-1) t 1 = 1 := by
    intro t
    induction t with
    | zero => rfl
    | succ m ih => rw [compIterPM_succ, ih]; rfl
  refine ⟨hk, le_rfl, by omega, ?_, ?_, hfix k⟩
  · intro i _; rw [hfix i]
  · intro i hi1 hi2; omega

/-- Existence of the `3x - 1` primitive fixed-point `1`-cycle `(k = 1, S = 1, x₀ = 1)` (`{1}`). -/
theorem isPrimitiveOneCyclePM_3m1_1 : IsPrimitiveOneCyclePM 3 (-1) 1 1 1 :=
  ⟨isOneCyclePM_3m1_1 le_rfl, fun _ ht1 ht2 => by omega⟩

/-- Existence of the `3x - 1` primitive `1`-cycle `(k = 2, S = 3, x₀ = 5)` (`{5, 7, 10}`). -/
theorem isPrimitiveOneCyclePM_3m1_5 : IsPrimitiveOneCyclePM 3 (-1) 2 3 5 := by
  refine ⟨⟨by omega, by omega, by omega, ?_, ?_, rfl⟩, ?_⟩
  · intro i hi; interval_cases i <;> rfl
  · intro i hi1 hi2; interval_cases i; rfl
  · intro t ht1 ht2; interval_cases t <;> norm_num [compIterPM, compStepPM]

/-- Existence of the `5x + 1` primitive `1`-cycle `(k = 2, S = 5, x₀ = 1)` (`{1, 3, 8, 4, 2}`). -/
theorem isPrimitiveOneCyclePM_5p1_1 : IsPrimitiveOneCyclePM 5 1 2 5 1 := by
  refine ⟨⟨by omega, by omega, by omega, ?_, ?_, rfl⟩, ?_⟩
  · intro i hi; interval_cases i <;> rfl
  · intro i hi1 hi2; interval_cases i <;> rfl
  · intro t ht1 ht2; interval_cases t <;> norm_num [compIterPM, compStepPM]

/-- Existence of the `5x + 1` primitive `1`-cycle `(k = 3, S = 7, x₀ = 13)`
(`{13, 33, 83, 208, 104, 52, 26}`). -/
theorem isPrimitiveOneCyclePM_5p1_13 : IsPrimitiveOneCyclePM 5 1 3 7 13 := by
  refine ⟨⟨by omega, by omega, by omega, ?_, ?_, rfl⟩, ?_⟩
  · intro i hi; interval_cases i <;> rfl
  · intro i hi1 hi2; interval_cases i <;> rfl
  · intro t ht1 ht2; interval_cases t <;> norm_num [compIterPM, compStepPM]

/-- Existence of the `5x - 1` primitive `1`-cycle `(k = 1, S = 2, x₀ = 1)` (`{1, 2}`). -/
theorem isPrimitiveOneCyclePM_5m1_1 : IsPrimitiveOneCyclePM 5 (-1) 1 2 1 := by
  refine ⟨⟨by omega, by omega, by omega, ?_, ?_, rfl⟩, ?_⟩
  · intro i hi; interval_cases i; rfl
  · intro i hi1 hi2; interval_cases i; rfl
  · intro t ht1 ht2; interval_cases t; norm_num [compIterPM, compStepPM]

/-- **Theorem 4.1a (`three_x_plus_one_one_cycles`)**:
The ONLY positive `1`-cycle of `3x + 1` in `ℕ^+` is `(k = 1, S = 2, x₀ = 1)` (`{1, 2}`). -/
theorem three_x_plus_one_one_cycles (k S x₀ : ℕ) :
    IsOneCyclePM 3 1 k S x₀ ↔ k = 1 ∧ S = 2 ∧ x₀ = 1 := by
  constructor
  · intro hc
    have hk1 : 1 ≤ k := hc.1
    have hkS : k ≤ S := hc.2.1
    have hklt : k < S := by
      rcases lt_or_eq_of_le hkS with hlt | heq
      · exact hlt
      · obtain ⟨_, hε, _⟩ := oneCyclePM_eq_k_classification (by omega) (by omega) (Or.inl rfl) hc heq.symm
        omega
    have hlf := oneCyclePM_abs_linear_form_lt (by omega) (by omega) (Or.inl rfl) hc hklt
    rw [Nat.cast_ofNat] at hlf
    have hk138 : k ≤ 138 := three_x_pm_one_k_le_138 hk1 (by omega) hlf
    have hk8 : k ≤ 8 := by
      by_contra h9
      have hfar := farey_elim_log23_9_146 (S := S) (by omega : 9 ≤ k) (by omega : k ≤ 146)
      linarith only [hlf, hfar]
    obtain ⟨hlo, hhi, hdio, _, _⟩ :=
      (oneCyclePM_dyadic_and_exp_linear_form (by omega) (by omega) (Or.inl rfl) hc hklt).1 rfl
    interval_cases k
    · have hS : S = 2 := unique_pow_two_in_dyadic hlo hhi (by norm_num) (by norm_num)
      subst hS; norm_num at hdio; exact ⟨rfl, rfl, by omega⟩
    · have hS : S = 4 := unique_pow_two_in_dyadic hlo hhi (by norm_num) (by norm_num)
      subst hS; norm_num at hdio; omega
    · have hS : S = 5 := unique_pow_two_in_dyadic hlo hhi (by norm_num) (by norm_num)
      subst hS; norm_num at hdio; omega
    · have hS : S = 7 := unique_pow_two_in_dyadic hlo hhi (by norm_num) (by norm_num)
      subst hS; norm_num at hdio; omega
    · have hS : S = 8 := unique_pow_two_in_dyadic hlo hhi (by norm_num) (by norm_num)
      subst hS; norm_num at hdio; omega
    · have hS : S = 10 := unique_pow_two_in_dyadic hlo hhi (by norm_num) (by norm_num)
      subst hS; norm_num at hdio; omega
    · have hS : S = 12 := unique_pow_two_in_dyadic hlo hhi (by norm_num) (by norm_num)
      subst hS; norm_num at hdio; omega
    · have hS : S = 13 := unique_pow_two_in_dyadic hlo hhi (by norm_num) (by norm_num)
      subst hS; norm_num at hdio; omega
  · rintro ⟨rfl, rfl, rfl⟩
    exact isPrimitiveOneCyclePM_3p1_1.1

/-- **Theorem 4.1 (`three_x_plus_one_primitive_one_cycles`)**:
Complete unconditional primitive `1`-cycle classification of `3x + 1` in `ℕ^+`:
ONLY `(k = 1, S = 2, x₀ = 1)`. -/
theorem three_x_plus_one_primitive_one_cycles (k S x₀ : ℕ) :
    IsPrimitiveOneCyclePM 3 1 k S x₀ ↔ k = 1 ∧ S = 2 ∧ x₀ = 1 := by
  constructor
  · intro hc; exact (three_x_plus_one_one_cycles k S x₀).mp hc.1
  · rintro ⟨rfl, rfl, rfl⟩; exact isPrimitiveOneCyclePM_3p1_1

/-- **Theorem 4.2a (`three_x_minus_one_one_cycles`)**:
Complete unconditional classification of ALL positive `1`-cycles of `3x - 1` in `ℕ^+`:
either a `k`-fold repeat `(k, k, 1)` (`1 ≤ k`) of `{1}`, or `(k = 2, S = 3, x₀ = 5)` (`{5, 7, 10}`). -/
theorem three_x_minus_one_one_cycles (k S x₀ : ℕ) :
    IsOneCyclePM 3 (-1) k S x₀ ↔ (1 ≤ k ∧ S = k ∧ x₀ = 1) ∨ (k = 2 ∧ S = 3 ∧ x₀ = 5) := by
  constructor
  · intro hc
    have hk1 : 1 ≤ k := hc.1
    have hkS : k ≤ S := hc.2.1
    rcases eq_or_lt_of_le hkS with heq | hklt
    · obtain ⟨_, _, hx1⟩ := oneCyclePM_eq_k_classification (by omega) (by omega) (Or.inr rfl) hc heq.symm
      exact Or.inl ⟨hk1, heq.symm, hx1⟩
    · right
      have hlf := oneCyclePM_abs_linear_form_lt (by omega) (by omega) (Or.inr rfl) hc hklt
      rw [Nat.cast_ofNat] at hlf
      have hk138 : k ≤ 138 := three_x_pm_one_k_le_138 hk1 (by omega) hlf
      have hk8 : k ≤ 8 := by
        by_contra h9
        have hfar := farey_elim_log23_9_146 (S := S) (by omega : 9 ≤ k) (by omega : k ≤ 146)
        linarith only [hlf, hfar]
      obtain ⟨hlo, hhi, hdio, _, _⟩ :=
        (oneCyclePM_dyadic_and_exp_linear_form (by omega) (by omega) (Or.inr rfl) hc hklt).2 rfl
      have h2S1_lt : 2 ^ (S + 1) < 2 * 3 ^ k := by rw [pow_succ']; omega
      interval_cases k
      · have hS1 : S + 1 = 2 := unique_pow_two_in_dyadic hhi h2S1_lt (by norm_num) (by norm_num)
        omega
      · have hS1 : S + 1 = 4 := unique_pow_two_in_dyadic hhi h2S1_lt (by norm_num) (by norm_num)
        have hS : S = 3 := by omega
        subst hS; norm_num at hdio; exact ⟨rfl, rfl, by omega⟩
      · have hS1 : S + 1 = 5 := unique_pow_two_in_dyadic hhi h2S1_lt (by norm_num) (by norm_num)
        have hS : S = 4 := by omega
        subst hS; norm_num at hdio; omega
      · have hS1 : S + 1 = 7 := unique_pow_two_in_dyadic hhi h2S1_lt (by norm_num) (by norm_num)
        have hS : S = 6 := by omega
        subst hS; norm_num at hdio; omega
      · have hS1 : S + 1 = 8 := unique_pow_two_in_dyadic hhi h2S1_lt (by norm_num) (by norm_num)
        have hS : S = 7 := by omega
        subst hS; norm_num at hdio; omega
      · have hS1 : S + 1 = 10 := unique_pow_two_in_dyadic hhi h2S1_lt (by norm_num) (by norm_num)
        have hS : S = 9 := by omega
        subst hS; norm_num at hdio; omega
      · have hS1 : S + 1 = 12 := unique_pow_two_in_dyadic hhi h2S1_lt (by norm_num) (by norm_num)
        have hS : S = 11 := by omega
        subst hS; norm_num at hdio; omega
      · have hS1 : S + 1 = 13 := unique_pow_two_in_dyadic hhi h2S1_lt (by norm_num) (by norm_num)
        have hS : S = 12 := by omega
        subst hS; norm_num at hdio; omega
  · rintro (⟨hk1, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact isOneCyclePM_3m1_1 hk1
    · exact isPrimitiveOneCyclePM_3m1_5.1

/-- **Theorem 4.2 (`three_x_minus_one_primitive_one_cycles`)**:
Complete unconditional primitive `1`-cycle classification of `3x - 1` in `ℕ^+`:
ONLY `(k = 1, S = 1, x₀ = 1)` (`{1}`) and `(k = 2, S = 3, x₀ = 5)` (`{5, 7, 10}`). -/
theorem three_x_minus_one_primitive_one_cycles (k S x₀ : ℕ) :
    IsPrimitiveOneCyclePM 3 (-1) k S x₀ ↔ (k = 1 ∧ S = 1 ∧ x₀ = 1) ∨ (k = 2 ∧ S = 3 ∧ x₀ = 5) := by
  constructor
  · intro hc
    rcases (three_x_minus_one_one_cycles k S x₀).mp hc.1 with ⟨_, hSk, _⟩ | h5
    · obtain ⟨_, _, rfl, rfl, rfl⟩ :=
        primitiveOneCyclePM_eq_k_classification (by omega) (by omega) (Or.inr rfl) hc hSk
      exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inr h5
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact isPrimitiveOneCyclePM_3m1_1
    · exact isPrimitiveOneCyclePM_3m1_5

/-- **Theorem 4.3a (`five_x_plus_one_one_cycles`)**:
Complete unconditional classification of ALL positive `1`-cycles of `5x + 1` in `ℕ^+`:
ONLY `(k = 2, S = 5, x₀ = 1)` (`{1, 3, 8, 4, 2}`) and `(k = 3, S = 7, x₀ = 13)`
(`{13, 33, 83, 208, 104, 52, 26}`). -/
theorem five_x_plus_one_one_cycles (k S x₀ : ℕ) :
    IsOneCyclePM 5 1 k S x₀ ↔ (k = 2 ∧ S = 5 ∧ x₀ = 1) ∨ (k = 3 ∧ S = 7 ∧ x₀ = 13) := by
  constructor
  · intro hc
    have hk1 : 1 ≤ k := hc.1
    have hkS : k ≤ S := hc.2.1
    have hklt : k < S := by
      rcases lt_or_eq_of_le hkS with hlt | heq
      · exact hlt
      · obtain ⟨hq3, _, _⟩ := oneCyclePM_eq_k_classification (by omega) (by omega) (Or.inl rfl) hc heq.symm
        omega
    have hlf := oneCyclePM_abs_linear_form_lt (by omega) (by omega) (Or.inl rfl) hc hklt
    rw [Nat.cast_ofNat] at hlf
    have hk479 : k ≤ 479 := five_x_pm_one_k_le_479 hk1 hlf
    have hk9 : k ≤ 9 := by
      by_contra h10
      have hfar := farey_elim_log25_10_496 (S := S) (by omega : 10 ≤ k) (by omega : k ≤ 496)
      linarith only [hlf, hfar]
    obtain ⟨hlo, hhi, hdio, _, _⟩ :=
      (oneCyclePM_dyadic_and_exp_linear_form (by omega) (by omega) (Or.inl rfl) hc hklt).1 rfl
    interval_cases k
    · have hS : S = 3 := unique_pow_two_in_dyadic hlo hhi (by norm_num) (by norm_num)
      subst hS; norm_num at hdio
    · have hS : S = 5 := unique_pow_two_in_dyadic hlo hhi (by norm_num) (by norm_num)
      subst hS; norm_num at hdio; exact Or.inl ⟨rfl, rfl, by omega⟩
    · have hS : S = 7 := unique_pow_two_in_dyadic hlo hhi (by norm_num) (by norm_num)
      subst hS; norm_num at hdio; exact Or.inr ⟨rfl, rfl, by omega⟩
    · have hS : S = 10 := unique_pow_two_in_dyadic hlo hhi (by norm_num) (by norm_num)
      subst hS; norm_num at hdio; omega
    · have hS : S = 12 := unique_pow_two_in_dyadic hlo hhi (by norm_num) (by norm_num)
      subst hS; norm_num at hdio; omega
    · have hS : S = 14 := unique_pow_two_in_dyadic hlo hhi (by norm_num) (by norm_num)
      subst hS; norm_num at hdio; omega
    · have hS : S = 17 := unique_pow_two_in_dyadic hlo hhi (by norm_num) (by norm_num)
      subst hS; norm_num at hdio; omega
    · have hS : S = 19 := unique_pow_two_in_dyadic hlo hhi (by norm_num) (by norm_num)
      subst hS; norm_num at hdio; omega
    · have hS : S = 21 := unique_pow_two_in_dyadic hlo hhi (by norm_num) (by norm_num)
      subst hS; norm_num at hdio; omega
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact isPrimitiveOneCyclePM_5p1_1.1
    · exact isPrimitiveOneCyclePM_5p1_13.1

/-- **Theorem 4.3 (`five_x_plus_one_primitive_one_cycles`)**:
Complete unconditional primitive `1`-cycle classification of `5x + 1` in `ℕ^+`:
ONLY `(k = 2, S = 5, x₀ = 1)` and `(k = 3, S = 7, x₀ = 13)`. -/
theorem five_x_plus_one_primitive_one_cycles (k S x₀ : ℕ) :
    IsPrimitiveOneCyclePM 5 1 k S x₀ ↔ (k = 2 ∧ S = 5 ∧ x₀ = 1) ∨ (k = 3 ∧ S = 7 ∧ x₀ = 13) := by
  constructor
  · intro hc; exact (five_x_plus_one_one_cycles k S x₀).mp hc.1
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact isPrimitiveOneCyclePM_5p1_1
    · exact isPrimitiveOneCyclePM_5p1_13

/-- **Theorem 4.4a (`five_x_minus_one_one_cycles`)**:
The ONLY positive `1`-cycle of `5x - 1` in `ℕ^+` is `(k = 1, S = 2, x₀ = 1)` (`{1, 2}`). -/
theorem five_x_minus_one_one_cycles (k S x₀ : ℕ) :
    IsOneCyclePM 5 (-1) k S x₀ ↔ k = 1 ∧ S = 2 ∧ x₀ = 1 := by
  constructor
  · intro hc
    have hk1 : 1 ≤ k := hc.1
    have hkS : k ≤ S := hc.2.1
    have hklt : k < S := by
      rcases lt_or_eq_of_le hkS with hlt | heq
      · exact hlt
      · obtain ⟨hq3, _, _⟩ := oneCyclePM_eq_k_classification (by omega) (by omega) (Or.inr rfl) hc heq.symm
        omega
    have hlf := oneCyclePM_abs_linear_form_lt (by omega) (by omega) (Or.inr rfl) hc hklt
    rw [Nat.cast_ofNat] at hlf
    have hk479 : k ≤ 479 := five_x_pm_one_k_le_479 hk1 hlf
    have hk9 : k ≤ 9 := by
      by_contra h10
      have hfar := farey_elim_log25_10_496 (S := S) (by omega : 10 ≤ k) (by omega : k ≤ 496)
      linarith only [hlf, hfar]
    obtain ⟨hlo, hhi, hdio, _, _⟩ :=
      (oneCyclePM_dyadic_and_exp_linear_form (by omega) (by omega) (Or.inr rfl) hc hklt).2 rfl
    have h2S1_lt : 2 ^ (S + 1) < 2 * 5 ^ k := by rw [pow_succ']; omega
    interval_cases k
    · have hS1 : S + 1 = 3 := unique_pow_two_in_dyadic hhi h2S1_lt (by norm_num) (by norm_num)
      have hS : S = 2 := by omega
      subst hS; norm_num at hdio; exact ⟨rfl, rfl, by omega⟩
    · have hS1 : S + 1 = 5 := unique_pow_two_in_dyadic hhi h2S1_lt (by norm_num) (by norm_num)
      have hS : S = 4 := by omega
      subst hS; norm_num at hdio; omega
    · have hS1 : S + 1 = 7 := unique_pow_two_in_dyadic hhi h2S1_lt (by norm_num) (by norm_num)
      have hS : S = 6 := by omega
      subst hS; norm_num at hdio; omega
    · have hS1 : S + 1 = 10 := unique_pow_two_in_dyadic hhi h2S1_lt (by norm_num) (by norm_num)
      have hS : S = 9 := by omega
      subst hS; norm_num at hdio; omega
    · have hS1 : S + 1 = 12 := unique_pow_two_in_dyadic hhi h2S1_lt (by norm_num) (by norm_num)
      have hS : S = 11 := by omega
      subst hS; norm_num at hdio; omega
    · have hS1 : S + 1 = 14 := unique_pow_two_in_dyadic hhi h2S1_lt (by norm_num) (by norm_num)
      have hS : S = 13 := by omega
      subst hS; norm_num at hdio; omega
    · have hS1 : S + 1 = 17 := unique_pow_two_in_dyadic hhi h2S1_lt (by norm_num) (by norm_num)
      have hS : S = 16 := by omega
      subst hS; norm_num at hdio; omega
    · have hS1 : S + 1 = 19 := unique_pow_two_in_dyadic hhi h2S1_lt (by norm_num) (by norm_num)
      have hS : S = 18 := by omega
      subst hS; norm_num at hdio; omega
    · have hS1 : S + 1 = 21 := unique_pow_two_in_dyadic hhi h2S1_lt (by norm_num) (by norm_num)
      have hS : S = 20 := by omega
      subst hS; norm_num at hdio; omega
  · rintro ⟨rfl, rfl, rfl⟩
    exact isPrimitiveOneCyclePM_5m1_1.1

/-- **Theorem 4.4 (`five_x_minus_one_primitive_one_cycles`)**:
Complete unconditional primitive `1`-cycle classification of `5x - 1` in `ℕ^+`:
ONLY `(k = 1, S = 2, x₀ = 1)`. -/
theorem five_x_minus_one_primitive_one_cycles (k S x₀ : ℕ) :
    IsPrimitiveOneCyclePM 5 (-1) k S x₀ ↔ k = 1 ∧ S = 2 ∧ x₀ = 1 := by
  constructor
  · intro hc; exact (five_x_minus_one_one_cycles k S x₀).mp hc.1
  · rintro ⟨rfl, rfl, rfl⟩; exact isPrimitiveOneCyclePM_5m1_1

private theorem not_oneCyclePM_of_even_before_odd {q k S x₀ a b : ℕ} {ε : ℤ}
    (hab : a < b) (hbS : b < S)
    (ha : compIterPM q ε a x₀ % 2 = 0) (hb : compIterPM q ε b x₀ % 2 = 1) :
    ¬ IsOneCyclePM q ε k S x₀ := by
  intro hc
  by_cases hka : a < k
  · have := hc.2.2.2.1 a hka; omega
  · have := hc.2.2.2.2.1 b (by omega) hbS; omega

private theorem compIterPM_mod_period {q S x₀ : ℕ} {ε : ℤ}
    (hper : compIterPM q ε S x₀ = x₀) :
    ∀ r : ℕ, compIterPM q ε r x₀ = compIterPM q ε (r % S) x₀ := by
  have hmul : ∀ m : ℕ, compIterPM q ε (S * m) x₀ = x₀ := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
        rw [Nat.mul_succ, compIterPM_add, ih, hper]
  intro r
  have hdiv : r = S * (r / S) + r % S := (Nat.div_add_mod r S).symm
  conv_lhs => rw [hdiv, compIterPM_add, hmul (r / S)]

/-- **Theorem 4.5 (`three_x_minus_one_two_cycle_17`) — Certified Nontrivial `2`-Cycle of `3x - 1`**:
The orbit of `x₀ = 17` under `3x - 1` (`17 → 25 → 37 → 55 → 82 → 41 → 61 → 91 → 136 → 68 → 34 → 17`)
has minimal positive period `S = 11`, contains `k = 7` odd steps (`{0, 1, 2, 3, 5, 6, 7}`), and
is NOT a `1`-cycle from ANY rotation `compIterPM 3 (-1) r 17` along the orbit! -/
theorem three_x_minus_one_two_cycle_17 :
    compIterPM 3 (-1) 11 17 = 17 ∧
    (∀ t, 0 < t → t < 11 → compIterPM 3 (-1) t 17 ≠ 17) ∧
    ((Finset.range 11).filter (fun i => compIterPM 3 (-1) i 17 % 2 = 1)).card = 7 ∧
    (∀ r k, ¬ IsOneCyclePM 3 (-1) k 11 (compIterPM 3 (-1) r 17)) := by
  have hper : compIterPM 3 (-1) 11 17 = 17 := rfl
  refine ⟨hper, ?_, ?_, ?_⟩
  · intro t ht0 ht11
    interval_cases t <;> norm_num [compIterPM, compStepPM]
  · have hset : (Finset.range 11).filter (fun i => compIterPM 3 (-1) i 17 % 2 = 1) =
        {0, 1, 2, 3, 5, 6, 7} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro ⟨hi, hodd⟩
        interval_cases i <;> simp_all [compIterPM, compStepPM]
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num [compIterPM, compStepPM]
    rw [hset]; norm_num
  · intro r k hc
    rw [compIterPM_mod_period hper r] at hc
    set r' := r % 11
    have hr' : r' < 11 := Nat.mod_lt r (by omega)
    interval_cases r'
    · exact not_oneCyclePM_of_even_before_odd (a := 4) (b := 5) (by omega) (by omega) rfl rfl hc
    · exact not_oneCyclePM_of_even_before_odd (a := 3) (b := 4) (by omega) (by omega) rfl rfl hc
    · exact not_oneCyclePM_of_even_before_odd (a := 2) (b := 3) (by omega) (by omega) rfl rfl hc
    · exact not_oneCyclePM_of_even_before_odd (a := 1) (b := 2) (by omega) (by omega) rfl rfl hc
    · exact not_oneCyclePM_of_even_before_odd (a := 0) (b := 1) (by omega) (by omega) rfl rfl hc
    · exact not_oneCyclePM_of_even_before_odd (a := 3) (b := 6) (by omega) (by omega) rfl rfl hc
    · exact not_oneCyclePM_of_even_before_odd (a := 2) (b := 5) (by omega) (by omega) rfl rfl hc
    · exact not_oneCyclePM_of_even_before_odd (a := 1) (b := 4) (by omega) (by omega) rfl rfl hc
    · exact not_oneCyclePM_of_even_before_odd (a := 0) (b := 3) (by omega) (by omega) rfl rfl hc
    · exact not_oneCyclePM_of_even_before_odd (a := 0) (b := 2) (by omega) (by omega) rfl rfl hc
    · exact not_oneCyclePM_of_even_before_odd (a := 0) (b := 1) (by omega) (by omega) rfl rfl hc

/-- **Theorem 4.6 (`five_x_plus_one_two_cycle_17`) — Certified Nontrivial `2`-Cycle of `5x + 1`**:
The orbit of `x₀ = 17` under `5x + 1` (`17 → 43 → 108 → 54 → 27 → 68 → 34 → 17`)
has minimal positive period `S = 7`, contains `k = 3` odd steps (`{0, 1, 4}`), and
is NOT a `1`-cycle from ANY rotation `compIterPM 5 1 r 17` along the orbit! -/
theorem five_x_plus_one_two_cycle_17 :
    compIterPM 5 1 7 17 = 17 ∧
    (∀ t, 0 < t → t < 7 → compIterPM 5 1 t 17 ≠ 17) ∧
    ((Finset.range 7).filter (fun i => compIterPM 5 1 i 17 % 2 = 1)).card = 3 ∧
    (∀ r k, ¬ IsOneCyclePM 5 1 k 7 (compIterPM 5 1 r 17)) := by
  have hper : compIterPM 5 1 7 17 = 17 := rfl
  refine ⟨hper, ?_, ?_, ?_⟩
  · intro t ht0 ht7
    interval_cases t <;> norm_num [compIterPM, compStepPM]
  · have hset : (Finset.range 7).filter (fun i => compIterPM 5 1 i 17 % 2 = 1) =
        {0, 1, 4} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro ⟨hi, hodd⟩
        interval_cases i <;> simp_all [compIterPM, compStepPM]
      · rintro (rfl | rfl | rfl) <;> norm_num [compIterPM, compStepPM]
    rw [hset]; norm_num
  · intro r k hc
    rw [compIterPM_mod_period hper r] at hc
    set r' := r % 7
    have hr' : r' < 7 := Nat.mod_lt r (by omega)
    interval_cases r'
    · exact not_oneCyclePM_of_even_before_odd (a := 2) (b := 4) (by omega) (by omega) rfl rfl hc
    · exact not_oneCyclePM_of_even_before_odd (a := 1) (b := 3) (by omega) (by omega) rfl rfl hc
    · exact not_oneCyclePM_of_even_before_odd (a := 0) (b := 2) (by omega) (by omega) rfl rfl hc
    · exact not_oneCyclePM_of_even_before_odd (a := 0) (b := 1) (by omega) (by omega) rfl rfl hc
    · exact not_oneCyclePM_of_even_before_odd (a := 1) (b := 3) (by omega) (by omega) rfl rfl hc
    · exact not_oneCyclePM_of_even_before_odd (a := 0) (b := 2) (by omega) (by omega) rfl rfl hc
    · exact not_oneCyclePM_of_even_before_odd (a := 0) (b := 1) (by omega) (by omega) rfl rfl hc

end FourMapOneCycleClassification

/-! ## Part 5: Master Capstone -/

section EffectiveLog235Master

/-- **Master Capstone (`effective_log235_and_five_x_one_cycles_master`)**:
Unifies all four unconditional zero-PNT pillars of this module:
1. Universal `(k + 1) × (k + 1)` strict-sign non-vanishing (`det ≠ 0`) for any `k ≥ 1`,
   positive nodes `0 < r₀ < ... < r_k`, exponents `e`, degree `D ≤ k + ∑ e_i`, and shift center `c`.
2. Unconditional zero-PNT effective `{2, 3, 5}` Rhin measures (`κ = 22` via `SmoothChebyshevLcm`):
   - `10^(-94) / k^22 ≤ |S log 2 - k log 5|` (`∀ k ≥ 1, S : ℕ`),
   - `10^(-85) / k^22 ≤ |S log 2 - k log 5|` (`∀ k ≥ 10, S : ℕ`),
   - `10^(-112) / H^22 ≤ |u₀ + u₁ log 2 + u₂ log 3 + u₃ log 5|` (`(u₁, u₂, u₃) ≠ 0`).
3. Complete unconditional primitive `1`-cycle classifications in `ℕ^+` for all four maps
   (`3x + 1`, `3x - 1`, `5x + 1`, `5x - 1`).
4. Certified nontrivial `2`-cycle contrast witnesses (`3x - 1` at `x₀ = 17` of period `11`,
   `5x + 1` at `x₀ = 17` of period `7`), neither a `1`-cycle from any rotation. -/
theorem effective_log235_and_five_x_one_cycles_master :
    (∀ (k : ℕ) (r : Fin (k + 1) → ℝ) (e : Fin (k + 1) → ℕ) (D : ℕ) (c : ℝ),
      0 < r 0 → StrictMono r → D ≤ k + ∑ i, e i →
      (approxRatMatrix r e D c).det ≠ 0 ∧ (approxIntMatrix r e D c).det ≠ 0) ∧
    (∀ {k : ℕ}, 1 ≤ k → ∀ S : ℕ,
      (10 : ℝ) ^ (-94 : ℤ) / (k : ℝ) ^ 22 ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 5|) ∧
    (∀ {k : ℕ}, 10 ≤ k → ∀ S : ℕ,
      (10 : ℝ) ^ (-85 : ℤ) / (k : ℝ) ^ 22 ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 5|) ∧
    (∀ u0 u1 u2 u3 : ℤ, u1 ≠ 0 ∨ u2 ≠ 0 ∨ u3 ≠ 0 →
      (10 : ℝ) ^ (-112 : ℤ) / ((max u1.natAbs (max u2.natAbs u3.natAbs) : ℕ) : ℝ) ^ 22 ≤
        |(u0 : ℝ) + (u1 : ℝ) * Real.log 2 + (u2 : ℝ) * Real.log 3 + (u3 : ℝ) * Real.log 5|) ∧
    (∀ k S x₀ : ℕ, IsPrimitiveOneCyclePM 3 1 k S x₀ ↔ k = 1 ∧ S = 2 ∧ x₀ = 1) ∧
    (∀ k S x₀ : ℕ, IsPrimitiveOneCyclePM 3 (-1) k S x₀ ↔
      (k = 1 ∧ S = 1 ∧ x₀ = 1) ∨ (k = 2 ∧ S = 3 ∧ x₀ = 5)) ∧
    (∀ k S x₀ : ℕ, IsPrimitiveOneCyclePM 5 1 k S x₀ ↔
      (k = 2 ∧ S = 5 ∧ x₀ = 1) ∨ (k = 3 ∧ S = 7 ∧ x₀ = 13)) ∧
    (∀ k S x₀ : ℕ, IsPrimitiveOneCyclePM 5 (-1) k S x₀ ↔ k = 1 ∧ S = 2 ∧ x₀ = 1) ∧
    (compIterPM 3 (-1) 11 17 = 17 ∧
      (∀ t, 0 < t → t < 11 → compIterPM 3 (-1) t 17 ≠ 17) ∧
      ((Finset.range 11).filter (fun i => compIterPM 3 (-1) i 17 % 2 = 1)).card = 7 ∧
      (∀ r k, ¬ IsOneCyclePM 3 (-1) k 11 (compIterPM 3 (-1) r 17))) ∧
    (compIterPM 5 1 7 17 = 17 ∧
      (∀ t, 0 < t → t < 7 → compIterPM 5 1 t 17 ≠ 17) ∧
      ((Finset.range 7).filter (fun i => compIterPM 5 1 i 17 % 2 = 1)).card = 3 ∧
      (∀ r k, ¬ IsOneCyclePM 5 1 k 7 (compIterPM 5 1 r 17))) :=
  ⟨fun _ r e D c hr0 hrm hD => universal_approx_matrix_det_ne_zero r e D c hr0 hrm hD,
   fun hk S => effective_linear_form_log2_log5 hk S,
   fun hk S => effective_linear_form_log2_log5_ge10 hk S,
   fun u0 u1 u2 u3 hne => effective_linear_independence_1_log2_log3_log5 u0 u1 u2 u3 hne,
   three_x_plus_one_primitive_one_cycles,
   three_x_minus_one_primitive_one_cycles,
   five_x_plus_one_primitive_one_cycles,
   five_x_minus_one_primitive_one_cycles,
   three_x_minus_one_two_cycle_17,
   five_x_plus_one_two_cycle_17⟩

end EffectiveLog235Master

end
