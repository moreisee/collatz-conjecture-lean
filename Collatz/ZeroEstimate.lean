module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bivariate Resultant, Shift-Non-Associate Lemma, and Schneider Zero Estimate on `𝔾_a × 𝔾_m`

This file proves **Proposition 2.1** of Route C (the elementary zero estimate for Schneider's
interpolation determinant on `𝔾_a × 𝔾_m`, zero derivatives, zero Siegel's lemma, zero Hilbert
polynomials):

1. **Bivariate Polynomial Bi-degree & Univariate Sylvester Resultant on `(ℚ[X])[Y]`**:
   - `degX`, `degY`, `bivarEval`, `bivarResultant` (wrapping `Polynomial.resultant`).
   - Exact additivity of `degX` on nonzero products (`degX_mul`).
   - Common-root vanishing (`bivarResultant_eval_eq_zero`), coprime non-vanishing over
     `FractionRing (Polynomial ℚ)` (`bivarResultant_ne_zero_of_isCoprime_fractionRing`,
     `bivarResultant_ne_zero_of_irreducible_not_dvd`), and the bi-degree Bézout bound
     (`natDegree_bivarResultant_le`: `natDegree (Res_Y(F, G)) ≤ degX F * degY G + degY F * degX G`).
2. **Shift-Non-Associate Lemma on `(ℚ[X])[Y]`**:
   - Automorphisms `bivarShift a b` (`P(X, Y) ↦ P(X + a, b * Y)`).
   - `not_associated_bivarShift` and `not_associated_bivarShift_inv`: for any irreducible `F` with
     `Y ∤ F` and pairs `(a₁, b₁), (a₂, b₂)` with `0 < b₁, 0 < b₂`, `a₁ ≠ a₂`, `b₁ ≠ b₂`, the
     translates `F(X - a₁, b₁⁻¹ Y)` and `F(X - a₂, b₂⁻¹ Y)` are non-associate irreducibles.
3. **Schneider Zero Estimate & Full-Rank Nonzero Integer Submatrix Determinant**:
   - `gridX_injective`, `gridY_injective`.
   - `schneider_zero_estimate`: no nonzero polynomial `P ∈ (ℚ[X])[Y]` of bi-degree `(< L, < K)`
     vanishes on the grid `{(r*k + s*S, 2^r * 3^s) | (r, s) ∈ Fin R × Fin S₀}`.
   - `schneider_exists_nonzero_int_det_pair`, `schneider_exists_nonzero_int_det`, and
     `schneider_exists_real_det_ge_one`: full column rank `M = K * L` over `ℚ` and existence of
     an injective row selection `sel : Fin (K * L) → Fin R × Fin S₀` whose `(K * L) × (K * L)`
     integer submatrix has `det ≠ 0` (hence `1 ≤ |(det : ℝ)|`).
-/

@[expose] public section

open Polynomial

/-!
## 1. Bivariate Polynomials `(ℚ[X])[Y]`: Bi-degree and Evaluation
-/

/-- The `Y`-degree (outer polynomial degree) of `P : Polynomial (Polynomial ℚ)`. -/
noncomputable def degY (P : Polynomial (Polynomial ℚ)) : ℕ :=
  P.natDegree

/-- The `X`-degree (maximum inner polynomial degree over all `Y`-coefficients) of
`P : Polynomial (Polynomial ℚ)`. -/
noncomputable def degX (P : Polynomial (Polynomial ℚ)) : ℕ :=
  P.support.sup (fun j => (P.coeff j).natDegree)

/-- Evaluation `P(x₀, y₀) ∈ ℚ` of `P : Polynomial (Polynomial ℚ)` as a ring homomorphism. -/
noncomputable def bivarEvalHom (x₀ y₀ : ℚ) : Polynomial (Polynomial ℚ) →+* ℚ :=
  Polynomial.eval₂RingHom (Polynomial.evalRingHom x₀) y₀

/-- Evaluation `P(x₀, y₀) ∈ ℚ` of `P : Polynomial (Polynomial ℚ)`. -/
noncomputable def bivarEval (x₀ y₀ : ℚ) (P : Polynomial (Polynomial ℚ)) : ℚ :=
  bivarEvalHom x₀ y₀ P

section BivarBasic

theorem bivarEval_eq_eval₂ (x₀ y₀ : ℚ) (P : Polynomial (Polynomial ℚ)) :
    bivarEval x₀ y₀ P = P.eval₂ (Polynomial.evalRingHom x₀) y₀ := rfl

@[simp] theorem bivarEval_zero (x₀ y₀ : ℚ) : bivarEval x₀ y₀ 0 = 0 := map_zero _
@[simp] theorem bivarEval_one (x₀ y₀ : ℚ) : bivarEval x₀ y₀ 1 = 1 := map_one _
@[simp] theorem bivarEval_add (x₀ y₀ : ℚ) (P Q : Polynomial (Polynomial ℚ)) :
    bivarEval x₀ y₀ (P + Q) = bivarEval x₀ y₀ P + bivarEval x₀ y₀ Q := map_add _ P Q
@[simp] theorem bivarEval_mul (x₀ y₀ : ℚ) (P Q : Polynomial (Polynomial ℚ)) :
    bivarEval x₀ y₀ (P * Q) = bivarEval x₀ y₀ P * bivarEval x₀ y₀ Q := map_mul _ P Q
@[simp] theorem bivarEval_C (x₀ y₀ : ℚ) (p : Polynomial ℚ) :
    bivarEval x₀ y₀ (C p) = p.eval x₀ := by
  simp [bivarEval, bivarEvalHom]
@[simp] theorem bivarEval_X (x₀ y₀ : ℚ) :
    bivarEval x₀ y₀ X = y₀ := by
  simp [bivarEval, bivarEvalHom]
@[simp] theorem bivarEval_pow (x₀ y₀ : ℚ) (P : Polynomial (Polynomial ℚ)) (n : ℕ) :
    bivarEval x₀ y₀ (P ^ n) = (bivarEval x₀ y₀ P) ^ n := map_pow _ P n

theorem coeff_natDegree_le_degX (P : Polynomial (Polynomial ℚ)) (j : ℕ) :
    (P.coeff j).natDegree ≤ degX P := by
  by_cases hj : j ∈ P.support
  · exact Finset.le_sup (f := fun i => (P.coeff i).natDegree) hj
  · rw [Polynomial.notMem_support_iff.mp hj]
    simp

theorem degX_le_iff (P : Polynomial (Polynomial ℚ)) (d : ℕ) :
    degX P ≤ d ↔ ∀ j : ℕ, (P.coeff j).natDegree ≤ d := by
  constructor
  · intro h j
    exact le_trans (coeff_natDegree_le_degX P j) h
  · intro h
    unfold degX
    exact Finset.sup_le fun j _ => h j

@[simp] theorem degX_zero : degX 0 = 0 := by
  simp [degX]

@[simp] theorem degX_one : degX 1 = 0 := by
  rw [← Nat.le_zero, degX_le_iff]
  intro j
  by_cases hj : j = 0
  · subst hj; simp
  · simp [Polynomial.coeff_one, hj]

@[simp] theorem degX_C (p : Polynomial ℚ) : degX (C p) = p.natDegree := by
  apply le_antisymm
  · rw [degX_le_iff]
    intro j
    by_cases hj : j = 0
    · subst hj; simp
    · simp [Polynomial.coeff_C, hj]
  · simpa using coeff_natDegree_le_degX (C p) 0

@[simp] theorem degX_X : degX (X : Polynomial (Polynomial ℚ)) = 0 := by
  rw [← Nat.le_zero, degX_le_iff]
  intro j
  by_cases hj : j = 1
  · subst hj; simp
  · simp [Polynomial.coeff_X, Ne.symm hj]

theorem degX_add_le (P Q : Polynomial (Polynomial ℚ)) :
    degX (P + Q) ≤ max (degX P) (degX Q) := by
  rw [degX_le_iff]
  intro j
  rw [Polynomial.coeff_add]
  exact le_trans (Polynomial.natDegree_add_le _ _)
    (max_le_max (coeff_natDegree_le_degX P j) (coeff_natDegree_le_degX Q j))

private theorem natDegree_sum_le_of_le {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (d : ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ d) :
    (∑ i ∈ s, f i).natDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · exact h a (Finset.mem_insert_self a s)
    · exact ih fun i hi => h i (Finset.mem_insert_of_mem hi)

private theorem natDegree_prod_le_sum {ι R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → Polynomial R) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, (f i).natDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact le_trans (Polynomial.natDegree_mul_le) (Nat.add_le_add_left ih _)

private theorem coeff_finset_sum' {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (j : ℕ) :
    (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

theorem degX_sum_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial (Polynomial ℚ)) (d : ℕ)
    (h : ∀ i ∈ s, degX (f i) ≤ d) : degX (∑ i ∈ s, f i) ≤ d := by
  rw [degX_le_iff]
  intro j
  rw [coeff_finset_sum']
  exact natDegree_sum_le_of_le s _ d fun i hi =>
    le_trans (coeff_natDegree_le_degX (f i) j) (h i hi)

theorem degX_mul_le (P Q : Polynomial (Polynomial ℚ)) :
    degX (P * Q) ≤ degX P + degX Q := by
  rw [degX_le_iff]
  intro j
  rw [Polynomial.coeff_mul]
  apply natDegree_sum_le_of_le
  intro x _
  exact le_trans Polynomial.natDegree_mul_le
    (Nat.add_le_add (coeff_natDegree_le_degX P x.1) (coeff_natDegree_le_degX Q x.2))

private theorem exists_max_degX_coeff {P : Polynomial (Polynomial ℚ)} (hP : P ≠ 0) :
    ∃ j ∈ P.support, (P.coeff j).natDegree = degX P ∧
      ∀ i, j < i → (P.coeff i).natDegree < degX P ∨ P.coeff i = 0 := by
  classical
  have hne : P.support.Nonempty := Polynomial.support_nonempty.mpr hP
  obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_mem_eq_sup P.support hne (fun i => (P.coeff i).natDegree)
  let T := P.support.filter (fun i => (P.coeff i).natDegree = degX P)
  have hTne : T.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨hj₀, hmax.symm⟩⟩
  let j := T.max' hTne
  have hjT : j ∈ T := Finset.max'_mem T hTne
  have hj_mem : j ∈ P.support := (Finset.mem_filter.mp hjT).1
  have hj_deg : (P.coeff j).natDegree = degX P := (Finset.mem_filter.mp hjT).2
  refine ⟨j, hj_mem, hj_deg, fun i hij => ?_⟩
  by_cases hi : P.coeff i = 0
  · exact Or.inr hi
  · left
    have hi_supp : i ∈ P.support := Polynomial.mem_support_iff.mpr hi
    have hle : (P.coeff i).natDegree ≤ degX P := coeff_natDegree_le_degX P i
    have hne_deg : (P.coeff i).natDegree ≠ degX P := by
      intro heq
      have hiT : i ∈ T := Finset.mem_filter.mpr ⟨hi_supp, heq⟩
      have hle_j : i ≤ j := Finset.le_max' T i hiT
      omega
    omega

/-- Exact additivity of `degX` for nonzero polynomials in `(ℚ[X])[Y]`. -/
theorem degX_mul {P Q : Polynomial (Polynomial ℚ)} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    degX (P * Q) = degX P + degX Q := by
  classical
  apply le_antisymm (degX_mul_le P Q)
  obtain ⟨j₁, hj₁_supp, hj₁_deg, hj₁_max⟩ := exists_max_degX_coeff hP
  obtain ⟨j₂, hj₂_supp, hj₂_deg, hj₂_max⟩ := exists_max_degX_coeff hQ
  have hP1 : P.coeff j₁ ≠ 0 := Polynomial.mem_support_iff.mp hj₁_supp
  have hQ2 : Q.coeff j₂ ≠ 0 := Polynomial.mem_support_iff.mp hj₂_supp
  have hmain_deg : (P.coeff j₁ * Q.coeff j₂).natDegree = degX P + degX Q := by
    rw [Polynomial.natDegree_mul hP1 hQ2, hj₁_deg, hj₂_deg]
  have hpair_mem : (j₁, j₂) ∈ Finset.antidiagonal (j₁ + j₂) := Finset.mem_antidiagonal.mpr rfl
  let rest := (Finset.antidiagonal (j₁ + j₂)).erase (j₁, j₂)
  have hcoeff : (P * Q).coeff (j₁ + j₂) =
      P.coeff j₁ * Q.coeff j₂ + ∑ x ∈ rest, P.coeff x.1 * Q.coeff x.2 := by
    rw [Polynomial.coeff_mul]
    exact (Finset.add_sum_erase _ _ hpair_mem).symm
  have hrest_zero_or_lt :
      ∑ x ∈ rest, P.coeff x.1 * Q.coeff x.2 = 0 ∨
        (∑ x ∈ rest, P.coeff x.1 * Q.coeff x.2).natDegree < degX P + degX Q := by
    by_cases hsum0 : ∑ x ∈ rest, P.coeff x.1 * Q.coeff x.2 = 0
    · exact Or.inl hsum0
    · right
      have hlt_all : ∀ x ∈ rest, P.coeff x.1 * Q.coeff x.2 = 0 ∨
          (P.coeff x.1 * Q.coeff x.2).natDegree < degX P + degX Q := by
        intro x hx
        have hx_ne : x ≠ (j₁, j₂) := (Finset.mem_erase.mp hx).1
        have hx_sum : x.1 + x.2 = j₁ + j₂ := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
        have hgt : j₁ < x.1 ∨ j₂ < x.2 := by
          by_contra h
          push Not at h
          have hx1 : x.1 = j₁ := by omega
          have hx2 : x.2 = j₂ := by omega
          exact hx_ne (Prod.ext hx1 hx2)
        rcases hgt with hgt1 | hgt2
        · rcases hj₁_max x.1 hgt1 with hlt1 | hz1
          · right
            have hle2 := coeff_natDegree_le_degX Q x.2
            exact lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)
          · left; simp [hz1]
        · rcases hj₂_max x.2 hgt2 with hlt2 | hz2
          · right
            have hle1 := coeff_natDegree_le_degX P x.1
            exact lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)
          · left; simp [hz2]
      have hpos_sum : 0 < degX P + degX Q := by
        by_contra h0
        have hsum_zero : ∑ x ∈ rest, P.coeff x.1 * Q.coeff x.2 = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          rcases hlt_all x hx with hz | hlt
          · exact hz
          · omega
        exact hsum0 hsum_zero
      have hle_pred : (∑ x ∈ rest, P.coeff x.1 * Q.coeff x.2).natDegree ≤ degX P + degX Q - 1 := by
        apply natDegree_sum_le_of_le
        intro x hx
        rcases hlt_all x hx with hz | hlt
        · simp [hz]
        · omega
      omega
  have hcoeff_deg : ((P * Q).coeff (j₁ + j₂)).natDegree = degX P + degX Q := by
    rw [hcoeff]
    rcases hrest_zero_or_lt with h0 | hlt
    · rw [h0, add_zero, hmain_deg]
    · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hmain_deg]; exact hlt), hmain_deg]
  calc
    degX P + degX Q = ((P * Q).coeff (j₁ + j₂)).natDegree := hcoeff_deg.symm
    _ ≤ degX (P * Q) := coeff_natDegree_le_degX (P * Q) (j₁ + j₂)

theorem degX_dvd_le {P Q : Polynomial (Polynomial ℚ)} (hQ : Q ≠ 0) (hdvd : P ∣ Q) :
    degX P ≤ degX Q := by
  rcases hdvd with ⟨R, rfl⟩
  have hP : P ≠ 0 := left_ne_zero_of_mul hQ
  have hR : R ≠ 0 := right_ne_zero_of_mul hQ
  rw [degX_mul hP hR]
  omega

theorem degY_dvd_le {P Q : Polynomial (Polynomial ℚ)} (hQ : Q ≠ 0) (hdvd : P ∣ Q) :
    degY P ≤ degY Q := by
  rcases hdvd with ⟨R, rfl⟩
  have hP : P ≠ 0 := left_ne_zero_of_mul hQ
  have hR : R ≠ 0 := right_ne_zero_of_mul hQ
  unfold degY
  rw [Polynomial.natDegree_mul hP hR]
  omega

theorem degX_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial (Polynomial ℚ))
    (h : ∀ i ∈ s, f i ≠ 0) :
    degX (∏ i ∈ s, f i) = ∑ i ∈ s, degX (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : f a ≠ 0 := h a (Finset.mem_insert_self a s)
    have hs0 : ∏ i ∈ s, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi =>
      h i (Finset.mem_insert_of_mem hi)
    rw [degX_mul ha0 hs0, ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem degY_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial (Polynomial ℚ))
    (h : ∀ i ∈ s, f i ≠ 0) :
    degY (∏ i ∈ s, f i) = ∑ i ∈ s, degY (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [degY]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : f a ≠ 0 := h a (Finset.mem_insert_self a s)
    have hs0 : ∏ i ∈ s, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi =>
      h i (Finset.mem_insert_of_mem hi)
    unfold degY at ih ⊢
    rw [Polynomial.natDegree_mul ha0 hs0, ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem isUnit_bivar_iff {P : Polynomial (Polynomial ℚ)} :
    IsUnit P ↔ ∃ c : ℚ, c ≠ 0 ∧ P = C (C c) := by
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := Polynomial.isUnit_iff.mp h
    obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.mp hp
    exact ⟨c, hc.ne_zero, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact Polynomial.isUnit_C.mpr (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))

theorem degX_or_degY_pos_of_not_isUnit {P : Polynomial (Polynomial ℚ)}
    (hP0 : P ≠ 0) (hnu : ¬ IsUnit P) : 1 ≤ degX P ∨ 1 ≤ degY P := by
  by_contra h
  push Not at h
  have hY0 : P.natDegree = 0 := by unfold degY at h; omega
  have hPeq : P = C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hY0
  have hX0 : (P.coeff 0).natDegree = 0 := by
    have := coeff_natDegree_le_degX P 0
    omega
  have hp_eq : P.coeff 0 = C ((P.coeff 0).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hX0
  have hc_ne : (P.coeff 0).coeff 0 ≠ 0 := by
    intro hc0
    apply hP0
    rw [hPeq, hp_eq, hc0, map_zero, map_zero]
  exact hnu (isUnit_bivar_iff.mpr ⟨(P.coeff 0).coeff 0, hc_ne, by conv_lhs => rw [hPeq, hp_eq]⟩)

end BivarBasic

/-!
## 2. Univariate Sylvester Resultant on `(ℚ[X])[Y]` and Bézout Bi-Degree Bound
-/

/-- The `Y`-resultant `Res_Y(F, G) ∈ ℚ[X]` of two bivariate polynomials `F, G ∈ (ℚ[X])[Y]`. -/
noncomputable def bivarResultant (F G : Polynomial (Polynomial ℚ)) : Polynomial ℚ :=
  Polynomial.resultant F G

section BivarResultant

/-- **Common-Root Vanishing**: if `F(x₀, y₀) = 0` and `G(x₀, y₀) = 0` (with at least one having
positive `Y`-degree), then `Res_Y(F, G)(x₀) = 0`. -/
theorem bivarResultant_eval_eq_zero {F G : Polynomial (Polynomial ℚ)}
    (hdeg : F.natDegree ≠ 0 ∨ G.natDegree ≠ 0) {x₀ y₀ : ℚ}
    (hF : bivarEval x₀ y₀ F = 0) (hG : bivarEval x₀ y₀ G = 0) :
    (bivarResultant F G).eval x₀ = 0 := by
  obtain ⟨p, q, _, _, hbez⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant F G le_rfl le_rfl hdeg
  have heval := congrArg (bivarEval x₀ y₀) hbez
  simp only [bivarEval_add, bivarEval_mul, bivarEval_C, hF, hG, zero_mul, add_zero] at heval
  exact heval.symm

/-- **Coprime Non-Vanishing**: if `F, G ∈ (ℚ[X])[Y]` are coprime over the rational function field
`FractionRing (Polynomial ℚ)`, then `Res_Y(F, G) ≠ 0`. -/
theorem bivarResultant_ne_zero_of_isCoprime_fractionRing {F G : Polynomial (Polynomial ℚ)}
    (hcop : IsCoprime
      (F.map (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))))
      (G.map (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))))) :
    bivarResultant F G ≠ 0 := by
  let K := FractionRing (Polynomial ℚ)
  let ι : Polynomial ℚ →+* K := algebraMap (Polynomial ℚ) K
  have hinj : Function.Injective ι := IsFractionRing.injective (Polynomial ℚ) K
  have hdegF : (F.map ι).natDegree = F.natDegree := Polynomial.natDegree_map_eq_of_injective hinj F
  have hdegG : (G.map ι).natDegree = G.natDegree := Polynomial.natDegree_map_eq_of_injective hinj G
  intro hres0
  have hmap0 : Polynomial.resultant (F.map ι) (G.map ι) = 0 := by
    have h1 := Polynomial.resultant_map_map F G F.natDegree G.natDegree ι
    have h2 : Polynomial.resultant (F.map ι) (G.map ι) =
        Polynomial.resultant (F.map ι) (G.map ι) F.natDegree G.natDegree := by
      rw [hdegF, hdegG]
    rw [h2, h1]
    unfold bivarResultant at hres0
    rw [hres0, map_zero]
  have hnotcop := (Polynomial.resultant_eq_zero_iff.mp hmap0).2
  exact hnotcop hcop

/-- Any irreducible polynomial `F ∈ (ℚ[X])[Y]` of positive `Y`-degree is primitive over `ℚ[X]`. -/
theorem isPrimitive_of_irreducible_of_natDegree_pos {F : Polynomial (Polynomial ℚ)}
    (hF : Irreducible F) (hpos : 0 < F.natDegree) : F.IsPrimitive := by
  intro r hr
  rcases hr with ⟨Q, hQ⟩
  rcases hF.isUnit_or_isUnit hQ with huC | huQ
  · exact Polynomial.isUnit_C.mp huC
  · exfalso
    have hQ0 : Q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit huQ
    have hF0 : F.natDegree = 0 := by
      rw [hQ]
      have hle := Polynomial.natDegree_mul_le (p := C r) (q := Q)
      simp only [Polynomial.natDegree_C, hQ0, add_zero] at hle
      omega
    omega

/-- **Irreducible Non-Divisor Resultant Non-Vanishing**: if `F ∈ (ℚ[X])[Y]` is irreducible with
`0 < degY F` and `F ∤ G`, then `Res_Y(F, G) ≠ 0`. -/
theorem bivarResultant_ne_zero_of_irreducible_not_dvd {F G : Polynomial (Polynomial ℚ)}
    (hF : Irreducible F) (hpos : 0 < F.natDegree) (hndvd : ¬ (F ∣ G)) :
    bivarResultant F G ≠ 0 := by
  let K := FractionRing (Polynomial ℚ)
  let ι : Polynomial ℚ →+* K := algebraMap (Polynomial ℚ) K
  have hprim : F.IsPrimitive := isPrimitive_of_irreducible_of_natDegree_pos hF hpos
  have hF_irr_K : Irreducible (F.map ι) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := K) hprim).mp hF
  have hndvd_K : ¬ (F.map ι ∣ G.map ι) := by
    intro hdvd
    exact hndvd ((Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map K hprim).mpr hdvd)
  have hcop_K : IsCoprime (F.map ι) (G.map ι) := by
    let d := EuclideanDomain.gcd (F.map ι) (G.map ι)
    have hdF : d ∣ F.map ι := EuclideanDomain.gcd_dvd_left _ _
    have hdG : d ∣ G.map ι := EuclideanDomain.gcd_dvd_right _ _
    rcases hdF with ⟨q, hq⟩
    rcases hF_irr_K.isUnit_or_isUnit hq with hud | huq
    · obtain ⟨u, hu⟩ := hud
      refine ⟨C (1 : K) * (↑u⁻¹ * EuclideanDomain.gcdA (F.map ι) (G.map ι)),
        C (1 : K) * (↑u⁻¹ * EuclideanDomain.gcdB (F.map ι) (G.map ι)), ?_⟩
      have hbez := EuclideanDomain.gcd_eq_gcd_ab (F.map ι) (G.map ι)
      change d = F.map ι * EuclideanDomain.gcdA (F.map ι) (G.map ι) +
        G.map ι * EuclideanDomain.gcdB (F.map ι) (G.map ι) at hbez
      rw [← hu] at hbez
      calc
        C (1 : K) * (↑u⁻¹ * EuclideanDomain.gcdA (F.map ι) (G.map ι)) * F.map ι +
            C (1 : K) * (↑u⁻¹ * EuclideanDomain.gcdB (F.map ι) (G.map ι)) * G.map ι
            = ↑u⁻¹ * (F.map ι * EuclideanDomain.gcdA (F.map ι) (G.map ι) +
                G.map ι * EuclideanDomain.gcdB (F.map ι) (G.map ι)) := by
              simp only [map_one, one_mul]; ring
        _ = ↑u⁻¹ * (u : Polynomial K) := by rw [← hbez]
        _ = 1 := Units.inv_mul u
    · exfalso
      obtain ⟨u, hu⟩ := huq
      have hFd : F.map ι ∣ d := ⟨↑u⁻¹, by rw [hq, ← hu, mul_assoc, Units.mul_inv, mul_one]⟩
      exact hndvd_K (dvd_trans hFd hdG)
  exact bivarResultant_ne_zero_of_isCoprime_fractionRing hcop_K

/-- **Bi-Degree Bézout Bound**:
`natDegree (Res_Y(F, G)) ≤ degX F * degY G + degY F * degX G`. -/
theorem natDegree_bivarResultant_le (F G : Polynomial (Polynomial ℚ)) :
    (bivarResultant F G).natDegree ≤ degX F * degY G + degY F * degX G := by
  classical
  let m := F.natDegree
  let n := G.natDegree
  unfold bivarResultant Polynomial.resultant
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_le
  intro σ _
  have hsign : ∀ (p : Polynomial ℚ), (Equiv.Perm.sign σ • p).natDegree ≤ p.natDegree := by
    intro p
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
    · rw [h1, one_smul]
    · rw [h1, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul, Polynomial.natDegree_neg]
  refine le_trans (hsign _) ?_
  refine le_trans (natDegree_prod_le_sum Finset.univ _) ?_
  have hcol : ∀ j : Fin (m + n),
      (Polynomial.sylvester F G m n (σ j) j).natDegree ≤
        if j.val < m then degX G else degX F := by
    intro j
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Fin.val_castAdd,
        j₁.isLt, ↓reduceIte]
      split_ifs
      · exact coeff_natDegree_le_degX G _
      · simp
    | right j₂ =>
      have hnotlt : ¬ (m + j₂.val < m) := by omega
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Fin.val_natAdd,
        hnotlt, ↓reduceIte]
      split_ifs
      · exact coeff_natDegree_le_degX F _
      · simp
  calc
    ∑ j : Fin (m + n), (Polynomial.sylvester F G m n (σ j) j).natDegree
        ≤ ∑ j : Fin (m + n), (if j.val < m then degX G else degX F) :=
          Finset.sum_le_sum fun j _ => hcol j
    _ = (∑ _j : Fin m, degX G) + (∑ _j : Fin n, degX F) := by
          rw [Fin.sum_univ_add]
          congr 1
          · apply Finset.sum_congr rfl; intro j _; simp [j.isLt]
          · apply Finset.sum_congr rfl; intro j _
            have : ¬ (m + j.val < m) := by omega
            simp [this]
    _ = degX F * degY G + degY F * degX G := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          unfold degY
          change m * degX G + n * degX F = degX F * n + m * degX G
          ring

end BivarResultant

/-!
## 3. Bivariate Shift Automorphisms and the Shift-Non-Associate Lemma
-/

/-- Inner variable shift `p(X) ↦ p(X + a)` on `ℚ[X]`. -/
noncomputable def shiftX (a : ℚ) : Polynomial ℚ →+* Polynomial ℚ :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + Polynomial.C a)

/-- Bivariate shift `P(X, Y) ↦ P(X + a, b * Y)` on `(ℚ[X])[Y]`. -/
noncomputable def bivarShift (a b : ℚ) : Polynomial (Polynomial ℚ) →+* Polynomial (Polynomial ℚ) :=
  Polynomial.eval₂RingHom (Polynomial.C.comp (shiftX a)) (Polynomial.C (Polynomial.C b) * Polynomial.X)

section ShiftNonAssociate

theorem shiftX_eq_comp (a : ℚ) (p : Polynomial ℚ) :
    shiftX a p = p.comp (Polynomial.X + Polynomial.C a) := rfl

@[simp] theorem shiftX_eval (a x : ℚ) (p : Polynomial ℚ) :
    (shiftX a p).eval x = p.eval (x + a) := by
  rw [shiftX_eq_comp, Polynomial.eval_comp]
  simp

theorem shiftX_comp (a₁ a₂ : ℚ) (p : Polynomial ℚ) :
    shiftX a₁ (shiftX a₂ p) = shiftX (a₁ + a₂) p := by
  rw [shiftX_eq_comp, shiftX_eq_comp, shiftX_eq_comp, Polynomial.comp_assoc]
  congr 1
  simp [add_assoc]

@[simp] theorem shiftX_zero (p : Polynomial ℚ) : shiftX 0 p = p := by
  rw [shiftX_eq_comp]
  simp

@[simp] theorem shiftX_natDegree (a : ℚ) (p : Polynomial ℚ) :
    (shiftX a p).natDegree = p.natDegree := by
  rw [shiftX_eq_comp, Polynomial.natDegree_comp]
  have h1 : (Polynomial.X + Polynomial.C a).natDegree = 1 :=
    Polynomial.natDegree_X_add_C a
  rw [h1, mul_one]

@[simp] theorem shiftX_leadingCoeff (a : ℚ) (p : Polynomial ℚ) :
    (shiftX a p).leadingCoeff = p.leadingCoeff := by
  rw [shiftX_eq_comp]
  have hmon : (Polynomial.X + Polynomial.C a).Monic := Polynomial.monic_X_add_C a
  rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; decide)]
  rw [hmon.leadingCoeff, one_pow, mul_one]

theorem shiftX_injective (a : ℚ) : Function.Injective (shiftX a) := by
  intro p q h
  have := congrArg (shiftX (-a)) h
  simpa [shiftX_comp] using this

/-- Characteristic-0 periodicity obstruction: if `a ≠ 0` and `p(X + a) = p(X)` in `ℚ[X]`, then
`p` is constant (`p.natDegree = 0`). -/
theorem natDegree_eq_zero_of_shiftX_eq {a : ℚ} (ha : a ≠ 0) {p : Polynomial ℚ}
    (hp : shiftX a p = p) : p.natDegree = 0 := by
  by_contra hdeg
  have hdeg_pos : 1 ≤ p.natDegree := Nat.pos_of_ne_zero hdeg
  let q : Polynomial ℚ := p - C (p.eval 0)
  have hq_deg : q.natDegree = p.natDegree := by
    have hlt : (C (p.eval 0)).natDegree < p.natDegree := by simp; omega
    dsimp only [q]
    rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using hlt)]
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hq_deg
    omega
  have hper : ∀ n : ℕ, p.eval ((n : ℚ) * a) = p.eval 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hcast : (((n + 1 : ℕ) : ℚ) * a) = (n : ℚ) * a + a := by push_cast; ring
      rw [hcast, ← shiftX_eval a ((n : ℚ) * a) p, hp, ih]
  have hroot : ∀ n : ℕ, (n : ℚ) * a ∈ q.roots.toFinset := by
    intro n
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot.def]
    simp [q, hper n]
  let imgs := (Finset.range (q.natDegree + 1)).image (fun n : ℕ => (n : ℚ) * a)
  have hinj : Set.InjOn (fun n : ℕ => (n : ℚ) * a) (Finset.range (q.natDegree + 1)) := by
    intro x _ y _ hxy
    have h1 : (x : ℚ) = (y : ℚ) := mul_right_cancel₀ ha hxy
    exact Nat.cast_injective h1
  have hcard : imgs.card = q.natDegree + 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hsub : imgs ⊆ q.roots.toFinset := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨n, _, rfl⟩
    exact hroot n
  have hle1 : imgs.card ≤ q.roots.toFinset.card := Finset.card_le_card hsub
  have hle2 : q.roots.toFinset.card ≤ q.roots.card := Multiset.toFinset_card_le _
  have hle3 : q.roots.card ≤ q.natDegree := Polynomial.card_roots' q
  omega

/-- Exact coefficient formula for `bivarShift a b`:
`coeff_j (P(X + a, b * Y)) = C (b^j) * shiftX a (coeff_j P)`. -/
theorem bivarShift_coeff (a b : ℚ) (P : Polynomial (Polynomial ℚ)) (j : ℕ) :
    (bivarShift a b P).coeff j = C (b ^ j) * shiftX a (P.coeff j) := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, ih₁, ih₂, map_add, mul_add]
  | monomial k p =>
    unfold bivarShift
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
    simp only [RingHom.comp_apply, mul_pow, ← C_pow, ← Polynomial.C_mul_X_pow_eq_monomial]
    rw [← mul_assoc, ← C_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; rw [mul_comm]
    · simp

theorem bivarEval_bivarShift (x₀ y₀ a b : ℚ) (P : Polynomial (Polynomial ℚ)) :
    bivarEval x₀ y₀ (bivarShift a b P) = bivarEval (x₀ + a) (b * y₀) P := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    simp [ih₁, ih₂]
  | monomial k p =>
    have hmon : Polynomial.monomial k p = C p * X ^ k := (Polynomial.C_mul_X_pow_eq_monomial).symm
    rw [hmon]
    have hC : bivarShift a b (C p) = C (shiftX a p) := by
      unfold bivarShift; rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]; rfl
    have hX : bivarShift a b X = C (C b) * X := by
      unfold bivarShift; rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    rw [map_mul, map_pow, hC, hX]
    simp only [bivarEval_mul, bivarEval_pow, bivarEval_C, bivarEval_X, shiftX_eval,
      Polynomial.eval_C]

theorem bivarShift_comp (a₁ b₁ a₂ b₂ : ℚ) (P : Polynomial (Polynomial ℚ)) :
    bivarShift a₁ b₁ (bivarShift a₂ b₂ P) = bivarShift (a₁ + a₂) (b₁ * b₂) P := by
  refine AddMonoidAlgebra.ext ?_
  ext1 j
  rw [bivarShift_coeff, bivarShift_coeff, bivarShift_coeff, map_mul, shiftX_comp]
  have hC : shiftX a₁ (C (b₂ ^ j)) = C (b₂ ^ j) := by
    rw [shiftX_eq_comp, Polynomial.C_comp]
  rw [hC, mul_pow, C_mul]
  ring

@[simp] theorem bivarShift_zero_one (P : Polynomial (Polynomial ℚ)) :
    bivarShift 0 1 P = P := by
  refine AddMonoidAlgebra.ext ?_
  ext1 j
  rw [bivarShift_coeff]
  simp

/-- `bivarShift a b` as a ring equivalence when `b ≠ 0`. -/
noncomputable def bivarShiftEquiv (a b : ℚ) (hb : b ≠ 0) :
    Polynomial (Polynomial ℚ) ≃+* Polynomial (Polynomial ℚ) :=
  { toFun := bivarShift a b
    invFun := bivarShift (-a) b⁻¹
    left_inv := fun P => by rw [bivarShift_comp, neg_add_cancel, inv_mul_cancel₀ hb, bivarShift_zero_one]
    right_inv := fun P => by rw [bivarShift_comp, add_neg_cancel, mul_inv_cancel₀ hb, bivarShift_zero_one]
    map_mul' := map_mul (bivarShift a b)
    map_add' := map_add (bivarShift a b) }

theorem bivarShift_injective (a b : ℚ) (hb : b ≠ 0) : Function.Injective (bivarShift a b) :=
  (bivarShiftEquiv a b hb).injective

theorem degY_bivarShift (a b : ℚ) (hb : b ≠ 0) (P : Polynomial (Polynomial ℚ)) :
    degY (bivarShift a b P) = degY P := by
  unfold degY
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [bivarShift_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hj, map_zero, mul_zero]
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    have h0 := Polynomial.coeff_eq_zero_of_natDegree_lt hj
    rw [bivarShift_coeff] at h0
    have hC0 : C (b ^ j) ≠ 0 := by
      rw [Polynomial.C_ne_zero]
      exact pow_ne_zero j hb
    have hsh0 : shiftX a (P.coeff j) = 0 := (mul_eq_zero.mp h0).resolve_left hC0
    exact shiftX_injective a (by rw [hsh0, map_zero])

theorem degX_bivarShift (a b : ℚ) (hb : b ≠ 0) (P : Polynomial (Polynomial ℚ)) :
    degX (bivarShift a b P) = degX P := by
  apply le_antisymm
  · rw [degX_le_iff]
    intro j
    rw [bivarShift_coeff]
    have hle := Polynomial.natDegree_C_mul_le (b ^ j) (shiftX a (P.coeff j))
    rw [shiftX_natDegree] at hle
    exact le_trans hle (coeff_natDegree_le_degX P j)
  · rw [degX_le_iff]
    intro j
    have hne : b ^ j ≠ 0 := pow_ne_zero j hb
    have heq : (bivarShift a b P).coeff j = C (b ^ j) * shiftX a (P.coeff j) :=
      bivarShift_coeff a b P j
    have hdeg : ((bivarShift a b P).coeff j).natDegree = (P.coeff j).natDegree := by
      rw [heq, Polynomial.natDegree_C_mul hne, shiftX_natDegree]
    rw [← hdeg]
    exact coeff_natDegree_le_degX (bivarShift a b P) j

/-- **Shift-Non-Associate Lemma**: for any irreducible `F ∈ (ℚ[X])[Y]` not divisible by `Y` and
any `(a, b)` with `a ≠ 0`, `0 < b`, `b ≠ 1`, `bivarShift a b F` is NOT associated to `F`. -/
theorem not_associated_bivarShift {F : Polynomial (Polynomial ℚ)}
    (hF : Irreducible F) (hY : ¬ (Polynomial.X ∣ F))
    {a b : ℚ} (ha : a ≠ 0) (hb_pos : 0 < b) (hb_ne : b ≠ 1) :
    ¬ Associated (bivarShift a b F) F := by
  rintro ⟨u, hu⟩
  obtain ⟨c, hc0, huc⟩ := isUnit_bivar_iff.mp u⁻¹.isUnit
  have hFeq : bivarShift a b F = C (C c) * F := by
    have h1 := congrArg (· * (↑u⁻¹ : Polynomial (Polynomial ℚ))) hu
    simp only [mul_assoc, Units.mul_inv, mul_one] at h1
    rw [h1, huc, mul_comm]
  have hcoeff : ∀ j, C (b ^ j) * shiftX a (F.coeff j) = C c * F.coeff j := by
    intro j
    have hj := congrArg (fun P => P.coeff j) hFeq
    rw [bivarShift_coeff, Polynomial.coeff_C_mul] at hj
    exact hj
  have hF0_ne : F.coeff 0 ≠ 0 := by
    intro h0
    apply hY
    exact Polynomial.X_dvd_iff.mpr h0
  -- From `j = 0`: `shiftX a (F.coeff 0) = C c * F.coeff 0`, comparing leading coefficients gives `c = 1`
  have hc1 : c = 1 := by
    have h0 := hcoeff 0
    simp only [pow_zero, map_one, one_mul] at h0
    have hlc := congrArg Polynomial.leadingCoeff h0
    rw [shiftX_leadingCoeff, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C] at hlc
    have hne : (F.coeff 0).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hF0_ne
    have : c * (F.coeff 0).leadingCoeff = 1 * (F.coeff 0).leadingCoeff := by
      rw [one_mul]; exact hlc.symm
    exact mul_right_cancel₀ hne this
  by_cases hYdeg : F.natDegree = 0
  · -- `F = C (F.coeff 0)`, irreducible ⇒ `(F.coeff 0).natDegree ≥ 1`, contradicting `shiftX a (F.coeff 0) = F.coeff 0`
    have h0 := hcoeff 0
    rw [pow_zero, map_one, one_mul, hc1, map_one, one_mul] at h0
    have hdeg0 : (F.coeff 0).natDegree = 0 := natDegree_eq_zero_of_shiftX_eq ha h0
    have hF_eq : F = C (F.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hYdeg
    have hX0 : degX F = 0 := by rw [hF_eq, degX_C, hdeg0]
    have hY0 : degY F = 0 := hYdeg
    rcases degX_or_degY_pos_of_not_isUnit hF.ne_zero hF.not_isUnit with h1 | h1 <;> omega
  · -- `F.natDegree ≥ 1`: comparing leading coefficients at `j = F.natDegree` forces `b ^ F.natDegree = 1`
    have htop := hcoeff F.natDegree
    rw [hc1, map_one, one_mul] at htop
    have hlc := congrArg Polynomial.leadingCoeff htop
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, shiftX_leadingCoeff] at hlc
    have htop_ne : F.coeff F.natDegree ≠ 0 := by
      rw [← Polynomial.leadingCoeff]
      exact Polynomial.leadingCoeff_ne_zero.mpr hF.ne_zero
    have hlc_ne : (F.coeff F.natDegree).leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr htop_ne
    have hpow1 : b ^ F.natDegree = 1 := by
      have : b ^ F.natDegree * (F.coeff F.natDegree).leadingCoeff =
          1 * (F.coeff F.natDegree).leadingCoeff := by rw [one_mul]; exact hlc
      exact mul_right_cancel₀ hlc_ne this
    rcases lt_or_gt_of_ne hb_ne with hlt | hgt
    · have : b ^ F.natDegree < 1 := pow_lt_one₀ (le_of_lt hb_pos) hlt hYdeg
      linarith
    · have : 1 < b ^ F.natDegree := one_lt_pow₀ hgt hYdeg
      linarith

/-- Pairwise non-associateness of inverse translates `F(X - a_i, b_i⁻¹ Y)`. -/
theorem not_associated_bivarShift_inv {F : Polynomial (Polynomial ℚ)}
    (hF : Irreducible F) (hY : ¬ (Polynomial.X ∣ F))
    {a₁ b₁ a₂ b₂ : ℚ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) :
    ¬ Associated (bivarShift (-a₁) b₁⁻¹ F) (bivarShift (-a₂) b₂⁻¹ F) := by
  intro hassoc
  have hmap : Associated (bivarShift a₂ b₂ (bivarShift (-a₁) b₁⁻¹ F))
      (bivarShift a₂ b₂ (bivarShift (-a₂) b₂⁻¹ F)) :=
    hassoc.map (bivarShift a₂ b₂).toMonoidHom
  rw [bivarShift_comp, bivarShift_comp, add_neg_cancel, mul_inv_cancel₀ (ne_of_gt hb₂),
    bivarShift_zero_one] at hmap
  have ha' : a₂ + -a₁ ≠ 0 := by intro h; exact ha (by linarith)
  have hb_pos' : 0 < b₂ * b₁⁻¹ := mul_pos hb₂ (inv_pos.mpr hb₁)
  have hb_ne' : b₂ * b₁⁻¹ ≠ 1 := by
    intro h
    have h1 : b₂ = b₁ := by
      have := congrArg (· * b₁) h
      field_simp [ne_of_gt hb₁] at this
      linarith
    exact hb h1.symm
  exact not_associated_bivarShift hF hY ha' hb_pos' hb_ne' hmap

end ShiftNonAssociate

/-!
## 4. Schneider Grid Injectivity and Elementary UFD Zero Estimate
-/

/-- Integer `x`-coordinate on Schneider's grid: `x(r, s) = r * k + s * S`. -/
def gridX (k S : ℕ) {R S₀ : ℕ} (p : Fin R × Fin S₀) : ℤ :=
  (p.1.val : ℤ) * (k : ℤ) + (p.2.val : ℤ) * (S : ℤ)

/-- Integer `y`-coordinate on Schneider's grid: `y(r, s) = 2^r * 3^s`. -/
def gridY {R S₀ : ℕ} (p : Fin R × Fin S₀) : ℤ :=
  (2 : ℤ) ^ p.1.val * (3 : ℤ) ^ p.2.val

section ZeroEstimateProof

theorem gridX_nat {k S R S₀ : ℕ} (p : Fin R × Fin S₀) :
    gridX k S p = ((p.1.val * k + p.2.val * S : ℕ) : ℤ) := by
  unfold gridX; push_cast; ring

theorem gridY_pos {R S₀ : ℕ} (p : Fin R × Fin S₀) : (0 : ℚ) < (gridY p : ℚ) := by
  unfold gridY
  push_cast
  positivity

/-- Injectivity of `x(r, s) = r * k + s * S` when `gcd(S, k) = 1`, `k ≥ 2`, `S₀ ≤ k`. -/
theorem gridX_injective {k S R S₀ : ℕ} (hk : 2 ≤ k) (hcop : Nat.Coprime S k) (hS₀ : S₀ ≤ k) :
    Function.Injective (fun p : Fin R × Fin S₀ => (gridX k S p : ℚ)) := by
  intro p₁ p₂ h
  have hZ : gridX k S p₁ = gridX k S p₂ := Int.cast_injective h
  rw [gridX_nat, gridX_nat] at hZ
  have hN : p₁.1.val * k + p₁.2.val * S = p₂.1.val * k + p₂.2.val * S := Int.ofNat.inj hZ
  have hs_eq : p₁.2.val = p₂.2.val := by
    have hmod : (p₁.2.val * S) % k = (p₂.2.val * S) % k := by
      have h1 := congrArg (· % k) hN
      simpa [Nat.mul_add_mod, Nat.add_mod, Nat.mul_mod_left] using h1
    rcases le_total p₁.2.val p₂.2.val with hle | hle
    · have hdvd_mul : k ∣ (p₂.2.val - p₁.2.val) * S := by
        rw [Nat.sub_mul]
        exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right S hle)).mp hmod
      have hdvd : k ∣ p₂.2.val - p₁.2.val := hcop.symm.dvd_of_dvd_mul_right hdvd_mul
      have hlt : p₂.2.val - p₁.2.val < k := by have := p₂.2.isLt; omega
      have h0 : p₂.2.val - p₁.2.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      omega
    · have hdvd_mul : k ∣ (p₁.2.val - p₂.2.val) * S := by
        rw [Nat.sub_mul]
        exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right S hle)).mp hmod.symm
      have hdvd : k ∣ p₁.2.val - p₂.2.val := hcop.symm.dvd_of_dvd_mul_right hdvd_mul
      have hlt : p₁.2.val - p₂.2.val < k := by have := p₁.1.isLt; have := p₁.2.isLt; omega
      have h0 : p₁.2.val - p₂.2.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      omega
  have hr_eq : p₁.1.val = p₂.1.val := by
    rw [hs_eq] at hN
    have : p₁.1.val * k = p₂.1.val * k := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega) this
  exact Prod.ext (Fin.ext hr_eq) (Fin.ext hs_eq)

/-- Injectivity of `y(r, s) = 2^r * 3^s` on `Fin R × Fin S₀`. -/
theorem gridY_injective {R S₀ : ℕ} :
    Function.Injective (fun p : Fin R × Fin S₀ => (gridY p : ℚ)) := by
  intro p₁ p₂ h
  have hZ : gridY p₁ = gridY p₂ := Int.cast_injective h
  have hN : 2 ^ p₁.1.val * 3 ^ p₁.2.val = 2 ^ p₂.1.val * 3 ^ p₂.2.val := by
    unfold gridY at hZ
    exact_mod_cast hZ
  have h3odd : ∀ s, 3 ^ s % 2 = 1 := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih => rw [pow_succ, Nat.mul_mod, ih]
  have hr_eq : p₁.1.val = p₂.1.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmul : 2 ^ p₁.1.val * 3 ^ p₁.2.val =
          2 ^ p₁.1.val * (2 ^ (p₂.1.val - p₁.1.val) * 3 ^ p₂.2.val) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
        exact hN
      have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos p₁.1.val) hmul
      have h2dvd : 2 ∣ 2 ^ (p₂.1.val - p₁.1.val) := dvd_pow_self 2 (by omega)
      have h2dvd3 : 2 ∣ 3 ^ p₁.2.val := by
        rw [hcancel]; exact dvd_mul_of_dvd_left h2dvd _
      have := h3odd p₁.2.val
      omega
    · have hmul : 2 ^ p₂.1.val * (2 ^ (p₁.1.val - p₂.1.val) * 3 ^ p₁.2.val) =
          2 ^ p₂.1.val * 3 ^ p₂.2.val := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
        exact hN
      have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos p₂.1.val) hmul
      have h2dvd : 2 ∣ 2 ^ (p₁.1.val - p₂.1.val) := dvd_pow_self 2 (by omega)
      have h2dvd3 : 2 ∣ 3 ^ p₂.2.val := by
        rw [← hcancel]; exact dvd_mul_of_dvd_left h2dvd _
      have := h3odd p₂.2.val
      omega
  rw [hr_eq] at hN
  have h3eq : 3 ^ p₁.2.val = 3 ^ p₂.2.val := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) hN
  have hs_eq : p₁.2.val = p₂.2.val := Nat.pow_right_injective (by decide : 2 ≤ 3) h3eq
  exact Prod.ext (Fin.ext hr_eq) (Fin.ext hs_eq)

private theorem prime_dvd_finset_prod_exists {α ι : Type*} [CommRing α]
    {p : α} (hp : Prime p) (s : Finset ι) (g : ι → α) (h : p ∣ ∏ i ∈ s, g i) :
    ∃ i ∈ s, p ∣ g i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at h
    exact absurd (isUnit_of_dvd_one h) hp.not_isUnit
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_or_dvd h with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · obtain ⟨b, hb, hpb⟩ := ih hps
      exact ⟨b, Finset.mem_insert_of_mem hb, hpb⟩

/-- In a commutative monoid with zero, pairwise non-associated primes dividing `P` have product
dividing `P`. -/
private theorem prime_prod_dvd_of_pairwise_not_associated {α ι : Type*}
    [CommRing α] [IsDomain α] (s : Finset ι) (g : ι → α) (P : α)
    (hprime : ∀ i ∈ s, Prime (g i))
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ Associated (g i) (g j))
    (hdvd : ∀ i ∈ s, g i ∣ P) :
    (∏ i ∈ s, g i) ∣ P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hprod_dvd : (∏ i ∈ s, g i) ∣ P :=
      ih (fun i hi => hprime i (Finset.mem_insert_of_mem hi))
         (fun i hi j hj hne => hpair i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hne)
         (fun i hi => hdvd i (Finset.mem_insert_of_mem hi))
    rcases hprod_dvd with ⟨Q, hQ⟩
    have hga_dvd : g a ∣ (∏ i ∈ s, g i) * Q := hQ ▸ hdvd a (Finset.mem_insert_self a s)
    have hga_prime : Prime (g a) := hprime a (Finset.mem_insert_self a s)
    rcases hga_prime.dvd_or_dvd hga_dvd with hga_prod | hga_Q
    · exfalso
      obtain ⟨b, hb, hgab⟩ := prime_dvd_finset_prod_exists hga_prime s g hga_prod
      have hgb_irr : Irreducible (g b) := (hprime b (Finset.mem_insert_of_mem hb)).irreducible
      rcases hgab with ⟨c, hc⟩
      rcases hgb_irr.isUnit_or_isUnit hc with huga | huc
      · exact hga_prime.not_isUnit huga
      · obtain ⟨u, hu⟩ := huc
        have hassoc : Associated (g a) (g b) := ⟨u, by rw [hu, hc]⟩
        have hne : a ≠ b := fun h => ha (h ▸ hb)
        exact hpair a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb) hne hassoc
    · rcases hga_Q with ⟨R, rfl⟩
      exact ⟨R, by rw [hQ]; ring⟩

/-- **Elementary UFD Zero Estimate on `𝔾_a × 𝔾_m` (Proposition 2.1, polynomial form)**:
Under the grid-splitting inequalities of Proposition 2.1, any polynomial `P ∈ (ℚ[X])[Y]` with
`degX P < L` and `degY P < K` vanishing at every grid point `(r*k + s*S, 2^r * 3^s)` for
`(r, s) ∈ Fin R × Fin S₀` must be identically zero. -/
theorem schneider_zero_estimate {k S K L R S₀ R₁ R₂ S₁ S₂ : ℕ}
    (hk : 2 ≤ k) (_hS : 1 ≤ S) (hcop : Nat.Coprime S k)
    (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hR : R₁ + R₂ - 1 ≤ R) (hS₀ : S₁ + S₂ - 1 ≤ S₀)
    (hgrid₁ : 2 * K * L ≤ R₁ * S₁) (hgrid₂ : max L K ≤ R₂ * S₂)
    (hS₁ : S₁ ≤ k) (hS₂ : S₂ ≤ k)
    {P : Polynomial (Polynomial ℚ)} (hdegX : degX P < L) (hdegY : degY P < K)
    (hvanish : ∀ p : Fin R × Fin S₀, bivarEval (gridX k S p : ℚ) (gridY p : ℚ) P = 0) :
    P = 0 := by
  classical
  by_contra hP0
  -- Note `R₁, S₁, R₂, S₂ ≥ 1`
  have hR₁_pos : 1 ≤ R₁ := by
    by_contra h; have : R₁ = 0 := by omega
    rw [this, zero_mul] at hgrid₁; nlinarith
  have hS₁_pos : 1 ≤ S₁ := by
    by_contra h; have : S₁ = 0 := by omega
    rw [this, mul_zero] at hgrid₁; nlinarith
  have hR₂_pos : 1 ≤ R₂ := by
    by_contra h; have : R₂ = 0 := by omega
    rw [this, zero_mul] at hgrid₂; omega
  have hS₂_pos : 1 ≤ S₂ := by
    by_contra h; have : S₂ = 0 := by omega
    rw [this, mul_zero] at hgrid₂; omega
  -- Prime factorization of `P` in the UFD `(ℚ[X])[Y]`
  obtain ⟨fs, hfs_prime, hfs_assoc⟩ := UniqueFactorizationMonoid.exists_prime_factors P hP0
  -- Distinct prime factors of `P` not divisible by `Y = Polynomial.X`
  let fs_nonY : Finset (Polynomial (Polynomial ℚ)) :=
    fs.toFinset.filter (fun f => ¬ (Polynomial.X ∣ f))
  have hfs_nonY_prime : ∀ f ∈ fs_nonY, Prime f := fun f hf =>
    hfs_prime f (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hf).1)
  have hfs_nonY_ne0 : ∀ f ∈ fs_nonY, f ≠ 0 := fun f hf => (hfs_nonY_prime f hf).ne_zero
  -- Product of `fs_nonY` divides `P`, hence degree sums are strictly `< L` and `< K`
  have hprod_dvd_P : (∏ f ∈ fs_nonY, f) ∣ P := by
    have hsub : fs_nonY.val ≤ fs := by
      have h1 : fs_nonY.val ≤ fs.toFinset.val :=
        Multiset.filter_le (fun f => ¬ (Polynomial.X ∣ f)) fs.toFinset.val
      have h2 : fs.toFinset.val ≤ fs := Multiset.dedup_le fs
      exact le_trans h1 h2
    have hdiv_fs : (∏ f ∈ fs_nonY, f) ∣ fs.prod := by
      change (fs_nonY.val.map (fun f => f)).prod ∣ fs.prod
      rw [Multiset.map_id']
      exact Multiset.prod_dvd_prod_of_le hsub
    exact dvd_trans hdiv_fs hfs_assoc.dvd
  have hsum_degX : ∑ f ∈ fs_nonY, degX f < L := by
    rw [← degX_prod fs_nonY (fun f => f) hfs_nonY_ne0]
    exact lt_of_le_of_lt (degX_dvd_le hP0 hprod_dvd_P) hdegX
  have hsum_degY : ∑ f ∈ fs_nonY, degY f < K := by
    rw [← degY_prod fs_nonY (fun f => f) hfs_nonY_ne0]
    exact lt_of_le_of_lt (degY_dvd_le hP0 hprod_dvd_P) hdegY
  -- Grid coordinates on `Σ₁ = Fin R₁ × Fin S₁` and `Σ₂ = Fin R₂ × Fin S₂`
  let x₁ : Fin R₁ × Fin S₁ → ℚ := fun p => (gridX k S p : ℚ)
  let y₁ : Fin R₁ × Fin S₁ → ℚ := fun p => (gridY p : ℚ)
  let x₂ : Fin R₂ × Fin S₂ → ℚ := fun p => (gridX k S p : ℚ)
  let y₂ : Fin R₂ × Fin S₂ → ℚ := fun p => (gridY p : ℚ)
  have hx₁_inj : Function.Injective x₁ := gridX_injective hk hcop hS₁
  have hx₂_inj : Function.Injective x₂ := gridX_injective hk hcop hS₂
  have hy₂_inj : Function.Injective y₂ := gridY_injective
  -- Every point `p₁ ∈ Σ₁` is a root of some `f ∈ fs_nonY`
  have hcover : (Finset.univ : Finset (Fin R₁ × Fin S₁)) ⊆
      fs_nonY.biUnion (fun f => Finset.univ.filter (fun p₁ => bivarEval (x₁ p₁) (y₁ p₁) f = 0)) := by
    intro p₁ _
    have hp₁_in : p₁.1.val < R ∧ p₁.2.val < S₀ := ⟨by omega, by omega⟩
    let p_big : Fin R × Fin S₀ := (⟨p₁.1.val, hp₁_in.1⟩, ⟨p₁.2.val, hp₁_in.2⟩)
    have hP_zero : bivarEval (x₁ p₁) (y₁ p₁) P = 0 := by
      simpa [x₁, y₁, p_big, gridX, gridY] using hvanish p_big
    obtain ⟨u, hu⟩ := hfs_assoc
    obtain ⟨c, hc0, huc⟩ := isUnit_bivar_iff.mp u.isUnit
    have hprod_zero : bivarEval (x₁ p₁) (y₁ p₁) fs.prod = 0 := by
      have hev := congrArg (bivarEval (x₁ p₁) (y₁ p₁)) hu
      rw [bivarEval_mul, huc, bivarEval_C, Polynomial.eval_C, hP_zero] at hev
      exact (mul_eq_zero.mp hev).resolve_right hc0
    have hprod_map : (fs.map (bivarEvalHom (x₁ p₁) (y₁ p₁))).prod = 0 := by
      rw [← map_multiset_prod]
      exact hprod_zero
    obtain ⟨f, hf_mem, hf_zero⟩ : ∃ f ∈ fs, bivarEval (x₁ p₁) (y₁ p₁) f = 0 := by
      have h0mem := Multiset.prod_eq_zero_iff.mp hprod_map
      rcases Multiset.mem_map.mp h0mem with ⟨f, hf, hfeq⟩
      exact ⟨f, hf, hfeq⟩
    have hf_notY : ¬ (Polynomial.X ∣ f) := by
      intro hXdvd
      rcases hXdvd with ⟨q, hq⟩
      have hf_irr : Irreducible f := (hfs_prime f hf_mem).irreducible
      rcases hf_irr.isUnit_or_isUnit hq with huX | huq
      · have hXdeg : (Polynomial.X : Polynomial (Polynomial ℚ)).natDegree = 0 :=
          Polynomial.natDegree_eq_zero_of_isUnit huX
        simp at hXdeg
      · obtain ⟨cq, hcq0, rfl⟩ := isUnit_bivar_iff.mp huq
        rw [hq, bivarEval_mul, bivarEval_X, bivarEval_C, Polynomial.eval_C] at hf_zero
        have hy_pos : (0 : ℚ) < y₁ p₁ := gridY_pos p₁
        have : y₁ p₁ * cq ≠ 0 := mul_ne_zero (ne_of_gt hy_pos) hcq0
        exact this hf_zero
    refine Finset.mem_biUnion.mpr ⟨f, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hf_mem, hf_notY⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ p₁, hf_zero⟩
  -- For each `f ∈ fs_nonY`, bound its zeros on `Σ₁` by `degX f * K + degY f * L`
  have hper_f : ∀ f ∈ fs_nonY,
      (Finset.univ.filter (fun p₁ : Fin R₁ × Fin S₁ => bivarEval (x₁ p₁) (y₁ p₁) f = 0)).card ≤
        degX f * K + degY f * L := by
    intro f hf
    have hf_prime : Prime f := hfs_nonY_prime f hf
    have hf_irr : Irreducible f := hf_prime.irreducible
    have hf_notY : ¬ (Polynomial.X ∣ f) := (Finset.mem_filter.mp hf).2
    -- Step A: No Common Factor across `Σ₂`
    have hex_shift : ∃ p₂ : Fin R₂ × Fin S₂, ¬ (f ∣ bivarShift (x₂ p₂) (y₂ p₂) P) := by
      by_contra hall
      push Not at hall
      let g : Fin R₂ × Fin S₂ → Polynomial (Polynomial ℚ) :=
        fun p₂ => bivarShift (-x₂ p₂) (y₂ p₂)⁻¹ f
      have hg_prime : ∀ p₂ : Fin R₂ × Fin S₂, Prime (g p₂) := by
        intro p₂
        have hyne : y₂ p₂ ≠ 0 := ne_of_gt (gridY_pos p₂)
        exact (MulEquiv.prime_iff
          (e := (bivarShiftEquiv (-x₂ p₂) (y₂ p₂)⁻¹ (inv_ne_zero hyne)).toMulEquiv)).mpr hf_prime
      have hg_dvd : ∀ p₂ : Fin R₂ × Fin S₂, g p₂ ∣ P := by
        intro p₂
        have hyne : y₂ p₂ ≠ 0 := ne_of_gt (gridY_pos p₂)
        have hd := map_dvd (bivarShift (-x₂ p₂) (y₂ p₂)⁻¹) (hall p₂)
        rw [bivarShift_comp, neg_add_cancel, inv_mul_cancel₀ hyne, bivarShift_zero_one] at hd
        exact hd
      have hg_pair : ∀ p₂ ∈ (Finset.univ : Finset (Fin R₂ × Fin S₂)),
          ∀ p₂' ∈ (Finset.univ : Finset (Fin R₂ × Fin S₂)),
          p₂ ≠ p₂' → ¬ Associated (g p₂) (g p₂') := by
        intro p₂ _ p₂' _ hne
        exact not_associated_bivarShift_inv hf_irr hf_notY
          (gridY_pos p₂) (gridY_pos p₂')
          (fun h => hne (hx₂_inj h))
          (fun h => hne (hy₂_inj h))
      have hprod_g_dvd : (∏ p₂ : Fin R₂ × Fin S₂, g p₂) ∣ P :=
        prime_prod_dvd_of_pairwise_not_associated Finset.univ g P
          (fun p₂ _ => hg_prime p₂) hg_pair (fun p₂ _ => hg_dvd p₂)
      have hg_ne0 : ∀ p₂ ∈ (Finset.univ : Finset (Fin R₂ × Fin S₂)), g p₂ ≠ 0 :=
        fun p₂ _ => (hg_prime p₂).ne_zero
      have hg_degX : ∀ p₂ : Fin R₂ × Fin S₂, degX (g p₂) = degX f := fun p₂ =>
        degX_bivarShift (-x₂ p₂) (y₂ p₂)⁻¹ (inv_ne_zero (ne_of_gt (gridY_pos p₂))) f
      have hg_degY : ∀ p₂ : Fin R₂ × Fin S₂, degY (g p₂) = degY f := fun p₂ =>
        degY_bivarShift (-x₂ p₂) (y₂ p₂)⁻¹ (inv_ne_zero (ne_of_gt (gridY_pos p₂))) f
      rcases degX_or_degY_pos_of_not_isUnit hf_irr.ne_zero hf_irr.not_isUnit with hX1 | hY1
      · have hle := degX_dvd_le hP0 hprod_g_dvd
        rw [degX_prod Finset.univ g hg_ne0] at hle
        have hsum : ∑ p₂ : Fin R₂ × Fin S₂, degX (g p₂) = R₂ * S₂ * degX f := by
          simp [hg_degX]
        rw [hsum] at hle
        have h1 : R₂ * S₂ ≤ R₂ * S₂ * degX f := Nat.le_mul_of_pos_right _ hX1
        have h2 : L ≤ R₂ * S₂ := le_trans (le_max_left L K) hgrid₂
        omega
      · have hle := degY_dvd_le hP0 hprod_g_dvd
        rw [degY_prod Finset.univ g hg_ne0] at hle
        have hsum : ∑ p₂ : Fin R₂ × Fin S₂, degY (g p₂) = R₂ * S₂ * degY f := by
          simp [hg_degY]
        rw [hsum] at hle
        have h1 : R₂ * S₂ ≤ R₂ * S₂ * degY f := Nat.le_mul_of_pos_right _ hY1
        have h2 : K ≤ R₂ * S₂ := le_trans (le_max_right L K) hgrid₂
        omega
    -- Step B: Resultant / Bézout zero count on `Σ₁`
    obtain ⟨p₂, hndvd⟩ := hex_shift
    let Q := bivarShift (x₂ p₂) (y₂ p₂) P
    have hy₂_ne : y₂ p₂ ≠ 0 := ne_of_gt (gridY_pos p₂)
    have hQ_degX : degX Q < L := by rw [degX_bivarShift _ _ hy₂_ne]; exact hdegX
    have hQ_degY : degY Q < K := by rw [degY_bivarShift _ _ hy₂_ne]; exact hdegY
    have hQ_vanish : ∀ p₁ : Fin R₁ × Fin S₁, bivarEval (x₁ p₁) (y₁ p₁) Q = 0 := by
      intro p₁
      dsimp only [Q]
      rw [bivarEval_bivarShift]
      have hr_lt : p₁.1.val + p₂.1.val < R := by
        have := p₁.1.isLt; have := p₂.1.isLt; omega
      have hs_lt : p₁.2.val + p₂.2.val < S₀ := by
        have := p₁.2.isLt; have := p₂.2.isLt; omega
      let p_sum : Fin R × Fin S₀ := (⟨p₁.1.val + p₂.1.val, hr_lt⟩, ⟨p₁.2.val + p₂.2.val, hs_lt⟩)
      have hx_add : x₁ p₁ + x₂ p₂ = (gridX k S p_sum : ℚ) := by
        dsimp only [x₁, x₂, p_sum, gridX]; push_cast; ring
      have hy_mul : y₂ p₂ * y₁ p₁ = (gridY p_sum : ℚ) := by
        dsimp only [y₁, y₂, p_sum, gridY]; push_cast; rw [pow_add, pow_add]; ring
      rw [hx_add, hy_mul]
      exact hvanish p_sum
    by_cases hfY : f.natDegree = 0
    · -- `degY f = 0`: `f = C h`, roots of `h` bound zeros on `Σ₁` by `degX f ≤ degX f * K`
      let h : Polynomial ℚ := f.coeff 0
      have hf_eq : f = C h := Polynomial.eq_C_of_natDegree_eq_zero hfY
      have hh_ne : h ≠ 0 := by intro h0; apply hf_irr.ne_zero; rw [hf_eq, h0, map_zero]
      have hsub_roots :
          (Finset.univ.filter (fun p₁ : Fin R₁ × Fin S₁ => bivarEval (x₁ p₁) (y₁ p₁) f = 0)).image x₁ ⊆
            h.roots.toFinset := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨p₁, hp₁, rfl⟩
        have hev := (Finset.mem_filter.mp hp₁).2
        rw [hf_eq, bivarEval_C] at hev
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hh_ne, Polynomial.IsRoot.def]
        exact hev
      have hcard_eq :
          ((Finset.univ.filter (fun p₁ : Fin R₁ × Fin S₁ => bivarEval (x₁ p₁) (y₁ p₁) f = 0)).image x₁).card =
            (Finset.univ.filter (fun p₁ : Fin R₁ × Fin S₁ => bivarEval (x₁ p₁) (y₁ p₁) f = 0)).card :=
        Finset.card_image_of_injective _ hx₁_inj
      have hdeg_h : h.natDegree = degX f := by rw [hf_eq, degX_C]
      calc
        (Finset.univ.filter (fun p₁ : Fin R₁ × Fin S₁ => bivarEval (x₁ p₁) (y₁ p₁) f = 0)).card
            = ((Finset.univ.filter (fun p₁ : Fin R₁ × Fin S₁ => bivarEval (x₁ p₁) (y₁ p₁) f = 0)).image x₁).card :=
              hcard_eq.symm
        _ ≤ h.roots.toFinset.card := Finset.card_le_card hsub_roots
        _ ≤ h.roots.card := Multiset.toFinset_card_le _
        _ ≤ h.natDegree := Polynomial.card_roots' h
        _ = degX f := hdeg_h
        _ ≤ degX f * K + degY f * L := by
            have : degX f ≤ degX f * K := Nat.le_mul_of_pos_right _ hK
            omega
    · -- `degY f ≥ 1`: resultant `R_f = bivarResultant f Q ≠ 0` vanishes on all `x₁ p₁`
      have hfY_pos : 0 < f.natDegree := Nat.pos_of_ne_zero hfY
      let Res := bivarResultant f Q
      have hRes_ne : Res ≠ 0 := bivarResultant_ne_zero_of_irreducible_not_dvd hf_irr hfY_pos hndvd
      have hsub_roots :
          (Finset.univ.filter (fun p₁ : Fin R₁ × Fin S₁ => bivarEval (x₁ p₁) (y₁ p₁) f = 0)).image x₁ ⊆
            Res.roots.toFinset := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨p₁, hp₁, rfl⟩
        have hf0 := (Finset.mem_filter.mp hp₁).2
        have hQ0 := hQ_vanish p₁
        have hRes0 : Res.eval (x₁ p₁) = 0 :=
          bivarResultant_eval_eq_zero (Or.inl hfY) hf0 hQ0
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hRes_ne, Polynomial.IsRoot.def]
        exact hRes0
      have hcard_eq :
          ((Finset.univ.filter (fun p₁ : Fin R₁ × Fin S₁ => bivarEval (x₁ p₁) (y₁ p₁) f = 0)).image x₁).card =
            (Finset.univ.filter (fun p₁ : Fin R₁ × Fin S₁ => bivarEval (x₁ p₁) (y₁ p₁) f = 0)).card :=
        Finset.card_image_of_injective _ hx₁_inj
      have hbez := natDegree_bivarResultant_le f Q
      calc
        (Finset.univ.filter (fun p₁ : Fin R₁ × Fin S₁ => bivarEval (x₁ p₁) (y₁ p₁) f = 0)).card
            = ((Finset.univ.filter (fun p₁ : Fin R₁ × Fin S₁ => bivarEval (x₁ p₁) (y₁ p₁) f = 0)).image x₁).card :=
              hcard_eq.symm
        _ ≤ Res.roots.toFinset.card := Finset.card_le_card hsub_roots
        _ ≤ Res.roots.card := Multiset.toFinset_card_le _
        _ ≤ Res.natDegree := Polynomial.card_roots' Res
        _ ≤ degX f * degY Q + degY f * degX Q := hbez
        _ ≤ degX f * K + degY f * L := by
            have h1 : degX f * degY Q ≤ degX f * K := Nat.mul_le_mul_left _ (le_of_lt hQ_degY)
            have h2 : degY f * degX Q ≤ degY f * L := Nat.mul_le_mul_left _ (le_of_lt hQ_degX)
            omega
  -- Sum over `fs_nonY` to derive `R₁ * S₁ < 2 * K * L`, contradicting `2 * K * L ≤ R₁ * S₁`
  have htotal : R₁ * S₁ ≤ (∑ f ∈ fs_nonY, degX f) * K + (∑ f ∈ fs_nonY, degY f) * L := by
    calc
      R₁ * S₁ = (Finset.univ : Finset (Fin R₁ × Fin S₁)).card := by simp
      _ ≤ (fs_nonY.biUnion (fun f =>
            Finset.univ.filter (fun p₁ : Fin R₁ × Fin S₁ => bivarEval (x₁ p₁) (y₁ p₁) f = 0))).card :=
          Finset.card_le_card hcover
      _ ≤ ∑ f ∈ fs_nonY,
            (Finset.univ.filter (fun p₁ : Fin R₁ × Fin S₁ => bivarEval (x₁ p₁) (y₁ p₁) f = 0)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ f ∈ fs_nonY, (degX f * K + degY f * L) := Finset.sum_le_sum hper_f
      _ = (∑ f ∈ fs_nonY, degX f) * K + (∑ f ∈ fs_nonY, degY f) * L := by
          rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
  have hstrict : (∑ f ∈ fs_nonY, degX f) * K + (∑ f ∈ fs_nonY, degY f) * L < 2 * K * L := by
    have h1 : (∑ f ∈ fs_nonY, degX f) * K + K ≤ L * K := by
      have : ∑ f ∈ fs_nonY, degX f + 1 ≤ L := hsum_degX
      nlinarith
    have h2 : (∑ f ∈ fs_nonY, degY f) * L + L ≤ K * L := by
      have : ∑ f ∈ fs_nonY, degY f + 1 ≤ K := hsum_degY
      nlinarith
    nlinarith
  omega

end ZeroEstimateProof

/-!
## 5. Full Column Rank and Nonzero Integer Submatrix Determinant (Proposition 2.1)
-/

/-- Schneider's `(R * S₀) × (L * K)` integer matrix with pair-indexed columns `(λ₁, λ₂) ∈ Fin L × Fin K`:
`A_{(r, s), (λ₁, λ₂)} = (r * k + s * S)^λ₁ * (2^r * 3^s)^λ₂`. -/
def schneiderMatrixPair (k S L K R S₀ : ℕ) :
    Matrix (Fin R × Fin S₀) (Fin L × Fin K) ℤ :=
  fun p q => gridX k S p ^ q.1.val * gridY p ^ q.2.val

/-- Schneider's `(R * S₀) × (K * L)` integer matrix with `Fin (K * L)`-indexed columns
`j ↦ (λ₁, λ₂) = (j % L, j / L)`:
`A_{(r, s), j} = (r * k + s * S)^(j % L) * (2^r * 3^s)^(j / L)`. -/
def schneiderMatrix (k S K L R S₀ : ℕ) :
    Matrix (Fin R × Fin S₀) (Fin (K * L)) ℤ :=
  fun p j => gridX k S p ^ (j.val % L) * gridY p ^ (j.val / L)

section FullRankDet

/-- **General Linear Algebra Extraction**: if `A : Matrix ι κ ℚ` has injective `mulVec`
(full column rank over `ℚ`), then there exists an injective row selection `sel : κ → ι` such that
the square submatrix `A.submatrix sel id` has nonzero determinant. -/
theorem exists_submatrix_det_ne_zero_of_mulVec_injective {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι κ ℚ) (hinj : Function.Injective A.mulVec) :
    ∃ sel : κ → ι, Function.Injective sel ∧ (A.submatrix sel id).det ≠ 0 := by
  classical
  -- Full column rank implies `A.rank = Fintype.card κ`
  have hker : LinearMap.ker A.mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hrank : A.rank = Fintype.card κ := by
    have hsum := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [hker, finrank_bot, add_zero, Module.finrank_pi ℚ] at hsum
    exact hsum
  -- Row space equals `⊤`
  have hspan_top : Submodule.span ℚ (Set.range A.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_row, hrank, Module.finrank_pi ℚ]
  -- Extract a linearly independent subset `t ⊆ Set.range A.row` spanning `⊤`
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent ℚ (Set.range A.row)
  rw [hspan_top] at ht_span
  have hfin_t : Finite t := by
    have hsub_fin : (Set.range A.row).Finite := Set.finite_range _
    exact Set.Finite.to_subtype (hsub_fin.subset ht_sub)
  let : Fintype t := Fintype.ofFinite t
  -- `t` is a basis of `κ → ℚ`, hence `card t = card κ`
  let b : Module.Basis t ℚ (κ → ℚ) :=
    Module.Basis.mk ht_li (by rw [Subtype.range_coe]; exact le_of_eq ht_span.symm)
  have hcard : Fintype.card κ = Fintype.card t := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_pi ℚ] at h1
    exact h1
  let e : κ ≃ t := Fintype.equivOfCardEq hcard
  -- Lift each basis vector `v ∈ t ⊆ Set.range A.row` back to a row index in `ι`
  let liftRow : t → ι := fun v => Classical.choose (ht_sub v.2)
  have hlift_spec : ∀ v : t, A.row (liftRow v) = v.1 := fun v =>
    Classical.choose_spec (ht_sub v.2)
  let sel : κ → ι := fun j => liftRow (e j)
  have hsel_inj : Function.Injective sel := by
    intro j₁ j₂ heq
    have h1 : (e j₁ : κ → ℚ) = (e j₂ : κ → ℚ) := by
      rw [← hlift_spec (e j₁), ← hlift_spec (e j₂)]
      exact congrArg A.row heq
    exact e.injective (Subtype.ext h1)
  have hrows_li : LinearIndependent ℚ (A.submatrix sel id).row := by
    have hrow_eq : (A.submatrix sel id).row = (fun v : t => (v : κ → ℚ)) ∘ e := by
      funext j
      change A.row (sel j) = (e j : κ → ℚ)
      exact hlift_spec (e j)
    rw [hrow_eq]
    exact ht_li.comp e e.injective
  have hunit : IsUnit (A.submatrix sel id) :=
    Matrix.linearIndependent_row_iff_isUnit.mp hrows_li
  have hdet_unit : IsUnit (A.submatrix sel id).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  exact ⟨sel, hsel_inj, hdet_unit.ne_zero⟩

/-- Full column rank of `schneiderMatrixPair` over `ℚ`. -/
theorem schneiderMatrixPair_mulVec_injective {k S K L R S₀ R₁ R₂ S₁ S₂ : ℕ}
    (hk : 2 ≤ k) (hS : 1 ≤ S) (hcop : Nat.Coprime S k)
    (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hR : R₁ + R₂ - 1 ≤ R) (hS₀ : S₁ + S₂ - 1 ≤ S₀)
    (hgrid₁ : 2 * K * L ≤ R₁ * S₁) (hgrid₂ : max L K ≤ R₂ * S₂)
    (hS₁ : S₁ ≤ k) (hS₂ : S₂ ≤ k) :
    Function.Injective ((schneiderMatrixPair k S L K R S₀).map (Int.castRingHom ℚ)).mulVec := by
  classical
  let A_Q := (schneiderMatrixPair k S L K R S₀).map (Int.castRingHom ℚ)
  rw [← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
  -- Construct `P(X, Y) = ∑_{(λ₁, λ₂)} v(λ₁, λ₂) X^λ₁ Y^λ₂ ∈ (ℚ[X])[Y]`
  let P : Polynomial (Polynomial ℚ) :=
    ∑ q : Fin L × Fin K, C (C (v q) * X ^ q.1.val) * X ^ q.2.val
  have hdegX_P : degX P < L := by
    have hle : degX P ≤ L - 1 := by
      apply degX_sum_le
      intro q _
      rw [degX_le_iff]
      intro j
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs
      · refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
        rw [Polynomial.natDegree_X_pow]
        have := q.1.isLt; omega
      · simp
    omega
  have hdegY_P : degY P < K := by
    have hle : degY P ≤ K - 1 := by
      unfold degY
      apply natDegree_sum_le_of_le
      intro q _
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      rw [Polynomial.natDegree_X_pow]
      have := q.2.isLt; omega
    omega
  have hvanish : ∀ p : Fin R × Fin S₀, bivarEval (gridX k S p : ℚ) (gridY p : ℚ) P = 0 := by
    intro p
    have hvp := congrFun hv p
    rw [Matrix.mulVec, dotProduct] at hvp
    have hev : bivarEval (gridX k S p : ℚ) (gridY p : ℚ) P =
        ∑ q : Fin L × Fin K, A_Q p q * v q := by
      dsimp only [P]
      rw [bivarEval, map_sum]
      apply Finset.sum_congr rfl
      intro q _
      change bivarEval (gridX k S p : ℚ) (gridY p : ℚ)
          (C (C (v q) * X ^ q.1.val) * X ^ q.2.val) = A_Q p q * v q
      simp only [bivarEval_mul, bivarEval_pow, bivarEval_C, bivarEval_X,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        A_Q, schneiderMatrixPair, Matrix.map_apply, eq_intCast, Int.cast_mul, Int.cast_pow]
      ring
    rw [hev]
    exact hvp
  have hP0 : P = 0 :=
    schneider_zero_estimate hk hS hcop hK hL hR hS₀ hgrid₁ hgrid₂ hS₁ hS₂ hdegX_P hdegY_P hvanish
  funext q₀
  have hcoeff0 : ((P.coeff q₀.2.val).coeff q₀.1.val) = 0 := by rw [hP0]; simp
  have hcoeff_val : ((P.coeff q₀.2.val).coeff q₀.1.val) = v q₀ := by
    dsimp only [P]
    rw [coeff_finset_sum', coeff_finset_sum']
    rw [Finset.sum_eq_single q₀]
    · rw [Polynomial.coeff_C_mul_X_pow]
      simp
    · intro q _ hqne
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs with h2
      · rw [Polynomial.coeff_C_mul_X_pow]
        split_ifs with h1
        · exfalso; exact hqne (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm))
        · rfl
      · simp
    · intro hnot; exact absurd (Finset.mem_univ q₀) hnot
  rw [← hcoeff_val, hcoeff0]
  rfl

/-- **Proposition 2.1 (pair-indexed column form)**: there exists an injective row selection
`sel : Fin L × Fin K → Fin R × Fin S₀` whose square integer submatrix has `det ≠ 0`. -/
theorem schneider_exists_nonzero_int_det_pair {k S K L R S₀ R₁ R₂ S₁ S₂ : ℕ}
    (hk : 2 ≤ k) (hS : 1 ≤ S) (hcop : Nat.Coprime S k)
    (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hR : R₁ + R₂ - 1 ≤ R) (hS₀ : S₁ + S₂ - 1 ≤ S₀)
    (hgrid₁ : 2 * K * L ≤ R₁ * S₁) (hgrid₂ : max L K ≤ R₂ * S₂)
    (hS₁ : S₁ ≤ k) (hS₂ : S₂ ≤ k) :
    ∃ sel : Fin L × Fin K → Fin R × Fin S₀,
      Function.Injective sel ∧
      Matrix.det (fun i j : Fin L × Fin K => schneiderMatrixPair k S L K R S₀ (sel i) j) ≠ 0 := by
  have hinj := schneiderMatrixPair_mulVec_injective hk hS hcop hK hL hR hS₀ hgrid₁ hgrid₂ hS₁ hS₂
  obtain ⟨sel, hsel_inj, hdet_Q⟩ := exists_submatrix_det_ne_zero_of_mulVec_injective _ hinj
  refine ⟨sel, hsel_inj, ?_⟩
  intro hdet_Z
  apply hdet_Q
  let M : Matrix (Fin L × Fin K) (Fin L × Fin K) ℤ :=
    fun i j => schneiderMatrixPair k S L K R S₀ (sel i) j
  have hsub_map :
      ((schneiderMatrixPair k S L K R S₀).map (Int.castRingHom ℚ)).submatrix sel id =
        (Int.castRingHom ℚ).mapMatrix M := by
    ext i j; rfl
  rw [hsub_map, ← RingHom.map_det]
  change (Int.castRingHom ℚ) M.det = 0
  rw [hdet_Z, map_zero]

/-- **Proposition 2.1 (`Fin (K * L)`-indexed form)**:
under the hypotheses of Proposition 2.1, there exists an injective row selection
`sel : Fin (K * L) → Fin R × Fin S₀` such that the `(K * L) × (K * L)` integer matrix
`A_sub i j := schneiderMatrix k S K L R S₀ (sel i) j` has **`Matrix.det A_sub ≠ 0`**. -/
theorem schneider_exists_nonzero_int_det {k S K L R S₀ R₁ R₂ S₁ S₂ : ℕ}
    (hk : 2 ≤ k) (hS : 1 ≤ S) (hcop : Nat.Coprime S k)
    (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hR : R₁ + R₂ - 1 ≤ R) (hS₀ : S₁ + S₂ - 1 ≤ S₀)
    (hgrid₁ : 2 * K * L ≤ R₁ * S₁) (hgrid₂ : max L K ≤ R₂ * S₂)
    (hS₁ : S₁ ≤ k) (hS₂ : S₂ ≤ k) :
    ∃ sel : Fin (K * L) → Fin R × Fin S₀,
      Function.Injective sel ∧
      Matrix.det (fun i j : Fin (K * L) => schneiderMatrix k S K L R S₀ (sel i) j) ≠ 0 := by
  obtain ⟨selP, hselP_inj, hdetP⟩ :=
    schneider_exists_nonzero_int_det_pair hk hS hcop hK hL hR hS₀ hgrid₁ hgrid₂ hS₁ hS₂
  -- Explicit bijection `e : Fin (K * L) ≃ Fin L × Fin K` sending `j ↦ (j % L, j / L)`
  let e : Fin (K * L) ≃ Fin L × Fin K :=
    { toFun := fun j =>
        (⟨j.val % L, Nat.mod_lt j.val hL⟩,
         ⟨j.val / L, (Nat.div_lt_iff_lt_mul hL).mpr j.isLt⟩)
      invFun := fun q =>
        ⟨q.2.val * L + q.1.val, by
          have h1 : q.2.val + 1 ≤ K := q.2.isLt
          have h2 : q.1.val < L := q.1.isLt
          nlinarith⟩
      left_inv := fun j => by
        apply Fin.ext
        dsimp only
        have := Nat.div_add_mod j.val L
        linarith [mul_comm L (j.val / L)]
      right_inv := fun q => by
        apply Prod.ext <;> apply Fin.ext <;> dsimp only
        · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt q.1.isLt]
        · rw [mul_comm q.2.val L, Nat.mul_add_div hL, Nat.div_eq_of_lt q.1.isLt, add_zero] }
  refine ⟨fun i => selP (e i), hselP_inj.comp e.injective, ?_⟩
  have hsub :
      (fun i j : Fin (K * L) => schneiderMatrix k S K L R S₀ (selP (e i)) j) =
        (Matrix.of (fun i j : Fin L × Fin K => schneiderMatrixPair k S L K R S₀ (selP i) j)).submatrix e e := by
    ext i j
    rfl
  rw [hsub, Matrix.det_submatrix_equiv_self]
  exact hdetP

/-- **Proposition 2.1 (Real lower bound `1 ≤ |Δ|`)**:
immediate consequence of `schneider_exists_nonzero_int_det` for the real-variable Schneider proof. -/
theorem schneider_exists_real_det_ge_one {k S K L R S₀ R₁ R₂ S₁ S₂ : ℕ}
    (hk : 2 ≤ k) (hS : 1 ≤ S) (hcop : Nat.Coprime S k)
    (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hR : R₁ + R₂ - 1 ≤ R) (hS₀ : S₁ + S₂ - 1 ≤ S₀)
    (hgrid₁ : 2 * K * L ≤ R₁ * S₁) (hgrid₂ : max L K ≤ R₂ * S₂)
    (hS₁ : S₁ ≤ k) (hS₂ : S₂ ≤ k) :
    ∃ sel : Fin (K * L) → Fin R × Fin S₀,
      Function.Injective sel ∧
      (1 : ℝ) ≤ |((Matrix.det (fun i j : Fin (K * L) =>
        schneiderMatrix k S K L R S₀ (sel i) j) : ℤ) : ℝ)| := by
  obtain ⟨sel, hsel_inj, hdet⟩ :=
    schneider_exists_nonzero_int_det hk hS hcop hK hL hR hS₀ hgrid₁ hgrid₂ hS₁ hS₂
  refine ⟨sel, hsel_inj, ?_⟩
  have hZ : (1 : ℤ) ≤ |Matrix.det (fun i j : Fin (K * L) =>
      schneiderMatrix k S K L R S₀ (sel i) j)| := Int.one_le_abs hdet
  exact_mod_cast hZ

end FullRankDet

end
