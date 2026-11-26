module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real-Variable Interpolation Determinants for Linear Forms in Two Logarithms

This file implements Step 2 of the real-variable Schneider–Rolle–Resultant proof of effective lower
bounds for `Λ = S * Real.log 2 - k * Real.log 3` (Route C in `research/cycles_frontier.md`),
using zero complex analysis and standard Lean foundations only:

1. **Hadamard Determinant Inequality** (`abs_det_le_prod_col_norm`, `abs_det_le_prod_row_norm`,
   `abs_det_le_of_entry_bound`, `abs_det_le_of_col_entry_bound`), proved via Mathlib's
   Gram–Schmidt orthonormalization (`InnerProductSpace.gramSchmidtOrthonormalBasis_det`).
2. **Chebyshev–Vandermonde Upper Bound** (`abs_det_vandermonde_chebyshev_bound`): for `M ≥ 1`
   points `t_i ∈ [-X/2, X/2]`,
   `|(Matrix.vandermonde t).det| ≤ (X / 4) ^ (M * (M - 1) / 2) * 2 ^ (M - 1) * Real.sqrt M ^ M`.
3. **Exact Newton Divided-Difference Factorization & 1D Real Rolle MVT**
   (`det_eval_eq_vandermonde_mul_divDiff`, `exists_iteratedDeriv_eq_zero_of_strictMono_zeros`,
   `exists_divDiff_eq_iteratedDeriv_div_factorial`).
4. **Leibniz Derivative Bound, Schneider Scaling, Unperturbed Bound, and Perturbation Bound**
   (`abs_iteratedDeriv_pow_mul_exp_div_factorial`, `schneiderRealMatrix_det_eq`,
   `schneider_centered_det_bound`, `abs_det_sub_le_of_col_perturbation`, `schneider_det_abs_le`,
   `abs_det_schneiderRealMatrix_reindex`), explicitly accounting for both
   copies of `exp((X / 2) * log 2 * L * choose(K, 2))` (`= exp(X * log 2 * L * choose(K, 2))`).
-/

@[expose] public section

open scoped BigOperators RealInnerProductSpace

/-!
## 1. Hadamard Determinant Inequality
-/

section Hadamard

private theorem real_prod_le_prod {ι : Type*} [DecidableEq ι] {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfgs : ∀ i ∈ s, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    have hprod_nn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hfs
    exact mul_le_mul hfga (ih hfs hfgs) hprod_nn (le_trans hfa hfga)

/-- **Hadamard's Determinant Inequality (Columns)**:
For any real `n × n` matrix `A`, `|A.det| ≤ ∏ j, √(∑ i, (A i j) ^ 2)`. -/
theorem abs_det_le_prod_col_norm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    |A.det| ≤ ∏ j : Fin n, Real.sqrt (∑ i : Fin n, (A i j) ^ 2) := by
  let E := EuclideanSpace ℝ (Fin n)
  let e : OrthonormalBasis (Fin n) ℝ E := EuclideanSpace.basisFun (Fin n) ℝ
  let f : Fin n → E := fun j => WithLp.toLp 2 (fun i => A i j)
  have hfin : Module.finrank ℝ E = Fintype.card (Fin n) := by
    simp [E]
  let b : OrthonormalBasis (Fin n) ℝ E :=
    InnerProductSpace.gramSchmidtOrthonormalBasis hfin f
  have hdetA : A.det = e.toBasis.det f := by
    have hmat : A = e.toBasis.toMatrix f := by
      ext i j
      simp [e, f, Module.Basis.toMatrix_apply, EuclideanSpace.basisFun]
      rfl
    rw [Module.Basis.det_apply, hmat]
  have hchange : e.toBasis.det f = e.toBasis.det b * b.toBasis.det f := by
    rw [Module.Basis.det_apply, Module.Basis.det_apply, Module.Basis.det_apply, ← Matrix.det_mul]
    congr 1
    change e.toBasis.toMatrix f = e.toBasis.toMatrix b.toBasis * b.toBasis.toMatrix f
    exact (Module.Basis.toMatrix_mul_toMatrix e.toBasis b.toBasis f).symm
  have habs_eb : |e.toBasis.det b| = 1 := by
    rcases OrthonormalBasis.det_to_matrix_orthonormalBasis_real e b with h | h <;> simp [h]
  have hgs : b.toBasis.det f = ∏ j : Fin n, ⟪b j, f j⟫ :=
    InnerProductSpace.gramSchmidtOrthonormalBasis_det hfin f
  rw [hdetA, hchange, abs_mul, habs_eb, one_mul, hgs, Finset.abs_prod]
  apply real_prod_le_prod (fun j _ => abs_nonneg _)
  intro j _
  have hcs : |⟪b j, f j⟫| ≤ ‖b j‖ * ‖f j‖ := abs_real_inner_le_norm (b j) (f j)
  have hbnorm : ‖b j‖ = 1 := b.orthonormal.1 j
  have hfnorm : ‖f j‖ = Real.sqrt (∑ i : Fin n, (A i j) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp [f, Real.norm_eq_abs, sq_abs]
  rw [hbnorm, one_mul, hfnorm] at hcs
  exact hcs

/-- **Hadamard's Determinant Inequality (Rows)**:
For any real `n × n` matrix `A`, `|A.det| ≤ ∏ i, √(∑ j, (A i j) ^ 2)`. -/
theorem abs_det_le_prod_row_norm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    |A.det| ≤ ∏ i : Fin n, Real.sqrt (∑ j : Fin n, (A i j) ^ 2) := by
  rw [← Matrix.det_transpose]
  simpa only [Matrix.transpose_apply] using abs_det_le_prod_col_norm A.transpose

/-- **Entry-Bounded Hadamard Corollary (Row Bounds)**:
If `|A i j| ≤ C i` (`0 ≤ C i`) for all `i, j`, then `|A.det| ≤ (√n) ^ n * ∏ i, C i`. -/
theorem abs_det_le_of_entry_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Fin n → ℝ) (hC : ∀ i, 0 ≤ C i) (hA : ∀ i j, |A i j| ≤ C i) :
    |A.det| ≤ Real.sqrt (n : ℝ) ^ n * ∏ i : Fin n, C i := by
  have h1 := abs_det_le_prod_row_norm A
  have h2 : (∏ i : Fin n, Real.sqrt (∑ j : Fin n, (A i j) ^ 2)) ≤
      ∏ i : Fin n, (Real.sqrt (n : ℝ) * C i) := by
    apply real_prod_le_prod (fun i _ => Real.sqrt_nonneg _)
    intro i _
    have hsum : (∑ j : Fin n, (A i j) ^ 2) ≤ (n : ℝ) * (C i) ^ 2 := by
      calc
        (∑ j : Fin n, (A i j) ^ 2)
            ≤ ∑ _j : Fin n, (C i) ^ 2 := by
              apply Finset.sum_le_sum
              intro j _
              have habs := hA i j
              have hsq : |A i j| ^ 2 ≤ (C i) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) habs 2
              simpa only [sq_abs] using hsq
        _ = (n : ℝ) * (C i) ^ 2 := by simp
    calc
      Real.sqrt (∑ j : Fin n, (A i j) ^ 2)
          ≤ Real.sqrt ((n : ℝ) * (C i) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt (n : ℝ) * Real.sqrt ((C i) ^ 2) := Real.sqrt_mul (Nat.cast_nonneg n) _
      _ = Real.sqrt (n : ℝ) * C i := by rw [Real.sqrt_sq (hC i)]
  calc
    |A.det| ≤ ∏ i : Fin n, Real.sqrt (∑ j : Fin n, (A i j) ^ 2) := h1
    _ ≤ ∏ i : Fin n, (Real.sqrt (n : ℝ) * C i) := h2
    _ = Real.sqrt (n : ℝ) ^ n * ∏ i : Fin n, C i := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Entry-Bounded Hadamard Corollary (Column Bounds)**:
If `|A i j| ≤ C j` (`0 ≤ C j`) for all `i, j`, then `|A.det| ≤ (√n) ^ n * ∏ j, C j`. -/
theorem abs_det_le_of_col_entry_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Fin n → ℝ) (hC : ∀ j, 0 ≤ C j) (hA : ∀ i j, |A i j| ≤ C j) :
    |A.det| ≤ Real.sqrt (n : ℝ) ^ n * ∏ j : Fin n, C j := by
  rw [← Matrix.det_transpose]
  exact abs_det_le_of_entry_bound A.transpose C hC (fun i j => hA j i)

end Hadamard

/-!
## 2. Chebyshev–Vandermonde Upper Bound
-/

section ChebyshevVandermonde

private theorem sum_fin_range_eq (M : ℕ) :
    (∑ j : Fin M, j.1) = M * (M - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => j) M]
  have h2 : 2 * (∑ j ∈ Finset.range M, j) = M * (M - 1) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      cases M with
      | zero => simp
      | succ M => simp only [Nat.add_sub_cancel]; ring
  omega

private theorem sum_fin_sub_one_eq {M : ℕ} (hM : 1 ≤ M) :
    (∑ j : Fin M, (j.1 - 1)) + (M - 1) = M * (M - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => j - 1) M]
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    rw [Finset.sum_range_succ]
    have hsum := sum_fin_range_eq (M + 1)
    have hsumM := sum_fin_range_eq M
    have h1 : (∑ x ∈ Finset.range (M + 1), x) = (∑ x ∈ Finset.range M, x) + M :=
      Finset.sum_range_succ _ M
    rw [Fin.sum_univ_eq_sum_range (fun j => j) (M + 1)] at hsum
    rw [Fin.sum_univ_eq_sum_range (fun j => j) M] at hsumM
    omega

private theorem abs_eval_chebyshev_T_le_one (n : ℕ) {u : ℝ} (hu : |u| ≤ 1) :
    |Polynomial.eval u (Polynomial.Chebyshev.T ℝ (n : ℤ))| ≤ 1 := by
  have hu_lo : -1 ≤ u := (abs_le.mp hu).1
  have hu_hi : u ≤ 1 := (abs_le.mp hu).2
  have hcos : Real.cos (Real.arccos u) = u := Real.cos_arccos hu_lo hu_hi
  rw [← hcos, Polynomial.Chebyshev.T_real_cos]
  exact Real.abs_cos_le_one _

private theorem det_mul_diagonal_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    (Matrix.of fun i j => A i j * d j).det = A.det * ∏ j : Fin n, d j := by
  have hmul : (Matrix.of fun i j => A i j * d j) = A * Matrix.diagonal d := by
    ext i j
    simp [Matrix.mul_diagonal]
  rw [hmul, Matrix.det_mul, Matrix.det_diagonal]

private theorem det_mul_diagonal_left {n : ℕ} (d : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.of fun i j => d i * A i j).det = (∏ i : Fin n, d i) * A.det := by
  have hmul : (Matrix.of fun i j => d i * A i j) = Matrix.diagonal d * A := by
    ext i j
    simp [Matrix.diagonal_mul]
  rw [hmul, Matrix.det_mul, Matrix.det_diagonal]

/-- **Chebyshev–Vandermonde Upper Bound (Pure Real Variables)**:
For `M ≥ 1`, `X > 0`, and `M` points `t : Fin M → ℝ` with `|t i| ≤ X / 2`,
`|(Matrix.vandermonde t).det| ≤ (X / 4) ^ (M * (M - 1) / 2) * 2 ^ (M - 1) * (√M) ^ M`. -/
theorem abs_det_vandermonde_chebyshev_bound {M : ℕ} (hM : 1 ≤ M) {X : ℝ} (hX : 0 < X)
    (t : Fin M → ℝ) (ht : ∀ i, |t i| ≤ X / 2) :
    |(Matrix.vandermonde t).det| ≤
      (X / 4) ^ (M * (M - 1) / 2) * (2 : ℝ) ^ (M - 1) * Real.sqrt (M : ℝ) ^ M := by
  let u : Fin M → ℝ := fun i => (2 / X) * t i
  have hu : ∀ i, |u i| ≤ 1 := by
    intro i
    dsimp only [u]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / X)]
    have hi := ht i
    have hX2 : 0 < X / 2 := by linarith
    calc
      2 / X * |t i| ≤ 2 / X * (X / 2) := mul_le_mul_of_nonneg_left hi (by positivity)
      _ = 1 := by field_simp
  -- Step 1: `det (vandermonde t) = (X / 2) ^ (M*(M-1)/2) * det (vandermonde u)`.
  have hvand_scale :
      (Matrix.vandermonde t).det =
        (X / 2) ^ (M * (M - 1) / 2) * (Matrix.vandermonde u).det := by
    have hmat : Matrix.vandermonde t =
        Matrix.of fun i j => Matrix.vandermonde u i j * (X / 2) ^ j.1 := by
      ext i j
      simp only [Matrix.vandermonde, Matrix.of_apply, u]
      rw [← mul_pow]
      congr 1
      field_simp
    rw [hmat, det_mul_diagonal_right, mul_comm, Finset.prod_pow_eq_pow_sum, sum_fin_range_eq]
  -- Step 2: `ChebMat u = vandermonde u * C_mat` where `C_mat` is upper triangular.
  let Cmat : Matrix (Fin M) (Fin M) ℝ :=
    Matrix.of fun r j => (Polynomial.Chebyshev.T ℝ (j.1 : ℤ)).coeff r.1
  let Tmat : Matrix (Fin M) (Fin M) ℝ :=
    Matrix.of fun i j => Polynomial.eval (u i) (Polynomial.Chebyshev.T ℝ (j.1 : ℤ))
  have hprod_mat : Matrix.vandermonde u * Cmat = Tmat := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vandermonde, Cmat, Tmat, Matrix.of_apply]
    rw [Polynomial.eval_eq_sum_range' (n := M)]
    · rw [Fin.sum_univ_eq_sum_range (fun r => u i ^ r * (Polynomial.Chebyshev.T ℝ (j.1 : ℤ)).coeff r) M]
      apply Finset.sum_congr rfl
      intro r _; ring
    · have hdeg : (Polynomial.Chebyshev.T ℝ (j.1 : ℤ)).natDegree = j.1 := by
        simp
      omega
  have hC_tri : Cmat.IsUpperTriangular := by
    intro r j hj
    simp only [Cmat, Matrix.of_apply]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hdeg : (Polynomial.Chebyshev.T ℝ (j.1 : ℤ)).natDegree = j.1 := by
      simp
    have hlt : j.1 < r.1 := hj
    omega
  have hC_det : Cmat.det = (2 : ℝ) ^ (∑ j : Fin M, (j.1 - 1)) := by
    rw [Matrix.det_of_isUpperTriangular hC_tri, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro j _
    simp only [Cmat, Matrix.of_apply]
    have hdeg : (Polynomial.Chebyshev.T ℝ (j.1 : ℤ)).natDegree = j.1 := by
      simp
    have hlc := Polynomial.Chebyshev.leadingCoeff_T ℝ (j.1 : ℤ)
    rw [Polynomial.leadingCoeff, hdeg] at hlc
    simpa using hlc
  -- Step 3: Hadamard bound on `Tmat` gives `|Tmat.det| ≤ (√M) ^ M`.
  have hT_bound : |Tmat.det| ≤ Real.sqrt (M : ℝ) ^ M := by
    have h := abs_det_le_of_entry_bound Tmat (fun _ => 1) (fun _ => zero_le_one)
      (fun i j => abs_eval_chebyshev_T_le_one j.1 (hu i))
    simpa only [Finset.prod_const_one, mul_one] using h
  -- Step 4: Combine everything!
  have hT_det : Tmat.det = (Matrix.vandermonde u).det * (2 : ℝ) ^ (∑ j : Fin M, (j.1 - 1)) := by
    rw [← hprod_mat, Matrix.det_mul, hC_det]
  have hpow2_pos : (0 : ℝ) < (2 : ℝ) ^ (∑ j : Fin M, (j.1 - 1)) := by positivity
  have hu_bound : |(Matrix.vandermonde u).det| ≤
      Real.sqrt (M : ℝ) ^ M / (2 : ℝ) ^ (∑ j : Fin M, (j.1 - 1)) := by
    rw [le_div_iff₀ hpow2_pos, ← abs_of_pos hpow2_pos, ← abs_mul, ← hT_det]
    exact hT_bound
  rw [hvand_scale, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (X / 2) ^ (M * (M - 1) / 2))]
  have hexp_split : (2 : ℝ) ^ (M * (M - 1) / 2) =
      (2 : ℝ) ^ (∑ j : Fin M, (j.1 - 1)) * (2 : ℝ) ^ (M - 1) := by
    rw [← pow_add, sum_fin_sub_one_eq hM]
  calc
    (X / 2) ^ (M * (M - 1) / 2) * |(Matrix.vandermonde u).det|
        ≤ (X / 2) ^ (M * (M - 1) / 2) *
            (Real.sqrt (M : ℝ) ^ M / (2 : ℝ) ^ (∑ j : Fin M, (j.1 - 1))) :=
          mul_le_mul_of_nonneg_left hu_bound (by positivity)
    _ = (X / 4) ^ (M * (M - 1) / 2) * (2 : ℝ) ^ (M - 1) * Real.sqrt (M : ℝ) ^ M := by
      have hX4 : (X / 4) ^ (M * (M - 1) / 2) =
          (X / 2) ^ (M * (M - 1) / 2) / (2 : ℝ) ^ (M * (M - 1) / 2) := by
        rw [← div_pow]; congr 1; ring
      rw [hX4, hexp_split]
      field_simp

end ChebyshevVandermonde

/-!
## 3. Exact Newton Divided-Difference Factorization & 1D Real Rolle MVT
-/

section NewtonRolle

/-- Recursive Newton remainder function `[t 0, ..., t (n - 1), x] f`. -/
noncomputable def newtonRem (t : ℕ → ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => f x
  | n + 1, x => (newtonRem t f n x - newtonRem t f n (t n)) / (x - t n)

/-- The `n`-th Newton divided difference `[t 0, ..., t n] f`. -/
noncomputable def divDiff (t : ℕ → ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  newtonRem t f n (t n)

/-- Exact Newton divided-difference expansion for any `r : ℕ` and `x ∉ {t 0, ..., t (r - 1)}`. -/
theorem newton_interp_eq (t : ℕ → ℝ) (f : ℝ → ℝ) (r : ℕ) (x : ℝ)
    (hx : ∀ u < r, x ≠ t u) :
    f x = (∑ i ∈ Finset.range r, (∏ u ∈ Finset.range i, (x - t u)) * divDiff t f i) +
      (∏ u ∈ Finset.range r, (x - t u)) * newtonRem t f r x := by
  induction r with
  | zero => simp [newtonRem]
  | succ r ih =>
    rw [ih (fun u hu => hx u (by omega))]
    have hne : x - t r ≠ 0 := sub_ne_zero.mpr (hx r (by omega))
    have hstep : newtonRem t f r x =
        divDiff t f r + (x - t r) * newtonRem t f (r + 1) x := by
      simp only [newtonRem, divDiff]
      field_simp
      ring
    rw [hstep, mul_add, ← add_assoc, Finset.sum_range_succ, Finset.prod_range_succ]
    ring

/-- At node `x = t r` (with pairwise distinct `t 0, ..., t r`), the Newton polynomial of degree `≤ r`
reproduces `f (t r)` identically. -/
theorem newton_eval_at_node (t : ℕ → ℝ) (f : ℝ → ℝ) (r : ℕ)
    (hdist : ∀ u < r, t r ≠ t u) :
    f (t r) = ∑ i ∈ Finset.range (r + 1),
      (∏ u ∈ Finset.range i, (t r - t u)) * divDiff t f i := by
  rw [newton_interp_eq t f r (t r) hdist, Finset.sum_range_succ]
  rfl

/-- **Exact Newton Divided-Difference Matrix Factorization**:
For any injective nodes `t : Fin M → ℝ` and functions `f : Fin M → ℝ → ℝ`,
`det (f j (t i)) = det (vandermonde t) * det (divDiff t (f j) i)`. -/
theorem det_eval_eq_vandermonde_mul_divDiff {M : ℕ} (t : Fin M → ℝ) (ht : Function.Injective t)
    (f : Fin M → ℝ → ℝ) :
    (Matrix.of fun i j : Fin M => f j (t i)).det =
      (Matrix.vandermonde t).det *
        (Matrix.of fun i j : Fin M =>
          divDiff (fun k => if hk : k < M then t ⟨k, hk⟩ else 0) (f j) i.1).det := by
  let tExt : ℕ → ℝ := fun k => if hk : k < M then t ⟨k, hk⟩ else 0
  have htExt : ∀ i : Fin M, tExt i.1 = t i := fun i => by
    dsimp only [tExt]
    simp only [i.2, dite_true]
  let L : Matrix (Fin M) (Fin M) ℝ :=
    Matrix.of fun r i =>
      if i.1 ≤ r.1 then ∏ u ∈ Finset.range i.1, (t r - tExt u) else 0
  let D : Matrix (Fin M) (Fin M) ℝ :=
    Matrix.of fun i j => divDiff tExt (f j) i.1
  have hfac : (Matrix.of fun r j : Fin M => f j (t r)) = L * D := by
    ext r j
    simp only [Matrix.of_apply, Matrix.mul_apply, L, D]
    have hdist : ∀ u < r.1, tExt r.1 ≠ tExt u := by
      intro u hu
      rw [htExt r]
      have huM : u < M := lt_trans hu r.2
      have hu_eq : tExt u = t ⟨u, huM⟩ := htExt ⟨u, huM⟩
      rw [hu_eq]
      intro heq
      have := ht heq
      have hval := congrArg Fin.val this
      simp at hval
      omega
    have heval := newton_eval_at_node tExt (f j) r.1 hdist
    rw [htExt r] at heval
    rw [heval, Fin.sum_univ_eq_sum_range (fun i =>
      (if i ≤ r.1 then ∏ u ∈ Finset.range i, (t r - tExt u) else 0) * divDiff tExt (f j) i) M]
    have hsub : r.1 + 1 ≤ M := r.2
    rw [← Finset.sum_subset (Finset.range_mono hsub)]
    · apply Finset.sum_congr rfl
      intro i hi
      have hle : i ≤ r.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp only [hle, ite_true]
    · intro i hi hnot
      have hgt : ¬ i ≤ r.1 := by
        have := Finset.mem_range.mp hi
        simp only [Finset.mem_range, not_lt] at hnot
        omega
      simp only [hgt, ite_false, zero_mul]
  have hL_tri : L.IsLowerTriangular := by
    intro r i hlt
    simp only [L, Matrix.of_apply]
    have hgt : ¬ i.1 ≤ r.1 := by
      have : r.1 < i.1 := hlt
      omega
    simp only [hgt, ite_false]
  have hL_det : L.det = (Matrix.vandermonde t).det := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri, Matrix.det_vandermonde]
    -- Match `∏ r : Fin M, ∏ u < r, (t r - t u)` with `∏ i : Fin M, ∏ j > i, (t j - t i)`.
    have hL_diag : (∏ r : Fin M, L r r) =
        ∏ r : Fin M, ∏ u ∈ Finset.univ.filter (fun u : Fin M => u < r), (t r - t u) := by
      apply Finset.prod_congr rfl
      intro r _
      simp only [L, Matrix.of_apply, le_refl, ite_true]
      rw [← Finset.prod_coe_sort]
      refine Finset.prod_bij (fun u _ => ⟨u.1, lt_trans (Finset.mem_range.mp u.2) r.2⟩) ?_ ?_ ?_ ?_
      · intro u _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp u.2⟩
      · intro u₁ _ u₂ _ heq
        apply Subtype.ext
        exact congrArg Fin.val heq
      · intro b hb
        have hlt : b.1 < r.1 := (Finset.mem_filter.mp hb).2
        exact ⟨⟨b.1, Finset.mem_range.mpr hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro u _
        have huM : u.1 < M := lt_trans (Finset.mem_range.mp u.2) r.2
        rw [htExt ⟨u.1, huM⟩]
    rw [hL_diag]
    -- Reindex the double product over pairs `(u, r)` with `u < r`.
    let S : Finset (Fin M × Fin M) := Finset.univ.filter (fun p => p.1 < p.2)
    have h1 : (∏ r : Fin M, ∏ u ∈ Finset.univ.filter (fun u : Fin M => u < r), (t r - t u)) =
        ∏ p ∈ S, (t p.2 - t p.1) := by
      rw [← Finset.prod_sigma (s := Finset.univ)
        (t := fun r : Fin M => Finset.univ.filter (fun u : Fin M => u < r))
        (f := fun s => t s.1 - t s.2)]
      refine Finset.prod_bij (fun s _ => (s.2, s.1)) ?_ ?_ ?_ ?_
      · intro s hs
        rcases Finset.mem_sigma.mp hs with ⟨_, hs2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs2).2⟩
      · intro s₁ _ s₂ _ heq
        rcases s₁ with ⟨r₁, u₁⟩; rcases s₂ with ⟨r₂, u₂⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩; rfl
      · intro p hp
        exact ⟨⟨p.2, p.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩, rfl⟩
      · intro s _; rfl
    have h2 : (∏ i : Fin M, ∏ j ∈ Finset.Ioi i, (t j - t i)) =
        ∏ p ∈ S, (t p.2 - t p.1) := by
      rw [← Finset.prod_sigma (s := Finset.univ)
        (t := fun i : Fin M => Finset.Ioi i)
        (f := fun s => t s.2 - t s.1)]
      refine Finset.prod_bij (fun s _ => (s.1, s.2)) ?_ ?_ ?_ ?_
      · intro s hs
        rcases Finset.mem_sigma.mp hs with ⟨_, hs2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mp hs2⟩
      · intro s₁ _ s₂ _ heq
        rcases s₁ with ⟨i₁, j₁⟩; rcases s₂ with ⟨i₂, j₂⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩; rfl
      · intro p hp
        exact ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_Ioi.mpr (Finset.mem_filter.mp hp).2⟩, rfl⟩
      · intro s _; rfl
    rw [h1, h2]
  rw [hfac, Matrix.det_mul, hL_det]

/-- **1D Real Iterated Rolle's Theorem**:
If `g : ℝ → ℝ` is `C^n` on `ℝ` and vanishes at `n + 1` strictly increasing points `y 0 < ... < y n`,
then `∃ ξ ∈ [y 0, y n]` with `iteratedDeriv n g ξ = 0`. -/
theorem exists_iteratedDeriv_eq_zero_of_strictMono_zeros {n : ℕ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ (n : ℕ) g) {y : Fin (n + 1) → ℝ} (hy : StrictMono y)
    (hzero : ∀ k, g (y k) = 0) :
    ∃ ξ ∈ Set.Icc (y 0) (y ⟨n, by omega⟩), iteratedDeriv n g ξ = 0 := by
  induction n generalizing g with
  | zero =>
    refine ⟨y 0, ⟨le_rfl, le_rfl⟩, ?_⟩
    simpa [iteratedDeriv_zero] using hzero 0
  | succ n ih =>
    have hcont : Continuous g := hg.continuous
    have hstep : ∀ k : Fin (n + 1),
        ∃ c ∈ Set.Ioo (y k.castSucc) (y k.succ), deriv g c = 0 := by
      intro k
      have hlt : y k.castSucc < y k.succ := hy (by
        show k.1 < k.1 + 1; omega)
      have heq : g (y k.castSucc) = g (y k.succ) := by
        rw [hzero k.castSucc, hzero k.succ]
      exact exists_deriv_eq_zero hlt hcont.continuousOn heq
    choose z hz_mem hz_deriv using hstep
    have hz_mono : StrictMono z := by
      intro i j hij
      have h1 : z i < y i.succ := (hz_mem i).2
      have h2 : y i.succ ≤ y j.castSucc := hy.monotone (by
        show i.1 + 1 ≤ j.1
        have : i.1 < j.1 := hij
        omega)
      have h3 : y j.castSucc < z j := (hz_mem j).1
      linarith
    have hderiv_cd : ContDiff ℝ (n : ℕ) (deriv g) := by
      have hcd1 : ContDiff ℝ ((n : ℕ) + 1) g := by
        simpa [Nat.cast_add, Nat.cast_one] using hg
      exact (contDiff_succ_iff_deriv.mp hcd1).2.2
    rcases ih hderiv_cd hz_mono hz_deriv with ⟨ξ, hξ_mem, hξ_eq⟩
    refine ⟨ξ, ?_, ?_⟩
    · constructor
      · have h0 : y (0 : Fin (n + 2)) < z 0 := (hz_mem 0).1
        linarith [hξ_mem.1]
      · have hlast : z ⟨n, by omega⟩ < y ⟨n + 1, by omega⟩ := (hz_mem ⟨n, by omega⟩).2
        linarith [hξ_mem.2]
    · rw [iteratedDeriv_succ']
      exact hξ_eq

private theorem contDiff_prod_sub (t : ℕ → ℝ) (i : ℕ) (m : ℕ) :
    ContDiff ℝ (m : ℕ) (fun x : ℝ => ∏ u ∈ Finset.range i, (x - t u)) := by
  induction i with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    exact contDiff_const
  | succ i ih =>
    have hrew : (fun x : ℝ => ∏ u ∈ Finset.range (i + 1), (x - t u)) =
        fun x : ℝ => (∏ u ∈ Finset.range i, (x - t u)) * (x - t i) := by
      ext x; exact Finset.prod_range_succ _ i
    rw [hrew]
    exact ih.mul (contDiff_id.sub contDiff_const)

private theorem iteratedDeriv_prod_sub_eq_zero_of_lt (t : ℕ → ℝ) :
    ∀ (i n : ℕ), i < n → ∀ x : ℝ,
      iteratedDeriv n (fun y : ℝ => ∏ u ∈ Finset.range i, (y - t u)) x = 0 := by
  intro i
  induction i with
  | zero =>
    intro n hn x
    simp only [Finset.range_zero, Finset.prod_empty]
    cases n with
    | zero => omega
    | succ n =>
      rw [iteratedDeriv_succ']
      have h0 : deriv (fun _ : ℝ => (1 : ℝ)) = (0 : ℝ → ℝ) := by
        ext y; exact deriv_const y 1
      rw [h0, iteratedDeriv_const_zero]
  | succ i ih =>
    intro n hn x
    have hrew : (fun y : ℝ => ∏ u ∈ Finset.range (i + 1), (y - t u)) =
        (fun y : ℝ => ∏ u ∈ Finset.range i, (y - t u)) * (fun y : ℝ => y - t i) := by
      ext y; exact Finset.prod_range_succ _ i
    have hlin_cd : ContDiffAt ℝ (n : ℕ) (fun y : ℝ => y - t i) x :=
      (contDiff_id.sub contDiff_const).contDiffAt
    rw [hrew, iteratedDeriv_mul ((contDiff_prod_sub t i n).contDiffAt) hlin_cd]
    apply Finset.sum_eq_zero
    intro j hj
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hj1 : n - j ≤ 1
    · have hi_lt : i < j := by omega
      rw [ih j hi_lt x, mul_zero, zero_mul]
    · have hge2 : 2 ≤ n - j := by omega
      have hlin_zero : iteratedDeriv (n - j) (fun y : ℝ => y - t i) x = 0 := by
        have hsub : n - j = (n - j - 2) + 2 := by omega
        rw [hsub, iteratedDeriv_succ', iteratedDeriv_succ']
        have hd1 : deriv (fun y : ℝ => y - t i) = fun _ => (1 : ℝ) := by
          ext y
          simp
        have hd2 : deriv (fun _ : ℝ => (1 : ℝ)) = (0 : ℝ → ℝ) := by
          ext y; exact deriv_const y 1
        rw [hd1, hd2, iteratedDeriv_const_zero]
      rw [hlin_zero, mul_zero]

private theorem iteratedDeriv_prod_sub_self (t : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun y : ℝ => ∏ u ∈ Finset.range n, (y - t u)) x = (n.factorial : ℝ) := by
  induction n generalizing x with
  | zero => simp [iteratedDeriv_zero]
  | succ n ih =>
    have hrew : (fun y : ℝ => ∏ u ∈ Finset.range (n + 1), (y - t u)) =
        (fun y : ℝ => ∏ u ∈ Finset.range n, (y - t u)) * (fun y : ℝ => y - t n) := by
      ext y; exact Finset.prod_range_succ _ n
    have hlin_cd : ContDiffAt ℝ ((n + 1 : ℕ) : ℕ) (fun y : ℝ => y - t n) x :=
      (contDiff_id.sub contDiff_const).contDiffAt
    rw [hrew, iteratedDeriv_mul ((contDiff_prod_sub t n (n + 1)).contDiffAt) hlin_cd]
    -- Only the `j = n` term survives (`j = n + 1` kills the first factor, `j < n` kills the second).
    rw [Finset.sum_eq_single n]
    · have hsub1 : n + 1 - n = 1 := by omega
      rw [hsub1, ih x, iteratedDeriv_one]
      have hd1 : deriv (fun y : ℝ => y - t n) x = 1 := by
        simp
      rw [hd1, mul_one, Nat.choose_succ_self_right, Nat.factorial_succ]
      push_cast
      ring
    · intro j hj hne
      have hj_le : j ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_cases hjn : j = n + 1
      · subst hjn
        rw [iteratedDeriv_prod_sub_eq_zero_of_lt t n (n + 1) (by omega) x, mul_zero, zero_mul]
      · have hge2 : 2 ≤ n + 1 - j := by omega
        have hlin_zero : iteratedDeriv (n + 1 - j) (fun y : ℝ => y - t n) x = 0 := by
          have hsub : n + 1 - j = (n + 1 - j - 2) + 2 := by omega
          rw [hsub, iteratedDeriv_succ', iteratedDeriv_succ']
          have hd1 : deriv (fun y : ℝ => y - t n) = fun _ => (1 : ℝ) := by
            ext y
            simp
          have hd2 : deriv (fun _ : ℝ => (1 : ℝ)) = (0 : ℝ → ℝ) := by
            ext y; exact deriv_const y 1
          rw [hd1, hd2, iteratedDeriv_const_zero]
        rw [hlin_zero, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- **1D Real Rolle Mean Value Theorem for Divided Differences**:
For injective nodes `t : Fin M → ℝ` in `[a, b]`, `n < M`, and `f : ℝ → ℝ` of class `C^n`,
there exists `ξ ∈ [a, b]` such that `divDiff tExt f n = iteratedDeriv n f ξ / n!`. -/
theorem exists_divDiff_eq_iteratedDeriv_div_factorial {M : ℕ} {a b : ℝ}
    (t : Fin M → ℝ) (ht : Function.Injective t) (htab : ∀ i, t i ∈ Set.Icc a b)
    {f : ℝ → ℝ} {n : ℕ} (hn : n < M) (hf : ContDiff ℝ (n : ℕ) f) :
    ∃ ξ ∈ Set.Icc a b,
      divDiff (fun k => if hk : k < M then t ⟨k, hk⟩ else 0) f n =
        iteratedDeriv n f ξ / (n.factorial : ℝ) := by
  let tExt : ℕ → ℝ := fun k => if hk : k < M then t ⟨k, hk⟩ else 0
  have htExt : ∀ k (hk : k < M), tExt k = t ⟨k, hk⟩ := fun k hk => by
    dsimp only [tExt]; simp only [hk, dite_true]
  let P : ℝ → ℝ := fun x =>
    ∑ i ∈ Finset.range (n + 1), (∏ u ∈ Finset.range i, (x - tExt u)) * divDiff tExt f i
  let g : ℝ → ℝ := fun x => f x - P x
  have hP_cd : ContDiff ℝ (n : ℕ) P := by
    dsimp only [P]
    exact ContDiff.sum (fun i _ => (contDiff_prod_sub tExt i n).mul contDiff_const)
  have hg_cd : ContDiff ℝ (n : ℕ) g := hf.sub hP_cd
  -- `g` vanishes at all `n + 1` distinct points `t 0, ..., t n`.
  let S : Finset ℝ := (Finset.range (n + 1)).image tExt
  have hinj_range : Set.InjOn tExt (Finset.range (n + 1) : Set ℕ) := by
    intro i hi j hj heq
    have hiM : i < M := lt_of_lt_of_le (Finset.mem_range.mp hi) (by omega)
    have hjM : j < M := lt_of_lt_of_le (Finset.mem_range.mp hj) (by omega)
    rw [htExt i hiM, htExt j hjM] at heq
    exact congrArg Fin.val (ht heq)
  have hS_card : S.card = n + 1 := by
    rw [Finset.card_image_of_injOn hinj_range, Finset.card_range]
  let y : Fin (n + 1) → ℝ := fun k => S.orderEmbOfFin hS_card k
  have hy_mono : StrictMono y := (S.orderEmbOfFin hS_card).strictMono
  have hy_mem : ∀ k : Fin (n + 1), y k ∈ S := fun k => S.orderEmbOfFin_mem hS_card k
  have hy_zero : ∀ k : Fin (n + 1), g (y k) = 0 := by
    intro k
    rcases Finset.mem_image.mp (hy_mem k) with ⟨r, hr, hreq⟩
    have hr_le : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [← hreq]
    dsimp only [g, P]
    have hdist : ∀ u < r, tExt r ≠ tExt u := by
      intro u hu heq
      have hru := hinj_range (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) heq
      omega
    have heval := newton_eval_at_node tExt f r hdist
    have hP_eq : (∑ i ∈ Finset.range (n + 1),
        (∏ u ∈ Finset.range i, (tExt r - tExt u)) * divDiff tExt f i) =
        ∑ i ∈ Finset.range (r + 1),
        (∏ u ∈ Finset.range i, (tExt r - tExt u)) * divDiff tExt f i := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro i hi hnot
      have hr_lt_i : r < i := by
        simp only [Finset.mem_range, not_lt] at hnot
        omega
      have hprod0 : (∏ u ∈ Finset.range i, (tExt r - tExt u)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hr_lt_i) (sub_self _)
      rw [hprod0, zero_mul]
    rw [hP_eq, ← heval, sub_self]
  rcases exists_iteratedDeriv_eq_zero_of_strictMono_zeros hg_cd hy_mono hy_zero with
    ⟨ξ, hξ_mem, hξ_eq⟩
  have hξ_ab : ξ ∈ Set.Icc a b := by
    have h0_ab : y 0 ∈ Set.Icc a b := by
      rcases Finset.mem_image.mp (hy_mem 0) with ⟨r, hr, hreq⟩
      have hrM : r < M := lt_of_lt_of_le (Finset.mem_range.mp hr) (by omega)
      rw [← hreq, htExt r hrM]
      exact htab ⟨r, hrM⟩
    have hn_ab : y ⟨n, by omega⟩ ∈ Set.Icc a b := by
      rcases Finset.mem_image.mp (hy_mem ⟨n, by omega⟩) with ⟨r, hr, hreq⟩
      have hrM : r < M := lt_of_lt_of_le (Finset.mem_range.mp hr) (by omega)
      rw [← hreq, htExt r hrM]
      exact htab ⟨r, hrM⟩
    exact ⟨le_trans h0_ab.1 hξ_mem.1, le_trans hξ_mem.2 hn_ab.2⟩
  refine ⟨ξ, hξ_ab, ?_⟩
  have hP_deriv : iteratedDeriv n P ξ = (n.factorial : ℝ) * divDiff tExt f n := by
    have hP_fun : P = ∑ i ∈ Finset.range (n + 1),
        (fun x : ℝ => (∏ u ∈ Finset.range i, (x - tExt u)) * divDiff tExt f i) := by
      ext x; simp [P]
    rw [hP_fun, iteratedDeriv_sum (fun i _ =>
      ((contDiff_prod_sub tExt i n).mul contDiff_const).contDiffAt)]
    rw [Finset.sum_eq_single n]
    · rw [iteratedDeriv_mul_const_field (f := fun x : ℝ => ∏ u ∈ Finset.range n, (x - tExt u)),
        iteratedDeriv_prod_sub_self]
    · intro i hi hne
      have hi_lt : i < n := by
        have := Finset.mem_range.mp hi; omega
      rw [iteratedDeriv_mul_const_field (f := fun x : ℝ => ∏ u ∈ Finset.range i, (x - tExt u)),
        iteratedDeriv_prod_sub_eq_zero_of_lt tExt i n hi_lt ξ, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hsub_deriv : iteratedDeriv n g ξ = iteratedDeriv n f ξ - iteratedDeriv n P ξ :=
    iteratedDeriv_sub hf.contDiffAt hP_cd.contDiffAt
  rw [hsub_deriv, hP_deriv, sub_eq_zero] at hξ_eq
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [eq_div_iff hfac_ne, mul_comm]
  exact hξ_eq.symm

end NewtonRolle

/-!
## 4. Leibniz Bound, Schneider Determinant Scaling, Unperturbed Bound, and Perturbation Bound
-/

section SchneiderBounds

private theorem iteratedDeriv_real_exp (n : ℕ) :
    iteratedDeriv n Real.exp = Real.exp := by
  induction n with
  | zero => exact iteratedDeriv_zero
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, Real.deriv_exp]

private theorem iteratedDeriv_exp_mul (c : ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t : ℝ => Real.exp (c * t)) x = c ^ n * Real.exp (c * x) := by
  have h := congrFun (iteratedDeriv_comp_const_mul (f := Real.exp) (n := n)
    (Real.contDiff_exp.of_le le_top) c) x
  simpa only [iteratedDeriv_real_exp] using h

/-- Row-wise maximum factor `max_{m ∈ [i - (L - 1), i]} a ^ m / m!` entering the Leibniz bound. -/
noncomputable def rowMax (a : ℝ) (L i : ℕ) : ℝ :=
  (Finset.Icc (i - (L - 1)) i).sup'
    ⟨i, Finset.mem_Icc.mpr ⟨Nat.sub_le _ _, le_rfl⟩⟩
    (fun m => a ^ m / (m.factorial : ℝ))

theorem rowMax_nonneg {a : ℝ} (ha : 0 ≤ a) (L i : ℕ) : 0 ≤ rowMax a L i := by
  unfold rowMax
  have hmem : i ∈ Finset.Icc (i - (L - 1)) i := Finset.mem_Icc.mpr ⟨Nat.sub_le _ _, le_rfl⟩
  exact le_trans (by positivity) (Finset.le_sup' (fun m => a ^ m / (m.factorial : ℝ)) hmem)

/-- **Leibniz Derivative Bound for `t ↦ t ^ λ₁ * exp (c * t)`**:
Multiplying the `i`-th divided-difference bound by `(X / 4) ^ i` cleanly factors `(3 * X / 4) ^ λ₁`
and `exp (c * X / 2)` out of the column while bounding the remaining sum by `rowMax a L i`. -/
theorem abs_iteratedDeriv_pow_mul_exp_div_factorial
    {L i l1 : ℕ} (hl1 : l1 < L) {X c a ξ : ℝ}
    (hX : 0 < X) (hc : 0 ≤ c) (ha : 0 ≤ a) (hca : c * X / 4 ≤ a) (hξ : |ξ| ≤ X / 2) :
    (X / 4) ^ i * |iteratedDeriv i (fun t : ℝ => t ^ l1 * Real.exp (c * t)) ξ / (i.factorial : ℝ)| ≤
      Real.exp (c * X / 2) * (3 * X / 4) ^ l1 * rowMax a L i := by
  have hcd1 : ContDiffAt ℝ (i : ℕ) (fun t : ℝ => t ^ l1) ξ :=
    (contDiff_id.pow l1).contDiffAt
  have hcd2 : ContDiffAt ℝ (i : ℕ) (fun t : ℝ => Real.exp (c * t)) ξ :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).of_le le_top |>.contDiffAt
  have hleib := iteratedDeriv_mul hcd1 hcd2
  change (X / 4) ^ i *
      |iteratedDeriv i ((fun t : ℝ => t ^ l1) * (fun t : ℝ => Real.exp (c * t))) ξ /
        (i.factorial : ℝ)| ≤ _
  have hfac_pos : (0 : ℝ) < (i.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos i)
  rw [hleib, abs_div, abs_of_pos hfac_pos]
  have htri :
      |∑ u ∈ Finset.range (i + 1),
          (i.choose u : ℝ) * iteratedDeriv u (fun t : ℝ => t ^ l1) ξ *
            iteratedDeriv (i - u) (fun t : ℝ => Real.exp (c * t)) ξ| ≤
      ∑ u ∈ Finset.range (i + 1),
        |(i.choose u : ℝ) * iteratedDeriv u (fun t : ℝ => t ^ l1) ξ *
            iteratedDeriv (i - u) (fun t : ℝ => Real.exp (c * t)) ξ| :=
    Finset.abs_sum_le_sum_abs _ _
  have hX4_nn : 0 ≤ (X / 4) ^ i := by positivity
  have hstep1 :
      (X / 4) ^ i *
        (|∑ u ∈ Finset.range (i + 1),
            (i.choose u : ℝ) * iteratedDeriv u (fun t : ℝ => t ^ l1) ξ *
              iteratedDeriv (i - u) (fun t : ℝ => Real.exp (c * t)) ξ| / (i.factorial : ℝ)) ≤
      ∑ u ∈ Finset.range (i + 1),
        (X / 4) ^ i *
          (|(i.choose u : ℝ) * iteratedDeriv u (fun t : ℝ => t ^ l1) ξ *
              iteratedDeriv (i - u) (fun t : ℝ => Real.exp (c * t)) ξ| / (i.factorial : ℝ)) := by
    rw [← Finset.mul_sum, ← Finset.sum_div]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right htri (le_of_lt hfac_pos)) hX4_nn
  -- Bound each term `u ≤ i` (terms with `u > l1` vanish!).
  have hterm : ∀ u ∈ Finset.range (i + 1),
      (X / 4) ^ i *
        (|(i.choose u : ℝ) * iteratedDeriv u (fun t : ℝ => t ^ l1) ξ *
            iteratedDeriv (i - u) (fun t : ℝ => Real.exp (c * t)) ξ| / (i.factorial : ℝ)) ≤
      Real.exp (c * X / 2) * (X / 2) ^ l1 * rowMax a L i *
        (if u ≤ l1 then (l1.choose u : ℝ) * (1 / 2 : ℝ) ^ u else 0) := by
    intro u hu
    have hu_le : u ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    rw [iteratedDeriv_pow l1 u, iteratedDeriv_exp_mul c (i - u) ξ]
    by_cases hul1 : u ≤ l1
    · simp only [hul1, ite_true]
      -- Simplify `i.choose u * l1.descFactorial u / i! = l1.choose u / (i - u)!`.
      have hcomb : (i.choose u : ℝ) * (l1.descFactorial u : ℝ) / (i.factorial : ℝ) =
          (l1.choose u : ℝ) / ((i - u).factorial : ℝ) := by
        have h1 : i.choose u * u.factorial * (i - u).factorial = i.factorial := by
          have := Nat.choose_mul_factorial_mul_factorial hu_le
          linarith
        have h2 : l1.descFactorial u = l1.choose u * u.factorial :=
          Nat.descFactorial_eq_factorial_mul_choose l1 u |>.trans (mul_comm _ _)
        have h1R : (i.choose u : ℝ) * (u.factorial : ℝ) * ((i - u).factorial : ℝ) =
            (i.factorial : ℝ) := by exact_mod_cast h1
        have h2R : (l1.descFactorial u : ℝ) = (l1.choose u : ℝ) * (u.factorial : ℝ) := by
          exact_mod_cast h2
        have hu_ne : (u.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero u)
        have hiu_ne : ((i - u).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i - u))
        have hi_ne : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
        rw [h2R]
        field_simp
        nlinarith
      have habs_term :
          |(i.choose u : ℝ) * ((l1.descFactorial u : ℝ) * ξ ^ (l1 - u)) *
              (c ^ (i - u) * Real.exp (c * ξ))| / (i.factorial : ℝ) =
          ((l1.choose u : ℝ) / ((i - u).factorial : ℝ)) * |ξ| ^ (l1 - u) *
            c ^ (i - u) * Real.exp (c * ξ) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow,
          abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_nonneg (pow_nonneg hc _), abs_of_pos (Real.exp_pos _)]
        calc
          (i.choose u : ℝ) * ((l1.descFactorial u : ℝ) * |ξ| ^ (l1 - u)) *
              (c ^ (i - u) * Real.exp (c * ξ)) / (i.factorial : ℝ)
              = ((i.choose u : ℝ) * (l1.descFactorial u : ℝ) / (i.factorial : ℝ)) *
                  |ξ| ^ (l1 - u) * c ^ (i - u) * Real.exp (c * ξ) := by ring
          _ = ((l1.choose u : ℝ) / ((i - u).factorial : ℝ)) *
                |ξ| ^ (l1 - u) * c ^ (i - u) * Real.exp (c * ξ) := by rw [hcomb]
      rw [habs_term]
      have hexp_le : Real.exp (c * ξ) ≤ Real.exp (c * X / 2) := by
        apply Real.exp_le_exp.mpr
        have hξ_hi : ξ ≤ X / 2 := (abs_le.mp hξ).2
        nlinarith
      have hξ_pow : |ξ| ^ (l1 - u) ≤ (X / 2) ^ (l1 - u) :=
        pow_le_pow_left₀ (abs_nonneg _) hξ (l1 - u)
      have hX4_split : (X / 4) ^ i = (X / 4) ^ u * (X / 4) ^ (i - u) := by
        rw [← pow_add, Nat.add_sub_of_le hu_le]
      have hX2_split : (X / 2) ^ (l1 - u) * (X / 4) ^ u = (X / 2) ^ l1 * (1 / 2 : ℝ) ^ u := by
        have h1 : (X / 4) ^ u = (X / 2) ^ u * (1 / 2 : ℝ) ^ u := by
          rw [← mul_pow]; congr 1; ring
        rw [h1, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hul1]
      have hca_pow : (c * (X / 4)) ^ (i - u) ≤ a ^ (i - u) := by
        apply pow_le_pow_left₀ (by positivity)
        linarith
      have hrow_le : a ^ (i - u) / ((i - u).factorial : ℝ) ≤ rowMax a L i := by
        unfold rowMax
        have hmem : i - u ∈ Finset.Icc (i - (L - 1)) i :=
          Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le i u⟩
        exact Finset.le_sup' (f := fun m => a ^ m / (m.factorial : ℝ)) hmem
      have hrew :
          (X / 4) ^ i * (((l1.choose u : ℝ) / ((i - u).factorial : ℝ)) * |ξ| ^ (l1 - u) *
            c ^ (i - u) * Real.exp (c * ξ)) =
          Real.exp (c * ξ) * (|ξ| ^ (l1 - u) * (X / 4) ^ u) *
            ((c * (X / 4)) ^ (i - u) / ((i - u).factorial : ℝ)) * (l1.choose u : ℝ) := by
        rw [hX4_split, mul_pow]; ring
      rw [hrew]
      have h1 : Real.exp (c * ξ) * (|ξ| ^ (l1 - u) * (X / 4) ^ u) ≤
          Real.exp (c * X / 2) * ((X / 2) ^ l1 * (1 / 2 : ℝ) ^ u) := by
        rw [← hX2_split]
        exact mul_le_mul hexp_le
          (mul_le_mul_of_nonneg_right hξ_pow (by positivity)) (by positivity) (by positivity)
      have h2 : (c * (X / 4)) ^ (i - u) / ((i - u).factorial : ℝ) ≤ rowMax a L i :=
        le_trans (div_le_div_of_nonneg_right hca_pow (by positivity)) hrow_le
      have h3 :
          Real.exp (c * ξ) * (|ξ| ^ (l1 - u) * (X / 4) ^ u) *
            ((c * (X / 4)) ^ (i - u) / ((i - u).factorial : ℝ)) ≤
          Real.exp (c * X / 2) * ((X / 2) ^ l1 * (1 / 2 : ℝ) ^ u) * rowMax a L i :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      have h4 := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (l1.choose u))
      linarith
    · simp only [hul1, ite_false, mul_zero]
      have hdesc0 : l1.descFactorial u = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [hdesc0]
  have hsum_le :
      (∑ u ∈ Finset.range (i + 1),
        (X / 4) ^ i *
          (|(i.choose u : ℝ) * iteratedDeriv u (fun t : ℝ => t ^ l1) ξ *
              iteratedDeriv (i - u) (fun t : ℝ => Real.exp (c * t)) ξ| / (i.factorial : ℝ))) ≤
      Real.exp (c * X / 2) * (X / 2) ^ l1 * rowMax a L i *
        ∑ u ∈ Finset.range (i + 1), (if u ≤ l1 then (l1.choose u : ℝ) * (1 / 2 : ℝ) ^ u else 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hbinom_le :
      (∑ u ∈ Finset.range (i + 1), (if u ≤ l1 then (l1.choose u : ℝ) * (1 / 2 : ℝ) ^ u else 0)) ≤
        (3 / 2 : ℝ) ^ l1 := by
    have hbin : (∑ u ∈ Finset.range (l1 + 1), (l1.choose u : ℝ) * (1 / 2 : ℝ) ^ u) =
        (3 / 2 : ℝ) ^ l1 := by
      have h := add_pow (1 / 2 : ℝ) (1 : ℝ) l1
      have h32 : (1 / 2 : ℝ) + 1 = 3 / 2 := by ring
      rw [h32] at h
      rw [h]
      apply Finset.sum_congr rfl
      intro u _
      simp only [one_pow, mul_one]
      ring
    rw [← hbin]
    calc
      (∑ u ∈ Finset.range (i + 1), (if u ≤ l1 then (l1.choose u : ℝ) * (1 / 2 : ℝ) ^ u else 0))
          = ∑ u ∈ (Finset.range (i + 1)).filter (fun u => u ≤ l1),
              (l1.choose u : ℝ) * (1 / 2 : ℝ) ^ u := by
            rw [Finset.sum_filter]
      _ ≤ ∑ u ∈ Finset.range (l1 + 1), (l1.choose u : ℝ) * (1 / 2 : ℝ) ^ u := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro u hu
              exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hu).2)
            · intro u _ _; positivity
  have hprod_eq : (X / 2) ^ l1 * (3 / 2 : ℝ) ^ l1 = (3 * X / 4) ^ l1 := by
    rw [← mul_pow]; congr 1; ring
  have hpref_nn : 0 ≤ Real.exp (c * X / 2) * (X / 2) ^ l1 * rowMax a L i :=
    mul_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (by positivity)) (rowMax_nonneg ha L i)
  calc
    (X / 4) ^ i *
        (|∑ u ∈ Finset.range (i + 1),
            (i.choose u : ℝ) * iteratedDeriv u (fun t : ℝ => t ^ l1) ξ *
              iteratedDeriv (i - u) (fun t : ℝ => Real.exp (c * t)) ξ| /
          (i.factorial : ℝ))
        ≤ _ := hstep1
    _ ≤ Real.exp (c * X / 2) * (X / 2) ^ l1 * rowMax a L i *
          ∑ u ∈ Finset.range (i + 1),
            (if u ≤ l1 then (l1.choose u : ℝ) * (1 / 2 : ℝ) ^ u else 0) := hsum_le
    _ ≤ Real.exp (c * X / 2) * (X / 2) ^ l1 * rowMax a L i * (3 / 2 : ℝ) ^ l1 :=
          mul_le_mul_of_nonneg_left hbinom_le hpref_nn
    _ = Real.exp (c * X / 2) * (3 * X / 4) ^ l1 * rowMax a L i := by
          rw [← hprod_eq]; ring

/-- Exact Schneider evaluation matrix on `M = K * L` selected grid points `pts : Fin (K * L) → ℕ × ℕ`,
with columns indexed by `Fin (K * L)` via `finProdFinEquiv.symm` (`(λ₁, λ₂) ∈ Fin L × Fin K`). -/
noncomputable def schneiderRealMatrix (k S K L : ℕ) (pts : Fin (K * L) → ℕ × ℕ) :
    Matrix (Fin (K * L)) (Fin (K * L)) ℝ :=
  Matrix.of fun i j =>
    let p := finProdFinEquiv.symm j
    (((pts i).1 * k + (pts i).2 * S : ℕ) : ℝ) ^ p.2.1 *
      ((2 : ℝ) ^ (pts i).1 * (3 : ℝ) ^ (pts i).2) ^ p.1.1

/-- Centered unperturbed matrix `B₀` with entries `t_i ^ λ₁ * exp (λ₂ * log 2 * t_i)`. -/
noncomputable def schneiderCenteredMatrix (K L : ℕ) (t : Fin (K * L) → ℝ) :
    Matrix (Fin (K * L)) (Fin (K * L)) ℝ :=
  Matrix.of fun i j =>
    let p := finProdFinEquiv.symm j
    (t i) ^ p.2.1 * Real.exp ((p.1.1 : ℝ) * Real.log 2 * t i)

/-- Centered perturbed matrix `B` with entries `t_i ^ λ₁ * exp (λ₂ * log 2 * t_i) * exp (-λ₂ * (s_i / k) * Λ)`. -/
noncomputable def schneiderPerturbedCenteredMatrix (k S K L : ℕ) (pts : Fin (K * L) → ℕ × ℕ)
    (t : Fin (K * L) → ℝ) : Matrix (Fin (K * L)) (Fin (K * L)) ℝ :=
  Matrix.of fun i j =>
    let p := finProdFinEquiv.symm j
    let Λ : ℝ := (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3
    (t i) ^ p.2.1 * Real.exp ((p.1.1 : ℝ) * Real.log 2 * t i) *
      Real.exp (-((p.1.1 : ℝ) * ((pts i).2 : ℝ) / (k : ℝ) * Λ))

private theorem sum_finProd_fst (K L : ℕ) :
    (∑ j : Fin (K * L), (finProdFinEquiv.symm j).1.1) = L * (K * (K - 1) / 2) := by
  rw [Fintype.sum_equiv (finProdFinEquiv.symm) _ (fun p : Fin K × Fin L => p.1.1) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [← Finset.mul_sum, sum_fin_range_eq K]

private theorem sum_finProd_snd (K L : ℕ) :
    (∑ j : Fin (K * L), (finProdFinEquiv.symm j).2.1) = K * (L * (L - 1) / 2) := by
  rw [Fintype.sum_equiv (finProdFinEquiv.symm) _ (fun p : Fin K × Fin L => p.2.1) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  simp only [sum_fin_range_eq L, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Exact column-shift determinant identity:
`det (schneiderRealMatrix k S K L pts) = k ^ (K * choose2 L) * exp ((X / 2) * log 2 * L * choose2 K) * det B`. -/
theorem schneiderRealMatrix_det_eq {k S K L : ℕ} (hk : 0 < k) (X : ℝ)
    (pts : Fin (K * L) → ℕ × ℕ) :
    let t : Fin (K * L) → ℝ := fun i =>
      ((pts i).1 : ℝ) + ((pts i).2 : ℝ) * (S : ℝ) / (k : ℝ) - X / 2
    (schneiderRealMatrix k S K L pts).det =
      (k : ℝ) ^ (K * (L * (L - 1) / 2)) *
        Real.exp ((X / 2) * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) *
        (schneiderPerturbedCenteredMatrix k S K L pts t).det := by
  intro t
  let U : Matrix (Fin (K * L)) (Fin (K * L)) ℝ :=
    Matrix.of fun a b =>
      let pa := finProdFinEquiv.symm a
      let pb := finProdFinEquiv.symm b
      if pa.1 = pb.1 ∧ pa.2.1 ≤ pb.2.1 then
        (k : ℝ) ^ pb.2.1 * Real.exp ((pb.1.1 : ℝ) * Real.log 2 * (X / 2)) *
          ((pb.2.1.choose pa.2.1 : ℝ) * (X / 2) ^ (pb.2.1 - pa.2.1))
      else 0
  have hmul : schneiderRealMatrix k S K L pts =
      schneiderPerturbedCenteredMatrix k S K L pts t * U := by
    ext i j
    simp only [Matrix.mul_apply, schneiderRealMatrix, schneiderPerturbedCenteredMatrix, U,
      Matrix.of_apply]
    set pj := finProdFinEquiv.symm j
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    -- Rewrite the sum over `a : Fin (K * L)` as a sum over `Fin K × Fin L` via `finProdFinEquiv`.
    rw [Fintype.sum_equiv (finProdFinEquiv.symm) _ (fun pa : Fin K × Fin L =>
      (t i ^ pa.2.1 * Real.exp ((pa.1.1 : ℝ) * Real.log 2 * t i) *
        Real.exp (-((pa.1.1 : ℝ) * ((pts i).2 : ℝ) / (k : ℝ) *
          ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3)))) *
      (if pa.1 = pj.1 ∧ pa.2.1 ≤ pj.2.1 then
        (k : ℝ) ^ pj.2.1 * Real.exp ((pj.1.1 : ℝ) * Real.log 2 * (X / 2)) *
          ((pj.2.1.choose pa.2.1 : ℝ) * (X / 2) ^ (pj.2.1 - pa.2.1))
      else 0)) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single pj.1]
    · -- Now sum over `u : Fin L` with `u.1 ≤ pj.2.1`!
      have hexp_eq :
          Real.exp ((pj.1.1 : ℝ) * Real.log 2 * t i) *
            Real.exp (-((pj.1.1 : ℝ) * ((pts i).2 : ℝ) / (k : ℝ) *
              ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3))) *
            Real.exp ((pj.1.1 : ℝ) * Real.log 2 * (X / 2)) =
          ((2 : ℝ) ^ (pts i).1 * (3 : ℝ) ^ (pts i).2) ^ pj.1.1 := by
        rw [← Real.exp_add, ← Real.exp_add]
        have harg :
            (pj.1.1 : ℝ) * Real.log 2 * t i +
              -((pj.1.1 : ℝ) * ((pts i).2 : ℝ) / (k : ℝ) *
                ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3)) +
              (pj.1.1 : ℝ) * Real.log 2 * (X / 2) =
            (pj.1.1 : ℝ) * (((pts i).1 : ℝ) * Real.log 2 + ((pts i).2 : ℝ) * Real.log 3) := by
          dsimp only [t]
          field_simp
          ring
        rw [harg, Real.exp_nat_mul, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
          Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log (by norm_num : (0 : ℝ) < 3)]
      have hbinom :
          (∑ u : Fin L,
            (if u.1 ≤ pj.2.1 then t i ^ u.1 * ((pj.2.1.choose u.1 : ℝ) * (X / 2) ^ (pj.2.1 - u.1))
             else 0)) =
          (t i + X / 2) ^ pj.2.1 := by
        rw [add_pow]
        rw [Fin.sum_univ_eq_sum_range (fun u =>
          if u ≤ pj.2.1 then t i ^ u * ((pj.2.1.choose u : ℝ) * (X / 2) ^ (pj.2.1 - u)) else 0) L]
        rw [← Finset.sum_subset (Finset.range_mono (by omega : pj.2.1 + 1 ≤ L))]
        · apply Finset.sum_congr rfl
          intro u hu
          have hle : u ≤ pj.2.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
          simp only [hle, ite_true]
          ring
        · intro u _ hnot
          have hgt : ¬ u ≤ pj.2.1 := by
            simp only [Finset.mem_range, not_lt] at hnot; omega
          simp only [hgt, ite_false]
      have hfactor :
          (∑ u : Fin L,
            (t i ^ u.1 * Real.exp ((pj.1.1 : ℝ) * Real.log 2 * t i) *
              Real.exp (-((pj.1.1 : ℝ) * ((pts i).2 : ℝ) / (k : ℝ) *
                ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3)))) *
            (if pj.1 = pj.1 ∧ u.1 ≤ pj.2.1 then
              (k : ℝ) ^ pj.2.1 * Real.exp ((pj.1.1 : ℝ) * Real.log 2 * (X / 2)) *
                ((pj.2.1.choose u.1 : ℝ) * (X / 2) ^ (pj.2.1 - u.1))
            else 0)) =
          ((k : ℝ) ^ pj.2.1 *
            (Real.exp ((pj.1.1 : ℝ) * Real.log 2 * t i) *
              Real.exp (-((pj.1.1 : ℝ) * ((pts i).2 : ℝ) / (k : ℝ) *
                ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3))) *
              Real.exp ((pj.1.1 : ℝ) * Real.log 2 * (X / 2)))) *
          ∑ u : Fin L,
            (if u.1 ≤ pj.2.1 then t i ^ u.1 * ((pj.2.1.choose u.1 : ℝ) * (X / 2) ^ (pj.2.1 - u.1))
             else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u _
        by_cases hle : u.1 ≤ pj.2.1
        · simp only [true_and, hle, ite_true]; ring
        · simp only [true_and, hle, ite_false, mul_zero]
      rw [hfactor, hexp_eq, hbinom]
      have hlin : (k : ℝ) * (t i + X / 2) = (((pts i).1 * k + (pts i).2 * S : ℕ) : ℝ) := by
        dsimp only [t]
        push_cast
        field_simp
        ring
      calc
        (((pts i).1 * k + (pts i).2 * S : ℕ) : ℝ) ^ pj.2.1 *
            ((2 : ℝ) ^ (pts i).1 * (3 : ℝ) ^ (pts i).2) ^ pj.1.1
            = ((k : ℝ) * (t i + X / 2)) ^ pj.2.1 *
                ((2 : ℝ) ^ (pts i).1 * (3 : ℝ) ^ (pts i).2) ^ pj.1.1 := by rw [hlin]
        _ = (k : ℝ) ^ pj.2.1 * ((2 : ℝ) ^ (pts i).1 * (3 : ℝ) ^ (pts i).2) ^ pj.1.1 *
              (t i + X / 2) ^ pj.2.1 := by rw [mul_pow]; ring
    · intro c _ hc
      apply Finset.sum_eq_zero
      intro u _
      simp only [hc, false_and, ite_false, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  have hU_tri : U.IsUpperTriangular := by
    intro a b hlt
    simp only [U, Matrix.of_apply]
    have hnot : ¬ ((finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm b).1 ∧
        (finProdFinEquiv.symm a).2.1 ≤ (finProdFinEquiv.symm b).2.1) := by
      rintro ⟨h1, h2⟩
      have ha_val : a.1 = (finProdFinEquiv.symm a).1.1 * L + (finProdFinEquiv.symm a).2.1 := by
        set p := finProdFinEquiv.symm a
        have h1 : finProdFinEquiv p = a := finProdFinEquiv.apply_symm_apply a
        have h2 : (finProdFinEquiv p).1 = p.2.1 + L * p.1.1 := rfl
        have h3 : (finProdFinEquiv p).1 = a.1 := congrArg Fin.val h1
        linarith
      have hb_val : b.1 = (finProdFinEquiv.symm b).1.1 * L + (finProdFinEquiv.symm b).2.1 := by
        set p := finProdFinEquiv.symm b
        have h1 : finProdFinEquiv p = b := finProdFinEquiv.apply_symm_apply b
        have h2 : (finProdFinEquiv p).1 = p.2.1 + L * p.1.1 := rfl
        have h3 : (finProdFinEquiv p).1 = b.1 := congrArg Fin.val h1
        linarith
      have hba : b.1 < a.1 := hlt
      rw [h1] at ha_val
      omega
    simp only [hnot, ite_false]
  have hU_det : U.det =
      (k : ℝ) ^ (K * (L * (L - 1) / 2)) *
        Real.exp ((X / 2) * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    have hdiag : ∀ j : Fin (K * L), U j j =
        (k : ℝ) ^ (finProdFinEquiv.symm j).2.1 *
          Real.exp (((finProdFinEquiv.symm j).1.1 : ℝ) * Real.log 2 * (X / 2)) := by
      intro j
      simp only [U, Matrix.of_apply, le_refl, and_self, ite_true, Nat.choose_self, Nat.sub_self,
        pow_zero, Nat.cast_one, mul_one]
    rw [Finset.prod_congr rfl (fun j _ => hdiag j), Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, sum_finProd_snd K L, ← Real.exp_sum]
    congr 2
    have hsum_exp :
        (∑ j : Fin (K * L), ((finProdFinEquiv.symm j).1.1 : ℝ) * Real.log 2 * (X / 2)) =
        (X / 2) * Real.log 2 * ((∑ j : Fin (K * L), (finProdFinEquiv.symm j).1.1 : ℕ) : ℝ) := by
      rw [Nat.cast_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _; ring
    rw [hsum_exp, sum_finProd_fst K L]
  rw [hmul, Matrix.det_mul, hU_det]
  ring

/-- **Unperturbed Centered Interpolation Determinant Upper Bound**:
Bounds `|(schneiderCenteredMatrix K L t).det|` via Newton–Rolle + Chebyshev–Vandermonde +
Leibniz + Hadamard. -/
theorem schneider_centered_det_bound {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L)
    {X : ℝ} (hX : 0 < X) (t : Fin (K * L) → ℝ)
    (ht_inj : Function.Injective t) (ht_bnd : ∀ i, |t i| ≤ X / 2) :
    let M := K * L
    let a := ((K - 1 : ℕ) : ℝ) * X * Real.log 2 / 4
    |(schneiderCenteredMatrix K L t).det| ≤
      (2 : ℝ) ^ (M - 1) * (M : ℝ) ^ M *
        (3 * X / 4) ^ (K * (L * (L - 1) / 2)) *
        Real.exp ((X / 2) * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) *
        ∏ i : Fin M, rowMax a L i.1 := by
  intro M a
  have hM : 1 ≤ M := Nat.mul_pos hK hL
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha_nn : 0 ≤ a := by dsimp only [a]; positivity
  -- Apply Newton factorization to `f j x = x ^ λ₁ * exp (λ₂ * log 2 * x)`.
  let f : Fin M → ℝ → ℝ := fun j x =>
    let p := finProdFinEquiv.symm j
    x ^ p.2.1 * Real.exp ((p.1.1 : ℝ) * Real.log 2 * x)
  let tExt : ℕ → ℝ := fun r => if hr : r < M then t ⟨r, hr⟩ else 0
  let D : Matrix (Fin M) (Fin M) ℝ := Matrix.of fun i j => divDiff tExt (f j) i.1
  have hnewton : (schneiderCenteredMatrix K L t).det = (Matrix.vandermonde t).det * D.det :=
    det_eval_eq_vandermonde_mul_divDiff t ht_inj f
  -- Scale row `i` of `D` by `(X / 4) ^ i`, and bound every entry via Rolle + Leibniz!
  let Dscaled : Matrix (Fin M) (Fin M) ℝ :=
    Matrix.of fun i j => (X / 4) ^ i.1 * D i j
  have hDscaled_det : Dscaled.det = (X / 4) ^ (M * (M - 1) / 2) * D.det := by
    rw [det_mul_diagonal_left, Finset.prod_pow_eq_pow_sum, sum_fin_range_eq M]
  have hD_entry : ∀ i j : Fin M,
      |Dscaled i j| ≤
        (rowMax a L i.1) *
          (Real.exp (((finProdFinEquiv.symm j).1.1 : ℝ) * Real.log 2 * (X / 2)) *
            (3 * X / 4) ^ (finProdFinEquiv.symm j).2.1) := by
    intro i j
    simp only [Dscaled, D, Matrix.of_apply, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (X / 4) ^ i.1)]
    set p := finProdFinEquiv.symm j
    have hf_cd : ContDiff ℝ (i.1 : ℕ) (f j) := by
      dsimp only [f]
      exact (contDiff_id.pow p.2.1).mul
        ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).of_le le_top)
    have htab : ∀ r, t r ∈ Set.Icc (-(X / 2)) (X / 2) := fun r => abs_le.mp (ht_bnd r)
    rcases exists_divDiff_eq_iteratedDeriv_div_factorial t ht_inj htab i.2 hf_cd with
      ⟨ξ, hξ_mem, hξ_eq⟩
    rw [hξ_eq]
    have hξ_abs : |ξ| ≤ X / 2 := abs_le.mpr hξ_mem
    have hc_nn : 0 ≤ (p.1.1 : ℝ) * Real.log 2 := by positivity
    have hca : (p.1.1 : ℝ) * Real.log 2 * X / 4 ≤ a := by
      dsimp only [a]
      have hp1 : (p.1.1 : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by have := p.1.2; omega : p.1.1 ≤ K - 1)
      have hmul := mul_le_mul_of_nonneg_right hp1 (by positivity : 0 ≤ Real.log 2 * X / 4)
      linarith
    have hleib := abs_iteratedDeriv_pow_mul_exp_div_factorial (i := i.1) p.2.2 hX hc_nn ha_nn hca hξ_abs
    have hmul_eq : (p.1.1 : ℝ) * Real.log 2 * X / 2 = (p.1.1 : ℝ) * Real.log 2 * (X / 2) := by
      ring
    rw [hmul_eq] at hleib
    linarith
  -- Factor column scaling `colS j := exp (λ₂ * log 2 * (X/2)) * (3*X/4) ^ λ₁` out of `Dscaled`!
  let colS : Fin M → ℝ := fun j =>
    let p := finProdFinEquiv.symm j
    Real.exp ((p.1.1 : ℝ) * Real.log 2 * (X / 2)) * (3 * X / 4) ^ p.2.1
  have hcolS_pos : ∀ j, 0 < colS j := fun j => by dsimp only [colS]; positivity
  let Dnorm : Matrix (Fin M) (Fin M) ℝ :=
    Matrix.of fun i j => Dscaled i j / colS j
  have hDscaled_eq : Dscaled = Matrix.of fun i j => Dnorm i j * colS j := by
    ext i j
    simp only [Dnorm, Matrix.of_apply]
    exact (div_mul_cancel₀ _ (ne_of_gt (hcolS_pos j))).symm
  have hDnorm_bound : |Dnorm.det| ≤ Real.sqrt (M : ℝ) ^ M * ∏ i : Fin M, rowMax a L i.1 := by
    apply abs_det_le_of_entry_bound Dnorm (fun i => rowMax a L i.1)
      (fun i => rowMax_nonneg ha_nn L i.1)
    intro i j
    simp only [Dnorm, Matrix.of_apply, abs_div, abs_of_pos (hcolS_pos j)]
    rw [div_le_iff₀ (hcolS_pos j)]
    exact hD_entry i j
  have hcolS_prod : (∏ j : Fin M, colS j) =
      Real.exp ((X / 2) * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) *
        (3 * X / 4) ^ (K * (L * (L - 1) / 2)) := by
    dsimp only [colS]
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.prod_pow_eq_pow_sum, sum_finProd_snd K L]
    congr 2
    have hsum :
        (∑ j : Fin M, ((finProdFinEquiv.symm j).1.1 : ℝ) * Real.log 2 * (X / 2)) =
        (X / 2) * Real.log 2 * ((∑ j : Fin M, (finProdFinEquiv.symm j).1.1 : ℕ) : ℝ) := by
      rw [Nat.cast_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _; ring
    rw [hsum, sum_finProd_fst K L]
  have hDscaled_abs : |Dscaled.det| ≤
      Real.sqrt (M : ℝ) ^ M *
        Real.exp ((X / 2) * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) *
        (3 * X / 4) ^ (K * (L * (L - 1) / 2)) *
        ∏ i : Fin M, rowMax a L i.1 := by
    have hprod_pos :
        0 < Real.exp ((X / 2) * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) *
          (3 * X / 4) ^ (K * (L * (L - 1) / 2)) :=
      mul_pos (Real.exp_pos _) (pow_pos (by linarith) _)
    rw [hDscaled_eq, det_mul_diagonal_right, abs_mul, hcolS_prod, abs_of_pos hprod_pos]
    have h := mul_le_mul_of_nonneg_right hDnorm_bound (le_of_lt hprod_pos)
    linarith
  -- Combine with Chebyshev–Vandermonde! Notice `(X / 4) ^ (M*(M-1)/2)` cancels cleanly!
  have hvand := abs_det_vandermonde_chebyshev_bound hM hX t ht_bnd
  have hX4_pos : (0 : ℝ) < (X / 4) ^ (M * (M - 1) / 2) := by positivity
  have hsqrt_sq : Real.sqrt (M : ℝ) ^ M * Real.sqrt (M : ℝ) ^ M = (M : ℝ) ^ M := by
    rw [← mul_pow, Real.mul_self_sqrt (Nat.cast_nonneg M)]
  have hD_abs : |D.det| = |Dscaled.det| / (X / 4) ^ (M * (M - 1) / 2) := by
    rw [hDscaled_det, abs_mul, abs_of_pos hX4_pos, mul_div_cancel_left₀ _ (ne_of_gt hX4_pos)]
  rw [hnewton, abs_mul, hD_abs]
  calc
    |(Matrix.vandermonde t).det| * (|Dscaled.det| / (X / 4) ^ (M * (M - 1) / 2))
        = (|(Matrix.vandermonde t).det| / (X / 4) ^ (M * (M - 1) / 2)) * |Dscaled.det| := by ring
    _ ≤ ((2 : ℝ) ^ (M - 1) * Real.sqrt (M : ℝ) ^ M) * |Dscaled.det| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      rw [div_le_iff₀ hX4_pos]
      linarith
    _ ≤ ((2 : ℝ) ^ (M - 1) * Real.sqrt (M : ℝ) ^ M) *
          (Real.sqrt (M : ℝ) ^ M *
            Real.exp ((X / 2) * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) *
            (3 * X / 4) ^ (K * (L * (L - 1) / 2)) *
            ∏ i : Fin M, rowMax a L i.1) :=
      mul_le_mul_of_nonneg_left hDscaled_abs (by positivity)
    _ = (2 : ℝ) ^ (M - 1) * (Real.sqrt (M : ℝ) ^ M * Real.sqrt (M : ℝ) ^ M) *
          (3 * X / 4) ^ (K * (L * (L - 1) / 2)) *
          Real.exp ((X / 2) * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) *
          ∏ i : Fin M, rowMax a L i.1 := by ring
    _ = (2 : ℝ) ^ (M - 1) * (M : ℝ) ^ M *
          (3 * X / 4) ^ (K * (L * (L - 1) / 2)) *
          Real.exp ((X / 2) * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) *
          ∏ i : Fin M, rowMax a L i.1 := by rw [hsqrt_sq]

/-- **Column-Telescoping Determinant Difference Bound**:
For any `n × n` real matrices `B, B₀` with columnwise bounds `|B i j| ≤ C j`, `|B₀ i j| ≤ C j`,
and `|B i j - B₀ i j| ≤ ε * C j` (`0 ≤ ε`, `0 ≤ C j`),
`|B.det - B₀.det| ≤ n * (√n) ^ n * ε * ∏ j, C j`. -/
theorem abs_det_sub_le_of_col_perturbation {n : ℕ}
    (B B₀ : Matrix (Fin n) (Fin n) ℝ) (C : Fin n → ℝ) (ε : ℝ)
    (hC : ∀ j, 0 ≤ C j) (hε : 0 ≤ ε)
    (hB : ∀ i j, |B i j| ≤ C j) (hB₀ : ∀ i j, |B₀ i j| ≤ C j)
    (hdiff : ∀ i j, |B i j - B₀ i j| ≤ ε * C j) :
    |B.det - B₀.det| ≤ (n : ℝ) * Real.sqrt (n : ℝ) ^ n * ε * ∏ j : Fin n, C j := by
  let H : ℕ → Matrix (Fin n) (Fin n) ℝ := fun m =>
    Matrix.of fun i j => if j.1 < m then B i j else B₀ i j
  have hH0 : H 0 = B₀ := by ext i j; simp [H]
  have hHn : H n = B := by ext i j; simp [H, j.2]
  have htel : B.det - B₀.det = ∑ m ∈ Finset.range n, ((H (m + 1)).det - (H m).det) := by
    rw [Finset.sum_range_sub (fun m => (H m).det) n, hHn, hH0]
  rw [htel]
  have hstep : ∀ m ∈ Finset.range n,
      |(H (m + 1)).det - (H m).det| ≤ Real.sqrt (n : ℝ) ^ n * ε * ∏ j : Fin n, C j := by
    intro m hm
    have hm_lt : m < n := Finset.mem_range.mp hm
    let mFin : Fin n := ⟨m, hm_lt⟩
    have hHm1 : H (m + 1) = (H m).updateCol mFin (fun i => B i mFin) := by
      ext i j
      by_cases hjm : j = mFin
      · subst hjm
        simp [H, mFin, Matrix.updateCol_self]
      · have hne : j.1 ≠ m := fun h => hjm (Fin.ext h)
        simp only [H, Matrix.updateCol_ne hjm, Matrix.of_apply]
        by_cases hjlt : j.1 < m
        · have hjlt1 : j.1 < m + 1 := by omega
          simp [hjlt, hjlt1]
        · have hjge1 : ¬ j.1 < m + 1 := by omega
          simp [hjlt, hjge1]
    have hHm0 : H m = (H m).updateCol mFin (fun i => B₀ i mFin) := by
      ext i j
      by_cases hjm : j = mFin
      · subst hjm
        simp [H, mFin, Matrix.updateCol_self]
      · simp [Matrix.updateCol_ne hjm]
    let Dmat : Matrix (Fin n) (Fin n) ℝ :=
      (H m).updateCol mFin (fun i => B i mFin - B₀ i mFin)
    have hdet_sub : (H (m + 1)).det - (H m).det = Dmat.det := by
      have hupd : (fun i => B i mFin - B₀ i mFin) =
          (fun i => B i mFin) + (-1 : ℝ) • (fun i => B₀ i mFin) := by
        ext i; simp [sub_eq_add_neg]
      dsimp only [Dmat]
      rw [hupd, Matrix.det_updateCol_add, Matrix.det_updateCol_smul, ← hHm1, ← hHm0]
      ring
    rw [hdet_sub]
    let C' : Fin n → ℝ := fun j => if j = mFin then ε * C j else C j
    have hC'_nn : ∀ j, 0 ≤ C' j := fun j => by
      dsimp only [C']; split_ifs <;> [exact mul_nonneg hε (hC j); exact hC j]
    have hD_bnd : ∀ i j, |Dmat i j| ≤ C' j := by
      intro i j
      dsimp only [Dmat, C']
      by_cases hjm : j = mFin
      · subst hjm
        simp only [Matrix.updateCol_self, ite_true]
        exact hdiff i mFin
      · simp only [Matrix.updateCol_ne hjm, hjm, ite_false, H, Matrix.of_apply]
        split_ifs
        · exact hB i j
        · exact hB₀ i j
    have hhad := abs_det_le_of_col_entry_bound Dmat C' hC'_nn hD_bnd
    have hC'_prod : (∏ j : Fin n, C' j) = ε * ∏ j : Fin n, C j := by
      have h1 : (∏ j : Fin n, C' j) = (∏ j : Fin n, (if j = mFin then ε else 1)) * ∏ j : Fin n, C j := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro j _
        dsimp only [C']; split_ifs <;> ring
      rw [h1, Finset.prod_ite_eq']
      simp
    rw [hC'_prod] at hhad
    linarith
  calc
    |∑ m ∈ Finset.range n, ((H (m + 1)).det - (H m).det)|
        ≤ ∑ m ∈ Finset.range n, |(H (m + 1)).det - (H m).det| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ Finset.range n, (Real.sqrt (n : ℝ) ^ n * ε * ∏ j : Fin n, C j) :=
          Finset.sum_le_sum hstep
    _ = (n : ℝ) * Real.sqrt (n : ℝ) ^ n * ε * ∏ j : Fin n, C j := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

private theorem abs_exp_neg_sub_one_le {z : ℝ} (hz : 0 ≤ z) :
    |Real.exp (-z) - 1| ≤ z := by
  have hle1 : Real.exp (-z) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hge : 1 - z ≤ Real.exp (-z) := by
    have h := Real.add_one_le_exp (-z)
    linarith
  rw [abs_of_nonpos (by linarith)]
  linarith

/-- **Combined Real-Variable Schneider Determinant Upper Bound (Both Copies of `exp((X/2)...)` Included)**:
Given `1 ≤ K`, `1 ≤ L`, `M = K * L`, `0 < k`, `0 < X`, `Λ = S * log 2 - k * log 3 ≥ 0`, and
`M` grid points `pts : Fin M → ℕ × ℕ` whose centered values `t_i = r_i + s_i * (S/k) - X/2` are
injective with `|t_i| ≤ X / 2` and `s_i ≤ S₀`, the exact Schneider matrix satisfies
`|det A| ≤ U₀ + U_pert * Λ`, with explicit non-asymptotic formulas for `U₀` and `U_pert`. -/
theorem schneider_det_abs_le {k S K L S₀ : ℕ}
    (hk : 0 < k) (hK : 1 ≤ K) (hL : 1 ≤ L)
    {X : ℝ} (hX : 0 < X)
    (hΛ : 0 ≤ (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3)
    (pts : Fin (K * L) → ℕ × ℕ)
    (hS₀ : ∀ i, (pts i).2 ≤ S₀)
    (ht_inj : Function.Injective (fun i : Fin (K * L) =>
      ((pts i).1 : ℝ) + ((pts i).2 : ℝ) * (S : ℝ) / (k : ℝ) - X / 2))
    (ht_bnd : ∀ i : Fin (K * L),
      |((pts i).1 : ℝ) + ((pts i).2 : ℝ) * (S : ℝ) / (k : ℝ) - X / 2| ≤ X / 2) :
    let M := K * L
    let a := ((K - 1 : ℕ) : ℝ) * X * Real.log 2 / 4
    let Λ := (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3
    |(schneiderRealMatrix k S K L pts).det| ≤
      (2 : ℝ) ^ (M - 1) * (M : ℝ) ^ M *
        (3 * (k : ℝ) * X / 4) ^ (K * (L * (L - 1) / 2)) *
        Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) *
        (∏ i : Fin M, rowMax a L i.1) +
      (M : ℝ) * Real.sqrt (M : ℝ) ^ M *
        ((k : ℝ) * X / 2) ^ (K * (L * (L - 1) / 2)) *
        Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) *
        (((K - 1 : ℕ) : ℝ) * (S₀ : ℝ) / (k : ℝ) * Λ) := by
  intro M a Λ
  let t : Fin M → ℝ := fun i =>
    ((pts i).1 : ℝ) + ((pts i).2 : ℝ) * (S : ℝ) / (k : ℝ) - X / 2
  let P : ℝ :=
    (k : ℝ) ^ (K * (L * (L - 1) / 2)) *
      Real.exp ((X / 2) * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ))
  have hP_pos : 0 < P := by dsimp only [P]; positivity
  let B := schneiderPerturbedCenteredMatrix k S K L pts t
  let B₀ := schneiderCenteredMatrix K L t
  have hdetA : (schneiderRealMatrix k S K L pts).det = P * B.det :=
    schneiderRealMatrix_det_eq hk X pts
  -- Triangle inequality: `|P * B.det| ≤ P * |B₀.det| + P * |B.det - B₀.det|`.
  have htri : |(schneiderRealMatrix k S K L pts).det| ≤ P * |B₀.det| + P * |B.det - B₀.det| := by
    rw [hdetA, abs_mul, abs_of_pos hP_pos, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hP_pos)
    have : B.det = B₀.det + (B.det - B₀.det) := by ring
    conv_lhs => rw [this]
    exact abs_add_le _ _
  -- Part 1: Bound `P * |B₀.det|` using `schneider_centered_det_bound`.
  have hpart1 : P * |B₀.det| ≤
      (2 : ℝ) ^ (M - 1) * (M : ℝ) ^ M *
        (3 * (k : ℝ) * X / 4) ^ (K * (L * (L - 1) / 2)) *
        Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) *
        (∏ i : Fin M, rowMax a L i.1) := by
    have hb0 := schneider_centered_det_bound hK hL hX t ht_inj ht_bnd
    have hmul := mul_le_mul_of_nonneg_left hb0 (le_of_lt hP_pos)
    have hpow_comb : (k : ℝ) ^ (K * (L * (L - 1) / 2)) *
        (3 * X / 4) ^ (K * (L * (L - 1) / 2)) =
        (3 * (k : ℝ) * X / 4) ^ (K * (L * (L - 1) / 2)) := by
      rw [← mul_pow]; congr 1; ring
    have hexp_comb :
        Real.exp ((X / 2) * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) *
          Real.exp ((X / 2) * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) =
        Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      P * |B₀.det| ≤ _ := hmul
      _ = (2 : ℝ) ^ (M - 1) * (M : ℝ) ^ M *
            ((k : ℝ) ^ (K * (L * (L - 1) / 2)) * (3 * X / 4) ^ (K * (L * (L - 1) / 2))) *
            (Real.exp ((X / 2) * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) *
              Real.exp ((X / 2) * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ))) *
            (∏ i : Fin M, rowMax a L i.1) := by dsimp only [P]; ring
      _ = _ := by rw [hpow_comb, hexp_comb]
  -- Part 2: Bound `P * |B.det - B₀.det|` using `abs_det_sub_le_of_col_perturbation`.
  let C : Fin M → ℝ := fun j =>
    let p := finProdFinEquiv.symm j
    (X / 2) ^ p.2.1 * Real.exp ((p.1.1 : ℝ) * Real.log 2 * (X / 2))
  let ε : ℝ := ((K - 1 : ℕ) : ℝ) * (S₀ : ℝ) / (k : ℝ) * Λ
  have hC_nn : ∀ j, 0 ≤ C j := fun j => by dsimp only [C]; positivity
  have hε_nn : 0 ≤ ε := by dsimp only [ε]; positivity
  have hB₀_bnd : ∀ i j, |B₀ i j| ≤ C j := by
    intro i j
    simp only [B₀, schneiderCenteredMatrix, C, Matrix.of_apply, abs_mul, abs_pow,
      abs_of_pos (Real.exp_pos _)]
    have hlog2 : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
    apply mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (ht_bnd i) _)
    · apply Real.exp_le_exp.mpr
      have ht_hi : t i ≤ X / 2 := (abs_le.mp (ht_bnd i)).2
      exact mul_le_mul_of_nonneg_left ht_hi (by positivity)
    · exact le_of_lt (Real.exp_pos _)
    · positivity
  have hB_bnd : ∀ i j, |B i j| ≤ C j := by
    intro i j
    have heq : B i j = B₀ i j *
        Real.exp (-(((finProdFinEquiv.symm j).1.1 : ℝ) * ((pts i).2 : ℝ) / (k : ℝ) * Λ)) := rfl
    rw [heq, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hle1 : Real.exp (-(((finProdFinEquiv.symm j).1.1 : ℝ) * ((pts i).2 : ℝ) / (k : ℝ) * Λ)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have hz : 0 ≤ ((finProdFinEquiv.symm j).1.1 : ℝ) * ((pts i).2 : ℝ) / (k : ℝ) * Λ := by
        positivity
      linarith
    calc
      |B₀ i j| * Real.exp _ ≤ |B₀ i j| * 1 := mul_le_mul_of_nonneg_left hle1 (abs_nonneg _)
      _ = |B₀ i j| := mul_one _
      _ ≤ C j := hB₀_bnd i j
  have hdiff_bnd : ∀ i j, |B i j - B₀ i j| ≤ ε * C j := by
    intro i j
    set z : ℝ := ((finProdFinEquiv.symm j).1.1 : ℝ) * ((pts i).2 : ℝ) / (k : ℝ) * Λ
    have hz_nn : 0 ≤ z := by dsimp only [z]; positivity
    have heq : B i j - B₀ i j = B₀ i j * (Real.exp (-z) - 1) := by
      change B₀ i j * Real.exp (-z) - B₀ i j = _; ring
    rw [heq, abs_mul]
    have hz_le : z ≤ ε := by
      dsimp only [z, ε]
      have hp1 : ((finProdFinEquiv.symm j).1.1 : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by have := (finProdFinEquiv.symm j).1.2; omega :
          (finProdFinEquiv.symm j).1.1 ≤ K - 1)
      have hs : ((pts i).2 : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast hS₀ i
      have hmul1 : ((finProdFinEquiv.symm j).1.1 : ℝ) * ((pts i).2 : ℝ) ≤
          ((K - 1 : ℕ) : ℝ) * (S₀ : ℝ) :=
        mul_le_mul hp1 hs (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hdiv := div_le_div_of_nonneg_right hmul1 (Nat.cast_nonneg k)
      exact mul_le_mul_of_nonneg_right hdiv hΛ
    calc
      |B₀ i j| * |Real.exp (-z) - 1|
          ≤ C j * z := mul_le_mul (hB₀_bnd i j) (abs_exp_neg_sub_one_le hz_nn) (abs_nonneg _) (hC_nn j)
      _ ≤ C j * ε := mul_le_mul_of_nonneg_left hz_le (hC_nn j)
      _ = ε * C j := mul_comm _ _
  have hpert_B := abs_det_sub_le_of_col_perturbation B B₀ C ε hC_nn hε_nn hB_bnd hB₀_bnd hdiff_bnd
  have hC_prod : (∏ j : Fin M, C j) =
      (X / 2) ^ (K * (L * (L - 1) / 2)) *
        Real.exp ((X / 2) * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) := by
    dsimp only [C]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_finProd_snd K L, ← Real.exp_sum]
    congr 2
    have hsum :
        (∑ j : Fin M, ((finProdFinEquiv.symm j).1.1 : ℝ) * Real.log 2 * (X / 2)) =
        (X / 2) * Real.log 2 * ((∑ j : Fin M, (finProdFinEquiv.symm j).1.1 : ℕ) : ℝ) := by
      rw [Nat.cast_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _; ring
    rw [hsum, sum_finProd_fst K L]
  have hpart2 : P * |B.det - B₀.det| ≤
      (M : ℝ) * Real.sqrt (M : ℝ) ^ M *
        ((k : ℝ) * X / 2) ^ (K * (L * (L - 1) / 2)) *
        Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) * ε := by
    have hmul := mul_le_mul_of_nonneg_left hpert_B (le_of_lt hP_pos)
    rw [hC_prod] at hmul
    have hpow_comb : (k : ℝ) ^ (K * (L * (L - 1) / 2)) *
        (X / 2) ^ (K * (L * (L - 1) / 2)) =
        ((k : ℝ) * X / 2) ^ (K * (L * (L - 1) / 2)) := by
      rw [← mul_pow]; congr 1; ring
    have hexp_comb :
        Real.exp ((X / 2) * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) *
          Real.exp ((X / 2) * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) =
        Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      P * |B.det - B₀.det| ≤ _ := hmul
      _ = (M : ℝ) * Real.sqrt (M : ℝ) ^ M *
            ((k : ℝ) ^ (K * (L * (L - 1) / 2)) * (X / 2) ^ (K * (L * (L - 1) / 2))) *
            (Real.exp ((X / 2) * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) *
              Real.exp ((X / 2) * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ))) * ε := by
        dsimp only [P]; ring
      _ = _ := by rw [hpow_comb, hexp_comb]
  exact le_trans htri (add_le_add hpart1 hpart2)

/-- Reindexing bridge: `|det (A.submatrix id e)| = |det A|` for any column bijection
`e : Fin (K * L) ≃ Fin (K * L)`, connecting `schneiderRealMatrix` cleanly to any column ordering
produced by `Collatz.ZeroEstimate`. -/
theorem abs_det_schneiderRealMatrix_reindex {k S K L : ℕ} (pts : Fin (K * L) → ℕ × ℕ)
    (e : Equiv.Perm (Fin (K * L))) :
    |((schneiderRealMatrix k S K L pts).submatrix id e).det| =
      |(schneiderRealMatrix k S K L pts).det| := by
  rw [Matrix.det_permute' e (schneiderRealMatrix k S K L pts), abs_mul]
  have hsign : |((Equiv.Perm.sign e : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h | h <;> simp [h]
  rw [hsign, one_mul]

end SchneiderBounds

end
