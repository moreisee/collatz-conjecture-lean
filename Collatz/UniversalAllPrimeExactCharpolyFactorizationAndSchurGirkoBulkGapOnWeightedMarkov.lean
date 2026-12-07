module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Universal All-Prime Exact Characteristic Polynomial Factorization (`Q → C` & `U₂`) and Uniform Schur–Girko Bulk Eigenvalue Gap Theorem on the True Weighted Markov Chain `Q_{p, L, M, c}(φ)`

This standalone pure-Mathlib module formalizes **Phase 25 Pillar 3 Batch 21 (`[KN3]` + `[KM3]` + `[KO3]` + `[KP3]`)**:
1. **§1 (`[KN3A]` + `[KO3]`): `4`-Line Non-Commutative Exact Characteristic Polynomial & `1D + 2D + 3D`
   Floquet Monodromy Factorization of `Q_{p, L, M, c}(φ)` into `(p / (p + 1)) C_{p, M, c}(φ)` and `U₂`**:
   - **§1A (`[KN3A]`)**: For ALL `p ≥ 2`, `L ≥ 2`, `M ≥ 1` with `gcd(M, 2 p) = 1`, ALL `c : ℤ`, and ALL `φ : ℂ`
     (even non-unit `φ` and Lock A `q ∣ gcd(M, p - 1)`!):
     diagonal similarity `Q̃ = D Q D⁻¹` + unimodular `det = 1` block-triangularization `E_L (X I - Q̃) E_R`
     (NEVER requiring `U₂` and `U_odd` to commute!) + `L × L` block-DFT diagonalization at `φ = 0` prove
     exact full & `V_⊥` charpoly factorization, pointwise geometric matrix-sum det formula, exact `V_0`
     fiber charpoly, exact circle modulus `p / (p + 1)`, and zero-loss spectral-radius transfer!
   - **§1B (`[KO3]`)**: ONE fixed `φ`-independent invertible matrix `P = E_L D` simultaneously block
     lower-triangularizes `Q_{p, L, M, c}(φ)` for EVERY `φ : ℂ`, proving exact all-`k` (`∀ φs : List ℂ`)
     `1D + 2D + 3D` Floquet monodromy charpoly factorization & spectral-radius transfer
     `ρ(∏ Q(φ_t)) ≤ max((p/(p+1))^k, (p/(p+1))^k ρ(∏ C(φ_t)))`!
2. **§2 (`[KM3]` + `[KN3B]`): Exact All-Prime Frobenius-Norm Identity on `S(φ)`, `S₀(φ)`, and
   `S(φ)|_{V_⊥}` + Exact Collision Dichotomy & `3D_{ξ = 0, η ≠ 0}` Destructive-Interference Gap**:
   Exact `V_0 ⊥ V_⊥` Frobenius Pythagoras, exact unlocked (`coll = 1`) cancellation, exact Lock A
   (`coll = 0`) strict tightening, and `3D_{ξ = 0, η ≠ 0}` destructive interference!
3. **§3: Universal Householder Schur Triangularization & Schur's Inequality (`∑ ‖λ_i‖² ≤ ‖A‖_F²`)**
   proved completely from scratch for EVERY `N × N` complex matrix `A : Matrix (Fin N) (Fin N) ℂ`!
4. **§4 (`[KM3]` + `[KP3]`): Unfactored & Sharper Factored Uniform `M`-Independent Schur–Girko Bulk
   Eigenvalue Gap Theorems on `Q_{p, L, M, c}(1)|_{V_⊥}`**:
   - **§4A (`[KM3]`)**: Unfactored `girkoBulkSq p L` (`41/64` → `≥ 23/64 > 35.9%` Collatz open-unit-disk bulk);
   - **§4B (`[KP3]`)**: Factored `factGirkoBulkSq p L = (L p² + 1) / (L (p + 1)²)` strictly dominating
     `girkoBulkSq p L` by `> (L - 1) / (L (p + 1)²)` for EVERY `p ≥ 2, L ≥ 2` via 1-line Bernoulli,
     upgrading open-unit-disk bulk mass to `≥ (2 L p + L - 1) / (L (p + 1)²)` (**`≥ 13 / 32 = 40.625%`**
     of ALL `2(M - 1)` nontrivial Collatz eigenvalues for EVERY `M`, EVEN at `M = 10^{1000}` and Lock A!).
5. **§5: Unified Phase 25 Pillar 3 Batch 21 Master Theorem.**
-/

namespace UniversalAllPrimeExactCharpolyFactorizationAndSchurGirkoBulkGapOnWeightedMarkov

/-! ## §0. Core Definitions: `Q_{p, L, M, c}(φ)`, `C_{p, M, c}(φ)`, `S(φ)`, `F_M`, `V_⊥`, & `r_Girko` -/

/-- Geometric fiber weight `q^j = (p / (p + 1))^j`. -/
noncomputable def geomWeight (p j : ℕ) : ℝ :=
  ((p : ℝ) / ((p : ℝ) + 1)) ^ j

/-- Geometric fiber normalization `Z_{p, L} = ∑_{j = 0}^{L - 1} q^j = (p + 1)(1 - q^L)`. -/
noncomputable def geomNormZ (p L : ℕ) : ℝ :=
  ∑ j : Fin L, geomWeight p j.val

/-- Stationary fiber probability `π_u(j) = q^j / Z_{p, L}`. -/
noncomputable def piFiber (p L : ℕ) (j : Fin L) : ℝ :=
  geomWeight p j.val / geomNormZ p L

/-- Additive character `charMod M r n = exp(2π i (r * n).val / M)` on `ZMod M`. -/
noncomputable def charMod (M : ℕ) [NeZero M] (r n : ZMod M) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (((r * n).val : ℂ) / (M : ℂ)))

/-- Primitive `L`-th root of unity `rootOfUnity L r = exp(2π i r / L)`. -/
noncomputable def rootOfUnity (L : ℕ) (r : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) / (L : ℂ)))

/-- `M × M` doubling permutation matrix `(U₂ f)(n) = f(2 n)`. -/
noncomputable def doublingPermMat (M : ℕ) [NeZero M] : Matrix (ZMod M) (ZMod M) ℂ :=
  fun n m => if m = 2 * n then 1 else 0

/-- `M × M` odd-branch permutation matrix `(U_odd f)(n) = f(p⁻¹ (2 n - c))`. -/
noncomputable def oddBranchPermMat (p M : ℕ) [NeZero M] (c : ℤ) : Matrix (ZMod M) (ZMod M) ℂ :=
  fun n m => if m = (p : ZMod M)⁻¹ * (2 * n - (c : ZMod M)) then 1 else 0

/-- `M × M` twisted adelic transfer operator `C_{p, M, c}(φ) = U₂ + (φ / p) U_odd`. -/
noncomputable def transferOpCMat (p M : ℕ) [NeZero M] (c : ℤ) (φ : ℂ) :
    Matrix (ZMod M) (ZMod M) ℂ :=
  doublingPermMat M + (φ / (p : ℂ)) • oddBranchPermMat p M c

/-- Exact `(L · M) × (L · M)` weighted Markov operator `Q_{p, L, M, c}(φ)`. -/
noncomputable def markovOpQMat (p L M : ℕ) [NeZero L] [NeZero M] (c : ℤ) (φ : ℂ) :
    Matrix (Fin L × ZMod M) (Fin L × ZMod M) ℂ :=
  fun x y =>
    if x.1.val = 0 then
      (if y.1.val = L - 1 then (geomWeight p L : ℂ) * doublingPermMat M x.2 y.2 else 0) +
        (φ / ((p : ℂ) + 1)) * (geomWeight p y.1.val : ℂ) * oddBranchPermMat p M c x.2 y.2
    else
      if y.1.val = x.1.val - 1 then doublingPermMat M x.2 y.2 else 0

/-- `L²(π_p)`-symmetrized Markov operator `S_{p, L, M, c}(φ) = D_π^{1/2} Q_{p, L, M, c}(φ) D_π^{-1/2}`. -/
noncomputable def symmMarkovSMat (p L M : ℕ) [NeZero L] [NeZero M] (c : ℤ) (φ : ℂ) :
    Matrix (Fin L × ZMod M) (Fin L × ZMod M) ℂ :=
  fun x y =>
    ((Real.sqrt (piFiber p L x.1) / Real.sqrt (piFiber p L y.1) : ℝ) : ℂ) *
      markovOpQMat p L M c φ x y

/-- `L × L` fiber-only Markov matrix `Q₀(φ)` on `V_0`. -/
noncomputable def fiberQMat (p L : ℕ) [NeZero L] (φ : ℂ) : Matrix (Fin L) (Fin L) ℂ :=
  fun j k =>
    if j.val = 0 then
      (if k.val = L - 1 then (geomWeight p L : ℂ) else 0) +
        (φ / ((p : ℂ) + 1)) * (geomWeight p k.val : ℂ)
    else
      if k.val = j.val - 1 then 1 else 0

/-- `L × L` `L²(π_u)`-symmetrized fiber matrix `S₀(φ) = D_{π_u}^{1/2} Q₀(φ) D_{π_u}^{-1/2}` on `V_0`. -/
noncomputable def symmFiberSMat (p L : ℕ) [NeZero L] (φ : ℂ) : Matrix (Fin L) (Fin L) ℂ :=
  fun j k =>
    ((Real.sqrt (piFiber p L j) / Real.sqrt (piFiber p L k) : ℝ) : ℂ) * fiberQMat p L φ j k

/-- Unitary `M × M` discrete Fourier matrix `F_M (r, n) = (1 / √M) * star (charMod M r n)`. -/
noncomputable def dftMat (M : ℕ) [NeZero M] : Matrix (ZMod M) (ZMod M) ℂ :=
  fun r n => ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) * star (charMod M r n)

/-- Exact `V_⊥` restriction (`L(M - 1) × L(M - 1)`) via Fourier conjugation `(I_L ⊗ F_M) A (I_L ⊗ F_Mᴴ)`. -/
noncomputable def perpSubMat {L M : ℕ} [NeZero L] [NeZero M]
    (A : Matrix (Fin L × ZMod M) (Fin L × ZMod M) ℂ) :
    Matrix (Fin L × {r : ZMod M // r ≠ 0}) (Fin L × {r : ZMod M // r ≠ 0}) ℂ :=
  let FL : Matrix (Fin L × ZMod M) (Fin L × ZMod M) ℂ :=
    fun x y => if x.1 = y.1 then dftMat M x.2 y.2 else 0
  fun x y => (FL * A * FL.conjTranspose) (x.1, x.2.val) (y.1, y.2.val)

/-- Exact `V_⊥` restriction (`(M - 1) × (M - 1)`) of an `M × M` matrix via `F_M A F_Mᴴ`. -/
noncomputable def perpSubMat1D {M : ℕ} [NeZero M] (A : Matrix (ZMod M) (ZMod M) ℂ) :
    Matrix {r : ZMod M // r ≠ 0} {r : ZMod M // r ≠ 0} ℂ :=
  fun r s => (dftMat M * A * (dftMat M).conjTranspose) r.val s.val

/-- Squared Frobenius norm `‖A‖_F² = ∑_{i, j} ‖A_{i, j}‖²`. -/
noncomputable def frobNormSq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) : ℝ :=
  ∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2

/-- Closed-form universal Girko bulk squared radius `r_Girko(p, L)² = 1 - (L + (p - 1)(1 - q^L)) / (L(p + 1))`. -/
noncomputable def girkoBulkSq (p L : ℕ) : ℝ :=
  1 - ((L : ℝ) + ((p : ℝ) - 1) * (1 - geomWeight p L)) / ((L : ℝ) * ((p : ℝ) + 1))

/-- Sharper factored Schur–Girko bulk squared radius `r_fact(p, L)² = (L p² + 1) / (L (p + 1)²)` (`[KP3]`). -/
noncomputable def factGirkoBulkSq (p L : ℕ) : ℝ :=
  ((L : ℝ) * (p : ℝ) ^ 2 + 1) / ((L : ℝ) * ((p : ℝ) + 1) ^ 2)

/-- Exact collision count `#{n ∈ ZMod M : 2 (p - 1) n + c = 0}` where `D` and `R_{L - 1}` coincide. -/
def collisionCount (p M : ℕ) [NeZero M] (c : ℤ) : ℕ :=
  (Finset.univ.filter fun n : ZMod M => 2 * ((p : ZMod M) - 1) * n + (c : ZMod M) = 0).card

/-! ### Private Algebraic & Analytic Helpers -/

private theorem geomWeight_pos_b21 {p : ℕ} (hp : 1 ≤ p) (j : ℕ) :
    0 < geomWeight p j := by
  unfold geomWeight
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  positivity

private theorem geomWeight_lt_one_b21 {p : ℕ} (hp : 1 ≤ p) {j : ℕ} (hj : 1 ≤ j) :
    geomWeight p j < 1 := by
  unfold geomWeight
  have hlt : (p : ℝ) / ((p : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hnn : 0 ≤ (p : ℝ) / ((p : ℝ) + 1) := by positivity
  have h1 : ((p : ℝ) / ((p : ℝ) + 1)) ^ j < (1 : ℝ) ^ j :=
    pow_lt_pow_left₀ hlt hnn (by omega)
  simpa using h1

private theorem geomNormZ_eq_b21 (p L : ℕ) :
    geomNormZ p L = ((p : ℝ) + 1) * (1 - geomWeight p L) := by
  unfold geomNormZ geomWeight
  induction L with
  | zero => simp
  | succ L ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
      rw [pow_succ]
      field_simp [hp1]
      ring

private theorem geomNormZ_pos_b21 {p L : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L) :
    0 < geomNormZ p L := by
  rw [geomNormZ_eq_b21]
  have hlt := geomWeight_lt_one_b21 hp hL
  have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  nlinarith

private theorem piFiber_pos_b21 {p L : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L) (j : Fin L) :
    0 < piFiber p L j :=
  div_pos (geomWeight_pos_b21 hp j.val) (geomNormZ_pos_b21 hp hL)

private theorem isUnit_natCast_of_coprime_b21 {a M : ℕ} [NeZero M] (hcop : Nat.Coprime a M) :
    IsUnit (a : ZMod M) :=
  (ZMod.isUnit_iff_coprime a M).2 hcop

private theorem isUnit_intCast_of_coprime_b21 {c : ℤ} {M : ℕ} [NeZero M]
    (hcop : Nat.Coprime c.natAbs M) :
    IsUnit (c : ZMod M) := by
  rcases Int.natAbs_eq c with hc | hc
  · have hcast : (c : ZMod M) = ((c.natAbs : ℕ) : ZMod M) := by
      conv_lhs => rw [hc]
      simp
    rw [hcast]
    exact isUnit_natCast_of_coprime_b21 hcop
  · have hcast : (c : ZMod M) = -((c.natAbs : ℕ) : ZMod M) := by
      conv_lhs => rw [hc]
      simp
    rw [hcast]
    exact (isUnit_natCast_of_coprime_b21 hcop).neg

private theorem isUnit_inv_zmod_b21 {M : ℕ} [NeZero M] {x : ZMod M} (hx : IsUnit x) :
    IsUnit x⁻¹ := by
  have hinv_eq : x⁻¹ = ((hx.unit⁻¹ : (ZMod M)ˣ) : ZMod M) := by
    have hmul : x * ((hx.unit⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := by simp
    have hmul2 : x⁻¹ * x = 1 := ZMod.inv_mul_of_unit _ hx
    calc
      x⁻¹ = x⁻¹ * (x * ((hx.unit⁻¹ : (ZMod M)ˣ) : ZMod M)) := by rw [hmul, mul_one]
      _ = (x⁻¹ * x) * ((hx.unit⁻¹ : (ZMod M)ˣ) : ZMod M) := by ring
      _ = ((hx.unit⁻¹ : (ZMod M)ˣ) : ZMod M) := by rw [hmul2, one_mul]
  rw [hinv_eq]
  exact hx.unit⁻¹.isUnit

private theorem norm_exp_two_pi_I_mul_real_b21 (x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * Complex.ofReal x)‖ = 1 := by
  have heq : 2 * Real.pi * Complex.I * Complex.ofReal x = Complex.ofReal (2 * Real.pi * x) * Complex.I := by
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
  rw [heq]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

private theorem exp_two_pi_I_zmod_eq_b21 {M : ℕ} [NeZero M] (x y : ℤ)
    (h : (x : ZMod M) = (y : ZMod M)) :
    Complex.exp (2 * Real.pi * Complex.I * ((x : ℂ) / (M : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * ((y : ℂ) / (M : ℂ))) := by
  have hdvd : (M : ℤ) ∣ x - y := (ZMod.intCast_eq_intCast_iff_dvd_sub y x M).1 h.symm
  rcases hdvd with ⟨q, hq⟩
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have hdiff : 2 * Real.pi * Complex.I * ((x : ℂ) / (M : ℂ)) =
      2 * Real.pi * Complex.I * ((y : ℂ) / (M : ℂ)) + (q : ℂ) * (2 * Real.pi * Complex.I) := by
    have hxq : (x : ℂ) = (y : ℂ) + (M : ℂ) * (q : ℂ) := by
      have : x = y + (M : ℤ) * q := by linarith
      exact_mod_cast this
    rw [hxq]; field_simp [hMne]
  rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem charMod_star_b21 {M : ℕ} [NeZero M] (r n : ZMod M) :
    star (charMod M r n) = charMod M (-r) n := by
  unfold charMod
  rw [Complex.star_def, ← Complex.exp_conj]
  have hconj :
      (starRingEnd ℂ) (2 * Real.pi * Complex.I * (((r * n).val : ℂ) / (M : ℂ))) =
        2 * Real.pi * Complex.I * (((-((r * n).val : ℤ) : ℤ) : ℂ) / (M : ℂ)) := by
    simp only [map_div₀, map_mul, map_ofNat, map_natCast, Complex.conj_ofReal, Complex.conj_I,
      Int.cast_neg, Int.cast_natCast]
    ring
  rw [hconj]
  have hmod : ((-((r * n).val : ℤ) : ℤ) : ZMod M) = ((((-r * n).val : ℤ) : ZMod M)) := by
    rw [Int.cast_neg, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
    ring
  simpa using exp_two_pi_I_zmod_eq_b21 _ _ hmod

private theorem charMod_mul_add_freq_b21 {M : ℕ} [NeZero M] (r s n : ZMod M) :
    charMod M r n * charMod M s n = charMod M (r + s) n := by
  unfold charMod
  rw [← Complex.exp_add]
  have hadd :
      2 * Real.pi * Complex.I * (((r * n).val : ℂ) / (M : ℂ)) +
          2 * Real.pi * Complex.I * (((s * n).val : ℂ) / (M : ℂ)) =
        2 * Real.pi * Complex.I * (((((r * n).val + (s * n).val : ℤ) : ℂ)) / (M : ℂ)) := by
    push_cast; ring
  rw [hadd]
  have hmod : ((((r * n).val + (s * n).val : ℤ) : ZMod M)) = ((((r + s) * n).val : ℤ) : ZMod M) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
  simpa using exp_two_pi_I_zmod_eq_b21 _ _ hmod

private theorem charMod_mul_add_arg_b21 {M : ℕ} [NeZero M] (r n m : ZMod M) :
    charMod M r n * charMod M r m = charMod M r (n + m) := by
  unfold charMod
  rw [← Complex.exp_add]
  have hadd :
      2 * Real.pi * Complex.I * (((r * n).val : ℂ) / (M : ℂ)) +
          2 * Real.pi * Complex.I * (((r * m).val : ℂ) / (M : ℂ)) =
        2 * Real.pi * Complex.I * (((((r * n).val + (r * m).val : ℤ) : ℂ)) / (M : ℂ)) := by
    push_cast; ring
  rw [hadd]
  have hmod : ((((r * n).val + (r * m).val : ℤ) : ZMod M)) = (((r * (n + m)).val : ℤ) : ZMod M) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
  simpa using exp_two_pi_I_zmod_eq_b21 _ _ hmod

private theorem charMod_sum_eq_b21 {M : ℕ} [NeZero M] (r : ZMod M) :
    ∑ n : ZMod M, charMod M r n = if r = 0 then (M : ℂ) else 0 := by
  by_cases hr : r = 0
  · subst hr
    simp only [↓reduceIte, charMod, zero_mul, ZMod.val_zero, Nat.cast_zero, zero_div, mul_zero,
      Complex.exp_zero, Finset.sum_const, Finset.card_univ, ZMod.card M, nsmul_eq_mul, mul_one]
  · simp only [hr, ↓reduceIte]
    have hshift :
        charMod M r 1 * ∑ n : ZMod M, charMod M r n = ∑ n : ZMod M, charMod M r n := by
      rw [Finset.mul_sum]
      have hterm : ∀ n : ZMod M, charMod M r 1 * charMod M r n = charMod M r (n + 1) := fun n => by
        rw [charMod_mul_add_arg_b21, add_comm]
      simp_rw [hterm]
      exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod M))
        (fun n => charMod M r (n + 1)) (fun n => charMod M r n) (fun _ => rfl)
    have hne1 : charMod M r 1 ≠ 1 := by
      intro h1
      unfold charMod at h1
      rw [mul_one] at h1
      have harg : 2 * Real.pi * Complex.I * ((r.val : ℂ) / (M : ℂ)) =
          ((r.val : ℂ) / (M : ℂ)) * (2 * Real.pi * Complex.I) := by ring
      rw [harg, Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
        exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
      have hdiv : ((r.val : ℂ) / (M : ℂ)) = (k : ℂ) := mul_right_cancel₀ h2pi_ne hk
      have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
      have hrm : (r.val : ℂ) = (k : ℂ) * (M : ℂ) := by
        have := congrArg (· * (M : ℂ)) hdiv
        rwa [div_mul_cancel₀ _ hMne] at this
      have hrm_int : (r.val : ℤ) = k * (M : ℤ) := by exact_mod_cast hrm
      have hrlt : r.val < M := ZMod.val_lt r
      have hrpos : 0 < r.val := Nat.pos_of_ne_zero fun hz => hr (by
        rw [← ZMod.natCast_zmod_val r, hz]; simp)
      have hk_pos : 0 < k := by nlinarith
      have hk_lt : k < 1 := by nlinarith
      omega
    have hmul0 : (charMod M r 1 - 1) * ∑ n : ZMod M, charMod M r n = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.1 hmul0).resolve_left (sub_ne_zero.2 hne1)

private theorem rootOfUnity_pow_b21 {L : ℕ} (r k : ℕ) :
    (rootOfUnity L r) ^ k = rootOfUnity L (r * k) := by
  unfold rootOfUnity
  rw [← Complex.exp_nat_mul]
  congr 1; push_cast; ring

private theorem rootOfUnity_eq_of_mod_b21 {L : ℕ} (hL : 1 ≤ L) (a b : ℕ) (h : a % L = b % L) :
    rootOfUnity L a = rootOfUnity L b := by
  have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hdiv : (a : ℤ) = (b : ℤ) + (L : ℤ) * (((a / L : ℕ) : ℤ) - ((b / L : ℕ) : ℤ)) := by
    have ha : (L : ℤ) * ((a / L : ℕ) : ℤ) + ((a % L : ℕ) : ℤ) = (a : ℤ) := by
      exact_mod_cast Nat.div_add_mod a L
    have hb : (L : ℤ) * ((b / L : ℕ) : ℤ) + ((b % L : ℕ) : ℤ) = (b : ℤ) := by
      exact_mod_cast Nat.div_add_mod b L
    have hmod : ((a % L : ℕ) : ℤ) = ((b % L : ℕ) : ℤ) := by exact_mod_cast h
    linarith
  have hdiff : 2 * Real.pi * Complex.I * ((a : ℂ) / (L : ℂ)) =
      2 * Real.pi * Complex.I * ((b : ℂ) / (L : ℂ)) +
        ((((a / L : ℕ) : ℤ) - ((b / L : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have ha_c : (a : ℂ) = (b : ℂ) + (L : ℂ) * ((((a / L : ℕ) : ℤ) - ((b / L : ℕ) : ℤ) : ℤ) : ℂ) := by
      exact_mod_cast hdiv
    rw [ha_c]; field_simp [hLne]
  unfold rootOfUnity
  rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem rootOfUnity_norm_b21 (L r : ℕ) :
    ‖rootOfUnity L r‖ = 1 := by
  unfold rootOfUnity
  have hrew : 2 * Real.pi * Complex.I * ((r : ℂ) / (L : ℂ)) =
      2 * Real.pi * Complex.I * Complex.ofReal ((r : ℝ) / (L : ℝ)) := by
    simp only [Complex.ofReal_div, Complex.ofReal_natCast]
  rw [hrew]
  exact norm_exp_two_pi_I_mul_real_b21 _

private theorem rootOfUnity_mul_b21 (L a b : ℕ) :
    rootOfUnity L a * rootOfUnity L b = rootOfUnity L (a + b) := by
  unfold rootOfUnity
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

private theorem rootOfUnity_zero_b21 (L : ℕ) : rootOfUnity L 0 = 1 := by
  simp [rootOfUnity]

private theorem rootOfUnity_self_b21 {L : ℕ} (hL : 1 ≤ L) : rootOfUnity L L = 1 := by
  rw [rootOfUnity_eq_of_mod_b21 hL L 0 (by simp), rootOfUnity_zero_b21]

private theorem rootOfUnity_ne_one_b21 {L : ℕ} (hL : 1 ≤ L) {r : ℕ} (hr1 : 1 ≤ r) (hrL : r < L) :
    rootOfUnity L r ≠ 1 := by
  intro h1
  unfold rootOfUnity at h1
  have harg : 2 * Real.pi * Complex.I * ((r : ℂ) / (L : ℂ)) =
      ((r : ℂ) / (L : ℂ)) * (2 * Real.pi * Complex.I) := by ring
  rw [harg, Complex.exp_eq_one_iff] at h1
  rcases h1 with ⟨k, hk⟩
  have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
  have hdiv : ((r : ℂ) / (L : ℂ)) = (k : ℂ) := mul_right_cancel₀ h2pi_ne hk
  have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hrL_eq : (r : ℂ) = (k : ℂ) * (L : ℂ) := by
    have := congrArg (· * (L : ℂ)) hdiv
    rwa [div_mul_cancel₀ _ hLne] at this
  have hrL_int : (r : ℤ) = k * (L : ℤ) := by exact_mod_cast hrL_eq
  have hk_pos : 0 < k := by nlinarith
  have hk_lt : k < 1 := by nlinarith
  omega

private theorem rootOfUnity_sum_b21 {L : ℕ} [NeZero L] (r : Fin L) :
    ∑ j : Fin L, rootOfUnity L (r.val * j.val) = if r.val = 0 then (L : ℂ) else 0 := by
  have hL : 1 ≤ L := NeZero.pos L
  by_cases hr : r.val = 0
  · simp only [hr, zero_mul, rootOfUnity_zero_b21, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  · simp only [hr, ↓reduceIte]
    have hshift :
        rootOfUnity L r.val * ∑ j : Fin L, rootOfUnity L (r.val * j.val) =
          ∑ j : Fin L, rootOfUnity L (r.val * j.val) := by
      rw [Finset.mul_sum]
      let e : Fin L ≃ Fin L :=
        ⟨fun j => ⟨(j.val + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩,
         fun j => ⟨(j.val + (L - 1)) % L, Nat.mod_lt _ (NeZero.pos L)⟩,
         fun j => Fin.ext (by
           dsimp only
           have hj := j.isLt
           rw [Nat.mod_add_mod]
           have heq : j.val + 1 + (L - 1) = j.val + L := by omega
           rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hj]),
         fun j => Fin.ext (by
           dsimp only
           have hj := j.isLt
           rw [Nat.mod_add_mod]
           have heq : j.val + (L - 1) + 1 = j.val + L := by omega
           rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hj])⟩
      have he_val : ∀ j : Fin L, (e j).val = (j.val + 1) % L := fun _ => rfl
      have hterm : ∀ j : Fin L,
          rootOfUnity L r.val * rootOfUnity L (r.val * j.val) =
            rootOfUnity L (r.val * (e j).val) := fun j => by
        rw [rootOfUnity_mul_b21]
        apply rootOfUnity_eq_of_mod_b21 hL
        rw [he_val, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        congr 1; ring
      simp_rw [hterm]
      exact Fintype.sum_equiv e (fun j => rootOfUnity L (r.val * (e j).val))
        (fun j => rootOfUnity L (r.val * j.val)) (fun _ => rfl)
    have hne1 : rootOfUnity L r.val ≠ 1 := rootOfUnity_ne_one_b21 hL (by omega) r.isLt
    have hmul0 : (rootOfUnity L r.val - 1) * ∑ j : Fin L, rootOfUnity L (r.val * j.val) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.1 hmul0).resolve_left (sub_ne_zero.2 hne1)

private theorem rootOfUnity_poly_factor_b21 {L : ℕ} [NeZero L] (hL : 1 ≤ L) :
    Polynomial.X ^ L - 1 = ∏ r : Fin L, (Polynomial.X - Polynomial.C (rootOfUnity L r.val)) := by
  -- Use Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq via induction on distinct roots!
  -- Even simpler: prove by induction on Finset s that ∏ r ∈ s, (X - C (ζ^r)) ∣ (X^L - 1)!
  have hdvd : ∀ s : Finset (Fin L),
      (∏ r ∈ s, (Polynomial.X - Polynomial.C (rootOfUnity L r.val))) ∣ (Polynomial.X ^ L - 1) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have hroot : Polynomial.IsRoot (Polynomial.X ^ L - 1) (rootOfUnity L a.val) := by
          simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_one, rootOfUnity_pow_b21]
          rw [rootOfUnity_eq_of_mod_b21 hL (a.val * L) 0 (by simp),
            rootOfUnity_zero_b21, sub_self]
        have hdvd1 : (Polynomial.X - Polynomial.C (rootOfUnity L a.val)) ∣ (Polynomial.X ^ L - 1) :=
          Polynomial.dvd_iff_isRoot.2 hroot
        have hcop : IsCoprime (Polynomial.X - Polynomial.C (rootOfUnity L a.val))
            (∏ r ∈ s, (Polynomial.X - Polynomial.C (rootOfUnity L r.val))) := by
          refine IsCoprime.prod_right fun r hr => ?_
          have hne_idx : a ≠ r := fun h => ha (h ▸ hr)
          have hne_root : rootOfUnity L a.val ≠ rootOfUnity L r.val := by
            intro heq
            have h1 : rootOfUnity L ((a.val + L - r.val) % L) = 1 := by
              have hmul : rootOfUnity L a.val * rootOfUnity L (L - r.val) =
                  rootOfUnity L r.val * rootOfUnity L (L - r.val) := by rw [heq]
              rw [rootOfUnity_mul_b21, rootOfUnity_mul_b21] at hmul
              have hrle : r.val ≤ L := le_of_lt r.isLt
              have hadd : r.val + (L - r.val) = L := Nat.add_sub_of_le hrle
              rw [hadd, rootOfUnity_self_b21 hL] at hmul
              rw [← hmul]
              apply rootOfUnity_eq_of_mod_b21 hL
              rw [Nat.mod_mod]
              congr 1; omega
            have hpos : 1 ≤ (a.val + L - r.val) % L := by
              have ha_lt := a.isLt; have hr_lt := r.isLt
              have hval_ne : a.val ≠ r.val := fun h => hne_idx (Fin.ext h)
              by_cases hlt : r.val < a.val
              · have : a.val + L - r.val = (a.val - r.val) + L := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
              · rw [Nat.mod_eq_of_lt (by omega)]; omega
            exact rootOfUnity_ne_one_b21 hL hpos (Nat.mod_lt _ (NeZero.pos L)) h1
          have hinv : (rootOfUnity L r.val - rootOfUnity L a.val)⁻¹ *
              (rootOfUnity L r.val - rootOfUnity L a.val) = 1 :=
            inv_mul_cancel₀ (sub_ne_zero.2 (Ne.symm hne_root))
          refine ⟨Polynomial.C ((rootOfUnity L r.val - rootOfUnity L a.val)⁻¹),
            Polynomial.C (-((rootOfUnity L r.val - rootOfUnity L a.val)⁻¹)), ?_⟩
          have hsub : (Polynomial.X - Polynomial.C (rootOfUnity L a.val)) -
              (Polynomial.X - Polynomial.C (rootOfUnity L r.val)) =
              Polynomial.C (rootOfUnity L r.val - rootOfUnity L a.val) := by
            rw [map_sub]; ring
          calc
            Polynomial.C ((rootOfUnity L r.val - rootOfUnity L a.val)⁻¹) *
                (Polynomial.X - Polynomial.C (rootOfUnity L a.val)) +
              Polynomial.C (-((rootOfUnity L r.val - rootOfUnity L a.val)⁻¹)) *
                (Polynomial.X - Polynomial.C (rootOfUnity L r.val)) =
                Polynomial.C ((rootOfUnity L r.val - rootOfUnity L a.val)⁻¹) *
                  ((Polynomial.X - Polynomial.C (rootOfUnity L a.val)) -
                    (Polynomial.X - Polynomial.C (rootOfUnity L r.val))) := by
                  rw [map_neg]; ring
            _ = Polynomial.C ((rootOfUnity L r.val - rootOfUnity L a.val)⁻¹ *
                  (rootOfUnity L r.val - rootOfUnity L a.val)) := by
                  rw [hsub, ← map_mul]
            _ = 1 := by rw [hinv, map_one]
        exact hcop.mul_dvd hdvd1 ih
  rcases hdvd Finset.univ with ⟨q, hq⟩
  have hmonL : (Polynomial.X ^ L - (1 : Polynomial ℂ)).Monic :=
    Polynomial.monic_X_pow_sub_C (1 : ℂ) (by omega)
  have hmonP : (∏ r : Fin L, (Polynomial.X - Polynomial.C (rootOfUnity L r.val))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun r _ => Polynomial.monic_X_sub_C _
  have hdegL : (Polynomial.X ^ L - (1 : Polynomial ℂ)).natDegree = L := by
    have h1 : (Polynomial.X ^ L - Polynomial.C (1 : ℂ)).natDegree = L :=
      Polynomial.natDegree_X_pow_sub_C (1 : ℂ)
    simpa using h1
  have hdegP : (∏ r : Fin L, (Polynomial.X - Polynomial.C (rootOfUnity L r.val))).natDegree = L := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun r _ => Polynomial.monic_X_sub_C _)]
    simp
  have hq_ne : q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hq
    exact hmonL.ne_zero hq
  have hq_deg : q.natDegree = 0 := by
    have h1 := congrArg Polynomial.natDegree hq
    rw [hdegL, Polynomial.natDegree_mul hmonP.ne_zero hq_ne, hdegP] at h1
    omega
  have hq_lc : q.leadingCoeff = 1 := by
    have h1 := congrArg Polynomial.leadingCoeff hq
    rw [hmonL.leadingCoeff, Polynomial.leadingCoeff_mul, hmonP.leadingCoeff, one_mul] at h1
    exact h1.symm
  have hq_eq1 : q = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg]
    have hcoeff : q.coeff 0 = 1 := by
      simpa [Polynomial.leadingCoeff, hq_deg] using hq_lc
    rw [hcoeff, map_one]
  rw [hq, hq_eq1, mul_one]

private theorem geom_poly_rootOfUnity_det_b21 {L : ℕ} [NeZero L] (hL : 1 ≤ L)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (lam : ℂ) (A : Matrix ι ι ℂ) :
    (∏ r ∈ (Finset.univ : Finset (Fin L)).erase ⟨0, NeZero.pos L⟩,
        (Matrix.scalar ι lam - (rootOfUnity L r.val) • A).det) =
      (∑ k : Fin L, (lam ^ (L - 1 - k.val)) • (A ^ k.val)).det := by
  let r0 : Fin L := ⟨0, NeZero.pos L⟩
  have hscalar :
      ∏ r ∈ (Finset.univ : Finset (Fin L)).erase r0,
          (Polynomial.C lam - Polynomial.C (rootOfUnity L r.val) * Polynomial.X) =
        ∑ k : Fin L, Polynomial.C (lam ^ (L - 1 - k.val)) * Polynomial.X ^ k.val := by
    have hfac_ne : (Polynomial.C lam - Polynomial.X : Polynomial ℂ) ≠ 0 := by
      intro h0
      have h1 := congrArg (fun P => P.coeff 1) h0
      simp [Polynomial.coeff_X] at h1
    apply mul_left_cancel₀ hfac_ne
    have hrhs : (Polynomial.C lam - Polynomial.X) *
        ∑ k : Fin L, Polynomial.C (lam ^ (L - 1 - k.val)) * Polynomial.X ^ k.val =
        Polynomial.C (lam ^ L) - Polynomial.X ^ L := by
      have hgen : ∀ m : ℕ, 1 ≤ m →
          (Polynomial.C lam - Polynomial.X) *
              ∑ k : Fin m, Polynomial.C (lam ^ (m - 1 - k.val)) * Polynomial.X ^ k.val =
            Polynomial.C (lam ^ m) - Polynomial.X ^ m := by
        intro m
        induction m with
        | zero => intro h; omega
        | succ m ih =>
            intro _
            by_cases hm : m = 0
            · subst hm; simp
            · rw [Fin.sum_univ_castSucc, mul_add]
              have hterm : ∀ i : Fin m,
                  Polynomial.C (lam ^ (m + 1 - 1 - i.castSucc.val)) * Polynomial.X ^ i.castSucc.val =
                    Polynomial.C lam * (Polynomial.C (lam ^ (m - 1 - i.val)) * Polynomial.X ^ i.val) := by
                intro i
                have hi : i.val < m := i.isLt
                have hexp : m + 1 - 1 - i.val = (m - 1 - i.val) + 1 := by omega
                simp only [Fin.val_castSucc, hexp, pow_succ, map_mul]
                ring
              simp_rw [hterm, ← Finset.mul_sum]
              have hih := ih (by omega)
              have hlast : Polynomial.C (lam ^ (m + 1 - 1 - (Fin.last m).val)) *
                  Polynomial.X ^ (Fin.last m).val = Polynomial.X ^ m := by
                simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, map_one, one_mul]
              rw [hlast]
              calc
                (Polynomial.C lam - Polynomial.X) *
                    (Polynomial.C lam * ∑ i : Fin m, Polynomial.C (lam ^ (m - 1 - i.val)) * Polynomial.X ^ i.val) +
                  (Polynomial.C lam - Polynomial.X) * Polynomial.X ^ m =
                    Polynomial.C lam * ((Polynomial.C lam - Polynomial.X) *
                      ∑ i : Fin m, Polynomial.C (lam ^ (m - 1 - i.val)) * Polynomial.X ^ i.val) +
                    (Polynomial.C lam - Polynomial.X) * Polynomial.X ^ m := by ring
                _ = Polynomial.C lam * (Polynomial.C (lam ^ m) - Polynomial.X ^ m) +
                    (Polynomial.C lam - Polynomial.X) * Polynomial.X ^ m := by rw [hih]
                _ = Polynomial.C (lam ^ (m + 1)) - Polynomial.X ^ (m + 1) := by
                    rw [pow_succ, pow_succ, map_mul]; ring
      exact hgen L hL
    have hlhs : (Polynomial.C lam - Polynomial.X) *
        ∏ r ∈ (Finset.univ : Finset (Fin L)).erase r0,
          (Polynomial.C lam - Polynomial.C (rootOfUnity L r.val) * Polynomial.X) =
        Polynomial.C (lam ^ L) - Polynomial.X ^ L := by
      have hmerge :
          (Polynomial.C lam - Polynomial.X) *
              ∏ r ∈ (Finset.univ : Finset (Fin L)).erase r0,
                (Polynomial.C lam - Polynomial.C (rootOfUnity L r.val) * Polynomial.X) =
            ∏ r : Fin L, (Polynomial.C lam - Polynomial.C (rootOfUnity L r.val) * Polynomial.X) := by
        have h0 : Polynomial.C lam - Polynomial.C (rootOfUnity L r0.val) * Polynomial.X =
            Polynomial.C lam - Polynomial.X := by
          simp [r0, rootOfUnity_zero_b21]
        rw [← h0]
        exact Finset.mul_prod_erase Finset.univ
          (fun r : Fin L => Polynomial.C lam - Polynomial.C (rootOfUnity L r.val) * Polynomial.X)
          (Finset.mem_univ r0)
      rw [hmerge]
      apply Polynomial.funext
      intro x
      simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow]
      by_cases hx : x = 0
      · subst hx
        have h0L : (0 : ℂ) ^ L = 0 := zero_pow (by omega)
        simp [h0L]
      · have hfac := congrArg (Polynomial.eval (lam / x)) (rootOfUnity_poly_factor_b21 (L := L) hL)
        simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
          Polynomial.eval_prod, Polynomial.eval_C] at hfac
        have hmul : x ^ L * ((lam / x) ^ L - 1) =
            x ^ L * ∏ r : Fin L, (lam / x - rootOfUnity L r.val) := by rw [hfac]
        have hl : x ^ L * ((lam / x) ^ L - 1) = lam ^ L - x ^ L := by
          rw [div_pow]; field_simp [hx]
        have hr : x ^ L * ∏ r : Fin L, (lam / x - rootOfUnity L r.val) =
            ∏ r : Fin L, (lam - rootOfUnity L r.val * x) := by
          have hxL : x ^ L = ∏ _r : Fin L, x := by simp
          rw [hxL, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun r _ => ?_
          field_simp [hx]
        rw [hl, hr] at hmul
        exact hmul.symm
    rw [hlhs, hrhs]
  have hdet_prod : ∀ s : Finset (Fin L),
      (Polynomial.aeval A (∏ r ∈ s,
        (Polynomial.C lam - Polynomial.C (rootOfUnity L r.val) * Polynomial.X))).det =
      ∏ r ∈ s, (Matrix.scalar ι lam - (rootOfUnity L r.val) • A).det := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [Matrix.det_one]
    | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, map_mul, Matrix.det_mul, ih]
        congr 2
        simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        ext i j
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, Matrix.scalar_apply, Matrix.diagonal_apply, smul_eq_mul]
        by_cases hij : i = j <;> simp [hij]
  have hrhs_eval :
      Polynomial.aeval A (∑ k : Fin L, Polynomial.C (lam ^ (L - 1 - k.val)) * Polynomial.X ^ k.val) =
        ∑ k : Fin L, (lam ^ (L - 1 - k.val)) • A ^ k.val := by
    simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.algebraMap_eq_smul_one, smul_pow, one_pow, smul_mul_assoc, one_mul]
  rw [← hdet_prod, hscalar, hrhs_eval]

/-! ### Unitary DFT Matrix `F_M`, `V_0 ⊥ V_⊥` Block-Diagonalization, & Frobenius Preservation -/

private theorem dftMat_unitary_b21 (M : ℕ) [NeZero M] :
    dftMat M * (dftMat M).conjTranspose = 1 ∧ (dftMat M).conjTranspose * dftMat M = 1 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (NeZero.pos M)
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have hsq : ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) =
      (1 : ℂ) / (M : ℂ) := by
    rw [← Complex.ofReal_mul]
    have hr : (1 / Real.sqrt (M : ℝ)) * (1 / Real.sqrt (M : ℝ)) = 1 / (M : ℝ) := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (le_of_lt hMpos)]
    rw [hr, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
  refine ⟨?_, ?_⟩
  · ext r s
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply, dftMat, star_mul, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_conj]
    have hterm : ∀ n : ZMod M,
        ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) * (starRingEnd ℂ) (charMod M r n) *
            (charMod M s n * ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ)) =
          ((1 : ℂ) / (M : ℂ)) * charMod M (s - r) n := fun n => by
      have h1 : (starRingEnd ℂ) (charMod M r n) = charMod M (-r) n := by
        rw [← Complex.star_def, charMod_star_b21]
      rw [h1]
      calc
        ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) * charMod M (-r) n *
            (charMod M s n * ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ)) =
            (((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ)) *
              (charMod M (-r) n * charMod M s n) := by ring
        _ = ((1 : ℂ) / (M : ℂ)) * charMod M (s - r) n := by
            rw [hsq, charMod_mul_add_freq_b21]; congr 2; ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, charMod_sum_eq_b21]
    by_cases hrs : r = s
    · subst hrs; simp [sub_self, hMne]
    · have hne : s - r ≠ 0 := sub_ne_zero.2 (Ne.symm hrs)
      simp [hrs, hne]
  · ext n m
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply, dftMat, star_mul, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_conj]
    have hterm : ∀ r : ZMod M,
        charMod M r n * ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) *
            (((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) * (starRingEnd ℂ) (charMod M r m)) =
          ((1 : ℂ) / (M : ℂ)) * charMod M (n - m) r := fun r => by
      have h1 : (starRingEnd ℂ) (charMod M r m) = charMod M (-r) m := by
        rw [← Complex.star_def, charMod_star_b21]
      have hcomm1 : charMod M r n = charMod M n r := by unfold charMod; rw [show r * n = n * r by ring]
      have hcomm2 : charMod M (-r) m = charMod M (-m) r := by
        unfold charMod; rw [show -r * m = -m * r by ring]
      rw [h1, hcomm1, hcomm2]
      calc
        charMod M n r * ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) *
            (((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) * charMod M (-m) r) =
            (((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ)) *
              (charMod M n r * charMod M (-m) r) := by ring
        _ = ((1 : ℂ) / (M : ℂ)) * charMod M (n - m) r := by
            rw [hsq, charMod_mul_add_freq_b21]; congr 2; ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, charMod_sum_eq_b21]
    by_cases hnm : n = m
    · subst hnm; simp [sub_self, hMne]
    · have hne : n - m ≠ 0 := sub_ne_zero.2 hnm
      simp [hnm, hne]

private theorem dftMat_det_ne_zero_b21 (M : ℕ) [NeZero M] : (dftMat M).det ≠ 0 := by
  intro h0
  have h1 := congrArg Matrix.det (dftMat_unitary_b21 M).1
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
  exact zero_ne_one h1

private theorem frobNormSq_eq_trace_re_b21 {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    frobNormSq A = (Matrix.trace (A.conjTranspose * A)).re := by
  unfold frobNormSq
  rw [Matrix.trace, Complex.re_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.conjTranspose_apply, Complex.star_def]
  have h1 : (starRingEnd ℂ) (A i j) * A i j = ((‖A i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]
  rw [h1, Complex.ofReal_re]

private theorem frobNormSq_unitary_conj_b21 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U A : Matrix ι ι ℂ) (_hU1 : U * U.conjTranspose = 1) (hU2 : U.conjTranspose * U = 1) :
    frobNormSq (U * A * U.conjTranspose) = frobNormSq A := by
  rw [frobNormSq_eq_trace_re_b21, frobNormSq_eq_trace_re_b21]
  have hconj : (U * A * U.conjTranspose).conjTranspose * (U * A * U.conjTranspose) =
      U * (A.conjTranspose * A) * U.conjTranspose := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      U * (A.conjTranspose * U.conjTranspose) * (U * A * U.conjTranspose) =
          U * A.conjTranspose * (U.conjTranspose * U) * A * U.conjTranspose := by
            simp only [Matrix.mul_assoc]
      _ = U * (A.conjTranspose * A) * U.conjTranspose := by
            rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hconj, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul]

private theorem charmatrix_apply_b21 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (i j : ι) :
    Matrix.charmatrix A i j = (if i = j then Polynomial.X else 0) - Polynomial.C (A i j) := by
  simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply]

private noncomputable def blockDftMat_b21 (L M : ℕ) [NeZero M] :
    Matrix (Fin L × ZMod M) (Fin L × ZMod M) ℂ :=
  fun x y => if x.1 = y.1 then dftMat M x.2 y.2 else 0

private theorem blockDftMat_unitary_b21 (L M : ℕ) [NeZero M] :
    blockDftMat_b21 L M * (blockDftMat_b21 L M).conjTranspose = 1 ∧
    (blockDftMat_b21 L M).conjTranspose * blockDftMat_b21 L M = 1 := by
  have hu := dftMat_unitary_b21 M
  refine ⟨?_, ?_⟩
  · ext ⟨j, r⟩ ⟨k, s⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
    rw [Finset.sum_eq_single j]
    · simp only [Matrix.conjTranspose_apply, blockDftMat_b21, ↓reduceIte]
      by_cases hjk : j = k
      · subst hjk
        simp only [↓reduceIte]
        have h1 := congrFun (congrFun hu.1 r) s
        rw [Matrix.mul_apply, Matrix.one_apply] at h1
        simpa [Matrix.conjTranspose_apply, Prod.mk.injEq] using h1
      · have hne : (j, r) ≠ (k, s) := fun h => hjk (congrArg Prod.fst h)
        simp [Ne.symm hjk, hne]
    · intro u _ huj; simp [blockDftMat_b21, Ne.symm huj]
    · intro h; exact absurd (Finset.mem_univ j) h
  · ext ⟨j, n⟩ ⟨k, m⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
    rw [Finset.sum_eq_single j]
    · simp only [Matrix.conjTranspose_apply, blockDftMat_b21, ↓reduceIte]
      by_cases hjk : j = k
      · subst hjk
        simp only [↓reduceIte]
        have h1 := congrFun (congrFun hu.2 n) m
        rw [Matrix.mul_apply, Matrix.one_apply] at h1
        simpa [Matrix.conjTranspose_apply, Prod.mk.injEq] using h1
      · have hne : (j, n) ≠ (k, m) := fun h => hjk (congrArg Prod.fst h)
        simp [hjk, hne]
    · intro u _ huj
      simp only [Matrix.conjTranspose_apply, blockDftMat_b21, huj, ↓reduceIte, star_zero, zero_mul,
        Finset.sum_const_zero]
    · intro h; exact absurd (Finset.mem_univ j) h

private theorem blockDftMat_conj_apply_b21 {L M : ℕ} [NeZero M]
    (A : Matrix (Fin L × ZMod M) (Fin L × ZMod M) ℂ) (j k : Fin L) (r s : ZMod M) :
    (blockDftMat_b21 L M * A * (blockDftMat_b21 L M).conjTranspose) (j, r) (k, s) =
      ∑ m : ZMod M, (∑ n : ZMod M, dftMat M r n * A (j, n) (k, m)) * (dftMat M).conjTranspose m s := by
  have hL1 : ∀ u : Fin L, ∀ v : ZMod M,
      (blockDftMat_b21 L M * A) (j, r) (u, v) =
        ∑ n : ZMod M, dftMat M r n * A (j, n) (u, v) := fun u v => by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j]
    · simp [blockDftMat_b21]
    · intro w _ hwj; simp [blockDftMat_b21, Ne.symm hwj]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single k]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [hL1, Matrix.conjTranspose_apply, blockDftMat_b21]
    simp only [↓reduceIte, Matrix.conjTranspose_apply]
  · intro u _ huk
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [Matrix.conjTranspose_apply, blockDftMat_b21]
    simp [Ne.symm huk]
  · intro h; exact absurd (Finset.mem_univ k) h

private theorem blockDftMat_conj_Q_entry_b21 {p L M : ℕ} [NeZero L] [NeZero M]
    (c : ℤ) (φ : ℂ) (j k : Fin L) (r s : ZMod M) :
    (blockDftMat_b21 L M * markovOpQMat p L M c φ * (blockDftMat_b21 L M).conjTranspose) (j, r) (k, s) =
      if j.val = 0 then
        (if k.val = L - 1 then (geomWeight p L : ℂ) *
          (dftMat M * doublingPermMat M * (dftMat M).conjTranspose) r s else 0) +
        (φ / ((p : ℂ) + 1)) * (geomWeight p k.val : ℂ) *
          (dftMat M * oddBranchPermMat p M c * (dftMat M).conjTranspose) r s
      else
        if k.val = j.val - 1 then
          (dftMat M * doublingPermMat M * (dftMat M).conjTranspose) r s else 0 := by
  rw [blockDftMat_conj_apply_b21]
  simp only [markovOpQMat]
  by_cases hj : j.val = 0
  · simp only [hj, ↓reduceIte]
    simp_rw [mul_add, Finset.sum_add_distrib, add_mul, Finset.sum_add_distrib]
    congr 1
    · by_cases hk : k.val = L - 1
      · simp only [hk, ↓reduceIte]
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by ring
      · simp [hk]
    · rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
  · simp only [hj, ↓reduceIte]
    by_cases hk : k.val = j.val - 1
    · simp only [hk, ↓reduceIte]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Matrix.mul_apply]
    · simp [hk]

private theorem blockDftMat_conj_S_eq_scale_b21 {p L M : ℕ} [NeZero L] [NeZero M]
    (c : ℤ) (φ : ℂ) (j k : Fin L) (r s : ZMod M) :
    (blockDftMat_b21 L M * symmMarkovSMat p L M c φ * (blockDftMat_b21 L M).conjTranspose) (j, r) (k, s) =
      ((Real.sqrt (piFiber p L j) / Real.sqrt (piFiber p L k) : ℝ) : ℂ) *
        (blockDftMat_b21 L M * markovOpQMat p L M c φ * (blockDftMat_b21 L M).conjTranspose) (j, r) (k, s) := by
  rw [blockDftMat_conj_apply_b21, blockDftMat_conj_apply_b21, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  dsimp only [symmMarkovSMat]
  ring

private theorem doublyStoch_dft_block_b21 {M : ℕ} [NeZero M] (P : Matrix (ZMod M) (ZMod M) ℂ)
    (hrow : ∀ n : ZMod M, ∑ m : ZMod M, P n m = 1)
    (hcol : ∀ m : ZMod M, ∑ n : ZMod M, P n m = 1) :
    (dftMat M * P * (dftMat M).conjTranspose) 0 0 = 1 ∧
    (∀ r : ZMod M, r ≠ 0 → (dftMat M * P * (dftMat M).conjTranspose) 0 r = 0) ∧
    (∀ r : ZMod M, r ≠ 0 → (dftMat M * P * (dftMat M).conjTranspose) r 0 = 0) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (NeZero.pos M)
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have hsq : ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) =
      (1 : ℂ) / (M : ℂ) := by
    rw [← Complex.ofReal_mul]
    have hr : (1 / Real.sqrt (M : ℝ)) * (1 / Real.sqrt (M : ℝ)) = 1 / (M : ℝ) := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (le_of_lt hMpos)]
    rw [hr, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
  have hentry : ∀ r s : ZMod M,
      (dftMat M * P * (dftMat M).conjTranspose) r s =
        ((1 : ℂ) / (M : ℂ)) * ∑ n : ZMod M, ∑ m : ZMod M,
          star (charMod M r n) * P n m * charMod M s m := fun r s => by
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Matrix.conjTranspose_apply, dftMat, star_mul, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_conj]
    calc
      ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) * (starRingEnd ℂ) (charMod M r n) * P n m *
          (charMod M s m * ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ)) =
          (((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ)) *
            ((starRingEnd ℂ) (charMod M r n) * P n m * charMod M s m) := by ring
      _ = _ := by rw [hsq]
  refine ⟨?_, ?_, ?_⟩
  · rw [hentry]
    have h0 : ∀ n : ZMod M, charMod M 0 n = 1 := fun n => by simp [charMod]
    simp_rw [h0, star_one, one_mul, mul_one, hrow, Finset.sum_const, Finset.card_univ, ZMod.card M,
      nsmul_eq_mul, mul_one]
    field_simp [hMne]
  · intro r hr
    rw [hentry]
    have h0 : ∀ n : ZMod M, charMod M 0 n = 1 := fun n => by simp [charMod]
    simp_rw [h0, star_one, one_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ m : ZMod M, ∑ n : ZMod M, P n m * charMod M r m = charMod M r m := fun m => by
      rw [← Finset.sum_mul, hcol m, one_mul]
    simp_rw [hinner]
    rw [charMod_sum_eq_b21]
    simp [hr]
  · intro r hr
    rw [hentry]
    have h0 : ∀ m : ZMod M, charMod M 0 m = 1 := fun m => by simp [charMod]
    simp_rw [h0, mul_one]
    have hinner : ∀ n : ZMod M, ∑ m : ZMod M, star (charMod M r n) * P n m =
        charMod M (-r) n := fun n => by
      rw [← Finset.mul_sum, hrow n, mul_one, charMod_star_b21]
    simp_rw [hinner, charMod_sum_eq_b21]
    have hne : -r ≠ 0 := neg_ne_zero.2 hr
    simp [hne]

private theorem permMat_doublyStoch_b21 {p M : ℕ} [NeZero M] (hcop : Nat.Coprime M (2 * p)) (c : ℤ) :
    (∀ n : ZMod M, ∑ m : ZMod M, doublingPermMat M n m = 1) ∧
    (∀ m : ZMod M, ∑ n : ZMod M, doublingPermMat M n m = 1) ∧
    (∀ n : ZMod M, ∑ m : ZMod M, oddBranchPermMat p M c n m = 1) ∧
    (∀ m : ZMod M, ∑ n : ZMod M, oddBranchPermMat p M c n m = 1) := by
  have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop).1.symm
  have hcopp : Nat.Coprime p M := (Nat.coprime_mul_iff_right.1 hcop).2.symm
  have hu2 : IsUnit (2 : ZMod M) := by simpa using isUnit_natCast_of_coprime_b21 (a := 2) hcop2
  have hup : IsUnit (p : ZMod M) := isUnit_natCast_of_coprime_b21 hcopp
  have hpinv : IsUnit (p : ZMod M)⁻¹ := isUnit_inv_zmod_b21 hup
  have h2_mul : (2 : ZMod M) * ((hu2.unit⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := by simp
  have h2_inv : ((hu2.unit⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 : ZMod M) = 1 := by simp
  have hp_mul : (p : ZMod M)⁻¹ * (p : ZMod M) = 1 := ZMod.inv_mul_of_unit _ hup
  have hp_mul2 : (p : ZMod M) * (p : ZMod M)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hup
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n; unfold doublingPermMat; simp
  · intro m
    unfold doublingPermMat
    have huniq : ∀ n : ZMod M, m = 2 * n ↔ n = ((hu2.unit⁻¹ : (ZMod M)ˣ) : ZMod M) * m := fun n => by
      constructor
      · intro h; rw [h, ← mul_assoc, h2_inv, one_mul]
      · intro h; rw [h, ← mul_assoc, h2_mul, one_mul]
    simp_rw [huniq]; simp
  · intro n; unfold oddBranchPermMat; simp
  · intro m
    unfold oddBranchPermMat
    have huniq : ∀ n : ZMod M,
        m = (p : ZMod M)⁻¹ * (2 * n - (c : ZMod M)) ↔
          n = ((hu2.unit⁻¹ : (ZMod M)ˣ) : ZMod M) * ((p : ZMod M) * m + (c : ZMod M)) := fun n => by
      constructor
      · intro h
        have h1 : (p : ZMod M) * m = 2 * n - (c : ZMod M) := by
          rw [h, ← mul_assoc, hp_mul2, one_mul]
        have h2 : 2 * n = (p : ZMod M) * m + (c : ZMod M) := by linear_combination -h1
        calc
          n = (((hu2.unit⁻¹ : (ZMod M)ˣ) : ZMod M) * 2) * n := by rw [h2_inv, one_mul]
          _ = ((hu2.unit⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * n) := by ring
          _ = ((hu2.unit⁻¹ : (ZMod M)ˣ) : ZMod M) * ((p : ZMod M) * m + (c : ZMod M)) := by rw [h2]
      · intro h
        have h2 : 2 * n = (p : ZMod M) * m + (c : ZMod M) := by
          rw [h, ← mul_assoc, h2_mul, one_mul]
        rw [h2, add_sub_cancel_right, ← mul_assoc, hp_mul, one_mul]
    simp_rw [huniq]; simp

private theorem doublingPermMat_unitary_b21 {M : ℕ} [NeZero M] (hcop2 : Nat.Coprime 2 M) :
    (doublingPermMat M).conjTranspose * doublingPermMat M = 1 := by
  have hu2 : IsUnit (2 : ZMod M) := by simpa using isUnit_natCast_of_coprime_b21 (a := 2) hcop2
  have h2_inv : ((hu2.unit⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 : ZMod M) = 1 := by simp
  have h2_mul : (2 : ZMod M) * ((hu2.unit⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := by simp
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply]
  unfold doublingPermMat
  have huniq : ∀ n : ZMod M, a = 2 * n ↔ n = ((hu2.unit⁻¹ : (ZMod M)ˣ) : ZMod M) * a := fun n => by
    constructor
    · intro h; rw [h, ← mul_assoc, h2_inv, one_mul]
    · intro h; rw [h, ← mul_assoc, h2_mul, one_mul]
  simp_rw [huniq]
  rw [Finset.sum_eq_single (((hu2.unit⁻¹ : (ZMod M)ˣ) : ZMod M) * a)]
  · simp only [↓reduceIte, star_one, one_mul]
    have h2a : 2 * (((hu2.unit⁻¹ : (ZMod M)ˣ) : ZMod M) * a) = a := by
      rw [← mul_assoc, h2_mul, one_mul]
    rw [h2a]
    by_cases hab : a = b <;> simp [hab, eq_comm]
  · intro n _ hn; simp [hn]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem charpoly_V0_Vperp_split_1D_b21 {M : ℕ} [NeZero M]
    (A : Matrix (ZMod M) (ZMod M) ℂ) (α : ℂ)
    (h00 : (dftMat M * A * (dftMat M).conjTranspose) 0 0 = α)
    (_h0r : ∀ r : ZMod M, r ≠ 0 → (dftMat M * A * (dftMat M).conjTranspose) 0 r = 0)
    (hr0 : ∀ r : ZMod M, r ≠ 0 → (dftMat M * A * (dftMat M).conjTranspose) r 0 = 0) :
    A.charpoly = (Polynomial.X - Polynomial.C α) * (perpSubMat1D A).charpoly := by
  let B : Matrix (ZMod M) (ZMod M) ℂ := dftMat M * A * (dftMat M).conjTranspose
  have hsim : A.charpoly = B.charpoly := by
    have hmul : A * (dftMat M).conjTranspose = (dftMat M).conjTranspose * B := by
      dsimp only [B]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (dftMat_unitary_b21 M).2, Matrix.one_mul]
    have hdet : ((dftMat M).conjTranspose).det ≠ 0 := by
      intro h0
      have h1 := congrArg Matrix.det (dftMat_unitary_b21 M).1
      rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
      exact zero_ne_one h1
    exact Matrix.charpoly_eq_of_mul_eq_mul hdet hmul
  rw [hsim]
  unfold Matrix.charpoly
  have htri := Matrix.twoBlockTriangular_det (Matrix.charmatrix B) (fun r : ZMod M => r = 0)
    (fun i hi j hj => by
      subst hj
      rw [charmatrix_apply_b21]
      simp only [hi, ↓reduceIte, zero_sub]
      dsimp only [B]
      rw [hr0 i hi, map_zero, neg_zero])
  rw [htri]
  congr 1
  · trans (B.charmatrix 0 0)
    · convert Matrix.det_unique (B.charmatrix.toSquareBlockProp fun r : ZMod M => r = 0); rfl
    · rw [charmatrix_apply_b21]
      simp only [↓reduceIte]
      dsimp only [B]
      rw [h00]
  · refine congrArg Matrix.det (Matrix.ext fun ⟨r, hr⟩ ⟨s, hs⟩ => ?_)
    change B.charmatrix r s = (perpSubMat1D A).charmatrix ⟨r, hr⟩ ⟨s, hs⟩
    rw [charmatrix_apply_b21, charmatrix_apply_b21]
    have hiff : r = s ↔ (⟨r, hr⟩ : {x : ZMod M // x ≠ 0}) = ⟨s, hs⟩ := by simp [Subtype.ext_iff]
    simp only [hiff]
    rfl

/-! ### §1 Proof Engine: `4`-Line Non-Commutative Charpoly Factorization (`Q → C` & `U₂`) -/

private theorem charpoly_Q_factorization_core_b21 {p L M : ℕ} [NeZero L] [NeZero M]
    (hp : 1 ≤ p) (hL : 2 ≤ L) (c : ℤ) (φ : ℂ) :
    let q : ℂ := (p : ℂ) / ((p : ℂ) + 1)
    (markovOpQMat p L M c φ).charpoly =
      (q • transferOpCMat p M c φ).charpoly *
        ∏ r ∈ (Finset.univ : Finset (Fin L)).erase ⟨0, NeZero.pos L⟩,
          ((q * rootOfUnity L r.val) • doublingPermMat M).charpoly := by
  dsimp only
  set q : ℂ := (p : ℂ) / ((p : ℂ) + 1)
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hp1_ne : (p : ℂ) + 1 ≠ 0 := by
    have : (0 : ℝ) < (p : ℝ) + 1 := by positivity
    exact_mod_cast ne_of_gt this
  have hq_ne : q ≠ 0 := div_ne_zero hp_ne hp1_ne
  have hgw_cast : ∀ k : ℕ, (geomWeight p k : ℂ) = q ^ k := fun k => by
    unfold geomWeight
    simp only [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_add,
      Complex.ofReal_one, q]
  -- Step 1: Conjugate Q by D = diag(q^{x.1}) to get companion block matrix Q̃(ψ)!
  let Qtilde : ℂ → Matrix (Fin L × ZMod M) (Fin L × ZMod M) ℂ := fun ψ x y =>
    if x.1.val = 0 then
      (if y.1.val = L - 1 then q * doublingPermMat M x.2 y.2 else 0) +
        (ψ / ((p : ℂ) + 1)) * oddBranchPermMat p M c x.2 y.2
    else
      if y.1.val = x.1.val - 1 then q * doublingPermMat M x.2 y.2 else 0
  have hQ_sim_Qtilde : ∀ ψ : ℂ, (markovOpQMat p L M c ψ).charpoly = (Qtilde ψ).charpoly := by
    intro ψ
    let D : Matrix (Fin L × ZMod M) (Fin L × ZMod M) ℂ :=
      Matrix.diagonal fun x => q ^ x.1.val
    have hD_det : D.det ≠ 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun x _ => pow_ne_zero _ hq_ne
    have hmul : Qtilde ψ * D = D * markovOpQMat p L M c ψ := by
      ext ⟨j, n⟩ ⟨k, m⟩
      dsimp only [D]
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      dsimp only [Qtilde, markovOpQMat]
      simp only [hgw_cast]
      by_cases hj : j.val = 0
      · simp only [hj, ↓reduceIte, pow_zero, one_mul]
        by_cases hk : k.val = L - 1
        · simp only [hk, ↓reduceIte]
          have hL1 : L = (L - 1) + 1 := by omega
          have hpow : q ^ L = q * q ^ (L - 1) := by
            conv_lhs => rw [hL1]
            rw [pow_succ]; ring
          rw [hpow]; ring
        · simp only [hk, ↓reduceIte, zero_add]; ring
      · simp only [hj, ↓reduceIte]
        by_cases hk : k.val = j.val - 1
        · simp only [hk, ↓reduceIte]
          have hj1 : j.val = (j.val - 1) + 1 := by omega
          have hpow : q ^ j.val = q * q ^ (j.val - 1) := by
            conv_lhs => rw [hj1]
            rw [pow_succ]; ring
          rw [hpow]; ring
        · simp only [hk, ↓reduceIte, zero_mul, mul_zero]
    exact (Matrix.charpoly_eq_of_mul_eq_mul hD_det hmul).symm
  -- Step 2: Unimodular (det = 1) left/right block operations E_L, E_R making E_L (X I - Q̃(ψ)) E_R
  --         block lower-triangular with top-left block X I - q C(ψ) and bottom-right block INDEPENDENT of ψ!
  let EL : Matrix (Fin L × ZMod M) (Fin L × ZMod M) (Polynomial ℂ) :=
    fun x y => if x.2 = y.2 ∧ (x.1 = y.1 ∨ x.1.val = 0) then 1 else 0
  let ER : Matrix (Fin L × ZMod M) (Fin L × ZMod M) (Polynomial ℂ) :=
    fun x y => if x.2 = y.2 then (if x.1 = y.1 then 1 else if x.1.val = 0 then -1 else 0) else 0
  have hEL_det : EL.det = 1 := by
    have hbt : Matrix.BlockTriangular EL Prod.fst := by
      intro x y hlt
      have hne : x.1 ≠ y.1 := ne_of_gt hlt
      have hx0 : x.1.val ≠ 0 := by
        have : y.1.val < x.1.val := hlt
        omega
      have hx0' : x.1 ≠ 0 := fun h => hx0 (by simp [h])
      simp [EL, hne, hx0']
    rw [hbt.det_fintype]
    refine Finset.prod_eq_one fun j _ => ?_
    have hdiag : EL.toSquareBlock Prod.fst j = 1 := by
      refine Matrix.ext fun ⟨⟨j1, n1⟩, hj1⟩ ⟨⟨j2, n2⟩, hj2⟩ => ?_
      have h1 : j1 = j := hj1
      have h2 : j2 = j := hj2
      change EL (j1, n1) (j2, n2) =
        (1 : Matrix {x : Fin L × ZMod M // x.1 = j} {x : Fin L × ZMod M // x.1 = j} (Polynomial ℂ))
          ⟨(j1, n1), hj1⟩ ⟨(j2, n2), hj2⟩
      simp only [Matrix.one_apply, EL, h1, h2, true_or, and_true]
      by_cases hn : n1 = n2
      · subst hn; simp
      · simp [hn]
    rw [hdiag, Matrix.det_one]
  have hER_det : ER.det = 1 := by
    have hbt : Matrix.BlockTriangular ER Prod.fst := by
      intro x y hlt
      have hne : x.1 ≠ y.1 := ne_of_gt hlt
      have hx0 : x.1.val ≠ 0 := by
        have : y.1.val < x.1.val := hlt
        omega
      have hx0' : x.1 ≠ 0 := fun h => hx0 (by simp [h])
      simp [ER, hne, hx0']
    rw [hbt.det_fintype]
    refine Finset.prod_eq_one fun j _ => ?_
    have hdiag : ER.toSquareBlock Prod.fst j = 1 := by
      refine Matrix.ext fun ⟨⟨j1, n1⟩, hj1⟩ ⟨⟨j2, n2⟩, hj2⟩ => ?_
      have h1 : j1 = j := hj1
      have h2 : j2 = j := hj2
      change ER (j1, n1) (j2, n2) =
        (1 : Matrix {x : Fin L × ZMod M // x.1 = j} {x : Fin L × ZMod M // x.1 = j} (Polynomial ℂ))
          ⟨(j1, n1), hj1⟩ ⟨(j2, n2), hj2⟩
      simp only [Matrix.one_apply, ER, h1, h2, ↓reduceIte]
      by_cases hn : n1 = n2
      · subst hn; simp
      · simp [hn]
    rw [hdiag, Matrix.det_one]
  let redMat : ℂ → Matrix (Fin L × ZMod M) (Fin L × ZMod M) (Polynomial ℂ) :=
    fun ψ => EL * Matrix.charmatrix (Qtilde ψ) * ER
  -- Compute entries of EL * charmatrix (Qtilde ψ) first!
  have hEL_mul : ∀ (ψ : ℂ) (j k : Fin L) (n m : ZMod M),
      (EL * Matrix.charmatrix (Qtilde ψ)) (j, n) (k, m) =
        if j.val = 0 then
          Matrix.charmatrix (q • transferOpCMat p M c ψ) n m
        else
          Matrix.charmatrix (Qtilde ψ) (j, n) (k, m) := by
    intro ψ j k n m
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hinner : ∀ (u : Fin L),
        ∑ v : ZMod M, EL (j, n) (u, v) * Matrix.charmatrix (Qtilde ψ) (u, v) (k, m) =
          (if j = u ∨ j.val = 0 then 1 else 0) * Matrix.charmatrix (Qtilde ψ) (u, n) (k, m) := by
      intro u
      rw [Finset.sum_eq_single n]
      · simp [EL]
      · intro v _ hvn; simp [EL, Ne.symm hvn]
      · intro h; exact absurd (Finset.mem_univ n) h
    simp_rw [hinner]
    by_cases hj : j.val = 0
    · simp only [hj, or_true, ↓reduceIte, one_mul]
      -- Sum over ALL u : Fin L of charmatrix (Qtilde ψ) (u, n) (k, m)!
      -- The diagonal X appears at u = k; -q*U₂ appears at u = (k + 1) mod L; -(ψ/(p+1))*U_odd appears at u = 0!
      have hterm : ∀ u : Fin L,
          Matrix.charmatrix (Qtilde ψ) (u, n) (k, m) =
            (if u = k ∧ n = m then Polynomial.X else 0) -
            Polynomial.C (Qtilde ψ (u, n) (k, m)) := fun u => by
        simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
          RingHom.mapMatrix_apply, Matrix.map_apply, Prod.mk.injEq]
      simp_rw [hterm, Finset.sum_sub_distrib, ← map_sum]
      have hX : ∑ u : Fin L, (if u = k ∧ n = m then (Polynomial.X : Polynomial ℂ) else 0) =
          if n = m then Polynomial.X else 0 := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro u _ huk; simp [huk]
        · intro h; exact absurd (Finset.mem_univ k) h
      have hQsum : ∑ u : Fin L, Qtilde ψ (u, n) (k, m) =
          (q • transferOpCMat p M c ψ) n m := by
        let j0 : Fin L := ⟨0, NeZero.pos L⟩
        let uNext : Fin L :=
          if hkl : k.val = L - 1 then j0 else ⟨k.val + 1, by have := k.isLt; omega⟩
        have hsplit : ∑ u : Fin L, Qtilde ψ (u, n) (k, m) =
            (∑ u : Fin L, if u = uNext then q * doublingPermMat M n m else 0) +
            (∑ u : Fin L, if u = j0 then (ψ / ((p : ℂ) + 1)) * oddBranchPermMat p M c n m else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          dsimp only [Qtilde, uNext, j0]
          by_cases hu0 : u.val = 0
          · have hueq : u = ⟨0, NeZero.pos L⟩ := Fin.ext hu0
            simp only [hueq, ↓reduceIte]
            by_cases hk : k.val = L - 1
            · simp [hk]
            · have hne : (⟨0, NeZero.pos L⟩ : Fin L) ≠ ⟨k.val + 1, by have := k.isLt; omega⟩ := by
                intro h; have := congrArg Fin.val h; dsimp only at this; omega
              simp [hk]
          · have hune : u ≠ ⟨0, NeZero.pos L⟩ := fun h => hu0 (congrArg Fin.val h)
            have hune0 : u ≠ 0 := fun h => hu0 (by simp [h])
            simp only [hu0, hune, ↓reduceIte, add_zero]
            by_cases hk : k.val = L - 1
            · have hk_ne : L - 1 ≠ u.val - 1 := by have := u.isLt; omega
              simp [hk, hune0, hk_ne]
            · have hiff : k.val = u.val - 1 ↔ u = ⟨k.val + 1, by have := k.isLt; omega⟩ := by
                constructor
                · intro h; exact Fin.ext (by dsimp only; omega)
                · intro h; have := congrArg Fin.val h; dsimp only at this; omega
              simp [hk, hiff]
        rw [hsplit]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, transferOpCMat, Matrix.smul_apply,
          Matrix.add_apply, smul_eq_mul]
        have hcoef : q * (ψ / (p : ℂ)) = ψ / ((p : ℂ) + 1) := by
          dsimp only [q]; field_simp [hp_ne, hp1_ne]
        rw [mul_add, ← mul_assoc, hcoef]
      rw [hX, hQsum]
      simp [Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal_apply, RingHom.mapMatrix_apply]
    · simp only [hj, or_false, ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp
      · intro u _ huj; simp [Ne.symm huj]
      · intro h; exact absurd (Finset.mem_univ j) h
  -- Now multiply on the right by ER!
  have hred_entry : ∀ (ψ : ℂ) (j k : Fin L) (n m : ZMod M),
      redMat ψ (j, n) (k, m) =
        if k.val = 0 then
          (EL * Matrix.charmatrix (Qtilde ψ)) (j, n) (k, m)
        else
          (EL * Matrix.charmatrix (Qtilde ψ)) (j, n) (k, m) -
            (EL * Matrix.charmatrix (Qtilde ψ)) (j, n) (⟨0, NeZero.pos L⟩, m) := by
    intro ψ j k n m
    dsimp only [redMat]
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hinner : ∀ (u : Fin L),
        ∑ v : ZMod M, (EL * Matrix.charmatrix (Qtilde ψ)) (j, n) (u, v) * ER (u, v) (k, m) =
          (EL * Matrix.charmatrix (Qtilde ψ)) (j, n) (u, m) *
            (if u = k then 1 else if u.val = 0 then -1 else 0) := by
      intro u
      rw [Finset.sum_eq_single m]
      · simp [ER]
      · intro v _ hvm; simp [ER, hvm]
      · intro h; exact absurd (Finset.mem_univ m) h
    simp_rw [hinner]
    by_cases hk : k.val = 0
    · simp only [hk, ↓reduceIte]
      rw [Finset.sum_eq_single k]
      · simp
      · intro u _ huk
        have hu0 : u.val ≠ 0 := fun h => huk (Fin.ext (by omega))
        simp [huk, hu0]
      · intro h; exact absurd (Finset.mem_univ k) h
    · simp only [hk, ↓reduceIte]
      let j0 : Fin L := ⟨0, NeZero.pos L⟩
      have hkne : k ≠ j0 := fun h => hk (congrArg Fin.val h)
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      rw [← Finset.add_sum_erase (Finset.univ.erase k) _
        (Finset.mem_erase.2 ⟨Ne.symm hkne, Finset.mem_univ j0⟩)]
      have hrest : ∑ u ∈ (Finset.univ.erase k).erase j0,
          (EL * Matrix.charmatrix (Qtilde ψ)) (j, n) (u, m) *
            (if u = k then 1 else if u.val = 0 then -1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        have h1 : u ≠ j0 := (Finset.mem_erase.1 hu).1
        have h2 : u ≠ k := (Finset.mem_erase.1 (Finset.mem_erase.1 hu).2).1
        have hu0 : u.val ≠ 0 := fun h => h1 (Fin.ext h)
        simp [h2, hu0]
      rw [hrest, add_zero]
      have hj0_val : j0.val = 0 := rfl
      simp only [↓reduceIte, mul_one, Ne.symm hkne, hj0_val, mul_neg]
      rw [← sub_eq_add_neg]
  -- Extract the exact block factorization for EVERY ψ : ℂ!
  have hblock_det : ∀ ψ : ℂ,
      (Qtilde ψ).charpoly =
        (q • transferOpCMat p M c ψ).charpoly *
          (Matrix.toSquareBlockProp (redMat 0) (fun x : Fin L × ZMod M => x.1.val ≠ 0)).det := by
    intro ψ
    have hdet_eq : (Qtilde ψ).charpoly = (redMat ψ).det := by
      unfold Matrix.charpoly
      dsimp only [redMat]
      rw [Matrix.det_mul, Matrix.det_mul, hEL_det, hER_det, one_mul, mul_one]
    rw [hdet_eq]
    have htri := Matrix.twoBlockTriangular_det (redMat ψ) (fun x : Fin L × ZMod M => x.1.val ≠ 0)
      (fun ⟨j, n⟩ hj ⟨k, m⟩ hk => by
        have hj0 : j.val = 0 := by push Not at hj; exact hj
        rw [hred_entry, hEL_mul, hEL_mul]
        simp [hj0, hk])
    rw [htri, mul_comm]
    congr 1
    · let e0 : ZMod M ≃ {x : Fin L × ZMod M // ¬ x.1.val ≠ 0} :=
        ⟨fun n => ⟨(⟨0, NeZero.pos L⟩, n), by simp⟩,
         fun x => x.val.2,
         fun _ => rfl,
         fun ⟨⟨j, n⟩, hj⟩ => Subtype.ext (Prod.ext (Fin.ext (by push Not at hj; exact hj.symm)) rfl)⟩
      rw [← Matrix.det_reindex_self e0.symm]
      unfold Matrix.charpoly
      refine congrArg Matrix.det (Matrix.ext fun n m => ?_)
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.toSquareBlockProp,
        Matrix.toBlock_apply, Equiv.symm_symm, e0, Equiv.coe_fn_mk]
      rw [hred_entry, hEL_mul]
      simp
    · refine congrArg Matrix.det (Matrix.ext fun ⟨⟨j, n⟩, hj⟩ ⟨⟨k, m⟩, hk⟩ => ?_)
      simp only [Matrix.toSquareBlockProp, Matrix.toBlock_apply]
      rw [hred_entry ψ, hred_entry 0, hEL_mul ψ, hEL_mul ψ, hEL_mul 0, hEL_mul 0]
      simp only [hj, hk, ↓reduceIte]
      have hsame : ∀ (u : Fin L) (v : ZMod M),
          Matrix.charmatrix (Qtilde ψ) (j, n) (u, v) = Matrix.charmatrix (Qtilde 0) (j, n) (u, v) := by
        intro u v
        rw [charmatrix_apply_b21, charmatrix_apply_b21]
        have hQeq : Qtilde ψ (j, n) (u, v) = Qtilde 0 (j, n) (u, v) := by
          dsimp only [Qtilde]
          simp only [hj, ↓reduceIte]
        rw [hQeq]
      rw [hsame, hsame]
  -- Step 3: Diagonalize Qtilde 0 by the L × L block-DFT matrix F_L ⊗ I_M!
  have hQ0_diag :
      (Qtilde 0).charpoly =
        ∏ r : Fin L, ((q * rootOfUnity L r.val) • doublingPermMat M).charpoly := by
    let FL : Matrix (Fin L × ZMod M) (Fin L × ZMod M) ℂ :=
      fun x y => if x.2 = y.2 then rootOfUnity L (x.1.val * y.1.val) else 0
    let FLinv : Matrix (Fin L × ZMod M) (Fin L × ZMod M) ℂ :=
      fun x y => if x.2 = y.2 then
        ((1 : ℂ) / (L : ℂ)) * rootOfUnity L (x.1.val * ((L - y.1.val) % L)) else 0
    have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
    have hFL_inv : FL * FLinv = 1 := by
      ext ⟨r, n⟩ ⟨s, m⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
      have hinner : ∀ j : Fin L,
          ∑ v : ZMod M, FL (r, n) (j, v) * FLinv (j, v) (s, m) =
            if n = m then
              ((1 : ℂ) / (L : ℂ)) * rootOfUnity L (((r.val + L - s.val) % L) * j.val)
            else 0 := by
        intro j
        rw [Finset.sum_eq_single n]
        · simp only [FL, FLinv, ↓reduceIte]
          by_cases hnm : n = m
          · subst hnm
            simp only [↓reduceIte]
            have h1 : rootOfUnity L (r.val * j.val) *
                (((1 : ℂ) / (L : ℂ)) * rootOfUnity L (j.val * ((L - s.val) % L))) =
                ((1 : ℂ) / (L : ℂ)) * rootOfUnity L (r.val * j.val + j.val * ((L - s.val) % L)) := by
              rw [← rootOfUnity_mul_b21]; ring
            rw [h1]
            congr 1
            apply rootOfUnity_eq_of_mod_b21 (by omega)
            have hs_lt := s.isLt
            have h1' : (r.val * j.val + j.val * ((L - s.val) % L)) % L =
                ((r.val + L - s.val) * j.val) % L := by
              rw [Nat.add_mod, Nat.mul_mod j.val, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
              congr 1
              have : r.val + (L - s.val) = r.val + L - s.val := by omega
              rw [← this]; ring
            rw [h1']
            symm
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          · simp [hnm]
        · intro v _ hvn; simp [FL, Ne.symm hvn]
        · intro h; exact absurd (Finset.mem_univ n) h
      simp_rw [hinner]
      by_cases hnm : n = m
      · subst hnm
        simp only [↓reduceIte, ← Finset.mul_sum]
        let diff : Fin L := ⟨(r.val + L - s.val) % L, Nat.mod_lt _ (NeZero.pos L)⟩
        have hsum := rootOfUnity_sum_b21 diff
        dsimp only [diff] at hsum
        rw [hsum]
        by_cases hrs : r = s
        · subst hrs
          have hmod0 : (r.val + L - r.val) % L = 0 := by
            have : r.val + L - r.val = L := by omega
            rw [this, Nat.mod_self]
          simp [hLne]
        · have hne0 : (r.val + L - s.val) % L ≠ 0 := by
            have hr_lt := r.isLt; have hs_lt := s.isLt
            have hvne : r.val ≠ s.val := fun h => hrs (Fin.ext h)
            by_cases hlt : s.val < r.val
            · have : r.val + L - s.val = (r.val - s.val) + L := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
            · rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hne_pair : (r, n) ≠ (s, n) := fun h => hrs (congrArg Prod.fst h)
          simp [hne0, hne_pair]
      · have hne_pair : (r, n) ≠ (s, m) := fun h => hnm (congrArg Prod.snd h)
        simp [hnm, hne_pair]
    have hFL_det : FL.det ≠ 0 := by
      intro h0
      have h1 := congrArg Matrix.det hFL_inv
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
      exact zero_ne_one h1
    let Dblock : Matrix (Fin L × ZMod M) (Fin L × ZMod M) ℂ :=
      fun x y => if x.1 = y.1 then
        ((q * rootOfUnity L x.1.val) • doublingPermMat M) x.2 y.2 else 0
    have hconj : Dblock * FL = FL * Qtilde 0 := by
      ext ⟨r, n⟩ ⟨k, m⟩
      rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
      -- LHS: only u = r and v = m survive!
      have hlhs_eq :
          ∑ u : Fin L, ∑ v : ZMod M, Dblock (r, n) (u, v) * FL (u, v) (k, m) =
            q * rootOfUnity L (r.val * (k.val + 1)) * doublingPermMat M n m := by
        rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single m]
          · simp only [Dblock, FL, ↓reduceIte, Matrix.smul_apply, smul_eq_mul]
            calc
              q * rootOfUnity L r.val * doublingPermMat M n m * rootOfUnity L (r.val * k.val) =
                  q * (rootOfUnity L r.val * rootOfUnity L (r.val * k.val)) *
                    doublingPermMat M n m := by ring
              _ = q * rootOfUnity L (r.val * (k.val + 1)) * doublingPermMat M n m := by
                  rw [rootOfUnity_mul_b21, show r.val + r.val * k.val = r.val * (k.val + 1) by ring]
          · intro v _ hvm; simp [FL, hvm]
          · intro h; exact absurd (Finset.mem_univ m) h
        · intro u _ hur; simp [Dblock, Ne.symm hur]
        · intro h; exact absurd (Finset.mem_univ r) h
      -- RHS: only v = n and u = (k + 1) mod L survive!
      have hrhs_eq :
          ∑ u : Fin L, ∑ v : ZMod M, FL (r, n) (u, v) * Qtilde 0 (u, v) (k, m) =
            q * rootOfUnity L (r.val * (k.val + 1)) * doublingPermMat M n m := by
        have hinner : ∀ u : Fin L,
            ∑ v : ZMod M, FL (r, n) (u, v) * Qtilde 0 (u, v) (k, m) =
              rootOfUnity L (r.val * u.val) * Qtilde 0 (u, n) (k, m) := fun u => by
          rw [Finset.sum_eq_single n]
          · simp [FL]
          · intro v _ hvn; simp [FL, Ne.symm hvn]
          · intro h; exact absurd (Finset.mem_univ n) h
        simp_rw [hinner]
        let uNext : Fin L :=
          if hk : k.val = L - 1 then ⟨0, NeZero.pos L⟩ else ⟨k.val + 1, by have := k.isLt; omega⟩
        rw [Finset.sum_eq_single uNext]
        · by_cases hk : k.val = L - 1
          · have hu : uNext = ⟨0, NeZero.pos L⟩ := by simp [uNext, hk]
            rw [hu]
            simp only [Qtilde, hk, ↓reduceIte, zero_div, zero_mul, add_zero]
            have hmod : rootOfUnity L (r.val * 0) = rootOfUnity L (r.val * (k.val + 1)) := by
              apply rootOfUnity_eq_of_mod_b21 (by omega)
              have hk1 : k.val + 1 = L := by omega
              rw [hk1, mul_zero, Nat.zero_mod, Nat.mul_mod_left]
            rw [hmod, hk]; ring
          · have hu : uNext = ⟨k.val + 1, by have := k.isLt; omega⟩ := by simp [uNext, hk]
            rw [hu]
            have hu_ne : (k.val + 1 : ℕ) ≠ 0 := by omega
            simp only [Qtilde, hu_ne, ↓reduceIte, Nat.add_sub_cancel]; ring
        · intro u _ hun
          dsimp only [Qtilde]
          by_cases hu0 : u.val = 0
          · simp only [hu0, ↓reduceIte, zero_div, zero_mul, add_zero]
            have hk_ne : k.val ≠ L - 1 := by
              intro hk
              have : u = uNext := Fin.ext (by simp [uNext, hk, hu0])
              exact hun this
            simp [hk_ne]
          · simp only [hu0, ↓reduceIte]
            have hk_ne : k.val ≠ u.val - 1 := by
              intro hku
              have hkL : k.val ≠ L - 1 := by have := u.isLt; omega
              have : u = uNext := Fin.ext (by simp [uNext, hkL]; omega)
              exact hun this
            simp [hk_ne]
        · intro h; exact absurd (Finset.mem_univ uNext) h
      rw [hlhs_eq, hrhs_eq]
    rw [← Matrix.charpoly_eq_of_mul_eq_mul hFL_det hconj]
    unfold Matrix.charpoly
    have hbt : Matrix.BlockTriangular (Matrix.charmatrix Dblock) Prod.fst := by
      intro x y hlt
      have hne : x.1 ≠ y.1 := ne_of_gt hlt
      have hne_p : x ≠ y := fun h => hne (congrArg Prod.fst h)
      rw [charmatrix_apply_b21]
      simp [Dblock, hne, hne_p]
    rw [hbt.det_fintype]
    refine Finset.prod_congr rfl fun r _ => ?_
    let er : ZMod M ≃ {x : Fin L × ZMod M // x.1 = r} :=
      ⟨fun n => ⟨(r, n), rfl⟩, fun x => x.val.2, fun _ => rfl,
       fun ⟨⟨j, n⟩, hj⟩ => Subtype.ext (Prod.ext hj.symm rfl)⟩
    rw [← Matrix.det_reindex_self er.symm]
    refine congrArg Matrix.det (Matrix.ext fun n m => ?_)
    change Dblock.charmatrix (r, n) (r, m) =
      ((q * rootOfUnity L r.val) • doublingPermMat M).charmatrix n m
    rw [charmatrix_apply_b21, charmatrix_apply_b21]
    simp only [Dblock, ↓reduceIte, Prod.mk.injEq, true_and]
  -- Step 4: Cancel (q • U₂).charpoly ≠ 0 to identify the T_{L - 1} determinant, and plug into ψ = φ!
  have hT_eq :
      (Matrix.toSquareBlockProp (redMat 0) (fun x : Fin L × ZMod M => x.1.val ≠ 0)).det =
        ∏ r ∈ (Finset.univ : Finset (Fin L)).erase ⟨0, NeZero.pos L⟩,
          ((q * rootOfUnity L r.val) • doublingPermMat M).charpoly := by
    have h0_eq : transferOpCMat p M c 0 = doublingPermMat M := by
      unfold transferOpCMat; simp
    have h1 := hblock_det 0
    rw [h0_eq, hQ0_diag] at h1
    let r0 : Fin L := ⟨0, NeZero.pos L⟩
    have hsplit :
        ∏ r : Fin L, ((q * rootOfUnity L r.val) • doublingPermMat M).charpoly =
          (q • doublingPermMat M).charpoly *
            ∏ r ∈ (Finset.univ : Finset (Fin L)).erase r0,
              ((q * rootOfUnity L r.val) • doublingPermMat M).charpoly := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r0)]
      simp [r0, rootOfUnity_zero_b21]
    rw [hsplit] at h1
    exact mul_left_cancel₀ (Matrix.charpoly_monic _).ne_zero h1.symm
  rw [hQ_sim_Qtilde φ, hblock_det φ, hT_eq]

private theorem charpoly_fiberQ_exact_b21 {p L : ℕ} [NeZero L] (hp : 1 ≤ p) (hL : 2 ≤ L) (φ : ℂ) :
    let q : ℂ := (p : ℂ) / ((p : ℂ) + 1)
    (fiberQMat p L φ).charpoly =
      (Polynomial.X - Polynomial.C (((p : ℂ) + φ) / ((p : ℂ) + 1))) *
        ∏ r ∈ (Finset.univ : Finset (Fin L)).erase ⟨0, NeZero.pos L⟩,
          (Polynomial.X - Polynomial.C (q * rootOfUnity L r.val)) := by
  dsimp only
  set q : ℂ := (p : ℂ) / ((p : ℂ) + 1)
  have h1 := charpoly_Q_factorization_core_b21 (p := p) (L := L) (M := 1) hp hL 0 φ
  dsimp only at h1
  let e1 : Fin L ≃ Fin L × ZMod 1 :=
    ⟨fun j => (j, 0), fun x => x.1, fun _ => rfl, fun ⟨j, n⟩ => Prod.ext rfl (Subsingleton.elim 0 n)⟩
  have hQ_eq : fiberQMat p L φ = Matrix.reindex e1.symm e1.symm (markovOpQMat p L 1 0 φ) := by
    ext j k
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, e1, fiberQMat, markovOpQMat,
      doublingPermMat, oddBranchPermMat, Subsingleton.elim _ (0 : ZMod 1)]
  rw [hQ_eq, Matrix.charpoly_reindex, h1]
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hp1_ne : (p : ℂ) + 1 ≠ 0 := by
    have : (0 : ℝ) < (p : ℝ) + 1 := by positivity
    exact_mod_cast ne_of_gt this
  congr 1
  · unfold Matrix.charpoly
    rw [Matrix.det_unique]
    simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      ↓reduceIte, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, transferOpCMat,
      Matrix.add_apply, doublingPermMat, oddBranchPermMat, smul_eq_mul,
      Subsingleton.elim _ (0 : ZMod 1)]
    congr 2
    field_simp [hp_ne, hp1_ne]
  · refine Finset.prod_congr rfl fun r _ => ?_
    unfold Matrix.charpoly
    rw [Matrix.det_unique]
    simp [Matrix.charmatrix, Matrix.scalar_apply, RingHom.mapMatrix_apply,
      doublingPermMat, Subsingleton.elim _ (0 : ZMod 1), q]

private theorem charpoly_Q_V0_Vperp_split_b21 {p L M : ℕ} [NeZero L] [NeZero M]
    (hcop : Nat.Coprime M (2 * p)) (c : ℤ) (φ : ℂ) :
    (markovOpQMat p L M c φ).charpoly =
      (fiberQMat p L φ).charpoly * (perpSubMat (markovOpQMat p L M c φ)).charpoly := by
  let FL := blockDftMat_b21 L M
  have hFL_u := blockDftMat_unitary_b21 L M
  let B : Matrix (Fin L × ZMod M) (Fin L × ZMod M) ℂ :=
    FL * markovOpQMat p L M c φ * FL.conjTranspose
  have hsim : (markovOpQMat p L M c φ).charpoly = B.charpoly := by
    have hmul : markovOpQMat p L M c φ * FL.conjTranspose = FL.conjTranspose * B := by
      dsimp only [B]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hFL_u.2, Matrix.one_mul]
    have hdet : FL.conjTranspose.det ≠ 0 := by
      intro h0
      have h1 := congrArg Matrix.det hFL_u.1
      rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
      exact zero_ne_one h1
    exact Matrix.charpoly_eq_of_mul_eq_mul hdet hmul
  have hB_entry : ∀ (j k : Fin L) (r s : ZMod M),
      B (j, r) (k, s) =
        if j.val = 0 then
          (if k.val = L - 1 then (geomWeight p L : ℂ) *
            (dftMat M * doublingPermMat M * (dftMat M).conjTranspose) r s else 0) +
          (φ / ((p : ℂ) + 1)) * (geomWeight p k.val : ℂ) *
            (dftMat M * oddBranchPermMat p M c * (dftMat M).conjTranspose) r s
        else
          if k.val = j.val - 1 then
            (dftMat M * doublingPermMat M * (dftMat M).conjTranspose) r s else 0 :=
    blockDftMat_conj_Q_entry_b21 c φ
  have hds := permMat_doublyStoch_b21 hcop c
  have hU2_blk := doublyStoch_dft_block_b21 (doublingPermMat M) hds.1 hds.2.1
  have hUodd_blk := doublyStoch_dft_block_b21 (oddBranchPermMat p M c) hds.2.2.1 hds.2.2.2
  rw [hsim]
  unfold Matrix.charpoly
  have htri := Matrix.twoBlockTriangular_det (Matrix.charmatrix B)
    (fun x : Fin L × ZMod M => x.2 = 0)
    (fun ⟨j, r⟩ hr ⟨k, s⟩ hs => by
      dsimp only at hr hs
      subst hs
      have hne : (j, r) ≠ (k, 0) := fun h => hr (congrArg Prod.snd h)
      rw [charmatrix_apply_b21]
      simp only [hne, ↓reduceIte, zero_sub]
      rw [hB_entry, hU2_blk.2.2 r hr, hUodd_blk.2.2 r hr]
      by_cases hj : j.val = 0 <;> simp [hj])
  rw [htri]
  congr 1
  · let e0 : Fin L ≃ {x : Fin L × ZMod M // x.2 = 0} :=
      ⟨fun j => ⟨(j, 0), rfl⟩, fun x => x.val.1, fun _ => rfl,
       fun ⟨⟨j, r⟩, hr⟩ => Subtype.ext (Prod.ext rfl hr.symm)⟩
    rw [← Matrix.det_reindex_self e0.symm]
    refine congrArg Matrix.det (Matrix.ext fun j k => ?_)
    change B.charmatrix (j, 0) (k, 0) = (fiberQMat p L φ).charmatrix j k
    rw [charmatrix_apply_b21, charmatrix_apply_b21, hB_entry, hU2_blk.1, hUodd_blk.1]
    have hdiag : ((j, (0 : ZMod M)) = (k, 0)) ↔ j = k := by simp
    simp only [hdiag, fiberQMat, mul_one]
  · let ep : (Fin L × {r : ZMod M // r ≠ 0}) ≃ {x : Fin L × ZMod M // ¬ x.2 = 0} :=
      ⟨fun x => ⟨(x.1, x.2.val), x.2.property⟩,
       fun x => (x.val.1, ⟨x.val.2, x.property⟩),
       fun ⟨_, ⟨_, _⟩⟩ => rfl, fun ⟨⟨_, _⟩, _⟩ => rfl⟩
    rw [← Matrix.det_reindex_self ep.symm]
    refine congrArg Matrix.det (Matrix.ext fun ⟨j, ⟨r, hr⟩⟩ ⟨k, ⟨s, hs⟩⟩ => ?_)
    change B.charmatrix (j, r) (k, s) =
      (perpSubMat (markovOpQMat p L M c φ)).charmatrix (j, ⟨r, hr⟩) (k, ⟨s, hs⟩)
    rw [charmatrix_apply_b21, charmatrix_apply_b21]
    have hiff : ((j, r) = (k, s)) ↔
        (j, (⟨r, hr⟩ : {x : ZMod M // x ≠ 0})) = (k, ⟨s, hs⟩) := by
      simp [Subtype.ext_iff]
    simp only [hiff]
    rfl

/-! ### §2 Proof Engine: Exact All-Prime Frobenius-Norm Identity on `S(φ)`, `S₀(φ)`, and `S(φ)|_{V_⊥}` -/

private theorem girkoBulkSq_bounds_b21 {p L : ℕ} (hp : 2 ≤ p) (hL : 2 ≤ L) :
    0 < girkoBulkSq p L ∧ girkoBulkSq p L < (p : ℝ) / ((p : ℝ) + 1) ∧
      (p : ℝ) / ((p : ℝ) + 1) < 1 := by
  have hp_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hL_r : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hq_pos : 0 < geomWeight p L := geomWeight_pos_b21 (by omega) L
  have hq_lt1 : geomWeight p L < 1 := geomWeight_lt_one_b21 (by omega) (by omega)
  have hden_pos : 0 < (L : ℝ) * ((p : ℝ) + 1) := by positivity
  have h1 : girkoBulkSq p L < (p : ℝ) / ((p : ℝ) + 1) := by
    unfold girkoBulkSq
    have hsub : (p : ℝ) / ((p : ℝ) + 1) -
        (1 - ((L : ℝ) + ((p : ℝ) - 1) * (1 - geomWeight p L)) / ((L : ℝ) * ((p : ℝ) + 1))) =
        ((p : ℝ) - 1) * (1 - geomWeight p L) / ((L : ℝ) * ((p : ℝ) + 1)) := by
      have hLne : (L : ℝ) ≠ 0 := by positivity
      have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hLne, hp1]; ring
    have hpos : 0 < ((p : ℝ) - 1) * (1 - geomWeight p L) / ((L : ℝ) * ((p : ℝ) + 1)) := by
      have hp1' : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hq1' : 0 < 1 - geomWeight p L := by linarith
      positivity
    linarith
  have h2 : 0 < girkoBulkSq p L := by
    unfold girkoBulkSq
    have hlt : ((L : ℝ) + ((p : ℝ) - 1) * (1 - geomWeight p L)) / ((L : ℝ) * ((p : ℝ) + 1)) < 1 := by
      rw [div_lt_one hden_pos]
      have hprod : ((p : ℝ) - 1) * (1 - geomWeight p L) < (p : ℝ) - 1 := by nlinarith
      nlinarith
    linarith
  have h3 : (p : ℝ) / ((p : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  exact ⟨h2, h1, h3⟩

private theorem frobNormSq_symmFiberSMat_exact_b21 {p L : ℕ} [NeZero L]
    (hp : 1 ≤ p) (hL : 2 ≤ L) {φ : ℂ} (hφ : ‖φ‖ = 1) :
    frobNormSq (symmFiberSMat p L φ) =
      (L : ℝ) * girkoBulkSq p L + (2 * geomWeight p L / ((p : ℝ) + 1)) * φ.re := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hZpos : 0 < geomNormZ p L := geomNormZ_pos_b21 hp (by omega)
  have hpi_ratio : ∀ j k : Fin L,
      (Real.sqrt (piFiber p L j) / Real.sqrt (piFiber p L k)) ^ 2 =
        geomWeight p j.val / geomWeight p k.val := fun j k => by
    rw [div_pow, Real.sq_sqrt (le_of_lt (piFiber_pos_b21 hp (by omega) j)),
      Real.sq_sqrt (le_of_lt (piFiber_pos_b21 hp (by omega) k))]
    unfold piFiber
    field_simp [ne_of_gt hZpos]
  let j0 : Fin L := ⟨0, NeZero.pos L⟩
  let jLast : Fin L := ⟨L - 1, by omega⟩
  unfold frobNormSq
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0)]
  -- Row j > 0: each of the L - 1 rows contributes exactly q = p / (p + 1)!
  have hpos_rows :
      ∑ j ∈ Finset.univ.erase j0, ∑ k : Fin L, ‖symmFiberSMat p L φ j k‖ ^ 2 =
        ((L : ℝ) - 1) * ((p : ℝ) / ((p : ℝ) + 1)) := by
    have hrow : ∀ j ∈ Finset.univ.erase j0,
        ∑ k : Fin L, ‖symmFiberSMat p L φ j k‖ ^ 2 = (p : ℝ) / ((p : ℝ) + 1) := by
      intro j hj
      have hjne : j ≠ j0 := (Finset.mem_erase.1 hj).1
      have hjv : j.val ≠ 0 := fun hz => hjne (Fin.ext hz)
      let kPrev : Fin L := ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
      rw [Finset.sum_eq_single kPrev]
      · unfold symmFiberSMat fiberQMat
        simp only [hjv, ↓reduceIte, kPrev, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), hpi_ratio]
        unfold geomWeight
        have hj1 : j.val = (j.val - 1) + 1 := by omega
        have hpow : ((p : ℝ) / ((p : ℝ) + 1)) ^ j.val =
            ((p : ℝ) / ((p : ℝ) + 1)) ^ (j.val - 1) * ((p : ℝ) / ((p : ℝ) + 1)) := by
          conv_lhs => rw [hj1]
          exact pow_succ _ _
        have hq_ne : ((p : ℝ) / ((p : ℝ) + 1)) ^ (j.val - 1) ≠ 0 := by positivity
        rw [hpow]; field_simp [hq_ne]
      · intro k _ hk
        have hkv : k.val ≠ j.val - 1 := fun hz => hk (Fin.ext hz)
        simp [symmFiberSMat, fiberQMat, hjv, hkv]
      · intro h; exact absurd (Finset.mem_univ kPrev) h
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j0),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
  -- Row j = 0: split into k = jLast (collision!) and k ∈ univ.erase jLast!
  have hzero_row :
      ∑ k : Fin L, ‖symmFiberSMat p L φ j0 k‖ ^ 2 =
        geomWeight p (L + 1) + (1 - geomWeight p L) / ((p : ℝ) + 1) +
          (2 * geomWeight p L / ((p : ℝ) + 1)) * φ.re := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jLast)]
    have hother : ∀ k ∈ Finset.univ.erase jLast,
        ‖symmFiberSMat p L φ j0 k‖ ^ 2 = geomWeight p k.val / ((p : ℝ) + 1) ^ 2 := by
      intro k hk
      have hkne : k ≠ jLast := (Finset.mem_erase.1 hk).1
      have hkv : k.val ≠ L - 1 := fun hz => hkne (Fin.ext hz)
      unfold symmFiberSMat fiberQMat
      simp only [j0, hkv, ↓reduceIte, zero_add, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), hpi_ratio,
        norm_div, hφ]
      have hgw_nn : 0 ≤ geomWeight p k.val := le_of_lt (geomWeight_pos_b21 hp k.val)
      have hgw_ne : geomWeight p k.val ≠ 0 := ne_of_gt (geomWeight_pos_b21 hp k.val)
      have hgw0 : geomWeight p 0 = 1 := by simp [geomWeight]
      have hp1_norm : ‖((p : ℂ) + 1)‖ = (p : ℝ) + 1 := by
        have hrew : ((p : ℂ) + 1) = Complex.ofReal ((p : ℝ) + 1) := by push_cast; rfl
        rw [hrew, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hp1_pos)]
      rw [hp1_norm, hgw0, Real.norm_of_nonneg hgw_nn]
      field_simp [hgw_ne, ne_of_gt hp1_pos]
    have hlast :
        ‖symmFiberSMat p L φ j0 jLast‖ ^ 2 =
          geomWeight p (L + 1) + geomWeight p (L - 1) / ((p : ℝ) + 1) ^ 2 +
            (2 * geomWeight p L / ((p : ℝ) + 1)) * φ.re := by
      unfold symmFiberSMat fiberQMat
      simp only [j0, jLast, ↓reduceIte, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), hpi_ratio]
      set a : ℝ := geomWeight p L
      set b : ℝ := geomWeight p (L - 1) / ((p : ℝ) + 1)
      have hnorm_sum :
          ‖(geomWeight p L : ℂ) + φ / ((p : ℂ) + 1) * (geomWeight p (L - 1) : ℂ)‖ ^ 2 =
            a ^ 2 + b ^ 2 + 2 * a * b * φ.re := by
        have hrew : (geomWeight p L : ℂ) + φ / ((p : ℂ) + 1) * (geomWeight p (L - 1) : ℂ) =
            (a : ℂ) + (b : ℂ) * φ := by
          dsimp only [a, b]
          have : (b : ℂ) = (geomWeight p (L - 1) : ℂ) / ((p : ℂ) + 1) := by
            dsimp only [b]; push_cast; rfl
          push_cast; ring
        rw [hrew]
        have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z => by
          have : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
          rw [this, Complex.ofReal_re]
        rw [hsq, star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
        have hexp : ((a : ℂ) + (b : ℂ) * φ) * ((a : ℂ) + starRingEnd ℂ φ * (b : ℂ)) =
            ((a ^ 2 + b ^ 2 : ℝ) : ℂ) + ((a * b : ℝ) : ℂ) * (φ + starRingEnd ℂ φ) := by
          have hφ_u : φ * starRingEnd ℂ φ = 1 := by rw [Complex.mul_conj', hφ]; norm_num
          have h1 : (b : ℂ) * φ * (starRingEnd ℂ φ * (b : ℂ)) = (b : ℂ) ^ 2 := by
            calc
              _ = ((b : ℂ) ^ 2) * (φ * starRingEnd ℂ φ) := by ring
              _ = (b : ℂ) ^ 2 := by rw [hφ_u, mul_one]
          push_cast; linear_combination h1
        rw [hexp, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.add_re,
          Complex.conj_re]
        ring
      rw [hnorm_sum]
      have hgw0 : geomWeight p 0 = 1 := by simp [geomWeight]
      have hL1 : L = (L - 1) + 1 := by omega
      have hqL : geomWeight p L = geomWeight p (L - 1) * ((p : ℝ) / ((p : ℝ) + 1)) := by
        unfold geomWeight; conv_lhs => rw [hL1]; exact pow_succ _ _
      have hqL1 : geomWeight p (L + 1) = geomWeight p L * ((p : ℝ) / ((p : ℝ) + 1)) := by
        unfold geomWeight; exact pow_succ _ _
      have hgw_ne : geomWeight p (L - 1) ≠ 0 := ne_of_gt (geomWeight_pos_b21 hp (L - 1))
      rw [hgw0]
      dsimp only [a, b]
      rw [hqL1, hqL]
      field_simp [hgw_ne, ne_of_gt hp1_pos]
    rw [Finset.sum_congr rfl hother, hlast]
    have hsum_all :
        geomWeight p (L - 1) / ((p : ℝ) + 1) ^ 2 +
            ∑ k ∈ Finset.univ.erase jLast, geomWeight p k.val / ((p : ℝ) + 1) ^ 2 =
          (1 - geomWeight p L) / ((p : ℝ) + 1) := by
      have hm := Finset.add_sum_erase Finset.univ (fun k : Fin L => geomWeight p k.val / ((p : ℝ) + 1) ^ 2)
        (Finset.mem_univ jLast)
      have hZ : ∑ k : Fin L, geomWeight p k.val / ((p : ℝ) + 1) ^ 2 =
          (1 - geomWeight p L) / ((p : ℝ) + 1) := by
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul]
        have hZe : ∑ k : Fin L, geomWeight p k.val = ((p : ℝ) + 1) * (1 - geomWeight p L) :=
          geomNormZ_eq_b21 p L
        rw [hZe]
        field_simp [ne_of_gt hp1_pos]
      dsimp only [jLast] at hm
      linarith
    linarith
  rw [hzero_row, hpos_rows]
  -- Algebraic identity: q^{L+1} + (1 - q^L)/(p+1) + (L - 1) q == L * girkoBulkSq p L!
  unfold girkoBulkSq
  have hqL1 : geomWeight p (L + 1) = geomWeight p L * ((p : ℝ) / ((p : ℝ) + 1)) := by
    unfold geomWeight; exact pow_succ _ _
  have hLne : (L : ℝ) ≠ 0 := by positivity
  rw [hqL1]
  field_simp [hLne, ne_of_gt hp1_pos]
  ring

private theorem frobNormSq_symmMarkovSMat_exact_b21 {p L M : ℕ} [NeZero L] [NeZero M]
    (hp : 1 ≤ p) (hL : 2 ≤ L) (hcop : Nat.Coprime M (2 * p)) (c : ℤ) {φ : ℂ} (hφ : ‖φ‖ = 1) :
    frobNormSq (symmMarkovSMat p L M c φ) =
      (M : ℝ) * (L : ℝ) * girkoBulkSq p L +
        (collisionCount p M c : ℝ) * (2 * geomWeight p L / ((p : ℝ) + 1)) * φ.re := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hZpos : 0 < geomNormZ p L := geomNormZ_pos_b21 hp (by omega)
  have hcopp : Nat.Coprime p M := (Nat.coprime_mul_iff_right.1 hcop).2.symm
  have hup : IsUnit (p : ZMod M) := isUnit_natCast_of_coprime_b21 hcopp
  have hp_mul : (p : ZMod M) * (p : ZMod M)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hup
  have hpi_ratio : ∀ j k : Fin L,
      (Real.sqrt (piFiber p L j) / Real.sqrt (piFiber p L k)) ^ 2 =
        geomWeight p j.val / geomWeight p k.val := fun j k => by
    rw [div_pow, Real.sq_sqrt (le_of_lt (piFiber_pos_b21 hp (by omega) j)),
      Real.sq_sqrt (le_of_lt (piFiber_pos_b21 hp (by omega) k))]
    unfold piFiber
    field_simp [ne_of_gt hZpos]
  let j0 : Fin L := ⟨0, NeZero.pos L⟩
  let jLast : Fin L := ⟨L - 1, by omega⟩
  -- Equivalence of collision condition 2 * n = p⁻¹ * (2 * n - c) ↔ 2 * (p - 1) * n + c = 0!
  have hcoll_iff : ∀ n : ZMod M,
      (p : ZMod M)⁻¹ * (2 * n - (c : ZMod M)) = 2 * n ↔
        2 * ((p : ZMod M) - 1) * n + (c : ZMod M) = 0 := fun n => by
    constructor
    · intro h
      have h1 : (p : ZMod M) * ((p : ZMod M)⁻¹ * (2 * n - (c : ZMod M))) = (p : ZMod M) * (2 * n) :=
        congrArg ((p : ZMod M) * ·) h
      rw [← mul_assoc, hp_mul, one_mul] at h1
      linear_combination -h1
    · intro h
      have h1 : 2 * n - (c : ZMod M) = (p : ZMod M) * (2 * n) := by linear_combination -h
      rw [h1, ← mul_assoc, ZMod.inv_mul_of_unit _ hup, one_mul]
  unfold frobNormSq
  rw [Fintype.sum_prod_type]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0)]
  -- Fiber j > 0: each (j, n) has unique successor (j - 1, 2 n), contributing q!
  have hpos_rows :
      ∑ j ∈ Finset.univ.erase j0, ∑ n : ZMod M, ∑ y : Fin L × ZMod M,
          ‖symmMarkovSMat p L M c φ (j, n) y‖ ^ 2 =
        (M : ℝ) * (((L : ℝ) - 1) * ((p : ℝ) / ((p : ℝ) + 1))) := by
    have hrow : ∀ j ∈ Finset.univ.erase j0, ∀ n : ZMod M,
        ∑ y : Fin L × ZMod M, ‖symmMarkovSMat p L M c φ (j, n) y‖ ^ 2 = (p : ℝ) / ((p : ℝ) + 1) := by
      intro j hj n
      have hjne : j ≠ j0 := (Finset.mem_erase.1 hj).1
      have hjv : j.val ≠ 0 := fun hz => hjne (Fin.ext hz)
      let yNext : Fin L × ZMod M := (⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩, 2 * n)
      rw [Finset.sum_eq_single yNext]
      · unfold symmMarkovSMat markovOpQMat doublingPermMat
        simp only [hjv, ↓reduceIte, yNext, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), hpi_ratio]
        unfold geomWeight
        have hj1 : j.val = (j.val - 1) + 1 := by omega
        have hpow : ((p : ℝ) / ((p : ℝ) + 1)) ^ j.val =
            ((p : ℝ) / ((p : ℝ) + 1)) ^ (j.val - 1) * ((p : ℝ) / ((p : ℝ) + 1)) := by
          conv_lhs => rw [hj1]
          exact pow_succ _ _
        have hq_ne : ((p : ℝ) / ((p : ℝ) + 1)) ^ (j.val - 1) ≠ 0 := by positivity
        rw [hpow]; field_simp [hq_ne]
      · intro ⟨k, m⟩ _ hyne
        unfold symmMarkovSMat markovOpQMat doublingPermMat
        by_cases hkv : k.val = j.val - 1
        · have hmne : m ≠ 2 * n := fun hm => hyne (Prod.ext (Fin.ext hkv) hm)
          simp [hjv, hkv, hmne]
        · simp [hjv, hkv]
      · intro h; exact absurd (Finset.mem_univ yNext) h
    have hsum_j : ∀ j ∈ Finset.univ.erase j0,
        ∑ n : ZMod M, ∑ y : Fin L × ZMod M, ‖symmMarkovSMat p L M c φ (j, n) y‖ ^ 2 =
          (M : ℝ) * ((p : ℝ) / ((p : ℝ) + 1)) := fun j hj => by
      rw [Finset.sum_congr rfl fun n _ => hrow j hj n, Finset.sum_const, Finset.card_univ,
        ZMod.card M, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hsum_j, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
    ring
  -- Fiber j = 0: for each n : ZMod M, compute ∑ y ‖S(0, n; y)‖²!
  have hzero_n : ∀ n : ZMod M,
      ∑ y : Fin L × ZMod M, ‖symmMarkovSMat p L M c φ (j0, n) y‖ ^ 2 =
        geomWeight p (L + 1) + (1 - geomWeight p L) / ((p : ℝ) + 1) +
          if 2 * ((p : ZMod M) - 1) * n + (c : ZMod M) = 0 then
            (2 * geomWeight p L / ((p : ℝ) + 1)) * φ.re
          else 0 := by
    intro n
    rw [Fintype.sum_prod_type]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jLast)]
    set mD : ZMod M := 2 * n
    set mR : ZMod M := (p : ZMod M)⁻¹ * (2 * n - (c : ZMod M))
    -- For k ≠ jLast: only m = mR survives, contributing q^k / (p+1)²!
    have hother : ∀ k ∈ Finset.univ.erase jLast,
        ∑ m : ZMod M, ‖symmMarkovSMat p L M c φ (j0, n) (k, m)‖ ^ 2 =
          geomWeight p k.val / ((p : ℝ) + 1) ^ 2 := by
      intro k hk
      have hkne : k ≠ jLast := (Finset.mem_erase.1 hk).1
      have hkv : k.val ≠ L - 1 := fun hz => hkne (Fin.ext hz)
      rw [Finset.sum_eq_single mR]
      · unfold symmMarkovSMat markovOpQMat oddBranchPermMat
        simp only [j0, hkv, mR, ↓reduceIte, zero_add, mul_one, norm_mul, mul_pow, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), hpi_ratio,
          norm_div, hφ]
        have hgw_nn : 0 ≤ geomWeight p k.val := le_of_lt (geomWeight_pos_b21 hp k.val)
        have hgw_ne : geomWeight p k.val ≠ 0 := ne_of_gt (geomWeight_pos_b21 hp k.val)
        have hgw0 : geomWeight p 0 = 1 := by simp [geomWeight]
        have hp1_norm : ‖((p : ℂ) + 1)‖ = (p : ℝ) + 1 := by
          have hrew : ((p : ℂ) + 1) = Complex.ofReal ((p : ℝ) + 1) := by push_cast; rfl
          rw [hrew, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hp1_pos)]
        rw [hp1_norm, hgw0, Real.norm_of_nonneg hgw_nn]
        field_simp [hgw_ne, ne_of_gt hp1_pos]
      · intro m _ hm
        simp [symmMarkovSMat, markovOpQMat, oddBranchPermMat, j0, hkv, hm, mR]
      · intro h; exact absurd (Finset.mem_univ mR) h
    -- For k = jLast: case split on mR = mD (collision!) vs mR ≠ mD!
    have hlast :
        ∑ m : ZMod M, ‖symmMarkovSMat p L M c φ (j0, n) (jLast, m)‖ ^ 2 =
          geomWeight p (L + 1) + geomWeight p (L - 1) / ((p : ℝ) + 1) ^ 2 +
            if 2 * ((p : ZMod M) - 1) * n + (c : ZMod M) = 0 then
              (2 * geomWeight p L / ((p : ℝ) + 1)) * φ.re
            else 0 := by
      have hL1 : L = (L - 1) + 1 := by omega
      have hqL : geomWeight p L = geomWeight p (L - 1) * ((p : ℝ) / ((p : ℝ) + 1)) := by
        unfold geomWeight; conv_lhs => rw [hL1]; exact pow_succ _ _
      have hqL1 : geomWeight p (L + 1) = geomWeight p L * ((p : ℝ) / ((p : ℝ) + 1)) := by
        unfold geomWeight; exact pow_succ _ _
      have hgw0 : geomWeight p 0 = 1 := by simp [geomWeight]
      have hgw_ne : geomWeight p (L - 1) ≠ 0 := ne_of_gt (geomWeight_pos_b21 hp (L - 1))
      have hp1_norm : ‖((p : ℂ) + 1)‖ = (p : ℝ) + 1 := by
        have hrew : ((p : ℂ) + 1) = Complex.ofReal ((p : ℝ) + 1) := by push_cast; rfl
        rw [hrew, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hp1_pos)]
      by_cases hcoll : mR = mD
      · have hcond : 2 * ((p : ZMod M) - 1) * n + (c : ZMod M) = 0 := (hcoll_iff n).1 hcoll
        simp only [hcond, ↓reduceIte]
        rw [Finset.sum_eq_single mD]
        · have hD1 : doublingPermMat M n mD = 1 := by simp [doublingPermMat, mD]
          have hR1 : oddBranchPermMat p M c n mD = 1 := by
            unfold oddBranchPermMat
            have : mD = (p : ZMod M)⁻¹ * (2 * n - (c : ZMod M)) := hcoll.symm
            simp [this]
          unfold symmMarkovSMat markovOpQMat
          simp only [j0, jLast, hD1, hR1, ↓reduceIte, mul_one, norm_mul, mul_pow,
            Complex.norm_real,
            Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), hpi_ratio]
          set a : ℝ := geomWeight p L
          set b : ℝ := geomWeight p (L - 1) / ((p : ℝ) + 1)
          have hnorm_sum :
              ‖(geomWeight p L : ℂ) + φ / ((p : ℂ) + 1) * (geomWeight p (L - 1) : ℂ)‖ ^ 2 =
                a ^ 2 + b ^ 2 + 2 * a * b * φ.re := by
            have hrew : (geomWeight p L : ℂ) + φ / ((p : ℂ) + 1) * (geomWeight p (L - 1) : ℂ) =
                (a : ℂ) + (b : ℂ) * φ := by
              dsimp only [a, b]; push_cast; ring
            rw [hrew]
            have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z => by
              have : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
                rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
              rw [this, Complex.ofReal_re]
            rw [hsq, star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
            have hexp : ((a : ℂ) + (b : ℂ) * φ) * ((a : ℂ) + starRingEnd ℂ φ * (b : ℂ)) =
                ((a ^ 2 + b ^ 2 : ℝ) : ℂ) + ((a * b : ℝ) : ℂ) * (φ + starRingEnd ℂ φ) := by
              have hφ_u : φ * starRingEnd ℂ φ = 1 := by rw [Complex.mul_conj', hφ]; norm_num
              have h1 : (b : ℂ) * φ * (starRingEnd ℂ φ * (b : ℂ)) = (b : ℂ) ^ 2 := by
                calc
                  _ = ((b : ℂ) ^ 2) * (φ * starRingEnd ℂ φ) := by ring
                  _ = (b : ℂ) ^ 2 := by rw [hφ_u, mul_one]
              push_cast; linear_combination h1
            rw [hexp, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.add_re,
              Complex.conj_re]
            ring
          rw [hnorm_sum, hgw0]
          dsimp only [a, b] at hqL hqL1 ⊢
          rw [hqL1, hqL]
          field_simp [hgw_ne, ne_of_gt hp1_pos]
        · intro m _ hm
          have hmR : m ≠ mR := by rw [hcoll]; exact hm
          simp [symmMarkovSMat, markovOpQMat, doublingPermMat, oddBranchPermMat, j0, jLast, hm, hmR,
            mD, mR]
        · intro h; exact absurd (Finset.mem_univ mD) h
      · have hcond : 2 * ((p : ZMod M) - 1) * n + (c : ZMod M) ≠ 0 := fun h => hcoll ((hcoll_iff n).2 h)
        simp only [hcond, ↓reduceIte, add_zero]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ mD)]
        rw [← Finset.add_sum_erase (Finset.univ.erase mD) _
          (Finset.mem_erase.2 ⟨hcoll, Finset.mem_univ mR⟩)]
        have hrest : ∑ m ∈ (Finset.univ.erase mD).erase mR,
            ‖symmMarkovSMat p L M c φ (j0, n) (jLast, m)‖ ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun m hm => ?_
          have h1 : m ≠ mR := (Finset.mem_erase.1 hm).1
          have h2 : m ≠ mD := (Finset.mem_erase.1 (Finset.mem_erase.1 hm).2).1
          simp [symmMarkovSMat, markovOpQMat, doublingPermMat, oddBranchPermMat, j0, jLast, h1, h2,
            mD, mR]
        rw [hrest, add_zero]
        have hmD_term : ‖symmMarkovSMat p L M c φ (j0, n) (jLast, mD)‖ ^ 2 = geomWeight p (L + 1) := by
          have hD1 : doublingPermMat M n mD = 1 := by simp [doublingPermMat, mD]
          have hR0 : oddBranchPermMat p M c n mD = 0 := by
            unfold oddBranchPermMat
            have : mD ≠ (p : ZMod M)⁻¹ * (2 * n - (c : ZMod M)) := Ne.symm hcoll
            simp [this]
          unfold symmMarkovSMat markovOpQMat
          simp only [j0, jLast, hD1, hR0, ↓reduceIte, mul_one, mul_zero, add_zero, norm_mul,
            mul_pow, Complex.norm_real,
            Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), hpi_ratio]
          rw [hgw0, Real.norm_of_nonneg (le_of_lt (geomWeight_pos_b21 hp L)), hqL1, hqL]
          field_simp [hgw_ne, ne_of_gt hp1_pos]
        have hmR_term : ‖symmMarkovSMat p L M c φ (j0, n) (jLast, mR)‖ ^ 2 =
            geomWeight p (L - 1) / ((p : ℝ) + 1) ^ 2 := by
          have hR1 : oddBranchPermMat p M c n mR = 1 := by simp [oddBranchPermMat, mR]
          have hD0 : doublingPermMat M n mR = 0 := by
            unfold doublingPermMat
            have : mR ≠ 2 * n := hcoll
            simp [this]
          unfold symmMarkovSMat markovOpQMat
          simp only [j0, jLast, hR1, hD0, ↓reduceIte, mul_zero, zero_add, mul_one, norm_mul,
            mul_pow, Complex.norm_real,
            Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), hpi_ratio,
            norm_div, hφ]
          rw [hp1_norm, hgw0, Real.norm_of_nonneg (le_of_lt (geomWeight_pos_b21 hp (L - 1)))]
          field_simp [hgw_ne, ne_of_gt hp1_pos]
        rw [hmD_term, hmR_term]
    rw [Finset.sum_congr rfl hother, hlast]
    have hsum_all :
        geomWeight p (L - 1) / ((p : ℝ) + 1) ^ 2 +
            ∑ k ∈ Finset.univ.erase jLast, geomWeight p k.val / ((p : ℝ) + 1) ^ 2 =
          (1 - geomWeight p L) / ((p : ℝ) + 1) := by
      have hm := Finset.add_sum_erase Finset.univ (fun k : Fin L => geomWeight p k.val / ((p : ℝ) + 1) ^ 2)
        (Finset.mem_univ jLast)
      have hZ : ∑ k : Fin L, geomWeight p k.val / ((p : ℝ) + 1) ^ 2 =
          (1 - geomWeight p L) / ((p : ℝ) + 1) := by
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul]
        have hZe : ∑ k : Fin L, geomWeight p k.val = ((p : ℝ) + 1) * (1 - geomWeight p L) :=
          geomNormZ_eq_b21 p L
        rw [hZe]
        field_simp [ne_of_gt hp1_pos]
      dsimp only [jLast] at hm
      linarith
    linarith
  -- Sum hzero_n over n : ZMod M!
  have hzero_sum :
      ∑ n : ZMod M, ∑ y : Fin L × ZMod M, ‖symmMarkovSMat p L M c φ (j0, n) y‖ ^ 2 =
        (M : ℝ) * (geomWeight p (L + 1) + (1 - geomWeight p L) / ((p : ℝ) + 1)) +
          (collisionCount p M c : ℝ) * (2 * geomWeight p L / ((p : ℝ) + 1)) * φ.re := by
    simp_rw [hzero_n, Finset.sum_add_distrib]
    congr 1
    · simp only [Finset.sum_const, Finset.card_univ, ZMod.card M, nsmul_eq_mul]; ring
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      unfold collisionCount; ring
  rw [hzero_sum, hpos_rows]
  -- Algebraic match: M * (q^{L+1} + (1 - q^L)/(p+1) + (L - 1) q) == M * L * girkoBulkSq p L!
  unfold girkoBulkSq
  have hqL1 : geomWeight p (L + 1) = geomWeight p L * ((p : ℝ) / ((p : ℝ) + 1)) := by
    unfold geomWeight; exact pow_succ _ _
  have hLne : (L : ℝ) ≠ 0 := by positivity
  rw [hqL1]
  field_simp [hLne, ne_of_gt hp1_pos]
  ring

private theorem frobNormSq_S_V0_Vperp_pythagoras_b21 {p L M : ℕ} [NeZero L] [NeZero M]
    (hcop : Nat.Coprime M (2 * p)) (c : ℤ) (φ : ℂ) :
    frobNormSq (symmMarkovSMat p L M c φ) =
      frobNormSq (symmFiberSMat p L φ) + frobNormSq (perpSubMat (symmMarkovSMat p L M c φ)) := by
  let FL := blockDftMat_b21 L M
  have hFL_u := blockDftMat_unitary_b21 L M
  let B : Matrix (Fin L × ZMod M) (Fin L × ZMod M) ℂ :=
    FL * symmMarkovSMat p L M c φ * FL.conjTranspose
  have hpres : frobNormSq (symmMarkovSMat p L M c φ) = frobNormSq B :=
    (frobNormSq_unitary_conj_b21 FL (symmMarkovSMat p L M c φ) hFL_u.1 hFL_u.2).symm
  have hB_entry : ∀ (j k : Fin L) (r s : ZMod M),
      B (j, r) (k, s) =
        ((Real.sqrt (piFiber p L j) / Real.sqrt (piFiber p L k) : ℝ) : ℂ) *
          (FL * markovOpQMat p L M c φ * FL.conjTranspose) (j, r) (k, s) :=
    blockDftMat_conj_S_eq_scale_b21 c φ
  have hQ_blk := blockDftMat_conj_Q_entry_b21 (p := p) (L := L) (M := M) c φ
  have hds := permMat_doublyStoch_b21 hcop c
  have hU2_blk := doublyStoch_dft_block_b21 (doublingPermMat M) hds.1 hds.2.1
  have hUodd_blk := doublyStoch_dft_block_b21 (oddBranchPermMat p M c) hds.2.2.1 hds.2.2.2
  have hB00 : ∀ j k : Fin L, B (j, 0) (k, 0) = symmFiberSMat p L φ j k := fun j k => by
    rw [hB_entry, hQ_blk, hU2_blk.1, hUodd_blk.1]
    simp [symmFiberSMat, fiberQMat]
  have hB0r : ∀ j k : Fin L, ∀ s : ZMod M, s ≠ 0 → B (j, 0) (k, s) = 0 := fun j k s hs => by
    rw [hB_entry, hQ_blk, hU2_blk.2.1 s hs, hUodd_blk.2.1 s hs]
    by_cases hj : j.val = 0 <;> simp [hj]
  have hBr0 : ∀ j k : Fin L, ∀ r : ZMod M, r ≠ 0 → B (j, r) (k, 0) = 0 := fun j k r hr => by
    rw [hB_entry, hQ_blk, hU2_blk.2.2 r hr, hUodd_blk.2.2 r hr]
    by_cases hj : j.val = 0 <;> simp [hj]
  rw [hpres]
  unfold frobNormSq
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hsplit_j : ∀ j : Fin L,
      ∑ r : ZMod M, ∑ k : Fin L, ∑ s : ZMod M, ‖B (j, r) (k, s)‖ ^ 2 =
        (∑ k : Fin L, ‖symmFiberSMat p L φ j k‖ ^ 2) +
        (∑ r : {x : ZMod M // x ≠ 0}, ∑ k : Fin L, ∑ s : {x : ZMod M // x ≠ 0},
          ‖B (j, r.val) (k, s.val)‖ ^ 2) := by
    intro j
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod M))]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single (0 : ZMod M)]
      · rw [hB00]
      · intro s _ hs; rw [hB0r j k s hs, norm_zero, zero_pow (by norm_num)]
      · intro h; exact absurd (Finset.mem_univ (0 : ZMod M)) h
    · have hinner : ∀ r ∈ Finset.univ.erase (0 : ZMod M),
          ∑ k : Fin L, ∑ s : ZMod M, ‖B (j, r) (k, s)‖ ^ 2 =
            ∑ k : Fin L, ∑ s : {x : ZMod M // x ≠ 0}, ‖B (j, r) (k, s.val)‖ ^ 2 := by
        intro r hr
        have hr0 : r ≠ 0 := (Finset.mem_erase.1 hr).1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod M)),
          hBr0 j k r hr0, norm_zero, zero_pow (by norm_num), zero_add]
        refine Finset.sum_bij (fun s hs => (⟨s, (Finset.mem_erase.1 hs).1⟩ : {x : ZMod M // x ≠ 0}))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun ⟨s, hs⟩ _ => ⟨s, Finset.mem_erase.2 ⟨hs, Finset.mem_univ s⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [Finset.sum_congr rfl hinner]
      refine Finset.sum_bij (fun r hr => (⟨r, (Finset.mem_erase.1 hr).1⟩ : {x : ZMod M // x ≠ 0}))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun ⟨r, hr⟩ _ => ⟨r, Finset.mem_erase.2 ⟨hr, Finset.mem_univ r⟩, rfl⟩)
        (fun _ _ => rfl)
  simp_rw [hsplit_j, Finset.sum_add_distrib]
  congr 1

private theorem collisionCount_unlocked_and_locked_b21 {p M : ℕ} [NeZero M]
    (hp : 2 ≤ p) (hcop2p : Nat.Coprime M (2 * p)) {c : ℤ} :
    (Nat.Coprime M (p - 1) → collisionCount p M c = 1) ∧
    (Nat.Coprime c.natAbs M → (∃ q : ℕ, 2 ≤ q ∧ q ∣ M ∧ q ∣ (p - 1)) → collisionCount p M c = 0) := by
  have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop2p).1.symm
  have hu2 : IsUnit (2 : ZMod M) := by simpa using isUnit_natCast_of_coprime_b21 (a := 2) hcop2
  refine ⟨?_, ?_⟩
  · intro hcop1
    have hup1 : IsUnit (((p - 1 : ℕ) : ZMod M)) := isUnit_natCast_of_coprime_b21 hcop1.symm
    have hcast : ((p - 1 : ℕ) : ZMod M) = (p : ZMod M) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    have hu : IsUnit (2 * ((p : ZMod M) - 1)) := hu2.mul (hcast ▸ hup1)
    let n0 : ZMod M := ((hu.unit⁻¹ : (ZMod M)ˣ) : ZMod M) * (-(c : ZMod M))
    have hfilt : (Finset.univ.filter fun n : ZMod M => 2 * ((p : ZMod M) - 1) * n + (c : ZMod M) = 0) =
        {n0} := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        have h1 : (2 * ((p : ZMod M) - 1)) * n = -(c : ZMod M) := by linear_combination h
        have h2 := congrArg (((hu.unit⁻¹ : (ZMod M)ˣ) : ZMod M) * ·) h1
        rw [← mul_assoc] at h2
        have hi : ((hu.unit⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * ((p : ZMod M) - 1)) = 1 := by simp
        rwa [hi, one_mul] at h2
      · intro h
        subst h
        dsimp only [n0]
        rw [← mul_assoc]
        have hi : (2 * ((p : ZMod M) - 1)) * ((hu.unit⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := by simp
        rw [hi, one_mul, neg_add_cancel]
    unfold collisionCount
    rw [hfilt, Finset.card_singleton]
  · intro hcopc ⟨q, hq2, hqM, hqp1⟩
    have hfilt : (Finset.univ.filter fun n : ZMod M => 2 * ((p : ZMod M) - 1) * n + (c : ZMod M) = 0) =
        ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro n _ h0
      have hcast : ((p - 1 : ℕ) : ZMod M) = (p : ZMod M) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      have hz : ((2 * ((p - 1 : ℕ) : ℤ) * (n.val : ℤ) + c : ℤ) : ZMod M) = 0 := by
        push_cast
        rw [hcast, ZMod.natCast_zmod_val]
        exact h0
      have hMdvd : (M : ℤ) ∣ (2 * ((p - 1 : ℕ) : ℤ) * (n.val : ℤ) + c) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).1 hz
      have hqdvd_sum : (q : ℤ) ∣ (2 * ((p - 1 : ℕ) : ℤ) * (n.val : ℤ) + c) :=
        dvd_trans (Int.ofNat_dvd.2 hqM) hMdvd
      have hqdvd_term : (q : ℤ) ∣ (2 * ((p - 1 : ℕ) : ℤ) * (n.val : ℤ)) := by
        rcases hqp1 with ⟨t, ht⟩
        refine ⟨2 * (t : ℤ) * (n.val : ℤ), ?_⟩
        have : ((p - 1 : ℕ) : ℤ) = (q : ℤ) * (t : ℤ) := by exact_mod_cast ht
        rw [this]; ring
      have hqdvd_c : (q : ℤ) ∣ c := (dvd_add_right hqdvd_term).1 hqdvd_sum
      have hqdvd_abs : q ∣ c.natAbs := Int.natCast_dvd.1 hqdvd_c
      have hq_gcd : q ∣ Nat.gcd c.natAbs M := Nat.dvd_gcd hqdvd_abs hqM
      rw [hcopc.gcd_eq_one] at hq_gcd
      have := Nat.le_of_dvd (by norm_num) hq_gcd
      omega
    unfold collisionCount
    rw [hfilt, Finset.card_empty]

/-! ### §3 Proof Engine: Householder Unitary Extension & Universal Schur Inequality (`∑ ‖λ_i‖² ≤ ‖A‖_F²`) -/

private theorem householder_unitary_extension_b21 {N : ℕ} (u : Fin (N + 1) → ℂ)
    (hu : ∑ i : Fin (N + 1), ‖u i‖ ^ 2 = 1) :
    ∃ U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ,
      U * U.conjTranspose = 1 ∧
      U.conjTranspose * U = 1 ∧
      ∀ i : Fin (N + 1), U i 0 = u i := by
  -- Choose unit phase ω with ω * u 0 = -‖u 0‖ ≤ 0 so w := ω • u - e₀ has ‖w‖₂² = 2 (1 + ‖u 0‖) ≥ 2 > 0!
  let ω : ℂ := if u 0 = 0 then 1 else -(star (u 0)) / ((‖u 0‖ : ℝ) : ℂ)
  have hω_norm : ‖ω‖ = 1 := by
    dsimp only [ω]
    by_cases h0 : u 0 = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, norm_div, norm_neg, Complex.star_def, Complex.norm_conj,
        Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      exact div_self (norm_ne_zero_iff.2 h0)
  have hω_u : ω * star ω = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hω_norm]; norm_num
  have hω_u2 : star ω * ω = 1 := by rw [mul_comm, hω_u]
  have hωu0 : ω * u 0 = ((-‖u 0‖ : ℝ) : ℂ) := by
    dsimp only [ω]
    by_cases h0 : u 0 = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hn_ne : ((‖u 0‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)
      have hmul : star (u 0) * u 0 = ((‖u 0‖ : ℝ) : ℂ) ^ 2 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj']
      calc
        -(star (u 0)) / ((‖u 0‖ : ℝ) : ℂ) * u 0 =
            -(star (u 0) * u 0) / ((‖u 0‖ : ℝ) : ℂ) := by ring
        _ = -(((‖u 0‖ : ℝ) : ℂ) ^ 2) / ((‖u 0‖ : ℝ) : ℂ) := by rw [hmul]
        _ = ((-‖u 0‖ : ℝ) : ℂ) := by rw [Complex.ofReal_neg]; field_simp [hn_ne]
  let w : Fin (N + 1) → ℂ := fun i => ω * u i - if i = 0 then 1 else 0
  have hw0 : w 0 = ((-(1 + ‖u 0‖) : ℝ) : ℂ) := by
    dsimp only [w]
    simp only [↓reduceIte, hωu0, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_one]
    ring
  -- Compute ∑ i, star (w i) * w i = 2 * (1 + ‖u 0‖)!
  set denom : ℝ := 2 * (1 + ‖u 0‖)
  have hdenom_pos : 0 < denom := by dsimp only [denom]; linarith [norm_nonneg (u 0)]
  have hdenom_ne : (denom : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hdenom_pos)
  have hw_sq : ∑ i : Fin (N + 1), star (w i) * w i = (denom : ℂ) := by
    have hterm : ∀ i : Fin (N + 1), star (w i) * w i =
        ((‖u i‖ ^ 2 : ℝ) : ℂ) + if i = 0 then (1 + 2 * ‖u 0‖ : ℂ) else 0 := by
      intro i
      dsimp only [w]
      by_cases hi : i = 0
      · subst hi
        simp only [↓reduceIte, hωu0]
        rw [star_sub, star_one, Complex.star_def, Complex.conj_ofReal]
        push_cast; ring
      · simp only [hi, ↓reduceIte, sub_zero, add_zero, star_mul]
        calc
          star (u i) * star ω * (ω * u i) = (star ω * ω) * (u i * star (u i)) := by ring
          _ = ((‖u i‖ ^ 2 : ℝ) : ℂ) := by
              rw [hω_u2, one_mul, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hsum_u : ∑ i : Fin (N + 1), ((‖u i‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_sum, hu, Complex.ofReal_one]
    rw [hsum_u]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, denom]
    push_cast; ring
  let H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
    fun i j => (if i = j then 1 else 0) - ((2 / denom : ℝ) : ℂ) * (w i * star (w j))
  have hH_herm : H.conjTranspose = H := by
    ext i j
    rw [Matrix.conjTranspose_apply]
    dsimp only [H]
    simp only [star_sub, star_mul, star_star]
    rw [Complex.star_def, Complex.conj_ofReal]
    by_cases hij : j = i
    · subst hij; simp [mul_comm]
    · simp [hij, Ne.symm hij, mul_comm]
  have hH_sq : H * H = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    dsimp only [H]
    have hterm : ∀ k : Fin (N + 1),
        ((if i = k then (1 : ℂ) else 0) - ((2 / denom : ℝ) : ℂ) * (w i * star (w k))) *
          ((if k = j then (1 : ℂ) else 0) - ((2 / denom : ℝ) : ℂ) * (w k * star (w j))) =
        (if i = k ∧ k = j then 1 else 0) -
        ((2 / denom : ℝ) : ℂ) * ((if i = k then w k * star (w j) else 0) +
          (if k = j then w i * star (w k) else 0)) +
        (((2 / denom : ℝ) : ℂ) ^ 2 * (w i * star (w j))) * (star (w k) * w k) := by
      intro k
      by_cases hik : i = k
      · subst hik
        by_cases hkj : i = j
        · subst hkj; simp; ring
        · simp [hkj]; ring
      · by_cases hkj : k = j
        · subst hkj; simp [hik]; ring
        · simp [hik, hkj]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_add_distrib, hw_sq]
    have h1 : ∑ k : Fin (N + 1), (if i = k ∧ k = j then (1 : ℂ) else 0) = if i = j then 1 else 0 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Ne.symm hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    have h2 : ∑ k : Fin (N + 1), (if i = k then w k * star (w j) else 0) = w i * star (w j) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Ne.symm hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    have h3 : ∑ k : Fin (N + 1), (if k = j then w i * star (w k) else 0) = w i * star (w j) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [h1, h2, h3]
    have hcancel : (((2 / denom : ℝ) : ℂ) ^ 2 * (w i * star (w j))) * (denom : ℂ) =
        ((2 / denom : ℝ) : ℂ) * (w i * star (w j) + w i * star (w j)) := by
      push_cast; field_simp [hdenom_ne]; ring
    rw [hcancel]; ring
  let U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := (star ω) • H
  refine ⟨U, ?_, ?_, ?_⟩
  · have hUc : U.conjTranspose = ω • H := by
      dsimp only [U]
      rw [Matrix.conjTranspose_smul, star_star, hH_herm]
    rw [hUc, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hω_u2, one_smul, hH_sq]
  · have hUc : U.conjTranspose = ω • H := by
      dsimp only [U]
      rw [Matrix.conjTranspose_smul, star_star, hH_herm]
    rw [hUc, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hω_u, one_smul, hH_sq]
  · intro i
    rw [show U i 0 = star ω * H i 0 from rfl]
    dsimp only [H]
    rw [hw0, Complex.star_def, Complex.conj_ofReal]
    have hcoef : ((2 / denom : ℝ) : ℂ) * (w i * ((-(1 + ‖u 0‖) : ℝ) : ℂ)) = -w i := by
      dsimp only [denom]
      have h1_ne : (1 : ℂ) + (‖u 0‖ : ℂ) ≠ 0 := by
        have : (0 : ℝ) < 1 + ‖u 0‖ := by linarith [norm_nonneg (u 0)]
        have hne : ((1 + ‖u 0‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt this)
        push_cast at hne; exact hne
      push_cast; field_simp [h1_ne]
    rw [hcoef]
    dsimp only [w]
    calc
      star ω * ((if i = 0 then (1 : ℂ) else 0) - -(ω * u i - if i = 0 then 1 else 0)) =
          (star ω * ω) * u i := by ring
      _ = u i := by rw [hω_u2, one_mul]

private theorem schur_inequality_fin_b21 :
    ∀ (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ),
      ∃ lam : Fin N → ℂ,
        A.charpoly = ∏ i : Fin N, (Polynomial.X - Polynomial.C (lam i)) ∧
        ∑ i : Fin N, ‖lam i‖ ^ 2 ≤ frobNormSq A
  | 0, _ => by
      refine ⟨fun i => i.elim0, ?_, by simp [frobNormSq]⟩
      unfold Matrix.charpoly
      simp
  | N + 1, A => by
      -- Step 1: Find an eigenvalue λ₀ of A via Complex.exists_root!
      have hdeg : (0 : WithBot ℕ) < A.charpoly.degree := by
        rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic A).ne_zero,
          Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
        exact WithBot.coe_lt_coe.2 (Nat.succ_pos N)
      rcases Complex.exists_root hdeg with ⟨lam0, hlam0⟩
      have hdet0 : (Matrix.scalar (Fin (N + 1)) lam0 - A).det = 0 := by
        rw [← Matrix.eval_charpoly]; exact hlam0
      rcases Matrix.exists_mulVec_eq_zero_iff.2 hdet0 with ⟨v, hv_ne, hv_eq⟩
      have hAv : Matrix.mulVec A v = lam0 • v := by
        ext i
        have h0 := congrFun hv_eq i
        simp only [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply, Matrix.mulVec_diagonal,
          Pi.zero_apply, sub_eq_zero] at h0
        exact h0.symm
      -- Step 2: Normalize v to unit vector u with ∑ ‖u i‖² = 1!
      set nv2 : ℝ := ∑ i : Fin (N + 1), ‖v i‖ ^ 2
      have hnv2_pos : 0 < nv2 := by
        have hex : ∃ i : Fin (N + 1), v i ≠ 0 := by
          by_contra hall; push Not at hall; exact hv_ne (funext hall)
        rcases hex with ⟨i0, hi0⟩
        have hpos : 0 < ‖v i0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hi0)
        have hle := Finset.single_le_sum (f := fun i : Fin (N + 1) => ‖v i‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i0)
        linarith
      let u : Fin (N + 1) → ℂ := fun i => ((1 / Real.sqrt nv2 : ℝ) : ℂ) * v i
      have hu_norm : ∑ i : Fin (N + 1), ‖u i‖ ^ 2 = 1 := by
        have hterm : ∀ i : Fin (N + 1), ‖u i‖ ^ 2 = (1 / nv2) * ‖v i‖ ^ 2 := fun i => by
          dsimp only [u]
          rw [norm_mul, mul_pow, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), div_pow, one_pow,
            Real.sq_sqrt (le_of_lt hnv2_pos)]
        simp_rw [hterm, ← Finset.mul_sum]
        exact one_div_mul_cancel (ne_of_gt hnv2_pos)
      have hAu : Matrix.mulVec A u = lam0 • u := by
        ext i
        have h1 := congrFun hAv i
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, u] at h1 ⊢
        calc
          ∑ j : Fin (N + 1), A i j * (((1 / Real.sqrt nv2 : ℝ) : ℂ) * v j) =
              ((1 / Real.sqrt nv2 : ℝ) : ℂ) * ∑ j : Fin (N + 1), A i j * v j := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ = ((1 / Real.sqrt nv2 : ℝ) : ℂ) * (lam0 * v i) := by rw [h1]
          _ = lam0 * (((1 / Real.sqrt nv2 : ℝ) : ℂ) * v i) := by ring
      -- Step 3: Householder unitary extension U with first column u!
      rcases householder_unitary_extension_b21 u hu_norm with ⟨U, hU1, hU2, hUcol0⟩
      let B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := U.conjTranspose * A * U
      have hB_col0 : ∀ i : Fin (N + 1), B i 0 = if i = 0 then lam0 else 0 := by
        intro i
        dsimp only [B]
        rw [Matrix.mul_assoc, Matrix.mul_apply]
        have hAU0 : ∀ k : Fin (N + 1), (A * U) k 0 = lam0 * u k := fun k => by
          rw [Matrix.mul_apply]
          simp_rw [hUcol0]
          exact congrFun hAu k
        simp_rw [hAU0]
        have hfactor : ∑ k : Fin (N + 1), U.conjTranspose i k * (lam0 * u k) =
            lam0 * (U.conjTranspose * U) i 0 := by
          rw [Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by rw [hUcol0 k]; ring
        rw [hfactor, hU2, Matrix.one_apply]
        by_cases hi : i = 0 <;> simp [hi]
      -- Step 4: Block upper triangular charpoly split & Frobenius preservation!
      have hchar_eq : A.charpoly = B.charpoly := by
        have hmul : A * U = U * B := by
          dsimp only [B]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU1, Matrix.one_mul]
        have hUdet : U.det ≠ 0 := by
          intro h0
          have h1 := congrArg Matrix.det hU1
          rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
          exact zero_ne_one h1
        exact Matrix.charpoly_eq_of_mul_eq_mul hUdet hmul
      let B' : Matrix (Fin N) (Fin N) ℂ := fun i j => B i.succ j.succ
      have hchar_split : B.charpoly = (Polynomial.X - Polynomial.C lam0) * B'.charpoly := by
        unfold Matrix.charpoly
        have htri := Matrix.twoBlockTriangular_det (Matrix.charmatrix B)
          (fun i : Fin (N + 1) => i = 0)
          (fun i hi j hj => by
            subst hj
            rw [charmatrix_apply_b21]
            simp only [hi, ↓reduceIte, zero_sub]
            rw [hB_col0 i]
            simp [hi])
        rw [htri]
        congr 1
        · trans (B.charmatrix 0 0)
          · convert Matrix.det_unique (B.charmatrix.toSquareBlockProp fun i : Fin (N + 1) => i = 0); rfl
          · rw [charmatrix_apply_b21]
            simp [hB_col0 0]
        · let es : Fin N ≃ {i : Fin (N + 1) // ¬ i = 0} :=
            ⟨fun i => ⟨i.succ, Fin.succ_ne_zero i⟩,
             fun x => x.val.pred x.property,
             fun i => Fin.pred_succ i,
             fun ⟨i, hi⟩ => Subtype.ext (Fin.succ_pred i hi)⟩
          rw [← Matrix.det_reindex_self es.symm]
          refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
          change B.charmatrix i.succ j.succ = B'.charmatrix i j
          rw [charmatrix_apply_b21, charmatrix_apply_b21]
          simp only [Fin.succ_inj, B']
      have hfrob_eq : frobNormSq B = frobNormSq A := by
        have hU2' : U.conjTranspose * U.conjTranspose.conjTranspose = 1 := by
          rw [Matrix.conjTranspose_conjTranspose]; exact hU2
        have hU1' : U.conjTranspose.conjTranspose * U.conjTranspose = 1 := by
          rw [Matrix.conjTranspose_conjTranspose]; exact hU1
        simpa [B, Matrix.conjTranspose_conjTranspose] using
          frobNormSq_unitary_conj_b21 U.conjTranspose A hU2' hU1'
      have hfrob_ge : ‖lam0‖ ^ 2 + frobNormSq B' ≤ frobNormSq B := by
        unfold frobNormSq
        rw [Fin.sum_univ_succ]
        have hrow0 : ‖lam0‖ ^ 2 ≤ ∑ j : Fin (N + 1), ‖B 0 j‖ ^ 2 := by
          rw [Fin.sum_univ_succ, hB_col0 0]
          simp only [↓reduceIte]
          have hnn : 0 ≤ ∑ j : Fin N, ‖B 0 j.succ‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          linarith
        have hrest : ∑ i : Fin N, ∑ j : Fin N, ‖B' i j‖ ^ 2 ≤
            ∑ i : Fin N, ∑ j : Fin (N + 1), ‖B i.succ j‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Fin.sum_univ_succ]
          have hnn : 0 ≤ ‖B i.succ 0‖ ^ 2 := sq_nonneg _
          linarith
        linarith
      -- Step 5: Apply induction hypothesis to B' : Matrix (Fin N) (Fin N) ℂ!
      rcases schur_inequality_fin_b21 N B' with ⟨lam', hchar', hschur'⟩
      refine ⟨Fin.cons lam0 lam', ?_, ?_⟩
      · rw [hchar_eq, hchar_split, hchar', Fin.prod_univ_succ]
        simp
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        linarith

/-! ## §1. `4`-Line Non-Commutative Exact Characteristic Polynomial Factorization (`[KN3A]`) -/

/--
**§1 (`[KN3A]`): Universal `4`-Line Non-Commutative Exact Characteristic Polynomial Factorization
of `Q_{p, L, M, c}(φ)` into `(p / (p + 1)) C_{p, M, c}(φ)` and `U₂` (Full, `V_0`, & `V_⊥`).**

For ALL `p ≥ 2`, `L ≥ 2`, `M ≥ 1` with `gcd(M, 2 p) = 1`, ALL `c : ℤ`, and ALL `φ : ℂ`:
1. **Exact Full Charpoly Factorization**:
   `charpoly(Q_{p, L, M, c}(φ)) = charpoly((p/(p+1)) • C_{p, M, c}(φ)) * ∏_{r = 1}^{L - 1} charpoly((p/(p+1)) ζ_L^r • U₂)`.
2. **Exact Pointwise Determinant Formula (`∀ λ : ℂ`)**:
   `det(λ I_{L M} - Q_{p, L, M, c}(φ)) = det(λ I_M - q C_{p, M, c}(φ)) * det(∑_{k = 0}^{L - 1} λ^{L - 1 - k} (q U₂)^k)`.
3. **Exact `V_0` Fiber Charpoly & Exact `V_⊥` (`L(M - 1) × L(M - 1)`) Charpoly Factorization**:
   `charpoly(Q_perp(φ)) = charpoly(q • C_perp(φ)) * ∏_{r = 1}^{L - 1} charpoly((q ζ_L^r) • U₂_perp)`.
4. **Zero-Loss Exact Spectrum & Spectral-Radius Transfer**:
   Every circle eigenvalue has exact modulus `‖λ‖ = p / (p + 1) < 1`, so any spectral-radius bound
   `R` on `C_{p, M, c}(φ)` (resp. `C_perp(φ)`) transfers immediately to `max (p/(p+1)) ((p/(p+1)) R)`
   on `Q_{p, L, M, c}(φ)` (resp. `Q_perp(φ)`)!
-/
theorem universal_all_prime_exact_charpoly_factorization_Q_into_C_and_U2
    {p L M : ℕ} [NeZero L] [NeZero M] (hp : 2 ≤ p) (hL : 2 ≤ L)
    (hcop : Nat.Coprime M (2 * p)) (c : ℤ) (φ : ℂ) :
    let q : ℂ := (p : ℂ) / ((p : ℂ) + 1)
    let r0 : Fin L := ⟨0, NeZero.pos L⟩
    -- (1) Exact full characteristic polynomial factorization over ℂ[X]
    ((markovOpQMat p L M c φ).charpoly =
      (q • transferOpCMat p M c φ).charpoly *
        ∏ r ∈ (Finset.univ : Finset (Fin L)).erase r0,
          ((q * rootOfUnity L r.val) • doublingPermMat M).charpoly) ∧
    -- (2) Exact pointwise determinant formula with geometric matrix sum ∑ lam^{L-1-k} (q U₂)^k
    (∀ lam : ℂ,
      (Matrix.scalar (Fin L × ZMod M) lam - markovOpQMat p L M c φ).det =
        (Matrix.scalar (ZMod M) lam - q • transferOpCMat p M c φ).det *
          (∑ k : Fin L, (lam ^ (L - 1 - k.val)) • ((q • doublingPermMat M) ^ k.val)).det) ∧
    -- (3) Exact V_0 fiber charpoly AND exact V_⊥ charpoly factorization
    (((fiberQMat p L φ).charpoly =
        (Polynomial.X - Polynomial.C (((p : ℂ) + φ) / ((p : ℂ) + 1))) *
          ∏ r ∈ (Finset.univ : Finset (Fin L)).erase r0,
            (Polynomial.X - Polynomial.C (q * rootOfUnity L r.val))) ∧
      (perpSubMat (markovOpQMat p L M c φ)).charpoly =
        (q • perpSubMat1D (transferOpCMat p M c φ)).charpoly *
          ∏ r ∈ (Finset.univ : Finset (Fin L)).erase r0,
            ((q * rootOfUnity L r.val) • perpSubMat1D (doublingPermMat M)).charpoly) ∧
    -- (4) Zero-loss spectrum & spectral-radius transfer: every circle eigenvalue has exact modulus p/(p+1)
    ((∀ r : Fin L, ∀ lam : ℂ,
        (Matrix.scalar (ZMod M) lam - (q * rootOfUnity L r.val) • doublingPermMat M).det = 0 →
          ‖lam‖ = (p : ℝ) / ((p : ℝ) + 1)) ∧
      (∀ R : ℝ,
        (∀ μ : ℂ, (Matrix.scalar (ZMod M) μ - transferOpCMat p M c φ).det = 0 → ‖μ‖ ≤ R) →
        ∀ lam : ℂ, (Matrix.scalar (Fin L × ZMod M) lam - markovOpQMat p L M c φ).det = 0 →
          ‖lam‖ ≤ max ((p : ℝ) / ((p : ℝ) + 1)) (((p : ℝ) / ((p : ℝ) + 1)) * R))) := by
  dsimp only
  set q : ℂ := (p : ℂ) / ((p : ℂ) + 1)
  let r0 : Fin L := ⟨0, NeZero.pos L⟩
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hp1_ne : (p : ℂ) + 1 ≠ 0 := by
    have : (0 : ℝ) < (p : ℝ) + 1 := by positivity
    exact_mod_cast ne_of_gt this
  have hq_norm : ‖q‖ = (p : ℝ) / ((p : ℝ) + 1) := by
    dsimp only [q]
    have hrew : (p : ℂ) / ((p : ℂ) + 1) = Complex.ofReal ((p : ℝ) / ((p : ℝ) + 1)) := by
      push_cast; rfl
    rw [hrew, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hfull :
      (markovOpQMat p L M c φ).charpoly =
        (q • transferOpCMat p M c φ).charpoly *
          ∏ r ∈ (Finset.univ : Finset (Fin L)).erase r0,
            ((q * rootOfUnity L r.val) • doublingPermMat M).charpoly :=
    charpoly_Q_factorization_core_b21 (p := p) (L := L) (M := M) (by omega) hL c φ
  have hfib :
      (fiberQMat p L φ).charpoly =
        (Polynomial.X - Polynomial.C (((p : ℂ) + φ) / ((p : ℂ) + 1))) *
          ∏ r ∈ (Finset.univ : Finset (Fin L)).erase r0,
            (Polynomial.X - Polynomial.C (q * rootOfUnity L r.val)) :=
    charpoly_fiberQ_exact_b21 (p := p) (L := L) (by omega) hL φ
  -- (2) Pointwise determinant formula
  have hpt_det : ∀ lam : ℂ,
      (Matrix.scalar (Fin L × ZMod M) lam - markovOpQMat p L M c φ).det =
        (Matrix.scalar (ZMod M) lam - q • transferOpCMat p M c φ).det *
          (∑ k : Fin L, (lam ^ (L - 1 - k.val)) • ((q • doublingPermMat M) ^ k.val)).det := by
    intro lam
    have hev := congrArg (Polynomial.eval lam) hfull
    simp only [Matrix.eval_charpoly, Polynomial.eval_mul, Polynomial.eval_prod] at hev
    rw [hev]
    congr 1
    rw [← geom_poly_rootOfUnity_det_b21 (L := L) (by omega) lam (q • doublingPermMat M)]
    refine Finset.prod_congr rfl fun r _ => ?_
    congr 1
    ext i j
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  -- (3) Exact V_⊥ charpoly factorization!
  have hperp_char :
      (perpSubMat (markovOpQMat p L M c φ)).charpoly =
        (q • perpSubMat1D (transferOpCMat p M c φ)).charpoly *
          ∏ r ∈ (Finset.univ : Finset (Fin L)).erase r0,
            ((q * rootOfUnity L r.val) • perpSubMat1D (doublingPermMat M)).charpoly := by
    have hds := permMat_doublyStoch_b21 hcop c
    have hU2_blk := doublyStoch_dft_block_b21 (doublingPermMat M) hds.1 hds.2.1
    have hUodd_blk := doublyStoch_dft_block_b21 (oddBranchPermMat p M c) hds.2.2.1 hds.2.2.2
    -- Split (q • C(φ)).charpoly into (X - C ((p + φ)/(p+1))) * (q • perpSubMat1D C(φ)).charpoly!
    have hC_split :
        (q • transferOpCMat p M c φ).charpoly =
          (Polynomial.X - Polynomial.C (((p : ℂ) + φ) / ((p : ℂ) + 1))) *
            (q • perpSubMat1D (transferOpCMat p M c φ)).charpoly := by
      have hconj :
          dftMat M * (q • transferOpCMat p M c φ) * (dftMat M).conjTranspose =
            q • (dftMat M * doublingPermMat M * (dftMat M).conjTranspose +
              (φ / (p : ℂ)) • (dftMat M * oddBranchPermMat p M c * (dftMat M).conjTranspose)) := by
        unfold transferOpCMat
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
      have h00 : (dftMat M * (q • transferOpCMat p M c φ) * (dftMat M).conjTranspose) 0 0 =
          ((p : ℂ) + φ) / ((p : ℂ) + 1) := by
        rw [hconj]
        simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, hU2_blk.1, hUodd_blk.1, mul_one]
        dsimp only [q]; field_simp [hp_ne, hp1_ne]
      have h0r : ∀ r : ZMod M, r ≠ 0 →
          (dftMat M * (q • transferOpCMat p M c φ) * (dftMat M).conjTranspose) 0 r = 0 := by
        intro r hr; rw [hconj]
        simp [hU2_blk.2.1 r hr, hUodd_blk.2.1 r hr]
      have hr0 : ∀ r : ZMod M, r ≠ 0 →
          (dftMat M * (q • transferOpCMat p M c φ) * (dftMat M).conjTranspose) r 0 = 0 := by
        intro r hr; rw [hconj]
        simp [hU2_blk.2.2 r hr, hUodd_blk.2.2 r hr]
      have hs := charpoly_V0_Vperp_split_1D_b21 (q • transferOpCMat p M c φ)
        (((p : ℂ) + φ) / ((p : ℂ) + 1)) h00 h0r hr0
      have hp_eq : perpSubMat1D (q • transferOpCMat p M c φ) =
          q • perpSubMat1D (transferOpCMat p M c φ) := by
        ext r s; simp [perpSubMat1D]
      rwa [hp_eq] at hs
    -- Split ((q * ζ^r) • U₂).charpoly into (X - C (q * ζ^r)) * ((q * ζ^r) • perpSubMat1D U₂).charpoly!
    have hU2_split : ∀ r : Fin L,
        ((q * rootOfUnity L r.val) • doublingPermMat M).charpoly =
          (Polynomial.X - Polynomial.C (q * rootOfUnity L r.val)) *
            ((q * rootOfUnity L r.val) • perpSubMat1D (doublingPermMat M)).charpoly := by
      intro r
      have hconj :
          dftMat M * ((q * rootOfUnity L r.val) • doublingPermMat M) * (dftMat M).conjTranspose =
            (q * rootOfUnity L r.val) • (dftMat M * doublingPermMat M * (dftMat M).conjTranspose) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul]
      have hs := charpoly_V0_Vperp_split_1D_b21 ((q * rootOfUnity L r.val) • doublingPermMat M)
        (q * rootOfUnity L r.val)
        (by rw [hconj]; simp [hU2_blk.1])
        (fun s hs => by rw [hconj]; simp [hU2_blk.2.1 s hs])
        (fun s hs => by rw [hconj]; simp [hU2_blk.2.2 s hs])
      have hp_eq : perpSubMat1D ((q * rootOfUnity L r.val) • doublingPermMat M) =
          (q * rootOfUnity L r.val) • perpSubMat1D (doublingPermMat M) := by
        ext a b; simp [perpSubMat1D]
      rwa [hp_eq] at hs
    have hQ_split := charpoly_Q_V0_Vperp_split_b21 (p := p) (L := L) hcop c φ
    rw [hQ_split, hfib] at hfull
    rw [hC_split] at hfull
    simp_rw [hU2_split, Finset.prod_mul_distrib] at hfull
    have hrearr :
        (Polynomial.X - Polynomial.C (((p : ℂ) + φ) / ((p : ℂ) + 1))) *
            (q • perpSubMat1D (transferOpCMat p M c φ)).charpoly *
            ((∏ r ∈ (Finset.univ : Finset (Fin L)).erase r0,
                (Polynomial.X - Polynomial.C (q * rootOfUnity L r.val))) *
              ∏ r ∈ (Finset.univ : Finset (Fin L)).erase r0,
                ((q * rootOfUnity L r.val) • perpSubMat1D (doublingPermMat M)).charpoly) =
          ((Polynomial.X - Polynomial.C (((p : ℂ) + φ) / ((p : ℂ) + 1))) *
              ∏ r ∈ (Finset.univ : Finset (Fin L)).erase r0,
                (Polynomial.X - Polynomial.C (q * rootOfUnity L r.val))) *
            ((q • perpSubMat1D (transferOpCMat p M c φ)).charpoly *
              ∏ r ∈ (Finset.univ : Finset (Fin L)).erase r0,
                ((q * rootOfUnity L r.val) • perpSubMat1D (doublingPermMat M)).charpoly) := by
      ring
    rw [hrearr] at hfull
    have hfib_ne :
        (Polynomial.X - Polynomial.C (((p : ℂ) + φ) / ((p : ℂ) + 1))) *
            ∏ r ∈ (Finset.univ : Finset (Fin L)).erase r0,
              (Polynomial.X - Polynomial.C (q * rootOfUnity L r.val)) ≠ 0 := by
      rw [← hfib]; exact (Matrix.charpoly_monic _).ne_zero
    exact mul_left_cancel₀ hfib_ne hfull
  -- (4) Exact circle-eigenvalue modulus = p/(p+1) & spectral-radius transfer!
  have hcircle : ∀ r : Fin L, ∀ lam : ℂ,
      (Matrix.scalar (ZMod M) lam - (q * rootOfUnity L r.val) • doublingPermMat M).det = 0 →
        ‖lam‖ = (p : ℝ) / ((p : ℝ) + 1) := by
    intro r lam hdet0
    rcases Matrix.exists_mulVec_eq_zero_iff.2 hdet0 with ⟨v, hv_ne, hv_eq⟩
    have hv_eig : Matrix.mulVec (doublingPermMat M) v =
        ((q * rootOfUnity L r.val)⁻¹ * lam) • v := by
      ext n
      have h0 := congrFun hv_eq n
      simp only [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply, Matrix.mulVec_diagonal,
        Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero] at h0
      have hqr_ne : q * rootOfUnity L r.val ≠ 0 := by
        have h1 : q ≠ 0 := div_ne_zero hp_ne hp1_ne
        have h2 : rootOfUnity L r.val ≠ 0 := by
          intro hz; have := rootOfUnity_norm_b21 L r.val; rw [hz, norm_zero] at this; norm_num at this
        exact mul_ne_zero h1 h2
      have h1 := congrArg ((q * rootOfUnity L r.val)⁻¹ * ·) h0.symm
      rw [← mul_assoc, inv_mul_cancel₀ hqr_ne, one_mul] at h1
      simpa [mul_assoc] using h1
    -- U₂ is unitary so ‖U₂ v‖₂² = ‖v‖₂²!
    have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop).1.symm
    have hnorm_eq : ∑ n : ZMod M, ‖Matrix.mulVec (doublingPermMat M) v n‖ ^ 2 =
        ∑ n : ZMod M, ‖v n‖ ^ 2 := by
      have hpt : ∀ n : ZMod M, Matrix.mulVec (doublingPermMat M) v n = v (2 * n) := fun n => by
        simp [Matrix.mulVec, dotProduct, doublingPermMat]
      simp_rw [hpt]
      have hu2 : IsUnit (2 : ZMod M) := by simpa using isUnit_natCast_of_coprime_b21 (a := 2) hcop2
      let e : ZMod M ≃ ZMod M :=
        ⟨fun n => 2 * n, fun n => ((hu2.unit⁻¹ : (ZMod M)ˣ) : ZMod M) * n,
         fun n => by dsimp only; rw [← mul_assoc]; simp,
         fun n => by dsimp only; rw [← mul_assoc]; simp⟩
      exact Fintype.sum_equiv e (fun n => ‖v (2 * n)‖ ^ 2) (fun m => ‖v m‖ ^ 2) (fun _ => rfl)
    have hnorm_eig : ∑ n : ZMod M, ‖Matrix.mulVec (doublingPermMat M) v n‖ ^ 2 =
        ‖(q * rootOfUnity L r.val)⁻¹ * lam‖ ^ 2 * ∑ n : ZMod M, ‖v n‖ ^ 2 := by
      simp_rw [hv_eig, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
    have hnv_pos : 0 < ∑ n : ZMod M, ‖v n‖ ^ 2 := by
      have hex : ∃ n : ZMod M, v n ≠ 0 := by
        by_contra hall; push Not at hall; exact hv_ne (funext hall)
      rcases hex with ⟨n0, hn0⟩
      have hpos : 0 < ‖v n0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hn0)
      have hle := Finset.single_le_sum (f := fun n : ZMod M => ‖v n‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ n0)
      linarith
    have hsq1 : ‖(q * rootOfUnity L r.val)⁻¹ * lam‖ ^ 2 = 1 := by
      have hmul : (‖(q * rootOfUnity L r.val)⁻¹ * lam‖ ^ 2 - 1) * ∑ n : ZMod M, ‖v n‖ ^ 2 = 0 := by
        linarith [hnorm_eq, hnorm_eig]
      have := (mul_eq_zero.1 hmul).resolve_right (ne_of_gt hnv_pos)
      linarith
    have h1 : ‖(q * rootOfUnity L r.val)⁻¹ * lam‖ = 1 := by
      nlinarith [norm_nonneg ((q * rootOfUnity L r.val)⁻¹ * lam)]
    rw [norm_mul, norm_inv, norm_mul, hq_norm, rootOfUnity_norm_b21, mul_one] at h1
    have hqp_pos : (0 : ℝ) < (p : ℝ) / ((p : ℝ) + 1) := by positivity
    have := congrArg (((p : ℝ) / ((p : ℝ) + 1)) * ·) h1
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hqp_pos), one_mul, mul_one] at this
    exact this
  have hspec_transfer :
      ∀ R : ℝ,
        (∀ μ : ℂ, (Matrix.scalar (ZMod M) μ - transferOpCMat p M c φ).det = 0 → ‖μ‖ ≤ R) →
        ∀ lam : ℂ, (Matrix.scalar (Fin L × ZMod M) lam - markovOpQMat p L M c φ).det = 0 →
          ‖lam‖ ≤ max ((p : ℝ) / ((p : ℝ) + 1)) (((p : ℝ) / ((p : ℝ) + 1)) * R) := by
    intro R hR lam hdet0
    have hev := congrArg (Polynomial.eval lam) hfull
    simp only [Matrix.eval_charpoly, Polynomial.eval_mul, Polynomial.eval_prod] at hev
    rw [hdet0] at hev
    rcases mul_eq_zero.1 hev.symm with hC0 | hP0
    · -- Case 1: det(lam I - q C) = 0 ⇒ μ = q⁻¹ lam is an eigenvalue of C!
      have hq_ne : q ≠ 0 := div_ne_zero hp_ne hp1_ne
      have hdetC : (Matrix.scalar (ZMod M) (q⁻¹ * lam) - transferOpCMat p M c φ).det = 0 := by
        have hsmul : Matrix.scalar (ZMod M) lam - q • transferOpCMat p M c φ =
            q • (Matrix.scalar (ZMod M) (q⁻¹ * lam) - transferOpCMat p M c φ) := by
          ext n m
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
            smul_eq_mul, mul_sub]
          by_cases hnm : n = m
          · subst hnm; simp [← mul_assoc, mul_inv_cancel₀ hq_ne]
          · simp [hnm]
        rw [hsmul, Matrix.det_smul] at hC0
        exact (mul_eq_zero.1 hC0).resolve_left (pow_ne_zero _ hq_ne)
      have hμ := hR (q⁻¹ * lam) hdetC
      rw [norm_mul, norm_inv, hq_norm] at hμ
      have hqp_pos : (0 : ℝ) < (p : ℝ) / ((p : ℝ) + 1) := by positivity
      have hle : ‖lam‖ ≤ ((p : ℝ) / ((p : ℝ) + 1)) * R := by
        have hmul := mul_le_mul_of_nonneg_left hμ (le_of_lt hqp_pos)
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hqp_pos), one_mul] at hmul
        exact hmul
      exact le_trans hle (le_max_right _ _)
    · -- Case 2: ∃ r ≠ 0, det(lam I - q ζ^r U₂) = 0 ⇒ ‖lam‖ = p/(p+1)!
      rcases Finset.prod_eq_zero_iff.1 hP0 with ⟨r, _, hr0⟩
      rw [hcircle r lam hr0]
      exact le_max_left _ _
  exact ⟨hfull, hpt_det, ⟨hfib, hperp_char⟩, ⟨hcircle, hspec_transfer⟩⟩

/-! ## §1B. Simultaneous `φ`-Independent Unimodular Block Triangularization & Exact `1D + 2D + 3D` Floquet Monodromy Spectral Reduction (`[KO3]`) -/

private theorem list_prod_map_conj_b21 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Pinv : Matrix ι ι ℂ) (hPP : P * Pinv = 1) (hPP' : Pinv * P = 1)
    (f : ℂ → Matrix ι ι ℂ) (φs : List ℂ) :
    P * (φs.map f).prod * Pinv = (φs.map fun ψ => P * f ψ * Pinv).prod := by
  induction φs with
  | nil => simp [hPP]
  | cons ψ rest ih =>
      simp only [List.map_cons, List.prod_cons]
      calc
        P * (f ψ * (rest.map f).prod) * Pinv =
            (P * f ψ) * (Pinv * P) * ((rest.map f).prod * Pinv) := by
              rw [hPP', Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (P * f ψ * Pinv) * (P * (rest.map f).prod * Pinv) := by
              simp only [Matrix.mul_assoc]
        _ = (P * f ψ * Pinv) * (rest.map fun ψ => P * f ψ * Pinv).prod := by rw [ih]

/--
**§1B (`[KO3]`): Universal `φ`-Independent Unimodular Block-Triangularization & Exact `1D + 2D + 3D`
Floquet Monodromy Characteristic Polynomial Factorization and Spectral-Radius Reduction.**

ONE single fixed `φ`-independent invertible matrix `P = E_L D` simultaneously conjugates
`Q_{p, L, M, c}(φ)` to exact block lower-triangular form with top-left block `q • C_{p, M, c}(φ)`
and `φ`-independent bottom-right block for **EVERY `φ : ℂ`**. Consequently, for **EVERY** finite
Floquet sequence `φs : List ℂ` of ANY length `k = φs.length` (covering ALL `1D`, `2D`, and `3D`
Floquet monodromy products, even non-unit phases and Lock A!):
1. **Exact All-`k` Floquet Monodromy Charpoly Factorization**:
   `charpoly((φs.map Q).prod) = charpoly(q^k • (φs.map C).prod) * ∏_{r = 1}^{L - 1} charpoly((q ζ_L^r)^k • U₂^k)`;
2. **Exact Circle Eigenvalue Modulus**: Every eigenvalue of `(q ζ_L^r)^k • U₂^k` has EXACT modulus
   `(p / (p + 1))^k`;
3. **Exact `1D + 2D + 3D` Floquet Spectral-Radius Reduction**: Any spectral-radius bound `R` on
   the `M × M` Floquet monodromy `(φs.map C).prod` transfers immediately at ZERO loss to
   `max ((p/(p+1))^k) (((p/(p+1))^k) * R)` on the `L M × L M` Markov monodromy `(φs.map Q).prod`!
-/
theorem universal_all_prime_exact_floquet_monodromy_charpoly_and_spectral_reduction
    {p L M : ℕ} [NeZero L] [NeZero M] (hp : 2 ≤ p) (hL : 2 ≤ L)
    (hcop : Nat.Coprime M (2 * p)) (c : ℤ) (φs : List ℂ) :
    let q : ℂ := (p : ℂ) / ((p : ℂ) + 1)
    let k : ℕ := φs.length
    let r0 : Fin L := ⟨0, NeZero.pos L⟩
    -- (1) Exact all-k Floquet monodromy characteristic polynomial factorization over ℂ[X]
    (((φs.map (markovOpQMat p L M c)).prod).charpoly =
      ((q ^ k) • (φs.map (transferOpCMat p M c)).prod).charpoly *
        ∏ r ∈ (Finset.univ : Finset (Fin L)).erase r0,
          (((q * rootOfUnity L r.val) ^ k) • (doublingPermMat M ^ k)).charpoly) ∧
    -- (2) Exact circle-eigenvalue modulus (p / (p + 1))^k for ALL r and k
    (∀ r : Fin L, ∀ lam : ℂ,
      (Matrix.scalar (ZMod M) lam - ((q * rootOfUnity L r.val) ^ k) • (doublingPermMat M ^ k)).det = 0 →
        ‖lam‖ = ((p : ℝ) / ((p : ℝ) + 1)) ^ k) ∧
    -- (3) Zero-loss 1D + 2D + 3D Floquet monodromy spectral-radius transfer
    (∀ R : ℝ,
      (∀ μ : ℂ, (Matrix.scalar (ZMod M) μ - (φs.map (transferOpCMat p M c)).prod).det = 0 → ‖μ‖ ≤ R) →
      ∀ lam : ℂ, (Matrix.scalar (Fin L × ZMod M) lam - (φs.map (markovOpQMat p L M c)).prod).det = 0 →
        ‖lam‖ ≤ max (((p : ℝ) / ((p : ℝ) + 1)) ^ k) ((((p : ℝ) / ((p : ℝ) + 1)) ^ k) * R)) := by
  dsimp only
  set q : ℂ := (p : ℂ) / ((p : ℂ) + 1)
  set k : ℕ := φs.length
  let r0 : Fin L := ⟨0, NeZero.pos L⟩
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hp1_ne : (p : ℂ) + 1 ≠ 0 := by
    have : (0 : ℝ) < (p : ℝ) + 1 := by positivity
    exact_mod_cast ne_of_gt this
  have hq_ne : q ≠ 0 := div_ne_zero hp_ne hp1_ne
  have hq_norm : ‖q‖ = (p : ℝ) / ((p : ℝ) + 1) := by
    dsimp only [q]
    have hrew : (p : ℂ) / ((p : ℂ) + 1) = Complex.ofReal ((p : ℝ) / ((p : ℝ) + 1)) := by
      push_cast; rfl
    rw [hrew, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hgw_cast : ∀ t : ℕ, (geomWeight p t : ℂ) = q ^ t := fun t => by
    unfold geomWeight
    simp only [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_add,
      Complex.ofReal_one, q]
  -- Step 1: Build φ-independent invertible conjugator P = ELc * D and Pinv = Dinv * ERc!
  let D : Matrix (Fin L × ZMod M) (Fin L × ZMod M) ℂ :=
    Matrix.diagonal fun x => q ^ x.1.val
  let Dinv : Matrix (Fin L × ZMod M) (Fin L × ZMod M) ℂ :=
    Matrix.diagonal fun x => (q ^ x.1.val)⁻¹
  have hDDinv : D * Dinv = 1 := by
    ext x y
    dsimp only [D, Dinv]
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp [mul_inv_cancel₀ (pow_ne_zero _ hq_ne)]
    · simp [hxy]
  have hDinvD : Dinv * D = 1 := by
    ext x y
    dsimp only [D, Dinv]
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp [inv_mul_cancel₀ (pow_ne_zero _ hq_ne)]
    · simp [hxy]
  let ELc : Matrix (Fin L × ZMod M) (Fin L × ZMod M) ℂ :=
    fun x y => if x.2 = y.2 ∧ (x.1 = y.1 ∨ x.1.val = 0) then 1 else 0
  let ERc : Matrix (Fin L × ZMod M) (Fin L × ZMod M) ℂ :=
    fun x y => if x.2 = y.2 then (if x.1 = y.1 then 1 else if x.1.val = 0 then -1 else 0) else 0
  have hEL_ER : ELc * ERc = 1 := by
    ext ⟨j, n⟩ ⟨l, m⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
    have hinner : ∀ u : Fin L,
        ∑ v : ZMod M, ELc (j, n) (u, v) * ERc (u, v) (l, m) =
          if n = m then
            (if j = u ∨ j.val = 0 then (1 : ℂ) else 0) *
              (if u = l then 1 else if u.val = 0 then -1 else 0)
          else 0 := fun u => by
      rw [Finset.sum_eq_single n]
      · by_cases hnm : n = m <;> simp [ELc, ERc, hnm]
      · intro v _ hvn; simp [ELc, Ne.symm hvn]
      · intro h; exact absurd (Finset.mem_univ n) h
    simp_rw [hinner]
    by_cases hnm : n = m
    · subst hnm
      simp only [↓reduceIte]
      by_cases hj : j.val = 0
      · simp only [hj, or_true, ↓reduceIte, one_mul]
        by_cases hl : l.val = 0
        · have hjl : j = l := Fin.ext (by omega)
          rw [Finset.sum_eq_single l]
          · simp [hjl]
          · intro u _ hul
            have hu0 : u.val ≠ 0 := fun h => hul (Fin.ext (by omega))
            simp [hul, hu0]
          · intro h; exact absurd (Finset.mem_univ l) h
        · have hjl : j ≠ l := fun h => hl (by rw [← h]; exact hj)
          have hpair : (j, n) ≠ (l, n) := fun h => hjl (congrArg Prod.fst h)
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l)]
          rw [← Finset.add_sum_erase (Finset.univ.erase l) _
            (Finset.mem_erase.2 ⟨hjl, Finset.mem_univ j⟩)]
          have hrest : ∑ u ∈ (Finset.univ.erase l).erase j,
              (if u = l then (1 : ℂ) else if u.val = 0 then -1 else 0) = 0 := by
            refine Finset.sum_eq_zero fun u hu => ?_
            have h1 : u ≠ j := (Finset.mem_erase.1 hu).1
            have h2 : u ≠ l := (Finset.mem_erase.1 (Finset.mem_erase.1 hu).2).1
            have hu0 : u.val ≠ 0 := fun h => h1 (Fin.ext (by omega))
            simp [h2, hu0]
          rw [hrest, add_zero]
          simp [hjl, hj, hpair]
      · simp only [hj, or_false]
        rw [Finset.sum_eq_single j]
        · by_cases hjl : j = l
          · subst hjl; simp
          · have hpair : (j, n) ≠ (l, n) := fun h => hjl (congrArg Prod.fst h)
            simp [hjl, hj, hpair]
        · intro u _ huj; simp [Ne.symm huj]
        · intro h; exact absurd (Finset.mem_univ j) h
    · have hpair : (j, n) ≠ (l, m) := fun h => hnm (congrArg Prod.snd h)
      simp [hnm, hpair]
  have hER_EL : ERc * ELc = 1 := by
    ext ⟨j, n⟩ ⟨l, m⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
    have hinner : ∀ u : Fin L,
        ∑ v : ZMod M, ERc (j, n) (u, v) * ELc (u, v) (l, m) =
          if n = m then
            (if j = u then (1 : ℂ) else if j.val = 0 then -1 else 0) *
              (if u = l ∨ u.val = 0 then 1 else 0)
          else 0 := fun u => by
      rw [Finset.sum_eq_single n]
      · by_cases hnm : n = m <;> simp [ELc, ERc, hnm]
      · intro v _ hvn; simp [ERc, Ne.symm hvn]
      · intro h; exact absurd (Finset.mem_univ n) h
    simp_rw [hinner]
    by_cases hnm : n = m
    · subst hnm
      simp only [↓reduceIte]
      by_cases hj : j.val = 0
      · by_cases hl : l.val = 0
        · have hjl : j = l := Fin.ext (by omega)
          rw [Finset.sum_eq_single j]
          · simp [hjl]
          · intro u _ huj
            have hu0 : u.val ≠ 0 := fun h => huj (Fin.ext (by omega))
            have hul : u ≠ l := fun h => huj (by rw [h, hjl])
            simp [Ne.symm huj, hul, hu0]
          · intro h; exact absurd (Finset.mem_univ j) h
        · have hjl : j ≠ l := fun h => hl (by rw [← h]; exact hj)
          have hpair : (j, n) ≠ (l, n) := fun h => hjl (congrArg Prod.fst h)
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
          rw [← Finset.add_sum_erase (Finset.univ.erase j) _
            (Finset.mem_erase.2 ⟨Ne.symm hjl, Finset.mem_univ l⟩)]
          have hrest : ∑ u ∈ (Finset.univ.erase j).erase l,
              (if j = u then (1 : ℂ) else if j.val = 0 then -1 else 0) *
                (if u = l ∨ u.val = 0 then 1 else 0) = 0 := by
            refine Finset.sum_eq_zero fun u hu => ?_
            have h1 : u ≠ l := (Finset.mem_erase.1 hu).1
            have h2 : u ≠ j := (Finset.mem_erase.1 (Finset.mem_erase.1 hu).2).1
            have hu0 : u.val ≠ 0 := fun h => h2 (Fin.ext (by omega))
            simp [h1, hu0]
          rw [hrest, add_zero]
          simp [hjl, hj, hpair]
      · simp only [hj]
        rw [Finset.sum_eq_single j]
        · by_cases hjl : j = l
          · subst hjl; simp
          · have hpair : (j, n) ≠ (l, n) := fun h => hjl (congrArg Prod.fst h)
            simp [hjl, hj, hpair]
        · intro u _ huj; simp [Ne.symm huj]
        · intro h; exact absurd (Finset.mem_univ j) h
    · have hpair : (j, n) ≠ (l, m) := fun h => hnm (congrArg Prod.snd h)
      simp [hnm, hpair]
  let P : Matrix (Fin L × ZMod M) (Fin L × ZMod M) ℂ := ELc * D
  let Pinv : Matrix (Fin L × ZMod M) (Fin L × ZMod M) ℂ := Dinv * ERc
  have hPPinv : P * Pinv = 1 := by
    dsimp only [P, Pinv]
    calc
      ELc * D * (Dinv * ERc) = ELc * (D * Dinv) * ERc := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDDinv, Matrix.mul_one, hEL_ER]
  have hPinvP : Pinv * P = 1 := by
    dsimp only [P, Pinv]
    calc
      Dinv * ERc * (ELc * D) = Dinv * (ERc * ELc) * D := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hER_EL, Matrix.mul_one, hDinvD]
  have hPdet : P.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hPPinv
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  -- Step 2: Explicit block lower-triangular form of T ψ := P * Q(ψ) * Pinv for EVERY ψ : ℂ!
  let Qtilde : ℂ → Matrix (Fin L × ZMod M) (Fin L × ZMod M) ℂ := fun ψ x y =>
    if x.1.val = 0 then
      (if y.1.val = L - 1 then q * doublingPermMat M x.2 y.2 else 0) +
        (ψ / ((p : ℂ) + 1)) * oddBranchPermMat p M c x.2 y.2
    else
      if y.1.val = x.1.val - 1 then q * doublingPermMat M x.2 y.2 else 0
  have hDQD : ∀ ψ : ℂ, D * markovOpQMat p L M c ψ * Dinv = Qtilde ψ := by
    intro ψ
    have hmul : Qtilde ψ * D = D * markovOpQMat p L M c ψ := by
      ext ⟨j, n⟩ ⟨l, m⟩
      dsimp only [D]
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      dsimp only [Qtilde, markovOpQMat]
      simp only [hgw_cast]
      by_cases hj : j.val = 0
      · simp only [hj, ↓reduceIte, pow_zero, one_mul]
        by_cases hl : l.val = L - 1
        · simp only [hl, ↓reduceIte]
          have hL1 : L = (L - 1) + 1 := by omega
          have hpow : q ^ L = q * q ^ (L - 1) := by
            conv_lhs => rw [hL1]
            rw [pow_succ]; ring
          rw [hpow]; ring
        · simp only [hl, ↓reduceIte, zero_add]; ring
      · simp only [hj, ↓reduceIte]
        by_cases hl : l.val = j.val - 1
        · simp only [hl, ↓reduceIte]
          have hj1 : j.val = (j.val - 1) + 1 := by omega
          have hpow : q ^ j.val = q * q ^ (j.val - 1) := by
            conv_lhs => rw [hj1]
            rw [pow_succ]; ring
          rw [hpow]; ring
        · simp only [hl, ↓reduceIte, zero_mul, mul_zero]
    rw [← hmul, Matrix.mul_assoc, hDDinv, Matrix.mul_one]
  let T : ℂ → Matrix (Fin L × ZMod M) (Fin L × ZMod M) ℂ :=
    fun ψ => P * markovOpQMat p L M c ψ * Pinv
  have hT_eq : ∀ ψ : ℂ, T ψ = ELc * Qtilde ψ * ERc := fun ψ => by
    dsimp only [T, P, Pinv]
    calc
      ELc * D * markovOpQMat p L M c ψ * (Dinv * ERc) =
          ELc * (D * markovOpQMat p L M c ψ * Dinv) * ERc := by simp only [Matrix.mul_assoc]
      _ = ELc * Qtilde ψ * ERc := by rw [hDQD ψ]
  have hEL_Qt : ∀ (ψ : ℂ) (j l : Fin L) (n m : ZMod M),
      (ELc * Qtilde ψ) (j, n) (l, m) =
        if j.val = 0 then (q • transferOpCMat p M c ψ) n m
        else Qtilde ψ (j, n) (l, m) := by
    intro ψ j l n m
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hinner : ∀ u : Fin L,
        ∑ v : ZMod M, ELc (j, n) (u, v) * Qtilde ψ (u, v) (l, m) =
          (if j = u ∨ j.val = 0 then (1 : ℂ) else 0) * Qtilde ψ (u, n) (l, m) := fun u => by
      rw [Finset.sum_eq_single n]
      · simp [ELc]
      · intro v _ hvn; simp [ELc, Ne.symm hvn]
      · intro h; exact absurd (Finset.mem_univ n) h
    simp_rw [hinner]
    by_cases hj : j.val = 0
    · simp only [hj, or_true, ↓reduceIte, one_mul]
      let uNext : Fin L :=
        if hl : l.val = L - 1 then r0 else ⟨l.val + 1, by have := l.isLt; omega⟩
      have hsplit : ∑ u : Fin L, Qtilde ψ (u, n) (l, m) =
          (∑ u : Fin L, if u = uNext then q * doublingPermMat M n m else 0) +
          (∑ u : Fin L, if u = r0 then (ψ / ((p : ℂ) + 1)) * oddBranchPermMat p M c n m else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        dsimp only [Qtilde, uNext, r0]
        by_cases hu0 : u.val = 0
        · have hueq : u = ⟨0, NeZero.pos L⟩ := Fin.ext hu0
          simp only [hueq, ↓reduceIte]
          by_cases hl : l.val = L - 1
          · simp [hl]
          · simp [hl]
        · have hune : u ≠ ⟨0, NeZero.pos L⟩ := fun h => hu0 (congrArg Fin.val h)
          have hune0 : u ≠ 0 := fun h => hu0 (by simp [h])
          simp only [hu0, hune, ↓reduceIte, add_zero]
          by_cases hl : l.val = L - 1
          · have hl_ne : L - 1 ≠ u.val - 1 := by have := u.isLt; omega
            simp [hl, hune0, hl_ne]
          · have hiff : l.val = u.val - 1 ↔ u = ⟨l.val + 1, by have := l.isLt; omega⟩ := by
              constructor
              · intro h; exact Fin.ext (by dsimp only; omega)
              · intro h; have := congrArg Fin.val h; dsimp only at this; omega
            simp [hl, hiff]
      rw [hsplit]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, transferOpCMat, Matrix.smul_apply,
        Matrix.add_apply, smul_eq_mul]
      have hcoef : q * (ψ / (p : ℂ)) = ψ / ((p : ℂ) + 1) := by
        dsimp only [q]; field_simp [hp_ne, hp1_ne]
      rw [mul_add, ← mul_assoc, hcoef]
    · simp only [hj, or_false, ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp
      · intro u _ huj; simp [Ne.symm huj]
      · intro h; exact absurd (Finset.mem_univ j) h
  have hT_entry : ∀ (ψ : ℂ) (j l : Fin L) (n m : ZMod M),
      T ψ (j, n) (l, m) =
        if l.val = 0 then (ELc * Qtilde ψ) (j, n) (l, m)
        else (ELc * Qtilde ψ) (j, n) (l, m) - (ELc * Qtilde ψ) (j, n) (r0, m) := by
    intro ψ j l n m
    rw [hT_eq ψ, Matrix.mul_apply, Fintype.sum_prod_type]
    have hinner : ∀ u : Fin L,
        ∑ v : ZMod M, (ELc * Qtilde ψ) (j, n) (u, v) * ERc (u, v) (l, m) =
          (ELc * Qtilde ψ) (j, n) (u, m) *
            (if u = l then 1 else if u.val = 0 then -1 else 0) := fun u => by
      rw [Finset.sum_eq_single m]
      · simp [ERc]
      · intro v _ hvm; simp [ERc, hvm]
      · intro h; exact absurd (Finset.mem_univ m) h
    simp_rw [hinner]
    by_cases hl : l.val = 0
    · simp only [hl, ↓reduceIte]
      rw [Finset.sum_eq_single l]
      · simp
      · intro u _ hul
        have hu0 : u.val ≠ 0 := fun h => hul (Fin.ext (by omega))
        simp [hul, hu0]
      · intro h; exact absurd (Finset.mem_univ l) h
    · simp only [hl, ↓reduceIte]
      have hlne : l ≠ r0 := fun h => hl (congrArg Fin.val h)
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l)]
      rw [← Finset.add_sum_erase (Finset.univ.erase l) _
        (Finset.mem_erase.2 ⟨Ne.symm hlne, Finset.mem_univ r0⟩)]
      have hrest : ∑ u ∈ (Finset.univ.erase l).erase r0,
          (ELc * Qtilde ψ) (j, n) (u, m) *
            (if u = l then 1 else if u.val = 0 then -1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        have h1 : u ≠ r0 := (Finset.mem_erase.1 hu).1
        have h2 : u ≠ l := (Finset.mem_erase.1 (Finset.mem_erase.1 hu).2).1
        have hu0 : u.val ≠ 0 := fun h => h1 (Fin.ext h)
        simp [h2, hu0]
      rw [hrest, add_zero]
      have hr0_val : r0.val = 0 := rfl
      simp only [↓reduceIte, mul_one, Ne.symm hlne, hr0_val, mul_neg]
      rw [← sub_eq_add_neg]
  have hT_props : ∀ ψ : ℂ,
      (∀ j l : Fin L, ∀ n m : ZMod M, j.val = 0 → l.val ≠ 0 → T ψ (j, n) (l, m) = 0) ∧
      (∀ n m : ZMod M, T ψ (r0, n) (r0, m) = (q • transferOpCMat p M c ψ) n m) ∧
      (∀ j l : Fin L, ∀ n m : ZMod M, j.val ≠ 0 → T ψ (j, n) (l, m) = T 0 (j, n) (l, m)) := by
    intro ψ
    refine ⟨fun j l n m hj hl => ?_, fun n m => ?_, fun j l n m hj => ?_⟩
    · rw [hT_entry, hEL_Qt, hEL_Qt]
      simp [hj, hl]
    · rw [hT_entry, hEL_Qt]
      simp [r0]
    · rw [hT_entry, hT_entry, hEL_Qt, hEL_Qt, hEL_Qt, hEL_Qt]
      simp only [hj, ↓reduceIte]
      have hqs : ∀ u : Fin L, Qtilde ψ (j, n) (u, m) = Qtilde 0 (j, n) (u, m) := fun u => by
        dsimp only [Qtilde]; simp only [hj, ↓reduceIte]
      rw [hqs l, hqs r0]
  have hT0_pow_ur : ∀ t : ℕ, ∀ u l : Fin L, ∀ v m : ZMod M,
      u.val = 0 → l.val ≠ 0 → (T 0 ^ t) (u, v) (l, m) = 0 := by
    intro t
    induction t with
    | zero =>
        intro u l v m hu hl
        have hne : (u, v) ≠ (l, m) := fun h => hl (by have h1 : u = l := congrArg Prod.fst h; rw [← h1]; exact hu)
        simp [hne]
    | succ t iht =>
        intro u l v m hu hl
        rw [pow_succ', Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun z _ => ?_
        by_cases hw : w.val = 0
        · rw [iht w l z m hw hl, mul_zero]
        · rw [(hT_props 0).1 u w v z hu hw, zero_mul]
  -- Step 3: Induction on ANY list ψs : List ℂ preserving block lower-triangularity!
  have hprod_blk : ∀ ψs : List ℂ,
      (∀ j l : Fin L, ∀ n m : ZMod M, j.val = 0 → l.val ≠ 0 →
        (ψs.map T).prod (j, n) (l, m) = 0) ∧
      (∀ n m : ZMod M,
        (ψs.map T).prod (r0, n) (r0, m) =
          ((q ^ ψs.length) • (ψs.map (transferOpCMat p M c)).prod) n m) ∧
      (∀ j l : Fin L, ∀ n m : ZMod M, j.val ≠ 0 → l.val ≠ 0 →
        (ψs.map T).prod (j, n) (l, m) = (T 0 ^ ψs.length) (j, n) (l, m)) := by
    intro ψs
    induction ψs with
    | nil =>
        refine ⟨fun j l n m hj hl => ?_, fun n m => ?_, fun j l n m _ _ => ?_⟩
        · have hne : (j, n) ≠ (l, m) := fun h => hl (by have h1 : j = l := congrArg Prod.fst h; rw [← h1]; exact hj)
          simp [hne]
        · simp [Matrix.one_apply]
        · simp
    | cons ψ rest ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons]
        have hTp := hT_props ψ
        refine ⟨fun j l n m hj hl => ?_, fun n m => ?_, fun j l n m hj hl => ?_⟩
        · rw [Matrix.mul_apply, Fintype.sum_prod_type]
          refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
          by_cases hu : u.val = 0
          · rw [ih.1 u l v m hu hl, mul_zero]
          · rw [hTp.1 j u n v hj hu, zero_mul]
        · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r0]
          · simp_rw [hTp.2.1, ih.2.1]
            rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            simp only [Matrix.smul_apply, smul_eq_mul, pow_succ']
            ring
          · intro u _ hur0
            have hu : u.val ≠ 0 := fun h => hur0 (Fin.ext h)
            refine Finset.sum_eq_zero fun v _ => ?_
            rw [hTp.1 r0 u n v rfl hu, zero_mul]
          · intro h; exact absurd (Finset.mem_univ r0) h
        · rw [Matrix.mul_apply, pow_succ', Matrix.mul_apply, Fintype.sum_prod_type,
            Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          by_cases hu : u.val = 0
          · rw [ih.1 u l v m hu hl, hT0_pow_ur rest.length u l v m hu hl, mul_zero, mul_zero]
          · rw [hTp.2.2 j u n v hj, ih.2.2 u l v m hu hl]
  -- Step 4: Block charpoly split for EVERY ψs : List ℂ, then identify bottom-right block at 0!
  have hchar_split : ∀ ψs : List ℂ,
      ((ψs.map (markovOpQMat p L M c)).prod).charpoly =
        ((q ^ ψs.length) • (ψs.map (transferOpCMat p M c)).prod).charpoly *
          (Matrix.toSquareBlockProp (Matrix.charmatrix (T 0 ^ ψs.length))
            (fun x : Fin L × ZMod M => x.1.val ≠ 0)).det := by
    intro ψs
    have hsim : ((ψs.map (markovOpQMat p L M c)).prod).charpoly = ((ψs.map T).prod).charpoly := by
      have hconj := list_prod_map_conj_b21 P Pinv hPPinv hPinvP (markovOpQMat p L M c) ψs
      have hmul : (ψs.map T).prod * P = P * (ψs.map (markovOpQMat p L M c)).prod := by
        rw [← hconj, Matrix.mul_assoc, hPinvP, Matrix.mul_one]
      exact (Matrix.charpoly_eq_of_mul_eq_mul hPdet hmul).symm
    rw [hsim]
    unfold Matrix.charpoly
    have hblk := hprod_blk ψs
    have htri := Matrix.twoBlockTriangular_det (Matrix.charmatrix ((ψs.map T).prod))
      (fun x : Fin L × ZMod M => x.1.val ≠ 0)
      (fun ⟨j, n⟩ hj ⟨l, m⟩ hl => by
        have hj0 : j.val = 0 := by push Not at hj; exact hj
        have hne : (j, n) ≠ (l, m) := fun h => hl (by rw [← congrArg Prod.fst h]; exact hj0)
        rw [charmatrix_apply_b21]
        simp only [hne, ↓reduceIte, zero_sub]
        rw [hblk.1 j l n m hj0 hl, map_zero, neg_zero])
    rw [htri, mul_comm]
    congr 1
    · let e0 : ZMod M ≃ {x : Fin L × ZMod M // ¬ x.1.val ≠ 0} :=
        ⟨fun n => ⟨(r0, n), by simp [r0]⟩, fun x => x.val.2, fun _ => rfl,
         fun ⟨⟨j, n⟩, hj⟩ => Subtype.ext (Prod.ext (Fin.ext (by push Not at hj; exact hj.symm)) rfl)⟩
      rw [← Matrix.det_reindex_self e0.symm]
      refine congrArg Matrix.det (Matrix.ext fun n m => ?_)
      change ((ψs.map T).prod).charmatrix (r0, n) (r0, m) =
        ((q ^ ψs.length) • (ψs.map (transferOpCMat p M c)).prod).charmatrix n m
      rw [charmatrix_apply_b21, charmatrix_apply_b21, hblk.2.1 n m]
      simp
    · refine congrArg Matrix.det (Matrix.ext fun ⟨⟨j, n⟩, hj⟩ ⟨⟨l, m⟩, hl⟩ => ?_)
      change ((ψs.map T).prod).charmatrix (j, n) (l, m) = (T 0 ^ ψs.length).charmatrix (j, n) (l, m)
      rw [charmatrix_apply_b21, charmatrix_apply_b21, hblk.2.2 j l n m hj hl]
  -- Step 5: Diagonalize (Qtilde 0)^k via F_L ⊗ I_M to identify the bottom-right determinant!
  have hQ0k_diag :
      ((markovOpQMat p L M c 0) ^ k).charpoly =
        ∏ r : Fin L, (((q * rootOfUnity L r.val) ^ k) • (doublingPermMat M ^ k)).charpoly := by
    let FL : Matrix (Fin L × ZMod M) (Fin L × ZMod M) ℂ :=
      fun x y => if x.2 = y.2 then rootOfUnity L (x.1.val * y.1.val) else 0
    let FLinv : Matrix (Fin L × ZMod M) (Fin L × ZMod M) ℂ :=
      fun x y => if x.2 = y.2 then
        ((1 : ℂ) / (L : ℂ)) * rootOfUnity L (x.1.val * ((L - y.1.val) % L)) else 0
    have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
    have hFL_inv : FL * FLinv = 1 := by
      ext ⟨r, n⟩ ⟨s, m⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
      have hinner : ∀ j : Fin L,
          ∑ v : ZMod M, FL (r, n) (j, v) * FLinv (j, v) (s, m) =
            if n = m then
              ((1 : ℂ) / (L : ℂ)) * rootOfUnity L (((r.val + L - s.val) % L) * j.val)
            else 0 := fun j => by
        rw [Finset.sum_eq_single n]
        · simp only [FL, FLinv, ↓reduceIte]
          by_cases hnm : n = m
          · subst hnm
            simp only [↓reduceIte]
            have h1 : rootOfUnity L (r.val * j.val) *
                (((1 : ℂ) / (L : ℂ)) * rootOfUnity L (j.val * ((L - s.val) % L))) =
                ((1 : ℂ) / (L : ℂ)) * rootOfUnity L (r.val * j.val + j.val * ((L - s.val) % L)) := by
              rw [← rootOfUnity_mul_b21]; ring
            rw [h1]
            congr 1
            apply rootOfUnity_eq_of_mod_b21 (by omega)
            have hs_lt := s.isLt
            have h1' : (r.val * j.val + j.val * ((L - s.val) % L)) % L =
                ((r.val + L - s.val) * j.val) % L := by
              rw [Nat.add_mod, Nat.mul_mod j.val, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
              congr 1
              have : r.val + (L - s.val) = r.val + L - s.val := by omega
              rw [← this]; ring
            rw [h1']; symm; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          · simp [hnm]
        · intro v _ hvn; simp [FL, Ne.symm hvn]
        · intro h; exact absurd (Finset.mem_univ n) h
      simp_rw [hinner]
      by_cases hnm : n = m
      · subst hnm
        simp only [↓reduceIte, ← Finset.mul_sum]
        let diff : Fin L := ⟨(r.val + L - s.val) % L, Nat.mod_lt _ (NeZero.pos L)⟩
        have hsum := rootOfUnity_sum_b21 diff
        dsimp only [diff] at hsum
        rw [hsum]
        by_cases hrs : r = s
        · subst hrs
          have : r.val + L - r.val = L := by omega
          simp [this, hLne]
        · have hne0 : (r.val + L - s.val) % L ≠ 0 := by
            have hr_lt := r.isLt; have hs_lt := s.isLt
            have hvne : r.val ≠ s.val := fun h => hrs (Fin.ext h)
            by_cases hlt : s.val < r.val
            · have : r.val + L - s.val = (r.val - s.val) + L := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
            · rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hne_pair : (r, n) ≠ (s, n) := fun h => hrs (congrArg Prod.fst h)
          simp [hne0, hne_pair]
      · have hne_pair : (r, n) ≠ (s, m) := fun h => hnm (congrArg Prod.snd h)
        simp [hnm, hne_pair]
    have hFL_det : FL.det ≠ 0 := by
      intro h0
      have h1 := congrArg Matrix.det hFL_inv
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
      exact zero_ne_one h1
    let Dblock : Matrix (Fin L × ZMod M) (Fin L × ZMod M) ℂ :=
      fun x y => if x.1 = y.1 then
        ((q * rootOfUnity L x.1.val) • doublingPermMat M) x.2 y.2 else 0
    have hconj1 : Dblock * (FL * D) = (FL * D) * markovOpQMat p L M c 0 := by
      have hconj_Qt : Dblock * FL = FL * Qtilde 0 := by
        ext ⟨r, n⟩ ⟨l, m⟩
        rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
        have hlhs_eq :
            ∑ u : Fin L, ∑ v : ZMod M, Dblock (r, n) (u, v) * FL (u, v) (l, m) =
              q * rootOfUnity L (r.val * (l.val + 1)) * doublingPermMat M n m := by
          rw [Finset.sum_eq_single r]
          · rw [Finset.sum_eq_single m]
            · simp only [Dblock, FL, ↓reduceIte, Matrix.smul_apply, smul_eq_mul]
              calc
                q * rootOfUnity L r.val * doublingPermMat M n m * rootOfUnity L (r.val * l.val) =
                    q * (rootOfUnity L r.val * rootOfUnity L (r.val * l.val)) *
                      doublingPermMat M n m := by ring
                _ = q * rootOfUnity L (r.val * (l.val + 1)) * doublingPermMat M n m := by
                    rw [rootOfUnity_mul_b21, show r.val + r.val * l.val = r.val * (l.val + 1) by ring]
            · intro v _ hvm; simp [FL, hvm]
            · intro h; exact absurd (Finset.mem_univ m) h
          · intro u _ hur; simp [Dblock, Ne.symm hur]
          · intro h; exact absurd (Finset.mem_univ r) h
        have hrhs_eq :
            ∑ u : Fin L, ∑ v : ZMod M, FL (r, n) (u, v) * Qtilde 0 (u, v) (l, m) =
              q * rootOfUnity L (r.val * (l.val + 1)) * doublingPermMat M n m := by
          have hinner : ∀ u : Fin L,
              ∑ v : ZMod M, FL (r, n) (u, v) * Qtilde 0 (u, v) (l, m) =
                rootOfUnity L (r.val * u.val) * Qtilde 0 (u, n) (l, m) := fun u => by
            rw [Finset.sum_eq_single n]
            · simp [FL]
            · intro v _ hvn; simp [FL, Ne.symm hvn]
            · intro h; exact absurd (Finset.mem_univ n) h
          simp_rw [hinner]
          let uNext : Fin L :=
            if hl : l.val = L - 1 then r0 else ⟨l.val + 1, by have := l.isLt; omega⟩
          rw [Finset.sum_eq_single uNext]
          · by_cases hl : l.val = L - 1
            · have hu : uNext = r0 := by simp [uNext, hl]
              rw [hu]
              simp only [Qtilde, r0, hl, ↓reduceIte, zero_div, zero_mul, add_zero]
              have hmod : rootOfUnity L (r.val * 0) = rootOfUnity L (r.val * (l.val + 1)) := by
                apply rootOfUnity_eq_of_mod_b21 (by omega)
                have hl1 : l.val + 1 = L := by omega
                rw [hl1, mul_zero, Nat.zero_mod, Nat.mul_mod_left]
              rw [hmod, hl]; ring
            · have hu : uNext = ⟨l.val + 1, by have := l.isLt; omega⟩ := by simp [uNext, hl]
              rw [hu]
              have hu_ne : (l.val + 1 : ℕ) ≠ 0 := by omega
              simp only [Qtilde, hu_ne, ↓reduceIte, Nat.add_sub_cancel]; ring
          · intro u _ hun
            dsimp only [Qtilde]
            by_cases hu0 : u.val = 0
            · simp only [hu0, ↓reduceIte, zero_div, zero_mul, add_zero]
              have hl_ne : l.val ≠ L - 1 := by
                intro hl; exact hun (Fin.ext (by simp [uNext, r0, hl, hu0]))
              simp [hl_ne]
            · simp only [hu0, ↓reduceIte]
              have hl_ne : l.val ≠ u.val - 1 := by
                intro hlu
                have hlL : l.val ≠ L - 1 := by have := u.isLt; omega
                exact hun (Fin.ext (by simp [uNext, hlL]; omega))
              simp [hl_ne]
          · intro h; exact absurd (Finset.mem_univ uNext) h
        rw [hlhs_eq, hrhs_eq]
      calc
        Dblock * (FL * D) = (Dblock * FL) * D := by simp only [Matrix.mul_assoc]
        _ = FL * (Qtilde 0 * D) := by rw [hconj_Qt, Matrix.mul_assoc]
        _ = (FL * D) * markovOpQMat p L M c 0 := by
            have hQ0D : Qtilde 0 * D = D * markovOpQMat p L M c 0 := by
              rw [← hDQD 0, Matrix.mul_assoc, hDinvD, Matrix.mul_one]
            rw [hQ0D, Matrix.mul_assoc]
    have hconjk : ∀ t : ℕ, Dblock ^ t * (FL * D) = (FL * D) * (markovOpQMat p L M c 0) ^ t := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
          calc
            Dblock ^ (t + 1) * (FL * D) = Dblock * (Dblock ^ t * (FL * D)) := by
              rw [pow_succ', Matrix.mul_assoc]
            _ = (Dblock * (FL * D)) * (markovOpQMat p L M c 0) ^ t := by
              rw [ih, ← Matrix.mul_assoc]
            _ = (FL * D) * (markovOpQMat p L M c 0) ^ (t + 1) := by
              rw [hconj1, Matrix.mul_assoc, ← pow_succ']
    have hFLD_det : (FL * D).det ≠ 0 := by
      rw [Matrix.det_mul]
      refine mul_ne_zero hFL_det ?_
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun x _ => pow_ne_zero _ hq_ne
    have hDblock_pow : ∀ t : ℕ, ∀ x y : Fin L × ZMod M,
        (Dblock ^ t) x y =
          if x.1 = y.1 then
            (((q * rootOfUnity L x.1.val) ^ t) • (doublingPermMat M ^ t)) x.2 y.2
          else 0 := by
      intro t
      induction t with
      | zero =>
          intro ⟨j, n⟩ ⟨l, m⟩
          by_cases hjl : j = l
          · subst hjl; simp [Matrix.one_apply]
          · have hne : (j, n) ≠ (l, m) := fun h => hjl (congrArg Prod.fst h)
            simp [hjl, hne]
      | succ t ih =>
          intro ⟨j, n⟩ ⟨l, m⟩
          rw [pow_succ', Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j]
          · simp_rw [ih]
            by_cases hjl : j = l
            · subst hjl
              simp only [Dblock, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, pow_succ',
                Matrix.mul_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ => by ring
            · simp [hjl]
          · intro u _ huj; simp [Dblock, Ne.symm huj]
          · intro h; exact absurd (Finset.mem_univ j) h
    rw [← Matrix.charpoly_eq_of_mul_eq_mul hFLD_det (hconjk k)]
    unfold Matrix.charpoly
    have hbt : Matrix.BlockTriangular (Matrix.charmatrix (Dblock ^ k)) Prod.fst := by
      intro x y hlt
      have hne : x.1 ≠ y.1 := ne_of_gt hlt
      have hne_p : x ≠ y := fun h => hne (congrArg Prod.fst h)
      rw [charmatrix_apply_b21, hDblock_pow k]
      simp [hne, hne_p]
    rw [hbt.det_fintype]
    refine Finset.prod_congr rfl fun r _ => ?_
    let er : ZMod M ≃ {x : Fin L × ZMod M // x.1 = r} :=
      ⟨fun n => ⟨(r, n), rfl⟩, fun x => x.val.2, fun _ => rfl,
       fun ⟨⟨j, n⟩, hj⟩ => Subtype.ext (Prod.ext hj.symm rfl)⟩
    rw [← Matrix.det_reindex_self er.symm]
    refine congrArg Matrix.det (Matrix.ext fun n m => ?_)
    change (Dblock ^ k).charmatrix (r, n) (r, m) =
      (((q * rootOfUnity L r.val) ^ k) • (doublingPermMat M ^ k)).charmatrix n m
    rw [charmatrix_apply_b21, charmatrix_apply_b21, hDblock_pow k]
    simp
  -- Step 6: Cancel ((q ^ k) • U₂ ^ k).charpoly ≠ 0 to identify the bottom-right block det!
  have hbot_eq :
      (Matrix.toSquareBlockProp (Matrix.charmatrix (T 0 ^ k))
        (fun x : Fin L × ZMod M => x.1.val ≠ 0)).det =
        ∏ r ∈ (Finset.univ : Finset (Fin L)).erase r0,
          (((q * rootOfUnity L r.val) ^ k) • (doublingPermMat M ^ k)).charpoly := by
    have h0 := hchar_split (List.replicate k (0 : ℂ))
    simp only [List.length_replicate, List.map_replicate, List.prod_replicate] at h0
    have hC0 : transferOpCMat p M c 0 = doublingPermMat M := by unfold transferOpCMat; simp
    rw [hC0, hQ0k_diag] at h0
    have hsplit :
        ∏ r : Fin L, (((q * rootOfUnity L r.val) ^ k) • (doublingPermMat M ^ k)).charpoly =
          ((q ^ k) • (doublingPermMat M ^ k)).charpoly *
            ∏ r ∈ (Finset.univ : Finset (Fin L)).erase r0,
              (((q * rootOfUnity L r.val) ^ k) • (doublingPermMat M ^ k)).charpoly := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r0)]
      simp [r0, rootOfUnity_zero_b21]
    rw [hsplit] at h0
    exact mul_left_cancel₀ (Matrix.charpoly_monic _).ne_zero h0.symm
  have hfull :
      ((φs.map (markovOpQMat p L M c)).prod).charpoly =
        ((q ^ k) • (φs.map (transferOpCMat p M c)).prod).charpoly *
          ∏ r ∈ (Finset.univ : Finset (Fin L)).erase r0,
            (((q * rootOfUnity L r.val) ^ k) • (doublingPermMat M ^ k)).charpoly := by
    rw [hchar_split φs, hbot_eq]
  -- Step 7: Circle eigenvalue modulus (p / (p + 1))^k & Floquet spectral-radius transfer!
  have hcircle : ∀ r : Fin L, ∀ lam : ℂ,
      (Matrix.scalar (ZMod M) lam - ((q * rootOfUnity L r.val) ^ k) • (doublingPermMat M ^ k)).det = 0 →
        ‖lam‖ = ((p : ℝ) / ((p : ℝ) + 1)) ^ k := by
    intro r lam hdet0
    rcases Matrix.exists_mulVec_eq_zero_iff.2 hdet0 with ⟨v, hv_ne, hv_eq⟩
    have hqr_ne : (q * rootOfUnity L r.val) ^ k ≠ 0 := by
      refine pow_ne_zero k (mul_ne_zero hq_ne ?_)
      intro hz; have := rootOfUnity_norm_b21 L r.val; rw [hz, norm_zero] at this; norm_num at this
    have hv_eig : Matrix.mulVec (doublingPermMat M ^ k) v =
        (((q * rootOfUnity L r.val) ^ k)⁻¹ * lam) • v := by
      ext n
      have h0 := congrFun hv_eq n
      simp only [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply, Matrix.mulVec_diagonal,
        Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero] at h0
      have h1 := congrArg (((q * rootOfUnity L r.val) ^ k)⁻¹ * ·) h0.symm
      rw [← mul_assoc, inv_mul_cancel₀ hqr_ne, one_mul] at h1
      simpa [mul_assoc] using h1
    have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop).1.symm
    have hU2_pres : ∀ w : ZMod M → ℂ,
        ∑ n : ZMod M, ‖Matrix.mulVec (doublingPermMat M) w n‖ ^ 2 = ∑ n : ZMod M, ‖w n‖ ^ 2 := by
      intro w
      have hpt : ∀ n : ZMod M, Matrix.mulVec (doublingPermMat M) w n = w (2 * n) := fun n => by
        simp [Matrix.mulVec, dotProduct, doublingPermMat]
      simp_rw [hpt]
      have hu2 : IsUnit (2 : ZMod M) := by simpa using isUnit_natCast_of_coprime_b21 (a := 2) hcop2
      let e : ZMod M ≃ ZMod M :=
        ⟨fun n => 2 * n, fun n => ((hu2.unit⁻¹ : (ZMod M)ˣ) : ZMod M) * n,
         fun n => by dsimp only; rw [← mul_assoc]; simp,
         fun n => by dsimp only; rw [← mul_assoc]; simp⟩
      exact Fintype.sum_equiv e (fun n => ‖w (2 * n)‖ ^ 2) (fun m => ‖w m‖ ^ 2) (fun _ => rfl)
    have hU2k_pres : ∀ t : ℕ, ∀ w : ZMod M → ℂ,
        ∑ n : ZMod M, ‖Matrix.mulVec (doublingPermMat M ^ t) w n‖ ^ 2 = ∑ n : ZMod M, ‖w n‖ ^ 2 := by
      intro t
      induction t with
      | zero => intro w; simp
      | succ t ih =>
          intro w
          rw [pow_succ', ← Matrix.mulVec_mulVec, hU2_pres, ih]
    have hnorm_eq := hU2k_pres k v
    have hnorm_eig : ∑ n : ZMod M, ‖Matrix.mulVec (doublingPermMat M ^ k) v n‖ ^ 2 =
        ‖((q * rootOfUnity L r.val) ^ k)⁻¹ * lam‖ ^ 2 * ∑ n : ZMod M, ‖v n‖ ^ 2 := by
      simp_rw [hv_eig, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
    have hnv_pos : 0 < ∑ n : ZMod M, ‖v n‖ ^ 2 := by
      have hex : ∃ n : ZMod M, v n ≠ 0 := by
        by_contra hall; push Not at hall; exact hv_ne (funext hall)
      rcases hex with ⟨n0, hn0⟩
      have hpos : 0 < ‖v n0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hn0)
      have hle := Finset.single_le_sum (f := fun n : ZMod M => ‖v n‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ n0)
      linarith
    have hsq1 : ‖((q * rootOfUnity L r.val) ^ k)⁻¹ * lam‖ ^ 2 = 1 := by
      have hmul : (‖((q * rootOfUnity L r.val) ^ k)⁻¹ * lam‖ ^ 2 - 1) *
          ∑ n : ZMod M, ‖v n‖ ^ 2 = 0 := by linarith [hnorm_eq, hnorm_eig]
      have := (mul_eq_zero.1 hmul).resolve_right (ne_of_gt hnv_pos)
      linarith
    have h1 : ‖((q * rootOfUnity L r.val) ^ k)⁻¹ * lam‖ = 1 := by
      nlinarith [norm_nonneg (((q * rootOfUnity L r.val) ^ k)⁻¹ * lam)]
    rw [norm_mul, norm_inv, norm_pow, norm_mul, hq_norm, rootOfUnity_norm_b21, mul_one] at h1
    have hqp_pos : (0 : ℝ) < ((p : ℝ) / ((p : ℝ) + 1)) ^ k := by positivity
    have := congrArg ((((p : ℝ) / ((p : ℝ) + 1)) ^ k) * ·) h1
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hqp_pos), one_mul, mul_one] at this
    exact this
  have hspec_transfer :
      ∀ R : ℝ,
        (∀ μ : ℂ, (Matrix.scalar (ZMod M) μ - (φs.map (transferOpCMat p M c)).prod).det = 0 → ‖μ‖ ≤ R) →
        ∀ lam : ℂ, (Matrix.scalar (Fin L × ZMod M) lam - (φs.map (markovOpQMat p L M c)).prod).det = 0 →
          ‖lam‖ ≤ max (((p : ℝ) / ((p : ℝ) + 1)) ^ k) ((((p : ℝ) / ((p : ℝ) + 1)) ^ k) * R) := by
    intro R hR lam hdet0
    have hev := congrArg (Polynomial.eval lam) hfull
    simp only [Matrix.eval_charpoly, Polynomial.eval_mul, Polynomial.eval_prod] at hev
    rw [hdet0] at hev
    rcases mul_eq_zero.1 hev.symm with hC0 | hP0
    · have hqk_ne : q ^ k ≠ 0 := pow_ne_zero k hq_ne
      have hdetC : (Matrix.scalar (ZMod M) ((q ^ k)⁻¹ * lam) -
          (φs.map (transferOpCMat p M c)).prod).det = 0 := by
        have hsmul : Matrix.scalar (ZMod M) lam - (q ^ k) • (φs.map (transferOpCMat p M c)).prod =
            (q ^ k) • (Matrix.scalar (ZMod M) ((q ^ k)⁻¹ * lam) -
              (φs.map (transferOpCMat p M c)).prod) := by
          ext n m
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
            smul_eq_mul, mul_sub]
          by_cases hnm : n = m
          · subst hnm; simp [← mul_assoc, mul_inv_cancel₀ hqk_ne]
          · simp [hnm]
        rw [hsmul, Matrix.det_smul] at hC0
        exact (mul_eq_zero.1 hC0).resolve_left (pow_ne_zero _ hqk_ne)
      have hμ := hR ((q ^ k)⁻¹ * lam) hdetC
      rw [norm_mul, norm_inv, norm_pow, hq_norm] at hμ
      have hqp_pos : (0 : ℝ) < ((p : ℝ) / ((p : ℝ) + 1)) ^ k := by positivity
      have hle : ‖lam‖ ≤ (((p : ℝ) / ((p : ℝ) + 1)) ^ k) * R := by
        have hmul := mul_le_mul_of_nonneg_left hμ (le_of_lt hqp_pos)
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hqp_pos), one_mul] at hmul
        exact hmul
      exact le_trans hle (le_max_right _ _)
    · rcases Finset.prod_eq_zero_iff.1 hP0 with ⟨r, _, hr0⟩
      rw [hcircle r lam hr0]
      exact le_max_left _ _
  exact ⟨hfull, hcircle, hspec_transfer⟩

/-! ## §2. Exact All-Prime Frobenius-Norm Identity on `S(φ)`, `S₀(φ)`, & `S(φ)|_{V_⊥}` (`[KM3]` + `[KN3B]`) -/

/--
**§2 (`[KM3]` + `[KN3B]`): Universal `4`-Line All-Prime Exact Frobenius-Norm Identity on `S(φ)`,
`S₀(φ)`, and `S(φ)|_{V_⊥}` + Exact Collision Dichotomy & `3D_{ξ = 0, η ≠ 0}` Destructive Interference.**

For ALL `p ≥ 2`, `L ≥ 2`, `M ≥ 2` with `gcd(M, 2 p) = 1`, ALL `c : ℤ`, and ALL unit `φ : ℂ` (`‖φ‖ = 1`):
1. `0 < girkoBulkSq p L < p / (p + 1) < 1`;
2. Exact full, fiber `V_0`, and `V_⊥` Frobenius norms with exact `V_0 ⊥ V_⊥` Pythagoras:
   `‖S(φ)|_{V_⊥}‖_F² = (M - 1) L · girkoBulkSq p L + (coll(p, M, c) - 1) · (2 q^L / (p + 1)) · Re(φ)`;
3. **Exact Collision Dichotomy**:
   - Unlocked (`gcd(M, p - 1) = 1`): `coll = 1` ⇒ cross term vanishes IDENTICALLY for ALL unit `φ`!
   - Mechanism A Lock (`∃ q ≥ 2, q ∣ M, q ∣ (p - 1)`, `gcd(c, M) = 1`): `coll = 0` ⇒ STRICT tightening
     `‖S(1)|_{V_⊥}‖_F² < (M - 1) L · girkoBulkSq p L`!
   - `3D_{ξ = 0, η ≠ 0}` destructive interference (`φ = exp(2πi η / L')`, `η ≠ 0`, `coll = 1`):
     `‖S(φ)‖_F² < M L · girkoBulkSq p L + 2 q^L / (p + 1) < M L`!
-/
theorem universal_all_prime_exact_frobenius_norm_and_collision_dichotomy_on_V_perp
    {p L M : ℕ} [NeZero L] [NeZero M] (hp : 2 ≤ p) (hL : 2 ≤ L)
    (hcop : Nat.Coprime M (2 * p)) (c : ℤ) :
    -- (1) Universal strict bulk radius bounds 0 < r_Girko(p, L)² < p/(p+1) < 1
    (0 < girkoBulkSq p L ∧ girkoBulkSq p L < (p : ℝ) / ((p : ℝ) + 1) ∧
      (p : ℝ) / ((p : ℝ) + 1) < 1) ∧
    -- (2) Exact full, V_0, Pythagoras, and V_⊥ Frobenius norm identities for EVERY unit φ
    (∀ φ : ℂ, ‖φ‖ = 1 →
      frobNormSq (symmMarkovSMat p L M c φ) =
        (M : ℝ) * (L : ℝ) * girkoBulkSq p L +
          (collisionCount p M c : ℝ) * (2 * geomWeight p L / ((p : ℝ) + 1)) * φ.re ∧
      frobNormSq (symmFiberSMat p L φ) =
        (L : ℝ) * girkoBulkSq p L + (2 * geomWeight p L / ((p : ℝ) + 1)) * φ.re ∧
      frobNormSq (symmMarkovSMat p L M c φ) =
        frobNormSq (symmFiberSMat p L φ) + frobNormSq (perpSubMat (symmMarkovSMat p L M c φ)) ∧
      frobNormSq (perpSubMat (symmMarkovSMat p L M c φ)) =
        ((M : ℝ) - 1) * (L : ℝ) * girkoBulkSq p L +
          ((collisionCount p M c : ℝ) - 1) * (2 * geomWeight p L / ((p : ℝ) + 1)) * φ.re) ∧
    -- (3) Exact Collision Dichotomy: unlocked (coll = 1: exact!) vs Lock A (coll = 0: strict!)
    ((Nat.Coprime M (p - 1) →
        collisionCount p M c = 1 ∧
        ∀ φ : ℂ, ‖φ‖ = 1 →
          frobNormSq (perpSubMat (symmMarkovSMat p L M c φ)) =
            ((M : ℝ) - 1) * (L : ℝ) * girkoBulkSq p L) ∧
      (Nat.Coprime c.natAbs M → (∃ q : ℕ, 2 ≤ q ∧ q ∣ M ∧ q ∣ (p - 1)) →
        collisionCount p M c = 0 ∧
        frobNormSq (perpSubMat (symmMarkovSMat p L M c 1)) =
          ((M : ℝ) - 1) * (L : ℝ) * girkoBulkSq p L - 2 * geomWeight p L / ((p : ℝ) + 1) ∧
        frobNormSq (perpSubMat (symmMarkovSMat p L M c 1)) <
          ((M : ℝ) - 1) * (L : ℝ) * girkoBulkSq p L) ∧
      -- (4) 3D_{ξ = 0, η ≠ 0} destructive-interference Frobenius bulk gap!
      (Nat.Coprime M (p - 1) → ∀ (L' : ℕ) [NeZero L'] (η : ZMod L'), 2 ≤ L' → η ≠ 0 →
        frobNormSq (symmMarkovSMat p L M c
            (Complex.exp (2 * Real.pi * Complex.I * ((η.val : ℂ) / (L' : ℂ))))) <
          (M : ℝ) * (L : ℝ) * girkoBulkSq p L + 2 * geomWeight p L / ((p : ℝ) + 1) ∧
        frobNormSq (symmMarkovSMat p L M c
            (Complex.exp (2 * Real.pi * Complex.I * ((η.val : ℂ) / (L' : ℂ))))) <
          (M : ℝ) * (L : ℝ))) := by
  have hgb := girkoBulkSq_bounds_b21 hp hL
  have hcoll := collisionCount_unlocked_and_locked_b21 (c := c) hp hcop
  have hall_phi : ∀ φ : ℂ, ‖φ‖ = 1 →
      frobNormSq (symmMarkovSMat p L M c φ) =
        (M : ℝ) * (L : ℝ) * girkoBulkSq p L +
          (collisionCount p M c : ℝ) * (2 * geomWeight p L / ((p : ℝ) + 1)) * φ.re ∧
      frobNormSq (symmFiberSMat p L φ) =
        (L : ℝ) * girkoBulkSq p L + (2 * geomWeight p L / ((p : ℝ) + 1)) * φ.re ∧
      frobNormSq (symmMarkovSMat p L M c φ) =
        frobNormSq (symmFiberSMat p L φ) + frobNormSq (perpSubMat (symmMarkovSMat p L M c φ)) ∧
      frobNormSq (perpSubMat (symmMarkovSMat p L M c φ)) =
        ((M : ℝ) - 1) * (L : ℝ) * girkoBulkSq p L +
          ((collisionCount p M c : ℝ) - 1) * (2 * geomWeight p L / ((p : ℝ) + 1)) * φ.re := by
    intro φ hφ
    have h1 := frobNormSq_symmMarkovSMat_exact_b21 (by omega) hL hcop c hφ
    have h2 := frobNormSq_symmFiberSMat_exact_b21 (p := p) (L := L) (by omega) hL hφ
    have h3 := frobNormSq_S_V0_Vperp_pythagoras_b21 (p := p) (L := L) hcop c φ
    exact ⟨h1, h2, h3, by linarith⟩
  refine ⟨hgb, hall_phi, ⟨?_, ?_, ?_⟩⟩
  · intro hcop1
    have hc1 : collisionCount p M c = 1 := hcoll.1 hcop1
    refine ⟨hc1, fun φ hφ => ?_⟩
    have h4 := (hall_phi φ hφ).2.2.2
    rw [hc1] at h4; norm_num at h4; exact h4
  · intro hcopc hlock
    have hc0 : collisionCount p M c = 0 := hcoll.2 hcopc hlock
    have h4 := (hall_phi 1 norm_one).2.2.2
    rw [hc0, Complex.one_re] at h4
    have hpos : 0 < 2 * geomWeight p L / ((p : ℝ) + 1) :=
      div_pos (mul_pos (by norm_num) (geomWeight_pos_b21 (by omega) L)) (by positivity)
    refine ⟨hc0, by linarith, by linarith⟩
  · intro hcop1 L' _ η hL' hη
    have hc1 : collisionCount p M c = 1 := hcoll.1 hcop1
    set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((η.val : ℂ) / (L' : ℂ)))
    have hω_cast : ω = Complex.exp (2 * Real.pi * Complex.I * Complex.ofReal ((η.val : ℝ) / (L' : ℝ))) := by
      dsimp only [ω]; simp only [Complex.ofReal_div, Complex.ofReal_natCast]
    have hω_norm : ‖ω‖ = 1 := by rw [hω_cast]; exact norm_exp_two_pi_I_mul_real_b21 _
    have h1 := (hall_phi ω hω_norm).1
    rw [hc1, Nat.cast_one, one_mul] at h1
    have hω_re : ω.re = Real.cos (2 * Real.pi * (η.val : ℝ) / (L' : ℝ)) := by
      have harg : 2 * Real.pi * Complex.I * Complex.ofReal ((η.val : ℝ) / (L' : ℝ)) =
          Complex.ofReal (2 * Real.pi * (η.val : ℝ) / (L' : ℝ)) * Complex.I := by
        simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
          Complex.ofReal_natCast]; ring
      rw [hω_cast, harg, Complex.exp_ofReal_mul_I_re]
    have hcos_lt1 : Real.cos (2 * Real.pi * (η.val : ℝ) / (L' : ℝ)) < 1 := by
      have h2 : 2 * Real.pi * (η.val : ℝ) / (L' : ℝ) = 2 * (Real.pi * (η.val : ℝ) / (L' : ℝ)) := by ring
      rw [h2, Real.cos_two_mul, Real.cos_sq']
      have hsin_pos : 0 < Real.sin (Real.pi * (η.val : ℝ) / (L' : ℝ)) := by
        have hη_pos : 1 ≤ η.val := Nat.pos_of_ne_zero fun hz => hη (by
          rw [← ZMod.natCast_zmod_val η, hz]; simp)
        have hη_lt : η.val < L' := ZMod.val_lt η
        have hL'pos : (0 : ℝ) < (L' : ℝ) := Nat.cast_pos.2 (NeZero.pos L')
        apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
        have hlt_r : (η.val : ℝ) < (L' : ℝ) := by exact_mod_cast hη_lt
        rw [div_lt_iff₀ hL'pos]; nlinarith [Real.pi_pos]
      nlinarith [sq_pos_of_pos hsin_pos]
    have hcoef_pos : 0 < 2 * geomWeight p L / ((p : ℝ) + 1) :=
      div_pos (mul_pos (by norm_num) (geomWeight_pos_b21 (by omega) L)) (by positivity)
    have hlt_a : frobNormSq (symmMarkovSMat p L M c ω) <
        (M : ℝ) * (L : ℝ) * girkoBulkSq p L + 2 * geomWeight p L / ((p : ℝ) + 1) := by
      rw [h1, hω_re]; nlinarith
    -- Also show M L r_Girko² + 2 q^L / (p+1) ≤ M L (since L ≥ 2, M ≥ 1, and L (1 - r_Girko²) = (L + (p-1)(1-q^L))/(p+1) ≥ 2 q^L / (p+1)!)
    have hle_ML : (M : ℝ) * (L : ℝ) * girkoBulkSq p L + 2 * geomWeight p L / ((p : ℝ) + 1) ≤
        (M : ℝ) * (L : ℝ) := by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast NeZero.pos M
      have hL2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      have hq_lt1 : geomWeight p L < 1 := geomWeight_lt_one_b21 (by omega) (by omega)
      have hq_pos : 0 < geomWeight p L := geomWeight_pos_b21 (by omega) L
      have h1L : (L : ℝ) * (1 - girkoBulkSq p L) =
          ((L : ℝ) + ((p : ℝ) - 1) * (1 - geomWeight p L)) / ((p : ℝ) + 1) := by
        unfold girkoBulkSq
        have hLne : (L : ℝ) ≠ 0 := by positivity
        have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hLne, hp1]; ring
      have hstep1 : 2 * geomWeight p L / ((p : ℝ) + 1) ≤ (L : ℝ) * (1 - girkoBulkSq p L) := by
        rw [h1L, div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < (p : ℝ) + 1)]
        nlinarith
      have hstep2 : (L : ℝ) * (1 - girkoBulkSq p L) ≤ (M : ℝ) * ((L : ℝ) * (1 - girkoBulkSq p L)) := by
        have hnn : 0 ≤ (L : ℝ) * (1 - girkoBulkSq p L) := by nlinarith [hgb.2.1, hgb.2.2]
        nlinarith
      linarith
    exact ⟨hlt_a, lt_of_lt_of_le hlt_a hle_ML⟩

/-! ## §3. Universal Householder Schur Triangularization & Schur's Inequality -/

/--
**§3: Universal Householder Schur Triangularization & Schur's Inequality for EVERY Complex Matrix.**

For EVERY `N : ℕ` and EVERY `A : Matrix (Fin N) (Fin N) ℂ`, there exist `N` complex eigenvalues
`lam : Fin N → ℂ` (counted with algebraic multiplicity) such that:
1. `A.charpoly = ∏ i : Fin N, (Polynomial.X - Polynomial.C (lam i))`;
2. `∑ i : Fin N, ‖lam i‖ ^ 2 ≤ frobNormSq A`.
-/
theorem universal_complex_matrix_schur_inequality (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) :
    ∃ lam : Fin N → ℂ,
      A.charpoly = ∏ i : Fin N, (Polynomial.X - Polynomial.C (lam i)) ∧
      ∑ i : Fin N, ‖lam i‖ ^ 2 ≤ frobNormSq A :=
  schur_inequality_fin_b21 N A

/-! ## §4. Uniform `M`-Independent Schur–Girko Bulk Eigenvalue Gap Theorem (`[KM3]`) -/

/--
**§4 (`[KM3]`): Universal Uniform `M`-Independent Schur–Girko Bulk Eigenvalue Gap Theorem on
`Q_{p, L, M, c}(1)|_{V_⊥}` (Valid Even at `M = 10^{1000}` AND at Mechanism A Lock!).**

For ALL `p ≥ 2`, `L ≥ 2`, `M ≥ 2` with `gcd(M, 2 p) = 1`, and ALL `c : ℤ` with `gcd(|c|, M) = 1`
(NO assumption on `gcd(M, p - 1)` — holds BOTH unlocked AND at Mechanism A Lock!):
setting `N := L * (M - 1) > 0`, there exist ALL `N` nontrivial eigenvalues `lam : Fin N → ℂ` of
`Q_{p, L, M, c}(1)|_{V_⊥}` such that:
1. `((perpSubMat (markovOpQMat p L M c 1)).charpoly) = ∏ i : Fin N, (Polynomial.X - Polynomial.C (lam i))`;
2. **Exact Uniform Mean-Square Bound (ZERO `M`-dependence!)**:
   `(1 / (N : ℝ)) * ∑ i : Fin N, ‖lam i‖ ^ 2 ≤ girkoBulkSq p L < p / (p + 1) < 1`;
3. **Uniform Bulk Eigenvalue Fraction Lower Bound (`∀ ε > 0`)**:
   `((Finset.univ.filter fun i : Fin N => ‖lam i‖ < ε).card : ℝ) / (N : ℝ) ≥ 1 - girkoBulkSq p L / ε ^ 2`;
4. **Open Unit Disk Strict Bulk Mass (`ε = 1`)**:
   At least `(L + (p - 1)(1 - q^L)) / (L(p + 1)) > 1 / (p + 1)` of ALL `L(M - 1)` nontrivial
   eigenvalues lie STRICTLY inside the open unit disk `‖lam i‖ < 1`!
   (Concrete Collatz instantiation `p = 3, L = 2`: `girkoBulkSq 3 2 = 41 / 64`, so **AT LEAST
   `23 / 64 > 35.9%`** of ALL `2(M - 1)` nontrivial eigenvalues satisfy `‖lam i‖ < 1` for EVERY `M`!)
-/
theorem universal_all_prime_schur_girko_bulk_eigenvalue_gap_on_V_perp
    {p L M : ℕ} [NeZero L] [NeZero M] (hp : 2 ≤ p) (hL : 2 ≤ L) (hM : 2 ≤ M)
    (hcop : Nat.Coprime M (2 * p)) {c : ℤ} (hcopc : Nat.Coprime c.natAbs M) :
    let N : ℕ := L * (M - 1)
    ∃ lam : Fin N → ℂ,
      (perpSubMat (markovOpQMat p L M c 1)).charpoly =
        ∏ i : Fin N, (Polynomial.X - Polynomial.C (lam i)) ∧
      (1 / (N : ℝ)) * ∑ i : Fin N, ‖lam i‖ ^ 2 ≤ girkoBulkSq p L ∧
      girkoBulkSq p L < (p : ℝ) / ((p : ℝ) + 1) ∧
      (∀ ε : ℝ, 0 < ε →
        1 - girkoBulkSq p L / ε ^ 2 ≤
          ((Finset.univ.filter fun i : Fin N => ‖lam i‖ < ε).card : ℝ) / (N : ℝ)) ∧
      ((L : ℝ) + ((p : ℝ) - 1) * (1 - geomWeight p L)) / ((L : ℝ) * ((p : ℝ) + 1)) ≤
        ((Finset.univ.filter fun i : Fin N => ‖lam i‖ < 1).card : ℝ) / (N : ℝ) := by
  dsimp only
  set N : ℕ := L * (M - 1)
  have hN_pos : 0 < N := Nat.mul_pos (by omega) (by omega)
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hgb := girkoBulkSq_bounds_b21 hp hL
  -- Step 1: Prove collisionCount p M c ≤ 1 whenever gcd(|c|, M) = 1!
  have hcoll_le1 : collisionCount p M c ≤ 1 := by
    by_cases hcop1 : Nat.Coprime M (p - 1)
    · rw [(collisionCount_unlocked_and_locked_b21 (c := c) hp hcop).1 hcop1]
    · have hg_ne1 : Nat.gcd M (p - 1) ≠ 1 := hcop1
      have hg_pos : 0 < Nat.gcd M (p - 1) := Nat.gcd_pos_of_pos_left (p - 1) (NeZero.pos M)
      have hlock : ∃ q : ℕ, 2 ≤ q ∧ q ∣ M ∧ q ∣ (p - 1) :=
        ⟨Nat.gcd M (p - 1), by omega, Nat.gcd_dvd_left M (p - 1), Nat.gcd_dvd_right M (p - 1)⟩
      rw [(collisionCount_unlocked_and_locked_b21 (c := c) hp hcop).2 hcopc hlock]
      exact Nat.zero_le 1
  -- Step 2: Establish ‖S_perp(1)‖_F² ≤ N * girkoBulkSq p L!
  have hfrob_ub : frobNormSq (perpSubMat (symmMarkovSMat p L M c 1)) ≤ (N : ℝ) * girkoBulkSq p L := by
    have h4 := (universal_all_prime_exact_frobenius_norm_and_collision_dichotomy_on_V_perp
      hp hL hcop c).2.1 1 norm_one
    have hEq := h4.2.2.2
    rw [Complex.one_re, mul_one] at hEq
    have hle1 : (collisionCount p M c : ℝ) - 1 ≤ 0 := by
      have : (collisionCount p M c : ℝ) ≤ 1 := by exact_mod_cast hcoll_le1
      linarith
    have hcoef_nn : 0 ≤ 2 * geomWeight p L / ((p : ℝ) + 1) :=
      div_nonneg (mul_nonneg (by norm_num) (le_of_lt (geomWeight_pos_b21 (by omega) L)))
        (by positivity)
    have hN_cast : (N : ℝ) = ((M : ℝ) - 1) * (L : ℝ) := by
      dsimp only [N]
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]; ring
    rw [hN_cast]
    nlinarith
  -- Step 3: Prove Q_perp(1) and S_perp(1) are similar (hence have identical charpoly)!
  have hQ_S_char :
      (perpSubMat (markovOpQMat p L M c 1)).charpoly =
        (perpSubMat (symmMarkovSMat p L M c 1)).charpoly := by
    let Dp : Matrix (Fin L × {r : ZMod M // r ≠ 0}) (Fin L × {r : ZMod M // r ≠ 0}) ℂ :=
      Matrix.diagonal fun x => ((Real.sqrt (piFiber p L x.1) : ℝ) : ℂ)
    have hDp_det : Dp.det ≠ 0 := by
      rw [Matrix.det_diagonal]
      refine Finset.prod_ne_zero_iff.2 fun x _ => Complex.ofReal_ne_zero.2 ?_
      exact ne_of_gt (Real.sqrt_pos.2 (piFiber_pos_b21 (by omega) (by omega) x.1))
    have hmul : perpSubMat (symmMarkovSMat p L M c 1) * Dp =
        Dp * perpSubMat (markovOpQMat p L M c 1) := by
      ext ⟨j, r⟩ ⟨k, s⟩
      dsimp only [Dp]
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      have hscale := blockDftMat_conj_S_eq_scale_b21 (p := p) (L := L) (M := M) c 1 j k r.val s.val
      have hdef_S : perpSubMat (symmMarkovSMat p L M c 1) (j, r) (k, s) =
          (blockDftMat_b21 L M * symmMarkovSMat p L M c 1 * (blockDftMat_b21 L M).conjTranspose)
            (j, r.val) (k, s.val) := rfl
      have hdef_Q : perpSubMat (markovOpQMat p L M c 1) (j, r) (k, s) =
          (blockDftMat_b21 L M * markovOpQMat p L M c 1 * (blockDftMat_b21 L M).conjTranspose)
            (j, r.val) (k, s.val) := rfl
      rw [hdef_S, hdef_Q, hscale]
      have hk_ne : ((Real.sqrt (piFiber p L k) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (ne_of_gt (Real.sqrt_pos.2 (piFiber_pos_b21 (by omega) (by omega) k)))
      push_cast; field_simp [hk_ne]
    exact (Matrix.charpoly_eq_of_mul_eq_mul hDp_det hmul).symm
  -- Step 4: Reindex Fin L × {r : ZMod M // r ≠ 0} ≃ Fin N and apply Householder Schur inequality!
  have hcard_nz : Fintype.card {r : ZMod M // r ≠ 0} = M - 1 := by
    have hcard0 : Fintype.card {r : ZMod M // r = 0} = 1 := Fintype.card_unique
    rw [Fintype.card_subtype_compl, ZMod.card M, hcard0]
  have hcard_prod : Fintype.card (Fin L × {r : ZMod M // r ≠ 0}) = N := by
    rw [Fintype.card_prod, Fintype.card_fin, hcard_nz]
  let eN : (Fin L × {r : ZMod M // r ≠ 0}) ≃ Fin N := Fintype.equivFinOfCardEq hcard_prod
  let S_fin : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.reindex eN eN (perpSubMat (symmMarkovSMat p L M c 1))
  have hS_fin_char : S_fin.charpoly = (perpSubMat (symmMarkovSMat p L M c 1)).charpoly :=
    Matrix.charpoly_reindex eN _
  have hS_fin_frob : frobNormSq S_fin = frobNormSq (perpSubMat (symmMarkovSMat p L M c 1)) := by
    unfold frobNormSq S_fin
    rw [← Fintype.sum_equiv eN
      (fun x => ∑ j : Fin N, ‖(Matrix.reindex eN eN (perpSubMat (symmMarkovSMat p L M c 1))) (eN x) j‖ ^ 2)
      (fun i => ∑ j : Fin N, ‖(Matrix.reindex eN eN (perpSubMat (symmMarkovSMat p L M c 1))) i j‖ ^ 2)
      (fun _ => rfl)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Fintype.sum_equiv eN
      (fun y => ‖(Matrix.reindex eN eN (perpSubMat (symmMarkovSMat p L M c 1))) (eN x) (eN y)‖ ^ 2)
      (fun j => ‖(Matrix.reindex eN eN (perpSubMat (symmMarkovSMat p L M c 1))) (eN x) j‖ ^ 2)
      (fun _ => rfl)]
    refine Finset.sum_congr rfl fun y _ => by simp
  rcases schur_inequality_fin_b21 N S_fin with ⟨lam, hchar, hschur⟩
  rw [hS_fin_char, ← hQ_S_char] at hchar
  rw [hS_fin_frob] at hschur
  have hsum_ub : ∑ i : Fin N, ‖lam i‖ ^ 2 ≤ (N : ℝ) * girkoBulkSq p L := le_trans hschur hfrob_ub
  have hmean_ub : (1 / (N : ℝ)) * ∑ i : Fin N, ‖lam i‖ ^ 2 ≤ girkoBulkSq p L := by
    have hmul := mul_le_mul_of_nonneg_left hsum_ub (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
    have hcancel : (1 / (N : ℝ)) * ((N : ℝ) * girkoBulkSq p L) = girkoBulkSq p L := by
      field_simp [ne_of_gt hN_rpos]
    linarith
  -- Step 5: 1-line Markov inequality for ALL ε > 0!
  have hmarkov : ∀ ε : ℝ, 0 < ε →
      1 - girkoBulkSq p L / ε ^ 2 ≤
        ((Finset.univ.filter fun i : Fin N => ‖lam i‖ < ε).card : ℝ) / (N : ℝ) := by
    intro ε hε
    let bad : Finset (Fin N) := Finset.univ.filter fun i : Fin N => ¬ ‖lam i‖ < ε
    let good : Finset (Fin N) := Finset.univ.filter fun i : Fin N => ‖lam i‖ < ε
    have hcard_sum : good.card + bad.card = N := by
      have hdisj : Disjoint good bad := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        exact (Finset.mem_filter.1 hi2).2 (Finset.mem_filter.1 hi1).2
      have hunion : good ∪ bad = Finset.univ := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, good, bad]
        exact em (‖lam i‖ < ε)
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hbad_lb : (bad.card : ℝ) * ε ^ 2 ≤ ∑ i : Fin N, ‖lam i‖ ^ 2 := by
      calc
        (bad.card : ℝ) * ε ^ 2 = ∑ _i ∈ bad, ε ^ 2 := by simp
        _ ≤ ∑ i ∈ bad, ‖lam i‖ ^ 2 := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hge : ε ≤ ‖lam i‖ := not_lt.1 (Finset.mem_filter.1 hi).2
            nlinarith
        _ ≤ ∑ i : Fin N, ‖lam i‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ bad) (fun _ _ _ => sq_nonneg _)
    have hbad_div : (bad.card : ℝ) / (N : ℝ) ≤ girkoBulkSq p L / ε ^ 2 := by
      rw [div_le_div_iff₀ hN_rpos (pow_pos hε 2)]
      linarith
    have hcast_sum : (good.card : ℝ) + (bad.card : ℝ) = (N : ℝ) := by exact_mod_cast hcard_sum
    have hgood_eq : (good.card : ℝ) / (N : ℝ) = 1 - (bad.card : ℝ) / (N : ℝ) := by
      field_simp [ne_of_gt hN_rpos]; linarith
    linarith
  have hunit_disk :
      ((L : ℝ) + ((p : ℝ) - 1) * (1 - geomWeight p L)) / ((L : ℝ) * ((p : ℝ) + 1)) ≤
        ((Finset.univ.filter fun i : Fin N => ‖lam i‖ < 1).card : ℝ) / (N : ℝ) := by
    have h1 := hmarkov 1 zero_lt_one
    unfold girkoBulkSq at h1
    norm_num at h1
    linarith
  exact ⟨lam, hchar, hmean_ub, hgb.2.1, hmarkov, hunit_disk⟩

/-! ## §4B. Sharper Factored Schur–Girko Bulk Eigenvalue Gap Theorem (`[KP3]`) -/

private theorem factGirkoBulkSq_strict_dominance_b21 {p L : ℕ} (hp : 2 ≤ p) (hL : 2 ≤ L) :
    0 < factGirkoBulkSq p L ∧
    factGirkoBulkSq p L + ((L : ℝ) - 1) / ((L : ℝ) * ((p : ℝ) + 1) ^ 2) < girkoBulkSq p L := by
  have hp_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hL_r : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hpos : 0 < factGirkoBulkSq p L := by unfold factGirkoBulkSq; positivity
  -- Bernoulli strict inequality: for 0 < x < 1 and L ≥ 2, (1 - x)^L > 1 - L * x!
  have hbern : ∀ n : ℕ, 2 ≤ n → ∀ x : ℝ, 0 < x → x < 1 →
      1 - (n : ℝ) * x < (1 - x) ^ n := by
    intro n hn x hx0 hx1
    induction n with
    | zero => omega
    | succ m ih =>
        by_cases hm : m = 1
        · subst hm
          have h1 : (1 - x) ^ 2 - (1 - 2 * x) = x ^ 2 := by ring
          have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx0
          norm_num; linarith
        · have hm2 : 2 ≤ m := by omega
          have hih := ih hm2
          have h1mx : 0 < 1 - x := by linarith
          have hmul : (1 - (m : ℝ) * x) * (1 - x) < (1 - x) ^ m * (1 - x) :=
            mul_lt_mul_of_pos_right hih h1mx
          have hmx2 : 0 < (m : ℝ) * x ^ 2 := by
            have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
            positivity
          rw [pow_succ]
          push_cast
          nlinarith
  have hq_eq : (p : ℝ) / ((p : ℝ) + 1) = 1 - 1 / ((p : ℝ) + 1) := by
    have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hp1]; ring
  have hx0 : (0 : ℝ) < 1 / ((p : ℝ) + 1) := by positivity
  have hx1 : 1 / ((p : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hqL_gt : 1 - (L : ℝ) / ((p : ℝ) + 1) < geomWeight p L := by
    unfold geomWeight
    rw [hq_eq]
    have h1 := hbern L hL (1 / ((p : ℝ) + 1)) hx0 hx1
    rwa [mul_one_div] at h1
  have hdiff : girkoBulkSq p L - (factGirkoBulkSq p L + ((L : ℝ) - 1) / ((L : ℝ) * ((p : ℝ) + 1) ^ 2)) =
      (((p : ℝ) ^ 2 - 1) * (geomWeight p L - (1 - (L : ℝ) / ((p : ℝ) + 1)))) /
        ((L : ℝ) * ((p : ℝ) + 1) ^ 2) := by
    unfold girkoBulkSq factGirkoBulkSq
    have hLne : (L : ℝ) ≠ 0 := by positivity
    have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hLne, hp1]; ring
  have hnum_pos : 0 < ((p : ℝ) ^ 2 - 1) * (geomWeight p L - (1 - (L : ℝ) / ((p : ℝ) + 1))) := by
    have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 - 1 := by nlinarith
    have hq_pos : 0 < geomWeight p L - (1 - (L : ℝ) / ((p : ℝ) + 1)) := by linarith
    positivity
  have hdiff_pos : 0 < girkoBulkSq p L -
      (factGirkoBulkSq p L + ((L : ℝ) - 1) / ((L : ℝ) * ((p : ℝ) + 1) ^ 2)) := by
    rw [hdiff]
    exact div_pos hnum_pos (by positivity)
  exact ⟨hpos, by linarith⟩

private theorem frobNormSq_1D_V0_Vperp_pythagoras_b21 {M : ℕ} [NeZero M]
    (A : Matrix (ZMod M) (ZMod M) ℂ) (α : ℂ)
    (h00 : (dftMat M * A * (dftMat M).conjTranspose) 0 0 = α)
    (h0r : ∀ r : ZMod M, r ≠ 0 → (dftMat M * A * (dftMat M).conjTranspose) 0 r = 0)
    (hr0 : ∀ r : ZMod M, r ≠ 0 → (dftMat M * A * (dftMat M).conjTranspose) r 0 = 0) :
    frobNormSq A = ‖α‖ ^ 2 + frobNormSq (perpSubMat1D A) := by
  let B : Matrix (ZMod M) (ZMod M) ℂ := dftMat M * A * (dftMat M).conjTranspose
  have hu := dftMat_unitary_b21 M
  have hpres : frobNormSq A = frobNormSq B :=
    (frobNormSq_unitary_conj_b21 (dftMat M) A hu.1 hu.2).symm
  rw [hpres]
  unfold frobNormSq
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod M))]
  congr 1
  · rw [Finset.sum_eq_single (0 : ZMod M)]
    · dsimp only [B]; rw [h00]
    · intro s _ hs; dsimp only [B]; rw [h0r s hs, norm_zero, zero_pow (by norm_num)]
    · intro h; exact absurd (Finset.mem_univ (0 : ZMod M)) h
  · have hinner : ∀ r (hr : r ∈ Finset.univ.erase (0 : ZMod M)),
        ∑ s : ZMod M, ‖B r s‖ ^ 2 =
          ∑ s : {x : ZMod M // x ≠ 0}, ‖perpSubMat1D A ⟨r, (Finset.mem_erase.1 hr).1⟩ s‖ ^ 2 := by
      intro r hr
      have hr' : r ≠ 0 := (Finset.mem_erase.1 hr).1
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod M))]
      have hBr0 : B r 0 = 0 := hr0 r hr'
      rw [hBr0, norm_zero, zero_pow (by norm_num), zero_add]
      refine Finset.sum_bij (fun s hs => (⟨s, (Finset.mem_erase.1 hs).1⟩ : {x : ZMod M // x ≠ 0}))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun ⟨s, hs⟩ _ => ⟨s, Finset.mem_erase.2 ⟨hs, Finset.mem_univ s⟩, rfl⟩)
        (fun _ _ => rfl)
    refine Finset.sum_bij (fun r hr => (⟨r, (Finset.mem_erase.1 hr).1⟩ : {x : ZMod M // x ≠ 0}))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun ⟨r, hr⟩ _ => ⟨r, Finset.mem_erase.2 ⟨hr, Finset.mem_univ r⟩, rfl⟩)
      (fun r hr => hinner r hr)

private theorem frobNormSq_smul_b21 {ι : Type*} [Fintype ι] (α : ℂ) (A : Matrix ι ι ℂ) :
    frobNormSq (α • A) = ‖α‖ ^ 2 * frobNormSq A := by
  unfold frobNormSq
  simp_rw [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]

private theorem frobNormSq_C_and_U2_perp_b21 {p M : ℕ} [NeZero M] (hp : 2 ≤ p)
    (hcop : Nat.Coprime M (2 * p)) (c : ℤ) :
    frobNormSq (perpSubMat1D (doublingPermMat M)) = (M : ℝ) - 1 ∧
    frobNormSq (perpSubMat1D (transferOpCMat p M c 1)) =
      ((M : ℝ) - 1) * (1 + 1 / (p : ℝ) ^ 2) + ((collisionCount p M c : ℝ) - 1) * (2 / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hcopp : Nat.Coprime p M := (Nat.coprime_mul_iff_right.1 hcop).2.symm
  have hup : IsUnit (p : ZMod M) := isUnit_natCast_of_coprime_b21 hcopp
  have hp_mul : (p : ZMod M) * (p : ZMod M)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hup
  have hds := permMat_doublyStoch_b21 hcop c
  have hU2_blk := doublyStoch_dft_block_b21 (doublingPermMat M) hds.1 hds.2.1
  have hUodd_blk := doublyStoch_dft_block_b21 (oddBranchPermMat p M c) hds.2.2.1 hds.2.2.2
  have hU2_full : frobNormSq (doublingPermMat M) = (M : ℝ) := by
    unfold frobNormSq
    have hrow : ∀ n : ZMod M, ∑ m : ZMod M, ‖doublingPermMat M n m‖ ^ 2 = 1 := fun n => by
      rw [Finset.sum_eq_single (2 * n)]
      · simp [doublingPermMat]
      · intro m _ hm; simp [doublingPermMat, hm]
      · intro h; exact absurd (Finset.mem_univ (2 * n)) h
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, ZMod.card M, nsmul_eq_mul, mul_one]
  have hU2_perp : frobNormSq (perpSubMat1D (doublingPermMat M)) = (M : ℝ) - 1 := by
    have hpy := frobNormSq_1D_V0_Vperp_pythagoras_b21 (doublingPermMat M) 1
      hU2_blk.1 hU2_blk.2.1 hU2_blk.2.2
    rw [hU2_full, norm_one, one_pow] at hpy
    linarith
  -- Compute frobNormSq (transferOpCMat p M c 1) = M * (1 + 1/p²) + coll * (2/p)!
  have hcoll_iff : ∀ n : ZMod M,
      (p : ZMod M)⁻¹ * (2 * n - (c : ZMod M)) = 2 * n ↔
        2 * ((p : ZMod M) - 1) * n + (c : ZMod M) = 0 := fun n => by
    constructor
    · intro h
      have h1 := congrArg ((p : ZMod M) * ·) h
      rw [← mul_assoc, hp_mul, one_mul] at h1
      linear_combination -h1
    · intro h
      have h1 : 2 * n - (c : ZMod M) = (p : ZMod M) * (2 * n) := by linear_combination -h
      rw [h1, ← mul_assoc, ZMod.inv_mul_of_unit _ hup, one_mul]
  have hC_full : frobNormSq (transferOpCMat p M c 1) =
      (M : ℝ) * (1 + 1 / (p : ℝ) ^ 2) + (collisionCount p M c : ℝ) * (2 / (p : ℝ)) := by
    unfold frobNormSq
    have hrow : ∀ n : ZMod M,
        ∑ m : ZMod M, ‖transferOpCMat p M c 1 n m‖ ^ 2 =
          (1 + 1 / (p : ℝ) ^ 2) +
            if 2 * ((p : ZMod M) - 1) * n + (c : ZMod M) = 0 then 2 / (p : ℝ) else 0 := by
      intro n
      set mD : ZMod M := 2 * n
      set mR : ZMod M := (p : ZMod M)⁻¹ * (2 * n - (c : ZMod M))
      by_cases hcoll : mR = mD
      · have hcond : 2 * ((p : ZMod M) - 1) * n + (c : ZMod M) = 0 := (hcoll_iff n).1 hcoll
        simp only [hcond, ↓reduceIte]
        rw [Finset.sum_eq_single mD]
        · have hD1 : doublingPermMat M n mD = 1 := by simp [doublingPermMat, mD]
          have hR1 : oddBranchPermMat p M c n mD = 1 := by
            unfold oddBranchPermMat
            have : mD = (p : ZMod M)⁻¹ * (2 * n - (c : ZMod M)) := hcoll.symm
            simp [this]
          unfold transferOpCMat
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hD1, hR1, mul_one]
          have hrew : (1 : ℂ) + (1 : ℂ) / (p : ℂ) = Complex.ofReal (1 + 1 / (p : ℝ)) := by
            push_cast; rfl
          rw [hrew, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          field_simp [ne_of_gt hp_pos]; ring
        · intro m _ hm
          have hmR : m ≠ mR := by rw [hcoll]; exact hm
          simp [transferOpCMat, doublingPermMat, oddBranchPermMat, hm, hmR, mD, mR]
        · intro h; exact absurd (Finset.mem_univ mD) h
      · have hcond : 2 * ((p : ZMod M) - 1) * n + (c : ZMod M) ≠ 0 := fun h => hcoll ((hcoll_iff n).2 h)
        simp only [hcond, ↓reduceIte, add_zero]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ mD)]
        rw [← Finset.add_sum_erase (Finset.univ.erase mD) _
          (Finset.mem_erase.2 ⟨hcoll, Finset.mem_univ mR⟩)]
        have hrest : ∑ m ∈ (Finset.univ.erase mD).erase mR, ‖transferOpCMat p M c 1 n m‖ ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun m hm => ?_
          have h1 : m ≠ mR := (Finset.mem_erase.1 hm).1
          have h2 : m ≠ mD := (Finset.mem_erase.1 (Finset.mem_erase.1 hm).2).1
          simp [transferOpCMat, doublingPermMat, oddBranchPermMat, h1, h2, mD, mR]
        rw [hrest, add_zero]
        have hmD_t : ‖transferOpCMat p M c 1 n mD‖ ^ 2 = 1 := by
          have hD1 : doublingPermMat M n mD = 1 := by simp [doublingPermMat, mD]
          have hR0 : oddBranchPermMat p M c n mD = 0 := by
            unfold oddBranchPermMat
            have : mD ≠ (p : ZMod M)⁻¹ * (2 * n - (c : ZMod M)) := Ne.symm hcoll
            simp [this]
          simp [transferOpCMat, hD1, hR0]
        have hmR_t : ‖transferOpCMat p M c 1 n mR‖ ^ 2 = 1 / (p : ℝ) ^ 2 := by
          have hR1 : oddBranchPermMat p M c n mR = 1 := by simp [oddBranchPermMat, mR]
          have hD0 : doublingPermMat M n mR = 0 := by
            unfold doublingPermMat
            have : mR ≠ 2 * n := hcoll
            simp [this]
          unfold transferOpCMat
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hD0, hR1, zero_add, mul_one]
          have hrew : (1 : ℂ) / (p : ℂ) = Complex.ofReal (1 / (p : ℝ)) := by push_cast; rfl
          rw [hrew, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, one_pow]
        rw [hmD_t, hmR_t]
    simp_rw [hrow, Finset.sum_add_distrib]
    congr 1
    · simp only [Finset.sum_const, Finset.card_univ, ZMod.card M, nsmul_eq_mul]; ring
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rfl
  have hC_conj : dftMat M * transferOpCMat p M c 1 * (dftMat M).conjTranspose =
      dftMat M * doublingPermMat M * (dftMat M).conjTranspose +
        ((1 : ℂ) / (p : ℂ)) • (dftMat M * oddBranchPermMat p M c * (dftMat M).conjTranspose) := by
    unfold transferOpCMat
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hC_py := frobNormSq_1D_V0_Vperp_pythagoras_b21 (transferOpCMat p M c 1)
    ((1 : ℂ) + (1 : ℂ) / (p : ℂ))
    (by rw [hC_conj]; simp [hU2_blk.1, hUodd_blk.1])
    (fun r hr => by rw [hC_conj]; simp [hU2_blk.2.1 r hr, hUodd_blk.2.1 r hr])
    (fun r hr => by rw [hC_conj]; simp [hU2_blk.2.2 r hr, hUodd_blk.2.2 r hr])
  have hnorm_v0 : ‖(1 : ℂ) + (1 : ℂ) / (p : ℂ)‖ ^ 2 = 1 + 1 / (p : ℝ) ^ 2 + 2 / (p : ℝ) := by
    have hrew : (1 : ℂ) + (1 : ℂ) / (p : ℂ) = Complex.ofReal (1 + 1 / (p : ℝ)) := by push_cast; rfl
    rw [hrew, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp [ne_of_gt hp_pos]; ring
  rw [hC_full, hnorm_v0] at hC_py
  exact ⟨hU2_perp, by linarith⟩

/--
**§4B (`[KP3]`): Sharper Factored Schur–Girko Bulk Eigenvalue Gap Theorem on `Q_{p, L, M, c}(1)|_{V_⊥}`.**

Combining the `§1` exact `V_⊥` charpoly factorization (`[KN3A]`) with Householder Schur's inequality (`§3`)
applied separately to `q • C_perp(1)` and each `(q ζ_L^r) • U₂_perp` (`r = 1..L - 1`) STRICTLY tightens
the uniform `M`-independent mean-square eigenvalue bound from `girkoBulkSq p L` to:
$$\mathrm{factGirkoBulkSq}(p, L) \;=\; \frac{L p^2 + 1}{L (p + 1)^2} \;<\; \mathrm{girkoBulkSq}(p, L) - \frac{L - 1}{L (p + 1)^2} \;<\; \frac{p}{p + 1} \;<\; 1$$
for EVERY `p ≥ 2`, `L ≥ 2`, `M ≥ 2` (`gcd(M, 2 p) = 1`), and EVERY coprime `c : ℤ` (BOTH unlocked
AND at Mechanism A Lock!), upgrading the open-unit-disk bulk eigenvalue fraction to:
$$\frac{\#\{i : \|\lambda_i\| < 1\}}{L (M - 1)} \;\ge\; \frac{2 L p + L - 1}{L (p + 1)^2}$$
(Collatz `p = 3, L = 2`: `factGirkoBulkSq 3 2 = 19 / 32 < 41 / 64`, so **AT LEAST `13 / 32 = 40.625%`**
of ALL `2 (M - 1)` nontrivial eigenvalues satisfy `‖λ_i‖ < 1` for EVERY `M`!).
-/
theorem universal_all_prime_factored_schur_girko_bulk_eigenvalue_gap_on_V_perp
    {p L M : ℕ} [NeZero L] [NeZero M] (hp : 2 ≤ p) (hL : 2 ≤ L) (hM : 2 ≤ M)
    (hcop : Nat.Coprime M (2 * p)) {c : ℤ} (hcopc : Nat.Coprime c.natAbs M) :
    let N : ℕ := L * (M - 1)
    0 < factGirkoBulkSq p L ∧
    factGirkoBulkSq p L + ((L : ℝ) - 1) / ((L : ℝ) * ((p : ℝ) + 1) ^ 2) < girkoBulkSq p L ∧
    ∃ lam : Fin N → ℂ,
      (perpSubMat (markovOpQMat p L M c 1)).charpoly =
        ∏ i : Fin N, (Polynomial.X - Polynomial.C (lam i)) ∧
      (1 / (N : ℝ)) * ∑ i : Fin N, ‖lam i‖ ^ 2 ≤ factGirkoBulkSq p L ∧
      (∀ ε : ℝ, 0 < ε →
        1 - factGirkoBulkSq p L / ε ^ 2 ≤
          ((Finset.univ.filter fun i : Fin N => ‖lam i‖ < ε).card : ℝ) / (N : ℝ)) ∧
      (2 * (L : ℝ) * (p : ℝ) + (L : ℝ) - 1) / ((L : ℝ) * ((p : ℝ) + 1) ^ 2) ≤
        ((Finset.univ.filter fun i : Fin N => ‖lam i‖ < 1).card : ℝ) / (N : ℝ) := by
  dsimp only
  set N : ℕ := L * (M - 1)
  set K : ℕ := M - 1
  set q : ℂ := (p : ℂ) / ((p : ℂ) + 1)
  let r0 : Fin L := ⟨0, NeZero.pos L⟩
  have hN_pos : 0 < N := Nat.mul_pos (by omega) (by omega)
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hdom := factGirkoBulkSq_strict_dominance_b21 hp hL
  have hq_norm : ‖q‖ = (p : ℝ) / ((p : ℝ) + 1) := by
    dsimp only [q]
    have hrew : (p : ℂ) / ((p : ℂ) + 1) = Complex.ofReal ((p : ℝ) / ((p : ℝ) + 1)) := by
      push_cast; rfl
    rw [hrew, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  -- Step 1: Bound collisionCount ≤ 1 and get Frobenius norms of q • C_perp(1) and (q ζ^r) • U₂_perp!
  have hcoll_le1 : collisionCount p M c ≤ 1 := by
    by_cases hcop1 : Nat.Coprime M (p - 1)
    · rw [(collisionCount_unlocked_and_locked_b21 (c := c) hp hcop).1 hcop1]
    · have hg_ne1 : Nat.gcd M (p - 1) ≠ 1 := hcop1
      have hg_pos : 0 < Nat.gcd M (p - 1) := Nat.gcd_pos_of_pos_left (p - 1) (NeZero.pos M)
      have hlock : ∃ d : ℕ, 2 ≤ d ∧ d ∣ M ∧ d ∣ (p - 1) :=
        ⟨Nat.gcd M (p - 1), by omega, Nat.gcd_dvd_left M (p - 1), Nat.gcd_dvd_right M (p - 1)⟩
      rw [(collisionCount_unlocked_and_locked_b21 (c := c) hp hcop).2 hcopc hlock]
      exact Nat.zero_le 1
  have hCU := frobNormSq_C_and_U2_perp_b21 hp hcop c
  have hK_cast : (K : ℝ) = (M : ℝ) - 1 := by
    dsimp only [K]; rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
  have hfrob_C_ub : frobNormSq (q • perpSubMat1D (transferOpCMat p M c 1)) ≤
      (K : ℝ) * ((p : ℝ) ^ 2 + 1) / ((p : ℝ) + 1) ^ 2 := by
    rw [frobNormSq_smul_b21, hq_norm, hCU.2]
    have hle1 : (collisionCount p M c : ℝ) - 1 ≤ 0 := by
      have : (collisionCount p M c : ℝ) ≤ 1 := by exact_mod_cast hcoll_le1
      linarith
    have h2p_nn : 0 ≤ 2 / (p : ℝ) := by positivity
    have hC_le : ((M : ℝ) - 1) * (1 + 1 / (p : ℝ) ^ 2) +
        ((collisionCount p M c : ℝ) - 1) * (2 / (p : ℝ)) ≤ (K : ℝ) * (1 + 1 / (p : ℝ) ^ 2) := by
      rw [hK_cast]; nlinarith
    have hmul := mul_le_mul_of_nonneg_left hC_le (sq_nonneg ((p : ℝ) / ((p : ℝ) + 1)))
    have halg : ((p : ℝ) / ((p : ℝ) + 1)) ^ 2 * ((K : ℝ) * (1 + 1 / (p : ℝ) ^ 2)) =
        (K : ℝ) * ((p : ℝ) ^ 2 + 1) / ((p : ℝ) + 1) ^ 2 := by
      have hp_ne : (p : ℝ) ≠ 0 := by positivity
      have hp1_ne : (p : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hp_ne, hp1_ne]
    linarith
  have hfrob_U_eq : ∀ r : Fin L,
      frobNormSq ((q * rootOfUnity L r.val) • perpSubMat1D (doublingPermMat M)) =
        (K : ℝ) * ((p : ℝ) ^ 2 / ((p : ℝ) + 1) ^ 2) := fun r => by
    rw [frobNormSq_smul_b21, norm_mul, hq_norm, rootOfUnity_norm_b21, mul_one, hCU.1, ← hK_cast,
      div_pow]
    ring
  -- Step 2: Reindex {r : ZMod M // r ≠ 0} ≃ Fin K and apply Householder Schur to each factor!
  have hcard_nz : Fintype.card {r : ZMod M // r ≠ 0} = K := by
    have hcard0 : Fintype.card {r : ZMod M // r = 0} = 1 := Fintype.card_unique
    rw [Fintype.card_subtype_compl, ZMod.card M, hcard0]
  let eK : {r : ZMod M // r ≠ 0} ≃ Fin K := Fintype.equivFinOfCardEq hcard_nz
  have hfrob_reidx : ∀ A : Matrix {r : ZMod M // r ≠ 0} {r : ZMod M // r ≠ 0} ℂ,
      frobNormSq (Matrix.reindex eK eK A) = frobNormSq A := fun A => by
    unfold frobNormSq
    rw [← Fintype.sum_equiv eK
      (fun x => ∑ j : Fin K, ‖(Matrix.reindex eK eK A) (eK x) j‖ ^ 2)
      (fun i => ∑ j : Fin K, ‖(Matrix.reindex eK eK A) i j‖ ^ 2) (fun _ => rfl)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Fintype.sum_equiv eK
      (fun y => ‖(Matrix.reindex eK eK A) (eK x) (eK y)‖ ^ 2)
      (fun j => ‖(Matrix.reindex eK eK A) (eK x) j‖ ^ 2) (fun _ => rfl)]
    refine Finset.sum_congr rfl fun y _ => by simp
  let factorMat : Fin L → Matrix {r : ZMod M // r ≠ 0} {r : ZMod M // r ≠ 0} ℂ := fun r =>
    if r = r0 then q • perpSubMat1D (transferOpCMat p M c 1)
    else (q * rootOfUnity L r.val) • perpSubMat1D (doublingPermMat M)
  have hschur_r : ∀ r : Fin L, ∃ lamr : Fin K → ℂ,
      (factorMat r).charpoly = ∏ j : Fin K, (Polynomial.X - Polynomial.C (lamr j)) ∧
      ∑ j : Fin K, ‖lamr j‖ ^ 2 ≤ frobNormSq (factorMat r) := fun r => by
    rcases schur_inequality_fin_b21 K (Matrix.reindex eK eK (factorMat r)) with ⟨lamr, hc, hs⟩
    rw [Matrix.charpoly_reindex] at hc
    rw [hfrob_reidx] at hs
    exact ⟨lamr, hc, hs⟩
  choose lamBlk hcharBlk hschurBlk using hschur_r
  -- Step 3: Combine into a single eigenvalue family lam : Fin N → ℂ via Fin L × Fin K ≃ Fin N!
  have hcard_prod : Fintype.card (Fin L × Fin K) = N := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  let eProd : (Fin L × Fin K) ≃ Fin N := Fintype.equivFinOfCardEq hcard_prod
  let lam : Fin N → ℂ := fun i => lamBlk (eProd.symm i).1 (eProd.symm i).2
  have hchar_N : (perpSubMat (markovOpQMat p L M c 1)).charpoly =
      ∏ i : Fin N, (Polynomial.X - Polynomial.C (lam i)) := by
    have hfac :
        (perpSubMat (markovOpQMat p L M c 1)).charpoly =
          (q • perpSubMat1D (transferOpCMat p M c 1)).charpoly *
            ∏ r ∈ (Finset.univ : Finset (Fin L)).erase r0,
              ((q * rootOfUnity L r.val) • perpSubMat1D (doublingPermMat M)).charpoly :=
      (universal_all_prime_exact_charpoly_factorization_Q_into_C_and_U2 hp hL hcop c 1).2.2.1.2
    rw [hfac]
    have hprod_eq :
        ∏ i : Fin N, (Polynomial.X - Polynomial.C (lam i)) =
          ∏ r : Fin L, (factorMat r).charpoly := by
      rw [← Fintype.prod_equiv eProd
        (fun x : Fin L × Fin K => Polynomial.X - Polynomial.C (lamBlk x.1 x.2))
        (fun i : Fin N => Polynomial.X - Polynomial.C (lam i))
        (fun x => by simp [lam])]
      rw [Fintype.prod_prod_type]
      exact Finset.prod_congr rfl fun r _ => (hcharBlk r).symm
    rw [hprod_eq, ← Finset.mul_prod_erase Finset.univ (fun r : Fin L => (factorMat r).charpoly)
      (Finset.mem_univ r0)]
    congr 1
    refine Finset.prod_congr rfl fun r hr => ?_
    have hne : r ≠ r0 := (Finset.mem_erase.1 hr).1
    simp [factorMat, hne]
  have hsum_ub : ∑ i : Fin N, ‖lam i‖ ^ 2 ≤ (N : ℝ) * factGirkoBulkSq p L := by
    have hsum_eq : ∑ i : Fin N, ‖lam i‖ ^ 2 = ∑ r : Fin L, ∑ j : Fin K, ‖lamBlk r j‖ ^ 2 := by
      rw [← Fintype.sum_equiv eProd
        (fun x : Fin L × Fin K => ‖lamBlk x.1 x.2‖ ^ 2)
        (fun i : Fin N => ‖lam i‖ ^ 2) (fun x => by simp [lam])]
      rw [Fintype.sum_prod_type]
    rw [hsum_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r0)]
    have h0_le : ∑ j : Fin K, ‖lamBlk r0 j‖ ^ 2 ≤ (K : ℝ) * ((p : ℝ) ^ 2 + 1) / ((p : ℝ) + 1) ^ 2 := by
      have h1 := hschurBlk r0
      simp only [factorMat, ↓reduceIte] at h1
      exact le_trans h1 hfrob_C_ub
    have hrest_le : ∑ r ∈ Finset.univ.erase r0, ∑ j : Fin K, ‖lamBlk r j‖ ^ 2 ≤
        ((L : ℝ) - 1) * ((K : ℝ) * ((p : ℝ) ^ 2 / ((p : ℝ) + 1) ^ 2)) := by
      have hterm : ∀ r ∈ Finset.univ.erase r0,
          ∑ j : Fin K, ‖lamBlk r j‖ ^ 2 ≤ (K : ℝ) * ((p : ℝ) ^ 2 / ((p : ℝ) + 1) ^ 2) := fun r hr => by
        have hne : r ≠ r0 := (Finset.mem_erase.1 hr).1
        have h1 := hschurBlk r
        simp only [factorMat, hne, ↓reduceIte] at h1
        rw [hfrob_U_eq r] at h1
        exact h1
      calc
        ∑ r ∈ Finset.univ.erase r0, ∑ j : Fin K, ‖lamBlk r j‖ ^ 2 ≤
            ∑ _r ∈ Finset.univ.erase r0, ((K : ℝ) * ((p : ℝ) ^ 2 / ((p : ℝ) + 1) ^ 2)) :=
              Finset.sum_le_sum hterm
        _ = ((L : ℝ) - 1) * ((K : ℝ) * ((p : ℝ) ^ 2 / ((p : ℝ) + 1) ^ 2)) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r0), Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
    have htot_eq : (K : ℝ) * ((p : ℝ) ^ 2 + 1) / ((p : ℝ) + 1) ^ 2 +
        ((L : ℝ) - 1) * ((K : ℝ) * ((p : ℝ) ^ 2 / ((p : ℝ) + 1) ^ 2)) =
        (N : ℝ) * factGirkoBulkSq p L := by
      unfold factGirkoBulkSq
      have hN_cast : (N : ℝ) = (L : ℝ) * (K : ℝ) := by dsimp only [N, K]; push_cast; rfl
      have hLne : (L : ℝ) ≠ 0 := by positivity
      have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
      rw [hN_cast]; field_simp [hLne, hp1]; ring
    linarith
  have hmean_ub : (1 / (N : ℝ)) * ∑ i : Fin N, ‖lam i‖ ^ 2 ≤ factGirkoBulkSq p L := by
    have hmul := mul_le_mul_of_nonneg_left hsum_ub (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
    have hcancel : (1 / (N : ℝ)) * ((N : ℝ) * factGirkoBulkSq p L) = factGirkoBulkSq p L := by
      field_simp [ne_of_gt hN_rpos]
    linarith
  have hmarkov : ∀ ε : ℝ, 0 < ε →
      1 - factGirkoBulkSq p L / ε ^ 2 ≤
        ((Finset.univ.filter fun i : Fin N => ‖lam i‖ < ε).card : ℝ) / (N : ℝ) := by
    intro ε hε
    let bad : Finset (Fin N) := Finset.univ.filter fun i : Fin N => ¬ ‖lam i‖ < ε
    let good : Finset (Fin N) := Finset.univ.filter fun i : Fin N => ‖lam i‖ < ε
    have hcard_sum : good.card + bad.card = N := by
      have hdisj : Disjoint good bad := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        exact (Finset.mem_filter.1 hi2).2 (Finset.mem_filter.1 hi1).2
      have hunion : good ∪ bad = Finset.univ := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, good, bad]
        exact em (‖lam i‖ < ε)
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hbad_lb : (bad.card : ℝ) * ε ^ 2 ≤ ∑ i : Fin N, ‖lam i‖ ^ 2 := by
      calc
        (bad.card : ℝ) * ε ^ 2 = ∑ _i ∈ bad, ε ^ 2 := by simp
        _ ≤ ∑ i ∈ bad, ‖lam i‖ ^ 2 := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hge : ε ≤ ‖lam i‖ := not_lt.1 (Finset.mem_filter.1 hi).2
            nlinarith
        _ ≤ ∑ i : Fin N, ‖lam i‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ bad) (fun _ _ _ => sq_nonneg _)
    have hbad_div : (bad.card : ℝ) / (N : ℝ) ≤ factGirkoBulkSq p L / ε ^ 2 := by
      rw [div_le_div_iff₀ hN_rpos (pow_pos hε 2)]
      linarith
    have hcast_sum : (good.card : ℝ) + (bad.card : ℝ) = (N : ℝ) := by exact_mod_cast hcard_sum
    have hgood_eq : (good.card : ℝ) / (N : ℝ) = 1 - (bad.card : ℝ) / (N : ℝ) := by
      field_simp [ne_of_gt hN_rpos]; linarith
    linarith
  have hunit_disk :
      (2 * (L : ℝ) * (p : ℝ) + (L : ℝ) - 1) / ((L : ℝ) * ((p : ℝ) + 1) ^ 2) ≤
        ((Finset.univ.filter fun i : Fin N => ‖lam i‖ < 1).card : ℝ) / (N : ℝ) := by
    have h1 := hmarkov 1 zero_lt_one
    have hsub : 1 - factGirkoBulkSq p L / 1 ^ 2 =
        (2 * (L : ℝ) * (p : ℝ) + (L : ℝ) - 1) / ((L : ℝ) * ((p : ℝ) + 1) ^ 2) := by
      unfold factGirkoBulkSq
      have hLne : (L : ℝ) ≠ 0 := by positivity
      have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hLne, hp1]; ring
    linarith
  exact ⟨hdom.1, hdom.2, lam, hchar_N, hmean_ub, hmarkov, hunit_disk⟩

/-! ## §5. Unified Phase 25 Pillar 3 Batch 21 Master Theorem -/

/--
**§5: Unified Phase 25 Pillar 3 Batch 21 Master Theorem — Exact `4`-Line Non-Commutative `Q → C`
Charpoly & `1D + 2D + 3D` Floquet Monodromy Factorization (`[KN3A]` + `[KO3]`), Exact `V_⊥`
Frobenius Identity (`[KM3]` + `[KN3B]`), & Factored Schur–Girko Bulk Eigenvalue Gap (`[KM3]` + `[KP3]`).**

Packages all four Phase 25 Pillar 3 breakthroughs in one universal theorem across ALL `p ≥ 2`, `L ≥ 2`,
`M ≥ 2` (`gcd(M, 2 p) = 1`), and ALL coprime `c : ℤ`:
- **§1 (`[KN3A]` + `[KO3]`)**: Exact single-step full & `V_⊥` charpoly factorization AND exact all-`k`
  (`∀ φs : List ℂ`) `1D + 2D + 3D` Floquet monodromy charpoly factorization & spectral-radius transfer;
- **§2 (`[KM3]` + `[KN3B]`)**: Exact `V_⊥` Frobenius norm identity with exact unlocked (`coll = 1`)
  cancellation and Mechanism A Lock (`coll = 0`) strict tightening;
- **§3–§4B (`[KM3]` + `[KP3]`)**: Universal Householder Schur's inequality & factored uniform
  `M`-independent Schur–Girko bulk eigenvalue gap (`factGirkoBulkSq p L < girkoBulkSq p L - (L - 1)/(L(p+1)²)`,
  upgrading open-unit-disk bulk mass to `≥ (2 L p + L - 1)/(L(p+1)²)`, with exact Collatz `p = 3, L = 2`
  constants `factGirkoBulkSq 3 2 = 19 / 32 < 41 / 64 = girkoBulkSq 3 2` → **`≥ 13 / 32 = 40.625%`**!!).
-/
theorem universal_all_prime_exact_charpoly_factorization_and_schur_girko_bulk_master
    {p L M : ℕ} [NeZero L] [NeZero M] (hp : 2 ≤ p) (hL : 2 ≤ L) (hM : 2 ≤ M)
    (hcop : Nat.Coprime M (2 * p)) {c : ℤ} (hcopc : Nat.Coprime c.natAbs M) :
    let q : ℂ := (p : ℂ) / ((p : ℂ) + 1)
    let r0 : Fin L := ⟨0, NeZero.pos L⟩
    let N : ℕ := L * (M - 1)
    -- [§1A] Exact full & V_⊥ non-commutative charpoly factorization for ALL φ : ℂ
    (∀ φ : ℂ,
      (markovOpQMat p L M c φ).charpoly =
        (q • transferOpCMat p M c φ).charpoly *
          ∏ r ∈ (Finset.univ : Finset (Fin L)).erase r0,
            ((q * rootOfUnity L r.val) • doublingPermMat M).charpoly ∧
      (perpSubMat (markovOpQMat p L M c φ)).charpoly =
        (q • perpSubMat1D (transferOpCMat p M c φ)).charpoly *
          ∏ r ∈ (Finset.univ : Finset (Fin L)).erase r0,
            ((q * rootOfUnity L r.val) • perpSubMat1D (doublingPermMat M)).charpoly) ∧
    -- [§1B] Exact 1D + 2D + 3D Floquet monodromy charpoly factorization for EVERY sequence φs : List ℂ
    (∀ φs : List ℂ,
      ((φs.map (markovOpQMat p L M c)).prod).charpoly =
        ((q ^ φs.length) • (φs.map (transferOpCMat p M c)).prod).charpoly *
          ∏ r ∈ (Finset.univ : Finset (Fin L)).erase r0,
            (((q * rootOfUnity L r.val) ^ φs.length) • (doublingPermMat M ^ φs.length)).charpoly) ∧
    -- [§2] Exact V_⊥ Frobenius norm identity for ALL unit φ
    (∀ φ : ℂ, ‖φ‖ = 1 →
      frobNormSq (perpSubMat (symmMarkovSMat p L M c φ)) =
        ((M : ℝ) - 1) * (L : ℝ) * girkoBulkSq p L +
          ((collisionCount p M c : ℝ) - 1) * (2 * geomWeight p L / ((p : ℝ) + 1)) * φ.re) ∧
    -- [§3-§4B] Sharper factored M-independent Schur-Girko bulk eigenvalue gap (EVEN at Lock A & M → ∞!)
    (factGirkoBulkSq p L + ((L : ℝ) - 1) / ((L : ℝ) * ((p : ℝ) + 1) ^ 2) < girkoBulkSq p L ∧
      ∃ lam : Fin N → ℂ,
        (perpSubMat (markovOpQMat p L M c 1)).charpoly =
          ∏ i : Fin N, (Polynomial.X - Polynomial.C (lam i)) ∧
        (1 / (N : ℝ)) * ∑ i : Fin N, ‖lam i‖ ^ 2 ≤ factGirkoBulkSq p L ∧
        (2 * (L : ℝ) * (p : ℝ) + (L : ℝ) - 1) / ((L : ℝ) * ((p : ℝ) + 1) ^ 2) ≤
          ((Finset.univ.filter fun i : Fin N => ‖lam i‖ < 1).card : ℝ) / (N : ℝ)) ∧
    -- Concrete Collatz (p = 3, L = 2) bulk constants: 19/32 < 41/64 (open-unit-disk bulk ≥ 13/32 = 40.625%!)
    (factGirkoBulkSq 3 2 = 19 / 32 ∧ (13 / 32 : ℝ) = 1 - factGirkoBulkSq 3 2 ∧
      girkoBulkSq 3 2 = 41 / 64 ∧ (23 / 64 : ℝ) = 1 - girkoBulkSq 3 2) := by
  dsimp only
  refine ⟨fun φ => ?_, fun φs => ?_, fun φ hφ => ?_, ?_, ?_⟩
  · have h1 := universal_all_prime_exact_charpoly_factorization_Q_into_C_and_U2 hp hL hcop c φ
    exact ⟨h1.1, h1.2.2.1.2⟩
  · exact (universal_all_prime_exact_floquet_monodromy_charpoly_and_spectral_reduction
      hp hL hcop c φs).1
  · exact (universal_all_prime_exact_frobenius_norm_and_collision_dichotomy_on_V_perp
      hp hL hcop c).2.1 φ hφ |>.2.2.2
  · rcases universal_all_prime_factored_schur_girko_bulk_eigenvalue_gap_on_V_perp
      hp hL hM hcop hcopc with ⟨_, hdom, lam, hchar, hmean, _, hdisk⟩
    exact ⟨hdom, lam, hchar, hmean, hdisk⟩
  · unfold factGirkoBulkSq girkoBulkSq geomWeight; norm_num

end UniversalAllPrimeExactCharpolyFactorizationAndSchurGirkoBulkGapOnWeightedMarkov

end
