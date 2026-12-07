module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Universal All-Prime Arrowhead `U D Uᴴ` Determinant, Left/Right Arrowhead PSD Operator Inequalities, `2`-Step Quantitative `L²(π_p)` Poincaré Theorem (`1D` + `3D` + Lock A + Partial Lock B `V_free`), and Exact `4`-Way CRT Orthogonal Splitting (`[KS3]` + `[KT3]` + `[KU3]`)

This standalone pure-Mathlib module formalizes **Phase 25 Pillar 3 Batch 23 (`[KS3]` + `[KT3]` + `[KU3]`)**,
establishing an unconditional, **zero-eigenvalue, zero-SVD, zero-`L_p`-step-walk** quantitative `L²(π_p)`
spectral-gap theory for EVERY `p ≥ 2`, `L ≥ 2`, `M ≥ 2` (`gcd(M, 2 p) = 1`), `c : ℤ`, and `‖φ‖ = 1`:

1. **§1 (`[KS3]`): Exact Arrowhead `U D Uᴴ` Factorization, All-Prime Determinant, & `L - 2` Singular Vectors**:
   For the `L × L` fiber symbol `M_p(λ) = F_S + λ (e₀ rᵀ)` (`‖λ‖ = 1`), proves the exact upper-unitriangular
   factorization `I_L - M_p(λ) M_p(λ)ᴴ = U_ah(λ) D_ah(λ) U_ah(λ)ᴴ` (`det(U_ah) = 1`), yielding in two lines:
   $$\det\big(I_L - M_p(\lambda)\,M_p(\lambda)^\dagger\big) \;=\; \left(\frac{p}{(p + 1)^2}\right)^L \|\lambda - 1\|^2
     \;=\; 4\left(\frac{p}{(p + 1)^2}\right)^L \sin^2\!\left(\frac{\theta}{2}\right) \qquad (\lambda = e^{i\theta}),$$
   AND constructs `L - 2` explicit linearly independent singular vectors `v_j = √q e_{j+1} - e_{j+2}` with
   exact singular value `√q` (`(M_p M_pᴴ) v_j = q v_j`)!
2. **§2 (`[KU3]` + `[KS3]`): Exact Left & Right Sum-of-Squares Identities, Left & Right Arrowhead PSD
   Operator Inequalities, & `1`-Step `L²(π_p)` Contraction Gap**:
   Proves the EXACT algebraic sum-of-squares identities for BOTH `‖x‖₂² - ‖S(φ)ᴴ x‖₂²` and
   `‖x‖₂² - ‖S(φ) x‖₂²`, deriving directly (ZERO SVD / spectral theorem!) BOTH operator inequalities with
   `c_op(p, L) := q^L / (2 (p + 1)²)`:
   $$I - S(\varphi)\,S(\varphi)^\dagger \;\succeq\; c_{\mathrm{op}}(p, L)\big(I_L \otimes |V - I|^2\big), \qquad
     I - S(\varphi)^\dagger S(\varphi) \;\succeq\; c_{\mathrm{op}}(p, L)\big(I_L \otimes |W - I|^2\big),$$
   where `V = φ U_odd U₂ᴴ` and `W = φ U₂ᴴ U_odd`, PLUS `[KS3]`'s exact `1`-step `L²(π_p)` contraction gap!
3. **§3 (`[KT3A]` + `[KU3]`): Universal All-Prime `k = 2` Quantitative `L²(π_p)` Poincaré Theorem
   (`3D_{ξ = 0, η ≠ 0}`, `2×` Sharper Than `[KU3]`, ZERO `L_p`-Step Walk, Incl. Lock A `(7, 3)`)**:
   Proves the exact `p, φ`-independent additive commutator `V Wᴴ = T_{2⁻¹ c}` and via 5 lines of
   Cauchy–Schwarz + Parallelogram on `h = S(φ) f` proves for EVERY `p ≥ 2, L ≥ 2, M ≥ 2`, `gcd(c, M) = 1`,
   `‖φ‖ = 1`:
   $$\big\|Q_{p, L, M, c}(\varphi)^2 f\big\|_{L^2(\pi_p)}^2 \;\le\; \frac{1}{1 + \kappa}\,\|f\|_{L^2(\pi_p)}^2,
     \qquad \kappa \;=\; \frac{q^L}{(p + 1)^2}\,\min\!\left(\sin^2\!\left(\frac{\pi}{M}\right),\;\|\varphi - 1\|^2\right),$$
   which is STRICTLY `< 1` for EVERY `φ ≠ 1` (even Lock A `(7, 3)`, `L' ∣ ord_M(p)`, and `p = 13, L = 12`!)
   and `2×` sharper than `[KU3]`!
4. **§4 (`[KU3]` + `[KT3A]`): Universal `V_free(M - d)` `k = 2` Quantitative `L²(π_p)` Poincaré Theorem
   (EVEN AT `φ = 1` [`1D`]!) & Sharp Partial Lock B Necessity Falsification (`B_3(-5), M = 35, φ = -1`)**:
   For EVERY `d = gcd(c.natAbs, M) < M` and EVERY `‖φ‖ = 1` (INCLUDING `φ = 1` `1D`!!), proves strict
   `k = 2` `L²(π_p)` contraction on `V_free(M - d) = ker(P_quot(d))` with the EVEN SHARPER rate
   `κ_free = (q^L / (p + 1)²) sin²(π d / M)` (at `d = 1, φ = 1`: unconditional `1D` `k = 2` Poincaré gap on
   `V_⊥` for ALL `px + c`, including `3x + 1` and `7x + 1` Lock A!); AND proves sharpness via an explicit
   nonzero `f_alt ∈ V_quot(5) ∩ V_⊥` at `B_3(-5), M = 35, φ = -1` satisfying `Q(-1) f_alt = -f_alt`,
   `Q(-1)² f_alt = +f_alt`!
5. **§5 (`[KT3B]`): Exact `4`-Way CRT Orthogonal Decomposition (`M = M₁ M₂`, `gcd(M₁, M₂) = 1`) Commuting
   `100%` with Householder `U = O_L ⊗ I_M` and `S(φ)`**:
   Proves `P_{M₁} P_{M₂} = P_0`, complete orthogonal resolution `Π₀ + Π₁ + Π₂ + Π_new = I`, all `12` mutual
   orthogonalities `Π_a Π_b = 0`, exact commutation `[U, Π_a] = 0` and `[Π_a, S(φ)] = 0`, all `12` cross-blocks
   `Π_a S(φ) Π_b = 0`, and exact trace dimensions `(L, L(M₁ - 1), L(M₂ - 1), L(M₁ - 1)(M₂ - 1))`!
6. **§6: Unified Phase 25 Pillar 3 Batch 23 Master Theorem & Collatz `p = 3, L = 2` Benchmarks.**
-/

namespace UniversalAllPrimeArrowheadPSDTwoStepQuantitativeL2PiPoincareAndFourWayCRTSplitting

/-! ## §0. Core Definitions: Fiber Symbol `M_p(λ)`, Arrowhead `U_ah, D_ah`, `Q, S, V, W`, `c_op`, & `4`-Way CRT Projectors -/

/-- Geometric fiber weight `q^j = (p / (p + 1))^j`. -/
noncomputable def geomWeight (p j : ℕ) : ℝ :=
  ((p : ℝ) / ((p : ℝ) + 1)) ^ j

/-- Geometric fiber partition function `Z_{p, L} = ∑_{j = 0}^{L - 1} q^j = (p + 1)(1 - q^L)`. -/
noncomputable def geomNormZ (p L : ℕ) : ℝ :=
  ∑ j : Fin L, geomWeight p j.val

/-- Stationary geometric fiber probability `π_p(j) = q^j / Z_{p, L}`. -/
noncomputable def piFiber (p L : ℕ) (j : Fin L) : ℝ :=
  geomWeight p j.val / geomNormZ p L

/-- Unit stationary square-root fiber vector `v_j = √(π_p(j))`. -/
noncomputable def sqrtPiVec (p L : ℕ) (j : Fin L) : ℝ :=
  Real.sqrt (piFiber p L j)

/-- Squared Euclidean `ℓ²` norm on a finite complex vector space. -/
noncomputable def l2NormSq {ι : Type*} [Fintype ι] (x : ι → ℂ) : ℝ :=
  ∑ i : ι, ‖x i‖ ^ 2

/-- Squared `L²(π_p)` norm `∑_{(j, n)} π_p(j) ‖f(j, n)‖²` on `Fin L × ZMod M → ℂ`. -/
noncomputable def l2PiNormSq (p L M : ℕ) [NeZero L] [NeZero M] (f : Fin L × ZMod M → ℂ) : ℝ :=
  ∑ x : Fin L × ZMod M, piFiber p L x.1 * ‖f x‖ ^ 2

/-- Universal Arrowhead PSD operator constant `c_op(p, L) = q^L / (2 (p + 1)²)`. -/
noncomputable def arrowheadPsdConst (p L : ℕ) : ℝ :=
  geomWeight p L / (2 * ((p : ℝ) + 1) ^ 2)

/-- Pure `L × L` complex fiber symbol `M_p(λ) = F_S + λ (e₀ rᵀ)` (`r_k = √(q^k) / (p + 1)`). -/
noncomputable def fiberSymbolM (p L : ℕ) [NeZero L] (lam : ℂ) : Matrix (Fin L) (Fin L) ℂ :=
  fun i j =>
    if i.val = 0 then
      (if j.val = L - 1 then (Real.sqrt (geomWeight p (L + 1)) : ℂ) else 0) +
        lam * ((Real.sqrt (geomWeight p j.val) / ((p : ℝ) + 1) : ℝ) : ℂ)
    else
      if j.val = i.val - 1 then (Real.sqrt (geomWeight p 1) : ℂ) else 0

/-- Exact upper-unitriangular arrowhead factor `U_ah(λ)` (`(U_ah)_{i, i} = 1`, `(U_ah)_{0, j} = -√(q^j) λ`). -/
noncomputable def arrowheadU (p L : ℕ) [NeZero L] (lam : ℂ) : Matrix (Fin L) (Fin L) ℂ :=
  fun i j =>
    if i = j then 1
    else if i.val = 0 then -(Real.sqrt (geomWeight p j.val) : ℂ) * lam
    else 0

/-- Exact diagonal arrowhead Schur factor `D_ah(λ) = diag(q^L (1 - q) ‖λ - 1‖², 1 - q, ..., 1 - q)`. -/
noncomputable def arrowheadD (p L : ℕ) [NeZero L] (lam : ℂ) : Matrix (Fin L) (Fin L) ℂ :=
  Matrix.diagonal fun i : Fin L =>
    if i.val = 0 then
      ((geomWeight p L / ((p : ℝ) + 1) * ‖lam - 1‖ ^ 2 : ℝ) : ℂ)
    else
      ((1 / ((p : ℝ) + 1) : ℝ) : ℂ)

/-- Explicit `L - 2` singular vectors `v_idx = √q e_{idx+1} - e_{idx+2}` of `M_p(λ) M_p(λ)ᴴ` with eigenvalue `q`. -/
noncomputable def sqrtQSingVec (p L : ℕ) (idx : Fin (L - 2)) : Fin L → ℂ :=
  fun j =>
    if j.val = idx.val + 1 then (Real.sqrt (geomWeight p 1) : ℂ)
    else if j.val = idx.val + 2 then -1
    else 0

/-- Doubling permutation matrix `U₂` on `ZMod M`: `(U₂ f)(n) = f(2 n)`. -/
noncomputable def doublingPermMat (M : ℕ) [NeZero M] : Matrix (ZMod M) (ZMod M) ℂ :=
  fun n m => if m = 2 * n then 1 else 0

/-- Odd-branch affine permutation matrix `U_odd` on `ZMod M`: `(U_odd f)(n) = f(p⁻¹ (2 n - c))`. -/
noncomputable def oddBranchPermMat (p M : ℕ) [NeZero M] (c : ℤ) : Matrix (ZMod M) (ZMod M) ℂ :=
  fun n m => if m = (p : ZMod M)⁻¹ * (2 * n - (c : ZMod M)) then 1 else 0

/-- Pure additive translation matrix `T_Δ` on `ZMod M`: `(T_Δ f)(n) = f(n + Δ)`. -/
noncomputable def shiftPermMat (M : ℕ) [NeZero M] (Δ : ZMod M) : Matrix (ZMod M) (ZMod M) ℂ :=
  fun n m => if m = n + Δ then 1 else 0

/-- Left unitary commutator operator `V = φ • (U_odd * U₂ᴴ)` on `ZMod M`. -/
noncomputable def leftUnitV (p M : ℕ) [NeZero M] (c : ℤ) (φ : ℂ) : Matrix (ZMod M) (ZMod M) ℂ :=
  φ • (oddBranchPermMat p M c * (doublingPermMat M).conjTranspose)

/-- Right unitary commutator operator `W = φ • (U₂ᴴ * U_odd)` on `ZMod M`. -/
noncomputable def rightUnitW (p M : ℕ) [NeZero M] (c : ℤ) (φ : ℂ) : Matrix (ZMod M) (ZMod M) ℂ :=
  φ • ((doublingPermMat M).conjTranspose * oddBranchPermMat p M c)

/-- True weighted `L · M`-state Markov operator `Q_{p, L, M, c}(φ)` on `Fin L × ZMod M`. -/
noncomputable def markovOpQMat (p L M : ℕ) [NeZero L] [NeZero M] (c : ℤ) (φ : ℂ) :
    Matrix (Fin L × ZMod M) (Fin L × ZMod M) ℂ :=
  fun x y =>
    if x.1.val = 0 then
      (if y.1.val = L - 1 then (geomWeight p L : ℂ) * doublingPermMat M x.2 y.2 else 0) +
        (φ / ((p : ℂ) + 1)) * (geomWeight p y.1.val : ℂ) * oddBranchPermMat p M c x.2 y.2
    else
      if y.1.val = x.1.val - 1 then doublingPermMat M x.2 y.2 else 0

/-- `L²(π_p)`-symmetrized Markov operator `S_{p, L, M, c}(φ) = D_{√π} Q_{p, L, M, c}(φ) D_{√π}⁻¹`. -/
noncomputable def symmMarkovSMat (p L M : ℕ) [NeZero L] [NeZero M] (c : ℤ) (φ : ℂ) :
    Matrix (Fin L × ZMod M) (Fin L × ZMod M) ℂ :=
  fun x y =>
    ((Real.sqrt (piFiber p L x.1) / Real.sqrt (piFiber p L y.1) : ℝ) : ℂ) *
      markovOpQMat p L M c φ x y

/-- Explicit real symmetric Householder orthogonal `L × L` matrix `O_L` with row `0` = `√π_p`. -/
noncomputable def fiberHouseholderO (p L : ℕ) [NeZero L] : Matrix (Fin L) (Fin L) ℝ :=
  let v := sqrtPiVec p L
  let w : Fin L → ℝ := fun i => v i + if i.val = 0 then 1 else 0
  let denom : ℝ := 2 * (1 + v ⟨0, NeZero.pos L⟩)
  fun i j => (2 / denom) * (w i * w j) - if i = j then 1 else 0

/-- Unitary Kronecker Householder matrix `U = O_L ⊗ I_M` on `Fin L × ZMod M`. -/
noncomputable def kronHouseholderU (p L M : ℕ) [NeZero L] [NeZero M] :
    Matrix (Fin L × ZMod M) (Fin L × ZMod M) ℂ :=
  fun x y => if x.2 = y.2 then ((fiberHouseholderO p L x.1 y.1 : ℝ) : ℂ) else 0

/-- Quotient projector `P_quot(d) = I_L ⊗ P_d` averaging over residue classes mod `d`. -/
noncomputable def quotProjMat (L M d : ℕ) [NeZero L] [NeZero M] :
    Matrix (Fin L × ZMod M) (Fin L × ZMod M) ℂ :=
  fun x y => if x.1 = y.1 ∧ x.2.val % d = y.2.val % d then ((d : ℝ) / (M : ℝ) : ℂ) else 0

/-- `4`-way CRT orthogonal projectors `(Π₀, Π₁, Π₂, Π_new)` indexed by `Fin 4` for `M = M₁ * M₂`. -/
noncomputable def crtFourProj (L M₁ M₂ : ℕ) [NeZero L] [NeZero (M₁ * M₂)] (a : Fin 4) :
    Matrix (Fin L × ZMod (M₁ * M₂)) (Fin L × ZMod (M₁ * M₂)) ℂ :=
  let P0 := quotProjMat L (M₁ * M₂) 1
  let P1 := quotProjMat L (M₁ * M₂) M₁
  let P2 := quotProjMat L (M₁ * M₂) M₂
  match a.val with
  | 0 => P0
  | 1 => P1 - P0
  | 2 => P2 - P0
  | _ => 1 - P1 - P2 + P0

/-- Sharp Partial Lock B witness at `B_3(-5), M = 35, φ = -1`: alternating mod-`5` vector in `V_quot(5) ∩ V_⊥`
satisfying `Q(-1) f_alt = -f_alt` and `Q(-1)² f_alt = +f_alt`. -/
noncomputable def partialLockBAltVec35 : Fin 2 × ZMod 35 → ℂ :=
  fun x =>
    let r := x.2.val % 5
    if r = 1 ∨ r = 4 then 1 else if r = 2 ∨ r = 3 then -1 else 0

/-! ### Private Algebraic, Norm, Unitary, & Trigonometric Helpers -/

private theorem geomWeight_pos_b23 {p : ℕ} (hp : 1 ≤ p) (j : ℕ) :
    0 < geomWeight p j := by
  unfold geomWeight
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  positivity

private theorem geomWeight_lt_one_b23 {p : ℕ} (hp : 1 ≤ p) {j : ℕ} (hj : 1 ≤ j) :
    geomWeight p j < 1 := by
  unfold geomWeight
  have hlt : (p : ℝ) / ((p : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hnn : (0 : ℝ) ≤ (p : ℝ) / ((p : ℝ) + 1) := by positivity
  exact pow_lt_one₀ hnn hlt (by omega)

private theorem geomWeight_add_b23 (p a b : ℕ) :
    geomWeight p a * geomWeight p b = geomWeight p (a + b) := by
  unfold geomWeight; rw [← pow_add]

private theorem geomNormZ_eq_b23 (p L : ℕ) :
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

private theorem geomNormZ_pos_b23 {p L : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L) :
    0 < geomNormZ p L := by
  rw [geomNormZ_eq_b23]
  have hlt := geomWeight_lt_one_b23 hp hL
  have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  nlinarith

private theorem piFiber_pos_b23 {p L : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L) (j : Fin L) :
    0 < piFiber p L j :=
  div_pos (geomWeight_pos_b23 hp j.val) (geomNormZ_pos_b23 hp hL)

private theorem isUnit_natCast_of_coprime_b23 {a M : ℕ} [NeZero M] (hcop : Nat.Coprime a M) :
    IsUnit (a : ZMod M) :=
  (ZMod.isUnit_iff_coprime a M).2 hcop

private theorem l2NormSq_nonneg_b23 {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    0 ≤ l2NormSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Exact complex inner-product expansion `‖a - b‖² = ‖a‖² + ‖b‖² - 2 (star a * b).re`. -/
private theorem norm_sub_sq_complex_b23 (a b : ℂ) :
    ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (star a * b).re := by
  have h1 : ‖a - b‖ ^ 2 = (star (a - b) * (a - b)).re := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have ha : ‖a‖ ^ 2 = (star a * a).re := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hb : ‖b‖ ^ 2 = (star b * b).re := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hsym : (star b * a).re = (star a * b).re := by
    have hconj : star (star a * b) = star b * a := by
      simp only [star_mul, star_star]
    rw [← hconj, Complex.star_def, Complex.conj_re]
  rw [h1, ha, hb]
  have hexp : star (a - b) * (a - b) = star a * a + star b * b - star a * b - star b * a := by
    rw [star_sub]; ring
  rw [hexp, Complex.sub_re, Complex.sub_re, Complex.add_re, hsym]
  ring

/-- Exact complex inner-product expansion `‖a + b‖² = ‖a‖² + ‖b‖² + 2 (star a * b).re`. -/
private theorem norm_add_sq_complex_b23 (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (star a * b).re := by
  have h := norm_sub_sq_complex_b23 a (-b)
  simp only [sub_neg_eq_add, norm_neg, mul_neg, Complex.neg_re] at h
  linarith

/-- Weighted `2`-term Cauchy–Schwarz on `ℂ`: `‖a + b‖² ≤ 2 ‖a‖² + 2 ‖b‖²`. -/
private theorem norm_add_sq_le_two_b23 (a b : ℂ) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 := norm_add_sq_complex_b23 a b
  have h2 := norm_sub_sq_complex_b23 a b
  have hnn : 0 ≤ ‖a - b‖ ^ 2 := sq_nonneg _
  linarith

/-- Weighted `3`-term Cauchy–Schwarz on `ℂ`: for `w1, w2, w3 > 0`,
`‖a + b + c‖² ≤ (w1 + w2 + w3) (‖a‖² / w1 + ‖b‖² / w2 + ‖c‖² / w3)`. -/
private theorem norm_add_three_weighted_sq_b23 (a b c : ℂ) {w1 w2 w3 : ℝ}
    (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3) :
    ‖a + b + c‖ ^ 2 ≤ (w1 + w2 + w3) * (‖a‖ ^ 2 / w1 + ‖b‖ ^ 2 / w2 + ‖c‖ ^ 2 / w3) := by
  have htri : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    le_trans (norm_add_le (a + b) c) (add_le_add (norm_add_le a b) le_rfl)
  have hsq : ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (a + b + c), norm_nonneg a, norm_nonneg b, norm_nonneg c]) htri
  have hcs : (‖a‖ + ‖b‖ + ‖c‖) ^ 2 ≤ (w1 + w2 + w3) * (‖a‖ ^ 2 / w1 + ‖b‖ ^ 2 / w2 + ‖c‖ ^ 2 / w3) := by
    have hdiff : (w1 + w2 + w3) * (‖a‖ ^ 2 / w1 + ‖b‖ ^ 2 / w2 + ‖c‖ ^ 2 / w3) - (‖a‖ + ‖b‖ + ‖c‖) ^ 2 =
        (w1 * ‖b‖ - w2 * ‖a‖) ^ 2 / (w1 * w2) +
        (w1 * ‖c‖ - w3 * ‖a‖) ^ 2 / (w1 * w3) +
        (w2 * ‖c‖ - w3 * ‖b‖) ^ 2 / (w2 * w3) := by
      have h1 : w1 ≠ 0 := ne_of_gt hw1
      have h2 : w2 ≠ 0 := ne_of_gt hw2
      have h3 : w3 ≠ 0 := ne_of_gt hw3
      field_simp [h1, h2, h3]
      ring
    have hnn : 0 ≤ (w1 * ‖b‖ - w2 * ‖a‖) ^ 2 / (w1 * w2) +
        (w1 * ‖c‖ - w3 * ‖a‖) ^ 2 / (w1 * w3) +
        (w2 * ‖c‖ - w3 * ‖b‖) ^ 2 / (w2 * w3) := by positivity
    linarith
  exact le_trans hsq hcs

/-- Exact trigonometric chord identity `‖Complex.exp (2 * θ * Complex.I) - 1‖² = 4 * (Real.sin θ)²`. -/
private theorem norm_exp_two_mul_I_sub_one_sq_b23 (θ : ℝ) :
    ‖Complex.exp ((2 * θ : ℝ) * Complex.I) - 1‖ ^ 2 = 4 * (Real.sin θ) ^ 2 := by
  rw [Complex.exp_mul_I]
  have hcos : Complex.cos ((2 * θ : ℝ) : ℂ) = (Real.cos (2 * θ) : ℂ) := (Complex.ofReal_cos (2 * θ)).symm
  have hsin : Complex.sin ((2 * θ : ℝ) : ℂ) = (Real.sin (2 * θ) : ℂ) := (Complex.ofReal_sin (2 * θ)).symm
  rw [hcos, hsin]
  have hre : ((Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * Complex.I - 1).re =
      Real.cos (2 * θ) - 1 := by
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re, mul_zero]; ring
  have him : ((Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * Complex.I - 1).im =
      Real.sin (2 * θ) := by
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_im, mul_zero, mul_one, zero_add, sub_zero]; ring
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  have htrig := Real.sin_sq_add_cos_sq (2 * θ)
  have hcos2 := Real.cos_two_mul θ
  nlinarith [sq (Real.cos (2 * θ)), sq (Real.sin (2 * θ)), sq (Real.cos θ), sq (Real.sin θ),
    Real.sin_sq_add_cos_sq θ]

/-- Symmetry monotonicity of `Real.sin` on `[a, π - a]` for `0 ≤ a ≤ π / 2`. -/
private theorem sin_ge_sin_of_mem_Icc_b23 {a b : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ Real.pi / 2)
    (hab : a ≤ b) (hb : b ≤ Real.pi - a) :
    Real.sin a ≤ Real.sin b := by
  by_cases hmid : b ≤ Real.pi / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hmid hab
  · rw [← Real.sin_pi_sub b]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)

/-- Exact Cauchy–Schwarz for `l2NormSq`: `|(∑ i, star (x i) * y i).re|² ≤ l2NormSq x * l2NormSq y`
and vector inner product `l2NormSq (A *ᵥ f) ^ 2 ≤ l2NormSq f * l2NormSq (Aᴴ *ᵥ (A *ᵥ f))`. -/
private theorem l2NormSq_mulVec_sq_le_adj_b23 {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (f : ι → ℂ) :
    (l2NormSq (Matrix.mulVec A f)) ^ 2 ≤
      l2NormSq f * l2NormSq (Matrix.mulVec A.conjTranspose (Matrix.mulVec A f)) := by
  let h := Matrix.mulVec A f
  let g := Matrix.mulVec A.conjTranspose h
  have hdot : (l2NormSq h : ℂ) = ∑ i : ι, star (f i) * g i := by
    have hlhs : (l2NormSq h : ℂ) = ∑ j : ι, star (h j) * h j := by
      unfold l2NormSq
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    rw [hlhs]
    have hexp : ∀ j : ι, star (h j) * h j =
        ∑ i : ι, star (f i) * (A.conjTranspose i j * h j) := fun j => by
      have hhj : star (h j) = ∑ i : ι, star (f i) * A.conjTranspose i j := by
        dsimp only [h]
        rw [Matrix.mulVec, dotProduct, star_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [star_mul, Matrix.conjTranspose_apply]
      rw [hhj, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]
    rfl
  have hle_sum : l2NormSq h ≤ ∑ i : ι, ‖f i‖ * ‖g i‖ := by
    have hnorm : l2NormSq h = ‖(l2NormSq h : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (l2NormSq_nonneg_b23 h)]
    rw [hnorm, hdot]
    calc
      ‖∑ i : ι, star (f i) * g i‖ ≤ ∑ i : ι, ‖star (f i) * g i‖ := norm_sum_le _ _
      _ = ∑ i : ι, ‖f i‖ * ‖g i‖ := by
          refine Finset.sum_congr rfl fun i _ => by rw [norm_mul, norm_star]
  have hcs : (∑ i : ι, ‖f i‖ * ‖g i‖) ^ 2 ≤ l2NormSq f * l2NormSq g :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖f i‖) (fun i => ‖g i‖)
  have hsum_nn : 0 ≤ ∑ i : ι, ‖f i‖ * ‖g i‖ :=
    Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg (f i)) (norm_nonneg (g i))
  have hsq : (l2NormSq h) ^ 2 ≤ (∑ i : ι, ‖f i‖ * ‖g i‖) ^ 2 :=
    sq_le_sq' (by linarith [l2NormSq_nonneg_b23 h, hsum_nn]) hle_sum
  exact le_trans hsq hcs

/-- Norm of `A` equals norm of `Aᴴ`: if `∀ x, l2NormSq (Aᴴ *ᵥ x) ≤ C * l2NormSq x` (`C ≥ 0`), then
`∀ f, l2NormSq (A *ᵥ f) ≤ C * l2NormSq f`! -/
private theorem l2NormSq_le_of_conjTranspose_le_b23 {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hadj : ∀ x : ι → ℂ, l2NormSq (Matrix.mulVec A.conjTranspose x) ≤ C * l2NormSq x)
    (f : ι → ℂ) :
    l2NormSq (Matrix.mulVec A f) ≤ C * l2NormSq f := by
  have h1 := l2NormSq_mulVec_sq_le_adj_b23 A f
  have h2 := hadj (Matrix.mulVec A f)
  have hnf : 0 ≤ l2NormSq f := l2NormSq_nonneg_b23 f
  have hnh : 0 ≤ l2NormSq (Matrix.mulVec A f) := l2NormSq_nonneg_b23 _
  have hprod : (l2NormSq (Matrix.mulVec A f)) ^ 2 ≤ (C * l2NormSq f) * l2NormSq (Matrix.mulVec A f) := by
    have hmul := mul_le_mul_of_nonneg_left h2 hnf
    nlinarith
  by_cases h0 : l2NormSq (Matrix.mulVec A f) = 0
  · rw [h0]; exact mul_nonneg hC hnf
  · have hpos : 0 < l2NormSq (Matrix.mulVec A f) := lt_of_le_of_ne hnh (Ne.symm h0)
    nlinarith

/-! ### Private Unitary Permutation, `V`/`W`, & `S(φ)` Helpers -/

private theorem doublingPermMat_unitary_b23 {M : ℕ} [NeZero M] (hcop2 : Nat.Coprime 2 M) :
    doublingPermMat M * (doublingPermMat M).conjTranspose = 1 ∧
    (doublingPermMat M).conjTranspose * doublingPermMat M = 1 ∧
    ∀ v : ZMod M → ℂ, l2NormSq (Matrix.mulVec (doublingPermMat M) v) = l2NormSq v := by
  rcases isUnit_natCast_of_coprime_b23 hcop2 with ⟨u2, hu2⟩
  have h2_eq : (2 : ZMod M) = (u2 : ZMod M) := hu2.symm
  have hmul1 : doublingPermMat M * (doublingPermMat M).conjTranspose = 1 := by
    ext n m
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (2 * n)]
    · rw [Matrix.conjTranspose_apply]
      unfold doublingPermMat
      have hiff : 2 * n = 2 * m ↔ n = m := by
        rw [h2_eq]
        constructor
        · intro h
          have h1 := congrArg (fun x => ((u2⁻¹ : (ZMod M)ˣ) : ZMod M) * x) h
          simpa [← mul_assoc] using h1
        · intro h; rw [h]
      by_cases hnm : n = m
      · subst hnm; simp
      · have hne : ¬ (2 * n = 2 * m) := fun h => hnm (hiff.1 h)
        simp [hnm, hne]
    · intro k _ hk; simp [doublingPermMat, hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmul2 : (doublingPermMat M).conjTranspose * doublingPermMat M = 1 := by
    ext n m
    rw [Matrix.mul_apply, Matrix.one_apply]
    let k0 : ZMod M := ((u2⁻¹ : (ZMod M)ˣ) : ZMod M) * n
    have hk0 : ∀ k : ZMod M, n = 2 * k ↔ k = k0 := fun k => by
      rw [h2_eq]
      constructor
      · intro h; dsimp only [k0]; rw [h, ← mul_assoc, Units.inv_mul, one_mul]
      · intro h; subst h; dsimp only [k0]; rw [← mul_assoc, Units.mul_inv, one_mul]
    rw [Finset.sum_eq_single k0]
    · rw [Matrix.conjTranspose_apply]
      unfold doublingPermMat
      have hn : n = 2 * k0 := (hk0 k0).2 rfl
      have hiff : m = 2 * k0 ↔ n = m := by rw [← hn]; exact eq_comm
      by_cases hnm : n = m
      · subst hnm; simp [hn]
      · simp only [← hn, hnm, Ne.symm hnm, ↓reduceIte, mul_zero]
    · intro k _ hk
      rw [Matrix.conjTranspose_apply]
      have hne : n ≠ 2 * k := fun h => hk ((hk0 k).1 h)
      simp [doublingPermMat, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hiso : ∀ v : ZMod M → ℂ, l2NormSq (Matrix.mulVec (doublingPermMat M) v) = l2NormSq v := by
    intro v
    have hpt : ∀ n : ZMod M, Matrix.mulVec (doublingPermMat M) v n = v (2 * n) := fun n => by
      simp [Matrix.mulVec, dotProduct, doublingPermMat]
    unfold l2NormSq
    simp_rw [hpt]
    let e : ZMod M ≃ ZMod M :=
      ⟨fun n => (u2 : ZMod M) * n, fun n => ((u2⁻¹ : (ZMod M)ˣ) : ZMod M) * n,
       fun n => by dsimp only; rw [← mul_assoc, Units.inv_mul, one_mul],
       fun n => by dsimp only; rw [← mul_assoc, Units.mul_inv, one_mul]⟩
    exact Fintype.sum_equiv e (fun n => ‖v (2 * n)‖ ^ 2) (fun m => ‖v m‖ ^ 2)
      (fun n => by change ‖v (2 * n)‖ ^ 2 = ‖v ((u2 : ZMod M) * n)‖ ^ 2; rw [h2_eq])
  exact ⟨hmul1, hmul2, hiso⟩

private theorem oddBranchPermMat_unitary_b23 {p M : ℕ} [NeZero M]
    (hcop : Nat.Coprime M (2 * p)) (c : ℤ) :
    oddBranchPermMat p M c * (oddBranchPermMat p M c).conjTranspose = 1 ∧
    (oddBranchPermMat p M c).conjTranspose * oddBranchPermMat p M c = 1 ∧
    ∀ v : ZMod M → ℂ, l2NormSq (Matrix.mulVec (oddBranchPermMat p M c) v) = l2NormSq v := by
  have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop).1.symm
  have hcopP : Nat.Coprime p M := (Nat.coprime_mul_iff_right.1 hcop).2.symm
  rcases isUnit_natCast_of_coprime_b23 hcop2 with ⟨u2, hu2⟩
  rcases isUnit_natCast_of_coprime_b23 hcopP with ⟨up, hup⟩
  have h2_eq : (2 : ZMod M) = (u2 : ZMod M) := hu2.symm
  have hp_inv : (p : ZMod M)⁻¹ = ((up⁻¹ : (ZMod M)ˣ) : ZMod M) := by
    rw [← hup]; exact ZMod.inv_coe_unit up
  let σ : ZMod M ≃ ZMod M :=
    ⟨fun n => (p : ZMod M)⁻¹ * (2 * n - (c : ZMod M)),
     fun m => ((u2⁻¹ : (ZMod M)ˣ) : ZMod M) * ((up : ZMod M) * m + (c : ZMod M)),
     fun n => by
       dsimp only; rw [hp_inv, h2_eq, ← mul_assoc, Units.mul_inv, one_mul]
       have : (u2 : ZMod M) * n - (c : ZMod M) + (c : ZMod M) = (u2 : ZMod M) * n := by ring
       rw [this, ← mul_assoc, Units.inv_mul, one_mul],
     fun m => by
       dsimp only; rw [hp_inv, h2_eq, ← mul_assoc, Units.mul_inv, one_mul]
       have : (up : ZMod M) * m + (c : ZMod M) - (c : ZMod M) = (up : ZMod M) * m := by ring
       rw [this, ← mul_assoc, Units.inv_mul, one_mul]⟩
  have hmat : ∀ n m : ZMod M, oddBranchPermMat p M c n m = if m = σ n then 1 else 0 := fun _ _ => rfl
  have hmul1 : oddBranchPermMat p M c * (oddBranchPermMat p M c).conjTranspose = 1 := by
    ext n m
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ n)]
    · rw [Matrix.conjTranspose_apply, hmat, hmat]
      by_cases hnm : n = m
      · subst hnm; simp
      · have hne : σ n ≠ σ m := fun h => hnm (σ.injective h)
        simp [hnm, hne]
    · intro k _ hk; rw [hmat]; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmul2 : (oddBranchPermMat p M c).conjTranspose * oddBranchPermMat p M c = 1 := by
    ext n m
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ.symm n)]
    · rw [Matrix.conjTranspose_apply, hmat, hmat]
      have hsn : σ (σ.symm n) = n := σ.apply_symm_apply n
      by_cases hnm : n = m
      · subst hnm; simp [hsn]
      · simp only [hsn, hnm, Ne.symm hnm, ↓reduceIte, mul_zero]
    · intro k _ hk
      rw [Matrix.conjTranspose_apply, hmat]
      have hne : n ≠ σ k := fun h => hk (by rw [h, σ.symm_apply_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hiso : ∀ v : ZMod M → ℂ, l2NormSq (Matrix.mulVec (oddBranchPermMat p M c) v) = l2NormSq v := by
    intro v
    have hpt : ∀ n : ZMod M, Matrix.mulVec (oddBranchPermMat p M c) v n = v (σ n) := fun n => by
      simp only [Matrix.mulVec, dotProduct, hmat]
      rw [Finset.sum_eq_single (σ n)]
      · simp
      · intro m _ hm; simp [hm]
      · intro h; exact absurd (Finset.mem_univ _) h
    unfold l2NormSq
    simp_rw [hpt]
    exact Fintype.sum_equiv σ (fun n => ‖v (σ n)‖ ^ 2) (fun m => ‖v m‖ ^ 2) (fun _ => rfl)
  exact ⟨hmul1, hmul2, hiso⟩

private theorem unitary_l2NormSq_isometry_b23 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U.conjTranspose * U = 1) (x : ι → ℂ) :
    l2NormSq (Matrix.mulVec U x) = l2NormSq x := by
  unfold l2NormSq
  have hre : ∀ v : ι → ℂ, ∑ i, ‖v i‖ ^ 2 = (∑ i, star (v i) * v i).re := fun v => by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hre, hre]
  congr 1
  have h1 : ∀ i, star (Matrix.mulVec U x i) * Matrix.mulVec U x i =
      ∑ k, ∑ l, star (x k) * U.conjTranspose k i * (U i l * x l) := fun i => by
    rw [Matrix.mulVec, dotProduct, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [star_mul, Matrix.conjTranspose_apply]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  have hinner : ∀ l : ι,
      ∑ i : ι, star (x k) * U.conjTranspose k i * (U i l * x l) =
        star (x k) * (U.conjTranspose * U) k l * x l := fun l => by
    rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hinner, hU, Matrix.one_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hlk; simp [Ne.symm hlk]
  · intro h; exact absurd (Finset.mem_univ k) h

private theorem leftUnitV_rightUnitW_unitary_b23 {p M : ℕ} [NeZero M]
    (hcop : Nat.Coprime M (2 * p)) (c : ℤ) {φ : ℂ} (hφ : ‖φ‖ = 1) :
    let V := leftUnitV p M c φ
    let W := rightUnitW p M c φ
    (V * V.conjTranspose = 1 ∧ V.conjTranspose * V = 1 ∧
      ∀ v : ZMod M → ℂ, l2NormSq (Matrix.mulVec V v) = l2NormSq v) ∧
    (W * W.conjTranspose = 1 ∧ W.conjTranspose * W = 1 ∧
      ∀ v : ZMod M → ℂ, l2NormSq (Matrix.mulVec W v) = l2NormSq v) := by
  dsimp only
  have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop).1.symm
  have hU2 := doublingPermMat_unitary_b23 hcop2
  have hUo := oddBranchPermMat_unitary_b23 hcop c
  have hφ_mul : φ * star φ = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hφ]; norm_num
  have hφ_mul' : star φ * φ = 1 := by rw [mul_comm]; exact hφ_mul
  have hV1 : leftUnitV p M c φ * (leftUnitV p M c φ).conjTranspose = 1 := by
    unfold leftUnitV
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hφ_mul, one_smul]
    calc
      oddBranchPermMat p M c * (doublingPermMat M).conjTranspose *
          (doublingPermMat M * (oddBranchPermMat p M c).conjTranspose) =
          oddBranchPermMat p M c * ((doublingPermMat M).conjTranspose * doublingPermMat M) *
            (oddBranchPermMat p M c).conjTranspose := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU2.2.1, Matrix.mul_one, hUo.1]
  have hV2 : (leftUnitV p M c φ).conjTranspose * leftUnitV p M c φ = 1 := by
    unfold leftUnitV
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hφ_mul', one_smul]
    calc
      doublingPermMat M * (oddBranchPermMat p M c).conjTranspose *
          (oddBranchPermMat p M c * (doublingPermMat M).conjTranspose) =
          doublingPermMat M * ((oddBranchPermMat p M c).conjTranspose * oddBranchPermMat p M c) *
            (doublingPermMat M).conjTranspose := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUo.2.1, Matrix.mul_one, hU2.1]
  have hW1 : rightUnitW p M c φ * (rightUnitW p M c φ).conjTranspose = 1 := by
    unfold rightUnitW
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hφ_mul, one_smul]
    calc
      (doublingPermMat M).conjTranspose * oddBranchPermMat p M c *
          ((oddBranchPermMat p M c).conjTranspose * doublingPermMat M) =
          (doublingPermMat M).conjTranspose *
            (oddBranchPermMat p M c * (oddBranchPermMat p M c).conjTranspose) *
            doublingPermMat M := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUo.1, Matrix.mul_one, hU2.2.1]
  have hW2 : (rightUnitW p M c φ).conjTranspose * rightUnitW p M c φ = 1 := by
    unfold rightUnitW
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hφ_mul', one_smul]
    calc
      (oddBranchPermMat p M c).conjTranspose * doublingPermMat M *
          ((doublingPermMat M).conjTranspose * oddBranchPermMat p M c) =
          (oddBranchPermMat p M c).conjTranspose *
            (doublingPermMat M * (doublingPermMat M).conjTranspose) *
            oddBranchPermMat p M c := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU2.1, Matrix.mul_one, hUo.2.1]
  exact ⟨⟨hV1, hV2, unitary_l2NormSq_isometry_b23 _ hV2⟩,
    ⟨hW1, hW2, unitary_l2NormSq_isometry_b23 _ hW2⟩⟩

/-- Exact `S(φ)` decomposition `symmMarkovSMat` entries in terms of `√(q^j)` (eliminating `√Z`). -/
private theorem symmMarkovSMat_entry_b23 {p L M : ℕ} [NeZero L] [NeZero M]
    (hp : 1 ≤ p) (hL : 2 ≤ L) (c : ℤ) (φ : ℂ) (u w : Fin L) (n m : ZMod M) :
    symmMarkovSMat p L M c φ (u, n) (w, m) =
      (if u.val = 0 then
        (if w.val = L - 1 then (Real.sqrt (geomWeight p (L + 1)) : ℂ) * doublingPermMat M n m else 0) +
          ((Real.sqrt (geomWeight p w.val) / ((p : ℝ) + 1) : ℝ) : ℂ) * (φ * oddBranchPermMat p M c n m)
       else
        if w.val = u.val - 1 then (Real.sqrt (geomWeight p 1) : ℂ) * doublingPermMat M n m else 0) := by
  have hZpos : 0 < geomNormZ p L := geomNormZ_pos_b23 hp (by omega)
  have hZne : Real.sqrt (geomNormZ p L) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hZpos)
  have hgw_pos : ∀ t : ℕ, 0 < geomWeight p t := fun t => geomWeight_pos_b23 hp t
  unfold symmMarkovSMat markovOpQMat piFiber
  have hratio : Real.sqrt (geomWeight p u.val / geomNormZ p L) /
      Real.sqrt (geomWeight p w.val / geomNormZ p L) =
      Real.sqrt (geomWeight p u.val) / Real.sqrt (geomWeight p w.val) := by
    rw [Real.sqrt_div (le_of_lt (hgw_pos u.val)), Real.sqrt_div (le_of_lt (hgw_pos w.val))]
    field_simp [hZne]
  rw [hratio]
  by_cases hu : u.val = 0
  · simp only [hu, ↓reduceIte]
    have hgw0 : geomWeight p 0 = 1 := by simp [geomWeight]
    rw [hgw0, Real.sqrt_one]
    have hodd :
        ((1 / Real.sqrt (geomWeight p w.val) : ℝ) : ℂ) *
            (φ / ((p : ℂ) + 1) * (geomWeight p w.val : ℂ)) =
          ((Real.sqrt (geomWeight p w.val) / ((p : ℝ) + 1) : ℝ) : ℂ) * φ := by
      have hw_ne : Real.sqrt (geomWeight p w.val) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hgw_pos w.val))
      have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
      have hreal : 1 / Real.sqrt (geomWeight p w.val) * (geomWeight p w.val / ((p : ℝ) + 1)) =
          Real.sqrt (geomWeight p w.val) / ((p : ℝ) + 1) := by
        have hsqw : geomWeight p w.val = Real.sqrt (geomWeight p w.val) * Real.sqrt (geomWeight p w.val) :=
          (Real.mul_self_sqrt (le_of_lt (hgw_pos w.val))).symm
        calc
          1 / Real.sqrt (geomWeight p w.val) * (geomWeight p w.val / ((p : ℝ) + 1)) =
              (Real.sqrt (geomWeight p w.val) * Real.sqrt (geomWeight p w.val)) /
                (Real.sqrt (geomWeight p w.val) * ((p : ℝ) + 1)) := by
                rw [← hsqw]; field_simp [hw_ne, hp1]
          _ = Real.sqrt (geomWeight p w.val) / ((p : ℝ) + 1) := by field_simp [hw_ne]
      have hcast : ((1 / Real.sqrt (geomWeight p w.val) * (geomWeight p w.val / ((p : ℝ) + 1)) : ℝ) : ℂ) =
          ((Real.sqrt (geomWeight p w.val) / ((p : ℝ) + 1) : ℝ) : ℂ) := by exact_mod_cast hreal
      have hL : ((1 / Real.sqrt (geomWeight p w.val) : ℝ) : ℂ) *
            (φ / ((p : ℂ) + 1) * (geomWeight p w.val : ℂ)) =
          ((1 / Real.sqrt (geomWeight p w.val) * (geomWeight p w.val / ((p : ℝ) + 1)) : ℝ) : ℂ) * φ := by
        push_cast; ring
      rw [hL, hcast]
    by_cases hw : w.val = L - 1
    · simp only [hw, ↓reduceIte]
      have hd_coef :
          (1 / Real.sqrt (geomWeight p (L - 1))) * geomWeight p L =
            Real.sqrt (geomWeight p (L + 1)) := by
        have hL1 : Real.sqrt (geomWeight p (L + 1)) * Real.sqrt (geomWeight p (L - 1)) =
            geomWeight p L := by
          rw [← Real.sqrt_mul (le_of_lt (hgw_pos (L + 1)))]
          have hmul : geomWeight p (L + 1) * geomWeight p (L - 1) = (geomWeight p L) ^ 2 := by
            unfold geomWeight; rw [← pow_add, ← pow_mul]; congr 1; omega
          rw [hmul, Real.sqrt_sq (le_of_lt (hgw_pos L))]
        have hne : Real.sqrt (geomWeight p (L - 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hgw_pos (L - 1)))
        field_simp [hne]; rw [mul_comm]; exact hL1.symm
      have hd_c : ((1 / Real.sqrt (geomWeight p (L - 1)) : ℝ) : ℂ) * (geomWeight p L : ℂ) =
          (Real.sqrt (geomWeight p (L + 1)) : ℂ) := by exact_mod_cast hd_coef
      rw [hw] at hodd
      rw [mul_add, ← mul_assoc, hd_c, ← mul_assoc, hodd]; ring
    · simp only [hw, ↓reduceIte, zero_add]
      rw [← mul_assoc, hodd]; ring
  · simp only [hu, ↓reduceIte]
    by_cases hw : w.val = u.val - 1
    · simp only [hw, ↓reduceIte]
      have hd_coef :
          Real.sqrt (geomWeight p u.val) / Real.sqrt (geomWeight p (u.val - 1)) =
            Real.sqrt (geomWeight p 1) := by
        have hu1 : geomWeight p u.val = geomWeight p 1 * geomWeight p (u.val - 1) := by
          rw [geomWeight_add_b23]; congr 1; omega
        rw [hu1, Real.sqrt_mul (le_of_lt (hgw_pos 1))]
        have hne : Real.sqrt (geomWeight p (u.val - 1)) ≠ 0 :=
          ne_of_gt (Real.sqrt_pos.2 (hgw_pos (u.val - 1)))
        field_simp [hne]
      rw [hd_coef]
    · simp [hw]

/-- Exact `L²(π_p)` norm bridge for any power `Q(φ) ^ k` via `D_{√π} Q(φ) D_{√π}⁻¹ = S(φ)`. -/
private theorem l2PiNormSq_pow_eq_symm_b23 {p L M : ℕ} [NeZero L] [NeZero M]
    (hp : 1 ≤ p) (hL : 1 ≤ L) (c : ℤ) (φ : ℂ) (k : ℕ) (f : Fin L × ZMod M → ℂ) :
    l2PiNormSq p L M (Matrix.mulVec (markovOpQMat p L M c φ ^ k) f) =
      l2NormSq (Matrix.mulVec (symmMarkovSMat p L M c φ ^ k)
        (fun x => ((sqrtPiVec p L x.1 : ℝ) : ℂ) * f x)) := by
  let D : Matrix (Fin L × ZMod M) (Fin L × ZMod M) ℂ :=
    Matrix.diagonal fun x => ((sqrtPiVec p L x.1 : ℝ) : ℂ)
  let Dinv : Matrix (Fin L × ZMod M) (Fin L × ZMod M) ℂ :=
    Matrix.diagonal fun x => (((sqrtPiVec p L x.1 : ℝ) : ℂ))⁻¹
  have hsqrt_ne : ∀ j : Fin L, ((sqrtPiVec p L j : ℝ) : ℂ) ≠ 0 := fun j =>
    Complex.ofReal_ne_zero.2 (ne_of_gt (Real.sqrt_pos.2 (piFiber_pos_b23 hp hL j)))
  have hDD : D * Dinv = 1 := by
    ext x y; dsimp only [D, Dinv]
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp [mul_inv_cancel₀ (hsqrt_ne x.1)]
    · simp [hxy]
  have hDinvD : Dinv * D = 1 := by
    ext x y; dsimp only [D, Dinv]
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp [inv_mul_cancel₀ (hsqrt_ne x.1)]
    · simp [hxy]
  have hS1 : D * markovOpQMat p L M c φ * Dinv = symmMarkovSMat p L M c φ := by
    ext x y; dsimp only [D, Dinv]
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    unfold symmMarkovSMat sqrtPiVec
    push_cast; ring
  have hSpow : ∀ t : ℕ, D * (markovOpQMat p L M c φ ^ t) * Dinv = symmMarkovSMat p L M c φ ^ t := by
    intro t
    induction t with
    | zero => simp [hDD]
    | succ t ih =>
        rw [pow_succ', pow_succ']
        calc
          D * (markovOpQMat p L M c φ * markovOpQMat p L M c φ ^ t) * Dinv =
              (D * markovOpQMat p L M c φ) * (Dinv * D) * (markovOpQMat p L M c φ ^ t * Dinv) := by
                rw [hDinvD, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (D * markovOpQMat p L M c φ * Dinv) * (D * markovOpQMat p L M c φ ^ t * Dinv) := by
                simp only [Matrix.mul_assoc]
          _ = symmMarkovSMat p L M c φ * symmMarkovSMat p L M c φ ^ t := by rw [hS1, ih]
  have hmulvec :
      Matrix.mulVec (symmMarkovSMat p L M c φ ^ k) (Matrix.mulVec D f) =
        Matrix.mulVec D (Matrix.mulVec (markovOpQMat p L M c φ ^ k) f) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hSpow k, Matrix.mul_assoc, hDinvD, Matrix.mul_one]
  have hDf : Matrix.mulVec D f = fun x => ((sqrtPiVec p L x.1 : ℝ) : ℂ) * f x := by
    ext x; simp [D, Matrix.mulVec_diagonal]
  rw [← hDf, hmulvec]
  unfold l2PiNormSq l2NormSq
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [D, Matrix.mulVec_diagonal, norm_mul, mul_pow, Complex.norm_real]
  unfold sqrtPiVec
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (le_of_lt (piFiber_pos_b23 hp hL x.1))]

/-! ## §1. Exact Arrowhead `U D Uᴴ` Factorization, All-Prime Determinant, & `L - 2` Singular Vectors (`[KS3]`) -/

/-- **§1 (`[KS3]`): Universal All-Prime Arrowhead `U D Uᴴ` Factorization, Exact Determinant
`(p / (p + 1)²)^L ‖λ - 1‖²` (`= 4 (p / (p + 1)²)^L sin²(θ / 2)`), & `L - 2` Explicit `√q` Singular Vectors.**

For EVERY `p ≥ 1`, `L ≥ 2`, and `λ : ℂ` with `‖λ‖ = 1`:
1. `arrowheadU p L lam` is upper-unitriangular with `Matrix.det (arrowheadU p L lam) = 1`;
2. **Exact Arrowhead `U D Uᴴ` Factorization**:
   `1 - fiberSymbolM p L lam * (fiberSymbolM p L lam).conjTranspose = arrowheadU p L lam * arrowheadD p L lam * (arrowheadU p L lam).conjTranspose`;
3. **Exact All-Prime Determinant Identity**:
   `Matrix.det (1 - fiberSymbolM p L lam * (fiberSymbolM p L lam).conjTranspose) = (((p : ℝ) / ((p : ℝ) + 1) ^ 2) ^ L * ‖lam - 1‖ ^ 2 : ℂ)`
   (and for `λ = Complex.exp (θ * Complex.I)`, `= (4 * ((p : ℝ) / ((p : ℝ) + 1) ^ 2) ^ L * (Real.sin (θ / 2)) ^ 2 : ℂ)`!);
4. **Explicit `L - 2` Linearly Independent Singular Vectors with Singular Value `√q`**:
   every `v_idx = sqrtQSingVec p L idx` (`idx : Fin (L - 2)`) is nonzero, satisfies
   `(fiberSymbolM p L lam * (fiberSymbolM p L lam).conjTranspose) *ᵥ v_idx = (geomWeight p 1 : ℂ) • v_idx`,
   and the family `{v_idx}` is linearly independent! -/
theorem universal_all_prime_arrowhead_udu_factorization_exact_det_and_sqrt_q_singular_vectors
    (p L : ℕ) [NeZero L] (hp : 1 ≤ p) (hL : 2 ≤ L) (lam : ℂ) (hlam : ‖lam‖ = 1) :
    let M := fiberSymbolM p L lam
    let U := arrowheadU p L lam
    let D := arrowheadD p L lam
    -- (1) Unit determinant of upper-unitriangular arrowheadU
    (Matrix.det U = 1) ∧
    -- (2) Exact U D Uᴴ factorization of I_L - M_p(λ) M_p(λ)ᴴ
    (1 - M * M.conjTranspose = U * D * U.conjTranspose) ∧
    -- (3) Exact all-prime determinant identity (both general unit λ and λ = e^{i θ})
    (Matrix.det (1 - M * M.conjTranspose) =
      ((((p : ℝ) / ((p : ℝ) + 1) ^ 2) ^ L * ‖lam - 1‖ ^ 2 : ℝ) : ℂ)) ∧
    (∀ θ : ℝ,
      Matrix.det (1 - fiberSymbolM p L (Complex.exp (θ * Complex.I)) *
          (fiberSymbolM p L (Complex.exp (θ * Complex.I))).conjTranspose) =
        (((4 * ((p : ℝ) / ((p : ℝ) + 1) ^ 2) ^ L * (Real.sin (θ / 2)) ^ 2 : ℝ) : ℂ))) ∧
    -- (4) L - 2 explicit linearly independent eigenvectors of M_p(λ) M_p(λ)ᴴ with eigenvalue q (σ = √q)
    ((∀ idx : Fin (L - 2),
        sqrtQSingVec p L idx ⟨idx.val + 2, by have := idx.isLt; omega⟩ ≠ 0 ∧
        Matrix.mulVec (M * M.conjTranspose) (sqrtQSingVec p L idx) =
          (geomWeight p 1 : ℂ) • sqrtQSingVec p L idx) ∧
     (∀ coeff : Fin (L - 2) → ℂ,
        (∑ idx : Fin (L - 2), coeff idx • sqrtQSingVec p L idx) = 0 →
        ∀ idx : Fin (L - 2), coeff idx = 0)) := by
  dsimp only
  have hgw_pos : ∀ t : ℕ, 0 < geomWeight p t := fun t => geomWeight_pos_b23 hp t
  have hp1_ne : (p : ℝ) + 1 ≠ 0 := by positivity
  -- Prove (1), (2), (3) for ANY unit complex number μ so (3b) follows immediately!
  have hcore : ∀ μ : ℂ, ‖μ‖ = 1 →
      Matrix.det (arrowheadU p L μ) = 1 ∧
      1 - fiberSymbolM p L μ * (fiberSymbolM p L μ).conjTranspose =
        arrowheadU p L μ * arrowheadD p L μ * (arrowheadU p L μ).conjTranspose ∧
      Matrix.det (1 - fiberSymbolM p L μ * (fiberSymbolM p L μ).conjTranspose) =
        ((((p : ℝ) / ((p : ℝ) + 1) ^ 2) ^ L * ‖μ - 1‖ ^ 2 : ℝ) : ℂ) := by
    intro μ hμ
    have hμ_mul : μ * star μ = 1 := by
      rw [Complex.star_def, Complex.mul_conj', hμ]; norm_num
    have hμ_sub_sq : ((‖μ - 1‖ ^ 2 : ℝ) : ℂ) = 2 - μ - star μ := by
      have h1 : ((‖μ - 1‖ ^ 2 : ℝ) : ℂ) = (μ - 1) * star (μ - 1) := by
        rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      rw [h1, star_sub, star_one]
      linear_combination hμ_mul
    have hdetU : Matrix.det (arrowheadU p L μ) = 1 := by
      have htri : (arrowheadU p L μ).BlockTriangular id := by
        intro i j hij
        have hne : i ≠ j := ne_of_gt hij
        have hi0 : i.val ≠ 0 := by
          have : j.val < i.val := hij
          omega
        simp [arrowheadU, hne, hi0]
      rw [Matrix.det_of_isUpperTriangular htri]
      refine Finset.prod_eq_one fun i _ => by simp [arrowheadU]
    have hUDU : 1 - fiberSymbolM p L μ * (fiberSymbolM p L μ).conjTranspose =
        arrowheadU p L μ * arrowheadD p L μ * (arrowheadU p L μ).conjTranspose := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      -- Evaluate RHS: (U * D * Uᴴ)_{i, j} = ∑ k, U i k * D_kk * star (U j k)
      have hRHS :
          ∑ k : Fin L, (∑ l : Fin L, arrowheadU p L μ i l * arrowheadD p L μ l k) *
              star (arrowheadU p L μ j k) =
            ∑ k : Fin L, arrowheadU p L μ i k *
              (if k.val = 0 then ((geomWeight p L / ((p : ℝ) + 1) * ‖μ - 1‖ ^ 2 : ℝ) : ℂ)
               else ((1 / ((p : ℝ) + 1) : ℝ) : ℂ)) * star (arrowheadU p L μ j k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        rw [Finset.sum_eq_single k]
        · simp [arrowheadD]
        · intro l _ hlk; simp [arrowheadD, hlk]
        · intro h; exact absurd (Finset.mem_univ k) h
      rw [hRHS]
      by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
      · -- Case (0, 0)
        have hij : i = j := Fin.ext (by omega)
        subst hij
        simp only [↓reduceIte]
        -- LHS: 1 - ∑ k, M 0 k * star (M 0 k)
        let kLast : Fin L := ⟨L - 1, by omega⟩
        have hM0_sum :
            ∑ k : Fin L, fiberSymbolM p L μ i k * star (fiberSymbolM p L μ i k) =
              ((geomWeight p (L + 1) + (1 - geomWeight p L) / ((p : ℝ) + 1) : ℝ) : ℂ) +
              ((geomWeight p L / ((p : ℝ) + 1) : ℝ) : ℂ) * (μ + star μ) := by
          have hterm : ∀ k : Fin L,
              fiberSymbolM p L μ i k * star (fiberSymbolM p L μ i k) =
                (if k.val = L - 1 then (geomWeight p (L + 1) : ℂ) +
                  ((geomWeight p L / ((p : ℝ) + 1) : ℝ) : ℂ) * (μ + star μ) else 0) +
                ((geomWeight p k.val / ((p : ℝ) + 1) ^ 2 : ℝ) : ℂ) := fun k => by
            unfold fiberSymbolM
            simp only [hi, ↓reduceIte]
            have hsqk : ((Real.sqrt (geomWeight p k.val) / ((p : ℝ) + 1) : ℝ) : ℂ) *
                ((Real.sqrt (geomWeight p k.val) / ((p : ℝ) + 1) : ℝ) : ℂ) =
                ((geomWeight p k.val / ((p : ℝ) + 1) ^ 2 : ℝ) : ℂ) := by
              rw [← Complex.ofReal_mul]
              exact_mod_cast (by
                rw [div_mul_div_comm, Real.mul_self_sqrt (le_of_lt (hgw_pos k.val)), sq] :
                (Real.sqrt (geomWeight p k.val) / ((p : ℝ) + 1)) *
                  (Real.sqrt (geomWeight p k.val) / ((p : ℝ) + 1)) =
                  geomWeight p k.val / ((p : ℝ) + 1) ^ 2)
            by_cases hk : k.val = L - 1
            · simp only [hk, ↓reduceIte, star_add, star_mul, Complex.star_def, Complex.conj_ofReal]
              have hsqL1 : (Real.sqrt (geomWeight p (L + 1)) : ℂ) * (Real.sqrt (geomWeight p (L + 1)) : ℂ) =
                  (geomWeight p (L + 1) : ℂ) := by
                rw [← Complex.ofReal_mul]
                exact_mod_cast Real.mul_self_sqrt (le_of_lt (hgw_pos (L + 1)))
              have hcross : (Real.sqrt (geomWeight p (L + 1)) : ℂ) *
                  ((Real.sqrt (geomWeight p (L - 1)) / ((p : ℝ) + 1) : ℝ) : ℂ) =
                  ((geomWeight p L / ((p : ℝ) + 1) : ℝ) : ℂ) := by
                rw [← Complex.ofReal_mul]
                have hr : Real.sqrt (geomWeight p (L + 1)) * (Real.sqrt (geomWeight p (L - 1)) / ((p : ℝ) + 1)) =
                    geomWeight p L / ((p : ℝ) + 1) := by
                  rw [← mul_div_assoc, ← Real.sqrt_mul (le_of_lt (hgw_pos (L + 1)))]
                  have h2L : geomWeight p (L + 1) * geomWeight p (L - 1) = (geomWeight p L) ^ 2 := by
                    unfold geomWeight; rw [← pow_add, ← pow_mul]; congr 1; omega
                  rw [h2L, Real.sqrt_sq (le_of_lt (hgw_pos L))]
                exact_mod_cast hr
              rw [hk] at hsqk
              calc
                ((Real.sqrt (geomWeight p (L + 1)) : ℂ) +
                    μ * ((Real.sqrt (geomWeight p (L - 1)) / ((p : ℝ) + 1) : ℝ) : ℂ)) *
                  ((Real.sqrt (geomWeight p (L + 1)) : ℂ) +
                    ((Real.sqrt (geomWeight p (L - 1)) / ((p : ℝ) + 1) : ℝ) : ℂ) * (starRingEnd ℂ) μ) =
                  (Real.sqrt (geomWeight p (L + 1)) : ℂ) * (Real.sqrt (geomWeight p (L + 1)) : ℂ) +
                  ((Real.sqrt (geomWeight p (L + 1)) : ℂ) *
                    ((Real.sqrt (geomWeight p (L - 1)) / ((p : ℝ) + 1) : ℝ) : ℂ)) * (μ + (starRingEnd ℂ) μ) +
                  (μ * (starRingEnd ℂ) μ) *
                    (((Real.sqrt (geomWeight p (L - 1)) / ((p : ℝ) + 1) : ℝ) : ℂ) *
                      ((Real.sqrt (geomWeight p (L - 1)) / ((p : ℝ) + 1) : ℝ) : ℂ)) := by ring
                _ = (geomWeight p (L + 1) : ℂ) +
                    ((geomWeight p L / ((p : ℝ) + 1) : ℝ) : ℂ) * (μ + star μ) +
                    ((geomWeight p (L - 1) / ((p : ℝ) + 1) ^ 2 : ℝ) : ℂ) := by
                    rw [hsqL1, hcross, hsqk]
                    have hμc : μ * (starRingEnd ℂ) μ = 1 := by simpa [Complex.star_def] using hμ_mul
                    rw [hμc, one_mul, Complex.star_def]
            · simp only [hk, ↓reduceIte, zero_add, star_mul, Complex.star_def, Complex.conj_ofReal]
              have hμc : μ * (starRingEnd ℂ) μ = 1 := by simpa [Complex.star_def] using hμ_mul
              calc
                μ * ((Real.sqrt (geomWeight p k.val) / ((p : ℝ) + 1) : ℝ) : ℂ) *
                    (((Real.sqrt (geomWeight p k.val) / ((p : ℝ) + 1) : ℝ) : ℂ) * (starRingEnd ℂ) μ) =
                  (μ * (starRingEnd ℂ) μ) *
                    (((Real.sqrt (geomWeight p k.val) / ((p : ℝ) + 1) : ℝ) : ℂ) *
                      ((Real.sqrt (geomWeight p k.val) / ((p : ℝ) + 1) : ℝ) : ℂ)) := by ring
                _ = ((geomWeight p k.val / ((p : ℝ) + 1) ^ 2 : ℝ) : ℂ) := by rw [hμc, one_mul, hsqk]
          simp_rw [hterm, Finset.sum_add_distrib]
          have hsum1 : ∑ k : Fin L, (if k.val = L - 1 then (geomWeight p (L + 1) : ℂ) +
                ((geomWeight p L / ((p : ℝ) + 1) : ℝ) : ℂ) * (μ + star μ) else 0) =
              (geomWeight p (L + 1) : ℂ) + ((geomWeight p L / ((p : ℝ) + 1) : ℝ) : ℂ) * (μ + star μ) := by
            rw [Finset.sum_eq_single kLast]
            · simp [kLast]
            · intro k _ hk; have hkv : k.val ≠ L - 1 := fun h => hk (Fin.ext h); simp [hkv]
            · intro h; exact absurd (Finset.mem_univ kLast) h
          have hsum2 : ∑ k : Fin L, ((geomWeight p k.val / ((p : ℝ) + 1) ^ 2 : ℝ) : ℂ) =
              (((1 - geomWeight p L) / ((p : ℝ) + 1) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_sum]
            have hr : ∑ k : Fin L, geomWeight p k.val / ((p : ℝ) + 1) ^ 2 =
                (1 - geomWeight p L) / ((p : ℝ) + 1) := by
              simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
              have hZ : ∑ k : Fin L, geomWeight p k.val = ((p : ℝ) + 1) * (1 - geomWeight p L) :=
                geomNormZ_eq_b23 p L
              rw [hZ]; field_simp [hp1_ne]
            exact_mod_cast hr
          rw [hsum1, hsum2]; push_cast; ring
        -- RHS: q^L/(p+1) * ‖μ - 1‖² + ∑_{k ≥ 1} q^k / (p+1)
        have hRHS0 :
            ∑ k : Fin L, arrowheadU p L μ i k *
                (if k.val = 0 then ((geomWeight p L / ((p : ℝ) + 1) * ‖μ - 1‖ ^ 2 : ℝ) : ℂ)
                 else ((1 / ((p : ℝ) + 1) : ℝ) : ℂ)) * star (arrowheadU p L μ i k) =
              ((geomWeight p L / ((p : ℝ) + 1) : ℝ) : ℂ) * (2 - μ - star μ) +
              ((geomWeight p 1 - geomWeight p L : ℝ) : ℂ) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          have h0 : arrowheadU p L μ i i *
                (if i.val = 0 then ((geomWeight p L / ((p : ℝ) + 1) * ‖μ - 1‖ ^ 2 : ℝ) : ℂ)
                 else ((1 / ((p : ℝ) + 1) : ℝ) : ℂ)) * star (arrowheadU p L μ i i) =
              ((geomWeight p L / ((p : ℝ) + 1) : ℝ) : ℂ) * (2 - μ - star μ) := by
            simp only [arrowheadU, hi, ↓reduceIte, one_mul, star_one, mul_one, Complex.ofReal_mul, hμ_sub_sq]
          rw [h0]
          congr 1
          have htail : ∀ k ∈ Finset.univ.erase i,
              arrowheadU p L μ i k *
                (if k.val = 0 then ((geomWeight p L / ((p : ℝ) + 1) * ‖μ - 1‖ ^ 2 : ℝ) : ℂ)
                 else ((1 / ((p : ℝ) + 1) : ℝ) : ℂ)) * star (arrowheadU p L μ i k) =
                ((geomWeight p k.val / ((p : ℝ) + 1) : ℝ) : ℂ) := fun k hk => by
            have hki : k ≠ i := (Finset.mem_erase.1 hk).1
            have hik : i ≠ k := hki.symm
            have hk0 : k.val ≠ 0 := fun h => hki (Fin.ext (by omega))
            simp only [arrowheadU, hik, hi, hk0, ↓reduceIte, star_mul, star_neg, Complex.star_def,
              Complex.conj_ofReal]
            have hsqk : (Real.sqrt (geomWeight p k.val) : ℂ) * (Real.sqrt (geomWeight p k.val) : ℂ) =
                (geomWeight p k.val : ℂ) := by
              rw [← Complex.ofReal_mul]
              exact_mod_cast Real.mul_self_sqrt (le_of_lt (hgw_pos k.val))
            have hμc : μ * (starRingEnd ℂ) μ = 1 := by simpa [Complex.star_def] using hμ_mul
            calc
              -(Real.sqrt (geomWeight p k.val) : ℂ) * μ * ((1 / ((p : ℝ) + 1) : ℝ) : ℂ) *
                  ((starRingEnd ℂ) μ * -(Real.sqrt (geomWeight p k.val) : ℂ)) =
                (μ * (starRingEnd ℂ) μ) *
                  ((Real.sqrt (geomWeight p k.val) : ℂ) * (Real.sqrt (geomWeight p k.val) : ℂ)) *
                  ((1 / ((p : ℝ) + 1) : ℝ) : ℂ) := by ring
              _ = ((geomWeight p k.val / ((p : ℝ) + 1) : ℝ) : ℂ) := by
                  rw [hμc, one_mul, hsqk]; push_cast; ring
          rw [Finset.sum_congr rfl htail, ← Complex.ofReal_sum]
          have hr : ∑ k ∈ Finset.univ.erase i, geomWeight p k.val / ((p : ℝ) + 1) =
              geomWeight p 1 - geomWeight p L := by
            have hfull : ∑ k : Fin L, geomWeight p k.val / ((p : ℝ) + 1) = 1 - geomWeight p L := by
              simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
              have hZ : ∑ k : Fin L, geomWeight p k.val = ((p : ℝ) + 1) * (1 - geomWeight p L) :=
                geomNormZ_eq_b23 p L
              rw [hZ]; field_simp [hp1_ne]
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hfull
            have hi_val : geomWeight p i.val / ((p : ℝ) + 1) = 1 / ((p : ℝ) + 1) := by
              rw [hi]; simp [geomWeight]
            have hq1 : geomWeight p 1 = 1 - 1 / ((p : ℝ) + 1) := by
              unfold geomWeight; rw [pow_one]; field_simp [hp1_ne]; ring
            linarith
          exact_mod_cast hr
        rw [hM0_sum, hRHS0]
        have hqL1 : geomWeight p (L + 1) = geomWeight p 1 * geomWeight p L := by
          rw [geomWeight_add_b23]; congr 1; omega
        have hq1_def : geomWeight p 1 = (p : ℝ) / ((p : ℝ) + 1) := by unfold geomWeight; rw [pow_one]
        have hconst : (1 : ℝ) - (geomWeight p (L + 1) + (1 - geomWeight p L) / ((p : ℝ) + 1)) =
            2 * (geomWeight p L / ((p : ℝ) + 1)) + (geomWeight p 1 - geomWeight p L) := by
          rw [hqL1, hq1_def]; field_simp [hp1_ne]; ring
        have hconstC : (1 : ℂ) - ((geomWeight p (L + 1) + (1 - geomWeight p L) / ((p : ℝ) + 1) : ℝ) : ℂ) =
            2 * ((geomWeight p L / ((p : ℝ) + 1) : ℝ) : ℂ) + ((geomWeight p 1 - geomWeight p L : ℝ) : ℂ) := by
          exact_mod_cast hconst
        linear_combination hconstC
      · -- Case (0, j ≥ 1)
        have hij : i ≠ j := fun h => hj (by rw [← h, hi])
        simp only [hij, ↓reduceIte, zero_sub]
        let kPrev : Fin L := ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
        have hL_eval : ∑ k : Fin L, fiberSymbolM p L μ i k * star (fiberSymbolM p L μ j k) =
            μ * ((Real.sqrt (geomWeight p j.val) / ((p : ℝ) + 1) : ℝ) : ℂ) := by
          rw [Finset.sum_eq_single kPrev]
          · have hk_ne_L : kPrev.val ≠ L - 1 := by have := j.isLt; dsimp only [kPrev]; omega
            simp only [fiberSymbolM, hi, hj, hk_ne_L, kPrev, ↓reduceIte, zero_add, Complex.star_def,
              Complex.conj_ofReal]
            have hmul : (Real.sqrt (geomWeight p (j.val - 1)) / ((p : ℝ) + 1)) * Real.sqrt (geomWeight p 1) =
                Real.sqrt (geomWeight p j.val) / ((p : ℝ) + 1) := by
              rw [div_mul_eq_mul_div, ← Real.sqrt_mul (le_of_lt (hgw_pos (j.val - 1))), geomWeight_add_b23]
              congr 3; omega
            have hmulC : ((Real.sqrt (geomWeight p (j.val - 1)) / ((p : ℝ) + 1) : ℝ) : ℂ) *
                (Real.sqrt (geomWeight p 1) : ℂ) =
                ((Real.sqrt (geomWeight p j.val) / ((p : ℝ) + 1) : ℝ) : ℂ) := by exact_mod_cast hmul
            rw [mul_assoc, hmulC]
          · intro k _ hk
            have hkv : k.val ≠ j.val - 1 := fun h => hk (Fin.ext h)
            simp [fiberSymbolM, hj, hkv]
          · intro h; exact absurd (Finset.mem_univ kPrev) h
        have hR_eval :
            ∑ k : Fin L, arrowheadU p L μ i k *
                (if k.val = 0 then ((geomWeight p L / ((p : ℝ) + 1) * ‖μ - 1‖ ^ 2 : ℝ) : ℂ)
                 else ((1 / ((p : ℝ) + 1) : ℝ) : ℂ)) * star (arrowheadU p L μ j k) =
              -(μ * ((Real.sqrt (geomWeight p j.val) / ((p : ℝ) + 1) : ℝ) : ℂ)) := by
          rw [Finset.sum_eq_single j]
          · simp only [arrowheadU, hij, hi, hj, ↓reduceIte, star_one, mul_one]
            push_cast; ring
          · intro k _ hkj
            have hjk : j ≠ k := hkj.symm
            simp [arrowheadU, hjk, hj]
          · intro h; exact absurd (Finset.mem_univ j) h
        rw [hL_eval, hR_eval]
      · -- Case (i ≥ 1, 0)
        have hij : i ≠ j := fun h => hi (by rw [h, hj])
        simp only [hij, ↓reduceIte, zero_sub]
        let kPrev : Fin L := ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
        have hL_eval : ∑ k : Fin L, fiberSymbolM p L μ i k * star (fiberSymbolM p L μ j k) =
            star μ * ((Real.sqrt (geomWeight p i.val) / ((p : ℝ) + 1) : ℝ) : ℂ) := by
          rw [Finset.sum_eq_single kPrev]
          · have hk_ne_L : kPrev.val ≠ L - 1 := by have := i.isLt; dsimp only [kPrev]; omega
            simp only [fiberSymbolM, hi, hj, hk_ne_L, kPrev, ↓reduceIte, zero_add, star_mul, Complex.star_def,
              Complex.conj_ofReal]
            have hmul : Real.sqrt (geomWeight p 1) * (Real.sqrt (geomWeight p (i.val - 1)) / ((p : ℝ) + 1)) =
                Real.sqrt (geomWeight p i.val) / ((p : ℝ) + 1) := by
              rw [← mul_div_assoc, ← Real.sqrt_mul (le_of_lt (hgw_pos 1)), geomWeight_add_b23]
              congr 3; omega
            have hmulC : (Real.sqrt (geomWeight p 1) : ℂ) *
                ((Real.sqrt (geomWeight p (i.val - 1)) / ((p : ℝ) + 1) : ℝ) : ℂ) =
                ((Real.sqrt (geomWeight p i.val) / ((p : ℝ) + 1) : ℝ) : ℂ) := by exact_mod_cast hmul
            calc
              (Real.sqrt (geomWeight p 1) : ℂ) *
                  (((Real.sqrt (geomWeight p (i.val - 1)) / ((p : ℝ) + 1) : ℝ) : ℂ) * (starRingEnd ℂ) μ) =
                ((Real.sqrt (geomWeight p 1) : ℂ) *
                  ((Real.sqrt (geomWeight p (i.val - 1)) / ((p : ℝ) + 1) : ℝ) : ℂ)) * (starRingEnd ℂ) μ := by ring
              _ = (starRingEnd ℂ) μ * ((Real.sqrt (geomWeight p i.val) / ((p : ℝ) + 1) : ℝ) : ℂ) := by
                  rw [hmulC]; ring
          · intro k _ hk
            have hkv : k.val ≠ i.val - 1 := fun h => hk (Fin.ext h)
            simp [fiberSymbolM, hi, hkv]
          · intro h; exact absurd (Finset.mem_univ kPrev) h
        have hR_eval :
            ∑ k : Fin L, arrowheadU p L μ i k *
                (if k.val = 0 then ((geomWeight p L / ((p : ℝ) + 1) * ‖μ - 1‖ ^ 2 : ℝ) : ℂ)
                 else ((1 / ((p : ℝ) + 1) : ℝ) : ℂ)) * star (arrowheadU p L μ j k) =
              -(star μ * ((Real.sqrt (geomWeight p i.val) / ((p : ℝ) + 1) : ℝ) : ℂ)) := by
          rw [Finset.sum_eq_single i]
          · have hji : j ≠ i := hij.symm
            simp only [arrowheadU, hji, hi, hj, ↓reduceIte, one_mul, star_mul, star_neg,
              Complex.star_def, Complex.conj_ofReal]
            push_cast; ring
          · intro k _ hki
            have hik : i ≠ k := hki.symm
            simp [arrowheadU, hik, hi]
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [hL_eval, hR_eval]
      · -- Case (i ≥ 1, j ≥ 1)
        let kPrev : Fin L := ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
        have hL_eval : ∑ k : Fin L, fiberSymbolM p L μ i k * star (fiberSymbolM p L μ j k) =
            if i = j then (geomWeight p 1 : ℂ) else 0 := by
          rw [Finset.sum_eq_single kPrev]
          · simp only [fiberSymbolM, hi, hj, kPrev, ↓reduceIte]
            by_cases hij : i = j
            · subst hij
              simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal]
              rw [← Complex.ofReal_mul]
              exact_mod_cast Real.mul_self_sqrt (le_of_lt (hgw_pos 1))
            · have hne : i.val - 1 ≠ j.val - 1 := by
                intro h; apply hij; apply Fin.ext; omega
              simp [hij, hne]
          · intro k _ hk
            have hkv : k.val ≠ i.val - 1 := fun h => hk (Fin.ext h)
            simp [fiberSymbolM, hi, hkv]
          · intro h; exact absurd (Finset.mem_univ kPrev) h
        have hR_eval :
            ∑ k : Fin L, arrowheadU p L μ i k *
                (if k.val = 0 then ((geomWeight p L / ((p : ℝ) + 1) * ‖μ - 1‖ ^ 2 : ℝ) : ℂ)
                 else ((1 / ((p : ℝ) + 1) : ℝ) : ℂ)) * star (arrowheadU p L μ j k) =
              if i = j then ((1 / ((p : ℝ) + 1) : ℝ) : ℂ) else 0 := by
          rw [Finset.sum_eq_single i]
          · by_cases hij : i = j
            · subst hij; simp [arrowheadU, hi]
            · have hji : j ≠ i := Ne.symm hij
              simp [arrowheadU, hi, hj, hji, hij]
          · intro k _ hki
            have hik : i ≠ k := hki.symm
            simp [arrowheadU, hik, hi]
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [hL_eval, hR_eval]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte]
          have h1q : (1 : ℝ) - geomWeight p 1 = 1 / ((p : ℝ) + 1) := by
            unfold geomWeight; rw [pow_one]; field_simp [hp1_ne]; ring
          exact_mod_cast h1q
        · simp [hij]
    have hdet : Matrix.det (1 - fiberSymbolM p L μ * (fiberSymbolM p L μ).conjTranspose) =
        ((((p : ℝ) / ((p : ℝ) + 1) ^ 2) ^ L * ‖μ - 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [hUDU, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hdetU, star_one, one_mul, mul_one]
      unfold arrowheadD
      rw [Matrix.det_diagonal]
      let r0 : Fin L := ⟨0, NeZero.pos L⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r0)]
      have hprod_rest :
          ∏ i ∈ Finset.univ.erase r0,
              (if i.val = 0 then ((geomWeight p L / ((p : ℝ) + 1) * ‖μ - 1‖ ^ 2 : ℝ) : ℂ)
               else ((1 / ((p : ℝ) + 1) : ℝ) : ℂ)) =
            (((1 / ((p : ℝ) + 1)) ^ (L - 1) : ℝ) : ℂ) := by
        have hterm : ∀ i ∈ Finset.univ.erase r0,
            (if i.val = 0 then ((geomWeight p L / ((p : ℝ) + 1) * ‖μ - 1‖ ^ 2 : ℝ) : ℂ)
             else ((1 / ((p : ℝ) + 1) : ℝ) : ℂ)) = ((1 / ((p : ℝ) + 1) : ℝ) : ℂ) := fun i hi => by
          have hi0 : i.val ≠ 0 := fun h => (Finset.mem_erase.1 hi).1 (Fin.ext h)
          simp [hi0]
        rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ r0),
          Finset.card_univ, Fintype.card_fin]
        push_cast; rfl
      rw [hprod_rest]
      simp only [r0, ↓reduceIte]
      rw [← Complex.ofReal_mul]
      have hreal : (geomWeight p L / ((p : ℝ) + 1) * ‖μ - 1‖ ^ 2) * (1 / ((p : ℝ) + 1)) ^ (L - 1) =
          ((p : ℝ) / ((p : ℝ) + 1) ^ 2) ^ L * ‖μ - 1‖ ^ 2 := by
        unfold geomWeight
        have hpow : (1 / ((p : ℝ) + 1)) * (1 / ((p : ℝ) + 1)) ^ (L - 1) = (1 / ((p : ℝ) + 1)) ^ L := by
          rw [← pow_succ']; congr 1; omega
        calc
          ((p : ℝ) / ((p : ℝ) + 1)) ^ L / ((p : ℝ) + 1) * ‖μ - 1‖ ^ 2 * (1 / ((p : ℝ) + 1)) ^ (L - 1) =
              ((p : ℝ) / ((p : ℝ) + 1)) ^ L * ((1 / ((p : ℝ) + 1)) * (1 / ((p : ℝ) + 1)) ^ (L - 1)) *
                ‖μ - 1‖ ^ 2 := by ring
          _ = ((p : ℝ) / ((p : ℝ) + 1)) ^ L * (1 / ((p : ℝ) + 1)) ^ L * ‖μ - 1‖ ^ 2 := by rw [hpow]
          _ = (((p : ℝ) / ((p : ℝ) + 1)) * (1 / ((p : ℝ) + 1))) ^ L * ‖μ - 1‖ ^ 2 := by rw [mul_pow]
          _ = ((p : ℝ) / ((p : ℝ) + 1) ^ 2) ^ L * ‖μ - 1‖ ^ 2 := by
              congr 2; field_simp [hp1_ne]
      exact_mod_cast hreal
    exact ⟨hdetU, hUDU, hdet⟩
  rcases hcore lam hlam with ⟨hdetU, hUDU, hdet⟩
  refine ⟨hdetU, hUDU, hdet, fun θ => ?_, fun idx => ?_, fun coeff hsum idx => ?_⟩
  · -- (3b) Specialize to λ = e^{i θ}
    have hnorm : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    rw [(hcore _ hnorm).2.2]
    have hθ : (θ : ℂ) * Complex.I = ((2 * (θ / 2) : ℝ) : ℂ) * Complex.I := by
      congr 1; exact_mod_cast (by ring : θ = 2 * (θ / 2))
    rw [hθ, norm_exp_two_mul_I_sub_one_sq_b23 (θ / 2)]
    congr 1; ring
  · -- (4a) Each sqrtQSingVec p L idx is nonzero and an eigenvector of M Mᴴ with eigenvalue q!
    have hne : sqrtQSingVec p L idx ⟨idx.val + 2, by have := idx.isLt; omega⟩ ≠ 0 := by
      unfold sqrtQSingVec
      simp
    refine ⟨hne, ?_⟩
    -- Use M Mᴴ = I - U D Uᴴ, so M Mᴴ v = q v ↔ (1 - M Mᴴ) v = (1 - q) v!
    have heig_sub : Matrix.mulVec (1 - fiberSymbolM p L lam * (fiberSymbolM p L lam).conjTranspose)
        (sqrtQSingVec p L idx) = ((1 / ((p : ℝ) + 1) : ℝ) : ℂ) • sqrtQSingVec p L idx := by
      -- Since v_idx has v_0 = 0 and ∑_{k ≥ 1} √(q^k) v_k = 0, Uᴴ v_idx = v_idx and D v_idx = (1/(p+1)) v_idx!
      rw [hUDU]
      have hv0 : sqrtQSingVec p L idx ⟨0, NeZero.pos L⟩ = 0 := by
        unfold sqrtQSingVec; simp
      have hdot_zero : ∑ k : Fin L, (if k.val = 0 then (0 : ℂ) else (Real.sqrt (geomWeight p k.val) : ℂ)) *
          sqrtQSingVec p L idx k = 0 := by
        let i1 : Fin L := ⟨idx.val + 1, by have := idx.isLt; omega⟩
        let i2 : Fin L := ⟨idx.val + 2, by have := idx.isLt; omega⟩
        have h12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp only [i1, i2] at this; omega
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i1),
          ← Finset.add_sum_erase (Finset.univ.erase i1) _ (Finset.mem_erase.2 ⟨h12.symm, Finset.mem_univ i2⟩)]
        have hrest : ∑ k ∈ (Finset.univ.erase i1).erase i2,
            (if k.val = 0 then (0 : ℂ) else (Real.sqrt (geomWeight p k.val) : ℂ)) *
              sqrtQSingVec p L idx k = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hk2 : k.val ≠ idx.val + 2 := fun h => (Finset.mem_erase.1 hk).1 (Fin.ext h)
          have hk1 : k.val ≠ idx.val + 1 := fun h => (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1 (Fin.ext h)
          simp [sqrtQSingVec, hk1, hk2]
        rw [hrest, add_zero]
        have hi1_0 : i1.val ≠ 0 := by dsimp only [i1]; omega
        have hi2_0 : i2.val ≠ 0 := by dsimp only [i2]; omega
        have hi2_ne1 : i2.val ≠ idx.val + 1 := by dsimp only [i2]; omega
        simp only [hi1_0, hi2_0, ↓reduceIte, sqrtQSingVec, hi2_ne1, i1, i2, mul_neg, mul_one]
        have hmul : Real.sqrt (geomWeight p (idx.val + 1)) * Real.sqrt (geomWeight p 1) =
            Real.sqrt (geomWeight p (idx.val + 2)) := by
          rw [← Real.sqrt_mul (le_of_lt (hgw_pos (idx.val + 1))), geomWeight_add_b23]
        have hmulC : (Real.sqrt (geomWeight p (idx.val + 1)) : ℂ) * (Real.sqrt (geomWeight p 1) : ℂ) =
            (Real.sqrt (geomWeight p (idx.val + 2)) : ℂ) := by exact_mod_cast hmul
        rw [hmulC, add_neg_cancel]
      have hUh_v : Matrix.mulVec (arrowheadU p L lam).conjTranspose (sqrtQSingVec p L idx) =
          sqrtQSingVec p L idx := by
        ext j
        simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
        rw [Finset.sum_eq_single j]
        · simp [arrowheadU]
        · intro k _ hkj
          by_cases hk0 : k.val = 0
          · have hkeq : k = ⟨0, NeZero.pos L⟩ := Fin.ext hk0
            rw [hkeq, hv0, mul_zero]
          · simp [arrowheadU, hkj, hk0]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hD_v : Matrix.mulVec (arrowheadD p L lam) (sqrtQSingVec p L idx) =
          ((1 / ((p : ℝ) + 1) : ℝ) : ℂ) • sqrtQSingVec p L idx := by
        ext j
        simp only [arrowheadD, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
        by_cases hj : j.val = 0
        · have hjeq : j = ⟨0, NeZero.pos L⟩ := Fin.ext hj
          rw [hjeq, hv0, mul_zero, mul_zero]
        · simp [hj]
      have hU_v : Matrix.mulVec (arrowheadU p L lam) (sqrtQSingVec p L idx) = sqrtQSingVec p L idx := by
        ext j
        simp only [Matrix.mulVec, dotProduct]
        by_cases hj : j.val = 0
        · have hjeq : j = ⟨0, NeZero.pos L⟩ := Fin.ext hj
          rw [hjeq, hv0]
          have hterm : ∀ k : Fin L, arrowheadU p L lam ⟨0, NeZero.pos L⟩ k * sqrtQSingVec p L idx k =
              (-lam) * ((if k.val = 0 then (0 : ℂ) else (Real.sqrt (geomWeight p k.val) : ℂ)) *
                sqrtQSingVec p L idx k) := fun k => by
            by_cases hk : k.val = 0
            · have hkeq : k = ⟨0, NeZero.pos L⟩ := Fin.ext hk
              rw [hkeq, hv0]; simp
            · have hne : (⟨0, NeZero.pos L⟩ : Fin L) ≠ k := fun h => hk (by rw [← h])
              simp only [arrowheadU, hne, hk, ↓reduceIte]; ring
          simp_rw [hterm, ← Finset.mul_sum, hdot_zero, mul_zero]
        · rw [Finset.sum_eq_single j]
          · simp [arrowheadU]
          · intro k _ hkj; simp [arrowheadU, hkj.symm, hj]
          · intro h; exact absurd (Finset.mem_univ j) h
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUh_v, hD_v,
        Matrix.mulVec_smul, hU_v]
    ext j
    have h1 := congrFun heig_sub j
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    have hq1 : (geomWeight p 1 : ℂ) = 1 - ((1 / ((p : ℝ) + 1) : ℝ) : ℂ) := by
      have hr : geomWeight p 1 = 1 - 1 / ((p : ℝ) + 1) := by
        unfold geomWeight; rw [pow_one]; field_simp [hp1_ne]; ring
      exact_mod_cast hr
    rw [hq1]
    linear_combination -h1
  · -- (4b) Linear independence by strong induction on idx.val (upper-bidiagonal support at idx + 1)!
    have hind : ∀ n : ℕ, ∀ (idx : Fin (L - 2)), idx.val = n → coeff idx = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
          intro idx hidx
          have heval := congrFun hsum ⟨n + 1, by have := idx.isLt; omega⟩
          simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at heval
          have hterm : ∀ k : Fin (L - 2),
              coeff k * sqrtQSingVec p L k ⟨n + 1, by have := idx.isLt; omega⟩ =
                if k = idx then coeff idx * (Real.sqrt (geomWeight p 1) : ℂ) else 0 := fun k => by
            by_cases hki : k = idx
            · subst hki; simp [sqrtQSingVec, hidx]
            · simp only [hki, ↓reduceIte]
              unfold sqrtQSingVec
              have hne1 : n + 1 ≠ k.val + 1 := fun h => hki (Fin.ext (by omega))
              by_cases h2 : n + 1 = k.val + 2
              · have hklt : k.val < n := by omega
                rw [ih k.val hklt k rfl, zero_mul]
              · dsimp only; simp only [hne1, h2, ↓reduceIte, mul_zero]
          simp_rw [hterm] at heval
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at heval
          have hsq_ne : (Real.sqrt (geomWeight p 1) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.2 (ne_of_gt (Real.sqrt_pos.2 (hgw_pos 1)))
          exact (mul_eq_zero.1 heval).resolve_right hsq_ne
    exact hind idx.val idx rfl

/-! ## §2. Exact Left & Right Sum-of-Squares Identities, Left & Right Arrowhead PSD Operator Inequalities, & `1`-Step `L²(π_p)` Contraction Gap (`[KU3]` + `[KS3]`) -/

/-- Exact Left Sum-of-Squares identity for `‖x‖₂² - ‖S(φ)ᴴ x‖₂²` (ZERO eigenvalues, ZERO SVD!). -/
private theorem left_sos_identity_b23 {p L M : ℕ} [NeZero L] [NeZero M]
    (hp : 1 ≤ p) (hL : 2 ≤ L) (hcop : Nat.Coprime M (2 * p)) (c : ℤ) {φ : ℂ} (hφ : ‖φ‖ = 1)
    (x : Fin L × ZMod M → ℂ) :
    let V := leftUnitV p M c φ
    let r0 : Fin L := ⟨0, NeZero.pos L⟩
    let xSlice : Fin L → (ZMod M → ℂ) := fun j n => x (j, n)
    l2NormSq x - l2NormSq (Matrix.mulVec (symmMarkovSMat p L M c φ).conjTranspose x) =
      (1 / ((p : ℝ) + 1)) * (∑ j : {i : Fin L // i.val ≠ 0},
        l2NormSq (xSlice j.val - ((Real.sqrt (geomWeight p j.val.val) : ℝ) : ℂ) •
          Matrix.mulVec V.conjTranspose (xSlice r0))) +
      (geomWeight p L / ((p : ℝ) + 1)) * l2NormSq (Matrix.mulVec (V - 1) (xSlice r0)) := by
  dsimp only
  have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop).1.symm
  have hU2 := doublingPermMat_unitary_b23 hcop2
  have hVW := leftUnitV_rightUnitW_unitary_b23 hcop c hφ
  have hgw_pos : ∀ t : ℕ, 0 < geomWeight p t := fun t => geomWeight_pos_b23 hp t
  have hp1_ne : (p : ℝ) + 1 ≠ 0 := by positivity
  let V := leftUnitV p M c φ
  let r0 : Fin L := ⟨0, NeZero.pos L⟩
  let xSlice : Fin L → (ZMod M → ℂ) := fun j n => x (j, n)
  -- Express (S(φ)ᴴ *ᵥ x) via unitary U₂: ((I_L ⊗ U₂) S(φ)ᴴ *ᵥ x) = B_Lᴴ *ᵥ x where B_L = S(φ) (I_L ⊗ U₂ᴴ)!
  let y : Fin L × ZMod M → ℂ := fun a =>
    Matrix.mulVec (doublingPermMat M) (fun n => Matrix.mulVec (symmMarkovSMat p L M c φ).conjTranspose x (a.1, n)) a.2
  have hy_norm : l2NormSq y = l2NormSq (Matrix.mulVec (symmMarkovSMat p L M c φ).conjTranspose x) := by
    unfold l2NormSq
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ =>
      hU2.2.2 (fun n => Matrix.mulVec (symmMarkovSMat p L M c φ).conjTranspose x (j, n))
  -- Compute y (k, n) explicitly for every k : Fin L!
  have hy_val : ∀ k : Fin L, (fun n => y (k, n)) =
      (if hk : k.val = L - 1 then
        ((Real.sqrt (geomWeight p (L + 1)) : ℝ) : ℂ) • xSlice r0
       else
        ((Real.sqrt (geomWeight p 1) : ℝ) : ℂ) • xSlice ⟨k.val + 1, by have := k.isLt; omega⟩) +
      (((Real.sqrt (geomWeight p k.val) / ((p : ℝ) + 1) : ℝ) : ℂ) •
        Matrix.mulVec V.conjTranspose (xSlice r0)) := by
    intro k
    ext n
    -- Compute (U₂ * (Sᴴ *ᵥ x)_k) n directly
    have hU2_S : ∀ u : Fin L, ∀ m : ZMod M,
        ∑ a : ZMod M, doublingPermMat M n a * star (symmMarkovSMat p L M c φ (u, m) (k, a)) =
          if u.val = 0 then
            (if k.val = L - 1 then (Real.sqrt (geomWeight p (L + 1)) : ℂ) * (if m = n then 1 else 0) else 0) +
              ((Real.sqrt (geomWeight p k.val) / ((p : ℝ) + 1) : ℝ) : ℂ) * V.conjTranspose n m
          else
            if k.val = u.val - 1 then (Real.sqrt (geomWeight p 1) : ℂ) * (if m = n then 1 else 0) else 0 := by
      intro u m
      have hU2_U2 : ∑ a : ZMod M, doublingPermMat M n a * star (doublingPermMat M m a) =
          if m = n then 1 else 0 := by
        have h1 : (doublingPermMat M * (doublingPermMat M).conjTranspose) n m = (1 : Matrix (ZMod M) (ZMod M) ℂ) n m :=
          congrFun (congrFun hU2.1 n) m
        rw [Matrix.mul_apply, Matrix.one_apply] at h1
        have hsym : (if n = m then (1 : ℂ) else 0) = if m = n then 1 else 0 := by
          by_cases hnm : n = m
          · subst hnm; simp
          · simp [hnm, Ne.symm hnm]
        simpa only [Matrix.conjTranspose_apply, hsym] using h1
      have hU2_Uo : ∑ a : ZMod M, doublingPermMat M n a * star (φ * oddBranchPermMat p M c m a) =
          V.conjTranspose n m := by
        have h1 : V.conjTranspose = star φ • (doublingPermMat M * (oddBranchPermMat p M c).conjTranspose) := by
          unfold V leftUnitV
          rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        rw [h1, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [star_mul, Matrix.conjTranspose_apply]; ring
      have hterm : ∀ a : ZMod M,
          doublingPermMat M n a * star (symmMarkovSMat p L M c φ (u, m) (k, a)) =
            if u.val = 0 then
              (if k.val = L - 1 then (Real.sqrt (geomWeight p (L + 1)) : ℂ) *
                (doublingPermMat M n a * star (doublingPermMat M m a)) else 0) +
                ((Real.sqrt (geomWeight p k.val) / ((p : ℝ) + 1) : ℝ) : ℂ) *
                  (doublingPermMat M n a * star (φ * oddBranchPermMat p M c m a))
            else
              if k.val = u.val - 1 then (Real.sqrt (geomWeight p 1) : ℂ) *
                (doublingPermMat M n a * star (doublingPermMat M m a)) else 0 := fun a => by
        rw [symmMarkovSMat_entry_b23 hp hL c φ u k m a]
        by_cases hu : u.val = 0
        · by_cases hk : k.val = L - 1
          · simp only [hu, hk, ↓reduceIte, star_add, star_mul, Complex.star_def, Complex.conj_ofReal]; ring
          · simp only [hu, hk, ↓reduceIte, zero_add, star_mul, Complex.star_def, Complex.conj_ofReal]; ring
        · by_cases hk : k.val = u.val - 1
          · simp only [hu, hk, ↓reduceIte, star_mul, Complex.star_def, Complex.conj_ofReal]; ring
          · simp [hu, hk]
      simp_rw [hterm]
      by_cases hu : u.val = 0
      · simp only [hu, ↓reduceIte, Finset.sum_add_distrib, ← Finset.mul_sum, hU2_Uo]
        congr 1
        by_cases hk : k.val = L - 1
        · simp only [hk, ↓reduceIte, ← Finset.mul_sum, hU2_U2]
        · simp [hk]
      · simp only [hu, ↓reduceIte]
        by_cases hk : k.val = u.val - 1
        · simp only [hk, ↓reduceIte, ← Finset.mul_sum, hU2_U2]
        · simp [hk]
    -- Expand y (k, n) by swapping sums over (a, (u, m)) -> ((u, m), a)
    have hexp_y : y (k, n) =
        ∑ u : Fin L, ∑ m : ZMod M,
          (∑ a : ZMod M, doublingPermMat M n a * star (symmMarkovSMat p L M c φ (u, m) (k, a))) * x (u, m) := by
      dsimp only [y]
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hexp_y]
    simp_rw [hU2_S]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r0)]
    have h0_part :
        ∑ m : ZMod M, ((if k.val = L - 1 then (Real.sqrt (geomWeight p (L + 1)) : ℂ) * (if m = n then 1 else 0) else 0) +
            ((Real.sqrt (geomWeight p k.val) / ((p : ℝ) + 1) : ℝ) : ℂ) * V.conjTranspose n m) * x (r0, m) =
          (if k.val = L - 1 then (Real.sqrt (geomWeight p (L + 1)) : ℂ) * xSlice r0 n else 0) +
            ((Real.sqrt (geomWeight p k.val) / ((p : ℝ) + 1) : ℝ) : ℂ) * Matrix.mulVec V.conjTranspose (xSlice r0) n := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      · by_cases hk : k.val = L - 1
        · simp only [hk, ↓reduceIte]
          rw [Finset.sum_eq_single n]
          · simp [xSlice]
          · intro m _ hmn; simp [hmn]
          · intro h; exact absurd (Finset.mem_univ n) h
        · simp [hk]
      · simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, xSlice]
        refine Finset.sum_congr rfl fun m _ => by ring
    have h0_simp :
        ∑ m : ZMod M, (if r0.val = 0 then
            (if k.val = L - 1 then (Real.sqrt (geomWeight p (L + 1)) : ℂ) * (if m = n then 1 else 0) else 0) +
              ((Real.sqrt (geomWeight p k.val) / ((p : ℝ) + 1) : ℝ) : ℂ) * V.conjTranspose n m
          else
            if k.val = r0.val - 1 then (Real.sqrt (geomWeight p 1) : ℂ) * (if m = n then 1 else 0) else 0) *
            x (r0, m) =
          (if k.val = L - 1 then (Real.sqrt (geomWeight p (L + 1)) : ℂ) * xSlice r0 n else 0) +
            ((Real.sqrt (geomWeight p k.val) / ((p : ℝ) + 1) : ℝ) : ℂ) *
              Matrix.mulVec V.conjTranspose (xSlice r0) n := by
      simpa only [r0, ↓reduceIte] using h0_part
    rw [h0_simp]
    by_cases hk : k.val = L - 1
    · have htail0 : ∑ u ∈ Finset.univ.erase r0, ∑ m : ZMod M,
          (if u.val = 0 then
            (if k.val = L - 1 then (Real.sqrt (geomWeight p (L + 1)) : ℂ) * (if m = n then 1 else 0) else 0) +
              ((Real.sqrt (geomWeight p k.val) / ((p : ℝ) + 1) : ℝ) : ℂ) * V.conjTranspose n m
          else
            if k.val = u.val - 1 then (Real.sqrt (geomWeight p 1) : ℂ) * (if m = n then 1 else 0) else 0) *
            x (u, m) = 0 := by
        refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun m _ => ?_
        have hu0 : u.val ≠ 0 := fun h => (Finset.mem_erase.1 hu).1 (Fin.ext h)
        have hku : k.val ≠ u.val - 1 := by have := u.isLt; omega
        simp [hu0, hku]
      rw [htail0, add_zero]
      simp only [hk, ↓reduceIte, ↓reduceDIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · let uNext : Fin L := ⟨k.val + 1, by have := k.isLt; omega⟩
      have huNext_mem : uNext ∈ Finset.univ.erase r0 :=
        Finset.mem_erase.2 ⟨fun h => by have := congrArg Fin.val h; dsimp only [uNext, r0] at this; omega, Finset.mem_univ _⟩
      have htail1 : ∑ u ∈ Finset.univ.erase r0, ∑ m : ZMod M,
          (if u.val = 0 then
            (if k.val = L - 1 then (Real.sqrt (geomWeight p (L + 1)) : ℂ) * (if m = n then 1 else 0) else 0) +
              ((Real.sqrt (geomWeight p k.val) / ((p : ℝ) + 1) : ℝ) : ℂ) * V.conjTranspose n m
          else
            if k.val = u.val - 1 then (Real.sqrt (geomWeight p 1) : ℂ) * (if m = n then 1 else 0) else 0) *
            x (u, m) =
          (Real.sqrt (geomWeight p 1) : ℂ) * xSlice uNext n := by
        rw [Finset.sum_eq_single uNext]
        · have hu0 : uNext.val ≠ 0 := by dsimp only [uNext]; omega
          have hku : k.val = uNext.val - 1 := by dsimp only [uNext]; omega
          simp only [hu0, hku, ↓reduceIte]
          rw [Finset.sum_eq_single n]
          · simp [xSlice]
          · intro m _ hmn; simp [hmn]
          · intro h; exact absurd (Finset.mem_univ n) h
        · intro u hu hun
          have hu0 : u.val ≠ 0 := fun h => (Finset.mem_erase.1 hu).1 (Fin.ext h)
          have hku : k.val ≠ u.val - 1 := fun h => hun (Fin.ext (by dsimp only [uNext]; omega))
          refine Finset.sum_eq_zero fun m _ => by simp [hu0, hku]
        · intro h; exact absurd huNext_mem h
      rw [htail1]
      simp only [hk, ↓reduceIte, ↓reduceDIte, zero_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, uNext]
      ring
  -- Now compute l2NormSq y = ∑_{k < L} l2NormSq (y_k) using exact inner-product expansion!
  rw [← hy_norm]
  have hsum_y : l2NormSq y = ∑ k : Fin L, l2NormSq (fun n => y (k, n)) := by
    unfold l2NormSq; rw [Fintype.sum_prod_type]
  have hsum_x : l2NormSq x = l2NormSq (xSlice r0) + ∑ j : {i : Fin L // i.val ≠ 0}, l2NormSq (xSlice j.val) := by
    unfold l2NormSq
    rw [Fintype.sum_prod_type, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r0)]
    congr 1
    refine Finset.sum_bij (fun j hj => (⟨j, fun h => (Finset.mem_erase.1 hj).1 (Fin.ext h)⟩ :
        {i : Fin L // i.val ≠ 0}))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun j _ => ⟨j.val, Finset.mem_erase.2 ⟨fun h => j.property (by rw [h]), Finset.mem_univ _⟩, rfl⟩)
      (fun _ _ => rfl)
  -- Split ∑_{k < L} l2NormSq (y_k) into k = L - 1 and k < L - 1 (bijecting k ↦ k + 1 with j ≥ 1)!
  let kLast : Fin L := ⟨L - 1, by omega⟩
  have hy_split : l2NormSq y =
      l2NormSq (fun n => y (kLast, n)) +
      ∑ j : {i : Fin L // i.val ≠ 0}, l2NormSq (fun n => y (⟨j.val.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.val.isLt⟩, n)) := by
    rw [hsum_y, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kLast)]
    congr 1
    refine Finset.sum_bij
      (fun k hk => (⟨⟨k.val + 1, by
        have hklt := k.isLt
        have hkne : k.val ≠ L - 1 := fun h => (Finset.mem_erase.1 hk).1 (Fin.ext h)
        omega⟩, by dsimp only; omega⟩ : {i : Fin L // i.val ≠ 0}))
      (fun _ _ => Finset.mem_univ _)
      (fun k1 _ k2 _ h => Fin.ext (by have := congrArg (fun a => a.val.val) h; dsimp only at this; omega))
      (fun j _ => ⟨⟨j.val.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.val.isLt⟩,
        Finset.mem_erase.2 ⟨fun h => by
          have hval := congrArg Fin.val h; dsimp only [kLast] at hval
          have := j.val.isLt; have := j.property; omega, Finset.mem_univ _⟩,
        Subtype.ext (Fin.ext (by dsimp only; have := j.property; omega))⟩)
      (fun k _ => rfl)
  -- Helper: l2NormSq (Vᴴ *ᵥ v) = l2NormSq v
  have hVh_iso : l2NormSq (Matrix.mulVec V.conjTranspose (xSlice r0)) = l2NormSq (xSlice r0) := by
    have h1 := unitary_l2NormSq_isometry_b23 V.conjTranspose (by rw [Matrix.conjTranspose_conjTranspose]; exact hVW.1.1) (xSlice r0)
    exact h1
  -- Evaluate kLast term: ‖√(q^{L+1}) x₀ + (√(q^{L-1})/(p+1)) Vᴴ x₀‖²
  have hy_last :
      l2NormSq (fun n => y (kLast, n)) =
        (geomWeight p (L + 1) + geomWeight p (L - 1) / ((p : ℝ) + 1) ^ 2) * l2NormSq (xSlice r0) +
        (2 * geomWeight p L / ((p : ℝ) + 1)) *
          (∑ n : ZMod M, (star (xSlice r0 n) * Matrix.mulVec V.conjTranspose (xSlice r0) n).re) := by
    rw [hy_val kLast]
    simp only [kLast, ↓reduceDIte]
    conv_lhs => unfold l2NormSq
    have hpt : ∀ n : ZMod M,
        ‖((Real.sqrt (geomWeight p (L + 1)) : ℝ) : ℂ) * xSlice r0 n +
            ((Real.sqrt (geomWeight p (L - 1)) / ((p : ℝ) + 1) : ℝ) : ℂ) *
              Matrix.mulVec V.conjTranspose (xSlice r0) n‖ ^ 2 =
          geomWeight p (L + 1) * ‖xSlice r0 n‖ ^ 2 +
          (geomWeight p (L - 1) / ((p : ℝ) + 1) ^ 2) * ‖Matrix.mulVec V.conjTranspose (xSlice r0) n‖ ^ 2 +
          (2 * geomWeight p L / ((p : ℝ) + 1)) *
            (star (xSlice r0 n) * Matrix.mulVec V.conjTranspose (xSlice r0) n).re := fun n => by
      rw [norm_add_sq_complex_b23]
      have ha : ‖((Real.sqrt (geomWeight p (L + 1)) : ℝ) : ℂ) * xSlice r0 n‖ ^ 2 =
          geomWeight p (L + 1) * ‖xSlice r0 n‖ ^ 2 := by
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (le_of_lt (hgw_pos (L + 1)))]
      have hb : ‖((Real.sqrt (geomWeight p (L - 1)) / ((p : ℝ) + 1) : ℝ) : ℂ) *
            Matrix.mulVec V.conjTranspose (xSlice r0) n‖ ^ 2 =
          (geomWeight p (L - 1) / ((p : ℝ) + 1) ^ 2) * ‖Matrix.mulVec V.conjTranspose (xSlice r0) n‖ ^ 2 := by
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          div_pow, Real.sq_sqrt (le_of_lt (hgw_pos (L - 1)))]
      have hre : (star (((Real.sqrt (geomWeight p (L + 1)) : ℝ) : ℂ) * xSlice r0 n) *
            (((Real.sqrt (geomWeight p (L - 1)) / ((p : ℝ) + 1) : ℝ) : ℂ) *
              Matrix.mulVec V.conjTranspose (xSlice r0) n)).re =
          (geomWeight p L / ((p : ℝ) + 1)) *
            (star (xSlice r0 n) * Matrix.mulVec V.conjTranspose (xSlice r0) n).re := by
        have hprod : Real.sqrt (geomWeight p (L + 1)) * (Real.sqrt (geomWeight p (L - 1)) / ((p : ℝ) + 1)) =
            geomWeight p L / ((p : ℝ) + 1) := by
          rw [← mul_div_assoc, ← Real.sqrt_mul (le_of_lt (hgw_pos (L + 1)))]
          have h2L : geomWeight p (L + 1) * geomWeight p (L - 1) = (geomWeight p L) ^ 2 := by
            unfold geomWeight; rw [← pow_add, ← pow_mul]; congr 1; omega
          rw [h2L, Real.sqrt_sq (le_of_lt (hgw_pos L))]
        have hrew : star (((Real.sqrt (geomWeight p (L + 1)) : ℝ) : ℂ) * xSlice r0 n) *
              (((Real.sqrt (geomWeight p (L - 1)) / ((p : ℝ) + 1) : ℝ) : ℂ) *
                Matrix.mulVec V.conjTranspose (xSlice r0) n) =
            ((geomWeight p L / ((p : ℝ) + 1) : ℝ) : ℂ) *
              (star (xSlice r0 n) * Matrix.mulVec V.conjTranspose (xSlice r0) n) := by
          rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← hprod]
          push_cast; ring
        rw [hrew, Complex.re_ofReal_mul]
      rw [ha, hb, hre]; ring
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    change geomWeight p (L + 1) * l2NormSq (xSlice r0) +
        geomWeight p (L - 1) / ((p : ℝ) + 1) ^ 2 * l2NormSq (Matrix.mulVec V.conjTranspose (xSlice r0)) + _ = _
    rw [hVh_iso]; ring
  -- Evaluate each j ≥ 1 term: l2NormSq (x_j) - l2NormSq (y_{j-1})!
  have hy_j : ∀ j : {i : Fin L // i.val ≠ 0},
      l2NormSq (xSlice j.val) -
          l2NormSq (fun n => y (⟨j.val.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.val.isLt⟩, n)) =
        (1 / ((p : ℝ) + 1)) * l2NormSq (xSlice j.val - ((Real.sqrt (geomWeight p j.val.val) : ℝ) : ℂ) •
          Matrix.mulVec V.conjTranspose (xSlice r0)) -
        (geomWeight p j.val.val / ((p : ℝ) + 1) + geomWeight p (j.val.val - 1) / ((p : ℝ) + 1) ^ 2) *
          l2NormSq (xSlice r0) := by
    intro j
    let k : Fin L := ⟨j.val.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.val.isLt⟩
    have hkne : k.val ≠ L - 1 := by have := j.val.isLt; have := j.property; dsimp only [k]; omega
    have hk1 : (⟨k.val + 1, by have := k.isLt; omega⟩ : Fin L) = j.val :=
      Fin.ext (by dsimp only [k]; have := j.property; omega)
    have h1 := hy_val k
    simp only [hkne, ↓reduceDIte, hk1] at h1
    rw [h1]
    have hsub_exp :
        l2NormSq (xSlice j.val - ((Real.sqrt (geomWeight p j.val.val) : ℝ) : ℂ) •
            Matrix.mulVec V.conjTranspose (xSlice r0)) =
          l2NormSq (xSlice j.val) + geomWeight p j.val.val * l2NormSq (xSlice r0) -
          2 * Real.sqrt (geomWeight p j.val.val) *
            (∑ n : ZMod M, (star (xSlice j.val n) * Matrix.mulVec V.conjTranspose (xSlice r0) n).re) := by
      conv_lhs => unfold l2NormSq
      have hpt : ∀ n : ZMod M,
          ‖xSlice j.val n - ((Real.sqrt (geomWeight p j.val.val) : ℝ) : ℂ) *
              Matrix.mulVec V.conjTranspose (xSlice r0) n‖ ^ 2 =
            ‖xSlice j.val n‖ ^ 2 + geomWeight p j.val.val * ‖Matrix.mulVec V.conjTranspose (xSlice r0) n‖ ^ 2 -
            2 * Real.sqrt (geomWeight p j.val.val) *
              (star (xSlice j.val n) * Matrix.mulVec V.conjTranspose (xSlice r0) n).re := fun n => by
        rw [norm_sub_sq_complex_b23]
        have hb : ‖((Real.sqrt (geomWeight p j.val.val) : ℝ) : ℂ) *
              Matrix.mulVec V.conjTranspose (xSlice r0) n‖ ^ 2 =
            geomWeight p j.val.val * ‖Matrix.mulVec V.conjTranspose (xSlice r0) n‖ ^ 2 := by
          rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt (le_of_lt (hgw_pos j.val.val))]
        have hre : (star (xSlice j.val n) *
              (((Real.sqrt (geomWeight p j.val.val) : ℝ) : ℂ) *
                Matrix.mulVec V.conjTranspose (xSlice r0) n)).re =
            Real.sqrt (geomWeight p j.val.val) *
              (star (xSlice j.val n) * Matrix.mulVec V.conjTranspose (xSlice r0) n).re := by
          have : star (xSlice j.val n) *
                (((Real.sqrt (geomWeight p j.val.val) : ℝ) : ℂ) *
                  Matrix.mulVec V.conjTranspose (xSlice r0) n) =
              ((Real.sqrt (geomWeight p j.val.val) : ℝ) : ℂ) *
                (star (xSlice j.val n) * Matrix.mulVec V.conjTranspose (xSlice r0) n) := by ring
          rw [this, Complex.re_ofReal_mul]
        rw [hb, hre]; ring
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      change l2NormSq (xSlice j.val) + geomWeight p j.val.val * l2NormSq (Matrix.mulVec V.conjTranspose (xSlice r0)) - _ = _
      rw [hVh_iso]
    have hyk_exp :
        l2NormSq (((Real.sqrt (geomWeight p 1) : ℝ) : ℂ) • xSlice j.val +
            ((Real.sqrt (geomWeight p k.val) / ((p : ℝ) + 1) : ℝ) : ℂ) •
              Matrix.mulVec V.conjTranspose (xSlice r0)) =
          geomWeight p 1 * l2NormSq (xSlice j.val) +
          (geomWeight p (j.val.val - 1) / ((p : ℝ) + 1) ^ 2) * l2NormSq (xSlice r0) +
          (2 * Real.sqrt (geomWeight p j.val.val) / ((p : ℝ) + 1)) *
            (∑ n : ZMod M, (star (xSlice j.val n) * Matrix.mulVec V.conjTranspose (xSlice r0) n).re) := by
      conv_lhs => unfold l2NormSq
      have hpt : ∀ n : ZMod M,
          ‖((Real.sqrt (geomWeight p 1) : ℝ) : ℂ) * xSlice j.val n +
              ((Real.sqrt (geomWeight p k.val) / ((p : ℝ) + 1) : ℝ) : ℂ) *
                Matrix.mulVec V.conjTranspose (xSlice r0) n‖ ^ 2 =
            geomWeight p 1 * ‖xSlice j.val n‖ ^ 2 +
            (geomWeight p (j.val.val - 1) / ((p : ℝ) + 1) ^ 2) *
              ‖Matrix.mulVec V.conjTranspose (xSlice r0) n‖ ^ 2 +
            (2 * Real.sqrt (geomWeight p j.val.val) / ((p : ℝ) + 1)) *
              (star (xSlice j.val n) * Matrix.mulVec V.conjTranspose (xSlice r0) n).re := fun n => by
        rw [norm_add_sq_complex_b23]
        have ha : ‖((Real.sqrt (geomWeight p 1) : ℝ) : ℂ) * xSlice j.val n‖ ^ 2 =
            geomWeight p 1 * ‖xSlice j.val n‖ ^ 2 := by
          rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt (le_of_lt (hgw_pos 1))]
        have hb : ‖((Real.sqrt (geomWeight p k.val) / ((p : ℝ) + 1) : ℝ) : ℂ) *
              Matrix.mulVec V.conjTranspose (xSlice r0) n‖ ^ 2 =
            (geomWeight p (j.val.val - 1) / ((p : ℝ) + 1) ^ 2) *
              ‖Matrix.mulVec V.conjTranspose (xSlice r0) n‖ ^ 2 := by
          rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            div_pow, Real.sq_sqrt (le_of_lt (hgw_pos k.val))]
        have hre : (star (((Real.sqrt (geomWeight p 1) : ℝ) : ℂ) * xSlice j.val n) *
              (((Real.sqrt (geomWeight p k.val) / ((p : ℝ) + 1) : ℝ) : ℂ) *
                Matrix.mulVec V.conjTranspose (xSlice r0) n)).re =
            (Real.sqrt (geomWeight p j.val.val) / ((p : ℝ) + 1)) *
              (star (xSlice j.val n) * Matrix.mulVec V.conjTranspose (xSlice r0) n).re := by
          have hprod : Real.sqrt (geomWeight p 1) * (Real.sqrt (geomWeight p k.val) / ((p : ℝ) + 1)) =
              Real.sqrt (geomWeight p j.val.val) / ((p : ℝ) + 1) := by
            rw [← mul_div_assoc, ← Real.sqrt_mul (le_of_lt (hgw_pos 1)), geomWeight_add_b23]
            congr 3; dsimp only [k]; have := j.property; omega
          have hrew : star (((Real.sqrt (geomWeight p 1) : ℝ) : ℂ) * xSlice j.val n) *
                (((Real.sqrt (geomWeight p k.val) / ((p : ℝ) + 1) : ℝ) : ℂ) *
                  Matrix.mulVec V.conjTranspose (xSlice r0) n) =
              ((Real.sqrt (geomWeight p j.val.val) / ((p : ℝ) + 1) : ℝ) : ℂ) *
                (star (xSlice j.val n) * Matrix.mulVec V.conjTranspose (xSlice r0) n) := by
            rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← hprod]
            push_cast; ring
          rw [hrew, Complex.re_ofReal_mul]
        rw [ha, hb, hre]; ring
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      change geomWeight p 1 * l2NormSq (xSlice j.val) +
          geomWeight p (j.val.val - 1) / ((p : ℝ) + 1) ^ 2 * l2NormSq (Matrix.mulVec V.conjTranspose (xSlice r0)) + _ = _
      rw [hVh_iso]
    rw [hyk_exp, hsub_exp]
    have h1q : (1 : ℝ) - geomWeight p 1 = 1 / ((p : ℝ) + 1) := by
      unfold geomWeight; rw [pow_one]; field_simp [hp1_ne]; ring
    linear_combination l2NormSq (xSlice j.val) * h1q
  -- Evaluate ‖(V - 1) x₀‖² = 2 ‖x₀‖² - 2 Re ⟨x₀, Vᴴ x₀⟩ (since ‖(V - 1) x₀‖ = ‖(1 - Vᴴ) x₀‖!)
  have hVx0 : l2NormSq (Matrix.mulVec (V - 1) (xSlice r0)) =
      2 * l2NormSq (xSlice r0) -
        2 * (∑ n : ZMod M, (star (xSlice r0 n) * Matrix.mulVec V.conjTranspose (xSlice r0) n).re) := by
    have heq_vec : Matrix.mulVec V.conjTranspose (Matrix.mulVec (V - 1) (xSlice r0)) =
        xSlice r0 - Matrix.mulVec V.conjTranspose (xSlice r0) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_sub, hVW.1.2.1, Matrix.mul_one, Matrix.sub_mulVec, Matrix.one_mulVec]
    have hnorm_eq : l2NormSq (Matrix.mulVec (V - 1) (xSlice r0)) =
        l2NormSq (xSlice r0 - Matrix.mulVec V.conjTranspose (xSlice r0)) := by
      rw [← heq_vec]
      exact (unitary_l2NormSq_isometry_b23 V.conjTranspose
        (by rw [Matrix.conjTranspose_conjTranspose]; exact hVW.1.1)
        (Matrix.mulVec (V - 1) (xSlice r0))).symm
    rw [hnorm_eq]
    conv_lhs => unfold l2NormSq
    have hpt : ∀ n : ZMod M,
        ‖(xSlice r0 - Matrix.mulVec V.conjTranspose (xSlice r0)) n‖ ^ 2 =
          ‖xSlice r0 n‖ ^ 2 + ‖Matrix.mulVec V.conjTranspose (xSlice r0) n‖ ^ 2 -
          2 * (star (xSlice r0 n) * Matrix.mulVec V.conjTranspose (xSlice r0) n).re := fun n =>
      norm_sub_sq_complex_b23 _ _
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    change l2NormSq (xSlice r0) + l2NormSq (Matrix.mulVec V.conjTranspose (xSlice r0)) - _ = _
    rw [hVh_iso]; ring
  -- Combine all sums!
  rw [hsum_x, hy_split, show (l2NormSq (xSlice r0) + ∑ j : {i : Fin L // i.val ≠ 0}, l2NormSq (xSlice j.val)) -
        (l2NormSq (fun n => y (kLast, n)) +
          ∑ j : {i : Fin L // i.val ≠ 0},
            l2NormSq (fun n => y (⟨j.val.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.val.isLt⟩, n))) =
      (l2NormSq (xSlice r0) - l2NormSq (fun n => y (kLast, n))) +
        ∑ j : {i : Fin L // i.val ≠ 0}, (l2NormSq (xSlice j.val) -
          l2NormSq (fun n => y (⟨j.val.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.val.isLt⟩, n))) by
      rw [Finset.sum_sub_distrib]; ring]
  simp_rw [hy_j, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hy_last, hVx0]
  -- Evaluate the geometric sum ∑_{j ≥ 1} (q^j/(p+1) + q^{j-1}/(p+1)²) + q^{L-1}/(p+1)² + q^{L+1}!
  have hsum_j1 : ∑ j : {i : Fin L // i.val ≠ 0}, geomWeight p j.val.val =
      ((p : ℝ) + 1) * (1 - geomWeight p L) - 1 := by
    have hZ : ∑ i : Fin L, geomWeight p i.val = ((p : ℝ) + 1) * (1 - geomWeight p L) :=
      geomNormZ_eq_b23 p L
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r0)] at hZ
    have h0 : geomWeight p r0.val = 1 := by simp [r0, geomWeight]
    have hbij : ∑ j : {i : Fin L // i.val ≠ 0}, geomWeight p j.val.val =
        ∑ i ∈ Finset.univ.erase r0, geomWeight p i.val := by
      refine Finset.sum_bij (fun j _ => j.val)
        (fun j _ => Finset.mem_erase.2 ⟨fun h => j.property (by rw [h]), Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun i hi => ⟨⟨i, fun h => (Finset.mem_erase.1 hi).1 (Fin.ext h)⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hbij]; linarith
  have hsum_j0 : ∑ j : {i : Fin L // i.val ≠ 0}, geomWeight p (j.val.val - 1) =
      ((p : ℝ) + 1) * (1 - geomWeight p L) - geomWeight p (L - 1) := by
    have hZ : ∑ i : Fin L, geomWeight p i.val = ((p : ℝ) + 1) * (1 - geomWeight p L) :=
      geomNormZ_eq_b23 p L
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kLast)] at hZ
    have hbij : ∑ j : {i : Fin L // i.val ≠ 0}, geomWeight p (j.val.val - 1) =
        ∑ i ∈ Finset.univ.erase kLast, geomWeight p i.val := by
      refine Finset.sum_bij (fun j _ => ⟨j.val.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.val.isLt⟩)
        (fun j _ => Finset.mem_erase.2 ⟨fun h => by
          have hval := congrArg Fin.val h; dsimp only [kLast] at hval
          have := j.val.isLt; have := j.property; omega, Finset.mem_univ _⟩)
        (fun j1 _ j2 _ h => Subtype.ext (Fin.ext (by
          have hval := congrArg Fin.val h; dsimp only at hval
          have := j1.property; have := j2.property; omega)))
        (fun i hi => ⟨⟨⟨i.val + 1, by
            have hilt := i.isLt
            have hine : i.val ≠ L - 1 := fun h => (Finset.mem_erase.1 hi).1 (Fin.ext h)
            omega⟩, by dsimp only; omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩)
        (fun _ _ => rfl)
    rw [hbij]; linarith
  have hsum_comb :
      ∑ j : {i : Fin L // i.val ≠ 0}, (geomWeight p j.val.val / ((p : ℝ) + 1) +
          geomWeight p (j.val.val - 1) / ((p : ℝ) + 1) ^ 2) =
        (((p : ℝ) + 1) * (1 - geomWeight p L) - 1) / ((p : ℝ) + 1) +
        (((p : ℝ) + 1) * (1 - geomWeight p L) - geomWeight p (L - 1)) / ((p : ℝ) + 1) ^ 2 := by
    rw [Finset.sum_add_distrib]
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hsum_j1, hsum_j0]
  rw [hsum_comb]
  have hqL1 : geomWeight p (L + 1) = (p : ℝ) / ((p : ℝ) + 1) * geomWeight p L := by
    have := geomWeight_add_b23 p 1 L
    unfold geomWeight at this ⊢; rw [pow_one] at this; rw [show L + 1 = 1 + L by omega]; exact this.symm
  have hcoef_id :
      1 - (geomWeight p (L + 1) + geomWeight p (L - 1) / ((p : ℝ) + 1) ^ 2) -
        ((((p : ℝ) + 1) * (1 - geomWeight p L) - 1) / ((p : ℝ) + 1) +
         (((p : ℝ) + 1) * (1 - geomWeight p L) - geomWeight p (L - 1)) / ((p : ℝ) + 1) ^ 2) =
      2 * (geomWeight p L / ((p : ℝ) + 1)) := by
    rw [hqL1]; field_simp [hp1_ne]; ring
  linear_combination l2NormSq (xSlice r0) * hcoef_id

/-- Exact Right Sum-of-Squares identity for `‖x‖₂² - ‖S(φ) x‖₂²` (ZERO eigenvalues, ZERO SVD!). -/
private theorem right_sos_identity_b23 {p L M : ℕ} [NeZero L] [NeZero M]
    (hp : 1 ≤ p) (hL : 2 ≤ L) (hcop : Nat.Coprime M (2 * p)) (c : ℤ) {φ : ℂ} (hφ : ‖φ‖ = 1)
    (x : Fin L × ZMod M → ℂ) :
    let W := rightUnitW p M c φ
    let q : ℝ := geomWeight p 1
    let s : ℝ := 1 - geomWeight p (L - 1)
    let xSlice : Fin L → (ZMod M → ℂ) := fun j n => x (j, n)
    let yk : Fin (L - 1) → (ZMod M → ℂ) := fun k =>
      Matrix.mulVec W (xSlice ⟨k.val, by have := k.isLt; omega⟩)
    let α : Fin (L - 1) → ℝ := fun k => Real.sqrt (geomWeight p k.val / ((p : ℝ) + 1))
    let u : ZMod M → ℂ := ∑ k : Fin (L - 1), (α k : ℂ) • yk k
    let kLast : Fin L := ⟨L - 1, by omega⟩
    let Aw : Matrix (ZMod M) (ZMod M) ℂ :=
      (Real.sqrt (geomWeight p (L - 1)) : ℂ) • ((q : ℂ) • (1 : Matrix (ZMod M) (ZMod M) ℂ) +
        ((1 / ((p : ℝ) + 1) : ℝ) : ℂ) • W)
    l2NormSq x - l2NormSq (Matrix.mulVec (symmMarkovSMat p L M c φ) x) =
      (1 / ((p : ℝ) + 1)) * (∑ k : Fin (L - 1), l2NormSq (yk k - ((α k / s : ℝ) : ℂ) • u)) +
      (geomWeight p (L - 1) / (s * ((p : ℝ) + 1))) *
        l2NormSq (u - ((s / (geomWeight p (L - 1) * Real.sqrt (1 / ((p : ℝ) + 1))) : ℝ) : ℂ) •
          Matrix.mulVec Aw (xSlice kLast)) +
      (q / ((p : ℝ) + 1)) * l2NormSq (Matrix.mulVec (W - 1) (xSlice kLast)) := by
  dsimp only
  have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop).1.symm
  have hU2 := doublingPermMat_unitary_b23 hcop2
  have hVW := leftUnitV_rightUnitW_unitary_b23 hcop c hφ
  have hgw_pos : ∀ t : ℕ, 0 < geomWeight p t := fun t => geomWeight_pos_b23 hp t
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hp1_ne : (p : ℝ) + 1 ≠ 0 := ne_of_gt hp1_pos
  let W := rightUnitW p M c φ
  let q : ℝ := geomWeight p 1
  let s : ℝ := 1 - geomWeight p (L - 1)
  have hs_pos : 0 < s := sub_pos.2 (geomWeight_lt_one_b23 hp (by omega))
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hqL1_pos : 0 < geomWeight p (L - 1) := hgw_pos (L - 1)
  have hqL1_ne : geomWeight p (L - 1) ≠ 0 := ne_of_gt hqL1_pos
  have h1q : (1 : ℝ) - q = 1 / ((p : ℝ) + 1) := by
    dsimp only [q]; unfold geomWeight; rw [pow_one]; field_simp [hp1_ne]; ring
  let xSlice : Fin L → (ZMod M → ℂ) := fun j n => x (j, n)
  let yk : Fin (L - 1) → (ZMod M → ℂ) := fun k =>
    Matrix.mulVec W (xSlice ⟨k.val, by have := k.isLt; omega⟩)
  let α : Fin (L - 1) → ℝ := fun k => Real.sqrt (geomWeight p k.val / ((p : ℝ) + 1))
  let u : ZMod M → ℂ := ∑ k : Fin (L - 1), (α k : ℂ) • yk k
  let kLast : Fin L := ⟨L - 1, by omega⟩
  let r0 : Fin L := ⟨0, NeZero.pos L⟩
  let Aw : Matrix (ZMod M) (ZMod M) ℂ :=
    (Real.sqrt (geomWeight p (L - 1)) : ℂ) • ((q : ℂ) • (1 : Matrix (ZMod M) (ZMod M) ℂ) +
      ((1 / ((p : ℝ) + 1) : ℝ) : ℂ) • W)
  -- Apply unitary I_L ⊗ U₂ᴴ on the left of S(φ) *ᵥ x!
  let z : Fin L × ZMod M → ℂ := fun a =>
    Matrix.mulVec (doublingPermMat M).conjTranspose
      (fun n => Matrix.mulVec (symmMarkovSMat p L M c φ) x (a.1, n)) a.2
  have hz_norm : l2NormSq z = l2NormSq (Matrix.mulVec (symmMarkovSMat p L M c φ) x) := by
    unfold l2NormSq
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ =>
      unitary_l2NormSq_isometry_b23 (doublingPermMat M).conjTranspose
        (by rw [Matrix.conjTranspose_conjTranspose]; exact hU2.1)
        (fun n => Matrix.mulVec (symmMarkovSMat p L M c φ) x (j, n))
  -- Compute z (j, n) for j = 0 and j ≥ 1!
  have hz_0 : (fun n => z (r0, n)) =
      Matrix.mulVec Aw (xSlice kLast) + ((Real.sqrt (1 / ((p : ℝ) + 1)) : ℝ) : ℂ) • u := by
    ext n
    have hU2h_U2 : ∀ m : ZMod M, ∑ a : ZMod M, (doublingPermMat M).conjTranspose n a * doublingPermMat M a m =
        if n = m then 1 else 0 := fun m => by
      have h1 := congrFun (congrFun hU2.2.1 n) m
      rw [Matrix.mul_apply, Matrix.one_apply] at h1; exact h1
    have hU2h_Uo : ∀ m : ZMod M, ∑ a : ZMod M, (doublingPermMat M).conjTranspose n a * (φ * oddBranchPermMat p M c a m) =
        W n m := fun m => by
      dsimp only [W]; unfold rightUnitW
      rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    have hexp_z0 : z (r0, n) =
        ∑ k : Fin L, ∑ m : ZMod M,
          (∑ a : ZMod M, (doublingPermMat M).conjTranspose n a * symmMarkovSMat p L M c φ (r0, a) (k, m)) *
            x (k, m) := by
      dsimp only [z]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => by ring
    have hinner : ∀ k : Fin L, ∀ m : ZMod M,
        ∑ a : ZMod M, (doublingPermMat M).conjTranspose n a * symmMarkovSMat p L M c φ (r0, a) (k, m) =
          (if k.val = L - 1 then (Real.sqrt (geomWeight p (L + 1)) : ℂ) * (if n = m then 1 else 0) else 0) +
          ((Real.sqrt (geomWeight p k.val) / ((p : ℝ) + 1) : ℝ) : ℂ) * W n m := fun k m => by
      have hterm : ∀ a : ZMod M,
          (doublingPermMat M).conjTranspose n a * symmMarkovSMat p L M c φ (r0, a) (k, m) =
            (if k.val = L - 1 then (Real.sqrt (geomWeight p (L + 1)) : ℂ) *
              ((doublingPermMat M).conjTranspose n a * doublingPermMat M a m) else 0) +
            ((Real.sqrt (geomWeight p k.val) / ((p : ℝ) + 1) : ℝ) : ℂ) *
              ((doublingPermMat M).conjTranspose n a * (φ * oddBranchPermMat p M c a m)) := fun a => by
        rw [symmMarkovSMat_entry_b23 hp hL c φ r0 k a m]
        simp only [r0, ↓reduceIte]
        by_cases hk : k.val = L - 1 <;> simp [hk] <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hU2h_Uo]
      congr 1
      by_cases hk : k.val = L - 1
      · simp only [hk, ↓reduceIte, ← Finset.mul_sum, hU2h_U2]
      · simp [hk]
    rw [hexp_z0]
    simp_rw [hinner]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kLast)]
    have hlast :
        ∑ m : ZMod M, ((if kLast.val = L - 1 then (Real.sqrt (geomWeight p (L + 1)) : ℂ) * (if n = m then 1 else 0) else 0) +
            ((Real.sqrt (geomWeight p kLast.val) / ((p : ℝ) + 1) : ℝ) : ℂ) * W n m) * x (kLast, m) =
          Matrix.mulVec Aw (xSlice kLast) n := by
      simp only [kLast, ↓reduceIte, add_mul, Finset.sum_add_distrib]
      have ht1 : ∑ m : ZMod M, (Real.sqrt (geomWeight p (L + 1)) : ℂ) * (if n = m then 1 else 0) * x (kLast, m) =
          (Real.sqrt (geomWeight p (L + 1)) : ℂ) * xSlice kLast n := by
        rw [Finset.sum_eq_single n]
        · simp [xSlice, kLast]
        · intro m _ hmn; simp [Ne.symm hmn]
        · intro h; exact absurd (Finset.mem_univ n) h
      have ht2 : ∑ m : ZMod M, ((Real.sqrt (geomWeight p (L - 1)) / ((p : ℝ) + 1) : ℝ) : ℂ) * W n m * x (kLast, m) =
          ((Real.sqrt (geomWeight p (L - 1)) / ((p : ℝ) + 1) : ℝ) : ℂ) * Matrix.mulVec W (xSlice kLast) n := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, xSlice, kLast]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [ht1, ht2]
      dsimp only [Aw]
      simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul, mul_add]
      have hsqL1 : Real.sqrt (geomWeight p (L + 1)) = Real.sqrt (geomWeight p (L - 1)) * q := by
        dsimp only [q]
        have h1 : geomWeight p (L + 1) = geomWeight p (L - 1) * (geomWeight p 1) ^ 2 := by
          unfold geomWeight; rw [← pow_mul, ← pow_add]; congr 1; omega
        rw [h1, Real.sqrt_mul (le_of_lt hqL1_pos), Real.sqrt_sq (le_of_lt (hgw_pos 1))]
      have hsqL1C : (Real.sqrt (geomWeight p (L + 1)) : ℂ) =
          (Real.sqrt (geomWeight p (L - 1)) : ℂ) * (q : ℂ) := by exact_mod_cast hsqL1
      rw [hsqL1C]; push_cast; ring
    have hrest :
        ∑ k ∈ Finset.univ.erase kLast, ∑ m : ZMod M,
            ((if k.val = L - 1 then (Real.sqrt (geomWeight p (L + 1)) : ℂ) * (if n = m then 1 else 0) else 0) +
              ((Real.sqrt (geomWeight p k.val) / ((p : ℝ) + 1) : ℝ) : ℂ) * W n m) * x (k, m) =
          ((Real.sqrt (1 / ((p : ℝ) + 1)) : ℝ) : ℂ) * u n := by
      dsimp only [u]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_bij
        (fun k hk => (⟨k.val, by
          have hklt := k.isLt
          have hkne : k.val ≠ L - 1 := fun h => (Finset.mem_erase.1 hk).1 (Fin.ext h)
          omega⟩ : Fin (L - 1)))
        (fun _ _ => Finset.mem_univ _)
        (fun k1 _ k2 _ h => Fin.ext (congrArg (Fin.val : Fin (L - 1) → ℕ) h))
        (fun k _ => ⟨⟨k.val, by have := k.isLt; omega⟩,
          Finset.mem_erase.2 ⟨fun h => by
            have hval := congrArg Fin.val h; dsimp only [kLast] at hval
            have := k.isLt; omega, Finset.mem_univ _⟩,
          Fin.ext rfl⟩)
        (fun k hk => ?_)
      have hkne : k.val ≠ L - 1 := fun h => (Finset.mem_erase.1 hk).1 (Fin.ext h)
      simp only [hkne, ↓reduceIte, zero_add]
      have hα_prod : Real.sqrt (1 / ((p : ℝ) + 1)) * Real.sqrt (geomWeight p k.val / ((p : ℝ) + 1)) =
          Real.sqrt (geomWeight p k.val) / ((p : ℝ) + 1) := by
        rw [← Real.sqrt_mul (by positivity), div_mul_div_comm, one_mul, ← sq,
          Real.sqrt_div (le_of_lt (hgw_pos k.val)), Real.sqrt_sq (le_of_lt hp1_pos)]
      have hαC : ((Real.sqrt (1 / ((p : ℝ) + 1)) : ℝ) : ℂ) *
          ((Real.sqrt (geomWeight p k.val / ((p : ℝ) + 1)) : ℝ) : ℂ) =
          ((Real.sqrt (geomWeight p k.val) / ((p : ℝ) + 1) : ℝ) : ℂ) := by exact_mod_cast hα_prod
      dsimp only [α, yk, xSlice]
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hkeq : (⟨k.val, by have := k.isLt; omega⟩ : Fin L) = k := Fin.ext rfl
      rw [hkeq, ← mul_assoc, hαC]; ring
    rw [hlast, hrest]; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hz_j : ∀ j : {i : Fin L // i.val ≠ 0},
      l2NormSq (fun n => z (j.val, n)) = q * l2NormSq (xSlice ⟨j.val.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.val.isLt⟩) := by
    intro j
    let kPrev : Fin L := ⟨j.val.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.val.isLt⟩
    have hz_pt : (fun n => z (j.val, n)) = ((Real.sqrt (geomWeight p 1) : ℝ) : ℂ) • xSlice kPrev := by
      ext n
      dsimp only [z]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      have hS_row : ∀ a : ZMod M,
          ∑ k : Fin L, ∑ m : ZMod M, symmMarkovSMat p L M c φ (j.val, a) (k, m) * x (k, m) =
            (Real.sqrt (geomWeight p 1) : ℂ) * Matrix.mulVec (doublingPermMat M) (xSlice kPrev) a := fun a => by
        rw [Finset.sum_eq_single kPrev]
        · simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, xSlice]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [symmMarkovSMat_entry_b23 hp hL c φ j.val kPrev a m]
          simp only [j.property, ↓reduceIte, kPrev]; ring
        · intro k _ hk
          have hkv : k.val ≠ j.val.val - 1 := fun h => hk (Fin.ext h)
          refine Finset.sum_eq_zero fun m _ => ?_
          rw [symmMarkovSMat_entry_b23 hp hL c φ j.val k a m]
          simp [j.property, hkv]
        · intro h; exact absurd (Finset.mem_univ kPrev) h
      simp_rw [hS_row]
      have hpull : ∑ a : ZMod M, (doublingPermMat M).conjTranspose n a *
            ((Real.sqrt (geomWeight p 1) : ℂ) * Matrix.mulVec (doublingPermMat M) (xSlice kPrev) a) =
          (Real.sqrt (geomWeight p 1) : ℂ) *
            Matrix.mulVec (doublingPermMat M).conjTranspose (Matrix.mulVec (doublingPermMat M) (xSlice kPrev)) n := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
      rw [hpull, Matrix.mulVec_mulVec, hU2.2.1, Matrix.one_mulVec]
      simp
    rw [hz_pt]
    conv_lhs => unfold l2NormSq
    have hpt : ∀ n : ZMod M, ‖(((Real.sqrt (geomWeight p 1) : ℝ) : ℂ) • xSlice kPrev) n‖ ^ 2 =
        q * ‖xSlice kPrev n‖ ^ 2 := fun n => by
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (le_of_lt (hgw_pos 1)), q]
    simp_rw [hpt, ← Finset.mul_sum]
    rfl
  -- Now split l2NormSq x - l2NormSq z cleanly!
  have hx_split : l2NormSq x = l2NormSq (xSlice kLast) + ∑ k : Fin (L - 1), l2NormSq (yk k) := by
    unfold l2NormSq
    rw [Fintype.sum_prod_type, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kLast)]
    congr 1
    refine Finset.sum_bij
      (fun k hk => (⟨k.val, by
        have hklt := k.isLt
        have hkne : k.val ≠ L - 1 := fun h => (Finset.mem_erase.1 hk).1 (Fin.ext h)
        omega⟩ : Fin (L - 1)))
      (fun _ _ => Finset.mem_univ _)
      (fun k1 _ k2 _ h => Fin.ext (congrArg (Fin.val : Fin (L - 1) → ℕ) h))
      (fun k _ => ⟨⟨k.val, by have := k.isLt; omega⟩,
        Finset.mem_erase.2 ⟨fun h => by
          have hval := congrArg Fin.val h; dsimp only [kLast] at hval
          have := k.isLt; omega, Finset.mem_univ _⟩,
        Fin.ext rfl⟩)
      (fun k _ => by
        dsimp only [yk, xSlice]
        have hkeq : (⟨k.val, by have := k.isLt; omega⟩ : Fin L) = k := Fin.ext rfl
        rw [hkeq]
        exact (hVW.2.2.2 (fun n => x (k, n))).symm)
  have hz_split : l2NormSq z = l2NormSq (fun n => z (r0, n)) + q * ∑ k : Fin (L - 1), l2NormSq (yk k) := by
    have h1 : l2NormSq z = l2NormSq (fun n => z (r0, n)) +
        ∑ j : {i : Fin L // i.val ≠ 0}, l2NormSq (fun n => z (j.val, n)) := by
      unfold l2NormSq
      rw [Fintype.sum_prod_type, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r0)]
      congr 1
      refine Finset.sum_bij (fun j hj => (⟨j, fun h => (Finset.mem_erase.1 hj).1 (Fin.ext h)⟩ :
          {i : Fin L // i.val ≠ 0}))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun j _ => ⟨j.val, Finset.mem_erase.2 ⟨fun h => j.property (by rw [h]), Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [h1]
    congr 1
    simp_rw [hz_j, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij
      (fun j _ => (⟨j.val.val - 1, by have := j.val.isLt; have := j.property; omega⟩ : Fin (L - 1)))
      (fun _ _ => Finset.mem_univ _)
      (fun j1 _ j2 _ h => Subtype.ext (Fin.ext (by
        have hval := congrArg Fin.val h; dsimp only at hval
        have := j1.property; have := j2.property; omega)))
      (fun k _ => ⟨⟨⟨k.val + 1, by have := k.isLt; omega⟩, by dsimp only; omega⟩,
        Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩)
      (fun j _ => by
        dsimp only [yk, xSlice]
        exact (hVW.2.2.2 (fun n => x (⟨j.val.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.val.isLt⟩, n))).symm)
  rw [← hz_norm, hx_split, hz_split, hz_0]
  -- Orthogonal projection identity on yk: ∑_{k < L-1} ‖yk‖² = ∑_{k < L-1} ‖yk - (α_k/s) u‖² + (1/s) ‖u‖²!
  have hα_sq_sum : ∑ k : Fin (L - 1), (α k) ^ 2 = s := by
    have hterm : ∀ k : Fin (L - 1), (α k) ^ 2 = geomWeight p k.val / ((p : ℝ) + 1) := fun k =>
      Real.sq_sqrt (div_nonneg (le_of_lt (hgw_pos k.val)) (le_of_lt hp1_pos))
    simp_rw [hterm, div_eq_mul_inv, ← Finset.sum_mul]
    have hZ : ∑ k : Fin (L - 1), geomWeight p k.val = ((p : ℝ) + 1) * (1 - geomWeight p (L - 1)) :=
      geomNormZ_eq_b23 p (L - 1)
    rw [hZ]; dsimp only [s]; field_simp [hp1_ne]
  have horth_yk :
      ∑ k : Fin (L - 1), l2NormSq (yk k) =
        (∑ k : Fin (L - 1), l2NormSq (yk k - ((α k / s : ℝ) : ℂ) • u)) + (1 / s) * l2NormSq u := by
    have hterm : ∀ k : Fin (L - 1),
        l2NormSq (yk k - ((α k / s : ℝ) : ℂ) • u) =
          l2NormSq (yk k) + (α k) ^ 2 / s ^ 2 * l2NormSq u -
          (2 / s) * (∑ n : ZMod M, (star ((α k : ℂ) * yk k n) * u n).re) := fun k => by
      unfold l2NormSq
      have hpt : ∀ n : ZMod M,
          ‖yk k n - ((α k / s : ℝ) : ℂ) * u n‖ ^ 2 =
            ‖yk k n‖ ^ 2 + ((α k) ^ 2 / s ^ 2) * ‖u n‖ ^ 2 -
            (2 / s) * (star ((α k : ℂ) * yk k n) * u n).re := fun n => by
        rw [norm_sub_sq_complex_b23]
        have hb : ‖((α k / s : ℝ) : ℂ) * u n‖ ^ 2 = ((α k) ^ 2 / s ^ 2) * ‖u n‖ ^ 2 := by
          rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow]
        have hre : (star (yk k n) * (((α k / s : ℝ) : ℂ) * u n)).re =
            (1 / s) * (star ((α k : ℂ) * yk k n) * u n).re := by
          have hrew : star (yk k n) * (((α k / s : ℝ) : ℂ) * u n) =
              ((1 / s : ℝ) : ℂ) * (star ((α k : ℂ) * yk k n) * u n) := by
            rw [star_mul, Complex.star_def, Complex.conj_ofReal]
            push_cast; ring
          rw [hrew, Complex.re_ofReal_mul]
        rw [hb, hre]; ring
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have hsum_α2 : ∑ k : Fin (L - 1), (α k) ^ 2 / s ^ 2 = 1 / s := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hα_sq_sum]
      field_simp [hs_ne]
    have hsum_cross : ∑ k : Fin (L - 1), ∑ n : ZMod M, (star ((α k : ℂ) * yk k n) * u n).re = l2NormSq u := by
      rw [Finset.sum_comm]
      unfold l2NormSq
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← Complex.re_sum, ← Finset.sum_mul, ← star_sum]
      have hu_eq : ∑ k : Fin (L - 1), (α k : ℂ) * yk k n = u n := by
        dsimp only [u]; simp [Finset.sum_apply, Pi.smul_apply]
      rw [hu_eq, mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hsum_α2, hsum_cross]
    ring
  -- Exact Parallelogram identity for ‖Aw x_{L-1}‖² = q^{L-1} (‖x_{L-1}‖² - q(1-q) ‖(W - 1) x_{L-1}‖²)!
  have hAw_norm :
      l2NormSq (Matrix.mulVec Aw (xSlice kLast)) =
        geomWeight p (L - 1) * (l2NormSq (xSlice kLast) -
          (q / ((p : ℝ) + 1)) * l2NormSq (Matrix.mulVec (W - 1) (xSlice kLast))) := by
    have hpt : ∀ n : ZMod M,
        ‖Matrix.mulVec Aw (xSlice kLast) n‖ ^ 2 =
          geomWeight p (L - 1) * (q * ‖xSlice kLast n‖ ^ 2 + (1 / ((p : ℝ) + 1)) * ‖Matrix.mulVec W (xSlice kLast) n‖ ^ 2 -
            (q / ((p : ℝ) + 1)) * ‖Matrix.mulVec (W - 1) (xSlice kLast) n‖ ^ 2) := fun n => by
      have h1 : Matrix.mulVec Aw (xSlice kLast) n =
          (Real.sqrt (geomWeight p (L - 1)) : ℂ) *
            ((q : ℂ) * xSlice kLast n + ((1 / ((p : ℝ) + 1) : ℝ) : ℂ) * Matrix.mulVec W (xSlice kLast) n) := by
        dsimp only [Aw]
        simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      have hWsub : Matrix.mulVec (W - 1) (xSlice kLast) n = Matrix.mulVec W (xSlice kLast) n - xSlice kLast n := by
        simp [Matrix.sub_mulVec]
      rw [h1, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (le_of_lt hqL1_pos)]
      congr 1
      rw [norm_add_sq_complex_b23, hWsub, norm_sub_sq_complex_b23]
      have ha : ‖(q : ℂ) * xSlice kLast n‖ ^ 2 = q ^ 2 * ‖xSlice kLast n‖ ^ 2 := by
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (hgw_pos 1))]
      have hb : ‖((1 / ((p : ℝ) + 1) : ℝ) : ℂ) * Matrix.mulVec W (xSlice kLast) n‖ ^ 2 =
          (1 / ((p : ℝ) + 1)) ^ 2 * ‖Matrix.mulVec W (xSlice kLast) n‖ ^ 2 := by
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hre : (star ((q : ℂ) * xSlice kLast n) *
            (((1 / ((p : ℝ) + 1) : ℝ) : ℂ) * Matrix.mulVec W (xSlice kLast) n)).re =
          (q / ((p : ℝ) + 1)) * (star (Matrix.mulVec W (xSlice kLast) n) * xSlice kLast n).re := by
        have hsym : (star (xSlice kLast n) * Matrix.mulVec W (xSlice kLast) n).re =
            (star (Matrix.mulVec W (xSlice kLast) n) * xSlice kLast n).re := by
          have hconj : star (star (xSlice kLast n) * Matrix.mulVec W (xSlice kLast) n) =
              star (Matrix.mulVec W (xSlice kLast) n) * xSlice kLast n := by simp [star_mul]
          rw [← hconj, Complex.star_def, Complex.conj_re]
        have hrew : star ((q : ℂ) * xSlice kLast n) *
              (((1 / ((p : ℝ) + 1) : ℝ) : ℂ) * Matrix.mulVec W (xSlice kLast) n) =
            ((q / ((p : ℝ) + 1) : ℝ) : ℂ) * (star (xSlice kLast n) * Matrix.mulVec W (xSlice kLast) n) := by
          rw [star_mul, Complex.star_def, Complex.conj_ofReal]
          push_cast; ring
        rw [hrew, Complex.re_ofReal_mul, hsym]
      rw [ha, hb, hre]
      have hq_add : q + 1 / ((p : ℝ) + 1) = 1 := by linarith [h1q]
      linear_combination (q * ‖xSlice kLast n‖ ^ 2 + (1 / ((p : ℝ) + 1)) * ‖Matrix.mulVec W (xSlice kLast) n‖ ^ 2) * hq_add
    conv_lhs => unfold l2NormSq
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    change geomWeight p (L - 1) * (q * l2NormSq (xSlice kLast) +
        1 / ((p : ℝ) + 1) * l2NormSq (Matrix.mulVec W (xSlice kLast)) -
        q / ((p : ℝ) + 1) * l2NormSq (Matrix.mulVec (W - 1) (xSlice kLast))) = _
    rw [hVW.2.2.2 (xSlice kLast)]
    have hq_add : q + 1 / ((p : ℝ) + 1) = 1 := by linarith [h1q]
    linear_combination geomWeight p (L - 1) * l2NormSq (xSlice kLast) * hq_add
  -- Complete the square in (u, Aw x_{L-1})!
  let AwX := Matrix.mulVec Aw (xSlice kLast)
  let σ1 : ℝ := Real.sqrt (1 / ((p : ℝ) + 1))
  have hσ1_pos : 0 < σ1 := Real.sqrt_pos.2 (by positivity)
  have hσ1_sq : σ1 ^ 2 = 1 / ((p : ℝ) + 1) := Real.sq_sqrt (by positivity)
  have hσ1_ne : σ1 ≠ 0 := ne_of_gt hσ1_pos
  have hsq_add : l2NormSq (AwX + (σ1 : ℂ) • u) =
      l2NormSq AwX + (1 / ((p : ℝ) + 1)) * l2NormSq u +
        2 * σ1 * (∑ n : ZMod M, (star (u n) * AwX n).re) := by
    unfold l2NormSq
    have hpt : ∀ n : ZMod M,
        ‖AwX n + (σ1 : ℂ) * u n‖ ^ 2 =
          ‖AwX n‖ ^ 2 + (1 / ((p : ℝ) + 1)) * ‖u n‖ ^ 2 + 2 * σ1 * (star (u n) * AwX n).re := fun n => by
      rw [norm_add_sq_complex_b23]
      have hb : ‖(σ1 : ℂ) * u n‖ ^ 2 = (1 / ((p : ℝ) + 1)) * ‖u n‖ ^ 2 := by
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hσ1_pos), hσ1_sq]
      have hre : (star (AwX n) * ((σ1 : ℂ) * u n)).re = σ1 * (star (u n) * AwX n).re := by
        have hsym : (star (AwX n) * u n).re = (star (u n) * AwX n).re := by
          have hconj : star (star (AwX n) * u n) = star (u n) * AwX n := by simp [star_mul]
          rw [← hconj, Complex.star_def, Complex.conj_re]
        have hrew : star (AwX n) * ((σ1 : ℂ) * u n) = (σ1 : ℂ) * (star (AwX n) * u n) := by ring
        rw [hrew, Complex.re_ofReal_mul, hsym]
      rw [hb, hre]; ring
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsq_sub :
      l2NormSq (u - ((s / (geomWeight p (L - 1) * σ1) : ℝ) : ℂ) • AwX) =
        l2NormSq u + (s ^ 2 / ((geomWeight p (L - 1)) ^ 2 * (1 / ((p : ℝ) + 1)))) * l2NormSq AwX -
        (2 * s / (geomWeight p (L - 1) * σ1)) * (∑ n : ZMod M, (star (u n) * AwX n).re) := by
    unfold l2NormSq
    have hpt : ∀ n : ZMod M,
        ‖u n - ((s / (geomWeight p (L - 1) * σ1) : ℝ) : ℂ) * AwX n‖ ^ 2 =
          ‖u n‖ ^ 2 + (s ^ 2 / ((geomWeight p (L - 1)) ^ 2 * (1 / ((p : ℝ) + 1)))) * ‖AwX n‖ ^ 2 -
          (2 * s / (geomWeight p (L - 1) * σ1)) * (star (u n) * AwX n).re := fun n => by
      rw [norm_sub_sq_complex_b23]
      have hb : ‖((s / (geomWeight p (L - 1) * σ1) : ℝ) : ℂ) * AwX n‖ ^ 2 =
          (s ^ 2 / ((geomWeight p (L - 1)) ^ 2 * (1 / ((p : ℝ) + 1)))) * ‖AwX n‖ ^ 2 := by
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          div_pow, mul_pow, hσ1_sq]
      have hre : (star (u n) * (((s / (geomWeight p (L - 1) * σ1) : ℝ) : ℂ) * AwX n)).re =
          (s / (geomWeight p (L - 1) * σ1)) * (star (u n) * AwX n).re := by
        have hrew : star (u n) * (((s / (geomWeight p (L - 1) * σ1) : ℝ) : ℂ) * AwX n) =
            ((s / (geomWeight p (L - 1) * σ1) : ℝ) : ℂ) * (star (u n) * AwX n) := by ring
        rw [hrew, Complex.re_ofReal_mul]
      rw [hb, hre]; ring
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  change l2NormSq (xSlice kLast) + ∑ k : Fin (L - 1), l2NormSq (yk k) -
      (l2NormSq (AwX + (σ1 : ℂ) • u) + q * ∑ k : Fin (L - 1), l2NormSq (yk k)) = _
  rw [hsq_add, hsq_sub]
  have h1q_sum : (∑ k : Fin (L - 1), l2NormSq (yk k)) - q * (∑ k : Fin (L - 1), l2NormSq (yk k)) =
      (1 / ((p : ℝ) + 1)) * (∑ k : Fin (L - 1), l2NormSq (yk k)) := by
    linear_combination (∑ k : Fin (L - 1), l2NormSq (yk k)) * h1q
  have h_re_match :
      (geomWeight p (L - 1) / (s * ((p : ℝ) + 1))) * (2 * s / (geomWeight p (L - 1) * σ1)) = 2 * σ1 := by
    have hσ1_mul : ((p : ℝ) + 1) * σ1 ^ 2 = 1 := by rw [hσ1_sq]; field_simp [hp1_ne]
    field_simp [hs_ne, hqL1_ne, hp1_ne, hσ1_ne]
    linear_combination -hσ1_mul
  have h_u_match :
      (1 / ((p : ℝ) + 1)) * (1 / s) - 1 / ((p : ℝ) + 1) = geomWeight p (L - 1) / (s * ((p : ℝ) + 1)) := by
    have hs_def : s = 1 - geomWeight p (L - 1) := rfl
    field_simp [hs_ne, hp1_ne]; linarith
  have h_Aw_match :
      (geomWeight p (L - 1) / (s * ((p : ℝ) + 1))) *
          (s ^ 2 / ((geomWeight p (L - 1)) ^ 2 * (1 / ((p : ℝ) + 1)))) + 1 =
        (geomWeight p (L - 1))⁻¹ := by
    have hs_def : s = 1 - geomWeight p (L - 1) := rfl
    field_simp [hs_ne, hqL1_ne, hp1_ne]; linarith
  have h_xL_match :
      l2NormSq (xSlice kLast) - (geomWeight p (L - 1))⁻¹ * l2NormSq AwX =
        (q / ((p : ℝ) + 1)) * l2NormSq (Matrix.mulVec (W - 1) (xSlice kLast)) := by
    dsimp only [AwX]; rw [hAw_norm]
    field_simp [hqL1_ne]; ring
  have hlhs_rew :
      l2NormSq (xSlice kLast) + ∑ k : Fin (L - 1), l2NormSq (yk k) -
          (l2NormSq AwX + 1 / ((p : ℝ) + 1) * l2NormSq u +
            2 * σ1 * ∑ n : ZMod M, (star (u n) * AwX n).re + q * ∑ k : Fin (L - 1), l2NormSq (yk k)) =
        (1 / ((p : ℝ) + 1)) * (∑ k : Fin (L - 1), l2NormSq (yk k - ((α k / s : ℝ) : ℂ) • u)) +
        ((1 / ((p : ℝ) + 1)) * (1 / s) - 1 / ((p : ℝ) + 1)) * l2NormSq u +
        l2NormSq (xSlice kLast) - l2NormSq AwX -
        2 * σ1 * ∑ n : ZMod M, (star (u n) * AwX n).re := by
    linear_combination h1q_sum + (1 / ((p : ℝ) + 1)) * horth_yk
  rw [hlhs_rew, h_u_match]
  linear_combination (∑ n : ZMod M, (star (u n) * AwX n).re) * h_re_match - l2NormSq AwX * h_Aw_match + h_xL_match

/-- Helper: `‖(U - 1) v‖₂² ≤ 4 ‖v‖₂²` for any unitary `U`. -/
private theorem unitary_sub_one_le_four_b23 {M : ℕ} [NeZero M]
    (U : Matrix (ZMod M) (ZMod M) ℂ) (hU : ∀ v, l2NormSq (Matrix.mulVec U v) = l2NormSq v)
    (v : ZMod M → ℂ) : l2NormSq (Matrix.mulVec (U - 1) v) ≤ 4 * l2NormSq v := by
  have hpt : ∀ n : ZMod M, ‖Matrix.mulVec (U - 1) v n‖ ^ 2 ≤ 2 * ‖Matrix.mulVec U v n‖ ^ 2 + 2 * ‖v n‖ ^ 2 := fun n => by
    have h1 : Matrix.mulVec (U - 1) v n = Matrix.mulVec U v n + (-v n) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, sub_eq_add_neg]
    rw [h1]
    have h2 := norm_add_sq_le_two_b23 (Matrix.mulVec U v n) (-v n)
    rwa [norm_neg] at h2
  calc
    l2NormSq (Matrix.mulVec (U - 1) v) ≤ ∑ n : ZMod M, (2 * ‖Matrix.mulVec U v n‖ ^ 2 + 2 * ‖v n‖ ^ 2) :=
      Finset.sum_le_sum fun n _ => hpt n
    _ = 2 * l2NormSq (Matrix.mulVec U v) + 2 * l2NormSq v := by
      unfold l2NormSq; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 4 * l2NormSq v := by rw [hU v]; ring

/-- Helper: Exact Left Arrowhead PSD Operator Inequality from Left SOS in 10 lines! -/
private theorem left_arrowhead_psd_b23 {p L M : ℕ} [NeZero L] [NeZero M]
    (hp : 2 ≤ p) (hL : 2 ≤ L) (hcop : Nat.Coprime M (2 * p)) (c : ℤ) {φ : ℂ} (hφ : ‖φ‖ = 1)
    (x : Fin L × ZMod M → ℂ) :
    arrowheadPsdConst p L * (∑ j : Fin L, l2NormSq (Matrix.mulVec (leftUnitV p M c φ - 1) (fun n => x (j, n)))) ≤
      l2NormSq x - l2NormSq (Matrix.mulVec (symmMarkovSMat p L M c φ).conjTranspose x) := by
  have hVW := leftUnitV_rightUnitW_unitary_b23 hcop c hφ
  have hgw_pos : ∀ t : ℕ, 0 < geomWeight p t := fun t => geomWeight_pos_b23 (by omega) t
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hp1_ne : (p : ℝ) + 1 ≠ 0 := ne_of_gt hp1_pos
  let V := leftUnitV p M c φ
  let cop := arrowheadPsdConst p L
  have hcop_pos : 0 < cop := by
    dsimp only [cop]; unfold arrowheadPsdConst; exact div_pos (hgw_pos L) (by positivity)
  rw [left_sos_identity_b23 (by omega) hL hcop c hφ x]
  let r0 : Fin L := ⟨0, NeZero.pos L⟩
  let xSlice : Fin L → (ZMod M → ℂ) := fun j n => x (j, n)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r0)]
  have hbij :
      ∑ j ∈ Finset.univ.erase r0, l2NormSq (Matrix.mulVec (V - 1) (fun n => x (j, n))) =
        ∑ j : {i : Fin L // i.val ≠ 0}, l2NormSq (Matrix.mulVec (V - 1) (xSlice j.val)) := by
    refine Finset.sum_bij (fun j hj => (⟨j, fun h => (Finset.mem_erase.1 hj).1 (Fin.ext h)⟩ :
        {i : Fin L // i.val ≠ 0}))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun j _ => ⟨j.val, Finset.mem_erase.2 ⟨fun h => j.property (by rw [h]), Finset.mem_univ _⟩, rfl⟩)
      (fun _ _ => rfl)
  rw [hbij]
  have hj_bound : ∀ j : {i : Fin L // i.val ≠ 0},
      l2NormSq (Matrix.mulVec (V - 1) (xSlice j.val)) ≤
        8 * l2NormSq (xSlice j.val - ((Real.sqrt (geomWeight p j.val.val) : ℝ) : ℂ) •
          Matrix.mulVec V.conjTranspose (xSlice r0)) +
        2 * geomWeight p j.val.val * l2NormSq (Matrix.mulVec (V - 1) (xSlice r0)) := fun j => by
    let d_j := xSlice j.val - ((Real.sqrt (geomWeight p j.val.val) : ℝ) : ℂ) •
      Matrix.mulVec V.conjTranspose (xSlice r0)
    have hcomm : Matrix.mulVec (V - 1) (Matrix.mulVec V.conjTranspose (xSlice r0)) =
        Matrix.mulVec V.conjTranspose (Matrix.mulVec (V - 1) (xSlice r0)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.mul_sub,
        hVW.1.1, hVW.1.2.1, Matrix.one_mul, Matrix.mul_one]
    have hsplit_v : Matrix.mulVec (V - 1) (xSlice j.val) =
        Matrix.mulVec (V - 1) d_j +
          ((Real.sqrt (geomWeight p j.val.val) : ℝ) : ℂ) •
            Matrix.mulVec V.conjTranspose (Matrix.mulVec (V - 1) (xSlice r0)) := by
      have hx_eq : xSlice j.val = d_j + ((Real.sqrt (geomWeight p j.val.val) : ℝ) : ℂ) •
          Matrix.mulVec V.conjTranspose (xSlice r0) := by dsimp only [d_j]; abel
      rw [hx_eq, Matrix.mulVec_add, Matrix.mulVec_smul, hcomm]
    have hle2 : l2NormSq (Matrix.mulVec (V - 1) (xSlice j.val)) ≤
        2 * l2NormSq (Matrix.mulVec (V - 1) d_j) +
        2 * l2NormSq (((Real.sqrt (geomWeight p j.val.val) : ℝ) : ℂ) •
          Matrix.mulVec V.conjTranspose (Matrix.mulVec (V - 1) (xSlice r0))) := by
      rw [hsplit_v]
      unfold l2NormSq
      calc
        ∑ n : ZMod M, ‖(Matrix.mulVec (V - 1) d_j + _ ) n‖ ^ 2 ≤
            ∑ n : ZMod M, (2 * ‖Matrix.mulVec (V - 1) d_j n‖ ^ 2 +
              2 * ‖(((Real.sqrt (geomWeight p j.val.val) : ℝ) : ℂ) •
                Matrix.mulVec V.conjTranspose (Matrix.mulVec (V - 1) (xSlice r0))) n‖ ^ 2) :=
          Finset.sum_le_sum fun n _ => norm_add_sq_le_two_b23 _ _
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hterm1 : l2NormSq (Matrix.mulVec (V - 1) d_j) ≤ 4 * l2NormSq d_j :=
      unitary_sub_one_le_four_b23 V hVW.1.2.2 d_j
    have hterm2 : l2NormSq (((Real.sqrt (geomWeight p j.val.val) : ℝ) : ℂ) •
          Matrix.mulVec V.conjTranspose (Matrix.mulVec (V - 1) (xSlice r0))) =
        geomWeight p j.val.val * l2NormSq (Matrix.mulVec (V - 1) (xSlice r0)) := by
      unfold l2NormSq
      have hpt : ∀ n : ZMod M,
          ‖(((Real.sqrt (geomWeight p j.val.val) : ℝ) : ℂ) •
            Matrix.mulVec V.conjTranspose (Matrix.mulVec (V - 1) (xSlice r0))) n‖ ^ 2 =
          geomWeight p j.val.val * ‖Matrix.mulVec V.conjTranspose (Matrix.mulVec (V - 1) (xSlice r0)) n‖ ^ 2 := fun n => by
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (le_of_lt (hgw_pos j.val.val))]
      simp_rw [hpt, ← Finset.mul_sum]
      congr 1
      exact unitary_l2NormSq_isometry_b23 V.conjTranspose
        (by rw [Matrix.conjTranspose_conjTranspose]; exact hVW.1.1)
        (Matrix.mulVec (V - 1) (xSlice r0))
    linarith
  have hsum_bound :
      l2NormSq (Matrix.mulVec (V - 1) (xSlice r0)) +
        ∑ j : {i : Fin L // i.val ≠ 0}, l2NormSq (Matrix.mulVec (V - 1) (xSlice j.val)) ≤
      8 * (∑ j : {i : Fin L // i.val ≠ 0},
          l2NormSq (xSlice j.val - ((Real.sqrt (geomWeight p j.val.val) : ℝ) : ℂ) •
            Matrix.mulVec V.conjTranspose (xSlice r0))) +
        (1 + 2 * (∑ j : {i : Fin L // i.val ≠ 0}, geomWeight p j.val.val)) *
          l2NormSq (Matrix.mulVec (V - 1) (xSlice r0)) := by
    have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset {i : Fin L // i.val ≠ 0}))
      fun j _ => hj_bound j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum] at h1
    linarith
  have hsum_q : ∑ j : {i : Fin L // i.val ≠ 0}, geomWeight p j.val.val ≤ (p : ℝ) := by
    have hZ : ∑ i : Fin L, geomWeight p i.val = ((p : ℝ) + 1) * (1 - geomWeight p L) :=
      geomNormZ_eq_b23 p L
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r0)] at hZ
    have h0 : geomWeight p r0.val = 1 := by simp [r0, geomWeight]
    have hbij2 : ∑ j : {i : Fin L // i.val ≠ 0}, geomWeight p j.val.val =
        ∑ i ∈ Finset.univ.erase r0, geomWeight p i.val := by
      refine Finset.sum_bij (fun j _ => j.val)
        (fun j _ => Finset.mem_erase.2 ⟨fun h => j.property (by rw [h]), Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun i hi => ⟨⟨i, fun h => (Finset.mem_erase.1 hi).1 (Fin.ext h)⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    have hq_nn : 0 ≤ ((p : ℝ) + 1) * geomWeight p L := mul_nonneg (le_of_lt hp1_pos) (le_of_lt (hgw_pos L))
    linarith
  have hc1 : cop * 8 ≤ 1 / ((p : ℝ) + 1) := by
    dsimp only [cop]; unfold arrowheadPsdConst
    have hqL_le : geomWeight p L ≤ geomWeight p 2 := by
      unfold geomWeight
      exact pow_le_pow_of_le_one (by positivity)
        (le_of_lt (by rw [div_lt_one hp1_pos]; linarith)) hL
    have hq2 : geomWeight p 2 = (p : ℝ) ^ 2 / ((p : ℝ) + 1) ^ 2 := by
      unfold geomWeight; rw [div_pow]
    have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have h4q : 4 * geomWeight p L ≤ (p : ℝ) + 1 := by
      have hcubic : 4 * (p : ℝ) ^ 2 ≤ ((p : ℝ) + 1) ^ 3 := by nlinarith
      have h4q2 : 4 * geomWeight p 2 ≤ (p : ℝ) + 1 := by
        rw [hq2, mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hp1_pos)]
        nlinarith
      linarith
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hp1_pos]
    nlinarith
  have hc2 : cop * (1 + 2 * ∑ j : {i : Fin L // i.val ≠ 0}, geomWeight p j.val.val) ≤
      geomWeight p L / ((p : ℝ) + 1) := by
    dsimp only [cop]; unfold arrowheadPsdConst
    have h1 : 1 + 2 * ∑ j : {i : Fin L // i.val ≠ 0}, geomWeight p j.val.val ≤ 2 * ((p : ℝ) + 1) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt (div_pos (hgw_pos L) (by positivity) :
      0 < geomWeight p L / (2 * ((p : ℝ) + 1) ^ 2)))
    have heq : geomWeight p L / (2 * ((p : ℝ) + 1) ^ 2) * (2 * ((p : ℝ) + 1)) =
        geomWeight p L / ((p : ℝ) + 1) := by field_simp [hp1_ne]
    linarith
  have hnn1 : 0 ≤ ∑ j : {i : Fin L // i.val ≠ 0},
      l2NormSq (xSlice j.val - ((Real.sqrt (geomWeight p j.val.val) : ℝ) : ℂ) •
        Matrix.mulVec V.conjTranspose (xSlice r0)) :=
    Finset.sum_nonneg fun _ _ => l2NormSq_nonneg_b23 _
  have hnn2 : 0 ≤ l2NormSq (Matrix.mulVec (V - 1) (xSlice r0)) := l2NormSq_nonneg_b23 _
  have hstep := mul_le_mul_of_nonneg_left hsum_bound (le_of_lt hcop_pos)
  nlinarith [mul_le_mul_of_nonneg_right hc1 hnn1, mul_le_mul_of_nonneg_right hc2 hnn2]

/-- **§2 (`[KU3]` + `[KS3]`): Universal All-Prime Exact Left & Right Sum-of-Squares Identities,
Left & Right Arrowhead PSD Operator Inequalities, & `1`-Step `L²(π_p)` Contraction Gap.**

For EVERY `p ≥ 2`, `L ≥ 2`, `M ≥ 1` with `gcd(M, 2 p) = 1`, `c : ℤ`, and `φ : ℂ` with `‖φ‖ = 1`:
1. **Exact Left Arrowhead PSD Operator Inequality** (ZERO eigenvalues, ZERO SVD!):
   $$\forall x,\quad \|x\|_2^2 - \|S(\varphi)^\dagger x\|_2^2 \;\ge\;
     \frac{q^L}{2(p + 1)^2}\sum_{j : \mathrm{Fin}\,L} \|(V - I)\, x_j\|_2^2;$$
2. **Exact Right Arrowhead PSD Operator Inequality** (ZERO eigenvalues, ZERO SVD!):
   $$\forall x,\quad \|x\|_2^2 - \|S(\varphi)\, x\|_2^2 \;\ge\;
     \frac{q^L}{2(p + 1)^2}\sum_{j : \mathrm{Fin}\,L} \|(W - I)\, x_j\|_2^2;$$
3. **Unconditional `L²(π_p)` Contraction**: `∀ x, l2NormSq (S(φ) *ᵥ x) ≤ l2NormSq x` and
   `∀ x, l2NormSq (S(φ)ᴴ *ᵥ x) ≤ l2NormSq x`;
4. **Exact `1`-Step `L²(π_p)` Contraction Gap (`[KS3]`)**: whenever
   `∀ v : ZMod M → ℂ, δ_V * l2NormSq v ≤ l2NormSq ((V - 1) *ᵥ v)` (`0 ≤ δ_V`), for EVERY `f`:
   $$\big\|Q_{p, L, M, c}(\varphi)\, f\big\|_{L^2(\pi_p)}^2 \;\le\;
     \left(1 - \frac{q^L}{2(p + 1)^2}\,\delta_V\right)\|f\|_{L^2(\pi_p)}^2!$$ -/
theorem universal_all_prime_left_right_arrowhead_sos_psd_and_one_step_l2pi_gap
    (p L M : ℕ) [NeZero L] [NeZero M] (hp : 2 ≤ p) (hL : 2 ≤ L)
    (hcop : Nat.Coprime M (2 * p)) (c : ℤ) (φ : ℂ) (hφ : ‖φ‖ = 1) :
    let S := symmMarkovSMat p L M c φ
    let V := leftUnitV p M c φ
    let W := rightUnitW p M c φ
    let cop := arrowheadPsdConst p L
    -- (1) Exact Left Arrowhead PSD Operator Inequality
    (∀ x : Fin L × ZMod M → ℂ,
      cop * (∑ j : Fin L, l2NormSq (Matrix.mulVec (V - 1) (fun n => x (j, n)))) ≤
        l2NormSq x - l2NormSq (Matrix.mulVec S.conjTranspose x)) ∧
    -- (2) Exact Right Arrowhead PSD Operator Inequality
    (∀ x : Fin L × ZMod M → ℂ,
      cop * (∑ j : Fin L, l2NormSq (Matrix.mulVec (W - 1) (fun n => x (j, n)))) ≤
        l2NormSq x - l2NormSq (Matrix.mulVec S x)) ∧
    -- (3) Unconditional contraction of both S(φ) and S(φ)ᴴ
    ((∀ x : Fin L × ZMod M → ℂ, l2NormSq (Matrix.mulVec S x) ≤ l2NormSq x) ∧
     (∀ x : Fin L × ZMod M → ℂ, l2NormSq (Matrix.mulVec S.conjTranspose x) ≤ l2NormSq x)) ∧
    -- (4) Exact 1-step L²(π_p) contraction gap ([KS3])
    (∀ δV : ℝ, 0 ≤ δV →
      (∀ v : ZMod M → ℂ, δV * l2NormSq v ≤ l2NormSq (Matrix.mulVec (V - 1) v)) →
      ∀ f : Fin L × ZMod M → ℂ,
        l2PiNormSq p L M (Matrix.mulVec (markovOpQMat p L M c φ) f) ≤
          (1 - cop * δV) * l2PiNormSq p L M f) := by
  dsimp only
  have hVW := leftUnitV_rightUnitW_unitary_b23 hcop c hφ
  have hgw_pos : ∀ t : ℕ, 0 < geomWeight p t := fun t => geomWeight_pos_b23 (by omega) t
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hp1_ne : (p : ℝ) + 1 ≠ 0 := ne_of_gt hp1_pos
  let V := leftUnitV p M c φ
  let W := rightUnitW p M c φ
  let cop := arrowheadPsdConst p L
  have hcop_pos : 0 < cop := by
    dsimp only [cop]; unfold arrowheadPsdConst; exact div_pos (hgw_pos L) (by positivity)
  have hU_sub_le4 := @unitary_sub_one_le_four_b23 M _
  -- (1) Left Arrowhead PSD Operator Inequality from Left SOS in 10 lines!
  have hPSD_L : ∀ x : Fin L × ZMod M → ℂ,
      cop * (∑ j : Fin L, l2NormSq (Matrix.mulVec (V - 1) (fun n => x (j, n)))) ≤
        l2NormSq x - l2NormSq (Matrix.mulVec (symmMarkovSMat p L M c φ).conjTranspose x) :=
    fun x => left_arrowhead_psd_b23 hp hL hcop c hφ x
  -- (2) Right Arrowhead PSD Operator Inequality from Right SOS in 15 lines via weighted 3-term CS!
  have hPSD_R : ∀ x : Fin L × ZMod M → ℂ,
      cop * (∑ j : Fin L, l2NormSq (Matrix.mulVec (W - 1) (fun n => x (j, n)))) ≤
        l2NormSq x - l2NormSq (Matrix.mulVec (symmMarkovSMat p L M c φ) x) := by
    intro x
    rw [right_sos_identity_b23 (by omega) hL hcop c hφ x]
    let q : ℝ := geomWeight p 1
    let r : ℝ := 1 / ((p : ℝ) + 1)
    let t : ℝ := geomWeight p (L - 1)
    let s : ℝ := 1 - t
    have hr_pos : 0 < r := by dsimp only [r]; positivity
    have hq_pos : 0 < q := hgw_pos 1
    have ht_pos : 0 < t := hgw_pos (L - 1)
    have ht_le_q : t ≤ q := by
      dsimp only [t, q]; unfold geomWeight
      exact pow_le_pow_of_le_one (by positivity)
        (le_of_lt (by rw [div_lt_one hp1_pos]; linarith)) (by omega)
    have hs_pos : 0 < s := sub_pos.2 (geomWeight_lt_one_b23 (by omega) (by omega))
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    have hq_add_r : q + r = 1 := by
      dsimp only [q, r]; unfold geomWeight; rw [pow_one]; field_simp [hp1_ne]
    have hqL_eq : geomWeight p L = q * t := by
      dsimp only [q, t]; rw [geomWeight_add_b23]; congr 1; omega
    have hcop_eq : cop = q * t * r ^ 2 / 2 := by
      dsimp only [cop, r]; unfold arrowheadPsdConst; rw [hqL_eq]; field_simp [hp1_ne]
    let xSlice : Fin L → (ZMod M → ℂ) := fun j n => x (j, n)
    let yk : Fin (L - 1) → (ZMod M → ℂ) := fun k =>
      Matrix.mulVec W (xSlice ⟨k.val, by have := k.isLt; omega⟩)
    let α : Fin (L - 1) → ℝ := fun k => Real.sqrt (geomWeight p k.val / ((p : ℝ) + 1))
    let u : ZMod M → ℂ := ∑ k : Fin (L - 1), (α k : ℂ) • yk k
    let kLast : Fin L := ⟨L - 1, by omega⟩
    let Aw : Matrix (ZMod M) (ZMod M) ℂ :=
      (Real.sqrt t : ℂ) • ((q : ℂ) • (1 : Matrix (ZMod M) (ZMod M) ℂ) + (r : ℂ) • W)
    let zk : Fin (L - 1) → (ZMod M → ℂ) := fun k => yk k - ((α k / s : ℝ) : ℂ) • u
    let wRes : ZMod M → ℂ :=
      u - ((s / (t * Real.sqrt r) : ℝ) : ℂ) • Matrix.mulVec Aw (xSlice kLast)
    -- Choose explicit positive weights w1, w2, w3 with w1 + w2 + w3 ≤ 1!
    let w1 : ℝ := 2 * q * t * r
    let w2 : ℝ := 2 * q * r
    let w3 : ℝ := s / (2 - t * r)
    have hden_pos : 0 < 2 - t * r := by
      have ht1 : t < 1 := geomWeight_lt_one_b23 (by omega) (by omega)
      have hp0 : (0 : ℝ) < (p : ℝ) := by positivity
      have hr1 : r < 1 := by dsimp only [r]; rw [div_lt_one hp1_pos]; linarith
      nlinarith
    have hw1_pos : 0 < w1 := by positivity
    have hw2_pos : 0 < w2 := by positivity
    have hw3_pos : 0 < w3 := div_pos hs_pos hden_pos
    -- Key polynomial inequality w1 + w2 + w3 ≤ 1 for ALL p ≥ 2, L ≥ 2!
    have hw_sum_le : w1 + w2 + w3 ≤ 1 := by
      dsimp only [w1, w2, w3, s]
      rw [← sub_nonneg]
      have hrew : 1 - (2 * q * t * r + 2 * q * r + (1 - t) / (2 - t * r)) =
          ((1 - 2 * q * r * (1 + t)) * (2 - t * r) - (1 - t)) / (2 - t * r) := by
        field_simp [ne_of_gt hden_pos]; ring
      rw [hrew]
      refine div_nonneg ?_ (le_of_lt hden_pos)
      have hr_le : r ≤ 1 / 3 := by
        dsimp only [r]
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        rw [div_le_div_iff₀ hp1_pos (by norm_num : (0 : ℝ) < 3)]; linarith
      have hq_eq : q = 1 - r := by linarith
      have hpoly : (1 - 2 * q * r * (1 + t)) * (2 - t * r) - (1 - t) =
          (1 - 2 * r) ^ 2 + t * (1 - 5 * r + 4 * r ^ 2) + 2 * r ^ 2 * (1 - r) * t * (1 + t) := by
        rw [hq_eq]; ring
      rw [hpoly]
      have hterm3_nn : 0 ≤ 2 * r ^ 2 * (1 - r) * t * (1 + t) := by
        have : 0 ≤ 1 - r := by linarith
        positivity
      by_cases hp3 : 3 ≤ p
      · have hr4 : r ≤ 1 / 4 := by
          dsimp only [r]
          have hp3r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
          rw [div_le_div_iff₀ hp1_pos (by norm_num : (0 : ℝ) < 4)]; linarith
        have hmid_nn : 0 ≤ 1 - 5 * r + 4 * r ^ 2 := by
          have : 1 - 5 * r + 4 * r ^ 2 = (1 - r) * (1 - 4 * r) := by ring
          rw [this]; exact mul_nonneg (by linarith) (by linarith)
        nlinarith [sq_nonneg (1 - 2 * r), mul_nonneg (le_of_lt ht_pos) hmid_nn]
      · have hp2_eq : p = 2 := by omega
        have hr_val : r = 1 / 3 := by dsimp only [r]; rw [hp2_eq]; norm_num
        rw [hr_val]
        nlinarith [sq_nonneg (2 * t - 1 / 2)]
    -- Decompose (W - 1) yk k = (W - 1) zk k + (α k / s) (W - 1) wRes + (α k / (t √r)) (W - 1) (Aw x_{L-1})!
    have hAw_comm_norm :
        l2NormSq (Matrix.mulVec (W - 1) (Matrix.mulVec Aw (xSlice kLast))) ≤
          t * l2NormSq (Matrix.mulVec (W - 1) (xSlice kLast)) := by
      have hcomm : Matrix.mulVec (W - 1) (Matrix.mulVec Aw (xSlice kLast)) =
          (Real.sqrt t : ℂ) • (Matrix.mulVec ((q : ℂ) • (1 : Matrix (ZMod M) (ZMod M) ℂ) + (r : ℂ) • W)
            (Matrix.mulVec (W - 1) (xSlice kLast))) := by
        dsimp only [Aw]
        rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        congr 1; congr 1
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          Matrix.one_mul, Matrix.sub_mul, Matrix.mul_sub, smul_sub]
        abel
      rw [hcomm]
      have hscale : ∀ v : ZMod M → ℂ, l2NormSq ((Real.sqrt t : ℂ) • v) = t * l2NormSq v := fun v => by
        unfold l2NormSq
        have hpt : ∀ n : ZMod M, ‖((Real.sqrt t : ℂ) • v) n‖ ^ 2 = t * ‖v n‖ ^ 2 := fun n => by
          simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (le_of_lt ht_pos)]
        simp_rw [hpt, ← Finset.mul_sum]
      rw [hscale]
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt ht_pos)
      -- Convexity: ‖(q I + r W) v‖₂² ≤ (q + r) (q ‖v‖₂² + r ‖W v‖₂²) = ‖v‖₂²!
      let v := Matrix.mulVec (W - 1) (xSlice kLast)
      have hpt : ∀ n : ZMod M,
          ‖Matrix.mulVec ((q : ℂ) • (1 : Matrix (ZMod M) (ZMod M) ℂ) + (r : ℂ) • W) v n‖ ^ 2 ≤
            q * ‖v n‖ ^ 2 + r * ‖Matrix.mulVec W v n‖ ^ 2 := fun n => by
        have h1 : Matrix.mulVec ((q : ℂ) • (1 : Matrix (ZMod M) (ZMod M) ℂ) + (r : ℂ) • W) v n =
            (q : ℂ) * v n + (r : ℂ) * Matrix.mulVec W v n := by
          simp [Matrix.add_mulVec, Matrix.smul_mulVec]
        rw [h1]
        have htri : ‖(q : ℂ) * v n + (r : ℂ) * Matrix.mulVec W v n‖ ≤ q * ‖v n‖ + r * ‖Matrix.mulVec W v n‖ := by
          calc
            ‖(q : ℂ) * v n + (r : ℂ) * Matrix.mulVec W v n‖ ≤
                ‖(q : ℂ) * v n‖ + ‖(r : ℂ) * Matrix.mulVec W v n‖ := norm_add_le _ _
            _ = q * ‖v n‖ + r * ‖Matrix.mulVec W v n‖ := by
                simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hq_pos),
                  Real.norm_of_nonneg (le_of_lt hr_pos)]
        have hsq : ‖(q : ℂ) * v n + (r : ℂ) * Matrix.mulVec W v n‖ ^ 2 ≤
            (q * ‖v n‖ + r * ‖Matrix.mulVec W v n‖) ^ 2 := by
          have hnn1 : 0 ≤ ‖(q : ℂ) * v n + (r : ℂ) * Matrix.mulVec W v n‖ := norm_nonneg _
          have hnn2 : 0 ≤ q * ‖v n‖ + r * ‖Matrix.mulVec W v n‖ := by positivity
          exact sq_le_sq' (by linarith) htri
        have hconv : (q * ‖v n‖ + r * ‖Matrix.mulVec W v n‖) ^ 2 ≤
            q * ‖v n‖ ^ 2 + r * ‖Matrix.mulVec W v n‖ ^ 2 := by
          have : q * ‖v n‖ ^ 2 + r * ‖Matrix.mulVec W v n‖ ^ 2 - (q * ‖v n‖ + r * ‖Matrix.mulVec W v n‖) ^ 2 =
              q * r * (‖v n‖ - ‖Matrix.mulVec W v n‖) ^ 2 := by
            have : q = 1 - r := by linarith
            rw [this]; ring
          have hnn : 0 ≤ q * r * (‖v n‖ - ‖Matrix.mulVec W v n‖) ^ 2 := by positivity
          linarith
        exact le_trans hsq hconv
      calc
        l2NormSq (Matrix.mulVec ((q : ℂ) • (1 : Matrix (ZMod M) (ZMod M) ℂ) + (r : ℂ) • W) v) ≤
            ∑ n : ZMod M, (q * ‖v n‖ ^ 2 + r * ‖Matrix.mulVec W v n‖ ^ 2) :=
          Finset.sum_le_sum fun n _ => hpt n
        _ = q * l2NormSq v + r * l2NormSq (Matrix.mulVec W v) := by
          unfold l2NormSq; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = l2NormSq v := by rw [hVW.2.2.2 v]; linear_combination l2NormSq v * hq_add_r
    -- Bound each k < L - 1 term using 3-term weighted CS with (w1, w2, w3)!
    have hk_bound : ∀ k : Fin (L - 1),
        l2NormSq (Matrix.mulVec (W - 1) (xSlice ⟨k.val, by have := k.isLt; omega⟩)) ≤
          (4 / w1) * l2NormSq (zk k) +
          ((α k) ^ 2 / s ^ 2) * (4 / w2) * l2NormSq wRes +
          ((α k) ^ 2 / (t * r)) * (1 / w3) * l2NormSq (Matrix.mulVec (W - 1) (xSlice kLast)) := by
      intro k
      have hW_eq : l2NormSq (Matrix.mulVec (W - 1) (xSlice ⟨k.val, by have := k.isLt; omega⟩)) =
          l2NormSq (Matrix.mulVec (W - 1) (yk k)) := by
        have hcomm : Matrix.mulVec (W - 1) (yk k) =
            Matrix.mulVec W (Matrix.mulVec (W - 1) (xSlice ⟨k.val, by have := k.isLt; omega⟩)) := by
          dsimp only [yk]
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.mul_sub,
            Matrix.one_mul, Matrix.mul_one]
        rw [hcomm]; exact (hVW.2.2.2 (Matrix.mulVec (W - 1) (xSlice ⟨k.val, by have := k.isLt; omega⟩))).symm
      rw [hW_eq]
      have hyk_split : yk k =
          zk k + ((α k / s : ℝ) : ℂ) • wRes +
            ((α k / (t * Real.sqrt r) : ℝ) : ℂ) • Matrix.mulVec Aw (xSlice kLast) := by
        ext n
        dsimp only [zk, wRes]
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have hcan : ((α k / s : ℝ) : ℂ) * ((s / (t * Real.sqrt r) : ℝ) : ℂ) =
            ((α k / (t * Real.sqrt r) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul]
          have : (α k / s) * (s / (t * Real.sqrt r)) = α k / (t * Real.sqrt r) := by field_simp [hs_ne]
          exact_mod_cast this
        linear_combination hcan * Matrix.mulVec Aw (xSlice kLast) n
      have hvec_split : Matrix.mulVec (W - 1) (yk k) =
          Matrix.mulVec (W - 1) (zk k) +
          ((α k / s : ℝ) : ℂ) • Matrix.mulVec (W - 1) wRes +
          ((α k / (t * Real.sqrt r) : ℝ) : ℂ) • Matrix.mulVec (W - 1) (Matrix.mulVec Aw (xSlice kLast)) := by
        rw [hyk_split, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      rw [hvec_split]
      have hsum_cs :
          l2NormSq (Matrix.mulVec (W - 1) (zk k) +
              ((α k / s : ℝ) : ℂ) • Matrix.mulVec (W - 1) wRes +
              ((α k / (t * Real.sqrt r) : ℝ) : ℂ) • Matrix.mulVec (W - 1) (Matrix.mulVec Aw (xSlice kLast))) ≤
            (1 / w1) * l2NormSq (Matrix.mulVec (W - 1) (zk k)) +
            (1 / w2) * l2NormSq (((α k / s : ℝ) : ℂ) • Matrix.mulVec (W - 1) wRes) +
            (1 / w3) * l2NormSq (((α k / (t * Real.sqrt r) : ℝ) : ℂ) •
              Matrix.mulVec (W - 1) (Matrix.mulVec Aw (xSlice kLast))) := by
        have hpt : ∀ n : ZMod M,
            ‖Matrix.mulVec (W - 1) (zk k) n +
                (((α k / s : ℝ) : ℂ) • Matrix.mulVec (W - 1) wRes) n +
                (((α k / (t * Real.sqrt r) : ℝ) : ℂ) •
                  Matrix.mulVec (W - 1) (Matrix.mulVec Aw (xSlice kLast))) n‖ ^ 2 ≤
              (1 / w1) * ‖Matrix.mulVec (W - 1) (zk k) n‖ ^ 2 +
              (1 / w2) * ‖(((α k / s : ℝ) : ℂ) • Matrix.mulVec (W - 1) wRes) n‖ ^ 2 +
              (1 / w3) * ‖(((α k / (t * Real.sqrt r) : ℝ) : ℂ) •
                Matrix.mulVec (W - 1) (Matrix.mulVec Aw (xSlice kLast))) n‖ ^ 2 := fun n => by
          have h1 := norm_add_three_weighted_sq_b23
            (Matrix.mulVec (W - 1) (zk k) n)
            ((((α k / s : ℝ) : ℂ) • Matrix.mulVec (W - 1) wRes) n)
            ((((α k / (t * Real.sqrt r) : ℝ) : ℂ) •
              Matrix.mulVec (W - 1) (Matrix.mulVec Aw (xSlice kLast))) n)
            hw1_pos hw2_pos hw3_pos
          have hnn_sum : 0 ≤ ‖Matrix.mulVec (W - 1) (zk k) n‖ ^ 2 / w1 +
              ‖(((α k / s : ℝ) : ℂ) • Matrix.mulVec (W - 1) wRes) n‖ ^ 2 / w2 +
              ‖(((α k / (t * Real.sqrt r) : ℝ) : ℂ) •
                Matrix.mulVec (W - 1) (Matrix.mulVec Aw (xSlice kLast))) n‖ ^ 2 / w3 := by positivity
          have h2 := mul_le_mul_of_nonneg_right hw_sum_le hnn_sum
          have hdiv_rew : (1 / w1) * ‖Matrix.mulVec (W - 1) (zk k) n‖ ^ 2 +
              (1 / w2) * ‖(((α k / s : ℝ) : ℂ) • Matrix.mulVec (W - 1) wRes) n‖ ^ 2 +
              (1 / w3) * ‖(((α k / (t * Real.sqrt r) : ℝ) : ℂ) •
                Matrix.mulVec (W - 1) (Matrix.mulVec Aw (xSlice kLast))) n‖ ^ 2 =
            ‖Matrix.mulVec (W - 1) (zk k) n‖ ^ 2 / w1 +
              ‖(((α k / s : ℝ) : ℂ) • Matrix.mulVec (W - 1) wRes) n‖ ^ 2 / w2 +
              ‖(((α k / (t * Real.sqrt r) : ℝ) : ℂ) •
                Matrix.mulVec (W - 1) (Matrix.mulVec Aw (xSlice kLast))) n‖ ^ 2 / w3 := by ring
          nlinarith [h1, h2, hdiv_rew]
        unfold l2NormSq
        simp only [Pi.add_apply]
        calc
          ∑ n : ZMod M, _ ≤ ∑ n : ZMod M, _ := Finset.sum_le_sum fun n _ => hpt n
          _ = _ := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hb1 : l2NormSq (Matrix.mulVec (W - 1) (zk k)) ≤ 4 * l2NormSq (zk k) :=
        hU_sub_le4 W hVW.2.2.2 (zk k)
      have hb2 : l2NormSq (((α k / s : ℝ) : ℂ) • Matrix.mulVec (W - 1) wRes) ≤
          ((α k) ^ 2 / s ^ 2) * (4 * l2NormSq wRes) := by
        have hsc : l2NormSq (((α k / s : ℝ) : ℂ) • Matrix.mulVec (W - 1) wRes) =
            ((α k) ^ 2 / s ^ 2) * l2NormSq (Matrix.mulVec (W - 1) wRes) := by
          unfold l2NormSq
          have hpt : ∀ n : ZMod M, ‖(((α k / s : ℝ) : ℂ) • Matrix.mulVec (W - 1) wRes) n‖ ^ 2 =
              ((α k) ^ 2 / s ^ 2) * ‖Matrix.mulVec (W - 1) wRes n‖ ^ 2 := fun n => by
            simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real,
              Real.norm_eq_abs, sq_abs, div_pow]
          simp_rw [hpt, ← Finset.mul_sum]
        rw [hsc]
        exact mul_le_mul_of_nonneg_left (hU_sub_le4 W hVW.2.2.2 wRes) (by positivity)
      have hb3 : l2NormSq (((α k / (t * Real.sqrt r) : ℝ) : ℂ) •
            Matrix.mulVec (W - 1) (Matrix.mulVec Aw (xSlice kLast))) ≤
          ((α k) ^ 2 / (t * r)) * l2NormSq (Matrix.mulVec (W - 1) (xSlice kLast)) := by
        have hsc : l2NormSq (((α k / (t * Real.sqrt r) : ℝ) : ℂ) •
              Matrix.mulVec (W - 1) (Matrix.mulVec Aw (xSlice kLast))) =
            ((α k) ^ 2 / (t ^ 2 * r)) * l2NormSq (Matrix.mulVec (W - 1) (Matrix.mulVec Aw (xSlice kLast))) := by
          unfold l2NormSq
          have hpt : ∀ n : ZMod M,
              ‖(((α k / (t * Real.sqrt r) : ℝ) : ℂ) •
                Matrix.mulVec (W - 1) (Matrix.mulVec Aw (xSlice kLast))) n‖ ^ 2 =
              ((α k) ^ 2 / (t ^ 2 * r)) *
                ‖Matrix.mulVec (W - 1) (Matrix.mulVec Aw (xSlice kLast)) n‖ ^ 2 := fun n => by
            simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real,
              Real.norm_eq_abs, sq_abs, div_pow, mul_pow, Real.sq_sqrt (le_of_lt hr_pos)]
          simp_rw [hpt, ← Finset.mul_sum]
        rw [hsc]
        have h1 := mul_le_mul_of_nonneg_left hAw_comm_norm (by positivity : 0 ≤ (α k) ^ 2 / (t ^ 2 * r))
        have hcan : ((α k) ^ 2 / (t ^ 2 * r)) * t = (α k) ^ 2 / (t * r) := by
          field_simp [ne_of_gt ht_pos, ne_of_gt hr_pos]
        rwa [← mul_assoc, hcan] at h1
      have h1' := mul_le_mul_of_nonneg_left hb1 (le_of_lt (one_div_pos.2 hw1_pos))
      have h2' := mul_le_mul_of_nonneg_left hb2 (le_of_lt (one_div_pos.2 hw2_pos))
      have h3' := mul_le_mul_of_nonneg_left hb3 (le_of_lt (one_div_pos.2 hw3_pos))
      have hr1 : (1 / w1) * (4 * l2NormSq (zk k)) = (4 / w1) * l2NormSq (zk k) := by ring
      have hr2 : (1 / w2) * (((α k) ^ 2 / s ^ 2) * (4 * l2NormSq wRes)) =
          ((α k) ^ 2 / s ^ 2) * (4 / w2) * l2NormSq wRes := by ring
      have hr3 : (1 / w3) * (((α k) ^ 2 / (t * r)) * l2NormSq (Matrix.mulVec (W - 1) (xSlice kLast))) =
          ((α k) ^ 2 / (t * r)) * (1 / w3) * l2NormSq (Matrix.mulVec (W - 1) (xSlice kLast)) := by ring
      linarith
    -- Sum over all j : Fin L = kLast + Fin (L - 1)!
    have hα_sq_sum : ∑ k : Fin (L - 1), (α k) ^ 2 = s := by
      have hterm : ∀ k : Fin (L - 1), (α k) ^ 2 = geomWeight p k.val / ((p : ℝ) + 1) := fun k =>
        Real.sq_sqrt (div_nonneg (le_of_lt (hgw_pos k.val)) (le_of_lt hp1_pos))
      simp_rw [hterm, div_eq_mul_inv, ← Finset.sum_mul]
      have hZ : ∑ k : Fin (L - 1), geomWeight p k.val = ((p : ℝ) + 1) * (1 - geomWeight p (L - 1)) :=
        geomNormZ_eq_b23 p (L - 1)
      rw [hZ]; dsimp only [s, t]; field_simp [hp1_ne]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kLast)]
    have hbij :
        ∑ j ∈ Finset.univ.erase kLast, l2NormSq (Matrix.mulVec (W - 1) (fun n => x (j, n))) =
          ∑ k : Fin (L - 1), l2NormSq (Matrix.mulVec (W - 1) (xSlice ⟨k.val, by have := k.isLt; omega⟩)) := by
      refine Finset.sum_bij
        (fun j hj => (⟨j.val, by
          have hjlt := j.isLt
          have hjne : j.val ≠ L - 1 := fun h => (Finset.mem_erase.1 hj).1 (Fin.ext h)
          omega⟩ : Fin (L - 1)))
        (fun _ _ => Finset.mem_univ _)
        (fun j1 _ j2 _ h => Fin.ext (congrArg (Fin.val : Fin (L - 1) → ℕ) h))
        (fun k _ => ⟨⟨k.val, by have := k.isLt; omega⟩,
          Finset.mem_erase.2 ⟨fun h => by
            have hval := congrArg Fin.val h; dsimp only [kLast] at hval
            have := k.isLt; omega, Finset.mem_univ _⟩,
          Fin.ext rfl⟩)
        (fun j _ => rfl)
    rw [hbij]
    have hsum_all :
        l2NormSq (Matrix.mulVec (W - 1) (xSlice kLast)) +
          ∑ k : Fin (L - 1), l2NormSq (Matrix.mulVec (W - 1) (xSlice ⟨k.val, by have := k.isLt; omega⟩)) ≤
        (4 / w1) * (∑ k : Fin (L - 1), l2NormSq (zk k)) +
        (4 / (s * w2)) * l2NormSq wRes +
        (1 + s / (t * r * w3)) * l2NormSq (Matrix.mulVec (W - 1) (xSlice kLast)) := by
      have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (L - 1)))) fun k _ => hk_bound k
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul] at h1
      have hs1 : ∑ k : Fin (L - 1), (α k) ^ 2 / s ^ 2 = 1 / s := by
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hα_sq_sum]; field_simp [hs_ne]
      have hs2 : ∑ k : Fin (L - 1), (α k) ^ 2 / (t * r) = s / (t * r) := by
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hα_sq_sum]
      rw [hs1, hs2] at h1
      have heq2 : (1 / s) * (4 / w2) = 4 / (s * w2) := by rw [div_mul_div_comm, one_mul]
      have heq3 : (s / (t * r)) * (1 / w3) = s / (t * r * w3) := by rw [div_mul_div_comm, mul_one]
      rw [heq2, heq3] at h1
      linarith
    -- Check the 3 exact equalities cop * coeff == exact Right SOS coefficient!!
    have hm1 : cop * (4 / w1) = r := by
      rw [hcop_eq]; dsimp only [w1]
      field_simp [ne_of_gt hq_pos, ne_of_gt ht_pos, ne_of_gt hr_pos]; ring
    have hm2 : cop * (4 / (s * w2)) = t / (s * ((p : ℝ) + 1)) := by
      rw [hcop_eq]; dsimp only [w2, r]
      field_simp [hs_ne, ne_of_gt hq_pos, hp1_ne]; ring
    have hm3 : cop * (1 + s / (t * r * w3)) = q * r := by
      rw [hcop_eq]; dsimp only [w3]
      field_simp [hs_ne, ne_of_gt ht_pos, ne_of_gt hr_pos, ne_of_gt hden_pos]
      ring
    have hstep := mul_le_mul_of_nonneg_left hsum_all (le_of_lt hcop_pos)
    have hr_def : r = 1 / ((p : ℝ) + 1) := rfl
    have hqr_def : q * r = q / ((p : ℝ) + 1) := by dsimp only [r]; ring
    have hmul_rhs : cop * ((4 / w1) * (∑ k : Fin (L - 1), l2NormSq (zk k)) +
          (4 / (s * w2)) * l2NormSq wRes +
          (1 + s / (t * r * w3)) * l2NormSq (Matrix.mulVec (W - 1) (xSlice kLast))) =
        (1 / ((p : ℝ) + 1)) * (∑ k : Fin (L - 1), l2NormSq (zk k)) +
        (t / (s * ((p : ℝ) + 1))) * l2NormSq wRes +
        (q / ((p : ℝ) + 1)) * l2NormSq (Matrix.mulVec (W - 1) (xSlice kLast)) := by
      calc
        _ = (cop * (4 / w1)) * (∑ k : Fin (L - 1), l2NormSq (zk k)) +
            (cop * (4 / (s * w2))) * l2NormSq wRes +
            (cop * (1 + s / (t * r * w3))) * l2NormSq (Matrix.mulVec (W - 1) (xSlice kLast)) := by ring
        _ = _ := by rw [hm1, hm2, hm3, hr_def, hqr_def]
    exact le_trans hstep (le_of_eq hmul_rhs)
  -- (3) Unconditional contractions from PSD inequalities!
  have hS_con : ∀ x : Fin L × ZMod M → ℂ, l2NormSq (Matrix.mulVec (symmMarkovSMat p L M c φ) x) ≤ l2NormSq x := by
    intro x
    have h1 := hPSD_R x
    have hnn : 0 ≤ cop * ∑ j : Fin L, l2NormSq (Matrix.mulVec (W - 1) (fun n => x (j, n))) :=
      mul_nonneg (le_of_lt hcop_pos) (Finset.sum_nonneg fun _ _ => l2NormSq_nonneg_b23 _)
    linarith
  have hSh_con : ∀ x : Fin L × ZMod M → ℂ,
      l2NormSq (Matrix.mulVec (symmMarkovSMat p L M c φ).conjTranspose x) ≤ l2NormSq x := by
    intro x
    have h1 := hPSD_L x
    have hnn : 0 ≤ cop * ∑ j : Fin L, l2NormSq (Matrix.mulVec (V - 1) (fun n => x (j, n))) :=
      mul_nonneg (le_of_lt hcop_pos) (Finset.sum_nonneg fun _ _ => l2NormSq_nonneg_b23 _)
    linarith
  refine ⟨hPSD_L, hPSD_R, ⟨hS_con, hSh_con⟩, fun δV hδV_nn hδV f => ?_⟩
  -- (4) Exact 1-step L²(π_p) contraction gap ([KS3]) via l2NormSq_le_of_conjTranspose_le_b23!
  have hadj : ∀ x : Fin L × ZMod M → ℂ,
      l2NormSq (Matrix.mulVec (symmMarkovSMat p L M c φ).conjTranspose x) ≤ (1 - cop * δV) * l2NormSq x := by
    intro x
    have h1 := hPSD_L x
    have hsum_δ : δV * l2NormSq x ≤ ∑ j : Fin L, l2NormSq (Matrix.mulVec (V - 1) (fun n => x (j, n))) := by
      have hsplit : l2NormSq x = ∑ j : Fin L, l2NormSq (fun n => x (j, n)) := by
        unfold l2NormSq; rw [Fintype.sum_prod_type]
      rw [hsplit, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => hδV (fun n => x (j, n))
    have h2 := mul_le_mul_of_nonneg_left hsum_δ (le_of_lt hcop_pos)
    linarith
  have hC_nn : 0 ≤ 1 - cop * δV := by
    by_cases h0 : (1 - cop * δV) < 0
    · -- Test on e_{0, 0} to get contradiction (0 ≤ l2NormSq ≤ (1 - cop*δV)*1 < 0)!
      let e0 : Fin L × ZMod M → ℂ := fun x => if x = ((0 : Fin L), (0 : ZMod M)) then 1 else 0
      have he0_norm : l2NormSq e0 = 1 := by
        unfold l2NormSq
        rw [Finset.sum_eq_single ((0 : Fin L), (0 : ZMod M))]
        · simp [e0]
        · intro x _ hx; simp [e0, hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h1 := hadj e0
      rw [he0_norm, mul_one] at h1
      linarith [l2NormSq_nonneg_b23 (Matrix.mulVec (symmMarkovSMat p L M c φ).conjTranspose e0)]
    · linarith
  have hp1_le : 1 ≤ p := by omega
  have hL1_le : 1 ≤ L := by omega
  have hQ1 : l2PiNormSq p L M (Matrix.mulVec (markovOpQMat p L M c φ) f) =
      l2NormSq (Matrix.mulVec (symmMarkovSMat p L M c φ)
        (fun x => ((sqrtPiVec p L x.1 : ℝ) : ℂ) * f x)) := by
    have h := l2PiNormSq_pow_eq_symm_b23 (p := p) (L := L) (M := M) hp1_le hL1_le c φ 1 f
    rw [pow_one, pow_one] at h
    exact h
  have hf_eq : l2NormSq (fun x => ((sqrtPiVec p L x.1 : ℝ) : ℂ) * f x) = l2PiNormSq p L M f := by
    unfold l2NormSq l2PiNormSq
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [norm_mul, mul_pow, Complex.norm_real]
    unfold sqrtPiVec
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (le_of_lt (piFiber_pos_b23 hp1_le hL1_le x.1))]
  rw [hQ1, ← hf_eq]
  exact l2NormSq_le_of_conjTranspose_le_b23 (symmMarkovSMat p L M c φ) hC_nn hadj
    (fun x => ((sqrtPiVec p L x.1 : ℝ) : ℂ) * f x)

/-! ## §3. Universal All-Prime `k = 2` Quantitative `L²(π_p)` Poincaré Theorem (`3D_{ξ = 0, η ≠ 0}`, `2×` Sharper Than `[KU3]`) -/

/-- Helper: exact `p`-independent additive commutator `V(φ₀) * W(φ₁)ᴴ = (φ₀ * star φ₁) • T_{2⁻¹ c}`! -/
private theorem leftV_mul_rightW_conj_eq_shift_b23 {p M : ℕ} [NeZero M]
    (hcop : Nat.Coprime M (2 * p)) (c : ℤ) (φ₀ φ₁ : ℂ) :
    leftUnitV p M c φ₀ * (rightUnitW p M c φ₁).conjTranspose =
      (φ₀ * star φ₁) • shiftPermMat M ((2 : ZMod M)⁻¹ * (c : ZMod M)) := by
  have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop).1.symm
  have hcopP : Nat.Coprime p M := (Nat.coprime_mul_iff_right.1 hcop).2.symm
  rcases isUnit_natCast_of_coprime_b23 hcop2 with ⟨u2, hu2⟩
  rcases isUnit_natCast_of_coprime_b23 hcopP with ⟨up, hup⟩
  have h2_eq : (2 : ZMod M) = (u2 : ZMod M) := by simpa using hu2.symm
  have hp_eq : (p : ZMod M) = (up : ZMod M) := hup.symm
  have h2_mul_inv : (2 : ZMod M) * (2 : ZMod M)⁻¹ = 1 := by
    rw [h2_eq, ZMod.inv_coe_unit, Units.mul_inv]
  have h2_inv_mul : (2 : ZMod M)⁻¹ * (2 : ZMod M) = 1 := by
    rw [h2_eq, ZMod.inv_coe_unit, Units.inv_mul]
  have hp_mul_inv : (p : ZMod M) * (p : ZMod M)⁻¹ = 1 := by
    rw [hp_eq, ZMod.inv_coe_unit, Units.mul_inv]
  have hp_inv_mul : (p : ZMod M)⁻¹ * (p : ZMod M) = 1 := by
    rw [hp_eq, ZMod.inv_coe_unit, Units.inv_mul]
  -- Compute U_odd * U₂ᴴ * U_oddᴴ * U₂ = T_{2⁻¹ c} directly entrywise!
  have hperm :
      oddBranchPermMat p M c * (doublingPermMat M).conjTranspose *
          (oddBranchPermMat p M c).conjTranspose * doublingPermMat M =
        shiftPermMat M ((2 : ZMod M)⁻¹ * (c : ZMod M)) := by
    have hV0 : ∀ n m : ZMod M, (oddBranchPermMat p M c * (doublingPermMat M).conjTranspose) n m =
        if m = (p : ZMod M)⁻¹ * (n - (2 : ZMod M)⁻¹ * (c : ZMod M)) then 1 else 0 := fun n m => by
      rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single ((p : ZMod M)⁻¹ * (2 * n - (c : ZMod M)))]
      · rw [Matrix.conjTranspose_apply]
        unfold oddBranchPermMat doublingPermMat
        simp only [↓reduceIte, one_mul]
        have hiff : (p : ZMod M)⁻¹ * (2 * n - (c : ZMod M)) = 2 * m ↔
            m = (p : ZMod M)⁻¹ * (n - (2 : ZMod M)⁻¹ * (c : ZMod M)) := by
          constructor
          · intro h
            have h1 := congrArg (fun x => (2 : ZMod M)⁻¹ * x) h
            have h2mul : (2 : ZMod M)⁻¹ * (2 * m) = m := by linear_combination m * h2_inv_mul
            have h2n : (2 : ZMod M)⁻¹ * (2 * n) = n := by linear_combination n * h2_inv_mul
            rw [h2mul] at h1
            rw [← h1]
            linear_combination (p : ZMod M)⁻¹ * h2n
          · intro h; rw [h]
            linear_combination (p : ZMod M)⁻¹ * (c : ZMod M) * h2_mul_inv
        by_cases hc : m = (p : ZMod M)⁻¹ * (n - (2 : ZMod M)⁻¹ * (c : ZMod M))
        · have hc' := hiff.2 hc; simp only [hc, hc', ↓reduceIte, star_one]
        · have hc' : ¬ (p : ZMod M)⁻¹ * (2 * n - (c : ZMod M)) = 2 * m := fun h => hc (hiff.1 h)
          simp only [hc, hc', ↓reduceIte, star_zero]
      · intro k _ hk; simp [oddBranchPermMat, hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hW0h : ∀ n m : ZMod M, ((oddBranchPermMat p M c).conjTranspose * doublingPermMat M) n m =
        if m = (p : ZMod M) * n + (c : ZMod M) then 1 else 0 := fun n m => by
      rw [Matrix.mul_apply]
      let k0 : ZMod M := (2 : ZMod M)⁻¹ * ((p : ZMod M) * n + (c : ZMod M))
      have hk0_iff : ∀ k : ZMod M, n = (p : ZMod M)⁻¹ * (2 * k - (c : ZMod M)) ↔ k = k0 := fun k => by
        constructor
        · intro h
          have h1 := congrArg (fun x => (p : ZMod M) * x) h
          have h2k : (p : ZMod M) * n + (c : ZMod M) = 2 * k := by
            linear_combination h1 + (2 * k - (c : ZMod M)) * hp_mul_inv
          dsimp only [k0]
          rw [h2k]
          linear_combination -k * h2_inv_mul
        · intro h; subst h; dsimp only [k0]
          linear_combination -(p : ZMod M)⁻¹ * ((p : ZMod M) * n + (c : ZMod M)) * h2_mul_inv - n * hp_inv_mul
      rw [Finset.sum_eq_single k0]
      · rw [Matrix.conjTranspose_apply]
        unfold oddBranchPermMat doublingPermMat
        have hk0 : n = (p : ZMod M)⁻¹ * (2 * k0 - (c : ZMod M)) := (hk0_iff k0).2 rfl
        have h2k0 : 2 * k0 = (p : ZMod M) * n + (c : ZMod M) := by
          dsimp only [k0]
          linear_combination ((p : ZMod M) * n + (c : ZMod M)) * h2_mul_inv
        rw [← hk0, h2k0]
        simp only [↓reduceIte, star_one, one_mul]
      · intro k _ hk
        rw [Matrix.conjTranspose_apply]
        have hne : n ≠ (p : ZMod M)⁻¹ * (2 * k - (c : ZMod M)) := fun h => hk ((hk0_iff k).1 h)
        simp [oddBranchPermMat, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    ext n m
    have hreassoc :
        (oddBranchPermMat p M c * (doublingPermMat M).conjTranspose *
            (oddBranchPermMat p M c).conjTranspose * doublingPermMat M) n m =
          ((oddBranchPermMat p M c * (doublingPermMat M).conjTranspose) *
            ((oddBranchPermMat p M c).conjTranspose * doublingPermMat M)) n m := by
      simp only [Matrix.mul_assoc]
    rw [hreassoc, Matrix.mul_apply]
    let a0 : ZMod M := (p : ZMod M)⁻¹ * (n - (2 : ZMod M)⁻¹ * (c : ZMod M))
    rw [Finset.sum_eq_single a0]
    · rw [hV0 n a0, hW0h a0 m]
      have ha0_eq : a0 = (p : ZMod M)⁻¹ * (n - (2 : ZMod M)⁻¹ * (c : ZMod M)) := rfl
      rw [← ha0_eq]
      simp only [↓reduceIte, one_mul]
      have hpa0 : (p : ZMod M) * a0 + (c : ZMod M) = n + (2 : ZMod M)⁻¹ * (c : ZMod M) := by
        dsimp only [a0]
        linear_combination (n - (2 : ZMod M)⁻¹ * (c : ZMod M)) * hp_mul_inv - (c : ZMod M) * h2_mul_inv
      rw [hpa0]; rfl
    · intro a _ ha; rw [hV0 n a]; dsimp only [a0] at ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold leftUnitV rightUnitW
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc, hperm]

/-- Helper: exact `2`-unitary commutator bound `‖((φ₀ * star φ₁) T_Δ - 1) v‖₂² ≤ 2 ‖(V(φ₀) - 1) v‖₂² + 2 ‖(W(φ₁) - 1) v‖₂²`! -/
private theorem shift_commutator_le_two_VW_b23 {p M : ℕ} [NeZero M]
    (hcop : Nat.Coprime M (2 * p)) (c : ℤ) {φ₀ φ₁ : ℂ} (hφ₀ : ‖φ₀‖ = 1) (hφ₁ : ‖φ₁‖ = 1)
    (v : ZMod M → ℂ) :
    l2NormSq (Matrix.mulVec ((φ₀ * star φ₁) • shiftPermMat M ((2 : ZMod M)⁻¹ * (c : ZMod M)) - 1) v) ≤
      2 * l2NormSq (Matrix.mulVec (leftUnitV p M c φ₀ - 1) v) +
      2 * l2NormSq (Matrix.mulVec (rightUnitW p M c φ₁ - 1) v) := by
  have hV := (leftUnitV_rightUnitW_unitary_b23 hcop c hφ₀).1
  have hW := (leftUnitV_rightUnitW_unitary_b23 hcop c hφ₁).2
  let V := leftUnitV p M c φ₀
  let W := rightUnitW p M c φ₁
  have hsplit : (φ₀ * star φ₁) • shiftPermMat M ((2 : ZMod M)⁻¹ * (c : ZMod M)) - 1 =
      (V - 1) + V * (W.conjTranspose - 1) := by
    rw [← leftV_mul_rightW_conj_eq_shift_b23 hcop c φ₀ φ₁, Matrix.mul_sub, Matrix.mul_one]
    abel
  rw [hsplit, Matrix.add_mulVec]
  have hle2 : l2NormSq (Matrix.mulVec (V - 1) v + Matrix.mulVec (V * (W.conjTranspose - 1)) v) ≤
      2 * l2NormSq (Matrix.mulVec (V - 1) v) + 2 * l2NormSq (Matrix.mulVec (V * (W.conjTranspose - 1)) v) := by
    unfold l2NormSq
    simp only [Pi.add_apply]
    calc
      ∑ n : ZMod M, ‖Matrix.mulVec (V - 1) v n + Matrix.mulVec (V * (W.conjTranspose - 1)) v n‖ ^ 2 ≤
          ∑ n : ZMod M, (2 * ‖Matrix.mulVec (V - 1) v n‖ ^ 2 +
            2 * ‖Matrix.mulVec (V * (W.conjTranspose - 1)) v n‖ ^ 2) :=
        Finset.sum_le_sum fun n _ => norm_add_sq_le_two_b23 _ _
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hW_norm : l2NormSq (Matrix.mulVec (V * (W.conjTranspose - 1)) v) =
      l2NormSq (Matrix.mulVec (W - 1) v) := by
    rw [← Matrix.mulVec_mulVec, hV.2.2 (Matrix.mulVec (W.conjTranspose - 1) v)]
    have h1 : Matrix.mulVec W (Matrix.mulVec (W.conjTranspose - 1) v) =
        -(Matrix.mulVec (W - 1) v) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_sub, hW.1, Matrix.mul_one, Matrix.sub_mulVec,
        Matrix.sub_mulVec, Matrix.one_mulVec]
      ext n; simp
    have h2 : l2NormSq (Matrix.mulVec W (Matrix.mulVec (W.conjTranspose - 1) v)) =
        l2NormSq (Matrix.mulVec (W.conjTranspose - 1) v) :=
      hW.2.2 (Matrix.mulVec (W.conjTranspose - 1) v)
    rw [← h2, h1]
    unfold l2NormSq; simp
  linarith

/-- Helper: exact `5`-line `k = 2` Cauchy–Schwarz + PSD cancellation for arbitrary `(φ₀, φ₁) ∈ S¹ × S¹`!
Given a `S(φ₀)`-invariant subspace/predicate `Inv` on `Fin L × ZMod M → ℂ` and a lower bound
`β * l2NormSq h ≤ ∑ j, (‖(V(φ₀) - 1) h_j‖₂² + ‖(W(φ₁) - 1) h_j‖₂²)` for `Inv h`,
proves `l2NormSq (S(φ₁) *ᵥ (S(φ₀) *ᵥ y)) ≤ (1 / (1 + c_op * β)) * l2NormSq y`! -/
private theorem five_line_two_step_poincare_engine_b23 {p L M : ℕ} [NeZero L] [NeZero M]
    (hp : 2 ≤ p) (hL : 2 ≤ L) (hcop : Nat.Coprime M (2 * p)) (c : ℤ)
    {φ₀ φ₁ : ℂ} (hφ₀ : ‖φ₀‖ = 1) (hφ₁ : ‖φ₁‖ = 1)
    (Inv : (Fin L × ZMod M → ℂ) → Prop)
    (hInv : ∀ y, Inv y → Inv (Matrix.mulVec (symmMarkovSMat p L M c φ₀) y))
    (β : ℝ) (hβ_nn : 0 ≤ β)
    (hgap : ∀ h : Fin L × ZMod M → ℂ, Inv h →
      β * l2NormSq h ≤
        (∑ j : Fin L, l2NormSq (Matrix.mulVec (leftUnitV p M c φ₀ - 1) (fun n => h (j, n)))) +
        (∑ j : Fin L, l2NormSq (Matrix.mulVec (rightUnitW p M c φ₁ - 1) (fun n => h (j, n)))))
    (y : Fin L × ZMod M → ℂ) (hy : Inv y) :
    let κ := arrowheadPsdConst p L * β
    l2NormSq (Matrix.mulVec (symmMarkovSMat p L M c φ₁ * symmMarkovSMat p L M c φ₀) y) ≤
      (1 / (1 + κ)) * l2NormSq y := by
  dsimp only
  have h0 := universal_all_prime_left_right_arrowhead_sos_psd_and_one_step_l2pi_gap p L M hp hL hcop c φ₀ hφ₀
  have h1 := universal_all_prime_left_right_arrowhead_sos_psd_and_one_step_l2pi_gap p L M hp hL hcop c φ₁ hφ₁
  dsimp only at h0 h1
  let S₀ := symmMarkovSMat p L M c φ₀
  let S₁ := symmMarkovSMat p L M c φ₁
  let h := Matrix.mulVec S₀ y
  have hh_inv : Inv h := hInv y hy
  have hcop_pos : 0 < arrowheadPsdConst p L := by
    unfold arrowheadPsdConst; exact div_pos (geomWeight_pos_b23 (by omega) L) (by positivity)
  have hκ_nn : 0 ≤ arrowheadPsdConst p L * β := mul_nonneg (le_of_lt hcop_pos) hβ_nn
  -- Line 1: ‖y‖² - ‖h‖² ≥ ‖h‖² - ‖S₀ᴴ h‖² (via Cauchy–Schwarz ‖h‖⁴ ≤ ‖y‖² ‖S₀ᴴ h‖² and ‖h‖² ≤ ‖y‖²!)
  have hstep1 : l2NormSq h - l2NormSq (Matrix.mulVec S₀.conjTranspose h) ≤ l2NormSq y - l2NormSq h := by
    have hcs := l2NormSq_mulVec_sq_le_adj_b23 S₀ y
    have hcon := h0.2.2.1.1 y
    have hny : 0 ≤ l2NormSq y := l2NormSq_nonneg_b23 y
    have hnh : 0 ≤ l2NormSq h := l2NormSq_nonneg_b23 h
    have hns : 0 ≤ l2NormSq (Matrix.mulVec S₀.conjTranspose h) := l2NormSq_nonneg_b23 _
    by_cases hy0 : l2NormSq y = 0
    · have hh0 : l2NormSq h = 0 := le_antisymm (by linarith) hnh
      linarith
    · have hy_pos : 0 < l2NormSq y := lt_of_le_of_ne hny (Ne.symm hy0)
      have hmul : (l2NormSq y - l2NormSq h) * l2NormSq y ≥
          (l2NormSq h - l2NormSq (Matrix.mulVec S₀.conjTranspose h)) * l2NormSq y := by
        have hdiff : (l2NormSq y - l2NormSq h) * l2NormSq y -
            (l2NormSq h - l2NormSq (Matrix.mulVec S₀.conjTranspose h)) * l2NormSq y =
            (l2NormSq y - l2NormSq h) ^ 2 + (l2NormSq y * l2NormSq (Matrix.mulVec S₀.conjTranspose h) - (l2NormSq h) ^ 2) := by
          ring
        have hsq_nn : 0 ≤ (l2NormSq y - l2NormSq h) ^ 2 := sq_nonneg _
        linarith
      nlinarith
  -- Line 2: Left PSD on h + Right PSD on h
  have hL_psd := h0.1 h
  have hR_psd := h1.2.1 h
  -- Line 3: Add them (‖h‖² cancels identically!) and apply hgap + contraction ‖S₁ h‖² ≤ ‖h‖²!
  have hS1_con : l2NormSq (Matrix.mulVec S₁ h) ≤ l2NormSq h := h1.2.2.1.1 h
  have hgap_h := mul_le_mul_of_nonneg_left (hgap h hh_inv) (le_of_lt hcop_pos)
  have hcomb : arrowheadPsdConst p L * β * l2NormSq (Matrix.mulVec S₁ h) ≤
      l2NormSq y - l2NormSq (Matrix.mulVec S₁ h) := by
    have hle1 : arrowheadPsdConst p L * β * l2NormSq (Matrix.mulVec S₁ h) ≤
        arrowheadPsdConst p L * β * l2NormSq h :=
      mul_le_mul_of_nonneg_left hS1_con hκ_nn
    linarith
  -- Line 4: Rearrange (1 + κ) ‖S₁ S₀ y‖² ≤ ‖y‖²!
  rw [← Matrix.mulVec_mulVec]
  have h1κ_pos : 0 < 1 + arrowheadPsdConst p L * β := by linarith
  rw [one_div, inv_mul_eq_div, le_div_iff₀ h1κ_pos]
  linarith

/-! ### Private Exact DFT / Parseval Engine on `ZMod M` for `V_⊥` & `V_free(M - d)` -/

/-- Root-of-unity Fourier character `ω_M(k, n) = exp(-2π i (k.val * n.val) / M)`. -/
private noncomputable def dftChar_b23 (M : ℕ) [NeZero M] (k n : ZMod M) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * ((k.val * n.val : ℕ) : ℂ) / (M : ℂ))

private theorem dftChar_periodic_b23 {M : ℕ} [NeZero M] (a b : ℕ) (h : a % M = b % M) :
    Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) / (M : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * (b : ℂ) / (M : ℂ)) := by
  have hMpos : 0 < M := NeZero.pos M
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hdiff : ((a : ℤ) - (b : ℤ)) = (M : ℤ) * (((a / M : ℕ) : ℤ) - ((b / M : ℕ) : ℤ)) := by
    have ha := Nat.div_add_mod a M
    have hb := Nat.div_add_mod b M
    have ha' : (a : ℤ) = (M : ℤ) * ((a / M : ℕ) : ℤ) + ((a % M : ℕ) : ℤ) := by exact_mod_cast ha.symm
    have hb' : (b : ℤ) = (M : ℤ) * ((b / M : ℕ) : ℤ) + ((b % M : ℕ) : ℤ) := by exact_mod_cast hb.symm
    have hm : ((a % M : ℕ) : ℤ) = ((b % M : ℕ) : ℤ) := by exact_mod_cast h
    linarith
  have hexp_diff :
      -2 * Real.pi * Complex.I * (a : ℂ) / (M : ℂ) =
        -2 * Real.pi * Complex.I * (b : ℂ) / (M : ℂ) +
          ((-((a / M : ℕ) : ℤ) + ((b / M : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hdiffC : (a : ℂ) = (b : ℂ) + (M : ℂ) * (((a / M : ℕ) : ℂ) - ((b / M : ℕ) : ℂ)) := by
      have ha := congrArg (Nat.cast : ℕ → ℂ) (Nat.div_add_mod a M)
      have hb := congrArg (Nat.cast : ℕ → ℂ) (Nat.div_add_mod b M)
      have hm : ((a % M : ℕ) : ℂ) = ((b % M : ℕ) : ℂ) := by exact_mod_cast h
      simp only [Nat.cast_add, Nat.cast_mul] at ha hb
      linear_combination -ha + hb + hm
    rw [hdiffC]
    simp only [Int.cast_add, Int.cast_neg, Int.cast_natCast]
    field_simp [hMne]; ring
  rw [hexp_diff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Exact character orthogonality `∑ k : ZMod M, star (ω(k, n)) * ω(k, m) = if n = m then M else 0`. -/
private theorem dftChar_orthog_b23 {M : ℕ} [NeZero M] (n m : ZMod M) :
    ∑ k : ZMod M, star (dftChar_b23 M k n) * dftChar_b23 M k m =
      if n = m then (M : ℂ) else 0 := by
  have hMpos : 0 < M := NeZero.pos M
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((n - m).val : ℕ) : ℂ) / (M : ℂ))
  have hterm : ∀ k : ZMod M, star (dftChar_b23 M k n) * dftChar_b23 M k m = ζ ^ k.val := fun k => by
    unfold dftChar_b23
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    have hconj : (starRingEnd ℂ) (-2 * Real.pi * Complex.I * ((k.val * n.val : ℕ) : ℂ) / (M : ℂ)) =
        2 * Real.pi * Complex.I * ((k.val * n.val : ℕ) : ℂ) / (M : ℂ) := by
      simp only [map_div₀, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]
      ring
    rw [hconj, ← Complex.exp_nat_mul]
    -- Show LHS exponent minus RHS exponent is an integer multiple of 2π I!
    let z : ℤ := ((k.val * n.val : ℕ) : ℤ) - ((k.val * m.val : ℕ) : ℤ) - ((k.val * (n - m).val : ℕ) : ℤ)
    have hcast : (z : ZMod M) = 0 := by
      dsimp only [z]; push_cast
      simp only [ZMod.natCast_zmod_val]; ring
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z M).1 hcast
    have hexp_eq :
        2 * Real.pi * Complex.I * ((k.val * n.val : ℕ) : ℂ) / (M : ℂ) +
            -2 * Real.pi * Complex.I * ((k.val * m.val : ℕ) : ℂ) / (M : ℂ) =
          (k.val : ℂ) * (2 * Real.pi * Complex.I * (((n - m).val : ℕ) : ℂ) / (M : ℂ)) +
            (q : ℂ) * (2 * Real.pi * Complex.I) := by
      have hkn : ((k.val * n.val : ℕ) : ℂ) = ((k.val * m.val : ℕ) : ℂ) +
          (k.val : ℂ) * (((n - m).val : ℕ) : ℂ) + (M : ℂ) * (q : ℂ) := by
        have hq' := congrArg (Int.cast : ℤ → ℂ) hq
        dsimp only [z] at hq'
        push_cast at hq' ⊢
        linear_combination hq'
      rw [hkn]; field_simp [hMne]; ring
    rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp_rw [hterm]
  have hsum_range : ∑ k : ZMod M, ζ ^ k.val = ∑ k ∈ Finset.range M, ζ ^ k := by
    refine Finset.sum_bij (fun k _ => k.val)
      (fun k _ => Finset.mem_range.2 k.val_lt)
      (fun k1 _ k2 _ h => ZMod.val_injective M h)
      (fun k hk => ⟨(k : ZMod M), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.1 hk)⟩)
      (fun _ _ => rfl)
  rw [hsum_range]
  by_cases hnm : n = m
  · subst hnm
    have hζ1 : ζ = 1 := by simp [ζ]
    simp [hζ1]
  · simp only [hnm, ↓reduceIte]
    have hsub_ne : (n - m).val ≠ 0 := fun h => hnm (sub_eq_zero.1 (by rw [← ZMod.natCast_zmod_val (n - m), h]; simp))
    have hζ_pow : ζ ^ M = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have h1 : (M : ℂ) * (2 * Real.pi * Complex.I * (((n - m).val : ℕ) : ℂ) / (M : ℂ)) =
          (((n - m).val : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hMne]
      rw [h1, Complex.exp_nat_mul_two_pi_mul_I]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      have hθ : (2 * Real.pi * (((n - m).val : ℕ) : ℝ) / (M : ℝ)) =
          2 * (Real.pi * (((n - m).val : ℕ) : ℝ) / (M : ℝ)) := by ring
      have hζ_rew : ζ = Complex.exp (((2 * (Real.pi * (((n - m).val : ℕ) : ℝ) / (M : ℝ)) : ℝ) : ℂ) * Complex.I) := by
        dsimp only [ζ]; congr 1; push_cast; ring
      have h0 : ‖ζ - 1‖ ^ 2 = 0 := by rw [h1, sub_self, norm_zero, zero_pow (by omega)]
      rw [hζ_rew, norm_exp_two_mul_I_sub_one_sq_b23] at h0
      have hlt_pi : Real.pi * (((n - m).val : ℕ) : ℝ) / (M : ℝ) < Real.pi := by
        have hltM : ((n - m).val : ℝ) < (M : ℝ) := by exact_mod_cast (n - m).val_lt
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (M : ℝ))]
        nlinarith [Real.pi_pos]
      have hpos_a : 0 < Real.pi * (((n - m).val : ℕ) : ℝ) / (M : ℝ) := by
        have h1' : (0 : ℝ) < ((n - m).val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hsub_ne
        have h2' : (0 : ℝ) < (M : ℝ) := by positivity
        exact div_pos (mul_pos Real.pi_pos h1') h2'
      have hsin_pos : 0 < Real.sin (Real.pi * (((n - m).val : ℕ) : ℝ) / (M : ℝ)) :=
        Real.sin_pos_of_pos_of_lt_pi hpos_a hlt_pi
      nlinarith [sq_pos_of_pos hsin_pos]
    have hgeom := geom_sum_mul ζ M
    rw [hζ_pow, sub_self] at hgeom
    exact (mul_eq_zero.1 hgeom).resolve_right (sub_ne_zero.2 hζ_ne)

/-- Exact DFT Parseval identity `∑ k : ZMod M, ‖∑ n, ω(k, n) g n‖² = M * l2NormSq g`. -/
private theorem dft_parseval_b23 {M : ℕ} [NeZero M] (g : ZMod M → ℂ) :
    (∑ k : ZMod M, ‖∑ n : ZMod M, dftChar_b23 M k n * g n‖ ^ 2) = (M : ℝ) * l2NormSq g := by
  have hC : ((∑ k : ZMod M, ‖∑ n : ZMod M, dftChar_b23 M k n * g n‖ ^ 2 : ℝ) : ℂ) =
      (((M : ℝ) * l2NormSq g : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_mul]
    have hL : ∀ k : ZMod M, ((‖∑ n : ZMod M, dftChar_b23 M k n * g n‖ ^ 2 : ℝ) : ℂ) =
        ∑ n : ZMod M, ∑ m : ZMod M, (star (dftChar_b23 M k n) * dftChar_b23 M k m) * (star (g n) * g m) := fun k => by
      have h1 : ((‖∑ n : ZMod M, dftChar_b23 M k n * g n‖ ^ 2 : ℝ) : ℂ) =
          star (∑ n : ZMod M, dftChar_b23 M k n * g n) * (∑ m : ZMod M, dftChar_b23 M k m * g m) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      rw [h1, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by rw [star_mul]; ring
    simp_rw [hL]
    rw [Finset.sum_comm]
    have hswap : ∀ n : ZMod M,
        ∑ k : ZMod M, ∑ m : ZMod M, (star (dftChar_b23 M k n) * dftChar_b23 M k m) * (star (g n) * g m) =
          (M : ℂ) * (star (g n) * g n) := fun n => by
      rw [Finset.sum_comm]
      have hinner : ∀ m : ZMod M,
          ∑ k : ZMod M, (star (dftChar_b23 M k n) * dftChar_b23 M k m) * (star (g n) * g m) =
            (if n = m then (M : ℂ) else 0) * (star (g n) * g m) := fun m => by
        rw [← Finset.sum_mul, dftChar_orthog_b23]
      simp_rw [hinner]
      rw [Finset.sum_eq_single n]
      · simp
      · intro m _ hmn; simp [Ne.symm hmn]
      · intro h; exact absurd (Finset.mem_univ n) h
    simp_rw [hswap, ← Finset.mul_sum]
    congr 1
    unfold l2NormSq
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  exact_mod_cast hC

/-- Unified exact DFT lower bound for `‖(T_Δ - 1) g‖₂²` on `V_free(M - d)` (covers BOTH `d = 1` [`V_⊥`] AND
arbitrary `d = gcd(c.natAbs, M) < M` [`V_free(M - d)`] in ONE theorem!):
if `∀ r, ∑_{n : n.val % d = r} g n = 0`, then `4 * (Real.sin (π * d / M))² * l2NormSq g ≤ l2NormSq ((T_Δ - 1) g)`! -/
private theorem shift_vfree_dft_lower_bound_b23 {M : ℕ} [NeZero M]
    (hcop2 : Nat.Coprime 2 M) (c : ℤ) (hM2 : 2 ≤ M)
    (hd_lt : Nat.gcd c.natAbs M < M)
    (g : ZMod M → ℂ)
    (hg_free : ∀ n : ZMod M,
      ∑ m : ZMod M, (if n.val % Nat.gcd c.natAbs M = m.val % Nat.gcd c.natAbs M then g m else 0) = 0) :
    let d := Nat.gcd c.natAbs M
    let Δ : ZMod M := (2 : ZMod M)⁻¹ * (c : ZMod M)
    4 * (Real.sin (Real.pi * (d : ℝ) / (M : ℝ))) ^ 2 * l2NormSq g ≤
      l2NormSq (Matrix.mulVec (shiftPermMat M Δ - 1) g) := by
  dsimp only
  set d := Nat.gcd c.natAbs M
  set Δ : ZMod M := (2 : ZMod M)⁻¹ * (c : ZMod M)
  have hMpos : 0 < M := NeZero.pos M
  have hd_dvd_M : d ∣ M := Nat.gcd_dvd_right c.natAbs M
  have hd_dvd_c : d ∣ c.natAbs := Nat.gcd_dvd_left c.natAbs M
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_M hMpos
  have hMd_ge2 : 2 ≤ M / d := by
    have hmul : d * (M / d) = M := Nat.mul_div_cancel' hd_dvd_M
    nlinarith
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  let ghat : ZMod M → ℂ := fun k => ∑ n : ZMod M, dftChar_b23 M k n * g n
  -- (1) Diagonalization: DFT of ((T_Δ - 1) *ᵥ g) at k is (exp(2π i (k*Δ).val / M) - 1) * ghat k!
  have hdft_shift : ∀ k : ZMod M,
      ∑ n : ZMod M, dftChar_b23 M k n * Matrix.mulVec (shiftPermMat M Δ - 1) g n =
        (Complex.exp (2 * Real.pi * Complex.I * (((k * Δ).val : ℕ) : ℂ) / (M : ℂ)) - 1) * ghat k := by
    intro k
    have hpt : ∀ n : ZMod M, Matrix.mulVec (shiftPermMat M Δ - 1) g n = g (n + Δ) - g n := fun n => by
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
      congr 1
      simp only [Matrix.mulVec, dotProduct, shiftPermMat]
      rw [Finset.sum_eq_single (n + Δ)]
      · simp
      · intro m _ hm; simp [hm]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hpt, mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ n : ZMod M, dftChar_b23 M k n * g (n + Δ) =
        Complex.exp (2 * Real.pi * Complex.I * (((k * Δ).val : ℕ) : ℂ) / (M : ℂ)) * ghat k := by
      let e : ZMod M ≃ ZMod M := Equiv.addRight Δ
      rw [Fintype.sum_equiv e (fun n => dftChar_b23 M k n * g (n + Δ))
        (fun m => dftChar_b23 M k (m - Δ) * g m) (fun n => by dsimp only [e]; simp)]
      dsimp only [ghat]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← mul_assoc]
      congr 1
      unfold dftChar_b23
      rw [← Complex.exp_add]
      -- Show (k*Δ).val - k.val * m.val ≡ - k.val * (m - Δ).val (mod M)!
      let z : ℤ := (((k * Δ).val : ℕ) : ℤ) - ((k.val * m.val : ℕ) : ℤ) + ((k.val * (m - Δ).val : ℕ) : ℤ)
      have hcast : (z : ZMod M) = 0 := by
        dsimp only [z]; push_cast
        simp only [ZMod.natCast_zmod_val]; ring
      obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z M).1 hcast
      have hexp_eq :
          2 * Real.pi * Complex.I * (((k * Δ).val : ℕ) : ℂ) / (M : ℂ) +
              -2 * Real.pi * Complex.I * ((k.val * m.val : ℕ) : ℂ) / (M : ℂ) =
            -2 * Real.pi * Complex.I * ((k.val * (m - Δ).val : ℕ) : ℂ) / (M : ℂ) +
              (q : ℂ) * (2 * Real.pi * Complex.I) := by
        have hkΔ : (((k * Δ).val : ℕ) : ℂ) = ((k.val * m.val : ℕ) : ℂ) -
            ((k.val * (m - Δ).val : ℕ) : ℂ) + (M : ℂ) * (q : ℂ) := by
          have hq' := congrArg (Int.cast : ℤ → ℂ) hq
          dsimp only [z] at hq'
          push_cast at hq' ⊢
          linear_combination hq'
        rw [hkΔ]; field_simp [hMne]; ring
      rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [h1]; dsimp only [ghat]; ring
  -- (2) If (M / d) ∣ k.val, then ghat k = 0!
  have hghat_zero : ∀ k : ZMod M, (M / d) ∣ k.val → ghat k = 0 := by
    intro k hk_dvd
    rcases hk_dvd with ⟨t, ht⟩
    have hMd : d * (M / d) = M := Nat.mul_div_cancel' hd_dvd_M
    -- Character ω(k, n) depends ONLY on n.val % d!
    have hchar_mod : ∀ n : ZMod M, dftChar_b23 M k n =
        Complex.exp (-2 * Real.pi * Complex.I * (((M / d) * t * (n.val % d) : ℕ) : ℂ) / (M : ℂ)) := fun n => by
      unfold dftChar_b23
      refine dftChar_periodic_b23 _ _ ?_
      have hn : n.val = d * (n.val / d) + n.val % d := (Nat.div_add_mod n.val d).symm
      have hmulM : (M / d) * t * (d * (n.val / d)) = M * (t * (n.val / d)) := by
        calc
          (M / d) * t * (d * (n.val / d)) = (d * (M / d)) * (t * (n.val / d)) := by ring
          _ = M * (t * (n.val / d)) := by rw [hMd]
      conv_lhs => rw [ht, hn, mul_add, hmulM, Nat.mul_add_mod]
    dsimp only [ghat]
    simp_rw [hchar_mod]
    -- Partition Finset.univ by residue r = n.val % d ∈ Finset.range d!
    have hpart : ∑ n : ZMod M, Complex.exp (-2 * Real.pi * Complex.I * (((M / d) * t * (n.val % d) : ℕ) : ℂ) / (M : ℂ)) * g n =
        ∑ r ∈ Finset.range d,
          Complex.exp (-2 * Real.pi * Complex.I * (((M / d) * t * r : ℕ) : ℂ) / (M : ℂ)) *
            ∑ n : ZMod M, (if r = n.val % d then g n else 0) := by
      have h1 : ∀ n : ZMod M,
          Complex.exp (-2 * Real.pi * Complex.I * (((M / d) * t * (n.val % d) : ℕ) : ℂ) / (M : ℂ)) * g n =
            ∑ r ∈ Finset.range d,
              Complex.exp (-2 * Real.pi * Complex.I * (((M / d) * t * r : ℕ) : ℂ) / (M : ℂ)) *
                (if r = n.val % d then g n else 0) := fun n => by
        rw [Finset.sum_eq_single (n.val % d)]
        · simp
        · intro r _ hr; simp [hr]
        · intro h; exact absurd (Finset.mem_range.2 (Nat.mod_lt n.val hd_pos)) h
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => by rw [← Finset.mul_sum]
    rw [hpart]
    refine Finset.sum_eq_zero fun r hr => ?_
    have hr_ltM : r < M := lt_trans (Finset.mem_range.1 hr) hd_lt
    have hr_val : ((r : ZMod M)).val % d = r := by
      rw [ZMod.val_natCast_of_lt hr_ltM, Nat.mod_eq_of_lt (Finset.mem_range.1 hr)]
    have hzero := hg_free (r : ZMod M)
    rw [hr_val] at hzero
    rw [hzero, mul_zero]
  -- (3) If ¬ (M / d) ∣ k.val, then 4 sin²(π d / M) ≤ ‖exp(2π i (k*Δ).val / M) - 1‖²!
  have hfreq_lb : ∀ k : ZMod M, ¬ (M / d) ∣ k.val →
      4 * (Real.sin (Real.pi * (d : ℝ) / (M : ℝ))) ^ 2 ≤
        ‖Complex.exp (2 * Real.pi * Complex.I * (((k * Δ).val : ℕ) : ℂ) / (M : ℂ)) - 1‖ ^ 2 := by
    intro k hk_ndvd
    have hθ : 2 * Real.pi * Complex.I * (((k * Δ).val : ℕ) : ℂ) / (M : ℂ) =
        ((2 * (Real.pi * (((k * Δ).val : ℕ) : ℝ) / (M : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hθ, norm_exp_two_mul_I_sub_one_sq_b23]
    -- Show d ∣ (k * Δ).val AND (k * Δ).val ≠ 0 ⇒ d ≤ (k * Δ).val ≤ M - d!
    have hd_dvd_kΔ : d ∣ (k * Δ).val := by
      have hcast : ((k * Δ).val : ZMod d) = 0 := by
        have hπ : ZMod.castHom hd_dvd_M (ZMod d) (k * Δ) = ((k * Δ).val : ZMod d) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val (k * Δ)]
          exact map_natCast (ZMod.castHom hd_dvd_M (ZMod d)) _
        rw [← hπ, map_mul, map_mul, map_intCast]
        have hc0 : (c : ZMod d) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd c d).2 (Int.natCast_dvd.2 hd_dvd_c)
        rw [hc0, mul_zero, mul_zero]
      exact (ZMod.natCast_eq_zero_iff _ d).1 hcast
    have hkΔ_ne : (k * Δ).val ≠ 0 := by
      intro h0
      have hkΔ0 : k * Δ = 0 := by rw [← ZMod.natCast_zmod_val (k * Δ), h0]; simp
      -- Multiply by 2 (unit in ZMod M!): k * (c : ZMod M) = 0!
      have h2_mul : (2 : ZMod M) * Δ = (c : ZMod M) := by
        dsimp only [Δ]
        rcases isUnit_natCast_of_coprime_b23 hcop2 with ⟨u2, hu2⟩
        have h2_eq : (2 : ZMod M) = (u2 : ZMod M) := by simpa using hu2.symm
        have h22 : (2 : ZMod M) * (2 : ZMod M)⁻¹ = 1 := by
          rw [h2_eq, ZMod.inv_coe_unit, Units.mul_inv]
        linear_combination (c : ZMod M) * h22
      have hkc0 : k * (c : ZMod M) = 0 := by
        have h1 := congrArg (fun x => (2 : ZMod M) * x) hkΔ0
        rw [mul_zero] at h1
        have h2 : (2 : ZMod M) * (k * Δ) = k * ((2 : ZMod M) * Δ) := by ring
        rw [h2, h2_mul] at h1
        exact h1
      have hM_dvd : M ∣ k.val * c.natAbs := by
        let z : ℤ := (k.val : ℤ) * c
        have hZ : (z : ZMod M) = 0 := by
          dsimp only [z]; push_cast; rw [ZMod.natCast_zmod_val]; exact hkc0
        have hZdvd : (M : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z M).1 hZ
        have hnat : (M : ℤ).natAbs ∣ z.natAbs := Int.natAbs_dvd_natAbs.2 hZdvd
        dsimp only [z] at hnat
        rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast] at hnat
        exact hnat
      have hMd_dvd : (M / d) ∣ k.val * (c.natAbs / d) := by
        have h1 : d * (M / d) ∣ d * (k.val * (c.natAbs / d)) := by
          rw [Nat.mul_div_cancel' hd_dvd_M, ← mul_assoc, mul_comm d k.val, mul_assoc,
            Nat.mul_div_cancel' hd_dvd_c]
          exact hM_dvd
        exact (Nat.mul_dvd_mul_iff_left hd_pos).1 h1
      have hcop_div : Nat.Coprime (M / d) (c.natAbs / d) :=
        (Nat.coprime_div_gcd_div_gcd hd_pos).symm
      exact hk_ndvd (hcop_div.dvd_of_dvd_mul_right hMd_dvd)
    rcases hd_dvd_kΔ with ⟨q, hq⟩
    have hq_ge1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with rfl | hpos
      · rw [mul_zero] at hq; exact absurd hq hkΔ_ne
      · exact hpos
    have hq_le : q ≤ M / d - 1 := by
      have hlt : d * q < M := by rw [← hq]; exact (k * Δ).val_lt
      have hMd : d * (M / d) = M := Nat.mul_div_cancel' hd_dvd_M
      have hqlt : q < M / d := Nat.lt_of_mul_lt_mul_left (a := d) (by rw [hMd]; exact hlt)
      omega
    have hd_le_kΔ : (d : ℝ) ≤ ((k * Δ).val : ℝ) := by
      have : d ≤ (k * Δ).val := by rw [hq]; nlinarith
      exact_mod_cast this
    have hkΔ_le_sub : ((k * Δ).val : ℝ) ≤ (M : ℝ) - (d : ℝ) := by
      have hMd : d * (M / d) = M := Nat.mul_div_cancel' hd_dvd_M
      have : (k * Δ).val + d ≤ M := by
        rw [hq]
        have : d * (q + 1) ≤ d * (M / d) := Nat.mul_le_mul_left d (by omega)
        nlinarith
      have hcast : (((k * Δ).val : ℝ) + (d : ℝ)) ≤ (M : ℝ) := by exact_mod_cast this
      linarith
    have ha0 : 0 ≤ Real.pi * (d : ℝ) / (M : ℝ) := by positivity
    have ha_le : Real.pi * (d : ℝ) / (M : ℝ) ≤ Real.pi / 2 := by
      have h2d : 2 * (d : ℝ) ≤ (M : ℝ) := by
        have hMd : d * (M / d) = M := Nat.mul_div_cancel' hd_dvd_M
        have : 2 * d ≤ M := by nlinarith
        exact_mod_cast this
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (M : ℝ)) (by norm_num : (0 : ℝ) < 2)]
      nlinarith [Real.pi_pos]
    have hab : Real.pi * (d : ℝ) / (M : ℝ) ≤ Real.pi * ((k * Δ).val : ℝ) / (M : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd_le_kΔ (le_of_lt Real.pi_pos)) (by positivity)
    have hb_le : Real.pi * ((k * Δ).val : ℝ) / (M : ℝ) ≤ Real.pi - Real.pi * (d : ℝ) / (M : ℝ) := by
      have hrew : Real.pi - Real.pi * (d : ℝ) / (M : ℝ) = Real.pi * ((M : ℝ) - (d : ℝ)) / (M : ℝ) := by
        have hMr : (M : ℝ) ≠ 0 := by positivity
        field_simp [hMr]
      rw [hrew]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkΔ_le_sub (le_of_lt Real.pi_pos)) (by positivity)
    have hsin_le := sin_ge_sin_of_mem_Icc_b23 ha0 ha_le hab hb_le
    have hsin_nn : 0 ≤ Real.sin (Real.pi * (d : ℝ) / (M : ℝ)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi ha0 (by linarith [Real.pi_pos])
    have hsq := sq_le_sq' (by linarith) hsin_le
    nlinarith
  -- (4) Combine via Parseval!
  have hP1 := dft_parseval_b23 g
  have hP2 := dft_parseval_b23 (Matrix.mulVec (shiftPermMat M Δ - 1) g)
  have hsum_le :
      4 * (Real.sin (Real.pi * (d : ℝ) / (M : ℝ))) ^ 2 * (∑ k : ZMod M, ‖ghat k‖ ^ 2) ≤
        ∑ k : ZMod M, ‖∑ n : ZMod M, dftChar_b23 M k n * Matrix.mulVec (shiftPermMat M Δ - 1) g n‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [hdft_shift k, norm_mul, mul_pow]
    by_cases hkd : (M / d) ∣ k.val
    · rw [hghat_zero k hkd]; simp
    · exact mul_le_mul_of_nonneg_right (hfreq_lb k hkd) (sq_nonneg _)
  change 4 * (Real.sin (Real.pi * (d : ℝ) / (M : ℝ))) ^ 2 *
      (∑ k : ZMod M, ‖∑ n : ZMod M, dftChar_b23 M k n * g n‖ ^ 2) ≤ _ at hsum_le
  rw [hP1, hP2] at hsum_le
  have hMposR : (0 : ℝ) < (M : ℝ) := by positivity
  nlinarith

/-- **§3 (`[KT3A]` + `[KU3]`): Universal All-Prime `k = 2` Quantitative `L²(π_p)` Poincaré Theorem
on ALL `3D_{ξ = 0, η ≠ 0}` (`2×` Sharper Than `[KU3]`, ZERO `L_p`-Step Walk, Incl. Lock A `(7, 3)`!).**

For EVERY `p ≥ 2`, `L ≥ 2`, `M ≥ 2` with `gcd(M, 2 p) = 1`, `c : ℤ` with `gcd(c.natAbs, M) = 1`,
and EVERY `φ : ℂ` with `‖φ‖ = 1`:
1. Exact `p, φ`-independent additive commutator `V * Wᴴ = T_{2⁻¹ c}`;
2. Exact `V_0 ⊕ V_⊥` lower bound:
   `∀ v : ZMod M → ℂ, 2 * min (sin²(π / M)) (‖φ - 1‖²) * l2NormSq v ≤ l2NormSq ((V - 1) v) + l2NormSq ((W - 1) v)`;
3. **Universal `k = 2` Quantitative `L²(π_p)` Poincaré Theorem** (`2×` sharper than `[KU3]`!):
   With `κ := (geomWeight p L / ((p : ℝ) + 1) ^ 2) * min (sin²(π / M)) (‖φ - 1‖²)`:
   for EVERY `f : Fin L × ZMod M → ℂ`,
   $$\big\|Q_{p, L, M, c}(\varphi)^2 f\big\|_{L^2(\pi_p)}^2 \;\le\; \frac{1}{1 + \kappa}\,\|f\|_{L^2(\pi_p)}^2,$$
   and whenever `φ ≠ 1`: `0 < κ` and `1 / (1 + κ) < 1` (**STRICT `k = 2` CONTRACTION ACROSS ALL
   `p ≥ 2, L ≥ 2, M ≥ 2, gcd(c, M) = 1, φ ≠ 1`, INCLUDING LOCK A `(7, 3)` AND `p = 13, L = 12`!!**);
4. When `φ = Complex.exp (2 * π * r / L' * I)` (`2 ≤ L'`, `¬ L' ∣ r`):
   `4 * (Real.sin (π / L'))² ≤ ‖φ - 1‖²` (strictly dominating `[KU3]`'s `2 sin²(π / L')` by `2×`!). -/
theorem universal_all_prime_two_step_quantitative_l2pi_poincare_full_space
    (p L M : ℕ) [NeZero L] [NeZero M] (hp : 2 ≤ p) (hL : 2 ≤ L) (hM2 : 2 ≤ M)
    (hcop : Nat.Coprime M (2 * p)) (c : ℤ) (hcopC : Nat.Coprime c.natAbs M)
    (φ : ℂ) (hφ : ‖φ‖ = 1) :
    let V := leftUnitV p M c φ
    let W := rightUnitW p M c φ
    let κ : ℝ := (geomWeight p L / ((p : ℝ) + 1) ^ 2) *
      min ((Real.sin (Real.pi / (M : ℝ))) ^ 2) (‖φ - 1‖ ^ 2)
    -- (1) Exact p, φ-independent additive commutator V * Wᴴ = T_{2⁻¹ c}
    (V * W.conjTranspose = shiftPermMat M ((2 : ZMod M)⁻¹ * (c : ZMod M))) ∧
    -- (2) Exact V_0 ⊕ V_⊥ spectral lower bound on ‖(V - 1) v‖² + ‖(W - 1) v‖²
    (∀ v : ZMod M → ℂ,
      2 * min ((Real.sin (Real.pi / (M : ℝ))) ^ 2) (‖φ - 1‖ ^ 2) * l2NormSq v ≤
        l2NormSq (Matrix.mulVec (V - 1) v) + l2NormSq (Matrix.mulVec (W - 1) v)) ∧
    -- (3) Universal k = 2 quantitative L²(π_p) Poincaré theorem (2× sharper than [KU3]!)
    (∀ f : Fin L × ZMod M → ℂ,
      l2PiNormSq p L M (Matrix.mulVec (markovOpQMat p L M c φ ^ 2) f) ≤
        (1 / (1 + κ)) * l2PiNormSq p L M f) ∧
    -- (4) Strict contraction < 1 for EVERY φ ≠ 1 (ZERO L_p-step walk, incl. Lock A!)
    (φ ≠ 1 → 0 < κ ∧ 1 / (1 + κ) < 1) ∧
    -- (5) Root-of-unity specialization dominating [KU3] by 2×
    (∀ (L' : ℕ) (r : ℕ), 2 ≤ L' → ¬ L' ∣ r →
      4 * (Real.sin (Real.pi / (L' : ℝ))) ^ 2 ≤
        ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (L' : ℂ)) - 1‖ ^ 2) := by
  dsimp only
  have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop).1.symm
  have hMpos : 0 < M := NeZero.pos M
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hφ_mul : φ * star φ = 1 := by rw [Complex.star_def, Complex.mul_conj', hφ]; norm_num
  have hcomm : leftUnitV p M c φ * (rightUnitW p M c φ).conjTranspose =
      shiftPermMat M ((2 : ZMod M)⁻¹ * (c : ZMod M)) := by
    rw [leftV_mul_rightW_conj_eq_shift_b23 hcop c φ φ, hφ_mul, one_smul]
  -- Helper: V and W fix constant vectors up to φ, and preserve zero-sum vectors!
  have hV_const : ∀ α : ℂ, Matrix.mulVec (leftUnitV p M c φ) (fun _ => α) = fun _ => φ * α := by
    intro α; ext n
    have hU2h_const : Matrix.mulVec (doublingPermMat M).conjTranspose (fun _ => α) = fun _ => α := by
      have hU2_const : Matrix.mulVec (doublingPermMat M) (fun _ => α) = fun _ => α := by
        ext m; simp [Matrix.mulVec, dotProduct, doublingPermMat]
      have h1 := congrArg (Matrix.mulVec (doublingPermMat M).conjTranspose) hU2_const
      rw [Matrix.mulVec_mulVec, (doublingPermMat_unitary_b23 hcop2).2.1, Matrix.one_mulVec] at h1
      exact h1.symm
    have hUo_const : Matrix.mulVec (oddBranchPermMat p M c) (fun _ => α) = fun _ => α := by
      ext m; simp [Matrix.mulVec, dotProduct, oddBranchPermMat]
    unfold leftUnitV
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hU2h_const, hUo_const]
    simp
  have hW_const : ∀ α : ℂ, Matrix.mulVec (rightUnitW p M c φ) (fun _ => α) = fun _ => φ * α := by
    intro α; ext n
    have hU2h_const : Matrix.mulVec (doublingPermMat M).conjTranspose (fun _ => α) = fun _ => α := by
      have hU2_const : Matrix.mulVec (doublingPermMat M) (fun _ => α) = fun _ => α := by
        ext m; simp [Matrix.mulVec, dotProduct, doublingPermMat]
      have h1 := congrArg (Matrix.mulVec (doublingPermMat M).conjTranspose) hU2_const
      rw [Matrix.mulVec_mulVec, (doublingPermMat_unitary_b23 hcop2).2.1, Matrix.one_mulVec] at h1
      exact h1.symm
    have hUo_const : Matrix.mulVec (oddBranchPermMat p M c) (fun _ => α) = fun _ => α := by
      ext m; simp [Matrix.mulVec, dotProduct, oddBranchPermMat]
    unfold rightUnitW
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hUo_const, hU2h_const]
    simp
  have hsum_unit : ∀ (U : Matrix (ZMod M) (ZMod M) ℂ),
      (Matrix.mulVec U.conjTranspose (fun _ => (1 : ℂ)) = fun _ => star φ) →
      ∀ w : ZMod M → ℂ, (∑ n : ZMod M, w n = 0) → ∑ n : ZMod M, Matrix.mulVec U w n = 0 := by
    intro U hU w hw
    have h1 : ∑ n : ZMod M, Matrix.mulVec U w n =
        ∑ m : ZMod M, star (Matrix.mulVec U.conjTranspose (fun _ => (1 : ℂ)) m) * w m := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [star_mul, star_one, one_mul, Matrix.conjTranspose_apply, star_star]
    rw [h1, hU]
    simp only [star_star, ← Finset.mul_sum, hw, mul_zero]
  have hVh_1 : Matrix.mulVec (leftUnitV p M c φ).conjTranspose (fun _ => (1 : ℂ)) = fun _ => star φ := by
    have h1 := congrArg (Matrix.mulVec (leftUnitV p M c φ).conjTranspose) (hV_const 1)
    rw [Matrix.mulVec_mulVec, (leftUnitV_rightUnitW_unitary_b23 hcop c hφ).1.2.1, Matrix.one_mulVec] at h1
    have h2 : Matrix.mulVec (leftUnitV p M c φ).conjTranspose (fun _ => φ * 1) =
        φ • Matrix.mulVec (leftUnitV p M c φ).conjTranspose (fun _ => (1 : ℂ)) := by
      rw [← Matrix.mulVec_smul]; congr 1
    rw [h2] at h1
    ext n
    have hn := congrArg (fun x => star φ * x) (congrFun h1 n)
    simp only [Pi.smul_apply, smul_eq_mul] at hn
    have hφs : star φ * φ = 1 := by rw [mul_comm]; exact hφ_mul
    linear_combination -hn - Matrix.mulVec (leftUnitV p M c φ).conjTranspose (fun _ => (1 : ℂ)) n * hφs
  have hWh_1 : Matrix.mulVec (rightUnitW p M c φ).conjTranspose (fun _ => (1 : ℂ)) = fun _ => star φ := by
    have h1 := congrArg (Matrix.mulVec (rightUnitW p M c φ).conjTranspose) (hW_const 1)
    rw [Matrix.mulVec_mulVec, (leftUnitV_rightUnitW_unitary_b23 hcop c hφ).2.2.1, Matrix.one_mulVec] at h1
    have h2 : Matrix.mulVec (rightUnitW p M c φ).conjTranspose (fun _ => φ * 1) =
        φ • Matrix.mulVec (rightUnitW p M c φ).conjTranspose (fun _ => (1 : ℂ)) := by
      rw [← Matrix.mulVec_smul]; congr 1
    rw [h2] at h1
    ext n
    have hn := congrArg (fun x => star φ * x) (congrFun h1 n)
    simp only [Pi.smul_apply, smul_eq_mul] at hn
    have hφs : star φ * φ = 1 := by rw [mul_comm]; exact hφ_mul
    linear_combination -hn - Matrix.mulVec (rightUnitW p M c φ).conjTranspose (fun _ => (1 : ℂ)) n * hφs
  -- Helper: Pythagoras on V_0 ⊕ V_⊥ for any constant v0 and zero-sum v1!
  have hpyth : ∀ (α : ℂ) (w : ZMod M → ℂ), (∑ n : ZMod M, w n = 0) →
      l2NormSq ((fun _ => α) + w) = l2NormSq (fun _ : ZMod M => α) + l2NormSq w := by
    intro α w hw
    unfold l2NormSq
    have hpt : ∀ n : ZMod M, ‖α + w n‖ ^ 2 = ‖α‖ ^ 2 + ‖w n‖ ^ 2 + 2 * (star α * w n).re :=
      fun n => norm_add_sq_complex_b23 α (w n)
    simp only [Pi.add_apply]
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcross : ∑ n : ZMod M, (star α * w n).re = 0 := by
      rw [← Complex.re_sum, ← Finset.mul_sum, hw, mul_zero, Complex.zero_re]
    rw [hcross]; ring
  -- (2) Prove exact V_0 ⊕ V_⊥ lower bound!
  have hspec_lb : ∀ v : ZMod M → ℂ,
      2 * min ((Real.sin (Real.pi / (M : ℝ))) ^ 2) (‖φ - 1‖ ^ 2) * l2NormSq v ≤
        l2NormSq (Matrix.mulVec (leftUnitV p M c φ - 1) v) +
        l2NormSq (Matrix.mulVec (rightUnitW p M c φ - 1) v) := by
    intro v
    let α : ℂ := (∑ n : ZMod M, v n) / (M : ℂ)
    let v0 : ZMod M → ℂ := fun _ => α
    let v1 : ZMod M → ℂ := v - v0
    have hv1_sum : ∑ n : ZMod M, v1 n = 0 := by
      dsimp only [v1, v0, α]
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        ZMod.card, nsmul_eq_mul]
      field_simp [hMne]; ring
    have hv_eq : v = v0 + v1 := by ext n; dsimp only [v1]; simp
    have hnv : l2NormSq v = l2NormSq v0 + l2NormSq v1 := by rw [hv_eq]; exact hpyth α v1 hv1_sum
    have hVv_eq : l2NormSq (Matrix.mulVec (leftUnitV p M c φ - 1) v) =
        ‖φ - 1‖ ^ 2 * l2NormSq v0 + l2NormSq (Matrix.mulVec (leftUnitV p M c φ - 1) v1) := by
      rw [hv_eq, Matrix.mulVec_add]
      have hVv0 : Matrix.mulVec (leftUnitV p M c φ - 1) v0 = fun _ => (φ - 1) * α := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, hV_const α]; ext n; simp; ring
      have hVv1_sum : ∑ n : ZMod M, Matrix.mulVec (leftUnitV p M c φ - 1) v1 n = 0 := by
        simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Finset.sum_sub_distrib,
          hsum_unit _ hVh_1 v1 hv1_sum, hv1_sum, sub_self]
      rw [hVv0, hpyth ((φ - 1) * α) _ hVv1_sum]
      congr 1
      unfold l2NormSq; simp only [v0, norm_mul, mul_pow, ← Finset.mul_sum]
    have hWv_eq : l2NormSq (Matrix.mulVec (rightUnitW p M c φ - 1) v) =
        ‖φ - 1‖ ^ 2 * l2NormSq v0 + l2NormSq (Matrix.mulVec (rightUnitW p M c φ - 1) v1) := by
      rw [hv_eq, Matrix.mulVec_add]
      have hWv0 : Matrix.mulVec (rightUnitW p M c φ - 1) v0 = fun _ => (φ - 1) * α := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, hW_const α]; ext n; simp; ring
      have hWv1_sum : ∑ n : ZMod M, Matrix.mulVec (rightUnitW p M c φ - 1) v1 n = 0 := by
        simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Finset.sum_sub_distrib,
          hsum_unit _ hWh_1 v1 hv1_sum, hv1_sum, sub_self]
      rw [hWv0, hpyth ((φ - 1) * α) _ hWv1_sum]
      congr 1
      unfold l2NormSq; simp only [v0, norm_mul, mul_pow, ← Finset.mul_sum]
    have hv1_lb : 2 * (Real.sin (Real.pi / (M : ℝ))) ^ 2 * l2NormSq v1 ≤
        l2NormSq (Matrix.mulVec (leftUnitV p M c φ - 1) v1) +
        l2NormSq (Matrix.mulVec (rightUnitW p M c φ - 1) v1) := by
      have hd1 : Nat.gcd c.natAbs M = 1 := hcopC
      have hdft := shift_vfree_dft_lower_bound_b23 hcop2 c hM2 (by omega) v1 (fun n => by
        simp only [hd1, Nat.mod_one, ↓reduceIte]; exact hv1_sum)
      dsimp only at hdft
      simp only [hd1, Nat.cast_one, mul_one] at hdft
      have h2VW := shift_commutator_le_two_VW_b23 hcop c hφ hφ v1
      rw [hφ_mul, one_smul] at h2VW
      linarith
    rw [hVv_eq, hWv_eq, hnv]
    have hmin1 := min_le_left ((Real.sin (Real.pi / (M : ℝ))) ^ 2) (‖φ - 1‖ ^ 2)
    have hmin2 := min_le_right ((Real.sin (Real.pi / (M : ℝ))) ^ 2) (‖φ - 1‖ ^ 2)
    have h0nn := l2NormSq_nonneg_b23 v0
    have h1nn := l2NormSq_nonneg_b23 v1
    nlinarith [mul_le_mul_of_nonneg_right hmin2 h0nn, mul_le_mul_of_nonneg_right hmin1 h1nn]
  refine ⟨hcomm, hspec_lb, fun f => ?_, fun hφne => ?_, fun L' r hL' hndvd => ?_⟩
  · -- (3) Universal k = 2 quantitative L²(π_p) Poincaré bound via 5-line engine!
    let β : ℝ := 2 * min ((Real.sin (Real.pi / (M : ℝ))) ^ 2) (‖φ - 1‖ ^ 2)
    have hβ_nn : 0 ≤ β := by
      dsimp only [β]; exact mul_nonneg (by norm_num) (le_min (sq_nonneg _) (sq_nonneg _))
    have hgap : ∀ h : Fin L × ZMod M → ℂ, True →
        β * l2NormSq h ≤
          (∑ j : Fin L, l2NormSq (Matrix.mulVec (leftUnitV p M c φ - 1) (fun n => h (j, n)))) +
          (∑ j : Fin L, l2NormSq (Matrix.mulVec (rightUnitW p M c φ - 1) (fun n => h (j, n)))) := by
      intro h _
      have hsplit : l2NormSq h = ∑ j : Fin L, l2NormSq (fun n => h (j, n)) := by
        unfold l2NormSq; rw [Fintype.sum_prod_type]
      rw [hsplit, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => hspec_lb (fun n => h (j, n))
    let y : Fin L × ZMod M → ℂ := fun x => ((sqrtPiVec p L x.1 : ℝ) : ℂ) * f x
    have hy_eq : l2NormSq y = l2PiNormSq p L M f := by
      unfold l2NormSq l2PiNormSq
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [y]; simp only [norm_mul, mul_pow, Complex.norm_real]
      unfold sqrtPiVec
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (le_of_lt (piFiber_pos_b23 (p := p) (L := L) (by omega) (by omega) x.1))]
    have hQ2_eq : l2PiNormSq p L M (Matrix.mulVec (markovOpQMat p L M c φ ^ 2) f) =
        l2NormSq (Matrix.mulVec (symmMarkovSMat p L M c φ * symmMarkovSMat p L M c φ) y) := by
      rw [l2PiNormSq_pow_eq_symm_b23 (by omega) (by omega) c φ 2 f, sq]
    have h5 := five_line_two_step_poincare_engine_b23 hp hL hcop c hφ hφ (fun _ => True)
      (fun _ _ => trivial) β hβ_nn hgap y trivial
    have hκ_eq : arrowheadPsdConst p L * β =
        geomWeight p L / ((p : ℝ) + 1) ^ 2 * min ((Real.sin (Real.pi / (M : ℝ))) ^ 2) (‖φ - 1‖ ^ 2) := by
      unfold arrowheadPsdConst; dsimp only [β]
      have hp1 : ((p : ℝ) + 1) ^ 2 ≠ 0 := by positivity
      field_simp [hp1]
    rw [hκ_eq] at h5
    rwa [hQ2_eq, ← hy_eq]
  · -- (4) Strict positivity of κ and 1 / (1 + κ) < 1 whenever φ ≠ 1!
    have hsin_pos : 0 < Real.sin (Real.pi / (M : ℝ)) := by
      refine Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by positivity)) ?_
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (M : ℝ))]
      have hM2r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
      nlinarith [Real.pi_pos]
    have hφ_pos : 0 < ‖φ - 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hφne))
    have hκ_pos : 0 < geomWeight p L / ((p : ℝ) + 1) ^ 2 *
        min ((Real.sin (Real.pi / (M : ℝ))) ^ 2) (‖φ - 1‖ ^ 2) :=
      mul_pos (div_pos (geomWeight_pos_b23 (by omega) L) (by positivity))
        (lt_min (sq_pos_of_pos hsin_pos) hφ_pos)
    refine ⟨hκ_pos, ?_⟩
    rw [div_lt_one (by linarith)]; linarith
  · -- (5) Root-of-unity specialization dominating [KU3] by 2×!
    have hL'pos : 0 < L' := by omega
    have hr_mod_pos : 1 ≤ r % L' := by
      have hne : r % L' ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
      omega
    have hr_mod_le : r % L' ≤ L' - 1 := by
      have := Nat.mod_lt r hL'pos; omega
    have hper : Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (L' : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((r % L' : ℕ) : ℂ) / (L' : ℂ)) := by
      have hdiv : (r : ℂ) = (L' : ℂ) * ((r / L' : ℕ) : ℂ) + ((r % L' : ℕ) : ℂ) := by
        have h := congrArg (Nat.cast : ℕ → ℂ) (Nat.div_add_mod r L').symm
        simpa [Nat.cast_add, Nat.cast_mul] using h
      have hL'ne : (L' : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have hexp : 2 * Real.pi * Complex.I * (r : ℂ) / (L' : ℂ) =
          2 * Real.pi * Complex.I * ((r % L' : ℕ) : ℂ) / (L' : ℂ) +
            ((r / L' : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hdiv]; field_simp [hL'ne]; ring
      rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    rw [hper]
    have hθ : 2 * Real.pi * Complex.I * ((r % L' : ℕ) : ℂ) / (L' : ℂ) =
        ((2 * (Real.pi * ((r % L' : ℕ) : ℝ) / (L' : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hθ, norm_exp_two_mul_I_sub_one_sq_b23]
    have ha0 : 0 ≤ Real.pi / (L' : ℝ) := by positivity
    have ha_le : Real.pi / (L' : ℝ) ≤ Real.pi / 2 := by
      have h2L : (2 : ℝ) ≤ (L' : ℝ) := by exact_mod_cast hL'
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (L' : ℝ)) (by norm_num : (0 : ℝ) < 2)]
      nlinarith [Real.pi_pos]
    have hab : Real.pi / (L' : ℝ) ≤ Real.pi * ((r % L' : ℕ) : ℝ) / (L' : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((r % L' : ℕ) : ℝ) := by exact_mod_cast hr_mod_pos
      exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) (by positivity)
    have hb_le : Real.pi * ((r % L' : ℕ) : ℝ) / (L' : ℝ) ≤ Real.pi - Real.pi / (L' : ℝ) := by
      have h1 : ((r % L' : ℕ) : ℝ) ≤ (L' : ℝ) - 1 := by
        have : r % L' + 1 ≤ L' := by omega
        have hcast : ((r % L' : ℕ) : ℝ) + 1 ≤ (L' : ℝ) := by exact_mod_cast this
        linarith
      have hrew : Real.pi - Real.pi / (L' : ℝ) = Real.pi * ((L' : ℝ) - 1) / (L' : ℝ) := by
        have hne : (L' : ℝ) ≠ 0 := by positivity
        field_simp [hne]
      rw [hrew]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (le_of_lt Real.pi_pos)) (by positivity)
    have hsin_le := sin_ge_sin_of_mem_Icc_b23 ha0 ha_le hab hb_le
    have hsin_nn : 0 ≤ Real.sin (Real.pi / (L' : ℝ)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi ha0 (by linarith [Real.pi_pos])
    have hsq := sq_le_sq' (by linarith) hsin_le
    nlinarith

/-! ## §4. Universal `V_free(M - d)` `k = 2` Quantitative `L²(π_p)` Poincaré (EVEN `φ = 1` `1D`!), Mechanism B Breaking (`∀ φ₀ ≠ φ₁`, EVEN `c = 0`!), & Sharp Lock B Converse (`[KU3]` + `[KT3A]` + `[KV3]`) -/

/-- Helper: exact `P_quot(d)` commutation with `S(φ)` (for EVERY `d ∣ M`, `c : ℤ`, `φ : ℂ`). -/
private theorem quotProj_comm_S_b23 {p L M d : ℕ} [NeZero L] [NeZero M]
    (hcop : Nat.Coprime M (2 * p)) (hM : d ∣ M) (c : ℤ) (φ : ℂ) :
    quotProjMat L M d * symmMarkovSMat p L M c φ =
      symmMarkovSMat p L M c φ * quotProjMat L M d := by
  have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop).1.symm
  have hcopP : Nat.Coprime p M := (Nat.coprime_mul_iff_right.1 hcop).2.symm
  have hmod_iff : ∀ a b : ZMod M, a.val % d = b.val % d ↔
      ZMod.castHom hM (ZMod d) a = ZMod.castHom hM (ZMod d) b := fun a b => by
    have ha : ZMod.castHom hM (ZMod d) a = (a.val : ZMod d) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val a]
      exact map_natCast (ZMod.castHom hM (ZMod d)) a.val
    have hb : ZMod.castHom hM (ZMod d) b = (b.val : ZMod d) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val b]
      exact map_natCast (ZMod.castHom hM (ZMod d)) b.val
    rw [ha, hb, ZMod.natCast_eq_natCast_iff']
  let Pd : Matrix (ZMod M) (ZMod M) ℂ :=
    fun n m => if n.val % d = m.val % d then ((d : ℝ) / (M : ℝ) : ℂ) else 0
  have haff : ∀ (α : ZMod M), IsUnit α → ∀ (β : ZMod M),
      let Uσ : Matrix (ZMod M) (ZMod M) ℂ := fun n m => if m = α * n + β then 1 else 0
      Pd * Uσ = Uσ * Pd := by
    intro α hα β Uσ
    rcases hα with ⟨uα, rfl⟩
    let π : ZMod M →+* ZMod d := ZMod.castHom hM (ZMod d)
    have hπ_aff : ∀ a b : ZMod M, π ((uα : ZMod M) * a + β) = π ((uα : ZMod M) * b + β) ↔ π a = π b := by
      intro a b
      simp only [map_add, map_mul, add_left_inj]
      constructor
      · intro h
        have hmul := congrArg (fun x => π (uα⁻¹ : (ZMod M)ˣ) * x) h
        simp only [← mul_assoc, ← map_mul, Units.inv_mul, one_mul] at hmul
        exact hmul
      · intro h; rw [h]
    ext n m
    rw [Matrix.mul_apply, Matrix.mul_apply]
    let a0 : ZMod M := (uα⁻¹ : (ZMod M)ˣ) * (m - β)
    have ha0_iff : ∀ a : ZMod M, m = (uα : ZMod M) * a + β ↔ a = a0 := fun a => by
      constructor
      · intro h
        have h1 : m - β = (uα : ZMod M) * a := by rw [h]; ring
        dsimp only [a0]; rw [h1, ← mul_assoc, Units.inv_mul, one_mul]
      · intro h; subst h; dsimp only [a0]
        rw [← mul_assoc, Units.mul_inv, one_mul]; ring
    rw [Finset.sum_eq_single a0, Finset.sum_eq_single ((uα : ZMod M) * n + β)]
    · dsimp only [Pd, Uσ]
      simp only [↓reduceIte, mul_one, one_mul, ha0_iff a0]
      have hcond : n.val % d = a0.val % d ↔ ((uα : ZMod M) * n + β).val % d = m.val % d := by
        rw [hmod_iff, hmod_iff]
        have hm_eq : m = (uα : ZMod M) * a0 + β := (ha0_iff a0).2 rfl
        rw [hm_eq]; exact (hπ_aff n a0).symm
      by_cases hc : n.val % d = a0.val % d
      · have hc' := hcond.1 hc; simp [hc, hc']
      · have hc' : ¬ ((uα : ZMod M) * n + β).val % d = m.val % d := fun h => hc (hcond.2 h)
        simp [hc, hc']
    · intro a _ ha; dsimp only [Uσ]; simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha
      have hne : m ≠ (uα : ZMod M) * a + β := fun h => ha ((ha0_iff a).1 h)
      dsimp only [Uσ]; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hPd_U2 : Pd * doublingPermMat M = doublingPermMat M * Pd := by
    have h1 := haff (2 : ZMod M) (isUnit_natCast_of_coprime_b23 hcop2) 0
    have hU2_eq : doublingPermMat M = fun n m => if m = (2 : ZMod M) * n + 0 then 1 else 0 := by
      ext n m; simp [doublingPermMat]
    rw [hU2_eq]; exact h1
  have hPd_Uo : Pd * oddBranchPermMat p M c = oddBranchPermMat p M c * Pd := by
    have h2u : IsUnit (2 : ZMod M) := isUnit_natCast_of_coprime_b23 hcop2
    have hpu : IsUnit (p : ZMod M) := isUnit_natCast_of_coprime_b23 hcopP
    have hpinv : IsUnit ((p : ZMod M)⁻¹) := by
      rcases hpu with ⟨up, hup⟩
      exact ⟨up⁻¹, by rw [← hup]; exact (ZMod.inv_coe_unit up).symm⟩
    have h1 := haff ((p : ZMod M)⁻¹ * 2) (hpinv.mul h2u) (-((p : ZMod M)⁻¹ * (c : ZMod M)))
    have hUo_eq : oddBranchPermMat p M c =
        fun n m => if m = ((p : ZMod M)⁻¹ * 2) * n + -((p : ZMod M)⁻¹ * (c : ZMod M)) then 1 else 0 := by
      ext n m; unfold oddBranchPermMat
      have : (p : ZMod M)⁻¹ * (2 * n - (c : ZMod M)) =
          ((p : ZMod M)⁻¹ * 2) * n + -((p : ZMod M)⁻¹ * (c : ZMod M)) := by ring
      rw [this]
    rw [hUo_eq]; exact h1
  let fD : Fin L → Fin L → ℂ := fun j k =>
    ((Real.sqrt (piFiber p L j) / Real.sqrt (piFiber p L k) : ℝ) : ℂ) *
      (if j.val = 0 then (if k.val = L - 1 then (geomWeight p L : ℂ) else 0)
       else (if k.val = j.val - 1 then 1 else 0))
  let fO : Fin L → Fin L → ℂ := fun j k =>
    ((Real.sqrt (piFiber p L j) / Real.sqrt (piFiber p L k) : ℝ) : ℂ) *
      (if j.val = 0 then (φ / ((p : ℂ) + 1)) * (geomWeight p k.val : ℂ) else 0)
  have hS_split : ∀ j k : Fin L, ∀ n m : ZMod M,
      symmMarkovSMat p L M c φ (j, n) (k, m) =
        fD j k * doublingPermMat M n m + fO j k * oddBranchPermMat p M c n m := fun j k n m => by
    unfold symmMarkovSMat markovOpQMat
    dsimp only [fD, fO]
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceIte]
      by_cases hk : k.val = L - 1 <;> simp [hk] <;> ring
    · simp only [hj, ↓reduceIte, mul_zero, zero_mul, add_zero]
      by_cases hk : k.val = j.val - 1 <;> simp [hk]
  ext ⟨j, n⟩ ⟨k, m⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j, Finset.sum_eq_single k]
  · have hL_eq : ∑ a : ZMod M, quotProjMat L M d (j, n) (j, a) * symmMarkovSMat p L M c φ (j, a) (k, m) =
        fD j k * (Pd * doublingPermMat M) n m + fO j k * (Pd * oddBranchPermMat p M c) n m := by
      simp_rw [hS_split, mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hPeq : quotProjMat L M d (j, n) (j, a) = Pd n a := by simp [quotProjMat, Pd]
        rw [hPeq]; ring
      · rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hPeq : quotProjMat L M d (j, n) (j, a) = Pd n a := by simp [quotProjMat, Pd]
        rw [hPeq]; ring
    have hR_eq : ∑ a : ZMod M, symmMarkovSMat p L M c φ (j, n) (k, a) * quotProjMat L M d (k, a) (k, m) =
        fD j k * (doublingPermMat M * Pd) n m + fO j k * (oddBranchPermMat p M c * Pd) n m := by
      simp_rw [hS_split, add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hPeq : quotProjMat L M d (k, a) (k, m) = Pd a m := by simp [quotProjMat, Pd]
        rw [hPeq]; ring
      · rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hPeq : quotProjMat L M d (k, a) (k, m) = Pd a m := by simp [quotProjMat, Pd]
        rw [hPeq]; ring
    rw [hL_eq, hR_eq, hPd_U2, hPd_Uo]
  · intro u _ huk; refine Finset.sum_eq_zero fun a _ => by simp [quotProjMat, huk]
  · intro h; exact absurd (Finset.mem_univ k) h
  · intro u _ huj; refine Finset.sum_eq_zero fun a _ => by simp [quotProjMat, Ne.symm huj]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- **§4 (`[KU3]` + `[KT3A]` + `[KV3]`): Universal All-Prime `k = 2` Quantitative `L²(π_p)` Poincaré
Theorem on `V_free(M - d)` (EVEN AT `φ = 1` [`1D`]!), Complete Mechanism B Breaking (`∀ φ₀ ≠ φ₁`,
EVEN AT `c = 0`!), & Sharp Partial Lock B Necessity Falsification (`B_3(-5), M = 35, φ = -1`).**

For EVERY `p ≥ 2`, `L ≥ 2`, `M ≥ 2` with `gcd(M, 2 p) = 1`, `c : ℤ`, `d := Nat.gcd c.natAbs M`,
and ANY `φ, φ₀, φ₁ : ℂ` with `‖φ‖ = ‖φ₀‖ = ‖φ₁‖ = 1`:
1. **Universal `V_free(M - d)` `k = 2` Quantitative `L²(π_p)` Poincaré Gap (EVEN AT `φ = 1` `1D`!!)**:
   Whenever `d < M`, setting `κ_free := (q^L / (p + 1)²) sin²(π d / M)`:
   `0 < κ_free`, `1 / (1 + κ_free) < 1`, AND for EVERY `f` with `P_quot(d) *ᵥ f = 0`:
   $$\big\|Q_{p, L, M, c}(\varphi)^2 f\big\|_{L^2(\pi_p)}^2 \;\le\; \frac{1}{1 + \kappa_{\mathrm{free}}}\,\|f\|_{L^2(\pi_p)}^2!$$
   (At `d = 1, φ = 1`: unconditional `1D` `k = 2` Poincaré gap on `V_⊥` for ALL `px + c`, including
   `3x + 1` for every odd `M ≥ 3` AND `7x + 1` Lock A `(7, 3)`!)
2. **Complete Mechanism B Breaking for ALL `φ₀ ≠ φ₁` on `V_quot(d)` (EVEN AT `c = 0`, `d = M`!!)**:
   For EVERY divisor `d' ∣ M` with `d' ∣ c.natAbs` (`1 ≤ d'`), setting
   `κ_B := (q^L / (4 (p + 1)²)) ‖φ₀ - φ₁‖²`:
   for EVERY `f` with `P_quot(d') *ᵥ f = f`:
   $$\big\|Q(\varphi_1)\,Q(\varphi_0)\, f\big\|_{L^2(\pi_p)}^2 \;\le\; \frac{1}{1 + \kappa_B}\,\|f\|_{L^2(\pi_p)}^2,$$
   with STRICT contraction `1 / (1 + κ_B) < 1` whenever `φ₀ ≠ φ₁`!
3. **Sharp Necessity Falsification (`[KT3A]`)**:
   At `B_3(-5)` (`p = 3, L = 2, M = 35, c = -5, d = 5, φ = -1`), `f_alt = partialLockBAltVec35` is
   nonzero, lies in `V_quot(5) ∩ V_⊥`, and satisfies `Q(-1) *ᵥ f_alt = -f_alt` AND
   `Q(-1)² *ᵥ f_alt = f_alt` (`l2PiNormSq ((Q(-1)²) *ᵥ f_alt) = l2PiNormSq f_alt > 0`),
   proving `V_free(M - d)` restriction at `φ₀ = φ₁` is SHARP! -/
theorem universal_all_prime_two_step_quantitative_l2pi_poincare_vfree_and_lockB_converse
    (p L M : ℕ) [NeZero L] [NeZero M] (hp : 2 ≤ p) (hL : 2 ≤ L) (hM2 : 2 ≤ M)
    (hcop : Nat.Coprime M (2 * p)) (c : ℤ)
    (φ φ₀ φ₁ : ℂ) (hφ : ‖φ‖ = 1) (hφ₀ : ‖φ₀‖ = 1) (hφ₁ : ‖φ₁‖ = 1) :
    let d := Nat.gcd c.natAbs M
    let κfree : ℝ := (geomWeight p L / ((p : ℝ) + 1) ^ 2) *
      (Real.sin (Real.pi * (d : ℝ) / (M : ℝ))) ^ 2
    let κB : ℝ := (geomWeight p L / (4 * ((p : ℝ) + 1) ^ 2)) * ‖φ₀ - φ₁‖ ^ 2
    -- (1) Universal V_free(M - d) k = 2 quantitative L²(π_p) Poincaré gap (for ALL ‖φ‖ = 1, incl. φ = 1!)
    (d < M →
      0 < κfree ∧ 1 / (1 + κfree) < 1 ∧
      ∀ f : Fin L × ZMod M → ℂ,
        Matrix.mulVec (quotProjMat L M d) f = 0 →
        l2PiNormSq p L M (Matrix.mulVec (markovOpQMat p L M c φ ^ 2) f) ≤
          (1 / (1 + κfree)) * l2PiNormSq p L M f) ∧
    -- (2) Complete Mechanism B breaking for ALL φ₀ ≠ φ₁ on V_quot(d') (EVEN at c = 0, d' = M!)
    (∀ d' : ℕ, 1 ≤ d' → d' ∣ M → d' ∣ c.natAbs →
      (φ₀ ≠ φ₁ → 0 < κB ∧ 1 / (1 + κB) < 1) ∧
      ∀ f : Fin L × ZMod M → ℂ,
        Matrix.mulVec (quotProjMat L M d') f = f →
        l2PiNormSq p L M (Matrix.mulVec (markovOpQMat p L M c φ₁ * markovOpQMat p L M c φ₀) f) ≤
          (1 / (1 + κB)) * l2PiNormSq p L M f) ∧
    -- (3) Sharp Partial Lock B necessity falsification at B_3(-5), M = 35, d = 5, φ = -1
    (partialLockBAltVec35 (⟨0, by omega⟩, 1) ≠ 0 ∧
     Matrix.mulVec (quotProjMat 2 35 5) partialLockBAltVec35 = partialLockBAltVec35 ∧
     (∀ j : Fin 2, ∑ n : ZMod 35, partialLockBAltVec35 (j, n) = 0) ∧
     Matrix.mulVec (markovOpQMat 3 2 35 (-5) (-1)) partialLockBAltVec35 = -partialLockBAltVec35 ∧
     Matrix.mulVec (markovOpQMat 3 2 35 (-5) (-1) ^ 2) partialLockBAltVec35 = partialLockBAltVec35) := by
  dsimp only
  have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop).1.symm
  have hMpos : 0 < M := NeZero.pos M
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  -- Helper: D_{√π} commutes with P_quot(d')!
  have hP_D_comm : ∀ (d' : ℕ) (f : Fin L × ZMod M → ℂ),
      Matrix.mulVec (quotProjMat L M d') (fun x => ((sqrtPiVec p L x.1 : ℝ) : ℂ) * f x) =
        fun x => ((sqrtPiVec p L x.1 : ℝ) : ℂ) * Matrix.mulVec (quotProjMat L M d') f x := by
    intro d' f; ext ⟨j, n⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j, Finset.sum_eq_single j, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun m _ => by ring
    · intro k _ hkj; refine Finset.sum_eq_zero fun m _ => by simp [quotProjMat, Ne.symm hkj]
    · intro h; exact absurd (Finset.mem_univ j) h
    · intro k _ hkj; refine Finset.sum_eq_zero fun m _ => by simp [quotProjMat, Ne.symm hkj]
    · intro h; exact absurd (Finset.mem_univ j) h
  refine ⟨fun hd_lt => ?_, fun d' hd'1 hd'M hd'c => ?_, ?_⟩
  · -- (1) V_free(M - d) k = 2 Poincaré!
    set d := Nat.gcd c.natAbs M
    have hd_dvd_M : d ∣ M := Nat.gcd_dvd_right c.natAbs M
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_M hMpos
    have hsin_pos : 0 < Real.sin (Real.pi * (d : ℝ) / (M : ℝ)) := by
      refine Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos Real.pi_pos (by positivity)) (by positivity)) ?_
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (M : ℝ))]
      have hd_r : (d : ℝ) < (M : ℝ) := by exact_mod_cast hd_lt
      nlinarith [Real.pi_pos]
    have hκ_pos : 0 < geomWeight p L / ((p : ℝ) + 1) ^ 2 *
        (Real.sin (Real.pi * (d : ℝ) / (M : ℝ))) ^ 2 :=
      mul_pos (div_pos (geomWeight_pos_b23 (by omega) L) (by positivity)) (sq_pos_of_pos hsin_pos)
    refine ⟨hκ_pos, by rw [div_lt_one (by linarith)]; linarith, fun f hf0 => ?_⟩
    let Inv : (Fin L × ZMod M → ℂ) → Prop := fun y => Matrix.mulVec (quotProjMat L M d) y = 0
    have hInv : ∀ y, Inv y → Inv (Matrix.mulVec (symmMarkovSMat p L M c φ) y) := by
      intro y hy
      dsimp only [Inv] at hy ⊢
      rw [Matrix.mulVec_mulVec, quotProj_comm_S_b23 hcop hd_dvd_M c φ, ← Matrix.mulVec_mulVec, hy,
        Matrix.mulVec_zero]
    let β : ℝ := 2 * (Real.sin (Real.pi * (d : ℝ) / (M : ℝ))) ^ 2
    have hβ_nn : 0 ≤ β := by dsimp only [β]; positivity
    have hgap : ∀ h : Fin L × ZMod M → ℂ, Inv h →
        β * l2NormSq h ≤
          (∑ j : Fin L, l2NormSq (Matrix.mulVec (leftUnitV p M c φ - 1) (fun n => h (j, n)))) +
          (∑ j : Fin L, l2NormSq (Matrix.mulVec (rightUnitW p M c φ - 1) (fun n => h (j, n)))) := by
      intro h hh
      have hsplit : l2NormSq h = ∑ j : Fin L, l2NormSq (fun n => h (j, n)) := by
        unfold l2NormSq; rw [Fintype.sum_prod_type]
      rw [hsplit, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have hfree_j : ∀ n : ZMod M, ∑ m : ZMod M, (if n.val % d = m.val % d then h (j, m) else 0) = 0 := by
        intro n
        have hjn := congrFun hh (j, n)
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.zero_apply] at hjn
        rw [Finset.sum_eq_single j] at hjn
        · have hfact : ∑ m : ZMod M, quotProjMat L M d (j, n) (j, m) * h (j, m) =
              ((d : ℝ) / (M : ℝ) : ℂ) * ∑ m : ZMod M, (if n.val % d = m.val % d then h (j, m) else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by
              unfold quotProjMat
              by_cases hc : n.val % d = m.val % d <;> simp [hc]
          rw [hfact] at hjn
          have hcoef_ne : ((d : ℝ) / (M : ℝ) : ℂ) ≠ 0 :=
            div_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) (Complex.ofReal_ne_zero.2 (by positivity))
          exact (mul_eq_zero.1 hjn).resolve_left hcoef_ne
        · intro k _ hkj; refine Finset.sum_eq_zero fun m _ => by simp [quotProjMat, Ne.symm hkj]
        · intro h'; exact absurd (Finset.mem_univ j) h'
      have hdft := shift_vfree_dft_lower_bound_b23 hcop2 c hM2 hd_lt (fun n => h (j, n)) hfree_j
      have h2VW := shift_commutator_le_two_VW_b23 hcop c hφ hφ (fun n => h (j, n))
      have hφ_mul : φ * star φ = 1 := by rw [Complex.star_def, Complex.mul_conj', hφ]; norm_num
      rw [hφ_mul, one_smul] at h2VW
      dsimp only [β] at hdft ⊢
      linarith
    let y : Fin L × ZMod M → ℂ := fun x => ((sqrtPiVec p L x.1 : ℝ) : ℂ) * f x
    have hy_inv : Inv y := by dsimp only [Inv, y]; rw [hP_D_comm d f, hf0]; ext x; simp
    have hy_eq : l2NormSq y = l2PiNormSq p L M f := by
      unfold l2NormSq l2PiNormSq
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [y]; simp only [norm_mul, mul_pow, Complex.norm_real]
      unfold sqrtPiVec
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (le_of_lt (piFiber_pos_b23 (p := p) (L := L) (by omega) (by omega) x.1))]
    have hQ2_eq : l2PiNormSq p L M (Matrix.mulVec (markovOpQMat p L M c φ ^ 2) f) =
        l2NormSq (Matrix.mulVec (symmMarkovSMat p L M c φ * symmMarkovSMat p L M c φ) y) := by
      rw [l2PiNormSq_pow_eq_symm_b23 (by omega) (by omega) c φ 2 f, sq]
    have h5 := five_line_two_step_poincare_engine_b23 hp hL hcop c hφ hφ Inv hInv β hβ_nn hgap y hy_inv
    have hκ_eq : arrowheadPsdConst p L * β =
        geomWeight p L / ((p : ℝ) + 1) ^ 2 * (Real.sin (Real.pi * (d : ℝ) / (M : ℝ))) ^ 2 := by
      unfold arrowheadPsdConst; dsimp only [β]
      have hp1 : ((p : ℝ) + 1) ^ 2 ≠ 0 := by positivity
      field_simp [hp1]
    rw [hκ_eq] at h5
    rwa [hQ2_eq, ← hy_eq]
  · -- (2) Complete Mechanism B breaking on V_quot(d') for ALL φ₀ ≠ φ₁ (EVEN at c = 0, d' = M!)
    refine ⟨fun hne => ?_, fun f hfP => ?_⟩
    · have hκB_pos : 0 < geomWeight p L / (4 * ((p : ℝ) + 1) ^ 2) * ‖φ₀ - φ₁‖ ^ 2 :=
        mul_pos (div_pos (geomWeight_pos_b23 (by omega) L) (by positivity))
          (sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)))
      exact ⟨hκB_pos, by rw [div_lt_one (by linarith)]; linarith⟩
    · let Inv : (Fin L × ZMod M → ℂ) → Prop := fun y => Matrix.mulVec (quotProjMat L M d') y = y
      have hInv : ∀ y, Inv y → Inv (Matrix.mulVec (symmMarkovSMat p L M c φ₀) y) := by
        intro y hy
        dsimp only [Inv] at hy ⊢
        rw [Matrix.mulVec_mulVec, quotProj_comm_S_b23 hcop hd'M c φ₀, ← Matrix.mulVec_mulVec, hy]
      let β : ℝ := (1 / 2) * ‖φ₀ - φ₁‖ ^ 2
      have hβ_nn : 0 ≤ β := by dsimp only [β]; positivity
      have hgap : ∀ h : Fin L × ZMod M → ℂ, Inv h →
          β * l2NormSq h ≤
            (∑ j : Fin L, l2NormSq (Matrix.mulVec (leftUnitV p M c φ₀ - 1) (fun n => h (j, n)))) +
            (∑ j : Fin L, l2NormSq (Matrix.mulVec (rightUnitW p M c φ₁ - 1) (fun n => h (j, n)))) := by
        intro h hh
        have hsplit : l2NormSq h = ∑ j : Fin L, l2NormSq (fun n => h (j, n)) := by
          unfold l2NormSq; rw [Fintype.sum_prod_type]
        rw [hsplit, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        -- On V_quot(d'), h(j, n) depends ONLY on n.val % d', and d' ∣ c ⇒ T_Δ fixes h(j, ·) identically!
        have hmod_inv : ∀ n m : ZMod M, n.val % d' = m.val % d' → h (j, n) = h (j, m) := by
          intro n m hnm
          have hn := congrFun hh (j, n)
          have hm := congrFun hh (j, m)
          rw [← hn, ← hm]
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
          unfold quotProjMat; rw [hnm]
        let Δ : ZMod M := (2 : ZMod M)⁻¹ * (c : ZMod M)
        have hΔ_mod : ∀ n : ZMod M, (n + Δ).val % d' = n.val % d' := by
          intro n
          have hπ_eq : ZMod.castHom hd'M (ZMod d') (n + Δ) = ZMod.castHom hd'M (ZMod d') n := by
            rw [map_add]
            have hΔ0 : ZMod.castHom hd'M (ZMod d') Δ = 0 := by
              dsimp only [Δ]; rw [map_mul, map_intCast]
              have hc0 : (c : ZMod d') = 0 :=
                (ZMod.intCast_zmod_eq_zero_iff_dvd c d').2 (Int.natCast_dvd.2 hd'c)
              rw [hc0, mul_zero]
            rw [hΔ0, add_zero]
          have h1 : ZMod.castHom hd'M (ZMod d') (n + Δ) = ((n + Δ).val : ZMod d') := by
            conv_lhs => rw [← ZMod.natCast_zmod_val (n + Δ)]
            exact map_natCast (ZMod.castHom hd'M (ZMod d')) _
          have h2 : ZMod.castHom hd'M (ZMod d') n = (n.val : ZMod d') := by
            conv_lhs => rw [← ZMod.natCast_zmod_val n]
            exact map_natCast (ZMod.castHom hd'M (ZMod d')) _
          rw [h1, h2] at hπ_eq
          exact (ZMod.natCast_eq_natCast_iff' _ _ d').1 hπ_eq
        have hT_fix : Matrix.mulVec (shiftPermMat M Δ) (fun n => h (j, n)) = fun n => h (j, n) := by
          ext n
          simp only [Matrix.mulVec, dotProduct, shiftPermMat]
          rw [Finset.sum_eq_single (n + Δ)]
          · simp only [↓reduceIte, one_mul]; exact hmod_inv (n + Δ) n (hΔ_mod n)
          · intro m _ hm; simp [hm]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        have hshift_eq : l2NormSq (Matrix.mulVec ((φ₀ * star φ₁) • shiftPermMat M Δ - 1) (fun n => h (j, n))) =
            ‖φ₀ - φ₁‖ ^ 2 * l2NormSq (fun n => h (j, n)) := by
          have hvec : Matrix.mulVec ((φ₀ * star φ₁) • shiftPermMat M Δ - 1) (fun n => h (j, n)) =
              (φ₀ * star φ₁ - 1) • (fun n => h (j, n)) := by
            rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hT_fix]
            ext n; simp; ring
          rw [hvec]
          have hnorm_φ : ‖φ₀ * star φ₁ - 1‖ = ‖φ₀ - φ₁‖ := by
            have h1 : φ₀ * star φ₁ - 1 = (φ₀ - φ₁) * star φ₁ := by
              have hφ1_mul : φ₁ * star φ₁ = 1 := by rw [Complex.star_def, Complex.mul_conj', hφ₁]; norm_num
              linear_combination hφ1_mul
            rw [h1, norm_mul, norm_star, hφ₁, mul_one]
          unfold l2NormSq
          simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, hnorm_φ, ← Finset.mul_sum]
        have h2VW := shift_commutator_le_two_VW_b23 hcop c hφ₀ hφ₁ (fun n => h (j, n))
        rw [hshift_eq] at h2VW
        dsimp only [β]; linarith
      let y : Fin L × ZMod M → ℂ := fun x => ((sqrtPiVec p L x.1 : ℝ) : ℂ) * f x
      have hy_inv : Inv y := by dsimp only [Inv, y]; rw [hP_D_comm d' f, hfP]
      have hy_eq : l2NormSq y = l2PiNormSq p L M f := by
        unfold l2NormSq l2PiNormSq
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [y]; simp only [norm_mul, mul_pow, Complex.norm_real]
        unfold sqrtPiVec
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (le_of_lt (piFiber_pos_b23 (p := p) (L := L) (by omega) (by omega) x.1))]
      -- Relate Q(φ₁) * Q(φ₀) to S(φ₁) * S(φ₀) via D_{√π}!
      have hQ10_eq : l2PiNormSq p L M (Matrix.mulVec (markovOpQMat p L M c φ₁ * markovOpQMat p L M c φ₀) f) =
          l2NormSq (Matrix.mulVec (symmMarkovSMat p L M c φ₁ * symmMarkovSMat p L M c φ₀) y) := by
        have hD_Q : ∀ (ψ : ℂ) (g : Fin L × ZMod M → ℂ),
            Matrix.mulVec (symmMarkovSMat p L M c ψ) (fun x => ((sqrtPiVec p L x.1 : ℝ) : ℂ) * g x) =
              fun x => ((sqrtPiVec p L x.1 : ℝ) : ℂ) * Matrix.mulVec (markovOpQMat p L M c ψ) g x := by
          intro ψ g; ext ⟨j, n⟩
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ⟨k, m⟩ _ => ?_
          unfold symmMarkovSMat sqrtPiVec
          have hk_ne : ((Real.sqrt (piFiber p L k) : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.2 (ne_of_gt (Real.sqrt_pos.2 (piFiber_pos_b23 (p := p) (L := L) (by omega) (by omega) k)))
          push_cast; field_simp [hk_ne]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        dsimp only [y]
        rw [hD_Q φ₀ f, hD_Q φ₁]
        unfold l2PiNormSq l2NormSq
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [norm_mul, mul_pow, Complex.norm_real]
        unfold sqrtPiVec
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (le_of_lt (piFiber_pos_b23 (p := p) (L := L) (by omega) (by omega) x.1))]
      have h5 := five_line_two_step_poincare_engine_b23 hp hL hcop c hφ₀ hφ₁ Inv hInv β hβ_nn hgap y hy_inv
      have hκ_eq : arrowheadPsdConst p L * β =
          geomWeight p L / (4 * ((p : ℝ) + 1) ^ 2) * ‖φ₀ - φ₁‖ ^ 2 := by
        unfold arrowheadPsdConst; dsimp only [β]
        have hp1 : ((p : ℝ) + 1) ^ 2 ≠ 0 := by positivity
        field_simp [hp1]; ring
      rw [hκ_eq] at h5
      rwa [hQ10_eq, ← hy_eq]
  · -- (3) Sharp Partial Lock B witness at B_3(-5), M = 35, d = 5, φ = -1!
    have hne : partialLockBAltVec35 (⟨0, by omega⟩, 1) ≠ 0 := by
      unfold partialLockBAltVec35
      have h1 : (1 : ZMod 35).val % 5 = 1 := by decide
      simp [h1]
    have hmod_count : ∀ r : Fin 5,
        ∑ m : ZMod 35, (if m.val % 5 = r.val then (1 : ℂ) else 0) = 7 := by
      intro r
      have h7 : (Finset.univ.filter fun m : ZMod 35 => m.val % 5 = r.val).card = 7 := by
        revert r; decide
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, h7]; norm_num
    have hP5 : Matrix.mulVec (quotProjMat 2 35 5) partialLockBAltVec35 = partialLockBAltVec35 := by
      ext ⟨j, n⟩
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single j]
      · have hterm : ∀ m : ZMod 35,
            quotProjMat 2 35 5 (j, n) (j, m) * partialLockBAltVec35 (j, m) =
              (((5 : ℕ) : ℝ) / ((35 : ℕ) : ℝ) : ℂ) * partialLockBAltVec35 (j, n) *
                (if m.val % 5 = n.val % 5 then 1 else 0) := fun m => by
          unfold quotProjMat
          by_cases hm : m.val % 5 = n.val % 5
          · have hfeq : partialLockBAltVec35 (j, m) = partialLockBAltVec35 (j, n) := by
              unfold partialLockBAltVec35; simp [hm]
            rw [hm, hfeq]; simp only [and_self, ↓reduceIte, mul_one]
          · have hne' : n.val % 5 ≠ m.val % 5 := fun h => hm h.symm
            simp only [true_and, hm, hne', ↓reduceIte, zero_mul, mul_zero]
        simp_rw [hterm, ← Finset.mul_sum]
        have hcnt := hmod_count ⟨n.val % 5, Nat.mod_lt _ (by omega)⟩
        dsimp only at hcnt
        rw [hcnt]; push_cast; ring
      · intro k _ hkj; refine Finset.sum_eq_zero fun m _ => by simp [quotProjMat, Ne.symm hkj]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hperp : ∀ j : Fin 2, ∑ n : ZMod 35, partialLockBAltVec35 (j, n) = 0 := by
      intro j
      have hsplit : ∀ n : ZMod 35, partialLockBAltVec35 (j, n) =
          (if n.val % 5 = 1 then (1 : ℂ) else 0) + (if n.val % 5 = 4 then 1 else 0) -
          (if n.val % 5 = 2 then 1 else 0) - (if n.val % 5 = 3 then 1 else 0) := fun n => by
        unfold partialLockBAltVec35
        have hcases : n.val % 5 = 0 ∨ n.val % 5 = 1 ∨ n.val % 5 = 2 ∨ n.val % 5 = 3 ∨ n.val % 5 = 4 := by omega
        rcases hcases with hr | hr | hr | hr | hr <;> simp only [hr] <;> norm_num
      simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h1 := hmod_count ⟨1, by omega⟩
      have h4 := hmod_count ⟨4, by omega⟩
      have h2 := hmod_count ⟨2, by omega⟩
      have h3 := hmod_count ⟨3, by omega⟩
      dsimp only at h1 h4 h2 h3
      rw [h1, h4, h2, h3]; ring
    have hQ1 : Matrix.mulVec (markovOpQMat 3 2 35 (-5) (-1)) partialLockBAltVec35 = -partialLockBAltVec35 := by
      let fS : ZMod 35 → ℂ := fun n =>
        let r := n.val % 5
        if r = 1 ∨ r = 4 then 1 else if r = 2 ∨ r = 3 then -1 else 0
      have h2_flip : ∀ n : ZMod 35, fS (2 * n) = -fS n := by
        intro n
        have hmod : (2 * n).val % 5 = (2 * (n.val % 5)) % 5 := by
          revert n; decide
        dsimp only [fS]
        rw [hmod]
        have hcases : n.val % 5 = 0 ∨ n.val % 5 = 1 ∨ n.val % 5 = 2 ∨ n.val % 5 = 3 ∨ n.val % 5 = 4 := by omega
        rcases hcases with hr | hr | hr | hr | hr <;> simp only [hr] <;> norm_num
      have hodd_fix : ∀ n : ZMod 35, fS ((3 : ZMod 35)⁻¹ * (2 * n - ((-5 : ℤ) : ZMod 35))) = fS n := by
        have hinv3 : (3 : ZMod 35)⁻¹ = 12 := by
          have h12 : (3 : ZMod 35) * 12 = 1 := by decide
          have hcop3 : Nat.Coprime 3 35 := by decide
          rcases isUnit_natCast_of_coprime_b23 hcop3 with ⟨u3, hu3⟩
          have h3_eq : (3 : ZMod 35) = (u3 : ZMod 35) := by simpa using hu3.symm
          have h3_inv : (3 : ZMod 35)⁻¹ * (3 : ZMod 35) = 1 := by
            rw [h3_eq, ZMod.inv_coe_unit, Units.inv_mul]
          linear_combination 12 * h3_inv - (3 : ZMod 35)⁻¹ * h12
        have hm5 : ((-5 : ℤ) : ZMod 35) = 30 := by decide
        intro n
        have hmod : ((3 : ZMod 35)⁻¹ * (2 * n - ((-5 : ℤ) : ZMod 35))).val % 5 = (4 * (n.val % 5)) % 5 := by
          rw [hinv3, hm5]
          revert n; decide
        dsimp only [fS]
        rw [hmod]
        have hcases : n.val % 5 = 0 ∨ n.val % 5 = 1 ∨ n.val % 5 = 2 ∨ n.val % 5 = 3 ∨ n.val % 5 = 4 := by omega
        rcases hcases with hr | hr | hr | hr | hr <;> simp only [hr] <;> norm_num
      have hU2_act : ∀ n : ZMod 35, Matrix.mulVec (doublingPermMat 35) fS n = -fS n := fun n => by
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single (2 * n)]
        · simp [doublingPermMat, h2_flip n]
        · intro m _ hm; simp [doublingPermMat, hm]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hUo_act : ∀ n : ZMod 35, Matrix.mulVec (oddBranchPermMat 3 35 (-5)) fS n = fS n := fun n => by
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single ((3 : ZMod 35)⁻¹ * (2 * n - ((-5 : ℤ) : ZMod 35)))]
        · simp only [oddBranchPermMat, Nat.cast_ofNat, ↓reduceIte, one_mul, hodd_fix n]
        · intro m _ hm; simp only [oddBranchPermMat, Nat.cast_ofNat, hm, ↓reduceIte, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      ext ⟨j, n⟩
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.neg_apply]
      have hfeq : ∀ k : Fin 2, ∀ m : ZMod 35, partialLockBAltVec35 (k, m) = fS m := fun _ _ => rfl
      simp_rw [hfeq]
      fin_cases j
      · -- j = 0
        simp only [markovOpQMat, Fin.val_zero, ↓reduceIte, add_mul, Finset.sum_add_distrib, Fin.sum_univ_two]
        simp only [Fin.val_one, Nat.reduceSub, Nat.zero_ne_one, ↓reduceIte,
          zero_mul, Finset.sum_const_zero, zero_add]
        have ht1 : ∑ m : ZMod 35, (geomWeight 3 2 : ℂ) * doublingPermMat 35 n m * fS m =
            -(geomWeight 3 2 : ℂ) * fS n := by
          have h1 : ∑ m : ZMod 35, (geomWeight 3 2 : ℂ) * doublingPermMat 35 n m * fS m =
              (geomWeight 3 2 : ℂ) * Matrix.mulVec (doublingPermMat 35) fS n := by
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          rw [h1, hU2_act n]; ring
        have ht2 : ∀ t : ℕ, ∑ m : ZMod 35, (-1 / (((3 : ℕ) : ℂ) + 1)) * (geomWeight 3 t : ℂ) *
              oddBranchPermMat 3 35 (-5) n m * fS m =
            (-1 / (((3 : ℕ) : ℂ) + 1)) * (geomWeight 3 t : ℂ) * fS n := fun t => by
          have h1 : ∑ m : ZMod 35, (-1 / (((3 : ℕ) : ℂ) + 1)) * (geomWeight 3 t : ℂ) *
                oddBranchPermMat 3 35 (-5) n m * fS m =
              (-1 / (((3 : ℕ) : ℂ) + 1)) * (geomWeight 3 t : ℂ) * Matrix.mulVec (oddBranchPermMat 3 35 (-5)) fS n := by
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          rw [h1, hUo_act n]
        rw [ht1, ht2 0, ht2 1]
        have hq0 : geomWeight 3 0 = 1 := by unfold geomWeight; norm_num
        have hq1 : geomWeight 3 1 = 3 / 4 := by unfold geomWeight; norm_num
        have hq2 : geomWeight 3 2 = 9 / 16 := by unfold geomWeight; norm_num
        rw [hq0, hq1, hq2]; push_cast; ring
      · -- j = 1
        simp only [markovOpQMat, Fin.val_one, one_ne_zero, ↓reduceIte, Fin.sum_univ_two,
          Fin.val_zero, Nat.sub_self, zero_mul, Finset.sum_const_zero, add_zero]
        exact hU2_act n
    have hQ2 : Matrix.mulVec (markovOpQMat 3 2 35 (-5) (-1) ^ 2) partialLockBAltVec35 = partialLockBAltVec35 := by
      rw [sq, ← Matrix.mulVec_mulVec, hQ1, Matrix.mulVec_neg, hQ1, neg_neg]
    exact ⟨hne, hP5, hperp, hQ1, hQ2⟩

/-! ## §5. Exact `4`-Way CRT Orthogonal Decomposition (`M = M₁ M₂`) Commuting with Householder `U` and `S(φ)` (`[KT3B]`) -/

/-- Helper: exact fiber cardinality `M / d` on `ZMod M` for `d ∣ M`. -/
private theorem zmod_mod_fiber_sum_b23 {M d : ℕ} [NeZero M] (hd : 1 ≤ d) (hM : d ∣ M) (n : ZMod M) :
    ∑ u : ZMod M, (if u.val % d = n.val % d then (1 : ℂ) else 0) = ((M / d : ℕ) : ℂ) := by
  have hMd : d * (M / d) = M := Nat.mul_div_cancel' hM
  have hbij : ∑ u : ZMod M, (if u.val % d = n.val % d then (1 : ℂ) else 0) =
      ∑ _ : Fin (M / d), (1 : ℂ) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun u hu =>
        ⟨u.val / d, Nat.div_lt_of_lt_mul (by rw [hMd]; exact u.val_lt)⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun u1 hu1 u2 hu2 heq => by
        have h1 : u1.val % d = n.val % d := (Finset.mem_filter.1 hu1).2
        have h2 : u2.val % d = n.val % d := (Finset.mem_filter.1 hu2).2
        have hdiv : u1.val / d = u2.val / d := congrArg Fin.val heq
        have h1d := Nat.div_add_mod u1.val d
        have h2d := Nat.div_add_mod u2.val d
        exact ZMod.val_injective M (by nlinarith))
      (fun t _ => by
        let k : ℕ := d * t.val + n.val % d
        have hrem_lt : n.val % d < d := Nat.mod_lt _ (by omega)
        have hk_lt : k < M := by
          have ht : t.val < M / d := t.isLt
          have h1 : d * (t.val + 1) ≤ d * (M / d) := Nat.mul_le_mul_left d ht
          dsimp only [k]; nlinarith
        have hval_eq : ((k : ZMod M)).val = k := ZMod.val_natCast_of_lt hk_lt
        have hmod_eq : k % d = n.val % d := by
          dsimp only [k]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
        have hdiv_eq : k / d = t.val := by
          dsimp only [k]; rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrem_lt, add_zero]
        exact ⟨(k : ZMod M), Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hval_eq, hmod_eq]⟩,
          Fin.ext (by dsimp only; rw [hval_eq, hdiv_eq])⟩)
      (fun _ _ => rfl)
  rw [hbij]; simp

/-- Helper: `quotProjMat L M d` is Hermitian, idempotent, commutes with `U`, and has trace `L * d`. -/
private theorem quotProjMat_basic_props_b23 {p L M d : ℕ} [NeZero L] [NeZero M]
    (hd : 1 ≤ d) (hM : d ∣ M) :
    (quotProjMat L M d).conjTranspose = quotProjMat L M d ∧
    quotProjMat L M d * quotProjMat L M d = quotProjMat L M d ∧
    kronHouseholderU p L M * quotProjMat L M d = quotProjMat L M d * kronHouseholderU p L M ∧
    Matrix.trace (quotProjMat L M d) = (L * d : ℂ) := by
  have hMpos : 0 < M := NeZero.pos M
  have hMd : d * (M / d) = M := Nat.mul_div_cancel' hM
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hscale_cancel : ((d : ℝ) / (M : ℝ) : ℂ) * ((M / d : ℕ) : ℂ) = 1 := by
    have hMdC : (d : ℂ) * ((M / d : ℕ) : ℂ) = (M : ℂ) := by exact_mod_cast hMd
    push_cast; rw [div_mul_eq_mul_div, hMdC, div_self hMne]
  have hPherm : (quotProjMat L M d).conjTranspose = quotProjMat L M d := by
    ext ⟨j, n⟩ ⟨k, m⟩
    rw [Matrix.conjTranspose_apply]; unfold quotProjMat
    by_cases h : k = j ∧ m.val % d = n.val % d
    · rcases h with ⟨hkj, hmn⟩; subst hkj; rw [hmn]
      simp only [and_self, ↓reduceIte, Complex.star_def, map_div₀, Complex.conj_ofReal]
    · have h' : ¬ (j = k ∧ n.val % d = m.val % d) := fun hx => h ⟨hx.1.symm, hx.2.symm⟩
      simp only [h, h', ↓reduceIte, star_zero]
  have hPidem : quotProjMat L M d * quotProjMat L M d = quotProjMat L M d := by
    ext ⟨j, n⟩ ⟨k, m⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j]
    · by_cases hjk : j = k
      · subst hjk
        by_cases hnm : n.val % d = m.val % d
        · have hterm : ∀ a : ZMod M,
              quotProjMat L M d (j, n) (j, a) * quotProjMat L M d (j, a) (j, m) =
                ((d : ℝ) / (M : ℝ) : ℂ) * ((d : ℝ) / (M : ℝ) : ℂ) *
                  (if a.val % d = n.val % d then 1 else 0) := fun a => by
            unfold quotProjMat
            by_cases ha : a.val % d = n.val % d
            · rw [ha, hnm]; simp only [and_self, ↓reduceIte, mul_one]
            · have ha1 : n.val % d ≠ a.val % d := fun h => ha h.symm
              simp only [true_and, ha, ha1, ↓reduceIte, zero_mul, mul_zero]
          simp_rw [hterm, ← Finset.mul_sum, zmod_mod_fiber_sum_b23 hd hM n]
          rw [mul_assoc, hscale_cancel, mul_one]; simp [quotProjMat, hnm]
        · have h0 : ∑ a : ZMod M, quotProjMat L M d (j, n) (j, a) * quotProjMat L M d (j, a) (j, m) = 0 := by
            refine Finset.sum_eq_zero fun a _ => ?_
            unfold quotProjMat
            by_cases ha : n.val % d = a.val % d
            · have ha2 : a.val % d ≠ m.val % d := fun h => hnm (ha.trans h)
              simp [ha2]
            · simp [ha]
          rw [h0]; simp [quotProjMat, hnm]
      · have h0 : ∑ a : ZMod M, quotProjMat L M d (j, n) (j, a) * quotProjMat L M d (j, a) (k, m) = 0 :=
          Finset.sum_eq_zero fun a _ => by simp [quotProjMat, hjk]
        rw [h0]; simp [quotProjMat, hjk]
    · intro u _ huj; refine Finset.sum_eq_zero fun a _ => by simp [quotProjMat, Ne.symm huj]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hUP : kronHouseholderU p L M * quotProjMat L M d = quotProjMat L M d * kronHouseholderU p L M := by
    ext ⟨j, n⟩ ⟨k, m⟩
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hL_eval : ∑ u : Fin L, ∑ a : ZMod M,
          kronHouseholderU p L M (j, n) (u, a) * quotProjMat L M d (u, a) (k, m) =
        if n.val % d = m.val % d then (fiberHouseholderO p L j k : ℂ) * ((d : ℝ) / (M : ℝ) : ℂ) else 0 := by
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single n]
        · by_cases hnm : n.val % d = m.val % d <;> simp [kronHouseholderU, quotProjMat, hnm]
        · intro a _ han; simp [kronHouseholderU, Ne.symm han]
        · intro h; exact absurd (Finset.mem_univ n) h
      · intro u _ huk; refine Finset.sum_eq_zero fun a _ => by simp [quotProjMat, huk]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hR_eval : ∑ u : Fin L, ∑ a : ZMod M,
          quotProjMat L M d (j, n) (u, a) * kronHouseholderU p L M (u, a) (k, m) =
        if n.val % d = m.val % d then (fiberHouseholderO p L j k : ℂ) * ((d : ℝ) / (M : ℝ) : ℂ) else 0 := by
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single m]
        · by_cases hnm : n.val % d = m.val % d
          · simp only [kronHouseholderU, quotProjMat, hnm, and_self, ↓reduceIte]; ring
          · simp [kronHouseholderU, quotProjMat, hnm]
        · intro a _ ham; simp [kronHouseholderU, ham]
        · intro h; exact absurd (Finset.mem_univ m) h
      · intro u _ huj; refine Finset.sum_eq_zero fun a _ => by simp [quotProjMat, Ne.symm huj]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hL_eval, hR_eval]
  have htr : Matrix.trace (quotProjMat L M d) = (L * d : ℂ) := by
    rw [Matrix.trace, Fintype.sum_prod_type]
    simp only [Matrix.diag_apply, quotProjMat, and_self, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp [hMne]
  exact ⟨hPherm, hPidem, hUP, htr⟩

/-- **§5 (`[KT3B]`): Universal All-Prime Exact `4`-Way CRT Orthogonal Decomposition (`M = M₁ M₂`,
`gcd(M₁, M₂) = 1`) Commuting `100%` with Householder `U = O_L ⊗ I_M` and `S(φ)`.**

For EVERY `p ≥ 2`, `L ≥ 2`, `M₁, M₂ ≥ 1` with `Nat.Coprime M₁ M₂` and `Nat.Coprime (M₁ * M₂) (2 * p)`,
EVERY `c : ℤ`, and EVERY `φ : ℂ`:
with `Π := crtFourProj L M₁ M₂` (`Π 0 = P_0`, `Π 1 = P_{M₁} - P_0`, `Π 2 = P_{M₂} - P_0`,
`Π 3 = I - P_{M₁} - P_{M₂} + P_0`):
1. **Exact CRT Product Identity**: `P_{M₁} * P_{M₂} = P_0` and `P_{M₂} * P_{M₁} = P_0`;
2. **Resolution of the Identity**: `∑ a : Fin 4, Π a = 1`;
3. **Hermitian Orthogonal Projectors**: `∀ a, (Π a)ᴴ = Π a ∧ Π a * Π a = Π a`, AND all `12` mutual
   orthogonalities `∀ a b, a ≠ b → Π a * Π b = 0`;
4. **Exact Householder Commutation**: `∀ a, U * Π a = Π a * U`;
5. **Exact `S(φ)` Commutation & ALL `12` Cross-Blocks ZERO**: `∀ a, Π a * S(φ) = S(φ) * Π a` AND
   `∀ a b, a ≠ b → Π a * S(φ) * Π b = 0`;
6. **Exact Trace Dimensions**: `tr(Π 0) = L`, `tr(Π 1) = L (M₁ - 1)`, `tr(Π 2) = L (M₂ - 1)`,
   `tr(Π 3) = L (M₁ - 1)(M₂ - 1)`! -/
theorem universal_all_prime_four_way_crt_orthogonal_splitting_commuting_with_householder
    (p L M₁ M₂ : ℕ) [NeZero L] [NeZero (M₁ * M₂)]
    (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (hcop12 : Nat.Coprime M₁ M₂)
    (hcop : Nat.Coprime (M₁ * M₂) (2 * p)) (c : ℤ) (φ : ℂ) :
    let M := M₁ * M₂
    let P0 := quotProjMat L M 1
    let P1 := quotProjMat L M M₁
    let P2 := quotProjMat L M M₂
    let PiCRT := crtFourProj L M₁ M₂
    let U := kronHouseholderU p L M
    let S := symmMarkovSMat p L M c φ
    -- (1) Exact CRT product identity P_{M₁} * P_{M₂} = P_0 = P_{M₂} * P_{M₁}
    (P1 * P2 = P0 ∧ P2 * P1 = P0) ∧
    -- (2) Complete resolution of the identity
    (∑ a : Fin 4, PiCRT a = 1) ∧
    -- (3) All 4 are Hermitian idempotents & all 12 off-diagonal products vanish
    ((∀ a : Fin 4, (PiCRT a).conjTranspose = PiCRT a ∧ PiCRT a * PiCRT a = PiCRT a) ∧
     (∀ a b : Fin 4, a ≠ b → PiCRT a * PiCRT b = 0)) ∧
    -- (4) Exact commutation with Householder unitary U = O_L ⊗ I_M
    (∀ a : Fin 4, U * PiCRT a = PiCRT a * U) ∧
    -- (5) Exact commutation with S(φ) & all 12 cross-blocks identically zero
    ((∀ a : Fin 4, PiCRT a * S = S * PiCRT a) ∧
     (∀ a b : Fin 4, a ≠ b → PiCRT a * S * PiCRT b = 0)) ∧
    -- (6) Exact trace dimensions (L, L(M₁ - 1), L(M₂ - 1), L(M₁ - 1)(M₂ - 1))
    (Matrix.trace (PiCRT 0) = (L : ℂ) ∧
     Matrix.trace (PiCRT 1) = (L : ℂ) * ((M₁ : ℂ) - 1) ∧
     Matrix.trace (PiCRT 2) = (L : ℂ) * ((M₂ : ℂ) - 1) ∧
     Matrix.trace (PiCRT 3) = (L : ℂ) * ((M₁ : ℂ) - 1) * ((M₂ : ℂ) - 1)) := by
  dsimp only
  let M := M₁ * M₂
  let P0 := quotProjMat L M 1
  let P1 := quotProjMat L M M₁
  let P2 := quotProjMat L M M₂
  have h1M : 1 ∣ M := one_dvd M
  have hd1M : M₁ ∣ M := dvd_mul_right M₁ M₂
  have hd2M : M₂ ∣ M := dvd_mul_left M₂ M₁
  have hP0 := quotProjMat_basic_props_b23 (p := p) (L := L) (M := M) (d := 1) (le_refl 1) h1M
  have hP1 := quotProjMat_basic_props_b23 (p := p) (L := L) (M := M) (d := M₁) hM₁ hd1M
  have hP2 := quotProjMat_basic_props_b23 (p := p) (L := L) (M := M) (d := M₂) hM₂ hd2M
  have hP0_S := quotProj_comm_S_b23 (p := p) (L := L) (M := M) (d := 1) hcop h1M c φ
  have hP1_S := quotProj_comm_S_b23 (p := p) (L := L) (M := M) (d := M₁) hcop hd1M c φ
  have hP2_S := quotProj_comm_S_b23 (p := p) (L := L) (M := M) (d := M₂) hcop hd2M c φ
  -- Exact absorption P_d * P_0 = P_0 and P_0 * P_d = P_0 for any d ∣ M!
  have hPd_P0 : ∀ d : ℕ, 1 ≤ d → d ∣ M →
      quotProjMat L M d * P0 = P0 ∧ P0 * quotProjMat L M d = P0 := by
    intro d hd hdM
    have hMpos : 0 < M := NeZero.pos M
    have hMd : d * (M / d) = M := Nat.mul_div_cancel' hdM
    have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hscale : ((d : ℝ) / (M : ℝ) : ℂ) * ((M / d : ℕ) : ℂ) = 1 := by
      have hMdC : (d : ℂ) * ((M / d : ℕ) : ℂ) = (M : ℂ) := by exact_mod_cast hMd
      push_cast; rw [div_mul_eq_mul_div, hMdC, div_self hMne]
    have hL_eq : quotProjMat L M d * P0 = P0 := by
      ext ⟨j, n⟩ ⟨k, m⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j]
      · by_cases hjk : j = k
        · subst hjk
          have hterm : ∀ a : ZMod M,
              quotProjMat L M d (j, n) (j, a) * P0 (j, a) (j, m) =
                ((d : ℝ) / (M : ℝ) : ℂ) * (((1 : ℕ) : ℝ) / (M : ℝ) : ℂ) *
                  (if a.val % d = n.val % d then 1 else 0) := fun a => by
            dsimp only [P0]; unfold quotProjMat
            by_cases ha : a.val % d = n.val % d
            · rw [ha]; simp only [and_self, Nat.mod_one, ↓reduceIte, mul_one]
            · have ha' : n.val % d ≠ a.val % d := fun h => ha h.symm
              simp only [true_and, ha, ha', Nat.mod_one, ↓reduceIte, zero_mul, mul_zero]
          simp_rw [hterm, ← Finset.mul_sum, zmod_mod_fiber_sum_b23 hd hdM n]
          have hcan : ((d : ℝ) / (M : ℝ) : ℂ) * (((1 : ℕ) : ℝ) / (M : ℝ) : ℂ) * ((M / d : ℕ) : ℂ) =
              (((1 : ℕ) : ℝ) / (M : ℝ) : ℂ) := by
            calc
              ((d : ℝ) / (M : ℝ) : ℂ) * (((1 : ℕ) : ℝ) / (M : ℝ) : ℂ) * ((M / d : ℕ) : ℂ) =
                  (((d : ℝ) / (M : ℝ) : ℂ) * ((M / d : ℕ) : ℂ)) * (((1 : ℕ) : ℝ) / (M : ℝ) : ℂ) := by ring
              _ = (((1 : ℕ) : ℝ) / (M : ℝ) : ℂ) := by rw [hscale, one_mul]
          rw [hcan]; simp [P0, quotProjMat, Nat.mod_one]
        · have h0 : ∑ a : ZMod M, quotProjMat L M d (j, n) (j, a) * P0 (j, a) (k, m) = 0 :=
            Finset.sum_eq_zero fun a _ => by simp [P0, quotProjMat, hjk]
          rw [h0]; simp [P0, quotProjMat, hjk]
      · intro u _ huj; refine Finset.sum_eq_zero fun a _ => by simp [quotProjMat, Ne.symm huj]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hR_eq : P0 * quotProjMat L M d = P0 := by
      have h1 := congrArg Matrix.conjTranspose hL_eq
      rw [Matrix.conjTranspose_mul, hP0.1, (quotProjMat_basic_props_b23 (p := p) hd hdM).1] at h1
      exact h1
    exact ⟨hL_eq, hR_eq⟩
  have h10 := hPd_P0 M₁ hM₁ hd1M
  have h20 := hPd_P0 M₂ hM₂ hd2M
  -- Exact CRT product identity P1 * P2 = P0 via ZMod.chineseRemainder hcop12!
  have hCRT_12 : P1 * P2 = P0 := by
    let eCRT : ZMod (M₁ * M₂) ≃+* ZMod M₁ × ZMod M₂ := ZMod.chineseRemainder hcop12
    have heCRT1 : ∀ x : ZMod (M₁ * M₂), (eCRT x).1 = ZMod.castHom hd1M (ZMod M₁) x := by
      intro x
      have hx : x = (x.val : ZMod (M₁ * M₂)) := (ZMod.natCast_zmod_val x).symm
      conv_lhs => rw [hx]
      conv_rhs => rw [hx]
      rw [map_natCast, map_natCast]; rfl
    have heCRT2 : ∀ x : ZMod (M₁ * M₂), (eCRT x).2 = ZMod.castHom hd2M (ZMod M₂) x := by
      intro x
      have hx : x = (x.val : ZMod (M₁ * M₂)) := (ZMod.natCast_zmod_val x).symm
      conv_lhs => rw [hx]
      conv_rhs => rw [hx]
      rw [map_natCast, map_natCast]; rfl
    have hcast_eq : ∀ (d : ℕ) (hd : d ∣ M₁ * M₂) (a b : ZMod (M₁ * M₂)),
        a.val % d = b.val % d ↔ ZMod.castHom hd (ZMod d) a = ZMod.castHom hd (ZMod d) b := fun d hd a b => by
      have ha : ZMod.castHom hd (ZMod d) a = (a.val : ZMod d) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val a]
        exact map_natCast (ZMod.castHom hd (ZMod d)) a.val
      have hb : ZMod.castHom hd (ZMod d) b = (b.val : ZMod d) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val b]
        exact map_natCast (ZMod.castHom hd (ZMod d)) b.val
      rw [ha, hb, ZMod.natCast_eq_natCast_iff']
    ext ⟨j, n⟩ ⟨k, m⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j]
    · by_cases hjk : j = k
      · subst hjk
        let a0 : ZMod (M₁ * M₂) := eCRT.symm (ZMod.castHom hd1M (ZMod M₁) n, ZMod.castHom hd2M (ZMod M₂) m)
        have ha0_iff : ∀ a : ZMod (M₁ * M₂),
            (n.val % M₁ = a.val % M₁ ∧ a.val % M₂ = m.val % M₂) ↔ a = a0 := fun a => by
          rw [hcast_eq M₁ hd1M n a, hcast_eq M₂ hd2M a m]
          constructor
          · intro ⟨h1, h2⟩
            apply eCRT.injective
            dsimp only [a0]
            rw [eCRT.apply_symm_apply]
            exact Prod.ext ((heCRT1 a).trans h1.symm) ((heCRT2 a).trans h2)
          · intro ha; subst ha
            have hev := eCRT.apply_symm_apply (ZMod.castHom hd1M (ZMod M₁) n, ZMod.castHom hd2M (ZMod M₂) m)
            have h1 : (eCRT a0).1 = ZMod.castHom hd1M (ZMod M₁) n := congrArg Prod.fst hev
            have h2 : (eCRT a0).2 = ZMod.castHom hd2M (ZMod M₂) m := congrArg Prod.snd hev
            exact ⟨((heCRT1 a0).symm.trans h1).symm, (heCRT2 a0).symm.trans h2⟩
        rw [Finset.sum_eq_single a0]
        · have hpair := (ha0_iff a0).2 rfl
          dsimp only [P1, P2, P0]; unfold quotProjMat
          simp only [hpair.1, hpair.2, Nat.mod_one, and_self, ↓reduceIte]
          have hM1ne : (M₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
          have hM2ne : (M₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
          dsimp only [M]; push_cast; field_simp [hM1ne, hM2ne]
        · intro a _ ha
          have hnot : ¬ (n.val % M₁ = a.val % M₁ ∧ a.val % M₂ = m.val % M₂) := fun h => ha ((ha0_iff a).1 h)
          dsimp only [P1, P2]; unfold quotProjMat
          by_cases h1 : n.val % M₁ = a.val % M₁
          · have h2 : a.val % M₂ ≠ m.val % M₂ := fun h => hnot ⟨h1, h⟩
            simp [h2]
          · simp [h1]
        · intro h; exact absurd (Finset.mem_univ a0) h
      · have h0 : ∑ a : ZMod (M₁ * M₂), P1 (j, n) (j, a) * P2 (j, a) (k, m) = 0 :=
          Finset.sum_eq_zero fun a _ => by simp [P2, quotProjMat, hjk]
        rw [h0]; simp [P0, quotProjMat, hjk]
    · intro u _ huj; refine Finset.sum_eq_zero fun a _ => by simp [P1, quotProjMat, Ne.symm huj]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hCRT_21 : P2 * P1 = P0 := by
    have h1 := congrArg Matrix.conjTranspose hCRT_12
    rw [Matrix.conjTranspose_mul, hP0.1, hP1.1, hP2.1] at h1
    exact h1
  -- All remaining properties follow cleanly by fin_cases on Fin 4 + ring algebra!
  have hPi_eq :
      crtFourProj L M₁ M₂ 0 = P0 ∧
      crtFourProj L M₁ M₂ 1 = P1 - P0 ∧
      crtFourProj L M₁ M₂ 2 = P2 - P0 ∧
      crtFourProj L M₁ M₂ 3 = 1 - P1 - P2 + P0 := ⟨rfl, rfl, rfl, rfl⟩
  have hsum1 : ∑ a : Fin 4, crtFourProj L M₁ M₂ a = 1 := by
    rw [Fin.sum_univ_four, hPi_eq.1, hPi_eq.2.1, hPi_eq.2.2.1, hPi_eq.2.2.2]; abel
  -- Clean P0, P1, P2 algebraic aliases so simp only matches P0, P1, P2 directly!
  have hP0_idem : P0 * P0 = P0 := hP0.2.1
  have hP1_idem : P1 * P1 = P1 := hP1.2.1
  have hP2_idem : P2 * P2 = P2 := hP2.2.1
  have h10_1 : P1 * P0 = P0 := h10.1
  have h10_2 : P0 * P1 = P0 := h10.2
  have h20_1 : P2 * P0 = P0 := h20.1
  have h20_2 : P0 * P2 = P0 := h20.2
  have hU0 : kronHouseholderU p L M * P0 = P0 * kronHouseholderU p L M := hP0.2.2.1
  have hU1 : kronHouseholderU p L M * P1 = P1 * kronHouseholderU p L M := hP1.2.2.1
  have hU2 : kronHouseholderU p L M * P2 = P2 * kronHouseholderU p L M := hP2.2.2.1
  have hS0 : P0 * symmMarkovSMat p L M c φ = symmMarkovSMat p L M c φ * P0 := hP0_S
  have hS1 : P1 * symmMarkovSMat p L M c φ = symmMarkovSMat p L M c φ * P1 := hP1_S
  have hS2 : P2 * symmMarkovSMat p L M c φ = symmMarkovSMat p L M c φ * P2 := hP2_S
  have hherm_idem : ∀ a : Fin 4, (crtFourProj L M₁ M₂ a).conjTranspose = crtFourProj L M₁ M₂ a ∧
      crtFourProj L M₁ M₂ a * crtFourProj L M₁ M₂ a = crtFourProj L M₁ M₂ a := by
    rintro ⟨a, ha⟩
    match a, ha with
    | 0, _ => exact ⟨hP0.1, hP0.2.1⟩
    | 1, _ =>
        refine ⟨by rw [show crtFourProj L M₁ M₂ ⟨1, _⟩ = P1 - P0 from rfl, Matrix.conjTranspose_sub, hP1.1, hP0.1], ?_⟩
        rw [show crtFourProj L M₁ M₂ ⟨1, _⟩ = P1 - P0 from rfl, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
          hP1_idem, h10_1, h10_2, hP0_idem]; abel
    | 2, _ =>
        refine ⟨by rw [show crtFourProj L M₁ M₂ ⟨2, _⟩ = P2 - P0 from rfl, Matrix.conjTranspose_sub, hP2.1, hP0.1], ?_⟩
        rw [show crtFourProj L M₁ M₂ ⟨2, _⟩ = P2 - P0 from rfl, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
          hP2_idem, h20_1, h20_2, hP0_idem]; abel
    | 3, _ =>
        refine ⟨by rw [show crtFourProj L M₁ M₂ ⟨3, _⟩ = 1 - P1 - P2 + P0 from rfl, Matrix.conjTranspose_add,
          Matrix.conjTranspose_sub, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP1.1, hP2.1, hP0.1], ?_⟩
        rw [show crtFourProj L M₁ M₂ ⟨3, _⟩ = 1 - P1 - P2 + P0 from rfl]
        simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.one_mul,
          Matrix.mul_one, hP1_idem, hP2_idem, hP0_idem, h10_1, h10_2, h20_1, h20_2, hCRT_12, hCRT_21]
        abel
  have horth : ∀ a b : Fin 4, a ≠ b → crtFourProj L M₁ M₂ a * crtFourProj L M₁ M₂ b = 0 := by
    have h01 : crtFourProj L M₁ M₂ 0 * crtFourProj L M₁ M₂ 1 = 0 := by
      rw [hPi_eq.1, hPi_eq.2.1, Matrix.mul_sub, h10_2, hP0_idem, sub_self]
    have h02 : crtFourProj L M₁ M₂ 0 * crtFourProj L M₁ M₂ 2 = 0 := by
      rw [hPi_eq.1, hPi_eq.2.2.1, Matrix.mul_sub, h20_2, hP0_idem, sub_self]
    have h03 : crtFourProj L M₁ M₂ 0 * crtFourProj L M₁ M₂ 3 = 0 := by
      rw [hPi_eq.1, hPi_eq.2.2.2, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one,
        h10_2, h20_2, hP0_idem]; abel
    have h12 : crtFourProj L M₁ M₂ 1 * crtFourProj L M₁ M₂ 2 = 0 := by
      rw [hPi_eq.2.1, hPi_eq.2.2.1, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        hCRT_12, h10_1, h20_2, hP0_idem]; abel
    have h13 : crtFourProj L M₁ M₂ 1 * crtFourProj L M₁ M₂ 3 = 0 := by
      rw [hPi_eq.2.1, hPi_eq.2.2.2]
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one,
        hP1_idem, hCRT_12, h10_1, h10_2, h20_2, hP0_idem]; abel
    have h23 : crtFourProj L M₁ M₂ 2 * crtFourProj L M₁ M₂ 3 = 0 := by
      rw [hPi_eq.2.2.1, hPi_eq.2.2.2]
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one,
        hCRT_21, hP2_idem, h20_1, h10_2, h20_2, hP0_idem]; abel
    have hsym : ∀ a b : Fin 4, crtFourProj L M₁ M₂ a * crtFourProj L M₁ M₂ b = 0 →
        crtFourProj L M₁ M₂ b * crtFourProj L M₁ M₂ a = 0 := by
      intro a b h
      have hc := congrArg Matrix.conjTranspose h
      rw [Matrix.conjTranspose_mul, (hherm_idem a).1, (hherm_idem b).1, Matrix.conjTranspose_zero] at hc
      exact hc
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    match a, ha, b, hb with
    | 0, _, 0, _ => exact absurd rfl hab
    | 1, _, 1, _ => exact absurd rfl hab
    | 2, _, 2, _ => exact absurd rfl hab
    | 3, _, 3, _ => exact absurd rfl hab
    | 0, _, 1, _ => exact h01
    | 0, _, 2, _ => exact h02
    | 0, _, 3, _ => exact h03
    | 1, _, 0, _ => exact hsym 0 1 h01
    | 1, _, 2, _ => exact h12
    | 1, _, 3, _ => exact h13
    | 2, _, 0, _ => exact hsym 0 2 h02
    | 2, _, 1, _ => exact hsym 1 2 h12
    | 2, _, 3, _ => exact h23
    | 3, _, 0, _ => exact hsym 0 3 h03
    | 3, _, 1, _ => exact hsym 1 3 h13
    | 3, _, 2, _ => exact hsym 2 3 h23
  have hcommU : ∀ a : Fin 4, kronHouseholderU p L M * crtFourProj L M₁ M₂ a =
      crtFourProj L M₁ M₂ a * kronHouseholderU p L M := by
    rintro ⟨a, ha⟩
    match a, ha with
    | 0, _ => exact hU0
    | 1, _ => rw [show crtFourProj L M₁ M₂ ⟨1, _⟩ = P1 - P0 from rfl, Matrix.mul_sub, Matrix.sub_mul, hU1, hU0]
    | 2, _ => rw [show crtFourProj L M₁ M₂ ⟨2, _⟩ = P2 - P0 from rfl, Matrix.mul_sub, Matrix.sub_mul, hU2, hU0]
    | 3, _ =>
        rw [show crtFourProj L M₁ M₂ ⟨3, _⟩ = 1 - P1 - P2 + P0 from rfl]
        simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_one,
          Matrix.one_mul, hU1, hU2, hU0]
  have hcommS : ∀ a : Fin 4, crtFourProj L M₁ M₂ a * symmMarkovSMat p L M c φ =
      symmMarkovSMat p L M c φ * crtFourProj L M₁ M₂ a := by
    rintro ⟨a, ha⟩
    match a, ha with
    | 0, _ => exact hS0
    | 1, _ => rw [show crtFourProj L M₁ M₂ ⟨1, _⟩ = P1 - P0 from rfl, Matrix.sub_mul, Matrix.mul_sub, hS1, hS0]
    | 2, _ => rw [show crtFourProj L M₁ M₂ ⟨2, _⟩ = P2 - P0 from rfl, Matrix.sub_mul, Matrix.mul_sub, hS2, hS0]
    | 3, _ =>
        rw [show crtFourProj L M₁ M₂ ⟨3, _⟩ = 1 - P1 - P2 + P0 from rfl]
        simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.one_mul,
          Matrix.mul_one, hS1, hS2, hS0]
  have hcross0 : ∀ a b : Fin 4, a ≠ b →
      crtFourProj L M₁ M₂ a * symmMarkovSMat p L M c φ * crtFourProj L M₁ M₂ b = 0 := by
    intro a b hab
    rw [hcommS a, Matrix.mul_assoc, horth a b hab, Matrix.mul_zero]
  have htr1 : Matrix.trace (1 : Matrix (Fin L × ZMod M) (Fin L × ZMod M) ℂ) = (L * M : ℂ) := by
    rw [Matrix.trace, Fintype.sum_prod_type]
    simp only [Matrix.diag_apply, Matrix.one_apply_eq, Finset.sum_const, Finset.card_univ,
      ZMod.card, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have htraces :
      Matrix.trace (crtFourProj L M₁ M₂ 0) = (L : ℂ) ∧
      Matrix.trace (crtFourProj L M₁ M₂ 1) = (L : ℂ) * ((M₁ : ℂ) - 1) ∧
      Matrix.trace (crtFourProj L M₁ M₂ 2) = (L : ℂ) * ((M₂ : ℂ) - 1) ∧
      Matrix.trace (crtFourProj L M₁ M₂ 3) = (L : ℂ) * ((M₁ : ℂ) - 1) * ((M₂ : ℂ) - 1) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hPi_eq.1, hP0.2.2.2]; simp
    · rw [hPi_eq.2.1, Matrix.trace_sub, hP1.2.2.2, hP0.2.2.2]; push_cast; ring
    · rw [hPi_eq.2.2.1, Matrix.trace_sub, hP2.2.2.2, hP0.2.2.2]; push_cast; ring
    · rw [hPi_eq.2.2.2, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, htr1,
        hP1.2.2.2, hP2.2.2.2, hP0.2.2.2]
      dsimp only [M]; push_cast; ring
  exact ⟨⟨hCRT_12, hCRT_21⟩, hsum1, ⟨hherm_idem, horth⟩, hcommU, ⟨hcommS, hcross0⟩, htraces⟩

/-! ## §6. Unified Phase 25 Pillar 3 Batch 23 Master Theorem & Collatz `p = 3, L = 2` Benchmarks -/

/-- **§6: Unified Phase 25 Pillar 3 Batch 23 Master Theorem (`[KS3]` + `[KT3]` + `[KU3]` + `[KV3]`) &
Exact Collatz `p = 3, L = 2` Constants (`c_op(3, 2) = 9 / 512`, `κ_const(3, 2) = 9 / 256`,
`det(I₂ - M₃(e^{iθ}) M₃(e^{iθ})ᴴ) = (9 / 64) sin²(θ / 2)`).**

Packages the entire zero-eigenvalue, zero-SVD, zero-`L_p`-step-walk quantitative `L²(π_p)` spectral-gap
framework:
1. Exact Collatz `p = 3, L = 2` constants & arrowhead determinant identity;
2. Exact Arrowhead `U D Uᴴ` factorization, all-prime determinant `(p / (p + 1)²)^L ‖λ - 1‖²`, and
   `L - 2` linearly independent `√q` singular vectors (`§1`);
3. Exact Left & Right Arrowhead PSD operator inequalities & `1`-step `L²(π_p)` gap (`§2`);
4. Universal `k = 2` quantitative `L²(π_p)` Poincaré theorem on ALL `3D_{ξ = 0, η ≠ 0}` (`2×` sharper
   than `[KU3]`, strict `< 1` for EVERY `φ ≠ 1` incl. Lock A!) (`§3`);
5. Universal `k = 2` quantitative `L²(π_p)` Poincaré on `V_free(M - d)` (EVEN AT `φ = 1` `1D`!),
   Complete Mechanism B breaking for ALL `φ₀ ≠ φ₁` (EVEN AT `c = 0`!), and sharp `B_3(-5)` Lock B
   converse (`§4`);
6. Exact `4`-way CRT orthogonal splitting (`M = M₁ M₂`) commuting `100%` with Householder `U` and `S(φ)` (`§5`). -/
theorem universal_all_prime_arrowhead_psd_two_step_l2pi_poincare_and_four_way_crt_master
    (p L M₁ M₂ : ℕ) [NeZero L] [NeZero (M₁ * M₂)]
    (hp : 2 ≤ p) (hL : 2 ≤ L) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (hM2 : 2 ≤ M₁ * M₂)
    (hcop12 : Nat.Coprime M₁ M₂) (hcop : Nat.Coprime (M₁ * M₂) (2 * p))
    (c : ℤ) (φ φ₀ φ₁ : ℂ) (hφ : ‖φ‖ = 1) (hφ₀ : ‖φ₀‖ = 1) (hφ₁ : ‖φ₁‖ = 1) :
    let M := M₁ * M₂
    let S := symmMarkovSMat p L M c φ
    let V := leftUnitV p M c φ
    let W := rightUnitW p M c φ
    let cop := arrowheadPsdConst p L
    let d := Nat.gcd c.natAbs M
    let κfull : ℝ := (geomWeight p L / ((p : ℝ) + 1) ^ 2) *
      min ((Real.sin (Real.pi / (M : ℝ))) ^ 2) (‖φ - 1‖ ^ 2)
    let κfree : ℝ := (geomWeight p L / ((p : ℝ) + 1) ^ 2) *
      (Real.sin (Real.pi * (d : ℝ) / (M : ℝ))) ^ 2
    let κB : ℝ := (geomWeight p L / (4 * ((p : ℝ) + 1) ^ 2)) * ‖φ₀ - φ₁‖ ^ 2
    -- (1) Exact Collatz p = 3, L = 2 constants & exact arrowhead determinant
    (arrowheadPsdConst 3 2 = 9 / 512 ∧
     geomWeight 3 2 / ((3 : ℝ) + 1) ^ 2 = 9 / 256 ∧
     ∀ θ : ℝ, Matrix.det (1 - fiberSymbolM 3 2 (Complex.exp (θ * Complex.I)) *
         (fiberSymbolM 3 2 (Complex.exp (θ * Complex.I))).conjTranspose) =
       (((9 / 64 : ℝ) * (Real.sin (θ / 2)) ^ 2 : ℝ) : ℂ)) ∧
    -- (2) Exact Arrowhead determinant & L - 2 explicit √q singular vectors (§1)
    (Matrix.det (1 - fiberSymbolM p L φ * (fiberSymbolM p L φ).conjTranspose) =
       ((((p : ℝ) / ((p : ℝ) + 1) ^ 2) ^ L * ‖φ - 1‖ ^ 2 : ℝ) : ℂ) ∧
     ∀ idx : Fin (L - 2),
       Matrix.mulVec (fiberSymbolM p L φ * (fiberSymbolM p L φ).conjTranspose) (sqrtQSingVec p L idx) =
         (geomWeight p 1 : ℂ) • sqrtQSingVec p L idx) ∧
    -- (3) Exact Left & Right Arrowhead PSD Operator Inequalities (§2)
    ((∀ x : Fin L × ZMod M → ℂ,
        cop * (∑ j : Fin L, l2NormSq (Matrix.mulVec (V - 1) (fun n => x (j, n)))) ≤
          l2NormSq x - l2NormSq (Matrix.mulVec S.conjTranspose x)) ∧
     (∀ x : Fin L × ZMod M → ℂ,
        cop * (∑ j : Fin L, l2NormSq (Matrix.mulVec (W - 1) (fun n => x (j, n)))) ≤
          l2NormSq x - l2NormSq (Matrix.mulVec S x))) ∧
    -- (4) Universal k = 2 quantitative L²(π_p) Poincaré on ALL 3D (when gcd(c, M) = 1) (§3)
    (Nat.Coprime c.natAbs M →
      (φ ≠ 1 → 0 < κfull ∧ 1 / (1 + κfull) < 1) ∧
      ∀ f : Fin L × ZMod M → ℂ,
        l2PiNormSq p L M (Matrix.mulVec (markovOpQMat p L M c φ ^ 2) f) ≤
          (1 / (1 + κfull)) * l2PiNormSq p L M f) ∧
    -- (5) Universal V_free(M - d) k = 2 Poincaré (incl. 1D φ = 1!) & Mechanism B breaking (φ₀ ≠ φ₁) (§4)
    ((d < M → 0 < κfree ∧ 1 / (1 + κfree) < 1 ∧
        ∀ f : Fin L × ZMod M → ℂ, Matrix.mulVec (quotProjMat L M d) f = 0 →
          l2PiNormSq p L M (Matrix.mulVec (markovOpQMat p L M c φ ^ 2) f) ≤
            (1 / (1 + κfree)) * l2PiNormSq p L M f) ∧
     (∀ d' : ℕ, 1 ≤ d' → d' ∣ M → d' ∣ c.natAbs →
        (φ₀ ≠ φ₁ → 0 < κB ∧ 1 / (1 + κB) < 1) ∧
        ∀ f : Fin L × ZMod M → ℂ, Matrix.mulVec (quotProjMat L M d') f = f →
          l2PiNormSq p L M (Matrix.mulVec (markovOpQMat p L M c φ₁ * markovOpQMat p L M c φ₀) f) ≤
            (1 / (1 + κB)) * l2PiNormSq p L M f)) ∧
    -- (6) Exact 4-way CRT orthogonal splitting commuting with Householder U & S(φ) (§5)
    ((∑ a : Fin 4, crtFourProj L M₁ M₂ a = 1) ∧
     (∀ a b : Fin 4, a ≠ b → crtFourProj L M₁ M₂ a * crtFourProj L M₁ M₂ b = 0) ∧
     (∀ a : Fin 4, kronHouseholderU p L M * crtFourProj L M₁ M₂ a =
       crtFourProj L M₁ M₂ a * kronHouseholderU p L M) ∧
     (∀ a b : Fin 4, a ≠ b → crtFourProj L M₁ M₂ a * S * crtFourProj L M₁ M₂ b = 0)) := by
  have h1 := universal_all_prime_arrowhead_udu_factorization_exact_det_and_sqrt_q_singular_vectors
    p L (by omega) hL φ hφ
  have h1_col := universal_all_prime_arrowhead_udu_factorization_exact_det_and_sqrt_q_singular_vectors
    3 2 (by omega) (le_refl 2) 1 (by simp)
  have h2 := universal_all_prime_left_right_arrowhead_sos_psd_and_one_step_l2pi_gap
    p L (M₁ * M₂) hp hL hcop c φ hφ
  have h4 := universal_all_prime_two_step_quantitative_l2pi_poincare_vfree_and_lockB_converse
    p L (M₁ * M₂) hp hL hM2 hcop c φ φ₀ φ₁ hφ hφ₀ hφ₁
  have h5 := universal_all_prime_four_way_crt_orthogonal_splitting_commuting_with_householder
    p L M₁ M₂ hM₁ hM₂ hcop12 hcop c φ
  have hCollatz :
      arrowheadPsdConst 3 2 = 9 / 512 ∧
      geomWeight 3 2 / ((3 : ℝ) + 1) ^ 2 = 9 / 256 ∧
      ∀ θ : ℝ, Matrix.det (1 - fiberSymbolM 3 2 (Complex.exp (θ * Complex.I)) *
          (fiberSymbolM 3 2 (Complex.exp (θ * Complex.I))).conjTranspose) =
        (((9 / 64 : ℝ) * (Real.sin (θ / 2)) ^ 2 : ℝ) : ℂ) := by
    refine ⟨by unfold arrowheadPsdConst geomWeight; norm_num,
      by unfold geomWeight; norm_num, fun θ => ?_⟩
    rw [h1_col.2.2.2.1 θ]
    congr 1; norm_num
  refine ⟨hCollatz, ⟨h1.2.2.1, fun idx => (h1.2.2.2.2.1 idx).2⟩, ⟨h2.1, h2.2.1⟩,
    fun hcopC => ?_, ⟨h4.1, h4.2.1⟩, ⟨h5.2.1, h5.2.2.1.2, h5.2.2.2.1, h5.2.2.2.2.1.2⟩⟩
  have h3 := universal_all_prime_two_step_quantitative_l2pi_poincare_full_space
    p L (M₁ * M₂) hp hL hM2 hcop c hcopC φ hφ
  exact ⟨h3.2.2.2.1, h3.2.2.1⟩

end UniversalAllPrimeArrowheadPSDTwoStepQuantitativeL2PiPoincareAndFourWayCRTSplitting

end
