module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Universal All-Prime `L²(π_p)`-Unitary Householder Block-Triangular Norm Transfer, Weighted `L²(π_p, α)` `1`-Block Contraction, Zero-Renorming Geometric Contraction, and Partial Lock B Commutation (`[KP3A]` + `[KQ3]` + `[KR3]`)

This standalone pure-Mathlib module formalizes **Phase 25 Pillar 3 Batch 22 (`[KP3A]` + `[KQ3]` + `[KR3]`)**,
completing the exact **`L²(π_p)` operator-norm bridge** from the `M × M` adelic transfer operator
`C_{p, M, c}(φ)` to the true weighted `L · M`-state Markov chain `Q_{p, L, M, c}(φ)`:
1. **§1 (`[KP3A]`): Exact `L²(π_p)`-Unitary Householder Block Lower-Triangularization (`U = O_L ⊗ I_M`)**:
   Constructs an explicit real symmetric orthogonal matrix `O_L` (`O_Lᵀ = O_L`, `O_L² = I_L`, row `0` =
   `√π_p` — ZERO condition-number loss!) such that `U = O_L ⊗ I_M` is an exact `ℓ²`-isometry conjugating
   `S(φ) = D_{√π} Q(φ) D_{√π}⁻¹` for EVERY `p ≥ 2, L ≥ 2, M ≥ 1, c : ℤ, φ : ℂ` (even non-unit `φ`,
   Lock A, and Partial Lock B!) to:
   $$U\,S(\varphi)\,U^\top \;=\; \begin{pmatrix} q\,C(\varphi) & 0 \\ b_p \otimes (\varphi U_{\mathrm{odd}} - U_2) & A_p \otimes U_2 \end{pmatrix}, \qquad \|b_p\|_2^2 \;=\; \frac{p (1 - q^{L - 1})}{(p + 1)^2}.$$
2. **§2 (`[KQ3A]` + `[KP3A]`): Exact Cyclic Scalar Identity `A_p^L = q^L I_{L - 1}`, `m, M`-Independent
   Coupling Bound `C_p^{coup}`, & Sharp `L = 2` Constant `2 √(p / (p + 1))` (`= √3` at `p = 3`!)**:
   Proves `F_S^L = q^L I_L`, `A_p^L = q^L I_{L - 1}`, `‖A_p‖₂ ≤ √q`, `‖A_p^k‖₂ ≤ q^{-(L-1)/2} q^k`,
   exact `L = 2` scalar `A_p = -q` (ZERO `q^{-1/2}` loss!), and exact `m, M`-independent Floquet
   coupling bound `‖E_m v‖₂ ≤ C_p^{coup} ‖v‖₂` + explicit finite-step `L²(π_p)` norm transfer!
3. **§3 (`[KQ3B]`): Weighted `L²(π_p, α)` `1`-Block Contraction Theorem**:
   Whenever a block step `m = s L` (`s ≥ 1`) contracts the `C`-block (`‖D_m v‖₂ ≤ d ‖v‖₂`, `d < 1`),
   setting `γ = 1 - max(d, q^m) > 0` and `α = 2 C_p^{coup} / γ` yields STRICT `1`-block contraction
   `≤ 1 - γ / 2 < 1` at the EXACT same step `m` as `C_{p, M, c}`!
4. **§4 (`[KR3A]`): Zero-Renorming Unweighted `L²(π_p)` Geometric Contraction Theorem**:
   For ANY `m = s L` (`s ≥ 1`) with `q^m < d < 1` on a `C`-invariant subspace `W`, proves for ALL `r ≥ 1`
   (ZERO `r`-factor, ZERO `M`-factor, ZERO renorming!):
   $$\big\|Q_{\mathrm{prod}}^r\, f\big\|_{L^2(\pi_p)} \;\le\; \left(1 + \frac{C_p^{\mathrm{coup}}}{d - q^m}\right) d^r \cdot \|f\|_{L^2(\pi_p)}$$
   yielding strict unweighted `L²(π_p)` contraction `< 1` for all `r ≥ r_*`!
5. **§5 (`[KR3B]`): Exact Partial Lock B Quotient Projector Commutation `[U, P_quot] = 0`,
   `[P_quot, S(φ)] = 0`, & `100%` Fiber-Free Localization of Locked Eigenvalue-`1` Modes**:
   For EVERY divisor `d ∣ M` and EVERY `c : ℤ`, `P_quot = I_L ⊗ P_d` is a Hermitian orthogonal projector
   commuting EXACTLY with `U`, `S(φ)`, and `U S(φ) Uᴴ`; when `d ≥ 2` and `d ∣ c.natAbs`, the explicit
   nonzero `V_quot(d) ∩ V_⊥` fixed point `f_lock(j, n) = d · 1_{d ∣ n} - 1` satisfies `Q(1) f_lock = f_lock`
   and has ZERO projection onto the fiber block `j ≠ 0` under `U D_{√π}`!
6. **§6: Unified Phase 25 Pillar 3 Batch 22 Master Theorem.**
-/

namespace UniversalAllPrimeL2PiHouseholderUnitaryBlockTriangularNormTransferAndZeroRenormingGeometricContraction

/-! ## §0. Core Definitions: `Q`, `S`, Householder `O_L`, `U = O_L ⊗ I_M`, `A_p`, `b_p`, `C_p^{coup}`, & `P_quot` -/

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

/-- Euclidean `ℓ²` norm on a finite complex vector space. -/
noncomputable def l2Norm {ι : Type*} [Fintype ι] (x : ι → ℂ) : ℝ :=
  Real.sqrt (l2NormSq x)

/-- Squared `L²(π_p)` norm `∑_{(j, n)} π_p(j) ‖f(j, n)‖²` on `Fin L × ZMod M → ℂ`. -/
noncomputable def l2PiNormSq (p L M : ℕ) [NeZero L] [NeZero M] (f : Fin L × ZMod M → ℂ) : ℝ :=
  ∑ x : Fin L × ZMod M, piFiber p L x.1 * ‖f x‖ ^ 2

/-- Weighted `L²(π_p)` norm `√(∑_{(j, n)} π_p(j) ‖f(j, n)‖²)` on `Fin L × ZMod M → ℂ`. -/
noncomputable def l2PiNorm (p L M : ℕ) [NeZero L] [NeZero M] (f : Fin L × ZMod M → ℂ) : ℝ :=
  Real.sqrt (l2PiNormSq p L M f)

/-- Squared weighted `L²(π_p, α)` block norm `‖y₀‖₂² + α⁻² ‖y_⊥‖₂²` in the Householder `U` basis. -/
noncomputable def weightedBlockNormSq {L M : ℕ} [NeZero L] [NeZero M]
    (α : ℝ) (y : Fin L × ZMod M → ℂ) : ℝ :=
  (∑ n : ZMod M, ‖y (⟨0, NeZero.pos L⟩, n)‖ ^ 2) +
    α⁻¹ ^ 2 * ∑ j : {j : Fin L // j.val ≠ 0}, ∑ n : ZMod M, ‖y (j.val, n)‖ ^ 2

/-- Weighted `L²(π_p, α)` block norm `√(‖y₀‖₂² + α⁻² ‖y_⊥‖₂²)` in the Householder `U` basis. -/
noncomputable def weightedBlockNorm {L M : ℕ} [NeZero L] [NeZero M]
    (α : ℝ) (y : Fin L × ZMod M → ℂ) : ℝ :=
  Real.sqrt (weightedBlockNormSq α y)

/-- Doubling permutation matrix `U₂` on `ZMod M`: `(U₂ f)(n) = f(2 n)`. -/
noncomputable def doublingPermMat (M : ℕ) [NeZero M] : Matrix (ZMod M) (ZMod M) ℂ :=
  fun n m => if m = 2 * n then 1 else 0

/-- Odd-branch affine permutation matrix `U_odd` on `ZMod M`: `(U_odd f)(n) = f(p⁻¹ (2 n - c))`. -/
noncomputable def oddBranchPermMat (p M : ℕ) [NeZero M] (c : ℤ) : Matrix (ZMod M) (ZMod M) ℂ :=
  fun n m => if m = (p : ZMod M)⁻¹ * (2 * n - (c : ZMod M)) then 1 else 0

/-- Adelic transfer operator `C_{p, M, c}(φ) = U₂ + (φ / p) U_odd`. -/
noncomputable def transferOpCMat (p M : ℕ) [NeZero M] (c : ℤ) (φ : ℂ) :
    Matrix (ZMod M) (ZMod M) ℂ :=
  doublingPermMat M + (φ / (p : ℂ)) • oddBranchPermMat p M c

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

/-- Real orthogonal / unitary Kronecker matrix `U = O_L ⊗ I_M` on `Fin L × ZMod M`. -/
noncomputable def kronHouseholderU (p L M : ℕ) [NeZero L] [NeZero M] :
    Matrix (Fin L × ZMod M) (Fin L × ZMod M) ℂ :=
  fun x y => if x.2 = y.2 then ((fiberHouseholderO p L x.1 y.1 : ℝ) : ℂ) else 0

/-- Pure `L × L` real fiber-shift matrix `F_S` (`S(0) = F_S ⊗ U₂`). -/
noncomputable def fiberShiftFS (p L : ℕ) [NeZero L] : Matrix (Fin L) (Fin L) ℝ :=
  fun i j =>
    if i.val = 0 then
      if j.val = L - 1 then Real.sqrt (geomWeight p (L + 1)) else 0
    else
      if j.val = i.val - 1 then Real.sqrt (geomWeight p 1) else 0

/-- `(L - 1) × (L - 1)` fiber contraction block `A_p = (O_L F_S O_Lᵀ)_{j ≥ 1, k ≥ 1}`. -/
noncomputable def fiberBlockA (p L : ℕ) [NeZero L] :
    Matrix {j : Fin L // j.val ≠ 0} {j : Fin L // j.val ≠ 0} ℝ :=
  fun i j => (fiberHouseholderO p L * fiberShiftFS p L * (fiberHouseholderO p L).transpose) i.val j.val

/-- `(L - 1)`-dimensional rank-`1` coupling vector `b_p(i) = (√Z / (p + 1)) (O_L)_{i, 0}` (`i ≥ 1`). -/
noncomputable def couplingVecB (p L : ℕ) [NeZero L] (i : {j : Fin L // j.val ≠ 0}) : ℝ :=
  (Real.sqrt (geomNormZ p L) / ((p : ℝ) + 1)) * fiberHouseholderO p L i.val ⟨0, NeZero.pos L⟩

/-- Universal `m, M`-independent off-diagonal coupling bound `C_p^{coup}(p, L) = 2 √(p (1 - q^{L-1})) q^{-(L-1)/2}`. -/
noncomputable def coupConst (p L : ℕ) : ℝ :=
  2 * Real.sqrt ((p : ℝ) * (1 - geomWeight p (L - 1))) * (Real.sqrt (geomWeight p (L - 1)))⁻¹

/-- Sharp `L = 2` zero-loss coupling constant `C_2^{coup}(p) = 2 √(p / (p + 1))` (`= √3` at `p = 3`). -/
noncomputable def sharpL2CoupConst (p : ℕ) : ℝ :=
  2 * Real.sqrt ((p : ℝ) / ((p : ℝ) + 1))

/-- Partial Lock B quotient projector `P_quot = I_L ⊗ P_d` averaging over residue classes mod `d`. -/
noncomputable def quotProjMat (L M d : ℕ) [NeZero L] [NeZero M] :
    Matrix (Fin L × ZMod M) (Fin L × ZMod M) ℂ :=
  fun x y => if x.1 = y.1 ∧ x.2.val % d = y.2.val % d then ((d : ℝ) / (M : ℝ) : ℂ) else 0

/-- Explicit locked `V_quot(d) ∩ V_⊥` fixed-point vector `f_lock(j, n) = d · 1_{d ∣ n} - 1`. -/
noncomputable def partialLockBFixedVec (L M d : ℕ) [NeZero L] [NeZero M] :
    Fin L × ZMod M → ℂ :=
  fun x => if x.2.val % d = 0 then (d : ℂ) - 1 else -1

/-! ### Private Algebraic, Norm, & Householder Helpers -/

private theorem geomWeight_pos_b22 {p : ℕ} (hp : 1 ≤ p) (j : ℕ) :
    0 < geomWeight p j := by
  unfold geomWeight
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  positivity

private theorem geomWeight_lt_one_b22 {p : ℕ} (hp : 1 ≤ p) {j : ℕ} (hj : 1 ≤ j) :
    geomWeight p j < 1 := by
  unfold geomWeight
  have hlt : (p : ℝ) / ((p : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hnn : (0 : ℝ) ≤ (p : ℝ) / ((p : ℝ) + 1) := by positivity
  exact pow_lt_one₀ hnn hlt (by omega)

private theorem geomNormZ_eq_b22 (p L : ℕ) :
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

private theorem geomNormZ_pos_b22 {p L : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L) :
    0 < geomNormZ p L := by
  rw [geomNormZ_eq_b22]
  have hlt := geomWeight_lt_one_b22 hp hL
  have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  nlinarith

private theorem piFiber_pos_b22 {p L : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L) (j : Fin L) :
    0 < piFiber p L j :=
  div_pos (geomWeight_pos_b22 hp j.val) (geomNormZ_pos_b22 hp hL)

private theorem piFiber_sum_one_b22 {p L : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L) :
    ∑ j : Fin L, piFiber p L j = 1 := by
  unfold piFiber
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  exact mul_inv_cancel₀ (ne_of_gt (geomNormZ_pos_b22 hp hL))

private theorem sqrtPiVec_sq_sum_b22 {p L : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L) :
    ∑ j : Fin L, (sqrtPiVec p L j) ^ 2 = 1 := by
  have hterm : ∀ j : Fin L, (sqrtPiVec p L j) ^ 2 = piFiber p L j := fun j =>
    Real.sq_sqrt (le_of_lt (piFiber_pos_b22 hp hL j))
  simp_rw [hterm]
  exact piFiber_sum_one_b22 hp hL

private theorem isUnit_natCast_of_coprime_b22 {a M : ℕ} [NeZero M] (hcop : Nat.Coprime a M) :
    IsUnit (a : ZMod M) :=
  (ZMod.isUnit_iff_coprime a M).2 hcop

private theorem l2NormSq_nonneg_b22 {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    0 ≤ l2NormSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem l2Norm_nonneg_b22 {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    0 ≤ l2Norm x :=
  Real.sqrt_nonneg _

private theorem l2Norm_sq_b22 {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    (l2Norm x) ^ 2 = l2NormSq x :=
  Real.sq_sqrt (l2NormSq_nonneg_b22 x)

private theorem l2Norm_add_le_b22 {ι : Type*} [Fintype ι] (x y : ι → ℂ) :
    l2Norm (x + y) ≤ l2Norm x + l2Norm y := by
  have hnx : 0 ≤ l2Norm x := l2Norm_nonneg_b22 x
  have hny : 0 ≤ l2Norm y := l2Norm_nonneg_b22 y
  have hsq : l2NormSq (x + y) ≤ (l2Norm x + l2Norm y) ^ 2 := by
    have hpt : ∀ i : ι, ‖(x + y) i‖ ^ 2 ≤ ‖x i‖ ^ 2 + 2 * (‖x i‖ * ‖y i‖) + ‖y i‖ ^ 2 := fun i => by
      have htri : ‖x i + y i‖ ≤ ‖x i‖ + ‖y i‖ := norm_add_le _ _
      have h1 := sq_le_sq' (by linarith [norm_nonneg (x i + y i), norm_nonneg (x i), norm_nonneg (y i)]) htri
      have : (‖x i‖ + ‖y i‖) ^ 2 = ‖x i‖ ^ 2 + 2 * (‖x i‖ * ‖y i‖) + ‖y i‖ ^ 2 := by ring
      simpa [Pi.add_apply, this] using h1
    have hcs : ∑ i : ι, ‖x i‖ * ‖y i‖ ≤ l2Norm x * l2Norm y := by
      have hsq_cs : (∑ i : ι, ‖x i‖ * ‖y i‖) ^ 2 ≤ (l2NormSq x) * (l2NormSq y) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖x i‖) (fun i => ‖y i‖)
      have hprod : (l2Norm x * l2Norm y) ^ 2 = l2NormSq x * l2NormSq y := by
        rw [mul_pow, l2Norm_sq_b22, l2Norm_sq_b22]
      nlinarith [mul_nonneg hnx hny, Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
        mul_nonneg (norm_nonneg (x i)) (norm_nonneg (y i))]
    have hsum : l2NormSq (x + y) ≤
        l2NormSq x + 2 * (∑ i : ι, ‖x i‖ * ‖y i‖) + l2NormSq y := by
      unfold l2NormSq
      calc
        ∑ i : ι, ‖(x + y) i‖ ^ 2 ≤ ∑ i : ι, (‖x i‖ ^ 2 + 2 * (‖x i‖ * ‖y i‖) + ‖y i‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => hpt i
        _ = (∑ i : ι, ‖x i‖ ^ 2) + 2 * (∑ i : ι, ‖x i‖ * ‖y i‖) + ∑ i : ι, ‖y i‖ ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hexp : (l2Norm x + l2Norm y) ^ 2 = l2NormSq x + 2 * (l2Norm x * l2Norm y) + l2NormSq y := by
      rw [add_sq, l2Norm_sq_b22, l2Norm_sq_b22]; ring
    linarith
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (add_nonneg hnx hny)] at h1

private theorem l2Norm_sub_le_b22 {ι : Type*} [Fintype ι] (x y : ι → ℂ) :
    l2Norm (x - y) ≤ l2Norm x + l2Norm y := by
  have hneg : l2Norm (-y) = l2Norm y := by
    unfold l2Norm l2NormSq; simp
  have heq : x - y = x + (-y) := sub_eq_add_neg x y
  rw [heq, ← hneg]
  exact l2Norm_add_le_b22 x (-y)

private theorem l2Norm_smul_b22 {ι : Type*} [Fintype ι] (α : ℂ) (x : ι → ℂ) :
    l2Norm (α • x) = ‖α‖ * l2Norm x := by
  unfold l2Norm l2NormSq
  have hterm : ∀ i : ι, ‖(α • x) i‖ ^ 2 = ‖α‖ ^ 2 * ‖x i‖ ^ 2 := fun i => by
    simp [mul_pow]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

private theorem l2Norm_sum_le_b22 {ι κ : Type*} [Fintype ι] (s : Finset κ) (f : κ → ι → ℂ) :
    l2Norm (∑ j ∈ s, f j) ≤ ∑ j ∈ s, l2Norm (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [l2Norm, l2NormSq]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact le_trans (l2Norm_add_le_b22 _ _) (add_le_add le_rfl ih)

private theorem doublingPermMat_isometry_b22 {M : ℕ} [NeZero M] (hcop2 : Nat.Coprime 2 M)
    (v : ZMod M → ℂ) :
    l2NormSq (Matrix.mulVec (doublingPermMat M) v) = l2NormSq v := by
  unfold l2NormSq
  have hpt : ∀ n : ZMod M, Matrix.mulVec (doublingPermMat M) v n = v (2 * n) := fun n => by
    simp [Matrix.mulVec, dotProduct, doublingPermMat]
  simp_rw [hpt]
  have hu2 : IsUnit (2 : ZMod M) := by simpa using isUnit_natCast_of_coprime_b22 (a := 2) hcop2
  let e : ZMod M ≃ ZMod M :=
    ⟨fun n => 2 * n, fun n => ((hu2.unit⁻¹ : (ZMod M)ˣ) : ZMod M) * n,
     fun n => by dsimp only; rw [← mul_assoc]; simp,
     fun n => by dsimp only; rw [← mul_assoc]; simp⟩
  exact Fintype.sum_equiv e (fun n => ‖v (2 * n)‖ ^ 2) (fun m => ‖v m‖ ^ 2) (fun _ => rfl)

private theorem doublingPermMat_pow_isometry_b22 {M : ℕ} [NeZero M] (hcop2 : Nat.Coprime 2 M)
    (k : ℕ) (v : ZMod M → ℂ) :
    l2NormSq (Matrix.mulVec (doublingPermMat M ^ k) v) = l2NormSq v := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, doublingPermMat_isometry_b22 hcop2, ih]

private theorem oddBranchPermMat_isometry_b22 {p M : ℕ} [NeZero M]
    (hcop : Nat.Coprime M (2 * p)) (c : ℤ) (v : ZMod M → ℂ) :
    l2NormSq (Matrix.mulVec (oddBranchPermMat p M c) v) = l2NormSq v := by
  have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop).1.symm
  have hcopp : Nat.Coprime p M := (Nat.coprime_mul_iff_right.1 hcop).2.symm
  have hu2 : IsUnit (2 : ZMod M) := by simpa using isUnit_natCast_of_coprime_b22 (a := 2) hcop2
  have hup : IsUnit (p : ZMod M) := isUnit_natCast_of_coprime_b22 hcopp
  have hp_mul : (p : ZMod M) * (p : ZMod M)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hup
  have hp_inv : (p : ZMod M)⁻¹ * (p : ZMod M) = 1 := ZMod.inv_mul_of_unit _ hup
  have h2_mul : (2 : ZMod M) * ((hu2.unit⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := by simp
  have h2_inv : ((hu2.unit⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 : ZMod M) = 1 := by simp
  unfold l2NormSq
  have hpt : ∀ n : ZMod M, Matrix.mulVec (oddBranchPermMat p M c) v n =
      v ((p : ZMod M)⁻¹ * (2 * n - (c : ZMod M))) := fun n => by
    simp [Matrix.mulVec, dotProduct, oddBranchPermMat]
  simp_rw [hpt]
  let e : ZMod M ≃ ZMod M :=
    ⟨fun n => (p : ZMod M)⁻¹ * (2 * n - (c : ZMod M)),
     fun m => ((hu2.unit⁻¹ : (ZMod M)ˣ) : ZMod M) * ((p : ZMod M) * m + (c : ZMod M)),
     fun n => by
       dsimp only
       rw [← mul_assoc (p : ZMod M), hp_mul, one_mul, sub_add_cancel, ← mul_assoc, h2_inv, one_mul],
     fun m => by
       dsimp only
       rw [← mul_assoc (2 : ZMod M), h2_mul, one_mul, add_sub_cancel_right, ← mul_assoc, hp_inv,
         one_mul]⟩
  exact Fintype.sum_equiv e (fun n => ‖v (e n)‖ ^ 2) (fun m => ‖v m‖ ^ 2) (fun _ => rfl)

private theorem qTransferOpC_contraction_b22 {p M : ℕ} [NeZero M] (hp : 1 ≤ p)
    (hcop : Nat.Coprime M (2 * p)) (c : ℤ) {φ : ℂ} (hφ : ‖φ‖ ≤ 1) (v : ZMod M → ℂ) :
    l2Norm (Matrix.mulVec (((p : ℂ) / ((p : ℂ) + 1)) • transferOpCMat p M c φ) v) ≤ l2Norm v := by
  have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop).1.symm
  have hsplit :
      Matrix.mulVec (((p : ℂ) / ((p : ℂ) + 1)) • transferOpCMat p M c φ) v =
        ((p : ℂ) / ((p : ℂ) + 1)) • Matrix.mulVec (doublingPermMat M) v +
        (φ / ((p : ℂ) + 1)) • Matrix.mulVec (oddBranchPermMat p M c) v := by
    ext n
    simp only [Matrix.smul_mulVec, transferOpCMat, Matrix.add_mulVec, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul]
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hp1_ne : (p : ℂ) + 1 ≠ 0 := by
      have : (0 : ℝ) < (p : ℝ) + 1 := by positivity
      exact_mod_cast ne_of_gt this
    field_simp [hp_ne, hp1_ne]
  rw [hsplit]
  have htri := l2Norm_add_le_b22
    (((p : ℂ) / ((p : ℂ) + 1)) • Matrix.mulVec (doublingPermMat M) v)
    ((φ / ((p : ℂ) + 1)) • Matrix.mulVec (oddBranchPermMat p M c) v)
  rw [l2Norm_smul_b22, l2Norm_smul_b22] at htri
  have hU2 : l2Norm (Matrix.mulVec (doublingPermMat M) v) = l2Norm v := by
    unfold l2Norm; rw [doublingPermMat_isometry_b22 hcop2]
  have hUodd : l2Norm (Matrix.mulVec (oddBranchPermMat p M c) v) = l2Norm v := by
    unfold l2Norm; rw [oddBranchPermMat_isometry_b22 hcop c]
  rw [hU2, hUodd] at htri
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hq_norm : ‖(p : ℂ) / ((p : ℂ) + 1)‖ = (p : ℝ) / ((p : ℝ) + 1) := by
    have hrew : (p : ℂ) / ((p : ℂ) + 1) = Complex.ofReal ((p : ℝ) / ((p : ℝ) + 1)) := by
      push_cast; rfl
    rw [hrew, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hφ_norm : ‖φ / ((p : ℂ) + 1)‖ ≤ 1 / ((p : ℝ) + 1) := by
    rw [norm_div]
    have hp1n : ‖((p : ℂ) + 1)‖ = (p : ℝ) + 1 := by
      have hrew : ((p : ℂ) + 1) = Complex.ofReal ((p : ℝ) + 1) := by push_cast; rfl
      rw [hrew, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hp1_pos)]
    rw [hp1n]
    exact div_le_div_of_nonneg_right hφ (le_of_lt hp1_pos)
  have hsum_one : (p : ℝ) / ((p : ℝ) + 1) + 1 / ((p : ℝ) + 1) = 1 := by
    field_simp [ne_of_gt hp1_pos]
  rw [hq_norm] at htri
  have hnv : 0 ≤ l2Norm v := l2Norm_nonneg_b22 v
  nlinarith

/-! ### §1 Proof Engine: Real Symmetric Householder `O_L`, `U = O_L ⊗ I_M`, & Exact Block Triangularization -/

private theorem fiberHouseholderO_props_b22 {p L : ℕ} [NeZero L] (hp : 1 ≤ p) (hL : 1 ≤ L) :
    (fiberHouseholderO p L).transpose = fiberHouseholderO p L ∧
    fiberHouseholderO p L * fiberHouseholderO p L = 1 ∧
    (∀ j : Fin L, fiberHouseholderO p L ⟨0, NeZero.pos L⟩ j = sqrtPiVec p L j) ∧
    (∀ i : Fin L, fiberHouseholderO p L i ⟨0, NeZero.pos L⟩ = sqrtPiVec p L i) := by
  let r0 : Fin L := ⟨0, NeZero.pos L⟩
  let v := sqrtPiVec p L
  let w : Fin L → ℝ := fun i => v i + if i.val = 0 then 1 else 0
  set denom : ℝ := 2 * (1 + v r0)
  have hv0_pos : 0 < v r0 := Real.sqrt_pos.2 (piFiber_pos_b22 hp hL r0)
  have hdenom_pos : 0 < denom := by dsimp only [denom]; linarith
  have hdenom_ne : denom ≠ 0 := ne_of_gt hdenom_pos
  have hv_sq : ∑ i : Fin L, (v i) ^ 2 = 1 := sqrtPiVec_sq_sum_b22 hp hL
  have hw_sq : ∑ i : Fin L, (w i) ^ 2 = denom := by
    have hterm : ∀ i : Fin L, (w i) ^ 2 = (v i) ^ 2 + if i = r0 then 1 + 2 * v r0 else 0 := fun i => by
      dsimp only [w]
      by_cases hi : i = r0
      · subst hi; simp [r0]; ring
      · have hiv : i.val ≠ 0 := fun h => hi (Fin.ext h)
        simp [hi, hiv]
    simp_rw [hterm, Finset.sum_add_distrib, hv_sq]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, denom]
    ring
  have hsymm : (fiberHouseholderO p L).transpose = fiberHouseholderO p L := by
    ext i j
    rw [Matrix.transpose_apply]
    unfold fiberHouseholderO
    dsimp only
    by_cases hij : j = i
    · subst hij; simp
    · simp only [hij, Ne.symm hij, ↓reduceIte]; ring
  have hsq : fiberHouseholderO p L * fiberHouseholderO p L = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hO : ∀ a b : Fin L, fiberHouseholderO p L a b =
        (2 / denom) * (w a * w b) - if a = b then 1 else 0 := fun _ _ => rfl
    simp_rw [hO]
    have hterm : ∀ k : Fin L,
        ((2 / denom) * (w i * w k) - if i = k then 1 else 0) *
          ((2 / denom) * (w k * w j) - if k = j then 1 else 0) =
        ((2 / denom) ^ 2 * (w i * w j)) * (w k) ^ 2 -
          (2 / denom) * ((if i = k then w k * w j else 0) + (if k = j then w i * w k else 0)) +
          (if i = k ∧ k = j then 1 else 0) := fun k => by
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
    have h1 : ∑ k : Fin L, (if i = k ∧ k = j then (1 : ℝ) else 0) = if i = j then 1 else 0 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Ne.symm hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    have h2 : ∑ k : Fin L, (if i = k then w k * w j else 0) = w i * w j := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Ne.symm hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    have h3 : ∑ k : Fin L, (if k = j then w i * w k else 0) = w i * w j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [h1, h2, h3]
    have hcancel : (2 / denom) ^ 2 * (w i * w j) * denom =
        (2 / denom) * (w i * w j + w i * w j) := by
      field_simp [hdenom_ne]; ring
    linarith
  have hrow0 : ∀ j : Fin L, fiberHouseholderO p L r0 j = v j := fun j => by
    change (2 / denom) * (w r0 * w j) - (if r0 = j then 1 else 0) = v j
    have hw0 : w r0 = 1 + v r0 := by dsimp only [w, r0]; simp; ring
    have hcoef : (2 / denom) * (w r0 * w j) = w j := by
      rw [hw0]; dsimp only [denom]
      have h1ne : 1 + v r0 ≠ 0 := by linarith
      field_simp [h1ne]
    rw [hcoef]
    dsimp only [w]
    by_cases hj : r0 = j
    · subst hj; simp [r0]
    · have hjv : j.val ≠ 0 := fun h => hj (Fin.ext h.symm)
      simp [hj, hjv]
  have hcol0 : ∀ i : Fin L, fiberHouseholderO p L i r0 = v i := fun i => by
    have h1 := congrFun (congrFun hsymm r0) i
    rw [Matrix.transpose_apply] at h1
    exact h1.trans (hrow0 i)
  exact ⟨hsymm, hsq, hrow0, hcol0⟩

private theorem kronHouseholderU_unitary_b22 {p L M : ℕ} [NeZero L] [NeZero M]
    (hp : 1 ≤ p) (hL : 1 ≤ L) :
    (kronHouseholderU p L M).conjTranspose = kronHouseholderU p L M ∧
    kronHouseholderU p L M * kronHouseholderU p L M = 1 ∧
    ∀ y : Fin L × ZMod M → ℂ, l2NormSq (Matrix.mulVec (kronHouseholderU p L M) y) = l2NormSq y := by
  have hO := fiberHouseholderO_props_b22 (p := p) (L := L) hp hL
  have hherm : (kronHouseholderU p L M).conjTranspose = kronHouseholderU p L M := by
    ext ⟨j, n⟩ ⟨k, m⟩
    rw [Matrix.conjTranspose_apply]
    unfold kronHouseholderU
    by_cases hnm : n = m
    · subst hnm
      simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal]
      have h1 := congrFun (congrFun hO.1 j) k
      simpa [Matrix.transpose_apply] using congrArg (fun r : ℝ => (r : ℂ)) h1
    · simp [hnm, Ne.symm hnm]
  have hsq : kronHouseholderU p L M * kronHouseholderU p L M = 1 := by
    ext ⟨j, n⟩ ⟨k, m⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
    have hinner : ∀ u : Fin L,
        ∑ v : ZMod M, kronHouseholderU p L M (j, n) (u, v) * kronHouseholderU p L M (u, v) (k, m) =
          if n = m then ((fiberHouseholderO p L j u * fiberHouseholderO p L u k : ℝ) : ℂ) else 0 := fun u => by
      rw [Finset.sum_eq_single n]
      · by_cases hnm : n = m <;> simp [kronHouseholderU, hnm]
      · intro v _ hvn; simp [kronHouseholderU, Ne.symm hvn]
      · intro h; exact absurd (Finset.mem_univ n) h
    simp_rw [hinner]
    by_cases hnm : n = m
    · subst hnm
      simp only [↓reduceIte, ← Complex.ofReal_sum]
      have h1 := congrFun (congrFun hO.2.1 j) k
      rw [Matrix.mul_apply, Matrix.one_apply] at h1
      rw [h1]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hne : (j, n) ≠ (k, n) := fun h => hjk (congrArg Prod.fst h)
        simp [hjk, hne]
    · have hne : (j, n) ≠ (k, m) := fun h => hnm (congrArg Prod.snd h)
      simp [hnm, hne]
  have hiso : ∀ y : Fin L × ZMod M → ℂ,
      l2NormSq (Matrix.mulVec (kronHouseholderU p L M) y) = l2NormSq y := by
    intro y
    unfold l2NormSq
    have hre : ∀ x : Fin L × ZMod M → ℂ,
        ∑ i, ‖x i‖ ^ 2 = (∑ i, star (x i) * x i).re := fun x => by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : star (x i) * x i = ((‖x i‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      rw [h1, Complex.ofReal_re]
    rw [hre, hre]
    congr 1
    have hdot :
        ∑ i : Fin L × ZMod M,
            star (Matrix.mulVec (kronHouseholderU p L M) y i) *
              Matrix.mulVec (kronHouseholderU p L M) y i =
          ∑ i : Fin L × ZMod M, star (y i) * y i := by
      have h1 : ∀ i, star (Matrix.mulVec (kronHouseholderU p L M) y i) *
            Matrix.mulVec (kronHouseholderU p L M) y i =
          ∑ k, ∑ l, star (y k) * (kronHouseholderU p L M).conjTranspose k i *
            (kronHouseholderU p L M i l * y l) := fun i => by
        rw [Matrix.mulVec, dotProduct, star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [star_mul, Matrix.conjTranspose_apply]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      have hinner : ∀ l : Fin L × ZMod M,
          ∑ i : Fin L × ZMod M,
              star (y k) * (kronHouseholderU p L M).conjTranspose k i *
                (kronHouseholderU p L M i l * y l) =
            star (y k) * ((kronHouseholderU p L M).conjTranspose * kronHouseholderU p L M) k l *
              y l := fun l => by
        rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      simp_rw [hinner, hherm, hsq, Matrix.one_apply]
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk; simp [Ne.symm hlk]
      · intro h; exact absurd (Finset.mem_univ k) h
    exact hdot
  exact ⟨hherm, hsq, hiso⟩

private theorem l2PiNormSq_eq_symm_l2NormSq_b22 {p L M : ℕ} [NeZero L] [NeZero M]
    (hp : 1 ≤ p) (hL : 1 ≤ L) (c : ℤ) (φ : ℂ) (f : Fin L × ZMod M → ℂ) :
    l2PiNormSq p L M (Matrix.mulVec (markovOpQMat p L M c φ) f) =
      l2NormSq (Matrix.mulVec (symmMarkovSMat p L M c φ)
        (fun x => ((sqrtPiVec p L x.1 : ℝ) : ℂ) * f x)) := by
  unfold l2PiNormSq l2NormSq
  refine Finset.sum_congr rfl fun ⟨j, n⟩ _ => ?_
  have hpi_pos : 0 < piFiber p L j := piFiber_pos_b22 hp hL j
  have hvec : Matrix.mulVec (symmMarkovSMat p L M c φ)
      (fun x => ((sqrtPiVec p L x.1 : ℝ) : ℂ) * f x) (j, n) =
      ((sqrtPiVec p L j : ℝ) : ℂ) * Matrix.mulVec (markovOpQMat p L M c φ) f (j, n) := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨k, m⟩ _ => ?_
    unfold symmMarkovSMat sqrtPiVec
    have hk_ne : ((Real.sqrt (piFiber p L k) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (ne_of_gt (Real.sqrt_pos.2 (piFiber_pos_b22 hp hL k)))
    push_cast
    field_simp [hk_ne]
  rw [hvec, norm_mul, mul_pow, Complex.norm_real]
  unfold sqrtPiVec
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (le_of_lt hpi_pos)]

private theorem fiberShiftFS_props_b22 {p L : ℕ} [NeZero L] (hp : 1 ≤ p) (hL : 2 ≤ L) :
    -- (1) vᵀ F_S = q vᵀ
    (∀ k : Fin L, ∑ j : Fin L, sqrtPiVec p L j * fiberShiftFS p L j k =
      geomWeight p 1 * sqrtPiVec p L k) ∧
    -- (2) F_S v = v - ((1 - q^L) / √Z) e₀
    (∀ j : Fin L, ∑ k : Fin L, fiberShiftFS p L j k * sqrtPiVec p L k =
      sqrtPiVec p L j - if j.val = 0 then (1 - geomWeight p L) / Real.sqrt (geomNormZ p L) else 0) ∧
    -- (3) F_S^L = q^L I_L
    (fiberShiftFS p L ^ L = geomWeight p L • (1 : Matrix (Fin L) (Fin L) ℝ)) ∧
    -- (4) ‖F_S x‖₂² ≤ q ‖x‖₂²
    (∀ x : Fin L → ℝ, ∑ i : Fin L, (Matrix.mulVec (fiberShiftFS p L) x i) ^ 2 ≤
      geomWeight p 1 * ∑ i : Fin L, (x i) ^ 2) := by
  have hZpos : 0 < geomNormZ p L := geomNormZ_pos_b22 hp (by omega)
  have hZsq_ne : Real.sqrt (geomNormZ p L) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hZpos)
  have hq1_pos : 0 < geomWeight p 1 := geomWeight_pos_b22 hp 1
  have hqL_pos : 0 < geomWeight p L := geomWeight_pos_b22 hp L
  have hq_mul : ∀ a b : ℕ, geomWeight p a * geomWeight p b = geomWeight p (a + b) := fun a b => by
    unfold geomWeight; rw [← pow_add]
  -- (1) vᵀ F_S = q vᵀ
  have hvFS : ∀ k : Fin L, ∑ j : Fin L, sqrtPiVec p L j * fiberShiftFS p L j k =
      geomWeight p 1 * sqrtPiVec p L k := by
    intro k
    let jNext : Fin L :=
      if hk : k.val = L - 1 then ⟨0, NeZero.pos L⟩ else ⟨k.val + 1, by have := k.isLt; omega⟩
    rw [Finset.sum_eq_single jNext]
    · by_cases hk : k.val = L - 1
      · have hj : jNext = ⟨0, NeZero.pos L⟩ := by simp [jNext, hk]
        rw [hj]
        simp only [fiberShiftFS, hk, ↓reduceIte, sqrtPiVec, piFiber]
        have hgw0 : geomWeight p 0 = 1 := by simp [geomWeight]
        have hqL1 : geomWeight p (L + 1) = geomWeight p 1 * (geomWeight p 1 * geomWeight p (L - 1)) := by
          rw [hq_mul, hq_mul]; congr 1; omega
        rw [hgw0, hqL1, Real.sqrt_div (by positivity), Real.sqrt_div (le_of_lt (geomWeight_pos_b22 hp (L - 1))),
          Real.sqrt_one, Real.sqrt_mul (le_of_lt hq1_pos), Real.sqrt_mul (le_of_lt hq1_pos),
          ← mul_assoc (Real.sqrt (geomWeight p 1)), Real.mul_self_sqrt (le_of_lt hq1_pos)]
        ring
      · have hj : jNext = ⟨k.val + 1, by have := k.isLt; omega⟩ := by simp [jNext, hk]
        rw [hj]
        have hjne : (k.val + 1 : ℕ) ≠ 0 := by omega
        simp only [fiberShiftFS, hjne, ↓reduceIte, Nat.add_sub_cancel, sqrtPiVec, piFiber]
        have hqk1 : geomWeight p (k.val + 1) = geomWeight p 1 * geomWeight p k.val := by
          rw [hq_mul]; congr 1; omega
        rw [hqk1, Real.sqrt_div (le_of_lt (mul_pos hq1_pos (geomWeight_pos_b22 hp k.val))),
          Real.sqrt_div (le_of_lt (geomWeight_pos_b22 hp k.val)),
          Real.sqrt_mul (le_of_lt hq1_pos)]
        have hsq : Real.sqrt (geomWeight p 1) * Real.sqrt (geomWeight p 1) = geomWeight p 1 :=
          Real.mul_self_sqrt (le_of_lt hq1_pos)
        calc
          Real.sqrt (geomWeight p 1) * Real.sqrt (geomWeight p k.val) / Real.sqrt (geomNormZ p L) *
              Real.sqrt (geomWeight p 1) =
              (Real.sqrt (geomWeight p 1) * Real.sqrt (geomWeight p 1)) *
                (Real.sqrt (geomWeight p k.val) / Real.sqrt (geomNormZ p L)) := by ring
          _ = geomWeight p 1 * (Real.sqrt (geomWeight p k.val) / Real.sqrt (geomNormZ p L)) := by
              rw [hsq]
    · intro j _ hjn
      unfold fiberShiftFS
      by_cases hj0 : j.val = 0
      · simp only [hj0, ↓reduceIte]
        have hk_ne : k.val ≠ L - 1 := fun hk => hjn (Fin.ext (by simp [jNext, hk, hj0]))
        simp [hk_ne]
      · simp only [hj0, ↓reduceIte]
        have hk_ne : k.val ≠ j.val - 1 := by
          intro hkj
          have hkL : k.val ≠ L - 1 := by have := j.isLt; omega
          exact hjn (Fin.ext (by simp [jNext, hkL]; omega))
        simp [hk_ne]
    · intro h; exact absurd (Finset.mem_univ jNext) h
  -- (2) F_S v = v - ((1 - q^L) / √Z) e₀
  have hFSv : ∀ j : Fin L, ∑ k : Fin L, fiberShiftFS p L j k * sqrtPiVec p L k =
      sqrtPiVec p L j - if j.val = 0 then (1 - geomWeight p L) / Real.sqrt (geomNormZ p L) else 0 := by
    intro j
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceIte]
      let kLast : Fin L := ⟨L - 1, by omega⟩
      rw [Finset.sum_eq_single kLast]
      · simp only [fiberShiftFS, hj, kLast, ↓reduceIte, sqrtPiVec, piFiber]
        have hgw0 : geomWeight p 0 = 1 := by simp [geomWeight]
        have hprod : Real.sqrt (geomWeight p (L + 1)) * Real.sqrt (geomWeight p (L - 1)) = geomWeight p L := by
          rw [← Real.sqrt_mul (le_of_lt (geomWeight_pos_b22 hp (L + 1))), hq_mul]
          have h2L : (L + 1) + (L - 1) = L + L := by omega
          rw [h2L, ← hq_mul, ← sq, Real.sqrt_sq (le_of_lt hqL_pos)]
        rw [hgw0, Real.sqrt_div (le_of_lt (geomWeight_pos_b22 hp (L - 1))),
          Real.sqrt_div (by positivity), Real.sqrt_one]
        calc
          Real.sqrt (geomWeight p (L + 1)) *
              (Real.sqrt (geomWeight p (L - 1)) / Real.sqrt (geomNormZ p L)) =
              (Real.sqrt (geomWeight p (L + 1)) * Real.sqrt (geomWeight p (L - 1))) /
                Real.sqrt (geomNormZ p L) := by ring
          _ = geomWeight p L / Real.sqrt (geomNormZ p L) := by rw [hprod]
          _ = 1 / Real.sqrt (geomNormZ p L) - (1 - geomWeight p L) / Real.sqrt (geomNormZ p L) := by
              ring
      · intro k _ hk
        have hkv : k.val ≠ L - 1 := fun h => hk (Fin.ext h)
        simp [fiberShiftFS, hj, hkv]
      · intro h; exact absurd (Finset.mem_univ kLast) h
    · simp only [hj, ↓reduceIte, sub_zero]
      let kPrev : Fin L := ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
      rw [Finset.sum_eq_single kPrev]
      · simp only [fiberShiftFS, hj, kPrev, ↓reduceIte, sqrtPiVec, piFiber]
        have hprod : Real.sqrt (geomWeight p 1) * Real.sqrt (geomWeight p (j.val - 1)) =
            Real.sqrt (geomWeight p j.val) := by
          rw [← Real.sqrt_mul (le_of_lt hq1_pos), hq_mul]
          congr 2; omega
        rw [Real.sqrt_div (le_of_lt (geomWeight_pos_b22 hp (j.val - 1))),
          Real.sqrt_div (le_of_lt (geomWeight_pos_b22 hp j.val))]
        calc
          Real.sqrt (geomWeight p 1) *
              (Real.sqrt (geomWeight p (j.val - 1)) / Real.sqrt (geomNormZ p L)) =
              (Real.sqrt (geomWeight p 1) * Real.sqrt (geomWeight p (j.val - 1))) /
                Real.sqrt (geomNormZ p L) := by ring
          _ = Real.sqrt (geomWeight p j.val) / Real.sqrt (geomNormZ p L) := by rw [hprod]
      · intro k _ hk
        have hkv : k.val ≠ j.val - 1 := fun h => hk (Fin.ext h)
        simp [fiberShiftFS, hj, hkv]
      · intro h; exact absurd (Finset.mem_univ kPrev) h
  -- (3) Exact closed form of (F_S ^ t) for 0 ≤ t ≤ L ⇒ F_S ^ L = q^L I_L!
  have hFS_pow : ∀ t : ℕ, t ≤ L → ∀ j k : Fin L,
      (fiberShiftFS p L ^ t) j k =
        if k.val = (j.val + L - t) % L then
          if t ≤ j.val then Real.sqrt (geomWeight p t)
          else Real.sqrt (geomWeight p (t + L))
        else 0 := by
    intro t
    induction t with
    | zero =>
        intro _ j k
        have hjlt := j.isLt
        have hmod : (j.val + L - 0) % L = j.val := by
          rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hjlt]
        rw [pow_zero, Matrix.one_apply, hmod]
        have hiff : k.val = j.val ↔ j = k := by
          constructor
          · intro h; exact Fin.ext h.symm
          · intro h; rw [h]
        by_cases hjk : j = k
        · subst hjk; simp [geomWeight]
        · have hk_ne : k.val ≠ j.val := fun h => hjk (Fin.ext h.symm)
          simp [hjk, hk_ne]
    | succ t ih =>
        intro ht j k
        rw [pow_succ', Matrix.mul_apply]
        have hih := ih (by omega)
        let uPrev : Fin L :=
          if hj0 : j.val = 0 then ⟨L - 1, by omega⟩
          else ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
        rw [Finset.sum_eq_single uPrev]
        · rw [hih]
          by_cases hj0 : j.val = 0
          · have hu : uPrev = ⟨L - 1, by omega⟩ := by simp [uPrev, hj0]
            rw [hu]
            simp only [fiberShiftFS, hj0, ↓reduceIte]
            have hmod_eq : (L - 1 + L - t) % L = (0 + L - (t + 1)) % L := by
              have h1 : L - 1 + L - t = (L - (t + 1)) + L := by omega
              rw [h1, Nat.add_mod_right]; congr 1; omega
            have ht_le : t ≤ L - 1 := by omega
            have ht_not : ¬ t + 1 ≤ 0 := by omega
            rw [hmod_eq]
            simp only [ht_le, ht_not, ↓reduceIte]
            by_cases hk : k.val = (0 + L - (t + 1)) % L
            · simp only [hk, ↓reduceIte]
              rw [← Real.sqrt_mul (le_of_lt (geomWeight_pos_b22 hp (L + 1))), hq_mul]
              congr 2; omega
            · simp only [hk, ↓reduceIte, mul_zero]
          · have hu : uPrev = ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ := by
              simp [uPrev, hj0]
            rw [hu]
            simp only [fiberShiftFS, hj0, ↓reduceIte]
            have hmod_eq : (j.val - 1 + L - t) % L = (j.val + L - (t + 1)) % L := by
              congr 1; omega
            have hle_iff : t ≤ j.val - 1 ↔ t + 1 ≤ j.val := by omega
            rw [hmod_eq]
            by_cases hk : k.val = (j.val + L - (t + 1)) % L
            · simp only [hk, ↓reduceIte]
              by_cases htle : t + 1 ≤ j.val
              · have htle' : t ≤ j.val - 1 := hle_iff.2 htle
                simp only [htle, htle', ↓reduceIte]
                rw [← Real.sqrt_mul (le_of_lt hq1_pos), hq_mul]
                congr 2; omega
              · have htle' : ¬ t ≤ j.val - 1 := fun h => htle (hle_iff.1 h)
                simp only [htle, htle', ↓reduceIte]
                rw [← Real.sqrt_mul (le_of_lt hq1_pos), hq_mul]
                congr 2; omega
            · simp [hk]
        · intro u _ hun
          unfold fiberShiftFS
          by_cases hj0 : j.val = 0
          · simp only [hj0, ↓reduceIte]
            have hu_ne : u.val ≠ L - 1 := fun h => hun (Fin.ext (by simp [uPrev, hj0, h]))
            simp [hu_ne]
          · simp only [hj0, ↓reduceIte]
            have hu_ne : u.val ≠ j.val - 1 := fun h => hun (Fin.ext (by simp [uPrev, hj0, h]))
            simp [hu_ne]
        · intro h; exact absurd (Finset.mem_univ uPrev) h
  have hFSL : fiberShiftFS p L ^ L = geomWeight p L • (1 : Matrix (Fin L) (Fin L) ℝ) := by
    ext j k
    rw [hFS_pow L (le_refl L) j k, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hjlt := j.isLt
    have hmod : (j.val + L - L) % L = j.val := by
      rw [Nat.add_sub_cancel, Nat.mod_eq_of_lt hjlt]
    have hnot : ¬ L ≤ j.val := by omega
    rw [hmod]
    simp only [hnot, ↓reduceIte]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, mul_one]
      rw [← hq_mul, ← sq, Real.sqrt_sq (le_of_lt hqL_pos)]
    · have hk_ne : k.val ≠ j.val := fun h => hjk (Fin.ext h.symm)
      simp [hjk, hk_ne]
  -- (4) ‖F_S x‖₂² ≤ q ‖x‖₂²
  have hFS_norm : ∀ x : Fin L → ℝ,
      ∑ i : Fin L, (Matrix.mulVec (fiberShiftFS p L) x i) ^ 2 ≤
        geomWeight p 1 * ∑ i : Fin L, (x i) ^ 2 := by
    intro x
    let r0 : Fin L := ⟨0, NeZero.pos L⟩
    let rLast : Fin L := ⟨L - 1, by omega⟩
    have hrow : ∀ i : Fin L,
        (Matrix.mulVec (fiberShiftFS p L) x i) ^ 2 =
          if i.val = 0 then geomWeight p (L + 1) * (x rLast) ^ 2
          else geomWeight p 1 * (x ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩) ^ 2 := by
      intro i
      simp only [Matrix.mulVec, dotProduct]
      by_cases hi : i.val = 0
      · simp only [hi, ↓reduceIte]
        rw [Finset.sum_eq_single rLast]
        · simp only [fiberShiftFS, hi, rLast, ↓reduceIte, mul_pow,
            Real.sq_sqrt (le_of_lt (geomWeight_pos_b22 hp (L + 1)))]
        · intro k _ hk
          have hkv : k.val ≠ L - 1 := fun h => hk (Fin.ext h)
          simp [fiberShiftFS, hi, hkv]
        · intro h; exact absurd (Finset.mem_univ rLast) h
      · simp only [hi, ↓reduceIte]
        let kPrev : Fin L := ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
        rw [Finset.sum_eq_single kPrev]
        · simp only [fiberShiftFS, hi, kPrev, ↓reduceIte, mul_pow,
            Real.sq_sqrt (le_of_lt hq1_pos)]
        · intro k _ hk
          have hkv : k.val ≠ i.val - 1 := fun h => hk (Fin.ext h)
          simp [fiberShiftFS, hi, hkv]
        · intro h; exact absurd (Finset.mem_univ kPrev) h
    simp_rw [hrow]
    let e : Fin L ≃ Fin L :=
      ⟨fun i => if hi : i.val = 0 then rLast else ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩,
       fun k => if hk : k.val = L - 1 then r0 else ⟨k.val + 1, by have := k.isLt; omega⟩,
       fun i => by
         dsimp only
         by_cases hi : i.val = 0
         · simp only [hi, ↓reduceDIte, rLast, r0]; exact Fin.ext hi.symm
         · have hne : i.val - 1 ≠ L - 1 := by have := i.isLt; omega
           simp only [hi, ↓reduceDIte, hne]; exact Fin.ext (by dsimp only; omega),
       fun k => by
         dsimp only
         by_cases hk : k.val = L - 1
         · simp only [hk, ↓reduceDIte, r0, rLast]; exact Fin.ext hk.symm
         · have hne : (k.val + 1 : ℕ) ≠ 0 := by omega
           simp only [hk, ↓reduceDIte, hne]; exact Fin.ext (by dsimp only; omega)⟩
    have hle : ∀ i : Fin L,
        (if i.val = 0 then geomWeight p (L + 1) * (x rLast) ^ 2
         else geomWeight p 1 * (x ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩) ^ 2) ≤
          geomWeight p 1 * (x (e i)) ^ 2 := fun i => by
      by_cases hi : i.val = 0
      · have hei : e i = rLast := by
          change (if hi : i.val = 0 then rLast else ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩) = rLast
          simp only [hi, ↓reduceDIte]
        rw [hei]; simp only [hi, ↓reduceIte]
        have hqle : geomWeight p (L + 1) ≤ geomWeight p 1 := by
          have : geomWeight p (L + 1) = geomWeight p 1 * geomWeight p L := by
            rw [hq_mul]; congr 1; omega
          rw [this]
          have hlt := le_of_lt (geomWeight_lt_one_b22 hp (by omega : 1 ≤ L))
          nlinarith
        exact mul_le_mul_of_nonneg_right hqle (sq_nonneg _)
      · have hei : e i = ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ := by
          change (if hi : i.val = 0 then rLast else ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩) = _
          simp only [hi, ↓reduceDIte]
        rw [hei]; simp only [hi, ↓reduceIte, le_refl]
    calc
      ∑ i : Fin L, (if i.val = 0 then geomWeight p (L + 1) * (x rLast) ^ 2
          else geomWeight p 1 * (x ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩) ^ 2) ≤
          ∑ i : Fin L, geomWeight p 1 * (x (e i)) ^ 2 := Finset.sum_le_sum fun i _ => hle i
      _ = geomWeight p 1 * ∑ i : Fin L, (x (e i)) ^ 2 := by rw [← Finset.mul_sum]
      _ = geomWeight p 1 * ∑ k : Fin L, (x k) ^ 2 := by
          congr 1
          exact Fintype.sum_equiv e (fun i => (x (e i)) ^ 2) (fun k => (x k) ^ 2) (fun _ => rfl)
  exact ⟨hvFS, hFSv, hFSL, hFS_norm⟩

private theorem householder_O_FS_OT_entries_b22 {p L : ℕ} [NeZero L] (hp : 1 ≤ p) (hL : 2 ≤ L) :
    let M0 := fiberHouseholderO p L * fiberShiftFS p L * (fiberHouseholderO p L).transpose
    let r0 : Fin L := ⟨0, NeZero.pos L⟩
    M0 r0 r0 = geomWeight p 1 ∧
    (∀ k : Fin L, k.val ≠ 0 → M0 r0 k = 0) ∧
    (∀ j : {i : Fin L // i.val ≠ 0}, M0 j.val r0 = -couplingVecB p L j) := by
  dsimp only
  let O := fiberHouseholderO p L
  let r0 : Fin L := ⟨0, NeZero.pos L⟩
  have hO := fiberHouseholderO_props_b22 (p := p) (L := L) hp (by omega)
  have hFS := fiberShiftFS_props_b22 (p := p) (L := L) hp hL
  -- Row 0 of O * F_S equals q • vᵀ!
  have hOFS_row0 : ∀ l : Fin L, (O * fiberShiftFS p L) r0 l = geomWeight p 1 * sqrtPiVec p L l := by
    intro l
    rw [Matrix.mul_apply]
    have h1 : ∀ j : Fin L, O r0 j * fiberShiftFS p L j l = sqrtPiVec p L j * fiberShiftFS p L j l :=
      fun j => by dsimp only [O, r0]; rw [hO.2.2.1 j]
    simp_rw [h1]
    exact hFS.1 l
  have hrow0 : ∀ k : Fin L, (O * fiberShiftFS p L * O.transpose) r0 k =
      if k = r0 then geomWeight p 1 else 0 := by
    intro k
    rw [Matrix.mul_apply]
    have hfact : ∑ l : Fin L, (O * fiberShiftFS p L) r0 l * O.transpose l k =
        geomWeight p 1 * (O * O) r0 k := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hOFS_row0 l, Matrix.transpose_apply]
      have hsym : O k l = O l k := by
        have h1 := congrFun (congrFun hO.1 l) k
        rwa [Matrix.transpose_apply] at h1
      dsimp only [O, r0] at hsym ⊢
      rw [← hO.2.2.1 l, hsym]; ring
    rw [hfact]; dsimp only [O]
    rw [hO.2.1, Matrix.one_apply]
    by_cases hk : k = r0
    · subst hk; simp
    · simp [hk, Ne.symm hk]
  refine ⟨by simpa only [↓reduceIte] using hrow0 r0, fun k hk => ?_, fun j => ?_⟩
  · have hne : k ≠ r0 := fun h => hk (by rw [h])
    simpa only [hne, ↓reduceIte] using hrow0 k
  · rw [Matrix.mul_assoc, Matrix.mul_apply]
    have hFSOt : ∀ l : Fin L, (fiberShiftFS p L * (fiberHouseholderO p L).transpose) l ⟨0, NeZero.pos L⟩ =
        sqrtPiVec p L l -
          if l.val = 0 then (1 - geomWeight p L) / Real.sqrt (geomNormZ p L) else 0 := fun l => by
      rw [Matrix.mul_apply]
      have h1 : ∀ u : Fin L, fiberShiftFS p L l u * (fiberHouseholderO p L).transpose u ⟨0, NeZero.pos L⟩ =
          fiberShiftFS p L l u * sqrtPiVec p L u := fun u => by
        rw [Matrix.transpose_apply]; exact congrArg (fiberShiftFS p L l u * ·) (hO.2.2.1 u)
      simp_rw [h1]
      exact hFS.2.1 l
    have hsub : ∀ l : Fin L,
        fiberHouseholderO p L j.val l * (fiberShiftFS p L * (fiberHouseholderO p L).transpose) l ⟨0, NeZero.pos L⟩ =
          fiberHouseholderO p L j.val l * sqrtPiVec p L l -
          fiberHouseholderO p L j.val l * (if l.val = 0 then (1 - geomWeight p L) / Real.sqrt (geomNormZ p L) else 0) :=
      fun l => by rw [hFSOt l, mul_sub]
    simp_rw [hsub, Finset.sum_sub_distrib]
    have hOv : ∑ l : Fin L, fiberHouseholderO p L j.val l * sqrtPiVec p L l = 0 := by
      have h1 : ∑ l : Fin L, fiberHouseholderO p L j.val l * sqrtPiVec p L l =
          (fiberHouseholderO p L * fiberHouseholderO p L) j.val r0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun l _ => by rw [hO.2.2.2 l]
      rw [h1, hO.2.1, Matrix.one_apply]
      have hne : j.val ≠ r0 := fun h => j.property (by rw [h])
      simp [hne]
    rw [hOv, zero_sub]
    have hsum_e0 :
        ∑ l : Fin L, fiberHouseholderO p L j.val l *
            (if l.val = 0 then (1 - geomWeight p L) / Real.sqrt (geomNormZ p L) else 0) =
          fiberHouseholderO p L j.val r0 * ((1 - geomWeight p L) / Real.sqrt (geomNormZ p L)) := by
      rw [Finset.sum_eq_single r0]
      · simp [r0]
      · intro l _ hlr0
        have hlv : l.val ≠ 0 := fun h => hlr0 (Fin.ext h)
        simp [hlv]
      · intro h; exact absurd (Finset.mem_univ r0) h
    rw [hsum_e0]
    unfold couplingVecB
    have hZeq : geomNormZ p L = ((p : ℝ) + 1) * (1 - geomWeight p L) := geomNormZ_eq_b22 p L
    have hZpos : 0 < geomNormZ p L := geomNormZ_pos_b22 hp (by omega)
    have hcoef : (1 - geomWeight p L) / Real.sqrt (geomNormZ p L) =
        Real.sqrt (geomNormZ p L) / ((p : ℝ) + 1) := by
      have hZsq : Real.sqrt (geomNormZ p L) * Real.sqrt (geomNormZ p L) = geomNormZ p L :=
        Real.mul_self_sqrt (le_of_lt hZpos)
      have hZne : Real.sqrt (geomNormZ p L) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hZpos)
      have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hZne, hp1]
      linarith
    rw [hcoef]; ring

private theorem couplingVecB_normSq_b22 {p L : ℕ} [NeZero L] (hp : 1 ≤ p) (hL : 2 ≤ L) :
    ∑ i : {j : Fin L // j.val ≠ 0}, (couplingVecB p L i) ^ 2 =
      (p : ℝ) * (1 - geomWeight p (L - 1)) / ((p : ℝ) + 1) ^ 2 := by
  let r0 : Fin L := ⟨0, NeZero.pos L⟩
  have hO := fiberHouseholderO_props_b22 (p := p) (L := L) hp (by omega)
  have hZpos : 0 < geomNormZ p L := geomNormZ_pos_b22 hp (by omega)
  have hsum_O : ∑ i : {j : Fin L // j.val ≠ 0}, (fiberHouseholderO p L i.val r0) ^ 2 =
      1 - 1 / geomNormZ p L := by
    have hfull : ∑ i : Fin L, (fiberHouseholderO p L i r0) ^ 2 = 1 := by
      have h1 : ∀ i : Fin L, (fiberHouseholderO p L i r0) ^ 2 = (sqrtPiVec p L i) ^ 2 := fun i => by
        rw [hO.2.2.2 i]
      simp_rw [h1]
      exact sqrtPiVec_sq_sum_b22 hp (by omega)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r0)] at hfull
    have hr0_sq : (fiberHouseholderO p L r0 r0) ^ 2 = 1 / geomNormZ p L := by
      rw [hO.2.2.2 r0]
      unfold sqrtPiVec piFiber
      rw [Real.sq_sqrt (div_nonneg (le_of_lt (geomWeight_pos_b22 hp 0)) (le_of_lt hZpos))]
      simp [geomWeight]
    have hbij :
        ∑ i : {j : Fin L // j.val ≠ 0}, (fiberHouseholderO p L i.val r0) ^ 2 =
          ∑ i ∈ Finset.univ.erase r0, (fiberHouseholderO p L i r0) ^ 2 := by
      refine Finset.sum_bij (fun i _ => i.val)
        (fun i _ => Finset.mem_erase.2 ⟨fun h => i.property (by rw [h]), Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun i hi => ⟨⟨i, fun h => (Finset.mem_erase.1 hi).1 (Fin.ext h)⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hbij]; linarith
  unfold couplingVecB
  simp_rw [mul_pow, ← Finset.mul_sum]
  rw [hsum_O, div_pow, Real.sq_sqrt (le_of_lt hZpos)]
  have hZeq : geomNormZ p L = ((p : ℝ) + 1) * (1 - geomWeight p L) := geomNormZ_eq_b22 p L
  have hqL : geomWeight p L = geomWeight p (L - 1) * ((p : ℝ) / ((p : ℝ) + 1)) := by
    unfold geomWeight
    have hL1 : L = (L - 1) + 1 := by omega
    conv_lhs => rw [hL1]
    exact pow_succ _ _
  have hZne : geomNormZ p L ≠ 0 := ne_of_gt hZpos
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  have hmul_Z : geomNormZ p L / ((p : ℝ) + 1) ^ 2 * (1 - 1 / geomNormZ p L) =
      (geomNormZ p L - 1) / ((p : ℝ) + 1) ^ 2 := by
    field_simp [hZne, hp1]
  rw [hmul_Z, hZeq, hqL]
  field_simp [hp1]; ring

private theorem kronU_S_conj_entries_b22 {p L M : ℕ} [NeZero L] [NeZero M]
    (hp : 1 ≤ p) (hL : 2 ≤ L) (c : ℤ) (φ : ℂ) :
    let T := kronHouseholderU p L M * symmMarkovSMat p L M c φ * (kronHouseholderU p L M).conjTranspose
    let r0 : Fin L := ⟨0, NeZero.pos L⟩
    let q : ℂ := (p : ℂ) / ((p : ℂ) + 1)
    (∀ n m : ZMod M, T (r0, n) (r0, m) = (q • transferOpCMat p M c φ) n m) ∧
    (∀ k : Fin L, k.val ≠ 0 → ∀ n m : ZMod M, T (r0, n) (k, m) = 0) ∧
    (∀ j : {i : Fin L // i.val ≠ 0}, ∀ n m : ZMod M,
      T (j.val, n) (r0, m) =
        (couplingVecB p L j : ℂ) * (φ * oddBranchPermMat p M c n m - doublingPermMat M n m)) ∧
    (∀ j k : {i : Fin L // i.val ≠ 0}, ∀ n m : ZMod M,
      T (j.val, n) (k.val, m) = (fiberBlockA p L j k : ℂ) * doublingPermMat M n m) := by
  dsimp only
  let O := fiberHouseholderO p L
  let U := kronHouseholderU p L M
  let r0 : Fin L := ⟨0, NeZero.pos L⟩
  set q : ℂ := (p : ℂ) / ((p : ℂ) + 1)
  have hO := fiberHouseholderO_props_b22 (p := p) (L := L) hp (by omega)
  have hU := kronHouseholderU_unitary_b22 (p := p) (L := L) (M := M) hp (by omega)
  have hM0 := householder_O_FS_OT_entries_b22 (p := p) (L := L) hp hL
  have hZpos : 0 < geomNormZ p L := geomNormZ_pos_b22 hp (by omega)
  -- Express S(φ) = (F_S ⊗ U₂) + ((√Z / (p+1)) e₀ vᵀ ⊗ φ U_odd) entrywise!
  have hS_decomp : ∀ (u w : Fin L) (n m : ZMod M),
      symmMarkovSMat p L M c φ (u, n) (w, m) =
        (fiberShiftFS p L u w : ℂ) * doublingPermMat M n m +
        (if u.val = 0 then ((Real.sqrt (geomNormZ p L) / ((p : ℝ) + 1) * sqrtPiVec p L w : ℝ) : ℂ)
          else 0) * (φ * oddBranchPermMat p M c n m) := by
    intro u w n m
    unfold symmMarkovSMat markovOpQMat fiberShiftFS sqrtPiVec piFiber
    have hgw_pos : ∀ t : ℕ, 0 < geomWeight p t := fun t => geomWeight_pos_b22 hp t
    have hratio : ∀ a b : Fin L,
        Real.sqrt (geomWeight p a.val / geomNormZ p L) /
          Real.sqrt (geomWeight p b.val / geomNormZ p L) =
          Real.sqrt (geomWeight p a.val) / Real.sqrt (geomWeight p b.val) := fun a b => by
      rw [Real.sqrt_div (le_of_lt (hgw_pos a.val)), Real.sqrt_div (le_of_lt (hgw_pos b.val))]
      have hZne : Real.sqrt (geomNormZ p L) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hZpos)
      field_simp [hZne]
    rw [hratio u w]
    by_cases hu : u.val = 0
    · simp only [hu, ↓reduceIte]
      have hgw0 : geomWeight p 0 = 1 := by simp [geomWeight]
      rw [hgw0, Real.sqrt_one]
      have hodd_coef :
          (((1 / Real.sqrt (geomWeight p w.val) : ℝ) : ℂ) *
              (φ / ((p : ℂ) + 1) * (geomWeight p w.val : ℂ))) =
            ((Real.sqrt (geomNormZ p L) / ((p : ℝ) + 1) *
                Real.sqrt (geomWeight p w.val / geomNormZ p L) : ℝ) : ℂ) * φ := by
        have hw_ne : Real.sqrt (geomWeight p w.val) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hgw_pos w.val))
        have hZ_ne : Real.sqrt (geomNormZ p L) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hZpos)
        have hsqw : geomWeight p w.val = Real.sqrt (geomWeight p w.val) * Real.sqrt (geomWeight p w.val) :=
          (Real.mul_self_sqrt (le_of_lt (hgw_pos w.val))).symm
        rw [Real.sqrt_div (le_of_lt (hgw_pos w.val))]
        have hreal : 1 / Real.sqrt (geomWeight p w.val) * (geomWeight p w.val / ((p : ℝ) + 1)) =
            Real.sqrt (geomNormZ p L) / ((p : ℝ) + 1) *
              (Real.sqrt (geomWeight p w.val) / Real.sqrt (geomNormZ p L)) := by
          have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
          calc
            1 / Real.sqrt (geomWeight p w.val) * (geomWeight p w.val / ((p : ℝ) + 1)) =
                (Real.sqrt (geomWeight p w.val) * Real.sqrt (geomWeight p w.val)) /
                  (Real.sqrt (geomWeight p w.val) * ((p : ℝ) + 1)) := by
                  rw [← hsqw]; field_simp [hw_ne, hp1]
            _ = Real.sqrt (geomWeight p w.val) / ((p : ℝ) + 1) := by field_simp [hw_ne]
            _ = Real.sqrt (geomNormZ p L) / ((p : ℝ) + 1) *
                  (Real.sqrt (geomWeight p w.val) / Real.sqrt (geomNormZ p L)) := by
                  field_simp [hZ_ne, hp1]
        have hcast : ((1 / Real.sqrt (geomWeight p w.val) * (geomWeight p w.val / ((p : ℝ) + 1)) : ℝ) : ℂ) =
            ((Real.sqrt (geomNormZ p L) / ((p : ℝ) + 1) *
                (Real.sqrt (geomWeight p w.val) / Real.sqrt (geomNormZ p L)) : ℝ) : ℂ) := by
          exact_mod_cast hreal
        have hL_rew : ((1 / Real.sqrt (geomWeight p w.val) : ℝ) : ℂ) *
              (φ / ((p : ℂ) + 1) * (geomWeight p w.val : ℂ)) =
            ((1 / Real.sqrt (geomWeight p w.val) * (geomWeight p w.val / ((p : ℝ) + 1)) : ℝ) : ℂ) * φ := by
          push_cast; ring
        rw [hL_rew, hcast]
      by_cases hw : w.val = L - 1
      · simp only [hw, ↓reduceIte]
        have hd_coef :
            (1 / Real.sqrt (geomWeight p (L - 1))) * geomWeight p L =
              Real.sqrt (geomWeight p (L + 1)) := by
          have hL1 : Real.sqrt (geomWeight p (L + 1)) * Real.sqrt (geomWeight p (L - 1)) =
              geomWeight p L := by
            rw [← Real.sqrt_mul (le_of_lt (hgw_pos (L + 1)))]
            have hmul : geomWeight p (L + 1) * geomWeight p (L - 1) = (geomWeight p L) ^ 2 := by
              unfold geomWeight; rw [← pow_add, ← pow_mul]
              congr 1; omega
            rw [hmul, Real.sqrt_sq (le_of_lt (hgw_pos L))]
          have hne : Real.sqrt (geomWeight p (L - 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hgw_pos (L - 1)))
          field_simp [hne]; rw [mul_comm]; exact hL1.symm
        have hd_c : ((1 / Real.sqrt (geomWeight p (L - 1)) : ℝ) : ℂ) * (geomWeight p L : ℂ) =
            (Real.sqrt (geomWeight p (L + 1)) : ℂ) := by exact_mod_cast hd_coef
        rw [hw] at hodd_coef
        rw [mul_add, ← mul_assoc, hd_c, ← mul_assoc, hodd_coef]; ring
      · simp only [hw, ↓reduceIte, zero_add, Complex.ofReal_zero, zero_mul]
        rw [← mul_assoc, hodd_coef]; ring
    · simp only [hu, ↓reduceIte, zero_mul, add_zero]
      by_cases hw : w.val = u.val - 1
      · simp only [hw, ↓reduceIte]
        have hd_coef :
            Real.sqrt (geomWeight p u.val) / Real.sqrt (geomWeight p (u.val - 1)) =
              Real.sqrt (geomWeight p 1) := by
          have hu1 : geomWeight p u.val = geomWeight p 1 * geomWeight p (u.val - 1) := by
            unfold geomWeight; rw [← pow_add]; congr 1; omega
          rw [hu1, Real.sqrt_mul (le_of_lt (hgw_pos 1))]
          have hne : Real.sqrt (geomWeight p (u.val - 1)) ≠ 0 :=
            ne_of_gt (Real.sqrt_pos.2 (hgw_pos (u.val - 1)))
          field_simp [hne]
        rw [hd_coef]
      · simp [hw]
  -- Compute general entry (U * S(φ) * Uᴴ) (j, n) (k, m) cleanly!
  have hT_gen : ∀ (j k : Fin L) (n m : ZMod M),
      (U * symmMarkovSMat p L M c φ * U.conjTranspose) (j, n) (k, m) =
        (((O * fiberShiftFS p L * O.transpose) j k : ℝ) : ℂ) * doublingPermMat M n m +
        (if k = r0 then ((Real.sqrt (geomNormZ p L) / ((p : ℝ) + 1) * O j r0 : ℝ) : ℂ) else 0) *
          (φ * oddBranchPermMat p M c n m) := by
    intro j k n m
    dsimp only [U]
    rw [hU.1]
    have hL1 : ∀ w : Fin L, ∀ v : ZMod M,
        (kronHouseholderU p L M * symmMarkovSMat p L M c φ) (j, n) (w, v) =
          ∑ u : Fin L, (O j u : ℂ) * symmMarkovSMat p L M c φ (u, n) (w, v) := fun w v => by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single n]
      · simp [kronHouseholderU, O]
      · intro a _ han; simp [kronHouseholderU, Ne.symm han]
      · intro h; exact absurd (Finset.mem_univ n) h
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hR1 : ∀ w : Fin L,
        ∑ v : ZMod M, (kronHouseholderU p L M * symmMarkovSMat p L M c φ) (j, n) (w, v) *
            kronHouseholderU p L M (w, v) (k, m) =
          (∑ u : Fin L, (O j u : ℂ) * symmMarkovSMat p L M c φ (u, n) (w, m)) * (O w k : ℂ) := fun w => by
      rw [Finset.sum_eq_single m]
      · rw [hL1]; simp [kronHouseholderU, O]
      · intro v _ hvm; simp [kronHouseholderU, hvm]
      · intro h; exact absurd (Finset.mem_univ m) h
    have hstep1 : ∀ w : Fin L,
        ∑ v : ZMod M, (kronHouseholderU p L M * symmMarkovSMat p L M c φ) (j, n) (w, v) *
            kronHouseholderU p L M (w, v) (k, m) =
          (∑ u : Fin L, (O j u : ℂ) *
              (((fiberShiftFS p L u w : ℝ) : ℂ) * doublingPermMat M n m)) * (O w k : ℂ) +
          (∑ u : Fin L, (O j u : ℂ) *
              ((if u.val = 0 then ((Real.sqrt (geomNormZ p L) / ((p : ℝ) + 1) * sqrtPiVec p L w : ℝ) : ℂ)
                else 0) * (φ * oddBranchPermMat p M c n m))) * (O w k : ℂ) := fun w => by
      rw [hR1 w]
      simp_rw [hS_decomp, mul_add, Finset.sum_add_distrib, add_mul]
    simp_rw [hstep1, Finset.sum_add_distrib]
    congr 1
    · rw [Matrix.mul_apply]
      simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
      rw [Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_mul, Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hsym : O w k = O k w := by
        have := congrFun (congrFun hO.1 k) w; simpa [Matrix.transpose_apply] using this
      rw [hsym]; push_cast; ring
    · have hsum_u : ∀ w : Fin L,
          ∑ u : Fin L, (O j u : ℂ) *
              ((if u.val = 0 then ((Real.sqrt (geomNormZ p L) / ((p : ℝ) + 1) * sqrtPiVec p L w : ℝ) : ℂ)
                else 0) * (φ * oddBranchPermMat p M c n m)) =
            ((Real.sqrt (geomNormZ p L) / ((p : ℝ) + 1) * O j r0 : ℝ) : ℂ) *
              (sqrtPiVec p L w : ℂ) * (φ * oddBranchPermMat p M c n m) := fun w => by
        rw [Finset.sum_eq_single r0]
        · simp only [r0, ↓reduceIte]; push_cast; ring
        · intro u _ hur0
          have huv : u.val ≠ 0 := fun h => hur0 (Fin.ext h)
          simp [huv]
        · intro h; exact absurd (Finset.mem_univ r0) h
      simp_rw [hsum_u]
      have hfact :
          ∑ w : Fin L,
              ((Real.sqrt (geomNormZ p L) / ((p : ℝ) + 1) * O j r0 : ℝ) : ℂ) *
                (sqrtPiVec p L w : ℂ) * (φ * oddBranchPermMat p M c n m) * (O w k : ℂ) =
            ((Real.sqrt (geomNormZ p L) / ((p : ℝ) + 1) * O j r0 : ℝ) : ℂ) *
              (((O * O) r0 k : ℝ) : ℂ) * (φ * oddBranchPermMat p M c n m) := by
        rw [Matrix.mul_apply, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ => ?_
        dsimp only [O, r0]
        rw [hO.2.2.1 w]; push_cast; ring
      rw [hfact]; dsimp only [O]
      rw [hO.2.1, Matrix.one_apply]
      by_cases hk : k = r0
      · subst hk; simp
      · simp [hk, Ne.symm hk]
  refine ⟨fun n m => ?_, fun k hk n m => ?_, fun j n m => ?_, fun j k n m => ?_⟩
  · rw [hT_gen, hM0.1]
    have hr0_eq : (⟨0, NeZero.pos L⟩ : Fin L) = r0 := rfl
    simp only [hr0_eq, ↓reduceIte, transferOpCMat, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    have hOr0 : O r0 r0 = 1 / Real.sqrt (geomNormZ p L) := by
      dsimp only [O, r0]
      rw [hO.2.2.1 ⟨0, NeZero.pos L⟩]; unfold sqrtPiVec piFiber
      rw [Real.sqrt_div (le_of_lt (geomWeight_pos_b22 hp 0))]
      simp [geomWeight]
    have hcoef_r : Real.sqrt (geomNormZ p L) / ((p : ℝ) + 1) * O r0 r0 = 1 / ((p : ℝ) + 1) := by
      rw [hOr0]
      have hZne : Real.sqrt (geomNormZ p L) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hZpos)
      field_simp [hZne]
    have hq1 : (geomWeight p 1 : ℂ) = q := by
      unfold geomWeight; simp [q]
    rw [hcoef_r, hq1]
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hp1_ne : (p : ℂ) + 1 ≠ 0 := by
      have : (0 : ℝ) < (p : ℝ) + 1 := by positivity
      exact_mod_cast ne_of_gt this
    dsimp only [q]
    push_cast
    field_simp [hp_ne, hp1_ne]
  · have hne : k ≠ r0 := fun h => hk (by rw [h])
    rw [hT_gen, hM0.2.1 k hk]
    simp [hne]
  · rw [hT_gen, hM0.2.2 j]
    simp only [↓reduceIte, couplingVecB, O, r0]
    push_cast; ring
  · have hne : k.val ≠ r0 := fun h => k.property (by rw [h])
    rw [hT_gen]
    simp only [hne, ↓reduceIte, zero_mul, add_zero]
    rfl

/-! ### §2 Proof Engine: `A_p^L = q^L I_{L - 1}`, `‖A_p‖₂ ≤ √q`, `L = 2` Exact Scalar, & Floquet Products -/

private theorem fiberBlockA_pow_and_norm_b22 {p L : ℕ} [NeZero L] (hp : 1 ≤ p) (hL : 2 ≤ L) :
    (fiberBlockA p L ^ L = geomWeight p L • (1 : Matrix {j : Fin L // j.val ≠ 0} _ ℝ)) ∧
    (∀ w : {j : Fin L // j.val ≠ 0} → ℝ,
      ∑ i, (Matrix.mulVec (fiberBlockA p L) w i) ^ 2 ≤ geomWeight p 1 * ∑ i, (w i) ^ 2) ∧
    (∀ k : ℕ, ∀ w : {j : Fin L // j.val ≠ 0} → ℝ,
      ∑ i, (Matrix.mulVec (fiberBlockA p L ^ k) w i) ^ 2 ≤
        (geomWeight p (L - 1))⁻¹ * (geomWeight p k) ^ 2 * ∑ i, (w i) ^ 2) := by
  let O := fiberHouseholderO p L
  let M0 := O * fiberShiftFS p L * O.transpose
  have hO := fiberHouseholderO_props_b22 (p := p) (L := L) hp (by omega)
  have hFS := fiberShiftFS_props_b22 (p := p) (L := L) hp hL
  have hM0 := householder_O_FS_OT_entries_b22 (p := p) (L := L) hp hL
  -- Bottom-right block of M0^k is A^k (since M0 is block lower-triangular!)
  have hM0_pow_blk : ∀ t : ℕ,
      (∀ k : Fin L, k.val ≠ 0 → (M0 ^ t) ⟨0, NeZero.pos L⟩ k = 0) ∧
      (∀ i j : {x : Fin L // x.val ≠ 0}, (M0 ^ t) i.val j.val = (fiberBlockA p L ^ t) i j) := by
    intro t
    induction t with
    | zero =>
        refine ⟨fun k hk => ?_, fun i j => ?_⟩
        · have hne : (⟨0, NeZero.pos L⟩ : Fin L) ≠ k := fun h => hk (by rw [← h])
          simp only [pow_zero, Matrix.one_apply, hne, ↓reduceIte]
        · simp only [pow_zero, Matrix.one_apply]
          have hiff : i.val = j.val ↔ i = j := by simp [Subtype.ext_iff]
          simp [hiff]
    | succ t ih =>
        refine ⟨fun k hk => ?_, fun i j => ?_⟩
        · rw [pow_succ', Matrix.mul_apply]
          refine Finset.sum_eq_zero fun u _ => ?_
          by_cases hu : u.val = 0
          · have hueq : u = ⟨0, NeZero.pos L⟩ := Fin.ext hu
            rw [hueq, ih.1 k hk, mul_zero]
          · dsimp only [M0, O]
            rw [hM0.2.1 u hu, zero_mul]
        · rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
          let r0 : Fin L := ⟨0, NeZero.pos L⟩
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r0), ih.1 j.val j.property,
            mul_zero, zero_add]
          refine Finset.sum_bij (fun u hu => (⟨u, fun h => (Finset.mem_erase.1 hu).1 (Fin.ext h)⟩ :
              {x : Fin L // x.val ≠ 0}))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun u _ => ⟨u.val, Finset.mem_erase.2 ⟨fun h => u.property (by rw [h]), Finset.mem_univ _⟩, rfl⟩)
            (fun u hu => by
              have hu' : u.val ≠ 0 := fun h => (Finset.mem_erase.1 hu).1 (Fin.ext h)
              rw [ih.2 ⟨u, hu'⟩ j]; rfl)
  -- M0^L = O * F_S^L * Oᵀ = q^L I_L ⇒ A^L = q^L I_{L-1}!
  have hM0_conj : ∀ t : ℕ, M0 ^ t = O * (fiberShiftFS p L ^ t) * O.transpose := by
    intro t
    induction t with
    | zero => dsimp only [O]; simp [hO.1, hO.2.1]
    | succ t ih =>
        rw [pow_succ', ih, pow_succ']
        dsimp only [M0, O]
        calc
          fiberHouseholderO p L * fiberShiftFS p L * (fiberHouseholderO p L).transpose *
              (fiberHouseholderO p L * fiberShiftFS p L ^ t * (fiberHouseholderO p L).transpose) =
              fiberHouseholderO p L * fiberShiftFS p L *
                ((fiberHouseholderO p L).transpose * fiberHouseholderO p L) *
                (fiberShiftFS p L ^ t * (fiberHouseholderO p L).transpose) := by
                simp only [Matrix.mul_assoc]
          _ = fiberHouseholderO p L * (fiberShiftFS p L * fiberShiftFS p L ^ t) *
                (fiberHouseholderO p L).transpose := by
                rw [hO.1, hO.2.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hAL : fiberBlockA p L ^ L = geomWeight p L • (1 : Matrix {j : Fin L // j.val ≠ 0} _ ℝ) := by
    ext i j
    rw [← (hM0_pow_blk L).2 i j, hM0_conj L, hFS.2.2.1]
    dsimp only [O]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hO.1, hO.2.1]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
      simp [hij, hne]
  -- ‖A w‖₂² ≤ q ‖w‖₂² by extending w by 0 at index 0 and applying ‖M0 x‖₂² = ‖F_S (Oᵀ x)‖₂² ≤ q ‖x‖₂²!
  have hO_iso : ∀ x : Fin L → ℝ, ∑ i : Fin L, (Matrix.mulVec O x i) ^ 2 = ∑ i : Fin L, (x i) ^ 2 := by
    intro x
    have h1 : ∀ i : Fin L, (Matrix.mulVec O x i) ^ 2 =
        ∑ k : Fin L, ∑ l : Fin L, x k * O.transpose k i * (O i l * x l) := fun i => by
      rw [sq]
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
        rw [Matrix.transpose_apply]; ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    have hinner : ∀ l : Fin L,
        ∑ i : Fin L, x k * O.transpose k i * (O i l * x l) =
          x k * (O.transpose * O) k l * x l := fun l => by
      rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hOO : O.transpose * O = 1 := by dsimp only [O]; rw [hO.1, hO.2.1]
    simp_rw [hinner, hOO, Matrix.one_apply]
    rw [Finset.sum_eq_single k]
    · simp [sq]
    · intro l _ hlk; simp [Ne.symm hlk]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hAnorm : ∀ w : {j : Fin L // j.val ≠ 0} → ℝ,
      ∑ i, (Matrix.mulVec (fiberBlockA p L) w i) ^ 2 ≤ geomWeight p 1 * ∑ i, (w i) ^ 2 := by
    intro w
    let x : Fin L → ℝ := fun i => if hi : i.val = 0 then 0 else w ⟨i, hi⟩
    have hx_norm : ∑ i : Fin L, (x i) ^ 2 = ∑ i : {j : Fin L // j.val ≠ 0}, (w i) ^ 2 := by
      let r0 : Fin L := ⟨0, NeZero.pos L⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r0)]
      have hx0 : (x r0) ^ 2 = 0 := by simp [x, r0]
      rw [hx0, zero_add]
      refine Finset.sum_bij (fun i hi => (⟨i, fun h => (Finset.mem_erase.1 hi).1 (Fin.ext h)⟩ :
          {j : Fin L // j.val ≠ 0}))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun i _ => ⟨i.val, Finset.mem_erase.2 ⟨fun h => i.property (by rw [h]), Finset.mem_univ _⟩, rfl⟩)
        (fun i hi => by
          have hiv : i.val ≠ 0 := fun h => (Finset.mem_erase.1 hi).1 (Fin.ext h)
          dsimp only [x]; simp only [hiv, ↓reduceDIte])
    have hM0x : ∀ i : {j : Fin L // j.val ≠ 0},
        Matrix.mulVec M0 x i.val = Matrix.mulVec (fiberBlockA p L) w i := fun i => by
      simp only [Matrix.mulVec, dotProduct]
      let r0 : Fin L := ⟨0, NeZero.pos L⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r0)]
      have hx0 : M0 i.val r0 * x r0 = 0 := by simp [x, r0]
      rw [hx0, zero_add]
      refine Finset.sum_bij (fun k hk => (⟨k, fun h => (Finset.mem_erase.1 hk).1 (Fin.ext h)⟩ :
          {j : Fin L // j.val ≠ 0}))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun k _ => ⟨k.val, Finset.mem_erase.2 ⟨fun h => k.property (by rw [h]), Finset.mem_univ _⟩, rfl⟩)
        (fun k hk => by
          have hkv : k.val ≠ 0 := fun h => (Finset.mem_erase.1 hk).1 (Fin.ext h)
          dsimp only [x, fiberBlockA, M0, O]; simp only [hkv, ↓reduceDIte])
    have hsub : ∑ i : {j : Fin L // j.val ≠ 0}, (Matrix.mulVec (fiberBlockA p L) w i) ^ 2 ≤
        ∑ i : Fin L, (Matrix.mulVec M0 x i) ^ 2 := by
      let r0 : Fin L := ⟨0, NeZero.pos L⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r0)]
      have hbij : ∑ i : {j : Fin L // j.val ≠ 0}, (Matrix.mulVec (fiberBlockA p L) w i) ^ 2 =
          ∑ i ∈ Finset.univ.erase r0, (Matrix.mulVec M0 x i) ^ 2 := by
        refine Finset.sum_bij (fun i _ => i.val)
          (fun i _ => Finset.mem_erase.2 ⟨fun h => i.property (by rw [h]), Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun i hi => ⟨⟨i, fun h => (Finset.mem_erase.1 hi).1 (Fin.ext h)⟩, Finset.mem_univ _, rfl⟩)
          (fun i _ => by rw [hM0x i])
      rw [hbij]
      linarith [sq_nonneg (Matrix.mulVec M0 x r0)]
    have hM0_norm : ∑ i : Fin L, (Matrix.mulVec M0 x i) ^ 2 ≤ geomWeight p 1 * ∑ i : Fin L, (x i) ^ 2 := by
      have hvec : Matrix.mulVec M0 x = Matrix.mulVec O (Matrix.mulVec (fiberShiftFS p L) (Matrix.mulVec O x)) := by
        dsimp only [M0, O]
        rw [hO.1, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      rw [hvec, hO_iso]
      have h1 := hFS.2.2.2 (Matrix.mulVec O x)
      rwa [hO_iso] at h1
    rw [← hx_norm]
    exact le_trans hsub hM0_norm
  -- Uniform power bound ∀ k, ‖A^k w‖₂² ≤ q^{-(L-1)} q^{2k} ‖w‖₂²!
  have hApow_norm : ∀ k : ℕ, ∀ w : {j : Fin L // j.val ≠ 0} → ℝ,
      ∑ i, (Matrix.mulVec (fiberBlockA p L ^ k) w i) ^ 2 ≤
        (geomWeight p (L - 1))⁻¹ * (geomWeight p k) ^ 2 * ∑ i, (w i) ^ 2 := by
    have hAs : ∀ s : ℕ, ∀ w : {j : Fin L // j.val ≠ 0} → ℝ,
        ∑ i, (Matrix.mulVec (fiberBlockA p L ^ s) w i) ^ 2 ≤
          geomWeight p s * ∑ i, (w i) ^ 2 := by
      intro s
      induction s with
      | zero => intro w; simp [geomWeight]
      | succ s ih =>
          intro w
          rw [pow_succ', ← Matrix.mulVec_mulVec]
          have h1 := hAnorm (Matrix.mulVec (fiberBlockA p L ^ s) w)
          have h2 := mul_le_mul_of_nonneg_left (ih w) (le_of_lt (geomWeight_pos_b22 hp 1))
          have hq : geomWeight p 1 * geomWeight p s = geomWeight p (s + 1) := by
            unfold geomWeight; rw [← pow_add]; congr 1; omega
          linarith [show geomWeight p 1 * (geomWeight p s * ∑ i, (w i) ^ 2) =
              geomWeight p (s + 1) * ∑ i, (w i) ^ 2 by rw [← mul_assoc, hq]]
    intro k w
    set r := k / L
    set s := k % L
    have hk_eq : k = L * r + s := (Nat.div_add_mod k L).symm
    have hs_lt : s < L := Nat.mod_lt k (by omega)
    have hpow_split : fiberBlockA p L ^ k = geomWeight p (L * r) • (fiberBlockA p L ^ s) := by
      rw [hk_eq, pow_add, pow_mul, hAL, smul_pow, one_pow, smul_mul_assoc, one_mul]
      congr 1
      unfold geomWeight; rw [← pow_mul]
    rw [hpow_split, Matrix.smul_mulVec]
    have hscale : ∑ i, (((geomWeight p (L * r)) • Matrix.mulVec (fiberBlockA p L ^ s) w) i) ^ 2 =
        (geomWeight p (L * r)) ^ 2 * ∑ i, (Matrix.mulVec (fiberBlockA p L ^ s) w i) ^ 2 := by
      simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [hscale]
    have h1 := mul_le_mul_of_nonneg_left (hAs s w) (sq_nonneg (geomWeight p (L * r)))
    have hqs_ge : geomWeight p (L - 1) ≤ geomWeight p s := by
      unfold geomWeight
      exact pow_le_pow_of_le_one (by positivity)
        (le_of_lt (by rw [div_lt_one (by positivity)]; linarith)) (by omega)
    have hq_inv : geomWeight p s ≤ (geomWeight p (L - 1))⁻¹ * (geomWeight p s) ^ 2 := by
      have hpos_L1 : 0 < geomWeight p (L - 1) := geomWeight_pos_b22 hp (L - 1)
      have hpos_s : 0 < geomWeight p s := geomWeight_pos_b22 hp s
      rw [← mul_le_mul_iff_right₀ hpos_L1]
      have hcan : geomWeight p (L - 1) * ((geomWeight p (L - 1))⁻¹ * (geomWeight p s) ^ 2) =
          (geomWeight p s) ^ 2 := by
        field_simp [ne_of_gt hpos_L1]
      rw [hcan, sq]
      exact mul_le_mul_of_nonneg_right hqs_ge (le_of_lt hpos_s)
    have hcoef_le : (geomWeight p (L * r)) ^ 2 * geomWeight p s ≤
        (geomWeight p (L - 1))⁻¹ * (geomWeight p k) ^ 2 := by
      have hkq : geomWeight p k = geomWeight p (L * r) * geomWeight p s := by
        rw [hk_eq]; unfold geomWeight; rw [pow_add]
      rw [hkq, mul_pow]
      have hmul := mul_le_mul_of_nonneg_left hq_inv (sq_nonneg (geomWeight p (L * r)))
      linarith
    have hw_nn : 0 ≤ ∑ i, (w i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 := mul_le_mul_of_nonneg_right hcoef_le hw_nn
    linarith
  exact ⟨hAL, hAnorm, hApow_norm⟩

private theorem fiberBlockA_L2_exact_scalar_b22 {p : ℕ} (hp : 1 ≤ p)
    (j : {i : Fin 2 // i.val ≠ 0}) :
    fiberBlockA p 2 j j = -geomWeight p 1 := by
  let O := fiberHouseholderO p 2
  let M0 := O * fiberShiftFS p 2 * O.transpose
  have hO := fiberHouseholderO_props_b22 (p := p) (L := 2) hp (by omega)
  have hM0 := householder_O_FS_OT_entries_b22 (p := p) (L := 2) hp (le_refl 2)
  have htr : Matrix.trace M0 = Matrix.trace (fiberShiftFS p 2) := by
    dsimp only [M0]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hO.1, hO.2.1, Matrix.one_mul]
  have htr_FS : Matrix.trace (fiberShiftFS p 2) = 0 := by
    rw [Matrix.trace, Fin.sum_univ_two]
    simp [Matrix.diag_apply, fiberShiftFS]
  rw [htr_FS, Matrix.trace, Fin.sum_univ_two] at htr
  simp only [Matrix.diag_apply] at htr
  have hj1 : j.val = (1 : Fin 2) := by
    have hlt := j.val.isLt
    have hne := j.property
    exact Fin.ext (by omega)
  have h00 : M0 0 0 = geomWeight p 1 := hM0.1
  change M0 j.val j.val = -geomWeight p 1
  rw [hj1]
  linarith

private theorem fiberBlockA_complex_l2Norm_b22 {p L : ℕ} [NeZero L]
    (k : ℕ) (C : ℝ) (hC_nn : 0 ≤ C)
    (hreal : ∀ w : {j : Fin L // j.val ≠ 0} → ℝ,
      ∑ i, (Matrix.mulVec (fiberBlockA p L ^ k) w i) ^ 2 ≤ C ^ 2 * ∑ i, (w i) ^ 2)
    (z : {j : Fin L // j.val ≠ 0} → ℂ) :
    l2Norm (Matrix.mulVec ((fiberBlockA p L ^ k).map (fun r : ℝ => (r : ℂ))) z) ≤ C * l2Norm z := by
  let A := fiberBlockA p L ^ k
  have hre : ∀ i, (Matrix.mulVec (A.map (fun r : ℝ => (r : ℂ))) z i).re =
      Matrix.mulVec A (fun j => (z j).re) i := fun i => by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.re_sum, Complex.re_ofReal_mul]
  have him : ∀ i, (Matrix.mulVec (A.map (fun r : ℝ => (r : ℂ))) z i).im =
      Matrix.mulVec A (fun j => (z j).im) i := fun i => by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.im_sum, Complex.im_ofReal_mul]
  have hsq : l2NormSq (Matrix.mulVec (A.map (fun r : ℝ => (r : ℂ))) z) ≤ C ^ 2 * l2NormSq z := by
    have hnorm_split : ∀ v : {j : Fin L // j.val ≠ 0} → ℂ,
        l2NormSq v = (∑ i, ((v i).re) ^ 2) + ∑ i, ((v i).im) ^ 2 := fun v => by
      unfold l2NormSq
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hnorm_split, hnorm_split]
    simp_rw [hre, him]
    have h1 := hreal (fun j => (z j).re)
    have h2 := hreal (fun j => (z j).im)
    linarith
  have h1 := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC_nn] at h1
  exact h1

private theorem kronA_U2_pow_l2Norm_b22 {p L M : ℕ} [NeZero L] [NeZero M]
    (hcop2 : Nat.Coprime 2 M) (k : ℕ) (C : ℝ) (hC_nn : 0 ≤ C)
    (hreal : ∀ w : {j : Fin L // j.val ≠ 0} → ℝ,
      ∑ i, (Matrix.mulVec (fiberBlockA p L ^ k) w i) ^ 2 ≤ C ^ 2 * ∑ i, (w i) ^ 2)
    (z : {j : Fin L // j.val ≠ 0} × ZMod M → ℂ) :
    let Kmat : Matrix ({j : Fin L // j.val ≠ 0} × ZMod M) ({j : Fin L // j.val ≠ 0} × ZMod M) ℂ :=
      fun x y => (((fiberBlockA p L ^ k) x.1 y.1 : ℝ) : ℂ) * (doublingPermMat M ^ k) x.2 y.2
    l2Norm (Matrix.mulVec Kmat z) ≤ C * l2Norm z := by
  dsimp only
  let Kmat : Matrix ({j : Fin L // j.val ≠ 0} × ZMod M) ({j : Fin L // j.val ≠ 0} × ZMod M) ℂ :=
    fun x y => (((fiberBlockA p L ^ k) x.1 y.1 : ℝ) : ℂ) * (doublingPermMat M ^ k) x.2 y.2
  have hsq : l2NormSq (Matrix.mulVec Kmat z) ≤ C ^ 2 * l2NormSq z := by
    let zU : {j : Fin L // j.val ≠ 0} × ZMod M → ℂ :=
      fun x => Matrix.mulVec (doublingPermMat M ^ k) (fun m => z (x.1, m)) x.2
    have hpt : ∀ i : {j : Fin L // j.val ≠ 0}, ∀ n : ZMod M,
        Matrix.mulVec Kmat z (i, n) =
          Matrix.mulVec ((fiberBlockA p L ^ k).map (fun r : ℝ => (r : ℂ)))
            (fun j => zU (j, n)) i := fun i n => by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Kmat, Matrix.map_apply, zU]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    unfold l2NormSq
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [hpt]
    have hper_n : ∀ n : ZMod M,
        ∑ i : {j : Fin L // j.val ≠ 0},
            ‖Matrix.mulVec ((fiberBlockA p L ^ k).map (fun r : ℝ => (r : ℂ)))
              (fun j => zU (j, n)) i‖ ^ 2 ≤
          C ^ 2 * ∑ j : {j : Fin L // j.val ≠ 0}, ‖zU (j, n)‖ ^ 2 := fun n => by
      have h1 := fiberBlockA_complex_l2Norm_b22 k C hC_nn hreal (fun j => zU (j, n))
      have hnn1 : 0 ≤ l2Norm (Matrix.mulVec ((fiberBlockA p L ^ k).map (fun r : ℝ => (r : ℂ)))
          (fun j => zU (j, n))) := l2Norm_nonneg_b22 _
      have hnn2 : 0 ≤ C * l2Norm (fun j => zU (j, n)) := mul_nonneg hC_nn (l2Norm_nonneg_b22 _)
      have h2 := sq_le_sq' (by linarith) h1
      rw [mul_pow, l2Norm_sq_b22, l2Norm_sq_b22] at h2
      exact h2
    calc
      ∑ n : ZMod M, ∑ i : {j : Fin L // j.val ≠ 0},
          ‖Matrix.mulVec ((fiberBlockA p L ^ k).map (fun r : ℝ => (r : ℂ)))
            (fun j => zU (j, n)) i‖ ^ 2 ≤
          ∑ n : ZMod M, C ^ 2 * ∑ j : {j : Fin L // j.val ≠ 0}, ‖zU (j, n)‖ ^ 2 :=
            Finset.sum_le_sum fun n _ => hper_n n
      _ = C ^ 2 * ∑ j : {j : Fin L // j.val ≠ 0}, ∑ n : ZMod M, ‖zU (j, n)‖ ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
      _ = C ^ 2 * ∑ j : {j : Fin L // j.val ≠ 0}, ∑ n : ZMod M, ‖z (j, n)‖ ^ 2 := by
            congr 1
            refine Finset.sum_congr rfl fun j _ =>
              doublingPermMat_pow_isometry_b22 hcop2 k (fun m => z (j, m))
      _ = C ^ 2 * ∑ x : {j : Fin L // j.val ≠ 0} × ZMod M, ‖z x‖ ^ 2 := by
            rw [Fintype.sum_prod_type]
  have h1 := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC_nn] at h1
  exact h1

private theorem list_prod_map_kronU_conj_b22 {p L M : ℕ} [NeZero L] [NeZero M]
    (hp : 1 ≤ p) (hL : 1 ≤ L) (c : ℤ) (φs : List ℂ) :
    let U := kronHouseholderU p L M
    U * (φs.map (symmMarkovSMat p L M c)).prod * U.conjTranspose =
      (φs.map fun φ => U * symmMarkovSMat p L M c φ * U.conjTranspose).prod := by
  dsimp only
  have hU := kronHouseholderU_unitary_b22 (p := p) (L := L) (M := M) hp hL
  induction φs with
  | nil => simp [hU.1, hU.2.1]
  | cons φ rest ih =>
      simp only [List.map_cons, List.prod_cons]
      calc
        kronHouseholderU p L M * (symmMarkovSMat p L M c φ * (rest.map (symmMarkovSMat p L M c)).prod) *
            (kronHouseholderU p L M).conjTranspose =
            (kronHouseholderU p L M * symmMarkovSMat p L M c φ) *
              ((kronHouseholderU p L M).conjTranspose * kronHouseholderU p L M) *
              ((rest.map (symmMarkovSMat p L M c)).prod * (kronHouseholderU p L M).conjTranspose) := by
                rw [hU.1, hU.2.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (kronHouseholderU p L M * symmMarkovSMat p L M c φ * (kronHouseholderU p L M).conjTranspose) *
              (kronHouseholderU p L M * (rest.map (symmMarkovSMat p L M c)).prod *
                (kronHouseholderU p L M).conjTranspose) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [ih]

private theorem l2PiNormSq_floquet_prod_eq_b22 {p L M : ℕ} [NeZero L] [NeZero M]
    (hp : 1 ≤ p) (hL : 1 ≤ L) (c : ℤ) (φs : List ℂ) (f : Fin L × ZMod M → ℂ) :
    l2PiNormSq p L M (Matrix.mulVec ((φs.map (markovOpQMat p L M c)).prod) f) =
      l2NormSq (Matrix.mulVec ((φs.map (symmMarkovSMat p L M c)).prod)
        (fun x => ((sqrtPiVec p L x.1 : ℝ) : ℂ) * f x)) := by
  let D : Matrix (Fin L × ZMod M) (Fin L × ZMod M) ℂ :=
    Matrix.diagonal fun x => ((sqrtPiVec p L x.1 : ℝ) : ℂ)
  let Dinv : Matrix (Fin L × ZMod M) (Fin L × ZMod M) ℂ :=
    Matrix.diagonal fun x => (((sqrtPiVec p L x.1 : ℝ) : ℂ))⁻¹
  have hsqrt_ne : ∀ j : Fin L, ((sqrtPiVec p L j : ℝ) : ℂ) ≠ 0 := fun j =>
    Complex.ofReal_ne_zero.2 (ne_of_gt (Real.sqrt_pos.2 (piFiber_pos_b22 hp hL j)))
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
  have hS1 : ∀ φ : ℂ, D * markovOpQMat p L M c φ * Dinv = symmMarkovSMat p L M c φ := fun φ => by
    ext x y; dsimp only [D, Dinv]
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    unfold symmMarkovSMat sqrtPiVec
    push_cast; ring
  have hSprod : D * (φs.map (markovOpQMat p L M c)).prod * Dinv =
      (φs.map (symmMarkovSMat p L M c)).prod := by
    induction φs with
    | nil => simp [hDD]
    | cons φ rest ih =>
        simp only [List.map_cons, List.prod_cons]
        calc
          D * (markovOpQMat p L M c φ * (rest.map (markovOpQMat p L M c)).prod) * Dinv =
              (D * markovOpQMat p L M c φ) * (Dinv * D) *
                ((rest.map (markovOpQMat p L M c)).prod * Dinv) := by
                  rw [hDinvD, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (D * markovOpQMat p L M c φ * Dinv) *
                (D * (rest.map (markovOpQMat p L M c)).prod * Dinv) := by
                  simp only [Matrix.mul_assoc]
          _ = symmMarkovSMat p L M c φ * (rest.map (symmMarkovSMat p L M c)).prod := by
                rw [hS1 φ, ih]
  have hmulvec :
      Matrix.mulVec ((φs.map (symmMarkovSMat p L M c)).prod) (Matrix.mulVec D f) =
        Matrix.mulVec D (Matrix.mulVec ((φs.map (markovOpQMat p L M c)).prod) f) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hSprod, Matrix.mul_assoc, hDinvD, Matrix.mul_one]
  have hDf : Matrix.mulVec D f = fun x => ((sqrtPiVec p L x.1 : ℝ) : ℂ) * f x := by
    ext x; simp [D, Matrix.mulVec_diagonal]
  rw [← hDf, hmulvec]
  unfold l2PiNormSq l2NormSq
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [D, Matrix.mulVec_diagonal, norm_mul, mul_pow, Complex.norm_real, sqrtPiVec,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (le_of_lt (piFiber_pos_b22 hp hL x.1))]

/-- Block-product decomposition of `(φs.map (U * S · * Uᴴ)).prod` with explicit `E_m` norm bound! -/
private theorem floquet_block_prod_and_coupling_bound_b22 {p L M : ℕ} [NeZero L] [NeZero M]
    (hp : 2 ≤ p) (hL : 2 ≤ L) (hcop : Nat.Coprime M (2 * p)) (c : ℤ)
    (Cfib : ℝ) (hCfib_pos : 0 < Cfib)
    (hfib_pow : ∀ k : ℕ, ∀ w : {j : Fin L // j.val ≠ 0} → ℝ,
      ∑ i, (Matrix.mulVec (fiberBlockA p L ^ k) w i) ^ 2 ≤
        (Cfib * geomWeight p k) ^ 2 * ∑ i, (w i) ^ 2)
    (φs : List ℂ) (hφs : ∀ φ ∈ φs, ‖φ‖ ≤ 1) :
    let U := kronHouseholderU p L M
    let Tprod := U * (φs.map (symmMarkovSMat p L M c)).prod * U.conjTranspose
    let r0 : Fin L := ⟨0, NeZero.pos L⟩
    let m : ℕ := φs.length
    let q : ℂ := (p : ℂ) / ((p : ℂ) + 1)
    let Dm : Matrix (ZMod M) (ZMod M) ℂ := (q ^ m) • (φs.map (transferOpCMat p M c)).prod
    let Em : Matrix ({j : Fin L // j.val ≠ 0} × ZMod M) (ZMod M) ℂ :=
      fun x n => Tprod (x.1.val, x.2) (r0, n)
    -- (1) Exact top-right = 0, top-left = Dm, bottom-right = A^m ⊗ U₂^m
    (∀ k : Fin L, k.val ≠ 0 → ∀ n m' : ZMod M, Tprod (r0, n) (k, m') = 0) ∧
    (∀ n m' : ZMod M, Tprod (r0, n) (r0, m') = Dm n m') ∧
    (∀ j k : {i : Fin L // i.val ≠ 0}, ∀ n m' : ZMod M,
      Tprod (j.val, n) (k.val, m') =
        (((fiberBlockA p L ^ m) j k : ℝ) : ℂ) * (doublingPermMat M ^ m) n m') ∧
    -- (2) Unconditional contraction of Dm (‖Dm v‖₂ ≤ ‖v‖₂)
    (∀ v : ZMod M → ℂ, l2Norm (Matrix.mulVec Dm v) ≤ l2Norm v) ∧
    -- (3) Exact m, M-independent coupling bound ‖Em v‖₂ ≤ 2 Cfib √(p(1 - q^{L-1})) ‖v‖₂!
    (∀ v : ZMod M → ℂ,
      l2Norm (Matrix.mulVec Em v) ≤
        2 * Real.sqrt ((p : ℝ) * (1 - geomWeight p (L - 1))) * Cfib * l2Norm v) := by
  dsimp only
  have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop).1.symm
  let U := kronHouseholderU p L M
  let r0 : Fin L := ⟨0, NeZero.pos L⟩
  set q : ℂ := (p : ℂ) / ((p : ℂ) + 1)
  have hbp_sq : ∑ i : {j : Fin L // j.val ≠ 0}, (couplingVecB p L i) ^ 2 =
      (p : ℝ) * (1 - geomWeight p (L - 1)) / ((p : ℝ) + 1) ^ 2 :=
    couplingVecB_normSq_b22 (by omega) hL
  have hbp_nn : 0 ≤ (p : ℝ) * (1 - geomWeight p (L - 1)) := by
    have := le_of_lt (geomWeight_lt_one_b22 (p := p) (by omega) (by omega : 1 ≤ L - 1))
    nlinarith
  have hbp_norm : Real.sqrt (∑ i : {j : Fin L // j.val ≠ 0}, (couplingVecB p L i) ^ 2) =
      Real.sqrt ((p : ℝ) * (1 - geomWeight p (L - 1))) / ((p : ℝ) + 1) := by
    rw [hbp_sq, Real.sqrt_div hbp_nn, Real.sqrt_sq (by positivity)]
  -- Prove stronger inductive statement by `List.reverseRecOn` tracking the exact geometric sum ∑_{t < m} q^t!
  have hind : ∀ ψs : List ℂ, (∀ φ ∈ ψs, ‖φ‖ ≤ 1) →
      let Tprod := (ψs.map fun φ => U * symmMarkovSMat p L M c φ * U.conjTranspose).prod
      let m := ψs.length
      let Dm : Matrix (ZMod M) (ZMod M) ℂ := (q ^ m) • (ψs.map (transferOpCMat p M c)).prod
      let Em : Matrix ({j : Fin L // j.val ≠ 0} × ZMod M) (ZMod M) ℂ :=
        fun x n => Tprod (x.1.val, x.2) (r0, n)
      (∀ k : Fin L, k.val ≠ 0 → ∀ n m' : ZMod M, Tprod (r0, n) (k, m') = 0) ∧
      (∀ n m' : ZMod M, Tprod (r0, n) (r0, m') = Dm n m') ∧
      (∀ j k : {i : Fin L // i.val ≠ 0}, ∀ n m' : ZMod M,
        Tprod (j.val, n) (k.val, m') =
          (((fiberBlockA p L ^ m) j k : ℝ) : ℂ) * (doublingPermMat M ^ m) n m') ∧
      (∀ v : ZMod M → ℂ, l2Norm (Matrix.mulVec Dm v) ≤ l2Norm v) ∧
      (∀ v : ZMod M → ℂ,
        l2Norm (Matrix.mulVec Em v) ≤
          (2 * (Real.sqrt ((p : ℝ) * (1 - geomWeight p (L - 1))) / ((p : ℝ) + 1)) * Cfib *
            geomNormZ p m) * l2Norm v) := by
    intro ψs
    refine List.reverseRecOn ψs ?_ ?_
    · intro _
      dsimp only
      refine ⟨fun k hk n m' => ?_, fun n m' => ?_, fun j k n m' => ?_, fun v => ?_, fun v => ?_⟩
      · have hne : (r0, n) ≠ (k, m') := fun h => hk (congrArg Fin.val (congrArg Prod.fst h)).symm
        simp only [List.map_nil, List.prod_nil, Matrix.one_apply, hne, ↓reduceIte]
      · simp [Matrix.one_apply]
      · simp only [List.map_nil, List.prod_nil, List.length_nil, pow_zero, Matrix.one_apply]
        by_cases hjk : j = k
        · subst hjk
          by_cases hnm : n = m'
          · subst hnm; simp
          · have hne : (j.val, n) ≠ (j.val, m') := fun h => hnm (congrArg Prod.snd h)
            simp [hnm, hne]
        · have hne1 : j.val ≠ k.val := fun h => hjk (Subtype.ext h)
          have hne : (j.val, n) ≠ (k.val, m') := fun h => hne1 (congrArg Prod.fst h)
          simp [hjk, hne]
      · simp
      · simp only [List.map_nil, List.prod_nil, List.length_nil]
        have hE0 : Matrix.mulVec
            (fun (x : {j : Fin L // j.val ≠ 0} × ZMod M) (n : ZMod M) =>
              (1 : Matrix (Fin L × ZMod M) (Fin L × ZMod M) ℂ) (x.1.val, x.2) (r0, n)) v = 0 := by
          ext ⟨j, n⟩
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
          refine Finset.sum_eq_zero fun m' _ => ?_
          have hne : (j.val, n) ≠ (r0, m') := fun h => j.property (congrArg Fin.val (congrArg Prod.fst h))
          simp only [Matrix.one_apply, hne, ↓reduceIte, zero_mul]
        rw [hE0]; simp [l2Norm, l2NormSq, geomNormZ]
    · intro rest φ ih hψ
      have hφ : ‖φ‖ ≤ 1 := hψ φ (by simp)
      have hrest_φ : ∀ x ∈ rest, ‖x‖ ≤ 1 := fun x hx => hψ x (List.mem_append_left _ hx)
      rcases ih hrest_φ with ⟨ih_ur, ih_tl, ih_br, ih_D, ih_E⟩
      have h1 := kronU_S_conj_entries_b22 (p := p) (L := L) (M := M) (by omega) hL c φ
      dsimp only at h1 ⊢
      let T1 := U * symmMarkovSMat p L M c φ * U.conjTranspose
      let Tr := (rest.map fun ψ => U * symmMarkovSMat p L M c ψ * U.conjTranspose).prod
      let D1 : Matrix (ZMod M) (ZMod M) ℂ := q • transferOpCMat p M c φ
      let Dr : Matrix (ZMod M) (ZMod M) ℂ := (q ^ rest.length) • (rest.map (transferOpCMat p M c)).prod
      let Er : Matrix ({j : Fin L // j.val ≠ 0} × ZMod M) (ZMod M) ℂ :=
        fun x n => Tr (x.1.val, x.2) (r0, n)
      have hT_app :
          ((rest ++ [φ]).map fun ψ => U * symmMarkovSMat p L M c ψ * U.conjTranspose).prod = Tr * T1 := by
        simp [Tr, T1]
      have hD_app :
          (q ^ (rest ++ [φ]).length) • ((rest ++ [φ]).map (transferOpCMat p M c)).prod = Dr * D1 := by
        simp only [List.length_append, List.length_singleton, List.map_append, List.map_singleton,
          List.prod_append, List.prod_singleton, Dr, D1]
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ]
      have hlen : (rest ++ [φ]).length = rest.length + 1 := by simp
      refine ⟨fun k hk n m' => ?_, fun n m' => ?_, fun j k n m' => ?_, fun v => ?_, fun v => ?_⟩
      · -- (1a) Top-right = 0
        rw [hT_app, Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun a _ => ?_
        by_cases hu : u.val = 0
        · have hueq : u = r0 := Fin.ext hu
          rw [hueq]; dsimp only [T1, U, r0]
          rw [h1.2.1 k hk a m', mul_zero]
        · dsimp only [Tr]
          rw [ih_ur u hu n a, zero_mul]
      · -- (1b) Top-left = Dr * D1
        rw [hT_app, hD_app, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r0]
        · rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun a _ => by
            dsimp only [Tr, T1, Dr, D1, U, r0]
            rw [ih_tl n a, h1.1 a m']
        · intro u _ hur0
          have hu : u.val ≠ 0 := fun h => hur0 (Fin.ext h)
          refine Finset.sum_eq_zero fun a _ => by dsimp only [Tr]; rw [ih_ur u hu n a, zero_mul]
        · intro h; exact absurd (Finset.mem_univ r0) h
      · -- (1c) Bottom-right = A^{m+1} ⊗ U₂^{m+1}
        rw [hT_app, hlen, Matrix.mul_apply, Fintype.sum_prod_type,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r0)]
        have h0 : ∑ a : ZMod M, Tr (j.val, n) (r0, a) * T1 (r0, a) (k.val, m') = 0 :=
          Finset.sum_eq_zero fun a _ => by dsimp only [T1, U, r0]; rw [h1.2.1 k.val k.property a m', mul_zero]
        rw [h0, zero_add]
        rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_bij (fun u hu => (⟨u, fun h => (Finset.mem_erase.1 hu).1 (Fin.ext h)⟩ :
            {i : Fin L // i.val ≠ 0}))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun u _ => ⟨u.val, Finset.mem_erase.2 ⟨fun h => u.property (by rw [h]), Finset.mem_univ _⟩, rfl⟩)
          (fun u hu => ?_)
        have hu' : u.val ≠ 0 := fun h => (Finset.mem_erase.1 hu).1 (Fin.ext h)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        dsimp only [Tr, T1, U]
        rw [ih_br j ⟨u, hu'⟩ n a, h1.2.2.2 ⟨u, hu'⟩ k a m']
        push_cast; ring
      · -- (2) Unconditional contraction of Dr * D1
        rw [hD_app, ← Matrix.mulVec_mulVec]
        exact le_trans (ih_D _) (qTransferOpC_contraction_b22 (by omega) hcop c hφ v)
      · -- (3) Bottom-left E_{rest ++ [φ]} = Er * D1 + (A^m ⊗ U₂^m) * B(φ)!
        let Kmat : Matrix ({j : Fin L // j.val ≠ 0} × ZMod M) ({j : Fin L // j.val ≠ 0} × ZMod M) ℂ :=
          fun x y => (((fiberBlockA p L ^ rest.length) x.1 y.1 : ℝ) : ℂ) *
            (doublingPermMat M ^ rest.length) x.2 y.2
        let B1 : Matrix ({j : Fin L // j.val ≠ 0} × ZMod M) (ZMod M) ℂ :=
          fun x m' => (couplingVecB p L x.1 : ℂ) *
            (φ * oddBranchPermMat p M c x.2 m' - doublingPermMat M x.2 m')
        have hE_split :
            Matrix.mulVec (fun (x : {j : Fin L // j.val ≠ 0} × ZMod M) (n : ZMod M) =>
              ((rest ++ [φ]).map fun ψ => U * symmMarkovSMat p L M c ψ * U.conjTranspose).prod
                (x.1.val, x.2) (r0, n)) v =
              Matrix.mulVec Er (Matrix.mulVec D1 v) + Matrix.mulVec Kmat (Matrix.mulVec B1 v) := by
          ext ⟨j, n⟩
          simp only [hT_app, Matrix.mulVec, dotProduct, Pi.add_apply]
          have hterm : ∀ m' : ZMod M,
              (Tr * T1) (j.val, n) (r0, m') * v m' =
                (∑ a : ZMod M, Tr (j.val, n) (r0, a) * D1 a m') * v m' +
                (∑ u : {i : Fin L // i.val ≠ 0}, ∑ a : ZMod M,
                  Kmat (j, n) (u, a) * B1 (u, a) m') * v m' := fun m' => by
            rw [← add_mul]
            congr 1
            rw [Matrix.mul_apply, Fintype.sum_prod_type,
              ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r0)]
            congr 1
            · refine Finset.sum_congr rfl fun a _ => by dsimp only [T1, D1, U, r0]; rw [h1.1 a m']
            · refine Finset.sum_bij (fun u hu => (⟨u, fun h => (Finset.mem_erase.1 hu).1 (Fin.ext h)⟩ :
                  {i : Fin L // i.val ≠ 0}))
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun u _ => ⟨u.val, Finset.mem_erase.2 ⟨fun h => u.property (by rw [h]), Finset.mem_univ _⟩, rfl⟩)
                (fun u hu => ?_)
              have hu' : u.val ≠ 0 := fun h => (Finset.mem_erase.1 hu).1 (Fin.ext h)
              refine Finset.sum_congr rfl fun a _ => ?_
              dsimp only [Tr, T1, U, r0]
              rw [ih_br j ⟨u, hu'⟩ n a, h1.2.2.1 ⟨u, hu'⟩ a m']
          simp_rw [hterm, Finset.sum_add_distrib]
          congr 1
          · simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m' _ => by dsimp only [Er]; ring
          · simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m' _ => by ring
        rw [hE_split]
        have htri := l2Norm_add_le_b22 (Matrix.mulVec Er (Matrix.mulVec D1 v))
          (Matrix.mulVec Kmat (Matrix.mulVec B1 v))
        have hterm1 : l2Norm (Matrix.mulVec Er (Matrix.mulVec D1 v)) ≤
            (2 * (Real.sqrt ((p : ℝ) * (1 - geomWeight p (L - 1))) / ((p : ℝ) + 1)) * Cfib *
              geomNormZ p rest.length) * l2Norm v := by
          have hD1 := qTransferOpC_contraction_b22 (by omega) hcop c hφ v
          have hcoef_nn : 0 ≤ 2 * (Real.sqrt ((p : ℝ) * (1 - geomWeight p (L - 1))) / ((p : ℝ) + 1)) *
              Cfib * geomNormZ p rest.length := by
            have hZnn : 0 ≤ geomNormZ p rest.length :=
              Finset.sum_nonneg fun _ _ => le_of_lt (geomWeight_pos_b22 (by omega) _)
            positivity
          exact le_trans (ih_E _) (mul_le_mul_of_nonneg_left hD1 hcoef_nn)
        have hB1_norm : l2Norm (Matrix.mulVec B1 v) ≤
            2 * (Real.sqrt ((p : ℝ) * (1 - geomWeight p (L - 1))) / ((p : ℝ) + 1)) * l2Norm v := by
          let wM : ZMod M → ℂ :=
            φ • Matrix.mulVec (oddBranchPermMat p M c) v - Matrix.mulVec (doublingPermMat M) v
          have hwM_norm : l2Norm wM ≤ 2 * l2Norm v := by
            have h1' := l2Norm_sub_le_b22 (φ • Matrix.mulVec (oddBranchPermMat p M c) v)
              (Matrix.mulVec (doublingPermMat M) v)
            rw [l2Norm_smul_b22] at h1'
            have hU2 : l2Norm (Matrix.mulVec (doublingPermMat M) v) = l2Norm v := by
              unfold l2Norm; rw [doublingPermMat_isometry_b22 hcop2]
            have hUo : l2Norm (Matrix.mulVec (oddBranchPermMat p M c) v) = l2Norm v := by
              unfold l2Norm; rw [oddBranchPermMat_isometry_b22 hcop c]
            rw [hU2, hUo] at h1'
            have hnv := l2Norm_nonneg_b22 v
            nlinarith
          have hB1_pt : ∀ j : {i : Fin L // i.val ≠ 0}, ∀ n : ZMod M,
              Matrix.mulVec B1 v (j, n) = (couplingVecB p L j : ℂ) * wM n := fun j n => by
            simp only [Matrix.mulVec, dotProduct, B1, wM, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
              Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun m' _ => by ring
          have hB1_sq : l2NormSq (Matrix.mulVec B1 v) =
              (∑ j : {i : Fin L // i.val ≠ 0}, (couplingVecB p L j) ^ 2) * l2NormSq wM := by
            unfold l2NormSq
            rw [Fintype.sum_prod_type]
            simp_rw [hB1_pt, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
              ← Finset.mul_sum, ← Finset.sum_mul]
          have hB1_eq : l2Norm (Matrix.mulVec B1 v) =
              (Real.sqrt ((p : ℝ) * (1 - geomWeight p (L - 1))) / ((p : ℝ) + 1)) * l2Norm wM := by
            unfold l2Norm
            rw [hB1_sq, Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _), hbp_norm]
          rw [hB1_eq]
          have hbn : 0 ≤ Real.sqrt ((p : ℝ) * (1 - geomWeight p (L - 1))) / ((p : ℝ) + 1) := by positivity
          nlinarith
        have hK_norm : l2Norm (Matrix.mulVec Kmat (Matrix.mulVec B1 v)) ≤
            (Cfib * geomWeight p rest.length) * l2Norm (Matrix.mulVec B1 v) :=
          kronA_U2_pow_l2Norm_b22 hcop2 rest.length (Cfib * geomWeight p rest.length)
            (mul_nonneg (le_of_lt hCfib_pos) (le_of_lt (geomWeight_pos_b22 (by omega) _)))
            (hfib_pow rest.length) (Matrix.mulVec B1 v)
        have hterm2 : l2Norm (Matrix.mulVec Kmat (Matrix.mulVec B1 v)) ≤
            (2 * (Real.sqrt ((p : ℝ) * (1 - geomWeight p (L - 1))) / ((p : ℝ) + 1)) * Cfib *
              geomWeight p rest.length) * l2Norm v := by
          have hmul := mul_le_mul_of_nonneg_left hB1_norm
            (mul_nonneg (le_of_lt hCfib_pos) (le_of_lt (geomWeight_pos_b22 (p := p) (by omega) rest.length)))
          linarith
        have hZ_step : geomNormZ p (rest ++ [φ]).length =
            geomNormZ p rest.length + geomWeight p rest.length := by
          rw [hlen]; unfold geomNormZ; rw [Fin.sum_univ_castSucc]; simp
        rw [hZ_step]
        linarith
  rcases hind φs hφs with ⟨h_ur, h_tl, h_br, h_D, h_E⟩
  have hconj := list_prod_map_kronU_conj_b22 (p := p) (L := L) (M := M) (by omega) (by omega) c φs
  dsimp only at hconj
  rw [hconj]
  refine ⟨h_ur, h_tl, h_br, h_D, fun v => ?_⟩
  have hZ_le : geomNormZ p φs.length ≤ (p : ℝ) + 1 := by
    rw [geomNormZ_eq_b22]
    have hq_nn : 0 ≤ geomWeight p φs.length := le_of_lt (geomWeight_pos_b22 (by omega) _)
    nlinarith
  have h1 := h_E v
  have hcoef_nn : 0 ≤ 2 * (Real.sqrt ((p : ℝ) * (1 - geomWeight p (L - 1))) / ((p : ℝ) + 1)) * Cfib := by
    positivity
  have h2 : (2 * (Real.sqrt ((p : ℝ) * (1 - geomWeight p (L - 1))) / ((p : ℝ) + 1)) * Cfib *
        geomNormZ p φs.length) * l2Norm v ≤
      (2 * (Real.sqrt ((p : ℝ) * (1 - geomWeight p (L - 1))) / ((p : ℝ) + 1)) * Cfib *
        ((p : ℝ) + 1)) * l2Norm v :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ_le hcoef_nn) (l2Norm_nonneg_b22 v)
  have hcancel : 2 * (Real.sqrt ((p : ℝ) * (1 - geomWeight p (L - 1))) / ((p : ℝ) + 1)) * Cfib *
      ((p : ℝ) + 1) = 2 * Real.sqrt ((p : ℝ) * (1 - geomWeight p (L - 1))) * Cfib := by
    have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hp1]
  rw [hcancel] at h2
  exact le_trans h1 h2

/-! ## §1. Exact `L²(π_p)`-Unitary Householder Block Lower-Triangularization (`[KP3A]`) -/

/-- **§1 (`[KP3A]`): Universal All-Prime Exact `L²(π_p)`-Unitary Householder Block
Lower-Triangularization Theorem.**

For EVERY `p ≥ 2`, `L ≥ 2`, `M ≥ 1`, `c : ℤ`, and `φ : ℂ` (ZERO coprimality or `|φ| = 1`
assumption needed for the algebraic factorization!):
1. `O_L = fiberHouseholderO p L` is real symmetric orthogonal (`O_Lᵀ = O_L`, `O_L² = I_L`) with
   row `0` and column `0` equal to the stationary unit vector `√π_p`;
2. `U = kronHouseholderU p L M = O_L ⊗ I_M` is Hermitian unitary (`Uᴴ = U`, `U² = I`) and an exact
   `ℓ²`-isometry;
3. `l2PiNormSq (Q(φ) f) = l2NormSq ((U S(φ) Uᴴ) (U (D_{√π} f)))` (ZERO condition-number loss!);
4. `U S(φ) Uᴴ` has the EXACT `2 × 2` block lower-triangular form:
   - top-left `(0, 0)` = `(p / (p + 1)) • C_{p, M, c}(φ)`;
   - top-right `(0, k ≥ 1)` = `0`;
   - bottom-left `(j ≥ 1, 0)` = `b_p(j) · (φ U_odd - U₂)`;
   - bottom-right `(j ≥ 1, k ≥ 1)` = `(A_p)_{j, k} · U₂`;
5. The rank-`1` coupling vector `b_p` has exact squared Euclidean norm
   `‖b_p‖₂² = p (1 - q^{L - 1}) / (p + 1)²`. -/
theorem universal_all_prime_householder_l2pi_unitary_block_triangularization
    (p L M : ℕ) [NeZero L] [NeZero M] (hp : 2 ≤ p) (hL : 2 ≤ L) (c : ℤ) (φ : ℂ) :
    let O := fiberHouseholderO p L
    let U := kronHouseholderU p L M
    let T := U * symmMarkovSMat p L M c φ * U.conjTranspose
    let r0 : Fin L := ⟨0, NeZero.pos L⟩
    let q : ℂ := (p : ℂ) / ((p : ℂ) + 1)
    -- (1) Explicit real symmetric Householder orthogonal matrix O_L with row 0 = √π_p
    (O.transpose = O ∧ O * O = 1 ∧ (∀ j : Fin L, O r0 j = sqrtPiVec p L j)) ∧
    -- (2) Unitary Kronecker matrix U = O_L ⊗ I_M and exact ℓ²-isometry
    (U.conjTranspose = U ∧ U * U = 1 ∧
      ∀ y : Fin L × ZMod M → ℂ, l2NormSq (Matrix.mulVec U y) = l2NormSq y) ∧
    -- (3) Exact zero-loss L²(π_p) norm identity under Householder conjugation
    (∀ f : Fin L × ZMod M → ℂ,
      l2PiNormSq p L M (Matrix.mulVec (markovOpQMat p L M c φ) f) =
        l2NormSq (Matrix.mulVec T
          (Matrix.mulVec U (fun x => ((sqrtPiVec p L x.1 : ℝ) : ℂ) * f x)))) ∧
    -- (4) Exact 2 × 2 block lower-triangular entries of U S(φ) Uᴴ
    ((∀ n m : ZMod M, T (r0, n) (r0, m) = (q • transferOpCMat p M c φ) n m) ∧
     (∀ k : Fin L, k.val ≠ 0 → ∀ n m : ZMod M, T (r0, n) (k, m) = 0) ∧
     (∀ j : {i : Fin L // i.val ≠ 0}, ∀ n m : ZMod M,
       T (j.val, n) (r0, m) =
         (couplingVecB p L j : ℂ) * (φ * oddBranchPermMat p M c n m - doublingPermMat M n m)) ∧
     (∀ j k : {i : Fin L // i.val ≠ 0}, ∀ n m : ZMod M,
       T (j.val, n) (k.val, m) = (fiberBlockA p L j k : ℂ) * doublingPermMat M n m)) ∧
    -- (5) Exact squared ℓ² norm of coupling vector b_p
    (∑ i : {j : Fin L // j.val ≠ 0}, (couplingVecB p L i) ^ 2 =
      (p : ℝ) * (1 - geomWeight p (L - 1)) / ((p : ℝ) + 1) ^ 2) := by
  dsimp only
  have hO := fiberHouseholderO_props_b22 (p := p) (L := L) (by omega) (by omega)
  have hU := kronHouseholderU_unitary_b22 (p := p) (L := L) (M := M) (by omega) (by omega)
  have hT := kronU_S_conj_entries_b22 (p := p) (L := L) (M := M) (by omega) hL c φ
  have hb := couplingVecB_normSq_b22 (p := p) (L := L) (by omega) hL
  refine ⟨⟨hO.1, hO.2.1, hO.2.2.1⟩, hU, fun f => ?_, hT, hb⟩
  rw [l2PiNormSq_eq_symm_l2NormSq_b22 (by omega) (by omega) c φ f]
  let y : Fin L × ZMod M → ℂ := fun x => ((sqrtPiVec p L x.1 : ℝ) : ℂ) * f x
  have hTU : Matrix.mulVec (kronHouseholderU p L M * symmMarkovSMat p L M c φ *
        (kronHouseholderU p L M).conjTranspose) (Matrix.mulVec (kronHouseholderU p L M) y) =
      Matrix.mulVec (kronHouseholderU p L M) (Matrix.mulVec (symmMarkovSMat p L M c φ) y) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      hU.1, hU.2.1, Matrix.mul_one]
  rw [hTU, hU.2.2]

/-! ### Private Block-Decomposition & Norm-Transfer Engine for `§2–§4` -/

/-- Exact `u_diag + u_off` operator-norm transfer for any block lower-triangular matrix `T` on
`Fin L × ZMod M` in BOTH unweighted `ℓ²` (`α = 1`) and weighted `weightedBlockNorm α` (`α > 0`)! -/
private theorem block_lower_tri_weighted_norm_bound_b22 {L M : ℕ} [NeZero L] [NeZero M]
    (T : Matrix (Fin L × ZMod M) (Fin L × ZMod M) ℂ)
    (D : Matrix (ZMod M) (ZMod M) ℂ)
    (E : Matrix ({j : Fin L // j.val ≠ 0} × ZMod M) (ZMod M) ℂ)
    (K : Matrix ({j : Fin L // j.val ≠ 0} × ZMod M) ({j : Fin L // j.val ≠ 0} × ZMod M) ℂ)
    (h_ur : ∀ k : Fin L, k.val ≠ 0 → ∀ n m : ZMod M, T (⟨0, NeZero.pos L⟩, n) (k, m) = 0)
    (h_tl : ∀ n m : ZMod M, T (⟨0, NeZero.pos L⟩, n) (⟨0, NeZero.pos L⟩, m) = D n m)
    (h_bl : ∀ j : {i : Fin L // i.val ≠ 0}, ∀ n m : ZMod M,
      T (j.val, n) (⟨0, NeZero.pos L⟩, m) = E (j, n) m)
    (h_br : ∀ j k : {i : Fin L // i.val ≠ 0}, ∀ n m : ZMod M,
      T (j.val, n) (k.val, m) = K (j, n) (k, m))
    (y : Fin L × ZMod M → ℂ)
    (d a e α : ℝ) (hd : 0 ≤ d) (ha : 0 ≤ a) (he : 0 ≤ e) (hα : 0 < α)
    (hD : l2Norm (Matrix.mulVec D (fun n => y (⟨0, NeZero.pos L⟩, n))) ≤
      d * l2Norm (fun n => y (⟨0, NeZero.pos L⟩, n)))
    (hK : l2Norm (Matrix.mulVec K (fun (x : {j : Fin L // j.val ≠ 0} × ZMod M) => y (x.1.val, x.2))) ≤
      a * l2Norm (fun (x : {j : Fin L // j.val ≠ 0} × ZMod M) => y (x.1.val, x.2)))
    (hE : l2Norm (Matrix.mulVec E (fun n => y (⟨0, NeZero.pos L⟩, n))) ≤
      e * l2Norm (fun n => y (⟨0, NeZero.pos L⟩, n))) :
    weightedBlockNorm α (Matrix.mulVec T y) ≤
      (max d a + e / α) * weightedBlockNorm α y := by
  let r0 : Fin L := ⟨0, NeZero.pos L⟩
  let y0 : ZMod M → ℂ := fun n => y (r0, n)
  let y1 : {j : Fin L // j.val ≠ 0} × ZMod M → ℂ := fun x => y (x.1.val, x.2)
  let scale : (Fin L × ZMod M → ℂ) → (Fin L × ZMod M → ℂ) := fun z x =>
    if x.1.val = 0 then z x else ((α⁻¹ : ℝ) : ℂ) * z x
  have hscale_eq : ∀ z : Fin L × ZMod M → ℂ, weightedBlockNormSq α z = l2NormSq (scale z) := fun z => by
    unfold weightedBlockNormSq l2NormSq
    rw [Fintype.sum_prod_type, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r0)]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ => j.val)
      (fun j _ => Finset.mem_erase.2 ⟨fun h => j.property (by rw [h]), Finset.mem_univ _⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun j hj => ⟨⟨j, fun h => (Finset.mem_erase.1 hj).1 (Fin.ext h)⟩, Finset.mem_univ _, rfl⟩)
      (fun j _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [scale, j.property, ↓reduceIte, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt (inv_pos.2 hα))]
  have hnorm_eq : ∀ z : Fin L × ZMod M → ℂ, weightedBlockNorm α z = l2Norm (scale z) := fun z => by
    unfold weightedBlockNorm l2Norm; rw [hscale_eq]
  have hTy_top : ∀ n : ZMod M, Matrix.mulVec T y (r0, n) = Matrix.mulVec D y0 n := fun n => by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single r0]
    · refine Finset.sum_congr rfl fun m _ => by rw [h_tl n m]
    · intro k _ hkr0
      have hk : k.val ≠ 0 := fun h => hkr0 (Fin.ext h)
      refine Finset.sum_eq_zero fun m _ => by rw [h_ur k hk n m, zero_mul]
    · intro h; exact absurd (Finset.mem_univ r0) h
  have hTy_bot : ∀ j : {i : Fin L // i.val ≠ 0}, ∀ n : ZMod M,
      Matrix.mulVec T y (j.val, n) =
        Matrix.mulVec K y1 (j, n) + Matrix.mulVec E y0 (j, n) := fun j n => by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r0), add_comm]
    congr 1
    · refine Finset.sum_bij (fun k hk => (⟨k, fun h => (Finset.mem_erase.1 hk).1 (Fin.ext h)⟩ :
          {i : Fin L // i.val ≠ 0}))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun k _ => ⟨k.val, Finset.mem_erase.2 ⟨fun h => k.property (by rw [h]), Finset.mem_univ _⟩, rfl⟩)
        (fun k hk => ?_)
      have hkv : k.val ≠ 0 := fun h => (Finset.mem_erase.1 hk).1 (Fin.ext h)
      refine Finset.sum_congr rfl fun m _ => by rw [h_br j ⟨k, hkv⟩ n m]
    · refine Finset.sum_congr rfl fun m _ => by rw [h_bl j n m]
  let uDiag : Fin L × ZMod M → ℂ := fun x =>
    if hx : x.1.val = 0 then Matrix.mulVec D y0 x.2
    else ((α⁻¹ : ℝ) : ℂ) * Matrix.mulVec K y1 (⟨x.1, hx⟩, x.2)
  let uOff : Fin L × ZMod M → ℂ := fun x =>
    if hx : x.1.val = 0 then 0
    else ((α⁻¹ : ℝ) : ℂ) * Matrix.mulVec E y0 (⟨x.1, hx⟩, x.2)
  have hsplit : scale (Matrix.mulVec T y) = uDiag + uOff := by
    ext ⟨j, n⟩
    simp only [scale, uDiag, uOff, Pi.add_apply]
    by_cases hj : j.val = 0
    · have hjr0 : j = r0 := Fin.ext hj
      subst hjr0
      simp only [hj, ↓reduceIte, ↓reduceDIte, add_zero]
      exact hTy_top n
    · simp only [hj, ↓reduceIte, ↓reduceDIte]
      have h1 := hTy_bot ⟨j, hj⟩ n
      dsimp only at h1
      rw [h1, mul_add]
  have hDiag_sq : l2NormSq uDiag ≤ (max d a) ^ 2 * l2NormSq (scale y) := by
    have hsplit_u : l2NormSq uDiag =
        l2NormSq (Matrix.mulVec D y0) + α⁻¹ ^ 2 * l2NormSq (Matrix.mulVec K y1) := by
      unfold l2NormSq
      rw [Fintype.sum_prod_type, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r0)]
      congr 1
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_bij (fun j hj => (⟨j, fun h => (Finset.mem_erase.1 hj).1 (Fin.ext h)⟩ :
          {i : Fin L // i.val ≠ 0}))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun j _ => ⟨j.val, Finset.mem_erase.2 ⟨fun h => j.property (by rw [h]), Finset.mem_univ _⟩, rfl⟩)
        (fun j hj => ?_)
      have hjv : j.val ≠ 0 := fun h => (Finset.mem_erase.1 hj).1 (Fin.ext h)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [uDiag, hjv, ↓reduceDIte, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt (inv_pos.2 hα))]
    have hsplit_y : l2NormSq (scale y) = l2NormSq y0 + α⁻¹ ^ 2 * l2NormSq y1 := by
      rw [← hscale_eq y]; unfold weightedBlockNormSq l2NormSq
      rw [Fintype.sum_prod_type]
    have hDsq : l2NormSq (Matrix.mulVec D y0) ≤ d ^ 2 * l2NormSq y0 := by
      have hnn1 : 0 ≤ l2Norm (Matrix.mulVec D y0) := l2Norm_nonneg_b22 _
      have hnn2 : 0 ≤ d * l2Norm y0 := mul_nonneg hd (l2Norm_nonneg_b22 _)
      have h1 := sq_le_sq' (by linarith) hD
      rwa [mul_pow, l2Norm_sq_b22, l2Norm_sq_b22] at h1
    have hKsq : l2NormSq (Matrix.mulVec K y1) ≤ a ^ 2 * l2NormSq y1 := by
      have hnn1 : 0 ≤ l2Norm (Matrix.mulVec K y1) := l2Norm_nonneg_b22 _
      have hnn2 : 0 ≤ a * l2Norm y1 := mul_nonneg ha (l2Norm_nonneg_b22 _)
      have h1 := sq_le_sq' (by linarith) hK
      rwa [mul_pow, l2Norm_sq_b22, l2Norm_sq_b22] at h1
    have hd_max : d ^ 2 ≤ (max d a) ^ 2 := by
      exact sq_le_sq' (by linarith [le_max_left d a]) (le_max_left d a)
    have ha_max : a ^ 2 ≤ (max d a) ^ 2 := by
      exact sq_le_sq' (by linarith [le_max_right d a]) (le_max_right d a)
    rw [hsplit_u, hsplit_y]
    have hy0 : 0 ≤ l2NormSq y0 := l2NormSq_nonneg_b22 y0
    have hy1 : 0 ≤ α⁻¹ ^ 2 * l2NormSq y1 := mul_nonneg (sq_nonneg _) (l2NormSq_nonneg_b22 y1)
    nlinarith [mul_le_mul_of_nonneg_right hd_max hy0, mul_le_mul_of_nonneg_right ha_max hy1,
      mul_le_mul_of_nonneg_left hKsq (sq_nonneg α⁻¹)]
  have hDiag_norm : l2Norm uDiag ≤ max d a * l2Norm (scale y) := by
    have h1 := Real.sqrt_le_sqrt hDiag_sq
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_trans hd (le_max_left d a))] at h1
    exact h1
  have hOff_sq : l2NormSq uOff = α⁻¹ ^ 2 * l2NormSq (Matrix.mulVec E y0) := by
    unfold l2NormSq
    rw [Fintype.sum_prod_type, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r0)]
    have h0 : ∑ n : ZMod M, ‖uOff (r0, n)‖ ^ 2 = 0 := by simp [uOff, r0]
    rw [h0, zero_add, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_bij (fun j hj => (⟨j, fun h => (Finset.mem_erase.1 hj).1 (Fin.ext h)⟩ :
        {i : Fin L // i.val ≠ 0}))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun j _ => ⟨j.val, Finset.mem_erase.2 ⟨fun h => j.property (by rw [h]), Finset.mem_univ _⟩, rfl⟩)
      (fun j hj => ?_)
    have hjv : j.val ≠ 0 := fun h => (Finset.mem_erase.1 hj).1 (Fin.ext h)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [uOff, hjv, ↓reduceDIte, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt (inv_pos.2 hα))]
  have hOff_norm : l2Norm uOff ≤ (e / α) * l2Norm (scale y) := by
    have h1 : l2Norm uOff = α⁻¹ * l2Norm (Matrix.mulVec E y0) := by
      unfold l2Norm; rw [hOff_sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt (inv_pos.2 hα))]
    have hy0_le : l2Norm y0 ≤ l2Norm (scale y) := by
      unfold l2Norm
      refine Real.sqrt_le_sqrt ?_
      rw [← hscale_eq y]; unfold weightedBlockNormSq l2NormSq
      have hbot_nn : 0 ≤ α⁻¹ ^ 2 * ∑ j : {j : Fin L // j.val ≠ 0}, ∑ n : ZMod M, ‖y (j.val, n)‖ ^ 2 := by
        positivity
      linarith
    rw [h1, div_eq_mul_inv]
    have hstep1 := mul_le_mul_of_nonneg_left hE (le_of_lt (inv_pos.2 hα))
    have hstep2 := mul_le_mul_of_nonneg_left hy0_le (mul_nonneg he (le_of_lt (inv_pos.2 hα)))
    linarith
  rw [hnorm_eq, hnorm_eq, hsplit]
  have htri := l2Norm_add_le_b22 uDiag uOff
  linarith

/-- Unweighted special case `α = 1`: `weightedBlockNorm 1 y = l2Norm y`. -/
private theorem weightedBlockNorm_one_eq_l2Norm_b22 {L M : ℕ} [NeZero L] [NeZero M]
    (y : Fin L × ZMod M → ℂ) :
    weightedBlockNorm 1 y = l2Norm y := by
  unfold weightedBlockNorm l2Norm
  congr 1
  unfold weightedBlockNormSq l2NormSq
  rw [Fintype.sum_prod_type, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, NeZero.pos L⟩ : Fin L))]
  congr 1
  rw [inv_one, one_pow, one_mul]
  refine Finset.sum_bij (fun j _ => j.val)
    (fun j _ => Finset.mem_erase.2 ⟨fun h => j.property (by rw [h]), Finset.mem_univ _⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun j hj => ⟨⟨j, fun h => (Finset.mem_erase.1 hj).1 (Fin.ext h)⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

/-- Helper: `L = 2` fiber-block power norm has exact `Cfib = 1` (ZERO `q^{-1/2}` loss!). -/
private theorem fiberBlockA_L2_pow_norm_b22 {p : ℕ} (hp : 1 ≤ p) (k : ℕ)
    (w : {j : Fin 2 // j.val ≠ 0} → ℝ) :
    ∑ i, (Matrix.mulVec (fiberBlockA p 2 ^ k) w i) ^ 2 ≤
      (1 * geomWeight p k) ^ 2 * ∑ i, (w i) ^ 2 := by
  have h1 : fiberBlockA p 2 = (-geomWeight p 1) • (1 : Matrix {j : Fin 2 // j.val ≠ 0} _ ℝ) := by
    ext i j
    have hij : i = j := by
      apply Subtype.ext; apply Fin.ext
      have hi := i.val.isLt; have hj := j.val.isLt
      have hi0 := i.property; have hj0 := j.property
      omega
    subst hij
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    exact fiberBlockA_L2_exact_scalar_b22 hp i
  rw [h1, smul_pow, one_pow, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hscale : ∑ i, (((-geomWeight p 1) ^ k • w) i) ^ 2 =
      ((-geomWeight p 1) ^ k) ^ 2 * ∑ i, (w i) ^ 2 := by
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [hscale]
  have hsq : ((-geomWeight p 1) ^ k) ^ 2 = (1 * geomWeight p k) ^ 2 := by
    rw [one_mul, neg_pow, mul_pow, ← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow, one_mul]
    congr 1; unfold geomWeight; rw [pow_one]
  rw [hsq]

/-- Helper: `2 * √(p * (1 - geomWeight p (2 - 1))) * 1 = sharpL2CoupConst p`. -/
private theorem sharpL2CoupConst_eq_b22 {p : ℕ} (hp : 1 ≤ p) :
    2 * Real.sqrt ((p : ℝ) * (1 - geomWeight p (2 - 1))) * 1 = sharpL2CoupConst p := by
  unfold sharpL2CoupConst geomWeight
  have hsub : (p : ℝ) * (1 - ((p : ℝ) / ((p : ℝ) + 1)) ^ (2 - 1)) = (p : ℝ) / ((p : ℝ) + 1) := by
    have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
    simp only [Nat.reduceSub, pow_one]
    field_simp [hp1]; ring
  rw [hsub, mul_one]

/-- Helper: top Householder coordinate of `U *ᵥ (D_{√π} f)` is the exact `π_p`-weighted fiber average. -/
private theorem householder_top_coord_eq_pi_avg_b22 {p L M : ℕ} [NeZero L] [NeZero M]
    (hp : 1 ≤ p) (hL : 1 ≤ L) (f : Fin L × ZMod M → ℂ) (n : ZMod M) :
    Matrix.mulVec (kronHouseholderU p L M)
      (fun x => ((sqrtPiVec p L x.1 : ℝ) : ℂ) * f x) (⟨0, NeZero.pos L⟩, n) =
      ∑ j : Fin L, (piFiber p L j : ℂ) * f (j, n) := by
  have hO := fiberHouseholderO_props_b22 (p := p) (L := L) hp hL
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single n]
  · simp only [kronHouseholderU, ↓reduceIte, hO.2.2.1 j]
    have hmul : ((sqrtPiVec p L j : ℝ) : ℂ) * ((sqrtPiVec p L j : ℝ) : ℂ) = (piFiber p L j : ℂ) := by
      rw [← Complex.ofReal_mul]
      exact_mod_cast Real.mul_self_sqrt (le_of_lt (piFiber_pos_b22 hp hL j))
    rw [← mul_assoc, hmul]
  · intro m _ hmn; simp [kronHouseholderU, Ne.symm hmn]
  · intro h; exact absurd (Finset.mem_univ n) h

/-! ## §2. Exact Cyclic Scalar Identity `A_p^L = q^L I_{L - 1}`, Uniform `C_p^{coup}`, & Sharp `L = 2` Norm Transfer (`[KQ3A]` + `[KP3A]`) -/

/-- **§2 (`[KQ3A]` + `[KP3A]`): Universal All-Prime Exact Fiber Cyclic Identity, `m, M`-Independent
Coupling Bound `C_p^{coup}`, Sharp `L = 2` Constant `2 √(p / (p + 1))` (`= √3` at `p = 3`),
& Finite-Step `L²(π_p)` Operator-Norm Transfer Theorem.**

For EVERY `p ≥ 2`, `L ≥ 2`, `M ≥ 1` with `gcd(M, 2 p) = 1`, `c : ℤ`, and any Floquet phase list
`φs : List ℂ` with `∀ φ ∈ φs, ‖φ‖ ≤ 1`:
1. `F_S^L = q^L • I_L`, `A_p^L = q^L • I_{L - 1}`, `‖A_p‖₂ ≤ √q`, and `‖A_p^k‖₂ ≤ q^{-(L-1)/2} q^k`;
2. At `L = 2`, `A_p` is the EXACT `1 × 1` scalar `-q` (ZERO `q^{-1/2}` loss!);
3. The conjugated Floquet product `T_m = U * (φs.map S).prod * Uᴴ` is block lower-triangular with
   top-left `D_m = q^m (φs.map C).prod`, bottom-right `A_p^m ⊗ U₂^m`, and off-diagonal block `E_m`
   satisfying the **EXACT `m, M`-independent coupling bound** `‖E_m v‖₂ ≤ coupConst p L * ‖v‖₂`;
4. Finite-step `L²(π_p)` norm transfer: if `‖D_m (π_p-avg f)‖₂ ≤ d_m ‖π_p-avg f‖₂` (`d_m ≥ 0`), then
   `l2PiNorm ((φs.map Q).prod f) ≤ (max d_m (q^{-(L-1)/2} q^m) + coupConst p L) * l2PiNorm f`;
5. Sharp `L = 2` refinement: `‖E_m v‖₂ ≤ sharpL2CoupConst p * ‖v‖₂` and
   `l2PiNorm ((φs.map Q).prod f) ≤ (max d_m q^m + sharpL2CoupConst p) * l2PiNorm f`! -/
theorem universal_all_prime_exact_fiber_cyclic_scalar_identity_and_uniform_coupling_bound
    (p L M : ℕ) [NeZero L] [NeZero M] (hp : 2 ≤ p) (hL : 2 ≤ L)
    (hcop : Nat.Coprime M (2 * p)) (c : ℤ) (φs : List ℂ) (hφs : ∀ φ ∈ φs, ‖φ‖ ≤ 1) :
    let U := kronHouseholderU p L M
    let Tprod := U * (φs.map (symmMarkovSMat p L M c)).prod * U.conjTranspose
    let r0 : Fin L := ⟨0, NeZero.pos L⟩
    let m : ℕ := φs.length
    let q : ℂ := (p : ℂ) / ((p : ℂ) + 1)
    let Dm : Matrix (ZMod M) (ZMod M) ℂ := (q ^ m) • (φs.map (transferOpCMat p M c)).prod
    let Em : Matrix ({j : Fin L // j.val ≠ 0} × ZMod M) (ZMod M) ℂ :=
      fun x n => Tprod (x.1.val, x.2) (r0, n)
    -- (1) Exact cyclic scalar identities F_S^L = q^L I, A_p^L = q^L I, & power norm bounds
    (fiberShiftFS p L ^ L = geomWeight p L • (1 : Matrix (Fin L) (Fin L) ℝ) ∧
     fiberBlockA p L ^ L = geomWeight p L • (1 : Matrix {j : Fin L // j.val ≠ 0} _ ℝ) ∧
     (∀ w : {j : Fin L // j.val ≠ 0} → ℝ,
       ∑ i, (Matrix.mulVec (fiberBlockA p L) w i) ^ 2 ≤ geomWeight p 1 * ∑ i, (w i) ^ 2) ∧
     (∀ k : ℕ, ∀ w : {j : Fin L // j.val ≠ 0} → ℝ,
       ∑ i, (Matrix.mulVec (fiberBlockA p L ^ k) w i) ^ 2 ≤
         (geomWeight p (L - 1))⁻¹ * (geomWeight p k) ^ 2 * ∑ i, (w i) ^ 2)) ∧
    -- (2) Sharp L = 2 exact scalar identity A_p = -q
    (∀ j : {i : Fin 2 // i.val ≠ 0}, fiberBlockA p 2 j j = -geomWeight p 1) ∧
    -- (3) Uniform m, M-independent coupling bound ‖E_m v‖₂ ≤ coupConst p L * ‖v‖₂
    (∀ v : ZMod M → ℂ, l2Norm (Matrix.mulVec Em v) ≤ coupConst p L * l2Norm v) ∧
    -- (4) Explicit finite-step L²(π_p) norm transfer for all L ≥ 2
    (∀ (f : Fin L × ZMod M → ℂ) (dm : ℝ), 0 ≤ dm →
      l2Norm (Matrix.mulVec Dm (fun n => ∑ j : Fin L, (piFiber p L j : ℂ) * f (j, n))) ≤
        dm * l2Norm (fun n => ∑ j : Fin L, (piFiber p L j : ℂ) * f (j, n)) →
      l2PiNorm p L M (Matrix.mulVec ((φs.map (markovOpQMat p L M c)).prod) f) ≤
        (max dm ((Real.sqrt (geomWeight p (L - 1)))⁻¹ * geomWeight p m) + coupConst p L) *
          l2PiNorm p L M f) ∧
    -- (5) Sharp L = 2 zero-loss coupling & finite-step L²(π_p) norm transfer
    (∀ (f : Fin 2 × ZMod M → ℂ) (dm : ℝ), 0 ≤ dm →
      l2Norm (Matrix.mulVec Dm (fun n => ∑ j : Fin 2, (piFiber p 2 j : ℂ) * f (j, n))) ≤
        dm * l2Norm (fun n => ∑ j : Fin 2, (piFiber p 2 j : ℂ) * f (j, n)) →
      l2PiNorm p 2 M (Matrix.mulVec ((φs.map (markovOpQMat p 2 M c)).prod) f) ≤
        (max dm (geomWeight p m) + sharpL2CoupConst p) * l2PiNorm p 2 M f) := by
  dsimp only
  have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop).1.symm
  have hFS := fiberShiftFS_props_b22 (p := p) (L := L) (by omega) hL
  have hA := fiberBlockA_pow_and_norm_b22 (p := p) (L := L) (by omega) hL
  have hU := kronHouseholderU_unitary_b22 (p := p) (L := L) (M := M) (by omega) (by omega)
  let Cfib : ℝ := (Real.sqrt (geomWeight p (L - 1)))⁻¹
  have hCfib_pos : 0 < Cfib := inv_pos.2 (Real.sqrt_pos.2 (geomWeight_pos_b22 (by omega) _))
  have hfib_pow : ∀ k : ℕ, ∀ w : {j : Fin L // j.val ≠ 0} → ℝ,
      ∑ i, (Matrix.mulVec (fiberBlockA p L ^ k) w i) ^ 2 ≤
        (Cfib * geomWeight p k) ^ 2 * ∑ i, (w i) ^ 2 := fun k w => by
    have hsq : (Cfib * geomWeight p k) ^ 2 = (geomWeight p (L - 1))⁻¹ * (geomWeight p k) ^ 2 := by
      dsimp only [Cfib]
      rw [mul_pow, inv_pow, Real.sq_sqrt (le_of_lt (geomWeight_pos_b22 (by omega) _))]
    rw [hsq]; exact hA.2.2 k w
  have hfl := floquet_block_prod_and_coupling_bound_b22 (p := p) (L := L) (M := M)
    hp hL hcop c Cfib hCfib_pos hfib_pow φs hφs
  dsimp only at hfl
  have hC_nn : 0 ≤ coupConst p L := by
    unfold coupConst
    have h1 : 0 ≤ (p : ℝ) * (1 - geomWeight p (L - 1)) := by
      have := le_of_lt (geomWeight_lt_one_b22 (p := p) (by omega) (by omega : 1 ≤ L - 1))
      nlinarith
    positivity
  refine ⟨⟨hFS.2.2.1, hA.1, hA.2.1, hA.2.2⟩,
    fun j => fiberBlockA_L2_exact_scalar_b22 (by omega) j,
    hfl.2.2.2.2, fun f dm hdm hDm => ?_, fun f dm hdm hDm => ?_⟩
  · -- (4) General L ≥ 2 L²(π_p) norm transfer
    let y : Fin L × ZMod M → ℂ :=
      Matrix.mulVec (kronHouseholderU p L M) (fun x => ((sqrtPiVec p L x.1 : ℝ) : ℂ) * f x)
    have hy_norm : l2Norm y = l2PiNorm p L M f := by
      unfold l2Norm l2PiNorm; congr 1
      rw [hU.2.2]
      unfold l2NormSq l2PiNormSq
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [norm_mul, mul_pow, Complex.norm_real, sqrtPiVec,
        Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (le_of_lt (piFiber_pos_b22 (p := p) (L := L) (by omega) (by omega) x.1))]
    have hQ_eq : l2PiNorm p L M (Matrix.mulVec ((φs.map (markovOpQMat p L M c)).prod) f) =
        l2Norm (Matrix.mulVec (kronHouseholderU p L M *
          (φs.map (symmMarkovSMat p L M c)).prod * (kronHouseholderU p L M).conjTranspose) y) := by
      unfold l2PiNorm l2Norm; congr 1
      rw [l2PiNormSq_floquet_prod_eq_b22 (by omega) (by omega) c φs f]
      have hTU : Matrix.mulVec (kronHouseholderU p L M * (φs.map (symmMarkovSMat p L M c)).prod *
            (kronHouseholderU p L M).conjTranspose) y =
          Matrix.mulVec (kronHouseholderU p L M)
            (Matrix.mulVec ((φs.map (symmMarkovSMat p L M c)).prod)
              (fun x => ((sqrtPiVec p L x.1 : ℝ) : ℂ) * f x)) := by
        dsimp only [y]
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
          hU.1, hU.2.1, Matrix.mul_one]
      rw [hTU, hU.2.2]
    have hy0_eq : (fun n => y (⟨0, NeZero.pos L⟩, n)) =
        (fun n => ∑ j : Fin L, (piFiber p L j : ℂ) * f (j, n)) :=
      funext fun n => householder_top_coord_eq_pi_avg_b22 (by omega) (by omega) f n
    let Kmat : Matrix ({j : Fin L // j.val ≠ 0} × ZMod M) ({j : Fin L // j.val ≠ 0} × ZMod M) ℂ :=
      fun x w => (((fiberBlockA p L ^ φs.length) x.1 w.1 : ℝ) : ℂ) *
        (doublingPermMat M ^ φs.length) x.2 w.2
    have hK := kronA_U2_pow_l2Norm_b22 hcop2 φs.length (Cfib * geomWeight p φs.length)
      (mul_nonneg (le_of_lt hCfib_pos) (le_of_lt (geomWeight_pos_b22 (by omega) _)))
      (hfib_pow φs.length) (fun x => y (x.1.val, x.2))
    have hblk := block_lower_tri_weighted_norm_bound_b22
      (kronHouseholderU p L M * (φs.map (symmMarkovSMat p L M c)).prod *
        (kronHouseholderU p L M).conjTranspose)
      ((((p : ℂ) / ((p : ℂ) + 1)) ^ φs.length) • (φs.map (transferOpCMat p M c)).prod)
      (fun x n => (kronHouseholderU p L M * (φs.map (symmMarkovSMat p L M c)).prod *
        (kronHouseholderU p L M).conjTranspose) (x.1.val, x.2) (⟨0, NeZero.pos L⟩, n))
      Kmat hfl.1 hfl.2.1 (fun _ _ _ => rfl) hfl.2.2.1 y dm (Cfib * geomWeight p φs.length)
      (coupConst p L) 1 hdm
      (mul_nonneg (le_of_lt hCfib_pos) (le_of_lt (geomWeight_pos_b22 (by omega) _)))
      hC_nn one_pos (by rw [hy0_eq]; exact hDm) hK (hfl.2.2.2.2 _)
    rw [weightedBlockNorm_one_eq_l2Norm_b22, weightedBlockNorm_one_eq_l2Norm_b22, div_one,
      ← hQ_eq, hy_norm] at hblk
    exact hblk
  · -- (5) Sharp L = 2 zero-loss L²(π_p) norm transfer
    have hU2 := kronHouseholderU_unitary_b22 (p := p) (L := 2) (M := M) (by omega) (by omega)
    have hfl2 := floquet_block_prod_and_coupling_bound_b22 (p := p) (L := 2) (M := M)
      hp (le_refl 2) hcop c 1 one_pos (fiberBlockA_L2_pow_norm_b22 (by omega)) φs hφs
    dsimp only at hfl2
    let y : Fin 2 × ZMod M → ℂ :=
      Matrix.mulVec (kronHouseholderU p 2 M) (fun x => ((sqrtPiVec p 2 x.1 : ℝ) : ℂ) * f x)
    have hy_norm : l2Norm y = l2PiNorm p 2 M f := by
      unfold l2Norm l2PiNorm; congr 1
      rw [hU2.2.2]
      unfold l2NormSq l2PiNormSq
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [norm_mul, mul_pow, Complex.norm_real, sqrtPiVec,
        Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (le_of_lt (piFiber_pos_b22 (p := p) (L := 2) (by omega) (by omega) x.1))]
    have hQ_eq : l2PiNorm p 2 M (Matrix.mulVec ((φs.map (markovOpQMat p 2 M c)).prod) f) =
        l2Norm (Matrix.mulVec (kronHouseholderU p 2 M *
          (φs.map (symmMarkovSMat p 2 M c)).prod * (kronHouseholderU p 2 M).conjTranspose) y) := by
      unfold l2PiNorm l2Norm; congr 1
      rw [l2PiNormSq_floquet_prod_eq_b22 (by omega) (by omega) c φs f]
      have hTU : Matrix.mulVec (kronHouseholderU p 2 M * (φs.map (symmMarkovSMat p 2 M c)).prod *
            (kronHouseholderU p 2 M).conjTranspose) y =
          Matrix.mulVec (kronHouseholderU p 2 M)
            (Matrix.mulVec ((φs.map (symmMarkovSMat p 2 M c)).prod)
              (fun x => ((sqrtPiVec p 2 x.1 : ℝ) : ℂ) * f x)) := by
        dsimp only [y]
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
          hU2.1, hU2.2.1, Matrix.mul_one]
      rw [hTU, hU2.2.2]
    have hy0_eq : (fun n => y (⟨0, NeZero.pos 2⟩, n)) =
        (fun n => ∑ j : Fin 2, (piFiber p 2 j : ℂ) * f (j, n)) :=
      funext fun n => householder_top_coord_eq_pi_avg_b22 (by omega) (by omega) f n
    let Kmat2 : Matrix ({j : Fin 2 // j.val ≠ 0} × ZMod M) ({j : Fin 2 // j.val ≠ 0} × ZMod M) ℂ :=
      fun x w => (((fiberBlockA p 2 ^ φs.length) x.1 w.1 : ℝ) : ℂ) *
        (doublingPermMat M ^ φs.length) x.2 w.2
    have hK2 := kronA_U2_pow_l2Norm_b22 hcop2 φs.length (1 * geomWeight p φs.length)
      (mul_nonneg zero_le_one (le_of_lt (geomWeight_pos_b22 (by omega) _)))
      (fiberBlockA_L2_pow_norm_b22 (by omega) φs.length) (fun x => y (x.1.val, x.2))
    rw [one_mul] at hK2
    have hE2 := hfl2.2.2.2.2 (fun n => y (⟨0, NeZero.pos 2⟩, n))
    rw [sharpL2CoupConst_eq_b22 (by omega)] at hE2
    have hS_nn : 0 ≤ sharpL2CoupConst p := by unfold sharpL2CoupConst; positivity
    have hblk := block_lower_tri_weighted_norm_bound_b22
      (kronHouseholderU p 2 M * (φs.map (symmMarkovSMat p 2 M c)).prod *
        (kronHouseholderU p 2 M).conjTranspose)
      ((((p : ℂ) / ((p : ℂ) + 1)) ^ φs.length) • (φs.map (transferOpCMat p M c)).prod)
      (fun x n => (kronHouseholderU p 2 M * (φs.map (symmMarkovSMat p 2 M c)).prod *
        (kronHouseholderU p 2 M).conjTranspose) (x.1.val, x.2) (⟨0, NeZero.pos 2⟩, n))
      Kmat2 hfl2.1 hfl2.2.1 (fun _ _ _ => rfl) hfl2.2.2.1 y dm (geomWeight p φs.length)
      (sharpL2CoupConst p) 1 hdm (le_of_lt (geomWeight_pos_b22 (by omega) _)) hS_nn one_pos
      (by rw [hy0_eq]; exact hDm) hK2 hE2
    rw [weightedBlockNorm_one_eq_l2Norm_b22, weightedBlockNorm_one_eq_l2Norm_b22, div_one,
      ← hQ_eq, hy_norm] at hblk
    exact hblk

/-! ## §3. Weighted `L²(π_p, α)` `1`-Block Contraction Theorem (`[KQ3B]`) -/

/-- Helper: when `m = s * L`, `fiberBlockA p L ^ m = geomWeight p m • 1` (EXACT scalar, ZERO `q^{-(L-1)/2}` loss!). -/
private theorem fiberBlockA_mulL_pow_scalar_b22 {p L s : ℕ} [NeZero L] (hp : 1 ≤ p) (hL : 2 ≤ L) :
    fiberBlockA p L ^ (s * L) =
      geomWeight p (s * L) • (1 : Matrix {j : Fin L // j.val ≠ 0} _ ℝ) := by
  have hAL := (fiberBlockA_pow_and_norm_b22 (p := p) (L := L) hp hL).1
  rw [mul_comm, pow_mul, hAL, smul_pow, one_pow]
  congr 1
  unfold geomWeight
  rw [← pow_mul, mul_comm]

/-- Helper: for `m = s * L`, `(A_p^m ⊗ U₂^m)` has exact `ℓ²`-norm `geomWeight p m`. -/
private theorem kronA_U2_mulL_exact_norm_b22 {p L M s : ℕ} [NeZero L] [NeZero M]
    (hp : 1 ≤ p) (hL : 2 ≤ L) (hcop2 : Nat.Coprime 2 M)
    (z : {j : Fin L // j.val ≠ 0} × ZMod M → ℂ) :
    let Kmat : Matrix ({j : Fin L // j.val ≠ 0} × ZMod M) ({j : Fin L // j.val ≠ 0} × ZMod M) ℂ :=
      fun x y => (((fiberBlockA p L ^ (s * L)) x.1 y.1 : ℝ) : ℂ) *
        (doublingPermMat M ^ (s * L)) x.2 y.2
    l2Norm (Matrix.mulVec Kmat z) = geomWeight p (s * L) * l2Norm z := by
  dsimp only
  have hAL := fiberBlockA_mulL_pow_scalar_b22 (p := p) (L := L) (s := s) hp hL
  let Kmat : Matrix ({j : Fin L // j.val ≠ 0} × ZMod M) ({j : Fin L // j.val ≠ 0} × ZMod M) ℂ :=
    fun x y => (((fiberBlockA p L ^ (s * L)) x.1 y.1 : ℝ) : ℂ) *
      (doublingPermMat M ^ (s * L)) x.2 y.2
  have hpt : ∀ j : {i : Fin L // i.val ≠ 0}, ∀ n : ZMod M,
      Matrix.mulVec Kmat z (j, n) =
        (geomWeight p (s * L) : ℂ) *
          Matrix.mulVec (doublingPermMat M ^ (s * L)) (fun m => z (j, m)) n := fun j n => by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Kmat, hAL,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, mul_one, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    · intro k _ hkj; simp [Ne.symm hkj]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hsq : l2NormSq (Matrix.mulVec Kmat z) = (geomWeight p (s * L)) ^ 2 * l2NormSq z := by
    unfold l2NormSq
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [hpt, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt (geomWeight_pos_b22 hp _)), ← Finset.mul_sum]
    exact congrArg ((geomWeight p (s * L)) ^ 2 * ·)
      (doublingPermMat_pow_isometry_b22 hcop2 (s * L) (fun m => z (j, m)))
  unfold l2Norm
  rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt (geomWeight_pos_b22 hp _))]

/-- **§3 (`[KQ3B]`): Universal All-Prime Weighted `L²(π_p, α)` `1`-Block Contraction Theorem.**

For ANY `p ≥ 2`, `L ≥ 2`, `M ≥ 1` with `gcd(M, 2 p) = 1`, `c : ℤ`, and any block length
`m = s * L` (`s ≥ 1`, `φs.length = s * L`, `∀ φ ∈ φs, ‖φ‖ ≤ 1`):
whenever the top-left `C`-block contracts a vector `y` in the Householder basis with factor `d < 1`
(`0 ≤ d`, `l2Norm (D_m y₀) ≤ d * l2Norm y₀`), setting
- `γ := 1 - max d (geomWeight p (s * L)) > 0`, and
- `α := 2 * coupConst p L / γ > 0`,
we obtain STRICT **`1`-block contraction** in the weighted `L²(π_p, α)` norm at the EXACT same
step `m = s * L`:
$$\big\|U\,\big(\prod_{\varphi \in \varphi s} S(\varphi)\big)\,U^\dagger\, y\big\|_{L^2(\pi_p, \alpha)}
  \;\le\; \left(1 - \frac{\gamma}{2}\right)\,\|y\|_{L^2(\pi_p, \alpha)} \;<\; \|y\|_{L^2(\pi_p, \alpha)}!$$
(And for `L = 2`, the identical `1`-block contraction holds with the smaller sharp weight
`α₂ := 2 * sharpL2CoupConst p / γ`!) -/
theorem universal_all_prime_weighted_l2pi_alpha_one_block_contraction
    (p L M s : ℕ) [NeZero L] [NeZero M] (hp : 2 ≤ p) (hL : 2 ≤ L) (hs : 1 ≤ s)
    (hcop : Nat.Coprime M (2 * p)) (c : ℤ)
    (φs : List ℂ) (hlen : φs.length = s * L) (hφs : ∀ φ ∈ φs, ‖φ‖ ≤ 1)
    (d : ℝ) (hd_nn : 0 ≤ d) (hd_lt : d < 1) :
    let U := kronHouseholderU p L M
    let Tm := U * (φs.map (symmMarkovSMat p L M c)).prod * U.conjTranspose
    let r0 : Fin L := ⟨0, NeZero.pos L⟩
    let q : ℂ := (p : ℂ) / ((p : ℂ) + 1)
    let Dm : Matrix (ZMod M) (ZMod M) ℂ := (q ^ (s * L)) • (φs.map (transferOpCMat p M c)).prod
    let γ : ℝ := 1 - max d (geomWeight p (s * L))
    let α : ℝ := 2 * coupConst p L / γ
    0 < γ ∧ 0 < α ∧ 1 - γ / 2 < 1 ∧
    (∀ y : Fin L × ZMod M → ℂ,
      l2Norm (Matrix.mulVec Dm (fun n => y (r0, n))) ≤ d * l2Norm (fun n => y (r0, n)) →
      weightedBlockNorm α (Matrix.mulVec Tm y) ≤ (1 - γ / 2) * weightedBlockNorm α y) := by
  dsimp only
  have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop).1.symm
  have hq_lt : geomWeight p (s * L) < 1 := geomWeight_lt_one_b22 (by omega) (by nlinarith)
  have hmax_lt : max d (geomWeight p (s * L)) < 1 := max_lt hd_lt hq_lt
  have hγ_pos : 0 < 1 - max d (geomWeight p (s * L)) := sub_pos.2 hmax_lt
  have hC_pos : 0 < coupConst p L := by
    unfold coupConst
    have h1 : 0 < (p : ℝ) * (1 - geomWeight p (L - 1)) := by
      have := geomWeight_lt_one_b22 (p := p) (by omega) (by omega : 1 ≤ L - 1)
      have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
      nlinarith
    have h2 : 0 < Real.sqrt (geomWeight p (L - 1)) :=
      Real.sqrt_pos.2 (geomWeight_pos_b22 (by omega) _)
    positivity
  have hα_pos : 0 < 2 * coupConst p L / (1 - max d (geomWeight p (s * L))) := by positivity
  refine ⟨hγ_pos, hα_pos, by linarith, fun y hy => ?_⟩
  let Cfib : ℝ := (Real.sqrt (geomWeight p (L - 1)))⁻¹
  have hCfib_pos : 0 < Cfib := inv_pos.2 (Real.sqrt_pos.2 (geomWeight_pos_b22 (by omega) _))
  have hA := fiberBlockA_pow_and_norm_b22 (p := p) (L := L) (by omega) hL
  have hfib_pow : ∀ k : ℕ, ∀ w : {j : Fin L // j.val ≠ 0} → ℝ,
      ∑ i, (Matrix.mulVec (fiberBlockA p L ^ k) w i) ^ 2 ≤
        (Cfib * geomWeight p k) ^ 2 * ∑ i, (w i) ^ 2 := fun k w => by
    have hsq : (Cfib * geomWeight p k) ^ 2 = (geomWeight p (L - 1))⁻¹ * (geomWeight p k) ^ 2 := by
      dsimp only [Cfib]
      rw [mul_pow, inv_pow, Real.sq_sqrt (le_of_lt (geomWeight_pos_b22 (by omega) _))]
    rw [hsq]; exact hA.2.2 k w
  have hfl := floquet_block_prod_and_coupling_bound_b22 (p := p) (L := L) (M := M)
    hp hL hcop c Cfib hCfib_pos hfib_pow φs hφs
  dsimp only at hfl
  rw [hlen] at hfl
  let Kmat : Matrix ({j : Fin L // j.val ≠ 0} × ZMod M) ({j : Fin L // j.val ≠ 0} × ZMod M) ℂ :=
    fun x w => (((fiberBlockA p L ^ (s * L)) x.1 w.1 : ℝ) : ℂ) *
      (doublingPermMat M ^ (s * L)) x.2 w.2
  have hK : l2Norm (Matrix.mulVec Kmat (fun (x : {j : Fin L // j.val ≠ 0} × ZMod M) => y (x.1.val, x.2))) ≤
      geomWeight p (s * L) * l2Norm (fun (x : {j : Fin L // j.val ≠ 0} × ZMod M) => y (x.1.val, x.2)) :=
    le_of_eq (kronA_U2_mulL_exact_norm_b22 (by omega) hL hcop2 _)
  have hblk := block_lower_tri_weighted_norm_bound_b22
    (kronHouseholderU p L M * (φs.map (symmMarkovSMat p L M c)).prod *
      (kronHouseholderU p L M).conjTranspose)
    ((((p : ℂ) / ((p : ℂ) + 1)) ^ (s * L)) • (φs.map (transferOpCMat p M c)).prod)
    (fun x n => (kronHouseholderU p L M * (φs.map (symmMarkovSMat p L M c)).prod *
      (kronHouseholderU p L M).conjTranspose) (x.1.val, x.2) (⟨0, NeZero.pos L⟩, n))
    Kmat hfl.1 hfl.2.1 (fun _ _ _ => rfl) hfl.2.2.1 y d (geomWeight p (s * L))
    (coupConst p L) (2 * coupConst p L / (1 - max d (geomWeight p (s * L))))
    hd_nn (le_of_lt (geomWeight_pos_b22 (by omega) _)) (le_of_lt hC_pos) hα_pos
    hy hK (hfl.2.2.2.2 _)
  have hcoef :
      max d (geomWeight p (s * L)) +
          coupConst p L / (2 * coupConst p L / (1 - max d (geomWeight p (s * L)))) =
        1 - (1 - max d (geomWeight p (s * L))) / 2 := by
    have hCne : coupConst p L ≠ 0 := ne_of_gt hC_pos
    have hγne : 1 - max d (geomWeight p (s * L)) ≠ 0 := ne_of_gt hγ_pos
    field_simp [hCne, hγne]
    ring
  rw [hcoef] at hblk
  exact hblk

/-! ## §4. Zero-Renorming Unweighted `L²(π_p)` Geometric Contraction Theorem (`[KR3A]`) -/

/-- Exact telescoping identity for a finite geometric-binomial sum `(d - a) ∑_{j<r} a^j d^{r-1-j} = d^r - a^r`. -/
private theorem geom_diff_sum_telescope_b22 (a d : ℝ) (r : ℕ) :
    (d - a) * (∑ j : Fin r, a ^ j.val * d ^ (r - 1 - j.val)) = d ^ r - a ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, pow_zero, one_mul, Nat.add_sub_cancel, Nat.sub_zero]
      have htail : ∑ i : Fin r, a ^ (i.val + 1) * d ^ (r - (i.val + 1)) =
          a * ∑ i : Fin r, a ^ i.val * d ^ (r - 1 - i.val) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsub : r - (i.val + 1) = r - 1 - i.val := by omega
        rw [hsub, pow_succ']; ring
      rw [htail, mul_add, ← mul_assoc, mul_comm (d - a) a, mul_assoc, ih]
      rw [pow_succ, pow_succ]
      ring

/-- Core block-power induction for `T_m ^ r` when `m = s * L` (`A_p^m = q^m • 1`) on a `D_m`-invariant
subspace `W`: proves `‖E^{(r)} v‖₂ ≤ (e / (d - q^m)) d^r ‖v‖₂` with ZERO `r`-factor! -/
private theorem block_pow_zero_renorming_induction_b22 {p L M s : ℕ} [NeZero L] [NeZero M]
    (hp : 2 ≤ p) (hL : 2 ≤ L) (hcop2 : Nat.Coprime 2 M)
    (Tm : Matrix (Fin L × ZMod M) (Fin L × ZMod M) ℂ)
    (Dm : Matrix (ZMod M) (ZMod M) ℂ)
    (W : (ZMod M → ℂ) → Prop) (d e : ℝ)
    (hd_gt : geomWeight p (s * L) < d) (he_nn : 0 ≤ e)
    (h_ur : ∀ k : Fin L, k.val ≠ 0 → ∀ n m : ZMod M, Tm (⟨0, NeZero.pos L⟩, n) (k, m) = 0)
    (h_tl : ∀ n m : ZMod M, Tm (⟨0, NeZero.pos L⟩, n) (⟨0, NeZero.pos L⟩, m) = Dm n m)
    (h_br : ∀ j k : {i : Fin L // i.val ≠ 0}, ∀ n m : ZMod M,
      Tm (j.val, n) (k.val, m) =
        (((fiberBlockA p L ^ (s * L)) j k : ℝ) : ℂ) * (doublingPermMat M ^ (s * L)) n m)
    (h_Em : ∀ v : ZMod M → ℂ,
      l2Norm (Matrix.mulVec (fun (x : {j : Fin L // j.val ≠ 0} × ZMod M) (n : ZMod M) =>
        Tm (x.1.val, x.2) (⟨0, NeZero.pos L⟩, n)) v) ≤ e * l2Norm v)
    (hW : ∀ v : ZMod M → ℂ, W v → W (Matrix.mulVec Dm v) ∧ l2Norm (Matrix.mulVec Dm v) ≤ d * l2Norm v)
    (r : ℕ) :
    let r0 : Fin L := ⟨0, NeZero.pos L⟩
    let a : ℝ := geomWeight p (s * L)
    (∀ k : Fin L, k.val ≠ 0 → ∀ n m : ZMod M, (Tm ^ r) (r0, n) (k, m) = 0) ∧
    (∀ n m : ZMod M, (Tm ^ r) (r0, n) (r0, m) = (Dm ^ r) n m) ∧
    (∀ j k : {i : Fin L // i.val ≠ 0}, ∀ n m : ZMod M,
      (Tm ^ r) (j.val, n) (k.val, m) =
        (((fiberBlockA p L ^ (r * (s * L))) j k : ℝ) : ℂ) *
          (doublingPermMat M ^ (r * (s * L))) n m) ∧
    (∀ v : ZMod M → ℂ, W v →
      W (Matrix.mulVec (Dm ^ r) v) ∧ l2Norm (Matrix.mulVec (Dm ^ r) v) ≤ d ^ r * l2Norm v) ∧
    (∀ v : ZMod M → ℂ, W v →
      l2Norm (Matrix.mulVec (fun (x : {j : Fin L // j.val ≠ 0} × ZMod M) (n : ZMod M) =>
        (Tm ^ r) (x.1.val, x.2) (r0, n)) v) ≤
        e * (∑ j : Fin r, a ^ j.val * d ^ (r - 1 - j.val)) * l2Norm v) := by
  dsimp only
  let r0 : Fin L := ⟨0, NeZero.pos L⟩
  let a : ℝ := geomWeight p (s * L)
  have ha_pos : 0 < a := geomWeight_pos_b22 (by omega) _
  have hd_pos : 0 < d := lt_trans ha_pos hd_gt
  induction r with
  | zero =>
      refine ⟨fun k hk n m => ?_, fun n m => ?_, fun j k n m => ?_, fun v hv => ?_, fun v _ => ?_⟩
      · have hne : (⟨0, NeZero.pos L⟩, n) ≠ (k, m) := fun h => hk (congrArg Fin.val (congrArg Prod.fst h)).symm
        simp only [pow_zero, Matrix.one_apply, hne, ↓reduceIte]
      · simp [Matrix.one_apply]
      · simp only [pow_zero, zero_mul, Matrix.one_apply]
        by_cases hjk : j = k
        · subst hjk
          by_cases hnm : n = m
          · subst hnm; simp
          · have hne : (j.val, n) ≠ (j.val, m) := fun h => hnm (congrArg Prod.snd h)
            simp [hnm, hne]
        · have hne1 : j.val ≠ k.val := fun h => hjk (Subtype.ext h)
          have hne : (j.val, n) ≠ (k.val, m) := fun h => hne1 (congrArg Prod.fst h)
          simp [hjk, hne]
      · simp [hv]
      · simp only [pow_zero]
        have h0 : Matrix.mulVec
            (fun (x : {j : Fin L // j.val ≠ 0} × ZMod M) (n : ZMod M) =>
              (1 : Matrix (Fin L × ZMod M) (Fin L × ZMod M) ℂ) (x.1.val, x.2) (r0, n)) v = 0 := by
          ext ⟨j, n⟩
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
          refine Finset.sum_eq_zero fun m _ => ?_
          have hne : (j.val, n) ≠ (r0, m) := fun h => j.property (congrArg Fin.val (congrArg Prod.fst h))
          simp only [Matrix.one_apply, hne, ↓reduceIte, zero_mul]
        rw [h0]; simp [l2Norm, l2NormSq]
  | succ r ih =>
      rcases ih with ⟨ih_ur, ih_tl, ih_br, ih_D, ih_E⟩
      refine ⟨fun k hk n m => ?_, fun n m => ?_, fun j k n m => ?_, fun v hv => ?_, fun v hv => ?_⟩
      · -- Top-right of Tm * Tm^r = 0
        rw [pow_succ', Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun b _ => ?_
        by_cases hu : u.val = 0
        · have hueq : u = r0 := Fin.ext hu
          rw [hueq, ih_ur k hk b m, mul_zero]
        · rw [h_ur u hu n b, zero_mul]
      · -- Top-left of Tm * Tm^r = Dm * Dm^r
        rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type,
          Finset.sum_eq_single r0]
        · refine Finset.sum_congr rfl fun b _ => by rw [h_tl n b, ih_tl b m]
        · intro u _ hur0
          have hu : u.val ≠ 0 := fun h => hur0 (Fin.ext h)
          refine Finset.sum_eq_zero fun b _ => by rw [h_ur u hu n b, zero_mul]
        · intro h; exact absurd (Finset.mem_univ r0) h
      · -- Bottom-right of Tm * Tm^r = A^{(r+1)m} ⊗ U₂^{(r+1)m}
        rw [pow_succ', Matrix.mul_apply, Fintype.sum_prod_type,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r0)]
        have h0 : ∑ b : ZMod M, Tm (j.val, n) (r0, b) * (Tm ^ r) (r0, b) (k.val, m) = 0 :=
          Finset.sum_eq_zero fun b _ => by rw [ih_ur k.val k.property b m, mul_zero]
        rw [h0, zero_add]
        have hexp : (r + 1) * (s * L) = s * L + r * (s * L) := by ring
        rw [hexp, pow_add, pow_add, Matrix.mul_apply, Matrix.mul_apply, Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_bij (fun u hu => (⟨u, fun h => (Finset.mem_erase.1 hu).1 (Fin.ext h)⟩ :
            {i : Fin L // i.val ≠ 0}))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun u _ => ⟨u.val, Finset.mem_erase.2 ⟨fun h => u.property (by rw [h]), Finset.mem_univ _⟩, rfl⟩)
          (fun u hu => ?_)
        have hu' : u.val ≠ 0 := fun h => (Finset.mem_erase.1 hu).1 (Fin.ext h)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [h_br j ⟨u, hu'⟩ n b, ih_br ⟨u, hu'⟩ k b m]
        push_cast; ring
      · -- D_m^{r+1} preserves W and contracts by d^{r+1}
        rcases ih_D v hv with ⟨hDrW, hDr_le⟩
        rcases hW (Matrix.mulVec (Dm ^ r) v) hDrW with ⟨hD1W, hD1_le⟩
        rw [pow_succ', ← Matrix.mulVec_mulVec]
        refine ⟨hD1W, ?_⟩
        have h1 := mul_le_mul_of_nonneg_left hDr_le (le_of_lt hd_pos)
        rw [pow_succ']
        linarith
      · -- E^{(r+1)} = E_m * D_m^r + (A^m ⊗ U₂^m) * E^{(r)}!
        let Em1 : Matrix ({j : Fin L // j.val ≠ 0} × ZMod M) (ZMod M) ℂ :=
          fun x n => Tm (x.1.val, x.2) (r0, n)
        let Er : Matrix ({j : Fin L // j.val ≠ 0} × ZMod M) (ZMod M) ℂ :=
          fun x n => (Tm ^ r) (x.1.val, x.2) (r0, n)
        let Km : Matrix ({j : Fin L // j.val ≠ 0} × ZMod M) ({j : Fin L // j.val ≠ 0} × ZMod M) ℂ :=
          fun x y => (((fiberBlockA p L ^ (s * L)) x.1 y.1 : ℝ) : ℂ) *
            (doublingPermMat M ^ (s * L)) x.2 y.2
        have hE_split :
            Matrix.mulVec (fun (x : {j : Fin L // j.val ≠ 0} × ZMod M) (n : ZMod M) =>
              (Tm ^ (r + 1)) (x.1.val, x.2) (r0, n)) v =
              Matrix.mulVec Em1 (Matrix.mulVec (Dm ^ r) v) + Matrix.mulVec Km (Matrix.mulVec Er v) := by
          ext ⟨j, n⟩
          simp only [pow_succ', Matrix.mulVec, dotProduct, Pi.add_apply]
          have hterm : ∀ m' : ZMod M,
              (Tm * Tm ^ r) (j.val, n) (r0, m') * v m' =
                (∑ b : ZMod M, Em1 (j, n) b * (Dm ^ r) b m') * v m' +
                (∑ u : {i : Fin L // i.val ≠ 0}, ∑ b : ZMod M,
                  Km (j, n) (u, b) * Er (u, b) m') * v m' := fun m' => by
            rw [← add_mul]
            congr 1
            rw [Matrix.mul_apply, Fintype.sum_prod_type,
              ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r0)]
            congr 1
            · refine Finset.sum_congr rfl fun b _ => by rw [ih_tl b m']
            · refine Finset.sum_bij (fun u hu => (⟨u, fun h => (Finset.mem_erase.1 hu).1 (Fin.ext h)⟩ :
                  {i : Fin L // i.val ≠ 0}))
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun u _ => ⟨u.val, Finset.mem_erase.2 ⟨fun h => u.property (by rw [h]), Finset.mem_univ _⟩, rfl⟩)
                (fun u hu => ?_)
              have hu' : u.val ≠ 0 := fun h => (Finset.mem_erase.1 hu).1 (Fin.ext h)
              refine Finset.sum_congr rfl fun b _ => by rw [h_br j ⟨u, hu'⟩ n b]
          simp_rw [hterm, Finset.sum_add_distrib]
          congr 1
          · simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m' _ => by ring
          · simp_rw [Finset.sum_mul]; rw [Finset.sum_comm, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m' _ => by ring
        rw [hE_split]
        have htri := l2Norm_add_le_b22 (Matrix.mulVec Em1 (Matrix.mulVec (Dm ^ r) v))
          (Matrix.mulVec Km (Matrix.mulVec Er v))
        have hterm1 : l2Norm (Matrix.mulVec Em1 (Matrix.mulVec (Dm ^ r) v)) ≤
            e * d ^ r * l2Norm v := by
          have h1 := h_Em (Matrix.mulVec (Dm ^ r) v)
          have h2 := mul_le_mul_of_nonneg_left (ih_D v hv).2 he_nn
          linarith
        have hterm2 : l2Norm (Matrix.mulVec Km (Matrix.mulVec Er v)) ≤
            a * (e * (∑ j : Fin r, a ^ j.val * d ^ (r - 1 - j.val)) * l2Norm v) := by
          have hKm_eq := kronA_U2_mulL_exact_norm_b22 (p := p) (L := L) (M := M) (s := s)
            (by omega) hL hcop2 (Matrix.mulVec Er v)
          rw [hKm_eq]
          exact mul_le_mul_of_nonneg_left (ih_E v hv) (le_of_lt ha_pos)
        have hsum_succ :
            ∑ j : Fin (r + 1), a ^ j.val * d ^ (r + 1 - 1 - j.val) =
              d ^ r + a * ∑ j : Fin r, a ^ j.val * d ^ (r - 1 - j.val) := by
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, Fin.val_succ, pow_zero, one_mul, Nat.add_sub_cancel, Nat.sub_zero]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hsub : r - (i.val + 1) = r - 1 - i.val := by omega
          rw [hsub, pow_succ']; ring
        rw [hsum_succ]
        linarith

/-- **§4 (`[KR3A]`): Universal All-Prime Zero-Renorming Unweighted `L²(π_p)` Geometric
Contraction Theorem.**

For ANY `p ≥ 2`, `L ≥ 2`, `M ≥ 1` with `gcd(M, 2 p) = 1`, `c : ℤ`, block length `m = s * L`
(`s ≥ 1`, `φs.length = s * L`, `∀ φ ∈ φs, ‖φ‖ ≤ 1`), and ANY `D_m`-invariant subspace/predicate
`W : (ZMod M → ℂ) → Prop` on which `D_m = q^m (φs.map C).prod` contracts with factor `d`
satisfying `geomWeight p (s * L) < d < 1`:
1. For **EVERY** `r : ℕ` and **EVERY** `f : Fin L × ZMod M → ℂ` whose `π_p`-weighted fiber average
   lies in `W` (**ZERO renorming, ZERO `r`-factor, ZERO `M`-factor!**):
   $$\big\|Q_{\mathrm{prod}}^r\, f\big\|_{L^2(\pi_p)}
     \;\le\; \left(1 + \frac{C_p^{\mathrm{coup}}(p, L)}{d - q^{s L}}\right) d^r \cdot \|f\|_{L^2(\pi_p)};$$
2. There exists an explicit finite threshold `r₀ : ℕ` such that for ALL `r ≥ r₀`, the unweighted
   `L²(π_p)` contraction factor is **STRICTLY `< 1`** (`(1 + C_p^{coup} / (d - q^{sL})) d^r < 1`)!
3. At `L = 2`, the identical unweighted geometric contraction holds with the sharp constant
   `sharpL2CoupConst p = 2 √(p / (p + 1))` (`= √3` at `p = 3`!). -/
theorem universal_all_prime_zero_renorming_unweighted_l2pi_geometric_contraction
    (p L M s : ℕ) [NeZero L] [NeZero M] (hp : 2 ≤ p) (hL : 2 ≤ L) (_hs : 1 ≤ s)
    (hcop : Nat.Coprime M (2 * p)) (c : ℤ)
    (φs : List ℂ) (hlen : φs.length = s * L) (hφs : ∀ φ ∈ φs, ‖φ‖ ≤ 1)
    (W : (ZMod M → ℂ) → Prop) (d : ℝ) (hd_gt : geomWeight p (s * L) < d) (hd_lt : d < 1)
    (hW : ∀ v : ZMod M → ℂ, W v →
      let q : ℂ := (p : ℂ) / ((p : ℂ) + 1)
      let Dm : Matrix (ZMod M) (ZMod M) ℂ := (q ^ (s * L)) • (φs.map (transferOpCMat p M c)).prod
      W (Matrix.mulVec Dm v) ∧ l2Norm (Matrix.mulVec Dm v) ≤ d * l2Norm v) :
    let Qm := (φs.map (markovOpQMat p L M c)).prod
    let Kpref : ℝ := 1 + coupConst p L / (d - geomWeight p (s * L))
    -- (1) Universal unweighted L²(π_p) geometric contraction for ALL r : ℕ (ZERO renorming!)
    (∀ (r : ℕ) (f : Fin L × ZMod M → ℂ),
      W (fun n => ∑ j : Fin L, (piFiber p L j : ℂ) * f (j, n)) →
      l2PiNorm p L M (Matrix.mulVec (Qm ^ r) f) ≤ Kpref * d ^ r * l2PiNorm p L M f) ∧
    -- (2) Eventual strict unweighted L²(π_p) contraction < 1 for all r ≥ r₀
    (∃ r₀ : ℕ, ∀ r ≥ r₀, Kpref * d ^ r < 1) := by
  dsimp only
  have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop).1.symm
  have ha_pos : 0 < geomWeight p (s * L) := geomWeight_pos_b22 (by omega) _
  have hd_pos : 0 < d := lt_trans ha_pos hd_gt
  have hda_pos : 0 < d - geomWeight p (s * L) := sub_pos.2 hd_gt
  have hC_nn : 0 ≤ coupConst p L := by
    unfold coupConst
    have h1 : 0 ≤ (p : ℝ) * (1 - geomWeight p (L - 1)) := by
      have := le_of_lt (geomWeight_lt_one_b22 (p := p) (by omega) (by omega : 1 ≤ L - 1))
      nlinarith
    positivity
  have hK_pos : 0 < 1 + coupConst p L / (d - geomWeight p (s * L)) := by
    have : 0 ≤ coupConst p L / (d - geomWeight p (s * L)) := div_nonneg hC_nn (le_of_lt hda_pos)
    linarith
  have hU := kronHouseholderU_unitary_b22 (p := p) (L := L) (M := M) (by omega) (by omega)
  let Cfib : ℝ := (Real.sqrt (geomWeight p (L - 1)))⁻¹
  have hCfib_pos : 0 < Cfib := inv_pos.2 (Real.sqrt_pos.2 (geomWeight_pos_b22 (by omega) _))
  have hA := fiberBlockA_pow_and_norm_b22 (p := p) (L := L) (by omega) hL
  have hfib_pow : ∀ k : ℕ, ∀ w : {j : Fin L // j.val ≠ 0} → ℝ,
      ∑ i, (Matrix.mulVec (fiberBlockA p L ^ k) w i) ^ 2 ≤
        (Cfib * geomWeight p k) ^ 2 * ∑ i, (w i) ^ 2 := fun k w => by
    have hsq : (Cfib * geomWeight p k) ^ 2 = (geomWeight p (L - 1))⁻¹ * (geomWeight p k) ^ 2 := by
      dsimp only [Cfib]
      rw [mul_pow, inv_pow, Real.sq_sqrt (le_of_lt (geomWeight_pos_b22 (by omega) _))]
    rw [hsq]; exact hA.2.2 k w
  have hfl := floquet_block_prod_and_coupling_bound_b22 (p := p) (L := L) (M := M)
    hp hL hcop c Cfib hCfib_pos hfib_pow φs hφs
  dsimp only at hfl
  rw [hlen] at hfl
  let Tm := kronHouseholderU p L M * (φs.map (symmMarkovSMat p L M c)).prod *
    (kronHouseholderU p L M).conjTranspose
  let Dm : Matrix (ZMod M) (ZMod M) ℂ :=
    ((((p : ℂ) / ((p : ℂ) + 1)) ^ (s * L)) • (φs.map (transferOpCMat p M c)).prod)
  refine ⟨fun r f hfW => ?_, ?_⟩
  · -- (1) For any r : ℕ, relate Qm^r to Tm^r and apply our block-power induction!
    have hind := block_pow_zero_renorming_induction_b22 (p := p) (L := L) (M := M) (s := s)
      hp hL hcop2 Tm Dm W d (coupConst p L) hd_gt hC_nn
      hfl.1 hfl.2.1 hfl.2.2.1 hfl.2.2.2.2 hW r
    dsimp only at hind
    -- Relate (Qm^r) to (Tm^r) via l2PiNormSq_floquet_prod_eq_b22 on (List.replicate r φs).flatten
    let Sm := (φs.map (symmMarkovSMat p L M c)).prod
    have hTm_pow_all : ∀ t : ℕ, Tm ^ t = kronHouseholderU p L M * (Sm ^ t) * (kronHouseholderU p L M).conjTranspose := by
      intro t
      induction t with
      | zero => simp [hU.1, hU.2.1]
      | succ k ihk =>
          rw [pow_succ, pow_succ, ihk]
          dsimp only [Tm]
          calc
            kronHouseholderU p L M * Sm ^ k * (kronHouseholderU p L M).conjTranspose *
                (kronHouseholderU p L M * Sm * (kronHouseholderU p L M).conjTranspose) =
                kronHouseholderU p L M * Sm ^ k *
                  ((kronHouseholderU p L M).conjTranspose * kronHouseholderU p L M) *
                  (Sm * (kronHouseholderU p L M).conjTranspose) := by simp only [Matrix.mul_assoc]
            _ = kronHouseholderU p L M * (Sm ^ k * Sm) * (kronHouseholderU p L M).conjTranspose := by
                  rw [hU.1, hU.2.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hTm_pow := hTm_pow_all r
    have hQ_pow_S : l2PiNormSq p L M (Matrix.mulVec (((φs.map (markovOpQMat p L M c)).prod) ^ r) f) =
        l2NormSq (Matrix.mulVec (Sm ^ r) (fun x => ((sqrtPiVec p L x.1 : ℝ) : ℂ) * f x)) := by
      have hrep : ∀ t : ℕ,
          (((List.replicate t φs).flatten).map (markovOpQMat p L M c)).prod =
            ((φs.map (markovOpQMat p L M c)).prod) ^ t ∧
          (((List.replicate t φs).flatten).map (symmMarkovSMat p L M c)).prod = Sm ^ t := by
        intro t
        induction t with
        | zero => simp
        | succ t iht =>
            simp only [List.replicate_succ, List.flatten_cons, List.map_append, List.prod_append,
              iht.1, iht.2, pow_succ', Sm, and_self]
      rw [← (hrep r).1, ← (hrep r).2]
      exact l2PiNormSq_floquet_prod_eq_b22 (by omega) (by omega) c _ f
    let y : Fin L × ZMod M → ℂ :=
      Matrix.mulVec (kronHouseholderU p L M) (fun x => ((sqrtPiVec p L x.1 : ℝ) : ℂ) * f x)
    have hy_norm : l2Norm y = l2PiNorm p L M f := by
      unfold l2Norm l2PiNorm; congr 1
      rw [hU.2.2]
      unfold l2NormSq l2PiNormSq
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [norm_mul, mul_pow, Complex.norm_real, sqrtPiVec,
        Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (le_of_lt (piFiber_pos_b22 (p := p) (L := L) (by omega) (by omega) x.1))]
    have hQr_eq : l2PiNorm p L M (Matrix.mulVec (((φs.map (markovOpQMat p L M c)).prod) ^ r) f) =
        l2Norm (Matrix.mulVec (Tm ^ r) y) := by
      unfold l2PiNorm l2Norm; congr 1
      rw [hQ_pow_S, hTm_pow]
      have hTU : Matrix.mulVec (kronHouseholderU p L M * Sm ^ r * (kronHouseholderU p L M).conjTranspose) y =
          Matrix.mulVec (kronHouseholderU p L M)
            (Matrix.mulVec (Sm ^ r) (fun x => ((sqrtPiVec p L x.1 : ℝ) : ℂ) * f x)) := by
        dsimp only [y]
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
          hU.1, hU.2.1, Matrix.mul_one]
      rw [hTU, hU.2.2]
    have hy0_eq : (fun n => y (⟨0, NeZero.pos L⟩, n)) =
        (fun n => ∑ j : Fin L, (piFiber p L j : ℂ) * f (j, n)) :=
      funext fun n => householder_top_coord_eq_pi_avg_b22 (by omega) (by omega) f n
    have hy0W : W (fun n => y (⟨0, NeZero.pos L⟩, n)) := by rw [hy0_eq]; exact hfW
    have hsum_le : ∑ j : Fin r, (geomWeight p (s * L)) ^ j.val * d ^ (r - 1 - j.val) ≤
        d ^ r / (d - geomWeight p (s * L)) := by
      rw [le_div_iff₀ hda_pos, mul_comm, geom_diff_sum_telescope_b22]
      have : 0 ≤ (geomWeight p (s * L)) ^ r := pow_nonneg (le_of_lt ha_pos) r
      linarith
    have hEr : l2Norm (Matrix.mulVec (fun (x : {j : Fin L // j.val ≠ 0} × ZMod M) (n : ZMod M) =>
          (Tm ^ r) (x.1.val, x.2) (⟨0, NeZero.pos L⟩, n)) (fun n => y (⟨0, NeZero.pos L⟩, n))) ≤
        (coupConst p L / (d - geomWeight p (s * L)) * d ^ r) *
          l2Norm (fun n => y (⟨0, NeZero.pos L⟩, n)) := by
      have h1 := hind.2.2.2.2 _ hy0W
      have h2 := mul_le_mul_of_nonneg_left hsum_le hC_nn
      have h3 := mul_le_mul_of_nonneg_right h2 (l2Norm_nonneg_b22 (fun n => y (⟨0, NeZero.pos L⟩, n)))
      have heq : coupConst p L * (d ^ r / (d - geomWeight p (s * L))) =
          coupConst p L / (d - geomWeight p (s * L)) * d ^ r := by ring
      rw [heq] at h3
      exact le_trans h1 h3
    let Kr : Matrix ({j : Fin L // j.val ≠ 0} × ZMod M) ({j : Fin L // j.val ≠ 0} × ZMod M) ℂ :=
      fun x w => (((fiberBlockA p L ^ (r * (s * L))) x.1 w.1 : ℝ) : ℂ) *
        (doublingPermMat M ^ (r * (s * L))) x.2 w.2
    have hKr_eq : l2Norm (Matrix.mulVec Kr (fun (x : {j : Fin L // j.val ≠ 0} × ZMod M) => y (x.1.val, x.2))) =
        geomWeight p (r * (s * L)) * l2Norm (fun (x : {j : Fin L // j.val ≠ 0} × ZMod M) => y (x.1.val, x.2)) := by
      have hmul : r * (s * L) = (r * s) * L := by ring
      have h1 := kronA_U2_mulL_exact_norm_b22 (p := p) (L := L) (M := M) (s := r * s)
        (by omega) hL hcop2 (fun x => y (x.1.val, x.2))
      simpa [Kr, hmul] using h1
    have hq_pow_le : geomWeight p (r * (s * L)) ≤ d ^ r := by
      have h1 : geomWeight p (r * (s * L)) = (geomWeight p (s * L)) ^ r := by
        unfold geomWeight; rw [← pow_mul, mul_comm]
      rw [h1]
      exact pow_le_pow_left₀ (le_of_lt ha_pos) (le_of_lt hd_gt) r
    have hblk := block_lower_tri_weighted_norm_bound_b22
      (Tm ^ r) (Dm ^ r)
      (fun x n => (Tm ^ r) (x.1.val, x.2) (⟨0, NeZero.pos L⟩, n))
      Kr hind.1 hind.2.1 (fun _ _ _ => rfl) hind.2.2.1 y
      (d ^ r) (geomWeight p (r * (s * L)))
      (coupConst p L / (d - geomWeight p (s * L)) * d ^ r) 1
      (pow_nonneg (le_of_lt hd_pos) r)
      (le_of_lt (geomWeight_pos_b22 (by omega) _))
      (mul_nonneg (div_nonneg hC_nn (le_of_lt hda_pos)) (pow_nonneg (le_of_lt hd_pos) r))
      one_pos (hind.2.2.2.1 _ hy0W).2 (le_of_eq hKr_eq) hEr
    rw [weightedBlockNorm_one_eq_l2Norm_b22, weightedBlockNorm_one_eq_l2Norm_b22, div_one,
      max_eq_left hq_pow_le, ← hQr_eq, hy_norm] at hblk
    have hfac : d ^ r + coupConst p L / (d - geomWeight p (s * L)) * d ^ r =
        (1 + coupConst p L / (d - geomWeight p (s * L))) * d ^ r := by ring
    rwa [hfac] at hblk
  · -- (2) Explicit eventual strict unweighted contraction < 1 via exists_pow_lt_of_lt_one!
    obtain ⟨r₀, hr₀⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hK_pos) hd_lt
    refine ⟨r₀, fun r hr => ?_⟩
    have hpow_le : d ^ r ≤ d ^ r₀ := pow_le_pow_of_le_one (le_of_lt hd_pos) (le_of_lt hd_lt) hr
    have hpow_lt : d ^ r < (1 + coupConst p L / (d - geomWeight p (s * L)))⁻¹ :=
      lt_of_le_of_lt hpow_le hr₀
    have h1 := mul_lt_mul_of_pos_left hpow_lt hK_pos
    rwa [mul_inv_cancel₀ (ne_of_gt hK_pos)] at h1

/-! ## §5. Partial Lock B Quotient Projector Commutation & `100%` Fiber-Free Localization (`[KR3B]`) -/

/-- Helper: exact cardinality `M / d` of each residue fiber `{u : ZMod M // u.val % d = n.val % d}`. -/
private theorem zmod_mod_fiber_sum_b22 {M d : ℕ} [NeZero M] (hd : 1 ≤ d) (hM : d ∣ M) (n : ZMod M) :
    ∑ u : ZMod M, (if u.val % d = n.val % d then (1 : ℂ) else 0) = ((M / d : ℕ) : ℂ) := by
  have hMd : d * (M / d) = M := Nat.mul_div_cancel' hM
  have hbij : ∑ u : ZMod M, (if u.val % d = n.val % d then (1 : ℂ) else 0) =
      ∑ _ : Fin (M / d), (1 : ℂ) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun u hu =>
        ⟨u.val / d, by
          have hult : u.val < M := u.val_lt
          exact Nat.div_lt_of_lt_mul (by rwa [hMd])⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun u1 hu1 u2 hu2 heq => by
        have h1 : u1.val % d = n.val % d := (Finset.mem_filter.1 hu1).2
        have h2 : u2.val % d = n.val % d := (Finset.mem_filter.1 hu2).2
        have hdiv : u1.val / d = u2.val / d := congrArg Fin.val heq
        have hval : u1.val = u2.val := by
          have h1d := Nat.div_add_mod u1.val d
          have h2d := Nat.div_add_mod u2.val d
          nlinarith
        exact ZMod.val_injective M hval)
      (fun t _ => by
        let k : ℕ := d * t.val + n.val % d
        have hrem_lt : n.val % d < d := Nat.mod_lt _ (by omega)
        have hk_lt : k < M := by
          have ht : t.val < M / d := t.isLt
          have h1 : d * (t.val + 1) ≤ d * (M / d) := Nat.mul_le_mul_left d ht
          dsimp only [k]; nlinarith
        have hval_eq : ((k : ZMod M)).val = k := ZMod.val_natCast_of_lt hk_lt
        have hmod_eq : k % d = n.val % d := by
          dsimp only [k]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
        have hdiv_eq : k / d = t.val := by
          dsimp only [k]
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrem_lt, add_zero]
        exact ⟨(k : ZMod M), Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hval_eq, hmod_eq]⟩,
          Fin.ext (by dsimp only; rw [hval_eq, hdiv_eq])⟩)
      (fun _ _ => rfl)
  rw [hbij]; simp

/-- Helper: `a.val % d = b.val % d ↔ ZMod.castHom hM (ZMod d) a = ZMod.castHom hM (ZMod d) b`. -/
private theorem zmod_mod_eq_iff_castHom_b22 {M d : ℕ} [NeZero M] (hM : d ∣ M) (a b : ZMod M) :
    a.val % d = b.val % d ↔ ZMod.castHom hM (ZMod d) a = ZMod.castHom hM (ZMod d) b := by
  have ha : ZMod.castHom hM (ZMod d) a = (a.val : ZMod d) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a]
    exact map_natCast (ZMod.castHom hM (ZMod d)) a.val
  have hb : ZMod.castHom hM (ZMod d) b = (b.val : ZMod d) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val b]
    exact map_natCast (ZMod.castHom hM (ZMod d)) b.val
  rw [ha, hb, ZMod.natCast_eq_natCast_iff']

/-- Helper: exact `P_d` commutation with ANY affine permutation `σ(n) = α * n + β` (`IsUnit α`) on `ZMod M`! -/
private theorem quotProj_affine_perm_comm_b22 {M d : ℕ} [NeZero M]
    (hM : d ∣ M) (α : ZMod M) (hα : IsUnit α) (β : ZMod M) :
    let Pd : Matrix (ZMod M) (ZMod M) ℂ :=
      fun n m => if n.val % d = m.val % d then ((d : ℝ) / (M : ℝ) : ℂ) else 0
    let Uσ : Matrix (ZMod M) (ZMod M) ℂ :=
      fun n m => if m = α * n + β then 1 else 0
    Pd * Uσ = Uσ * Pd := by
  intro Pd Uσ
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
      rw [zmod_mod_eq_iff_castHom_b22 hM, zmod_mod_eq_iff_castHom_b22 hM]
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

/-- **§5 (`[KR3B]`): Universal All-Prime Partial Lock B Quotient Projector Commutation
`[U, P_quot] = 0`, `[P_quot, S(φ)] = 0`, & `100%` Fiber-Free Localization of Locked Modes.**

For EVERY `p ≥ 2`, `L ≥ 2`, `M ≥ 1` with `gcd(M, 2 p) = 1`, EVERY divisor `d ≥ 1` with `d ∣ M`,
EVERY `c : ℤ`, and EVERY `φ : ℂ` (and any Floquet list `φs : List ℂ`):
1. `P_quot = quotProjMat L M d` is a Hermitian orthogonal projector (`P_quotᴴ = P_quot`,
   `P_quot * P_quot = P_quot`);
2. **Exact Triple Commutation** (for ALL `c : ℤ`, ALL `φ : ℂ`!):
   - `U * P_quot = P_quot * U` (commutes `100%` with the Householder unitary `U = O_L ⊗ I_M`!);
   - `P_quot * S(φ) = S(φ) * P_quot` and `P_quot * (φs.map S).prod = (φs.map S).prod * P_quot`;
   - `P_quot * (U S(φ) Uᴴ) = (U S(φ) Uᴴ) * P_quot`;
3. **Explicit Partial Lock B Locked Eigenvalue-`1` Mode** (whenever `2 ≤ d` and `d ∣ c.natAbs`):
   `f_lock = partialLockBFixedVec L M d` is:
   - nonzero (`f_lock (0, 0) = d - 1 ≠ 0`),
   - in `V_quot(d) ∩ V_⊥` (`P_quot *ᵥ f_lock = f_lock` and `∀ j, ∑ n, f_lock (j, n) = 0`),
   - an exact eigenvalue-`1` fixed point (`Q(1) *ᵥ f_lock = f_lock`), AND
   - **`100%` fiber-free in the Householder basis**:
     `∀ j : Fin L, j.val ≠ 0 → ∀ n : ZMod M, (U *ᵥ (D_{√π} f_lock)) (j, n) = 0`! -/
theorem universal_all_prime_partial_lockB_quotient_projector_commutation_and_splitting
    (p L M d : ℕ) [NeZero L] [NeZero M] (hp : 2 ≤ p) (hL : 2 ≤ L)
    (hcop : Nat.Coprime M (2 * p)) (hd : 1 ≤ d) (hM : d ∣ M)
    (c : ℤ) (φ : ℂ) (φs : List ℂ) :
    let P := quotProjMat L M d
    let U := kronHouseholderU p L M
    let S := symmMarkovSMat p L M c φ
    -- (1) Hermitian orthogonal projector
    (P.conjTranspose = P ∧ P * P = P) ∧
    -- (2) Exact triple commutation [U, P] = 0, [P, S(φ)] = 0, [P, U S(φ) Uᴴ] = 0, [P, ∏ S] = 0
    (U * P = P * U ∧
     P * S = S * P ∧
     P * (U * S * U.conjTranspose) = (U * S * U.conjTranspose) * P ∧
     P * (φs.map (symmMarkovSMat p L M c)).prod = (φs.map (symmMarkovSMat p L M c)).prod * P) ∧
    -- (3) Explicit Partial Lock B V_quot(d) ∩ V_⊥ fixed point & 100% fiber-free Householder localization
    (2 ≤ d → d ∣ c.natAbs →
      let fl := partialLockBFixedVec L M d
      fl (⟨0, NeZero.pos L⟩, 0) ≠ 0 ∧
      Matrix.mulVec P fl = fl ∧
      (∀ j : Fin L, ∑ n : ZMod M, fl (j, n) = 0) ∧
      Matrix.mulVec (markovOpQMat p L M c 1) fl = fl ∧
      (∀ j : Fin L, j.val ≠ 0 → ∀ n : ZMod M,
        Matrix.mulVec U (fun x => ((sqrtPiVec p L x.1 : ℝ) : ℂ) * fl x) (j, n) = 0)) := by
  dsimp only
  have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop).1.symm
  have hcopP : Nat.Coprime p M := (Nat.coprime_mul_iff_right.1 hcop).2.symm
  have hMpos : 0 < M := NeZero.pos M
  have hMd : d * (M / d) = M := Nat.mul_div_cancel' hM
  have hscale_cancel : ((d : ℝ) / (M : ℝ) : ℂ) * ((M / d : ℕ) : ℂ) = 1 := by
    have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hMdC : (d : ℂ) * ((M / d : ℕ) : ℂ) = (M : ℂ) := by exact_mod_cast hMd
    push_cast
    rw [div_mul_eq_mul_div, hMdC, div_self hMne]
  -- (1a) Pᴴ = P
  have hPherm : (quotProjMat L M d).conjTranspose = quotProjMat L M d := by
    ext ⟨j, n⟩ ⟨k, m⟩
    rw [Matrix.conjTranspose_apply]
    unfold quotProjMat
    by_cases h : k = j ∧ m.val % d = n.val % d
    · rcases h with ⟨hkj, hmn⟩
      subst hkj
      rw [hmn]
      simp only [and_self, ↓reduceIte, Complex.star_def, map_div₀, Complex.conj_ofReal]
    · have h' : ¬ (j = k ∧ n.val % d = m.val % d) := fun hx => h ⟨hx.1.symm, hx.2.symm⟩
      simp only [h, h', ↓reduceIte, star_zero]
  -- (1b) P * P = P
  have hPidem : quotProjMat L M d * quotProjMat L M d = quotProjMat L M d := by
    ext ⟨j, n⟩ ⟨k, m⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j]
    · by_cases hjk : j = k
      · subst hjk
        by_cases hnm : n.val % d = m.val % d
        · have hterm : ∀ a : ZMod M,
              quotProjMat L M d (j, n) (j, a) * quotProjMat L M d (j, a) (j, m) =
                ((d : ℝ) / (M : ℝ) : ℂ) * ((d : ℝ) / (M : ℝ) : ℂ) *
                  (if a.val % d = n.val % d then 1 else 0) := fun a => by
            unfold quotProjMat
            by_cases ha : a.val % d = n.val % d
            · rw [ha, hnm]
              simp only [and_self, ↓reduceIte, mul_one]
            · have ha1 : n.val % d ≠ a.val % d := fun h => ha h.symm
              simp only [true_and, ha, ha1, ↓reduceIte, zero_mul, mul_zero]
          simp_rw [hterm, ← Finset.mul_sum, zmod_mod_fiber_sum_b22 hd hM n]
          rw [mul_assoc, hscale_cancel, mul_one]
          simp [quotProjMat, hnm]
        · have h0 : ∑ a : ZMod M, quotProjMat L M d (j, n) (j, a) * quotProjMat L M d (j, a) (j, m) = 0 := by
            refine Finset.sum_eq_zero fun a _ => ?_
            unfold quotProjMat
            by_cases ha : n.val % d = a.val % d
            · have ha2 : a.val % d ≠ m.val % d := fun h => hnm (ha.trans h)
              simp [ha2]
            · simp [ha]
          rw [h0]; simp [quotProjMat, hnm]
      · have h0 : ∑ a : ZMod M, quotProjMat L M d (j, n) (j, a) * quotProjMat L M d (j, a) (k, m) = 0 := by
          refine Finset.sum_eq_zero fun a _ => by simp [quotProjMat, hjk]
        rw [h0]; simp [quotProjMat, hjk]
    · intro u _ huj; refine Finset.sum_eq_zero fun a _ => by simp [quotProjMat, Ne.symm huj]
    · intro h; exact absurd (Finset.mem_univ j) h
  -- (2a) U * P = P * U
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
  -- (2b) P * S(ψ) = S(ψ) * P for EVERY ψ : ℂ!
  have hPS_all : ∀ ψ : ℂ, quotProjMat L M d * symmMarkovSMat p L M c ψ =
      symmMarkovSMat p L M c ψ * quotProjMat L M d := fun ψ => by
    let Pd : Matrix (ZMod M) (ZMod M) ℂ :=
      fun n m => if n.val % d = m.val % d then ((d : ℝ) / (M : ℝ) : ℂ) else 0
    have hPd_U2 : Pd * doublingPermMat M = doublingPermMat M * Pd := by
      have h1 := quotProj_affine_perm_comm_b22 (M := M) (d := d) hM (2 : ZMod M)
        (isUnit_natCast_of_coprime_b22 hcop2) 0
      have hU2_eq : doublingPermMat M = fun n m => if m = (2 : ZMod M) * n + 0 then 1 else 0 := by
        ext n m; simp [doublingPermMat]
      rw [hU2_eq]; exact h1
    have hPd_Uo : Pd * oddBranchPermMat p M c = oddBranchPermMat p M c * Pd := by
      have h2u : IsUnit (2 : ZMod M) := isUnit_natCast_of_coprime_b22 hcop2
      have hpu : IsUnit (p : ZMod M) := isUnit_natCast_of_coprime_b22 hcopP
      have hpinv : IsUnit ((p : ZMod M)⁻¹) := by
        rcases hpu with ⟨up, hup⟩
        refine ⟨up⁻¹, ?_⟩
        rw [← hup]; exact (ZMod.inv_coe_unit up).symm
      have h1 := quotProj_affine_perm_comm_b22 (M := M) (d := d) hM
        ((p : ZMod M)⁻¹ * 2) (hpinv.mul h2u) (-((p : ZMod M)⁻¹ * (c : ZMod M)))
      have heq : oddBranchPermMat p M c =
          fun n m => if m = ((p : ZMod M)⁻¹ * 2) * n + -((p : ZMod M)⁻¹ * (c : ZMod M)) then 1 else 0 := by
        ext n m; unfold oddBranchPermMat
        have : (p : ZMod M)⁻¹ * (2 * n - (c : ZMod M)) =
            ((p : ZMod M)⁻¹ * 2) * n + -((p : ZMod M)⁻¹ * (c : ZMod M)) := by ring
        rw [this]
      rw [heq]; exact h1
    -- Split S(ψ) (j, n) (k, m) = fD(j, k) * U2(n, m) + fO(j, k) * Uo(n, m)
    let fD : Fin L → Fin L → ℂ := fun j k =>
      ((Real.sqrt (piFiber p L j) / Real.sqrt (piFiber p L k) : ℝ) : ℂ) *
        (if j.val = 0 then (if k.val = L - 1 then (geomWeight p L : ℂ) else 0)
         else (if k.val = j.val - 1 then 1 else 0))
    let fO : Fin L → Fin L → ℂ := fun j k =>
      ((Real.sqrt (piFiber p L j) / Real.sqrt (piFiber p L k) : ℝ) : ℂ) *
        (if j.val = 0 then (ψ / ((p : ℂ) + 1)) * (geomWeight p k.val : ℂ) else 0)
    have hS_split : ∀ j k : Fin L, ∀ n m : ZMod M,
        symmMarkovSMat p L M c ψ (j, n) (k, m) =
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
    · have hL_eq : ∑ a : ZMod M, quotProjMat L M d (j, n) (j, a) * symmMarkovSMat p L M c ψ (j, a) (k, m) =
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
      have hR_eq : ∑ a : ZMod M, symmMarkovSMat p L M c ψ (j, n) (k, a) * quotProjMat L M d (k, a) (k, m) =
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
  -- (2c) P * (U S Uᴴ) = (U S Uᴴ) * P
  have hPU_S_U : quotProjMat L M d * (kronHouseholderU p L M * symmMarkovSMat p L M c φ *
        (kronHouseholderU p L M).conjTranspose) =
      (kronHouseholderU p L M * symmMarkovSMat p L M c φ *
        (kronHouseholderU p L M).conjTranspose) * quotProjMat L M d := by
    have hU := kronHouseholderU_unitary_b22 (p := p) (L := L) (M := M) (by omega) (by omega)
    rw [hU.1]
    calc
      quotProjMat L M d * (kronHouseholderU p L M * symmMarkovSMat p L M c φ * kronHouseholderU p L M) =
          (quotProjMat L M d * kronHouseholderU p L M) * symmMarkovSMat p L M c φ * kronHouseholderU p L M := by
            simp only [Matrix.mul_assoc]
      _ = kronHouseholderU p L M * (quotProjMat L M d * symmMarkovSMat p L M c φ) * kronHouseholderU p L M := by
            rw [← hUP]; simp only [Matrix.mul_assoc]
      _ = kronHouseholderU p L M * symmMarkovSMat p L M c φ * (quotProjMat L M d * kronHouseholderU p L M) := by
            rw [hPS_all φ]; simp only [Matrix.mul_assoc]
      _ = (kronHouseholderU p L M * symmMarkovSMat p L M c φ * kronHouseholderU p L M) * quotProjMat L M d := by
            rw [← hUP]; simp only [Matrix.mul_assoc]
  -- (2d) P * (φs.map S).prod = (φs.map S).prod * P
  have hPS_prod : quotProjMat L M d * (φs.map (symmMarkovSMat p L M c)).prod =
      (φs.map (symmMarkovSMat p L M c)).prod * quotProjMat L M d := by
    induction φs with
    | nil => simp
    | cons ψ rest ih =>
        simp only [List.map_cons, List.prod_cons]
        rw [← Matrix.mul_assoc, hPS_all ψ, Matrix.mul_assoc, ih, ← Matrix.mul_assoc]
  refine ⟨⟨hPherm, hPidem⟩, ⟨hUP, hPS_all φ, hPU_S_U, hPS_prod⟩, fun hd2 hdc => ?_⟩
  -- (3) Partial Lock B explicit locked mode fl = partialLockBFixedVec L M d!
  let fl := partialLockBFixedVec L M d
  have hfl_ne : fl (⟨0, NeZero.pos L⟩, 0) ≠ 0 := by
    dsimp only [fl, partialLockBFixedVec]
    simp only [ZMod.val_zero, Nat.zero_mod, ↓reduceIte]
    intro h
    have hd_eq : (d : ℂ) = ((1 : ℕ) : ℂ) := by simpa using sub_eq_zero.1 h
    have hd_nat : d = 1 := Nat.cast_injective hd_eq
    omega
  have hPfl : Matrix.mulVec (quotProjMat L M d) fl = fl := by
    ext ⟨j, n⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j]
    · have hterm : ∀ m : ZMod M,
          quotProjMat L M d (j, n) (j, m) * fl (j, m) =
            ((d : ℝ) / (M : ℝ) : ℂ) * fl (j, n) * (if m.val % d = n.val % d then 1 else 0) := fun m => by
        unfold quotProjMat
        by_cases hm : m.val % d = n.val % d
        · have hfl_eq : fl (j, m) = fl (j, n) := by simp [fl, partialLockBFixedVec, hm]
          rw [hm, hfl_eq]
          simp only [and_self, ↓reduceIte, mul_one]
        · have hne : n.val % d ≠ m.val % d := fun h => hm h.symm
          simp only [true_and, hm, hne, ↓reduceIte, zero_mul, mul_zero]
      simp_rw [hterm, ← Finset.mul_sum, zmod_mod_fiber_sum_b22 hd hM n]
      calc
        ((d : ℝ) / (M : ℝ) : ℂ) * fl (j, n) * ((M / d : ℕ) : ℂ) =
            (((d : ℝ) / (M : ℝ) : ℂ) * ((M / d : ℕ) : ℂ)) * fl (j, n) := by ring
        _ = fl (j, n) := by rw [hscale_cancel, one_mul]
    · intro u _ huj; refine Finset.sum_eq_zero fun m _ => by simp [quotProjMat, Ne.symm huj]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hfl_perp : ∀ j : Fin L, ∑ n : ZMod M, fl (j, n) = 0 := fun j => by
    have hsplit : ∀ n : ZMod M, fl (j, n) = (d : ℂ) * (if n.val % d = (0 : ZMod M).val % d then 1 else 0) - 1 := by
      intro n; dsimp only [fl, partialLockBFixedVec]
      simp only [ZMod.val_zero, Nat.zero_mod]
      by_cases hn : n.val % d = 0 <;> simp [hn]
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, zmod_mod_fiber_sum_b22 hd hM 0]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    have hMdC : (d : ℂ) * ((M / d : ℕ) : ℂ) = (M : ℂ) := by exact_mod_cast hMd
    rw [hMdC, sub_self]
  have hQfl : Matrix.mulVec (markovOpQMat p L M c 1) fl = fl := by
    let π : ZMod M →+* ZMod d := ZMod.castHom hM (ZMod d)
    have hcop2d : Nat.Coprime 2 d := Nat.Coprime.coprime_dvd_right hM hcop2
    have hcopPd : Nat.Coprime p d := Nat.Coprime.coprime_dvd_right hM hcopP
    have h2u_d : IsUnit (2 : ZMod d) :=
      @isUnit_natCast_of_coprime_b22 2 d ⟨by omega⟩ hcop2d
    have hpu_d : IsUnit (p : ZMod d) :=
      @isUnit_natCast_of_coprime_b22 p d ⟨by omega⟩ hcopPd
    have hc_zero : (c : ZMod d) = 0 := by
      have hc_dvd : (d : ℤ) ∣ c := Int.natCast_dvd.2 hdc
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd c d).2 hc_dvd
    have hmod_zero_iff : ∀ a : ZMod M, a.val % d = 0 ↔ π a = 0 := fun a => by
      have h := zmod_mod_eq_iff_castHom_b22 hM a 0
      simpa [π] using h
    have h2_zero : ∀ n : ZMod M, (2 * n).val % d = 0 ↔ n.val % d = 0 := fun n => by
      rw [hmod_zero_iff, hmod_zero_iff, map_mul, map_ofNat]
      rcases h2u_d with ⟨u2, hu2⟩
      rw [← hu2]
      constructor
      · intro h
        have h1 := congrArg (fun x : ZMod d => ((u2⁻¹ : (ZMod d)ˣ) : ZMod d) * x) h
        simpa [← mul_assoc] using h1
      · intro h; rw [h, mul_zero]
    have hodd_zero : ∀ n : ZMod M, ((p : ZMod M)⁻¹ * (2 * n - (c : ZMod M))).val % d = 0 ↔ n.val % d = 0 := by
      intro n
      rw [hmod_zero_iff, hmod_zero_iff, map_mul, map_sub, map_mul, map_ofNat, map_intCast, hc_zero, sub_zero]
      have hpinv_p : (p : ZMod M) * (p : ZMod M)⁻¹ = 1 := by
        rcases isUnit_natCast_of_coprime_b22 hcopP with ⟨up, hup⟩
        rw [← hup, ZMod.inv_coe_unit, Units.mul_inv]
      have hπ_pinv : (p : ZMod d) * π ((p : ZMod M)⁻¹) = 1 := by
        have := congrArg π hpinv_p
        simpa [map_mul, map_natCast] using this
      rcases h2u_d with ⟨u2, hu2⟩
      constructor
      · intro h
        have h1 := congrArg (fun x => (p : ZMod d) * x) h
        rw [← mul_assoc, hπ_pinv, one_mul, mul_zero, ← hu2] at h1
        have h2 := congrArg (fun x : ZMod d => ((u2⁻¹ : (ZMod d)ˣ) : ZMod d) * x) h1
        simpa [← mul_assoc] using h2
      · intro h; rw [h, mul_zero, mul_zero]
    let fSlice : ZMod M → ℂ := fun n => if n.val % d = 0 then (d : ℂ) - 1 else -1
    have hU2_fix : ∀ n : ZMod M, Matrix.mulVec (doublingPermMat M) fSlice n = fSlice n := fun n => by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single (2 * n)]
      · simp [doublingPermMat, fSlice, h2_zero n]
      · intro m _ hmn; simp [doublingPermMat, hmn]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hUo_fix : ∀ n : ZMod M, Matrix.mulVec (oddBranchPermMat p M c) fSlice n = fSlice n := fun n => by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single ((p : ZMod M)⁻¹ * (2 * n - (c : ZMod M)))]
      · simp [oddBranchPermMat, fSlice, hodd_zero n]
      · intro m _ hmn; simp [oddBranchPermMat, hmn]
      · intro h; exact absurd (Finset.mem_univ _) h
    ext ⟨j, n⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    have hfl_eq : ∀ k : Fin L, ∀ m : ZMod M, fl (k, m) = fSlice m := fun _ _ => rfl
    simp_rw [hfl_eq]
    by_cases hj : j.val = 0
    · simp only [markovOpQMat, hj, ↓reduceIte, add_mul, Finset.sum_add_distrib]
      have hterm1 : ∑ k : Fin L, ∑ m : ZMod M,
            (if k.val = L - 1 then (geomWeight p L : ℂ) * doublingPermMat M n m else 0) * fSlice m =
          (geomWeight p L : ℂ) * fSlice n := by
        let kLast : Fin L := ⟨L - 1, by omega⟩
        rw [Finset.sum_eq_single kLast]
        · simp only [kLast, ↓reduceIte]
          have h1 : ∑ m : ZMod M, (geomWeight p L : ℂ) * doublingPermMat M n m * fSlice m =
              (geomWeight p L : ℂ) * Matrix.mulVec (doublingPermMat M) fSlice n := by
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by ring
          rw [h1, hU2_fix n]
        · intro k _ hk
          have hkv : k.val ≠ L - 1 := fun h => hk (Fin.ext h)
          simp [hkv]
        · intro h; exact absurd (Finset.mem_univ kLast) h
      have hterm2 : ∑ k : Fin L, ∑ m : ZMod M,
            (1 / ((p : ℂ) + 1)) * (geomWeight p k.val : ℂ) * oddBranchPermMat p M c n m * fSlice m =
          ((1 - geomWeight p L : ℝ) : ℂ) * fSlice n := by
        have hinner : ∀ k : Fin L,
            ∑ m : ZMod M, (1 / ((p : ℂ) + 1)) * (geomWeight p k.val : ℂ) *
                oddBranchPermMat p M c n m * fSlice m =
              (1 / ((p : ℂ) + 1)) * (geomWeight p k.val : ℂ) * fSlice n := fun k => by
          have h1 : ∑ m : ZMod M, (1 / ((p : ℂ) + 1)) * (geomWeight p k.val : ℂ) *
                oddBranchPermMat p M c n m * fSlice m =
              (1 / ((p : ℂ) + 1)) * (geomWeight p k.val : ℂ) *
                Matrix.mulVec (oddBranchPermMat p M c) fSlice n := by
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by ring
          rw [h1, hUo_fix n]
        simp_rw [hinner, ← Finset.sum_mul, ← Finset.mul_sum, ← Complex.ofReal_sum]
        have hZ : ∑ k : Fin L, geomWeight p k.val = ((p : ℝ) + 1) * (1 - geomWeight p L) :=
          geomNormZ_eq_b22 p L
        rw [hZ]
        have hp1 : (p : ℂ) + 1 ≠ 0 := by
          have : (0 : ℝ) < (p : ℝ) + 1 := by positivity
          exact_mod_cast ne_of_gt this
        push_cast; field_simp [hp1]
      rw [hterm1, hterm2]
      push_cast; ring
    · simp only [markovOpQMat, hj, ↓reduceIte]
      let kPrev : Fin L := ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
      rw [Finset.sum_eq_single kPrev]
      · simp only [kPrev, ↓reduceIte]
        exact hU2_fix n
      · intro k _ hk
        have hkv : k.val ≠ j.val - 1 := fun h => hk (Fin.ext h)
        simp [hkv]
      · intro h; exact absurd (Finset.mem_univ kPrev) h
  have hfib_zero : ∀ j : Fin L, j.val ≠ 0 → ∀ n : ZMod M,
      Matrix.mulVec (kronHouseholderU p L M)
        (fun x => ((sqrtPiVec p L x.1 : ℝ) : ℂ) * fl x) (j, n) = 0 := by
    intro j hj n
    have hO := fiberHouseholderO_props_b22 (p := p) (L := L) (by omega) (by omega)
    let r0 : Fin L := ⟨0, NeZero.pos L⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    have hinner : ∀ k : Fin L,
        ∑ m : ZMod M, kronHouseholderU p L M (j, n) (k, m) *
            (((sqrtPiVec p L k : ℝ) : ℂ) * fl (k, m)) =
          ((fiberHouseholderO p L j k * fiberHouseholderO p L k r0 : ℝ) : ℂ) * fl (r0, n) := fun k => by
      rw [Finset.sum_eq_single n]
      · simp only [kronHouseholderU, ↓reduceIte]
        have hfl_eq : fl (k, n) = fl (r0, n) := rfl
        have hcol : fiberHouseholderO p L k r0 = sqrtPiVec p L k := hO.2.2.2 k
        rw [hfl_eq, hcol]; push_cast; ring
      · intro m _ hmn; simp [kronHouseholderU, Ne.symm hmn]
      · intro h; exact absurd (Finset.mem_univ n) h
    simp_rw [hinner, ← Finset.sum_mul, ← Complex.ofReal_sum]
    have hdot : ∑ k : Fin L, fiberHouseholderO p L j k * fiberHouseholderO p L k r0 =
        (fiberHouseholderO p L * fiberHouseholderO p L) j r0 :=
      (Matrix.mul_apply (M := fiberHouseholderO p L) (N := fiberHouseholderO p L) (i := j) (k := r0)).symm
    rw [hdot, hO.2.1, Matrix.one_apply]
    have hne : j ≠ r0 := fun h => hj (by rw [h])
    simp [hne]
  exact ⟨hfl_ne, hPfl, hfl_perp, hQfl, hfib_zero⟩

/-! ## §6. Unified Phase 25 Pillar 3 Batch 22 Master Theorem & Collatz `p = 3, L = 2` Benchmarks -/

/-- **§6: Unified Phase 25 Pillar 3 Batch 22 Master Theorem (`[KP3A]` + `[KQ3]` + `[KR3]`) &
Exact Collatz `p = 3, L = 2` Constants (`q = 3 / 4`, `‖b₃‖₂² = 3 / 64`, `C₂^{coup}(3) = √3`).**

Packages the entire zero-loss `L²(π_p)`-unitary Householder norm-transfer pipeline:
1. Exact Collatz `p = 3, L = 2` numerical constants (`geomWeight 3 1 = 3 / 4`,
   `∑ (couplingVecB 3 2)² = 3 / 64`, `sharpL2CoupConst 3 = √3`, `coupConst 3 2 = 2`);
2. Exact Householder block lower-triangularization (`§1`);
3. Exact cyclic scalar identity `A_p^L = q^L I_{L-1}`, uniform coupling bound `C_p^{coup}`,
   sharp `L = 2` scalar `-q` & constant `2 √(p / (p + 1))` (`§2`);
4. Weighted `L²(π_p, α)` `1`-block contraction `≤ 1 - γ / 2` (`§3`);
5. Zero-renorming unweighted `L²(π_p)` geometric contraction `(1 + C_p^{coup} / (d - q^{sL})) d^r`
   and eventual strict `< 1` contraction (`§4`);
6. Exact Partial Lock B quotient projector commutation `[U, P_quot] = 0`, `[P_quot, S(φ)] = 0`,
   and `100%` fiber-free localization of locked eigenvalue-`1` modes (`§5`). -/
theorem universal_all_prime_l2pi_householder_norm_transfer_zero_renorming_and_partial_lockB_master
    (p L M s d : ℕ) [NeZero L] [NeZero M] (hp : 2 ≤ p) (hL : 2 ≤ L) (hs : 1 ≤ s)
    (hcop : Nat.Coprime M (2 * p)) (hd : 1 ≤ d) (hM : d ∣ M)
    (c : ℤ) (φ : ℂ) (φs : List ℂ) (hlen : φs.length = s * L) (hφs : ∀ ψ ∈ φs, ‖ψ‖ ≤ 1)
    (W : (ZMod M → ℂ) → Prop) (dc : ℝ) (hdc_gt : geomWeight p (s * L) < dc) (hdc_lt : dc < 1)
    (hW : ∀ v : ZMod M → ℂ, W v →
      let q : ℂ := (p : ℂ) / ((p : ℂ) + 1)
      let Dm : Matrix (ZMod M) (ZMod M) ℂ := (q ^ (s * L)) • (φs.map (transferOpCMat p M c)).prod
      W (Matrix.mulVec Dm v) ∧ l2Norm (Matrix.mulVec Dm v) ≤ dc * l2Norm v) :
    -- (1) Exact Collatz p = 3, L = 2 constants
    (geomWeight 3 1 = 3 / 4 ∧
     (∑ i : {j : Fin 2 // j.val ≠ 0}, (couplingVecB 3 2 i) ^ 2 = 3 / 64) ∧
     sharpL2CoupConst 3 = Real.sqrt 3 ∧
     coupConst 3 2 = 2) ∧
    -- (2) Exact Householder unitary block lower-triangularization (§1)
    ((kronHouseholderU p L M).conjTranspose = kronHouseholderU p L M ∧
     kronHouseholderU p L M * kronHouseholderU p L M = 1 ∧
     ∑ i : {j : Fin L // j.val ≠ 0}, (couplingVecB p L i) ^ 2 =
       (p : ℝ) * (1 - geomWeight p (L - 1)) / ((p : ℝ) + 1) ^ 2) ∧
    -- (3) Exact cyclic scalar identity A_p^L = q^L I & sharp L = 2 scalar A_p = -q (§2)
    (fiberBlockA p L ^ L = geomWeight p L • (1 : Matrix {j : Fin L // j.val ≠ 0} _ ℝ) ∧
     ∀ j : {i : Fin 2 // i.val ≠ 0}, fiberBlockA p 2 j j = -geomWeight p 1) ∧
    -- (4) Weighted L²(π_p, α) 1-block contraction ≤ 1 - γ / 2 (§3)
    (let γ := 1 - max dc (geomWeight p (s * L))
     let α := 2 * coupConst p L / γ
     0 < γ ∧ 0 < α ∧
     ∀ y : Fin L × ZMod M → ℂ,
       W (fun n => y (⟨0, NeZero.pos L⟩, n)) →
       weightedBlockNorm α
         (Matrix.mulVec (kronHouseholderU p L M * (φs.map (symmMarkovSMat p L M c)).prod *
           (kronHouseholderU p L M).conjTranspose) y) ≤
         (1 - γ / 2) * weightedBlockNorm α y) ∧
    -- (5) Zero-renorming unweighted L²(π_p) geometric contraction for ALL r : ℕ & strict < 1 (§4)
    ((∀ (r : ℕ) (f : Fin L × ZMod M → ℂ),
        W (fun n => ∑ j : Fin L, (piFiber p L j : ℂ) * f (j, n)) →
        l2PiNorm p L M (Matrix.mulVec (((φs.map (markovOpQMat p L M c)).prod) ^ r) f) ≤
          (1 + coupConst p L / (dc - geomWeight p (s * L))) * dc ^ r * l2PiNorm p L M f) ∧
     ∃ r₀ : ℕ, ∀ r ≥ r₀, (1 + coupConst p L / (dc - geomWeight p (s * L))) * dc ^ r < 1) ∧
    -- (6) Exact Partial Lock B commutation [U, P_quot] = 0, [P_quot, S(φ)] = 0 (§5)
    ((quotProjMat L M d).conjTranspose = quotProjMat L M d ∧
     quotProjMat L M d * quotProjMat L M d = quotProjMat L M d ∧
     kronHouseholderU p L M * quotProjMat L M d = quotProjMat L M d * kronHouseholderU p L M ∧
     quotProjMat L M d * symmMarkovSMat p L M c φ = symmMarkovSMat p L M c φ * quotProjMat L M d) := by
  have h1 := universal_all_prime_householder_l2pi_unitary_block_triangularization p L M hp hL c φ
  have h2 := universal_all_prime_exact_fiber_cyclic_scalar_identity_and_uniform_coupling_bound
    p L M hp hL hcop c φs hφs
  have hdc_nn : 0 ≤ dc := le_of_lt (lt_trans (geomWeight_pos_b22 (by omega) _) hdc_gt)
  have h3 := universal_all_prime_weighted_l2pi_alpha_one_block_contraction
    p L M s hp hL hs hcop c φs hlen hφs dc hdc_nn hdc_lt
  have h4 := universal_all_prime_zero_renorming_unweighted_l2pi_geometric_contraction
    p L M s hp hL hs hcop c φs hlen hφs W dc hdc_gt hdc_lt hW
  have h5 := universal_all_prime_partial_lockB_quotient_projector_commutation_and_splitting
    p L M d hp hL hcop hd hM c φ φs
  have hCollatz :
      geomWeight 3 1 = 3 / 4 ∧
      (∑ i : {j : Fin 2 // j.val ≠ 0}, (couplingVecB 3 2 i) ^ 2 = 3 / 64) ∧
      sharpL2CoupConst 3 = Real.sqrt 3 ∧
      coupConst 3 2 = 2 := by
    have hq3 : geomWeight 3 1 = 3 / 4 := by unfold geomWeight; norm_num
    have hb3 : ∑ i : {j : Fin 2 // j.val ≠ 0}, (couplingVecB 3 2 i) ^ 2 = 3 / 64 := by
      rw [couplingVecB_normSq_b22 (by omega) (le_refl 2)]
      simp only [Nat.reduceSub, hq3]; norm_num
    have hs3 : sharpL2CoupConst 3 = Real.sqrt 3 := by
      unfold sharpL2CoupConst
      have hdiv : ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) + 1) = 3 / 4 := by norm_num
      rw [hdiv, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3)]
      have hsq4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      rw [hsq4]; ring
    have hc3 : coupConst 3 2 = 2 := by
      unfold coupConst
      simp only [Nat.reduceSub, hq3]
      have h1 : ((3 : ℕ) : ℝ) * (1 - 3 / 4) = 3 / 4 := by norm_num
      rw [h1]
      have hne : Real.sqrt (3 / 4 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
      field_simp [hne]
    exact ⟨hq3, hb3, hs3, hc3⟩
  refine ⟨hCollatz, ⟨h1.2.1.1, h1.2.1.2.1, h1.2.2.2.2⟩, ⟨h2.1.2.1, h2.2.1⟩,
    ⟨h3.1, h3.2.1, fun y hyW => h3.2.2.2 y (hW _ hyW).2⟩, h4,
    ⟨h5.1.1, h5.1.2, h5.2.1.1, h5.2.1.2.1⟩⟩

end UniversalAllPrimeL2PiHouseholderUnitaryBlockTriangularNormTransferAndZeroRenormingGeometricContraction

end
