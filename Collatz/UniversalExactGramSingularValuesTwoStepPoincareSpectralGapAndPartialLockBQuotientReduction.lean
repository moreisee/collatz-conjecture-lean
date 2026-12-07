module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Universal Exact Gram Singular Values, Closed-Form `2`-Step Quantitative Poincaré Spectral Gaps (`1D` / `2D` / `3D`), and Partially-Locked Mechanism B Quotient Reduction

Phase 25 Pillar 3 Batch 18 (`[JX3A]` + `[JY3]` + `[JZ3]` + `[KA3]` + `[KB3B]`):
100% standalone pure-Mathlib structural and quantitative spectral theory for the twisted `px + c`
(`p ≥ 2`, arbitrary composite `M`, arbitrary `L' ≥ 1`, arbitrary `c : ℤ`) adelic scalar transfer operator
$$
  (C_{p, M, c}(\phi)\, f)(n) \;=\; f(2 n) + \frac{\phi}{p}\, f\!\left(p^{-1}(2 n - c)\right),
  \qquad T_{p, M, c}(\phi) \;:=\; \frac{p}{p + 1}\, C_{p, M, c}(\phi)
$$
using **ZERO** Perron–Frobenius, **ZERO** Doeblin minorization, **ZERO** compactness, and **ZERO**
subgroup-closure induction — driven entirely by a `3`-line convex Parallelogram energy-defect identity,
the `2`-step commutator `(\sigma^{-1} \circ \sigma_2)(n) = n - c`, and discrete Fourier Poincaré bounds!

## Main Public Theorems
- **§1 (`[JX3A]`) `universal_exact_gram_identity_and_one_step_prime_power_spectral_gap`**:
  1. Exact `3`-line Gram identity `⟨C(φ) f, C(φ) g⟩ = (1 + 1/p²)⟨f, g⟩ + (φ/p)⟨f, U_σ g⟩ + (φ̄/p)⟨f, U_{σ⁻¹} g⟩`
     and exact `1`-step energy defect `‖T_φ f‖₂² = ‖f‖₂² - (p/(p+1)²) ‖f - φ U_σ f‖₂²`;
  2. Explicit **`1`-step** quantitative spectral gap `< 1` for **EVERY** unlocked prime power `M = q^k`
     (`gcd(q, 2 p (p - 1)) = 1`, `gcd(ξ, q) = 1`):
     `‖C_{p, q^k}(e^{2π i ξ / q^k}) f‖₂ ≤ √(1 + 1/p² + (2/p) cos(2π / (q^k · ord_q(p)))) ‖f‖₂ < ((p+1)/p) ‖f‖₂`;
  3. Exact sharpness witness at Mechanism A lock `q ∣ gcd(M, p - 1)`.
- **§2 (`[JY3]` + `[JZ3]`) `universal_two_step_commutator_and_explicit_closed_form_1d_2d_poincare_gap`**:
  1. Pointwise commutator `σ(n - c) = σ₂(n)` and `(σ⁻¹ ∘ σ₂)(n) = n - c`;
  2. **Explicit `1D_n` `2`-step Poincaré spectral gap** (for **ALL** `gcd(M, 2p) = 1, gcd(c, M) = 1`,
     **EVEN at Mechanism A locked `q ∣ (p - 1)`!**):
     `‖T_1² f‖₂ ≤ √(1 - (2p / (p² + 4p + 5)) sin²(π / M)) ‖f‖₂` for all `f ∈ V_⊥`;
  3. **Explicit `2D_{z≠0}` `2`-step Poincaré spectral gap** (for **ALL** composite `gcd(M, 2p(p-1)) = 1`,
     `gcd(c, M) = 1`, `ξ ≠ 0`, ZERO `V_⊥` restriction!):
     `‖T_{φ₀²} T_{φ₀} f‖₂ ≤ √(1 - (2p / (7(p² + 4p + 5))) sin²(π / M)) ‖f‖₂ ≤ √(1 - (2p / (9(p² + 4p + 5))) sin²(π / M)) ‖f‖₂`;
  4. Exact Mechanism A sharp converse at `q ∣ gcd(M, p - 1)`.
- **§3 (`[KA3]`++) `universal_complete_3d_closed_form_two_step_poincare_spectral_gap`**:
  Complete closed-form `2`-step quantitative Poincaré spectral gap across **ALL** `3D` `(n, z, d)` Fourier
  sectors (`φ₀(ξ, η) = e^{2π i (ξ/M + η/L')}`, `φ₁(ξ, η) = e^{2π i (2ξ/M + η/L')}`):
  - Exact phase cancellation `φ₁ · φ̄₀ = e^{2π i ξ / M}` (`η / L'` cancels identically!);
  - **`ξ ≠ 0` (`∀ η, ∀ L' ≥ 1`)**: **EXACT `L'`-INDEPENDENT** bound
    `√(1 - (2p / (7(p² + 4p + 5))) sin²(π / M)) ≤ √(1 - (2p / (9(p² + 4p + 5))) sin²(π / M)) < 1`;
  - **`ξ = 0, η ≠ 0` (`∀ L' ≥ 2`, EVEN AT LOCKED `q ∣ (p - 1)`!)**: sharp `6×`-tighter bound
    `√(1 - (4p / (3(p² + 4p + 5))) sin²(π / M) sin²(π / L')) ≤ √(1 - (2p / (9(p² + 4p + 5))) sin²(π / M) sin²(π / L')) < 1`;
  - **`ξ = 0, η = 0, f ∈ V_⊥`**: `√(1 - (2p / (p² + 4p + 5)) sin²(π / M)) < 1`.
- **§4 (`[KB3B]`) `universal_partially_locked_mechanism_b_quotient_reduction_and_block_decomposition`**:
  1. **True `2D` Partially-Locked Mechanism B (`d = gcd(c_add, M)`)**: exact dichotomy between the `d` locked
     `z`-modes (`(M/d) ∣ ξ`, where `1_M` locks while `V_⊥` still contracts by `Poinc_1(M)`) and ALL `M - d`
     unlocked `z`-modes (`(M/d) ∤ ξ`, where `100%` of `ℂ^M` contracts by `Poinc_2(M)`);
  2. **`1D` `c_n`-Divisible Exact Block Decomposition (`d = gcd(c_n, M)`)**: exact orthogonal decomposition
     `ℂ^M = V_quot(dim d) ⊕ V_free(dim M - d)`, exact block invariance of `C_{p, M, c_n}(1)` on both `V_quot`
     and `V_free`, exact lock on `V_quot`, and explicit `2`-step contraction `Poinc_1(M / d)` on `100%` of `V_free`!
- **§5 `universal_exact_gram_two_step_poincare_3d_and_partial_lock_b_master`**: Unified master theorem.
-/

@[expose] public section

namespace UniversalExactGramSingularValuesTwoStepPoincareSpectralGapAndPartialLockBQuotientReduction

/-! ## §0: Core Hilbert-Space, Fourier, and Transfer-Operator Primitives -/

/-- Standard `L²` inner product on `ZMod M → ℂ` (conjugate-linear in the first argument). -/
noncomputable def l2Inner (M : ℕ) [NeZero M] (f g : ZMod M → ℂ) : ℂ :=
  ∑ n : ZMod M, star (f n) * g n

/-- Squared `L²` norm `∑ n, ‖f n‖²` on `ZMod M → ℂ`. -/
noncomputable def l2SqNorm (M : ℕ) [NeZero M] (f : ZMod M → ℂ) : ℝ :=
  ∑ n : ZMod M, ‖f n‖ ^ 2

/-- `L²` norm `√(∑ n, ‖f n‖²)` on `ZMod M → ℂ`. -/
noncomputable def l2Norm (M : ℕ) [NeZero M] (f : ZMod M → ℂ) : ℝ :=
  Real.sqrt (l2SqNorm M f)

/-- Additive Fourier character `e_M(k · n) = exp(2π i (k · n).val / M)` on `ZMod M`. -/
noncomputable def charMod (M : ℕ) [NeZero M] (k n : ZMod M) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (((k * n).val : ℕ) : ℂ) / (M : ℂ))

/-- Zero-mean subspace `V_⊥ = { f : ZMod M → ℂ | ∑ n, f n = 0 }`. -/
def IsZeroMean (M : ℕ) [NeZero M] (f : ZMod M → ℂ) : Prop :=
  ∑ n : ZMod M, f n = 0

/-- Twisted scalar transfer operator `(C_{p, M, c}(φ) f)(n) = f(2 n) + (φ / p) f(p⁻¹ (2 n - c))`. -/
noncomputable def scalarOp (p M : ℕ) [NeZero M] (c : ℤ) (hcoppM : Nat.Coprime p M)
    (φ : ℂ) (f : ZMod M → ℂ) (n : ZMod M) : ℂ :=
  f (2 * n) + (φ / (p : ℂ)) * f ((((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * n - (c : ZMod M)))

/-- Normalized scalar transfer operator `T_{p, M, c}(φ) = (p / (p + 1)) C_{p, M, c}(φ)`. -/
noncomputable def normScalarOp (p M : ℕ) [NeZero M] (c : ℤ) (hcoppM : Nat.Coprime p M)
    (φ : ℂ) (f : ZMod M → ℂ) (n : ZMod M) : ℂ :=
  ((p : ℂ) / ((p : ℂ) + 1)) * scalarOp p M c hcoppM φ f n

/-- Affine contracting map `σ(n) = p⁻¹ (n - c)` on `ZMod M`. -/
def sigmaMap (p M : ℕ) [NeZero M] (c : ℤ) (hcoppM : Nat.Coprime p M) (n : ZMod M) : ZMod M :=
  (((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) : ZMod M) * (n - (c : ZMod M))

/-- Second-step affine map `σ₂(n) = p⁻¹ (n - 2 c)` on `ZMod M`. -/
def sigma2Map (p M : ℕ) [NeZero M] (c : ℤ) (hcoppM : Nat.Coprime p M) (n : ZMod M) : ZMod M :=
  (((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) : ZMod M) * (n - 2 * (c : ZMod M))

/-- Inverse affine map `σ⁻¹(n) = p · n + c` on `ZMod M`. -/
def sigmaInvMap (p M : ℕ) [NeZero M] (c : ℤ) (n : ZMod M) : ZMod M :=
  (p : ZMod M) * n + (c : ZMod M)

/-- Unitary Koopman shift `(U_σ f)(n) = f(σ(n))`. -/
def sigmaShiftOp (p M : ℕ) [NeZero M] (c : ℤ) (hcoppM : Nat.Coprime p M)
    (f : ZMod M → ℂ) (n : ZMod M) : ℂ :=
  f (sigmaMap p M c hcoppM n)

/-- Adjoint unitary shift `(U_{σ⁻¹} f)(n) = f(p · n + c)`. -/
def sigmaInvShiftOp (p M : ℕ) [NeZero M] (c : ℤ) (f : ZMod M → ℂ) (n : ZMod M) : ℂ :=
  f (sigmaInvMap p M c n)

/-- Quotient subspace `V_quot(d) = { f : ZMod M → ℂ | f factors through ZMod M → ZMod d }`. -/
def IsCosetConstant (M d : ℕ) [NeZero M] [NeZero d] (hd : d ∣ M) (f : ZMod M → ℂ) : Prop :=
  ∃ g : ZMod d → ℂ, ∀ n : ZMod M, f n = g (ZMod.castHom hd (ZMod d) n)

/-- Free complement subspace `V_free(d) = { f : ZMod M → ℂ | zero sum on every coset mod d }`. -/
def IsCosetZeroMean (M d : ℕ) [NeZero M] [NeZero d] (hd : d ∣ M) (f : ZMod M → ℂ) : Prop :=
  ∀ r : ZMod d, ∑ n ∈ Finset.univ.filter (fun n : ZMod M => ZMod.castHom hd (ZMod d) n = r), f n = 0

/-! ### Private Elementary Helpers (Trigonometry, Fourier, Parallelogram, Commutator) -/

private theorem l2SqNorm_nonneg_b18 (M : ℕ) [NeZero M] (f : ZMod M → ℂ) :
    0 ≤ l2SqNorm M f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem l2Norm_nonneg_b18 (M : ℕ) [NeZero M] (f : ZMod M → ℂ) :
    0 ≤ l2Norm M f :=
  Real.sqrt_nonneg _

private theorem l2Norm_sq_b18 (M : ℕ) [NeZero M] (f : ZMod M → ℂ) :
    l2Norm M f ^ 2 = l2SqNorm M f :=
  Real.sq_sqrt (l2SqNorm_nonneg_b18 M f)

private theorem l2SqNorm_comp_equiv_b18 (M : ℕ) [NeZero M] (e : Equiv.Perm (ZMod M)) (f : ZMod M → ℂ) :
    l2SqNorm M (fun n => f (e n)) = l2SqNorm M f := by
  unfold l2SqNorm
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private theorem l2Norm_comp_equiv_b18 (M : ℕ) [NeZero M] (e : Equiv.Perm (ZMod M)) (f : ZMod M → ℂ) :
    l2Norm M (fun n => f (e n)) = l2Norm M f := by
  unfold l2Norm; rw [l2SqNorm_comp_equiv_b18]

private theorem l2SqNorm_scale_b18 (M : ℕ) [NeZero M] (a : ℂ) (f : ZMod M → ℂ) :
    l2SqNorm M (fun n => a * f n) = ‖a‖ ^ 2 * l2SqNorm M f := by
  unfold l2SqNorm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro n _
  rw [norm_mul, mul_pow]

private theorem l2Norm_scale_b18 (M : ℕ) [NeZero M] (a : ℂ) (f : ZMod M → ℂ) :
    l2Norm M (fun n => a * f n) = ‖a‖ * l2Norm M f := by
  unfold l2Norm
  rw [l2SqNorm_scale_b18, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

private theorem l2Norm_add_le_b18 (M : ℕ) [NeZero M] (f g : ZMod M → ℂ) :
    l2Norm M (fun n => f n + g n) ≤ l2Norm M f + l2Norm M g := by
  have hnn : 0 ≤ l2Norm M f + l2Norm M g := add_nonneg (l2Norm_nonneg_b18 M f) (l2Norm_nonneg_b18 M g)
  rw [← Real.sqrt_sq hnn]
  apply Real.sqrt_le_sqrt
  have h1 : l2SqNorm M (fun n => f n + g n) ≤
      l2SqNorm M f + 2 * (∑ n : ZMod M, ‖f n‖ * ‖g n‖) + l2SqNorm M g := by
    unfold l2SqNorm
    calc ∑ n : ZMod M, ‖f n + g n‖ ^ 2
        ≤ ∑ n : ZMod M, (‖f n‖ + ‖g n‖) ^ 2 :=
          Finset.sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ = ∑ n : ZMod M, (‖f n‖ ^ 2 + 2 * (‖f n‖ * ‖g n‖) + ‖g n‖ ^ 2) :=
          Finset.sum_congr rfl fun _ _ => by ring
      _ = (∑ n : ZMod M, ‖f n‖ ^ 2) + 2 * (∑ n : ZMod M, ‖f n‖ * ‖g n‖) + (∑ n : ZMod M, ‖g n‖ ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcs_sq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod M)) (fun n => ‖f n‖) (fun n => ‖g n‖)
  have hcs : ∑ n : ZMod M, ‖f n‖ * ‖g n‖ ≤ l2Norm M f * l2Norm M g := by
    have hnn_sum : 0 ≤ ∑ n : ZMod M, ‖f n‖ * ‖g n‖ := Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    unfold l2Norm
    rw [← Real.sqrt_sq hnn_sum, ← Real.sqrt_mul (l2SqNorm_nonneg_b18 M f)]
    exact Real.sqrt_le_sqrt hcs_sq
  have hsq : (l2Norm M f + l2Norm M g) ^ 2 = l2SqNorm M f + 2 * (l2Norm M f * l2Norm M g) + l2SqNorm M g := by
    have hnf := l2Norm_sq_b18 M f
    have hng := l2Norm_sq_b18 M g
    nlinarith
  linarith

private theorem l2Norm_sub_le_b18 (M : ℕ) [NeZero M] (f g : ZMod M → ℂ) :
    l2Norm M (fun n => f n - g n) ≤ l2Norm M f + l2Norm M g := by
  have h1 : (fun n => f n - g n) = (fun n => f n + (-g n)) := by ext n; ring
  have h2 : l2Norm M (fun n => -g n) = l2Norm M g := by
    unfold l2Norm l2SqNorm; congr 1; apply Finset.sum_congr rfl; intro n _; rw [norm_neg]
  rw [h1, ← h2]
  exact l2Norm_add_le_b18 M f (fun n => -g n)

private theorem l2Inner_cauchy_schwarz_b18 (M : ℕ) [NeZero M] (f g : ZMod M → ℂ) :
    ‖l2Inner M f g‖ ≤ l2Norm M f * l2Norm M g := by
  unfold l2Inner
  have htri : ‖∑ n : ZMod M, star (f n) * g n‖ ≤ ∑ n : ZMod M, ‖f n‖ * ‖g n‖ := by
    calc ‖∑ n : ZMod M, star (f n) * g n‖
        ≤ ∑ n : ZMod M, ‖star (f n) * g n‖ := norm_sum_le _ _
      _ = ∑ n : ZMod M, ‖f n‖ * ‖g n‖ :=
        Finset.sum_congr rfl fun n _ => by rw [norm_mul, norm_star]
  have hcs_sq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod M)) (fun n => ‖f n‖) (fun n => ‖g n‖)
  have hnn_sum : 0 ≤ ∑ n : ZMod M, ‖f n‖ * ‖g n‖ :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hcs : ∑ n : ZMod M, ‖f n‖ * ‖g n‖ ≤ l2Norm M f * l2Norm M g := by
    unfold l2Norm
    rw [← Real.sqrt_sq hnn_sum, ← Real.sqrt_mul (l2SqNorm_nonneg_b18 M f)]
    exact Real.sqrt_le_sqrt hcs_sq
  exact le_trans htri hcs

private theorem isUnit_intCast_of_coprime_b18 (M : ℕ) [NeZero M] (c : ℤ)
    (h : Nat.Coprime c.natAbs M) : IsUnit (c : ZMod M) := by
  have hu : IsUnit ((c.natAbs : ℕ) : ZMod M) := (ZMod.isUnit_iff_coprime c.natAbs M).mpr h
  rcases Int.natAbs_eq c with hc | hc
  · rw [hc]; simpa using hu
  · have hc' : (c : ZMod M) = -((c.natAbs : ℕ) : ZMod M) := by
      conv_lhs => rw [hc]
      rw [Int.cast_neg, Int.cast_natCast]
    rw [hc']; exact hu.neg

private theorem exp_two_pi_I_zmod_eq_b18 (M : ℕ) [NeZero M] (a b : ℤ)
    (h : (a : ZMod M) = (b : ZMod M)) :
    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (M : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) / (M : ℂ)) := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rcases (ZMod.intCast_eq_intCast_iff_dvd_sub a b M).mp h with ⟨q, hq⟩
  have hdiff : (b : ℂ) = (a : ℂ) + (M : ℂ) * (q : ℂ) := by
    have hq' : b = a + (M : ℤ) * q := by linarith
    exact_mod_cast hq'
  rw [hdiff]
  have harg : 2 * Real.pi * Complex.I * ((a : ℂ) + (M : ℂ) * (q : ℂ)) / (M : ℂ) =
      2 * Real.pi * Complex.I * (a : ℂ) / (M : ℂ) + (q : ℂ) * (2 * Real.pi * Complex.I) := by
    field_simp [hM]
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem charMod_eq_exp_int_b18 (M : ℕ) [NeZero M] (k n : ZMod M) :
    charMod M k n = Complex.exp (2 * Real.pi * Complex.I * ((k.val * n.val : ℤ) : ℂ) / (M : ℂ)) := by
  unfold charMod
  apply exp_two_pi_I_zmod_eq_b18 M (((k * n).val : ℕ) : ℤ) (k.val * n.val : ℤ)
  push_cast
  simp

private theorem charMod_norm_b18 (M : ℕ) [NeZero M] (k n : ZMod M) :
    ‖charMod M k n‖ = 1 := by
  unfold charMod
  have harg : (2 * Real.pi * Complex.I * (((k * n).val : ℕ) : ℂ) / (M : ℂ)) =
      (((2 * Real.pi * ((k * n).val : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private theorem charMod_star_b18 (M : ℕ) [NeZero M] (k n : ZMod M) :
    star (charMod M k n) = charMod M k (-n) := by
  rw [charMod_eq_exp_int_b18, charMod_eq_exp_int_b18]
  have harg1 : (2 * Real.pi * Complex.I * ((k.val * n.val : ℤ) : ℂ) / (M : ℂ)) =
      (((2 * Real.pi * ((k.val * n.val : ℤ) : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg1, Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  have hneg : -(((2 * Real.pi * ((k.val * n.val : ℤ) : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I) =
      2 * Real.pi * Complex.I * ((-(k.val * n.val : ℤ) : ℤ) : ℂ) / (M : ℂ) := by
    push_cast; ring
  rw [hneg]
  apply exp_two_pi_I_zmod_eq_b18 M (-(k.val * n.val : ℤ)) (k.val * (-n).val : ℤ)
  push_cast
  simp

private theorem charMod_add_right_b18 (M : ℕ) [NeZero M] (k n₁ n₂ : ZMod M) :
    charMod M k (n₁ + n₂) = charMod M k n₁ * charMod M k n₂ := by
  rw [charMod_eq_exp_int_b18, charMod_eq_exp_int_b18, charMod_eq_exp_int_b18, ← Complex.exp_add]
  have hsum : 2 * Real.pi * Complex.I * ((k.val * n₁.val : ℤ) : ℂ) / (M : ℂ) +
      2 * Real.pi * Complex.I * ((k.val * n₂.val : ℤ) : ℂ) / (M : ℂ) =
      2 * Real.pi * Complex.I * (((k.val * n₁.val + k.val * n₂.val : ℤ)) : ℂ) / (M : ℂ) := by
    push_cast; ring
  rw [hsum]
  apply exp_two_pi_I_zmod_eq_b18 M
  push_cast
  simp [mul_add]

private theorem charMod_add_left_b18 (M : ℕ) [NeZero M] (k₁ k₂ n : ZMod M) :
    charMod M (k₁ + k₂) n = charMod M k₁ n * charMod M k₂ n := by
  rw [charMod_eq_exp_int_b18, charMod_eq_exp_int_b18, charMod_eq_exp_int_b18, ← Complex.exp_add]
  have hsum : 2 * Real.pi * Complex.I * ((k₁.val * n.val : ℤ) : ℂ) / (M : ℂ) +
      2 * Real.pi * Complex.I * ((k₂.val * n.val : ℤ) : ℂ) / (M : ℂ) =
      2 * Real.pi * Complex.I * (((k₁.val * n.val + k₂.val * n.val : ℤ)) : ℂ) / (M : ℂ) := by
    push_cast; ring
  rw [hsum]
  apply exp_two_pi_I_zmod_eq_b18 M
  push_cast
  simp [add_mul]

private theorem charMod_zero_left_b18 (M : ℕ) [NeZero M] (n : ZMod M) :
    charMod M 0 n = 1 := by
  unfold charMod; simp

private theorem charMod_zero_right_b18 (M : ℕ) [NeZero M] (k : ZMod M) :
    charMod M k 0 = 1 := by
  unfold charMod; simp

private theorem charMod_comm_b18 (M : ℕ) [NeZero M] (k n : ZMod M) :
    charMod M k n = charMod M n k := by
  unfold charMod; rw [show k * n = n * k by ring]

private theorem charMod_one_ne_one_b18 (M : ℕ) [NeZero M] (k : ZMod M) (hk : k ≠ 0) :
    charMod M k 1 ≠ 1 := by
  intro heq
  rw [charMod_eq_exp_int_b18] at heq
  have h1 : (1 : ZMod M).val = 1 := by
    have hM2 : 2 ≤ M := by
      have hpos : 0 < M := NeZero.pos M
      by_contra hlt
      have hM1 : M = 1 := by omega
      subst hM1
      exact hk (Subsingleton.elim k 0)
    have : Fact (1 < M) := ⟨by omega⟩
    exact ZMod.val_one M
  have hk_pos : 0 < k.val := Nat.pos_of_ne_zero fun h0 => hk (by rw [← ZMod.natCast_zmod_val k, h0]; simp)
  have hk_lt : k.val < M := ZMod.val_lt k
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hθ_pos : 0 < 2 * Real.pi * (k.val : ℝ) / (M : ℝ) := by
    have : (0 : ℝ) < (k.val : ℝ) := Nat.cast_pos.mpr hk_pos
    positivity
  have hθ_lt : 2 * Real.pi * (k.val : ℝ) / (M : ℝ) < 2 * Real.pi := by
    rw [div_lt_iff₀ hM_pos]
    have hkl : (k.val : ℝ) < (M : ℝ) := Nat.cast_lt.mpr hk_lt
    nlinarith [Real.pi_pos]
  have harg : (2 * Real.pi * Complex.I * ((k.val * (1 : ZMod M).val : ℤ) : ℂ) / (M : ℂ)) =
      (((2 * Real.pi * (k.val : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I) := by
    rw [h1]; push_cast; ring
  rw [harg] at heq
  have hcos : Real.cos (2 * Real.pi * (k.val : ℝ) / (M : ℝ)) = 1 := by
    have hre := congrArg Complex.re heq
    rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
    exact hre
  have h2 : 2 * Real.pi * (k.val : ℝ) / (M : ℝ) = 2 * (Real.pi * (k.val : ℝ) / (M : ℝ)) := by ring
  have hsin_sq : Real.sin (Real.pi * (k.val : ℝ) / (M : ℝ)) ^ 2 = 0 := by
    rw [h2, Real.cos_two_mul'] at hcos
    have hcs := Real.sin_sq_add_cos_sq (Real.pi * (k.val : ℝ) / (M : ℝ))
    linarith
  have hsin0 : Real.sin (Real.pi * (k.val : ℝ) / (M : ℝ)) = 0 := sq_eq_zero_iff.mp hsin_sq
  have hsin_pos : 0 < Real.sin (Real.pi * (k.val : ℝ) / (M : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  linarith

private theorem charMod_sum_eq_b18 (M : ℕ) [NeZero M] (k : ZMod M) :
    ∑ n : ZMod M, charMod M k n = if k = 0 then (M : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [↓reduceIte, charMod_zero_left_b18, Finset.sum_const, Finset.card_univ, ZMod.card M,
      nsmul_eq_mul, mul_one]
  · simp only [hk, ↓reduceIte]
    have hshift : (∑ n : ZMod M, charMod M k n) = charMod M k 1 * (∑ n : ZMod M, charMod M k n) := by
      have heq := Fintype.sum_equiv (Equiv.addRight (1 : ZMod M))
        (fun n => charMod M k (n + 1)) (fun n => charMod M k n) (fun _ => rfl)
      calc (∑ n : ZMod M, charMod M k n)
          = ∑ n : ZMod M, charMod M k (n + 1) := heq.symm
        _ = charMod M k 1 * (∑ n : ZMod M, charMod M k n) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro n _
            rw [charMod_add_right_b18, mul_comm]
    have hmul0 : (1 - charMod M k 1) * (∑ n : ZMod M, charMod M k n) = 0 := by
      linear_combination hshift
    have hne : 1 - charMod M k 1 ≠ 0 := sub_ne_zero.mpr (charMod_one_ne_one_b18 M k hk).symm
    exact (mul_eq_zero.mp hmul0).resolve_left hne

private theorem charMod_orthog_b18 (M : ℕ) [NeZero M] (k₁ k₂ : ZMod M) :
    ∑ n : ZMod M, star (charMod M k₁ n) * charMod M k₂ n = if k₁ = k₂ then (M : ℂ) else 0 := by
  have hpt : ∀ n : ZMod M, star (charMod M k₁ n) * charMod M k₂ n = charMod M (k₂ - k₁) n := fun n => by
    have hneg : charMod M k₁ (-n) = charMod M (-k₁) n := by
      unfold charMod; rw [show k₁ * (-n) = (-k₁) * n by ring]
    rw [charMod_star_b18, hneg, ← charMod_add_left_b18, show -k₁ + k₂ = k₂ - k₁ by ring]
  simp_rw [hpt]
  rw [charMod_sum_eq_b18]
  by_cases h : k₁ = k₂
  · subst h; simp
  · have hsub : k₂ - k₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    simp [h, hsub]

/-- Discrete Fourier transform `f̂(k) = ∑ n, star(e_M(k n)) f(n)` on `ZMod M`. -/
private noncomputable def dft_b18 (M : ℕ) [NeZero M] (f : ZMod M → ℂ) (k : ZMod M) : ℂ :=
  ∑ n : ZMod M, star (charMod M k n) * f n

private theorem dft_parseval_b18 (M : ℕ) [NeZero M] (f : ZMod M → ℂ) :
    ∑ k : ZMod M, ‖dft_b18 M f k‖ ^ 2 = (M : ℝ) * l2SqNorm M f := by
  have hC : ((∑ k : ZMod M, ‖dft_b18 M f k‖ ^ 2 : ℝ) : ℂ) = (((M : ℝ) * l2SqNorm M f : ℝ) : ℂ) := by
    have hnormC : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
    rw [Complex.ofReal_sum, Complex.ofReal_mul]
    unfold l2SqNorm
    rw [Complex.ofReal_sum]
    simp_rw [hnormC]
    unfold dft_b18
    calc ∑ k : ZMod M, star (∑ n : ZMod M, star (charMod M k n) * f n) *
            (∑ m : ZMod M, star (charMod M k m) * f m)
        = ∑ k : ZMod M, ∑ n : ZMod M, ∑ m : ZMod M,
            star (f n) * f m * (charMod M k n * star (charMod M k m)) := by
          apply Finset.sum_congr rfl; intro k _
          rw [star_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro n _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro m _
          rw [star_mul, star_star]; ring
      _ = ∑ n : ZMod M, ∑ m : ZMod M, star (f n) * f m *
            (∑ k : ZMod M, star (charMod M m k) * charMod M n k) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro n _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro m _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro k _
          rw [charMod_comm_b18 M k n, charMod_comm_b18 M k m]; ring
      _ = ∑ n : ZMod M, ∑ m : ZMod M, star (f n) * f m * (if m = n then (M : ℂ) else 0) := by
          apply Finset.sum_congr rfl; intro n _
          apply Finset.sum_congr rfl; intro m _
          rw [charMod_orthog_b18]
      _ = ∑ n : ZMod M, (M : ℂ) * (star (f n) * f n) := by
          apply Finset.sum_congr rfl; intro n _
          rw [Finset.sum_eq_single n]
          · simp only [↓reduceIte]; ring
          · intro m _ hm; simp [hm]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = ((M : ℝ) : ℂ) * ∑ n : ZMod M, star (f n) * f n := by
          rw [← Finset.mul_sum]; simp
  exact Complex.ofReal_injective hC

private theorem dft_shift_b18 (M : ℕ) [NeZero M] (f : ZMod M → ℂ) (a k : ZMod M) :
    dft_b18 M (fun n => f (n - a)) k = star (charMod M k a) * dft_b18 M f k := by
  unfold dft_b18
  have heq := Fintype.sum_equiv (Equiv.subRight a)
    (fun n => star (charMod M k n) * f (n - a))
    (fun m => star (charMod M k (m + a)) * f m)
    (fun n => by simp)
  rw [heq, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro m _
  rw [charMod_add_right_b18, star_mul]; ring

private theorem dft_sub_scale_shift_b18 (M : ℕ) [NeZero M] (f : ZMod M → ℂ) (μ : ℂ) (a k : ZMod M) :
    dft_b18 M (fun n => f n - μ * f (n - a)) k = (1 - μ * star (charMod M k a)) * dft_b18 M f k := by
  have hlin : dft_b18 M (fun n => f n - μ * f (n - a)) k =
      dft_b18 M f k - μ * dft_b18 M (fun n => f (n - a)) k := by
    unfold dft_b18
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro n _; ring
  rw [hlin, dft_shift_b18]
  ring

private theorem norm_one_sub_exp_I_sq_b18 (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
  have hre : ((1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)).re = 1 - Real.cos θ := by
    simp [Complex.exp_ofReal_mul_I_re]
  have him : ((1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)).im = -Real.sin θ := by
    simp [Complex.exp_ofReal_mul_I_im]
  have hsq : ‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 =
      ((1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)).re ^ 2 +
      ((1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hsq, hre, him]
  have hsc := Real.sin_sq_add_cos_sq θ
  have hcos2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h1 : θ = 2 * (θ / 2) := by ring
    conv_lhs => rw [h1]
    rw [Real.cos_two_mul']
    have hsc2 := Real.sin_sq_add_cos_sq (θ / 2)
    linarith
  nlinarith

private theorem norm_one_sub_exp_I_sq_cos_b18 (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 = 2 - 2 * Real.cos θ := by
  rw [norm_one_sub_exp_I_sq_b18]
  have h1 : θ = 2 * (θ / 2) := by ring
  conv_rhs => rw [h1, Real.cos_two_mul']
  have hsc2 := Real.sin_sq_add_cos_sq (θ / 2)
  linarith

private theorem sin_sq_pi_div_le_b18 (M r : ℕ) (hM : 2 ≤ M) (hr1 : 1 ≤ r) (hr2 : r < M) :
    Real.sin (Real.pi / (M : ℝ)) ^ 2 ≤ Real.sin (Real.pi * (r : ℝ) / (M : ℝ)) ^ 2 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  set m : ℕ := min r (M - r)
  have hm1 : 1 ≤ m := by dsimp only [m]; omega
  have hm2 : 2 * m ≤ M := by dsimp only [m]; omega
  have hsin_eq : Real.sin (Real.pi * (r : ℝ) / (M : ℝ)) = Real.sin (Real.pi * (m : ℝ) / (M : ℝ)) := by
    dsimp only [m]
    by_cases hle : r ≤ M - r
    · rw [min_eq_left hle]
    · rw [min_eq_right (by omega : M - r ≤ r)]
      have harg : Real.pi * ((M - r : ℕ) : ℝ) / (M : ℝ) = Real.pi - Real.pi * (r : ℝ) / (M : ℝ) := by
        rw [Nat.cast_sub (by omega : r ≤ M)]
        field_simp [ne_of_gt hM_pos]
      rw [harg, Real.sin_pi_sub]
  rw [hsin_eq]
  have hlo1 : -(Real.pi / 2) ≤ Real.pi / (M : ℝ) := by
    have : 0 < Real.pi / (M : ℝ) := div_pos Real.pi_pos hM_pos
    linarith [Real.pi_pos]
  have hhi2 : Real.pi * (m : ℝ) / (M : ℝ) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hM_pos (by norm_num : (0 : ℝ) < 2)]
    have hmR : (2 : ℝ) * (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm2
    nlinarith [Real.pi_pos]
  have hle_arg : Real.pi / (M : ℝ) ≤ Real.pi * (m : ℝ) / (M : ℝ) := by
    rw [div_le_div_iff_of_pos_right hM_pos]
    have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    nlinarith [Real.pi_pos]
  have hsin_nn : 0 ≤ Real.sin (Real.pi / (M : ℝ)) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · exact le_of_lt (div_pos Real.pi_pos hM_pos)
    · rw [div_le_iff₀ hM_pos]
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
      nlinarith [Real.pi_pos]
  have hsin_le : Real.sin (Real.pi / (M : ℝ)) ≤ Real.sin (Real.pi * (m : ℝ) / (M : ℝ)) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two hlo1 hhi2 hle_arg
  exact pow_le_pow_left₀ hsin_nn hsin_le 2

private theorem sin_sq_pi_div_pos_b18 (M : ℕ) (hM : 2 ≤ M) :
    0 < Real.sin (Real.pi / (M : ℝ)) ^ 2 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hlt : Real.pi / (M : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hM_pos]; nlinarith [Real.pi_pos]
  have hs := Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hM_pos) hlt
  exact sq_pos_of_pos hs

private theorem cos_two_pi_div_lt_one_b18 (N : ℕ) (hN : 2 ≤ N) :
    Real.cos (2 * Real.pi / (N : ℝ)) < 1 := by
  have harg : 2 * Real.pi / (N : ℝ) = 2 * (Real.pi / (N : ℝ)) := by ring
  rw [harg, Real.cos_two_mul']
  have hsc := Real.sin_sq_add_cos_sq (Real.pi / (N : ℝ))
  have hpos := sin_sq_pi_div_pos_b18 N hN
  linarith

/-- Core `3`-line convex Parallelogram energy-defect identity for any `w : ℝ`, `a b : ℂ`. -/
private theorem convex_norm_sq_defect_b18 (w : ℝ) (a b : ℂ) :
    ‖(w : ℂ) * a + ((1 - w : ℝ) : ℂ) * b‖ ^ 2 =
      w * ‖a‖ ^ 2 + (1 - w) * ‖b‖ ^ 2 - w * (1 - w) * ‖a - b‖ ^ 2 := by
  have hC : ((‖(w : ℂ) * a + ((1 - w : ℝ) : ℂ) * b‖ ^ 2 : ℝ) : ℂ) =
      ((w * ‖a‖ ^ 2 + (1 - w) * ‖b‖ ^ 2 - w * (1 - w) * ‖a - b‖ ^ 2 : ℝ) : ℂ) := by
    have hnormC : ∀ z : ℂ, ((‖z‖ : ℂ) ^ 2) = star z * z := fun z => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj']
    push_cast
    rw [hnormC, hnormC, hnormC, hnormC]
    simp only [star_add, star_sub, star_mul, Complex.star_def, Complex.conj_ofReal, map_one]
    ring
  exact Complex.ofReal_injective hC

private def mulTwoPerm_b18 (M : ℕ) [NeZero M] (hcop2M : Nat.Coprime 2 M) : Equiv.Perm (ZMod M) :=
  let u2 : (ZMod M)ˣ := ZMod.unitOfCoprime 2 hcop2M
  { toFun := fun n => 2 * n
    invFun := fun n => ((u2⁻¹ : (ZMod M)ˣ) : ZMod M) * n
    left_inv := fun n => by
      dsimp only
      have h2 : (u2 : ZMod M) = 2 := by simp [u2]
      rw [← h2, ← mul_assoc, Units.inv_mul, one_mul]
    right_inv := fun n => by
      dsimp only
      have h2 : (u2 : ZMod M) = 2 := by simp [u2]
      rw [← h2, ← mul_assoc, Units.mul_inv, one_mul] }

private def sigmaPerm_b18 (p M : ℕ) [NeZero M] (c : ℤ) (hcoppM : Nat.Coprime p M) :
    Equiv.Perm (ZMod M) :=
  let up : (ZMod M)ˣ := ZMod.unitOfCoprime p hcoppM
  { toFun := sigmaMap p M c hcoppM
    invFun := sigmaInvMap p M c
    left_inv := fun n => by
      unfold sigmaMap sigmaInvMap
      have hp : (up : ZMod M) = (p : ZMod M) := by simp [up]
      rw [← hp]
      calc (up : ZMod M) * (((up⁻¹ : (ZMod M)ˣ) : ZMod M) * (n - (c : ZMod M))) + (c : ZMod M)
          = ((up : ZMod M) * ((up⁻¹ : (ZMod M)ˣ) : ZMod M)) * (n - (c : ZMod M)) + (c : ZMod M) := by ring
        _ = n := by rw [Units.mul_inv]; ring
    right_inv := fun n => by
      unfold sigmaMap sigmaInvMap
      have hp : (up : ZMod M) = (p : ZMod M) := by simp [up]
      rw [← hp]
      calc ((up⁻¹ : (ZMod M)ˣ) : ZMod M) * ((up : ZMod M) * n + (c : ZMod M) - (c : ZMod M))
          = (((up⁻¹ : (ZMod M)ˣ) : ZMod M) * (up : ZMod M)) * n := by ring
        _ = n := by rw [Units.inv_mul, one_mul] }

/-- Core `1`-step exact Gram identity (`[JX3A]`) and normalized energy-defect identity. -/
private theorem one_step_gram_and_energy_defect_b18 (p M : ℕ) [NeZero M] (c : ℤ)
    (hp2 : 2 ≤ p) (hcop2M : Nat.Coprime 2 M) (hcoppM : Nat.Coprime p M)
    (φ : ℂ) (hφ : ‖φ‖ = 1) :
    (∀ f g : ZMod M → ℂ,
      l2Inner M (scalarOp p M c hcoppM φ f) (scalarOp p M c hcoppM φ g) =
        (1 + 1 / (p : ℂ) ^ 2) * l2Inner M f g +
        (φ / (p : ℂ)) * l2Inner M f (sigmaShiftOp p M c hcoppM g) +
        (star φ / (p : ℂ)) * l2Inner M f (sigmaInvShiftOp p M c g)) ∧
    (∀ f : ZMod M → ℂ,
      l2SqNorm M (normScalarOp p M c hcoppM φ f) =
        l2SqNorm M f - ((p : ℝ) / ((p : ℝ) + 1) ^ 2) *
          l2SqNorm M (fun m => f m - φ * sigmaShiftOp p M c hcoppM f m)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp1C : ((p : ℂ) + 1) ≠ 0 := by
    have : ((p + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa [Nat.cast_add, Nat.cast_one] using this
  have hφ_mul : star φ * φ = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj', hφ]; norm_num
  let hD := mulTwoPerm_b18 M hcop2M
  let hS := sigmaPerm_b18 p M c hcoppM
  constructor
  · intro f g
    unfold l2Inner scalarOp sigmaShiftOp sigmaInvShiftOp
    have hpt : ∀ n : ZMod M,
        star (f (2 * n) + φ / (p : ℂ) * f (sigmaMap p M c hcoppM (2 * n))) *
          (g (2 * n) + φ / (p : ℂ) * g (sigmaMap p M c hcoppM (2 * n))) =
        star (f (2 * n)) * g (2 * n) +
        (1 / (p : ℂ) ^ 2) * (star (f (sigmaMap p M c hcoppM (2 * n))) * g (sigmaMap p M c hcoppM (2 * n))) +
        (φ / (p : ℂ)) * (star (f (2 * n)) * g (sigmaMap p M c hcoppM (2 * n))) +
        (star φ / (p : ℂ)) * (star (f (sigmaMap p M c hcoppM (2 * n))) * g (2 * n)) := fun n => by
      simp only [star_add, star_mul, star_div₀, Complex.star_def, Complex.conj_natCast]
      have hφ' : (starRingEnd ℂ) φ * φ = 1 := by simpa [Complex.star_def] using hφ_mul
      calc ((starRingEnd ℂ) (f (2 * n)) + (starRingEnd ℂ) (f (sigmaMap p M c hcoppM (2 * n))) * ((starRingEnd ℂ) φ / (p : ℂ))) *
              (g (2 * n) + φ / (p : ℂ) * g (sigmaMap p M c hcoppM (2 * n)))
          = (starRingEnd ℂ) (f (2 * n)) * g (2 * n) +
            ((starRingEnd ℂ) φ * φ) / (p : ℂ) ^ 2 *
              ((starRingEnd ℂ) (f (sigmaMap p M c hcoppM (2 * n))) * g (sigmaMap p M c hcoppM (2 * n))) +
            φ / (p : ℂ) * ((starRingEnd ℂ) (f (2 * n)) * g (sigmaMap p M c hcoppM (2 * n))) +
            (starRingEnd ℂ) φ / (p : ℂ) *
              ((starRingEnd ℂ) (f (sigmaMap p M c hcoppM (2 * n))) * g (2 * n)) := by ring
        _ = _ := by rw [hφ']
    have hrew : ∀ n : ZMod M,
        (((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * n - (c : ZMod M)) =
          sigmaMap p M c hcoppM (2 * n) := fun _ => rfl
    simp_rw [hrew, hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hS1 : (∑ n : ZMod M, star (f (2 * n)) * g (2 * n)) = ∑ m : ZMod M, star (f m) * g m :=
      Fintype.sum_equiv hD _ _ (fun _ => rfl)
    have hS2 : (∑ n : ZMod M, star (f (sigmaMap p M c hcoppM (2 * n))) * g (sigmaMap p M c hcoppM (2 * n))) =
        ∑ m : ZMod M, star (f m) * g m :=
      Fintype.sum_equiv (hD.trans hS) _ _ (fun _ => rfl)
    have hS3 : (∑ n : ZMod M, star (f (2 * n)) * g (sigmaMap p M c hcoppM (2 * n))) =
        ∑ m : ZMod M, star (f m) * g (sigmaMap p M c hcoppM m) :=
      Fintype.sum_equiv hD _ _ (fun _ => rfl)
    have hS4 : (∑ n : ZMod M, star (f (sigmaMap p M c hcoppM (2 * n))) * g (2 * n)) =
        ∑ m : ZMod M, star (f m) * g (sigmaInvMap p M c m) := by
      have h4a : (∑ n : ZMod M, star (f (sigmaMap p M c hcoppM (2 * n))) * g (2 * n)) =
          ∑ m : ZMod M, star (f (sigmaMap p M c hcoppM m)) * g m :=
        Fintype.sum_equiv hD _ _ (fun _ => rfl)
      rw [h4a]
      exact Fintype.sum_equiv hS _ _ (fun m => by
        dsimp only [hS, sigmaPerm_b18, Equiv.coe_fn_mk]
        have hinv : sigmaInvMap p M c (sigmaMap p M c hcoppM m) = m :=
          (sigmaPerm_b18 p M c hcoppM).left_inv m
        rw [hinv])
    rw [hS1, hS2, hS3, hS4]; ring
  · intro f
    set w : ℝ := (p : ℝ) / ((p : ℝ) + 1)
    have hp1_ne : ((p : ℝ) + 1) ≠ 0 := by linarith
    have h1w : 1 - w = 1 / ((p : ℝ) + 1) := by
      dsimp only [w]; field_simp [hp1_ne]; ring
    have hw_prod : w * (1 - w) = (p : ℝ) / ((p : ℝ) + 1) ^ 2 := by
      rw [h1w]; dsimp only [w]; field_simp [hp1_ne]
    have hpt : ∀ n : ZMod M,
        normScalarOp p M c hcoppM φ f n =
          (w : ℂ) * f (2 * n) + ((1 - w : ℝ) : ℂ) * (φ * f (sigmaMap p M c hcoppM (2 * n))) := fun n => by
      unfold normScalarOp scalarOp sigmaMap
      rw [h1w]; dsimp only [w]; push_cast
      field_simp [hpC, hp1C]
    have hA : (∑ n : ZMod M, ‖f (2 * n)‖ ^ 2) = l2SqNorm M f := l2SqNorm_comp_equiv_b18 M hD f
    have hB : (∑ n : ZMod M, ‖φ * f (sigmaMap p M c hcoppM (2 * n))‖ ^ 2) = l2SqNorm M f := by
      have h1 : ∀ n : ZMod M, ‖φ * f (sigmaMap p M c hcoppM (2 * n))‖ ^ 2 =
          ‖f (sigmaMap p M c hcoppM (2 * n))‖ ^ 2 := fun n => by rw [norm_mul, hφ, one_mul]
      simp_rw [h1]
      exact l2SqNorm_comp_equiv_b18 M (hD.trans hS) f
    have hC : (∑ n : ZMod M, ‖f (2 * n) - φ * f (sigmaMap p M c hcoppM (2 * n))‖ ^ 2) =
        l2SqNorm M (fun m => f m - φ * sigmaShiftOp p M c hcoppM f m) :=
      l2SqNorm_comp_equiv_b18 M hD (fun m => f m - φ * sigmaShiftOp p M c hcoppM f m)
    change ∑ n : ZMod M, ‖normScalarOp p M c hcoppM φ f n‖ ^ 2 = _
    simp_rw [hpt, convex_norm_sq_defect_b18 w, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    rw [hA, hB, hC, hw_prod]; ring

/-- Core `2`-step commutator and energy-defect bound driving `[JY3]`, `[JZ3]`, `[KA3]`, and `[KB3B]`. -/
private theorem two_step_commutator_energy_bound_b18 (p M : ℕ) [NeZero M] (c : ℤ)
    (hp2 : 2 ≤ p) (hcop2M : Nat.Coprime 2 M) (hcoppM : Nat.Coprime p M)
    (φ₀ φ₁ : ℂ) (hφ₀ : ‖φ₀‖ = 1) (hφ₁ : ‖φ₁‖ = 1) (f : ZMod M → ℂ) :
    let E₀ : ℝ := l2Norm M (fun m => f m - φ₀ * sigmaShiftOp p M c hcoppM f m)
    let E₁ : ℝ := l2Norm M (fun m => normScalarOp p M c hcoppM φ₀ f m -
      φ₁ * sigmaShiftOp p M c hcoppM (normScalarOp p M c hcoppM φ₀ f) m)
    l2SqNorm M (normScalarOp p M c hcoppM φ₁ (normScalarOp p M c hcoppM φ₀ f)) =
      l2SqNorm M f - ((p : ℝ) / ((p : ℝ) + 1) ^ 2) * (E₀ ^ 2 + E₁ ^ 2) ∧
    l2SqNorm M (fun m => f m - (φ₁ * star φ₀) * f (m - (c : ZMod M))) ≤
      (2 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5) / ((p : ℝ) + 1) ^ 2) * (E₀ ^ 2 + E₁ ^ 2) := by
  dsimp only
  set g : ZMod M → ℂ := normScalarOp p M c hcoppM φ₀ f
  set E₀ : ℝ := l2Norm M (fun m => f m - φ₀ * sigmaShiftOp p M c hcoppM f m)
  set E₁ : ℝ := l2Norm M (fun m => g m - φ₁ * sigmaShiftOp p M c hcoppM g m)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by linarith
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp1C : ((p : ℂ) + 1) ≠ 0 := by
    have : ((p + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa [Nat.cast_add, Nat.cast_one] using this
  have hdef0 := (one_step_gram_and_energy_defect_b18 p M c hp2 hcop2M hcoppM φ₀ hφ₀).2 f
  have hdef1 := (one_step_gram_and_energy_defect_b18 p M c hp2 hcop2M hcoppM φ₁ hφ₁).2 g
  have hE0sq : E₀ ^ 2 = l2SqNorm M (fun m => f m - φ₀ * sigmaShiftOp p M c hcoppM f m) := l2Norm_sq_b18 M _
  have hE1sq : E₁ ^ 2 = l2SqNorm M (fun m => g m - φ₁ * sigmaShiftOp p M c hcoppM g m) := l2Norm_sq_b18 M _
  have h2step : l2SqNorm M (normScalarOp p M c hcoppM φ₁ g) =
      l2SqNorm M f - ((p : ℝ) / ((p : ℝ) + 1) ^ 2) * (E₀ ^ 2 + E₁ ^ 2) := by
    rw [hdef1, hdef0, ← hE0sq, ← hE1sq]; ring
  refine ⟨h2step, ?_⟩
  -- Express `g n = f (2n) - (1/(p+1)) * h n` where `h n = f (2n) - φ₀ f (σ (2n))` has `‖h‖₂ = E₀`!
  let h : ZMod M → ℂ := fun n => f (2 * n) - φ₀ * sigmaShiftOp p M c hcoppM f (2 * n)
  have hh_norm : l2Norm M h = E₀ :=
    l2Norm_comp_equiv_b18 M (mulTwoPerm_b18 M hcop2M) (fun m => f m - φ₀ * sigmaShiftOp p M c hcoppM f m)
  have hg_split : ∀ n : ZMod M, g n = f (2 * n) - (1 / ((p : ℂ) + 1)) * h n := fun n => by
    dsimp only [g, h, normScalarOp, scalarOp, sigmaShiftOp, sigmaMap]
    field_simp [hpC, hp1C]; ring
  -- Compare `f(2n) - φ₁ f(σ₂(2n))` with `g(n) - φ₁ g(σ(n))`!
  have hD_sig : ∀ n : ZMod M, 2 * sigmaMap p M c hcoppM n = sigma2Map p M c hcoppM (2 * n) := fun n => by
    unfold sigmaMap sigma2Map; ring
  have hstep_sig2 : l2Norm M (fun m => f m - φ₁ * f (sigma2Map p M c hcoppM m)) ≤
      E₁ + (2 / ((p : ℝ) + 1)) * E₀ := by
    have hnorm_eq : l2Norm M (fun m => f m - φ₁ * f (sigma2Map p M c hcoppM m)) =
        l2Norm M (fun n => f (2 * n) - φ₁ * f (sigma2Map p M c hcoppM (2 * n))) :=
      (l2Norm_comp_equiv_b18 M (mulTwoPerm_b18 M hcop2M) (fun m => f m - φ₁ * f (sigma2Map p M c hcoppM m))).symm
    rw [hnorm_eq]
    have hsplit : (fun n => f (2 * n) - φ₁ * f (sigma2Map p M c hcoppM (2 * n))) =
        (fun n => (g n - φ₁ * sigmaShiftOp p M c hcoppM g n) +
          (1 / ((p : ℂ) + 1)) * (h n - φ₁ * sigmaShiftOp p M c hcoppM h n)) := by
      ext n
      unfold sigmaShiftOp
      rw [hg_split n, hg_split (sigmaMap p M c hcoppM n), hD_sig n]; ring
    rw [hsplit]
    have htri := l2Norm_add_le_b18 M (fun n => g n - φ₁ * sigmaShiftOp p M c hcoppM g n)
      (fun n => (1 / ((p : ℂ) + 1)) * (h n - φ₁ * sigmaShiftOp p M c hcoppM h n))
    have hscale : l2Norm M (fun n => (1 / ((p : ℂ) + 1)) * (h n - φ₁ * sigmaShiftOp p M c hcoppM h n)) =
        (1 / ((p : ℝ) + 1)) * l2Norm M (fun n => h n - φ₁ * sigmaShiftOp p M c hcoppM h n) := by
      rw [l2Norm_scale_b18]
      congr 1
      have hrew : (1 : ℂ) / ((p : ℂ) + 1) = ((1 / ((p : ℝ) + 1) : ℝ) : ℂ) := by push_cast; ring
      rw [hrew, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h2h : l2Norm M (fun n => h n - φ₁ * sigmaShiftOp p M c hcoppM h n) ≤ 2 * E₀ := by
      have hsub := l2Norm_sub_le_b18 M h (fun n => φ₁ * sigmaShiftOp p M c hcoppM h n)
      have hsc := l2Norm_scale_b18 M φ₁ (sigmaShiftOp p M c hcoppM h)
      have hsh : l2Norm M (sigmaShiftOp p M c hcoppM h) = l2Norm M h :=
        l2Norm_comp_equiv_b18 M (sigmaPerm_b18 p M c hcoppM) h
      rw [hsc, hφ₁, one_mul, hsh, hh_norm] at hsub
      linarith
    have hmul := mul_le_mul_of_nonneg_left h2h (by positivity : (0 : ℝ) ≤ 1 / ((p : ℝ) + 1))
    have hE1_eq : l2Norm M (fun n => g n - φ₁ * sigmaShiftOp p M c hcoppM g n) = E₁ := rfl
    have h2p : 1 / ((p : ℝ) + 1) * (2 * E₀) = 2 / ((p : ℝ) + 1) * E₀ := by ring
    rw [hscale, hE1_eq] at htri
    linarith
  -- Commutator identity: `σ(m - c) = σ₂(m)` ⇒ `f(m) - φ₁ φ̄₀ f(m - c) = (f(m) - φ₁ f(σ₂ m)) - φ₁ φ̄₀ (f(m - c) - φ₀ f(σ(m - c)))`!
  have hcomm_sig : ∀ m : ZMod M, sigmaMap p M c hcoppM (m - (c : ZMod M)) = sigma2Map p M c hcoppM m := fun m => by
    unfold sigmaMap sigma2Map; ring
  have hφ₀_mul : star φ₀ * φ₀ = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj', hφ₀]; norm_num
  have hcomm_pt : (fun m => f m - (φ₁ * star φ₀) * f (m - (c : ZMod M))) =
      (fun m => (f m - φ₁ * f (sigma2Map p M c hcoppM m)) -
        (φ₁ * star φ₀) * (f (m - (c : ZMod M)) - φ₀ * sigmaShiftOp p M c hcoppM f (m - (c : ZMod M)))) := by
    ext m
    unfold sigmaShiftOp
    rw [hcomm_sig m]
    calc f m - (φ₁ * star φ₀) * f (m - (c : ZMod M))
        = (f m - φ₁ * f (sigma2Map p M c hcoppM m)) -
            (φ₁ * star φ₀) * f (m - (c : ZMod M)) +
            φ₁ * (star φ₀ * φ₀) * f (sigma2Map p M c hcoppM m) := by rw [hφ₀_mul]; ring
      _ = _ := by ring
  have hnorm_comm : l2Norm M (fun m => f m - (φ₁ * star φ₀) * f (m - (c : ZMod M))) ≤
      E₁ + (((p : ℝ) + 3) / ((p : ℝ) + 1)) * E₀ := by
    rw [hcomm_pt]
    have htri := l2Norm_sub_le_b18 M (fun m => f m - φ₁ * f (sigma2Map p M c hcoppM m))
      (fun m => (φ₁ * star φ₀) * (f (m - (c : ZMod M)) - φ₀ * sigmaShiftOp p M c hcoppM f (m - (c : ZMod M))))
    have hsc : l2Norm M (fun m => (φ₁ * star φ₀) *
          (f (m - (c : ZMod M)) - φ₀ * sigmaShiftOp p M c hcoppM f (m - (c : ZMod M)))) = E₀ := by
      rw [l2Norm_scale_b18, norm_mul, hφ₁, norm_star, hφ₀, one_mul, one_mul]
      exact l2Norm_comp_equiv_b18 M (Equiv.subRight (c : ZMod M))
        (fun m => f m - φ₀ * sigmaShiftOp p M c hcoppM f m)
    rw [hsc] at htri
    have hcoeff : (2 / ((p : ℝ) + 1)) * E₀ + E₀ = (((p : ℝ) + 3) / ((p : ℝ) + 1)) * E₀ := by
      field_simp [ne_of_gt hp1_pos]; ring
    linarith
  -- Square via Cauchy–Schwarz: `(E₁ + b E₀)² ≤ (1 + b²)(E₀² + E₁²)` with `1 + ((p+3)/(p+1))² = 2(p² + 4p + 5)/(p+1)²`!
  have hsq1 : l2SqNorm M (fun m => f m - (φ₁ * star φ₀) * f (m - (c : ZMod M))) ≤
      (E₁ + (((p : ℝ) + 3) / ((p : ℝ) + 1)) * E₀) ^ 2 := by
    rw [← l2Norm_sq_b18]
    exact pow_le_pow_left₀ (l2Norm_nonneg_b18 M _) hnorm_comm 2
  set b : ℝ := ((p : ℝ) + 3) / ((p : ℝ) + 1)
  have hcs_2 : (E₁ + b * E₀) ^ 2 ≤ (1 + b ^ 2) * (E₀ ^ 2 + E₁ ^ 2) := by
    have hsq : 0 ≤ (b * E₁ - E₀) ^ 2 := sq_nonneg _
    nlinarith
  have h1b2 : 1 + b ^ 2 = 2 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5) / ((p : ℝ) + 1) ^ 2 := by
    dsimp only [b]; field_simp [ne_of_gt hp1_pos]; ring
  rw [h1b2] at hcs_2
  exact le_trans hsq1 hcs_2

/-- Lifting lemma in `ℤ`: for prime `q`, `m ≥ 1`, `q^m ∣ (a - 1) → q^(m+1) ∣ (a^q - 1)`. -/
private theorem int_pow_prime_lift_b18 (q : ℕ) (hq : Nat.Prime q) (a : ℤ) (m : ℕ) (hm : 1 ≤ m)
    (hdvd : (q : ℤ) ^ m ∣ (a - 1)) : (q : ℤ) ^ (m + 1) ∣ (a ^ q - 1) := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have hq_dvd_am1 : (q : ℤ) ∣ (a - 1) := dvd_trans (dvd_pow_self (q : ℤ) (by omega)) hdvd
  have ha1 : (a : ZMod q) = 1 := by
    have h0 : ((a - 1 : ℤ) : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hq_dvd_am1
    rw [Int.cast_sub, Int.cast_one] at h0
    exact sub_eq_zero.mp h0
  have hsum_dvd : (q : ℤ) ∣ ∑ i ∈ Finset.range q, a ^ i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp_rw [ha1, one_pow]
    simp
  have hgeom : (∑ i ∈ Finset.range q, a ^ i) * (a - 1) = a ^ q - 1 := geom_sum_mul a q
  rw [← hgeom, pow_succ', mul_comm ((q : ℤ)) ((q : ℤ) ^ m)]
  rw [mul_comm (∑ i ∈ Finset.range q, a ^ i) (a - 1)]
  exact mul_dvd_mul hdvd hsum_dvd

private theorem prime_power_lift_mod_b18 (p q d : ℕ) (hq : Nat.Prime q)
    (h1 : ((p : ZMod q) ^ d) = 1) :
    ∀ k : ℕ, 1 ≤ k → ((p : ZMod (q ^ k)) ^ (q ^ (k - 1) * d)) = 1 := by
  intro k hk
  have hdvd_ind : ∀ m : ℕ, 1 ≤ m → (q : ℤ) ^ m ∣ ((p : ℤ) ^ (q ^ (m - 1) * d) - 1) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        simp only [Nat.zero_add, Nat.sub_self, pow_zero, one_mul, pow_one]
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; rw [h1, sub_self]
      · have hm1 : 1 ≤ m := by omega
        have hih := ih hm1
        have hlift := int_pow_prime_lift_b18 q hq ((p : ℤ) ^ (q ^ (m - 1) * d)) m hm1 hih
        have hexp : q ^ m * d = (q ^ (m - 1) * d) * q := by
          have : q ^ m = q ^ (m - 1) * q := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
          rw [this]; ring
        rw [← pow_mul, ← hexp] at hlift
        simpa [Nat.add_sub_cancel] using hlift
  have hdvd := hdvd_ind k hk
  have h0 : (((p : ℤ) ^ (q ^ (k - 1) * d) - 1 : ℤ) : ZMod (q ^ k)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ (q ^ k)).mpr (by exact_mod_cast hdvd)
  push_cast at h0
  exact sub_eq_zero.mp h0

/-- `L`-point DFT along any order-`L` permutation orbit (`σ^[L] = id`), proving `[JX3A]`'s exact cosine gap! -/
private theorem perm_orbit_cosine_defect_b18 (M L : ℕ) [NeZero M] [NeZero L]
    (σ : Equiv.Perm (ZMod M)) (hσL : ∀ m : ZMod M, (σ^[L]) m = m)
    (φ : ℂ) (δ : ℝ)
    (hcos_lb : ∀ j : ZMod L, 2 - 2 * Real.cos δ ≤ ‖(1 : ℂ) - φ * charMod L j 1‖ ^ 2)
    (f : ZMod M → ℂ) :
    (2 - 2 * Real.cos δ) * l2SqNorm M f ≤ l2SqNorm M (fun m => f m - φ * f (σ m)) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hσ_mod : ∀ (m : ZMod M) (a b : ℕ), a % L = b % L → (σ^[a]) m = (σ^[b]) m := by
    intro m a b hmod
    have hred : ∀ n : ℕ, (σ^[n]) m = (σ^[n % L]) m := fun n => by
      have hdiv := (Nat.div_add_mod n L).symm
      conv_lhs => rw [hdiv, Function.iterate_add_apply]
      have hmul : ∀ t : ℕ, (σ^[L * t]) ((σ^[n % L]) m) = (σ^[n % L]) m := fun t => by
        induction t with
        | zero => simp
        | succ t iht =>
          rw [Nat.mul_succ, Function.iterate_add_apply, hσL, iht]
      exact hmul (n / L)
    rw [hred a, hred b, hmod]
  let G : ZMod M → ZMod L → ℂ := fun m r => f ((σ^[r.val]) m)
  have hG_step : ∀ (m : ZMod M) (r : ZMod L), G m (r + 1) = f (σ ((σ^[r.val]) m)) := by
    intro m r
    dsimp only [G]
    have hmod : (r + 1).val % L = (r.val + 1) % L := by
      have hv : ((r + 1).val : ZMod L) = ((r.val + 1 : ℕ) : ZMod L) := by
        simp
      rw [ZMod.natCast_eq_natCast_iff'] at hv
      exact hv
    rw [hσ_mod m (r + 1).val (r.val + 1) hmod, Function.iterate_succ_apply']
  have hper_m : ∀ m : ZMod M,
      (2 - 2 * Real.cos δ) * (∑ r : ZMod L, ‖G m r‖ ^ 2) ≤
        ∑ r : ZMod L, ‖G m r - φ * G m (r + 1)‖ ^ 2 := by
    intro m
    have hP1 := dft_parseval_b18 L (G m)
    have hP2 := dft_parseval_b18 L (fun r => G m r - φ * G m (r + 1))
    have hshift : ∀ j : ZMod L,
        dft_b18 L (fun r => G m r - φ * G m (r + 1)) j =
          (1 - φ * charMod L j 1) * dft_b18 L (G m) j := fun j => by
      have hrew : (fun r : ZMod L => G m r - φ * G m (r + 1)) =
          (fun r : ZMod L => G m r - φ * G m (r - (-1))) := by ext r; simp
      rw [hrew, dft_sub_scale_shift_b18, charMod_star_b18, neg_neg]
    have hineq : (2 - 2 * Real.cos δ) * (∑ j : ZMod L, ‖dft_b18 L (G m) j‖ ^ 2) ≤
        ∑ j : ZMod L, ‖dft_b18 L (fun r => G m r - φ * G m (r + 1)) j‖ ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro j _
      rw [hshift j, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (hcos_lb j) (sq_nonneg _)
    rw [hP1, hP2] at hineq
    unfold l2SqNorm at hineq
    nlinarith
  have hsum_m : (2 - 2 * Real.cos δ) * (∑ m : ZMod M, ∑ r : ZMod L, ‖G m r‖ ^ 2) ≤
      ∑ m : ZMod M, ∑ r : ZMod L, ‖G m r - φ * G m (r + 1)‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun m _ => hper_m m
  have hLHS : (∑ m : ZMod M, ∑ r : ZMod L, ‖G m r‖ ^ 2) = (L : ℝ) * l2SqNorm M f := by
    rw [Finset.sum_comm]
    have hr : ∀ r : ZMod L, (∑ m : ZMod M, ‖G m r‖ ^ 2) = l2SqNorm M f := fun r =>
      l2SqNorm_comp_equiv_b18 M (σ ^ r.val) f
    simp_rw [hr, Finset.sum_const, Finset.card_univ, ZMod.card L, nsmul_eq_mul]
  have hRHS : (∑ m : ZMod M, ∑ r : ZMod L, ‖G m r - φ * G m (r + 1)‖ ^ 2) =
      (L : ℝ) * l2SqNorm M (fun m => f m - φ * f (σ m)) := by
    rw [Finset.sum_comm]
    have hr : ∀ r : ZMod L, (∑ m : ZMod M, ‖G m r - φ * G m (r + 1)‖ ^ 2) =
        l2SqNorm M (fun m => f m - φ * f (σ m)) := fun r => by
      have hrew : ∀ m : ZMod M, ‖G m r - φ * G m (r + 1)‖ ^ 2 =
          ‖f ((σ ^ r.val) m) - φ * f (σ ((σ ^ r.val) m))‖ ^ 2 := fun m => by
        rw [hG_step m r]; rfl
      simp_rw [hrew]
      exact l2SqNorm_comp_equiv_b18 M (σ ^ r.val) (fun m => f m - φ * f (σ m))
    simp_rw [hr, Finset.sum_const, Finset.card_univ, ZMod.card L, nsmul_eq_mul]
  rw [hLHS, hRHS] at hsum_m
  nlinarith

/-- Mechanism A sharp converse witness at `q ∣ gcd(M, p - 1)` (reused in §1 and §2). -/
private theorem mechanism_a_sharp_witness_b18 (p M q : ℕ) [NeZero M] (c : ℤ)
    (hp2 : 2 ≤ p) (_hq3 : 3 ≤ q) (hqM : q ∣ M) (hqp1 : q ∣ (p - 1))
    (hcoppM : Nat.Coprime p M) :
    let φ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((M / q : ℕ) : ℤ) * c : ℂ) / (M : ℂ))
    ∃ f : ZMod M → ℂ, 0 < l2Norm M f ∧
      l2Norm M (scalarOp p M c hcoppM φ₀ f) = (((p : ℝ) + 1) / (p : ℝ)) * l2Norm M f ∧
      l2Norm M (normScalarOp p M c hcoppM (φ₀ ^ 2) (normScalarOp p M c hcoppM φ₀ f)) = l2Norm M f := by
  dsimp only
  set k : ZMod M := ((M / q : ℕ) : ZMod M)
  set φ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((M / q : ℕ) : ℤ) * c : ℂ) / (M : ℂ))
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by linarith
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp1C : ((p : ℂ) + 1) ≠ 0 := by
    have : ((p + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa [Nat.cast_add, Nat.cast_one] using this
  have hM_eq : q * (M / q) = M := Nat.mul_div_cancel' hqM
  have hkp : k * (p : ZMod M) = k := by
    rcases hqp1 with ⟨t, ht⟩
    have hp_eq : p = 1 + q * t := by omega
    rw [hp_eq]; push_cast
    have hkq0 : k * (q : ZMod M) = 0 := by
      dsimp only [k]
      rw [← Nat.cast_mul, mul_comm, hM_eq, ZMod.natCast_self]
    calc k * (1 + (q : ZMod M) * (t : ZMod M))
        = k + (k * (q : ZMod M)) * (t : ZMod M) := by ring
      _ = k := by rw [hkq0, zero_mul, add_zero]
  have hkup_inv : k * (((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) : ZMod M) = k := by
    let up : (ZMod M)ˣ := ZMod.unitOfCoprime p hcoppM
    have hup : (up : ZMod M) = (p : ZMod M) := by simp [up]
    calc k * ((up⁻¹ : (ZMod M)ˣ) : ZMod M)
        = (k * (up : ZMod M)) * ((up⁻¹ : (ZMod M)ˣ) : ZMod M) := by rw [hup, hkp]
      _ = k * ((up : ZMod M) * ((up⁻¹ : (ZMod M)ˣ) : ZMod M)) := by ring
      _ = k := by rw [Units.mul_inv, mul_one]
  have hφ₀_char : φ₀ = charMod M k (c : ZMod M) := by
    dsimp only [φ₀]
    rw [charMod_eq_exp_int_b18, ← Int.cast_mul]
    apply exp_two_pi_I_zmod_eq_b18 M
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hφt : ∀ t : ℕ, φ₀ ^ t = charMod M ((t : ZMod M) * k) (c : ZMod M) := by
    intro t
    rw [hφ₀_char]
    induction t with
    | zero => simp [charMod_zero_left_b18]
    | succ t ih =>
      rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, charMod_add_left_b18]
  have hstep_gen : ∀ (t : ℕ) (n : ZMod M),
      scalarOp p M c hcoppM (φ₀ ^ t) (charMod M ((t : ZMod M) * k)) n =
        (((p : ℂ) + 1) / (p : ℂ)) * charMod M ((2 * (t : ZMod M)) * k) n := by
    intro t n
    unfold scalarOp
    have h1 : charMod M ((t : ZMod M) * k) (2 * n) = charMod M ((2 * (t : ZMod M)) * k) n := by
      unfold charMod; rw [show (t : ZMod M) * k * (2 * n) = (2 * (t : ZMod M)) * k * n by ring]
    have h2 : charMod M ((t : ZMod M) * k)
        ((((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * n - (c : ZMod M))) =
        charMod M ((t : ZMod M) * k) (2 * n - (c : ZMod M)) := by
      unfold charMod
      have hmul : (t : ZMod M) * k * ((((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * n - (c : ZMod M))) =
          (t : ZMod M) * k * (2 * n - (c : ZMod M)) := by
        calc (t : ZMod M) * k * ((((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * n - (c : ZMod M)))
            = (t : ZMod M) * (k * (((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) : ZMod M)) * (2 * n - (c : ZMod M)) := by ring
          _ = (t : ZMod M) * k * (2 * n - (c : ZMod M)) := by rw [hkup_inv]
      rw [hmul]
    have hcancel : φ₀ ^ t * charMod M ((t : ZMod M) * k) (2 * n - (c : ZMod M)) =
        charMod M ((2 * (t : ZMod M)) * k) n := by
      rw [hφt t, ← charMod_add_right_b18, show (c : ZMod M) + (2 * n - (c : ZMod M)) = 2 * n by ring, h1]
    rw [h1, h2]
    calc charMod M ((2 * (t : ZMod M)) * k) n +
            φ₀ ^ t / (p : ℂ) * charMod M ((t : ZMod M) * k) (2 * n - (c : ZMod M))
        = charMod M ((2 * (t : ZMod M)) * k) n +
            (1 / (p : ℂ)) * (φ₀ ^ t * charMod M ((t : ZMod M) * k) (2 * n - (c : ZMod M))) := by ring
      _ = charMod M ((2 * (t : ZMod M)) * k) n + (1 / (p : ℂ)) * charMod M ((2 * (t : ZMod M)) * k) n := by
            rw [hcancel]
      _ = (((p : ℂ) + 1) / (p : ℂ)) * charMod M ((2 * (t : ZMod M)) * k) n := by
            field_simp [hpC]
  let f : ZMod M → ℂ := charMod M k
  have hf_sq : ∀ r : ZMod M, l2SqNorm M (charMod M r) = (M : ℝ) := fun r => by
    unfold l2SqNorm
    simp_rw [charMod_norm_b18, one_pow, Finset.sum_const, Finset.card_univ, ZMod.card M, nsmul_eq_mul, mul_one]
  have hf_norm : ∀ r : ZMod M, l2Norm M (charMod M r) = Real.sqrt (M : ℝ) := fun r => by
    unfold l2Norm; rw [hf_sq]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  refine ⟨f, ?_, ?_, ?_⟩
  · dsimp only [f]; rw [hf_norm]; exact Real.sqrt_pos.mpr hM_pos
  · have hC1 : scalarOp p M c hcoppM φ₀ f =
        fun n => (((p : ℂ) + 1) / (p : ℂ)) * charMod M (2 * k) n := by
      ext n
      have h := hstep_gen 1 n
      simp only [pow_one, Nat.cast_one, one_mul, mul_one] at h
      exact h
    rw [hC1, l2Norm_scale_b18, hf_norm, show f = charMod M k from rfl, hf_norm]
    congr 1
    have hrew : (((p : ℂ) + 1) / (p : ℂ)) = ((((p : ℝ) + 1) / (p : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [hrew, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  · have hT1 : normScalarOp p M c hcoppM φ₀ f = charMod M (2 * k) := by
      ext n
      unfold normScalarOp
      have h := hstep_gen 1 n
      simp only [pow_one, Nat.cast_one, one_mul, mul_one] at h
      dsimp only [f]; rw [h]; field_simp [hpC, hp1C]
    have hT2 : normScalarOp p M c hcoppM (φ₀ ^ 2) (charMod M (2 * k)) = charMod M (4 * k) := by
      ext n
      unfold normScalarOp
      have h := hstep_gen 2 n
      simp only [Nat.cast_ofNat] at h
      rw [h]; field_simp [hpC, hp1C]
      congr 2; ring
    rw [hT1, hT2, hf_norm, show f = charMod M k from rfl, hf_norm]

/-- Single-mode orthogonal complement Poincaré bound (core of `2D_{z≠0}` and `3D_{ξ≠0}`). -/
private theorem single_mode_poincare_bound_b18 (p M : ℕ) [NeZero M] (c : ℤ)
    (hp2 : 2 ≤ p) (hM2 : 2 ≤ M)
    (hcop2M : Nat.Coprime 2 M) (hcoppM : Nat.Coprime p M)
    (hcoppm1M : Nat.Coprime (p - 1) M) (hcopcM : Nat.Coprime c.natAbs M)
    (φ₀ φ₁ : ℂ) (hφ₀ : ‖φ₀‖ = 1) (hφ₁ : ‖φ₁‖ = 1)
    (ξ : ZMod M) (hξ : ξ ≠ 0)
    (hμ : φ₁ * star φ₀ = Complex.exp (2 * Real.pi * Complex.I * (ξ.val : ℂ) / (M : ℂ)))
    (f : ZMod M → ℂ) :
    l2SqNorm M (normScalarOp p M c hcoppM φ₁ (normScalarOp p M c hcoppM φ₀ f)) ≤
      (1 - (2 * (p : ℝ) / (7 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5))) * Real.sin (Real.pi / (M : ℝ)) ^ 2) *
        l2SqNorm M f := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by linarith
  have hsin_sq_le1 : Real.sin (Real.pi / (M : ℝ)) ^ 2 ≤ 1 := by
    have := Real.sin_sq_add_cos_sq (Real.pi / (M : ℝ))
    nlinarith [sq_nonneg (Real.cos (Real.pi / (M : ℝ)))]
  have h2step := two_step_commutator_energy_bound_b18 p M c hp2 hcop2M hcoppM φ₀ φ₁ hφ₀ hφ₁ f
  set E₀ : ℝ := l2Norm M (fun m => f m - φ₀ * sigmaShiftOp p M c hcoppM f m)
  set E₁ : ℝ := l2Norm M (fun m => normScalarOp p M c hcoppM φ₀ f m -
    φ₁ * sigmaShiftOp p M c hcoppM (normScalarOp p M c hcoppM φ₀ f) m)
  -- Determine the unique vanishing frequency `k₀ = ξ * c⁻¹` of `1 - (φ₁ φ̄₀) star(e_M(k c))`!
  have hc_unit : IsUnit (c : ZMod M) := isUnit_intCast_of_coprime_b18 M c hcopcM
  rcases hc_unit with ⟨uc, huc⟩
  set k₀ : ZMod M := ξ * ((uc⁻¹ : (ZMod M)ˣ) : ZMod M)
  have hk₀_ne : k₀ ≠ 0 := by
    intro h0
    have hmul : k₀ * (uc : ZMod M) = 0 := by rw [h0, zero_mul]
    rw [show k₀ * (uc : ZMod M) = ξ by dsimp only [k₀]; rw [mul_assoc, Units.inv_mul, mul_one]] at hmul
    exact hξ hmul
  have hk₀c : k₀ * (c : ZMod M) = ξ := by
    dsimp only [k₀]; rw [← huc, mul_assoc, Units.inv_mul, mul_one]
  -- Step A: Fourier lower bound on all modes `k ≠ k₀`:
  -- `4 sin²(π/M) * (∑_{k ≠ k₀} ‖f̂(k)‖²) ≤ M * ‖f - (φ₁ φ̄₀) S_{-c} f‖₂²`!
  have hperp_fourier : 4 * Real.sin (Real.pi / (M : ℝ)) ^ 2 *
      (∑ k ∈ Finset.univ.erase k₀, ‖dft_b18 M f k‖ ^ 2) ≤
      (M : ℝ) * l2SqNorm M (fun m => f m - (φ₁ * star φ₀) * f (m - (c : ZMod M))) := by
    rw [← dft_parseval_b18 M (fun m => f m - (φ₁ * star φ₀) * f (m - (c : ZMod M)))]
    have hsub : Finset.univ.erase k₀ ⊆ (Finset.univ : Finset (ZMod M)) := Finset.erase_subset _ _
    calc 4 * Real.sin (Real.pi / (M : ℝ)) ^ 2 * (∑ k ∈ Finset.univ.erase k₀, ‖dft_b18 M f k‖ ^ 2)
        = ∑ k ∈ Finset.univ.erase k₀, 4 * Real.sin (Real.pi / (M : ℝ)) ^ 2 * ‖dft_b18 M f k‖ ^ 2 := by
            rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ Finset.univ.erase k₀, ‖dft_b18 M (fun m => f m - (φ₁ * star φ₀) * f (m - (c : ZMod M))) k‖ ^ 2 := by
            apply Finset.sum_le_sum; intro k hk
            have hk_ne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
            rw [dft_sub_scale_shift_b18, norm_mul, mul_pow]
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
            -- Compute `‖1 - (φ₁ φ̄₀) star(e_M(k c))‖² = 4 sin²(π (ξ - k c).val / M) ≥ 4 sin²(π/M)`!
            set r : ZMod M := ξ - k * (c : ZMod M)
            have hr_ne : r ≠ 0 := by
              intro hr0
              have heq : k * (c : ZMod M) = ξ := (sub_eq_zero.mp hr0).symm
              apply hk_ne
              calc k = (k * (uc : ZMod M)) * ((uc⁻¹ : (ZMod M)ˣ) : ZMod M) := by
                      rw [mul_assoc, Units.mul_inv, mul_one]
                _ = ξ * ((uc⁻¹ : (ZMod M)ˣ) : ZMod M) := by rw [huc, heq]
                _ = k₀ := rfl
            have hr_pos : 1 ≤ r.val := Nat.succ_le_of_lt
              (Nat.pos_of_ne_zero fun h0 => hr_ne (by rw [← ZMod.natCast_zmod_val r, h0]; simp))
            have hr_lt : r.val < M := ZMod.val_lt r
            have hphase : (φ₁ * star φ₀) * star (charMod M k (c : ZMod M)) =
                Complex.exp (((2 * Real.pi * (r.val : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I) := by
              rw [hμ, charMod_star_b18, charMod_eq_exp_int_b18, ← Complex.exp_add]
              have hsum : 2 * Real.pi * Complex.I * (ξ.val : ℂ) / (M : ℂ) +
                  2 * Real.pi * Complex.I * ((k.val * (-(c : ZMod M)).val : ℤ) : ℂ) / (M : ℂ) =
                  2 * Real.pi * Complex.I * (((ξ.val : ℤ) + (k.val * (-(c : ZMod M)).val : ℤ) : ℤ) : ℂ) / (M : ℂ) := by
                push_cast; ring
              rw [hsum]
              have hr_arg : (((2 * Real.pi * (r.val : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I) =
                  2 * Real.pi * Complex.I * ((r.val : ℤ) : ℂ) / (M : ℂ) := by push_cast; ring
              rw [hr_arg]
              apply exp_two_pi_I_zmod_eq_b18 M
              push_cast
              simp [r, sub_eq_add_neg]
            rw [hphase, norm_one_sub_exp_I_sq_b18]
            have hhalf : 2 * Real.pi * (r.val : ℝ) / (M : ℝ) / 2 = Real.pi * (r.val : ℝ) / (M : ℝ) := by ring
            rw [hhalf]
            exact mul_le_mul_of_nonneg_left (sin_sq_pi_div_le_b18 M r.val hM2 hr_pos hr_lt) (by norm_num)
      _ ≤ ∑ k : ZMod M, ‖dft_b18 M (fun m => f m - (φ₁ * star φ₀) * f (m - (c : ZMod M))) k‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  -- Step B: Frequency shift under `U_σ`: `⟨e_{k₀}, f - φ₀ U_σ f⟩ = f̂(k₀) - φ₀ * (phase) * f̂(p k₀)` with `p k₀ ≠ k₀`!
  have hpk₀_ne : (p : ZMod M) * k₀ ≠ k₀ := by
    intro heq
    have hdiff : ((p - 1 : ℕ) : ZMod M) * k₀ = 0 := by
      have hp1 : ((p - 1 : ℕ) : ZMod M) = (p : ZMod M) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      rw [hp1, sub_mul, one_mul, heq, sub_self]
    let upm1 : (ZMod M)ˣ := ZMod.unitOfCoprime (p - 1) hcoppm1M
    have hupm1 : (upm1 : ZMod M) = ((p - 1 : ℕ) : ZMod M) := by simp [upm1]
    have hmul : ((upm1⁻¹ : (ZMod M)ˣ) : ZMod M) * ((upm1 : ZMod M) * k₀) = 0 := by
      rw [hupm1, hdiff, mul_zero]
    rw [← mul_assoc, Units.inv_mul, one_mul] at hmul
    exact hk₀_ne hmul
  have hmode_bound : ‖dft_b18 M f k₀‖ ≤ Real.sqrt (M : ℝ) * E₀ + ‖dft_b18 M f ((p : ZMod M) * k₀)‖ := by
    have hinner : l2Inner M (charMod M k₀) (fun m => f m - φ₀ * sigmaShiftOp p M c hcoppM f m) =
        dft_b18 M f k₀ - φ₀ * star (charMod M k₀ (c : ZMod M)) * dft_b18 M f ((p : ZMod M) * k₀) := by
      unfold l2Inner dft_b18 sigmaShiftOp
      have hsub : ∑ n : ZMod M, star (charMod M k₀ n) * (f n - φ₀ * f (sigmaMap p M c hcoppM n)) =
          (∑ n : ZMod M, star (charMod M k₀ n) * f n) -
            φ₀ * (∑ n : ZMod M, star (charMod M k₀ n) * f (sigmaMap p M c hcoppM n)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro n _; ring
      rw [hsub]
      congr 1
      have heq := Fintype.sum_equiv (sigmaPerm_b18 p M c hcoppM)
        (fun n => star (charMod M k₀ n) * f (sigmaMap p M c hcoppM n))
        (fun y => star (charMod M k₀ (sigmaInvMap p M c y)) * f y)
        (fun n => by
          dsimp only [sigmaPerm_b18, Equiv.coe_fn_mk]
          have hinv : sigmaInvMap p M c (sigmaMap p M c hcoppM n) = n :=
            (sigmaPerm_b18 p M c hcoppM).left_inv n
          rw [hinv])
      rw [heq, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y _
      unfold sigmaInvMap
      rw [charMod_add_right_b18, star_mul]
      have hmul_k : charMod M k₀ ((p : ZMod M) * y) = charMod M ((p : ZMod M) * k₀) y := by
        unfold charMod; rw [show k₀ * ((p : ZMod M) * y) = (p : ZMod M) * k₀ * y by ring]
      rw [hmul_k]; ring
    have hcs := l2Inner_cauchy_schwarz_b18 M (charMod M k₀) (fun m => f m - φ₀ * sigmaShiftOp p M c hcoppM f m)
    have hnorm_e : l2Norm M (charMod M k₀) = Real.sqrt (M : ℝ) := by
      unfold l2Norm l2SqNorm
      simp_rw [charMod_norm_b18, one_pow, Finset.sum_const, Finset.card_univ, ZMod.card M, nsmul_eq_mul, mul_one]
    rw [hinner, hnorm_e] at hcs
    have htri : ‖dft_b18 M f k₀‖ ≤
        ‖dft_b18 M f k₀ - φ₀ * star (charMod M k₀ (c : ZMod M)) * dft_b18 M f ((p : ZMod M) * k₀)‖ +
        ‖φ₀ * star (charMod M k₀ (c : ZMod M)) * dft_b18 M f ((p : ZMod M) * k₀)‖ := by
      calc ‖dft_b18 M f k₀‖
          = ‖(dft_b18 M f k₀ - φ₀ * star (charMod M k₀ (c : ZMod M)) * dft_b18 M f ((p : ZMod M) * k₀)) +
              φ₀ * star (charMod M k₀ (c : ZMod M)) * dft_b18 M f ((p : ZMod M) * k₀)‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
    have hterm2 : ‖φ₀ * star (charMod M k₀ (c : ZMod M)) * dft_b18 M f ((p : ZMod M) * k₀)‖ =
        ‖dft_b18 M f ((p : ZMod M) * k₀)‖ := by
      rw [norm_mul, norm_mul, hφ₀, norm_star, charMod_norm_b18, one_mul, one_mul]
    rw [hterm2] at htri
    linarith
  -- Step C: Combine `‖f̂(k₀)‖² ≤ 2 M E₀² + 2 ‖f̂(p k₀)‖² ≤ 2 M E₀² + 2 ∑_{k ≠ k₀} ‖f̂(k)‖²`!
  set S_perp : ℝ := ∑ k ∈ Finset.univ.erase k₀, ‖dft_b18 M f k‖ ^ 2
  have hpk₀_le : ‖dft_b18 M f ((p : ZMod M) * k₀)‖ ^ 2 ≤ S_perp :=
    Finset.single_le_sum (f := fun k => ‖dft_b18 M f k‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_erase.mpr ⟨hpk₀_ne, Finset.mem_univ _⟩)
  have hk₀_sq : ‖dft_b18 M f k₀‖ ^ 2 ≤ 2 * (M : ℝ) * E₀ ^ 2 + 2 * S_perp := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hmode_bound 2
    have h2 : (Real.sqrt (M : ℝ) * E₀ + ‖dft_b18 M f ((p : ZMod M) * k₀)‖) ^ 2 ≤
        2 * (Real.sqrt (M : ℝ) * E₀) ^ 2 + 2 * ‖dft_b18 M f ((p : ZMod M) * k₀)‖ ^ 2 := by
      nlinarith [sq_nonneg (Real.sqrt (M : ℝ) * E₀ - ‖dft_b18 M f ((p : ZMod M) * k₀)‖)]
    have h3 : (Real.sqrt (M : ℝ) * E₀) ^ 2 = (M : ℝ) * E₀ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hM_pos.le]
    nlinarith
  have htot : (M : ℝ) * l2SqNorm M f = ‖dft_b18 M f k₀‖ ^ 2 + S_perp := by
    rw [← dft_parseval_b18 M f]
    exact (Finset.add_sum_erase Finset.univ (fun k => ‖dft_b18 M f k‖ ^ 2) (Finset.mem_univ k₀)).symm
  have hcomb : 4 * Real.sin (Real.pi / (M : ℝ)) ^ 2 * ((M : ℝ) * l2SqNorm M f) ≤
      (M : ℝ) * ((14 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5) / ((p : ℝ) + 1) ^ 2) * (E₀ ^ 2 + E₁ ^ 2)) := by
    have hS_bd : 4 * Real.sin (Real.pi / (M : ℝ)) ^ 2 * S_perp ≤
        (M : ℝ) * ((2 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5) / ((p : ℝ) + 1) ^ 2) * (E₀ ^ 2 + E₁ ^ 2)) :=
      le_trans hperp_fourier (mul_le_mul_of_nonneg_left h2step.2 hM_pos.le)
    have hE0_bd : 4 * Real.sin (Real.pi / (M : ℝ)) ^ 2 * (2 * (M : ℝ) * E₀ ^ 2) ≤
        (M : ℝ) * (8 * (E₀ ^ 2 + E₁ ^ 2)) := by
      have hnn : 0 ≤ 2 * (M : ℝ) * E₀ ^ 2 := by positivity
      have h1 : 4 * Real.sin (Real.pi / (M : ℝ)) ^ 2 * (2 * (M : ℝ) * E₀ ^ 2) ≤
          4 * 1 * (2 * (M : ℝ) * E₀ ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsin_sq_le1 (by norm_num)) hnn
      have h2 : 0 ≤ (M : ℝ) * E₁ ^ 2 := by positivity
      nlinarith
    have hpoly : 8 + 3 * (2 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5) / ((p : ℝ) + 1) ^ 2) ≤
        14 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5) / ((p : ℝ) + 1) ^ 2 := by
      rw [le_div_iff₀ (pow_pos hp1_pos 2)]
      have hrew : (8 + 3 * (2 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5) / ((p : ℝ) + 1) ^ 2)) * ((p : ℝ) + 1) ^ 2 =
          8 * ((p : ℝ) + 1) ^ 2 + 6 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5) := by
        field_simp [ne_of_gt hp1_pos]; ring
      rw [hrew]; nlinarith
    have hM_E : 0 ≤ (M : ℝ) * (E₀ ^ 2 + E₁ ^ 2) := by positivity
    have hsin_nn : 0 ≤ 4 * Real.sin (Real.pi / (M : ℝ)) ^ 2 := by positivity
    have hstep1 : 4 * Real.sin (Real.pi / (M : ℝ)) ^ 2 * ((M : ℝ) * l2SqNorm M f) ≤
        4 * Real.sin (Real.pi / (M : ℝ)) ^ 2 * (2 * (M : ℝ) * E₀ ^ 2 + 3 * S_perp) :=
      mul_le_mul_of_nonneg_left (by linarith) hsin_nn
    have hstep2 : 4 * Real.sin (Real.pi / (M : ℝ)) ^ 2 * (2 * (M : ℝ) * E₀ ^ 2 + 3 * S_perp) ≤
        (M : ℝ) * (8 + 3 * (2 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5) / ((p : ℝ) + 1) ^ 2)) * (E₀ ^ 2 + E₁ ^ 2) := by
      linarith
    have hstep3 : (M : ℝ) * (8 + 3 * (2 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5) / ((p : ℝ) + 1) ^ 2)) * (E₀ ^ 2 + E₁ ^ 2) ≤
        (M : ℝ) * (14 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5) / ((p : ℝ) + 1) ^ 2) * (E₀ ^ 2 + E₁ ^ 2) := by
      have := mul_le_mul_of_nonneg_right hpoly hM_E
      nlinarith
    nlinarith
  -- Divide by `M > 0` and substitute `h2step.1`!
  have hcomb' : 4 * Real.sin (Real.pi / (M : ℝ)) ^ 2 * l2SqNorm M f ≤
      (14 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5) / ((p : ℝ) + 1) ^ 2) * (E₀ ^ 2 + E₁ ^ 2) := by
    nlinarith
  have hD_pos : (0 : ℝ) < 7 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5) := by positivity
  have hkey : (2 * (p : ℝ) / (7 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5))) * Real.sin (Real.pi / (M : ℝ)) ^ 2 * l2SqNorm M f ≤
      ((p : ℝ) / ((p : ℝ) + 1) ^ 2) * (E₀ ^ 2 + E₁ ^ 2) := by
    have hfac : 0 < (p : ℝ) / (14 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5)) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hcomb' hfac.le
    have hL : (p : ℝ) / (14 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5)) * (4 * Real.sin (Real.pi / (M : ℝ)) ^ 2 * l2SqNorm M f) =
        (2 * (p : ℝ) / (7 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5))) * Real.sin (Real.pi / (M : ℝ)) ^ 2 * l2SqNorm M f := by
      field_simp [ne_of_gt hD_pos]; ring
    have hR : (p : ℝ) / (14 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5)) *
        ((14 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5) / ((p : ℝ) + 1) ^ 2) * (E₀ ^ 2 + E₁ ^ 2)) =
        ((p : ℝ) / ((p : ℝ) + 1) ^ 2) * (E₀ ^ 2 + E₁ ^ 2) := by
      field_simp [ne_of_gt hD_pos, ne_of_gt hp1_pos]
    linarith
  rw [h2step.1]
  linarith

/-! ## §1 (`[JX3A]`): Exact `3`-Line Gram Identity & `1`-Step Prime-Power Spectral Gap -/

/-- **§1 (`[JX3A]`): Universal Exact `3`-Line Gram Identity, `1`-Step Prime-Power Cosine Spectral Gap, and Sharpness**.
1. **Exact Gram Identity & Energy Defect**: For **EVERY** `p ≥ 2`, `M ≥ 1` (`gcd(M, 2p) = 1`), `c : ℤ`, `‖φ‖ = 1`:
   `⟨C(φ) f, C(φ) g⟩ = (1 + 1/p²) ⟨f, g⟩ + (φ/p) ⟨f, U_σ g⟩ + (φ̄/p) ⟨f, U_{σ⁻¹} g⟩`
   and `‖T_φ f‖₂² = ‖f‖₂² - (p/(p+1)²) ‖f - φ U_σ f‖₂²`.
2. **Explicit `1`-Step Prime-Power Cosine Spectral Gap (`M = q^k`)**: For **EVERY** `p ≥ 2`, **EVERY** odd
   prime `q` with `Nat.Coprime q (2 * p * (p - 1))`, **EVERY** `k ≥ 1`, **EVERY** `c : ℤ`, and **EVERY**
   primitive phase `ξ : ℤ` (`Nat.Coprime ξ.natAbs q`): letting `d := orderOf (ZMod.unitOfCoprime p hcop_pq)`,
   `‖C_{p, q^k}(e^{2π i ξ / q^k}) f‖₂ ≤ √(1 + 1/p² + (2/p) cos(2π / (q^k · d))) · ‖f‖₂`
   with `√(1 + 1/p² + (2/p) cos(2π / (q^k · d))) < (p + 1) / p` strictly!
3. **Exact Sharpness Witness at Mechanism A Lock**: When `q ≥ 3, q ∣ M, q ∣ (p - 1)`, there exists `f ≠ 0`
   attaining `‖C(φ₀) f‖₂ = ((p + 1) / p) ‖f‖₂` with zero `1`-step spectral gap! -/
theorem universal_exact_gram_identity_and_one_step_prime_power_spectral_gap :
    (∀ (p M : ℕ) [NeZero M] (c : ℤ), 2 ≤ p → Nat.Coprime 2 M → ∀ (hcoppM : Nat.Coprime p M)
      (φ : ℂ), ‖φ‖ = 1 →
      (∀ f g : ZMod M → ℂ,
        l2Inner M (scalarOp p M c hcoppM φ f) (scalarOp p M c hcoppM φ g) =
          (1 + 1 / (p : ℂ) ^ 2) * l2Inner M f g +
          (φ / (p : ℂ)) * l2Inner M f (sigmaShiftOp p M c hcoppM g) +
          (star φ / (p : ℂ)) * l2Inner M f (sigmaInvShiftOp p M c g)) ∧
      (∀ f : ZMod M → ℂ,
        l2SqNorm M (normScalarOp p M c hcoppM φ f) =
          l2SqNorm M f - ((p : ℝ) / ((p : ℝ) + 1) ^ 2) *
            l2SqNorm M (fun m => f m - φ * sigmaShiftOp p M c hcoppM f m))) ∧
    (∀ (p q k : ℕ) [Fact (Nat.Prime q)] [NeZero (q ^ k)] (c ξ : ℤ),
      2 ≤ p → 1 ≤ k → ∀ (hcopq : Nat.Coprime q (2 * p * (p - 1))), Nat.Coprime ξ.natAbs q →
      let hcop_pq : Nat.Coprime p q := (hcopq.coprime_dvd_right
        (dvd_mul_of_dvd_left (dvd_mul_left p 2) (p - 1))).symm
      let hcop_pM : Nat.Coprime p (q ^ k) := hcop_pq.pow_right k
      let d : ℕ := orderOf (ZMod.unitOfCoprime p hcop_pq)
      let φ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) / ((q ^ k : ℕ) : ℂ))
      Real.sqrt (1 + 1 / (p : ℝ) ^ 2 + (2 / (p : ℝ)) * Real.cos (2 * Real.pi / (((q ^ k * d : ℕ) : ℝ)))) <
        ((p : ℝ) + 1) / (p : ℝ) ∧
      ∀ f : ZMod (q ^ k) → ℂ,
        l2Norm (q ^ k) (scalarOp p (q ^ k) c hcop_pM φ f) ≤
          Real.sqrt (1 + 1 / (p : ℝ) ^ 2 + (2 / (p : ℝ)) * Real.cos (2 * Real.pi / (((q ^ k * d : ℕ) : ℝ)))) *
            l2Norm (q ^ k) f) ∧
    (∀ (p M q : ℕ) [NeZero M] (c : ℤ),
      2 ≤ p → 3 ≤ q → q ∣ M → q ∣ (p - 1) → ∀ (hcoppM : Nat.Coprime p M),
      let φ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((M / q : ℕ) : ℤ) * c : ℂ) / (M : ℂ))
      ∃ f : ZMod M → ℂ, 0 < l2Norm M f ∧
        l2Norm M (scalarOp p M c hcoppM φ₀ f) = (((p : ℝ) + 1) / (p : ℝ)) * l2Norm M f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p M _ c hp2 hcop2M hcoppM φ hφ
    exact one_step_gram_and_energy_defect_b18 p M c hp2 hcop2M hcoppM φ hφ
  · intro p q k _ _ c ξ hp2 hk1 hcopq hcopξ
    have hq : Nat.Prime q := Fact.out
    have : NeZero q := ⟨hq.ne_zero⟩
    have hcop2q : Nat.Coprime 2 q := (hcopq.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right 2 p) (p - 1))).symm
    have hcop_pq : Nat.Coprime p q := (hcopq.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left p 2) (p - 1))).symm
    have hcop_pm1_q : Nat.Coprime (p - 1) q := (hcopq.coprime_dvd_right (dvd_mul_left (p - 1) (2 * p))).symm
    have hcop2M : Nat.Coprime 2 (q ^ k) := hcop2q.pow_right k
    have hcop_pM : Nat.Coprime p (q ^ k) := hcop_pq.pow_right k
    have hcop_pm1_M : Nat.Coprime (p - 1) (q ^ k) := hcop_pm1_q.pow_right k
    have hq3 : 3 ≤ q := by
      have hq2 := hq.two_le
      by_contra hlt
      have hq_eq2 : q = 2 := by omega
      subst hq_eq2
      have := hcop2q.gcd_eq_one
      norm_num at this
    set M : ℕ := q ^ k
    set upq : (ZMod q)ˣ := ZMod.unitOfCoprime p hcop_pq
    set d : ℕ := orderOf upq
    have hd_pos : 0 < d := orderOf_pos upq
    have hd_lt_q : d < q := by
      have hdvd : d ∣ Fintype.card (ZMod q)ˣ := orderOf_dvd_card
      have hcard_le : Fintype.card (ZMod q)ˣ ≤ q - 1 := by
        have hinj : Function.Injective (fun u : (ZMod q)ˣ => (⟨(u : ZMod q), by
            intro h0
            have h1 : (1 : ZMod q) = 0 := by
              calc (1 : ZMod q) = (u : ZMod q) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) := (Units.mul_inv u).symm
                _ = 0 := by rw [h0, zero_mul]
            exact one_ne_zero h1⟩ : {x : ZMod q // x ≠ 0})) := by
          intro u₁ u₂ h; exact Units.ext (congrArg Subtype.val h)
        have hle1 := Fintype.card_le_of_injective _ hinj
        have hcard_sub : Fintype.card {x : ZMod q // x ≠ 0} = q - 1 := by
          rw [Fintype.card_subtype_compl, ZMod.card q, Fintype.card_unique]
        omega
      have hd_le := Nat.le_of_dvd Fintype.card_pos hdvd
      omega
    have hcop_dq : Nat.Coprime d q := (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd_pos hd_lt_q)).symm
    set L : ℕ := q ^ (k - 1) * d
    have hL_pos : 0 < L := Nat.mul_pos (pow_pos hq.pos _) hd_pos
    have : NeZero L := ⟨by omega⟩
    have hMd_ge2 : 2 ≤ M * d := by
      have hM3 : 3 ≤ M := by
        calc 3 ≤ q := hq3
          _ = q ^ 1 := (pow_one q).symm
          _ ≤ q ^ k := Nat.pow_le_pow_right (by omega) hk1
      nlinarith
    -- Show `p^L = 1` in `ZMod M`, hence `σ^[L] = id` on `ZMod M`!
    have hpq_d : ((p : ZMod q) ^ d) = 1 := by
      have hu : (upq : ZMod q) = (p : ZMod q) := by simp [upq]
      rw [← hu, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
    have hpM_L : ((p : ZMod M) ^ L) = 1 := prime_power_lift_mod_b18 p q d hq hpq_d k hk1
    let σ : Equiv.Perm (ZMod M) := sigmaPerm_b18 p M c hcop_pM
    have hσL : ∀ m : ZMod M, (σ^[L]) m = m := by
      let upm1 : (ZMod M)ˣ := ZMod.unitOfCoprime (p - 1) hcop_pm1_M
      let upM : (ZMod M)ˣ := ZMod.unitOfCoprime p hcop_pM
      have hupM : (upM : ZMod M) = (p : ZMod M) := by simp [upM]
      have hupm1 : (upm1 : ZMod M) = (p : ZMod M) - 1 := by
        simp only [upm1, ZMod.coe_unitOfCoprime, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      let mStar : ZMod M := -(c : ZMod M) * ((upm1⁻¹ : (ZMod M)ˣ) : ZMod M)
      have hfix : σ mStar = mStar := by
        change ((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * (mStar - (c : ZMod M)) = mStar
        have hm_eq : mStar - (c : ZMod M) = (p : ZMod M) * mStar := by
          dsimp only [mStar]
          have h1 : (p : ZMod M) * (-(c : ZMod M) * ((upm1⁻¹ : (ZMod M)ˣ) : ZMod M)) -
              (-(c : ZMod M) * ((upm1⁻¹ : (ZMod M)ˣ) : ZMod M)) = -(c : ZMod M) := by
            calc (p : ZMod M) * (-(c : ZMod M) * ((upm1⁻¹ : (ZMod M)ˣ) : ZMod M)) -
                    (-(c : ZMod M) * ((upm1⁻¹ : (ZMod M)ˣ) : ZMod M))
                = -(c : ZMod M) * (((p : ZMod M) - 1) * ((upm1⁻¹ : (ZMod M)ˣ) : ZMod M)) := by ring
              _ = -(c : ZMod M) * ((upm1 : ZMod M) * ((upm1⁻¹ : (ZMod M)ˣ) : ZMod M)) := by rw [hupm1]
              _ = -(c : ZMod M) := by rw [Units.mul_inv, mul_one]
          linear_combination -h1
        rw [hm_eq, ← hupM, ← mul_assoc, Units.inv_mul, one_mul]
      have hiter : ∀ t m, (σ^[t]) m - mStar = (((upM⁻¹ : (ZMod M)ˣ) : ZMod M) ^ t) * (m - mStar) := by
        intro t
        induction t with
        | zero => intro m; simp
        | succ t ih =>
          intro m
          rw [Function.iterate_succ_apply', pow_succ']
          have hstep : ∀ x, σ x - mStar = ((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * (x - mStar) := fun x => by
            calc σ x - mStar = σ x - σ mStar := by rw [hfix]
              _ = ((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * (x - (c : ZMod M)) -
                  ((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * (mStar - (c : ZMod M)) := rfl
              _ = ((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * (x - mStar) := by ring
          rw [hstep, ih, mul_assoc]
      have hinvL : (((upM⁻¹ : (ZMod M)ˣ) : ZMod M) ^ L) = 1 := by
        have h1 : ((upM : ZMod M) ^ L) = 1 := by rw [hupM]; exact hpM_L
        calc (((upM⁻¹ : (ZMod M)ˣ) : ZMod M) ^ L)
            = (((upM⁻¹ : (ZMod M)ˣ) : ZMod M) ^ L) * ((upM : ZMod M) ^ L) := by rw [h1, mul_one]
          _ = (((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * (upM : ZMod M)) ^ L := (mul_pow _ _ L).symm
          _ = 1 := by rw [Units.inv_mul, one_pow]
      intro m
      have h := hiter L m
      rw [hinvL, one_mul] at h
      exact sub_left_inj.mp h
    set φ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) / (M : ℂ))
    have hφ_norm : ‖φ‖ = 1 := by
      dsimp only [φ]
      have harg : 2 * Real.pi * Complex.I * (ξ : ℂ) / (M : ℂ) =
          (((2 * Real.pi * (ξ : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hcos_lt : Real.cos (2 * Real.pi / ((M * d : ℕ) : ℝ)) < 1 := cos_two_pi_div_lt_one_b18 (M * d) hMd_ge2
    have hrad_nn : 0 ≤ 1 + 1 / (p : ℝ) ^ 2 + (2 / (p : ℝ)) * Real.cos (2 * Real.pi / ((M * d : ℕ) : ℝ)) := by
      have hge : -1 ≤ Real.cos (2 * Real.pi / ((M * d : ℕ) : ℝ)) := Real.neg_one_le_cos _
      have hsq : 0 ≤ (1 - 1 / (p : ℝ)) ^ 2 := sq_nonneg _
      have hexp : (1 - 1 / (p : ℝ)) ^ 2 = 1 + 1 / (p : ℝ) ^ 2 - 2 / (p : ℝ) := by ring
      have h2p : 0 < 2 / (p : ℝ) := by positivity
      nlinarith
    dsimp only
    constructor
    · -- Strict spectral gap `< (p + 1) / p`!
      have hlt_sq : 1 + 1 / (p : ℝ) ^ 2 + (2 / (p : ℝ)) * Real.cos (2 * Real.pi / ((M * d : ℕ) : ℝ)) <
          (((p : ℝ) + 1) / (p : ℝ)) ^ 2 := by
        have h2p : 0 < 2 / (p : ℝ) := by positivity
        have hexp : (((p : ℝ) + 1) / (p : ℝ)) ^ 2 = 1 + 1 / (p : ℝ) ^ 2 + (2 / (p : ℝ)) * 1 := by
          field_simp [ne_of_gt hp_pos]; ring
        rw [hexp]; nlinarith
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ((p : ℝ) + 1) / (p : ℝ))]
      exact Real.sqrt_lt_sqrt hrad_nn hlt_sq
    · -- Exact `1`-step singular value upper bound via `perm_orbit_cosine_defect_b18`!
      intro f
      have hcos_lb : ∀ j : ZMod L,
          2 - 2 * Real.cos (2 * Real.pi / ((M * d : ℕ) : ℝ)) ≤ ‖(1 : ℂ) - φ * charMod L j 1‖ ^ 2 := by
        intro j
        have hMd_eq : M * d = L * q := by
          dsimp only [M, L]
          have hqk : q ^ k = q ^ (k - 1) * q := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
          rw [hqk]; ring
        set num : ℤ := ξ * (d : ℤ) + (j.val : ℤ) * (q : ℤ)
        have hMd_ne : (M * d : ℕ) ≠ 0 := by omega
        have : NeZero (M * d) := ⟨hMd_ne⟩
        set rZ : ZMod (M * d) := (num : ZMod (M * d))
        have hrZ_ne : rZ ≠ 0 := by
          intro h0
          have hdvd_Md : ((M * d : ℕ) : ℤ) ∣ num := (ZMod.intCast_zmod_eq_zero_iff_dvd num (M * d)).mp h0
          have hq_dvd_Md : (q : ℤ) ∣ ((M * d : ℕ) : ℤ) := by
            rw [hMd_eq]; push_cast; exact dvd_mul_left _ _
          have hq_dvd_num : (q : ℤ) ∣ num := dvd_trans hq_dvd_Md hdvd_Md
          have hq_dvd_jq : (q : ℤ) ∣ (j.val : ℤ) * (q : ℤ) := dvd_mul_left _ _
          have hq_dvd_xid : (q : ℤ) ∣ ξ * (d : ℤ) := by
            have : ξ * (d : ℤ) = num - (j.val : ℤ) * (q : ℤ) := by dsimp only [num]; ring
            rw [this]; exact dvd_sub hq_dvd_num hq_dvd_jq
          have hq_dvd_nat : q ∣ ξ.natAbs * d := by
            have := Int.natAbs_dvd_natAbs.mpr hq_dvd_xid
            simpa [Int.natAbs_mul, Int.natAbs_natCast] using this
          rcases hq.dvd_mul.mp hq_dvd_nat with hqξ | hqd
          · have h1 := Nat.dvd_gcd hqξ (dvd_refl q)
            rw [hcopξ.gcd_eq_one] at h1; exact hq.not_dvd_one h1
          · have h1 := Nat.dvd_gcd hqd (dvd_refl q)
            rw [hcop_dq.gcd_eq_one] at h1; exact hq.not_dvd_one h1
        have hr_pos : 1 ≤ rZ.val := Nat.succ_le_of_lt
          (Nat.pos_of_ne_zero fun h0 => hrZ_ne (by rw [← ZMod.natCast_zmod_val rZ, h0]; simp))
        have hr_lt : rZ.val < M * d := ZMod.val_lt rZ
        have hphase : φ * charMod L j 1 =
            Complex.exp (((2 * Real.pi * (rZ.val : ℝ) / ((M * d : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) := by
          dsimp only [φ]
          rw [charMod_eq_exp_int_b18, ← Complex.exp_add]
          have h1L : ((1 : ZMod L).val : ZMod L) = 1 := ZMod.natCast_zmod_val 1
          have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
          have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
          have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
          have hMdC : ((M * d : ℕ) : ℂ) = (L : ℂ) * (q : ℂ) := by exact_mod_cast hMd_eq
          have harg1 : 2 * Real.pi * Complex.I * (ξ : ℂ) / (M : ℂ) +
              2 * Real.pi * Complex.I * ((j.val * (1 : ZMod L).val : ℤ) : ℂ) / (L : ℂ) =
              2 * Real.pi * Complex.I * (((ξ * (d : ℤ) + (j.val * (1 : ZMod L).val : ℤ) * (q : ℤ) : ℤ)) : ℂ) /
                ((M * d : ℕ) : ℂ) := by
            have hMdC2 : ((M * d : ℕ) : ℂ) = (M : ℂ) * (d : ℂ) := by push_cast; ring
            push_cast
            calc 2 * Real.pi * Complex.I * (ξ : ℂ) / (M : ℂ) +
                    2 * Real.pi * Complex.I * ((j.val : ℂ) * ((1 : ZMod L).val : ℂ)) / (L : ℂ)
                = 2 * Real.pi * Complex.I * ((ξ : ℂ) * (d : ℂ)) / ((M : ℂ) * (d : ℂ)) +
                    2 * Real.pi * Complex.I * (((j.val : ℂ) * ((1 : ZMod L).val : ℂ)) * (q : ℂ)) / ((L : ℂ) * (q : ℂ)) := by
                  field_simp [hM_ne, hL_ne, hd_ne, hq_ne]
              _ = 2 * Real.pi * Complex.I * ((ξ : ℂ) * (d : ℂ)) / ((M * d : ℕ) : ℂ) +
                    2 * Real.pi * Complex.I * (((j.val : ℂ) * ((1 : ZMod L).val : ℂ)) * (q : ℂ)) / ((M * d : ℕ) : ℂ) := by
                  rw [← hMdC2, ← hMdC]
              _ = 2 * Real.pi * Complex.I * ((ξ : ℂ) * (d : ℂ) + (j.val : ℂ) * ((1 : ZMod L).val : ℂ) * (q : ℂ)) /
                    ((M : ℂ) * (d : ℂ)) := by
                  rw [hMdC2]; ring
          rw [harg1]
          have hr_arg : (((2 * Real.pi * (rZ.val : ℝ) / ((M * d : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) =
              2 * Real.pi * Complex.I * ((rZ.val : ℤ) : ℂ) / ((M * d : ℕ) : ℂ) := by push_cast; ring
          rw [hr_arg]
          apply exp_two_pi_I_zmod_eq_b18 (M * d)
          push_cast
          rw [ZMod.natCast_zmod_val]
          dsimp only [rZ, num]
          push_cast
          congr 1
          have hL_dvd : (L : ℤ) ∣ (((1 : ZMod L).val : ℤ) - 1) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [h1L, sub_self]
          have hMd_dvd : ((M * d : ℕ) : ℤ) ∣
              ((j.val : ℤ) * (q : ℤ) - ((j.val : ℤ) * ((1 : ZMod L).val : ℤ)) * (q : ℤ)) := by
            rcases hL_dvd with ⟨t, ht⟩
            refine ⟨-(j.val : ℤ) * t, ?_⟩
            have hMdZ : ((M * d : ℕ) : ℤ) = (L : ℤ) * (q : ℤ) := by exact_mod_cast hMd_eq
            rw [hMdZ]; linear_combination -(j.val : ℤ) * (q : ℤ) * ht
          have heqZ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (M * d)).mpr hMd_dvd
          simpa [Int.cast_mul, Int.cast_natCast] using heqZ
        rw [hphase, norm_one_sub_exp_I_sq_b18]
        have h2cos : 2 - 2 * Real.cos (2 * Real.pi / ((M * d : ℕ) : ℝ)) =
            4 * Real.sin (Real.pi / ((M * d : ℕ) : ℝ)) ^ 2 := by
          have h := norm_one_sub_exp_I_sq_b18 (2 * Real.pi / ((M * d : ℕ) : ℝ))
          have h2 := norm_one_sub_exp_I_sq_cos_b18 (2 * Real.pi / ((M * d : ℕ) : ℝ))
          have hhalf : 2 * Real.pi / ((M * d : ℕ) : ℝ) / 2 = Real.pi / ((M * d : ℕ) : ℝ) := by ring
          rw [hhalf] at h; linarith
        rw [h2cos]
        have hhalf2 : 2 * Real.pi * (rZ.val : ℝ) / ((M * d : ℕ) : ℝ) / 2 =
            Real.pi * (rZ.val : ℝ) / ((M * d : ℕ) : ℝ) := by ring
        rw [hhalf2]
        exact mul_le_mul_of_nonneg_left (sin_sq_pi_div_le_b18 (M * d) rZ.val hMd_ge2 hr_pos hr_lt) (by norm_num)
      have hdef_lb := perm_orbit_cosine_defect_b18 M L σ hσL φ (2 * Real.pi / ((M * d : ℕ) : ℝ)) hcos_lb f
      have h1step := (one_step_gram_and_energy_defect_b18 p M c hp2 hcop2M hcop_pM φ hφ_norm).2 f
      -- Convert normalized `T_φ` back to `C_φ`!
      have hTC : l2SqNorm M (normScalarOp p M c hcop_pM φ f) =
          ((p : ℝ) / ((p : ℝ) + 1)) ^ 2 * l2SqNorm M (scalarOp p M c hcop_pM φ f) := by
        have hsc := l2SqNorm_scale_b18 M ((p : ℂ) / ((p : ℂ) + 1)) (scalarOp p M c hcop_pM φ f)
        have hnorm : ‖((p : ℂ) / ((p : ℂ) + 1))‖ = (p : ℝ) / ((p : ℝ) + 1) := by
          have hrew : ((p : ℂ) / ((p : ℂ) + 1)) = (((p : ℝ) / ((p : ℝ) + 1) : ℝ) : ℂ) := by push_cast; ring
          rw [hrew, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        rw [hnorm] at hsc
        exact hsc
      rw [hTC] at h1step
      have hC_sq : l2SqNorm M (scalarOp p M c hcop_pM φ f) ≤
          (1 + 1 / (p : ℝ) ^ 2 + (2 / (p : ℝ)) * Real.cos (2 * Real.pi / ((M * d : ℕ) : ℝ))) * l2SqNorm M f := by
        have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by linarith
        have hmul_eq : l2SqNorm M (scalarOp p M c hcop_pM φ f) =
            (((p : ℝ) + 1) / (p : ℝ)) ^ 2 * l2SqNorm M f -
              (1 / (p : ℝ)) * l2SqNorm M (fun m => f m - φ * sigmaShiftOp p M c hcop_pM f m) := by
          have h1 := congrArg (fun x => (((p : ℝ) + 1) / (p : ℝ)) ^ 2 * x) h1step
          have hL : (((p : ℝ) + 1) / (p : ℝ)) ^ 2 * (((p : ℝ) / ((p : ℝ) + 1)) ^ 2 *
              l2SqNorm M (scalarOp p M c hcop_pM φ f)) = l2SqNorm M (scalarOp p M c hcop_pM φ f) := by
            field_simp [ne_of_gt hp_pos, ne_of_gt hp1_pos]
          have hR : (((p : ℝ) + 1) / (p : ℝ)) ^ 2 * (l2SqNorm M f - ((p : ℝ) / ((p : ℝ) + 1) ^ 2) *
              l2SqNorm M (fun m => f m - φ * sigmaShiftOp p M c hcop_pM f m)) =
              (((p : ℝ) + 1) / (p : ℝ)) ^ 2 * l2SqNorm M f -
              (1 / (p : ℝ)) * l2SqNorm M (fun m => f m - φ * sigmaShiftOp p M c hcop_pM f m) := by
            field_simp [ne_of_gt hp_pos, ne_of_gt hp1_pos]
          linarith
        rw [hmul_eq]
        have h2 : (1 / (p : ℝ)) * ((2 - 2 * Real.cos (2 * Real.pi / ((M * d : ℕ) : ℝ))) * l2SqNorm M f) ≤
            (1 / (p : ℝ)) * l2SqNorm M (fun m => f m - φ * sigmaShiftOp p M c hcop_pM f m) :=
          mul_le_mul_of_nonneg_left hdef_lb (by positivity)
        have hid : (((p : ℝ) + 1) / (p : ℝ)) ^ 2 * l2SqNorm M f -
            (1 / (p : ℝ)) * ((2 - 2 * Real.cos (2 * Real.pi / ((M * d : ℕ) : ℝ))) * l2SqNorm M f) =
            (1 + 1 / (p : ℝ) ^ 2 + (2 / (p : ℝ)) * Real.cos (2 * Real.pi / ((M * d : ℕ) : ℝ))) * l2SqNorm M f := by
          field_simp [ne_of_gt hp_pos]; ring
        linarith
      unfold l2Norm
      rw [← Real.sqrt_mul hrad_nn]
      exact Real.sqrt_le_sqrt hC_sq
  · intro p M q _ c hp2 hq3 hqM hqp1 hcoppM
    obtain ⟨f, hpos, h1, _⟩ := mechanism_a_sharp_witness_b18 p M q c hp2 hq3 hqM hqp1 hcoppM
    exact ⟨f, hpos, h1⟩

/-! ## §2 (`[JY3]` + `[JZ3]`): `2`-Step Commutator & Explicit Closed-Form `1D` / `2D` Poincaré Spectral Gaps -/

/-- **§2 (`[JY3]` + `[JZ3]`): Universal `2`-Step Commutator & Explicit Closed-Form `1D_n` / `2D_{z≠0}` Poincaré Spectral Gaps**.
1. **Exact Pointwise Commutator**: `σ(n - c) = σ₂(n)` and `(σ⁻¹ ∘ σ₂)(n) = n - c` on `ZMod M`.
2. **Explicit `1D_n` `2`-Step Poincaré Spectral Gap** (**HOLDS EVEN AT MECHANISM A LOCKED `q ∣ (p - 1)`!**):
   For **EVERY** `p ≥ 2`, `M ≥ 2` (`gcd(M, 2p) = 1`), `c : ℤ` (`gcd(|c|, M) = 1`), and `f ∈ V_⊥`:
   `‖T_1 (T_1 f)‖₂ ≤ √(1 - (2p / (p² + 4p + 5)) sin²(π / M)) · ‖f‖₂`, with rate strictly `< 1`.
3. **Explicit `2D_{z≠0}` `2`-Step Poincaré Spectral Gap** (**ALL COMPOSITE `M`, ZERO `V_⊥` RESTRICTION!**):
   For **EVERY** `p ≥ 2`, `M ≥ 2` (`gcd(M, 2p(p-1)) = 1`), `c : ℤ` (`gcd(|c|, M) = 1`), `ξ : ZMod M` (`ξ ≠ 0`),
   and **EVERY** `f : ZMod M → ℂ`: with `φ₀ = e^{2π i ξ / M}`,
   `‖T_{φ₀²} (T_{φ₀} f)‖₂ ≤ √(1 - (2p / (7(p² + 4p + 5))) sin²(π / M)) · ‖f‖₂ ≤ √(1 - (2p / (9(p² + 4p + 5))) sin²(π / M)) · ‖f‖₂ < ‖f‖₂` (`f ≠ 0`)!
4. **Exact Mechanism A Sharp Converse (`[JY3]` Part 3)**: When `q ≥ 3, q ∣ M, q ∣ (p - 1)`, `∃ f ≠ 0` with
   `‖T_{φ₀²} (T_{φ₀} f)‖₂ = ‖f‖₂`! -/
theorem universal_two_step_commutator_and_explicit_closed_form_1d_2d_poincare_gap :
    (∀ (p M : ℕ) [NeZero M] (c : ℤ) (hcoppM : Nat.Coprime p M) (n : ZMod M),
      sigmaMap p M c hcoppM (n - (c : ZMod M)) = sigma2Map p M c hcoppM n ∧
      sigmaInvMap p M c (sigma2Map p M c hcoppM n) = n - (c : ZMod M)) ∧
    (∀ (p M : ℕ) [NeZero M] (c : ℤ),
      2 ≤ p → 2 ≤ M → Nat.Coprime 2 M → ∀ (hcoppM : Nat.Coprime p M),
      Nat.Coprime c.natAbs M →
      Real.sqrt (1 - (2 * (p : ℝ) / ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5)) * Real.sin (Real.pi / (M : ℝ)) ^ 2) < 1 ∧
      ∀ f : ZMod M → ℂ, IsZeroMean M f →
        l2Norm M (normScalarOp p M c hcoppM 1 (normScalarOp p M c hcoppM 1 f)) ≤
          Real.sqrt (1 - (2 * (p : ℝ) / ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5)) * Real.sin (Real.pi / (M : ℝ)) ^ 2) *
            l2Norm M f) ∧
    (∀ (p M : ℕ) [NeZero M] (c : ℤ),
      2 ≤ p → 2 ≤ M →
      Nat.Coprime 2 M → ∀ (hcoppM : Nat.Coprime p M),
      Nat.Coprime (p - 1) M → Nat.Coprime c.natAbs M →
      ∀ (ξ : ZMod M), ξ ≠ 0 →
      let φ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (ξ.val : ℂ) / (M : ℂ))
      Real.sqrt (1 - (2 * (p : ℝ) / (7 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5))) * Real.sin (Real.pi / (M : ℝ)) ^ 2) ≤
        Real.sqrt (1 - (2 * (p : ℝ) / (9 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5))) * Real.sin (Real.pi / (M : ℝ)) ^ 2) ∧
      Real.sqrt (1 - (2 * (p : ℝ) / (9 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5))) * Real.sin (Real.pi / (M : ℝ)) ^ 2) < 1 ∧
      ∀ f : ZMod M → ℂ,
        l2Norm M (normScalarOp p M c hcoppM (φ₀ ^ 2) (normScalarOp p M c hcoppM φ₀ f)) ≤
          Real.sqrt (1 - (2 * (p : ℝ) / (7 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5))) * Real.sin (Real.pi / (M : ℝ)) ^ 2) *
            l2Norm M f) ∧
    (∀ (p M q : ℕ) [NeZero M] (c : ℤ),
      2 ≤ p → 3 ≤ q → q ∣ M → q ∣ (p - 1) → ∀ (hcoppM : Nat.Coprime p M),
      let φ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((M / q : ℕ) : ℤ) * c : ℂ) / (M : ℂ))
      ∃ f : ZMod M → ℂ, 0 < l2Norm M f ∧
        l2Norm M (normScalarOp p M c hcoppM (φ₀ ^ 2) (normScalarOp p M c hcoppM φ₀ f)) = l2Norm M f) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Exact pointwise commutator identities!
    intro p M _ c hcoppM n
    constructor
    · unfold sigmaMap sigma2Map; ring
    · unfold sigmaInvMap sigma2Map
      let up : (ZMod M)ˣ := ZMod.unitOfCoprime p hcoppM
      have hup : (up : ZMod M) = (p : ZMod M) := by simp [up]
      rw [← hup]
      calc (up : ZMod M) * (((up⁻¹ : (ZMod M)ˣ) : ZMod M) * (n - 2 * (c : ZMod M))) + (c : ZMod M)
          = ((up : ZMod M) * ((up⁻¹ : (ZMod M)ˣ) : ZMod M)) * (n - 2 * (c : ZMod M)) + (c : ZMod M) := by ring
        _ = n - (c : ZMod M) := by rw [Units.mul_inv]; ring
  · -- Part 2: Explicit `1D_n` `2`-step Poincaré spectral gap (even at locked `q ∣ (p - 1)`!)
    intro p M _ c hp2 hM2 hcop2M hcoppM hcopcM
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
    have hD_pos : (0 : ℝ) < (p : ℝ) ^ 2 + 4 * (p : ℝ) + 5 := by positivity
    have hsin_pos : 0 < Real.sin (Real.pi / (M : ℝ)) ^ 2 := sin_sq_pi_div_pos_b18 M hM2
    have hsin_le1 : Real.sin (Real.pi / (M : ℝ)) ^ 2 ≤ 1 := by
      have := Real.sin_sq_add_cos_sq (Real.pi / (M : ℝ))
      nlinarith [sq_nonneg (Real.cos (Real.pi / (M : ℝ)))]
    have hrad_nn : 0 ≤ 1 - (2 * (p : ℝ) / ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5)) * Real.sin (Real.pi / (M : ℝ)) ^ 2 := by
      have h1 : 2 * (p : ℝ) / ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5) ≤ 1 := by
        rw [div_le_one hD_pos]; nlinarith
      nlinarith
    have hrad_lt1 : 1 - (2 * (p : ℝ) / ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5)) * Real.sin (Real.pi / (M : ℝ)) ^ 2 < 1 := by
      have : 0 < (2 * (p : ℝ) / ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5)) * Real.sin (Real.pi / (M : ℝ)) ^ 2 := by positivity
      linarith
    constructor
    · calc Real.sqrt (1 - (2 * (p : ℝ) / ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5)) * Real.sin (Real.pi / (M : ℝ)) ^ 2)
          < Real.sqrt 1 := Real.sqrt_lt_sqrt hrad_nn hrad_lt1
        _ = 1 := Real.sqrt_one
    · intro f hzm
      have h2step := two_step_commutator_energy_bound_b18 p M c hp2 hcop2M hcoppM 1 1 norm_one norm_one f
      have hc_unit : IsUnit (c : ZMod M) := isUnit_intCast_of_coprime_b18 M c hcopcM
      -- Fourier Poincaré lower bound: `4 sin²(π/M) ‖f‖₂² ≤ ‖f - S_{-c} f‖₂²`!
      have hpoinc : 4 * Real.sin (Real.pi / (M : ℝ)) ^ 2 * l2SqNorm M f ≤
          l2SqNorm M (fun m => f m - (1 * star (1 : ℂ)) * f (m - (c : ZMod M))) := by
        have hF : 4 * Real.sin (Real.pi / (M : ℝ)) ^ 2 * ((M : ℝ) * l2SqNorm M f) ≤
            (M : ℝ) * l2SqNorm M (fun m => f m - (1 * star (1 : ℂ)) * f (m - (c : ZMod M))) := by
          rw [← dft_parseval_b18 M f,
            ← dft_parseval_b18 M (fun m => f m - (1 * star (1 : ℂ)) * f (m - (c : ZMod M)))]
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum; intro k _
          by_cases hk : k = 0
          · subst hk
            have hf0 : dft_b18 M f 0 = 0 := by
              unfold dft_b18; simp_rw [charMod_zero_left_b18, star_one, one_mul]; exact hzm
            rw [hf0, norm_zero, zero_pow (by decide), mul_zero]
            exact sq_nonneg _
          · rw [dft_sub_scale_shift_b18, norm_mul, mul_pow]
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
            set r : ZMod M := -(k * (c : ZMod M))
            have hr_ne : r ≠ 0 := by
              intro hr0
              have hkc0 : k * (c : ZMod M) = 0 := neg_eq_zero.mp hr0
              rcases hc_unit with ⟨uc, huc⟩
              have : k = 0 := by
                calc k = (k * (uc : ZMod M)) * ((uc⁻¹ : (ZMod M)ˣ) : ZMod M) := by
                        rw [mul_assoc, Units.mul_inv, mul_one]
                  _ = 0 := by rw [huc, hkc0, zero_mul]
              exact hk this
            have hr_pos : 1 ≤ r.val := Nat.succ_le_of_lt
              (Nat.pos_of_ne_zero fun h0 => hr_ne (by rw [← ZMod.natCast_zmod_val r, h0]; simp))
            have hr_lt : r.val < M := ZMod.val_lt r
            have hphase : (1 * star (1 : ℂ)) * star (charMod M k (c : ZMod M)) =
                Complex.exp (((2 * Real.pi * (r.val : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I) := by
              rw [star_one, one_mul, one_mul, charMod_star_b18, charMod_eq_exp_int_b18]
              have hr_arg : (((2 * Real.pi * (r.val : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I) =
                  2 * Real.pi * Complex.I * ((r.val : ℤ) : ℂ) / (M : ℂ) := by push_cast; ring
              rw [hr_arg]
              apply exp_two_pi_I_zmod_eq_b18 M
              push_cast; simp [r]
            rw [hphase, norm_one_sub_exp_I_sq_b18]
            have hhalf : 2 * Real.pi * (r.val : ℝ) / (M : ℝ) / 2 = Real.pi * (r.val : ℝ) / (M : ℝ) := by ring
            rw [hhalf]
            exact mul_le_mul_of_nonneg_left (sin_sq_pi_div_le_b18 M r.val hM2 hr_pos hr_lt) (by norm_num)
        nlinarith
      have hsq_bd : l2SqNorm M (normScalarOp p M c hcoppM 1 (normScalarOp p M c hcoppM 1 f)) ≤
          (1 - (2 * (p : ℝ) / ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5)) * Real.sin (Real.pi / (M : ℝ)) ^ 2) *
            l2SqNorm M f := by
        have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by linarith
        have hcomb := le_trans hpoinc h2step.2
        have hfac : 0 < (p : ℝ) / (2 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5)) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hcomb hfac.le
        have hL : (p : ℝ) / (2 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5)) *
            (4 * Real.sin (Real.pi / (M : ℝ)) ^ 2 * l2SqNorm M f) =
            (2 * (p : ℝ) / ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5)) * Real.sin (Real.pi / (M : ℝ)) ^ 2 * l2SqNorm M f := by
          field_simp [ne_of_gt hD_pos]; ring
        have hR : ∀ x : ℝ, (p : ℝ) / (2 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5)) *
            ((2 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5) / ((p : ℝ) + 1) ^ 2) * x) =
            ((p : ℝ) / ((p : ℝ) + 1) ^ 2) * x := fun x => by
          field_simp [ne_of_gt hD_pos, ne_of_gt hp1_pos]
        rw [hL, hR] at hmul
        rw [h2step.1]; linarith
      unfold l2Norm
      rw [← Real.sqrt_mul hrad_nn]
      exact Real.sqrt_le_sqrt hsq_bd
  · -- Part 3: Explicit `2D_{z≠0}` `2`-step Poincaré spectral gap (`c₂ = 2p / (7(p²+4p+5)) ≤ 2p / (9(p²+4p+5))`)!
    intro p M _ c hp2 hM2 hcop2M hcoppM hcoppm1M hcopcM ξ hξ
    dsimp only
    set φ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (ξ.val : ℂ) / (M : ℂ))
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hD_pos : (0 : ℝ) < (p : ℝ) ^ 2 + 4 * (p : ℝ) + 5 := by positivity
    have hsin_pos : 0 < Real.sin (Real.pi / (M : ℝ)) ^ 2 := sin_sq_pi_div_pos_b18 M hM2
    have hsin_le1 : Real.sin (Real.pi / (M : ℝ)) ^ 2 ≤ 1 := by
      have := Real.sin_sq_add_cos_sq (Real.pi / (M : ℝ))
      nlinarith [sq_nonneg (Real.cos (Real.pi / (M : ℝ)))]
    have hrad7_nn : 0 ≤ 1 - (2 * (p : ℝ) / (7 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5))) * Real.sin (Real.pi / (M : ℝ)) ^ 2 := by
      have h1 : 2 * (p : ℝ) / (7 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5)) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      nlinarith
    have hrad9_nn : 0 ≤ 1 - (2 * (p : ℝ) / (9 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5))) * Real.sin (Real.pi / (M : ℝ)) ^ 2 := by
      have h1 : 2 * (p : ℝ) / (9 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5)) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      nlinarith
    have hφ₀_norm : ‖φ₀‖ = 1 := by
      dsimp only [φ₀]
      have harg : 2 * Real.pi * Complex.I * (ξ.val : ℂ) / (M : ℂ) =
          (((2 * Real.pi * (ξ.val : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have hφ₁_norm : ‖φ₀ ^ 2‖ = 1 := by rw [norm_pow, hφ₀_norm, one_pow]
    have hμ : φ₀ ^ 2 * star φ₀ = φ₀ := by
      have h1 : φ₀ * star φ₀ = 1 := by
        rw [Complex.star_def, Complex.mul_conj', hφ₀_norm]; norm_num
      calc φ₀ ^ 2 * star φ₀ = φ₀ * (φ₀ * star φ₀) := by ring
        _ = φ₀ := by rw [h1, mul_one]
    refine ⟨?_, ?_, ?_⟩
    · apply Real.sqrt_le_sqrt
      have hle : 2 * (p : ℝ) / (9 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5)) ≤
          2 * (p : ℝ) / (7 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      nlinarith
    · calc Real.sqrt (1 - (2 * (p : ℝ) / (9 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5))) * Real.sin (Real.pi / (M : ℝ)) ^ 2)
          < Real.sqrt 1 := Real.sqrt_lt_sqrt hrad9_nn (by
            have : 0 < (2 * (p : ℝ) / (9 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5))) * Real.sin (Real.pi / (M : ℝ)) ^ 2 := by positivity
            linarith)
        _ = 1 := Real.sqrt_one
    · intro f
      have hsq := single_mode_poincare_bound_b18 p M c hp2 hM2 hcop2M hcoppM hcoppm1M hcopcM
        φ₀ (φ₀ ^ 2) hφ₀_norm hφ₁_norm ξ hξ hμ f
      unfold l2Norm
      rw [← Real.sqrt_mul hrad7_nn]
      exact Real.sqrt_le_sqrt hsq
  · -- Part 4: Exact Mechanism A sharp converse (`q ∣ gcd(M, p - 1)`)!
    intro p M q _ c hp2 hq3 hqM hqp1 hcoppM
    obtain ⟨f, hpos, _, h2⟩ := mechanism_a_sharp_witness_b18 p M q c hp2 hq3 hqM hqp1 hcoppM
    exact ⟨f, hpos, h2⟩

/-! ## §3 (`[KA3]`++): Complete Explicit Closed-Form `3D` `(n, z, d)` `2`-Step Poincaré Spectral Gap -/

/-- **§3 (`[KA3]`++): Complete Explicit Closed-Form Quantitative `2`-Step Poincaré Spectral Gap Across ALL `3D` Sectors**.
For **EVERY** `p ≥ 2`, **EVERY** composite `M ≥ 2` (`gcd(M, 2p) = 1`), **EVERY** `L' ≥ 1`, **EVERY** `c : ℤ`
(`gcd(|c|, M) = 1`), **EVERY** `ξ : ZMod M`, and **EVERY** `η : ZMod L'`, define the canonical `3D` phase pair
`φ₀(ξ, η) = exp(2π i (ξ/M + η/L'))`, `φ₁(ξ, η) = exp(2π i (2ξ/M + η/L'))`:
1. **Exact Phase Cancellation**: `φ₁ · star φ₀ = exp(2π i ξ / M)` (`η / L'` cancels identically!);
2. **Sector `ξ ≠ 0` (`∀ η : ZMod L'`, `∀ L' ≥ 1`, assuming `gcd(M, p - 1) = 1`)**:
   **EXACT `L'`-INDEPENDENT BOUND**
   `‖T_{φ₁} (T_{φ₀} f)‖₂ ≤ √(1 - (2p / (7(p² + 4p + 5))) sin²(π / M)) ‖f‖₂ ≤ √(1 - (2p / (9(p² + 4p + 5))) sin²(π / M)) ‖f‖₂`;
3. **Sector `ξ = 0, η ≠ 0` (`∀ L' ≥ 2`, HOLDS EVEN AT MECHANISM A LOCKED `q ∣ (p - 1)`!)**:
   **SHARP `6×`-TIGHTER BOUND (AND `[KA3]` BOUND)**
   `‖T_{φ₁} (T_{φ₀} f)‖₂ ≤ √(1 - (4p / (3(p² + 4p + 5))) sin²(π / M) sin²(π / L')) ‖f‖₂ ≤ √(1 - (2p / (9(p² + 4p + 5))) sin²(π / M) sin²(π / L')) ‖f‖₂`;
4. **Sector `ξ = 0, η = 0, f ∈ V_⊥`** (EVEN at locked `q ∣ (p - 1)`):
   `‖T_{φ₁} (T_{φ₀} f)‖₂ ≤ √(1 - (2p / (p² + 4p + 5)) sin²(π / M)) ‖f‖₂`. -/
theorem universal_complete_3d_closed_form_two_step_poincare_spectral_gap
    (p M L' : ℕ) [NeZero M] [NeZero L'] (c : ℤ)
    (hp2 : 2 ≤ p) (hM2 : 2 ≤ M)
    (hcop2M : Nat.Coprime 2 M) (hcoppM : Nat.Coprime p M) (hcopcM : Nat.Coprime c.natAbs M) :
    let φ₀ : ZMod M → ZMod L' → ℂ := fun ξ η =>
      Complex.exp (2 * Real.pi * Complex.I * ((ξ.val : ℂ) / (M : ℂ) + (η.val : ℂ) / (L' : ℂ)))
    let φ₁ : ZMod M → ZMod L' → ℂ := fun ξ η =>
      Complex.exp (2 * Real.pi * Complex.I * ((2 * (ξ.val : ℂ)) / (M : ℂ) + (η.val : ℂ) / (L' : ℂ)))
    (∀ (ξ : ZMod M) (η : ZMod L'),
      φ₁ ξ η * star (φ₀ ξ η) = Complex.exp (2 * Real.pi * Complex.I * (ξ.val : ℂ) / (M : ℂ))) ∧
    (Nat.Coprime (p - 1) M →
      ∀ (ξ : ZMod M) (η : ZMod L'), ξ ≠ 0 → ∀ f : ZMod M → ℂ,
        l2Norm M (normScalarOp p M c hcoppM (φ₁ ξ η) (normScalarOp p M c hcoppM (φ₀ ξ η) f)) ≤
          Real.sqrt (1 - (2 * (p : ℝ) / (7 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5))) * Real.sin (Real.pi / (M : ℝ)) ^ 2) *
            l2Norm M f ∧
        l2Norm M (normScalarOp p M c hcoppM (φ₁ ξ η) (normScalarOp p M c hcoppM (φ₀ ξ η) f)) ≤
          Real.sqrt (1 - (2 * (p : ℝ) / (9 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5))) * Real.sin (Real.pi / (M : ℝ)) ^ 2) *
            l2Norm M f) ∧
    (2 ≤ L' →
      ∀ (η : ZMod L'), η ≠ 0 →
        Real.sqrt (1 - (4 * (p : ℝ) / (3 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5))) *
          Real.sin (Real.pi / (M : ℝ)) ^ 2 * Real.sin (Real.pi / (L' : ℝ)) ^ 2) < 1 ∧
        ∀ f : ZMod M → ℂ,
          l2Norm M (normScalarOp p M c hcoppM (φ₁ 0 η) (normScalarOp p M c hcoppM (φ₀ 0 η) f)) ≤
            Real.sqrt (1 - (4 * (p : ℝ) / (3 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5))) *
              Real.sin (Real.pi / (M : ℝ)) ^ 2 * Real.sin (Real.pi / (L' : ℝ)) ^ 2) * l2Norm M f ∧
          l2Norm M (normScalarOp p M c hcoppM (φ₁ 0 η) (normScalarOp p M c hcoppM (φ₀ 0 η) f)) ≤
            Real.sqrt (1 - (2 * (p : ℝ) / (9 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5))) *
              Real.sin (Real.pi / (M : ℝ)) ^ 2 * Real.sin (Real.pi / (L' : ℝ)) ^ 2) * l2Norm M f) ∧
    (∀ f : ZMod M → ℂ, IsZeroMean M f →
      l2Norm M (normScalarOp p M c hcoppM (φ₁ 0 0) (normScalarOp p M c hcoppM (φ₀ 0 0) f)) ≤
        Real.sqrt (1 - (2 * (p : ℝ) / ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5)) * Real.sin (Real.pi / (M : ℝ)) ^ 2) *
          l2Norm M f) := by
  dsimp only
  let φ₀ : ZMod M → ZMod L' → ℂ := fun ξ η =>
    Complex.exp (2 * Real.pi * Complex.I * ((ξ.val : ℂ) / (M : ℂ) + (η.val : ℂ) / (L' : ℂ)))
  let φ₁ : ZMod M → ZMod L' → ℂ := fun ξ η =>
    Complex.exp (2 * Real.pi * Complex.I * ((2 * (ξ.val : ℂ)) / (M : ℂ) + (η.val : ℂ) / (L' : ℂ)))
  have hφ₀_norm : ∀ ξ η, ‖φ₀ ξ η‖ = 1 := fun ξ η => by
    dsimp only [φ₀]
    have harg : 2 * Real.pi * Complex.I * ((ξ.val : ℂ) / (M : ℂ) + (η.val : ℂ) / (L' : ℂ)) =
        (((2 * Real.pi * ((ξ.val : ℝ) / (M : ℝ) + (η.val : ℝ) / (L' : ℝ)) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hφ₁_norm : ∀ ξ η, ‖φ₁ ξ η‖ = 1 := fun ξ η => by
    dsimp only [φ₁]
    have harg : 2 * Real.pi * Complex.I * ((2 * (ξ.val : ℂ)) / (M : ℂ) + (η.val : ℂ) / (L' : ℂ)) =
        (((2 * Real.pi * ((2 * (ξ.val : ℝ)) / (M : ℝ) + (η.val : ℝ) / (L' : ℝ)) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hcancel : ∀ (ξ : ZMod M) (η : ZMod L'),
      φ₁ ξ η * star (φ₀ ξ η) = Complex.exp (2 * Real.pi * Complex.I * (ξ.val : ℂ) / (M : ℂ)) := by
    intro ξ η
    dsimp only [φ₀, φ₁]
    have harg0 : 2 * Real.pi * Complex.I * ((ξ.val : ℂ) / (M : ℂ) + (η.val : ℂ) / (L' : ℂ)) =
        (((2 * Real.pi * ((ξ.val : ℝ) / (M : ℝ) + (η.val : ℝ) / (L' : ℝ)) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg0, Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hD_pos : (0 : ℝ) < (p : ℝ) ^ 2 + 4 * (p : ℝ) + 5 := by positivity
  have hsinM_pos : 0 < Real.sin (Real.pi / (M : ℝ)) ^ 2 := sin_sq_pi_div_pos_b18 M hM2
  have hsinM_le1 : Real.sin (Real.pi / (M : ℝ)) ^ 2 ≤ 1 := by
    have := Real.sin_sq_add_cos_sq (Real.pi / (M : ℝ))
    nlinarith [sq_nonneg (Real.cos (Real.pi / (M : ℝ)))]
  refine ⟨hcancel, ?_, ?_, ?_⟩
  · -- Part 2: Sector `ξ ≠ 0` (`∀ η, ∀ L' ≥ 1`): `L'`-independent bound!
    intro hcoppm1M ξ η hξ f
    have hrad7_nn : 0 ≤ 1 - (2 * (p : ℝ) / (7 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5))) * Real.sin (Real.pi / (M : ℝ)) ^ 2 := by
      have h1 : 2 * (p : ℝ) / (7 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5)) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      nlinarith
    have hsq := single_mode_poincare_bound_b18 p M c hp2 hM2 hcop2M hcoppM hcoppm1M hcopcM
      (φ₀ ξ η) (φ₁ ξ η) (hφ₀_norm ξ η) (hφ₁_norm ξ η) ξ hξ (hcancel ξ η) f
    have h7 : l2Norm M (normScalarOp p M c hcoppM (φ₁ ξ η) (normScalarOp p M c hcoppM (φ₀ ξ η) f)) ≤
        Real.sqrt (1 - (2 * (p : ℝ) / (7 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5))) * Real.sin (Real.pi / (M : ℝ)) ^ 2) *
          l2Norm M f := by
      unfold l2Norm; rw [← Real.sqrt_mul hrad7_nn]; exact Real.sqrt_le_sqrt hsq
    have h79 : Real.sqrt (1 - (2 * (p : ℝ) / (7 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5))) * Real.sin (Real.pi / (M : ℝ)) ^ 2) ≤
        Real.sqrt (1 - (2 * (p : ℝ) / (9 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5))) * Real.sin (Real.pi / (M : ℝ)) ^ 2) := by
      apply Real.sqrt_le_sqrt
      have hle : 2 * (p : ℝ) / (9 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5)) ≤
          2 * (p : ℝ) / (7 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      nlinarith
    exact ⟨h7, le_trans h7 (mul_le_mul_of_nonneg_right h79 (l2Norm_nonneg_b18 M f))⟩
  · -- Part 3: Sector `ξ = 0, η ≠ 0` (EVEN at locked `q ∣ (p - 1)`!): sharp `4p / (3(p²+4p+5))` AND `[KA3]` `2p / (9(p²+4p+5))`!
    intro hL2 η hη
    have hsinL_pos : 0 < Real.sin (Real.pi / (L' : ℝ)) ^ 2 := sin_sq_pi_div_pos_b18 L' hL2
    have hsinL_le1 : Real.sin (Real.pi / (L' : ℝ)) ^ 2 ≤ 1 := by
      have := Real.sin_sq_add_cos_sq (Real.pi / (L' : ℝ))
      nlinarith [sq_nonneg (Real.cos (Real.pi / (L' : ℝ)))]
    have hrad3_nn : 0 ≤ 1 - (4 * (p : ℝ) / (3 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5))) *
        Real.sin (Real.pi / (M : ℝ)) ^ 2 * Real.sin (Real.pi / (L' : ℝ)) ^ 2 := by
      have h1 : 4 * (p : ℝ) / (3 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5)) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      have hprod : Real.sin (Real.pi / (M : ℝ)) ^ 2 * Real.sin (Real.pi / (L' : ℝ)) ^ 2 ≤ 1 := by
        have := mul_le_mul hsinM_le1 hsinL_le1 hsinL_pos.le zero_le_one; linarith
      have hprod_nn : 0 ≤ Real.sin (Real.pi / (M : ℝ)) ^ 2 * Real.sin (Real.pi / (L' : ℝ)) ^ 2 := by positivity
      have hmul := mul_le_mul h1 hprod hprod_nn zero_le_one
      linarith
    constructor
    · calc Real.sqrt (1 - (4 * (p : ℝ) / (3 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5))) *
            Real.sin (Real.pi / (M : ℝ)) ^ 2 * Real.sin (Real.pi / (L' : ℝ)) ^ 2)
          < Real.sqrt 1 := Real.sqrt_lt_sqrt hrad3_nn (by
            have : 0 < (4 * (p : ℝ) / (3 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5))) *
                Real.sin (Real.pi / (M : ℝ)) ^ 2 * Real.sin (Real.pi / (L' : ℝ)) ^ 2 := by positivity
            linarith)
        _ = 1 := Real.sqrt_one
    · intro f
      have hφ_eq : φ₁ 0 η = φ₀ 0 η := by dsimp only [φ₀, φ₁]; simp
      set ω : ℂ := φ₀ 0 η
      have hω_norm : ‖ω‖ = 1 := hφ₀_norm 0 η
      have h2step := two_step_commutator_energy_bound_b18 p M c hp2 hcop2M hcoppM ω ω hω_norm hω_norm f
      set E₀ : ℝ := l2Norm M (fun m => f m - ω * sigmaShiftOp p M c hcoppM f m)
      set E₁ : ℝ := l2Norm M (fun m => normScalarOp p M c hcoppM ω f m -
        ω * sigmaShiftOp p M c hcoppM (normScalarOp p M c hcoppM ω f) m)
      have hc_unit : IsUnit (c : ZMod M) := isUnit_intCast_of_coprime_b18 M c hcopcM
      -- Component `k = 0` (constant mode): `(1 - ω) f̂(0) = ⟨1_M, f - ω U_σ f⟩` ⇒ `4 sin²(π/L') |f̂(0)|² ≤ M E₀²`!
      have hmode0 : 4 * Real.sin (Real.pi / (L' : ℝ)) ^ 2 * ‖dft_b18 M f 0‖ ^ 2 ≤ (M : ℝ) * E₀ ^ 2 := by
        have hinner : l2Inner M (charMod M 0) (fun m => f m - ω * sigmaShiftOp p M c hcoppM f m) =
            (1 - ω) * dft_b18 M f 0 := by
          unfold l2Inner dft_b18 sigmaShiftOp
          simp_rw [charMod_zero_left_b18, star_one, one_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
          have hS : (∑ m : ZMod M, f (sigmaMap p M c hcoppM m)) = ∑ m : ZMod M, f m :=
            Fintype.sum_equiv (sigmaPerm_b18 p M c hcoppM) _ _ (fun _ => rfl)
          rw [hS]; ring
        have hcs := l2Inner_cauchy_schwarz_b18 M (charMod M 0) (fun m => f m - ω * sigmaShiftOp p M c hcoppM f m)
        have hnorm0 : l2Norm M (charMod M 0) = Real.sqrt (M : ℝ) := by
          unfold l2Norm l2SqNorm
          simp_rw [charMod_norm_b18, one_pow, Finset.sum_const, Finset.card_univ, ZMod.card M, nsmul_eq_mul, mul_one]
        rw [hinner, hnorm0, norm_mul] at hcs
        have hsq := pow_le_pow_left₀ (by positivity) hcs 2
        rw [mul_pow, mul_pow, Real.sq_sqrt hM_pos.le] at hsq
        have h1ω : 4 * Real.sin (Real.pi / (L' : ℝ)) ^ 2 ≤ ‖(1 : ℂ) - ω‖ ^ 2 := by
          have hω_arg : ω = Complex.exp (((2 * Real.pi * (η.val : ℝ) / (L' : ℝ) : ℝ) : ℂ) * Complex.I) := by
            dsimp only [ω, φ₀]
            congr 1
            simp only [ZMod.val_zero, Nat.cast_zero, zero_div, zero_add]
            push_cast; ring
          rw [hω_arg, norm_one_sub_exp_I_sq_b18]
          have hη_pos : 1 ≤ η.val := Nat.succ_le_of_lt
            (Nat.pos_of_ne_zero fun h0 => hη (by rw [← ZMod.natCast_zmod_val η, h0]; simp))
          have hη_lt : η.val < L' := ZMod.val_lt η
          have hhalf : 2 * Real.pi * (η.val : ℝ) / (L' : ℝ) / 2 = Real.pi * (η.val : ℝ) / (L' : ℝ) := by ring
          rw [hhalf]
          exact mul_le_mul_of_nonneg_left (sin_sq_pi_div_le_b18 L' η.val hL2 hη_pos hη_lt) (by norm_num)
        exact le_trans (mul_le_mul_of_nonneg_right h1ω (sq_nonneg _)) hsq
      -- Orthogonal complement `k ≠ 0`: `4 sin²(π/M) ∑_{k ≠ 0} |f̂(k)|² ≤ M ‖f - S_{-c} f‖₂²`!
      set S_perp : ℝ := ∑ k ∈ Finset.univ.erase (0 : ZMod M), ‖dft_b18 M f k‖ ^ 2
      have hperp : 4 * Real.sin (Real.pi / (M : ℝ)) ^ 2 * S_perp ≤
          (M : ℝ) * l2SqNorm M (fun m => f m - (ω * star ω) * f (m - (c : ZMod M))) := by
        rw [← dft_parseval_b18 M (fun m => f m - (ω * star ω) * f (m - (c : ZMod M)))]
        have hsub : Finset.univ.erase (0 : ZMod M) ⊆ Finset.univ := Finset.erase_subset _ _
        calc 4 * Real.sin (Real.pi / (M : ℝ)) ^ 2 * S_perp
            = ∑ k ∈ Finset.univ.erase (0 : ZMod M), 4 * Real.sin (Real.pi / (M : ℝ)) ^ 2 * ‖dft_b18 M f k‖ ^ 2 := by
                rw [Finset.mul_sum]
          _ ≤ ∑ k ∈ Finset.univ.erase (0 : ZMod M),
                ‖dft_b18 M (fun m => f m - (ω * star ω) * f (m - (c : ZMod M))) k‖ ^ 2 := by
                apply Finset.sum_le_sum; intro k hk
                have hk_ne : k ≠ 0 := (Finset.mem_erase.mp hk).1
                rw [dft_sub_scale_shift_b18, norm_mul, mul_pow]
                apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
                set r : ZMod M := -(k * (c : ZMod M))
                have hr_ne : r ≠ 0 := by
                  intro hr0
                  have hkc0 : k * (c : ZMod M) = 0 := neg_eq_zero.mp hr0
                  rcases hc_unit with ⟨uc, huc⟩
                  have : k = 0 := by
                    calc k = (k * (uc : ZMod M)) * ((uc⁻¹ : (ZMod M)ˣ) : ZMod M) := by
                            rw [mul_assoc, Units.mul_inv, mul_one]
                      _ = 0 := by rw [huc, hkc0, zero_mul]
                  exact hk_ne this
                have hr_pos : 1 ≤ r.val := Nat.succ_le_of_lt
                  (Nat.pos_of_ne_zero fun h0 => hr_ne (by rw [← ZMod.natCast_zmod_val r, h0]; simp))
                have hr_lt : r.val < M := ZMod.val_lt r
                have hω1 : ω * star ω = 1 := by
                  rw [Complex.star_def, Complex.mul_conj', hω_norm]; norm_num
                have hphase : (ω * star ω) * star (charMod M k (c : ZMod M)) =
                    Complex.exp (((2 * Real.pi * (r.val : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I) := by
                  rw [hω1, one_mul, charMod_star_b18, charMod_eq_exp_int_b18]
                  have hr_arg : (((2 * Real.pi * (r.val : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I) =
                      2 * Real.pi * Complex.I * ((r.val : ℤ) : ℂ) / (M : ℂ) := by push_cast; ring
                  rw [hr_arg]
                  apply exp_two_pi_I_zmod_eq_b18 M
                  push_cast; simp [r]
                rw [hphase, norm_one_sub_exp_I_sq_b18]
                have hhalf : 2 * Real.pi * (r.val : ℝ) / (M : ℝ) / 2 = Real.pi * (r.val : ℝ) / (M : ℝ) := by ring
                rw [hhalf]
                exact mul_le_mul_of_nonneg_left (sin_sq_pi_div_le_b18 M r.val hM2 hr_pos hr_lt) (by norm_num)
          _ ≤ ∑ k : ZMod M, ‖dft_b18 M (fun m => f m - (ω * star ω) * f (m - (c : ZMod M))) k‖ ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      -- Combine `k = 0` and `k ≠ 0` cleanly: `(p+1)² + 2(p² + 4p + 5) = 3p² + 10p + 11 ≤ 3(p² + 4p + 5)`!
      have htot : (M : ℝ) * l2SqNorm M f = ‖dft_b18 M f 0‖ ^ 2 + S_perp := by
        rw [← dft_parseval_b18 M f]
        exact (Finset.add_sum_erase Finset.univ (fun k => ‖dft_b18 M f k‖ ^ 2) (Finset.mem_univ 0)).symm
      have hcomb : 4 * Real.sin (Real.pi / (M : ℝ)) ^ 2 * Real.sin (Real.pi / (L' : ℝ)) ^ 2 * l2SqNorm M f ≤
          (3 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5) / ((p : ℝ) + 1) ^ 2) * (E₀ ^ 2 + E₁ ^ 2) := by
        have h1 : 4 * Real.sin (Real.pi / (M : ℝ)) ^ 2 * Real.sin (Real.pi / (L' : ℝ)) ^ 2 * ‖dft_b18 M f 0‖ ^ 2 ≤
            (M : ℝ) * (E₀ ^ 2 + E₁ ^ 2) := by
          have ha := mul_le_mul_of_nonneg_left hmode0 hsinM_pos.le
          have hb : Real.sin (Real.pi / (M : ℝ)) ^ 2 * ((M : ℝ) * E₀ ^ 2) ≤ (M : ℝ) * E₀ ^ 2 :=
            mul_le_of_le_one_left (by positivity) hsinM_le1
          have hc : 0 ≤ (M : ℝ) * E₁ ^ 2 := by positivity
          nlinarith
        have h2 : 4 * Real.sin (Real.pi / (M : ℝ)) ^ 2 * Real.sin (Real.pi / (L' : ℝ)) ^ 2 * S_perp ≤
            (M : ℝ) * ((2 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5) / ((p : ℝ) + 1) ^ 2) * (E₀ ^ 2 + E₁ ^ 2)) := by
          have hS_bd := le_trans hperp (mul_le_mul_of_nonneg_left h2step.2 hM_pos.le)
          have ha := mul_le_mul_of_nonneg_left hS_bd hsinL_pos.le
          have hb : Real.sin (Real.pi / (L' : ℝ)) ^ 2 *
              ((M : ℝ) * ((2 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5) / ((p : ℝ) + 1) ^ 2) * (E₀ ^ 2 + E₁ ^ 2))) ≤
              (M : ℝ) * ((2 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5) / ((p : ℝ) + 1) ^ 2) * (E₀ ^ 2 + E₁ ^ 2)) :=
            mul_le_of_le_one_left (by positivity) hsinL_le1
          nlinarith
        have hpoly : 1 + 2 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5) / ((p : ℝ) + 1) ^ 2 ≤
            3 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5) / ((p : ℝ) + 1) ^ 2 := by
          rw [le_div_iff₀ (pow_pos hp1_pos 2)]
          have hrew : (1 + 2 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5) / ((p : ℝ) + 1) ^ 2) * ((p : ℝ) + 1) ^ 2 =
              ((p : ℝ) + 1) ^ 2 + 2 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5) := by
            field_simp [ne_of_gt hp1_pos]
          rw [hrew]; nlinarith
        have hM_E : 0 ≤ (M : ℝ) * (E₀ ^ 2 + E₁ ^ 2) := by positivity
        have hsumM : 4 * Real.sin (Real.pi / (M : ℝ)) ^ 2 * Real.sin (Real.pi / (L' : ℝ)) ^ 2 * ((M : ℝ) * l2SqNorm M f) ≤
            (M : ℝ) * ((3 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5) / ((p : ℝ) + 1) ^ 2) * (E₀ ^ 2 + E₁ ^ 2)) := by
          calc 4 * Real.sin (Real.pi / (M : ℝ)) ^ 2 * Real.sin (Real.pi / (L' : ℝ)) ^ 2 * ((M : ℝ) * l2SqNorm M f)
              = 4 * Real.sin (Real.pi / (M : ℝ)) ^ 2 * Real.sin (Real.pi / (L' : ℝ)) ^ 2 * ‖dft_b18 M f 0‖ ^ 2 +
                4 * Real.sin (Real.pi / (M : ℝ)) ^ 2 * Real.sin (Real.pi / (L' : ℝ)) ^ 2 * S_perp := by rw [htot]; ring
            _ ≤ (M : ℝ) * (E₀ ^ 2 + E₁ ^ 2) +
                (M : ℝ) * ((2 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5) / ((p : ℝ) + 1) ^ 2) * (E₀ ^ 2 + E₁ ^ 2)) :=
                add_le_add h1 h2
            _ = (1 + 2 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5) / ((p : ℝ) + 1) ^ 2) * ((M : ℝ) * (E₀ ^ 2 + E₁ ^ 2)) := by ring
            _ ≤ (3 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5) / ((p : ℝ) + 1) ^ 2) * ((M : ℝ) * (E₀ ^ 2 + E₁ ^ 2)) :=
                mul_le_mul_of_nonneg_right hpoly hM_E
            _ = (M : ℝ) * ((3 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5) / ((p : ℝ) + 1) ^ 2) * (E₀ ^ 2 + E₁ ^ 2)) := by ring
        nlinarith
      have hsq3 : l2SqNorm M (normScalarOp p M c hcoppM (φ₁ 0 η) (normScalarOp p M c hcoppM (φ₀ 0 η) f)) ≤
          (1 - (4 * (p : ℝ) / (3 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5))) *
            Real.sin (Real.pi / (M : ℝ)) ^ 2 * Real.sin (Real.pi / (L' : ℝ)) ^ 2) * l2SqNorm M f := by
        rw [hφ_eq]
        have hfac : 0 < (p : ℝ) / (3 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5)) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hcomb hfac.le
        have hL : (p : ℝ) / (3 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5)) *
            (4 * Real.sin (Real.pi / (M : ℝ)) ^ 2 * Real.sin (Real.pi / (L' : ℝ)) ^ 2 * l2SqNorm M f) =
            (4 * (p : ℝ) / (3 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5))) *
              Real.sin (Real.pi / (M : ℝ)) ^ 2 * Real.sin (Real.pi / (L' : ℝ)) ^ 2 * l2SqNorm M f := by
          field_simp [ne_of_gt hD_pos]
        have hR : (p : ℝ) / (3 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5)) *
            ((3 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5) / ((p : ℝ) + 1) ^ 2) * (E₀ ^ 2 + E₁ ^ 2)) =
            ((p : ℝ) / ((p : ℝ) + 1) ^ 2) * (E₀ ^ 2 + E₁ ^ 2) := by
          field_simp [ne_of_gt hD_pos, ne_of_gt hp1_pos]
        rw [h2step.1]; linarith
      have hnorm3 : l2Norm M (normScalarOp p M c hcoppM (φ₁ 0 η) (normScalarOp p M c hcoppM (φ₀ 0 η) f)) ≤
          Real.sqrt (1 - (4 * (p : ℝ) / (3 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5))) *
            Real.sin (Real.pi / (M : ℝ)) ^ 2 * Real.sin (Real.pi / (L' : ℝ)) ^ 2) * l2Norm M f := by
        unfold l2Norm; rw [← Real.sqrt_mul hrad3_nn]; exact Real.sqrt_le_sqrt hsq3
      have h39 : Real.sqrt (1 - (4 * (p : ℝ) / (3 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5))) *
            Real.sin (Real.pi / (M : ℝ)) ^ 2 * Real.sin (Real.pi / (L' : ℝ)) ^ 2) ≤
          Real.sqrt (1 - (2 * (p : ℝ) / (9 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5))) *
            Real.sin (Real.pi / (M : ℝ)) ^ 2 * Real.sin (Real.pi / (L' : ℝ)) ^ 2) := by
        apply Real.sqrt_le_sqrt
        have hle : 2 * (p : ℝ) / (9 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5)) ≤
            4 * (p : ℝ) / (3 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hpos : 0 ≤ (p : ℝ) * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5) := by positivity
          linarith
        have hsin_prod_nn : 0 ≤ Real.sin (Real.pi / (M : ℝ)) ^ 2 * Real.sin (Real.pi / (L' : ℝ)) ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_right hle hsin_prod_nn
        linarith
      exact ⟨hnorm3, le_trans hnorm3 (mul_le_mul_of_nonneg_right h39 (l2Norm_nonneg_b18 M f))⟩
  · -- Part 4: Sector `ξ = 0, η = 0, f ∈ V_⊥`: direct reduction to §2 Part 2!
    intro f hzm
    change l2Norm M (normScalarOp p M c hcoppM (φ₁ 0 0) (normScalarOp p M c hcoppM (φ₀ 0 0) f)) ≤ _
    have h0 : φ₀ 0 0 = 1 := by dsimp only [φ₀]; simp
    have h1 : φ₁ 0 0 = 1 := by dsimp only [φ₁]; simp
    rw [h0, h1]
    exact (universal_two_step_commutator_and_explicit_closed_form_1d_2d_poincare_gap.2.1
      p M c hp2 hM2 hcop2M hcoppM hcopcM).2 f hzm

/-! ## §4 (`[KB3B]`): Partially-Locked Mechanism B Quotient Reduction & `1D` `c_n`-Divisible Block Decomposition -/

/-- **§4 (`[KB3B]`): Universal Partially-Locked Mechanism B Quotient-Reduction Theorem & `1D` Block Decomposition**.
1. **True `2D` Partially-Locked Mechanism B (`d = gcd(|c_add|, M)`, `q_red = M / d`)**:
   For **EVERY** `p ≥ 2`, `M ≥ 2` (`gcd(M, 2p(p-1)) = 1`), `c_n : ℤ` (`gcd(|c_n|, M) = 1`), `c_add : ℤ`,
   and `ξ : ZMod M`, with `φ₀ = exp(2π i c_add ξ / M)`:
   - On the `d` **locked `z`-modes** (`q_red ∣ ξ.val`): `φ₀ = 1`, `1_M` is locked (`T_1 (1_M) = 1_M`), while
     **`100%` of `V_⊥` (dim `M - 1`) STILL contracts** by `√(1 - (2p/(p²+4p+5)) sin²(π/M)) < 1`;
   - On **ALL** `M - d` **unlocked `z`-modes** (`¬ (q_red ∣ ξ.val)`): **`100%` of `ℂ^M` (ZERO `V_⊥` restriction!)
     contracts** by `√(1 - (2p/(7(p²+4p+5))) sin²(π/M)) ≤ √(1 - (2p/(9(p²+4p+5))) sin²(π/M)) < 1`!
2. **`1D` `c_n`-Divisible Exact Block Decomposition (`d = gcd(|c_n|, M)`, `q_red = M / d`)**:
   For **EVERY** `p ≥ 2`, `M ≥ 2` (`gcd(M, 2p) = 1`), and arbitrary `c_n : ℤ`:
   - `V_quot(d)` and `V_free(d)` are **EXACTLY ORTHOGONAL**: `⟨f, g⟩ = 0` for all `f ∈ V_quot, g ∈ V_free`;
   - `C_{p, M, c_n}(1)` is **EXACTLY BLOCK-DIAGONAL**: preserves BOTH `V_quot` and `V_free`;
   - `1_M ∈ V_quot` is locked (`T_1 (1_M) = 1_M`);
   - Whenever `2 ≤ M / d` (i.e., `¬ (M ∣ c_n)`), **`100%` of `V_free` (dim `M - d`) contracts in `2` steps** by
     `√(1 - (2p / (p² + 4p + 5)) sin²(π / (M / d))) < 1`! -/
theorem universal_partially_locked_mechanism_b_quotient_reduction_and_block_decomposition :
    (∀ (p M : ℕ) [NeZero M] (c_n c_add : ℤ),
      2 ≤ p → 2 ≤ M →
      Nat.Coprime 2 M → ∀ (hcoppM : Nat.Coprime p M),
      Nat.Coprime (p - 1) M → Nat.Coprime c_n.natAbs M →
      let d : ℕ := Nat.gcd c_add.natAbs M
      let q_red : ℕ := M / d
      ∀ (ξ : ZMod M),
      let φ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (c_add * (ξ.val : ℤ) : ℂ) / (M : ℂ))
      (q_red ∣ ξ.val →
        φ₀ = 1 ∧
        normScalarOp p M c_n hcoppM φ₀ (fun _ => 1) = (fun _ => 1) ∧
        ∀ f : ZMod M → ℂ, IsZeroMean M f →
          l2Norm M (normScalarOp p M c_n hcoppM (φ₀ ^ 2) (normScalarOp p M c_n hcoppM φ₀ f)) ≤
            Real.sqrt (1 - (2 * (p : ℝ) / ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5)) * Real.sin (Real.pi / (M : ℝ)) ^ 2) *
              l2Norm M f) ∧
      (¬ (q_red ∣ ξ.val) →
        ∀ f : ZMod M → ℂ,
          l2Norm M (normScalarOp p M c_n hcoppM (φ₀ ^ 2) (normScalarOp p M c_n hcoppM φ₀ f)) ≤
            Real.sqrt (1 - (2 * (p : ℝ) / (7 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5))) * Real.sin (Real.pi / (M : ℝ)) ^ 2) *
              l2Norm M f ∧
          l2Norm M (normScalarOp p M c_n hcoppM (φ₀ ^ 2) (normScalarOp p M c_n hcoppM φ₀ f)) ≤
            Real.sqrt (1 - (2 * (p : ℝ) / (9 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5))) * Real.sin (Real.pi / (M : ℝ)) ^ 2) *
              l2Norm M f)) ∧
    (∀ (p M d : ℕ) [NeZero M] [NeZero d] (c_n : ℤ),
      2 ≤ p → 2 ≤ M →
      Nat.Coprime 2 M → ∀ (hcoppM : Nat.Coprime p M) (hd_eq : d = Nat.gcd c_n.natAbs M),
      let hd : d ∣ M := hd_eq ▸ Nat.gcd_dvd_right c_n.natAbs M
      let q_red : ℕ := M / d
      (∀ f g : ZMod M → ℂ, IsCosetConstant M d hd f → IsCosetZeroMean M d hd g → l2Inner M f g = 0) ∧
      (∀ f : ZMod M → ℂ, IsCosetConstant M d hd f → IsCosetConstant M d hd (scalarOp p M c_n hcoppM 1 f)) ∧
      (∀ f : ZMod M → ℂ, IsCosetZeroMean M d hd f → IsCosetZeroMean M d hd (scalarOp p M c_n hcoppM 1 f)) ∧
      (IsCosetConstant M d hd (fun _ => 1) ∧ normScalarOp p M c_n hcoppM 1 (fun _ => 1) = (fun _ => 1)) ∧
      (2 ≤ q_red →
        Real.sqrt (1 - (2 * (p : ℝ) / ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5)) * Real.sin (Real.pi / (q_red : ℝ)) ^ 2) < 1 ∧
        ∀ f : ZMod M → ℂ, IsCosetZeroMean M d hd f →
          l2Norm M (normScalarOp p M c_n hcoppM 1 (normScalarOp p M c_n hcoppM 1 f)) ≤
            Real.sqrt (1 - (2 * (p : ℝ) / ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5)) * Real.sin (Real.pi / (q_red : ℝ)) ^ 2) *
              l2Norm M f)) := by
  constructor
  · -- Part 1: True `2D` Partially-Locked Mechanism B!
    intro p M _ c_n c_add hp2 hM2 hcop2M hcoppM hcoppm1M hcopcnM
    dsimp only
    intro ξ
    set d : ℕ := Nat.gcd c_add.natAbs M
    set q_red : ℕ := M / d
    set φ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (c_add * (ξ.val : ℤ) : ℂ) / (M : ℂ))
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (NeZero.pos M)
    have hd_M : d ∣ M := Nat.gcd_dvd_right c_add.natAbs M
    have hd_c : d ∣ c_add.natAbs := Nat.gcd_dvd_left c_add.natAbs M
    have hM_eq : d * q_red = M := Nat.mul_div_cancel' hd_M
    have hcop_red : Nat.Coprime (c_add.natAbs / d) q_red := Nat.coprime_div_gcd_div_gcd hd_pos
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hp1C : ((p : ℂ) + 1) ≠ 0 := by
      have : ((p + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simpa [Nat.cast_add, Nat.cast_one] using this
    have h1_fix : normScalarOp p M c_n hcoppM 1 (fun _ => 1) = (fun _ => 1) := by
      ext n; unfold normScalarOp scalarOp; field_simp [hpC, hp1C]
    set ξ' : ZMod M := (c_add : ZMod M) * ξ
    have hφ_eq : φ₀ = Complex.exp (2 * Real.pi * Complex.I * (ξ'.val : ℂ) / (M : ℂ)) := by
      dsimp only [φ₀]
      rw [← Int.cast_mul]
      apply exp_two_pi_I_zmod_eq_b18 M (c_add * (ξ.val : ℤ)) (ξ'.val : ℤ)
      rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hξ'_zero_iff : ξ' = 0 ↔ q_red ∣ ξ.val := by
      have h1 : ξ' = 0 ↔ ((M : ℤ) ∣ c_add * (ξ.val : ℤ)) := by
        have hcast : ((c_add * (ξ.val : ℤ) : ℤ) : ZMod M) = ξ' := by
          dsimp only [ξ']; push_cast; simp
        rw [← hcast, ZMod.intCast_zmod_eq_zero_iff_dvd]
      rw [h1]
      have h2 : ((M : ℤ) ∣ c_add * (ξ.val : ℤ)) ↔ M ∣ c_add.natAbs * ξ.val := by
        rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
      rw [h2]
      have hc_eq : d * (c_add.natAbs / d) = c_add.natAbs := Nat.mul_div_cancel' hd_c
      set v : ℕ := ξ.val
      rw [← hM_eq, ← hc_eq, mul_assoc]
      rw [Nat.mul_dvd_mul_iff_left hd_pos]
      exact hcop_red.symm.dvd_mul_left
    constructor
    · intro hdvd
      have hξ'0 : ξ' = 0 := hξ'_zero_iff.mpr hdvd
      have hφ1 : φ₀ = 1 := by rw [hφ_eq, hξ'0]; simp
      refine ⟨hφ1, ?_, ?_⟩
      · change normScalarOp p M c_n hcoppM φ₀ (fun _ => 1) = (fun _ => 1)
        rw [hφ1]; exact h1_fix
      · intro f hzm
        rw [hφ1, one_pow]
        exact (universal_two_step_commutator_and_explicit_closed_form_1d_2d_poincare_gap.2.1
          p M c_n hp2 hM2 hcop2M hcoppM hcopcnM).2 f hzm
    · intro hndvd f
      have hξ'_ne : ξ' ≠ 0 := fun h0 => hndvd (hξ'_zero_iff.mp h0)
      have h2D := universal_two_step_commutator_and_explicit_closed_form_1d_2d_poincare_gap.2.2.1
        p M c_n hp2 hM2 hcop2M hcoppM hcoppm1M hcopcnM ξ' hξ'_ne
      change l2Norm M (normScalarOp p M c_n hcoppM (φ₀ ^ 2) (normScalarOp p M c_n hcoppM φ₀ f)) ≤ _ ∧
        l2Norm M (normScalarOp p M c_n hcoppM (φ₀ ^ 2) (normScalarOp p M c_n hcoppM φ₀ f)) ≤ _
      rw [hφ_eq]
      exact ⟨h2D.2.2 f, le_trans (h2D.2.2 f) (mul_le_mul_of_nonneg_right h2D.1 (l2Norm_nonneg_b18 M f))⟩
  · -- Part 2: `1D` `c_n`-Divisible Exact Block Decomposition `ℂ^M = V_quot(d) ⊕ V_free(d)`!
    intro p M d _ _ c_n hp2 hM2 hcop2M hcoppM hd_eq
    dsimp only
    subst hd_eq
    have hd_pos : 0 < Nat.gcd c_n.natAbs M := Nat.gcd_pos_of_pos_right _ (NeZero.pos M)
    have hd_M : Nat.gcd c_n.natAbs M ∣ M := Nat.gcd_dvd_right c_n.natAbs M
    have hd_c : Nat.gcd c_n.natAbs M ∣ c_n.natAbs := Nat.gcd_dvd_left c_n.natAbs M
    set d : ℕ := Nat.gcd c_n.natAbs M
    set q_red : ℕ := M / d
    let π : ZMod M →+* ZMod d := ZMod.castHom hd_M (ZMod d)
    have hc_mod_d : π (c_n : ZMod M) = 0 := by
      rw [map_intCast]
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      rw [← Int.natAbs_dvd_natAbs]
      simpa [Int.natAbs_natCast] using hd_c
    have hcop2d : Nat.Coprime 2 d := hcop2M.coprime_dvd_right hd_M
    have hcoppd : Nat.Coprime p d := hcoppM.coprime_dvd_right hd_M
    let upd : (ZMod d)ˣ := ZMod.unitOfCoprime p hcoppd
    let upM : (ZMod M)ˣ := ZMod.unitOfCoprime p hcoppM
    have hπ_up_inv : π ((upM⁻¹ : (ZMod M)ˣ) : ZMod M) = ((upd⁻¹ : (ZMod d)ˣ) : ZMod d) := by
      have h1 : (upd : ZMod d) * π ((upM⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := by
        have hpd : (upd : ZMod d) = π (upM : ZMod M) := by simp [upd, upM, π]
        rw [hpd, ← map_mul, Units.mul_inv, map_one]
      calc π ((upM⁻¹ : (ZMod M)ˣ) : ZMod M)
          = ((upd⁻¹ : (ZMod d)ˣ) : ZMod d) * ((upd : ZMod d) * π ((upM⁻¹ : (ZMod M)ˣ) : ZMod M)) := by
              rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = ((upd⁻¹ : (ZMod d)ˣ) : ZMod d) := by rw [h1, mul_one]
    have hπ_D : ∀ n : ZMod M, π (2 * n) = 2 * π n := fun n => by rw [map_mul, map_ofNat]
    have hπ_R : ∀ n : ZMod M,
        π (((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * n - (c_n : ZMod M))) =
          ((upd⁻¹ : (ZMod d)ˣ) : ZMod d) * (2 * π n) := fun n => by
      rw [map_mul, map_sub, map_mul, map_ofNat, hc_mod_d, sub_zero, hπ_up_inv]
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hp1C : ((p : ℂ) + 1) ≠ 0 := by
      have : ((p + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simpa [Nat.cast_add, Nat.cast_one] using this
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- (a) Exact orthogonality `⟨V_quot, V_free⟩ = 0`!
      intro f g ⟨f0, hf0⟩ hg
      unfold l2Inner
      have hfib : (∑ n : ZMod M, star (f n) * g n) =
          ∑ r : ZMod d, ∑ n ∈ Finset.univ.filter (fun n : ZMod M => π n = r), star (f n) * g n := by
        symm
        exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      rw [hfib]
      apply Finset.sum_eq_zero; intro r _
      have hcongr : ∑ n ∈ Finset.univ.filter (fun n : ZMod M => π n = r), star (f n) * g n =
          star (f0 r) * ∑ n ∈ Finset.univ.filter (fun n : ZMod M => π n = r), g n := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro n hn
        rw [hf0 n, (Finset.mem_filter.mp hn).2]
      rw [hcongr, hg r, mul_zero]
    · -- (b) `C_{p, M, c_n}(1)` preserves `V_quot`!
      intro f ⟨f0, hf0⟩
      refine ⟨fun r => f0 (2 * r) + (1 / (p : ℂ)) * f0 (((upd⁻¹ : (ZMod d)ˣ) : ZMod d) * (2 * r)), ?_⟩
      intro n
      unfold scalarOp
      rw [hf0 (2 * n), hf0 _, hπ_D n, hπ_R n]
    · -- (c) `C_{p, M, c_n}(1)` preserves `V_free`!
      intro f hf r
      unfold scalarOp
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      let eD := mulTwoPerm_b18 M hcop2M
      let eR : Equiv.Perm (ZMod M) := eD.trans (sigmaPerm_b18 p M c_n hcoppM)
      have hD_fib : (Finset.univ.filter (fun n : ZMod M => π n = r)).map eD.toEmbedding =
          Finset.univ.filter (fun m : ZMod M => π m = 2 * r) := by
        ext m
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨n, hn, rfl⟩
          change π (2 * n) = 2 * r
          rw [hπ_D n, hn]
        · intro hm
          refine ⟨eD.symm m, ?_, eD.apply_symm_apply m⟩
          have h2 : 2 * π (eD.symm m) = 2 * r := by
            rw [← hπ_D, show 2 * eD.symm m = eD (eD.symm m) from rfl, eD.apply_symm_apply, hm]
          let u2d : (ZMod d)ˣ := ZMod.unitOfCoprime 2 hcop2d
          have hu2d : (u2d : ZMod d) = 2 := by simp [u2d]
          calc π (eD.symm m) = ((u2d⁻¹ : (ZMod d)ˣ) : ZMod d) * (2 * π (eD.symm m)) := by
                  rw [← hu2d, ← mul_assoc, Units.inv_mul, one_mul]
            _ = ((u2d⁻¹ : (ZMod d)ˣ) : ZMod d) * (2 * r) := by rw [h2]
            _ = r := by rw [← hu2d, ← mul_assoc, Units.inv_mul, one_mul]
      have hR_fib : (Finset.univ.filter (fun n : ZMod M => π n = r)).map eR.toEmbedding =
          Finset.univ.filter (fun m : ZMod M => π m = ((upd⁻¹ : (ZMod d)ˣ) : ZMod d) * (2 * r)) := by
        ext m
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨n, hn, rfl⟩
          change π (((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * n - (c_n : ZMod M))) =
            ((upd⁻¹ : (ZMod d)ˣ) : ZMod d) * (2 * r)
          rw [hπ_R n, hn]
        · intro hm
          refine ⟨eR.symm m, ?_, eR.apply_symm_apply m⟩
          have hR_eq : ((upd⁻¹ : (ZMod d)ˣ) : ZMod d) * (2 * π (eR.symm m)) =
              ((upd⁻¹ : (ZMod d)ˣ) : ZMod d) * (2 * r) := by
            rw [← hπ_R]
            have heR_val : (((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * eR.symm m - (c_n : ZMod M))) = eR (eR.symm m) := rfl
            rw [heR_val, eR.apply_symm_apply, hm]
          let u2d : (ZMod d)ˣ := ZMod.unitOfCoprime 2 hcop2d
          have hu2d : (u2d : ZMod d) = 2 := by simp [u2d]
          have h2 : 2 * π (eR.symm m) = 2 * r := by
            calc 2 * π (eR.symm m) = (upd : ZMod d) * (((upd⁻¹ : (ZMod d)ˣ) : ZMod d) * (2 * π (eR.symm m))) := by
                    rw [← mul_assoc, Units.mul_inv, one_mul]
              _ = (upd : ZMod d) * (((upd⁻¹ : (ZMod d)ˣ) : ZMod d) * (2 * r)) := by rw [hR_eq]
              _ = 2 * r := by rw [← mul_assoc, Units.mul_inv, one_mul]
          calc π (eR.symm m) = ((u2d⁻¹ : (ZMod d)ˣ) : ZMod d) * (2 * π (eR.symm m)) := by
                  rw [← hu2d, ← mul_assoc, Units.inv_mul, one_mul]
            _ = ((u2d⁻¹ : (ZMod d)ˣ) : ZMod d) * (2 * r) := by rw [h2]
            _ = r := by rw [← hu2d, ← mul_assoc, Units.inv_mul, one_mul]
      have hS1 : ∑ n ∈ Finset.univ.filter (fun n : ZMod M => π n = r), f (2 * n) = 0 := by
        have := Finset.sum_map (Finset.univ.filter (fun n : ZMod M => π n = r)) eD.toEmbedding f
        rw [hD_fib, hf (2 * r)] at this
        exact this.symm
      have hS2 : ∑ n ∈ Finset.univ.filter (fun n : ZMod M => π n = r),
          f (((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * n - (c_n : ZMod M))) = 0 := by
        have := Finset.sum_map (Finset.univ.filter (fun n : ZMod M => π n = r)) eR.toEmbedding f
        rw [hR_fib, hf (((upd⁻¹ : (ZMod d)ˣ) : ZMod d) * (2 * r))] at this
        exact this.symm
      rw [hS1, hS2, mul_zero, add_zero]
    · -- (d) Exact lock on `V_quot` (`1_M`)!
      refine ⟨⟨fun _ => 1, fun _ => rfl⟩, ?_⟩
      ext n; unfold normScalarOp scalarOp; field_simp [hpC, hp1C]
    · -- (e) Quantitative `2`-step contraction `Poinc_1(M / d)` on `100%` of `V_free`!
      intro hq_red2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
      have hD_pos : (0 : ℝ) < (p : ℝ) ^ 2 + 4 * (p : ℝ) + 5 := by positivity
      have hsin_pos : 0 < Real.sin (Real.pi / (q_red : ℝ)) ^ 2 := sin_sq_pi_div_pos_b18 q_red hq_red2
      have hsin_le1 : Real.sin (Real.pi / (q_red : ℝ)) ^ 2 ≤ 1 := by
        have := Real.sin_sq_add_cos_sq (Real.pi / (q_red : ℝ))
        nlinarith [sq_nonneg (Real.cos (Real.pi / (q_red : ℝ)))]
      have hrad_nn : 0 ≤ 1 - (2 * (p : ℝ) / ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5)) *
          Real.sin (Real.pi / (q_red : ℝ)) ^ 2 := by
        have h1 : 2 * (p : ℝ) / ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5) ≤ 1 := by
          rw [div_le_one hD_pos]; nlinarith
        nlinarith
      constructor
      · calc Real.sqrt (1 - (2 * (p : ℝ) / ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5)) * Real.sin (Real.pi / (q_red : ℝ)) ^ 2)
            < Real.sqrt 1 := Real.sqrt_lt_sqrt hrad_nn (by
              have : 0 < (2 * (p : ℝ) / ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5)) * Real.sin (Real.pi / (q_red : ℝ)) ^ 2 := by positivity
              linarith)
          _ = 1 := Real.sqrt_one
      · intro f hf_free
        have hM_eq : d * q_red = M := Nat.mul_div_cancel' hd_M
        have hc_eq : d * (c_n.natAbs / d) = c_n.natAbs := Nat.mul_div_cancel' hd_c
        have hcop_red : Nat.Coprime (c_n.natAbs / d) q_red := Nat.coprime_div_gcd_div_gcd hd_pos
        have : NeZero q_red := ⟨by omega⟩
        -- Step 1: Every `q_red`-divisible Fourier mode of `f ∈ V_free` vanishes identically!
        have hdft_zero : ∀ k : ZMod M, q_red ∣ k.val → dft_b18 M f k = 0 := by
          intro k ⟨t, ht⟩
          have hconst : IsCosetConstant M d hd_M (charMod M k) := by
            refine ⟨fun r => charMod d (t : ZMod d) r, fun n => ?_⟩
            dsimp only
            rw [charMod_eq_exp_int_b18, charMod_eq_exp_int_b18]
            have hMdC : (M : ℂ) = (d : ℂ) * (q_red : ℂ) := by exact_mod_cast hM_eq.symm
            have hqC : (q_red : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have harg : 2 * Real.pi * Complex.I * ((k.val * n.val : ℤ) : ℂ) / (M : ℂ) =
                2 * Real.pi * Complex.I * (((t : ℤ) * (n.val : ℤ) : ℤ) : ℂ) / (d : ℂ) := by
              rw [ht, hMdC]; push_cast; field_simp [hqC, hdC]
            rw [harg]
            apply exp_two_pi_I_zmod_eq_b18 d
            push_cast
            have hcast : ((n.val : ℕ) : ZMod d) = π n := by
              have h1 : π ((n.val : ℕ) : ZMod M) = π n := by rw [ZMod.natCast_zmod_val]
              simp [π] at h1 ⊢
            rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hcast]
          -- Orthogonality `⟨charMod M k, f⟩ = 0`!
          rcases hconst with ⟨g0, hg0⟩
          unfold dft_b18
          have hfib : (∑ n : ZMod M, star (charMod M k n) * f n) =
              ∑ r : ZMod d, ∑ n ∈ Finset.univ.filter (fun n : ZMod M => π n = r),
                star (charMod M k n) * f n := by
            symm; exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
          rw [hfib]
          apply Finset.sum_eq_zero; intro r _
          have hcongr : ∑ n ∈ Finset.univ.filter (fun n : ZMod M => π n = r), star (charMod M k n) * f n =
              star (g0 r) * ∑ n ∈ Finset.univ.filter (fun n : ZMod M => π n = r), f n := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro n hn
            rw [hg0 n, (Finset.mem_filter.mp hn).2]
          rw [hcongr, hf_free r, mul_zero]
        -- Step 2: Fourier Poincaré lower bound at scale `q_red = M / d`:
        -- `4 sin²(π / q_red) * ‖f‖₂² ≤ ‖f - S_{-c_n} f‖₂²`!
        have hpoinc : 4 * Real.sin (Real.pi / (q_red : ℝ)) ^ 2 * l2SqNorm M f ≤
            l2SqNorm M (fun m => f m - (1 * star (1 : ℂ)) * f (m - (c_n : ZMod M))) := by
          have hF : 4 * Real.sin (Real.pi / (q_red : ℝ)) ^ 2 * ((M : ℝ) * l2SqNorm M f) ≤
              (M : ℝ) * l2SqNorm M (fun m => f m - (1 * star (1 : ℂ)) * f (m - (c_n : ZMod M))) := by
            rw [← dft_parseval_b18 M f,
              ← dft_parseval_b18 M (fun m => f m - (1 * star (1 : ℂ)) * f (m - (c_n : ZMod M)))]
            rw [Finset.mul_sum]
            apply Finset.sum_le_sum; intro k _
            by_cases hkd : q_red ∣ k.val
            · rw [hdft_zero k hkd, norm_zero, zero_pow (by decide), mul_zero]
              exact sq_nonneg _
            · rw [dft_sub_scale_shift_b18, norm_mul, mul_pow]
              apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
              set c' : ℤ := c_n / (d : ℤ)
              have hc_div : c_n = (d : ℤ) * c' := by
                have hdZ : (d : ℤ) ∣ c_n := by
                  rw [← Int.natAbs_dvd_natAbs]; simpa [Int.natAbs_natCast] using hd_c
                exact (Int.mul_ediv_cancel' hdZ).symm
              set r : ZMod q_red := -((k.val : ZMod q_red) * (c' : ZMod q_red))
              have hr_ne : r ≠ 0 := by
                intro hr0
                have hmul0 : (k.val : ZMod q_red) * (c' : ZMod q_red) = 0 := neg_eq_zero.mp hr0
                have hc'_natAbs : c'.natAbs = c_n.natAbs / d := by
                  have h1 : d * c'.natAbs = d * (c_n.natAbs / d) := by
                    rw [hc_eq]
                    have := congrArg Int.natAbs hc_div
                    simpa [Int.natAbs_mul, Int.natAbs_natCast] using this.symm
                  exact Nat.eq_of_mul_eq_mul_left hd_pos h1
                have hc'_unit : IsUnit (c' : ZMod q_red) :=
                  isUnit_intCast_of_coprime_b18 q_red c' (hc'_natAbs ▸ hcop_red)
                rcases hc'_unit with ⟨uc', huc'⟩
                have hk0 : (k.val : ZMod q_red) = 0 := by
                  calc (k.val : ZMod q_red)
                      = ((k.val : ZMod q_red) * (uc' : ZMod q_red)) * ((uc'⁻¹ : (ZMod q_red)ˣ) : ZMod q_red) := by
                          rw [mul_assoc, Units.mul_inv, mul_one]
                    _ = 0 := by rw [huc', hmul0, zero_mul]
                exact hkd ((ZMod.natCast_eq_zero_iff k.val q_red).mp hk0)
              have hr_pos : 1 ≤ r.val := Nat.succ_le_of_lt
                (Nat.pos_of_ne_zero fun h0 => hr_ne (by rw [← ZMod.natCast_zmod_val r, h0]; simp))
              have hr_lt : r.val < q_red := ZMod.val_lt r
              have hphase : (1 * star (1 : ℂ)) * star (charMod M k (c_n : ZMod M)) =
                  Complex.exp (((2 * Real.pi * (r.val : ℝ) / (q_red : ℝ) : ℝ) : ℂ) * Complex.I) := by
                rw [star_one, one_mul, one_mul, charMod_star_b18, charMod_eq_exp_int_b18]
                have hMdC : (M : ℂ) = (d : ℂ) * (q_red : ℂ) := by exact_mod_cast hM_eq.symm
                have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                have hqC : (q_red : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                have hstep1 : Complex.exp (2 * Real.pi * Complex.I * ((k.val * (-(c_n : ZMod M)).val : ℤ) : ℂ) / (M : ℂ)) =
                    Complex.exp (2 * Real.pi * Complex.I * (((-(k.val * c_n : ℤ) : ℤ)) : ℂ) / (M : ℂ)) := by
                  apply exp_two_pi_I_zmod_eq_b18 M (k.val * (-(c_n : ZMod M)).val : ℤ) (-(k.val * c_n : ℤ))
                  push_cast; simp
                rw [hstep1]
                have harg_red : 2 * Real.pi * Complex.I * (((-(k.val * c_n : ℤ) : ℤ)) : ℂ) / (M : ℂ) =
                    2 * Real.pi * Complex.I * (((-(k.val * c' : ℤ) : ℤ)) : ℂ) / (q_red : ℂ) := by
                  rw [hc_div, hMdC]; push_cast; field_simp [hdC, hqC]
                rw [harg_red]
                have hr_arg : (((2 * Real.pi * (r.val : ℝ) / (q_red : ℝ) : ℝ) : ℂ) * Complex.I) =
                    2 * Real.pi * Complex.I * ((r.val : ℤ) : ℂ) / (q_red : ℂ) := by push_cast; ring
                rw [hr_arg]
                apply exp_two_pi_I_zmod_eq_b18 q_red (-(k.val * c' : ℤ)) (r.val : ℤ)
                push_cast; rw [ZMod.natCast_zmod_val]
              rw [hphase, norm_one_sub_exp_I_sq_b18]
              have hhalf : 2 * Real.pi * (r.val : ℝ) / (q_red : ℝ) / 2 = Real.pi * (r.val : ℝ) / (q_red : ℝ) := by ring
              rw [hhalf]
              exact mul_le_mul_of_nonneg_left (sin_sq_pi_div_le_b18 q_red r.val hq_red2 hr_pos hr_lt) (by norm_num)
          nlinarith
        -- Step 3: Plug into `two_step_commutator_energy_bound_b18`!
        have h2step := two_step_commutator_energy_bound_b18 p M c_n hp2 hcop2M hcoppM 1 1 norm_one norm_one f
        have hsq_bd : l2SqNorm M (normScalarOp p M c_n hcoppM 1 (normScalarOp p M c_n hcoppM 1 f)) ≤
            (1 - (2 * (p : ℝ) / ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5)) * Real.sin (Real.pi / (q_red : ℝ)) ^ 2) *
              l2SqNorm M f := by
          have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by linarith
          have hcomb := le_trans hpoinc h2step.2
          have hfac : 0 < (p : ℝ) / (2 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5)) := by positivity
          have hmul := mul_le_mul_of_nonneg_left hcomb hfac.le
          have hL : (p : ℝ) / (2 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5)) *
              (4 * Real.sin (Real.pi / (q_red : ℝ)) ^ 2 * l2SqNorm M f) =
              (2 * (p : ℝ) / ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5)) * Real.sin (Real.pi / (q_red : ℝ)) ^ 2 * l2SqNorm M f := by
            field_simp [ne_of_gt hD_pos]; ring
          have hR : ∀ x : ℝ, (p : ℝ) / (2 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5)) *
              ((2 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5) / ((p : ℝ) + 1) ^ 2) * x) =
              ((p : ℝ) / ((p : ℝ) + 1) ^ 2) * x := fun x => by
            field_simp [ne_of_gt hD_pos, ne_of_gt hp1_pos]
          rw [hL, hR] at hmul
          rw [h2step.1]; linarith
        unfold l2Norm
        rw [← Real.sqrt_mul hrad_nn]
        exact Real.sqrt_le_sqrt hsq_bd

/-! ## §5: Master Unified Theorem (`[JX3A]` + `[JY3]` + `[JZ3]` + `[KA3]` + `[KB3B]`) -/

/-- **§5 Master Capstone**: Unifies all five Phase 25 Pillar 3 Batch 18 theorems into a single standalone
quantitative spectral-gap & quotient-reduction theorem:
1. Exact `1`-step Gram identity & prime-power `M = q^k` cosine spectral gap (`[JX3A]`);
2. Explicit `1D_n` `2`-step Poincaré spectral gap even at Mechanism A locked `q ∣ (p - 1)` (`[JY3]`/`[JZ3]`);
3. Complete explicit closed-form `3D` `(n, z, d)` `2`-step Poincaré spectral gap (`L'`-independent for `ξ ≠ 0`
   and locked-proof `6×`-sharper for `ξ = 0, η ≠ 0`) (`[KA3]++`);
4. Exact Mechanism A converse at `q ∣ gcd(M, p - 1)` (`[JY3]`);
5. True `2D` Partially-Locked Mechanism B + `1D` `c_n`-divisible exact `V_quot ⊕ V_free` block contraction (`[KB3B]`). -/
theorem universal_exact_gram_two_step_poincare_3d_and_partial_lock_b_master :
    (∀ (p q k : ℕ) [Fact (Nat.Prime q)] [NeZero (q ^ k)] (c ξ : ℤ),
      2 ≤ p → 1 ≤ k → ∀ (hcopq : Nat.Coprime q (2 * p * (p - 1))), Nat.Coprime ξ.natAbs q →
      let hcop_pq : Nat.Coprime p q := (hcopq.coprime_dvd_right
        (dvd_mul_of_dvd_left (dvd_mul_left p 2) (p - 1))).symm
      let hcop_pM : Nat.Coprime p (q ^ k) := hcop_pq.pow_right k
      let d : ℕ := orderOf (ZMod.unitOfCoprime p hcop_pq)
      let φ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) / ((q ^ k : ℕ) : ℂ))
      Real.sqrt (1 + 1 / (p : ℝ) ^ 2 + (2 / (p : ℝ)) * Real.cos (2 * Real.pi / (((q ^ k * d : ℕ) : ℝ)))) <
        ((p : ℝ) + 1) / (p : ℝ) ∧
      ∀ f : ZMod (q ^ k) → ℂ,
        l2Norm (q ^ k) (scalarOp p (q ^ k) c hcop_pM φ f) ≤
          Real.sqrt (1 + 1 / (p : ℝ) ^ 2 + (2 / (p : ℝ)) * Real.cos (2 * Real.pi / (((q ^ k * d : ℕ) : ℝ)))) *
            l2Norm (q ^ k) f) ∧
    (∀ (p M : ℕ) [NeZero M] (c : ℤ),
      2 ≤ p → 2 ≤ M → Nat.Coprime 2 M → ∀ (hcoppM : Nat.Coprime p M),
      Nat.Coprime c.natAbs M →
      ∀ f : ZMod M → ℂ, IsZeroMean M f →
        l2Norm M (normScalarOp p M c hcoppM 1 (normScalarOp p M c hcoppM 1 f)) ≤
          Real.sqrt (1 - (2 * (p : ℝ) / ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5)) * Real.sin (Real.pi / (M : ℝ)) ^ 2) *
            l2Norm M f) ∧
    (∀ (p M L' : ℕ) [NeZero M] [NeZero L'] (c : ℤ),
      2 ≤ p → 2 ≤ M →
      Nat.Coprime 2 M → ∀ (hcoppM : Nat.Coprime p M), Nat.Coprime c.natAbs M →
      let φ₀ : ZMod M → ZMod L' → ℂ := fun ξ η =>
        Complex.exp (2 * Real.pi * Complex.I * ((ξ.val : ℂ) / (M : ℂ) + (η.val : ℂ) / (L' : ℂ)))
      let φ₁ : ZMod M → ZMod L' → ℂ := fun ξ η =>
        Complex.exp (2 * Real.pi * Complex.I * ((2 * (ξ.val : ℂ)) / (M : ℂ) + (η.val : ℂ) / (L' : ℂ)))
      (Nat.Coprime (p - 1) M → ∀ (ξ : ZMod M) (η : ZMod L'), ξ ≠ 0 → ∀ f : ZMod M → ℂ,
        l2Norm M (normScalarOp p M c hcoppM (φ₁ ξ η) (normScalarOp p M c hcoppM (φ₀ ξ η) f)) ≤
          Real.sqrt (1 - (2 * (p : ℝ) / (9 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5))) * Real.sin (Real.pi / (M : ℝ)) ^ 2) *
            l2Norm M f) ∧
      (2 ≤ L' → ∀ (η : ZMod L'), η ≠ 0 → ∀ f : ZMod M → ℂ,
        l2Norm M (normScalarOp p M c hcoppM (φ₁ 0 η) (normScalarOp p M c hcoppM (φ₀ 0 η) f)) ≤
          Real.sqrt (1 - (4 * (p : ℝ) / (3 * ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5))) *
            Real.sin (Real.pi / (M : ℝ)) ^ 2 * Real.sin (Real.pi / (L' : ℝ)) ^ 2) * l2Norm M f)) ∧
    (∀ (p M q : ℕ) [NeZero M] (c : ℤ),
      2 ≤ p → 3 ≤ q → q ∣ M → q ∣ (p - 1) → ∀ (hcoppM : Nat.Coprime p M),
      let φ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((M / q : ℕ) : ℤ) * c : ℂ) / (M : ℂ))
      ∃ f : ZMod M → ℂ, 0 < l2Norm M f ∧
        l2Norm M (normScalarOp p M c hcoppM (φ₀ ^ 2) (normScalarOp p M c hcoppM φ₀ f)) = l2Norm M f) ∧
    (∀ (p M d : ℕ) [NeZero M] [NeZero d] (c_n : ℤ),
      2 ≤ p → 2 ≤ M → Nat.Coprime 2 M → ∀ (hcoppM : Nat.Coprime p M) (hd_eq : d = Nat.gcd c_n.natAbs M),
      let hd : d ∣ M := hd_eq ▸ Nat.gcd_dvd_right c_n.natAbs M
      let q_red : ℕ := M / d
      2 ≤ q_red →
      ∀ f : ZMod M → ℂ, IsCosetZeroMean M d hd f →
        l2Norm M (normScalarOp p M c_n hcoppM 1 (normScalarOp p M c_n hcoppM 1 f)) ≤
          Real.sqrt (1 - (2 * (p : ℝ) / ((p : ℝ) ^ 2 + 4 * (p : ℝ) + 5)) * Real.sin (Real.pi / (q_red : ℝ)) ^ 2) *
            l2Norm M f) := by
  refine ⟨universal_exact_gram_identity_and_one_step_prime_power_spectral_gap.2.1, ?_, ?_,
    universal_two_step_commutator_and_explicit_closed_form_1d_2d_poincare_gap.2.2.2, ?_⟩
  · intro p M _ c hp2 hM2 hcop2M hcoppM hcopcM f hzm
    exact (universal_two_step_commutator_and_explicit_closed_form_1d_2d_poincare_gap.2.1
      p M c hp2 hM2 hcop2M hcoppM hcopcM).2 f hzm
  · intro p M L' _ _ c hp2 hM2 hcop2M hcoppM hcopcM
    have h3D := universal_complete_3d_closed_form_two_step_poincare_spectral_gap p M L' c hp2 hM2 hcop2M hcoppM hcopcM
    exact ⟨fun hcop ξ η hξ f => (h3D.2.1 hcop ξ η hξ f).2,
      fun hL2 η hη f => ((h3D.2.2.1 hL2 η hη).2 f).1⟩
  · intro p M d _ _ c_n hp2 hM2 hcop2M hcoppM hd_eq
    dsimp only
    intro hq2 f hf
    exact ((universal_partially_locked_mechanism_b_quotient_reduction_and_block_decomposition.2
      p M d c_n hp2 hM2 hcop2M hcoppM hd_eq).2.2.2.2 hq2).2 f hf

end UniversalExactGramSingularValuesTwoStepPoincareSpectralGapAndPartialLockBQuotientReduction

end
