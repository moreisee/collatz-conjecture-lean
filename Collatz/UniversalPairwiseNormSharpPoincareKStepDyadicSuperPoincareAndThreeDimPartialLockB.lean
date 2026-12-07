module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Universal Pairwise-Norm Sharp Poincaré, General `k`-Step Dyadic Super-Poincaré Trilogy,
# and Complete `3D` Partially-Locked Mechanism B Decomposition

Phase 25 Pillar 3 (Batch 19, Reports `[KC3]` + `[KD3]` + `[KE3]`++): 100% pure-theory,
standalone Lean 4.36 formalization establishing:

1. **Exact `m`-Term Convex Pairwise-Norm Identity & Unified `6`-Term Sharp `2`-Step Poincaré
   (`§1`, `[KC3]`++)**:
   - Exact finite-sum pairwise-norm identity on `L²(ZMod M)`:
     `(∑ w_i) (∑ w_i ‖v_i‖₂²) - ‖∑ w_i v_i‖₂² = (1/2) ∑_{i, j} w_i w_j ‖v_i - v_j‖₂²`.
   - Sharp `2`-step `1D_n` (`V_⊥`) gap `√(1 - (2 p / (p + 1)²) sin²(π / M))` holding even at
     Mechanism A locked moduli `q ∣ (p - 1)`.
   - Sharp `2`-step `2D_{z ≠ 0}` & `3D_{ξ ≠ 0}` `L'`-independent gap
     `√(1 - (2 p / (7 (p + 1)²)) sin²(π / M))` via pure rational `32 ≤ 36`.
   - Sharp locked-proof `2`-step `3D_{ξ = 0, η ≠ 0}` zero-loss `e₀ ⊥ V_⊥` orthogonal max-bound
     `max (1 - (4 p / (p + 1)²) sin²(π / L')) (√(1 - (2 p / (p + 1)²) sin²(π / M)))`, which
     strictly dominates the harmonic-mean bound
     `√(1 - (2 p / (p + 1)²) · 4 sin²(π / M) sin²(π / L') / (sin²(π / M) + 4 sin²(π / L')))`.
2. **General `k`-Step Centroid-Variance Pairwise-Norm Theorem & Cubic-Polynomial `23/16 > 11/8`
   Dyadic Lower Bound (`§2`, `[KD3A]` + `[KE3]`++)**:
   - Exact `2^k`-word expansion + centroid-variance cancellation `(1 - k w₁)(w₁ / k) + w₁² = w₁ / k`:
     `‖f‖₂² - ‖T_{φ_{k-1}} ⋯ T_{φ_0} f‖₂² ≥ (p^{k-1} / (k (p + 1)^k)) ∑_{a < b < k} ‖f - (φ_b φ̄_a) S_{-p⁻¹ (2^b - 2^a) c} f‖₂²`.
   - Exact sum-of-squares polynomial identity
     `16 u³ - 28 u² + 14 u - 23/16 = 16 (u - 3/4)² (u - 1/2) + (2 u - 7/4)² ≥ 0` (`u ≥ 1/2`),
     proving `S_k(M) ≥ 23/16 > 11/8 > 1/2` for ALL odd `M ≥ 3` and ALL `k` with `M < 2^{k-1}`
     (ZERO extra steps beyond `k = ⌈log₂ M⌉ + 1`!).
3. **Complete `1D + 2D + 3D` Dyadic Super-Poincaré Trilogy — Breaking `O(1 / M²)` & Halving the
   `2D/3D_{ξ ≠ 0}` Decay Exponent (`§3`, `[KD3A]` + `[KE3]`++)**:
   - `1D_n` (`V_⊥`, even at locked `q ∣ p - 1`):
     `≤ √(1 - 23 p^{k-1} / (4 k (p + 1)^k)) ≤ √(1 - 11 p^{k-1} / (2 k (p + 1)^k))`.
   - `2D_{z ≠ 0}` & `3D_{ξ ≠ 0}` (`L'`-independent, `gcd(M, 2 p (p - 1)) = 1`):
     combining `k`-step centroid-variance (`ε ≥ 1/7`) with `1`-step contraction
     `‖T_{φ_{k-1}} ⋯ T_{φ_0} f‖₂ ≤ ‖T_{φ_0} f‖₂` (`ε ≤ 1/7`) cuts the decay exponent in half to
     match `1D`:
     `≤ √(1 - 23 p^{k-1} / (28 k (p + 1)^k)) ≤ √(1 - 11 p^{k-1} / (14 k (p + 1)^k))`
     `≤ √(1 - (p^{k-1} / (7 (p + 1)^k)) min (11 / (2 k)) (2 k (p / (p + 1))^k))`.
   - `3D_{ξ = 0, η ≠ 0}` (even at locked `q ∣ p - 1`, zero-loss `e₀ ⊥ V_⊥` orthogonal max-bound):
     `≤ max ((√(1 - (4 p / (p + 1)²) sin²(π / L'))) ^ k) (√(1 - 23 p^{k-1} / (4 k (p + 1)^k)))`.
4. **Complete `3D` Partially-Locked Mechanism B Decomposition (`§4`, `[KD3B]` + `[KE3]`++)**:
   For `d = gcd(|c_add|, M)` and ALL `L' ≥ 1`, ONLY `d` modes lock (`(M/d) ∣ ξ, η = 0, f ∈ ℂ · 1_M`),
   while ALL `M² L' - d` complement modes across Sectors S1 (`V_⊥`), S2 (`locked-z, η ≠ 0`), and
   S3 (`unlocked-z, ∀ η`) contract exponentially under BOTH sharp `2`-step `[KC3]` and `k`-step
   Dyadic Super-Poincaré bounds.
-/

@[expose] public section

namespace UniversalPairwiseNormSharpPoincareKStepDyadicSuperPoincareAndThreeDimPartialLockB

/-! ## §0. Core `L²(ZMod M)` Definitions, Transfer Operators, and Phases -/

/-- Standard `L²` inner product on `ZMod M → ℂ`. -/
def l2Inner {M : ℕ} [NeZero M] (f g : ZMod M → ℂ) : ℂ :=
  ∑ n : ZMod M, f n * star (g n)

/-- Squared `L²` norm on `ZMod M → ℂ`. -/
noncomputable def l2SqNorm {M : ℕ} [NeZero M] (f : ZMod M → ℂ) : ℝ :=
  ∑ n : ZMod M, ‖f n‖ ^ 2

/-- `L²` norm on `ZMod M → ℂ`. -/
noncomputable def l2Norm {M : ℕ} [NeZero M] (f : ZMod M → ℂ) : ℝ :=
  Real.sqrt (l2SqNorm f)

/-- Zero-mean subspace `V_⊥ ⊂ L²(ZMod M)`. -/
def IsZeroMean {M : ℕ} [NeZero M] (f : ZMod M → ℂ) : Prop :=
  ∑ n : ZMod M, f n = 0

/-- Additive Fourier character `e_r(n) = exp(2π i (r n).val / M)`. -/
noncomputable def charMod (M : ℕ) [NeZero M] (r n : ZMod M) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (((r * n).val : ℕ) : ℂ) / (M : ℂ))

/-- Translation operator `(S_s f)(n) = f(n + s)` on `ZMod M`. -/
def shiftOp {M : ℕ} [NeZero M] (s : ZMod M) (f : ZMod M → ℂ) : ZMod M → ℂ :=
  fun n => f (n + s)

/-- Even-branch doubling unitary `(U₂ f)(n) = f(2 n)` on `ZMod M`. -/
def doublingOp {M : ℕ} [NeZero M] (f : ZMod M → ℂ) : ZMod M → ℂ :=
  fun n => f (2 * n)

/-- Odd-branch affine unitary `(U_R f)(n) = f(p⁻¹ (2 n - c))` on `ZMod M`. -/
def oddBranchOp (p M : ℕ) [NeZero M] (c : ℤ) (f : ZMod M → ℂ) : ZMod M → ℂ :=
  fun n => f ((p : ZMod M)⁻¹ * (2 * n - (c : ZMod M)))

/-- Normalized scalar transfer operator `T_φ = (p / (p + 1)) U₂ + (φ / (p + 1)) U_R`. -/
noncomputable def normTransferOp (p M : ℕ) [NeZero M] (c : ℤ) (φ : ℂ) (f : ZMod M → ℂ) : ZMod M → ℂ :=
  fun n => ((p : ℂ) / ((p : ℂ) + 1)) * doublingOp f n +
    (φ / ((p : ℂ) + 1)) * oddBranchOp p M c f n

/-- General `k`-step composition `T_{φ_{k-1}} ∘ ⋯ ∘ T_{φ_0}` of normalized transfer operators. -/
noncomputable def kStepTransferOp (p M : ℕ) [NeZero M] (c : ℤ) :
    ∀ {k : ℕ}, (Fin k → ℂ) → (ZMod M → ℂ) → (ZMod M → ℂ)
  | 0, _, f => f
  | _ + 1, φ, f =>
      normTransferOp p M c (φ (Fin.last _))
        (kStepTransferOp p M c (fun t => φ t.castSucc) f)

/-- Unified `3D` phase `φ_t(ξ, η) = exp(2π i ((2^t ξ mod M)/M + η/L'))` on `ZMod M × ZMod L'`. -/
noncomputable def threeDimPhase (M L' : ℕ) [NeZero M] [NeZero L'] (ξ : ZMod M) (η : ZMod L') (t : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    (((((2 ^ t : ℕ) : ZMod M) * ξ).val : ℂ) / (M : ℂ) + (η.val : ℂ) / (L' : ℂ)))

/-- Dyadic `k`-step pair-difference sine-squared sum `∑_{0 ≤ a < b < k} sin²(π (2^b - 2^a) r / M)`. -/
noncomputable def dyadicSinSqSum (k M r : ℕ) : ℝ :=
  ∑ a : Fin k, ∑ b : Fin k,
    if a < b then
      (Real.sin (Real.pi * (((2 ^ (b : ℕ) - 2 ^ (a : ℕ)) * r : ℕ) : ℝ) / (M : ℝ))) ^ 2
    else 0

/-! ### Private Algebraic, Unitary, Fourier, and Dyadic Lemmas -/

private theorem l2SqNorm_nonneg_b19 {M : ℕ} [NeZero M] (f : ZMod M → ℂ) :
    0 ≤ l2SqNorm f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem l2Norm_nonneg_b19 {M : ℕ} [NeZero M] (f : ZMod M → ℂ) :
    0 ≤ l2Norm f :=
  Real.sqrt_nonneg _

private theorem l2Norm_sq_b19 {M : ℕ} [NeZero M] (f : ZMod M → ℂ) :
    l2Norm f ^ 2 = l2SqNorm f :=
  Real.sq_sqrt (l2SqNorm_nonneg_b19 f)

private theorem l2Norm_le_of_sq_b19 {M : ℕ} [NeZero M] {f g : ZMod M → ℂ} {c : ℝ}
    (hc : 0 ≤ c) (h : l2SqNorm g ≤ c ^ 2 * l2SqNorm f) :
    l2Norm g ≤ c * l2Norm f := by
  unfold l2Norm
  calc
    Real.sqrt (l2SqNorm g) ≤ Real.sqrt (c ^ 2 * l2SqNorm f) := Real.sqrt_le_sqrt h
    _ = Real.sqrt (c ^ 2) * Real.sqrt (l2SqNorm f) := Real.sqrt_mul (sq_nonneg c) _
    _ = c * Real.sqrt (l2SqNorm f) := by rw [Real.sqrt_sq hc]

private theorem l2Norm_le_sqrt_of_sq_b19 {M : ℕ} [NeZero M] {f g : ZMod M → ℂ} {c : ℝ}
    (hc : 0 ≤ c) (h : l2SqNorm g ≤ c * l2SqNorm f) :
    l2Norm g ≤ Real.sqrt c * l2Norm f :=
  l2Norm_le_of_sq_b19 (Real.sqrt_nonneg c) (by rwa [Real.sq_sqrt hc])

private theorem norm_sq_eq_mul_star_re_b19 (z : ℂ) :
    ‖z‖ ^ 2 = (z * star z).re := by
  have h1 : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  rw [h1, Complex.ofReal_re]

private theorem norm_sub_sq_complex_b19 (z w : ℂ) :
    ‖z - w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * (z * star w).re := by
  rw [norm_sq_eq_mul_star_re_b19 (z - w), norm_sq_eq_mul_star_re_b19 z,
    norm_sq_eq_mul_star_re_b19 w]
  have hre : (w * star z).re = (z * star w).re := by
    have hst : star (z * star w) = w * star z := by
      rw [star_mul, star_star, mul_comm]
    rw [← hst, Complex.star_def, Complex.conj_re]
  have hexp : (z - w) * star (z - w) = z * star z - z * star w - w * star z + w * star w := by
    rw [star_sub]; ring
  rw [hexp, Complex.add_re, Complex.sub_re, Complex.sub_re, hre]
  ring

private theorem pairwise_norm_identity_complex_b19 {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (z : ι → ℂ) :
    (∑ i, w i) * (∑ i, w i * ‖z i‖ ^ 2) - ‖∑ i, (w i : ℂ) * z i‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ i, ∑ j, w i * w j * ‖z i - z j‖ ^ 2 := by
  have hcross :
      ‖∑ i, (w i : ℂ) * z i‖ ^ 2 =
        ∑ i, ∑ j, w i * w j * (z i * star (z j)).re := by
    rw [norm_sq_eq_mul_star_re_b19, star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, star_mul, Complex.star_def, Complex.conj_ofReal]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmul : (w i : ℂ) * z i * ((starRingEnd ℂ) (z j) * (w j : ℂ)) =
        ((w i * w j : ℝ) : ℂ) * (z i * star (z j)) := by
      rw [Complex.star_def, Complex.ofReal_mul]; ring
    rw [hmul, Complex.re_ofReal_mul, Complex.star_def]
  have hrhs :
      ∑ i, ∑ j, w i * w j * ‖z i - z j‖ ^ 2 =
        ∑ i, ∑ j, (w i * w j * ‖z i‖ ^ 2 + w i * w j * ‖z j‖ ^ 2 -
          2 * (w i * w j * (z i * star (z j)).re)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [norm_sub_sq_complex_b19]; ring
  rw [hrhs]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 :
      ∑ i, ∑ j, w i * w j * ‖z i‖ ^ 2 = (∑ j, w j) * (∑ i, w i * ‖z i‖ ^ 2) := by
    have hstep : ∀ i, ∑ j, w i * w j * ‖z i‖ ^ 2 = (w i * ‖z i‖ ^ 2) * ∑ j, w j := by
      intro i
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hstep, ← Finset.sum_mul]
    ring
  have h2 :
      ∑ i, ∑ j, w i * w j * ‖z j‖ ^ 2 = (∑ i, w i) * (∑ j, w j * ‖z j‖ ^ 2) := by
    have hstep : ∀ i, ∑ j, w i * w j * ‖z j‖ ^ 2 = w i * ∑ j, w j * ‖z j‖ ^ 2 := by
      intro i
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hstep, ← Finset.sum_mul]
  rw [h1, h2, ← hcross]
  ring

private theorem pairwise_norm_identity_l2_b19 {M : ℕ} [NeZero M] {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (v : ι → (ZMod M → ℂ)) :
    (∑ i, w i) * (∑ i, w i * l2SqNorm (v i)) -
        l2SqNorm (fun n => ∑ i, (w i : ℂ) * v i n) =
      (1 / 2 : ℝ) * ∑ i, ∑ j, w i * w j * l2SqNorm (fun n => v i n - v j n) := by
  have hpt :
      ∑ n : ZMod M,
          ((∑ i, w i) * (∑ i, w i * ‖v i n‖ ^ 2) - ‖∑ i, (w i : ℂ) * v i n‖ ^ 2) =
        ∑ n : ZMod M, ((1 / 2 : ℝ) * ∑ i, ∑ j, w i * w j * ‖v i n - v j n‖ ^ 2) := by
    refine Finset.sum_congr rfl fun n _ => pairwise_norm_identity_complex_b19 w (fun i => v i n)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hpt
  have hlhs1 :
      ∑ n : ZMod M, ∑ i : ι, w i * ‖v i n‖ ^ 2 = ∑ i : ι, w i * l2SqNorm (v i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold l2SqNorm
    rw [Finset.mul_sum]
  have hrhs1 :
      ∑ n : ZMod M, ∑ i : ι, ∑ j : ι, w i * w j * ‖v i n - v j n‖ ^ 2 =
        ∑ i : ι, ∑ j : ι, w i * w j * l2SqNorm (fun n => v i n - v j n) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold l2SqNorm
    rw [Finset.mul_sum]
  rw [hlhs1, hrhs1] at hpt
  exact hpt

private theorem centroid_variance_l2_b19 {M k : ℕ} [NeZero M]
    (z : ZMod M → ℂ) (v : Fin k → (ZMod M → ℂ)) :
    (1 / 2 : ℝ) * ∑ a : Fin k, ∑ b : Fin k, l2SqNorm (fun n => v a n - v b n) ≤
      (k : ℝ) * ∑ a : Fin k, l2SqNorm (fun n => z n - v a n) := by
  have hid := pairwise_norm_identity_l2_b19 (M := M) (fun _ : Fin k => (1 : ℝ))
    (fun a n => z n - v a n)
  have hwsum : ∑ _ : Fin k, (1 : ℝ) = (k : ℝ) := by simp
  have hdiff : ∀ a b : Fin k,
      l2SqNorm (fun n => (z n - v a n) - (z n - v b n)) =
        l2SqNorm (fun n => v a n - v b n) := by
    intro a b
    unfold l2SqNorm
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only
    have heq : (z n - v a n) - (z n - v b n) = -(v a n - v b n) := by ring
    rw [heq, norm_neg]
  simp_rw [hwsum, one_mul, hdiff, Complex.ofReal_one] at hid
  have hnn : 0 ≤ l2SqNorm (fun n => ∑ a : Fin k, (1 : ℂ) * (z n - v a n)) :=
    l2SqNorm_nonneg_b19 _
  linarith

private theorem half_all_pairs_eq_ordered_pairs_b19 {k : ℕ} (F : Fin k → Fin k → ℝ)
    (hsym : ∀ a b, F a b = F b a) (hdiag : ∀ a, F a a = 0) :
    (1 / 2 : ℝ) * ∑ a : Fin k, ∑ b : Fin k, F a b =
      ∑ a : Fin k, ∑ b : Fin k, if a < b then F a b else 0 := by
  have hsplit :
      ∑ a : Fin k, ∑ b : Fin k, F a b =
        (∑ a : Fin k, ∑ b : Fin k, if a < b then F a b else 0) +
          (∑ a : Fin k, ∑ b : Fin k, if b < a then F a b else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rcases lt_trichotomy a b with hlt | heq | hgt
    · have hnot : ¬ b < a := not_lt_of_gt hlt
      simp only [hlt, hnot, ↓reduceIte, add_zero]
    · subst heq
      simp only [lt_irrefl, ↓reduceIte, add_zero, hdiag]
    · have hnot : ¬ a < b := not_lt_of_gt hgt
      simp only [hnot, hgt, ↓reduceIte, zero_add]
  have hswap :
      ∑ a : Fin k, ∑ b : Fin k, (if b < a then F a b else 0) =
        ∑ a : Fin k, ∑ b : Fin k, (if a < b then F a b else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases h : a < b
    · simp only [h, ↓reduceIte, hsym]
    · simp only [h, ↓reduceIte]
  rw [hsplit, hswap]
  ring

private theorem isUnit_natCast_of_coprime_b19 {a M : ℕ} [NeZero M] (hcop : Nat.Coprime a M) :
    IsUnit (a : ZMod M) :=
  (ZMod.isUnit_iff_coprime a M).2 hcop

private theorem isUnit_intCast_of_coprime_b19 {c : ℤ} {M : ℕ} [NeZero M]
    (hcop : Nat.Coprime c.natAbs M) :
    IsUnit (c : ZMod M) := by
  rcases Int.natAbs_eq c with hc | hc
  · have hcast : (c : ZMod M) = ((c.natAbs : ℕ) : ZMod M) := by
      conv_lhs => rw [hc]
      simp
    rw [hcast]
    exact isUnit_natCast_of_coprime_b19 hcop
  · have hcast : (c : ZMod M) = -((c.natAbs : ℕ) : ZMod M) := by
      conv_lhs => rw [hc]
      simp
    rw [hcast]
    exact (isUnit_natCast_of_coprime_b19 hcop).neg

private theorem isUnit_inv_zmod_b19 {M : ℕ} [NeZero M] {x : ZMod M} (hx : IsUnit x) :
    IsUnit x⁻¹ := by
  have hinv_eq : x⁻¹ = ((hx.unit⁻¹ : (ZMod M)ˣ) : ZMod M) := by
    have hmul : x * ((hx.unit⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := by
      simp
    have hmul2 : x⁻¹ * x = 1 := ZMod.inv_mul_of_unit _ hx
    calc
      x⁻¹ = x⁻¹ * (x * ((hx.unit⁻¹ : (ZMod M)ˣ) : ZMod M)) := by rw [hmul, mul_one]
      _ = (x⁻¹ * x) * ((hx.unit⁻¹ : (ZMod M)ˣ) : ZMod M) := by ring
      _ = ((hx.unit⁻¹ : (ZMod M)ˣ) : ZMod M) := by rw [hmul2, one_mul]
  rw [hinv_eq]
  exact hx.unit⁻¹.isUnit

private def mulUnitEquiv_b19 {M : ℕ} [NeZero M] (u : (ZMod M)ˣ) : ZMod M ≃ ZMod M where
  toFun x := (u : ZMod M) * x
  invFun x := ((u⁻¹ : (ZMod M)ˣ) : ZMod M) * x
  left_inv x := by dsimp only; rw [← mul_assoc, Units.inv_mul, one_mul]
  right_inv x := by dsimp only; rw [← mul_assoc, Units.mul_inv, one_mul]

private def affineEquiv_b19 {M : ℕ} [NeZero M] (u : (ZMod M)ˣ) (b : ZMod M) :
    ZMod M ≃ ZMod M where
  toFun x := (u : ZMod M) * x + b
  invFun x := ((u⁻¹ : (ZMod M)ˣ) : ZMod M) * (x - b)
  left_inv x := by dsimp only; rw [add_sub_cancel_right, ← mul_assoc, Units.inv_mul, one_mul]
  right_inv x := by dsimp only; rw [← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel]

private theorem affineEquiv_b19_apply {M : ℕ} [NeZero M] (u : (ZMod M)ˣ) (b x : ZMod M) :
    affineEquiv_b19 u b x = (u : ZMod M) * x + b := rfl

private theorem l2SqNorm_comp_equiv_b19 {M : ℕ} [NeZero M] (e : ZMod M ≃ ZMod M)
    (f : ZMod M → ℂ) :
    l2SqNorm (fun n => f (e n)) = l2SqNorm f :=
  Fintype.sum_equiv e (fun n => ‖f (e n)‖ ^ 2) (fun n => ‖f n‖ ^ 2) (fun _ => rfl)

private theorem shiftOp_preserves_l2SqNorm_b19 {M : ℕ} [NeZero M] (s : ZMod M)
    (f : ZMod M → ℂ) :
    l2SqNorm (shiftOp s f) = l2SqNorm f :=
  l2SqNorm_comp_equiv_b19 (Equiv.addRight s) f

private theorem doublingOp_preserves_l2SqNorm_b19 {M : ℕ} [NeZero M]
    (hcop2 : Nat.Coprime 2 M) (f : ZMod M → ℂ) :
    l2SqNorm (doublingOp f) = l2SqNorm f := by
  have hu2 : IsUnit (2 : ZMod M) := by
    simpa using isUnit_natCast_of_coprime_b19 (a := 2) hcop2
  let e : ZMod M ≃ ZMod M := mulUnitEquiv_b19 hu2.unit
  have he : ∀ n : ZMod M, doublingOp f n = f (e n) := fun n => by
    simp [doublingOp, e, mulUnitEquiv_b19]
  simp_rw [l2SqNorm, he]
  exact l2SqNorm_comp_equiv_b19 e f

private theorem oddBranchOp_preserves_l2SqNorm_b19 {p M : ℕ} [NeZero M]
    (hcop : Nat.Coprime M (2 * p)) (c : ℤ) (f : ZMod M → ℂ) :
    l2SqNorm (oddBranchOp p M c f) = l2SqNorm f := by
  have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop).1.symm
  have hcopp : Nat.Coprime p M := (Nat.coprime_mul_iff_right.1 hcop).2.symm
  have hu2 : IsUnit (2 : ZMod M) := by
    simpa using isUnit_natCast_of_coprime_b19 (a := 2) hcop2
  have hup : IsUnit (p : ZMod M) := isUnit_natCast_of_coprime_b19 hcopp
  have ha : IsUnit ((p : ZMod M)⁻¹ * 2) := (isUnit_inv_zmod_b19 hup).mul hu2
  let e : ZMod M ≃ ZMod M := affineEquiv_b19 ha.unit (-((p : ZMod M)⁻¹ * (c : ZMod M)))
  have he : ∀ n : ZMod M, oddBranchOp p M c f n = f (e n) := fun n => by
    dsimp only [oddBranchOp, e]
    rw [affineEquiv_b19_apply, IsUnit.unit_spec]
    congr 1; ring
  simp_rw [l2SqNorm, he]
  exact l2SqNorm_comp_equiv_b19 e f

private theorem one_step_energy_defect_b19 {p M : ℕ} [NeZero M]
    (hcop : Nat.Coprime M (2 * p)) (c : ℤ) {φ : ℂ} (hφ : ‖φ‖ = 1) (f : ZMod M → ℂ) :
    l2SqNorm f - l2SqNorm (normTransferOp p M c φ f) =
      ((p : ℝ) / ((p : ℝ) + 1) ^ 2) *
        l2SqNorm (fun n => doublingOp f n - φ * oddBranchOp p M c f n) := by
  have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop).1.symm
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  let w : Bool → ℝ := fun b => if b then (1 : ℝ) / ((p : ℝ) + 1) else (p : ℝ) / ((p : ℝ) + 1)
  let v : Bool → (ZMod M → ℂ) := fun b n =>
    if b then φ * oddBranchOp p M c f n else doublingOp f n
  have hid := pairwise_norm_identity_l2_b19 (M := M) w v
  have hwsum : ∑ b : Bool, w b = 1 := by
    simp only [Fintype.sum_bool, w, Bool.false_eq_true, ↓reduceIte]
    field_simp [hp1]
    ring
  have hv_false : l2SqNorm (v false) = l2SqNorm f := by
    simpa [v] using doublingOp_preserves_l2SqNorm_b19 hcop2 f
  have hv_true : l2SqNorm (v true) = l2SqNorm f := by
    have h1 : l2SqNorm (v true) = l2SqNorm (oddBranchOp p M c f) := by
      unfold l2SqNorm
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [v, ↓reduceIte, norm_mul, hφ, one_mul]
    rw [h1, oddBranchOp_preserves_l2SqNorm_b19 hcop c f]
  have hcomb : (fun n => ∑ b : Bool, (w b : ℂ) * v b n) = normTransferOp p M c φ f := by
    funext n
    simp only [Fintype.sum_bool, w, v, normTransferOp, Bool.false_eq_true, ↓reduceIte]
    push_cast
    ring
  have hlhs_w : ∑ b : Bool, w b * l2SqNorm (v b) = l2SqNorm f := by
    simp only [Fintype.sum_bool, hv_true, hv_false, ← add_mul]
    have hadd : w true + w false = 1 := by
      simpa [Fintype.sum_bool] using hwsum
    rw [hadd, one_mul]
  have hrhs_s :
      (1 / 2 : ℝ) * ∑ a : Bool, ∑ b : Bool, w a * w b * l2SqNorm (fun n => v a n - v b n) =
        ((p : ℝ) / ((p : ℝ) + 1) ^ 2) *
          l2SqNorm (fun n => doublingOp f n - φ * oddBranchOp p M c f n) := by
    have hz : l2SqNorm (fun _ : ZMod M => (0 : ℂ)) = 0 := by simp [l2SqNorm]
    have hsym :
        l2SqNorm (fun n => φ * oddBranchOp p M c f n - doublingOp f n) =
          l2SqNorm (fun n => doublingOp f n - φ * oddBranchOp p M c f n) := by
      unfold l2SqNorm
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [norm_sub_rev]
    simp only [Fintype.sum_bool, v, w, Bool.false_eq_true, ↓reduceIte, sub_self, hz, mul_zero,
      add_zero, zero_add, hsym]
    field_simp [hp1]; ring
  rw [hwsum, one_mul, hlhs_w, hcomb, hrhs_s] at hid
  exact hid

private theorem normTransferOp_contraction_b19 {p M : ℕ} [NeZero M]
    (hcop : Nat.Coprime M (2 * p)) (c : ℤ) {φ : ℂ} (hφ : ‖φ‖ = 1) (f : ZMod M → ℂ) :
    l2SqNorm (normTransferOp p M c φ f) ≤ l2SqNorm f := by
  have hdef := one_step_energy_defect_b19 hcop c hφ f
  have hnn : 0 ≤ ((p : ℝ) / ((p : ℝ) + 1) ^ 2) *
      l2SqNorm (fun n => doublingOp f n - φ * oddBranchOp p M c f n) :=
    mul_nonneg (by positivity) (l2SqNorm_nonneg_b19 _)
  linarith

private theorem kStepTransferOp_le_first_step_b19 {p M : ℕ} [NeZero M]
    (hcop : Nat.Coprime M (2 * p)) (c : ℤ) :
    ∀ {k : ℕ} (hk : 0 < k) (φ : Fin k → ℂ), (∀ t, ‖φ t‖ = 1) →
      ∀ f : ZMod M → ℂ,
        l2SqNorm (kStepTransferOp p M c φ f) ≤
          l2SqNorm (normTransferOp p M c (φ ⟨0, hk⟩) f)
  | 0, hk, _, _, _ => absurd hk (Nat.lt_irrefl 0)
  | 1, _, φ, _, f => by
      simp only [kStepTransferOp, Fin.last]
      exact le_rfl
  | k + 2, _, φ, hφ, f => by
      have hstep :
          l2SqNorm (kStepTransferOp p M c φ f) ≤
            l2SqNorm (kStepTransferOp p M c (fun t => φ t.castSucc) f) := by
        simpa [kStepTransferOp] using
          normTransferOp_contraction_b19 hcop c (hφ (Fin.last (k + 1)))
            (kStepTransferOp p M c (fun t => φ t.castSucc) f)
      have hih := kStepTransferOp_le_first_step_b19 hcop c (k := k + 1) (Nat.succ_pos k)
        (fun t => φ t.castSucc) (fun t => hφ t.castSucc) f
      exact le_trans hstep hih

/-! ### Exact `2^k`-Word Expansion and General `k`-Step Centroid-Variance Theorem -/

private def wordOp (p M : ℕ) [NeZero M] (c : ℤ) :
    ∀ {k : ℕ}, (Fin k → Bool) → (ZMod M → ℂ) → (ZMod M → ℂ)
  | 0, _, f => f
  | _ + 1, b, f =>
      if b (Fin.last _) then
        oddBranchOp p M c (wordOp p M c (fun t => b t.castSucc) f)
      else
        doublingOp (wordOp p M c (fun t => b t.castSucc) f)

private noncomputable def wordWeight (p : ℕ) {k : ℕ} (b : Fin k → Bool) : ℝ :=
  ∏ t : Fin k, if b t then (1 : ℝ) / ((p : ℝ) + 1) else (p : ℝ) / ((p : ℝ) + 1)

private def wordPhase {k : ℕ} (φ : Fin k → ℂ) (b : Fin k → Bool) : ℂ :=
  ∏ t : Fin k, if b t then φ t else 1

private def wordVec (p M : ℕ) [NeZero M] (c : ℤ) {k : ℕ}
    (φ : Fin k → ℂ) (f : ZMod M → ℂ) (b : Fin k → Bool) : ZMod M → ℂ :=
  fun n => wordPhase φ b * wordOp p M c b f n

private def snocBool_b19 {k : ℕ} (b : Fin k → Bool) (x : Bool) : Fin (k + 1) → Bool :=
  Fin.snoc b x

private def wordSplitEquiv_b19 (k : ℕ) :
    ((Fin k → Bool) × Bool) ≃ (Fin (k + 1) → Bool) where
  toFun p := Fin.snoc p.1 p.2
  invFun b := (fun t => b t.castSucc, b (Fin.last k))
  left_inv p := by
    ext t
    · simp [Fin.snoc_castSucc]
    · simp [Fin.snoc_last]
  right_inv b := by
    funext t
    refine Fin.lastCases ?_ ?_ t
    · simp [Fin.snoc_last]
    · intro i
      simp [Fin.snoc_castSucc]

private theorem wordWeight_nonneg_b19 (p : ℕ) {k : ℕ} (b : Fin k → Bool) :
    0 ≤ wordWeight p b :=
  Finset.prod_nonneg fun t _ => by
    by_cases h : b t <;> simp only [h, ↓reduceIte] <;> positivity

private theorem sum_wordWeight_eq_one_b19 (p : ℕ) :
    ∀ k : ℕ, ∑ b : Fin k → Bool, wordWeight p b = 1
  | 0 => by simp [wordWeight]
  | k + 1 => by
      have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
      let e := wordSplitEquiv_b19 k
      rw [← Fintype.sum_equiv e (fun q => wordWeight p (e q)) (fun b => wordWeight p b)
        (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      have hterm : ∀ b : Fin k → Bool, ∀ x : Bool,
          wordWeight p (e (b, x)) =
            wordWeight p b * (if x then (1 : ℝ) / ((p : ℝ) + 1) else (p : ℝ) / ((p : ℝ) + 1)) := by
        intro b x
        unfold wordWeight
        rw [Fin.prod_univ_castSucc]
        simp only [e, wordSplitEquiv_b19, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last]
      simp only [hterm, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, ← mul_add]
      have hadd : (1 : ℝ) / ((p : ℝ) + 1) + (p : ℝ) / ((p : ℝ) + 1) = 1 := by
        field_simp [hp1]; ring
      simp_rw [hadd, mul_one]
      exact sum_wordWeight_eq_one_b19 p k

private theorem wordOp_preserves_l2SqNorm_b19 {p M : ℕ} [NeZero M]
    (hcop : Nat.Coprime M (2 * p)) (c : ℤ) :
    ∀ {k : ℕ} (b : Fin k → Bool) (f : ZMod M → ℂ),
      l2SqNorm (wordOp p M c b f) = l2SqNorm f
  | 0, _, f => rfl
  | _ + 1, b, f => by
      have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop).1.symm
      dsimp only [wordOp]
      cases hb : b (Fin.last _) with
      | true =>
          simp only [↓reduceIte]
          rw [oddBranchOp_preserves_l2SqNorm_b19 hcop c,
            wordOp_preserves_l2SqNorm_b19 hcop c]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [doublingOp_preserves_l2SqNorm_b19 hcop2,
            wordOp_preserves_l2SqNorm_b19 hcop c]

private theorem norm_wordPhase_b19 {k : ℕ} {φ : Fin k → ℂ} (hφ : ∀ t, ‖φ t‖ = 1)
    (b : Fin k → Bool) :
    ‖wordPhase φ b‖ = 1 := by
  unfold wordPhase
  rw [norm_prod]
  refine Finset.prod_eq_one fun t _ => ?_
  cases hb : b t with
  | true => simp only [↓reduceIte, hφ t]
  | false => simp only [Bool.false_eq_true, ↓reduceIte, norm_one]

private theorem wordVec_preserves_l2SqNorm_b19 {p M : ℕ} [NeZero M]
    (hcop : Nat.Coprime M (2 * p)) (c : ℤ) {k : ℕ} {φ : Fin k → ℂ} (hφ : ∀ t, ‖φ t‖ = 1)
    (f : ZMod M → ℂ) (b : Fin k → Bool) :
    l2SqNorm (wordVec p M c φ f b) = l2SqNorm f := by
  have h1 : l2SqNorm (wordVec p M c φ f b) = l2SqNorm (wordOp p M c b f) := by
    unfold l2SqNorm wordVec
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [norm_mul, norm_wordPhase_b19 hφ b, one_mul]
  rw [h1, wordOp_preserves_l2SqNorm_b19 hcop c]

private theorem kStepTransferOp_eq_sum_wordVec_b19 (p M : ℕ) [NeZero M] (c : ℤ) :
    ∀ {k : ℕ} (φ : Fin k → ℂ) (f : ZMod M → ℂ) (n : ZMod M),
      kStepTransferOp p M c φ f n =
        ∑ b : Fin k → Bool, (wordWeight p b : ℂ) * wordVec p M c φ f b n
  | 0, φ, f, n => by
      simp [kStepTransferOp, wordWeight, wordVec, wordPhase, wordOp]
  | k + 1, φ, f, n => by
      let e := wordSplitEquiv_b19 k
      have hih : ∀ m : ZMod M,
          kStepTransferOp p M c (fun t => φ t.castSucc) f m =
            ∑ b : Fin k → Bool,
              (wordWeight p b : ℂ) * wordVec p M c (fun t => φ t.castSucc) f b m :=
        fun m => kStepTransferOp_eq_sum_wordVec_b19 p M c (fun t => φ t.castSucc) f m
      rw [← Fintype.sum_equiv e
        (fun q => (wordWeight p (e q) : ℂ) * wordVec p M c φ f (e q) n)
        (fun b => (wordWeight p b : ℂ) * wordVec p M c φ f b n) (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      have hterm : ∀ b : Fin k → Bool,
          ∑ x : Bool, (wordWeight p (e (b, x)) : ℂ) * wordVec p M c φ f (e (b, x)) n =
            ((p : ℂ) / ((p : ℂ) + 1)) *
              ((wordWeight p b : ℂ) * wordVec p M c (fun t => φ t.castSucc) f b (2 * n)) +
            (φ (Fin.last k) / ((p : ℂ) + 1)) *
              ((wordWeight p b : ℂ) *
                wordVec p M c (fun t => φ t.castSucc) f b
                  ((p : ZMod M)⁻¹ * (2 * n - (c : ZMod M)))) := by
        intro b
        simp only [Fintype.sum_bool]
        have hwT : (wordWeight p (e (b, true)) : ℂ) =
            (wordWeight p b : ℂ) * (1 / ((p : ℂ) + 1)) := by
          unfold wordWeight
          rw [Fin.prod_univ_castSucc]
          simp only [e, wordSplitEquiv_b19, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last,
            ↓reduceIte]
          push_cast; rfl
        have hwF : (wordWeight p (e (b, false)) : ℂ) =
            (wordWeight p b : ℂ) * ((p : ℂ) / ((p : ℂ) + 1)) := by
          unfold wordWeight
          rw [Fin.prod_univ_castSucc]
          simp only [e, wordSplitEquiv_b19, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last,
            Bool.false_eq_true, ↓reduceIte]
          push_cast; rfl
        have hpT : wordPhase φ (e (b, true)) =
            wordPhase (fun t => φ t.castSucc) b * φ (Fin.last k) := by
          unfold wordPhase
          rw [Fin.prod_univ_castSucc]
          simp only [e, wordSplitEquiv_b19, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last,
            ↓reduceIte]
        have hpF : wordPhase φ (e (b, false)) =
            wordPhase (fun t => φ t.castSucc) b := by
          unfold wordPhase
          rw [Fin.prod_univ_castSucc]
          simp only [e, wordSplitEquiv_b19, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last,
            Bool.false_eq_true, ↓reduceIte, mul_one]
        have hoT : wordOp p M c (e (b, true)) f n =
            wordOp p M c b f ((p : ZMod M)⁻¹ * (2 * n - (c : ZMod M))) := by
          dsimp only [wordOp]
          simp only [e, wordSplitEquiv_b19, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last,
            ↓reduceIte, oddBranchOp]
        have hoF : wordOp p M c (e (b, false)) f n =
            wordOp p M c b f (2 * n) := by
          dsimp only [wordOp]
          simp only [e, wordSplitEquiv_b19, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last,
            Bool.false_eq_true, ↓reduceIte, doublingOp]
        dsimp only [wordVec]
        rw [hwT, hwF, hpT, hpF, hoT, hoF]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      dsimp only [kStepTransferOp, normTransferOp, doublingOp, oddBranchOp]
      rw [hih (2 * n), hih ((p : ZMod M)⁻¹ * (2 * n - (c : ZMod M)))]

private def singleTrueWord_b19 {k : ℕ} (a : Fin k) : Fin k → Bool :=
  fun t => decide (t = a)

private theorem singleTrueWord_injective_b19 {k : ℕ} :
    Function.Injective (@singleTrueWord_b19 k) := by
  intro a b h
  have h1 : singleTrueWord_b19 a a = singleTrueWord_b19 b a := congrFun h a
  simp only [singleTrueWord_b19, decide_true] at h1
  exact (of_decide_eq_true h1.symm)

private theorem wordWeight_singleTrue_b19 (p : ℕ) {k : ℕ} (a : Fin k) :
    wordWeight p (singleTrueWord_b19 a) = (p : ℝ) ^ (k - 1) / ((p : ℝ) + 1) ^ k := by
  unfold wordWeight singleTrueWord_b19
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
  simp only [decide_true, ↓reduceIte]
  have hrest :
      ∏ t ∈ Finset.univ.erase a,
          (if decide (t = a) = true then (1 : ℝ) / ((p : ℝ) + 1) else (p : ℝ) / ((p : ℝ) + 1)) =
        ((p : ℝ) / ((p : ℝ) + 1)) ^ (k - 1) := by
    have hcongr :
        ∏ t ∈ Finset.univ.erase a,
            (if decide (t = a) = true then (1 : ℝ) / ((p : ℝ) + 1) else (p : ℝ) / ((p : ℝ) + 1)) =
          ∏ _t ∈ Finset.univ.erase a, ((p : ℝ) / ((p : ℝ) + 1)) := by
      refine Finset.prod_congr rfl fun t ht => ?_
      have hne : t ≠ a := (Finset.mem_erase.1 ht).1
      simp only [decide_eq_true_eq, hne, ↓reduceIte]
    rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin]
  rw [hrest, div_pow]
  have hk : 1 ≤ k := by have := a.isLt; omega
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  have hpow : ((p : ℝ) + 1) * ((p : ℝ) + 1) ^ (k - 1) = ((p : ℝ) + 1) ^ k := by
    conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ, mul_comm]
  field_simp [hp1]
  rw [← hpow]
  ring

private theorem wordPhase_singleTrue_b19 {k : ℕ} (φ : Fin k → ℂ) (a : Fin k) :
    wordPhase φ (singleTrueWord_b19 a) = φ a := by
  unfold wordPhase singleTrueWord_b19
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
  simp only [decide_true, ↓reduceIte]
  have hrest :
      ∏ t ∈ Finset.univ.erase a, (if decide (t = a) = true then φ t else 1) = 1 := by
    refine Finset.prod_eq_one fun t ht => ?_
    have hne : t ≠ a := (Finset.mem_erase.1 ht).1
    simp only [decide_eq_true_eq, hne, ↓reduceIte]
  rw [hrest, mul_one]

private theorem wordOp_allFalse_b19 (p M : ℕ) [NeZero M] (c : ℤ) :
    ∀ {k : ℕ} (f : ZMod M → ℂ) (n : ZMod M),
      wordOp p M c (fun _ : Fin k => false) f n = f (((2 ^ k : ℕ) : ZMod M) * n)
  | 0, f, n => by simp [wordOp]
  | k + 1, f, n => by
      dsimp only [wordOp]
      simp only [Bool.false_eq_true, ↓reduceIte, doublingOp]
      rw [wordOp_allFalse_b19 p M c f (2 * n)]
      congr 1
      push_cast
      rw [pow_succ]
      ring

private theorem wordOp_singleTrue_b19 (p M : ℕ) [NeZero M] (c : ℤ) :
    ∀ {k : ℕ} (a : Fin k) (f : ZMod M → ℂ) (n : ZMod M),
      wordOp p M c (singleTrueWord_b19 a) f n =
        f ((p : ZMod M)⁻¹ *
          (((2 ^ k : ℕ) : ZMod M) * n - ((2 ^ (a : ℕ) : ℕ) : ZMod M) * (c : ZMod M)))
  | 0, a, _, _ => Fin.elim0 a
  | k + 1, a, f, n => by
      refine Fin.lastCases ?_ ?_ a
      · dsimp only [wordOp]
        have hlast : singleTrueWord_b19 (Fin.last k) (Fin.last k) = true := by
          simp [singleTrueWord_b19]
        have hcast :
            (fun t : Fin k => singleTrueWord_b19 (Fin.last k) t.castSucc) =
              fun _ : Fin k => false := by
          funext t
          have hne : t.castSucc ≠ Fin.last k := Fin.castSucc_lt_last t |>.ne
          simp [singleTrueWord_b19, hne]
        rw [hlast]
        simp only [↓reduceIte, hcast, oddBranchOp]
        rw [wordOp_allFalse_b19 p M c f ((p : ZMod M)⁻¹ * (2 * n - (c : ZMod M)))]
        congr 1
        simp only [Fin.val_last]
        push_cast
        rw [pow_succ]
        ring
      · intro i
        dsimp only [wordOp]
        have hlast : singleTrueWord_b19 i.castSucc (Fin.last k) = false := by
          have hne : Fin.last k ≠ i.castSucc := (Fin.castSucc_lt_last i).ne'
          simp [singleTrueWord_b19, hne]
        have hcast :
            (fun t : Fin k => singleTrueWord_b19 i.castSucc t.castSucc) =
              singleTrueWord_b19 i := by
          funext t
          simp [singleTrueWord_b19, Fin.castSucc_inj]
        rw [hlast]
        simp only [Bool.false_eq_true, ↓reduceIte, hcast, doublingOp]
        rw [wordOp_singleTrue_b19 p M c i f (2 * n)]
        congr 1
        simp only [Fin.val_castSucc]
        push_cast
        rw [pow_succ]
        ring

private theorem l2SqNorm_diff_singleTrue_b19 {p M : ℕ} [NeZero M]
    (hcop : Nat.Coprime M (2 * p)) (c : ℤ) {k : ℕ} {φ : Fin k → ℂ} (hφ : ∀ t, ‖φ t‖ = 1)
    (f : ZMod M → ℂ) {a b : Fin k} (hab : a < b) :
    l2SqNorm (fun n => wordVec p M c φ f (singleTrueWord_b19 a) n -
        wordVec p M c φ f (singleTrueWord_b19 b) n) =
      l2SqNorm (fun n => f n - (φ b * star (φ a)) *
        shiftOp (-((p : ZMod M)⁻¹ *
          (((2 ^ (b : ℕ) - 2 ^ (a : ℕ) : ℕ) : ZMod M) * (c : ZMod M)))) f n) := by
  have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop).1.symm
  have hcopp : Nat.Coprime p M := (Nat.coprime_mul_iff_right.1 hcop).2.symm
  have hu2k : IsUnit (((2 ^ k : ℕ) : ZMod M)) :=
    isUnit_natCast_of_coprime_b19 (hcop2.pow_left k)
  have hup : IsUnit (p : ZMod M) := isUnit_natCast_of_coprime_b19 hcopp
  have huA : IsUnit ((p : ZMod M)⁻¹ * ((2 ^ k : ℕ) : ZMod M)) :=
    (isUnit_inv_zmod_b19 hup).mul hu2k
  let e : ZMod M ≃ ZMod M :=
    affineEquiv_b19 huA.unit (-((p : ZMod M)⁻¹ * (((2 ^ (a : ℕ) : ℕ) : ZMod M) * (c : ZMod M))))
  have hpow_le : 2 ^ (a : ℕ) ≤ 2 ^ (b : ℕ) := Nat.pow_le_pow_right (by norm_num) (le_of_lt hab)
  have hpow_cast :
      (((2 ^ (b : ℕ) - 2 ^ (a : ℕ) : ℕ) : ZMod M)) =
        ((2 ^ (b : ℕ) : ℕ) : ZMod M) - ((2 ^ (a : ℕ) : ℕ) : ZMod M) := by
    rw [Nat.cast_sub hpow_le]
  have hstep : ∀ n : ZMod M,
      ‖wordVec p M c φ f (singleTrueWord_b19 a) n -
          wordVec p M c φ f (singleTrueWord_b19 b) n‖ ^ 2 =
        ‖f (e n) - (φ b * star (φ a)) *
          shiftOp (-((p : ZMod M)⁻¹ *
            (((2 ^ (b : ℕ) - 2 ^ (a : ℕ) : ℕ) : ZMod M) * (c : ZMod M)))) f (e n)‖ ^ 2 := by
    intro n
    dsimp only [wordVec]
    rw [wordPhase_singleTrue_b19, wordPhase_singleTrue_b19,
      wordOp_singleTrue_b19, wordOp_singleTrue_b19]
    have he1 :
        (p : ZMod M)⁻¹ *
          (((2 ^ k : ℕ) : ZMod M) * n - ((2 ^ (a : ℕ) : ℕ) : ZMod M) * (c : ZMod M)) = e n := by
      dsimp only [e]
      rw [affineEquiv_b19_apply, IsUnit.unit_spec]
      ring
    have he2 :
        (p : ZMod M)⁻¹ *
          (((2 ^ k : ℕ) : ZMod M) * n - ((2 ^ (b : ℕ) : ℕ) : ZMod M) * (c : ZMod M)) =
          e n + -((p : ZMod M)⁻¹ *
            (((2 ^ (b : ℕ) - 2 ^ (a : ℕ) : ℕ) : ZMod M) * (c : ZMod M))) := by
      rw [hpow_cast]
      dsimp only [e]
      rw [affineEquiv_b19_apply, IsUnit.unit_spec]
      ring
    rw [he1, he2]
    dsimp only [shiftOp]
    have hphi_mul : φ a * star (φ a) = 1 := by
      rw [Complex.star_def, Complex.mul_conj', hφ a]
      norm_num
    have hfac :
        φ a * f (e n) - φ b * f (e n + -((p : ZMod M)⁻¹ *
            (((2 ^ (b : ℕ) - 2 ^ (a : ℕ) : ℕ) : ZMod M) * (c : ZMod M)))) =
          φ a * (f (e n) - (φ b * star (φ a)) * f (e n + -((p : ZMod M)⁻¹ *
            (((2 ^ (b : ℕ) - 2 ^ (a : ℕ) : ℕ) : ZMod M) * (c : ZMod M))))) := by
      have hmid : φ a * (φ b * star (φ a)) = φ b := by
        calc
          φ a * (φ b * star (φ a)) = (φ a * star (φ a)) * φ b := by ring
          _ = φ b := by rw [hphi_mul, one_mul]
      rw [mul_sub, ← mul_assoc, ← mul_assoc, hmid]
    rw [hfac, norm_mul, hφ a, one_mul]
  unfold l2SqNorm
  simp_rw [hstep]
  exact Fintype.sum_equiv e
    (fun n => ‖f (e n) - (φ b * star (φ a)) *
      shiftOp (-((p : ZMod M)⁻¹ *
        (((2 ^ (b : ℕ) - 2 ^ (a : ℕ) : ℕ) : ZMod M) * (c : ZMod M)))) f (e n)‖ ^ 2)
    (fun n => ‖f n - (φ b * star (φ a)) *
      shiftOp (-((p : ZMod M)⁻¹ *
        (((2 ^ (b : ℕ) - 2 ^ (a : ℕ) : ℕ) : ZMod M) * (c : ZMod M)))) f n‖ ^ 2)
    (fun _ => rfl)

private theorem kStep_centroid_variance_energy_bound_b19 {p M : ℕ} [NeZero M]
    (hcop : Nat.Coprime M (2 * p)) (c : ℤ) {k : ℕ} (hk : 1 ≤ k)
    {φ : Fin k → ℂ} (hφ : ∀ t, ‖φ t‖ = 1) (f : ZMod M → ℂ) :
    ((p : ℝ) ^ (k - 1) / ((k : ℝ) * ((p : ℝ) + 1) ^ k)) *
        (∑ a : Fin k, ∑ b : Fin k,
          if a < b then
            l2SqNorm (fun n => f n - (φ b * star (φ a)) *
              shiftOp (-((p : ZMod M)⁻¹ *
                (((2 ^ (b : ℕ) - 2 ^ (a : ℕ) : ℕ) : ZMod M) * (c : ZMod M)))) f n)
          else 0) ≤
      l2SqNorm f - l2SqNorm (kStepTransferOp p M c φ f) := by
  let w : (Fin k → Bool) → ℝ := wordWeight p
  let v : (Fin k → Bool) → (ZMod M → ℂ) := wordVec p M c φ f
  let S : Finset (Fin k → Bool) := Finset.univ.image singleTrueWord_b19
  have hw1_val : ∀ a : Fin k, w (singleTrueWord_b19 a) = (p : ℝ) ^ (k - 1) / ((p : ℝ) + 1) ^ k :=
    fun a => wordWeight_singleTrue_b19 p a
  set w1 : ℝ := (p : ℝ) ^ (k - 1) / ((p : ℝ) + 1) ^ k
  have hw1_nn : 0 ≤ w1 := by positivity
  have hid := pairwise_norm_identity_l2_b19 (M := M) w v
  have hwsum : ∑ u : Fin k → Bool, w u = 1 := sum_wordWeight_eq_one_b19 p k
  have hvnorm : ∀ u : Fin k → Bool, l2SqNorm (v u) = l2SqNorm f :=
    fun u => wordVec_preserves_l2SqNorm_b19 hcop c hφ f u
  have hcomb : (fun n => ∑ u : Fin k → Bool, (w u : ℂ) * v u n) = kStepTransferOp p M c φ f := by
    funext n
    exact (kStepTransferOp_eq_sum_wordVec_b19 p M c φ f n).symm
  have hlhs_w : ∑ u : Fin k → Bool, w u * l2SqNorm (v u) = l2SqNorm f := by
    simp_rw [hvnorm, ← Finset.sum_mul, hwsum, one_mul]
  rw [hwsum, one_mul, hlhs_w, hcomb] at hid
  -- Split double sum over S × S, Sᶜ × S, S × Sᶜ, Sᶜ × Sᶜ
  let F : (Fin k → Bool) → (Fin k → Bool) → ℝ :=
    fun u u' => w u * w u' * l2SqNorm (fun n => v u n - v u' n)
  have hF_nn : ∀ u u', 0 ≤ F u u' := fun u u' =>
    mul_nonneg (mul_nonneg (wordWeight_nonneg_b19 p u) (wordWeight_nonneg_b19 p u'))
      (l2SqNorm_nonneg_b19 _)
  have hF_sym : ∀ u u', F u u' = F u' u := by
    intro u u'
    dsimp only [F]
    have hsn : l2SqNorm (fun n => v u n - v u' n) = l2SqNorm (fun n => v u' n - v u n) := by
      unfold l2SqNorm
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [norm_sub_rev]
    rw [hsn]; ring
  have hsplit_all :
      (∑ u ∈ S, ∑ u' ∈ S, F u u') + 2 * (∑ u ∈ Sᶜ, ∑ u' ∈ S, F u u') ≤
        ∑ u : Fin k → Bool, ∑ u' : Fin k → Bool, F u u' := by
    have h1 :
        ∑ u : Fin k → Bool, ∑ u' : Fin k → Bool, F u u' =
          (∑ u ∈ S, ∑ u' : Fin k → Bool, F u u') + (∑ u ∈ Sᶜ, ∑ u' : Fin k → Bool, F u u') :=
      (Finset.sum_add_sum_compl S (fun u => ∑ u' : Fin k → Bool, F u u')).symm
    have h2 :
        ∑ u ∈ S, ∑ u' : Fin k → Bool, F u u' =
          (∑ u ∈ S, ∑ u' ∈ S, F u u') + (∑ u ∈ S, ∑ u' ∈ Sᶜ, F u u') := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => (Finset.sum_add_sum_compl S (fun u' => F u u')).symm
    have h3 :
        ∑ u ∈ Sᶜ, ∑ u' : Fin k → Bool, F u u' =
          (∑ u ∈ Sᶜ, ∑ u' ∈ S, F u u') + (∑ u ∈ Sᶜ, ∑ u' ∈ Sᶜ, F u u') := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => (Finset.sum_add_sum_compl S (fun u' => F u u')).symm
    have hcross_eq : ∑ u ∈ S, ∑ u' ∈ Sᶜ, F u u' = ∑ u ∈ Sᶜ, ∑ u' ∈ S, F u u' := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => hF_sym u' u
    have hcc_nn : 0 ≤ ∑ u ∈ Sᶜ, ∑ u' ∈ Sᶜ, F u u' :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun u' _ => hF_nn u u'
    rw [h1, h2, h3, hcross_eq]
    linarith
  -- Rewrite sums over S via singleTrueWord_b19 (injective!)
  let P : ℝ :=
    ∑ a : Fin k, ∑ b : Fin k,
      if a < b then
        l2SqNorm (fun n => v (singleTrueWord_b19 a) n - v (singleTrueWord_b19 b) n)
      else 0
  have hP_eq_half :
      (1 / 2 : ℝ) * ∑ a : Fin k, ∑ b : Fin k,
        l2SqNorm (fun n => v (singleTrueWord_b19 a) n - v (singleTrueWord_b19 b) n) = P := by
    refine half_all_pairs_eq_ordered_pairs_b19 _ ?_ ?_
    · intro a b
      unfold l2SqNorm
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [norm_sub_rev]
    · intro a
      simp [l2SqNorm]
  have hSS :
      (1 / 2 : ℝ) * ∑ u ∈ S, ∑ u' ∈ S, F u u' = w1 ^ 2 * P := by
    have hinj : ∀ a ∈ (Finset.univ : Finset (Fin k)), ∀ b ∈ (Finset.univ : Finset (Fin k)),
        singleTrueWord_b19 a = singleTrueWord_b19 b → a = b :=
      fun _ _ _ _ h => singleTrueWord_injective_b19 h
    have hsum1 :
        ∑ u ∈ S, ∑ u' ∈ S, F u u' =
          ∑ a : Fin k, ∑ b : Fin k, F (singleTrueWord_b19 a) (singleTrueWord_b19 b) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_image hinj
    rw [hsum1]
    have hfac :
        ∑ a : Fin k, ∑ b : Fin k, F (singleTrueWord_b19 a) (singleTrueWord_b19 b) =
          w1 ^ 2 * ∑ a : Fin k, ∑ b : Fin k,
            l2SqNorm (fun n => v (singleTrueWord_b19 a) n - v (singleTrueWord_b19 b) n) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [F]
      rw [hw1_val a, hw1_val b]
      ring
    rw [hfac, ← mul_assoc, mul_comm (1 / 2 : ℝ) (w1 ^ 2), mul_assoc, hP_eq_half]
  have hcross_lb :
      (1 - (k : ℝ) * w1) * (w1 / (k : ℝ)) * P ≤ ∑ u ∈ Sᶜ, ∑ u' ∈ S, F u u' := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hinj : ∀ a ∈ (Finset.univ : Finset (Fin k)), ∀ b ∈ (Finset.univ : Finset (Fin k)),
        singleTrueWord_b19 a = singleTrueWord_b19 b → a = b :=
      fun _ _ _ _ h => singleTrueWord_injective_b19 h
    have hw_compl : ∑ u ∈ Sᶜ, w u = 1 - (k : ℝ) * w1 := by
      have hsumS : ∑ u ∈ S, w u = (k : ℝ) * w1 := by
        rw [Finset.sum_image hinj]
        simp [hw1_val]
      have htot := Finset.sum_add_sum_compl S w
      rw [hwsum, hsumS] at htot
      linarith
    have hterm_lb : ∀ u ∈ Sᶜ,
        w u * (w1 / (k : ℝ) * P) ≤ ∑ u' ∈ S, F u u' := by
      intro u _
      rw [Finset.sum_image hinj]
      have hcv := centroid_variance_l2_b19 (v u) (fun a => v (singleTrueWord_b19 a))
      rw [hP_eq_half] at hcv
      have hdiv : P / (k : ℝ) ≤
          ∑ a : Fin k, l2SqNorm (fun n => v u n - v (singleTrueWord_b19 a) n) := by
        rwa [div_le_iff₀ hk_pos, mul_comm]
      have heq :
          ∑ a : Fin k, F u (singleTrueWord_b19 a) =
            (w u * w1) * ∑ a : Fin k, l2SqNorm (fun n => v u n - v (singleTrueWord_b19 a) n) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        dsimp only [F]
        rw [hw1_val a]
      rw [heq]
      have hmul := mul_le_mul_of_nonneg_left hdiv (mul_nonneg (wordWeight_nonneg_b19 p u) hw1_nn)
      have hrew : (w u * w1) * (P / (k : ℝ)) = w u * (w1 / (k : ℝ) * P) := by ring
      linarith
    calc
      (1 - (k : ℝ) * w1) * (w1 / (k : ℝ)) * P = (∑ u ∈ Sᶜ, w u) * (w1 / (k : ℝ) * P) := by
        rw [hw_compl]; ring
      _ = ∑ u ∈ Sᶜ, w u * (w1 / (k : ℝ) * P) := Finset.sum_mul _ _ _
      _ ≤ ∑ u ∈ Sᶜ, ∑ u' ∈ S, F u u' := Finset.sum_le_sum hterm_lb
  have hcancel : w1 ^ 2 * P + (1 - (k : ℝ) * w1) * (w1 / (k : ℝ)) * P = (w1 / (k : ℝ)) * P := by
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    field_simp [hk_ne]
    ring
  have hP_shift :
      P = ∑ a : Fin k, ∑ b : Fin k,
        if a < b then
          l2SqNorm (fun n => f n - (φ b * star (φ a)) *
            shiftOp (-((p : ZMod M)⁻¹ *
              (((2 ^ (b : ℕ) - 2 ^ (a : ℕ) : ℕ) : ZMod M) * (c : ZMod M)))) f n)
        else 0 := by
    dsimp only [P, v]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a < b
    · simp only [hab, ↓reduceIte]
      exact l2SqNorm_diff_singleTrue_b19 hcop c hφ f hab
    · simp only [hab, ↓reduceIte]
  have hfinal_w : w1 / (k : ℝ) = (p : ℝ) ^ (k - 1) / ((k : ℝ) * ((p : ℝ) + 1) ^ k) := by
    dsimp only [w1]; ring
  have hcomb_ineq :
      (1 / 2 : ℝ) * ((∑ u ∈ S, ∑ u' ∈ S, F u u') + 2 * (∑ u ∈ Sᶜ, ∑ u' ∈ S, F u u')) ≤
        (1 / 2 : ℝ) * ∑ u : Fin k → Bool, ∑ u' : Fin k → Bool, F u u' :=
    mul_le_mul_of_nonneg_left hsplit_all (by norm_num)
  rw [← hP_shift, ← hfinal_w, ← hcancel]
  linarith [hid, hSS, hcross_lb, hcomb_ineq]

/-! ### Phase Cancellation, Discrete Fourier Parseval, and Single-Mode `1`-Step Bound -/

private theorem norm_exp_two_pi_I_mul_real_b19 (x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))‖ = 1 := by
  have heq : 2 * Real.pi * Complex.I * (x : ℂ) = (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [heq]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

private theorem norm_threeDimPhase_b19 {M L' : ℕ} [NeZero M] [NeZero L']
    (ξ : ZMod M) (η : ZMod L') (t : ℕ) :
    ‖threeDimPhase M L' ξ η t‖ = 1 := by
  unfold threeDimPhase
  have hrew : 2 * Real.pi * Complex.I *
      (((((2 ^ t : ℕ) : ZMod M) * ξ).val : ℂ) / (M : ℂ) + (η.val : ℂ) / (L' : ℂ)) =
      2 * Real.pi * Complex.I *
        Complex.ofReal (((((2 ^ t : ℕ) : ZMod M) * ξ).val : ℝ) / (M : ℝ) +
          (η.val : ℝ) / (L' : ℝ)) := by
    simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_natCast]
  rw [hrew]
  exact norm_exp_two_pi_I_mul_real_b19 _

private theorem exp_two_pi_I_zmod_eq_b19 {M : ℕ} [NeZero M] (x y : ℤ)
    (h : (x : ZMod M) = (y : ZMod M)) :
    Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) / (M : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) / (M : ℂ)) := by
  have hdvd : (M : ℤ) ∣ x - y := (ZMod.intCast_eq_intCast_iff_dvd_sub y x M).1 h.symm
  rcases hdvd with ⟨q, hq⟩
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have hdiff :
      2 * Real.pi * Complex.I * (x : ℂ) / (M : ℂ) =
        2 * Real.pi * Complex.I * (y : ℂ) / (M : ℂ) + (q : ℂ) * (2 * Real.pi * Complex.I) := by
    have hxq : (x : ℂ) = (y : ℂ) + (M : ℂ) * (q : ℂ) := by
      have : (x : ℤ) = y + (M : ℤ) * q := by linarith
      exact_mod_cast this
    rw [hxq]
    field_simp [hMne]
  rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem threeDimPhase_mul_star_b19 {M L' : ℕ} [NeZero M] [NeZero L']
    (ξ : ZMod M) (η : ZMod L') {a b : ℕ} (hab : a ≤ b) :
    threeDimPhase M L' ξ η b * star (threeDimPhase M L' ξ η a) =
      Complex.exp (2 * Real.pi * Complex.I *
        (((((2 ^ b - 2 ^ a : ℕ) : ZMod M) * ξ).val : ℂ)) / (M : ℂ)) := by
  unfold threeDimPhase
  have hstar :
      star (Complex.exp (2 * Real.pi * Complex.I *
          (((((2 ^ a : ℕ) : ZMod M) * ξ).val : ℂ) / (M : ℂ) + (η.val : ℂ) / (L' : ℂ)))) =
        Complex.exp (-(2 * Real.pi * Complex.I *
          (((((2 ^ a : ℕ) : ZMod M) * ξ).val : ℂ) / (M : ℂ) + (η.val : ℂ) / (L' : ℂ)))) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_add, map_div₀, map_ofNat, map_natCast, Complex.conj_ofReal,
      Complex.conj_I]
    ring
  rw [hstar, ← Complex.exp_add]
  have hcancel :
      2 * Real.pi * Complex.I *
          (((((2 ^ b : ℕ) : ZMod M) * ξ).val : ℂ) / (M : ℂ) + (η.val : ℂ) / (L' : ℂ)) +
        -(2 * Real.pi * Complex.I *
          (((((2 ^ a : ℕ) : ZMod M) * ξ).val : ℂ) / (M : ℂ) + (η.val : ℂ) / (L' : ℂ))) =
        2 * Real.pi * Complex.I *
          (((((((2 ^ b : ℕ) : ZMod M) * ξ).val : ℤ) -
            ((((2 ^ a : ℕ) : ZMod M) * ξ).val : ℤ) : ℤ) : ℂ)) / (M : ℂ) := by
    push_cast; ring
  rw [hcancel]
  have hpow_le : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hab
  have hmod :
      (((((((2 ^ b : ℕ) : ZMod M) * ξ).val : ℤ) -
          ((((2 ^ a : ℕ) : ZMod M) * ξ).val : ℤ) : ℤ) : ZMod M)) =
        ((((((2 ^ b - 2 ^ a : ℕ) : ZMod M) * ξ).val : ℤ) : ZMod M)) := by
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Nat.cast_sub hpow_le]
    ring
  simpa using exp_two_pi_I_zmod_eq_b19 _ _ hmod

private theorem norm_one_sub_exp_two_pi_I_b19 (x : ℝ) :
    ‖(1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))‖ ^ 2 =
      4 * (Real.sin (Real.pi * x)) ^ 2 := by
  have heq : 2 * Real.pi * Complex.I * (x : ℂ) = (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [heq, norm_sub_sq_complex_b19, norm_one, Complex.norm_exp_ofReal_mul_I]
  have hre : ((1 : ℂ) * star (Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I))).re =
      Real.cos (2 * Real.pi * x) := by
    rw [one_mul, Complex.star_def, Complex.conj_re, Complex.exp_ofReal_mul_I_re]
  rw [hre]
  have hcos : Real.cos (2 * Real.pi * x) = 1 - 2 * (Real.sin (Real.pi * x)) ^ 2 := by
    have h2 : 2 * Real.pi * x = 2 * (Real.pi * x) := by ring
    rw [h2, Real.cos_two_mul, Real.cos_sq']; ring
  rw [hcos]; ring

private theorem charMod_norm_b19 {M : ℕ} [NeZero M] (r n : ZMod M) :
    ‖charMod M r n‖ = 1 := by
  unfold charMod
  have hrew : 2 * Real.pi * Complex.I * (((r * n).val : ℕ) : ℂ) / (M : ℂ) =
      2 * Real.pi * Complex.I * Complex.ofReal ((((r * n).val : ℝ) / (M : ℝ))) := by
    simp only [Complex.ofReal_div, Complex.ofReal_natCast]; ring
  rw [hrew]
  exact norm_exp_two_pi_I_mul_real_b19 _

private theorem charMod_mul_add_b19 {M : ℕ} [NeZero M] (r n m : ZMod M) :
    charMod M r (n + m) = charMod M r n * charMod M r m := by
  unfold charMod
  rw [← Complex.exp_add]
  have hadd :
      2 * Real.pi * Complex.I * (((r * n).val : ℕ) : ℂ) / (M : ℂ) +
        2 * Real.pi * Complex.I * (((r * m).val : ℕ) : ℂ) / (M : ℂ) =
      2 * Real.pi * Complex.I * ((((r * n).val + (r * m).val : ℤ) : ℂ)) / (M : ℂ) := by
    push_cast; ring
  rw [hadd]
  have hmod : (((r * (n + m)).val : ℤ) : ZMod M) = ((((r * n).val + (r * m).val : ℤ) : ZMod M)) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  simpa using exp_two_pi_I_zmod_eq_b19 _ _ hmod

private theorem charMod_add_freq_b19 {M : ℕ} [NeZero M] (r s n : ZMod M) :
    charMod M (r + s) n = charMod M r n * charMod M s n := by
  unfold charMod
  rw [← Complex.exp_add]
  have hadd :
      2 * Real.pi * Complex.I * (((r * n).val : ℕ) : ℂ) / (M : ℂ) +
        2 * Real.pi * Complex.I * (((s * n).val : ℕ) : ℂ) / (M : ℂ) =
      2 * Real.pi * Complex.I * ((((r * n).val + (s * n).val : ℤ) : ℂ)) / (M : ℂ) := by
    push_cast; ring
  rw [hadd]
  have hmod : ((((r + s) * n).val : ℤ) : ZMod M) = ((((r * n).val + (s * n).val : ℤ) : ZMod M)) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  simpa using exp_two_pi_I_zmod_eq_b19 _ _ hmod

private theorem charMod_star_b19 {M : ℕ} [NeZero M] (r n : ZMod M) :
    star (charMod M r n) = charMod M (-r) n := by
  have h1 : charMod M r n * charMod M (-r) n = 1 := by
    rw [← charMod_add_freq_b19, add_neg_cancel]
    simp [charMod]
  have h2 : charMod M r n * star (charMod M r n) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', charMod_norm_b19]
    norm_num
  have hne : charMod M r n ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  exact mul_left_cancel₀ hne (h2.trans h1.symm)

private theorem charMod_zero_freq_b19 {M : ℕ} [NeZero M] (n : ZMod M) :
    charMod M 0 n = 1 := by
  simp [charMod]

private theorem charMod_sum_eq_b19 {M : ℕ} [NeZero M] (r : ZMod M) :
    ∑ n : ZMod M, charMod M r n = if r = 0 then (M : ℂ) else 0 := by
  by_cases hr : r = 0
  · subst hr
    simp [charMod_zero_freq_b19, ZMod.card M]
  · simp only [hr, ↓reduceIte]
    have hshift :
        charMod M r 1 * ∑ n : ZMod M, charMod M r n = ∑ n : ZMod M, charMod M r n := by
      rw [Finset.mul_sum]
      calc
        ∑ n : ZMod M, charMod M r 1 * charMod M r n =
            ∑ n : ZMod M, charMod M r (n + 1) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [charMod_mul_add_b19, mul_comm]
        _ = ∑ n : ZMod M, charMod M r n :=
          Fintype.sum_equiv (Equiv.addRight (1 : ZMod M))
            (fun n => charMod M r (n + 1)) (fun n => charMod M r n) (fun _ => rfl)
    have hne1 : charMod M r 1 ≠ 1 := by
      intro h1
      have hsq : ‖(1 : ℂ) - charMod M r 1‖ ^ 2 = 0 := by rw [h1, sub_self, norm_zero]; norm_num
      have hrval_pos : 0 < r.val := Nat.pos_of_ne_zero fun hz => hr (by
        rw [← ZMod.natCast_zmod_val r, hz]; simp)
      have hrval_lt : r.val < M := ZMod.val_lt r
      have hrew : charMod M r 1 =
          Complex.exp (2 * Real.pi * Complex.I * Complex.ofReal ((r.val : ℝ) / (M : ℝ))) := by
        unfold charMod
        rw [mul_one]
        simp only [Complex.ofReal_div, Complex.ofReal_natCast]; ring_nf
      rw [hrew, norm_one_sub_exp_two_pi_I_b19] at hsq
      have hsin_pos : 0 < Real.sin (Real.pi * ((r.val : ℝ) / (M : ℝ))) := by
        apply Real.sin_pos_of_pos_of_lt_pi
        · have : (0 : ℝ) < (r.val : ℝ) := Nat.cast_pos.2 hrval_pos
          have : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (NeZero.pos M)
          positivity
        · have hlt : (r.val : ℝ) / (M : ℝ) < 1 := by
            rw [div_lt_one (Nat.cast_pos.2 (NeZero.pos M))]
            exact_mod_cast hrval_lt
          nlinarith [Real.pi_pos]
      have : 0 < 4 * (Real.sin (Real.pi * ((r.val : ℝ) / (M : ℝ)))) ^ 2 := by positivity
      linarith
    have hsub : (charMod M r 1 - 1) * ∑ n : ZMod M, charMod M r n = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 hne1)

private noncomputable def dft_b19 {M : ℕ} [NeZero M] (f : ZMod M → ℂ) (r : ZMod M) : ℂ :=
  ∑ n : ZMod M, f n * star (charMod M r n)

private theorem dft_parseval_b19 {M : ℕ} [NeZero M] (f : ZMod M → ℂ) :
    ∑ r : ZMod M, ‖dft_b19 f r‖ ^ 2 = (M : ℝ) * l2SqNorm f := by
  have hC :
      ∑ r : ZMod M, (dft_b19 f r * star (dft_b19 f r)) =
        (M : ℂ) * ∑ n : ZMod M, f n * star (f n) := by
    have hexp :
        ∀ r : ZMod M,
          dft_b19 f r * star (dft_b19 f r) =
            ∑ n : ZMod M, ∑ m : ZMod M,
              (f n * star (f m)) * charMod M (m - n) r := by
      intro r
      unfold dft_b19
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [star_mul, star_star, charMod_star_b19]
      have hswap_neg : charMod M (-r) n = charMod M (-n) r := by
        unfold charMod; rw [show (-r) * n = (-n) * r by ring]
      have hswap_pos : charMod M r m = charMod M m r := by
        unfold charMod; rw [show r * m = m * r by ring]
      have hcomb : charMod M (-r) n * charMod M r m = charMod M (m - n) r := by
        rw [hswap_neg, hswap_pos, ← charMod_add_freq_b19]
        congr 1; ring
      calc
        f n * charMod M (-r) n * (charMod M r m * star (f m)) =
            (f n * star (f m)) * (charMod M (-r) n * charMod M r m) := by ring
        _ = (f n * star (f m)) * charMod M (m - n) r := by rw [hcomb]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap :
        ∑ n : ZMod M, ∑ r : ZMod M, ∑ m : ZMod M,
            (f n * star (f m)) * charMod M (m - n) r =
          ∑ n : ZMod M, ∑ m : ZMod M,
            (f n * star (f m)) * ∑ r : ZMod M, charMod M (m - n) r := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
    rw [hswap]
    simp_rw [charMod_sum_eq_b19]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_eq_single n]
    · simp [mul_comm]
    · intro m _ hmn
      have hsub : m - n ≠ 0 := sub_ne_zero.2 hmn
      simp [hsub]
    · intro hn; exact absurd (Finset.mem_univ n) hn
  have hre := congrArg Complex.re hC
  rw [Complex.re_sum, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.re_sum] at hre
  simp_rw [← norm_sq_eq_mul_star_re_b19] at hre
  exact hre

private theorem dft_shiftOp_b19 {M : ℕ} [NeZero M] (s : ZMod M) (f : ZMod M → ℂ) (r : ZMod M) :
    dft_b19 (shiftOp s f) r = charMod M r s * dft_b19 f r := by
  unfold dft_b19 shiftOp
  rw [Finset.mul_sum]
  calc
    ∑ n : ZMod M, f (n + s) * star (charMod M r n) =
        ∑ n : ZMod M, f (n + s) * (charMod M r s * star (charMod M r (n + s))) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [charMod_mul_add_b19, star_mul]
      have hunit : charMod M r s * star (charMod M r s) = 1 := by
        rw [Complex.star_def, Complex.mul_conj', charMod_norm_b19]; norm_num
      calc
        f (n + s) * star (charMod M r n) =
            f (n + s) * ((charMod M r s * star (charMod M r s)) * star (charMod M r n)) := by
          rw [hunit, one_mul]
        _ = f (n + s) * (charMod M r s * (star (charMod M r s) * star (charMod M r n))) := by
          ring
    _ = ∑ m : ZMod M, f m * (charMod M r s * star (charMod M r m)) :=
      Fintype.sum_equiv (Equiv.addRight s)
        (fun n => f (n + s) * (charMod M r s * star (charMod M r (n + s))))
        (fun m => f m * (charMod M r s * star (charMod M r m))) (fun _ => rfl)
    _ = ∑ m : ZMod M, charMod M r s * (f m * star (charMod M r m)) := by
      refine Finset.sum_congr rfl fun m _ => by ring

private theorem dft_linear_sub_b19 {M : ℕ} [NeZero M] (ω : ℂ) (s : ZMod M)
    (f : ZMod M → ℂ) (r : ZMod M) :
    dft_b19 (fun n => f n - ω * shiftOp s f n) r =
      (1 - ω * charMod M r s) * dft_b19 f r := by
  have hsub :
      dft_b19 (fun n => f n - ω * shiftOp s f n) r =
        dft_b19 f r - ω * dft_b19 (shiftOp s f) r := by
    unfold dft_b19
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  rw [hsub, dft_shiftOp_b19]
  ring

private theorem l2SqNorm_phase_shift_diff_fourier_b19 {p M : ℕ} [NeZero M]
    (hcop : Nat.Coprime M (2 * p)) {c : ℤ} (hcopc : Nat.Coprime c.natAbs M)
    (ξ : ZMod M) (d : ℕ) (f : ZMod M → ℂ) :
    (M : ℝ) * l2SqNorm (fun n => f n -
        Complex.exp (2 * Real.pi * Complex.I *
            ((((d : ZMod M) * ξ).val : ℂ)) / (M : ℂ)) *
          shiftOp (-((p : ZMod M)⁻¹ * ((d : ZMod M) * (c : ZMod M)))) f n) =
      4 * ∑ r : ZMod M, ‖dft_b19 f r‖ ^ 2 *
        (Real.sin (Real.pi *
          ((d * (((p : ZMod M)⁻¹ * (c : ZMod M) *
            (r - (p : ZMod M) * (c : ZMod M)⁻¹ * ξ)).val) : ℕ) : ℝ) / (M : ℝ))) ^ 2 := by
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((((d : ZMod M) * ξ).val : ℂ)) / (M : ℂ))
  set s : ZMod M := -((p : ZMod M)⁻¹ * ((d : ZMod M) * (c : ZMod M)))
  set rStar : ZMod M := (p : ZMod M) * (c : ZMod M)⁻¹ * ξ
  have hcopp : Nat.Coprime p M := (Nat.coprime_mul_iff_right.1 hcop).2.symm
  have hup : IsUnit (p : ZMod M) := isUnit_natCast_of_coprime_b19 hcopp
  have huc : IsUnit (c : ZMod M) := isUnit_intCast_of_coprime_b19 hcopc
  have hp_inv : (p : ZMod M)⁻¹ * (p : ZMod M) = 1 := ZMod.inv_mul_of_unit _ hup
  have hc_inv : (c : ZMod M) * (c : ZMod M)⁻¹ = 1 := ZMod.mul_inv_of_unit _ huc
  rw [← dft_parseval_b19]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [dft_linear_sub_b19, norm_mul, mul_pow]
  set δ : ZMod M := (p : ZMod M)⁻¹ * (c : ZMod M) * (r - rStar)
  have hphase :
      ω * charMod M r s =
        Complex.exp (2 * Real.pi * Complex.I * (((-(d * δ.val : ℤ) : ℤ) : ℂ)) / (M : ℂ)) := by
    unfold charMod
    dsimp only [ω]
    rw [← Complex.exp_add]
    have hadd :
        2 * Real.pi * Complex.I * ((((d : ZMod M) * ξ).val : ℂ)) / (M : ℂ) +
          2 * Real.pi * Complex.I * (((r * s).val : ℕ) : ℂ) / (M : ℂ) =
        2 * Real.pi * Complex.I *
          ((((((d : ZMod M) * ξ).val : ℤ) + ((r * s).val : ℤ) : ℤ) : ℂ)) / (M : ℂ) := by
      push_cast; ring
    rw [hadd]
    have hmod :
        ((((((d : ZMod M) * ξ).val : ℤ) + ((r * s).val : ℤ) : ℤ) : ZMod M)) =
          (((-(d * δ.val : ℤ) : ℤ) : ZMod M)) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      dsimp only [s, δ, rStar]
      have hterm : (p : ZMod M)⁻¹ * (c : ZMod M) * ((p : ZMod M) * (c : ZMod M)⁻¹ * ξ) = ξ := by
        calc
          (p : ZMod M)⁻¹ * (c : ZMod M) * ((p : ZMod M) * (c : ZMod M)⁻¹ * ξ) =
              ((p : ZMod M)⁻¹ * (p : ZMod M)) * ((c : ZMod M) * (c : ZMod M)⁻¹) * ξ := by ring
          _ = ξ := by rw [hp_inv, hc_inv, one_mul, one_mul]
      calc
        (d : ZMod M) * ξ + r * -((p : ZMod M)⁻¹ * ((d : ZMod M) * (c : ZMod M))) =
            -((d : ZMod M) * ((p : ZMod M)⁻¹ * (c : ZMod M) * r - ξ)) := by ring
        _ = -((d : ZMod M) * ((p : ZMod M)⁻¹ * (c : ZMod M) * r -
              (p : ZMod M)⁻¹ * (c : ZMod M) * ((p : ZMod M) * (c : ZMod M)⁻¹ * ξ))) := by
          rw [hterm]
        _ = -((d : ZMod M) * ((p : ZMod M)⁻¹ * (c : ZMod M) *
              (r - (p : ZMod M) * (c : ZMod M)⁻¹ * ξ))) := by ring
    exact exp_two_pi_I_zmod_eq_b19 _ _ hmod
  rw [hphase]
  have hcast_neg :
      2 * Real.pi * Complex.I * (((-(d * δ.val : ℤ) : ℤ) : ℂ)) / (M : ℂ) =
        2 * Real.pi * Complex.I * Complex.ofReal (-(((d * δ.val : ℕ) : ℝ) / (M : ℝ))) := by
    simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast,
      Int.cast_neg, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]; ring
  rw [hcast_neg, norm_one_sub_exp_two_pi_I_b19]
  have hsin_neg :
      Real.sin (Real.pi * -(((d * δ.val : ℕ) : ℝ) / (M : ℝ))) =
        -Real.sin (Real.pi * ((d * δ.val : ℕ) : ℝ) / (M : ℝ)) := by
    rw [show Real.pi * -(((d * δ.val : ℕ) : ℝ) / (M : ℝ)) =
        -(Real.pi * ((d * δ.val : ℕ) : ℝ) / (M : ℝ)) by ring, Real.sin_neg]
  rw [hsin_neg, neg_sq]
  ring

private theorem sin_sq_ge_sin_sq_pi_div_M_b19 {M : ℕ} [NeZero M] (hM : 2 ≤ M)
    {r : ℕ} (hr0 : 1 ≤ r) (hrM : r < M) :
    (Real.sin (Real.pi / (M : ℝ))) ^ 2 ≤ (Real.sin (Real.pi * (r : ℝ) / (M : ℝ))) ^ 2 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (NeZero.pos M)
  by_cases hhalf : 2 * r ≤ M
  · have h1 : Real.pi / (M : ℝ) ≤ Real.pi * (r : ℝ) / (M : ℝ) := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
      have hnum : Real.pi * 1 ≤ Real.pi * (r : ℝ) :=
        mul_le_mul_of_nonneg_left hr1 (le_of_lt Real.pi_pos)
      simpa using div_le_div_of_nonneg_right hnum (le_of_lt hMpos)
    have h2 : Real.pi * (r : ℝ) / (M : ℝ) ≤ Real.pi / 2 := by
      have h2r : (2 : ℝ) * (r : ℝ) ≤ (M : ℝ) := by exact_mod_cast hhalf
      rw [div_le_div_iff₀ hMpos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [Real.pi_pos]
    have h3 : -(Real.pi / 2) ≤ Real.pi / (M : ℝ) := by
      have : 0 ≤ Real.pi / (M : ℝ) := by positivity
      linarith [Real.pi_pos]
    have hsin_le := Real.sin_le_sin_of_le_of_le_pi_div_two h3 h2 h1
    have hsin_nn : 0 ≤ Real.sin (Real.pi / (M : ℝ)) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi
      · positivity
      · have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hM)
        rw [div_le_iff₀ hMpos]; nlinarith [Real.pi_pos]
    nlinarith
  · push Not at hhalf
    set r' : ℕ := M - r
    have hr'1 : 1 ≤ r' := Nat.sub_pos_of_lt hrM
    have hr'half : 2 * r' ≤ M := by omega
    have hsym : Real.sin (Real.pi * (r : ℝ) / (M : ℝ)) =
        Real.sin (Real.pi * (r' : ℝ) / (M : ℝ)) := by
      have hcast : (r' : ℝ) = (M : ℝ) - (r : ℝ) := Nat.cast_sub (le_of_lt hrM)
      have harg : Real.pi * (r' : ℝ) / (M : ℝ) = Real.pi - Real.pi * (r : ℝ) / (M : ℝ) := by
        rw [hcast]; field_simp [ne_of_gt hMpos]
      rw [harg, Real.sin_pi_sub]
    rw [hsym]
    have h1 : Real.pi / (M : ℝ) ≤ Real.pi * (r' : ℝ) / (M : ℝ) := by
      have hr1 : (1 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hr'1
      have hnum : Real.pi * 1 ≤ Real.pi * (r' : ℝ) :=
        mul_le_mul_of_nonneg_left hr1 (le_of_lt Real.pi_pos)
      simpa using div_le_div_of_nonneg_right hnum (le_of_lt hMpos)
    have h2 : Real.pi * (r' : ℝ) / (M : ℝ) ≤ Real.pi / 2 := by
      have h2r : (2 : ℝ) * (r' : ℝ) ≤ (M : ℝ) := by exact_mod_cast hr'half
      rw [div_le_div_iff₀ hMpos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [Real.pi_pos]
    have h3 : -(Real.pi / 2) ≤ Real.pi / (M : ℝ) := by
      have : 0 ≤ Real.pi / (M : ℝ) := by positivity
      linarith [Real.pi_pos]
    have hsin_le := Real.sin_le_sin_of_le_of_le_pi_div_two h3 h2 h1
    have hsin_nn : 0 ≤ Real.sin (Real.pi / (M : ℝ)) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi
      · positivity
      · have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hM)
        rw [div_le_iff₀ hMpos]; nlinarith [Real.pi_pos]
    nlinarith

private theorem l2SqNorm_one_step_orth_single_mode_b19 {p M : ℕ} [NeZero M]
    (hcop : Nat.Coprime M (2 * p * (p - 1))) (c : ℤ)
    {φ : ℂ} (hφ : ‖φ‖ = 1) {rStar : ZMod M} (hrStar : rStar ≠ 0) (f : ZMod M → ℂ)
    (heps : (M : ℝ) * l2SqNorm f - ‖dft_b19 f rStar‖ ^ 2 ≤ (1 / 7 : ℝ) * ((M : ℝ) * l2SqNorm f)) :
    (2 / 7 : ℝ) * l2SqNorm f ≤
      l2SqNorm (fun n => doublingOp f n - φ * oddBranchOp p M c f n) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (NeZero.pos M)
  have hcop2p : Nat.Coprime M (2 * p) := (Nat.coprime_mul_iff_right.1 hcop).1
  have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop2p).1.symm
  have hcopp : Nat.Coprime p M := (Nat.coprime_mul_iff_right.1 hcop2p).2.symm
  have hcopp1 : Nat.Coprime (p - 1) M := (Nat.coprime_mul_iff_right.1 hcop).2.symm
  -- Decompose f = α • charMod M rStar + g where α = dft f rStar / M and dft g rStar = 0
  set α : ℂ := dft_b19 f rStar / (M : ℂ)
  let g : ZMod M → ℂ := fun n => f n - α * charMod M rStar n
  have hα_l2 : l2SqNorm (fun n => α * charMod M rStar n) = ‖dft_b19 f rStar‖ ^ 2 / (M : ℝ) := by
    unfold l2SqNorm
    simp_rw [norm_mul, charMod_norm_b19, mul_one]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card M, nsmul_eq_mul]
    dsimp only [α]
    rw [norm_div, Complex.norm_natCast, div_pow]
    field_simp [ne_of_gt hMpos]
  have hg_orth_c : ∑ n : ZMod M, g n * star (charMod M rStar n) = 0 := by
    have hsum :
        ∑ n : ZMod M, (f n - α * charMod M rStar n) * star (charMod M rStar n) =
          dft_b19 f rStar - α * ∑ n : ZMod M, charMod M rStar n * star (charMod M rStar n) := by
      unfold dft_b19
      simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rw [show (∑ n : ZMod M, g n * star (charMod M rStar n)) =
        ∑ n : ZMod M, (f n - α * charMod M rStar n) * star (charMod M rStar n) from rfl, hsum]
    have hunit : ∀ n : ZMod M, charMod M rStar n * star (charMod M rStar n) = 1 := fun n => by
      rw [Complex.star_def, Complex.mul_conj', charMod_norm_b19]; norm_num
    simp_rw [hunit]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card M, nsmul_eq_mul, mul_one]
    have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
    dsimp only [α]
    field_simp [hMne]; ring
  have hg_sq : l2SqNorm g = l2SqNorm f - ‖dft_b19 f rStar‖ ^ 2 / (M : ℝ) := by
    have hpyth : l2SqNorm f = l2SqNorm (fun n => α * charMod M rStar n) + l2SqNorm g := by
      have h1 : ∀ n : ZMod M, f n = α * charMod M rStar n + g n := fun n => by
        dsimp only [g]; ring
      unfold l2SqNorm
      simp_rw [h1]
      have hexp : ∀ n : ZMod M,
          ‖α * charMod M rStar n + g n‖ ^ 2 =
            ‖α * charMod M rStar n‖ ^ 2 + ‖g n‖ ^ 2 +
              2 * (g n * star (α * charMod M rStar n)).re := by
        intro n
        have hsub := norm_sub_sq_complex_b19 (g n) (-(α * charMod M rStar n))
        have hrew : g n - -(α * charMod M rStar n) = α * charMod M rStar n + g n := by ring
        rw [hrew, norm_neg, star_neg, mul_neg, Complex.neg_re] at hsub
        linarith
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum]
      have hzero : ∑ n : ZMod M, g n * star (α * charMod M rStar n) = 0 := by
        have hfac :
            ∑ n : ZMod M, g n * star (α * charMod M rStar n) =
              star α * ∑ n : ZMod M, g n * star (charMod M rStar n) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => by rw [star_mul]; ring
        rw [hfac, hg_orth_c, mul_zero]
      rw [hzero, Complex.zero_re]
      ring
    linarith [hpyth, hα_l2]
  -- Apply A = U₂ - φ U_R to α * e_{rStar}: U₂ e_{rStar} ⊥ U_R e_{rStar} because 2 rStar ≠ 2 p⁻¹ rStar!
  let A : (ZMod M → ℂ) → (ZMod M → ℂ) := fun h n => doublingOp h n - φ * oddBranchOp p M c h n
  have hfreq_ne : (2 : ZMod M) * rStar - (2 : ZMod M) * (p : ZMod M)⁻¹ * rStar ≠ 0 := by
    intro h0
    have hup : IsUnit (p : ZMod M) := isUnit_natCast_of_coprime_b19 hcopp
    have hu2 : IsUnit (2 : ZMod M) := by
      simpa using isUnit_natCast_of_coprime_b19 (a := 2) hcop2
    have hup1 : IsUnit (((p - 1 : ℕ) : ZMod M)) := isUnit_natCast_of_coprime_b19 hcopp1
    have hp1_ge : 1 ≤ p := by
      by_contra hlt
      push Not at hlt
      have hp0 : p = 0 := Nat.lt_one_iff.1 hlt
      rw [hp0] at hcopp
      have hM1 : M = 1 := by simpa using hcopp
      have hsub : Subsingleton (ZMod M) := by rw [hM1]; infer_instance
      exact hrStar (Subsingleton.elim rStar 0)
    have hmul_p : (p : ZMod M) * ((2 : ZMod M) * rStar - (2 : ZMod M) * (p : ZMod M)⁻¹ * rStar) =
        (2 : ZMod M) * ((p - 1 : ℕ) : ZMod M) * rStar := by
      have hp_mul_inv : (p : ZMod M) * (p : ZMod M)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hup
      rw [Nat.cast_sub hp1_ge, Nat.cast_one]
      calc
        (p : ZMod M) * ((2 : ZMod M) * rStar - (2 : ZMod M) * (p : ZMod M)⁻¹ * rStar) =
            (2 : ZMod M) * (p : ZMod M) * rStar -
              (2 : ZMod M) * ((p : ZMod M) * (p : ZMod M)⁻¹) * rStar := by ring
        _ = (2 : ZMod M) * ((p : ZMod M) - 1) * rStar := by rw [hp_mul_inv]; ring
    rw [h0, mul_zero] at hmul_p
    have hu2p1 : IsUnit ((2 : ZMod M) * ((p - 1 : ℕ) : ZMod M)) := hu2.mul hup1
    have hr0 : rStar = 0 := by
      have hleft : ((hu2p1.unit⁻¹ : (ZMod M)ˣ) : ZMod M) *
          ((2 : ZMod M) * ((p - 1 : ℕ) : ZMod M) * rStar) = 0 := by
        rw [← hmul_p, mul_zero]
      rw [← mul_assoc] at hleft
      have hinv : ((hu2p1.unit⁻¹ : (ZMod M)ˣ) : ZMod M) *
          ((2 : ZMod M) * ((p - 1 : ℕ) : ZMod M)) = 1 := by
        simp
      rwa [hinv, one_mul] at hleft
    exact hrStar hr0
  have hA_char :
      l2SqNorm (A (fun n => α * charMod M rStar n)) = 2 * (‖dft_b19 f rStar‖ ^ 2 / (M : ℝ)) := by
    have h1 : ∀ n : ZMod M,
        A (fun m => α * charMod M rStar m) n =
          α * charMod M ((2 : ZMod M) * rStar) n -
            (φ * α * charMod M rStar (-((p : ZMod M)⁻¹ * (c : ZMod M)))) *
              charMod M ((2 : ZMod M) * (p : ZMod M)⁻¹ * rStar) n := by
      intro n
      dsimp only [A, doublingOp, oddBranchOp]
      have hdoub : charMod M rStar (2 * n) = charMod M ((2 : ZMod M) * rStar) n := by
        unfold charMod; rw [show rStar * (2 * n) = (2 : ZMod M) * rStar * n by ring]
      have hodd :
          charMod M rStar ((p : ZMod M)⁻¹ * (2 * n - (c : ZMod M))) =
            charMod M rStar (-((p : ZMod M)⁻¹ * (c : ZMod M))) *
              charMod M ((2 : ZMod M) * (p : ZMod M)⁻¹ * rStar) n := by
        have harg : (p : ZMod M)⁻¹ * (2 * n - (c : ZMod M)) =
            -((p : ZMod M)⁻¹ * (c : ZMod M)) + (p : ZMod M)⁻¹ * (2 * n) := by ring
        rw [harg, charMod_mul_add_b19]
        congr 1
        unfold charMod
        rw [show rStar * ((p : ZMod M)⁻¹ * (2 * n)) =
            (2 : ZMod M) * (p : ZMod M)⁻¹ * rStar * n by ring]
      rw [hdoub, hodd]; ring
    set β : ℂ := φ * α * charMod M rStar (-((p : ZMod M)⁻¹ * (c : ZMod M)))
    have hβ_norm : ‖β‖ = ‖α‖ := by
      dsimp only [β]
      rw [norm_mul, norm_mul, hφ, one_mul, charMod_norm_b19, mul_one]
    unfold l2SqNorm
    simp_rw [h1, norm_sub_sq_complex_b19, norm_mul, charMod_norm_b19, mul_one, hβ_norm]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum]
    have horth :
        ∑ n : ZMod M,
            (α * charMod M ((2 : ZMod M) * rStar) n) *
              star (β * charMod M ((2 : ZMod M) * (p : ZMod M)⁻¹ * rStar) n) = 0 := by
      have hfac :
          ∑ n : ZMod M,
              (α * charMod M ((2 : ZMod M) * rStar) n) *
                star (β * charMod M ((2 : ZMod M) * (p : ZMod M)⁻¹ * rStar) n) =
            (α * star β) *
              ∑ n : ZMod M,
                charMod M ((2 : ZMod M) * rStar - (2 : ZMod M) * (p : ZMod M)⁻¹ * rStar) n := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [star_mul, charMod_star_b19]
        have hcomb :
            charMod M ((2 : ZMod M) * rStar) n *
                charMod M (-((2 : ZMod M) * (p : ZMod M)⁻¹ * rStar)) n =
              charMod M ((2 : ZMod M) * rStar - (2 : ZMod M) * (p : ZMod M)⁻¹ * rStar) n := by
          rw [← charMod_add_freq_b19]; congr 1; ring
        calc
          α * charMod M ((2 : ZMod M) * rStar) n *
              (charMod M (-((2 : ZMod M) * (p : ZMod M)⁻¹ * rStar)) n * star β) =
              (α * star β) *
                (charMod M ((2 : ZMod M) * rStar) n *
                  charMod M (-((2 : ZMod M) * (p : ZMod M)⁻¹ * rStar)) n) := by ring
          _ = (α * star β) *
                charMod M ((2 : ZMod M) * rStar - (2 : ZMod M) * (p : ZMod M)⁻¹ * rStar) n := by
            rw [hcomb]
      rw [hfac, charMod_sum_eq_b19]
      simp [hfreq_ne]
    rw [horth, Complex.zero_re, mul_zero, sub_zero, Finset.sum_const, Finset.card_univ,
      ZMod.card M, nsmul_eq_mul]
    dsimp only [α]
    rw [norm_div, Complex.norm_natCast, div_pow]
    field_simp [ne_of_gt hMpos]; ring
  -- Bound ‖A g‖₂ ≤ 2 ‖g‖₂ via ‖u - v‖² ≤ 2 ‖u‖² + 2 ‖v‖²
  have hAg_sq : l2SqNorm (A g) ≤ 4 * l2SqNorm g := by
    have hpt : ∀ n : ZMod M,
        ‖A g n‖ ^ 2 ≤ 2 * ‖doublingOp g n‖ ^ 2 + 2 * ‖oddBranchOp p M c g n‖ ^ 2 := by
      intro n
      dsimp only [A]
      have htri : ‖doublingOp g n - φ * oddBranchOp p M c g n‖ ≤
          ‖doublingOp g n‖ + ‖oddBranchOp p M c g n‖ := by
        calc
          ‖doublingOp g n - φ * oddBranchOp p M c g n‖ ≤
              ‖doublingOp g n‖ + ‖φ * oddBranchOp p M c g n‖ := norm_sub_le _ _
          _ = ‖doublingOp g n‖ + ‖oddBranchOp p M c g n‖ := by rw [norm_mul, hφ, one_mul]
      have hnn : 0 ≤ ‖doublingOp g n - φ * oddBranchOp p M c g n‖ := norm_nonneg _
      have hsq : ‖doublingOp g n - φ * oddBranchOp p M c g n‖ ^ 2 ≤
          (‖doublingOp g n‖ + ‖oddBranchOp p M c g n‖) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (‖doublingOp g n‖ - ‖oddBranchOp p M c g n‖)]
    calc
      l2SqNorm (A g) ≤
          ∑ n : ZMod M, (2 * ‖doublingOp g n‖ ^ 2 + 2 * ‖oddBranchOp p M c g n‖ ^ 2) :=
        Finset.sum_le_sum fun n _ => hpt n
      _ = 2 * l2SqNorm (doublingOp g) + 2 * l2SqNorm (oddBranchOp p M c g) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
      _ = 4 * l2SqNorm g := by
        rw [doublingOp_preserves_l2SqNorm_b19 hcop2, oddBranchOp_preserves_l2SqNorm_b19 hcop2p]
        ring
  -- Reverse triangle inequality in L²: ‖A f‖₂ ≥ ‖A (α e_{rStar})‖₂ - ‖A g‖₂
  have hAf_decomp : A f = fun n => A (fun m => α * charMod M rStar m) n + A g n := by
    funext n
    dsimp only [A, g, doublingOp, oddBranchOp]
    ring
  have hrev_tri :
      l2Norm (A (fun m => α * charMod M rStar m)) - l2Norm (A g) ≤ l2Norm (A f) := by
    -- Prove ‖u‖₂ ≤ ‖u + v‖₂ + ‖v‖₂ using Cauchy-Schwarz on l2Norm
    have htri_l2 : ∀ u v : ZMod M → ℂ,
        l2Norm (fun n => u n + v n) ≤ l2Norm u + l2Norm v := by
      intro u v
      have hcs :
          ∑ n : ZMod M, ‖u n‖ * ‖v n‖ ≤ l2Norm u * l2Norm v := by
        have hsq : (∑ n : ZMod M, ‖u n‖ * ‖v n‖) ^ 2 ≤ l2SqNorm u * l2SqNorm v := by
          simpa [l2SqNorm] using
            Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod M))
              (fun n => ‖u n‖) (fun n => ‖v n‖)
        have hnn : 0 ≤ ∑ n : ZMod M, ‖u n‖ * ‖v n‖ :=
          Finset.sum_nonneg fun n _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
        calc
          ∑ n : ZMod M, ‖u n‖ * ‖v n‖ = Real.sqrt ((∑ n : ZMod M, ‖u n‖ * ‖v n‖) ^ 2) :=
            (Real.sqrt_sq hnn).symm
          _ ≤ Real.sqrt (l2SqNorm u * l2SqNorm v) := Real.sqrt_le_sqrt hsq
          _ = l2Norm u * l2Norm v := Real.sqrt_mul (l2SqNorm_nonneg_b19 u) _
      have hsq : l2SqNorm (fun n => u n + v n) ≤ (l2Norm u + l2Norm v) ^ 2 := by
        have hpt : ∀ n : ZMod M, ‖u n + v n‖ ^ 2 ≤ ‖u n‖ ^ 2 + ‖v n‖ ^ 2 + 2 * (‖u n‖ * ‖v n‖) := by
          intro n
          have h1 : ‖u n + v n‖ ≤ ‖u n‖ + ‖v n‖ := norm_add_le _ _
          have h2 : 0 ≤ ‖u n + v n‖ := norm_nonneg _
          nlinarith
        calc
          l2SqNorm (fun n => u n + v n) ≤
              ∑ n : ZMod M, (‖u n‖ ^ 2 + ‖v n‖ ^ 2 + 2 * (‖u n‖ * ‖v n‖)) :=
            Finset.sum_le_sum fun n _ => hpt n
          _ = l2SqNorm u + l2SqNorm v + 2 * ∑ n : ZMod M, ‖u n‖ * ‖v n‖ := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
          _ ≤ l2SqNorm u + l2SqNorm v + 2 * (l2Norm u * l2Norm v) := by linarith
          _ = (l2Norm u + l2Norm v) ^ 2 := by rw [add_sq, l2Norm_sq_b19, l2Norm_sq_b19]; ring
      calc
        l2Norm (fun n => u n + v n) = Real.sqrt (l2SqNorm (fun n => u n + v n)) := rfl
        _ ≤ Real.sqrt ((l2Norm u + l2Norm v) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = l2Norm u + l2Norm v :=
          Real.sqrt_sq (add_nonneg (l2Norm_nonneg_b19 u) (l2Norm_nonneg_b19 v))
    have hback :
        (fun n => A (fun m => α * charMod M rStar m) n) =
          fun n => A f n + (-A g n) := by
      funext n; rw [hAf_decomp]; ring
    have hneg_norm : l2Norm (fun n => -A g n) = l2Norm (A g) := by
      unfold l2Norm l2SqNorm
      simp_rw [norm_neg]
    have htri := htri_l2 (A f) (fun n => -A g n)
    rw [← hback, hneg_norm] at htri
    linarith
  -- Pure rational 32 ≤ 36 step: √(12/7) - √(4/7) ≥ √(2/7)!
  have hnf_nn : 0 ≤ l2SqNorm f := l2SqNorm_nonneg_b19 f
  have h1_minus_eps : (6 / 7 : ℝ) * l2SqNorm f ≤ ‖dft_b19 f rStar‖ ^ 2 / (M : ℝ) := by
    rw [le_div_iff₀ hMpos]
    linarith
  have hg_le : l2SqNorm g ≤ (1 / 7 : ℝ) * l2SqNorm f := by
    rw [hg_sq]
    linarith
  have hmain_lb : Real.sqrt ((12 / 7 : ℝ) * l2SqNorm f) ≤
      l2Norm (A (fun m => α * charMod M rStar m)) := by
    unfold l2Norm
    rw [hA_char]
    apply Real.sqrt_le_sqrt
    linarith
  have herr_ub : l2Norm (A g) ≤ Real.sqrt ((4 / 7 : ℝ) * l2SqNorm f) := by
    unfold l2Norm
    apply Real.sqrt_le_sqrt
    linarith
  have h32_36 :
      Real.sqrt ((2 / 7 : ℝ) * l2SqNorm f) + Real.sqrt ((4 / 7 : ℝ) * l2SqNorm f) ≤
        Real.sqrt ((12 / 7 : ℝ) * l2SqNorm f) := by
    have hsq_le :
        (Real.sqrt ((2 / 7 : ℝ) * l2SqNorm f) + Real.sqrt ((4 / 7 : ℝ) * l2SqNorm f)) ^ 2 ≤
          (12 / 7 : ℝ) * l2SqNorm f := by
      rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have hprod :
          Real.sqrt ((2 / 7 : ℝ) * l2SqNorm f) * Real.sqrt ((4 / 7 : ℝ) * l2SqNorm f) ≤
            (3 / 7 : ℝ) * l2SqNorm f := by
        rw [← Real.sqrt_mul (by positivity)]
        have h32 : ((2 / 7 : ℝ) * l2SqNorm f) * ((4 / 7 : ℝ) * l2SqNorm f) ≤
            ((3 / 7 : ℝ) * l2SqNorm f) ^ 2 := by
          have : ((3 / 7 : ℝ) * l2SqNorm f) ^ 2 -
              ((2 / 7 : ℝ) * l2SqNorm f) * ((4 / 7 : ℝ) * l2SqNorm f) =
                (1 / 49 : ℝ) * (l2SqNorm f) ^ 2 := by ring
          nlinarith [sq_nonneg (l2SqNorm f)]
        calc
          Real.sqrt (((2 / 7 : ℝ) * l2SqNorm f) * ((4 / 7 : ℝ) * l2SqNorm f)) ≤
              Real.sqrt (((3 / 7 : ℝ) * l2SqNorm f) ^ 2) := Real.sqrt_le_sqrt h32
          _ = (3 / 7 : ℝ) * l2SqNorm f := Real.sqrt_sq (by positivity)
      linarith
    calc
      Real.sqrt ((2 / 7 : ℝ) * l2SqNorm f) + Real.sqrt ((4 / 7 : ℝ) * l2SqNorm f) =
          Real.sqrt ((Real.sqrt ((2 / 7 : ℝ) * l2SqNorm f) +
            Real.sqrt ((4 / 7 : ℝ) * l2SqNorm f)) ^ 2) :=
        (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).symm
      _ ≤ Real.sqrt ((12 / 7 : ℝ) * l2SqNorm f) := Real.sqrt_le_sqrt hsq_le
  have hnorm_ge : Real.sqrt ((2 / 7 : ℝ) * l2SqNorm f) ≤ l2Norm (A f) := by
    linarith
  have hsq_ge : (Real.sqrt ((2 / 7 : ℝ) * l2SqNorm f)) ^ 2 ≤ (l2Norm (A f)) ^ 2 := by
    have hnn : 0 ≤ Real.sqrt ((2 / 7 : ℝ) * l2SqNorm f) := Real.sqrt_nonneg _
    nlinarith
  rw [Real.sq_sqrt (by positivity), l2Norm_sq_b19] at hsq_ge
  exact hsq_ge

/-! ### Orthogonal `e₀ ⊥ V_⊥` Constant-Phase Decomposition (Zero-Loss `3D_{ξ=0, η≠0}` Engine) -/

private theorem normTransferOp_const_b19 (p M : ℕ) [NeZero M] (c : ℤ) (φ α : ℂ) :
    normTransferOp p M c φ (fun _ => α) = fun _ => (((p : ℂ) + φ) / ((p : ℂ) + 1)) * α := by
  funext n
  dsimp only [normTransferOp, doublingOp, oddBranchOp]
  ring

private theorem normTransferOp_zeroMean_b19 {p M : ℕ} [NeZero M]
    (hcop : Nat.Coprime M (2 * p)) (c : ℤ) (φ : ℂ) {f : ZMod M → ℂ} (hf : IsZeroMean f) :
    IsZeroMean (normTransferOp p M c φ f) := by
  have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop).1.symm
  have hcopp : Nat.Coprime p M := (Nat.coprime_mul_iff_right.1 hcop).2.symm
  have hu2 : IsUnit (2 : ZMod M) := by
    simpa using isUnit_natCast_of_coprime_b19 (a := 2) hcop2
  have hup : IsUnit (p : ZMod M) := isUnit_natCast_of_coprime_b19 hcopp
  have ha : IsUnit ((p : ZMod M)⁻¹ * 2) := (isUnit_inv_zmod_b19 hup).mul hu2
  let e2 : ZMod M ≃ ZMod M := mulUnitEquiv_b19 hu2.unit
  let eR : ZMod M ≃ ZMod M := affineEquiv_b19 ha.unit (-((p : ZMod M)⁻¹ * (c : ZMod M)))
  unfold IsZeroMean normTransferOp doublingOp oddBranchOp
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsum2 : ∑ n : ZMod M, f (2 * n) = ∑ n : ZMod M, f n :=
    Fintype.sum_equiv e2 (fun n => f (2 * n)) f (fun _ => rfl)
  have hsumR : ∑ n : ZMod M, f ((p : ZMod M)⁻¹ * (2 * n - (c : ZMod M))) = ∑ n : ZMod M, f n := by
    have he : ∀ n : ZMod M, (p : ZMod M)⁻¹ * (2 * n - (c : ZMod M)) = eR n := fun n => by
      dsimp only [eR]; rw [affineEquiv_b19_apply, IsUnit.unit_spec]; ring
    simp_rw [he]
    exact Fintype.sum_equiv eR (fun n => f (eR n)) f (fun _ => rfl)
  rw [hsum2, hsumR, hf, mul_zero, mul_zero, add_zero]

private theorem normTransferOp_add_b19 (p M : ℕ) [NeZero M] (c : ℤ) (φ : ℂ)
    (f g : ZMod M → ℂ) :
    normTransferOp p M c φ (fun n => f n + g n) =
      fun n => normTransferOp p M c φ f n + normTransferOp p M c φ g n := by
  funext n
  dsimp only [normTransferOp, doublingOp, oddBranchOp]
  ring

private theorem kStepTransferOp_add_b19 (p M : ℕ) [NeZero M] (c : ℤ) :
    ∀ {k : ℕ} (φ : Fin k → ℂ) (f g : ZMod M → ℂ),
      kStepTransferOp p M c φ (fun n => f n + g n) =
        fun n => kStepTransferOp p M c φ f n + kStepTransferOp p M c φ g n
  | 0, _, _, _ => rfl
  | _ + 1, φ, f, g => by
      dsimp only [kStepTransferOp]
      rw [kStepTransferOp_add_b19 p M c (fun t => φ t.castSucc) f g,
        normTransferOp_add_b19]

private theorem kStepTransferOp_const_phase_const_vec_b19 (p M : ℕ) [NeZero M] (c : ℤ) (ψ : ℂ) :
    ∀ (k : ℕ) (α : ℂ),
      kStepTransferOp p M c (fun _ : Fin k => ψ) (fun _ => α) =
        fun _ => ((((p : ℂ) + ψ) / ((p : ℂ) + 1)) ^ k) * α
  | 0, α => by simp [kStepTransferOp]
  | k + 1, α => by
      dsimp only [kStepTransferOp]
      rw [kStepTransferOp_const_phase_const_vec_b19 p M c ψ k α, normTransferOp_const_b19]
      funext _; rw [pow_succ]; ring

private theorem kStepTransferOp_zeroMean_b19 {p M : ℕ} [NeZero M]
    (hcop : Nat.Coprime M (2 * p)) (c : ℤ) :
    ∀ {k : ℕ} (φ : Fin k → ℂ) {f : ZMod M → ℂ}, IsZeroMean f →
      IsZeroMean (kStepTransferOp p M c φ f)
  | 0, _, _, hf => hf
  | _ + 1, φ, _, hf =>
      normTransferOp_zeroMean_b19 hcop c (φ (Fin.last _))
        (kStepTransferOp_zeroMean_b19 hcop c (fun t => φ t.castSucc) hf)

private theorem l2SqNorm_const_add_zeroMean_b19 {M : ℕ} [NeZero M] (α : ℂ)
    {g : ZMod M → ℂ} (hg : IsZeroMean g) :
    l2SqNorm (fun n => α + g n) = (M : ℝ) * ‖α‖ ^ 2 + l2SqNorm g := by
  unfold l2SqNorm
  have hexp : ∀ n : ZMod M,
      ‖α + g n‖ ^ 2 = ‖α‖ ^ 2 + ‖g n‖ ^ 2 + 2 * (g n * star α).re := by
    intro n
    have hsub := norm_sub_sq_complex_b19 (g n) (-α)
    have hrew : g n - -α = α + g n := by ring
    rw [hrew, norm_neg, star_neg, mul_neg, Complex.neg_re] at hsub
    linarith
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum]
  have hzero : ∑ n : ZMod M, g n * star α = 0 := by
    rw [← Finset.sum_mul, hg, zero_mul]
  rw [hzero, Complex.zero_re, mul_zero, add_zero, Finset.sum_const, Finset.card_univ,
    ZMod.card M, nsmul_eq_mul]

private theorem const_eigenvalue_sq_le_b19 {p L' : ℕ} [NeZero L'] (hL' : 2 ≤ L')
    {η : ZMod L'} (hη : η ≠ 0) :
    ‖(((p : ℂ) + Complex.exp (2 * Real.pi * Complex.I * ((η.val : ℂ) / (L' : ℂ)))) /
        ((p : ℂ) + 1))‖ ^ 2 ≤
      1 - (4 * (p : ℝ) / ((p : ℝ) + 1) ^ 2) * (Real.sin (Real.pi / (L' : ℝ))) ^ 2 := by
  set ψ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((η.val : ℂ) / (L' : ℂ)))
  have hψ_cast : ψ = Complex.exp ((((2 * Real.pi * ((η.val : ℝ) / (L' : ℝ)) : ℝ) : ℂ)) * Complex.I) := by
    dsimp only [ψ]; congr 1; push_cast; ring
  have hψ_norm : ‖ψ‖ = 1 := by
    rw [hψ_cast]; exact Complex.norm_exp_ofReal_mul_I _
  have hψ_re : ψ.re = Real.cos (2 * Real.pi * ((η.val : ℝ) / (L' : ℝ))) := by
    rw [hψ_cast, Complex.exp_ofReal_mul_I_re]
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hnum_sq : ‖(p : ℂ) + ψ‖ ^ 2 = ((p : ℝ) + 1) ^ 2 -
      4 * (p : ℝ) * (Real.sin (Real.pi * (η.val : ℝ) / (L' : ℝ))) ^ 2 := by
    have hsub := norm_sub_sq_complex_b19 (p : ℂ) (-ψ)
    have hrew : (p : ℂ) - -ψ = (p : ℂ) + ψ := by ring
    rw [hrew, norm_neg, star_neg, mul_neg, Complex.neg_re, Complex.norm_natCast, hψ_norm] at hsub
    have hre : ((p : ℂ) * star ψ).re = (p : ℝ) * ψ.re := by
      rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.star_def, Complex.conj_re]
    rw [hre, hψ_re] at hsub
    have hcos : Real.cos (2 * Real.pi * ((η.val : ℝ) / (L' : ℝ))) =
        1 - 2 * (Real.sin (Real.pi * (η.val : ℝ) / (L' : ℝ))) ^ 2 := by
      have h2 : 2 * Real.pi * ((η.val : ℝ) / (L' : ℝ)) =
          2 * (Real.pi * (η.val : ℝ) / (L' : ℝ)) := by ring
      rw [h2, Real.cos_two_mul, Real.cos_sq']; ring
    rw [hcos] at hsub
    linarith
  have hdiv :
      ‖((p : ℂ) + ψ) / ((p : ℂ) + 1)‖ ^ 2 =
        1 - (4 * (p : ℝ) / ((p : ℝ) + 1) ^ 2) *
          (Real.sin (Real.pi * (η.val : ℝ) / (L' : ℝ))) ^ 2 := by
    have hden : ‖(p : ℂ) + 1‖ = (p : ℝ) + 1 := by
      have : (p : ℂ) + 1 = (((p : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_of_nonneg (le_of_lt hp1_pos)]
    rw [norm_div, div_pow, hden, hnum_sq]
    field_simp [ne_of_gt hp1_pos]
  rw [hdiv]
  have hη_pos : 1 ≤ η.val := Nat.pos_of_ne_zero fun hz => hη (by
    rw [← ZMod.natCast_zmod_val η, hz]; simp)
  have hsin := sin_sq_ge_sin_sq_pi_div_M_b19 (M := L') hL' hη_pos (ZMod.val_lt η)
  have hc_nn : 0 ≤ 4 * (p : ℝ) / ((p : ℝ) + 1) ^ 2 := by positivity
  nlinarith

/-! ### Exact Cubic-Polynomial SOS Dyadic Lower Bound `S_k(M) ≥ 23/16 > 11/8` -/

private theorem sin_three_mul_b19 (θ : ℝ) :
    Real.sin (3 * θ) = 3 * Real.sin θ - 4 * (Real.sin θ) ^ 3 := by
  have h3 : 3 * θ = 2 * θ + θ := by ring
  rw [h3, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
  have hcos2 : (Real.cos θ) ^ 2 = 1 - (Real.sin θ) ^ 2 := Real.cos_sq' θ
  calc
    2 * Real.sin θ * Real.cos θ * Real.cos θ + (2 * (Real.cos θ) ^ 2 - 1) * Real.sin θ =
        2 * Real.sin θ * (Real.cos θ) ^ 2 + (2 * (Real.cos θ) ^ 2 - 1) * Real.sin θ := by ring
    _ = 2 * Real.sin θ * (1 - (Real.sin θ) ^ 2) + (2 * (1 - (Real.sin θ) ^ 2) - 1) * Real.sin θ := by
      rw [hcos2]
    _ = 3 * Real.sin θ - 4 * (Real.sin θ) ^ 3 := by ring

private theorem sin_sq_123_poly_b19 (θ : ℝ) :
    (Real.sin θ) ^ 2 + (Real.sin (2 * θ)) ^ 2 + (Real.sin (3 * θ)) ^ 2 =
      16 * ((Real.sin θ) ^ 2) ^ 3 - 28 * ((Real.sin θ) ^ 2) ^ 2 + 14 * (Real.sin θ) ^ 2 := by
  rw [Real.sin_two_mul, sin_three_mul_b19]
  have hcos2 : (Real.cos θ) ^ 2 = 1 - (Real.sin θ) ^ 2 := Real.cos_sq' θ
  calc
    (Real.sin θ) ^ 2 + (2 * Real.sin θ * Real.cos θ) ^ 2 +
        (3 * Real.sin θ - 4 * (Real.sin θ) ^ 3) ^ 2 =
        (Real.sin θ) ^ 2 + 4 * (Real.sin θ) ^ 2 * (Real.cos θ) ^ 2 +
          (3 * Real.sin θ - 4 * (Real.sin θ) ^ 3) ^ 2 := by ring
    _ = (Real.sin θ) ^ 2 + 4 * (Real.sin θ) ^ 2 * (1 - (Real.sin θ) ^ 2) +
          (3 * Real.sin θ - 4 * (Real.sin θ) ^ 3) ^ 2 := by rw [hcos2]
    _ = 16 * ((Real.sin θ) ^ 2) ^ 3 - 28 * ((Real.sin θ) ^ 2) ^ 2 + 14 * (Real.sin θ) ^ 2 := by
      ring

private theorem cubic_poly_ge_23_16_b19 {u : ℝ} (hu : (1 / 2 : ℝ) ≤ u) :
    (23 / 16 : ℝ) ≤ 16 * u ^ 3 - 28 * u ^ 2 + 14 * u := by
  have hsos :
      16 * u ^ 3 - 28 * u ^ 2 + 14 * u - (23 / 16 : ℝ) =
        16 * (u - 3 / 4) ^ 2 * (u - 1 / 2) + (2 * u - 7 / 4) ^ 2 := by ring
  have h1 : 0 ≤ 16 * (u - 3 / 4) ^ 2 * (u - 1 / 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith)
  have h2 : 0 ≤ (2 * u - 7 / 4) ^ 2 := sq_nonneg _
  linarith

private theorem dyadic_sin_sq_sum_ge_23_16_b19 {k M : ℕ}
    (hM3 : 3 ≤ M) (hModd : M % 2 = 1) (hkM : M < 2 ^ (k - 1))
    {r : ℕ} (hr1 : 1 ≤ r) (hrM : r < M) :
    (23 / 16 : ℝ) ≤ dyadicSinSqSum k M r := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  -- First reduce WLOG to 1 ≤ r' and 2 * r' < M (using M odd & sin²(π d (M - r) / M) = sin²(π d r / M))
  have hred : ∃ r' : ℕ, 1 ≤ r' ∧ 2 * r' < M ∧ dyadicSinSqSum k M r = dyadicSinSqSum k M r' := by
    by_cases hhalf : 2 * r < M
    · exact ⟨r, hr1, hhalf, rfl⟩
    · refine ⟨M - r, Nat.sub_pos_of_lt hrM, by omega, ?_⟩
      unfold dyadicSinSqSum
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : a < b
      · simp only [hab, ↓reduceIte]
        set d : ℕ := 2 ^ (b : ℕ) - 2 ^ (a : ℕ)
        have hcast : ((d * (M - r) : ℕ) : ℝ) = (d : ℝ) * (M : ℝ) - ((d * r : ℕ) : ℝ) := by
          have hle : d * r ≤ d * M := Nat.mul_le_mul_left d (le_of_lt hrM)
          rw [Nat.mul_sub, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_mul]
        have harg :
            Real.pi * ((d * (M - r) : ℕ) : ℝ) / (M : ℝ) =
              (d : ℝ) * Real.pi - Real.pi * ((d * r : ℕ) : ℝ) / (M : ℝ) := by
          rw [hcast]; field_simp [ne_of_gt hMpos]
        rw [harg]
        have hsin_eq :
            (Real.sin ((d : ℝ) * Real.pi - Real.pi * ((d * r : ℕ) : ℝ) / (M : ℝ))) ^ 2 =
              (Real.sin (Real.pi * ((d * r : ℕ) : ℝ) / (M : ℝ))) ^ 2 := by
          have hneg1 : ((-1 : ℝ) ^ d) ^ 2 = 1 := by
            rw [← pow_mul, mul_comm d 2, pow_mul]; norm_num
          rw [Real.sin_sub, Real.sin_nat_mul_pi, zero_mul, zero_sub, neg_sq,
            Real.cos_nat_mul_pi, mul_pow, hneg1, one_mul]
        exact hsin_eq.symm
      · simp only [hab, ↓reduceIte]
  rcases hred with ⟨r', hr'1, hr'half, hsum_eq⟩
  rw [hsum_eq]
  -- Since M ≥ 3 and M < 2^(k-1), we have k ≥ 3
  have hk3 : 3 ≤ k := by
    by_contra hlt
    push Not at hlt
    have hk_sub : k - 1 ≤ 1 := by omega
    have hpow : 2 ^ (k - 1) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hk_sub
    omega
  -- Find minimal j with M ≤ 4 * (2^j * r')
  have hex : ∃ j : ℕ, M ≤ 4 * (2 ^ j * r') := by
    refine ⟨k - 1, ?_⟩
    have h1 : 2 ^ (k - 1) ≤ 2 ^ (k - 1) * r' := Nat.le_mul_of_pos_right _ hr'1
    omega
  classical
  set j : ℕ := Nat.find hex with hj_def
  have hj_ge : M ≤ 4 * (2 ^ j * r') := Nat.find_spec hex
  have hj_lt : 2 * (2 ^ j * r') < M := by
    cases hj0 : j with
    | zero => simpa using hr'half
    | succ j' =>
        have hmin : ¬ (M ≤ 4 * (2 ^ j' * r')) :=
          Nat.find_min hex (by rw [← hj_def, hj0]; exact Nat.lt_succ_self j')
        have hlt : 4 * (2 ^ j' * r') < M := Nat.lt_of_not_ge hmin
        have hpow : 2 * (2 ^ (j' + 1) * r') = 4 * (2 ^ j' * r') := by
          rw [pow_succ]; ring
        omega
  have hj_k : j + 2 < k := by
    cases hj0 : j with
    | zero => omega
    | succ j' =>
        have hmin : ¬ (M ≤ 4 * (2 ^ j' * r')) :=
          Nat.find_min hex (by rw [← hj_def, hj0]; exact Nat.lt_succ_self j')
        have hlt : 4 * (2 ^ j' * r') < M := Nat.lt_of_not_ge hmin
        have hpow_lt : 2 ^ (j' + 2) < 2 ^ (k - 1) := by
          have h1 : 2 ^ (j' + 2) = 4 * 2 ^ j' := by rw [pow_add]; ring
          have h2 : 4 * 2 ^ j' ≤ 4 * (2 ^ j' * r') := by
            have := Nat.le_mul_of_pos_right (2 ^ j') hr'1
            omega
          omega
        have hexp_lt : j' + 2 < k - 1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 hpow_lt
        omega
  -- Pick the 3 distinct ordered pairs (j, j+1), (j+1, j+2), (j, j+2) inside Fin k!
  let i0 : Fin k := ⟨j, by omega⟩
  let i1 : Fin k := ⟨j + 1, by omega⟩
  let i2 : Fin k := ⟨j + 2, hj_k⟩
  have h01 : i0 < i1 := Nat.lt_succ_self j
  have h12 : i1 < i2 := Nat.lt_succ_self (j + 1)
  have h02 : i0 < i2 := lt_trans h01 h12
  have h01_ne : i0 ≠ i1 := ne_of_lt h01
  have h12_ne : i1 ≠ i2 := ne_of_lt h12
  let term : Fin k → Fin k → ℝ := fun a b =>
    if a < b then
      (Real.sin (Real.pi * (((2 ^ (b : ℕ) - 2 ^ (a : ℕ)) * r' : ℕ) : ℝ) / (M : ℝ))) ^ 2
    else 0
  have hterm_nn : ∀ a b : Fin k, 0 ≤ term a b := fun a b => by
    dsimp only [term]
    by_cases h : a < b
    · simp only [h, ↓reduceIte]; positivity
    · simp only [h, ↓reduceIte]; exact le_rfl
  -- Sum lower bound by keeping only rows i0 and i1, and columns {i1, i2} in row i0 and {i2} in row i1
  have hsum_lb :
      term i0 i1 + term i0 i2 + term i1 i2 ≤ dyadicSinSqSum k M r' := by
    have hrow_i0 : term i0 i1 + term i0 i2 ≤ ∑ b : Fin k, term i0 b := by
      have hsub : ({i1, i2} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun b _ _ => hterm_nn i0 b)
      rw [Finset.sum_pair h12_ne] at hle
      exact hle
    have hrow_i1 : term i1 i2 ≤ ∑ b : Fin k, term i1 b :=
      Finset.single_le_sum (fun b _ => hterm_nn i1 b) (Finset.mem_univ i2)
    have hrows :
        (∑ b : Fin k, term i0 b) + (∑ b : Fin k, term i1 b) ≤
          ∑ a : Fin k, ∑ b : Fin k, term a b := by
      have hsub : ({i0, i1} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a => ∑ b : Fin k, term a b) hsub
        (fun a _ _ => Finset.sum_nonneg fun b _ => hterm_nn a b)
      rw [Finset.sum_pair h01_ne] at hle
      exact hle
    unfold dyadicSinSqSum
    linarith
  -- Identify the 3 terms as sin²(θ), sin²(3θ), sin²(2θ) where θ = π (2^j r') / M ∈ [π/4, π/2)
  set θ : ℝ := Real.pi * ((2 ^ j * r' : ℕ) : ℝ) / (M : ℝ)
  have ht01 : term i0 i1 = (Real.sin θ) ^ 2 := by
    dsimp only [term]
    simp only [h01, ↓reduceIte]
    dsimp only [i0, i1, θ]
    have hd : 2 ^ (j + 1) - 2 ^ j = 2 ^ j := by rw [pow_succ]; omega
    rw [hd]
  have ht12 : term i1 i2 = (Real.sin (2 * θ)) ^ 2 := by
    dsimp only [term]
    simp only [h12, ↓reduceIte]
    dsimp only [i1, i2, θ]
    have hd_sub : 2 ^ (j + 2) - 2 ^ (j + 1) = 2 * 2 ^ j := by
      have h1 : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [pow_add]; ring
      have h2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
      omega
    have hd : (2 ^ (j + 2) - 2 ^ (j + 1)) * r' = 2 * (2 ^ j * r') := by
      rw [hd_sub]; ring
    rw [hd]
    congr 2
    push_cast; ring
  have ht02 : term i0 i2 = (Real.sin (3 * θ)) ^ 2 := by
    dsimp only [term]
    simp only [h02, ↓reduceIte]
    dsimp only [i0, i2, θ]
    have hd_sub : 2 ^ (j + 2) - 2 ^ j = 3 * 2 ^ j := by
      have h1 : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [pow_add]; ring
      omega
    have hd : (2 ^ (j + 2) - 2 ^ j) * r' = 3 * (2 ^ j * r') := by
      rw [hd_sub]; ring
    rw [hd]
    congr 2
    push_cast; ring
  have hθ_lb : Real.pi / 4 ≤ θ := by
    dsimp only [θ]
    have hj_r : (M : ℝ) ≤ 4 * ((2 ^ j * r' : ℕ) : ℝ) := by exact_mod_cast hj_ge
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hMpos]
    nlinarith [Real.pi_pos]
  have hθ_ub : θ ≤ Real.pi / 2 := by
    dsimp only [θ]
    have hj_r : 2 * ((2 ^ j * r' : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_of_lt hj_lt)
    rw [div_le_div_iff₀ hMpos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.pi_pos]
  have hsin_lb : Real.sin (Real.pi / 4) ≤ Real.sin θ :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hθ_ub hθ_lb
  have hu_ge : (1 / 2 : ℝ) ≤ (Real.sin θ) ^ 2 := by
    have hsin4 : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
    have h4_nn : 0 ≤ Real.sin (Real.pi / 4) := by rw [hsin4]; positivity
    have hsq : (Real.sin (Real.pi / 4)) ^ 2 ≤ (Real.sin θ) ^ 2 := by nlinarith
    have h4_sq : (Real.sin (Real.pi / 4)) ^ 2 = 1 / 2 := by
      rw [hsin4, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    linarith
  have hpoly := cubic_poly_ge_23_16_b19 hu_ge
  have h123 := sin_sq_123_poly_b19 θ
  linarith [hsum_lb, ht01, ht02, ht12, h123, hpoly]

/-! ### Core `k`-Step `1D`, `3D_{ξ ≠ 0}`, and `3D_{ξ = 0, η ≠ 0}` Contraction Helpers -/

private theorem kStep_3d_centroid_dft_bound_b19 {p M L' : ℕ} [NeZero M] [NeZero L']
    (hcop : Nat.Coprime M (2 * p)) {c : ℤ} (hcopc : Nat.Coprime c.natAbs M)
    {k : ℕ} (hk : 1 ≤ k) (ξ : ZMod M) (η : ZMod L') (f : ZMod M → ℂ)
    {Smin : ℝ}
    (hSmin : ∀ r : ℕ, 1 ≤ r → r < M → Smin ≤ dyadicSinSqSum k M r) :
    ((4 * (p : ℝ) ^ (k - 1) / ((k : ℝ) * ((p : ℝ) + 1) ^ k)) * Smin) *
        (l2SqNorm f - ‖dft_b19 f ((p : ZMod M) * (c : ZMod M)⁻¹ * ξ)‖ ^ 2 / (M : ℝ)) ≤
      l2SqNorm f -
        l2SqNorm (kStepTransferOp p M c (fun t : Fin k => threeDimPhase M L' ξ η t) f) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (NeZero.pos M)
  have hcopp : Nat.Coprime p M := (Nat.coprime_mul_iff_right.1 hcop).2.symm
  have hup : IsUnit (p : ZMod M) := isUnit_natCast_of_coprime_b19 hcopp
  have huc : IsUnit (c : ZMod M) := isUnit_intCast_of_coprime_b19 hcopc
  set rStar : ZMod M := (p : ZMod M) * (c : ZMod M)⁻¹ * ξ
  have hcv := kStep_centroid_variance_energy_bound_b19 hcop c hk
    (fun t : Fin k => norm_threeDimPhase_b19 ξ η t) f
  -- Compute the pair-difference sum via Fourier Parseval
  have hpair_sum :
      (M : ℝ) * (∑ a : Fin k, ∑ b : Fin k,
          if a < b then
            l2SqNorm (fun n => f n -
              (threeDimPhase M L' ξ η b * star (threeDimPhase M L' ξ η a)) *
                shiftOp (-((p : ZMod M)⁻¹ *
                  (((2 ^ (b : ℕ) - 2 ^ (a : ℕ) : ℕ) : ZMod M) * (c : ZMod M)))) f n)
          else 0) =
        4 * ∑ r : ZMod M, ‖dft_b19 f r‖ ^ 2 *
          dyadicSinSqSum k M (((p : ZMod M)⁻¹ * (c : ZMod M) * (r - rStar)).val) := by
    rw [Finset.mul_sum]
    have hstep :
        ∑ a : Fin k, (M : ℝ) * ∑ b : Fin k,
            (if a < b then
              l2SqNorm (fun n => f n -
                (threeDimPhase M L' ξ η b * star (threeDimPhase M L' ξ η a)) *
                  shiftOp (-((p : ZMod M)⁻¹ *
                    (((2 ^ (b : ℕ) - 2 ^ (a : ℕ) : ℕ) : ZMod M) * (c : ZMod M)))) f n)
            else 0) =
          ∑ a : Fin k, ∑ b : Fin k,
            if a < b then
              4 * ∑ r : ZMod M, ‖dft_b19 f r‖ ^ 2 *
                (Real.sin (Real.pi *
                  (((2 ^ (b : ℕ) - 2 ^ (a : ℕ)) *
                    (((p : ZMod M)⁻¹ * (c : ZMod M) * (r - rStar)).val) : ℕ) : ℝ) / (M : ℝ))) ^ 2
            else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : a < b
      · simp only [hab, ↓reduceIte]
        rw [threeDimPhase_mul_star_b19 ξ η (le_of_lt hab)]
        exact l2SqNorm_phase_shift_diff_fourier_b19 hcop hcopc ξ (2 ^ (b : ℕ) - 2 ^ (a : ℕ)) f
      · simp only [hab, ↓reduceIte, mul_zero]
    rw [hstep]
    have hswap :
        ∑ a : Fin k, ∑ b : Fin k,
            (if a < b then
              4 * ∑ r : ZMod M, ‖dft_b19 f r‖ ^ 2 *
                (Real.sin (Real.pi *
                  (((2 ^ (b : ℕ) - 2 ^ (a : ℕ)) *
                    (((p : ZMod M)⁻¹ * (c : ZMod M) * (r - rStar)).val) : ℕ) : ℝ) / (M : ℝ))) ^ 2
            else 0) =
          4 * ∑ r : ZMod M, ‖dft_b19 f r‖ ^ 2 *
            dyadicSinSqSum k M (((p : ZMod M)⁻¹ * (c : ZMod M) * (r - rStar)).val) := by
      have h1 : ∀ a b : Fin k,
          (if a < b then
            4 * ∑ r : ZMod M, ‖dft_b19 f r‖ ^ 2 *
              (Real.sin (Real.pi *
                (((2 ^ (b : ℕ) - 2 ^ (a : ℕ)) *
                  (((p : ZMod M)⁻¹ * (c : ZMod M) * (r - rStar)).val) : ℕ) : ℝ) / (M : ℝ))) ^ 2
          else 0) =
            ∑ r : ZMod M, (4 * ‖dft_b19 f r‖ ^ 2) *
              (if a < b then
                (Real.sin (Real.pi *
                  (((2 ^ (b : ℕ) - 2 ^ (a : ℕ)) *
                    (((p : ZMod M)⁻¹ * (c : ZMod M) * (r - rStar)).val) : ℕ) : ℝ) / (M : ℝ))) ^ 2
              else 0) := by
        intro a b
        by_cases hab : a < b
        · simp only [hab, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
        · simp only [hab, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      simp_rw [h1]
      rw [Finset.sum_comm]
      have hcomm2 :
          ∑ b : Fin k, ∑ a : Fin k, ∑ r : ZMod M, (4 * ‖dft_b19 f r‖ ^ 2) *
              (if a < b then
                (Real.sin (Real.pi *
                  (((2 ^ (b : ℕ) - 2 ^ (a : ℕ)) *
                    (((p : ZMod M)⁻¹ * (c : ZMod M) * (r - rStar)).val) : ℕ) : ℝ) / (M : ℝ))) ^ 2
              else 0) =
            ∑ r : ZMod M, (4 * ‖dft_b19 f r‖ ^ 2) *
              ∑ b : Fin k, ∑ a : Fin k,
                if a < b then
                  (Real.sin (Real.pi *
                    (((2 ^ (b : ℕ) - 2 ^ (a : ℕ)) *
                      (((p : ZMod M)⁻¹ * (c : ZMod M) * (r - rStar)).val) : ℕ) : ℝ) / (M : ℝ))) ^ 2
                else 0 := by
        have hstep1 :
            ∑ b : Fin k, ∑ a : Fin k, ∑ r : ZMod M, (4 * ‖dft_b19 f r‖ ^ 2) *
                (if a < b then
                  (Real.sin (Real.pi *
                    (((2 ^ (b : ℕ) - 2 ^ (a : ℕ)) *
                      (((p : ZMod M)⁻¹ * (c : ZMod M) * (r - rStar)).val) : ℕ) : ℝ) / (M : ℝ))) ^ 2
                else 0) =
              ∑ b : Fin k, ∑ r : ZMod M, ∑ a : Fin k, (4 * ‖dft_b19 f r‖ ^ 2) *
                (if a < b then
                  (Real.sin (Real.pi *
                    (((2 ^ (b : ℕ) - 2 ^ (a : ℕ)) *
                      (((p : ZMod M)⁻¹ * (c : ZMod M) * (r - rStar)).val) : ℕ) : ℝ) / (M : ℝ))) ^ 2
                else 0) :=
          Finset.sum_congr rfl fun b _ => Finset.sum_comm
        rw [hstep1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
      rw [hcomm2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      unfold dyadicSinSqSum
      rw [Finset.sum_comm]
      ring
    exact hswap
  -- Lower bound each r ≠ rStar term by Smin
  have hfreq_lb :
      4 * Smin * ((M : ℝ) * l2SqNorm f - ‖dft_b19 f rStar‖ ^ 2) ≤
        4 * ∑ r : ZMod M, ‖dft_b19 f r‖ ^ 2 *
          dyadicSinSqSum k M (((p : ZMod M)⁻¹ * (c : ZMod M) * (r - rStar)).val) := by
    have hsplit :
        ∑ r : ZMod M, ‖dft_b19 f r‖ ^ 2 =
          ‖dft_b19 f rStar‖ ^ 2 + ∑ r ∈ Finset.univ.erase rStar, ‖dft_b19 f r‖ ^ 2 :=
      (Finset.add_sum_erase Finset.univ (fun r => ‖dft_b19 f r‖ ^ 2) (Finset.mem_univ rStar)).symm
    have hcomp_sum :
        ∑ r ∈ Finset.univ.erase rStar, ‖dft_b19 f r‖ ^ 2 =
          (M : ℝ) * l2SqNorm f - ‖dft_b19 f rStar‖ ^ 2 := by
      linarith [dft_parseval_b19 f, hsplit]
    have hsplit2 :
        ∑ r : ZMod M, ‖dft_b19 f r‖ ^ 2 *
            dyadicSinSqSum k M (((p : ZMod M)⁻¹ * (c : ZMod M) * (r - rStar)).val) =
          ‖dft_b19 f rStar‖ ^ 2 *
            dyadicSinSqSum k M (((p : ZMod M)⁻¹ * (c : ZMod M) * (rStar - rStar)).val) +
          ∑ r ∈ Finset.univ.erase rStar, ‖dft_b19 f r‖ ^ 2 *
            dyadicSinSqSum k M (((p : ZMod M)⁻¹ * (c : ZMod M) * (r - rStar)).val) :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ rStar)).symm
    have hzero_term :
        dyadicSinSqSum k M (((p : ZMod M)⁻¹ * (c : ZMod M) * (rStar - rStar)).val) = 0 := by
      simp [dyadicSinSqSum]
    rw [hsplit2, hzero_term, mul_zero, zero_add]
    have herase_lb :
        Smin * ∑ r ∈ Finset.univ.erase rStar, ‖dft_b19 f r‖ ^ 2 ≤
          ∑ r ∈ Finset.univ.erase rStar, ‖dft_b19 f r‖ ^ 2 *
            dyadicSinSqSum k M (((p : ZMod M)⁻¹ * (c : ZMod M) * (r - rStar)).val) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr => ?_
      have hrne : r ≠ rStar := (Finset.mem_erase.1 hr).1
      have hδne : (p : ZMod M)⁻¹ * (c : ZMod M) * (r - rStar) ≠ 0 := by
        intro h0
        have hsub0 : r - rStar = 0 := by
          have hp_mul : (p : ZMod M) * (p : ZMod M)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hup
          have hc_mul : (c : ZMod M)⁻¹ * (c : ZMod M) = 1 := ZMod.inv_mul_of_unit _ huc
          have h1 : ((c : ZMod M)⁻¹ * (p : ZMod M)) *
              ((p : ZMod M)⁻¹ * (c : ZMod M) * (r - rStar)) = r - rStar := by
            calc
              ((c : ZMod M)⁻¹ * (p : ZMod M)) * ((p : ZMod M)⁻¹ * (c : ZMod M) * (r - rStar)) =
                  ((c : ZMod M)⁻¹ * (c : ZMod M)) * ((p : ZMod M) * (p : ZMod M)⁻¹) * (r - rStar) := by
                ring
              _ = r - rStar := by rw [hc_mul, hp_mul, one_mul, one_mul]
          rw [h0, mul_zero] at h1
          exact h1.symm
        exact hrne (sub_eq_zero.1 hsub0)
      have hval_pos : 1 ≤ ((p : ZMod M)⁻¹ * (c : ZMod M) * (r - rStar)).val :=
        Nat.pos_of_ne_zero fun hz => hδne (by
          rw [← ZMod.natCast_zmod_val ((p : ZMod M)⁻¹ * (c : ZMod M) * (r - rStar)), hz]; simp)
      have hval_lt : ((p : ZMod M)⁻¹ * (c : ZMod M) * (r - rStar)).val < M := ZMod.val_lt _
      have hS := hSmin _ hval_pos hval_lt
      calc
        Smin * ‖dft_b19 f r‖ ^ 2 = ‖dft_b19 f r‖ ^ 2 * Smin := mul_comm _ _
        _ ≤ ‖dft_b19 f r‖ ^ 2 *
              dyadicSinSqSum k M (((p : ZMod M)⁻¹ * (c : ZMod M) * (r - rStar)).val) :=
          mul_le_mul_of_nonneg_left hS (sq_nonneg _)
    rw [hcomp_sum] at herase_lb
    linarith
  have hdiv_pair :
      4 * Smin * (l2SqNorm f - ‖dft_b19 f rStar‖ ^ 2 / (M : ℝ)) ≤
        ∑ a : Fin k, ∑ b : Fin k,
          if a < b then
            l2SqNorm (fun n => f n -
              (threeDimPhase M L' ξ η b * star (threeDimPhase M L' ξ η a)) *
                shiftOp (-((p : ZMod M)⁻¹ *
                  (((2 ^ (b : ℕ) - 2 ^ (a : ℕ) : ℕ) : ZMod M) * (c : ZMod M)))) f n)
          else 0 := by
    have hmul_M :
        (M : ℝ) * (4 * Smin * (l2SqNorm f - ‖dft_b19 f rStar‖ ^ 2 / (M : ℝ))) =
          4 * Smin * ((M : ℝ) * l2SqNorm f - ‖dft_b19 f rStar‖ ^ 2) := by
      field_simp [ne_of_gt hMpos]
    have hleM :
        (M : ℝ) * (4 * Smin * (l2SqNorm f - ‖dft_b19 f rStar‖ ^ 2 / (M : ℝ))) ≤
          (M : ℝ) * (∑ a : Fin k, ∑ b : Fin k,
            if a < b then
              l2SqNorm (fun n => f n -
                (threeDimPhase M L' ξ η b * star (threeDimPhase M L' ξ η a)) *
                  shiftOp (-((p : ZMod M)⁻¹ *
                    (((2 ^ (b : ℕ) - 2 ^ (a : ℕ) : ℕ) : ZMod M) * (c : ZMod M)))) f n)
            else 0) := by
      rw [hmul_M, hpair_sum]
      exact hfreq_lb
    exact le_of_mul_le_mul_left hleM hMpos
  have hc_nn : 0 ≤ (p : ℝ) ^ (k - 1) / ((k : ℝ) * ((p : ℝ) + 1) ^ k) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hdiv_pair hc_nn
  have hrew :
      ((p : ℝ) ^ (k - 1) / ((k : ℝ) * ((p : ℝ) + 1) ^ k)) *
          (4 * Smin * (l2SqNorm f - ‖dft_b19 f rStar‖ ^ 2 / (M : ℝ))) =
        ((4 * (p : ℝ) ^ (k - 1) / ((k : ℝ) * ((p : ℝ) + 1) ^ k)) * Smin) *
          (l2SqNorm f - ‖dft_b19 f rStar‖ ^ 2 / (M : ℝ)) := by ring
  linarith [hcv, hmul, hrew]

private theorem two_step_dyadic_sum_ge_sin_sq_b19 {M : ℕ} [NeZero M] (hM : 2 ≤ M)
    {r : ℕ} (hr1 : 1 ≤ r) (hrM : r < M) :
    (Real.sin (Real.pi / (M : ℝ))) ^ 2 ≤ dyadicSinSqSum 2 M r := by
  have heq : dyadicSinSqSum 2 M r = (Real.sin (Real.pi * (r : ℝ) / (M : ℝ))) ^ 2 := by
    unfold dyadicSinSqSum
    rw [Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, lt_irrefl, ↓reduceIte]
    have h01 : (0 : Fin 2) < (1 : Fin 2) := by decide
    have h10 : ¬ ((1 : Fin 2) < (0 : Fin 2)) := by decide
    simp only [h01, h10, ↓reduceIte, zero_add, add_zero]
    norm_num
  rw [heq]
  exact sin_sq_ge_sin_sq_pi_div_M_b19 hM hr1 hrM

private theorem two_step_1d_contraction_b19 {p M : ℕ} [NeZero M]
    (hM : 3 ≤ M) (hcop : Nat.Coprime M (2 * p))
    {c : ℤ} (hcopc : Nat.Coprime c.natAbs M) {f : ZMod M → ℂ} (hf : IsZeroMean f)
    {ψ : ℂ} (hψ : ‖ψ‖ = 1) :
    l2SqNorm (kStepTransferOp p M c (fun _ : Fin 2 => ψ) f) ≤
      (1 - (2 * (p : ℝ) / ((p : ℝ) + 1) ^ 2) * (Real.sin (Real.pi / (M : ℝ))) ^ 2) *
        l2SqNorm f := by
  have hcv := kStep_centroid_variance_energy_bound_b19 hcop c (k := 2) (by norm_num)
    (fun _ : Fin 2 => hψ) f
  -- ψ * star ψ = 1, so the 2-step commutator is pure 1D shift!
  have hpsi_unit : ψ * star ψ = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hψ]; norm_num
  have h01 : (0 : Fin 2) < (1 : Fin 2) := by decide
  have h10 : ¬ ((1 : Fin 2) < (0 : Fin 2)) := by decide
  have hpair_eq :
      (∑ a : Fin 2, ∑ b : Fin 2,
          if a < b then
            l2SqNorm (fun n => f n - (ψ * star ψ) *
              shiftOp (-((p : ZMod M)⁻¹ *
                (((2 ^ (b : ℕ) - 2 ^ (a : ℕ) : ℕ) : ZMod M) * (c : ZMod M)))) f n)
          else 0) =
        l2SqNorm (fun n => f n -
          Complex.exp (2 * Real.pi * Complex.I * ((((1 : ZMod M) * (0 : ZMod M)).val : ℂ)) / (M : ℂ)) *
            shiftOp (-((p : ZMod M)⁻¹ * ((1 : ZMod M) * (c : ZMod M)))) f n) := by
    rw [Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, lt_irrefl, h01, h10, ↓reduceIte,
      zero_add, add_zero, hpsi_unit, mul_zero, ZMod.val_zero, Nat.cast_zero, zero_div,
      Complex.exp_zero]
    norm_num
  have hfourier := l2SqNorm_phase_shift_diff_fourier_b19 hcop hcopc (0 : ZMod M) 1 f
  simp only [Nat.cast_one] at hfourier
  have hdft0 : dft_b19 f 0 = 0 := by
    unfold dft_b19
    simp_rw [charMod_zero_freq_b19, star_one, mul_one]
    exact hf
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (NeZero.pos M)
  have hcopp : Nat.Coprime p M := (Nat.coprime_mul_iff_right.1 hcop).2.symm
  have hup : IsUnit (p : ZMod M) := isUnit_natCast_of_coprime_b19 hcopp
  have huc : IsUnit (c : ZMod M) := isUnit_intCast_of_coprime_b19 hcopc
  have hsin_lb :
      4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2 * ((M : ℝ) * l2SqNorm f) ≤
        (M : ℝ) * l2SqNorm (fun n => f n -
          Complex.exp (2 * Real.pi * Complex.I * ((((1 : ZMod M) * (0 : ZMod M)).val : ℂ)) / (M : ℂ)) *
            shiftOp (-((p : ZMod M)⁻¹ * ((1 : ZMod M) * (c : ZMod M)))) f n) := by
    rw [hfourier, ← dft_parseval_b19 f]
    rw [show 4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2 * ∑ r : ZMod M, ‖dft_b19 f r‖ ^ 2 =
        4 * ∑ r : ZMod M, ‖dft_b19 f r‖ ^ 2 * (Real.sin (Real.pi / (M : ℝ))) ^ 2 by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) (by norm_num)
    by_cases hr : r = 0
    · subst hr; simp [hdft0]
    · have hδne : (p : ZMod M)⁻¹ * (c : ZMod M) * (r - (p : ZMod M) * (c : ZMod M)⁻¹ * 0) ≠ 0 := by
        simp only [mul_zero, sub_zero]
        intro h0
        have hp_mul : (p : ZMod M) * (p : ZMod M)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hup
        have hc_mul : (c : ZMod M)⁻¹ * (c : ZMod M) = 1 := ZMod.inv_mul_of_unit _ huc
        have h1 : ((c : ZMod M)⁻¹ * (p : ZMod M)) * ((p : ZMod M)⁻¹ * (c : ZMod M) * r) = r := by
          calc
            ((c : ZMod M)⁻¹ * (p : ZMod M)) * ((p : ZMod M)⁻¹ * (c : ZMod M) * r) =
                ((c : ZMod M)⁻¹ * (c : ZMod M)) * ((p : ZMod M) * (p : ZMod M)⁻¹) * r := by ring
            _ = r := by rw [hc_mul, hp_mul, one_mul, one_mul]
        rw [h0, mul_zero] at h1
        exact hr h1.symm
      have hval_pos : 1 ≤ ((p : ZMod M)⁻¹ * (c : ZMod M) *
          (r - (p : ZMod M) * (c : ZMod M)⁻¹ * 0)).val :=
        Nat.pos_of_ne_zero fun hz => hδne (by
          rw [← ZMod.natCast_zmod_val ((p : ZMod M)⁻¹ * (c : ZMod M) *
            (r - (p : ZMod M) * (c : ZMod M)⁻¹ * 0)), hz]; simp)
      have hval_lt : ((p : ZMod M)⁻¹ * (c : ZMod M) *
          (r - (p : ZMod M) * (c : ZMod M)⁻¹ * 0)).val < M := ZMod.val_lt _
      have hs := sin_sq_ge_sin_sq_pi_div_M_b19 (by omega : 2 ≤ M) hval_pos hval_lt
      simpa only [one_mul] using mul_le_mul_of_nonneg_left hs (sq_nonneg ‖dft_b19 f r‖)
  have hshift_lb :
      4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2 * l2SqNorm f ≤
        ∑ a : Fin 2, ∑ b : Fin 2,
          if a < b then
            l2SqNorm (fun n => f n - (ψ * star ψ) *
              shiftOp (-((p : ZMod M)⁻¹ *
                (((2 ^ (b : ℕ) - 2 ^ (a : ℕ) : ℕ) : ZMod M) * (c : ZMod M)))) f n)
          else 0 := by
    rw [hpair_eq]
    have hle : (M : ℝ) * (4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2 * l2SqNorm f) ≤
        (M : ℝ) * l2SqNorm (fun n => f n -
          Complex.exp (2 * Real.pi * Complex.I * ((((1 : ZMod M) * (0 : ZMod M)).val : ℂ)) / (M : ℂ)) *
            shiftOp (-((p : ZMod M)⁻¹ * ((1 : ZMod M) * (c : ZMod M)))) f n) := by
      have : (M : ℝ) * (4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2 * l2SqNorm f) =
          4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2 * ((M : ℝ) * l2SqNorm f) := by ring
      linarith
    exact le_of_mul_le_mul_left hle hMpos
  have hc_nn : 0 ≤ (p : ℝ) ^ (2 - 1) / ((2 : ℝ) * ((p : ℝ) + 1) ^ 2) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hshift_lb hc_nn
  have hrew :
      ((p : ℝ) ^ (2 - 1) / ((2 : ℝ) * ((p : ℝ) + 1) ^ 2)) *
          (4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2 * l2SqNorm f) =
        (2 * (p : ℝ) / ((p : ℝ) + 1) ^ 2) * (Real.sin (Real.pi / (M : ℝ))) ^ 2 * l2SqNorm f := by
    have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
    simp only [Nat.reduceSub, pow_one]
    field_simp [hp1]; ring
  linarith [hcv, hmul, hrew]

private theorem kStep_1d_const_phase_contraction_b19 {p M : ℕ} [NeZero M]
    (hM : 3 ≤ M) (hModd : M % 2 = 1) (hcop : Nat.Coprime M (2 * p))
    {c : ℤ} (hcopc : Nat.Coprime c.natAbs M) {k : ℕ} (hkM : M < 2 ^ (k - 1))
    {f : ZMod M → ℂ} (hf : IsZeroMean f) {ψ : ℂ} (hψ : ‖ψ‖ = 1) :
    l2SqNorm (kStepTransferOp p M c (fun _ : Fin k => ψ) f) ≤
      (1 - (23 * (p : ℝ) ^ (k - 1)) / (4 * (k : ℝ) * ((p : ℝ) + 1) ^ k)) * l2SqNorm f := by
  have hk3 : 3 ≤ k := by
    by_contra hlt
    push Not at hlt
    have hk_sub : k - 1 ≤ 1 := by omega
    have hpow : 2 ^ (k - 1) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hk_sub
    omega
  have hcv := kStep_centroid_variance_energy_bound_b19 hcop c (k := k) (by omega)
    (fun _ : Fin k => hψ) f
  have hpsi_unit : ψ * star ψ = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hψ]; norm_num
  -- Rewrite ψ * star ψ as threeDimPhase M 1 0 0 b * star (threeDimPhase M 1 0 0 a) (= 1)!
  have hphase_eq : ∀ a b : Fin k,
      ψ * star ψ = threeDimPhase M 1 (0 : ZMod M) (0 : ZMod 1) b *
        star (threeDimPhase M 1 (0 : ZMod M) (0 : ZMod 1) a) := fun a b => by
    rw [hpsi_unit]
    simp [threeDimPhase]
  -- Directly apply kStep_3d_centroid_dft_bound_b19? Wait: LHS is kStepTransferOp (fun _ => ψ),
  -- while the RHS of hcv ONLY depends on ψ * star ψ = 1!
  have hsum_eq :
      (∑ a : Fin k, ∑ b : Fin k,
          if a < b then
            l2SqNorm (fun n => f n - (ψ * star ψ) *
              shiftOp (-((p : ZMod M)⁻¹ *
                (((2 ^ (b : ℕ) - 2 ^ (a : ℕ) : ℕ) : ZMod M) * (c : ZMod M)))) f n)
          else 0) =
        (∑ a : Fin k, ∑ b : Fin k,
          if a < b then
            l2SqNorm (fun n => f n -
              (threeDimPhase M 1 (0 : ZMod M) (0 : ZMod 1) b *
                star (threeDimPhase M 1 (0 : ZMod M) (0 : ZMod 1) a)) *
                shiftOp (-((p : ZMod M)⁻¹ *
                  (((2 ^ (b : ℕ) - 2 ^ (a : ℕ) : ℕ) : ZMod M) * (c : ZMod M)))) f n)
          else 0) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a < b
    · simp only [hab, ↓reduceIte, hphase_eq a b]
    · simp only [hab, ↓reduceIte]
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (NeZero.pos M)
  have hcopp : Nat.Coprime p M := (Nat.coprime_mul_iff_right.1 hcop).2.symm
  have hup : IsUnit (p : ZMod M) := isUnit_natCast_of_coprime_b19 hcopp
  have huc : IsUnit (c : ZMod M) := isUnit_intCast_of_coprime_b19 hcopc
  have hdft0 : dft_b19 f 0 = 0 := by
    unfold dft_b19
    simp_rw [charMod_zero_freq_b19, star_one, mul_one]
    exact hf
  -- Compute pair sum in Fourier space directly
  have hpair_lb :
      4 * (23 / 16 : ℝ) * l2SqNorm f ≤
        ∑ a : Fin k, ∑ b : Fin k,
          if a < b then
            l2SqNorm (fun n => f n -
              (threeDimPhase M 1 (0 : ZMod M) (0 : ZMod 1) b *
                star (threeDimPhase M 1 (0 : ZMod M) (0 : ZMod 1) a)) *
                shiftOp (-((p : ZMod M)⁻¹ *
                  (((2 ^ (b : ℕ) - 2 ^ (a : ℕ) : ℕ) : ZMod M) * (c : ZMod M)))) f n)
          else 0 := by
    have hM_mul :
        (M : ℝ) * (∑ a : Fin k, ∑ b : Fin k,
            if a < b then
              l2SqNorm (fun n => f n -
                (threeDimPhase M 1 (0 : ZMod M) (0 : ZMod 1) b *
                  star (threeDimPhase M 1 (0 : ZMod M) (0 : ZMod 1) a)) *
                  shiftOp (-((p : ZMod M)⁻¹ *
                    (((2 ^ (b : ℕ) - 2 ^ (a : ℕ) : ℕ) : ZMod M) * (c : ZMod M)))) f n)
            else 0) =
          4 * ∑ r : ZMod M, ‖dft_b19 f r‖ ^ 2 *
            dyadicSinSqSum k M (((p : ZMod M)⁻¹ * (c : ZMod M) *
              (r - (p : ZMod M) * (c : ZMod M)⁻¹ * 0)).val) := by
      rw [Finset.mul_sum]
      have h1 :
          ∑ a : Fin k, (M : ℝ) * ∑ b : Fin k,
              (if a < b then
                l2SqNorm (fun n => f n -
                  (threeDimPhase M 1 (0 : ZMod M) (0 : ZMod 1) b *
                    star (threeDimPhase M 1 (0 : ZMod M) (0 : ZMod 1) a)) *
                    shiftOp (-((p : ZMod M)⁻¹ *
                      (((2 ^ (b : ℕ) - 2 ^ (a : ℕ) : ℕ) : ZMod M) * (c : ZMod M)))) f n)
              else 0) =
            ∑ a : Fin k, ∑ b : Fin k, ∑ r : ZMod M, (4 * ‖dft_b19 f r‖ ^ 2) *
              (if a < b then
                (Real.sin (Real.pi *
                  (((2 ^ (b : ℕ) - 2 ^ (a : ℕ)) *
                    (((p : ZMod M)⁻¹ * (c : ZMod M) *
                      (r - (p : ZMod M) * (c : ZMod M)⁻¹ * 0)).val) : ℕ) : ℝ) / (M : ℝ))) ^ 2
              else 0) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hab : a < b
        · simp only [hab, ↓reduceIte]
          rw [threeDimPhase_mul_star_b19 (0 : ZMod M) (0 : ZMod 1) (le_of_lt hab),
            l2SqNorm_phase_shift_diff_fourier_b19 hcop hcopc (0 : ZMod M) (2 ^ (b : ℕ) - 2 ^ (a : ℕ)) f,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
        · simp only [hab, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      rw [h1]
      have hswap :
          ∑ a : Fin k, ∑ b : Fin k, ∑ r : ZMod M, (4 * ‖dft_b19 f r‖ ^ 2) *
              (if a < b then
                (Real.sin (Real.pi *
                  (((2 ^ (b : ℕ) - 2 ^ (a : ℕ)) *
                    (((p : ZMod M)⁻¹ * (c : ZMod M) *
                      (r - (p : ZMod M) * (c : ZMod M)⁻¹ * 0)).val) : ℕ) : ℝ) / (M : ℝ))) ^ 2
              else 0) =
            ∑ r : ZMod M, (4 * ‖dft_b19 f r‖ ^ 2) *
              dyadicSinSqSum k M (((p : ZMod M)⁻¹ * (c : ZMod M) *
                (r - (p : ZMod M) * (c : ZMod M)⁻¹ * 0)).val) := by
        have hstep :
            ∑ a : Fin k, ∑ b : Fin k, ∑ r : ZMod M, (4 * ‖dft_b19 f r‖ ^ 2) *
                (if a < b then
                  (Real.sin (Real.pi *
                    (((2 ^ (b : ℕ) - 2 ^ (a : ℕ)) *
                      (((p : ZMod M)⁻¹ * (c : ZMod M) *
                        (r - (p : ZMod M) * (c : ZMod M)⁻¹ * 0)).val) : ℕ) : ℝ) / (M : ℝ))) ^ 2
                else 0) =
              ∑ a : Fin k, ∑ r : ZMod M, ∑ b : Fin k, (4 * ‖dft_b19 f r‖ ^ 2) *
                (if a < b then
                  (Real.sin (Real.pi *
                    (((2 ^ (b : ℕ) - 2 ^ (a : ℕ)) *
                      (((p : ZMod M)⁻¹ * (c : ZMod M) *
                        (r - (p : ZMod M) * (c : ZMod M)⁻¹ * 0)).val) : ℕ) : ℝ) / (M : ℝ))) ^ 2
                else 0) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
        rw [hstep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        unfold dyadicSinSqSum
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    have hleM :
        (M : ℝ) * (4 * (23 / 16 : ℝ) * l2SqNorm f) ≤
          4 * ∑ r : ZMod M, ‖dft_b19 f r‖ ^ 2 *
            dyadicSinSqSum k M (((p : ZMod M)⁻¹ * (c : ZMod M) *
              (r - (p : ZMod M) * (c : ZMod M)⁻¹ * 0)).val) := by
      have hrew : (M : ℝ) * (4 * (23 / 16 : ℝ) * l2SqNorm f) =
          4 * ∑ r : ZMod M, ‖dft_b19 f r‖ ^ 2 * (23 / 16 : ℝ) := by
        rw [← Finset.sum_mul, dft_parseval_b19 f]; ring
      rw [hrew]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) (by norm_num)
      by_cases hr : r = 0
      · subst hr; simp [hdft0]
      · have hδne : (p : ZMod M)⁻¹ * (c : ZMod M) *
            (r - (p : ZMod M) * (c : ZMod M)⁻¹ * 0) ≠ 0 := by
          simp only [mul_zero, sub_zero]
          intro h0
          have hp_mul : (p : ZMod M) * (p : ZMod M)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hup
          have hc_mul : (c : ZMod M)⁻¹ * (c : ZMod M) = 1 := ZMod.inv_mul_of_unit _ huc
          have h1 : ((c : ZMod M)⁻¹ * (p : ZMod M)) * ((p : ZMod M)⁻¹ * (c : ZMod M) * r) = r := by
            calc
              ((c : ZMod M)⁻¹ * (p : ZMod M)) * ((p : ZMod M)⁻¹ * (c : ZMod M) * r) =
                  ((c : ZMod M)⁻¹ * (c : ZMod M)) * ((p : ZMod M) * (p : ZMod M)⁻¹) * r := by ring
              _ = r := by rw [hc_mul, hp_mul, one_mul, one_mul]
          rw [h0, mul_zero] at h1
          exact hr h1.symm
        have hval_pos : 1 ≤ ((p : ZMod M)⁻¹ * (c : ZMod M) *
            (r - (p : ZMod M) * (c : ZMod M)⁻¹ * 0)).val :=
          Nat.pos_of_ne_zero fun hz => hδne (by
            rw [← ZMod.natCast_zmod_val ((p : ZMod M)⁻¹ * (c : ZMod M) *
              (r - (p : ZMod M) * (c : ZMod M)⁻¹ * 0)), hz]; simp)
        have hval_lt : ((p : ZMod M)⁻¹ * (c : ZMod M) *
            (r - (p : ZMod M) * (c : ZMod M)⁻¹ * 0)).val < M := ZMod.val_lt _
        exact mul_le_mul_of_nonneg_left
          (dyadic_sin_sq_sum_ge_23_16_b19 hM hModd hkM hval_pos hval_lt) (sq_nonneg _)
    rw [← hM_mul] at hleM
    exact le_of_mul_le_mul_left hleM hMpos
  have hc_nn : 0 ≤ (p : ℝ) ^ (k - 1) / ((k : ℝ) * ((p : ℝ) + 1) ^ k) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hpair_lb hc_nn
  have hrew :
      ((p : ℝ) ^ (k - 1) / ((k : ℝ) * ((p : ℝ) + 1) ^ k)) *
          (4 * (23 / 16 : ℝ) * l2SqNorm f) =
        ((23 * (p : ℝ) ^ (k - 1)) / (4 * (k : ℝ) * ((p : ℝ) + 1) ^ k)) * l2SqNorm f := by ring
  rw [hsum_eq] at hcv
  linarith [hcv, hmul, hrew]

private theorem two_step_3d_xi_ne_zero_b19 {p M L' : ℕ} [NeZero M] [NeZero L']
    (hM : 3 ≤ M) (hcop : Nat.Coprime M (2 * p * (p - 1)))
    {c : ℤ} (hcopc : Nat.Coprime c.natAbs M) {ξ : ZMod M} (hξ : ξ ≠ 0)
    (η : ZMod L') (f : ZMod M → ℂ) :
    l2SqNorm (kStepTransferOp p M c (fun t : Fin 2 => threeDimPhase M L' ξ η t) f) ≤
      (1 - (2 * (p : ℝ) / (7 * ((p : ℝ) + 1) ^ 2)) * (Real.sin (Real.pi / (M : ℝ))) ^ 2) *
        l2SqNorm f := by
  have hcop2p : Nat.Coprime M (2 * p) := (Nat.coprime_mul_iff_right.1 hcop).1
  have hcopp : Nat.Coprime p M := (Nat.coprime_mul_iff_right.1 hcop2p).2.symm
  have hup : IsUnit (p : ZMod M) := isUnit_natCast_of_coprime_b19 hcopp
  have huc : IsUnit (c : ZMod M) := isUnit_intCast_of_coprime_b19 hcopc
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (NeZero.pos M)
  set rStar : ZMod M := (p : ZMod M) * (c : ZMod M)⁻¹ * ξ
  have hrStar : rStar ≠ 0 := by
    intro h0
    have hp_mul : (p : ZMod M)⁻¹ * (p : ZMod M) = 1 := ZMod.inv_mul_of_unit _ hup
    have hc_mul : (c : ZMod M) * (c : ZMod M)⁻¹ = 1 := ZMod.mul_inv_of_unit _ huc
    have h1 : ((c : ZMod M) * (p : ZMod M)⁻¹) * rStar = ξ := by
      dsimp only [rStar]
      calc
        ((c : ZMod M) * (p : ZMod M)⁻¹) * ((p : ZMod M) * (c : ZMod M)⁻¹ * ξ) =
            ((c : ZMod M) * (c : ZMod M)⁻¹) * ((p : ZMod M)⁻¹ * (p : ZMod M)) * ξ := by ring
        _ = ξ := by rw [hc_mul, hp_mul, one_mul, one_mul]
    rw [h0, mul_zero] at h1
    exact hξ h1.symm
  by_cases heps : (M : ℝ) * l2SqNorm f - ‖dft_b19 f rStar‖ ^ 2 ≤ (1 / 7 : ℝ) * ((M : ℝ) * l2SqNorm f)
  · -- Case 1: ε ≤ 1/7 ⇒ 1-step T_{φ₀} defect gives ≥ 2p / (7 (p+1)²) ≥ (2p / (7 (p+1)²)) sin²(π/M)!
    have hstep1 := kStepTransferOp_le_first_step_b19 hcop2p c (k := 2) (by norm_num)
      (fun t : Fin 2 => threeDimPhase M L' ξ η t)
      (fun t => norm_threeDimPhase_b19 ξ η t) f
    have hdef1 := one_step_energy_defect_b19 hcop2p c (norm_threeDimPhase_b19 ξ η 0) f
    have horth := l2SqNorm_one_step_orth_single_mode_b19 hcop c
      (norm_threeDimPhase_b19 ξ η 0) hrStar f heps
    have hsin_le1 : (Real.sin (Real.pi / (M : ℝ))) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have hcoeff_nn : 0 ≤ (p : ℝ) / ((p : ℝ) + 1) ^ 2 := by positivity
    have hmul : ((p : ℝ) / ((p : ℝ) + 1) ^ 2) * ((2 / 7 : ℝ) * l2SqNorm f) ≤
        ((p : ℝ) / ((p : ℝ) + 1) ^ 2) *
          l2SqNorm (fun n => doublingOp f n -
            threeDimPhase M L' ξ η 0 * oddBranchOp p M c f n) :=
      mul_le_mul_of_nonneg_left horth hcoeff_nn
    have hsin_mul :
        (2 * (p : ℝ) / (7 * ((p : ℝ) + 1) ^ 2)) * (Real.sin (Real.pi / (M : ℝ))) ^ 2 *
            l2SqNorm f ≤
          (2 * (p : ℝ) / (7 * ((p : ℝ) + 1) ^ 2)) * l2SqNorm f := by
      have h1 : 0 ≤ (2 * (p : ℝ) / (7 * ((p : ℝ) + 1) ^ 2)) * l2SqNorm f :=
        mul_nonneg (by positivity) (l2SqNorm_nonneg_b19 f)
      nlinarith
    have hrew : ((p : ℝ) / ((p : ℝ) + 1) ^ 2) * ((2 / 7 : ℝ) * l2SqNorm f) =
        (2 * (p : ℝ) / (7 * ((p : ℝ) + 1) ^ 2)) * l2SqNorm f := by
      have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hp1]
    dsimp only at hstep1
    linarith [hstep1, hdef1, hmul, hsin_mul, hrew]
  · -- Case 2: ε ≥ 1/7 ⇒ 2-step centroid-variance bound gives ≥ (2p / (7 (p+1)²)) sin²(π/M)!
    push Not at heps
    have hcv := kStep_3d_centroid_dft_bound_b19 hcop2p hcopc (k := 2) (by norm_num) ξ η f
      (Smin := (Real.sin (Real.pi / (M : ℝ))) ^ 2)
      (fun r hr1 hrM => two_step_dyadic_sum_ge_sin_sq_b19 (by omega) hr1 hrM)
    have hdiv_ge : (1 / 7 : ℝ) * l2SqNorm f ≤ l2SqNorm f - ‖dft_b19 f rStar‖ ^ 2 / (M : ℝ) := by
      have h1 : (M : ℝ) * ((1 / 7 : ℝ) * l2SqNorm f) ≤
          (M : ℝ) * (l2SqNorm f - ‖dft_b19 f rStar‖ ^ 2 / (M : ℝ)) := by
        have hrew : (M : ℝ) * (l2SqNorm f - ‖dft_b19 f rStar‖ ^ 2 / (M : ℝ)) =
            (M : ℝ) * l2SqNorm f - ‖dft_b19 f rStar‖ ^ 2 := by field_simp [ne_of_gt hMpos]
        linarith
      exact le_of_mul_le_mul_left h1 hMpos
    have hc_nn :
        0 ≤ (4 * (p : ℝ) ^ (2 - 1) / ((2 : ℝ) * ((p : ℝ) + 1) ^ 2)) *
          (Real.sin (Real.pi / (M : ℝ))) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hdiv_ge hc_nn
    have hrew :
        ((4 * (p : ℝ) ^ (2 - 1) / ((2 : ℝ) * ((p : ℝ) + 1) ^ 2)) *
            (Real.sin (Real.pi / (M : ℝ))) ^ 2) * ((1 / 7 : ℝ) * l2SqNorm f) =
          (2 * (p : ℝ) / (7 * ((p : ℝ) + 1) ^ 2)) * (Real.sin (Real.pi / (M : ℝ))) ^ 2 *
            l2SqNorm f := by
      have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
      simp only [Nat.reduceSub, pow_one]
      field_simp [hp1]; ring
    linarith [hcv, hmul, hrew]

private theorem kStep_3d_xi_ne_zero_double_exp_b19 {p M L' : ℕ} [NeZero M] [NeZero L']
    (hp : 2 ≤ p) (hM : 3 ≤ M) (hModd : M % 2 = 1) (hcop : Nat.Coprime M (2 * p * (p - 1)))
    {c : ℤ} (hcopc : Nat.Coprime c.natAbs M) {k : ℕ} (hkM : M < 2 ^ (k - 1))
    {ξ : ZMod M} (hξ : ξ ≠ 0) (η : ZMod L') (f : ZMod M → ℂ) :
    l2SqNorm (kStepTransferOp p M c (fun t : Fin k => threeDimPhase M L' ξ η t) f) ≤
      (1 - (23 * (p : ℝ) ^ (k - 1)) / (28 * (k : ℝ) * ((p : ℝ) + 1) ^ k)) * l2SqNorm f := by
  have hk3 : 3 ≤ k := by
    by_contra hlt
    push Not at hlt
    have hk_sub : k - 1 ≤ 1 := by omega
    have hpow : 2 ^ (k - 1) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hk_sub
    omega
  have hcop2p : Nat.Coprime M (2 * p) := (Nat.coprime_mul_iff_right.1 hcop).1
  have hcopp : Nat.Coprime p M := (Nat.coprime_mul_iff_right.1 hcop2p).2.symm
  have hup : IsUnit (p : ZMod M) := isUnit_natCast_of_coprime_b19 hcopp
  have huc : IsUnit (c : ZMod M) := isUnit_intCast_of_coprime_b19 hcopc
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (NeZero.pos M)
  set rStar : ZMod M := (p : ZMod M) * (c : ZMod M)⁻¹ * ξ
  have hrStar : rStar ≠ 0 := by
    intro h0
    have hp_mul : (p : ZMod M)⁻¹ * (p : ZMod M) = 1 := ZMod.inv_mul_of_unit _ hup
    have hc_mul : (c : ZMod M) * (c : ZMod M)⁻¹ = 1 := ZMod.mul_inv_of_unit _ huc
    have h1 : ((c : ZMod M) * (p : ZMod M)⁻¹) * rStar = ξ := by
      dsimp only [rStar]
      calc
        ((c : ZMod M) * (p : ZMod M)⁻¹) * ((p : ZMod M) * (c : ZMod M)⁻¹ * ξ) =
            ((c : ZMod M) * (c : ZMod M)⁻¹) * ((p : ZMod M)⁻¹ * (p : ZMod M)) * ξ := by ring
        _ = ξ := by rw [hc_mul, hp_mul, one_mul, one_mul]
    rw [h0, mul_zero] at h1
    exact hξ h1.symm
  by_cases heps : (M : ℝ) * l2SqNorm f - ‖dft_b19 f rStar‖ ^ 2 ≤ (1 / 7 : ℝ) * ((M : ℝ) * l2SqNorm f)
  · -- Case 1: ε ≤ 1/7 ⇒ 1-step contraction T_{φ₀} gives 2p / (7 (p+1)²) ≥ 23 p^{k-1} / (28 k (p+1)^k)!
    have hstep1 := kStepTransferOp_le_first_step_b19 hcop2p c (k := k) (by omega)
      (fun t : Fin k => threeDimPhase M L' ξ η t)
      (fun t => norm_threeDimPhase_b19 ξ η t) f
    have hdef1 := one_step_energy_defect_b19 hcop2p c (norm_threeDimPhase_b19 ξ η 0) f
    have horth := l2SqNorm_one_step_orth_single_mode_b19 hcop c
      (norm_threeDimPhase_b19 ξ η 0) hrStar f heps
    have hcoeff_nn : 0 ≤ (p : ℝ) / ((p : ℝ) + 1) ^ 2 := by positivity
    have hmul : ((p : ℝ) / ((p : ℝ) + 1) ^ 2) * ((2 / 7 : ℝ) * l2SqNorm f) ≤
        ((p : ℝ) / ((p : ℝ) + 1) ^ 2) *
          l2SqNorm (fun n => doublingOp f n -
            threeDimPhase M L' ξ η 0 * oddBranchOp p M c f n) :=
      mul_le_mul_of_nonneg_left horth hcoeff_nn
    -- Compare 23 p^{k-1} / (28 k (p+1)^k) ≤ 2 p / (7 (p+1)^2) for k ≥ 3, p ≥ 2!
    have hgap_le :
        (23 * (p : ℝ) ^ (k - 1)) / (28 * (k : ℝ) * ((p : ℝ) + 1) ^ k) ≤
          2 * (p : ℝ) / (7 * ((p : ℝ) + 1) ^ 2) := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
      have hk_ge3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      have hpow_le : (p : ℝ) ^ (k - 2) ≤ ((p : ℝ) + 1) ^ (k - 2) :=
        pow_le_pow_left₀ (le_of_lt hp_pos) (by linarith) (k - 2)
      have hpk1 : (p : ℝ) ^ (k - 1) = (p : ℝ) * (p : ℝ) ^ (k - 2) := by
        have : k - 1 = (k - 2) + 1 := by omega
        rw [this, pow_succ]; ring
      have hp1k : ((p : ℝ) + 1) ^ k = ((p : ℝ) + 1) ^ 2 * ((p : ℝ) + 1) ^ (k - 2) := by
        have : k = 2 + (k - 2) := by omega
        conv_lhs => rw [this, pow_add]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      rw [hpk1, hp1k]
      have h1 : 23 * (p : ℝ) * (p : ℝ) ^ (k - 2) * (7 * ((p : ℝ) + 1) ^ 2) ≤
          23 * (p : ℝ) * ((p : ℝ) + 1) ^ (k - 2) * (7 * ((p : ℝ) + 1) ^ 2) := by
        have hfac : 0 ≤ 23 * (p : ℝ) * (7 * ((p : ℝ) + 1) ^ 2) := by positivity
        have hmul2 := mul_le_mul_of_nonneg_right hpow_le hfac
        linarith
      have h2 : 23 * (p : ℝ) * ((p : ℝ) + 1) ^ (k - 2) * (7 * ((p : ℝ) + 1) ^ 2) ≤
          2 * (p : ℝ) * (28 * (k : ℝ) * (((p : ℝ) + 1) ^ 2 * ((p : ℝ) + 1) ^ (k - 2))) := by
        have hfac : 0 ≤ (p : ℝ) * ((p : ℝ) + 1) ^ 2 * ((p : ℝ) + 1) ^ (k - 2) := by positivity
        have hconst : (161 : ℝ) ≤ 56 * (k : ℝ) := by linarith
        have hmul2 := mul_le_mul_of_nonneg_right hconst hfac
        linarith
      linarith
    have hmul_f :
        ((23 * (p : ℝ) ^ (k - 1)) / (28 * (k : ℝ) * ((p : ℝ) + 1) ^ k)) * l2SqNorm f ≤
          (2 * (p : ℝ) / (7 * ((p : ℝ) + 1) ^ 2)) * l2SqNorm f :=
      mul_le_mul_of_nonneg_right hgap_le (l2SqNorm_nonneg_b19 f)
    have hrew : ((p : ℝ) / ((p : ℝ) + 1) ^ 2) * ((2 / 7 : ℝ) * l2SqNorm f) =
        (2 * (p : ℝ) / (7 * ((p : ℝ) + 1) ^ 2)) * l2SqNorm f := by
      have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hp1]
    dsimp only at hstep1
    linarith [hstep1, hdef1, hmul, hmul_f, hrew]
  · -- Case 2: ε ≥ 1/7 ⇒ k-step centroid-variance + S_k ≥ 23/16 gives 23 p^{k-1} / (28 k (p+1)^k)!
    push Not at heps
    have hcv := kStep_3d_centroid_dft_bound_b19 hcop2p hcopc (k := k) (by omega) ξ η f
      (Smin := (23 / 16 : ℝ))
      (fun r hr1 hrM => dyadic_sin_sq_sum_ge_23_16_b19 hM hModd hkM hr1 hrM)
    have hdiv_ge : (1 / 7 : ℝ) * l2SqNorm f ≤ l2SqNorm f - ‖dft_b19 f rStar‖ ^ 2 / (M : ℝ) := by
      have h1 : (M : ℝ) * ((1 / 7 : ℝ) * l2SqNorm f) ≤
          (M : ℝ) * (l2SqNorm f - ‖dft_b19 f rStar‖ ^ 2 / (M : ℝ)) := by
        have hrew : (M : ℝ) * (l2SqNorm f - ‖dft_b19 f rStar‖ ^ 2 / (M : ℝ)) =
            (M : ℝ) * l2SqNorm f - ‖dft_b19 f rStar‖ ^ 2 := by field_simp [ne_of_gt hMpos]
        linarith
      exact le_of_mul_le_mul_left h1 hMpos
    have hc_nn :
        0 ≤ (4 * (p : ℝ) ^ (k - 1) / ((k : ℝ) * ((p : ℝ) + 1) ^ k)) * (23 / 16 : ℝ) := by
      positivity
    have hmul := mul_le_mul_of_nonneg_left hdiv_ge hc_nn
    have hrew :
        ((4 * (p : ℝ) ^ (k - 1) / ((k : ℝ) * ((p : ℝ) + 1) ^ k)) * (23 / 16 : ℝ)) *
            ((1 / 7 : ℝ) * l2SqNorm f) =
          ((23 * (p : ℝ) ^ (k - 1)) / (28 * (k : ℝ) * ((p : ℝ) + 1) ^ k)) * l2SqNorm f := by ring
    linarith [hcv, hmul, hrew]

private theorem orth_const_phase_max_bound_b19 {p M L' : ℕ} [NeZero M] [NeZero L']
    (hcop : Nat.Coprime M (2 * p)) (c : ℤ) (hL' : 2 ≤ L') {η : ZMod L'} (hη : η ≠ 0)
    {k : ℕ} {ρV : ℝ} (hρV_nn : 0 ≤ ρV)
    (hV : ∀ g : ZMod M → ℂ, IsZeroMean g →
      l2SqNorm (kStepTransferOp p M c (fun t : Fin k => threeDimPhase M L' 0 η t) g) ≤
        ρV * l2SqNorm g)
    (f : ZMod M → ℂ) :
    l2SqNorm (kStepTransferOp p M c (fun t : Fin k => threeDimPhase M L' 0 η t) f) ≤
      max ((1 - (4 * (p : ℝ) / ((p : ℝ) + 1) ^ 2) * (Real.sin (Real.pi / (L' : ℝ))) ^ 2) ^ k) ρV *
        l2SqNorm f := by
  set ψ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((η.val : ℂ) / (L' : ℂ)))
  have hphase_const : (fun t : Fin k => threeDimPhase M L' 0 η t) = fun _ : Fin k => ψ := by
    funext t
    simp [threeDimPhase, ψ]
  rw [hphase_const]
  -- Orthogonal decomposition f = α + g with g ∈ V_⊥
  set α : ℂ := (∑ n : ZMod M, f n) / (M : ℂ)
  let g : ZMod M → ℂ := fun n => f n - α
  have hg_zm : IsZeroMean g := by
    unfold IsZeroMean
    dsimp only [g, α]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card M, nsmul_eq_mul]
    have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
    field_simp [hMne]; ring
  have hf_eq : f = fun n => α + g n := by funext n; dsimp only [g]; ring
  have hf_sq : l2SqNorm f = (M : ℝ) * ‖α‖ ^ 2 + l2SqNorm g := by
    conv_lhs => rw [hf_eq]
    exact l2SqNorm_const_add_zeroMean_b19 α hg_zm
  have hTk_split :
      kStepTransferOp p M c (fun _ : Fin k => ψ) f =
        fun n => ((((p : ℂ) + ψ) / ((p : ℂ) + 1)) ^ k * α) +
          kStepTransferOp p M c (fun _ : Fin k => ψ) g n := by
    conv_lhs => rw [hf_eq]
    rw [kStepTransferOp_add_b19, kStepTransferOp_const_phase_const_vec_b19]
  have hTk_zm : IsZeroMean (kStepTransferOp p M c (fun _ : Fin k => ψ) g) :=
    kStepTransferOp_zeroMean_b19 hcop c _ hg_zm
  have hTk_sq :
      l2SqNorm (kStepTransferOp p M c (fun _ : Fin k => ψ) f) =
        (‖((p : ℂ) + ψ) / ((p : ℂ) + 1)‖ ^ 2) ^ k * ((M : ℝ) * ‖α‖ ^ 2) +
          l2SqNorm (kStepTransferOp p M c (fun _ : Fin k => ψ) g) := by
    rw [hTk_split, l2SqNorm_const_add_zeroMean_b19 _ hTk_zm, norm_mul, norm_pow, mul_pow,
      ← pow_mul, mul_comm k 2, pow_mul]
    ring
  have hconst_le :
      (‖((p : ℂ) + ψ) / ((p : ℂ) + 1)‖ ^ 2) ^ k ≤
        (1 - (4 * (p : ℝ) / ((p : ℝ) + 1) ^ 2) * (Real.sin (Real.pi / (L' : ℝ))) ^ 2) ^ k :=
    pow_le_pow_left₀ (sq_nonneg _) (const_eigenvalue_sq_le_b19 hL' hη) k
  have hV_g := hV g hg_zm
  rw [hphase_const] at hV_g
  set R : ℝ :=
    max ((1 - (4 * (p : ℝ) / ((p : ℝ) + 1) ^ 2) * (Real.sin (Real.pi / (L' : ℝ))) ^ 2) ^ k) ρV
  have hR1 : (‖((p : ℂ) + ψ) / ((p : ℂ) + 1)‖ ^ 2) ^ k ≤ R :=
    le_trans hconst_le (le_max_left _ _)
  have hR2 : ρV ≤ R := le_max_right _ _
  have hterm1 : (‖((p : ℂ) + ψ) / ((p : ℂ) + 1)‖ ^ 2) ^ k * ((M : ℝ) * ‖α‖ ^ 2) ≤
      R * ((M : ℝ) * ‖α‖ ^ 2) :=
    mul_le_mul_of_nonneg_right hR1 (by positivity)
  have hterm2 : l2SqNorm (kStepTransferOp p M c (fun _ : Fin k => ψ) g) ≤ R * l2SqNorm g :=
    le_trans hV_g (mul_le_mul_of_nonneg_right hR2 (l2SqNorm_nonneg_b19 g))
  have _ := hρV_nn
  rw [hTk_sq, hf_sq]
  linarith

private theorem one_sub_four_p_sin_sq_pos_b19 {p L' : ℕ} (hp : 2 ≤ p) :
    0 < 1 - (4 * (p : ℝ) / ((p : ℝ) + 1) ^ 2) * (Real.sin (Real.pi / (L' : ℝ))) ^ 2 := by
  have hp_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hfrac : 4 * (p : ℝ) / ((p : ℝ) + 1) ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  have hsin_le1 : (Real.sin (Real.pi / (L' : ℝ))) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have hsin_nn : 0 ≤ (Real.sin (Real.pi / (L' : ℝ))) ^ 2 := sq_nonneg _
  have hfrac_nn : 0 ≤ 4 * (p : ℝ) / ((p : ℝ) + 1) ^ 2 := by positivity
  nlinarith

private theorem two_step_max_le_harmonic_mean_b19 {p M L' : ℕ} [NeZero M] [NeZero L']
    (hp : 2 ≤ p) (hM : 3 ≤ M) (hL' : 2 ≤ L') :
    max (1 - (4 * (p : ℝ) / ((p : ℝ) + 1) ^ 2) * (Real.sin (Real.pi / (L' : ℝ))) ^ 2)
        (Real.sqrt (1 - (2 * (p : ℝ) / ((p : ℝ) + 1) ^ 2) * (Real.sin (Real.pi / (M : ℝ))) ^ 2)) ≤
      Real.sqrt (1 - (2 * (p : ℝ) / ((p : ℝ) + 1) ^ 2) *
        (4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2 * (Real.sin (Real.pi / (L' : ℝ))) ^ 2 /
          ((Real.sin (Real.pi / (M : ℝ))) ^ 2 + 4 * (Real.sin (Real.pi / (L' : ℝ))) ^ 2))) := by
  set sM : ℝ := (Real.sin (Real.pi / (M : ℝ))) ^ 2
  set sL : ℝ := (Real.sin (Real.pi / (L' : ℝ))) ^ 2
  set c : ℝ := 4 * (p : ℝ) / ((p : ℝ) + 1) ^ 2
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (NeZero.pos M)
  have hLpos : (0 : ℝ) < (L' : ℝ) := Nat.cast_pos.2 (NeZero.pos L')
  have hsM_pos : 0 < sM := by
    dsimp only [sM]
    have hsin : 0 < Real.sin (Real.pi / (M : ℝ)) := by
      apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
      have hM1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
      rw [div_lt_iff₀ hMpos]; nlinarith [Real.pi_pos]
    positivity
  have hsL_pos : 0 < sL := by
    dsimp only [sL]
    have hsin : 0 < Real.sin (Real.pi / (L' : ℝ)) := by
      apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
      have hL1 : (1 : ℝ) < (L' : ℝ) := by exact_mod_cast (by omega : 1 < L')
      rw [div_lt_iff₀ hLpos]; nlinarith [Real.pi_pos]
    positivity
  have hsM_le1 : sM ≤ 1 := Real.sin_sq_le_one _
  have hsL_le1 : sL ≤ 1 := Real.sin_sq_le_one _
  have hden_pos : 0 < sM + 4 * sL := by linarith
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hc_le1 : c ≤ 1 := by
    dsimp only [c]
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg ((p : ℝ) - 1)]
  have h1_csL_nn : 0 ≤ 1 - c * sL := by
    have := one_sub_four_p_sin_sq_pos_b19 (L' := L') hp
    dsimp only [c, sL]; linarith
  apply max_le
  · -- Branch 1: (1 - c sL)² ≤ 1 - (c/2) · 4 sM sL / (sM + 4 sL) because c (sM + 4 sL) ≤ 5 < 8!
    have hsq : (1 - c * sL) ^ 2 ≤
        1 - (2 * (p : ℝ) / ((p : ℝ) + 1) ^ 2) * (4 * sM * sL / (sM + 4 * sL)) := by
      have hhalf : 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 2 = c / 2 := by dsimp only [c]; ring
      rw [hhalf]
      have h8 : c * (sM + 4 * sL) ≤ 8 := by nlinarith
      have hmain : (c / 2) * (4 * sM * sL / (sM + 4 * sL)) ≤ 2 * c * sL - (c * sL) ^ 2 := by
        have hrew : (c / 2) * (4 * sM * sL / (sM + 4 * sL)) = (2 * c * sL * sM) / (sM + 4 * sL) := by
          ring
        rw [hrew, div_le_iff₀ hden_pos]
        have hdiff : (2 * c * sL - (c * sL) ^ 2) * (sM + 4 * sL) - 2 * c * sL * sM =
            c * sL ^ 2 * (8 - c * (sM + 4 * sL)) := by ring
        have hnn : 0 ≤ c * sL ^ 2 * (8 - c * (sM + 4 * sL)) :=
          mul_nonneg (mul_nonneg (le_of_lt hc_pos) (sq_nonneg sL)) (by linarith)
        linarith
      nlinarith
    calc
      1 - c * sL = Real.sqrt ((1 - c * sL) ^ 2) := (Real.sqrt_sq h1_csL_nn).symm
      _ ≤ Real.sqrt (1 - (2 * (p : ℝ) / ((p : ℝ) + 1) ^ 2) * (4 * sM * sL / (sM + 4 * sL))) :=
        Real.sqrt_le_sqrt hsq
  · -- Branch 2: 4 sM sL / (sM + 4 sL) ≤ sM trivially since 4 sL ≤ sM + 4 sL!
    apply Real.sqrt_le_sqrt
    have hhm : 4 * sM * sL / (sM + 4 * sL) ≤ sM := by
      rw [div_le_iff₀ hden_pos]
      nlinarith
    have hcoeff_nn : 0 ≤ 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 2 := by positivity
    nlinarith

private theorem gap_23_4k_lt_one_b19 {p k : ℕ} (hp : 2 ≤ p) (hk : 3 ≤ k) :
    (23 * (p : ℝ) ^ (k - 1)) / (4 * (k : ℝ) * ((p : ℝ) + 1) ^ k) < 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hk_ge3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpow : (p : ℝ) ^ (k - 1) ≤ ((p : ℝ) + 1) ^ (k - 1) :=
    pow_le_pow_left₀ (le_of_lt hp_pos) (by linarith) (k - 1)
  have hp1k : ((p : ℝ) + 1) ^ k = ((p : ℝ) + 1) * ((p : ℝ) + 1) ^ (k - 1) := by
    have hk1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk1, pow_succ, mul_comm]
  rw [div_lt_one (by positivity), hp1k]
  have h1 : 23 * (p : ℝ) ^ (k - 1) ≤ 23 * ((p : ℝ) + 1) ^ (k - 1) := by linarith
  have h2 : (23 : ℝ) < 4 * (k : ℝ) * ((p : ℝ) + 1) := by nlinarith
  have hpos_pow : 0 < ((p : ℝ) + 1) ^ (k - 1) := by positivity
  have h3 := mul_lt_mul_of_pos_right h2 hpos_pow
  linarith

/-! ## §1. Exact Pairwise-Norm Identity & Unified `6`-Term Sharp `2`-Step Poincaré (`[KC3]`++) -/

/--
**§1 (`[KC3]`++): Exact `m`-Term Convex Pairwise-Norm Identity & Unified `6`-Term Sharp `2`-Step
Poincaré Spectral Gap Theorem.**

1. **Exact `m`-Term Pairwise-Norm Identity**:
   `(∑ w_i) (∑ w_i ‖v_i‖₂²) - ‖∑ w_i v_i‖₂² = (1/2) ∑_{i, j} w_i w_j ‖v_i - v_j‖₂²`.
2. **Sharp `2`-Step `1D_n` (`V_⊥`) Contraction** (even at locked `q ∣ p - 1`, `1.625×` sharper at
   `p = 3` than `2p / (p² + 4p + 5)`):
   `‖T₁² f‖₂ ≤ √(1 - (2 p / (p + 1)²) sin²(π / M)) ‖f‖₂`.
3. **Sharp `2`-Step `2D_{z ≠ 0}` & `3D_{ξ ≠ 0}` `L'`-Independent Contraction** (`gcd(M, 2p(p-1))=1`,
   `2.09×` sharper at `p = 3`):
   `‖T_{φ₁} T_{φ₀} f‖₂ ≤ √(1 - (2 p / (7 (p + 1)²)) sin²(π / M)) ‖f‖₂`.
4. **Sharp Locked-Proof `2`-Step `3D_{ξ = 0, η ≠ 0}` Zero-Loss Max-Bound & Harmonic-Mean Bound**
   (even at locked `q ∣ p - 1`, up to `77.5×` sharper):
   `‖T_{φ}² f‖₂ ≤ max (1 - (4p/(p+1)²) s_L) (√(1 - (2p/(p+1)²) s_M)) ‖f‖₂`
   `≤ √(1 - (2p/(p+1)²) · 4 s_M s_L / (s_M + 4 s_L)) ‖f‖₂`.
-/
theorem universal_exact_pairwise_norm_identity_and_six_term_sharp_two_step_poincare
    {p M L' : ℕ} [NeZero M] [NeZero L']
    (hp : 2 ≤ p) (hM : 3 ≤ M) (hcop : Nat.Coprime M (2 * p))
    {c : ℤ} (hcopc : Nat.Coprime c.natAbs M) :
    -- (1) Exact m-term convex pairwise-norm identity on L²(ZMod M)
    (∀ {ι : Type*} [Fintype ι] (w : ι → ℝ) (v : ι → (ZMod M → ℂ)),
      (∑ i, w i) * (∑ i, w i * l2SqNorm (v i)) -
          l2SqNorm (fun n => ∑ i, (w i : ℂ) * v i n) =
        (1 / 2 : ℝ) * ∑ i, ∑ j, w i * w j * l2SqNorm (fun n => v i n - v j n)) ∧
    -- (2) Sharp 2-step 1D_n (V_⊥) contraction (holds EVEN at locked q ∣ p - 1!)
    (∀ f : ZMod M → ℂ, IsZeroMean f →
      l2Norm (kStepTransferOp p M c (fun _ : Fin 2 => (1 : ℂ)) f) ≤
        Real.sqrt (1 - (2 * (p : ℝ) / ((p : ℝ) + 1) ^ 2) *
          (Real.sin (Real.pi / (M : ℝ))) ^ 2) * l2Norm f) ∧
    -- (3) Sharp 2-step 2D_{z≠0} & 3D_{ξ≠0} L'-independent contraction (gcd(M, 2p(p-1)) = 1)
    (Nat.Coprime M (2 * p * (p - 1)) →
      ∀ (ξ : ZMod M), ξ ≠ 0 → ∀ (η : ZMod L') (f : ZMod M → ℂ),
        l2Norm (kStepTransferOp p M c (fun t : Fin 2 => threeDimPhase M L' ξ η t) f) ≤
          Real.sqrt (1 - (2 * (p : ℝ) / (7 * ((p : ℝ) + 1) ^ 2)) *
            (Real.sin (Real.pi / (M : ℝ))) ^ 2) * l2Norm f) ∧
    -- (4) Sharp locked-proof 2-step 3D_{ξ=0, η≠0} zero-loss max-bound AND harmonic-mean bound!
    (2 ≤ L' →
      ∀ (η : ZMod L'), η ≠ 0 → ∀ (f : ZMod M → ℂ),
        l2Norm (kStepTransferOp p M c (fun t : Fin 2 => threeDimPhase M L' 0 η t) f) ≤
          max (1 - (4 * (p : ℝ) / ((p : ℝ) + 1) ^ 2) * (Real.sin (Real.pi / (L' : ℝ))) ^ 2)
            (Real.sqrt (1 - (2 * (p : ℝ) / ((p : ℝ) + 1) ^ 2) *
              (Real.sin (Real.pi / (M : ℝ))) ^ 2)) * l2Norm f ∧
        max (1 - (4 * (p : ℝ) / ((p : ℝ) + 1) ^ 2) * (Real.sin (Real.pi / (L' : ℝ))) ^ 2)
            (Real.sqrt (1 - (2 * (p : ℝ) / ((p : ℝ) + 1) ^ 2) *
              (Real.sin (Real.pi / (M : ℝ))) ^ 2)) * l2Norm f ≤
          Real.sqrt (1 - (2 * (p : ℝ) / ((p : ℝ) + 1) ^ 2) *
            (4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2 * (Real.sin (Real.pi / (L' : ℝ))) ^ 2 /
              ((Real.sin (Real.pi / (M : ℝ))) ^ 2 +
                4 * (Real.sin (Real.pi / (L' : ℝ))) ^ 2))) * l2Norm f) := by
  have h1d_nn :
      0 ≤ 1 - (2 * (p : ℝ) / ((p : ℝ) + 1) ^ 2) * (Real.sin (Real.pi / (M : ℝ))) ^ 2 := by
    have h4 := one_sub_four_p_sin_sq_pos_b19 (L' := M) hp
    have hnn : 0 ≤ (2 * (p : ℝ) / ((p : ℝ) + 1) ^ 2) * (Real.sin (Real.pi / (M : ℝ))) ^ 2 := by
      positivity
    have h2 : (4 * (p : ℝ) / ((p : ℝ) + 1) ^ 2) * (Real.sin (Real.pi / (M : ℝ))) ^ 2 =
        2 * ((2 * (p : ℝ) / ((p : ℝ) + 1) ^ 2) * (Real.sin (Real.pi / (M : ℝ))) ^ 2) := by ring
    linarith
  have h2d_nn :
      0 ≤ 1 - (2 * (p : ℝ) / (7 * ((p : ℝ) + 1) ^ 2)) * (Real.sin (Real.pi / (M : ℝ))) ^ 2 := by
    have hnn : 0 ≤ (2 * (p : ℝ) / ((p : ℝ) + 1) ^ 2) * (Real.sin (Real.pi / (M : ℝ))) ^ 2 := by
      positivity
    have h7 : (2 * (p : ℝ) / (7 * ((p : ℝ) + 1) ^ 2)) * (Real.sin (Real.pi / (M : ℝ))) ^ 2 =
        ((2 * (p : ℝ) / ((p : ℝ) + 1) ^ 2) * (Real.sin (Real.pi / (M : ℝ))) ^ 2) / 7 := by
      have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hp1]
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ι _ w v
    exact pairwise_norm_identity_l2_b19 w v
  · intro f hf
    exact l2Norm_le_sqrt_of_sq_b19 h1d_nn
      (two_step_1d_contraction_b19 hM hcop hcopc hf norm_one)
  · intro hcop3 ξ hξ η f
    exact l2Norm_le_sqrt_of_sq_b19 h2d_nn
      (two_step_3d_xi_ne_zero_b19 hM hcop3 hcopc hξ η f)
  · intro hL' η hη f
    have hsq := orth_const_phase_max_bound_b19 hcop c hL' hη (k := 2) h1d_nn
      (fun g hg => by
        have hconst : (fun t : Fin 2 => threeDimPhase M L' 0 η t) =
            fun _ : Fin 2 => Complex.exp (2 * Real.pi * Complex.I * ((η.val : ℂ) / (L' : ℂ))) := by
          funext t; simp [threeDimPhase]
        rw [hconst]
        have hψ : ‖Complex.exp (2 * Real.pi * Complex.I * ((η.val : ℂ) / (L' : ℂ)))‖ = 1 := by
          simpa [threeDimPhase] using norm_threeDimPhase_b19 (0 : ZMod M) η 0
        exact two_step_1d_contraction_b19 hM hcop hcopc hg hψ) f
    set a : ℝ := 1 - (4 * (p : ℝ) / ((p : ℝ) + 1) ^ 2) * (Real.sin (Real.pi / (L' : ℝ))) ^ 2
    set b : ℝ := 1 - (2 * (p : ℝ) / ((p : ℝ) + 1) ^ 2) * (Real.sin (Real.pi / (M : ℝ))) ^ 2
    have ha_nn : 0 ≤ a := le_of_lt (one_sub_four_p_sin_sq_pos_b19 (L' := L') hp)
    have hmax_sq : max (a ^ 2) b = (max a (Real.sqrt b)) ^ 2 := by
      rcases le_total a (Real.sqrt b) with hle | hle
      · rw [max_eq_right hle, Real.sq_sqrt h1d_nn]
        have ha2 : a ^ 2 ≤ b := by
          have : a ^ 2 ≤ (Real.sqrt b) ^ 2 := by nlinarith
          rwa [Real.sq_sqrt h1d_nn] at this
        exact max_eq_right ha2
      · rw [max_eq_left hle]
        have hb2 : b ≤ a ^ 2 := by
          have hnn : 0 ≤ Real.sqrt b := Real.sqrt_nonneg b
          have : (Real.sqrt b) ^ 2 ≤ a ^ 2 := by nlinarith
          rwa [Real.sq_sqrt h1d_nn] at this
        exact max_eq_left hb2
    rw [hmax_sq] at hsq
    have hmax_nn : 0 ≤ max a (Real.sqrt b) := le_trans ha_nn (le_max_left _ _)
    refine ⟨l2Norm_le_of_sq_b19 hmax_nn hsq, ?_⟩
    exact mul_le_mul_of_nonneg_right (two_step_max_le_harmonic_mean_b19 hp hM hL')
      (l2Norm_nonneg_b19 f)

/-! ## §2. General `k`-Step Centroid-Variance Theorem & Cubic `23/16 > 11/8` Dyadic Lower Bound (`[KD3A]` + `[KE3]`++) -/

/--
**§2 (`[KD3A]` + `[KE3]`++): General `k`-Step Centroid-Variance Pairwise-Norm Theorem & Exact
Cubic-Polynomial Sum-of-Squares Dyadic Lower Bound (`S_k(M) ≥ 23/16 > 11/8 > 1/2`).**

1. For ALL `k ≥ 1`, ALL `p ≥ 2`, odd `M ≥ 3` (`gcd(M, 2p) = 1`), arbitrary `c : ℤ`, and arbitrary
   unit phases `φ : Fin k → ℂ`:
   `‖f‖₂² - ‖T_{φ_{k-1}} ⋯ T_{φ_0} f‖₂² ≥ (p^{k-1} / (k (p + 1)^k)) ∑_{a < b < k} ‖f - (φ_b φ̄_a) S_{-p⁻¹ (2^b - 2^a) c} f‖₂²`.
2. Exact SOS cubic lower bound `16 u³ - 28 u² + 14 u ≥ 23/16 > 11/8` for ALL `u ≥ 1/2`, proving
   `23/16 ≤ dyadicSinSqSum k M r` (and `11/8 ≤ dyadicSinSqSum k M r`, `1/2 ≤ dyadicSinSqSum k M r`)
   for ALL odd `M ≥ 3`, ALL `k` with `M < 2^{k-1}`, and ALL `1 ≤ r < M`.
-/
theorem universal_general_k_step_centroid_variance_and_cubic_dyadic_lower_bound
    {p M : ℕ} [NeZero M] (hM : 3 ≤ M) (hModd : M % 2 = 1) (hcop : Nat.Coprime M (2 * p))
    (c : ℤ) :
    -- (1) General k-step centroid-variance pairwise-norm energy lower bound
    (∀ {k : ℕ}, 1 ≤ k → ∀ (φ : Fin k → ℂ), (∀ t, ‖φ t‖ = 1) → ∀ (f : ZMod M → ℂ),
      ((p : ℝ) ^ (k - 1) / ((k : ℝ) * ((p : ℝ) + 1) ^ k)) *
          (∑ a : Fin k, ∑ b : Fin k,
            if a < b then
              l2SqNorm (fun n => f n - (φ b * star (φ a)) *
                shiftOp (-((p : ZMod M)⁻¹ *
                  (((2 ^ (b : ℕ) - 2 ^ (a : ℕ) : ℕ) : ZMod M) * (c : ZMod M)))) f n)
            else 0) ≤
        l2SqNorm f - l2SqNorm (kStepTransferOp p M c φ f)) ∧
    -- (2) Pure algebraic SOS cubic lower bound on [1/2, ∞)
    (∀ u : ℝ, (1 / 2 : ℝ) ≤ u →
      (23 / 16 : ℝ) ≤ 16 * u ^ 3 - 28 * u ^ 2 + 14 * u ∧
      (11 / 8 : ℝ) ≤ 16 * u ^ 3 - 28 * u ^ 2 + 14 * u) ∧
    -- (3) Exact 23/16 > 11/8 > 1/2 dyadic sine-squared lower bound for ALL M < 2^(k-1) & 1 ≤ r < M
    (∀ {k : ℕ}, M < 2 ^ (k - 1) → ∀ r : ℕ, 1 ≤ r → r < M →
      (23 / 16 : ℝ) ≤ dyadicSinSqSum k M r ∧
      (11 / 8 : ℝ) ≤ dyadicSinSqSum k M r ∧
      (1 / 2 : ℝ) ≤ dyadicSinSqSum k M r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk φ hφ f
    exact kStep_centroid_variance_energy_bound_b19 hcop c hk hφ f
  · intro u hu
    have h23 := cubic_poly_ge_23_16_b19 hu
    exact ⟨h23, by linarith⟩
  · intro k hkM r hr1 hrM
    have h23 := dyadic_sin_sq_sum_ge_23_16_b19 hM hModd hkM hr1 hrM
    exact ⟨h23, by linarith, by linarith⟩

/-! ## §3. Complete `1D + 2D + 3D` Dyadic Super-Poincaré Trilogy (`[KD3A]` + `[KE3]`++) -/

/--
**§3 (`[KD3A]` + `[KE3]`++): Complete `1D + 2D + 3D` Dyadic Super-Poincaré Trilogy — Breaking the
`O(1 / M²)` Poincaré Barrier & Halving the `2D/3D_{ξ ≠ 0}` Decay Exponent.**

For ALL `p ≥ 2`, odd `M ≥ 3` (`gcd(M, 2p) = 1`), coprime `c`, ALL `k` with `M < 2^{k-1}`, and
ALL `L' ≥ 1`:
1. **`1D_n` (`V_⊥`, holds EVEN at locked `q ∣ p - 1`)**:
   `‖T₁^k f‖₂ ≤ √(1 - 23 p^{k-1} / (4 k (p + 1)^k)) ‖f‖₂ ≤ √(1 - 11 p^{k-1} / (2 k (p + 1)^k)) ‖f‖₂`
   with strict `< 1` contraction factor!
2. **`2D_{z ≠ 0}` & `3D_{ξ ≠ 0}` (`L'`-independent, `gcd(M, 2p(p-1)) = 1`) — Double-Exponent
   Breakthrough**:
   `‖T_{φ_{k-1}} ⋯ T_{φ_0} f‖₂ ≤ √(1 - 23 p^{k-1} / (28 k (p + 1)^k)) ‖f‖₂`
   `≤ √(1 - 11 p^{k-1} / (14 k (p + 1)^k)) ‖f‖₂`
   `≤ √(1 - (p^{k-1} / (7 (p + 1)^k)) min (11 / (2 k)) (2 k (p / (p + 1))^k)) ‖f‖₂`
   with strict `< 1` contraction factor (achieving `1 - Ω(M^{-log₂((p+1)/p)} / log M)`, matching
   `1D`'s exponent!).
3. **`3D_{ξ = 0, η ≠ 0}` (`L' ≥ 2`, `η ≠ 0`, holds EVEN at locked `q ∣ p - 1`) — Zero-Loss
   `e₀ ⊥ V_⊥` Orthogonal Max-Bound**:
   `‖T_φ^k f‖₂ ≤ max ((√(1 - (4p/(p+1)²) sin²(π/L'))) ^ k) (√(1 - 23 p^{k-1} / (4 k (p + 1)^k))) ‖f‖₂`
   `≤ max ((√(1 - (4p/(p+1)²) sin²(π/L'))) ^ k) (√(1 - 11 p^{k-1} / (2 k (p + 1)^k))) ‖f‖₂`
   with strict `< 1` contraction factor!
-/
theorem universal_complete_1d_2d_3d_dyadic_super_poincare_trilogy
    {p M L' k : ℕ} [NeZero M] [NeZero L']
    (hp : 2 ≤ p) (hM : 3 ≤ M) (hModd : M % 2 = 1) (hcop : Nat.Coprime M (2 * p))
    {c : ℤ} (hcopc : Nat.Coprime c.natAbs M) (hkM : M < 2 ^ (k - 1)) :
    -- (1) 1D_n Dyadic Super-Poincaré (23/4 sharper than 11/2; holds EVEN at locked q ∣ p - 1!)
    (Real.sqrt (1 - (23 * (p : ℝ) ^ (k - 1)) / (4 * (k : ℝ) * ((p : ℝ) + 1) ^ k)) ≤
        Real.sqrt (1 - (11 * (p : ℝ) ^ (k - 1)) / (2 * (k : ℝ) * ((p : ℝ) + 1) ^ k)) ∧
      Real.sqrt (1 - (11 * (p : ℝ) ^ (k - 1)) / (2 * (k : ℝ) * ((p : ℝ) + 1) ^ k)) < 1 ∧
      ∀ f : ZMod M → ℂ, IsZeroMean f →
        l2Norm (kStepTransferOp p M c (fun _ : Fin k => (1 : ℂ)) f) ≤
          Real.sqrt (1 - (23 * (p : ℝ) ^ (k - 1)) / (4 * (k : ℝ) * ((p : ℝ) + 1) ^ k)) *
            l2Norm f) ∧
    -- (2) 2D_{z≠0} & 3D_{ξ≠0} DOUBLE-EXPONENT L'-independent Dyadic Super-Poincaré
    (Nat.Coprime M (2 * p * (p - 1)) →
      Real.sqrt (1 - (23 * (p : ℝ) ^ (k - 1)) / (28 * (k : ℝ) * ((p : ℝ) + 1) ^ k)) ≤
          Real.sqrt (1 - (11 * (p : ℝ) ^ (k - 1)) / (14 * (k : ℝ) * ((p : ℝ) + 1) ^ k)) ∧
        Real.sqrt (1 - (11 * (p : ℝ) ^ (k - 1)) / (14 * (k : ℝ) * ((p : ℝ) + 1) ^ k)) ≤
          Real.sqrt (1 - ((p : ℝ) ^ (k - 1) / (7 * ((p : ℝ) + 1) ^ k)) *
            min ((11 : ℝ) / (2 * (k : ℝ)))
              (2 * (k : ℝ) * ((p : ℝ) / ((p : ℝ) + 1)) ^ k)) ∧
        Real.sqrt (1 - ((p : ℝ) ^ (k - 1) / (7 * ((p : ℝ) + 1) ^ k)) *
            min ((11 : ℝ) / (2 * (k : ℝ)))
              (2 * (k : ℝ) * ((p : ℝ) / ((p : ℝ) + 1)) ^ k)) < 1 ∧
        ∀ (ξ : ZMod M), ξ ≠ 0 → ∀ (η : ZMod L') (f : ZMod M → ℂ),
          l2Norm (kStepTransferOp p M c (fun t : Fin k => threeDimPhase M L' ξ η t) f) ≤
            Real.sqrt (1 - (23 * (p : ℝ) ^ (k - 1)) / (28 * (k : ℝ) * ((p : ℝ) + 1) ^ k)) *
              l2Norm f) ∧
    -- (3) 3D_{ξ=0, η≠0} ZERO-LOSS e₀ ⊥ V_⊥ orthogonal max-bound (EVEN at locked q ∣ p - 1!)
    (2 ≤ L' →
      max ((Real.sqrt (1 - (4 * (p : ℝ) / ((p : ℝ) + 1) ^ 2) *
              (Real.sin (Real.pi / (L' : ℝ))) ^ 2)) ^ k)
            (Real.sqrt (1 - (23 * (p : ℝ) ^ (k - 1)) / (4 * (k : ℝ) * ((p : ℝ) + 1) ^ k))) ≤
          max ((Real.sqrt (1 - (4 * (p : ℝ) / ((p : ℝ) + 1) ^ 2) *
                (Real.sin (Real.pi / (L' : ℝ))) ^ 2)) ^ k)
            (Real.sqrt (1 - (11 * (p : ℝ) ^ (k - 1)) / (2 * (k : ℝ) * ((p : ℝ) + 1) ^ k))) ∧
        max ((Real.sqrt (1 - (4 * (p : ℝ) / ((p : ℝ) + 1) ^ 2) *
              (Real.sin (Real.pi / (L' : ℝ))) ^ 2)) ^ k)
            (Real.sqrt (1 - (11 * (p : ℝ) ^ (k - 1)) / (2 * (k : ℝ) * ((p : ℝ) + 1) ^ k))) < 1 ∧
        ∀ (η : ZMod L'), η ≠ 0 → ∀ (f : ZMod M → ℂ),
          l2Norm (kStepTransferOp p M c (fun t : Fin k => threeDimPhase M L' 0 η t) f) ≤
            max ((Real.sqrt (1 - (4 * (p : ℝ) / ((p : ℝ) + 1) ^ 2) *
                  (Real.sin (Real.pi / (L' : ℝ))) ^ 2)) ^ k)
              (Real.sqrt (1 - (23 * (p : ℝ) ^ (k - 1)) / (4 * (k : ℝ) * ((p : ℝ) + 1) ^ k))) *
              l2Norm f) := by
  have hk3 : 3 ≤ k := by
    by_contra hlt
    push Not at hlt
    have hk_sub : k - 1 ≤ 1 := by omega
    have hpow : 2 ^ (k - 1) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hk_sub
    omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hbase_pos : 0 < (p : ℝ) ^ (k - 1) / ((k : ℝ) * ((p : ℝ) + 1) ^ k) := by positivity
  have h1d_pos : 0 < 1 - (23 * (p : ℝ) ^ (k - 1)) / (4 * (k : ℝ) * ((p : ℝ) + 1) ^ k) := by
    linarith [gap_23_4k_lt_one_b19 hp hk3]
  have h2d_pos : 0 < 1 - (23 * (p : ℝ) ^ (k - 1)) / (28 * (k : ℝ) * ((p : ℝ) + 1) ^ k) := by
    have hlt := gap_23_4k_lt_one_b19 hp hk3
    have hnn : 0 ≤ (23 * (p : ℝ) ^ (k - 1)) / (4 * (k : ℝ) * ((p : ℝ) + 1) ^ k) := by positivity
    have hdiv : (23 * (p : ℝ) ^ (k - 1)) / (28 * (k : ℝ) * ((p : ℝ) + 1) ^ k) =
        ((23 * (p : ℝ) ^ (k - 1)) / (4 * (k : ℝ) * ((p : ℝ) + 1) ^ k)) / 7 := by ring
    linarith
  have h1d_cmp :
      Real.sqrt (1 - (23 * (p : ℝ) ^ (k - 1)) / (4 * (k : ℝ) * ((p : ℝ) + 1) ^ k)) ≤
        Real.sqrt (1 - (11 * (p : ℝ) ^ (k - 1)) / (2 * (k : ℝ) * ((p : ℝ) + 1) ^ k)) := by
    apply Real.sqrt_le_sqrt
    have hdiff :
        (23 * (p : ℝ) ^ (k - 1)) / (4 * (k : ℝ) * ((p : ℝ) + 1) ^ k) -
          (11 * (p : ℝ) ^ (k - 1)) / (2 * (k : ℝ) * ((p : ℝ) + 1) ^ k) =
            (1 / 4 : ℝ) * ((p : ℝ) ^ (k - 1) / ((k : ℝ) * ((p : ℝ) + 1) ^ k)) := by ring
    linarith
  have h1d_lt1 :
      Real.sqrt (1 - (11 * (p : ℝ) ^ (k - 1)) / (2 * (k : ℝ) * ((p : ℝ) + 1) ^ k)) < 1 := by
    have hgap_pos : 0 < (11 * (p : ℝ) ^ (k - 1)) / (2 * (k : ℝ) * ((p : ℝ) + 1) ^ k) := by
      positivity
    have hdiff :
        (23 * (p : ℝ) ^ (k - 1)) / (4 * (k : ℝ) * ((p : ℝ) + 1) ^ k) -
          (11 * (p : ℝ) ^ (k - 1)) / (2 * (k : ℝ) * ((p : ℝ) + 1) ^ k) =
            (1 / 4 : ℝ) * ((p : ℝ) ^ (k - 1) / ((k : ℝ) * ((p : ℝ) + 1) ^ k)) := by ring
    calc
      Real.sqrt (1 - (11 * (p : ℝ) ^ (k - 1)) / (2 * (k : ℝ) * ((p : ℝ) + 1) ^ k)) <
          Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith [h1d_pos, hdiff, hbase_pos]) (by linarith)
      _ = 1 := Real.sqrt_one
  refine ⟨⟨h1d_cmp, h1d_lt1, ?_⟩, ?_, ?_⟩
  · intro f hf
    exact l2Norm_le_sqrt_of_sq_b19 (le_of_lt h1d_pos)
      (kStep_1d_const_phase_contraction_b19 hM hModd hcop hcopc hkM hf norm_one)
  · intro hcop3
    have h2d_cmp1 :
        Real.sqrt (1 - (23 * (p : ℝ) ^ (k - 1)) / (28 * (k : ℝ) * ((p : ℝ) + 1) ^ k)) ≤
          Real.sqrt (1 - (11 * (p : ℝ) ^ (k - 1)) / (14 * (k : ℝ) * ((p : ℝ) + 1) ^ k)) := by
      apply Real.sqrt_le_sqrt
      have hdiff :
          (23 * (p : ℝ) ^ (k - 1)) / (28 * (k : ℝ) * ((p : ℝ) + 1) ^ k) -
            (11 * (p : ℝ) ^ (k - 1)) / (14 * (k : ℝ) * ((p : ℝ) + 1) ^ k) =
              (1 / 28 : ℝ) * ((p : ℝ) ^ (k - 1) / ((k : ℝ) * ((p : ℝ) + 1) ^ k)) := by ring
      linarith
    have h2d_cmp2 :
        Real.sqrt (1 - (11 * (p : ℝ) ^ (k - 1)) / (14 * (k : ℝ) * ((p : ℝ) + 1) ^ k)) ≤
          Real.sqrt (1 - ((p : ℝ) ^ (k - 1) / (7 * ((p : ℝ) + 1) ^ k)) *
            min ((11 : ℝ) / (2 * (k : ℝ)))
              (2 * (k : ℝ) * ((p : ℝ) / ((p : ℝ) + 1)) ^ k)) := by
      apply Real.sqrt_le_sqrt
      have hmin :
          ((p : ℝ) ^ (k - 1) / (7 * ((p : ℝ) + 1) ^ k)) *
              min ((11 : ℝ) / (2 * (k : ℝ)))
                (2 * (k : ℝ) * ((p : ℝ) / ((p : ℝ) + 1)) ^ k) ≤
            ((p : ℝ) ^ (k - 1) / (7 * ((p : ℝ) + 1) ^ k)) * ((11 : ℝ) / (2 * (k : ℝ))) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      have hrew :
          ((p : ℝ) ^ (k - 1) / (7 * ((p : ℝ) + 1) ^ k)) * ((11 : ℝ) / (2 * (k : ℝ))) =
            (11 * (p : ℝ) ^ (k - 1)) / (14 * (k : ℝ) * ((p : ℝ) + 1) ^ k) := by ring
      linarith
    have h2d_lt1 :
        Real.sqrt (1 - ((p : ℝ) ^ (k - 1) / (7 * ((p : ℝ) + 1) ^ k)) *
          min ((11 : ℝ) / (2 * (k : ℝ)))
            (2 * (k : ℝ) * ((p : ℝ) / ((p : ℝ) + 1)) ^ k)) < 1 := by
      have hmin_pos : 0 < min ((11 : ℝ) / (2 * (k : ℝ)))
          (2 * (k : ℝ) * ((p : ℝ) / ((p : ℝ) + 1)) ^ k) :=
        lt_min (by positivity) (by positivity)
      have hgap_pos : 0 < ((p : ℝ) ^ (k - 1) / (7 * ((p : ℝ) + 1) ^ k)) *
          min ((11 : ℝ) / (2 * (k : ℝ)))
            (2 * (k : ℝ) * ((p : ℝ) / ((p : ℝ) + 1)) ^ k) :=
        mul_pos (by positivity) hmin_pos
      have hgap_le :
          ((p : ℝ) ^ (k - 1) / (7 * ((p : ℝ) + 1) ^ k)) *
              min ((11 : ℝ) / (2 * (k : ℝ)))
                (2 * (k : ℝ) * ((p : ℝ) / ((p : ℝ) + 1)) ^ k) ≤
            (23 * (p : ℝ) ^ (k - 1)) / (28 * (k : ℝ) * ((p : ℝ) + 1) ^ k) := by
        have h1 :
            ((p : ℝ) ^ (k - 1) / (7 * ((p : ℝ) + 1) ^ k)) *
                min ((11 : ℝ) / (2 * (k : ℝ)))
                  (2 * (k : ℝ) * ((p : ℝ) / ((p : ℝ) + 1)) ^ k) ≤
              (11 * (p : ℝ) ^ (k - 1)) / (14 * (k : ℝ) * ((p : ℝ) + 1) ^ k) := by
          have := mul_le_mul_of_nonneg_left (min_le_left ((11 : ℝ) / (2 * (k : ℝ)))
            (2 * (k : ℝ) * ((p : ℝ) / ((p : ℝ) + 1)) ^ k))
            (by positivity : 0 ≤ (p : ℝ) ^ (k - 1) / (7 * ((p : ℝ) + 1) ^ k))
          have hrew : ((p : ℝ) ^ (k - 1) / (7 * ((p : ℝ) + 1) ^ k)) * ((11 : ℝ) / (2 * (k : ℝ))) =
              (11 * (p : ℝ) ^ (k - 1)) / (14 * (k : ℝ) * ((p : ℝ) + 1) ^ k) := by ring
          linarith
        have hdiff :
            (23 * (p : ℝ) ^ (k - 1)) / (28 * (k : ℝ) * ((p : ℝ) + 1) ^ k) -
              (11 * (p : ℝ) ^ (k - 1)) / (14 * (k : ℝ) * ((p : ℝ) + 1) ^ k) =
                (1 / 28 : ℝ) * ((p : ℝ) ^ (k - 1) / ((k : ℝ) * ((p : ℝ) + 1) ^ k)) := by ring
        linarith
      calc
        Real.sqrt (1 - ((p : ℝ) ^ (k - 1) / (7 * ((p : ℝ) + 1) ^ k)) *
            min ((11 : ℝ) / (2 * (k : ℝ)))
              (2 * (k : ℝ) * ((p : ℝ) / ((p : ℝ) + 1)) ^ k)) <
            Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
        _ = 1 := Real.sqrt_one
    refine ⟨h2d_cmp1, h2d_cmp2, h2d_lt1, ?_⟩
    intro ξ hξ η f
    exact l2Norm_le_sqrt_of_sq_b19 (le_of_lt h2d_pos)
      (kStep_3d_xi_ne_zero_double_exp_b19 hp hM hModd hcop3 hcopc hkM hξ η f)
  · intro hL'
    set aL : ℝ := 1 - (4 * (p : ℝ) / ((p : ℝ) + 1) ^ 2) * (Real.sin (Real.pi / (L' : ℝ))) ^ 2
    have haL_pos : 0 < aL := one_sub_four_p_sin_sq_pos_b19 (L' := L') hp
    have haL_lt1 : aL < 1 := by
      have hLpos : (0 : ℝ) < (L' : ℝ) := Nat.cast_pos.2 (NeZero.pos L')
      have hsin : 0 < Real.sin (Real.pi / (L' : ℝ)) := by
        apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
        have hL1 : (1 : ℝ) < (L' : ℝ) := by exact_mod_cast (by omega : 1 < L')
        rw [div_lt_iff₀ hLpos]; nlinarith [Real.pi_pos]
      have hterm : 0 < (4 * (p : ℝ) / ((p : ℝ) + 1) ^ 2) * (Real.sin (Real.pi / (L' : ℝ))) ^ 2 := by
        positivity
      dsimp only [aL]; linarith
    have hsqrt_aL_lt1 : Real.sqrt aL < 1 := by
      calc
        Real.sqrt aL < Real.sqrt 1 := Real.sqrt_lt_sqrt (le_of_lt haL_pos) haL_lt1
        _ = 1 := Real.sqrt_one
    have hpow_lt1 : (Real.sqrt aL) ^ k < 1 := by
      have h1 : (Real.sqrt aL) ^ k < (1 : ℝ) ^ k :=
        pow_lt_pow_left₀ hsqrt_aL_lt1 (Real.sqrt_nonneg _) (by omega)
      simpa using h1
    refine ⟨max_le_max le_rfl h1d_cmp, max_lt hpow_lt1 h1d_lt1, ?_⟩
    intro η hη f
    have hsq := orth_const_phase_max_bound_b19 hcop c hL' hη (k := k) (le_of_lt h1d_pos)
      (fun g hg => by
        have hconst : (fun t : Fin k => threeDimPhase M L' 0 η t) =
            fun _ : Fin k => Complex.exp (2 * Real.pi * Complex.I * ((η.val : ℂ) / (L' : ℂ))) := by
          funext t; simp [threeDimPhase]
        rw [hconst]
        have hψ : ‖Complex.exp (2 * Real.pi * Complex.I * ((η.val : ℂ) / (L' : ℂ)))‖ = 1 := by
          simpa [threeDimPhase] using norm_threeDimPhase_b19 (0 : ZMod M) η 0
        exact kStep_1d_const_phase_contraction_b19 hM hModd hcop hcopc hkM hg hψ) f
    set b : ℝ := 1 - (23 * (p : ℝ) ^ (k - 1)) / (4 * (k : ℝ) * ((p : ℝ) + 1) ^ k)
    have hmax_sq : max (aL ^ k) b = (max ((Real.sqrt aL) ^ k) (Real.sqrt b)) ^ 2 := by
      have ha_pow_sq : ((Real.sqrt aL) ^ k) ^ 2 = aL ^ k := by
        rw [← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (le_of_lt haL_pos)]
      rcases le_total ((Real.sqrt aL) ^ k) (Real.sqrt b) with hle | hle
      · rw [max_eq_right hle, Real.sq_sqrt (le_of_lt h1d_pos)]
        have h1 : aL ^ k ≤ b := by
          have hnn : 0 ≤ (Real.sqrt aL) ^ k := pow_nonneg (Real.sqrt_nonneg _) k
          have : ((Real.sqrt aL) ^ k) ^ 2 ≤ (Real.sqrt b) ^ 2 := by nlinarith
          rwa [ha_pow_sq, Real.sq_sqrt (le_of_lt h1d_pos)] at this
        exact max_eq_right h1
      · rw [max_eq_left hle, ha_pow_sq]
        have h1 : b ≤ aL ^ k := by
          have hnn : 0 ≤ Real.sqrt b := Real.sqrt_nonneg b
          have : (Real.sqrt b) ^ 2 ≤ ((Real.sqrt aL) ^ k) ^ 2 := by nlinarith
          rwa [ha_pow_sq, Real.sq_sqrt (le_of_lt h1d_pos)] at this
        exact max_eq_left h1
    rw [hmax_sq] at hsq
    have hmax_nn : 0 ≤ max ((Real.sqrt aL) ^ k) (Real.sqrt b) :=
      le_trans (pow_nonneg (Real.sqrt_nonneg _) k) (le_max_left _ _)
    exact l2Norm_le_of_sq_b19 hmax_nn hsq

/-! ## §4. Complete `3D` Partially-Locked Mechanism B Decomposition (`[KD3B]` + `[KE3]`++) -/

private theorem zmod_mul_eq_zero_iff_quot_dvd_b19 {M : ℕ} [NeZero M] (c_add : ℤ)
    (ξ : ZMod M) :
    (c_add : ZMod M) * ξ = 0 ↔ (M / Nat.gcd c_add.natAbs M) ∣ ξ.val := by
  set d : ℕ := Nat.gcd c_add.natAbs M
  set q : ℕ := M / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (NeZero.pos M)
  have hd_dvd_M : d ∣ M := Nat.gcd_dvd_right c_add.natAbs M
  have hd_dvd_c : d ∣ c_add.natAbs := Nat.gcd_dvd_left c_add.natAbs M
  have hM_eq : M = d * q := (Nat.mul_div_cancel' hd_dvd_M).symm
  have hcop_red : Nat.Coprime (c_add.natAbs / d) q := by
    have h := Nat.coprime_div_gcd_div_gcd hd_pos (m := c_add.natAbs) (n := M)
    simpa [d, q] using h
  have hcast_abs :
      (c_add : ZMod M) * ξ = 0 ↔ ((c_add.natAbs : ℕ) : ZMod M) * ξ = 0 := by
    rcases Int.natAbs_eq c_add with hc | hc
    · have h1 : (c_add : ZMod M) = ((c_add.natAbs : ℕ) : ZMod M) := by
        conv_lhs => rw [hc]
        simp
      rw [h1]
    · have h1 : (c_add : ZMod M) = -((c_add.natAbs : ℕ) : ZMod M) := by
        conv_lhs => rw [hc]
        simp
      rw [h1, neg_mul, neg_eq_zero]
  rw [hcast_abs]
  have hcast_prod :
      ((c_add.natAbs : ℕ) : ZMod M) * ξ = (((c_add.natAbs * ξ.val : ℕ) : ZMod M)) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [hcast_prod, ZMod.natCast_eq_zero_iff]
  have hc_eq : c_add.natAbs = d * (c_add.natAbs / d) := (Nat.mul_div_cancel' hd_dvd_c).symm
  set v : ℕ := ξ.val
  constructor
  · intro hM_dvd
    rw [hM_eq, hc_eq, mul_assoc] at hM_dvd
    have hq_dvd : q ∣ (c_add.natAbs / d) * v := (Nat.mul_dvd_mul_iff_left hd_pos).1 hM_dvd
    exact hcop_red.symm.dvd_of_dvd_mul_left hq_dvd
  · intro hq_dvd
    rcases hq_dvd with ⟨t, ht⟩
    rw [hM_eq, hc_eq, ht]
    exact ⟨(c_add.natAbs / d) * t, by ring⟩

private theorem card_zmod_quot_dvd_b19 {M d : ℕ} [NeZero M] (_hd_pos : 0 < d) (hd : d ∣ M) :
    Fintype.card {ξ : ZMod M // (M / d) ∣ ξ.val} = d ∧
      Fintype.card {ξ : ZMod M // ¬ ((M / d) ∣ ξ.val)} = M - d := by
  set q : ℕ := M / d
  have hM_eq : M = d * q := (Nat.mul_div_cancel' hd).symm
  have hq_pos : 0 < q := by
    have hM_pos : 0 < M := NeZero.pos M
    by_contra h0
    push Not at h0
    have hq0 : q = 0 := Nat.eq_zero_of_le_zero h0
    rw [hq0, mul_zero] at hM_eq
    omega
  let e : Fin d ≃ {ξ : ZMod M // q ∣ ξ.val} :=
    { toFun := fun i =>
        ⟨(((i.val * q : ℕ) : ZMod M)), by
          have hlt : i.val * q < M := by
            rw [hM_eq]
            exact Nat.mul_lt_mul_of_pos_right i.isLt hq_pos
          rw [ZMod.val_natCast_of_lt hlt]
          exact ⟨i.val, by ring⟩⟩
      invFun := fun ξ =>
        ⟨ξ.1.val / q, by
          have hlt : ξ.1.val < d * q := by rw [← hM_eq]; exact ZMod.val_lt ξ.1
          exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
      left_inv := fun i => by
        ext
        dsimp only
        have hlt : i.val * q < M := by
          rw [hM_eq]
          exact Nat.mul_lt_mul_of_pos_right i.isLt hq_pos
        rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel _ hq_pos]
      right_inv := fun ξ => by
        apply Subtype.ext
        dsimp only
        rcases ξ.2 with ⟨t, ht⟩
        have hdiv : ξ.1.val / q = t := by
          rw [ht, Nat.mul_div_cancel_left _ hq_pos]
        have hlt : t * q < M := by
          have := ZMod.val_lt ξ.1
          rw [ht, mul_comm] at this
          exact this
        rw [hdiv]
        apply ZMod.val_injective
        rw [ZMod.val_natCast_of_lt hlt, ht, mul_comm] }
  have hcard1 : Fintype.card {ξ : ZMod M // q ∣ ξ.val} = d := by
    rw [← Fintype.card_congr e, Fintype.card_fin]
  have hcard2 : Fintype.card {ξ : ZMod M // ¬ (q ∣ ξ.val)} = M - d := by
    rw [Fintype.card_subtype_compl, ZMod.card M, hcard1]
  exact ⟨hcard1, hcard2⟩

/--
**§4 (`[KD3B]` + `[KE3]`++): Complete `3D` Partially-Locked Mechanism B Super-Poincaré
Decomposition (`d = gcd(|c_add|, M)`, ALL `L' ≥ 1`, ALL `k` with `M < 2^{k-1}`).**

For ALL `p ≥ 2`, odd `M ≥ 3` (`gcd(M, 2p(p-1)) = 1`), coprime `c_n`, arbitrary additive shift
`c_add : ℤ` with `d = gcd(|c_add|, M)` and `q_red = M / d`, ALL `L' ≥ 1`, and ALL `k` with
`M < 2^{k-1}`:
1. **Exact `d` Locked vs `M - d` Unlocked `ξ`-Partition**:
   `(c_add : ZMod M) * ξ = 0 ↔ q_red ∣ ξ.val`, with exact counts `d` and `M - d`.
2. **Exact `d`-Dimensional Locked Kernel (`q_red ∣ ξ.val`, `η = 0`, constant `f`)**:
   Every constant vector is an EXACT fixed point of `kStepTransferOp` (only `d` modes lock!).
3. **Sector S1 (`d (M - 1)` modes: `q_red ∣ ξ.val`, `η = 0`, `IsZeroMean f`)**:
   Contracts under BOTH sharp `2`-step `[KC3]` `√(1 - (2p/(p+1)²) s_M)` AND `k`-step Dyadic
   Super-Poincaré `√(1 - 23 p^{k-1} / (4 k (p + 1)^k))`.
4. **Sector S2 (`d M (L' - 1)` modes: `q_red ∣ ξ.val`, `η ≠ 0`, ALL `f`)**:
   Contracts under BOTH sharp `2`-step `[KC3]` max/harmonic-mean bound AND `k`-step zero-loss
   `e₀ ⊥ V_⊥` orthogonal max-bound Dyadic Super-Poincaré!
5. **Sector S3 (`(M - d) M L'` modes: `¬ (q_red ∣ ξ.val)`, ALL `η`, ALL `f`)**:
   Contracts under BOTH sharp `2`-step `[KC3]` `L'`-indep `√(1 - (2p/(7(p+1)²)) s_M)` AND `k`-step
   DOUBLE-EXPONENT `L'`-indep Dyadic Super-Poincaré `√(1 - 23 p^{k-1} / (28 k (p + 1)^k))`!
-/
theorem universal_complete_3d_partially_locked_mechanism_b_super_poincare_decomposition
    {p M L' k : ℕ} [NeZero M] [NeZero L']
    (hp : 2 ≤ p) (hM : 3 ≤ M) (hModd : M % 2 = 1) (hcop : Nat.Coprime M (2 * p * (p - 1)))
    {c_n : ℤ} (hcopcn : Nat.Coprime c_n.natAbs M) (c_add : ℤ) (hkM : M < 2 ^ (k - 1)) :
    let d := Nat.gcd c_add.natAbs M
    let q_red := M / d
    -- (1) Exact d locked vs M - d unlocked ξ-partition
    (∀ ξ : ZMod M, (c_add : ZMod M) * ξ = 0 ↔ q_red ∣ ξ.val) ∧
    Fintype.card {ξ : ZMod M // q_red ∣ ξ.val} = d ∧
    Fintype.card {ξ : ZMod M // ¬ (q_red ∣ ξ.val)} = M - d ∧
    -- (2) Exact d-dimensional locked kernel (q_red ∣ ξ.val, η = 0, constant f)
    (∀ (ξ : ZMod M), q_red ∣ ξ.val → ∀ α : ℂ,
      kStepTransferOp p M c_n
        (fun t : Fin k => threeDimPhase M L' ((c_add : ZMod M) * ξ) 0 t) (fun _ => α) =
        fun _ => α) ∧
    -- (3) Sector S1 (q_red ∣ ξ.val, η = 0, f ∈ V_⊥): 2-step sharp [KC3] & k-step 23/4 Super-Poincaré
    (∀ (ξ : ZMod M), q_red ∣ ξ.val → ∀ f : ZMod M → ℂ, IsZeroMean f →
      l2Norm (kStepTransferOp p M c_n
          (fun t : Fin 2 => threeDimPhase M L' ((c_add : ZMod M) * ξ) 0 t) f) ≤
        Real.sqrt (1 - (2 * (p : ℝ) / ((p : ℝ) + 1) ^ 2) *
          (Real.sin (Real.pi / (M : ℝ))) ^ 2) * l2Norm f ∧
      l2Norm (kStepTransferOp p M c_n
          (fun t : Fin k => threeDimPhase M L' ((c_add : ZMod M) * ξ) 0 t) f) ≤
        Real.sqrt (1 - (23 * (p : ℝ) ^ (k - 1)) / (4 * (k : ℝ) * ((p : ℝ) + 1) ^ k)) *
          l2Norm f) ∧
    -- (4) Sector S2 (q_red ∣ ξ.val, η ≠ 0, ALL f): 2-step max/harmonic & k-step zero-loss max-bound
    (2 ≤ L' →
      ∀ (ξ : ZMod M), q_red ∣ ξ.val → ∀ (η : ZMod L'), η ≠ 0 → ∀ (f : ZMod M → ℂ),
        l2Norm (kStepTransferOp p M c_n
            (fun t : Fin 2 => threeDimPhase M L' ((c_add : ZMod M) * ξ) η t) f) ≤
          Real.sqrt (1 - (2 * (p : ℝ) / ((p : ℝ) + 1) ^ 2) *
            (4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2 * (Real.sin (Real.pi / (L' : ℝ))) ^ 2 /
              ((Real.sin (Real.pi / (M : ℝ))) ^ 2 +
                4 * (Real.sin (Real.pi / (L' : ℝ))) ^ 2))) * l2Norm f ∧
        l2Norm (kStepTransferOp p M c_n
            (fun t : Fin k => threeDimPhase M L' ((c_add : ZMod M) * ξ) η t) f) ≤
          max ((Real.sqrt (1 - (4 * (p : ℝ) / ((p : ℝ) + 1) ^ 2) *
                (Real.sin (Real.pi / (L' : ℝ))) ^ 2)) ^ k)
            (Real.sqrt (1 - (23 * (p : ℝ) ^ (k - 1)) / (4 * (k : ℝ) * ((p : ℝ) + 1) ^ k))) *
            l2Norm f) ∧
    -- (5) Sector S3 (¬ (q_red ∣ ξ.val), ∀ η, ∀ f): 2-step & k-step DOUBLE-EXPONENT L'-indep
    (∀ (ξ : ZMod M), ¬ (q_red ∣ ξ.val) → ∀ (η : ZMod L') (f : ZMod M → ℂ),
      l2Norm (kStepTransferOp p M c_n
          (fun t : Fin 2 => threeDimPhase M L' ((c_add : ZMod M) * ξ) η t) f) ≤
        Real.sqrt (1 - (2 * (p : ℝ) / (7 * ((p : ℝ) + 1) ^ 2)) *
          (Real.sin (Real.pi / (M : ℝ))) ^ 2) * l2Norm f ∧
      l2Norm (kStepTransferOp p M c_n
          (fun t : Fin k => threeDimPhase M L' ((c_add : ZMod M) * ξ) η t) f) ≤
        Real.sqrt (1 - (23 * (p : ℝ) ^ (k - 1)) / (28 * (k : ℝ) * ((p : ℝ) + 1) ^ k)) *
          l2Norm f) := by
  dsimp only
  have hcop2p : Nat.Coprime M (2 * p) := (Nat.coprime_mul_iff_right.1 hcop).1
  have hd_pos : 0 < Nat.gcd c_add.natAbs M := Nat.gcd_pos_of_pos_right _ (NeZero.pos M)
  have hd_dvd : Nat.gcd c_add.natAbs M ∣ M := Nat.gcd_dvd_right c_add.natAbs M
  have hcards := card_zmod_quot_dvd_b19 (M := M) hd_pos hd_dvd
  have hsec1 := universal_exact_pairwise_norm_identity_and_six_term_sharp_two_step_poincare.{0}
    (L' := L') hp hM hcop2p hcopcn
  have hsec3 := universal_complete_1d_2d_3d_dyadic_super_poincare_trilogy
    (L' := L') hp hM hModd hcop2p hcopcn hkM
  refine ⟨fun ξ => zmod_mul_eq_zero_iff_quot_dvd_b19 c_add ξ, hcards.1, hcards.2,
    ?_, ?_, ?_, ?_⟩
  · intro ξ hξ α
    have hzero : (c_add : ZMod M) * ξ = 0 := (zmod_mul_eq_zero_iff_quot_dvd_b19 c_add ξ).2 hξ
    have hph1 : (fun t : Fin k => threeDimPhase M L' ((c_add : ZMod M) * ξ) 0 t) =
        fun _ : Fin k => (1 : ℂ) := by
      funext t; rw [hzero]; simp [threeDimPhase]
    rw [hph1, kStepTransferOp_const_phase_const_vec_b19]
    have hp1_ne : ((p : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : p + 1 ≠ 0)
    rw [div_self hp1_ne, one_pow, one_mul]
  · intro ξ hξ f hf
    have hzero : (c_add : ZMod M) * ξ = 0 := (zmod_mul_eq_zero_iff_quot_dvd_b19 c_add ξ).2 hξ
    have hph2 : (fun t : Fin 2 => threeDimPhase M L' ((c_add : ZMod M) * ξ) 0 t) =
        fun _ : Fin 2 => (1 : ℂ) := by
      funext t; rw [hzero]; simp [threeDimPhase]
    have hphk : (fun t : Fin k => threeDimPhase M L' ((c_add : ZMod M) * ξ) 0 t) =
        fun _ : Fin k => (1 : ℂ) := by
      funext t; rw [hzero]; simp [threeDimPhase]
    rw [hph2, hphk]
    exact ⟨hsec1.2.1 f hf, hsec3.1.2.2 f hf⟩
  · intro hL' ξ hξ η hη f
    have hzero : (c_add : ZMod M) * ξ = 0 := (zmod_mul_eq_zero_iff_quot_dvd_b19 c_add ξ).2 hξ
    rw [hzero]
    have h2 := hsec1.2.2.2 hL' η hη f
    exact ⟨le_trans h2.1 h2.2, (hsec3.2.2 hL').2.2 η hη f⟩
  · intro ξ hξ η f
    have hne : (c_add : ZMod M) * ξ ≠ 0 := by
      intro h0
      exact hξ ((zmod_mul_eq_zero_iff_quot_dvd_b19 c_add ξ).1 h0)
    exact ⟨hsec1.2.2.1 hcop ((c_add : ZMod M) * ξ) hne η f,
      (hsec3.2.1 hcop).2.2.2 ((c_add : ZMod M) * ξ) hne η f⟩

/-! ## §5. Unified Phase 25 Pillar 3 Batch 19 Master Theorem -/

/--
**§5: Unified Phase 25 Pillar 3 Batch 19 Master Theorem.**

Packages in a single pure-theory theorem (100% universal across all `p ≥ 2`, odd `M ≥ 3`,
coprime `c_n`, arbitrary `c_add`, all `L' ≥ 1`, and all `k` with `M < 2^{k-1}`):
- `§1` (`[KC3]`++): Exact `m`-term convex pairwise-norm identity & sharp `2`-step `1D`/`2D`/`3D`
  Poincaré bounds (incl. zero-loss max-bound & harmonic-mean bound for `3D_{ξ=0, η≠0}`),
- `§2` (`[KD3A]` + `[KE3]`++): General `k`-step centroid-variance pairwise-norm energy bound &
  exact SOS cubic-polynomial `S_k(M) ≥ 23/16 > 11/8` dyadic lower bound,
- `§3` (`[KD3A]` + `[KE3]`++): Complete `1D + 2D + 3D` Dyadic Super-Poincaré Trilogy (incl. the
  double-exponent `23 / (28 k)` breakthrough on `2D_{z≠0}` & `3D_{ξ≠0}` and the zero-loss
  `e₀ ⊥ V_⊥` orthogonal max-bound on `3D_{ξ=0, η≠0}`),
- `§4` (`[KD3B]` + `[KE3]`++): Complete `3D` Partially-Locked Mechanism B decomposition showing
  ONLY `d = gcd(|c_add|, M)` modes lock while ALL `M² L' - d` complement modes contract under BOTH
  `2`-step `[KC3]` and `k`-step Dyadic Super-Poincaré!
-/
theorem universal_sharp_pairwise_poincare_dyadic_super_poincare_and_3d_partial_lock_b_master
    {p M L' k : ℕ} [NeZero M] [NeZero L']
    (hp : 2 ≤ p) (hM : 3 ≤ M) (hModd : M % 2 = 1) (hcop : Nat.Coprime M (2 * p))
    {c_n : ℤ} (hcopcn : Nat.Coprime c_n.natAbs M) (c_add : ℤ) (hkM : M < 2 ^ (k - 1)) :
    -- [§1] Sharp 2-step 1D & 3D_{ξ=0, η≠0} harmonic-mean bounds (even at locked q ∣ p - 1)
    ((∀ f : ZMod M → ℂ, IsZeroMean f →
        l2Norm (kStepTransferOp p M c_n (fun _ : Fin 2 => (1 : ℂ)) f) ≤
          Real.sqrt (1 - (2 * (p : ℝ) / ((p : ℝ) + 1) ^ 2) *
            (Real.sin (Real.pi / (M : ℝ))) ^ 2) * l2Norm f) ∧
      (2 ≤ L' → ∀ (η : ZMod L'), η ≠ 0 → ∀ (f : ZMod M → ℂ),
        l2Norm (kStepTransferOp p M c_n (fun t : Fin 2 => threeDimPhase M L' 0 η t) f) ≤
          Real.sqrt (1 - (2 * (p : ℝ) / ((p : ℝ) + 1) ^ 2) *
            (4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2 * (Real.sin (Real.pi / (L' : ℝ))) ^ 2 /
              ((Real.sin (Real.pi / (M : ℝ))) ^ 2 +
                4 * (Real.sin (Real.pi / (L' : ℝ))) ^ 2))) * l2Norm f)) ∧
    -- [§2] Exact k-step cubic SOS dyadic lower bound S_k(M) ≥ 23/16 > 11/8
    (∀ r : ℕ, 1 ≤ r → r < M →
      (23 / 16 : ℝ) ≤ dyadicSinSqSum k M r ∧ (11 / 8 : ℝ) ≤ dyadicSinSqSum k M r) ∧
    -- [§3] Complete 1D + 3D_{ξ=0, η≠0} Dyadic Super-Poincaré (even at locked q ∣ p - 1!)
    ((∀ f : ZMod M → ℂ, IsZeroMean f →
        l2Norm (kStepTransferOp p M c_n (fun _ : Fin k => (1 : ℂ)) f) ≤
          Real.sqrt (1 - (23 * (p : ℝ) ^ (k - 1)) / (4 * (k : ℝ) * ((p : ℝ) + 1) ^ k)) *
            l2Norm f) ∧
      (2 ≤ L' → ∀ (η : ZMod L'), η ≠ 0 → ∀ (f : ZMod M → ℂ),
        l2Norm (kStepTransferOp p M c_n (fun t : Fin k => threeDimPhase M L' 0 η t) f) ≤
          max ((Real.sqrt (1 - (4 * (p : ℝ) / ((p : ℝ) + 1) ^ 2) *
                (Real.sin (Real.pi / (L' : ℝ))) ^ 2)) ^ k)
            (Real.sqrt (1 - (23 * (p : ℝ) ^ (k - 1)) / (4 * (k : ℝ) * ((p : ℝ) + 1) ^ k))) *
            l2Norm f)) ∧
    -- [§4] Unlocked gcd(M, 2p(p-1)) = 1: 3D_{ξ≠0} double-exponent + Complete 3D Partial Mechanism B
    (Nat.Coprime M (2 * p * (p - 1)) →
      let d := Nat.gcd c_add.natAbs M
      let q_red := M / d
      Fintype.card {ξ : ZMod M // q_red ∣ ξ.val} = d ∧
      Fintype.card {ξ : ZMod M // ¬ (q_red ∣ ξ.val)} = M - d ∧
      (∀ (ξ : ZMod M), ¬ (q_red ∣ ξ.val) → ∀ (η : ZMod L') (f : ZMod M → ℂ),
        l2Norm (kStepTransferOp p M c_n
            (fun t : Fin 2 => threeDimPhase M L' ((c_add : ZMod M) * ξ) η t) f) ≤
          Real.sqrt (1 - (2 * (p : ℝ) / (7 * ((p : ℝ) + 1) ^ 2)) *
            (Real.sin (Real.pi / (M : ℝ))) ^ 2) * l2Norm f ∧
        l2Norm (kStepTransferOp p M c_n
            (fun t : Fin k => threeDimPhase M L' ((c_add : ZMod M) * ξ) η t) f) ≤
          Real.sqrt (1 - (23 * (p : ℝ) ^ (k - 1)) / (28 * (k : ℝ) * ((p : ℝ) + 1) ^ k)) *
            l2Norm f)) := by
  have h1 := universal_exact_pairwise_norm_identity_and_six_term_sharp_two_step_poincare.{0}
    (L' := L') hp hM hcop hcopcn
  have h2 := universal_general_k_step_centroid_variance_and_cubic_dyadic_lower_bound
    hM hModd hcop c_n
  have h3 := universal_complete_1d_2d_3d_dyadic_super_poincare_trilogy
    (L' := L') hp hM hModd hcop hcopcn hkM
  refine ⟨⟨h1.2.1, fun hL' η hη f => le_trans (h1.2.2.2 hL' η hη f).1 (h1.2.2.2 hL' η hη f).2⟩,
    fun r hr1 hrM => ⟨(h2.2.2 hkM r hr1 hrM).1, (h2.2.2 hkM r hr1 hrM).2.1⟩,
    ⟨h3.1.2.2, fun hL' η hη f => (h3.2.2 hL').2.2 η hη f⟩, ?_⟩
  intro hcop3
  dsimp only
  have h4 := universal_complete_3d_partially_locked_mechanism_b_super_poincare_decomposition
    (L' := L') hp hM hModd hcop3 hcopcn c_add hkM
  exact ⟨h4.2.1, h4.2.2.1, h4.2.2.2.2.2.2⟩

end UniversalPairwiseNormSharpPoincareKStepDyadicSuperPoincareAndThreeDimPartialLockB

end
