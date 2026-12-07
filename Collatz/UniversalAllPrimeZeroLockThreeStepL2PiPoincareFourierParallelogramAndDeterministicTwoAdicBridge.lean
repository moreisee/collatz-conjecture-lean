module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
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
# Universal All-Prime Zero-Lock `k = 3` Quantitative `L²(π_p)` Poincaré Theorem, All-Phase `(φ₀, φ₁)` Fourier Parallelogram Identity, Universal Lock A Geometric-Doubling Converse, and Exact Deterministic `2^k`-Residue Joint Equidistribution & Exponential TV Mixing Bridge (`[KV3]` + `[KW3A]` + `[KX3B]` + `[KY3C]`)

This standalone pure-Mathlib module formalizes **Phase 25 Pillar 3 Batch 24 (`[KV3]` + `[KW3A]` + `[KX3B]` + `[KY3C]`)**,
completing the universal zero-lock spectral-gap theory on weighted `L · M`-state Markov chains `Q_{p, L, M, c}(φ)` AND
lifting `k = 2` quantitative Poincaré contraction directly onto deterministic `2^k`-residue `px + c` orbits:

1. **§1 (`[KV3]`): Exact All-Phase `(φ₀, φ₁) ∈ S¹ × S¹` Fourier Parallelogram Identity**:
   Proves the exact unnormalized-DFT action of `V₀ = φ₀ U_odd U₂ᴴ` and `W₁ = φ₁ U₂ᴴ U_odd`, the exact
   parallelogram contraction `‖μ_k‖² = 1 - w_k / 2`, the exact quadratic-form identity
   `‖(V₀ - 1) h‖₂² + ‖(W₁ - 1) h‖₂² = (1 / M) ∑_k (w_k ‖ĥ(p k)‖² + 2 ‖μ_k ĥ(p k) - ĥ(k)‖²)`,
   and the exact `k = 2` kernel characterization!
2. **§2 (`[KW3A]`): UNIVERSAL ZERO-LOCK `k = 3` ALL-PRIME `L²(π_p)` POINCARÉ THEOREM (`ZERO` LOCK A,
   `ZERO` LOCK B, EVEN `c = 0` & DOUBLE A+B!)**:
   Establishes the zero-DFT, zero-SVD triple-commutator scalar identity `A² Bᴴ = ((φ₂/φ₁) / (φ₁/φ₀)²) • I_M`,
   exact fiber-stationary upper-block-triangularity `P₀ S(φ) P_⊥ = 0`, strict `q`-contraction on `Im(P_⊥)`,
   exact off-diagonal coupling `‖P_⊥ S(φ)(v₀ ⊗ g)‖₂² = b_p² ‖(W(φ) - 1) g‖₂²`, and proves for EVERY `p ≥ 2`,
   `L ≥ 2`, `M ≥ 1` (`gcd(M, 2 p) = 1`), EVERY `c : ℤ` (INCLUDING `c = 0`!), and EVERY `(φ₀, φ₁, φ₂) ∈ (S¹)³`
   with `(φ₁ * star φ₀)² ≠ φ₂ * star φ₁` (in particular ALL non-constant arithmetic Floquet progressions!):
   $$\big\|Q_{p, L, M, c}(\varphi_2)\,Q_{p, L, M, c}(\varphi_1)\,Q_{p, L, M, c}(\varphi_0)\, f\big\|_{L^2(\pi_p)}^2
     \;\le\; \left(1 - \frac{1}{1 + K_{v_0} + K_\perp}\right)\|f\|_{L^2(\pi_p)}^2,$$
   with the EVEN SHARPER constant `K_{v_0} = (4 + 16 / (p + 1)²) / (c_op s_3)` (beating `[KW3A]`'s `6 + 8 / (p + 1)²`!)!
3. **§3 (`[KV3]` + `[KW3A]`): Universal All-`p ≡ 1 (mod M)`, All-`L`, All-`k` Sharp Geometric-Doubling Lock A Converse**:
   Proves for EVERY `p ≥ 2, L ≥ 1, M ≥ 2` with `gcd(M, 2 p) = 1` and `(p : ZMod M) = 1`, the geometric-doubling
   sequence `φ_t = ω_M^{2^t r}` satisfies `Q_{p, L, M, 1}(φ_t) f_{2^t r} = f_{2^{t+1} r}` (`‖f_r‖²_{L²(π_p)} = M`),
   attaining `= 1` EXACTLY for ALL `k ≥ 1` — explicitly instantiating `(7, 3)` (`k = 2` Lock A & `k = 3` geometric
   doubling) and `(11, 5)` (`k = 3`)!
4. **§4 (`[KX3B]` + `[KY3C]`): Exact Deterministic `2^k`-Residue Joint `(T^k mod M, #odd mod L)` Equidistribution Bridge**:
   Proves for EVERY odd `p`, odd `M ≥ 1`, odd `c : ℤ`, EVERY `r₀ : ℤ`, `k : ℕ`, `φ : ℂ`, and `r : ZMod M`:
   $$\frac{1}{2^k}\sum_{t = 0}^{2^k - 1}\mathbf{1}_{T^k(r_0 + M t) \equiv r \pmod M}\,\varphi^{s_{\mathrm{odd}}(k,\, r_0 + M t)}
     \;=\; \big(C_{p, M, c}(\varphi)^k\big)_{(r_0 \bmod M),\, r}!$$
5. **§5 (`[KX3B]` + `[KY3C]`): Unconditional Deterministic Exponential Total-Variation Mixing & Lock B Non-Mixing Falsification**:
   Proves the `2`-line `k = 2` Poincaré gap on `C_{p, M, c}(1)` (`ρ_M = 1 / (1 + (1/2) sin²(π / M))`), lifts it
   via §4 to unconditional exponential TV mixing `TV(μ_{r₀}^{(k)}, Unif_M) ≤ (√M / 2) (√ρ_M)^{k / 2}` for ALL
   `gcd(c, M) = 1`, AND proves Lock B non-mixing `TV(μ_0^{(k)}, Unif_M) ≥ 1 - 1 / d` for ALL `k : ℕ` whenever
   `1 < d ∣ gcd(c, M)` (explicitly `TV ≥ 4 / 5` on `B_3(-5), M = 35` and `TV ≥ 10 / 11` on `3x + 11, M = 11`)!
6. **§6: Unified Phase 25 Pillar 3 Batch 24 Master Theorem & Concrete Benchmarks.**
-/

namespace UniversalAllPrimeZeroLockThreeStepL2PiPoincareFourierParallelogramAndDeterministicTwoAdicBridge

/-! ## §0. Core Definitions -/

/-- Geometric fiber weight `q^j = (p / (p + 1))^j`. -/
noncomputable def geomWeight (p j : ℕ) : ℝ :=
  ((p : ℝ) / ((p : ℝ) + 1)) ^ j

/-- Geometric fiber partition function `Z_{p, L} = ∑_{j = 0}^{L - 1} q^j = (p + 1)(1 - q^L)`. -/
noncomputable def geomNormZ (p L : ℕ) : ℝ :=
  ∑ j : Fin L, geomWeight p j.val

/-- Stationary geometric fiber probability `π_p(j) = q^j / Z_{p, L}`. -/
noncomputable def piFiber (p L : ℕ) (j : Fin L) : ℝ :=
  geomWeight p j.val / geomNormZ p L

/-- Unit stationary square-root fiber vector `v₀(j) = √(π_p(j))`. -/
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

/-- Exact fiber-perp off-diagonal coupling constant `b_p²(p, L) = p (1 - q^{L - 1}) / (p + 1)²`. -/
noncomputable def fiberPerpCouplingSq (p L : ℕ) : ℝ :=
  (p : ℝ) * (1 - geomWeight p (L - 1)) / ((p : ℝ) + 1) ^ 2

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

/-- Orthogonal projection `P₀ = |v₀⟩⟨v₀| ⊗ I_M` onto the stationary fiber subspace `v₀ ⊗ ℂ^M`. -/
noncomputable def fiberStatProj (p L M : ℕ) [NeZero L] [NeZero M] :
    Matrix (Fin L × ZMod M) (Fin L × ZMod M) ℂ :=
  fun x y => if x.2 = y.2 then ((sqrtPiVec p L x.1 * sqrtPiVec p L y.1 : ℝ) : ℂ) else 0

/-- Unnormalized DFT character `ω_M(k, n) = exp(-2π i (k.val * n.val) / M)`. -/
noncomputable def dftChar (M : ℕ) [NeZero M] (k n : ZMod M) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * ((k.val * n.val : ℕ) : ℂ) / (M : ℂ))

/-- Unnormalized discrete Fourier transform `ĥ(k) = ∑_{n : ZMod M} dftChar M k n * h n`. -/
noncomputable def dftVec (M : ℕ) [NeZero M] (h : ZMod M → ℂ) (k : ZMod M) : ℂ :=
  ∑ n : ZMod M, dftChar M k n * h n

/-- Fiber-constant Fourier mode `f_r(j, n) = exp(2π i r n / M)` for the universal Lock A converse. -/
noncomputable def lockAFourierMode (L M r : ℕ) [NeZero L] [NeZero M] : Fin L × ZMod M → ℂ :=
  fun x => Complex.exp (2 * Real.pi * Complex.I / (M : ℂ)) ^ (r * x.2.val)

/-- Deterministic accelerated `px + c` Collatz step on `ℤ`: `x / 2` if even, `(p x + c) / 2` if odd. -/
def accelStep (p : ℕ) (c : ℤ) (x : ℤ) : ℤ :=
  if x % 2 = 0 then x / 2 else ((p : ℤ) * x + c) / 2

/-- `k`-step deterministic accelerated `px + c` iterate tracking `(T^k(x), s_odd(k, x))`. -/
def accelIter (p : ℕ) (c : ℤ) : ℕ → ℤ → ℤ × ℕ
  | 0, x => (x, 0)
  | k + 1, x =>
      let prev := accelIter p c k (accelStep p c x)
      (prev.1, prev.2 + if x % 2 = 0 then 0 else 1)

/-- Classical `M × M` adelic transfer operator `C_{p, M, c}(φ)` on `ZMod M`:
`C(φ)_{r, r'} = (1 / 2) δ_{r', 2⁻¹ r} + (φ / 2) δ_{r', 2⁻¹ (p r + c)}`. -/
noncomputable def adelicTransferC (p M : ℕ) [NeZero M] (c : ℤ) (φ : ℂ) :
    Matrix (ZMod M) (ZMod M) ℂ :=
  fun r r' =>
    (if r' = (2 : ZMod M)⁻¹ * r then ((1 / 2 : ℝ) : ℂ) else 0) +
    (if r' = (2 : ZMod M)⁻¹ * ((p : ZMod M) * r + (c : ZMod M)) then φ * ((1 / 2 : ℝ) : ℂ) else 0)

/-- Exact deterministic `2^k`-residue marginal distribution `μ_{r₀}^{(k)}(r)` on `ZMod M`. -/
noncomputable def detResidueDist (p M : ℕ) [NeZero M] (c : ℤ) (r₀ : ℤ) (k : ℕ) (r : ZMod M) : ℝ :=
  (1 / ((2 : ℝ) ^ k)) *
    ∑ t ∈ Finset.range (2 ^ k),
      if ((accelIter p c k (r₀ + (M : ℤ) * (t : ℤ))).1 : ZMod M) = r then (1 : ℝ) else 0

/-- Total-variation distance from the uniform distribution on `ZMod M`. -/
noncomputable def totalVariationUnif (M : ℕ) [NeZero M] (μ : ZMod M → ℝ) : ℝ :=
  (1 / 2) * ∑ r : ZMod M, |μ r - 1 / (M : ℝ)|

/-! ### Private Algebraic, Norm, Unitary, Trigonometric, & Arrowhead PSD Helpers -/

private theorem geomWeight_pos_b24 {p : ℕ} (hp : 1 ≤ p) (j : ℕ) :
    0 < geomWeight p j := by
  unfold geomWeight
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  positivity

private theorem geomWeight_lt_one_b24 {p : ℕ} (hp : 1 ≤ p) {j : ℕ} (hj : 1 ≤ j) :
    geomWeight p j < 1 := by
  unfold geomWeight
  have hlt : (p : ℝ) / ((p : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hnn : (0 : ℝ) ≤ (p : ℝ) / ((p : ℝ) + 1) := by positivity
  exact pow_lt_one₀ hnn hlt (by omega)

private theorem geomWeight_add_b24 (p a b : ℕ) :
    geomWeight p a * geomWeight p b = geomWeight p (a + b) := by
  unfold geomWeight; rw [← pow_add]

private theorem geomNormZ_eq_b24 (p L : ℕ) :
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

private theorem geomNormZ_pos_b24 {p L : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L) :
    0 < geomNormZ p L := by
  rw [geomNormZ_eq_b24]
  have hlt := geomWeight_lt_one_b24 hp hL
  have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  nlinarith

private theorem piFiber_pos_b24 {p L : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L) (j : Fin L) :
    0 < piFiber p L j :=
  div_pos (geomWeight_pos_b24 hp j.val) (geomNormZ_pos_b24 hp hL)

private theorem piFiber_sum_eq_one_b24 {p L : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L) :
    ∑ j : Fin L, piFiber p L j = 1 := by
  unfold piFiber
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv]
  exact div_self (ne_of_gt (geomNormZ_pos_b24 hp hL))

private theorem isUnit_natCast_of_coprime_b24 {a M : ℕ} [NeZero M] (hcop : Nat.Coprime a M) :
    IsUnit (a : ZMod M) :=
  (ZMod.isUnit_iff_coprime a M).2 hcop

private theorem l2NormSq_nonneg_b24 {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    0 ≤ l2NormSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem norm_sub_sq_complex_b24 (a b : ℂ) :
    ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (star a * b).re := by
  have h1 : ‖a - b‖ ^ 2 = (star (a - b) * (a - b)).re := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have ha : ‖a‖ ^ 2 = (star a * a).re := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hb : ‖b‖ ^ 2 = (star b * b).re := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hsym : (star b * a).re = (star a * b).re := by
    have hconj : star (star a * b) = star b * a := by simp [star_mul]
    rw [← hconj, Complex.star_def, Complex.conj_re]
  have hexp : star (a - b) * (a - b) = star a * a + star b * b - star a * b - star b * a := by
    rw [star_sub]; ring
  rw [h1, hexp, Complex.sub_re, Complex.sub_re, Complex.add_re, ← ha, ← hb, hsym]; ring

private theorem norm_add_sq_complex_b24 (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (star a * b).re := by
  have h := norm_sub_sq_complex_b24 a (-b)
  simp only [sub_neg_eq_add, norm_neg, mul_neg, Complex.neg_re] at h
  linarith

private theorem norm_add_sq_le_two_b24 (a b : ℂ) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 := norm_add_sq_complex_b24 a b
  have h2 := norm_sub_sq_complex_b24 a b
  have hnn : 0 ≤ ‖a - b‖ ^ 2 := sq_nonneg _
  linarith

/-- Pointwise complex parallelogram law: `‖a - z‖² + ‖b - z‖² = (1/2) ‖a - b‖² + 2 ‖((a + b)/2) - z‖²`. -/
private theorem complex_parallelogram_sub_b24 (a b z : ℂ) :
    ‖a - z‖ ^ 2 + ‖b - z‖ ^ 2 =
      (1 / 2) * ‖a - b‖ ^ 2 + 2 * ‖((1 / 2 : ℝ) : ℂ) * (a + b) - z‖ ^ 2 := by
  have h1 := norm_sub_sq_complex_b24 a z
  have h2 := norm_sub_sq_complex_b24 b z
  have h3 := norm_sub_sq_complex_b24 a b
  have h4 := norm_sub_sq_complex_b24 (((1 / 2 : ℝ) : ℂ) * (a + b)) z
  have hmid : ‖((1 / 2 : ℝ) : ℂ) * (a + b)‖ ^ 2 = (1 / 4) * ‖a + b‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; ring
  have hsum := norm_add_sq_complex_b24 a b
  have hre : (star (((1 / 2 : ℝ) : ℂ) * (a + b)) * z).re = (1 / 2) * ((star a * z).re + (star b * z).re) := by
    have hrew : star (((1 / 2 : ℝ) : ℂ) * (a + b)) * z = ((1 / 2 : ℝ) : ℂ) * (star a * z + star b * z) := by
      rw [star_mul, star_add, Complex.star_def, Complex.conj_ofReal]; ring
    rw [hrew, Complex.re_ofReal_mul, Complex.add_re]
  linarith

/-- Pointwise complex weighted CS `‖u - w‖² ≤ (5 / 4) ‖u‖² + 5 ‖w‖²` (ZERO square roots!). -/
private theorem norm_sub_sq_le_five_fourths_b24 (u w : ℂ) :
    ‖u - w‖ ^ 2 ≤ (5 / 4) * ‖u‖ ^ 2 + 5 * ‖w‖ ^ 2 := by
  have h1 := norm_sub_sq_complex_b24 u w
  have h2 := norm_add_sq_complex_b24 u ((4 : ℂ) * w)
  have h4w : ‖(4 : ℂ) * w‖ ^ 2 = 16 * ‖w‖ ^ 2 := by
    rw [norm_mul, mul_pow]; norm_num
  have hre : (star u * ((4 : ℂ) * w)).re = 4 * (star u * w).re := by
    have : star u * ((4 : ℂ) * w) = ((4 : ℝ) : ℂ) * (star u * w) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul]
  have hnn : 0 ≤ ‖u + (4 : ℂ) * w‖ ^ 2 := sq_nonneg _
  linarith

/-- Pointwise complex weighted Young inequality `‖a + b‖² ≤ (1 + t) ‖a‖² + (1 + 1 / t) ‖b‖²` (`t > 0`). -/
private theorem norm_add_sq_le_weighted_b24 (a b : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖a + b‖ ^ 2 ≤ (1 + t) * ‖a‖ ^ 2 + (1 + 1 / t) * ‖b‖ ^ 2 := by
  have htri : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have hnn1 : 0 ≤ ‖a + b‖ := norm_nonneg _
  have hnn2 : 0 ≤ ‖a‖ + ‖b‖ := by positivity
  have hsq : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := sq_le_sq' (by linarith) htri
  have hdiff : (1 + t) * ‖a‖ ^ 2 + (1 + 1 / t) * ‖b‖ ^ 2 - (‖a‖ + ‖b‖) ^ 2 =
      (t * ‖a‖ - ‖b‖) ^ 2 / t := by
    field_simp [ne_of_gt ht]; ring
  have hnn : 0 ≤ (t * ‖a‖ - ‖b‖) ^ 2 / t := by positivity
  linarith

/-- Pointwise 3-term weighted Cauchy–Schwarz inequality. -/
private theorem norm_add_three_weighted_sq_b24 (a b c : ℂ) {w1 w2 w3 : ℝ}
    (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3) :
    ‖a + b + c‖ ^ 2 ≤ (w1 + w2 + w3) * (‖a‖ ^ 2 / w1 + ‖b‖ ^ 2 / w2 + ‖c‖ ^ 2 / w3) := by
  have htri : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
    linarith [norm_add_le (a + b) c, norm_add_le a b]
  have hnn1 : 0 ≤ ‖a + b + c‖ := norm_nonneg _
  have hnn2 : 0 ≤ ‖a‖ + ‖b‖ + ‖c‖ := by positivity
  have hsq : ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 := sq_le_sq' (by linarith) htri
  have hcs : (‖a‖ + ‖b‖ + ‖c‖) ^ 2 ≤
      (w1 + w2 + w3) * (‖a‖ ^ 2 / w1 + ‖b‖ ^ 2 / w2 + ‖c‖ ^ 2 / w3) := by
    have hid : (w1 + w2 + w3) * (‖a‖ ^ 2 / w1 + ‖b‖ ^ 2 / w2 + ‖c‖ ^ 2 / w3) -
        (‖a‖ + ‖b‖ + ‖c‖) ^ 2 =
        (w1 * ‖b‖ - w2 * ‖a‖) ^ 2 / (w1 * w2) +
        (w1 * ‖c‖ - w3 * ‖a‖) ^ 2 / (w1 * w3) +
        (w2 * ‖c‖ - w3 * ‖b‖) ^ 2 / (w2 * w3) := by
      field_simp [ne_of_gt hw1, ne_of_gt hw2, ne_of_gt hw3]; ring
    have hnn : 0 ≤ (w1 * ‖b‖ - w2 * ‖a‖) ^ 2 / (w1 * w2) +
        (w1 * ‖c‖ - w3 * ‖a‖) ^ 2 / (w1 * w3) +
        (w2 * ‖c‖ - w3 * ‖b‖) ^ 2 / (w2 * w3) := by positivity
    linarith
  exact le_trans hsq hcs

private theorem norm_exp_two_mul_I_sub_one_sq_b24 (θ : ℝ) :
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

private theorem sin_ge_sin_of_mem_Icc_b24 {a b : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ Real.pi / 2)
    (hab : a ≤ b) (hb : b ≤ Real.pi - a) :
    Real.sin a ≤ Real.sin b := by
  by_cases hmid : b ≤ Real.pi / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hmid hab
  · have hb' : Real.pi - b ≤ Real.pi / 2 := by linarith
    have hab' : a ≤ Real.pi - b := by linarith
    rw [← Real.sin_pi_sub b]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hb' hab'

/-- Real-weighted Cauchy–Schwarz for `∑_i √w_i z_i` with `∑_i w_i = 1`. -/
private theorem norm_sum_sqrt_weight_sq_le_b24 {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : ι, w i = 1) (z : ι → ℂ) :
    ‖∑ i : ι, ((Real.sqrt (w i) : ℝ) : ℂ) * z i‖ ^ 2 ≤ ∑ i : ι, ‖z i‖ ^ 2 := by
  have htri : ‖∑ i : ι, ((Real.sqrt (w i) : ℝ) : ℂ) * z i‖ ≤ ∑ i : ι, Real.sqrt (w i) * ‖z i‖ := by
    calc
      ‖∑ i : ι, ((Real.sqrt (w i) : ℝ) : ℂ) * z i‖ ≤
          ∑ i : ι, ‖((Real.sqrt (w i) : ℝ) : ℂ) * z i‖ := norm_sum_le _ _
      _ = ∑ i : ι, Real.sqrt (w i) * ‖z i‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hnn1 : 0 ≤ ‖∑ i : ι, ((Real.sqrt (w i) : ℝ) : ℂ) * z i‖ := norm_nonneg _
  have hnn2 : 0 ≤ ∑ i : ι, Real.sqrt (w i) * ‖z i‖ :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hsq : ‖∑ i : ι, ((Real.sqrt (w i) : ℝ) : ℂ) * z i‖ ^ 2 ≤
      (∑ i : ι, Real.sqrt (w i) * ‖z i‖) ^ 2 := sq_le_sq' (by linarith) htri
  have hcs : (∑ i : ι, Real.sqrt (w i) * ‖z i‖) ^ 2 ≤
      (∑ i : ι, (Real.sqrt (w i)) ^ 2) * (∑ i : ι, ‖z i‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (w i)) (fun i => ‖z i‖)
  have hw_sq : ∑ i : ι, (Real.sqrt (w i)) ^ 2 = 1 := by
    have hpt : ∀ i : ι, (Real.sqrt (w i)) ^ 2 = w i := fun i => Real.sq_sqrt (hw_nn i)
    simp_rw [hpt]; exact hw_sum
  rw [hw_sq, one_mul] at hcs
  exact le_trans hsq hcs

private theorem l2NormSq_mulVec_sq_le_adj_b24 {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    (l2NormSq (Matrix.mulVec A x)) ^ 2 ≤
      l2NormSq x * l2NormSq (Matrix.mulVec A.conjTranspose (Matrix.mulVec A x)) := by
  let y := Matrix.mulVec A x
  let z := Matrix.mulVec A.conjTranspose y
  have hinner : (l2NormSq y : ℂ) = ∑ i : ι, star (x i) * z i := by
    unfold l2NormSq
    push_cast
    have hL : ∀ j : ι, (‖y j‖ : ℂ) ^ 2 = star (y j) * y j := fun j => by
      rw [mul_comm, Complex.star_def, Complex.mul_conj']
    simp_rw [hL]
    dsimp only [y, z]
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul]
    simp_rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_apply]; ring
  have hle_abs : l2NormSq y ≤ ∑ i : ι, ‖x i‖ * ‖z i‖ := by
    have hnorm : ‖(l2NormSq y : ℂ)‖ = l2NormSq y := by
      rw [Complex.norm_real, Real.norm_of_nonneg (l2NormSq_nonneg_b24 y)]
    rw [← hnorm, hinner]
    calc
      ‖∑ i : ι, star (x i) * z i‖ ≤ ∑ i : ι, ‖star (x i) * z i‖ := norm_sum_le _ _
      _ = ∑ i : ι, ‖x i‖ * ‖z i‖ := by
          refine Finset.sum_congr rfl fun i _ => by rw [norm_mul, norm_star]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : ι => ‖x i‖) (fun i : ι => ‖z i‖)
  have hsq : (l2NormSq y) ^ 2 ≤ (∑ i : ι, ‖x i‖ * ‖z i‖) ^ 2 := by
    have hsum_nn : 0 ≤ ∑ i : ι, ‖x i‖ * ‖z i‖ :=
      Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    exact sq_le_sq' (by linarith [l2NormSq_nonneg_b24 y]) hle_abs
  exact le_trans hsq hcs

private theorem l2NormSq_le_of_conjTranspose_le_b24 {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hadj : ∀ y : ι → ℂ, l2NormSq (Matrix.mulVec A.conjTranspose y) ≤ C * l2NormSq y)
    (x : ι → ℂ) :
    l2NormSq (Matrix.mulVec A x) ≤ C * l2NormSq x := by
  have hcs := l2NormSq_mulVec_sq_le_adj_b24 A x
  have hstep := hadj (Matrix.mulVec A x)
  have hmul : l2NormSq x * l2NormSq (Matrix.mulVec A.conjTranspose (Matrix.mulVec A x)) ≤
      l2NormSq x * (C * l2NormSq (Matrix.mulVec A x)) :=
    mul_le_mul_of_nonneg_left hstep (l2NormSq_nonneg_b24 x)
  have hcomb : (l2NormSq (Matrix.mulVec A x)) ^ 2 ≤
      (C * l2NormSq x) * l2NormSq (Matrix.mulVec A x) := by nlinarith
  by_cases h0 : l2NormSq (Matrix.mulVec A x) = 0
  · rw [h0]; exact mul_nonneg hC (l2NormSq_nonneg_b24 x)
  · have hpos : 0 < l2NormSq (Matrix.mulVec A x) :=
      lt_of_le_of_ne (l2NormSq_nonneg_b24 _) (Ne.symm h0)
    nlinarith

private theorem unitary_l2NormSq_isometry_b24 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U.conjTranspose * U = 1) (x : ι → ℂ) :
    l2NormSq (Matrix.mulVec U x) = l2NormSq x := by
  have hC : (l2NormSq (Matrix.mulVec U x) : ℂ) = (l2NormSq x : ℂ) := by
    unfold l2NormSq
    push_cast
    have hL : ∀ i : ι, (‖Matrix.mulVec U x i‖ : ℂ) ^ 2 =
        star (Matrix.mulVec U x i) * Matrix.mulVec U x i := fun i => by
      rw [mul_comm, Complex.star_def, Complex.mul_conj']
    have hR : ∀ i : ι, (‖x i‖ : ℂ) ^ 2 = star (x i) * x i := fun i => by
      rw [mul_comm, Complex.star_def, Complex.mul_conj']
    simp_rw [hL, hR]
    have hinner : ∑ j : ι, star (Matrix.mulVec U x j) * Matrix.mulVec U x j =
        ∑ i : ι, star (x i) * Matrix.mulVec (U.conjTranspose * U) x i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, star_sum, star_mul]
      simp_rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.conjTranspose_apply]; ring
    rw [hinner, hU, Matrix.one_mulVec]
  exact Complex.ofReal_injective hC

private theorem unitary_sub_one_le_four_b24 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : ∀ v, l2NormSq (Matrix.mulVec U v) = l2NormSq v) (v : ι → ℂ) :
    l2NormSq (Matrix.mulVec (U - 1) v) ≤ 4 * l2NormSq v := by
  have hpt : ∀ n : ι, ‖Matrix.mulVec (U - 1) v n‖ ^ 2 ≤ 2 * ‖Matrix.mulVec U v n‖ ^ 2 + 2 * ‖v n‖ ^ 2 := fun n => by
    have h1 : Matrix.mulVec (U - 1) v n = Matrix.mulVec U v n + (-v n) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, sub_eq_add_neg]
    rw [h1]
    have h2 := norm_add_sq_le_two_b24 (Matrix.mulVec U v n) (-v n)
    rwa [norm_neg] at h2
  calc
    l2NormSq (Matrix.mulVec (U - 1) v) ≤ ∑ n : ι, (2 * ‖Matrix.mulVec U v n‖ ^ 2 + 2 * ‖v n‖ ^ 2) :=
      Finset.sum_le_sum fun n _ => hpt n
    _ = 2 * l2NormSq (Matrix.mulVec U v) + 2 * l2NormSq v := by
      unfold l2NormSq; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 4 * l2NormSq v := by rw [hU v]; ring

private theorem unitary_add_one_le_four_b24 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : ∀ v, l2NormSq (Matrix.mulVec U v) = l2NormSq v) (v : ι → ℂ) :
    l2NormSq (Matrix.mulVec (U + 1) v) ≤ 4 * l2NormSq v := by
  have hpt : ∀ n : ι, ‖Matrix.mulVec (U + 1) v n‖ ^ 2 ≤ 2 * ‖Matrix.mulVec U v n‖ ^ 2 + 2 * ‖v n‖ ^ 2 := fun n => by
    have h1 : Matrix.mulVec (U + 1) v n = Matrix.mulVec U v n + v n := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
    rw [h1]
    exact norm_add_sq_le_two_b24 _ _
  calc
    l2NormSq (Matrix.mulVec (U + 1) v) ≤ ∑ n : ι, (2 * ‖Matrix.mulVec U v n‖ ^ 2 + 2 * ‖v n‖ ^ 2) :=
      Finset.sum_le_sum fun n _ => hpt n
    _ = 2 * l2NormSq (Matrix.mulVec U v) + 2 * l2NormSq v := by
      unfold l2NormSq; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 4 * l2NormSq v := by rw [hU v]; ring

/-- Unitarity of any permutation matrix `(P f)(n) = f(e n)` induced by an equivalence `e`. -/
private theorem permMat_unitary_b24 {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι ≃ ι) :
    let P : Matrix ι ι ℂ := fun n m => if m = e n then 1 else 0
    P * P.conjTranspose = 1 ∧ P.conjTranspose * P = 1 ∧ ∀ v : ι → ℂ, l2NormSq (Matrix.mulVec P v) = l2NormSq v := by
  dsimp only
  let P : Matrix ι ι ℂ := fun n m => if m = e n then 1 else 0
  have h1 : P * P.conjTranspose = 1 := by
    ext n m
    rw [Matrix.mul_apply, Finset.sum_eq_single (e n)]
    · rw [Matrix.conjTranspose_apply]
      by_cases h : n = m
      · subst h; simp [P]
      · have hne : e n ≠ e m := fun he => h (e.injective he)
        simp [P, h, hne]
    · intro k _ hk; simp [P, hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : P.conjTranspose * P = 1 := by
    ext n m
    rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm n)]
    · rw [Matrix.conjTranspose_apply]
      have hsn : e (e.symm n) = n := e.apply_symm_apply n
      by_cases h : n = m
      · subst h; simp [P, hsn]
      · have hne : m ≠ n := Ne.symm h
        simp [P, hsn, h, hne]
    · intro k _ hk
      rw [Matrix.conjTranspose_apply]
      have hne : n ≠ e k := fun he => hk (by rw [he, e.symm_apply_apply])
      simp [P, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact ⟨h1, h2, unitary_l2NormSq_isometry_b24 P h2⟩

private theorem doublingPermMat_unitary_b24 {M : ℕ} [NeZero M] (hcop2 : Nat.Coprime 2 M) :
    doublingPermMat M * (doublingPermMat M).conjTranspose = 1 ∧
    (doublingPermMat M).conjTranspose * doublingPermMat M = 1 ∧
    ∀ v : ZMod M → ℂ, l2NormSq (Matrix.mulVec (doublingPermMat M) v) = l2NormSq v := by
  rcases isUnit_natCast_of_coprime_b24 hcop2 with ⟨u2, hu2⟩
  let e : ZMod M ≃ ZMod M :=
    { toFun := fun n => (u2 : ZMod M) * n
      invFun := fun n => ((u2⁻¹ : (ZMod M)ˣ) : ZMod M) * n
      left_inv := fun n => by dsimp only; rw [← mul_assoc, Units.inv_mul, one_mul]
      right_inv := fun n => by dsimp only; rw [← mul_assoc, Units.mul_inv, one_mul] }
  have h2_eq : (u2 : ZMod M) = 2 := by simpa using hu2
  have hP : doublingPermMat M = fun n m => if m = e n then 1 else 0 := by
    ext n m; unfold doublingPermMat; change (if m = 2 * n then 1 else 0) = if m = (u2 : ZMod M) * n then 1 else 0
    rw [h2_eq]
  rw [hP]
  exact permMat_unitary_b24 e

private theorem oddBranchPermMat_unitary_b24 {p M : ℕ} [NeZero M] (hcop : Nat.Coprime M (2 * p)) (c : ℤ) :
    oddBranchPermMat p M c * (oddBranchPermMat p M c).conjTranspose = 1 ∧
    (oddBranchPermMat p M c).conjTranspose * oddBranchPermMat p M c = 1 ∧
    ∀ v : ZMod M → ℂ, l2NormSq (Matrix.mulVec (oddBranchPermMat p M c) v) = l2NormSq v := by
  have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop).1.symm
  have hcopP : Nat.Coprime p M := (Nat.coprime_mul_iff_right.1 hcop).2.symm
  rcases isUnit_natCast_of_coprime_b24 hcop2 with ⟨u2, hu2⟩
  rcases isUnit_natCast_of_coprime_b24 hcopP with ⟨up, hup⟩
  let e : ZMod M ≃ ZMod M :=
    { toFun := fun n => ((up⁻¹ : (ZMod M)ˣ) : ZMod M) * ((u2 : ZMod M) * n - (c : ZMod M))
      invFun := fun m => ((u2⁻¹ : (ZMod M)ˣ) : ZMod M) * ((up : ZMod M) * m + (c : ZMod M))
      left_inv := fun n => by
        dsimp only
        rw [← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel, ← mul_assoc, Units.inv_mul, one_mul]
      right_inv := fun m => by
        dsimp only
        rw [← mul_assoc, Units.mul_inv, one_mul, add_sub_cancel_right, ← mul_assoc, Units.inv_mul, one_mul] }
  have h2_eq : (u2 : ZMod M) = 2 := by simpa using hu2
  have hpinv : (p : ZMod M)⁻¹ = ((up⁻¹ : (ZMod M)ˣ) : ZMod M) := by
    rw [← hup]; exact ZMod.inv_coe_unit up
  have hP : oddBranchPermMat p M c = fun n m => if m = e n then 1 else 0 := by
    ext n m; unfold oddBranchPermMat
    change (if m = (p : ZMod M)⁻¹ * (2 * n - (c : ZMod M)) then 1 else 0) =
      if m = ((up⁻¹ : (ZMod M)ˣ) : ZMod M) * ((u2 : ZMod M) * n - (c : ZMod M)) then 1 else 0
    rw [h2_eq, hpinv]
  rw [hP]
  exact permMat_unitary_b24 e

private theorem leftUnitV_rightUnitW_unitary_b24 {p M : ℕ} [NeZero M]
    (hcop : Nat.Coprime M (2 * p)) (c : ℤ) {φ : ℂ} (hφ : ‖φ‖ = 1) :
    let V := leftUnitV p M c φ
    let W := rightUnitW p M c φ
    (V * V.conjTranspose = 1 ∧ V.conjTranspose * V = 1 ∧ ∀ v, l2NormSq (Matrix.mulVec V v) = l2NormSq v) ∧
    (W * W.conjTranspose = 1 ∧ W.conjTranspose * W = 1 ∧ ∀ v, l2NormSq (Matrix.mulVec W v) = l2NormSq v) := by
  dsimp only
  have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop).1.symm
  have hU2 := doublingPermMat_unitary_b24 hcop2
  have hUo := oddBranchPermMat_unitary_b24 hcop c
  have hφ_mul : φ * star φ = 1 := by rw [Complex.star_def, Complex.mul_conj', hφ]; norm_num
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
  exact ⟨⟨hV1, hV2, unitary_l2NormSq_isometry_b24 _ hV2⟩,
    ⟨hW1, hW2, unitary_l2NormSq_isometry_b24 _ hW2⟩⟩

private theorem symmMarkovSMat_entry_b24 {p L M : ℕ} [NeZero L] [NeZero M]
    (hp : 1 ≤ p) (hL : 2 ≤ L) (c : ℤ) (φ : ℂ) (u w : Fin L) (n m : ZMod M) :
    symmMarkovSMat p L M c φ (u, n) (w, m) =
      (if u.val = 0 then
        (if w.val = L - 1 then (Real.sqrt (geomWeight p (L + 1)) : ℂ) * doublingPermMat M n m else 0) +
          ((Real.sqrt (geomWeight p w.val) / ((p : ℝ) + 1) : ℝ) : ℂ) * (φ * oddBranchPermMat p M c n m)
       else
        if w.val = u.val - 1 then (Real.sqrt (geomWeight p 1) : ℂ) * doublingPermMat M n m else 0) := by
  have hZpos : 0 < geomNormZ p L := geomNormZ_pos_b24 hp (by omega)
  have hZne : Real.sqrt (geomNormZ p L) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hZpos)
  have hgw_pos : ∀ t : ℕ, 0 < geomWeight p t := fun t => geomWeight_pos_b24 hp t
  unfold symmMarkovSMat markovOpQMat piFiber
  have hratio : Real.sqrt (geomWeight p u.val / geomNormZ p L) /
      Real.sqrt (geomWeight p w.val / geomNormZ p L) =
      Real.sqrt (geomWeight p u.val) / Real.sqrt (geomWeight p w.val) := by
    rw [Real.sqrt_div (le_of_lt (hgw_pos u.val)), Real.sqrt_div (le_of_lt (hgw_pos w.val))]
    field_simp [hZne]
  rw [hratio]
  by_cases hu : u.val = 0
  · simp only [hu, ↓reduceIte]
    have hq0 : geomWeight p 0 = 1 := by simp [geomWeight]
    rw [hq0, Real.sqrt_one, mul_add]
    congr 1
    · by_cases hw : w.val = L - 1
      · simp only [hw, ↓reduceIte]
        have hcoef : (1 / Real.sqrt (geomWeight p (L - 1))) * geomWeight p L =
            Real.sqrt (geomWeight p (L + 1)) := by
          have hpos : 0 < Real.sqrt (geomWeight p (L - 1)) := Real.sqrt_pos.2 (hgw_pos (L - 1))
          rw [div_mul_eq_mul_div, one_mul, div_eq_iff (ne_of_gt hpos)]
          rw [← Real.sqrt_mul (le_of_lt (hgw_pos (L + 1)))]
          have h2L : geomWeight p (L + 1) * geomWeight p (L - 1) = (geomWeight p L) ^ 2 := by
            unfold geomWeight; rw [← pow_add, ← pow_mul]; congr 1; omega
          rw [h2L, Real.sqrt_sq (le_of_lt (hgw_pos L))]
        have hcoefC : ((1 / Real.sqrt (geomWeight p (L - 1)) : ℝ) : ℂ) * (geomWeight p L : ℂ) =
            (Real.sqrt (geomWeight p (L + 1)) : ℂ) := by exact_mod_cast hcoef
        rw [← mul_assoc, hcoefC]
      · simp [hw]
    · have hcoef : (1 / Real.sqrt (geomWeight p w.val)) * geomWeight p w.val =
          Real.sqrt (geomWeight p w.val) := by
        have hpos : 0 < Real.sqrt (geomWeight p w.val) := Real.sqrt_pos.2 (hgw_pos w.val)
        rw [div_mul_eq_mul_div, one_mul, div_eq_iff (ne_of_gt hpos), Real.mul_self_sqrt (le_of_lt (hgw_pos w.val))]
      have hcoefC : ((1 / Real.sqrt (geomWeight p w.val) : ℝ) : ℂ) * (geomWeight p w.val : ℂ) =
          (Real.sqrt (geomWeight p w.val) : ℂ) := by exact_mod_cast hcoef
      push_cast
      have hrew : (1 / (Real.sqrt (geomWeight p w.val) : ℂ)) *
            (φ / ((p : ℂ) + 1) * (geomWeight p w.val : ℂ) * oddBranchPermMat p M c n m) =
          (((1 / Real.sqrt (geomWeight p w.val) : ℝ) : ℂ) * (geomWeight p w.val : ℂ)) / ((p : ℂ) + 1) *
            (φ * oddBranchPermMat p M c n m) := by push_cast; ring
      rw [hrew, hcoefC]
  · simp only [hu, ↓reduceIte]
    by_cases hw : w.val = u.val - 1
    · simp only [hw, ↓reduceIte]
      have hcoef : Real.sqrt (geomWeight p u.val) / Real.sqrt (geomWeight p (u.val - 1)) =
          Real.sqrt (geomWeight p 1) := by
        have hpos : 0 < Real.sqrt (geomWeight p (u.val - 1)) := Real.sqrt_pos.2 (hgw_pos (u.val - 1))
        rw [div_eq_iff (ne_of_gt hpos), ← Real.sqrt_mul (le_of_lt (hgw_pos 1)), geomWeight_add_b24]
        congr 2; omega
      have hcoefC : ((Real.sqrt (geomWeight p u.val) / Real.sqrt (geomWeight p (u.val - 1)) : ℝ) : ℂ) =
          (Real.sqrt (geomWeight p 1) : ℂ) := by exact_mod_cast hcoef
      rw [hcoefC]
    · simp [hw]

/-- Exact `D_{√π}` intertwining between `symmMarkovSMat` and `markovOpQMat`. -/
private theorem symmMarkovSMat_mulVec_sqrtPi_b24 {p L M : ℕ} [NeZero L] [NeZero M]
    (hp : 1 ≤ p) (hL : 1 ≤ L) (c : ℤ) (φ : ℂ) (f : Fin L × ZMod M → ℂ) :
    Matrix.mulVec (symmMarkovSMat p L M c φ) (fun x => ((sqrtPiVec p L x.1 : ℝ) : ℂ) * f x) =
      fun x => ((sqrtPiVec p L x.1 : ℝ) : ℂ) * Matrix.mulVec (markovOpQMat p L M c φ) f x := by
  ext ⟨j, n⟩
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨k, m⟩ _ => ?_
  unfold symmMarkovSMat sqrtPiVec
  have hk_ne : ((Real.sqrt (piFiber p L k) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (ne_of_gt (Real.sqrt_pos.2 (piFiber_pos_b24 hp hL k)))
  push_cast; field_simp [hk_ne]

private theorem l2NormSq_sqrtPi_eq_l2PiNormSq_b24 {p L M : ℕ} [NeZero L] [NeZero M]
    (hp : 1 ≤ p) (hL : 1 ≤ L) (f : Fin L × ZMod M → ℂ) :
    l2NormSq (fun x => ((sqrtPiVec p L x.1 : ℝ) : ℂ) * f x) = l2PiNormSq p L M f := by
  unfold l2NormSq l2PiNormSq
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [norm_mul, mul_pow, Complex.norm_real]
  unfold sqrtPiVec
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (le_of_lt (piFiber_pos_b24 hp hL x.1))]

/-- Exact Left Sum-of-Squares identity for `‖x‖₂² - ‖S(φ)ᴴ x‖₂²` (ZERO eigenvalues, ZERO SVD!). -/
private theorem left_sos_identity_b24 {p L M : ℕ} [NeZero L] [NeZero M]
    (hp : 1 ≤ p) (hL : 2 ≤ L) (hcop : Nat.Coprime M (2 * p)) (c : ℤ) {φ : ℂ} (hφ : ‖φ‖ = 1)
    (x : Fin L × ZMod M → ℂ) :
    let r0 : Fin L := ⟨0, NeZero.pos L⟩
    let V := leftUnitV p M c φ
    let xSlice : Fin L → (ZMod M → ℂ) := fun j n => x (j, n)
    l2NormSq x - l2NormSq (Matrix.mulVec (symmMarkovSMat p L M c φ).conjTranspose x) =
      (1 / ((p : ℝ) + 1)) * (∑ j : {i : Fin L // i.val ≠ 0},
        l2NormSq (xSlice j.val - ((Real.sqrt (geomWeight p j.val.val) : ℝ) : ℂ) •
          Matrix.mulVec V.conjTranspose (xSlice r0))) +
      (geomWeight p L / ((p : ℝ) + 1)) * l2NormSq (Matrix.mulVec (V - 1) (xSlice r0)) := by
  dsimp only
  have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop).1.symm
  have hU2 := doublingPermMat_unitary_b24 hcop2
  have hVW := leftUnitV_rightUnitW_unitary_b24 hcop c hφ
  have hgw_pos : ∀ t : ℕ, 0 < geomWeight p t := fun t => geomWeight_pos_b24 hp t
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hp1_ne : (p : ℝ) + 1 ≠ 0 := ne_of_gt hp1_pos
  let r0 : Fin L := ⟨0, NeZero.pos L⟩
  let V := leftUnitV p M c φ
  let xSlice : Fin L → (ZMod M → ℂ) := fun j n => x (j, n)
  let y : Fin L × ZMod M → ℂ := fun a =>
    Matrix.mulVec (doublingPermMat M)
      (fun n => Matrix.mulVec (symmMarkovSMat p L M c φ).conjTranspose x (a.1, n)) a.2
  have hy_norm : l2NormSq y = l2NormSq (Matrix.mulVec (symmMarkovSMat p L M c φ).conjTranspose x) := by
    have hsplit1 : l2NormSq y = ∑ k : Fin L, l2NormSq (fun n => y (k, n)) := by
      unfold l2NormSq; rw [Fintype.sum_prod_type]
    have hsplit2 : l2NormSq (Matrix.mulVec (symmMarkovSMat p L M c φ).conjTranspose x) =
        ∑ k : Fin L, l2NormSq (fun n => Matrix.mulVec (symmMarkovSMat p L M c φ).conjTranspose x (k, n)) := by
      unfold l2NormSq; rw [Fintype.sum_prod_type]
    rw [hsplit1, hsplit2]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact hU2.2.2 (fun n => Matrix.mulVec (symmMarkovSMat p L M c φ).conjTranspose x (k, n))
  have hy_val : ∀ k : Fin L,
      (fun n => y (k, n)) =
        (if h : k.val = L - 1 then
          ((Real.sqrt (geomWeight p (L + 1)) : ℝ) : ℂ) • xSlice r0
         else
          ((Real.sqrt (geomWeight p 1) : ℝ) : ℂ) • xSlice ⟨k.val + 1, by have := k.isLt; omega⟩) +
        ((Real.sqrt (geomWeight p k.val) / ((p : ℝ) + 1) : ℝ) : ℂ) •
          Matrix.mulVec V.conjTranspose (xSlice r0) := by
    intro k; ext n
    have hU2_S : ∀ (u : Fin L) (m : ZMod M),
        ∑ a : ZMod M, doublingPermMat M n a * star (symmMarkovSMat p L M c φ (u, m) (k, a)) =
          if u.val = 0 then
            (if k.val = L - 1 then (Real.sqrt (geomWeight p (L + 1)) : ℂ) * (if m = n then 1 else 0) else 0) +
              ((Real.sqrt (geomWeight p k.val) / ((p : ℝ) + 1) : ℝ) : ℂ) * V.conjTranspose n m
          else
            if k.val = u.val - 1 then (Real.sqrt (geomWeight p 1) : ℂ) * (if m = n then 1 else 0) else 0 := by
      intro u m
      have hU2_U2 : ∑ a : ZMod M, doublingPermMat M n a * star (doublingPermMat M m a) =
          if m = n then 1 else 0 := by
        have h1 := congrFun (congrFun hU2.1 n) m
        rw [Matrix.mul_apply] at h1
        have h1' : ∑ a : ZMod M, doublingPermMat M n a * star (doublingPermMat M m a) =
            (1 : Matrix (ZMod M) (ZMod M) ℂ) n m := by
          simpa only [Matrix.conjTranspose_apply] using h1
        rw [h1', Matrix.one_apply]
        by_cases h : m = n
        · subst h; simp
        · simp [h, Ne.symm h]
      have hU2_Uo : ∑ a : ZMod M, doublingPermMat M n a * star (φ * oddBranchPermMat p M c m a) =
          V.conjTranspose n m := by
        have h1 : V.conjTranspose = star φ • (doublingPermMat M * (oddBranchPermMat p M c).conjTranspose) := by
          dsimp only [V]; unfold leftUnitV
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
        rw [symmMarkovSMat_entry_b24 hp hL c φ u k m a]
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
      (fun _ _ => rfl)
  have hVh_iso : l2NormSq (Matrix.mulVec V.conjTranspose (xSlice r0)) = l2NormSq (xSlice r0) :=
    unitary_l2NormSq_isometry_b24 V.conjTranspose (by rw [Matrix.conjTranspose_conjTranspose]; exact hVW.1.1) (xSlice r0)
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
      rw [norm_add_sq_complex_b24]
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
        rw [norm_sub_sq_complex_b24]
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
        rw [norm_add_sq_complex_b24]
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
            rw [← mul_div_assoc, ← Real.sqrt_mul (le_of_lt (hgw_pos 1)), geomWeight_add_b24]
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
  have hVx0 : l2NormSq (Matrix.mulVec (V - 1) (xSlice r0)) =
      2 * l2NormSq (xSlice r0) -
        2 * (∑ n : ZMod M, (star (xSlice r0 n) * Matrix.mulVec V.conjTranspose (xSlice r0) n).re) := by
    have heq_vec : Matrix.mulVec V.conjTranspose (Matrix.mulVec (V - 1) (xSlice r0)) =
        xSlice r0 - Matrix.mulVec V.conjTranspose (xSlice r0) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_sub, hVW.1.2.1, Matrix.mul_one, Matrix.sub_mulVec, Matrix.one_mulVec]
    have hnorm_eq : l2NormSq (Matrix.mulVec (V - 1) (xSlice r0)) =
        l2NormSq (xSlice r0 - Matrix.mulVec V.conjTranspose (xSlice r0)) := by
      rw [← heq_vec]
      exact (unitary_l2NormSq_isometry_b24 V.conjTranspose
        (by rw [Matrix.conjTranspose_conjTranspose]; exact hVW.1.1)
        (Matrix.mulVec (V - 1) (xSlice r0))).symm
    rw [hnorm_eq]
    conv_lhs => unfold l2NormSq
    have hpt : ∀ n : ZMod M,
        ‖(xSlice r0 - Matrix.mulVec V.conjTranspose (xSlice r0)) n‖ ^ 2 =
          ‖xSlice r0 n‖ ^ 2 + ‖Matrix.mulVec V.conjTranspose (xSlice r0) n‖ ^ 2 -
          2 * (star (xSlice r0 n) * Matrix.mulVec V.conjTranspose (xSlice r0) n).re := fun n =>
      norm_sub_sq_complex_b24 _ _
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    change l2NormSq (xSlice r0) + l2NormSq (Matrix.mulVec V.conjTranspose (xSlice r0)) - _ = _
    rw [hVh_iso]; ring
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
  have hsum_j1 : ∑ j : {i : Fin L // i.val ≠ 0}, geomWeight p j.val.val =
      ((p : ℝ) + 1) * (1 - geomWeight p L) - 1 := by
    have hZ : ∑ i : Fin L, geomWeight p i.val = ((p : ℝ) + 1) * (1 - geomWeight p L) :=
      geomNormZ_eq_b24 p L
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
      geomNormZ_eq_b24 p L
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
    have := geomWeight_add_b24 p 1 L
    unfold geomWeight at this ⊢; rw [pow_one] at this; rw [show L + 1 = 1 + L by omega]; exact this.symm
  have hcoef_id :
      1 - (geomWeight p (L + 1) + geomWeight p (L - 1) / ((p : ℝ) + 1) ^ 2) -
        ((((p : ℝ) + 1) * (1 - geomWeight p L) - 1) / ((p : ℝ) + 1) +
         (((p : ℝ) + 1) * (1 - geomWeight p L) - geomWeight p (L - 1)) / ((p : ℝ) + 1) ^ 2) =
      2 * (geomWeight p L / ((p : ℝ) + 1)) := by
    rw [hqL1]; field_simp [hp1_ne]; ring
  linear_combination l2NormSq (xSlice r0) * hcoef_id

/-- Exact Right Sum-of-Squares identity for `‖x‖₂² - ‖S(φ) x‖₂²` (ZERO eigenvalues, ZERO SVD!). -/
private theorem right_sos_identity_b24 {p L M : ℕ} [NeZero L] [NeZero M]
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
  have hU2 := doublingPermMat_unitary_b24 hcop2
  have hVW := leftUnitV_rightUnitW_unitary_b24 hcop c hφ
  have hgw_pos : ∀ t : ℕ, 0 < geomWeight p t := fun t => geomWeight_pos_b24 hp t
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hp1_ne : (p : ℝ) + 1 ≠ 0 := ne_of_gt hp1_pos
  let W := rightUnitW p M c φ
  let q : ℝ := geomWeight p 1
  let s : ℝ := 1 - geomWeight p (L - 1)
  have hs_pos : 0 < s := sub_pos.2 (geomWeight_lt_one_b24 hp (by omega))
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hqL1_pos : 0 < geomWeight p (L - 1) := hgw_pos (L - 1)
  have hqL1_ne : geomWeight p (L - 1) ≠ 0 := ne_of_gt hqL1_pos
  have h1q : 1 - q = 1 / ((p : ℝ) + 1) := by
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
  let z : Fin L × ZMod M → ℂ := fun a =>
    Matrix.mulVec (doublingPermMat M).conjTranspose
      (fun n => Matrix.mulVec (symmMarkovSMat p L M c φ) x (a.1, n)) a.2
  have hz_norm : l2NormSq z = l2NormSq (Matrix.mulVec (symmMarkovSMat p L M c φ) x) := by
    have hsplit1 : l2NormSq z = ∑ j : Fin L, l2NormSq (fun n => z (j, n)) := by
      unfold l2NormSq; rw [Fintype.sum_prod_type]
    have hsplit2 : l2NormSq (Matrix.mulVec (symmMarkovSMat p L M c φ) x) =
        ∑ j : Fin L, l2NormSq (fun n => Matrix.mulVec (symmMarkovSMat p L M c φ) x (j, n)) := by
      unfold l2NormSq; rw [Fintype.sum_prod_type]
    rw [hsplit1, hsplit2]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact unitary_l2NormSq_isometry_b24 (doublingPermMat M).conjTranspose
      (by rw [Matrix.conjTranspose_conjTranspose]; exact hU2.1)
      (fun n => Matrix.mulVec (symmMarkovSMat p L M c φ) x (j, n))
  have hz_0 : (fun n => z (r0, n)) =
      Matrix.mulVec Aw (xSlice kLast) + ((Real.sqrt (1 / ((p : ℝ) + 1)) : ℝ) : ℂ) • u := by
    ext n
    have hU2h_S : ∀ (k : Fin L) (m : ZMod M),
        ∑ a : ZMod M, (doublingPermMat M).conjTranspose n a * symmMarkovSMat p L M c φ (r0, a) (k, m) =
          (if k.val = L - 1 then (Real.sqrt (geomWeight p (L + 1)) : ℂ) * (if n = m then 1 else 0) else 0) +
          ((Real.sqrt (geomWeight p k.val) / ((p : ℝ) + 1) : ℝ) : ℂ) * W n m := by
      intro k m
      have hU2h_U2 : ∑ a : ZMod M, (doublingPermMat M).conjTranspose n a * doublingPermMat M a m =
          if n = m then 1 else 0 := by
        have h1 := congrFun (congrFun hU2.2.1 n) m
        rw [Matrix.mul_apply, Matrix.one_apply] at h1; exact h1
      have hU2h_Uo : ∑ a : ZMod M, (doublingPermMat M).conjTranspose n a * (φ * oddBranchPermMat p M c a m) =
          W n m := by
        dsimp only [W]; unfold rightUnitW
        rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      have hterm : ∀ a : ZMod M,
          (doublingPermMat M).conjTranspose n a * symmMarkovSMat p L M c φ (r0, a) (k, m) =
            (if k.val = L - 1 then (Real.sqrt (geomWeight p (L + 1)) : ℂ) *
              ((doublingPermMat M).conjTranspose n a * doublingPermMat M a m) else 0) +
            ((Real.sqrt (geomWeight p k.val) / ((p : ℝ) + 1) : ℝ) : ℂ) *
              ((doublingPermMat M).conjTranspose n a * (φ * oddBranchPermMat p M c a m)) := fun a => by
        rw [symmMarkovSMat_entry_b24 hp hL c φ r0 k a m]
        simp only [r0, ↓reduceIte, mul_add]
        congr 1
        · by_cases hk : k.val = L - 1 <;> simp [hk]; ring
        · ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hU2h_Uo]
      congr 1
      by_cases hk : k.val = L - 1
      · simp only [hk, ↓reduceIte, ← Finset.mul_sum, hU2h_U2]
      · simp [hk]
    have hexp_z : z (r0, n) =
        ∑ k : Fin L, ∑ m : ZMod M,
          (∑ a : ZMod M, (doublingPermMat M).conjTranspose n a * symmMarkovSMat p L M c φ (r0, a) (k, m)) * x (k, m) := by
      dsimp only [z]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hexp_z]
    simp_rw [hU2h_S]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kLast)]
    have hlast :
        ∑ m : ZMod M, ((if kLast.val = L - 1 then (Real.sqrt (geomWeight p (L + 1)) : ℂ) * (if n = m then 1 else 0) else 0) +
            ((Real.sqrt (geomWeight p kLast.val) / ((p : ℝ) + 1) : ℝ) : ℂ) * W n m) * x (kLast, m) =
          Matrix.mulVec Aw (xSlice kLast) n := by
      simp only [kLast, ↓reduceIte, add_mul, Finset.sum_add_distrib]
      have h1 : ∑ m : ZMod M, (Real.sqrt (geomWeight p (L + 1)) : ℂ) * (if n = m then 1 else 0) * x (kLast, m) =
          (Real.sqrt (geomWeight p (L + 1)) : ℂ) * xSlice kLast n := by
        rw [Finset.sum_eq_single n]
        · simp [xSlice]
        · intro m _ hmn; simp [Ne.symm hmn]
        · intro h; exact absurd (Finset.mem_univ n) h
      have h2 : ∑ m : ZMod M, ((Real.sqrt (geomWeight p (L - 1)) / ((p : ℝ) + 1) : ℝ) : ℂ) * W n m * x (kLast, m) =
          ((Real.sqrt (geomWeight p (L - 1)) / ((p : ℝ) + 1) : ℝ) : ℂ) * Matrix.mulVec W (xSlice kLast) n := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, xSlice]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [h1, h2]
      dsimp only [Aw]
      simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      have hsqL1 : Real.sqrt (geomWeight p (L + 1)) = Real.sqrt (geomWeight p (L - 1)) * q := by
        have h1 : geomWeight p (L + 1) = geomWeight p (L - 1) * q ^ 2 := by
          dsimp only [q]; unfold geomWeight; rw [← pow_mul, ← pow_add]; congr 1; omega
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
          rw [symmMarkovSMat_entry_b24 hp hL c φ j.val kPrev a m]
          simp only [j.property, ↓reduceIte, kPrev]; ring
        · intro k _ hk
          have hkv : k.val ≠ j.val.val - 1 := fun h => hk (Fin.ext h)
          refine Finset.sum_eq_zero fun m _ => ?_
          rw [symmMarkovSMat_entry_b24 hp hL c φ j.val k a m]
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
  have hα_sq_sum : ∑ k : Fin (L - 1), (α k) ^ 2 = s := by
    have hterm : ∀ k : Fin (L - 1), (α k) ^ 2 = geomWeight p k.val / ((p : ℝ) + 1) := fun k =>
      Real.sq_sqrt (div_nonneg (le_of_lt (hgw_pos k.val)) (le_of_lt hp1_pos))
    simp_rw [hterm, div_eq_mul_inv, ← Finset.sum_mul]
    have hZ : ∑ k : Fin (L - 1), geomWeight p k.val = ((p : ℝ) + 1) * (1 - geomWeight p (L - 1)) :=
      geomNormZ_eq_b24 p (L - 1)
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
        rw [norm_sub_sq_complex_b24]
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
      rw [norm_add_sq_complex_b24, hWsub, norm_sub_sq_complex_b24]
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
      rw [norm_add_sq_complex_b24]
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
      rw [norm_sub_sq_complex_b24]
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

private theorem left_arrowhead_psd_b24 {p L M : ℕ} [NeZero L] [NeZero M]
    (hp : 2 ≤ p) (hL : 2 ≤ L) (hcop : Nat.Coprime M (2 * p)) (c : ℤ) {φ : ℂ} (hφ : ‖φ‖ = 1)
    (x : Fin L × ZMod M → ℂ) :
    arrowheadPsdConst p L * (∑ j : Fin L, l2NormSq (Matrix.mulVec (leftUnitV p M c φ - 1) (fun n => x (j, n)))) ≤
      l2NormSq x - l2NormSq (Matrix.mulVec (symmMarkovSMat p L M c φ).conjTranspose x) := by
  have hVW := leftUnitV_rightUnitW_unitary_b24 hcop c hφ
  have hgw_pos : ∀ t : ℕ, 0 < geomWeight p t := fun t => geomWeight_pos_b24 (by omega) t
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hp1_ne : (p : ℝ) + 1 ≠ 0 := ne_of_gt hp1_pos
  let V := leftUnitV p M c φ
  let cop := arrowheadPsdConst p L
  have hcop_pos : 0 < cop := by
    dsimp only [cop]; unfold arrowheadPsdConst; exact div_pos (hgw_pos L) (by positivity)
  rw [left_sos_identity_b24 (by omega) hL hcop c hφ x]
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
      simp only [Pi.add_apply]
      calc
        ∑ n : ZMod M, ‖Matrix.mulVec (V - 1) d_j n +
            (((Real.sqrt (geomWeight p j.val.val) : ℝ) : ℂ) •
              Matrix.mulVec V.conjTranspose (Matrix.mulVec (V - 1) (xSlice r0))) n‖ ^ 2 ≤
            ∑ n : ZMod M, (2 * ‖Matrix.mulVec (V - 1) d_j n‖ ^ 2 +
              2 * ‖(((Real.sqrt (geomWeight p j.val.val) : ℝ) : ℂ) •
                Matrix.mulVec V.conjTranspose (Matrix.mulVec (V - 1) (xSlice r0))) n‖ ^ 2) :=
          Finset.sum_le_sum fun n _ => norm_add_sq_le_two_b24 _ _
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hterm1 : l2NormSq (Matrix.mulVec (V - 1) d_j) ≤ 4 * l2NormSq d_j :=
      unitary_sub_one_le_four_b24 V hVW.1.2.2 d_j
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
      exact unitary_l2NormSq_isometry_b24 V.conjTranspose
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
      geomNormZ_eq_b24 p L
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
    Finset.sum_nonneg fun _ _ => l2NormSq_nonneg_b24 _
  have hnn2 : 0 ≤ l2NormSq (Matrix.mulVec (V - 1) (xSlice r0)) := l2NormSq_nonneg_b24 _
  have hstep := mul_le_mul_of_nonneg_left hsum_bound (le_of_lt hcop_pos)
  nlinarith [mul_le_mul_of_nonneg_right hc1 hnn1, mul_le_mul_of_nonneg_right hc2 hnn2]

private theorem right_arrowhead_psd_b24 {p L M : ℕ} [NeZero L] [NeZero M]
    (hp : 2 ≤ p) (hL : 2 ≤ L) (hcop : Nat.Coprime M (2 * p)) (c : ℤ) {φ : ℂ} (hφ : ‖φ‖ = 1)
    (x : Fin L × ZMod M → ℂ) :
    arrowheadPsdConst p L * (∑ j : Fin L, l2NormSq (Matrix.mulVec (rightUnitW p M c φ - 1) (fun n => x (j, n)))) ≤
      l2NormSq x - l2NormSq (Matrix.mulVec (symmMarkovSMat p L M c φ) x) := by
  have hVW := leftUnitV_rightUnitW_unitary_b24 hcop c hφ
  have hgw_pos : ∀ t : ℕ, 0 < geomWeight p t := fun t => geomWeight_pos_b24 (by omega) t
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hp1_ne : (p : ℝ) + 1 ≠ 0 := ne_of_gt hp1_pos
  let W := rightUnitW p M c φ
  let cop := arrowheadPsdConst p L
  have hcop_pos : 0 < cop := by
    dsimp only [cop]; unfold arrowheadPsdConst; exact div_pos (hgw_pos L) (by positivity)
  rw [right_sos_identity_b24 (by omega) hL hcop c hφ x]
  let q : ℝ := geomWeight p 1
  let r : ℝ := 1 / ((p : ℝ) + 1)
  let t : ℝ := geomWeight p (L - 1)
  let s : ℝ := 1 - t
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hq_pos : 0 < q := hgw_pos 1
  have ht_pos : 0 < t := hgw_pos (L - 1)
  have hs_pos : 0 < s := sub_pos.2 (geomWeight_lt_one_b24 (by omega) (by omega))
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hq_add_r : q + r = 1 := by
    dsimp only [q, r]; unfold geomWeight; rw [pow_one]; field_simp [hp1_ne]
  have hqL_eq : geomWeight p L = q * t := by
    dsimp only [q, t]; rw [geomWeight_add_b24]; congr 1; omega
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
  let w1 : ℝ := 2 * q * t * r
  let w2 : ℝ := 2 * q * r
  let w3 : ℝ := s / (2 - t * r)
  have hden_pos : 0 < 2 - t * r := by
    have ht1 : t < 1 := geomWeight_lt_one_b24 (by omega) (by omega)
    have hp0 : (0 : ℝ) < (p : ℝ) := by positivity
    have hr1 : r < 1 := by dsimp only [r]; rw [div_lt_one hp1_pos]; linarith
    nlinarith
  have hw1_pos : 0 < w1 := by positivity
  have hw2_pos : 0 < w2 := by positivity
  have hw3_pos : 0 < w3 := div_pos hs_pos hden_pos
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
        have h1 := norm_add_three_weighted_sq_b24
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
        _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hb1 : l2NormSq (Matrix.mulVec (W - 1) (zk k)) ≤ 4 * l2NormSq (zk k) :=
      unitary_sub_one_le_four_b24 W hVW.2.2.2 (zk k)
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
      exact mul_le_mul_of_nonneg_left (unitary_sub_one_le_four_b24 W hVW.2.2.2 wRes) (by positivity)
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
  have hα_sq_sum : ∑ k : Fin (L - 1), (α k) ^ 2 = s := by
    have hterm : ∀ k : Fin (L - 1), (α k) ^ 2 = geomWeight p k.val / ((p : ℝ) + 1) := fun k =>
      Real.sq_sqrt (div_nonneg (le_of_lt (hgw_pos k.val)) (le_of_lt hp1_pos))
    simp_rw [hterm, div_eq_mul_inv, ← Finset.sum_mul]
    have hZ : ∑ k : Fin (L - 1), geomWeight p k.val = ((p : ℝ) + 1) * (1 - geomWeight p (L - 1)) :=
      geomNormZ_eq_b24 p (L - 1)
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
      (fun _ _ => rfl)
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
  have hm1 : cop * (4 / w1) = r := by
    rw [hcop_eq]; dsimp only [w1]
    field_simp [ne_of_gt hq_pos, ne_of_gt ht_pos, ne_of_gt hr_pos]; ring
  have hm2 : cop * (4 / (s * w2)) = t / (s * ((p : ℝ) + 1)) := by
    rw [hcop_eq]; dsimp only [w2, r]
    field_simp [hs_ne, ne_of_gt hq_pos, hp1_ne]; ring
  have hm3 : cop * (1 + s / (t * r * w3)) = q * r := by
    rw [hcop_eq]; dsimp only [w3]
    field_simp [hs_ne, ne_of_gt ht_pos, ne_of_gt hr_pos, ne_of_gt hden_pos]; ring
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

private theorem symmMarkovSMat_contraction_b24 {p L M : ℕ} [NeZero L] [NeZero M]
    (hp : 2 ≤ p) (hL : 2 ≤ L) (hcop : Nat.Coprime M (2 * p)) (c : ℤ) {φ : ℂ} (hφ : ‖φ‖ = 1)
    (x : Fin L × ZMod M → ℂ) :
    l2NormSq (Matrix.mulVec (symmMarkovSMat p L M c φ) x) ≤ l2NormSq x := by
  have h1 := right_arrowhead_psd_b24 hp hL hcop c hφ x
  have hcop_pos : 0 < arrowheadPsdConst p L := by
    unfold arrowheadPsdConst; exact div_pos (geomWeight_pos_b24 (by omega) L) (by positivity)
  have hnn : 0 ≤ arrowheadPsdConst p L *
      ∑ j : Fin L, l2NormSq (Matrix.mulVec (rightUnitW p M c φ - 1) (fun n => x (j, n))) :=
    mul_nonneg (le_of_lt hcop_pos) (Finset.sum_nonneg fun _ _ => l2NormSq_nonneg_b24 _)
  linarith

/-- Helper: exact `p`-independent additive commutator `V(φ₀) * W(φ₁)ᴴ = (φ₀ * star φ₁) • T_{2⁻¹ c}`! -/
private theorem leftV_mul_rightW_conj_eq_shift_b24 {p M : ℕ} [NeZero M]
    (hcop : Nat.Coprime M (2 * p)) (c : ℤ) (φ₀ φ₁ : ℂ) :
    leftUnitV p M c φ₀ * (rightUnitW p M c φ₁).conjTranspose =
      (φ₀ * star φ₁) • shiftPermMat M ((2 : ZMod M)⁻¹ * (c : ZMod M)) := by
  have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop).1.symm
  have hcopP : Nat.Coprime p M := (Nat.coprime_mul_iff_right.1 hcop).2.symm
  rcases isUnit_natCast_of_coprime_b24 hcop2 with ⟨u2, hu2⟩
  rcases isUnit_natCast_of_coprime_b24 hcopP with ⟨up, hup⟩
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
  have hperm :
      oddBranchPermMat p M c * (doublingPermMat M).conjTranspose *
          (oddBranchPermMat p M c).conjTranspose * doublingPermMat M =
        shiftPermMat M ((2 : ZMod M)⁻¹ * (c : ZMod M)) := by
    have hV0 : ∀ n m : ZMod M, (oddBranchPermMat p M c * (doublingPermMat M).conjTranspose) n m =
        if m = (p : ZMod M)⁻¹ * (n - (2 : ZMod M)⁻¹ * (c : ZMod M)) then 1 else 0 := fun n m => by
      rw [Matrix.mul_apply, Finset.sum_eq_single ((p : ZMod M)⁻¹ * (2 * n - (c : ZMod M)))]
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
            rw [h2mul] at h1; rw [← h1]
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
          dsimp only [k0]; rw [h2k]
          linear_combination -k * h2_inv_mul
        · intro h; subst h; dsimp only [k0]
          linear_combination -(p : ZMod M)⁻¹ * ((p : ZMod M) * n + (c : ZMod M)) * h2_mul_inv - n * hp_inv_mul
      rw [Finset.sum_eq_single k0]
      · rw [Matrix.conjTranspose_apply]
        unfold oddBranchPermMat doublingPermMat
        have hk0 : n = (p : ZMod M)⁻¹ * (2 * k0 - (c : ZMod M)) := (hk0_iff k0).2 rfl
        have h2k0 : 2 * k0 = (p : ZMod M) * n + (c : ZMod M) := by
          dsimp only [k0]; linear_combination ((p : ZMod M) * n + (c : ZMod M)) * h2_mul_inv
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
      rw [← ha0_eq]; simp only [↓reduceIte, one_mul]
      have hpa0 : (p : ZMod M) * a0 + (c : ZMod M) = n + (2 : ZMod M)⁻¹ * (c : ZMod M) := by
        dsimp only [a0]
        linear_combination (n - (2 : ZMod M)⁻¹ * (c : ZMod M)) * hp_mul_inv - (c : ZMod M) * h2_mul_inv
      rw [hpa0]; rfl
    · intro a _ ha; rw [hV0 n a]; dsimp only [a0] at ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold leftUnitV rightUnitW
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc, hperm]

/-- Generic `2`-unitary commutator bound `‖(U * Wᴴ - 1) v‖₂² ≤ 2 ‖(U - 1) v‖₂² + 2 ‖(W - 1) v‖₂²`. -/
private theorem unitary_commutator_le_two_b24 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U W : Matrix ι ι ℂ)
    (hU : ∀ v, l2NormSq (Matrix.mulVec U v) = l2NormSq v)
    (hW1 : W * W.conjTranspose = 1)
    (hW2 : ∀ v, l2NormSq (Matrix.mulVec W v) = l2NormSq v)
    (v : ι → ℂ) :
    l2NormSq (Matrix.mulVec (U * W.conjTranspose - 1) v) ≤
      2 * l2NormSq (Matrix.mulVec (U - 1) v) + 2 * l2NormSq (Matrix.mulVec (W - 1) v) := by
  have hsplit : U * W.conjTranspose - 1 = (U - 1) + U * (W.conjTranspose - 1) := by
    rw [Matrix.mul_sub, Matrix.mul_one]; abel
  rw [hsplit, Matrix.add_mulVec]
  have hle2 : l2NormSq (Matrix.mulVec (U - 1) v + Matrix.mulVec (U * (W.conjTranspose - 1)) v) ≤
      2 * l2NormSq (Matrix.mulVec (U - 1) v) + 2 * l2NormSq (Matrix.mulVec (U * (W.conjTranspose - 1)) v) := by
    unfold l2NormSq
    simp only [Pi.add_apply]
    calc
      ∑ n : ι, ‖Matrix.mulVec (U - 1) v n + Matrix.mulVec (U * (W.conjTranspose - 1)) v n‖ ^ 2 ≤
          ∑ n : ι, (2 * ‖Matrix.mulVec (U - 1) v n‖ ^ 2 +
            2 * ‖Matrix.mulVec (U * (W.conjTranspose - 1)) v n‖ ^ 2) :=
        Finset.sum_le_sum fun n _ => norm_add_sq_le_two_b24 _ _
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hW_norm : l2NormSq (Matrix.mulVec (U * (W.conjTranspose - 1)) v) =
      l2NormSq (Matrix.mulVec (W - 1) v) := by
    rw [← Matrix.mulVec_mulVec, hU (Matrix.mulVec (W.conjTranspose - 1) v)]
    have h1 : Matrix.mulVec W (Matrix.mulVec (W.conjTranspose - 1) v) = -(Matrix.mulVec (W - 1) v) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_sub, hW1, Matrix.mul_one, Matrix.sub_mulVec,
        Matrix.sub_mulVec, Matrix.one_mulVec]
      ext n; simp
    have h2 : l2NormSq (Matrix.mulVec W (Matrix.mulVec (W.conjTranspose - 1) v)) =
        l2NormSq (Matrix.mulVec (W.conjTranspose - 1) v) :=
      hW2 (Matrix.mulVec (W.conjTranspose - 1) v)
    rw [← h2, h1]
    unfold l2NormSq; simp
  linarith

/-! ### Private Exact DFT / Parseval Engine on `ZMod M` -/

private theorem dftChar_periodic_b24 {M : ℕ} [NeZero M] (a b : ℕ) (h : a % M = b % M) :
    Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) / (M : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * (b : ℂ) / (M : ℂ)) := by
  have hMpos : 0 < M := NeZero.pos M
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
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

private theorem dftChar_orthog_b24 {M : ℕ} [NeZero M] (n m : ZMod M) :
    ∑ k : ZMod M, star (dftChar M k n) * dftChar M k m =
      if n = m then (M : ℂ) else 0 := by
  have hMpos : 0 < M := NeZero.pos M
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((n - m).val : ℕ) : ℂ) / (M : ℂ))
  have hterm : ∀ k : ZMod M, star (dftChar M k n) * dftChar M k m = ζ ^ k.val := fun k => by
    unfold dftChar
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    have hconj : (starRingEnd ℂ) (-2 * Real.pi * Complex.I * ((k.val * n.val : ℕ) : ℂ) / (M : ℂ)) =
        2 * Real.pi * Complex.I * ((k.val * n.val : ℕ) : ℂ) / (M : ℂ) := by
      simp only [map_div₀, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]
      ring
    rw [hconj, ← Complex.exp_nat_mul]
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
      (fun j hj => ⟨(j : ZMod M), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.1 hj)⟩)
      (fun _ _ => rfl)
  rw [hsum_range]
  by_cases hnm : n = m
  · subst hnm
    have hζ1 : ζ = 1 := by dsimp only [ζ]; simp
    simp [hζ1]
  · simp only [hnm, ↓reduceIte]
    have hval_pos : 0 < (n - m).val := by
      have hne0 : n - m ≠ 0 := sub_ne_zero.2 hnm
      have hval_ne : (n - m).val ≠ 0 := fun h0 => hne0 (by rw [← ZMod.natCast_zmod_val (n - m), h0]; simp)
      omega
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      have hnorm : ‖ζ - 1‖ ^ 2 = 0 := by rw [h1, sub_self, norm_zero, zero_pow (by omega)]
      have hθ : 2 * Real.pi * Complex.I * (((n - m).val : ℕ) : ℂ) / (M : ℂ) =
          ((2 * (Real.pi * ((n - m).val : ℝ) / (M : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have hsq : ‖ζ - 1‖ ^ 2 = 4 * (Real.sin (Real.pi * ((n - m).val : ℝ) / (M : ℝ))) ^ 2 := by
        dsimp only [ζ]; rw [hθ, norm_exp_two_mul_I_sub_one_sq_b24]
      have hlt : Real.pi * ((n - m).val : ℝ) / (M : ℝ) < Real.pi := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (M : ℝ))]
        have hlt_r : ((n - m).val : ℝ) < (M : ℝ) := by exact_mod_cast (n - m).val_lt
        nlinarith [Real.pi_pos]
      have hpos_sin : 0 < Real.sin (Real.pi * ((n - m).val : ℝ) / (M : ℝ)) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) hlt
      nlinarith
    have hζM : ζ ^ M = 1 := by
      dsimp only [ζ]; rw [← Complex.exp_nat_mul]
      have hexp : (M : ℂ) * (2 * Real.pi * Complex.I * (((n - m).val : ℕ) : ℂ) / (M : ℂ)) =
          (((n - m).val : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hMne]
      rw [hexp, Complex.exp_nat_mul_two_pi_mul_I]
    have hgeom : (∑ k ∈ Finset.range M, ζ ^ k) * (ζ - 1) = ζ ^ M - 1 := geom_sum_mul ζ M
    rw [hζM, sub_self] at hgeom
    exact (mul_eq_zero.1 hgeom).resolve_right (sub_ne_zero.2 hζ_ne1)

private theorem dft_parseval_b24 {M : ℕ} [NeZero M] (g : ZMod M → ℂ) :
    l2NormSq (dftVec M g) = (M : ℝ) * l2NormSq g := by
  have hC : ((l2NormSq (dftVec M g) : ℝ) : ℂ) = (((M : ℝ) * l2NormSq g : ℝ) : ℂ) := by
    unfold l2NormSq dftVec
    push_cast
    have hL : ∀ k : ZMod M, (‖∑ n : ZMod M, dftChar M k n * g n‖ : ℂ) ^ 2 =
        star (∑ n : ZMod M, dftChar M k n * g n) * (∑ m : ZMod M, dftChar M k m * g m) := fun k => by
      rw [mul_comm, Complex.star_def, Complex.mul_conj']
    have hR : ∀ n : ZMod M, (‖g n‖ : ℂ) ^ 2 = star (g n) * g n := fun n => by
      rw [mul_comm, Complex.star_def, Complex.mul_conj']
    simp_rw [hL, hR]
    calc
      ∑ k : ZMod M, star (∑ n : ZMod M, dftChar M k n * g n) * (∑ m : ZMod M, dftChar M k m * g m) =
          ∑ n : ZMod M, ∑ m : ZMod M, (∑ k : ZMod M, star (dftChar M k n) * dftChar M k m) *
            (star (g n) * g m) := by
        simp only [star_sum, star_mul]
        simp_rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ n : ZMod M, (M : ℂ) * (star (g n) * g n) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_eq_single n]
        · rw [dftChar_orthog_b24 n n]; simp
        · intro m _ hmn; rw [dftChar_orthog_b24 n m]; simp [Ne.symm hmn]
        · intro h; exact absurd (Finset.mem_univ n) h
      _ = (M : ℂ) * ∑ n : ZMod M, star (g n) * g n := by rw [← Finset.mul_sum]
  exact Complex.ofReal_injective hC

private theorem dftChar_add_b24 {M : ℕ} [NeZero M] (k a b : ZMod M) :
    dftChar M k (a + b) = dftChar M k a * dftChar M k b := by
  unfold dftChar
  rw [← Complex.exp_add]
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  let z : ℤ := ((k.val * (a + b).val : ℕ) : ℤ) - ((k.val * a.val : ℕ) : ℤ) - ((k.val * b.val : ℕ) : ℤ)
  have hcast : (z : ZMod M) = 0 := by
    dsimp only [z]; push_cast; simp only [ZMod.natCast_zmod_val]; ring
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z M).1 hcast
  have hexp :
      -2 * Real.pi * Complex.I * ((k.val * (a + b).val : ℕ) : ℂ) / (M : ℂ) =
        (-2 * Real.pi * Complex.I * ((k.val * a.val : ℕ) : ℂ) / (M : ℂ) +
         -2 * Real.pi * Complex.I * ((k.val * b.val : ℕ) : ℂ) / (M : ℂ)) +
          ((-q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hkab : ((k.val * (a + b).val : ℕ) : ℂ) =
        ((k.val * a.val : ℕ) : ℂ) + ((k.val * b.val : ℕ) : ℂ) + (M : ℂ) * (q : ℂ) := by
      have hq' := congrArg (Int.cast : ℤ → ℂ) hq
      dsimp only [z] at hq'
      push_cast at hq' ⊢
      linear_combination hq'
    rw [hkab]; push_cast; field_simp [hMne]; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem dftChar_mul_left_b24 {M : ℕ} [NeZero M] (k a b : ZMod M) :
    dftChar M k (a * b) = dftChar M (a * k) b := by
  unfold dftChar
  refine dftChar_periodic_b24 _ _ ?_
  have h1 : ((k.val * (a * b).val : ℕ) : ZMod M) = (((a * k).val * b.val : ℕ) : ZMod M) := by
    push_cast; simp only [ZMod.natCast_zmod_val]; ring
  exact (ZMod.natCast_eq_natCast_iff' _ _ M).1 h1

private theorem norm_dftChar_b24 {M : ℕ} [NeZero M] (k n : ZMod M) :
    ‖dftChar M k n‖ = 1 := by
  unfold dftChar
  have hrew : -2 * Real.pi * Complex.I * ((k.val * n.val : ℕ) : ℂ) / (M : ℂ) =
      ((-2 * Real.pi * ((k.val * n.val : ℕ) : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hrew, Complex.norm_exp_ofReal_mul_I]

/-! ## §1. Exact All-Phase `(φ₀, φ₁) ∈ S¹ × S¹` Fourier Parallelogram Identity (`[KV3]`) -/

/-- **§1 (`[KV3]`): Exact All-Phase `(φ₀, φ₁) ∈ S¹ × S¹` Fourier Parallelogram Identity & `k = 2`
Kernel Characterization on `ZMod M`.**

For EVERY `p ≥ 2`, `M ≥ 1` with `gcd(M, 2 p) = 1`, `c : ℤ`, `φ₀, φ₁ : ℂ` with `‖φ₀‖ = 1, ‖φ₁‖ = 1`,
and EVERY `h : ZMod M → ℂ`:
with `V₀ := leftUnitV p M c φ₀`, `W₁ := rightUnitW p M c φ₁`,
`α k := φ₀ * dftChar M k ((2 : ZMod M)⁻¹ * (c : ZMod M))`, `β k := φ₁ * dftChar M k (c : ZMod M)`,
`w k := (1 / 2) * ‖α k - β k‖ ^ 2`, and `μ k := ((1 / 2 : ℝ) : ℂ) * (α k + β k)`:
1. Exact unnormalized DFT actions `dft(V₀ h) k = α k * ĥ(p k)` and `dft(W₁ h) k = β k * ĥ(p k)`;
2. Exact parallelogram contraction `‖μ k‖² = 1 - w k / 2`;
3. **Exact Fourier Parallelogram Quadratic-Form Identity**:
   $$\|(V_0 - 1) h\|_2^2 + \|(W_1 - 1) h\|_2^2 \;=\;
     \frac{1}{M}\sum_{k : \mathrm{ZMod}\,M} \Big(w_k\,\|\widehat{h}(p k)\|^2 +
       2\,\|\mu_k\,\widehat{h}(p k) - \widehat{h}(k)\|^2\Big);$$
4. **Exact `k = 2` Kernel Characterization**:
   `((V₀ - 1) h = 0 ∧ (W₁ - 1) h = 0) ↔ ∀ k, (w k = 0 ∨ ĥ(p k) = 0) ∧ μ k * ĥ(p k) = ĥ k`! -/
theorem universal_all_prime_fourier_parallelogram_identity
    (p M : ℕ) [NeZero M] (hcop : Nat.Coprime M (2 * p)) (c : ℤ)
    (φ₀ φ₁ : ℂ) (hφ₀ : ‖φ₀‖ = 1) (hφ₁ : ‖φ₁‖ = 1) (h : ZMod M → ℂ) :
    let V₀ := leftUnitV p M c φ₀
    let W₁ := rightUnitW p M c φ₁
    let α : ZMod M → ℂ := fun k => φ₀ * dftChar M k ((2 : ZMod M)⁻¹ * (c : ZMod M))
    let β : ZMod M → ℂ := fun k => φ₁ * dftChar M k (c : ZMod M)
    let w : ZMod M → ℝ := fun k => (1 / 2) * ‖α k - β k‖ ^ 2
    let μ : ZMod M → ℂ := fun k => ((1 / 2 : ℝ) : ℂ) * (α k + β k)
    -- (1) Exact DFT actions of V₀ and W₁
    (∀ k : ZMod M,
      dftVec M (Matrix.mulVec V₀ h) k = α k * dftVec M h ((p : ZMod M) * k) ∧
      dftVec M (Matrix.mulVec W₁ h) k = β k * dftVec M h ((p : ZMod M) * k)) ∧
    -- (2) Exact parallelogram contraction identity ‖μ k‖² = 1 - w k / 2
    (∀ k : ZMod M, ‖μ k‖ ^ 2 = 1 - w k / 2) ∧
    -- (3) Exact Fourier Parallelogram Quadratic-Form Identity
    (l2NormSq (Matrix.mulVec (V₀ - 1) h) + l2NormSq (Matrix.mulVec (W₁ - 1) h) =
      (1 / (M : ℝ)) * ∑ k : ZMod M,
        (w k * ‖dftVec M h ((p : ZMod M) * k)‖ ^ 2 +
          2 * ‖μ k * dftVec M h ((p : ZMod M) * k) - dftVec M h k‖ ^ 2)) ∧
    -- (4) Exact k = 2 kernel characterization
    ((Matrix.mulVec (V₀ - 1) h = 0 ∧ Matrix.mulVec (W₁ - 1) h = 0) ↔
      ∀ k : ZMod M, (w k = 0 ∨ dftVec M h ((p : ZMod M) * k) = 0) ∧
        μ k * dftVec M h ((p : ZMod M) * k) = dftVec M h k) := by
  dsimp only
  have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop).1.symm
  have hcopP : Nat.Coprime p M := (Nat.coprime_mul_iff_right.1 hcop).2.symm
  rcases isUnit_natCast_of_coprime_b24 hcop2 with ⟨u2, hu2⟩
  rcases isUnit_natCast_of_coprime_b24 hcopP with ⟨up, hup⟩
  have h2_eq : (2 : ZMod M) = (u2 : ZMod M) := by simpa using hu2.symm
  have hp_eq : (p : ZMod M) = (up : ZMod M) := hup.symm
  have h2_mul_inv : (2 : ZMod M) * (2 : ZMod M)⁻¹ = 1 := by rw [h2_eq, ZMod.inv_coe_unit, Units.mul_inv]
  have h2_inv_mul : (2 : ZMod M)⁻¹ * (2 : ZMod M) = 1 := by rw [h2_eq, ZMod.inv_coe_unit, Units.inv_mul]
  have hp_mul_inv : (p : ZMod M) * (p : ZMod M)⁻¹ = 1 := by rw [hp_eq, ZMod.inv_coe_unit, Units.mul_inv]
  have hp_inv_mul : (p : ZMod M)⁻¹ * (p : ZMod M) = 1 := by rw [hp_eq, ZMod.inv_coe_unit, Units.inv_mul]
  let V₀ := leftUnitV p M c φ₀
  let W₁ := rightUnitW p M c φ₁
  let α : ZMod M → ℂ := fun k => φ₀ * dftChar M k ((2 : ZMod M)⁻¹ * (c : ZMod M))
  let β : ZMod M → ℂ := fun k => φ₁ * dftChar M k (c : ZMod M)
  let w : ZMod M → ℝ := fun k => (1 / 2) * ‖α k - β k‖ ^ 2
  let μ : ZMod M → ℂ := fun k => ((1 / 2 : ℝ) : ℂ) * (α k + β k)
  -- Explicit entrywise action of V₀ and W₁ on h
  have hV₀_act : ∀ n : ZMod M, Matrix.mulVec V₀ h n =
      φ₀ * h ((p : ZMod M)⁻¹ * (n - (2 : ZMod M)⁻¹ * (c : ZMod M))) := fun n => by
    have hV_mat : ∀ m : ZMod M, (oddBranchPermMat p M c * (doublingPermMat M).conjTranspose) n m =
        if m = (p : ZMod M)⁻¹ * (n - (2 : ZMod M)⁻¹ * (c : ZMod M)) then 1 else 0 := fun m => by
      rw [Matrix.mul_apply, Finset.sum_eq_single ((p : ZMod M)⁻¹ * (2 * n - (c : ZMod M)))]
      · rw [Matrix.conjTranspose_apply]
        unfold oddBranchPermMat doublingPermMat
        simp only [↓reduceIte, one_mul]
        have hiff : (p : ZMod M)⁻¹ * (2 * n - (c : ZMod M)) = 2 * m ↔
            m = (p : ZMod M)⁻¹ * (n - (2 : ZMod M)⁻¹ * (c : ZMod M)) := by
          constructor
          · intro h'
            have h1 := congrArg (fun x => (2 : ZMod M)⁻¹ * x) h'
            have h2m : (2 : ZMod M)⁻¹ * (2 * m) = m := by linear_combination m * h2_inv_mul
            have h2n : (2 : ZMod M)⁻¹ * (2 * n) = n := by linear_combination n * h2_inv_mul
            rw [h2m] at h1; rw [← h1]; linear_combination (p : ZMod M)⁻¹ * h2n
          · intro h'; rw [h']; linear_combination (p : ZMod M)⁻¹ * (c : ZMod M) * h2_mul_inv
        by_cases hc : m = (p : ZMod M)⁻¹ * (n - (2 : ZMod M)⁻¹ * (c : ZMod M))
        · have hc' := hiff.2 hc; simp only [hc, hc', ↓reduceIte, star_one]
        · have hc' : ¬ (p : ZMod M)⁻¹ * (2 * n - (c : ZMod M)) = 2 * m := fun h' => hc (hiff.1 h')
          simp only [hc, hc', ↓reduceIte, star_zero]
      · intro k _ hk; simp [oddBranchPermMat, hk]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    dsimp only [V₀]; unfold leftUnitV
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    congr 1
    simp only [Matrix.mulVec, dotProduct]
    simp_rw [hV_mat]
    rw [Finset.sum_eq_single ((p : ZMod M)⁻¹ * (n - (2 : ZMod M)⁻¹ * (c : ZMod M)))]
    · simp
    · intro m _ hm; simp [hm]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hW₁_act : ∀ n : ZMod M, Matrix.mulVec W₁ h n =
      φ₁ * h ((p : ZMod M)⁻¹ * (n - (c : ZMod M))) := fun n => by
    have hW_mat : ∀ m : ZMod M, ((doublingPermMat M).conjTranspose * oddBranchPermMat p M c) n m =
        if m = (p : ZMod M)⁻¹ * (n - (c : ZMod M)) then 1 else 0 := fun m => by
      rw [Matrix.mul_apply, Finset.sum_eq_single ((2 : ZMod M)⁻¹ * n)]
      · rw [Matrix.conjTranspose_apply]
        unfold doublingPermMat oddBranchPermMat
        have h2n : n = 2 * ((2 : ZMod M)⁻¹ * n) := by linear_combination -n * h2_mul_inv
        rw [← h2n]
        simp only [↓reduceIte, star_one, one_mul]
      · intro k _ hk
        rw [Matrix.conjTranspose_apply]
        have hne : n ≠ 2 * k := fun h' => hk (by
          have h1 := congrArg (fun x => (2 : ZMod M)⁻¹ * x) h'
          linear_combination -h1 - k * h2_inv_mul)
        simp [doublingPermMat, hne]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    dsimp only [W₁]; unfold rightUnitW
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    congr 1
    simp only [Matrix.mulVec, dotProduct]
    simp_rw [hW_mat]
    rw [Finset.sum_eq_single ((p : ZMod M)⁻¹ * (n - (c : ZMod M)))]
    · simp
    · intro m _ hm; simp [hm]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  -- (1) Exact DFT actions via affine change of variable n = p * m + shift!
  have hdft_affine : ∀ (ψ : ℂ) (δ : ZMod M) (k : ZMod M),
      dftVec M (fun n => ψ * h ((p : ZMod M)⁻¹ * (n - δ))) k =
        (ψ * dftChar M k δ) * dftVec M h ((p : ZMod M) * k) := by
    intro ψ δ k
    let e : ZMod M ≃ ZMod M :=
      { toFun := fun n => (p : ZMod M)⁻¹ * (n - δ)
        invFun := fun m => (p : ZMod M) * m + δ
        left_inv := fun n => by linear_combination (n - δ) * hp_mul_inv
        right_inv := fun m => by linear_combination m * hp_inv_mul }
    unfold dftVec
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun n _ => e n)
      (fun _ _ => Finset.mem_univ _)
      (fun n1 _ n2 _ he => e.injective he)
      (fun m _ => ⟨e.symm m, Finset.mem_univ _, e.apply_symm_apply m⟩)
      (fun n _ => ?_)
    have hn_eq : n = (p : ZMod M) * e n + δ := (e.left_inv n).symm
    have hchar : dftChar M k n = dftChar M ((p : ZMod M) * k) (e n) * dftChar M k δ := by
      conv_lhs => rw [hn_eq]
      rw [dftChar_add_b24, dftChar_mul_left_b24]
    rw [hchar]
    change dftChar M ((p : ZMod M) * k) (e n) * dftChar M k δ * (ψ * h (e n)) =
      (ψ * dftChar M k δ) * (dftChar M ((p : ZMod M) * k) (e n) * h (e n))
    ring
  have hdft_VW : ∀ k : ZMod M,
      dftVec M (Matrix.mulVec V₀ h) k = α k * dftVec M h ((p : ZMod M) * k) ∧
      dftVec M (Matrix.mulVec W₁ h) k = β k * dftVec M h ((p : ZMod M) * k) := fun k => by
    constructor
    · have heq : Matrix.mulVec V₀ h = fun n => φ₀ * h ((p : ZMod M)⁻¹ * (n - (2 : ZMod M)⁻¹ * (c : ZMod M))) :=
        funext hV₀_act
      rw [heq]; exact hdft_affine φ₀ ((2 : ZMod M)⁻¹ * (c : ZMod M)) k
    · have heq : Matrix.mulVec W₁ h = fun n => φ₁ * h ((p : ZMod M)⁻¹ * (n - (c : ZMod M))) :=
        funext hW₁_act
      rw [heq]; exact hdft_affine φ₁ (c : ZMod M) k
  -- (2) Parallelogram contraction ‖μ k‖² = 1 - w k / 2
  have hμ_sq : ∀ k : ZMod M, ‖μ k‖ ^ 2 = 1 - w k / 2 := fun k => by
    have hα_n : ‖α k‖ = 1 := by dsimp only [α]; rw [norm_mul, hφ₀, norm_dftChar_b24, mul_one]
    have hβ_n : ‖β k‖ = 1 := by dsimp only [β]; rw [norm_mul, hφ₁, norm_dftChar_b24, mul_one]
    have h1 := norm_add_sq_complex_b24 (α k) (β k)
    have h2 := norm_sub_sq_complex_b24 (α k) (β k)
    have hμ_n : ‖μ k‖ ^ 2 = (1 / 4) * ‖α k + β k‖ ^ 2 := by
      dsimp only [μ]; rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; ring
    dsimp only [w]
    rw [hα_n, hβ_n] at h1 h2
    linarith
  -- (3) Exact Fourier Parallelogram Quadratic-Form Identity via Parseval!
  have hquad : l2NormSq (Matrix.mulVec (V₀ - 1) h) + l2NormSq (Matrix.mulVec (W₁ - 1) h) =
      (1 / (M : ℝ)) * ∑ k : ZMod M,
        (w k * ‖dftVec M h ((p : ZMod M) * k)‖ ^ 2 +
          2 * ‖μ k * dftVec M h ((p : ZMod M) * k) - dftVec M h k‖ ^ 2) := by
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (NeZero.pos M)
    have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
    have hP1 := dft_parseval_b24 (Matrix.mulVec (V₀ - 1) h)
    have hP2 := dft_parseval_b24 (Matrix.mulVec (W₁ - 1) h)
    have hdft_sub : ∀ (U : Matrix (ZMod M) (ZMod M) ℂ) (k : ZMod M),
        dftVec M (Matrix.mulVec (U - 1) h) k = dftVec M (Matrix.mulVec U h) k - dftVec M h k := by
      intro U k; unfold dftVec
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, mul_sub]
    have hsum_eq :
        l2NormSq (dftVec M (Matrix.mulVec (V₀ - 1) h)) + l2NormSq (dftVec M (Matrix.mulVec (W₁ - 1) h)) =
          ∑ k : ZMod M, (w k * ‖dftVec M h ((p : ZMod M) * k)‖ ^ 2 +
            2 * ‖μ k * dftVec M h ((p : ZMod M) * k) - dftVec M h k‖ ^ 2) := by
      unfold l2NormSq
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hdft_sub V₀ k, hdft_sub W₁ k, (hdft_VW k).1, (hdft_VW k).2]
      rw [complex_parallelogram_sub_b24 (α k * dftVec M h ((p : ZMod M) * k))
          (β k * dftVec M h ((p : ZMod M) * k)) (dftVec M h k)]
      have h1 : α k * dftVec M h ((p : ZMod M) * k) - β k * dftVec M h ((p : ZMod M) * k) =
          (α k - β k) * dftVec M h ((p : ZMod M) * k) := by ring
      have h2 : ((1 / 2 : ℝ) : ℂ) * (α k * dftVec M h ((p : ZMod M) * k) +
            β k * dftVec M h ((p : ZMod M) * k)) = μ k * dftVec M h ((p : ZMod M) * k) := by
        dsimp only [μ]; ring
      rw [h1, h2, norm_mul, mul_pow]
      dsimp only [w]; ring
    rw [hP1, hP2] at hsum_eq
    have hdiv : (M : ℝ) * (l2NormSq (Matrix.mulVec (V₀ - 1) h) + l2NormSq (Matrix.mulVec (W₁ - 1) h)) =
        ∑ k : ZMod M, (w k * ‖dftVec M h ((p : ZMod M) * k)‖ ^ 2 +
          2 * ‖μ k * dftVec M h ((p : ZMod M) * k) - dftVec M h k‖ ^ 2) := by linarith
    rw [← hdiv]; field_simp [hMne]
  -- (4) Exact kernel characterization from hquad!
  have hker : (Matrix.mulVec (V₀ - 1) h = 0 ∧ Matrix.mulVec (W₁ - 1) h = 0) ↔
      ∀ k : ZMod M, (w k = 0 ∨ dftVec M h ((p : ZMod M) * k) = 0) ∧
        μ k * dftVec M h ((p : ZMod M) * k) = dftVec M h k := by
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (NeZero.pos M)
    have hnn_term : ∀ k : ZMod M, 0 ≤ w k * ‖dftVec M h ((p : ZMod M) * k)‖ ^ 2 +
        2 * ‖μ k * dftVec M h ((p : ZMod M) * k) - dftVec M h k‖ ^ 2 := fun k => by
      have hw_nn : 0 ≤ w k := by dsimp only [w]; positivity
      positivity
    have hzero_iff : ∀ v : ZMod M → ℂ, v = 0 ↔ l2NormSq v = 0 := fun v => by
      constructor
      · intro hv; subst hv; unfold l2NormSq; simp
      · intro h0; ext n
        have hle : ‖v n‖ ^ 2 ≤ l2NormSq v :=
          Finset.single_le_sum (fun m _ => sq_nonneg ‖v m‖) (Finset.mem_univ n)
        have hsq0 : ‖v n‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
        exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq0)
    constructor
    · rintro ⟨hV0, hW0⟩
      have hlhs : l2NormSq (Matrix.mulVec (V₀ - 1) h) + l2NormSq (Matrix.mulVec (W₁ - 1) h) = 0 := by
        rw [(hzero_iff _).1 hV0, (hzero_iff _).1 hW0, add_zero]
      rw [hlhs] at hquad
      have hsum0 : ∑ k : ZMod M, (w k * ‖dftVec M h ((p : ZMod M) * k)‖ ^ 2 +
          2 * ‖μ k * dftVec M h ((p : ZMod M) * k) - dftVec M h k‖ ^ 2) = 0 := by
        have hne : (1 / (M : ℝ)) ≠ 0 := ne_of_gt (one_div_pos.2 hMpos)
        exact (mul_eq_zero.1 hquad.symm).resolve_left hne
      intro k
      have hk0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn_term j)).1 hsum0 k (Finset.mem_univ k)
      have hw_nn : 0 ≤ w k * ‖dftVec M h ((p : ZMod M) * k)‖ ^ 2 := by dsimp only [w]; positivity
      have hm_nn : 0 ≤ 2 * ‖μ k * dftVec M h ((p : ZMod M) * k) - dftVec M h k‖ ^ 2 := by positivity
      have ht1 : w k * ‖dftVec M h ((p : ZMod M) * k)‖ ^ 2 = 0 := by linarith
      have ht2 : ‖μ k * dftVec M h ((p : ZMod M) * k) - dftVec M h k‖ ^ 2 = 0 := by linarith
      refine ⟨?_, sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 ht2))⟩
      rcases mul_eq_zero.1 ht1 with hw0 | hn0
      · exact Or.inl hw0
      · exact Or.inr (norm_eq_zero.1 (sq_eq_zero_iff.1 hn0))
    · intro hall
      have hsum0 : ∑ k : ZMod M, (w k * ‖dftVec M h ((p : ZMod M) * k)‖ ^ 2 +
          2 * ‖μ k * dftVec M h ((p : ZMod M) * k) - dftVec M h k‖ ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        rcases hall k with ⟨hw_or, hμ_eq⟩
        rw [hμ_eq, sub_self, norm_zero, zero_pow (by omega), mul_zero, add_zero]
        rcases hw_or with hw0 | hh0
        · rw [hw0, zero_mul]
        · rw [hh0, norm_zero, zero_pow (by omega), mul_zero]
      rw [hsum0, mul_zero] at hquad
      have h1 : l2NormSq (Matrix.mulVec (V₀ - 1) h) = 0 :=
        le_antisymm (by linarith [l2NormSq_nonneg_b24 (Matrix.mulVec (W₁ - 1) h)]) (l2NormSq_nonneg_b24 _)
      have h2 : l2NormSq (Matrix.mulVec (W₁ - 1) h) = 0 := by linarith
      exact ⟨(hzero_iff _).2 h1, (hzero_iff _).2 h2⟩
  exact ⟨hdft_VW, hμ_sq, hquad, hker⟩

/-! ## §2. Universal Zero-Lock `k = 3` All-Prime `L²(π_p)` Poincaré Theorem (`[KW3A]`) -/

/-- Helper 1: Exact Zero-DFT Triple-Commutator Scalar Identity `A² Bᴴ = ((φ₀ * star φ₁)² * (star φ₁ * φ₂)) • I_M`! -/
private theorem triple_commutator_scalar_b24 {p M : ℕ} [NeZero M]
    (hcop : Nat.Coprime M (2 * p)) (c : ℤ) (φ₀ φ₁ φ₂ : ℂ) :
    let A := leftUnitV p M c φ₀ * (rightUnitW p M c φ₁).conjTranspose
    let W₂c := (doublingPermMat M).conjTranspose * rightUnitW p M c φ₂ * doublingPermMat M
    let B := rightUnitW p M c φ₁ * W₂c.conjTranspose
    A * A * B.conjTranspose = ((φ₀ * star φ₁) ^ 2 * (star φ₁ * φ₂)) • (1 : Matrix (ZMod M) (ZMod M) ℂ) := by
  dsimp only
  have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop).1.symm
  have hU2 := doublingPermMat_unitary_b24 hcop2
  rcases isUnit_natCast_of_coprime_b24 hcop2 with ⟨u2, hu2⟩
  have h2_eq : (2 : ZMod M) = (u2 : ZMod M) := by simpa using hu2.symm
  have h2_mul_inv : (2 : ZMod M) * (2 : ZMod M)⁻¹ = 1 := by rw [h2_eq, ZMod.inv_coe_unit, Units.mul_inv]
  have h2_inv_mul : (2 : ZMod M)⁻¹ * (2 : ZMod M) = 1 := by rw [h2_eq, ZMod.inv_coe_unit, Units.inv_mul]
  let Δ : ZMod M := (2 : ZMod M)⁻¹ * (c : ZMod M)
  have hA : leftUnitV p M c φ₀ * (rightUnitW p M c φ₁).conjTranspose =
      (φ₀ * star φ₁) • shiftPermMat M Δ := leftV_mul_rightW_conj_eq_shift_b24 hcop c φ₀ φ₁
  have hshift_mul : ∀ a b : ZMod M, shiftPermMat M a * shiftPermMat M b = shiftPermMat M (a + b) := fun a b => by
    ext n m
    rw [Matrix.mul_apply, Finset.sum_eq_single (n + a)]
    · unfold shiftPermMat
      simp only [↓reduceIte, one_mul, add_assoc]
    · intro k _ hk; simp [shiftPermMat, hk]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hshift_conj : ∀ a : ZMod M, (shiftPermMat M a).conjTranspose = shiftPermMat M (-a) := fun a => by
    ext n m
    rw [Matrix.conjTranspose_apply]; unfold shiftPermMat
    have hiff : n = m + a ↔ m = n + -a := by
      constructor <;> intro h' <;> linear_combination -h'
    by_cases h1 : n = m + a <;> by_cases h2 : m = n + -a
    · conv_lhs => simp only [h1, ↓reduceIte, star_one]
      conv_rhs => simp only [h2, ↓reduceIte]
    · exact absurd (hiff.1 h1) h2
    · exact absurd (hiff.2 h2) h1
    · conv_lhs => simp only [h1, ↓reduceIte, star_zero]
      conv_rhs => simp only [h2, ↓reduceIte]
  have hshift_zero : shiftPermMat M 0 = 1 := by
    ext n m; unfold shiftPermMat; rw [Matrix.one_apply, add_zero]
    by_cases h : n = m
    · subst h; simp
    · simp [h, Ne.symm h]
  have hU2_conj_shift : (doublingPermMat M).conjTranspose * shiftPermMat M Δ * doublingPermMat M =
      shiftPermMat M (Δ + Δ) := by
    ext n m
    have h1 : ∀ a b : ZMod M, ((doublingPermMat M).conjTranspose * shiftPermMat M Δ) a b =
        if b = (2 : ZMod M)⁻¹ * a + Δ then 1 else 0 := fun a b => by
      rw [Matrix.mul_apply, Finset.sum_eq_single ((2 : ZMod M)⁻¹ * a)]
      · rw [Matrix.conjTranspose_apply]; unfold doublingPermMat shiftPermMat
        have h2a : a = 2 * ((2 : ZMod M)⁻¹ * a) := by linear_combination -a * h2_mul_inv
        rw [← h2a]; simp only [↓reduceIte, star_one, one_mul]
      · intro k _ hk
        rw [Matrix.conjTranspose_apply]
        have hne : a ≠ 2 * k := fun h' => hk (by
          have h1 := congrArg (fun x => (2 : ZMod M)⁻¹ * x) h'
          linear_combination -h1 - k * h2_inv_mul)
        simp [doublingPermMat, hne]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    rw [Matrix.mul_apply, Finset.sum_eq_single ((2 : ZMod M)⁻¹ * n + Δ)]
    · rw [h1 n _]; unfold doublingPermMat shiftPermMat
      simp only [↓reduceIte, one_mul]
      have heq : 2 * ((2 : ZMod M)⁻¹ * n + Δ) = n + (Δ + Δ) := by linear_combination n * h2_mul_inv
      rw [heq]
    · intro k _ hk; rw [h1 n k]; simp [hk]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hB : rightUnitW p M c φ₁ *
        ((doublingPermMat M).conjTranspose * rightUnitW p M c φ₂ * doublingPermMat M).conjTranspose =
      (φ₁ * star φ₂) • shiftPermMat M (Δ + Δ) := by
    have hrel : rightUnitW p M c φ₁ *
          ((doublingPermMat M).conjTranspose * rightUnitW p M c φ₂ * doublingPermMat M).conjTranspose =
        (doublingPermMat M).conjTranspose *
          (leftUnitV p M c φ₁ * (rightUnitW p M c φ₂).conjTranspose) * doublingPermMat M := by
      unfold leftUnitV rightUnitW
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [hrel, leftV_mul_rightW_conj_eq_shift_b24 hcop c φ₁ φ₂, Matrix.mul_smul, Matrix.smul_mul, hU2_conj_shift]
  rw [hA, hB, Matrix.conjTranspose_smul, hshift_conj]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hshift_mul, add_neg_cancel, hshift_zero]
  congr 1
  rw [star_mul, star_star]; ring

/-- Helper 2: Exact Fiber-Stationary Block-Triangularity (`P₀ S(φ) P_⊥ = 0`), `P₀ S(φ)` Action,
Strict `q`-Contraction on `Im(P_⊥)`, AND Exact Off-Diagonal Coupling `‖P_⊥ S(φ)(v₀ ⊗ g)‖₂² = b_p² ‖(W(φ) - 1) g‖₂²`! -/
private theorem fiberStatProj_structure_b24 {p L M : ℕ} [NeZero L] [NeZero M]
    (hp : 2 ≤ p) (hL : 2 ≤ L) (hcop : Nat.Coprime M (2 * p)) (c : ℤ) {φ : ℂ} (hφ : ‖φ‖ = 1) :
    let S := symmMarkovSMat p L M c φ
    let W := rightUnitW p M c φ
    let U₂ := doublingPermMat M
    let P₀ := fiberStatProj p L M
    let projG : (Fin L × ZMod M → ℂ) → (ZMod M → ℂ) := fun x n =>
      ∑ j : Fin L, (sqrtPiVec p L j : ℂ) * x (j, n)
    -- (1) P₀ x = v₀ ⊗ (projG x), Pythagoras ‖x‖² = ‖projG x‖² + ‖x - P₀ x‖²
    ((∀ x j n, Matrix.mulVec P₀ x (j, n) = (sqrtPiVec p L j : ℂ) * projG x n) ∧
     (∀ x, l2NormSq (Matrix.mulVec P₀ x) = l2NormSq (projG x)) ∧
     (∀ x, l2NormSq x = l2NormSq (projG x) + l2NormSq (x - Matrix.mulVec P₀ x))) ∧
    -- (2) Exact upper-block-triangular action: projG (S x) = U₂ (projG x) + (1/(p+1)) U₂ (W - 1) (projG x)
    (∀ x : Fin L × ZMod M → ℂ,
      projG (Matrix.mulVec S x) =
        Matrix.mulVec U₂ (projG x) + ((1 / ((p : ℝ) + 1) : ℝ) : ℂ) •
          Matrix.mulVec U₂ (Matrix.mulVec (W - 1) (projG x))) ∧
    -- (3) Exact contraction on P₀: ‖projG (S x)‖² ≤ ‖projG x‖²
    (∀ x : Fin L × ZMod M → ℂ, l2NormSq (projG (Matrix.mulVec S x)) ≤ l2NormSq (projG x)) ∧
    -- (4) Strict q-contraction on Im(P_⊥): ∀ z, projG z = 0 → ‖S z‖² ≤ q ‖z‖² (and P₀ (S z) = 0!)
    (∀ z : Fin L × ZMod M → ℂ, projG z = 0 →
      Matrix.mulVec P₀ (Matrix.mulVec S z) = 0 ∧
      l2NormSq (Matrix.mulVec S z) ≤ geomWeight p 1 * l2NormSq z) ∧
    -- (5) Exact off-diagonal coupling: ‖(1 - P₀) S (P₀ x)‖² = b_p² ‖(W - 1) (projG x)‖²
    (∀ x : Fin L × ZMod M → ℂ,
      l2NormSq (Matrix.mulVec S (Matrix.mulVec P₀ x) - Matrix.mulVec P₀ (Matrix.mulVec S (Matrix.mulVec P₀ x))) =
        fiberPerpCouplingSq p L * l2NormSq (Matrix.mulVec (W - 1) (projG x))) := by
  dsimp only
  have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop).1.symm
  have hU2 := doublingPermMat_unitary_b24 hcop2
  have hVW := leftUnitV_rightUnitW_unitary_b24 hcop c hφ
  have hgw_pos : ∀ t : ℕ, 0 < geomWeight p t := fun t => geomWeight_pos_b24 (by omega) t
  have hZpos : 0 < geomNormZ p L := geomNormZ_pos_b24 (by omega) (by omega)
  have hZne : geomNormZ p L ≠ 0 := ne_of_gt hZpos
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hp1_ne : (p : ℝ) + 1 ≠ 0 := ne_of_gt hp1_pos
  have hpi_sum : ∑ j : Fin L, piFiber p L j = 1 := piFiber_sum_eq_one_b24 (by omega) (by omega)
  have hv0_sq : ∀ j : Fin L, (sqrtPiVec p L j) ^ 2 = piFiber p L j := fun j =>
    Real.sq_sqrt (le_of_lt (piFiber_pos_b24 (by omega) (by omega) j))
  have hv0_sumC : ∑ j : Fin L, (sqrtPiVec p L j : ℂ) * (sqrtPiVec p L j : ℂ) = 1 := by
    have hR : ∑ j : Fin L, sqrtPiVec p L j * sqrtPiVec p L j = 1 := by
      have hpt : ∀ j : Fin L, sqrtPiVec p L j * sqrtPiVec p L j = piFiber p L j := fun j => by
        rw [← sq, hv0_sq j]
      simp_rw [hpt]; exact hpi_sum
    exact_mod_cast hR
  let S := symmMarkovSMat p L M c φ
  let W := rightUnitW p M c φ
  let U₂ := doublingPermMat M
  let P₀ := fiberStatProj p L M
  let projG : (Fin L × ZMod M → ℂ) → (ZMod M → ℂ) := fun x n =>
    ∑ j : Fin L, (sqrtPiVec p L j : ℂ) * x (j, n)
  -- (1) P₀ x = v₀ ⊗ (projG x), norm, and Pythagoras!
  have hP0_act : ∀ x j n, Matrix.mulVec P₀ x (j, n) = (sqrtPiVec p L j : ℂ) * projG x n := fun x j n => by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    dsimp only [P₀, projG]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single n]
    · unfold fiberStatProj; simp only [↓reduceIte]; push_cast; ring
    · intro m _ hmn; simp [fiberStatProj, Ne.symm hmn]
    · intro h'; exact absurd (Finset.mem_univ n) h'
  have hP0_norm : ∀ x, l2NormSq (Matrix.mulVec P₀ x) = l2NormSq (projG x) := fun x => by
    unfold l2NormSq
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hpt : ∀ j : Fin L, ‖Matrix.mulVec P₀ x (j, n)‖ ^ 2 = piFiber p L j * ‖projG x n‖ ^ 2 := fun j => by
      rw [hP0_act x j n, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (by unfold sqrtPiVec; exact Real.sqrt_nonneg _), hv0_sq j]
    simp_rw [hpt, ← Finset.sum_mul, hpi_sum, one_mul]
  have hPyth : ∀ x, l2NormSq x = l2NormSq (projG x) + l2NormSq (x - Matrix.mulVec P₀ x) := fun x => by
    have hsub : l2NormSq (x - Matrix.mulVec P₀ x) = l2NormSq x - l2NormSq (projG x) := by
      have hC : l2NormSq (x - Matrix.mulVec P₀ x) =
          l2NormSq x + l2NormSq (Matrix.mulVec P₀ x) -
            2 * ∑ a : Fin L × ZMod M, (star (x a) * Matrix.mulVec P₀ x a).re := by
        unfold l2NormSq
        have hpt : ∀ a : Fin L × ZMod M, ‖(x - Matrix.mulVec P₀ x) a‖ ^ 2 =
            ‖x a‖ ^ 2 + ‖Matrix.mulVec P₀ x a‖ ^ 2 - 2 * (star (x a) * Matrix.mulVec P₀ x a).re := fun a =>
          norm_sub_sq_complex_b24 _ _
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hcross : ∑ a : Fin L × ZMod M, (star (x a) * Matrix.mulVec P₀ x a).re = l2NormSq (projG x) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        unfold l2NormSq
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [← Complex.re_sum]
        have hsum_j : ∑ j : Fin L, star (x (j, n)) * Matrix.mulVec P₀ x (j, n) =
            star (projG x n) * projG x n := by
          dsimp only [projG]
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hP0_act x j n, star_mul, Complex.star_def, Complex.conj_ofReal]
          dsimp only [projG]; ring
        rw [hsum_j, mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hC, hP0_norm x, hcross]; ring
    linarith
  -- Helper: U₂ * W = φ • U_odd!
  have hU2W : U₂ * W = φ • oddBranchPermMat p M c := by
    dsimp only [U₂, W]; unfold rightUnitW
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, hU2.1, Matrix.one_mul]
  -- (2) Exact projG (S x) = U₂ (projG x) + (1/(p+1)) U₂ (W - 1) (projG x)!
  have hprojG_S : ∀ x : Fin L × ZMod M → ℂ,
      projG (Matrix.mulVec S x) =
        Matrix.mulVec U₂ (projG x) + ((1 / ((p : ℝ) + 1) : ℝ) : ℂ) •
          Matrix.mulVec U₂ (Matrix.mulVec (W - 1) (projG x)) := by
    intro x; ext n
    -- Rewrite RHS as q * U₂ (projG x) + (1/(p+1)) * φ * U_odd (projG x)!
    have hRHS : (Matrix.mulVec U₂ (projG x) + ((1 / ((p : ℝ) + 1) : ℝ) : ℂ) •
          Matrix.mulVec U₂ (Matrix.mulVec (W - 1) (projG x))) n =
        (geomWeight p 1 : ℂ) * Matrix.mulVec U₂ (projG x) n +
        ((1 / ((p : ℝ) + 1) : ℝ) : ℂ) * (φ * Matrix.mulVec (oddBranchPermMat p M c) (projG x) n) := by
      have h1 : Matrix.mulVec U₂ (Matrix.mulVec (W - 1) (projG x)) =
          φ • Matrix.mulVec (oddBranchPermMat p M c) (projG x) - Matrix.mulVec U₂ (projG x) := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_sub, hU2W, Matrix.mul_one, Matrix.sub_mulVec, Matrix.smul_mulVec]
      rw [h1]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have h1qC : (1 : ℂ) - ((1 / ((p : ℝ) + 1) : ℝ) : ℂ) = (geomWeight p 1 : ℂ) := by
        have hR : (1 : ℝ) - 1 / ((p : ℝ) + 1) = geomWeight p 1 := by
          unfold geomWeight; rw [pow_one]; field_simp [hp1_ne]; ring
        exact_mod_cast hR
      linear_combination Matrix.mulVec U₂ (projG x) n * h1qC
    rw [hRHS]
    -- Compute LHS: ∑_j √π_j (S x)(j, n) = ∑_k √π_k [q (U₂ x_k)(n) + (φ / (p+1)) (U_odd x_k)(n)]!
    dsimp only [projG, S]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    have hRHS_exp :
        (geomWeight p 1 : ℂ) * ∑ m : ZMod M, U₂ n m * ∑ k : Fin L, (sqrtPiVec p L k : ℂ) * x (k, m) +
        ((1 / ((p : ℝ) + 1) : ℝ) : ℂ) * (φ * ∑ m : ZMod M, oddBranchPermMat p M c n m *
          ∑ k : Fin L, (sqrtPiVec p L k : ℂ) * x (k, m)) =
        ∑ k : Fin L, ∑ m : ZMod M, (sqrtPiVec p L k : ℂ) *
          ((geomWeight p 1 : ℂ) * U₂ n m + ((1 / ((p : ℝ) + 1) : ℝ) : ℂ) * (φ * oddBranchPermMat p M c n m)) *
          x (k, m) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have h1 : ∑ m : ZMod M, ∑ k : Fin L,
            ((1 / ((p : ℝ) + 1) : ℝ) : ℂ) * (φ * (oddBranchPermMat p M c n m * ((sqrtPiVec p L k : ℂ) * x (k, m)))) =
          ∑ k : Fin L, ∑ m : ZMod M,
            ((1 / ((p : ℝ) + 1) : ℝ) : ℂ) * (φ * (oddBranchPermMat p M c n m * ((sqrtPiVec p L k : ℂ) * x (k, m)))) :=
        Finset.sum_comm
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hRHS_exp]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    congr 1
    -- Key fiber identity: ∑_j √π_j S_{(j, n), (k, m)} = √π_k (q U₂(n, m) + (φ/(p+1)) U_odd(n, m))!
    let r0 : Fin L := ⟨0, NeZero.pos L⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r0)]
    have hterm_j0 : (sqrtPiVec p L r0 : ℂ) * symmMarkovSMat p L M c φ (r0, n) (k, m) =
        (if k.val = L - 1 then (sqrtPiVec p L k : ℂ) * (geomWeight p 1 : ℂ) * U₂ n m else 0) +
        (sqrtPiVec p L k : ℂ) * (((1 / ((p : ℝ) + 1) : ℝ) : ℂ) * (φ * oddBranchPermMat p M c n m)) := by
      rw [symmMarkovSMat_entry_b24 (by omega) hL c φ r0 k n m]
      simp only [r0, ↓reduceIte, mul_add]
      have hsq0_k : sqrtPiVec p L r0 * Real.sqrt (geomWeight p k.val) = sqrtPiVec p L k := by
        unfold sqrtPiVec piFiber
        have hq0 : geomWeight p 0 = 1 := by simp [geomWeight]
        dsimp only [r0]; rw [hq0, Real.sqrt_div (by positivity), Real.sqrt_one,
          Real.sqrt_div (le_of_lt (hgw_pos k.val)), one_div, inv_mul_eq_div]
      have hsq0_kC : (sqrtPiVec p L r0 : ℂ) * (Real.sqrt (geomWeight p k.val) : ℂ) = (sqrtPiVec p L k : ℂ) := by
        exact_mod_cast hsq0_k
      congr 1
      · by_cases hk : k.val = L - 1
        · simp only [hk, ↓reduceIte]
          have hsq0_L1 : sqrtPiVec p L r0 * Real.sqrt (geomWeight p (L + 1)) =
              sqrtPiVec p L k * geomWeight p 1 := by
            have h1 : Real.sqrt (geomWeight p (L + 1)) = Real.sqrt (geomWeight p k.val) * geomWeight p 1 := by
              have h2 : geomWeight p (L + 1) = geomWeight p k.val * (geomWeight p 1) ^ 2 := by
                unfold geomWeight; rw [← pow_mul, ← pow_add]; congr 1; omega
              rw [h2, Real.sqrt_mul (le_of_lt (hgw_pos k.val)), Real.sqrt_sq (le_of_lt (hgw_pos 1))]
            rw [h1, ← mul_assoc, hsq0_k]
          have hsq0_L1C : (sqrtPiVec p L r0 : ℂ) * (Real.sqrt (geomWeight p (L + 1)) : ℂ) =
              (sqrtPiVec p L k : ℂ) * (geomWeight p 1 : ℂ) := by exact_mod_cast hsq0_L1
          rw [← mul_assoc, hsq0_L1C]
        · simp [hk]
      · push_cast
        have hrew : (sqrtPiVec p L r0 : ℂ) * ((Real.sqrt (geomWeight p k.val) : ℂ) / ((p : ℂ) + 1) *
              (φ * oddBranchPermMat p M c n m)) =
            ((sqrtPiVec p L r0 : ℂ) * (Real.sqrt (geomWeight p k.val) : ℂ)) *
              (1 / ((p : ℂ) + 1) * (φ * oddBranchPermMat p M c n m)) := by ring
        rw [hrew, hsq0_kC]
    rw [hterm_j0]
    by_cases hk : k.val = L - 1
    · have htail0 : ∑ j ∈ Finset.univ.erase r0,
          (sqrtPiVec p L j : ℂ) * symmMarkovSMat p L M c φ (j, n) (k, m) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj0 : j.val ≠ 0 := fun h' => (Finset.mem_erase.1 hj).1 (Fin.ext h')
        have hkj : k.val ≠ j.val - 1 := by have := j.isLt; omega
        rw [symmMarkovSMat_entry_b24 (by omega) hL c φ j k n m]; simp [hj0, hkj]
      rw [htail0, add_zero]; simp only [hk, ↓reduceIte]; ring
    · let jNext : Fin L := ⟨k.val + 1, by have := k.isLt; omega⟩
      have hjNext_mem : jNext ∈ Finset.univ.erase r0 :=
        Finset.mem_erase.2 ⟨fun h' => by have := congrArg Fin.val h'; dsimp only [jNext, r0] at this; omega, Finset.mem_univ _⟩
      have htail1 : ∑ j ∈ Finset.univ.erase r0,
          (sqrtPiVec p L j : ℂ) * symmMarkovSMat p L M c φ (j, n) (k, m) =
          (sqrtPiVec p L k : ℂ) * (geomWeight p 1 : ℂ) * U₂ n m := by
        rw [Finset.sum_eq_single jNext]
        · have hj0 : jNext.val ≠ 0 := by dsimp only [jNext]; omega
          have hkj : k.val = jNext.val - 1 := by dsimp only [jNext]; omega
          rw [symmMarkovSMat_entry_b24 (by omega) hL c φ jNext k n m]
          simp only [hj0, hkj, ↓reduceIte]
          have hsq_step : sqrtPiVec p L jNext * Real.sqrt (geomWeight p 1) =
              sqrtPiVec p L k * geomWeight p 1 := by
            unfold sqrtPiVec piFiber
            rw [Real.sqrt_div (le_of_lt (hgw_pos jNext.val)), Real.sqrt_div (le_of_lt (hgw_pos k.val))]
            have h1 : Real.sqrt (geomWeight p jNext.val) = Real.sqrt (geomWeight p k.val) * Real.sqrt (geomWeight p 1) := by
              rw [← Real.sqrt_mul (le_of_lt (hgw_pos k.val)), geomWeight_add_b24]
            rw [h1, div_mul_eq_mul_div, mul_assoc, Real.mul_self_sqrt (le_of_lt (hgw_pos 1)), div_mul_eq_mul_div]
          have hsq_stepC : (sqrtPiVec p L jNext : ℂ) * (Real.sqrt (geomWeight p 1) : ℂ) =
              (sqrtPiVec p L k : ℂ) * (geomWeight p 1 : ℂ) := by exact_mod_cast hsq_step
          rw [← mul_assoc, hsq_stepC]
        · intro j hj hjn
          have hj0 : j.val ≠ 0 := fun h' => (Finset.mem_erase.1 hj).1 (Fin.ext h')
          have hkj : k.val ≠ j.val - 1 := fun h' => hjn (Fin.ext (by dsimp only [jNext]; omega))
          rw [symmMarkovSMat_entry_b24 (by omega) hL c φ j k n m]; simp [hj0, hkj]
        · intro h'; exact absurd hjNext_mem h'
      rw [htail1]; simp only [hk, ↓reduceIte, zero_add]; ring
  -- (3) Contraction on P₀: ‖projG (S x)‖² ≤ ‖projG x‖² by convexity q + 1/(p+1) = 1!
  have hprojG_con : ∀ x : Fin L × ZMod M → ℂ, l2NormSq (projG (Matrix.mulVec S x)) ≤ l2NormSq (projG x) := by
    intro x
    rw [hprojG_S x]
    have hq_pos : 0 < geomWeight p 1 := hgw_pos 1
    have hr_pos : (0 : ℝ) < 1 / ((p : ℝ) + 1) := by positivity
    have hqr : geomWeight p 1 + 1 / ((p : ℝ) + 1) = 1 := by
      unfold geomWeight; rw [pow_one]; field_simp [hp1_ne]
    have hrew : Matrix.mulVec U₂ (projG x) + ((1 / ((p : ℝ) + 1) : ℝ) : ℂ) •
          Matrix.mulVec U₂ (Matrix.mulVec (W - 1) (projG x)) =
        Matrix.mulVec U₂ ((geomWeight p 1 : ℂ) • projG x + ((1 / ((p : ℝ) + 1) : ℝ) : ℂ) • Matrix.mulVec W (projG x)) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_sub]
      ext n; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hqrC : (geomWeight p 1 : ℂ) + ((1 / ((p : ℝ) + 1) : ℝ) : ℂ) = 1 := by exact_mod_cast hqr
      linear_combination -Matrix.mulVec U₂ (projG x) n * hqrC
    rw [hrew, hU2.2.2]
    have hpt : ∀ n : ZMod M,
        ‖((geomWeight p 1 : ℂ) • projG x + ((1 / ((p : ℝ) + 1) : ℝ) : ℂ) • Matrix.mulVec W (projG x)) n‖ ^ 2 ≤
          geomWeight p 1 * ‖projG x n‖ ^ 2 + (1 / ((p : ℝ) + 1)) * ‖Matrix.mulVec W (projG x) n‖ ^ 2 := fun n => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have htri : ‖(geomWeight p 1 : ℂ) * projG x n + ((1 / ((p : ℝ) + 1) : ℝ) : ℂ) * Matrix.mulVec W (projG x) n‖ ≤
          geomWeight p 1 * ‖projG x n‖ + (1 / ((p : ℝ) + 1)) * ‖Matrix.mulVec W (projG x) n‖ := by
        calc
          _ ≤ ‖(geomWeight p 1 : ℂ) * projG x n‖ + ‖((1 / ((p : ℝ) + 1) : ℝ) : ℂ) * Matrix.mulVec W (projG x) n‖ :=
            norm_add_le _ _
          _ = _ := by
            simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hq_pos),
              Real.norm_of_nonneg (le_of_lt hr_pos)]
      have hnn1 : 0 ≤ ‖(geomWeight p 1 : ℂ) * projG x n + ((1 / ((p : ℝ) + 1) : ℝ) : ℂ) * Matrix.mulVec W (projG x) n‖ :=
        norm_nonneg _
      have hnn2 : 0 ≤ geomWeight p 1 * ‖projG x n‖ + (1 / ((p : ℝ) + 1)) * ‖Matrix.mulVec W (projG x) n‖ := by positivity
      have hsq := sq_le_sq' (by linarith) htri
      have hconv : (geomWeight p 1 * ‖projG x n‖ + (1 / ((p : ℝ) + 1)) * ‖Matrix.mulVec W (projG x) n‖) ^ 2 ≤
          geomWeight p 1 * ‖projG x n‖ ^ 2 + (1 / ((p : ℝ) + 1)) * ‖Matrix.mulVec W (projG x) n‖ ^ 2 := by
        have hid : geomWeight p 1 * ‖projG x n‖ ^ 2 + (1 / ((p : ℝ) + 1)) * ‖Matrix.mulVec W (projG x) n‖ ^ 2 -
            (geomWeight p 1 * ‖projG x n‖ + (1 / ((p : ℝ) + 1)) * ‖Matrix.mulVec W (projG x) n‖) ^ 2 =
            geomWeight p 1 * (1 / ((p : ℝ) + 1)) * (‖projG x n‖ - ‖Matrix.mulVec W (projG x) n‖) ^ 2 := by
          have : geomWeight p 1 = 1 - 1 / ((p : ℝ) + 1) := by linarith
          rw [this]; ring
        have hnn : 0 ≤ geomWeight p 1 * (1 / ((p : ℝ) + 1)) * (‖projG x n‖ - ‖Matrix.mulVec W (projG x) n‖) ^ 2 := by
          positivity
        linarith
      exact le_trans hsq hconv
    calc
      l2NormSq _ ≤ ∑ n : ZMod M, (geomWeight p 1 * ‖projG x n‖ ^ 2 +
          (1 / ((p : ℝ) + 1)) * ‖Matrix.mulVec W (projG x) n‖ ^ 2) :=
        Finset.sum_le_sum fun n _ => hpt n
      _ = geomWeight p 1 * l2NormSq (projG x) + (1 / ((p : ℝ) + 1)) * l2NormSq (Matrix.mulVec W (projG x)) := by
        unfold l2NormSq; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = l2NormSq (projG x) := by rw [hVW.2.2.2 (projG x)]; linear_combination l2NormSq (projG x) * hqr
  -- (4) Strict q-contraction on Im(P_⊥): if projG z = 0, then P₀ (S z) = 0 AND ‖S z‖² ≤ q ‖z‖²!
  have hPerp_con : ∀ z : Fin L × ZMod M → ℂ, projG z = 0 →
      Matrix.mulVec P₀ (Matrix.mulVec S z) = 0 ∧
      l2NormSq (Matrix.mulVec S z) ≤ geomWeight p 1 * l2NormSq z := by
    intro z hz0
    have hP0Sz : Matrix.mulVec P₀ (Matrix.mulVec S z) = 0 := by
      ext ⟨j, n⟩
      rw [hP0_act _ j n, hprojG_S z, hz0, Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero]
      simp
    refine ⟨hP0Sz, ?_⟩
    -- Notice ∑_k √(q^k) z(k, m) = √Z * projG z m = 0!
    have hsum_q0 : ∀ m : ZMod M, ∑ k : Fin L, (Real.sqrt (geomWeight p k.val) : ℂ) * z (k, m) = 0 := fun m => by
      have h1 : projG z m = 0 := by simpa using congrFun hz0 m
      dsimp only [projG] at h1
      have hsc : ∑ k : Fin L, (Real.sqrt (geomWeight p k.val) : ℂ) * z (k, m) =
          (Real.sqrt (geomNormZ p L) : ℂ) * ∑ k : Fin L, (sqrtPiVec p L k : ℂ) * z (k, m) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← mul_assoc]
        congr 1
        have hR : Real.sqrt (geomNormZ p L) * sqrtPiVec p L k = Real.sqrt (geomWeight p k.val) := by
          unfold sqrtPiVec piFiber
          rw [Real.sqrt_div (le_of_lt (hgw_pos k.val)), mul_div_cancel₀ _ (ne_of_gt (Real.sqrt_pos.2 hZpos))]
        exact_mod_cast hR.symm
      rw [hsc, h1, mul_zero]
    -- Compute each fiber slice of S z explicitly!
    have hSz_row0 : (fun n => Matrix.mulVec S z (⟨0, NeZero.pos L⟩, n)) =
        ((Real.sqrt (geomWeight p (L + 1)) : ℝ) : ℂ) •
          Matrix.mulVec U₂ (fun m => z (⟨L - 1, by omega⟩, m)) := by
      ext n
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      have hterm : ∀ (k : Fin L) (m : ZMod M), S (⟨0, NeZero.pos L⟩, n) (k, m) * z (k, m) =
          (if k.val = L - 1 then (Real.sqrt (geomWeight p (L + 1)) : ℂ) * (U₂ n m * z (k, m)) else 0) +
          ((1 / ((p : ℝ) + 1) : ℝ) : ℂ) * (φ * oddBranchPermMat p M c n m) *
            ((Real.sqrt (geomWeight p k.val) : ℂ) * z (k, m)) := fun k m => by
        dsimp only [S]; rw [symmMarkovSMat_entry_b24 (by omega) hL c φ ⟨0, NeZero.pos L⟩ k n m]
        simp only [↓reduceIte, add_mul]
        congr 1
        · by_cases hk : k.val = L - 1 <;> simp [hk, U₂]; ring
        · push_cast; ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have hodd0 : ∑ k : Fin L, ∑ m : ZMod M,
          ((1 / ((p : ℝ) + 1) : ℝ) : ℂ) * (φ * oddBranchPermMat p M c n m) *
            ((Real.sqrt (geomWeight p k.val) : ℂ) * z (k, m)) = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun m _ => by rw [← Finset.mul_sum, hsum_q0 m, mul_zero]
      rw [hodd0, add_zero, Finset.sum_eq_single (⟨L - 1, by omega⟩ : Fin L)]
      · simp only [↓reduceIte]
      · intro k _ hk
        have hkv : k.val ≠ L - 1 := fun h' => hk (Fin.ext h')
        refine Finset.sum_eq_zero fun m _ => by simp [hkv]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    have hSz_rowj : ∀ j : {i : Fin L // i.val ≠ 0},
        (fun n => Matrix.mulVec S z (j.val, n)) =
          ((Real.sqrt (geomWeight p 1) : ℝ) : ℂ) •
            Matrix.mulVec U₂ (fun m => z (⟨j.val.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.val.isLt⟩, m)) := fun j => by
      ext n
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      let kPrev : Fin L := ⟨j.val.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.val.isLt⟩
      rw [Finset.sum_eq_single kPrev]
      · refine Finset.sum_congr rfl fun m _ => ?_
        dsimp only [S]; rw [symmMarkovSMat_entry_b24 (by omega) hL c φ j.val kPrev n m]
        simp only [j.property, ↓reduceIte, kPrev, U₂]; ring
      · intro k _ hk
        have hkv : k.val ≠ j.val.val - 1 := fun h' => hk (Fin.ext h')
        refine Finset.sum_eq_zero fun m _ => ?_
        dsimp only [S]; rw [symmMarkovSMat_entry_b24 (by omega) hL c φ j.val k n m]
        simp [j.property, hkv]
      · intro h'; exact absurd (Finset.mem_univ kPrev) h'
    have hscale_U2 : ∀ (t : ℕ) (v : ZMod M → ℂ),
        l2NormSq (((Real.sqrt (geomWeight p t) : ℝ) : ℂ) • Matrix.mulVec U₂ v) = geomWeight p t * l2NormSq v := fun t v => by
      conv_lhs => unfold l2NormSq
      have hpt : ∀ n : ZMod M, ‖(((Real.sqrt (geomWeight p t) : ℝ) : ℂ) • Matrix.mulVec U₂ v) n‖ ^ 2 =
          geomWeight p t * ‖Matrix.mulVec U₂ v n‖ ^ 2 := fun n => by
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (le_of_lt (hgw_pos t))]
      simp_rw [hpt, ← Finset.mul_sum]
      change geomWeight p t * l2NormSq (Matrix.mulVec U₂ v) = _
      rw [hU2.2.2 v]
    let r0 : Fin L := ⟨0, NeZero.pos L⟩
    let kLast : Fin L := ⟨L - 1, by omega⟩
    have hsplit_Sz : l2NormSq (Matrix.mulVec S z) =
        geomWeight p (L + 1) * l2NormSq (fun m => z (kLast, m)) +
        geomWeight p 1 * ∑ j : {i : Fin L // i.val ≠ 0},
          l2NormSq (fun m => z (⟨j.val.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.val.isLt⟩, m)) := by
      have h1 : l2NormSq (Matrix.mulVec S z) = ∑ j : Fin L, l2NormSq (fun n => Matrix.mulVec S z (j, n)) := by
        unfold l2NormSq; rw [Fintype.sum_prod_type]
      rw [h1, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r0), hSz_row0, hscale_U2 (L + 1)]
      congr 1
      have hbij : ∑ j ∈ Finset.univ.erase r0, l2NormSq (fun n => Matrix.mulVec S z (j, n)) =
          ∑ j : {i : Fin L // i.val ≠ 0}, l2NormSq (fun n => Matrix.mulVec S z (j.val, n)) := by
        refine Finset.sum_bij (fun j hj => (⟨j, fun h' => (Finset.mem_erase.1 hj).1 (Fin.ext h')⟩ : {i : Fin L // i.val ≠ 0}))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h' => congrArg Subtype.val h')
          (fun j _ => ⟨j.val, Finset.mem_erase.2 ⟨fun h' => j.property (by rw [h']), Finset.mem_univ _⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [hbij, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hSz_rowj j, hscale_U2 1]
    have hsplit_z : l2NormSq z =
        l2NormSq (fun m => z (kLast, m)) +
        ∑ j : {i : Fin L // i.val ≠ 0},
          l2NormSq (fun m => z (⟨j.val.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.val.isLt⟩, m)) := by
      have h1 : l2NormSq z = ∑ k : Fin L, l2NormSq (fun m => z (k, m)) := by
        unfold l2NormSq; rw [Fintype.sum_prod_type]
      rw [h1, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kLast)]
      congr 1
      refine Finset.sum_bij
        (fun k hk => (⟨⟨k.val + 1, by
          have hklt := k.isLt; have hkne : k.val ≠ L - 1 := fun h' => (Finset.mem_erase.1 hk).1 (Fin.ext h')
          omega⟩, by dsimp only; omega⟩ : {i : Fin L // i.val ≠ 0}))
        (fun _ _ => Finset.mem_univ _)
        (fun k1 _ k2 _ h' => Fin.ext (by have := congrArg (fun a => a.val.val) h'; dsimp only at this; omega))
        (fun j _ => ⟨⟨j.val.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.val.isLt⟩,
          Finset.mem_erase.2 ⟨fun h' => by
            have hval := congrArg Fin.val h'; dsimp only [kLast] at hval
            have := j.val.isLt; have := j.property; omega, Finset.mem_univ _⟩,
          Subtype.ext (Fin.ext (by dsimp only; have := j.property; omega))⟩)
        (fun _ _ => rfl)
    have hqL1_le : geomWeight p (L + 1) ≤ geomWeight p 1 := by
      unfold geomWeight
      exact pow_le_pow_of_le_one (by positivity)
        (le_of_lt (by rw [div_lt_one hp1_pos]; linarith)) (by omega)
    rw [hsplit_Sz, hsplit_z, mul_add]
    linarith [mul_le_mul_of_nonneg_right hqL1_le (l2NormSq_nonneg_b24 (fun m => z (kLast, m)))]
  -- (5) Exact off-diagonal coupling ‖(1 - P₀) S (P₀ x)‖² = b_p² ‖(W - 1) (projG x)‖²!
  have hcouple : ∀ x : Fin L × ZMod M → ℂ,
      l2NormSq (Matrix.mulVec S (Matrix.mulVec P₀ x) - Matrix.mulVec P₀ (Matrix.mulVec S (Matrix.mulVec P₀ x))) =
        fiberPerpCouplingSq p L * l2NormSq (Matrix.mulVec (W - 1) (projG x)) := by
    intro x
    let g := projG x
    -- First compute Q (1 ⊗ g) and lift by √π!
    let f1 : Fin L × ZMod M → ℂ := fun a => g a.2
    have hP0_eq : Matrix.mulVec P₀ x = fun a => (sqrtPiVec p L a.1 : ℂ) * f1 a := by
      ext ⟨j, n⟩; exact hP0_act x j n
    have hS_P0 : Matrix.mulVec S (Matrix.mulVec P₀ x) =
        fun a => (sqrtPiVec p L a.1 : ℂ) * Matrix.mulVec (markovOpQMat p L M c φ) f1 a := by
      rw [hP0_eq]; exact symmMarkovSMat_mulVec_sqrtPi_b24 (by omega) (by omega) c φ f1
    have hQf1 : ∀ j : Fin L, ∀ n : ZMod M, Matrix.mulVec (markovOpQMat p L M c φ) f1 (j, n) =
        if j.val = 0 then
          Matrix.mulVec U₂ g n + ((1 - geomWeight p L : ℝ) : ℂ) * Matrix.mulVec U₂ (Matrix.mulVec (W - 1) g) n
        else
          Matrix.mulVec U₂ g n := fun j n => by
      conv_lhs => simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]; dsimp only [f1]
      by_cases hj : j.val = 0
      · simp only [hj, ↓reduceIte]
        have hterm : ∀ (k : Fin L) (m : ZMod M), markovOpQMat p L M c φ (j, n) (k, m) * g m =
            (if k.val = L - 1 then (geomWeight p L : ℂ) * (U₂ n m * g m) else 0) +
            (geomWeight p k.val : ℂ) * ((φ / ((p : ℂ) + 1)) * (oddBranchPermMat p M c n m * g m)) := fun k m => by
          unfold markovOpQMat; simp only [hj, ↓reduceIte, add_mul]
          congr 1
          · by_cases hk : k.val = L - 1 <;> simp [hk, U₂]; ring
          · ring
        simp_rw [hterm, Finset.sum_add_distrib]
        have h1 : ∑ k : Fin L, ∑ m : ZMod M,
              (if k.val = L - 1 then (geomWeight p L : ℂ) * (U₂ n m * g m) else 0) =
            (geomWeight p L : ℂ) * Matrix.mulVec U₂ g n := by
          rw [Finset.sum_eq_single (⟨L - 1, by omega⟩ : Fin L)]
          · simp only [↓reduceIte, Matrix.mulVec, dotProduct, Finset.mul_sum]
          · intro k _ hk; have hkv : k.val ≠ L - 1 := fun h' => hk (Fin.ext h')
            refine Finset.sum_eq_zero fun m _ => by simp [hkv]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        have h2 : ∑ k : Fin L, ∑ m : ZMod M,
              (geomWeight p k.val : ℂ) * ((φ / ((p : ℂ) + 1)) * (oddBranchPermMat p M c n m * g m)) =
            ((1 - geomWeight p L : ℝ) : ℂ) * (φ * Matrix.mulVec (oddBranchPermMat p M c) g n) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          have hZ : ∑ k : Fin L, (geomWeight p k.val : ℂ) = (((p : ℝ) + 1) * (1 - geomWeight p L) : ℝ) := by
            have := geomNormZ_eq_b24 p L; unfold geomNormZ at this; exact_mod_cast this
          rw [hZ]
          have hp1C : ((p : ℂ) + 1) ≠ 0 := by exact_mod_cast hp1_ne
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by push_cast; field_simp [hp1C]
        rw [h1, h2]
        have hWsub : Matrix.mulVec U₂ (Matrix.mulVec (W - 1) g) n =
            φ * Matrix.mulVec (oddBranchPermMat p M c) g n - Matrix.mulVec U₂ g n := by
          have h' : Matrix.mulVec U₂ (Matrix.mulVec (W - 1) g) =
              φ • Matrix.mulVec (oddBranchPermMat p M c) g - Matrix.mulVec U₂ g := by
            rw [Matrix.mulVec_mulVec, Matrix.mul_sub, hU2W, Matrix.mul_one, Matrix.sub_mulVec, Matrix.smul_mulVec]
          rw [h']; simp
        rw [hWsub]; push_cast; ring
      · simp only [hj, ↓reduceIte]
        let kPrev : Fin L := ⟨j.val - 1, by have := j.isLt; omega⟩
        dsimp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single kPrev]
        · refine Finset.sum_congr rfl fun m _ => by unfold markovOpQMat; simp [hj, kPrev, U₂]
        · intro k _ hk; have hkv : k.val ≠ j.val - 1 := fun h' => hk (Fin.ext h')
          refine Finset.sum_eq_zero fun m _ => by unfold markovOpQMat; simp [hj, hkv]
        · intro h'; exact absurd (Finset.mem_univ kPrev) h'
    have hprojG_P0 : projG (Matrix.mulVec P₀ x) = g := by
      ext n; dsimp only [projG, g]
      simp_rw [hP0_act x _ n, ← mul_assoc, ← Finset.sum_mul, hv0_sumC, one_mul]
      rfl
    -- Compute (S P₀ x - P₀ S P₀ x)(j, n) = √π_j * c_j * U₂ (W - 1) g n!
    have hdiff_pt : ∀ j : Fin L, ∀ n : ZMod M,
        (Matrix.mulVec S (Matrix.mulVec P₀ x) - Matrix.mulVec P₀ (Matrix.mulVec S (Matrix.mulVec P₀ x))) (j, n) =
          (sqrtPiVec p L j : ℂ) *
            ((if j.val = 0 then (1 - geomWeight p L - 1 / ((p : ℝ) + 1) : ℝ) else -(1 / ((p : ℝ) + 1) : ℝ)) : ℂ) *
            Matrix.mulVec U₂ (Matrix.mulVec (W - 1) g) n := fun j n => by
      simp only [Pi.sub_apply]
      rw [hP0_act _ j n, hprojG_S (Matrix.mulVec P₀ x), hprojG_P0, hS_P0]
      dsimp only
      rw [hQf1 j n]
      by_cases hj : j.val = 0
      · simp only [hj, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
      · simp only [hj, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    have hnorm_sum :
        l2NormSq (Matrix.mulVec S (Matrix.mulVec P₀ x) - Matrix.mulVec P₀ (Matrix.mulVec S (Matrix.mulVec P₀ x))) =
          (∑ j : Fin L, piFiber p L j *
            (if j.val = 0 then 1 - geomWeight p L - 1 / ((p : ℝ) + 1) else -(1 / ((p : ℝ) + 1))) ^ 2) *
          l2NormSq (Matrix.mulVec U₂ (Matrix.mulVec (W - 1) g)) := by
      unfold l2NormSq
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hdiff_pt j n, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (by unfold sqrtPiVec; exact Real.sqrt_nonneg _), hv0_sq j]
      by_cases hj : j.val = 0
      · simp only [hj, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      · simp only [hj, ↓reduceIte, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs, neg_sq]
    rw [hnorm_sum, hU2.2.2 (Matrix.mulVec (W - 1) g)]
    congr 1
    -- Exact scalar sum = p (1 - q^{L - 1}) / (p + 1)²!
    let r0 : Fin L := ⟨0, NeZero.pos L⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r0)]
    have htail : ∑ j ∈ Finset.univ.erase r0, piFiber p L j *
          (if j.val = 0 then 1 - geomWeight p L - 1 / ((p : ℝ) + 1) else -(1 / ((p : ℝ) + 1))) ^ 2 =
        (1 - piFiber p L r0) * (1 / ((p : ℝ) + 1)) ^ 2 := by
      have hterm : ∀ j ∈ Finset.univ.erase r0, piFiber p L j *
            (if j.val = 0 then 1 - geomWeight p L - 1 / ((p : ℝ) + 1) else -(1 / ((p : ℝ) + 1))) ^ 2 =
          piFiber p L j * (1 / ((p : ℝ) + 1)) ^ 2 := fun j hj => by
        have hj0 : j.val ≠ 0 := fun h' => (Finset.mem_erase.1 hj).1 (Fin.ext h')
        simp only [hj0, ↓reduceIte, neg_sq]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      have hrem : ∑ j ∈ Finset.univ.erase r0, piFiber p L j = 1 - piFiber p L r0 := by
        have h1 := hpi_sum
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r0)] at h1; linarith
      rw [hrem]
    rw [htail]
    simp only [r0, ↓reduceIte]
    have hpi0 : piFiber p L r0 = 1 / (((p : ℝ) + 1) * (1 - geomWeight p L)) := by
      unfold piFiber; rw [geomNormZ_eq_b24]; dsimp only [r0]; simp [geomWeight]
    have h1qL_ne : 1 - geomWeight p L ≠ 0 := ne_of_gt (sub_pos.2 (geomWeight_lt_one_b24 (by omega) (by omega)))
    have hqL_eq : geomWeight p L = (p : ℝ) / ((p : ℝ) + 1) * geomWeight p (L - 1) := by
      have h1 := geomWeight_add_b24 p 1 (L - 1)
      have h1L : 1 + (L - 1) = L := by omega
      rw [h1L] at h1; rw [← h1]; unfold geomWeight; rw [pow_one]
    have h1qL_ne' : 1 - (p : ℝ) / ((p : ℝ) + 1) * geomWeight p (L - 1) ≠ 0 := by
      rwa [← hqL_eq]
    have hden_eq : ((p : ℝ) + 1) * (1 - (p : ℝ) / ((p : ℝ) + 1) * geomWeight p (L - 1)) =
        1 + (p : ℝ) - (p : ℝ) * geomWeight p (L - 1) := by field_simp [hp1_ne]; ring
    have hden2 : (1 : ℝ) + (p : ℝ) - (p : ℝ) * geomWeight p (L - 1) ≠ 0 := by
      have h := mul_ne_zero hp1_ne h1qL_ne'
      rwa [← hden_eq]
    have hpi0' : piFiber p L r0 = 1 / (1 + (p : ℝ) - (p : ℝ) * geomWeight p (L - 1)) := by
      rw [hpi0, hqL_eq, hden_eq]
    rw [hpi0', hqL_eq]; unfold fiberPerpCouplingSq
    field_simp [hp1_ne, hden2]; ring
  exact ⟨⟨hP0_act, hP0_norm, hPyth⟩, hprojG_S, hprojG_con, hPerp_con, hcouple⟩

/-- Helper 3: Zero-Lock `k = 3` stationary-fiber (`v₀`) commutator energy bound. -/
private theorem three_step_v0_bound_b24 {p L M : ℕ} [NeZero L] [NeZero M]
    (hp : 2 ≤ p) (hL : 2 ≤ L) (hcop : Nat.Coprime M (2 * p)) (c : ℤ)
    {φ₀ φ₁ φ₂ : ℂ} (hφ₀ : ‖φ₀‖ = 1) (hφ₁ : ‖φ₁‖ = 1) (hφ₂ : ‖φ₂‖ = 1)
    (g₁ g₂ : ZMod M → ℂ)
    (hg2_eq : g₂ = Matrix.mulVec (doublingPermMat M) g₁ + ((1 / ((p : ℝ) + 1) : ℝ) : ℂ) •
      Matrix.mulVec (doublingPermMat M) (Matrix.mulVec (rightUnitW p M c φ₁ - 1) g₁)) :
    ((1 / 5) * ‖(φ₁ * star φ₀) ^ 2 - (φ₂ * star φ₁)‖ ^ 2) * l2NormSq g₁ ≤
      (4 + 16 / ((p : ℝ) + 1) ^ 2) *
        (l2NormSq (Matrix.mulVec (leftUnitV p M c φ₀ - 1) g₁) +
         l2NormSq (Matrix.mulVec (rightUnitW p M c φ₁ - 1) g₁) +
         l2NormSq (Matrix.mulVec (rightUnitW p M c φ₂ - 1) g₂)) := by
  have _ := hp; have _ := hL
  have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop).1.symm
  have hU2 := doublingPermMat_unitary_b24 hcop2
  have hVW0 := leftUnitV_rightUnitW_unitary_b24 hcop c hφ₀
  have hVW1 := leftUnitV_rightUnitW_unitary_b24 hcop c hφ₁
  have hVW2 := leftUnitV_rightUnitW_unitary_b24 hcop c hφ₂
  have htri := triple_commutator_scalar_b24 hcop c φ₀ φ₁ φ₂
  dsimp only at htri
  let V₀ := leftUnitV p M c φ₀
  let W₁ := rightUnitW p M c φ₁
  let W₂ := rightUnitW p M c φ₂
  let U₂ := doublingPermMat M
  let W₂c := U₂.conjTranspose * W₂ * U₂
  let A := V₀ * W₁.conjTranspose
  let B := W₁ * W₂c.conjTranspose
  have hW2c_unit : W₂c * W₂c.conjTranspose = 1 ∧ W₂c.conjTranspose * W₂c = 1 ∧
      ∀ v, l2NormSq (Matrix.mulVec W₂c v) = l2NormSq v := by
    have h1 : W₂c * W₂c.conjTranspose = 1 := by
      dsimp only [W₂c]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc
        U₂.conjTranspose * W₂ * U₂ * (U₂.conjTranspose * (W₂.conjTranspose * U₂)) =
            U₂.conjTranspose * (W₂ * (U₂ * U₂.conjTranspose) * W₂.conjTranspose) * U₂ := by
          simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hU2.1, Matrix.mul_one, hVW2.2.1, Matrix.mul_one, hU2.2.1]
    have h2 : W₂c.conjTranspose * W₂c = 1 := by
      dsimp only [W₂c]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc
        U₂.conjTranspose * (W₂.conjTranspose * U₂) * (U₂.conjTranspose * W₂ * U₂) =
            U₂.conjTranspose * (W₂.conjTranspose * (U₂ * U₂.conjTranspose) * W₂) * U₂ := by
          simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hU2.1, Matrix.mul_one, hVW2.2.2.1, Matrix.mul_one, hU2.2.1]
    exact ⟨h1, h2, unitary_l2NormSq_isometry_b24 W₂c h2⟩
  have hA_iso : ∀ v, l2NormSq (Matrix.mulVec A v) = l2NormSq v := fun v => by
    dsimp only [A]; rw [← Matrix.mulVec_mulVec, hVW0.1.2.2]
    exact unitary_l2NormSq_isometry_b24 W₁.conjTranspose
      (by rw [Matrix.conjTranspose_conjTranspose]; exact hVW1.2.1) v
  have hB_iso : ∀ v, l2NormSq (Matrix.mulVec B v) = l2NormSq v := fun v => by
    dsimp only [B]; rw [← Matrix.mulVec_mulVec, hVW1.2.2.2]
    exact unitary_l2NormSq_isometry_b24 W₂c.conjTranspose
      (by rw [Matrix.conjTranspose_conjTranspose]; exact hW2c_unit.1) v
  have hB_unit : B.conjTranspose * B = 1 := by
    dsimp only [B]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      W₂c * W₁.conjTranspose * (W₁ * W₂c.conjTranspose) =
          W₂c * (W₁.conjTranspose * W₁) * W₂c.conjTranspose := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hVW1.2.2.1, Matrix.mul_one, hW2c_unit.1]
  let ζ : ℂ := (φ₀ * star φ₁) ^ 2 * (star φ₁ * φ₂)
  have hζ_norm : ‖ζ - 1‖ = ‖(φ₁ * star φ₀) ^ 2 - (φ₂ * star φ₁)‖ := by
    have hφ0_m : φ₀ * star φ₀ = 1 := by rw [Complex.star_def, Complex.mul_conj', hφ₀]; norm_num
    have hφ1_m : φ₁ * star φ₁ = 1 := by rw [Complex.star_def, Complex.mul_conj', hφ₁]; norm_num
    have hfact : (φ₁ * star φ₀) ^ 2 * (ζ - 1) = (φ₂ * star φ₁) - (φ₁ * star φ₀) ^ 2 := by
      dsimp only [ζ]
      have hsq : (φ₁ * star φ₀) ^ 2 * (φ₀ * star φ₁) ^ 2 = 1 := by
        rw [← mul_pow]; have : (φ₁ * star φ₀) * (φ₀ * star φ₁) = 1 := by
          linear_combination (φ₁ * star φ₁) * hφ0_m + hφ1_m
        rw [this, one_pow]
      linear_combination (star φ₁ * φ₂) * hsq
    have hnorm_fac : ‖(φ₁ * star φ₀) ^ 2‖ = 1 := by
      rw [norm_pow, norm_mul, hφ₁, norm_star, hφ₀]; norm_num
    calc
      ‖ζ - 1‖ = ‖(φ₁ * star φ₀) ^ 2 * (ζ - 1)‖ := by rw [norm_mul, hnorm_fac, one_mul]
      _ = ‖(φ₂ * star φ₁) - (φ₁ * star φ₀) ^ 2‖ := by rw [hfact]
      _ = ‖(φ₁ * star φ₀) ^ 2 - (φ₂ * star φ₁)‖ := norm_sub_rev _ _
  have hA2_eq : A * A = ζ • B := by
    calc
      A * A = A * A * (B.conjTranspose * B) := by rw [hB_unit, Matrix.mul_one]
      _ = (A * A * B.conjTranspose) * B := by rw [← Matrix.mul_assoc]
      _ = ζ • B := by rw [htri, Matrix.smul_mul, Matrix.one_mul]
  have hA2B_norm : ‖(φ₁ * star φ₀) ^ 2 - (φ₂ * star φ₁)‖ ^ 2 * l2NormSq g₁ =
      l2NormSq (Matrix.mulVec (A * A - B) g₁) := by
    have hvec : Matrix.mulVec (A * A - B) g₁ = (ζ - 1) • Matrix.mulVec B g₁ := by
      rw [hA2_eq, Matrix.sub_mulVec, Matrix.smul_mulVec]
      ext n; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hvec]
    conv_rhs => unfold l2NormSq
    have hpt : ∀ n : ZMod M, ‖((ζ - 1) • Matrix.mulVec B g₁) n‖ ^ 2 =
        ‖ζ - 1‖ ^ 2 * ‖Matrix.mulVec B g₁ n‖ ^ 2 := fun n => by
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    simp_rw [hpt, ← Finset.mul_sum]
    change _ = ‖ζ - 1‖ ^ 2 * l2NormSq (Matrix.mulVec B g₁)
    rw [hB_iso g₁, hζ_norm]
  have h5_cs : l2NormSq (Matrix.mulVec (A * A - B) g₁) ≤
      5 * l2NormSq (Matrix.mulVec (A - 1) g₁) + 5 * l2NormSq (Matrix.mulVec (B - 1) g₁) := by
    have hsplit : Matrix.mulVec (A * A - B) g₁ =
        Matrix.mulVec (A + 1) (Matrix.mulVec (A - 1) g₁) - Matrix.mulVec (B - 1) g₁ := by
      have hmat : A * A - B = (A + 1) * (A - 1) - (B - 1) := by
        simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
      rw [Matrix.mulVec_mulVec, hmat, Matrix.sub_mulVec]
    rw [hsplit]
    have hpt_le : l2NormSq (Matrix.mulVec (A + 1) (Matrix.mulVec (A - 1) g₁) - Matrix.mulVec (B - 1) g₁) ≤
        (5 / 4) * l2NormSq (Matrix.mulVec (A + 1) (Matrix.mulVec (A - 1) g₁)) +
        5 * l2NormSq (Matrix.mulVec (B - 1) g₁) := by
      unfold l2NormSq; simp only [Pi.sub_apply]
      calc
        ∑ n : ZMod M, _ ≤ ∑ n : ZMod M, ((5 / 4) * ‖Matrix.mulVec (A + 1) (Matrix.mulVec (A - 1) g₁) n‖ ^ 2 +
            5 * ‖Matrix.mulVec (B - 1) g₁ n‖ ^ 2) :=
          Finset.sum_le_sum fun n _ => norm_sub_sq_le_five_fourths_b24 _ _
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hA1 := unitary_add_one_le_four_b24 A hA_iso (Matrix.mulVec (A - 1) g₁)
    linarith
  have hA_bnd : l2NormSq (Matrix.mulVec (A - 1) g₁) ≤
      2 * l2NormSq (Matrix.mulVec (V₀ - 1) g₁) + 2 * l2NormSq (Matrix.mulVec (W₁ - 1) g₁) :=
    unitary_commutator_le_two_b24 V₀ W₁ hVW0.1.2.2 hVW1.2.1 hVW1.2.2.2 g₁
  have hB_bnd : l2NormSq (Matrix.mulVec (B - 1) g₁) ≤
      2 * l2NormSq (Matrix.mulVec (W₁ - 1) g₁) + 2 * l2NormSq (Matrix.mulVec (W₂ - 1) (Matrix.mulVec U₂ g₁)) := by
    have h1 := unitary_commutator_le_two_b24 W₁ W₂c hVW1.2.2.2 hW2c_unit.1 hW2c_unit.2.2 g₁
    have hW2c_eq : l2NormSq (Matrix.mulVec (W₂c - 1) g₁) = l2NormSq (Matrix.mulVec (W₂ - 1) (Matrix.mulVec U₂ g₁)) := by
      have hvec : Matrix.mulVec U₂ (Matrix.mulVec (W₂c - 1) g₁) = Matrix.mulVec (W₂ - 1) (Matrix.mulVec U₂ g₁) := by
        dsimp only [W₂c]
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_one, Matrix.one_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU2.1, Matrix.one_mul]
      rw [← hU2.2.2 (Matrix.mulVec (W₂c - 1) g₁), hvec]
    rwa [hW2c_eq] at h1
  have hW2_U2g1 : l2NormSq (Matrix.mulVec (W₂ - 1) (Matrix.mulVec U₂ g₁)) ≤
      2 * l2NormSq (Matrix.mulVec (W₂ - 1) g₂) +
      (8 / ((p : ℝ) + 1) ^ 2) * l2NormSq (Matrix.mulVec (W₁ - 1) g₁) := by
    have hU2g1 : Matrix.mulVec U₂ g₁ = g₂ + (-((1 / ((p : ℝ) + 1) : ℝ) : ℂ)) •
        Matrix.mulVec U₂ (Matrix.mulVec (W₁ - 1) g₁) := by
      rw [hg2_eq]; ext n; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hU2g1, Matrix.mulVec_add, Matrix.mulVec_smul]
    have hle2 : l2NormSq (Matrix.mulVec (W₂ - 1) g₂ +
          (-((1 / ((p : ℝ) + 1) : ℝ) : ℂ)) • Matrix.mulVec (W₂ - 1) (Matrix.mulVec U₂ (Matrix.mulVec (W₁ - 1) g₁))) ≤
        2 * l2NormSq (Matrix.mulVec (W₂ - 1) g₂) +
        2 * l2NormSq ((-((1 / ((p : ℝ) + 1) : ℝ) : ℂ)) •
          Matrix.mulVec (W₂ - 1) (Matrix.mulVec U₂ (Matrix.mulVec (W₁ - 1) g₁))) := by
      unfold l2NormSq; simp only [Pi.add_apply]
      calc
        ∑ n : ZMod M, _ ≤ ∑ n : ZMod M, (2 * ‖Matrix.mulVec (W₂ - 1) g₂ n‖ ^ 2 +
            2 * ‖((-((1 / ((p : ℝ) + 1) : ℝ) : ℂ)) •
              Matrix.mulVec (W₂ - 1) (Matrix.mulVec U₂ (Matrix.mulVec (W₁ - 1) g₁))) n‖ ^ 2) :=
          Finset.sum_le_sum fun n _ => norm_add_sq_le_two_b24 _ _
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsc : l2NormSq ((-((1 / ((p : ℝ) + 1) : ℝ) : ℂ)) •
          Matrix.mulVec (W₂ - 1) (Matrix.mulVec U₂ (Matrix.mulVec (W₁ - 1) g₁))) =
        (1 / ((p : ℝ) + 1) ^ 2) * l2NormSq (Matrix.mulVec (W₂ - 1) (Matrix.mulVec U₂ (Matrix.mulVec (W₁ - 1) g₁))) := by
      conv_lhs => unfold l2NormSq
      have hpt : ∀ n : ZMod M, ‖((-((1 / ((p : ℝ) + 1) : ℝ) : ℂ)) •
            Matrix.mulVec (W₂ - 1) (Matrix.mulVec U₂ (Matrix.mulVec (W₁ - 1) g₁))) n‖ ^ 2 =
          (1 / ((p : ℝ) + 1) ^ 2) * ‖Matrix.mulVec (W₂ - 1) (Matrix.mulVec U₂ (Matrix.mulVec (W₁ - 1) g₁)) n‖ ^ 2 := fun n => by
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, norm_neg, Complex.norm_real,
          Real.norm_eq_abs, sq_abs, div_pow, one_pow]
      simp_rw [hpt, ← Finset.mul_sum]; rfl
    have hW2_4 : l2NormSq (Matrix.mulVec (W₂ - 1) (Matrix.mulVec U₂ (Matrix.mulVec (W₁ - 1) g₁))) ≤
        4 * l2NormSq (Matrix.mulVec (W₁ - 1) g₁) := by
      have h1 := unitary_sub_one_le_four_b24 W₂ hVW2.2.2.2 (Matrix.mulVec U₂ (Matrix.mulVec (W₁ - 1) g₁))
      rwa [hU2.2.2] at h1
    have hsc_bnd : 2 * ((1 / ((p : ℝ) + 1) ^ 2) *
        l2NormSq (Matrix.mulVec (W₂ - 1) (Matrix.mulVec U₂ (Matrix.mulVec (W₁ - 1) g₁)))) ≤
        (8 / ((p : ℝ) + 1) ^ 2) * l2NormSq (Matrix.mulVec (W₁ - 1) g₁) := by
      have h1 := mul_le_mul_of_nonneg_left hW2_4 (by positivity : (0 : ℝ) ≤ 2 / ((p : ℝ) + 1) ^ 2)
      have hL : 2 * ((1 / ((p : ℝ) + 1) ^ 2) *
          l2NormSq (Matrix.mulVec (W₂ - 1) (Matrix.mulVec U₂ (Matrix.mulVec (W₁ - 1) g₁)))) =
        (2 / ((p : ℝ) + 1) ^ 2) *
          l2NormSq (Matrix.mulVec (W₂ - 1) (Matrix.mulVec U₂ (Matrix.mulVec (W₁ - 1) g₁))) := by ring
      have hR : (2 / ((p : ℝ) + 1) ^ 2) * (4 * l2NormSq (Matrix.mulVec (W₁ - 1) g₁)) =
          (8 / ((p : ℝ) + 1) ^ 2) * l2NormSq (Matrix.mulVec (W₁ - 1) g₁) := by ring
      linarith
    linarith
  have h5 : ‖(φ₁ * star φ₀) ^ 2 - (φ₂ * star φ₁)‖ ^ 2 * l2NormSq g₁ ≤
      10 * l2NormSq (Matrix.mulVec (V₀ - 1) g₁) +
      (20 + 80 / ((p : ℝ) + 1) ^ 2) * l2NormSq (Matrix.mulVec (W₁ - 1) g₁) +
      20 * l2NormSq (Matrix.mulVec (W₂ - 1) g₂) := by
    have h20 : 10 * ((8 / ((p : ℝ) + 1) ^ 2) * l2NormSq (Matrix.mulVec (W₁ - 1) g₁)) =
        (80 / ((p : ℝ) + 1) ^ 2) * l2NormSq (Matrix.mulVec (W₁ - 1) g₁) := by ring
    linarith [hA2B_norm, h5_cs, hA_bnd, hB_bnd, hW2_U2g1, h20]
  have hnnV0 := l2NormSq_nonneg_b24 (Matrix.mulVec (V₀ - 1) g₁)
  have hnnW2 := l2NormSq_nonneg_b24 (Matrix.mulVec (W₂ - 1) g₂)
  have hpos16 : (0 : ℝ) ≤ 16 / ((p : ℝ) + 1) ^ 2 := by positivity
  have h16V0 : 0 ≤ (16 / ((p : ℝ) + 1) ^ 2) * l2NormSq (Matrix.mulVec (V₀ - 1) g₁) :=
    mul_nonneg hpos16 hnnV0
  have h16W2 : 0 ≤ (16 / ((p : ℝ) + 1) ^ 2) * l2NormSq (Matrix.mulVec (W₂ - 1) g₂) :=
    mul_nonneg hpos16 hnnW2
  have hdiv5 : (1 / 5) * (10 * l2NormSq (Matrix.mulVec (V₀ - 1) g₁) +
      (20 + 80 / ((p : ℝ) + 1) ^ 2) * l2NormSq (Matrix.mulVec (W₁ - 1) g₁) +
      20 * l2NormSq (Matrix.mulVec (W₂ - 1) g₂)) =
    2 * l2NormSq (Matrix.mulVec (V₀ - 1) g₁) +
    (4 + 16 / ((p : ℝ) + 1) ^ 2) * l2NormSq (Matrix.mulVec (W₁ - 1) g₁) +
    4 * l2NormSq (Matrix.mulVec (W₂ - 1) g₂) := by ring
  have hfinal : (4 + 16 / ((p : ℝ) + 1) ^ 2) *
      (l2NormSq (Matrix.mulVec (V₀ - 1) g₁) +
       l2NormSq (Matrix.mulVec (W₁ - 1) g₁) +
       l2NormSq (Matrix.mulVec (W₂ - 1) g₂)) =
    (4 + 16 / ((p : ℝ) + 1) ^ 2) * l2NormSq (Matrix.mulVec (V₀ - 1) g₁) +
    (4 + 16 / ((p : ℝ) + 1) ^ 2) * l2NormSq (Matrix.mulVec (W₁ - 1) g₁) +
    (4 + 16 / ((p : ℝ) + 1) ^ 2) * l2NormSq (Matrix.mulVec (W₂ - 1) g₂) := by ring
  have h15 := mul_le_mul_of_nonneg_left h5 (by norm_num : (0 : ℝ) ≤ 1 / 5)
  linarith

/-- Helper 4: Fiber-perp (`Im(P_⊥)`) `1`-step dissipation bound `‖x₁ - P₀ x₁‖² ≤ K_⊥ (‖x₁‖² - ‖x₂‖²)`. -/
private theorem three_step_perp_bound_b24 {p L M : ℕ} [NeZero L] [NeZero M]
    (hp : 2 ≤ p) (hL : 2 ≤ L) (hcop : Nat.Coprime M (2 * p)) (c : ℤ)
    {φ₁ : ℂ} (hφ₁ : ‖φ₁‖ = 1) (x₁ : Fin L × ZMod M → ℂ)
    (hΔ1_W1 : arrowheadPsdConst p L *
      l2NormSq (Matrix.mulVec (rightUnitW p M c φ₁ - 1)
        (fun n => ∑ j : Fin L, (sqrtPiVec p L j : ℂ) * x₁ (j, n))) ≤
      l2NormSq x₁ - l2NormSq (Matrix.mulVec (symmMarkovSMat p L M c φ₁) x₁)) :
    l2NormSq (x₁ - Matrix.mulVec (fiberStatProj p L M) x₁) ≤
      ((2 / (1 - geomWeight p 1)) *
        (1 + ((1 + geomWeight p 1) / (1 - geomWeight p 1)) *
          (fiberPerpCouplingSq p L / arrowheadPsdConst p L))) *
      (l2NormSq x₁ - l2NormSq (Matrix.mulVec (symmMarkovSMat p L M c φ₁) x₁)) := by
  have hP := fiberStatProj_structure_b24 hp hL hcop c hφ₁
  dsimp only at hP
  have hgw_pos : ∀ t : ℕ, 0 < geomWeight p t := fun t => geomWeight_pos_b24 (by omega) t
  have hcop_pos : 0 < arrowheadPsdConst p L := by
    unfold arrowheadPsdConst; exact div_pos (hgw_pos L) (by positivity)
  have hq_pos : 0 < geomWeight p 1 := hgw_pos 1
  have h1q_pos : 0 < 1 - geomWeight p 1 := sub_pos.2 (geomWeight_lt_one_b24 (by omega) (le_refl 1))
  have hbp2_nn : 0 ≤ fiberPerpCouplingSq p L := by
    unfold fiberPerpCouplingSq
    have : 0 < 1 - geomWeight p (L - 1) := sub_pos.2 (geomWeight_lt_one_b24 (by omega) (by omega))
    positivity
  let S₁ := symmMarkovSMat p L M c φ₁
  let P₀ := fiberStatProj p L M
  let x₂ := Matrix.mulVec S₁ x₁
  let projG : (Fin L × ZMod M → ℂ) → (ZMod M → ℂ) := fun x n =>
    ∑ j : Fin L, (sqrtPiVec p L j : ℂ) * x (j, n)
  let z₁ := x₁ - Matrix.mulVec P₀ x₁
  have hz1_pg : projG z₁ = 0 := by
    ext n; simp only [Pi.zero_apply]; dsimp only [z₁, projG]
    have hsub : ∑ j : Fin L, (sqrtPiVec p L j : ℂ) * (x₁ - Matrix.mulVec P₀ x₁) (j, n) =
        (∑ j : Fin L, (sqrtPiVec p L j : ℂ) * x₁ (j, n)) -
        (∑ j : Fin L, (sqrtPiVec p L j : ℂ) * Matrix.mulVec P₀ x₁ (j, n)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by simp [mul_sub]
    rw [hsub]
    have h2 : ∑ j : Fin L, (sqrtPiVec p L j : ℂ) * Matrix.mulVec P₀ x₁ (j, n) =
        ∑ j : Fin L, (sqrtPiVec p L j : ℂ) * x₁ (j, n) := by
      have hv : ∀ j : Fin L, (sqrtPiVec p L j : ℂ) * Matrix.mulVec P₀ x₁ (j, n) =
          ((sqrtPiVec p L j : ℂ) * (sqrtPiVec p L j : ℂ)) * (∑ k : Fin L, (sqrtPiVec p L k : ℂ) * x₁ (k, n)) := fun j => by
        rw [hP.1.1 x₁ j n]; ring
      simp_rw [hv, ← Finset.sum_mul]
      have hsumC : ∑ j : Fin L, (sqrtPiVec p L j : ℂ) * (sqrtPiVec p L j : ℂ) = 1 := by
        have hR : ∑ j : Fin L, sqrtPiVec p L j * sqrtPiVec p L j = 1 := by
          have hpt : ∀ j : Fin L, sqrtPiVec p L j * sqrtPiVec p L j = piFiber p L j := fun j => by
            rw [← sq]; exact Real.sq_sqrt (le_of_lt (piFiber_pos_b24 (by omega) (by omega) j))
          simp_rw [hpt]; exact piFiber_sum_eq_one_b24 (by omega) (by omega)
        exact_mod_cast hR
      rw [hsumC, one_mul]
    rw [h2, sub_self]
  have hz1_con := hP.2.2.2.1 z₁ hz1_pg
  have hx2_perp : x₂ - Matrix.mulVec P₀ x₂ =
      Matrix.mulVec S₁ z₁ + (Matrix.mulVec S₁ (Matrix.mulVec P₀ x₁) -
        Matrix.mulVec P₀ (Matrix.mulVec S₁ (Matrix.mulVec P₀ x₁))) := by
    have hx1_split : x₁ = z₁ + Matrix.mulVec P₀ x₁ := by dsimp only [z₁]; abel
    have hx2_eq : x₂ = Matrix.mulVec S₁ z₁ + Matrix.mulVec S₁ (Matrix.mulVec P₀ x₁) := by
      dsimp only [x₂]; conv_lhs => rw [hx1_split]; rw [Matrix.mulVec_add]
    rw [hx2_eq, Matrix.mulVec_add, hz1_con.1, zero_add]; abel
  let tW : ℝ := (1 - geomWeight p 1) / (2 * geomWeight p 1)
  have htW_pos : 0 < tW := div_pos h1q_pos (by positivity)
  have hYoung : l2NormSq (x₂ - Matrix.mulVec P₀ x₂) ≤
      (1 + tW) * l2NormSq (Matrix.mulVec S₁ z₁) +
      (1 + 1 / tW) * l2NormSq (Matrix.mulVec S₁ (Matrix.mulVec P₀ x₁) -
        Matrix.mulVec P₀ (Matrix.mulVec S₁ (Matrix.mulVec P₀ x₁))) := by
    rw [hx2_perp]; unfold l2NormSq; simp only [Pi.add_apply]
    calc
      ∑ a : Fin L × ZMod M, _ ≤ ∑ a : Fin L × ZMod M, ((1 + tW) * ‖Matrix.mulVec S₁ z₁ a‖ ^ 2 +
          (1 + 1 / tW) * ‖(Matrix.mulVec S₁ (Matrix.mulVec P₀ x₁) -
            Matrix.mulVec P₀ (Matrix.mulVec S₁ (Matrix.mulVec P₀ x₁))) a‖ ^ 2) :=
        Finset.sum_le_sum fun a _ => norm_add_sq_le_weighted_b24 _ _ htW_pos
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have htW1 : (1 + tW) * geomWeight p 1 = (1 + geomWeight p 1) / 2 := by
    dsimp only [tW]; field_simp [ne_of_gt hq_pos]; ring
  have htW2 : 1 + 1 / tW = (1 + geomWeight p 1) / (1 - geomWeight p 1) := by
    dsimp only [tW]; field_simp [ne_of_gt hq_pos, ne_of_gt h1q_pos]; ring
  have hterm1 : (1 + tW) * l2NormSq (Matrix.mulVec S₁ z₁) ≤ ((1 + geomWeight p 1) / 2) * l2NormSq z₁ := by
    have := mul_le_mul_of_nonneg_left hz1_con.2 (by linarith : 0 ≤ 1 + tW)
    rwa [← mul_assoc, htW1] at this
  have hterm2 : (1 + 1 / tW) * l2NormSq (Matrix.mulVec S₁ (Matrix.mulVec P₀ x₁) -
        Matrix.mulVec P₀ (Matrix.mulVec S₁ (Matrix.mulVec P₀ x₁))) ≤
      ((1 + geomWeight p 1) / (1 - geomWeight p 1)) * (fiberPerpCouplingSq p L / arrowheadPsdConst p L) *
        (l2NormSq x₁ - l2NormSq x₂) := by
    rw [hP.2.2.2.2 x₁, htW2]
    have hW1_le : l2NormSq (Matrix.mulVec (rightUnitW p M c φ₁ - 1) (projG x₁)) ≤
        (l2NormSq x₁ - l2NormSq x₂) / arrowheadPsdConst p L := by
      rw [le_div_iff₀ hcop_pos]; linarith [hΔ1_W1]
    have hcoef_nn : 0 ≤ ((1 + geomWeight p 1) / (1 - geomWeight p 1)) * fiberPerpCouplingSq p L :=
      mul_nonneg (div_nonneg (by linarith [hq_pos]) (le_of_lt h1q_pos)) hbp2_nn
    have hmul := mul_le_mul_of_nonneg_left hW1_le hcoef_nn
    have hrew : ((1 + geomWeight p 1) / (1 - geomWeight p 1)) * fiberPerpCouplingSq p L *
          ((l2NormSq x₁ - l2NormSq x₂) / arrowheadPsdConst p L) =
        ((1 + geomWeight p 1) / (1 - geomWeight p 1)) * (fiberPerpCouplingSq p L / arrowheadPsdConst p L) *
          (l2NormSq x₁ - l2NormSq x₂) := by ring
    linarith
  have hPy1 := hP.1.2.2 x₁
  have hPy2 := hP.1.2.2 x₂
  have hg_con : l2NormSq (projG x₂) ≤ l2NormSq (projG x₁) := hP.2.2.1 x₁
  have hdrop_perp : l2NormSq z₁ - l2NormSq (x₂ - Matrix.mulVec P₀ x₂) ≤ l2NormSq x₁ - l2NormSq x₂ := by
    dsimp only [z₁]; linarith
  have hhalf : ((1 - geomWeight p 1) / 2) * l2NormSq z₁ ≤
      (1 + ((1 + geomWeight p 1) / (1 - geomWeight p 1)) * (fiberPerpCouplingSq p L / arrowheadPsdConst p L)) *
        (l2NormSq x₁ - l2NormSq x₂) := by
    linarith [hYoung, hterm1, hterm2, hdrop_perp]
  have hmul := mul_le_mul_of_nonneg_left hhalf (le_of_lt (div_pos (by norm_num : (0 : ℝ) < 2) h1q_pos))
  have hcan : (2 / (1 - geomWeight p 1)) * (((1 - geomWeight p 1) / 2) * l2NormSq z₁) = l2NormSq z₁ := by
    field_simp [ne_of_gt h1q_pos]
  linarith

/-- **§2 (`[KW3A]`): UNIVERSAL ZERO-LOCK `k = 3` ALL-PRIME `L²(π_p)` POINCARÉ THEOREM (`ZERO` LOCK A,
`ZERO` LOCK B, EVEN `c = 0` & DOUBLE A+B!)**

For EVERY `p ≥ 2`, `L ≥ 2`, `M ≥ 1` with `gcd(M, 2 p) = 1`, **EVERY `c : ℤ` (INCLUDING `c = 0` AND ALL
LOCK B DIVISORS!)**, and **EVERY `φ₀, φ₁, φ₂ : ℂ` with `‖φ₀‖ = 1, ‖φ₁‖ = 1, ‖φ₂‖ = 1`**:
with `q := geomWeight p 1`, `c_op := arrowheadPsdConst p L`, `bp2 := fiberPerpCouplingSq p L`,
`s₃ := (1 / 5) * ‖(φ₁ * star φ₀) ^ 2 - (φ₂ * star φ₁)‖ ^ 2`,
`K_v₀ := (4 + 16 / ((p : ℝ) + 1) ^ 2) / (c_op * s₃)` (strictly sharper than `[KW3A]`'s `6 + 8 / (p + 1)²`!),
and `K_⊥ := (2 / (1 - q)) * (1 + ((1 + q) / (1 - q)) * (bp2 / c_op))`:
1. Exact zero-DFT triple-commutator scalar identity `A² Bᴴ = ((φ₀ * star φ₁)² * (star φ₁ * φ₂)) • I_M`;
2. Exact fiber-stationary block-triangularity (`P₀ S(φ) P_⊥ = 0`), strict `q`-contraction on `Im(P_⊥)`,
   and exact off-diagonal coupling `b_p²`;
3. **Universal Zero-Lock `k = 3` `L²(π_p)` Poincaré Theorem**: whenever `(φ₁ * star φ₀) ^ 2 ≠ φ₂ * star φ₁`,
   `0 < s₃`, `0 < K_v₀`, `0 < K_⊥`, `1 - 1 / (1 + K_v₀ + K_⊥) < 1`, AND for EVERY `f : Fin L × ZMod M → ℂ`:
   $$\big\|Q_{p, L, M, c}(\varphi_2)\,Q_{p, L, M, c}(\varphi_1)\,Q_{p, L, M, c}(\varphi_0)\, f\big\|_{L^2(\pi_p)}^2
     \;\le\; \left(1 - \frac{1}{1 + K_{v_0} + K_\perp}\right)\|f\|_{L^2(\pi_p)}^2;$$
4. **Universal Arithmetic Floquet Progression Corollary**: if `φ₁ = φ₀ * ω` and `φ₂ = φ₁ * ω` with
   `‖ω‖ = 1, ω ≠ 1`, then `s₃ = (1 / 5) * ‖ω - 1‖ ^ 2 > 0` and `(φ₁ * star φ₀) ^ 2 ≠ φ₂ * star φ₁`, giving
   strict `k = 3` contraction across 100% of Lock A, Pure Lock B (`c = 0`), and Double A+B progressions! -/
theorem universal_all_prime_zero_lock_three_step_l2pi_poincare
    (p L M : ℕ) [NeZero L] [NeZero M] (hp : 2 ≤ p) (hL : 2 ≤ L)
    (hcop : Nat.Coprime M (2 * p)) (c : ℤ)
    (φ₀ φ₁ φ₂ : ℂ) (hφ₀ : ‖φ₀‖ = 1) (hφ₁ : ‖φ₁‖ = 1) (hφ₂ : ‖φ₂‖ = 1) :
    let q := geomWeight p 1
    let cop := arrowheadPsdConst p L
    let bp2 := fiberPerpCouplingSq p L
    let s₃ : ℝ := (1 / 5) * ‖(φ₁ * star φ₀) ^ 2 - (φ₂ * star φ₁)‖ ^ 2
    let Kv0 : ℝ := (4 + 16 / ((p : ℝ) + 1) ^ 2) / (cop * s₃)
    let Kperp : ℝ := (2 / (1 - q)) * (1 + ((1 + q) / (1 - q)) * (bp2 / cop))
    -- (1) Exact zero-DFT triple-commutator scalar identity
    (let A := leftUnitV p M c φ₀ * (rightUnitW p M c φ₁).conjTranspose
     let W₂c := (doublingPermMat M).conjTranspose * rightUnitW p M c φ₂ * doublingPermMat M
     let B := rightUnitW p M c φ₁ * W₂c.conjTranspose
     A * A * B.conjTranspose = ((φ₀ * star φ₁) ^ 2 * (star φ₁ * φ₂)) • (1 : Matrix (ZMod M) (ZMod M) ℂ)) ∧
    -- (2) Exact fiber-stationary block-triangularity & strict q-contraction on Im(P_⊥)
    (∀ z : Fin L × ZMod M → ℂ, Matrix.mulVec (fiberStatProj p L M) z = 0 →
      Matrix.mulVec (fiberStatProj p L M) (Matrix.mulVec (symmMarkovSMat p L M c φ₁) z) = 0 ∧
      l2NormSq (Matrix.mulVec (symmMarkovSMat p L M c φ₁) z) ≤ q * l2NormSq z) ∧
    -- (3) Universal Zero-Lock k = 3 L²(π_p) Poincaré Theorem (ZERO Lock A, ZERO Lock B, EVEN c = 0!)
    ((φ₁ * star φ₀) ^ 2 ≠ φ₂ * star φ₁ →
      0 < s₃ ∧ 0 < Kv0 ∧ 0 < Kperp ∧ 1 - 1 / (1 + Kv0 + Kperp) < 1 ∧
      ∀ f : Fin L × ZMod M → ℂ,
        l2PiNormSq p L M (Matrix.mulVec (markovOpQMat p L M c φ₂ *
            markovOpQMat p L M c φ₁ * markovOpQMat p L M c φ₀) f) ≤
          (1 - 1 / (1 + Kv0 + Kperp)) * l2PiNormSq p L M f) ∧
    -- (4) Universal arithmetic Floquet progression corollary (φ₁ = φ₀ * ω, φ₂ = φ₁ * ω, ω ≠ 1)
    (∀ ω : ℂ, ‖ω‖ = 1 → ω ≠ 1 → φ₁ = φ₀ * ω → φ₂ = φ₁ * ω →
      s₃ = (1 / 5) * ‖ω - 1‖ ^ 2 ∧ (φ₁ * star φ₀) ^ 2 ≠ φ₂ * star φ₁) := by
  dsimp only
  have hP := fiberStatProj_structure_b24 hp hL hcop c hφ₁
  dsimp only at hP
  have htri := triple_commutator_scalar_b24 hcop c φ₀ φ₁ φ₂
  dsimp only at htri
  have hgw_pos : ∀ t : ℕ, 0 < geomWeight p t := fun t => geomWeight_pos_b24 (by omega) t
  have hcop_pos : 0 < arrowheadPsdConst p L := by
    unfold arrowheadPsdConst; exact div_pos (hgw_pos L) (by positivity)
  have hq_pos : 0 < geomWeight p 1 := hgw_pos 1
  have h1q_pos : 0 < 1 - geomWeight p 1 := sub_pos.2 (geomWeight_lt_one_b24 (by omega) (le_refl 1))
  have hbp2_nn : 0 ≤ fiberPerpCouplingSq p L := by
    unfold fiberPerpCouplingSq
    have : 0 < 1 - geomWeight p (L - 1) := sub_pos.2 (geomWeight_lt_one_b24 (by omega) (by omega))
    positivity
  have hKperp_pos : 0 < (2 / (1 - geomWeight p 1)) *
      (1 + ((1 + geomWeight p 1) / (1 - geomWeight p 1)) * (fiberPerpCouplingSq p L / arrowheadPsdConst p L)) := by
    have : 0 ≤ ((1 + geomWeight p 1) / (1 - geomWeight p 1)) * (fiberPerpCouplingSq p L / arrowheadPsdConst p L) :=
      mul_nonneg (div_nonneg (by linarith [hq_pos]) (le_of_lt h1q_pos)) (div_nonneg hbp2_nn (le_of_lt hcop_pos))
    exact mul_pos (div_pos (by norm_num) h1q_pos) (by linarith)
  refine ⟨htri, ?_, ?_, ?_⟩
  · intro z hz0
    have hpg0 : (fun n => ∑ j : Fin L, (sqrtPiVec p L j : ℂ) * z (j, n)) = 0 := by
      ext n
      have h0 := congrFun hz0 (⟨0, NeZero.pos L⟩, n)
      rw [hP.1.1 z ⟨0, NeZero.pos L⟩ n, Pi.zero_apply] at h0
      have hsv_ne : (sqrtPiVec p L ⟨0, NeZero.pos L⟩ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (ne_of_gt (Real.sqrt_pos.2 (piFiber_pos_b24 (by omega) (by omega) _)))
      exact (mul_eq_zero.1 h0).resolve_left hsv_ne
    exact hP.2.2.2.1 z hpg0
  · intro hne_phase
    have hs3_pos : 0 < (1 / 5) * ‖(φ₁ * star φ₀) ^ 2 - (φ₂ * star φ₁)‖ ^ 2 :=
      mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne_phase)))
    have hKv0_pos : 0 < (4 + 16 / ((p : ℝ) + 1) ^ 2) /
        (arrowheadPsdConst p L * ((1 / 5) * ‖(φ₁ * star φ₀) ^ 2 - (φ₂ * star φ₁)‖ ^ 2)) :=
      div_pos (by positivity) (mul_pos hcop_pos hs3_pos)
    have hrate_lt1 : 1 - 1 / (1 + (4 + 16 / ((p : ℝ) + 1) ^ 2) /
        (arrowheadPsdConst p L * ((1 / 5) * ‖(φ₁ * star φ₀) ^ 2 - (φ₂ * star φ₁)‖ ^ 2)) +
        (2 / (1 - geomWeight p 1)) *
          (1 + ((1 + geomWeight p 1) / (1 - geomWeight p 1)) * (fiberPerpCouplingSq p L / arrowheadPsdConst p L))) < 1 := by
      have : 0 < 1 / (1 + (4 + 16 / ((p : ℝ) + 1) ^ 2) /
          (arrowheadPsdConst p L * ((1 / 5) * ‖(φ₁ * star φ₀) ^ 2 - (φ₂ * star φ₁)‖ ^ 2)) +
          (2 / (1 - geomWeight p 1)) *
            (1 + ((1 + geomWeight p 1) / (1 - geomWeight p 1)) * (fiberPerpCouplingSq p L / arrowheadPsdConst p L))) :=
        div_pos (by norm_num) (by linarith)
      linarith
    refine ⟨hs3_pos, hKv0_pos, hKperp_pos, hrate_lt1, fun f => ?_⟩
    let S₀ := symmMarkovSMat p L M c φ₀
    let S₁ := symmMarkovSMat p L M c φ₁
    let S₂ := symmMarkovSMat p L M c φ₂
    let x₀ : Fin L × ZMod M → ℂ := fun a => (sqrtPiVec p L a.1 : ℂ) * f a
    let x₁ := Matrix.mulVec S₀ x₀
    let x₂ := Matrix.mulVec S₁ x₁
    let x₃ := Matrix.mulVec S₂ x₂
    have hx0_eq : l2NormSq x₀ = l2PiNormSq p L M f :=
      l2NormSq_sqrtPi_eq_l2PiNormSq_b24 (by omega) (by omega) f
    have hx3_eq : l2NormSq x₃ = l2PiNormSq p L M (Matrix.mulVec (markovOpQMat p L M c φ₂ *
        markovOpQMat p L M c φ₁ * markovOpQMat p L M c φ₀) f) := by
      have hQ3 : x₃ = fun a => (sqrtPiVec p L a.1 : ℂ) * Matrix.mulVec (markovOpQMat p L M c φ₂ *
          markovOpQMat p L M c φ₁ * markovOpQMat p L M c φ₀) f a := by
        dsimp only [x₃, x₂, x₁, x₀, S₀, S₁, S₂]
        rw [symmMarkovSMat_mulVec_sqrtPi_b24 (by omega) (by omega) c φ₀ f,
          symmMarkovSMat_mulVec_sqrtPi_b24 (by omega) (by omega) c φ₁ _,
          symmMarkovSMat_mulVec_sqrtPi_b24 (by omega) (by omega) c φ₂ _]
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hQ3, l2NormSq_sqrtPi_eq_l2PiNormSq_b24 (by omega) (by omega)]
    rw [← hx0_eq, ← hx3_eq]
    have hcon0 : l2NormSq x₁ ≤ l2NormSq x₀ := symmMarkovSMat_contraction_b24 hp hL hcop c hφ₀ x₀
    have hcon1 : l2NormSq x₂ ≤ l2NormSq x₁ := symmMarkovSMat_contraction_b24 hp hL hcop c hφ₁ x₁
    have hcon2 : l2NormSq x₃ ≤ l2NormSq x₂ := symmMarkovSMat_contraction_b24 hp hL hcop c hφ₂ x₂
    let projG : (Fin L × ZMod M → ℂ) → (ZMod M → ℂ) := fun x n =>
      ∑ j : Fin L, (sqrtPiVec p L j : ℂ) * x (j, n)
    have hprojG_U_le : ∀ (U : Matrix (ZMod M) (ZMod M) ℂ) (x : Fin L × ZMod M → ℂ),
        l2NormSq (Matrix.mulVec U (projG x)) ≤ ∑ j : Fin L, l2NormSq (Matrix.mulVec U (fun n => x (j, n))) := by
      intro U x
      have hcomm : ∀ n : ZMod M, Matrix.mulVec U (projG x) n =
          ∑ j : Fin L, (sqrtPiVec p L j : ℂ) * Matrix.mulVec U (fun m => x (j, m)) n := fun n => by
        dsimp only [projG]; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => by ring
      unfold l2NormSq
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun n _ => ?_
      rw [hcomm n]
      exact norm_sum_sqrt_weight_sq_le_b24 (piFiber p L)
        (fun j => le_of_lt (piFiber_pos_b24 (by omega) (by omega) j))
        (piFiber_sum_eq_one_b24 (by omega) (by omega))
        (fun j => Matrix.mulVec U (fun m => x (j, m)) n)
    have hΔ0_V0 : arrowheadPsdConst p L * l2NormSq (Matrix.mulVec (leftUnitV p M c φ₀ - 1) (projG x₁)) ≤
        l2NormSq x₀ - l2NormSq x₁ := by
      have hstep1 : l2NormSq x₁ - l2NormSq (Matrix.mulVec S₀.conjTranspose x₁) ≤ l2NormSq x₀ - l2NormSq x₁ := by
        have hcs := l2NormSq_mulVec_sq_le_adj_b24 S₀ x₀
        have hnx0 := l2NormSq_nonneg_b24 x₀
        have hnx1 := l2NormSq_nonneg_b24 x₁
        have hns := l2NormSq_nonneg_b24 (Matrix.mulVec S₀.conjTranspose x₁)
        by_cases hx00 : l2NormSq x₀ = 0
        · have hx10 : l2NormSq x₁ = 0 := le_antisymm (by linarith) hnx1; linarith
        · have hx0_pos : 0 < l2NormSq x₀ := lt_of_le_of_ne hnx0 (Ne.symm hx00)
          have hdiff : (l2NormSq x₀ - l2NormSq x₁) * l2NormSq x₀ -
              (l2NormSq x₁ - l2NormSq (Matrix.mulVec S₀.conjTranspose x₁)) * l2NormSq x₀ =
              (l2NormSq x₀ - l2NormSq x₁) ^ 2 +
              (l2NormSq x₀ * l2NormSq (Matrix.mulVec S₀.conjTranspose x₁) - (l2NormSq x₁) ^ 2) := by ring
          have hsq_nn : 0 ≤ (l2NormSq x₀ - l2NormSq x₁) ^ 2 := sq_nonneg _
          nlinarith
      have hpsd := left_arrowhead_psd_b24 hp hL hcop c hφ₀ x₁
      have hle := mul_le_mul_of_nonneg_left (hprojG_U_le (leftUnitV p M c φ₀ - 1) x₁) (le_of_lt hcop_pos)
      linarith
    have hΔ1_W1 : arrowheadPsdConst p L * l2NormSq (Matrix.mulVec (rightUnitW p M c φ₁ - 1) (projG x₁)) ≤
        l2NormSq x₁ - l2NormSq x₂ := by
      have hpsd := right_arrowhead_psd_b24 hp hL hcop c hφ₁ x₁
      have hle := mul_le_mul_of_nonneg_left (hprojG_U_le (rightUnitW p M c φ₁ - 1) x₁) (le_of_lt hcop_pos)
      linarith
    have hΔ2_W2 : arrowheadPsdConst p L * l2NormSq (Matrix.mulVec (rightUnitW p M c φ₂ - 1) (projG x₂)) ≤
        l2NormSq x₂ - l2NormSq x₃ := by
      have hpsd := right_arrowhead_psd_b24 hp hL hcop c hφ₂ x₂
      have hle := mul_le_mul_of_nonneg_left (hprojG_U_le (rightUnitW p M c φ₂ - 1) x₂) (le_of_lt hcop_pos)
      linarith
    have hv0_comb := three_step_v0_bound_b24 hp hL hcop c hφ₀ hφ₁ hφ₂ (projG x₁) (projG x₂) (hP.2.1 x₁)
    have hsum_Δ :
        l2NormSq (Matrix.mulVec (leftUnitV p M c φ₀ - 1) (projG x₁)) +
        l2NormSq (Matrix.mulVec (rightUnitW p M c φ₁ - 1) (projG x₁)) +
        l2NormSq (Matrix.mulVec (rightUnitW p M c φ₂ - 1) (projG x₂)) ≤
        (l2NormSq x₀ - l2NormSq x₃) / arrowheadPsdConst p L := by
      rw [le_div_iff₀ hcop_pos]
      linarith [hΔ0_V0, hΔ1_W1, hΔ2_W2]
    have hbound_g1 : l2NormSq (projG x₁) ≤
        ((4 + 16 / ((p : ℝ) + 1) ^ 2) /
          (arrowheadPsdConst p L * ((1 / 5) * ‖(φ₁ * star φ₀) ^ 2 - (φ₂ * star φ₁)‖ ^ 2))) *
        (l2NormSq x₀ - l2NormSq x₃) := by
      have hmul1 := mul_le_mul_of_nonneg_left hsum_Δ (by positivity : 0 ≤ 4 + 16 / ((p : ℝ) + 1) ^ 2)
      have hmul2 := mul_le_mul_of_nonneg_left (le_trans hv0_comb hmul1) (le_of_lt (one_div_pos.2 hs3_pos))
      have hL : (1 / ((1 / 5) * ‖(φ₁ * star φ₀) ^ 2 - (φ₂ * star φ₁)‖ ^ 2)) *
            (((1 / 5) * ‖(φ₁ * star φ₀) ^ 2 - (φ₂ * star φ₁)‖ ^ 2) * l2NormSq (projG x₁)) =
          l2NormSq (projG x₁) := by
        rw [← mul_assoc, one_div_mul_cancel (ne_of_gt hs3_pos), one_mul]
      have hR : (1 / ((1 / 5) * ‖(φ₁ * star φ₀) ^ 2 - (φ₂ * star φ₁)‖ ^ 2)) *
            ((4 + 16 / ((p : ℝ) + 1) ^ 2) * ((l2NormSq x₀ - l2NormSq x₃) / arrowheadPsdConst p L)) =
          ((4 + 16 / ((p : ℝ) + 1) ^ 2) /
            (arrowheadPsdConst p L * ((1 / 5) * ‖(φ₁ * star φ₀) ^ 2 - (φ₂ * star φ₁)‖ ^ 2))) *
          (l2NormSq x₀ - l2NormSq x₃) := by ring
      linarith
    have hbound_perp_step := three_step_perp_bound_b24 hp hL hcop c hφ₁ x₁ hΔ1_W1
    have hΔ1_le_D : l2NormSq x₁ - l2NormSq x₂ ≤ l2NormSq x₀ - l2NormSq x₃ := by linarith
    have hbound_perp := le_trans hbound_perp_step (mul_le_mul_of_nonneg_left hΔ1_le_D (le_of_lt hKperp_pos))
    have hPy1 := hP.1.2.2 x₁
    let Ktot : ℝ := (4 + 16 / ((p : ℝ) + 1) ^ 2) /
        (arrowheadPsdConst p L * ((1 / 5) * ‖(φ₁ * star φ₀) ^ 2 - (φ₂ * star φ₁)‖ ^ 2)) +
        (2 / (1 - geomWeight p 1)) *
          (1 + ((1 + geomWeight p 1) / (1 - geomWeight p 1)) * (fiberPerpCouplingSq p L / arrowheadPsdConst p L))
    have hKtot_pos : 0 < Ktot := add_pos hKv0_pos hKperp_pos
    have hmain : l2NormSq x₃ ≤ Ktot * (l2NormSq x₀ - l2NormSq x₃) := by
      have : Ktot * (l2NormSq x₀ - l2NormSq x₃) =
          ((4 + 16 / ((p : ℝ) + 1) ^ 2) /
            (arrowheadPsdConst p L * ((1 / 5) * ‖(φ₁ * star φ₀) ^ 2 - (φ₂ * star φ₁)‖ ^ 2))) *
            (l2NormSq x₀ - l2NormSq x₃) +
          ((2 / (1 - geomWeight p 1)) *
            (1 + ((1 + geomWeight p 1) / (1 - geomWeight p 1)) * (fiberPerpCouplingSq p L / arrowheadPsdConst p L))) *
            (l2NormSq x₀ - l2NormSq x₃) := by dsimp only [Ktot]; ring
      linarith [hPy1, hbound_g1, hbound_perp]
    have h1K_pos : 0 < 1 + Ktot := by linarith
    have hrate_eq : 1 - 1 / (1 + Ktot) = Ktot / (1 + Ktot) := by field_simp [ne_of_gt h1K_pos]; ring
    have hassoc : 1 + (4 + 16 / ((p : ℝ) + 1) ^ 2) /
          (arrowheadPsdConst p L * ((1 / 5) * ‖(φ₁ * star φ₀) ^ 2 - (φ₂ * star φ₁)‖ ^ 2)) +
        (2 / (1 - geomWeight p 1)) *
          (1 + ((1 + geomWeight p 1) / (1 - geomWeight p 1)) * (fiberPerpCouplingSq p L / arrowheadPsdConst p L)) =
        1 + Ktot := by dsimp only [Ktot]; ring
    rw [hassoc, hrate_eq, div_mul_eq_mul_div, le_div_iff₀ h1K_pos]
    linarith
  · intro ω hω hωne h1 h2
    have hφ0_m : φ₀ * star φ₀ = 1 := by rw [Complex.star_def, Complex.mul_conj', hφ₀]; norm_num
    have hφ1_m : φ₁ * star φ₁ = 1 := by rw [Complex.star_def, Complex.mul_conj', hφ₁]; norm_num
    have hr1 : φ₁ * star φ₀ = ω := by rw [h1]; linear_combination ω * hφ0_m
    have hr2 : φ₂ * star φ₁ = ω := by rw [h2]; linear_combination ω * hφ1_m
    rw [hr1, hr2]
    refine ⟨?_, ?_⟩
    · have hfact : ω ^ 2 - ω = ω * (ω - 1) := by ring
      rw [hfact, norm_mul, hω, one_mul]
    · intro heq
      have h0 : ω * (ω - 1) = 0 := by linear_combination heq
      have hω0 : ω ≠ 0 := fun h' => by rw [h', norm_zero] at hω; norm_num at hω
      exact hωne (sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hω0))

/-! ## §3. Universal All-`p ≡ 1 (mod M)`, All-`L`, All-`k` Sharp Geometric-Doubling Lock A Converse (`[KV3]` + `[KW3A]`) -/

/-- **§3 (`[KV3]` + `[KW3A]`): Universal Sharp Geometric-Doubling Lock A Converse Across ALL
`p ≡ 1 (mod M)`, ALL `L ≥ 1`, and ALL `k ≥ 1`.**

For EVERY `p ≥ 2`, `L ≥ 1`, `M ≥ 2` with `Nat.Coprime M (2 * p)` and `(p : ZMod M) = 1`, and EVERY `r : ℕ`:
with `ω_M := Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))`, `f_r := lockAFourierMode L M r`, and
geometric-doubling phases `φ_t := ω_M ^ (2 ^ t * r)`:
1. `l2PiNormSq p L M f_r = M > 0` (`f_r` is nonzero) and `‖φ_t‖ = 1`;
2. **Exact `1`-Step Shift Identity**: `Q_{p, L, M, 1}(φ_t) *ᵥ f_{2^t r} = f_{2^{t+1} r}` for ALL `t : ℕ`;
3. **Sharp `k = 2` Lock A Converse**: `Q(φ₁) Q(φ₀) f_r = f_{4 r}` (`‖Q(φ₁) Q(φ₀) f_r‖²_{L²(π_p)} = ‖f_r‖²_{L²(π_p)}`);
4. **Sharp `k = 3` Geometric-Doubling Converse**: `Q(φ₂) Q(φ₁) Q(φ₀) f_r = f_{8 r}` with
   `(φ₁ * star φ₀)² = φ₂ * star φ₁` AND `‖Q(φ₂) Q(φ₁) Q(φ₀) f_r‖²_{L²(π_p)} = ‖f_r‖²_{L²(π_p)}` —
   proving `(φ₁ * star φ₀)² ≠ φ₂ * star φ₁` in §2 is SHARP across ALL `p ≡ 1 (mod M)` (including `(7, 3)`,
   `(11, 5)`, and `(13, 3)`)! -/
theorem universal_lockA_geometric_doubling_sharp_converse
    (p L M : ℕ) [NeZero L] [NeZero M] (hp : 2 ≤ p) (hL : 1 ≤ L) (hM : 2 ≤ M)
    (hcop : Nat.Coprime M (2 * p)) (hp1 : (p : ZMod M) = 1) (r : ℕ) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))
    let φ : ℕ → ℂ := fun t => ω ^ (2 ^ t * r)
    -- (1) Nonzero exact L²(π_p) norm = M and unit-circle phases
    (l2PiNormSq p L M (lockAFourierMode L M r) = (M : ℝ) ∧ ∀ t : ℕ, ‖φ t‖ = 1) ∧
    -- (2) Exact 1-step shift identity Q(φ_t) f_{2^t r} = f_{2^{t+1} r} for ALL t : ℕ
    (∀ t : ℕ, Matrix.mulVec (markovOpQMat p L M 1 (φ t)) (lockAFourierMode L M (2 ^ t * r)) =
      lockAFourierMode L M (2 ^ (t + 1) * r)) ∧
    -- (3) Exact k = 2 Lock A norm preservation ‖Q(φ₁) Q(φ₀) f_r‖² = ‖f_r‖² = M
    (Matrix.mulVec (markovOpQMat p L M 1 (φ 1) * markovOpQMat p L M 1 (φ 0)) (lockAFourierMode L M r) =
      lockAFourierMode L M (4 * r) ∧
     l2PiNormSq p L M (Matrix.mulVec (markovOpQMat p L M 1 (φ 1) * markovOpQMat p L M 1 (φ 0))
       (lockAFourierMode L M r)) = l2PiNormSq p L M (lockAFourierMode L M r)) ∧
    -- (4) Exact k = 3 Geometric-Doubling sharpness ((φ₁ * star φ₀)² = φ₂ * star φ₁ & norm = 1!)
    ((φ 1 * star (φ 0)) ^ 2 = φ 2 * star (φ 1) ∧
     Matrix.mulVec (markovOpQMat p L M 1 (φ 2) * markovOpQMat p L M 1 (φ 1) * markovOpQMat p L M 1 (φ 0))
       (lockAFourierMode L M r) = lockAFourierMode L M (8 * r) ∧
     l2PiNormSq p L M (Matrix.mulVec (markovOpQMat p L M 1 (φ 2) *
       markovOpQMat p L M 1 (φ 1) * markovOpQMat p L M 1 (φ 0)) (lockAFourierMode L M r)) =
       l2PiNormSq p L M (lockAFourierMode L M r)) := by
  dsimp only
  have _ := hcop
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))
  have hω_norm : ‖ω‖ = 1 := by
    dsimp only [ω]
    have hrew : 2 * Real.pi * Complex.I / (M : ℂ) = ((2 * Real.pi / (M : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hrew, Complex.norm_exp_ofReal_mul_I]
  have hωM : ω ^ M = 1 := by
    dsimp only [ω]; rw [← Complex.exp_nat_mul]
    have h1 : (M : ℂ) * (2 * Real.pi * Complex.I / (M : ℂ)) = 2 * Real.pi * Complex.I := by field_simp [hMne]
    rw [h1, Complex.exp_two_pi_mul_I]
  have hω_pow_mod : ∀ a b : ℕ, (a : ZMod M) = (b : ZMod M) → ω ^ a = ω ^ b := by
    intro a b hab
    have hmod : a % M = b % M := (ZMod.natCast_eq_natCast_iff' a b M).1 hab
    have ha : ω ^ a = ω ^ (a % M) := by
      conv_lhs => rw [← Nat.div_add_mod a M, pow_add, pow_mul, hωM, one_pow, one_mul]
    have hb : ω ^ b = ω ^ (b % M) := by
      conv_lhs => rw [← Nat.div_add_mod b M, pow_add, pow_mul, hωM, one_pow, one_mul]
    rw [ha, hb, hmod]
  have hnorm_mode : ∀ s : ℕ, l2PiNormSq p L M (lockAFourierMode L M s) = (M : ℝ) := fun s => by
    unfold l2PiNormSq lockAFourierMode
    rw [Fintype.sum_prod_type]
    dsimp only
    have hpt : ∀ (j : Fin L) (n : ZMod M),
        piFiber p L j * ‖Complex.exp (2 * Real.pi * Complex.I / (M : ℂ)) ^ (s * n.val)‖ ^ 2 =
          piFiber p L j := fun j n => by
      change piFiber p L j * ‖ω ^ (s * n.val)‖ ^ 2 = piFiber p L j
      rw [norm_pow, hω_norm, one_pow, one_pow, mul_one]
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum]
    rw [piFiber_sum_eq_one_b24 (by omega) hL, mul_one]
  have hpinv1 : (p : ZMod M)⁻¹ = 1 := by rw [hp1]; simp
  -- Exact 1-step shift identity!
  have h1step : ∀ s : ℕ, Matrix.mulVec (markovOpQMat p L M 1 (ω ^ s)) (lockAFourierMode L M s) =
      lockAFourierMode L M (2 * s) := by
    intro s; ext ⟨j, n⟩
    have hU2_act : ∀ m : ZMod M, doublingPermMat M n m * lockAFourierMode L M s (⟨0, NeZero.pos L⟩, m) =
        if m = 2 * n then ω ^ (2 * s * n.val) else 0 := fun m => by
      unfold doublingPermMat lockAFourierMode
      by_cases hm : m = 2 * n
      · subst hm; simp only [↓reduceIte, one_mul]
        refine hω_pow_mod _ _ ?_
        push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
      · simp [hm]
    have hUo_act : ∀ m : ZMod M, ω ^ s * (oddBranchPermMat p M 1 n m * lockAFourierMode L M s (⟨0, NeZero.pos L⟩, m)) =
        if m = 2 * n - 1 then ω ^ (2 * s * n.val) else 0 := fun m => by
      unfold oddBranchPermMat lockAFourierMode
      rw [hpinv1, one_mul, Int.cast_one]
      by_cases hm : m = 2 * n - 1
      · subst hm; simp only [↓reduceIte, one_mul]
        change ω ^ s * ω ^ (s * (2 * n - 1).val) = ω ^ (2 * s * n.val)
        rw [← pow_add]
        refine hω_pow_mod _ _ ?_
        push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
      · simp [hm]
    have hmode_indep : ∀ (k : Fin L) (m : ZMod M),
        lockAFourierMode L M s (k, m) = lockAFourierMode L M s (⟨0, NeZero.pos L⟩, m) := fun _ _ => rfl
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp_rw [hmode_indep]
    by_cases hj : j.val = 0
    · have hterm : ∀ (k : Fin L) (m : ZMod M),
          markovOpQMat p L M 1 (ω ^ s) (j, n) (k, m) * lockAFourierMode L M s (⟨0, NeZero.pos L⟩, m) =
            (if k.val = L - 1 then (geomWeight p L : ℂ) * (if m = 2 * n then ω ^ (2 * s * n.val) else 0) else 0) +
            ((1 / ((p : ℂ) + 1)) * (geomWeight p k.val : ℂ)) * (if m = 2 * n - 1 then ω ^ (2 * s * n.val) else 0) := fun k m => by
        unfold markovOpQMat; simp only [hj, ↓reduceIte, add_mul]
        congr 1
        · by_cases hk : k.val = L - 1
          · simp only [hk, ↓reduceIte, mul_assoc, hU2_act m]
          · simp [hk]
        · rw [← hUo_act m]; ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have h1 : ∑ k : Fin L, ∑ m : ZMod M,
            (if k.val = L - 1 then (geomWeight p L : ℂ) * (if m = 2 * n then ω ^ (2 * s * n.val) else 0) else 0) =
          (geomWeight p L : ℂ) * ω ^ (2 * s * n.val) := by
        rw [Finset.sum_eq_single (⟨L - 1, by omega⟩ : Fin L)]
        · simp only [↓reduceIte, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ]
        · intro k _ hk; have hkv : k.val ≠ L - 1 := fun h' => hk (Fin.ext h')
          refine Finset.sum_eq_zero fun m _ => by simp [hkv]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      have h2 : ∑ k : Fin L, ∑ m : ZMod M,
            ((1 / ((p : ℂ) + 1)) * (geomWeight p k.val : ℂ)) * (if m = 2 * n - 1 then ω ^ (2 * s * n.val) else 0) =
          (1 - (geomWeight p L : ℂ)) * ω ^ (2 * s * n.val) := by
        simp only [← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul]
        have hZ : ∑ k : Fin L, (geomWeight p k.val : ℂ) = (((p : ℝ) + 1) * (1 - geomWeight p L) : ℝ) := by
          have := geomNormZ_eq_b24 p L; unfold geomNormZ at this; exact_mod_cast this
        have hp1C : ((p : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (p : ℝ) + 1).ne'
        rw [hZ]; push_cast; field_simp [hp1C]
      rw [h1, h2]; unfold lockAFourierMode; ring
    · let kPrev : Fin L := ⟨j.val - 1, by have := j.isLt; omega⟩
      rw [Finset.sum_eq_single kPrev]
      · have hterm : ∀ m : ZMod M,
            markovOpQMat p L M 1 (ω ^ s) (j, n) (kPrev, m) * lockAFourierMode L M s (⟨0, NeZero.pos L⟩, m) =
              if m = 2 * n then ω ^ (2 * s * n.val) else 0 := fun m => by
          unfold markovOpQMat; simp only [hj, ↓reduceIte, kPrev, hU2_act m]
        simp_rw [hterm]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl
      · intro k _ hk; have hkv : k.val ≠ j.val - 1 := fun h' => hk (Fin.ext h')
        refine Finset.sum_eq_zero fun m _ => by unfold markovOpQMat; simp [hj, hkv]
      · intro h'; exact absurd (Finset.mem_univ kPrev) h'
  have hstep_t : ∀ t : ℕ, Matrix.mulVec (markovOpQMat p L M 1 (ω ^ (2 ^ t * r)))
      (lockAFourierMode L M (2 ^ t * r)) = lockAFourierMode L M (2 ^ (t + 1) * r) := fun t => by
    have h1 := h1step (2 ^ t * r)
    have h2 : 2 * (2 ^ t * r) = 2 ^ (t + 1) * r := by ring
    rwa [h2] at h1
  have hk2_eq : Matrix.mulVec (markovOpQMat p L M 1 (ω ^ (2 ^ 1 * r)) * markovOpQMat p L M 1 (ω ^ (2 ^ 0 * r)))
      (lockAFourierMode L M r) = lockAFourierMode L M (4 * r) := by
    rw [← Matrix.mulVec_mulVec]
    have h0 : lockAFourierMode L M r = lockAFourierMode L M (2 ^ 0 * r) := by simp
    rw [h0, hstep_t 0, hstep_t 1]; norm_num
  have hk3_eq : Matrix.mulVec (markovOpQMat p L M 1 (ω ^ (2 ^ 2 * r)) *
        markovOpQMat p L M 1 (ω ^ (2 ^ 1 * r)) * markovOpQMat p L M 1 (ω ^ (2 ^ 0 * r)))
      (lockAFourierMode L M r) = lockAFourierMode L M (8 * r) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have h0 : lockAFourierMode L M r = lockAFourierMode L M (2 ^ 0 * r) := by simp
    rw [h0, hstep_t 0, hstep_t 1, hstep_t 2]; norm_num
  have hgeo_phase : (ω ^ (2 ^ 1 * r) * star (ω ^ (2 ^ 0 * r))) ^ 2 = ω ^ (2 ^ 2 * r) * star (ω ^ (2 ^ 1 * r)) := by
    have hω_mul : ω * star ω = 1 := by rw [Complex.star_def, Complex.mul_conj', hω_norm]; norm_num
    have hpow_mul : ∀ a : ℕ, ω ^ a * star (ω ^ a) = 1 := fun a => by
      rw [star_pow, ← mul_pow, hω_mul, one_pow]
    have hr1 : ω ^ (2 ^ 1 * r) * star (ω ^ (2 ^ 0 * r)) = ω ^ r := by
      have : ω ^ (2 ^ 1 * r) = ω ^ r * ω ^ r := by rw [← pow_add]; congr 1; ring
      have h0 : 2 ^ 0 * r = r := by ring
      rw [this, h0, mul_assoc, hpow_mul r, mul_one]
    have hr2 : ω ^ (2 ^ 2 * r) * star (ω ^ (2 ^ 1 * r)) = ω ^ (2 * r) := by
      have : ω ^ (2 ^ 2 * r) = ω ^ (2 * r) * ω ^ (2 * r) := by rw [← pow_add]; congr 1; ring
      have h1 : 2 ^ 1 * r = 2 * r := by ring
      rw [this, h1, mul_assoc, hpow_mul (2 * r), mul_one]
    rw [hr1, hr2, ← pow_mul]; congr 1; ring
  refine ⟨⟨hnorm_mode r, fun t => by rw [norm_pow, hω_norm, one_pow]⟩, hstep_t,
    ⟨hk2_eq, by rw [hk2_eq, hnorm_mode, hnorm_mode]⟩,
    ⟨hgeo_phase, hk3_eq, by rw [hk3_eq, hnorm_mode, hnorm_mode]⟩⟩


/-! ## §4. (`[KX3B]` + `[KY3C]`): Exact Deterministic `2^k`-Residue Joint Equidistribution Bridge -/

private theorem sum_range_two_mul_b24 (n : ℕ) (f : ℕ → ℂ) :
    ∑ t ∈ Finset.range (2 * n), f t =
      (∑ s ∈ Finset.range n, f (2 * s)) + ∑ s ∈ Finset.range n, f (2 * s + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, Finset.sum_range_succ]
      ring

private theorem sum_range_mul_mod_b24 {p N : ℕ} (hN : 0 < N) (hcop : Nat.Coprime p N)
    (g : ℕ → ℂ) (hg : ∀ a b : ℕ, a % N = b % N → g a = g b) :
    ∑ s ∈ Finset.range N, g (p * s) = ∑ u ∈ Finset.range N, g u := by
  have hinj : Set.InjOn (fun s => (p * s) % N) (Finset.range N) := by
    intro s1 hs1 s2 hs2 hmod
    have hs1lt : s1 < N := Finset.mem_range.1 hs1
    have hs2lt : s2 < N := Finset.mem_range.1 hs2
    have haux : ∀ a b : ℕ, a < N → b < N → a ≤ b → (p * a) % N = (p * b) % N → a = b := by
      intro a b ha hb hle hm
      have hdvd : N ∣ p * b - p * a :=
        (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left p hle)).1 hm
      rw [← Nat.mul_sub] at hdvd
      have hdvd2 : N ∣ b - a := hcop.symm.dvd_of_dvd_mul_left hdvd
      have hlt : b - a < N := by omega
      have hzero : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd2 hlt
      omega
    rcases le_total s1 s2 with hle | hle
    · exact haux s1 s2 hs1lt hs2lt hle hmod
    · exact (haux s2 s1 hs2lt hs1lt hle hmod.symm).symm
  have hsub : (Finset.range N).image (fun s => (p * s) % N) ⊆ Finset.range N := by
    intro u hu
    rcases Finset.mem_image.1 hu with ⟨s, _, rfl⟩
    exact Finset.mem_range.2 (Nat.mod_lt _ hN)
  have hcard : (Finset.range N).card ≤ ((Finset.range N).image (fun s => (p * s) % N)).card := by
    rw [Finset.card_image_of_injOn hinj]
  have himg : (Finset.range N).image (fun s => (p * s) % N) = Finset.range N :=
    Finset.eq_of_subset_of_card_le hsub hcard
  calc
    ∑ s ∈ Finset.range N, g (p * s) = ∑ s ∈ Finset.range N, g ((p * s) % N) :=
      Finset.sum_congr rfl fun s _ => hg (p * s) ((p * s) % N) (Nat.mod_mod _ _).symm
    _ = ∑ u ∈ (Finset.range N).image (fun s => (p * s) % N), g u := (Finset.sum_image hinj).symm
    _ = ∑ u ∈ Finset.range N, g u := by rw [himg]

private theorem accelStep_add_two_mul_b24 (p : ℕ) (c x d : ℤ) :
    (x + 2 * d) % 2 = x % 2 ∧
    (x % 2 = 0 → accelStep p c (x + 2 * d) = accelStep p c x + d) ∧
    (x % 2 ≠ 0 → accelStep p c (x + 2 * d) = accelStep p c x + (p : ℤ) * d) := by
  have hmod : (x + 2 * d) % 2 = x % 2 := by omega
  refine ⟨hmod, ?_, ?_⟩
  · intro hx
    unfold accelStep
    simp only [hmod, hx, ↓reduceIte]
    omega
  · intro hx
    unfold accelStep
    simp only [hmod, hx, ↓reduceIte]
    have hrew : (p : ℤ) * (x + 2 * d) + c = ((p : ℤ) * x + c) + 2 * ((p : ℤ) * d) := by ring
    rw [hrew, Int.add_mul_ediv_left _ _ (by norm_num : (2 : ℤ) ≠ 0)]

private theorem accelStep_zmod_b24 {p M : ℕ} [NeZero M] (hp : p % 2 = 1) (hM : M % 2 = 1)
    {c : ℤ} (hc : c % 2 = 1) (x : ℤ) :
    (x % 2 = 0 → ((accelStep p c x : ℤ) : ZMod M) = (2 : ZMod M)⁻¹ * (x : ZMod M)) ∧
    (x % 2 ≠ 0 → ((accelStep p c x : ℤ) : ZMod M) =
      (2 : ZMod M)⁻¹ * ((p : ZMod M) * (x : ZMod M) + (c : ZMod M))) := by
  have hcop2 : Nat.Coprime 2 M := by
    rw [Nat.coprime_comm]
    exact Nat.Coprime.symm (Nat.prime_two.coprime_iff_not_dvd.2 (by omega))
  rcases isUnit_natCast_of_coprime_b24 hcop2 with ⟨u2, hu2⟩
  have h2_eq : (2 : ZMod M) = (u2 : ZMod M) := by simpa using hu2.symm
  have h2_inv_mul : (2 : ZMod M)⁻¹ * (2 : ZMod M) = 1 := by
    rw [h2_eq, ZMod.inv_coe_unit, Units.inv_mul]
  constructor
  · intro hx
    unfold accelStep
    simp only [hx, ↓reduceIte]
    have h2x : 2 * (x / 2) = x := by omega
    have hcast : (2 : ZMod M) * ((x / 2 : ℤ) : ZMod M) = (x : ZMod M) := by
      have := congrArg (Int.cast : ℤ → ZMod M) h2x
      simpa using this
    rw [← hcast]; linear_combination -((x / 2 : ℤ) : ZMod M) * h2_inv_mul
  · intro hx
    unfold accelStep
    simp only [hx, ↓reduceIte]
    have hp2 : (p : ℤ) % 2 = 1 := by omega
    have hx2 : x % 2 = 1 := by omega
    have hev : ((p : ℤ) * x + c) % 2 = 0 := by
      rw [Int.add_emod, Int.mul_emod, hp2, hx2, hc]; norm_num
    have h2mul : 2 * (((p : ℤ) * x + c) / 2) = (p : ℤ) * x + c := by omega
    have hcast : (2 : ZMod M) * ((((p : ℤ) * x + c) / 2 : ℤ) : ZMod M) =
        (p : ZMod M) * (x : ZMod M) + (c : ZMod M) := by
      have := congrArg (Int.cast : ℤ → ZMod M) h2mul
      simpa using this
    rw [← hcast]; linear_combination -((((p : ℤ) * x + c) / 2 : ℤ) : ZMod M) * h2_inv_mul

private theorem accelIter_period_b24 (p M : ℕ) (c : ℤ) :
    ∀ (k : ℕ) (x d : ℤ),
      ∃ q : ℤ,
        (accelIter p c k (x + (2 : ℤ) ^ k * (M : ℤ) * d)).1 = (accelIter p c k x).1 + (M : ℤ) * q ∧
        (accelIter p c k (x + (2 : ℤ) ^ k * (M : ℤ) * d)).2 = (accelIter p c k x).2 := by
  intro k
  induction k with
  | zero =>
      intro x d
      refine ⟨d, ?_, rfl⟩
      simp only [accelIter, pow_zero, one_mul]
  | succ k ih =>
      intro x d
      have hrew : x + (2 : ℤ) ^ (k + 1) * (M : ℤ) * d = x + 2 * ((2 : ℤ) ^ k * (M : ℤ) * d) := by
        rw [pow_succ]; ring
      rw [hrew]
      have hstep := accelStep_add_two_mul_b24 p c x ((2 : ℤ) ^ k * (M : ℤ) * d)
      simp only [accelIter, hstep.1]
      by_cases hx : x % 2 = 0
      · rw [hstep.2.1 hx]
        rcases ih (accelStep p c x) d with ⟨q, hq1, hq2⟩
        exact ⟨q, hq1, by rw [hq2]⟩
      · rw [hstep.2.2 hx]
        have hrew2 : accelStep p c x + (p : ℤ) * ((2 : ℤ) ^ k * (M : ℤ) * d) =
            accelStep p c x + (2 : ℤ) ^ k * (M : ℤ) * ((p : ℤ) * d) := by ring
        rw [hrew2]
        rcases ih (accelStep p c x) ((p : ℤ) * d) with ⟨q, hq1, hq2⟩
        exact ⟨q, hq1, by rw [hq2]⟩

private theorem accelIter_zmod_period_b24 {p M : ℕ} [NeZero M] (c : ℤ) (k : ℕ) (x : ℤ)
    (a b : ℕ) (hab : a % (2 ^ k) = b % (2 ^ k)) :
    ((accelIter p c k (x + (M : ℤ) * (a : ℤ))).1 : ZMod M) =
      ((accelIter p c k (x + (M : ℤ) * (b : ℤ))).1 : ZMod M) ∧
    (accelIter p c k (x + (M : ℤ) * (a : ℤ))).2 =
      (accelIter p c k (x + (M : ℤ) * (b : ℤ))).2 := by
  have h1 : x + (M : ℤ) * (a : ℤ) =
      (x + (M : ℤ) * ((a % (2 ^ k) : ℕ) : ℤ)) + (2 : ℤ) ^ k * (M : ℤ) * ((a / (2 ^ k) : ℕ) : ℤ) := by
    have hdiv := congrArg (Nat.cast : ℕ → ℤ) (Nat.div_add_mod a (2 ^ k))
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hdiv
    linear_combination -(M : ℤ) * hdiv
  have h2 : x + (M : ℤ) * (b : ℤ) =
      (x + (M : ℤ) * ((b % (2 ^ k) : ℕ) : ℤ)) + (2 : ℤ) ^ k * (M : ℤ) * ((b / (2 ^ k) : ℕ) : ℤ) := by
    have hdiv := congrArg (Nat.cast : ℕ → ℤ) (Nat.div_add_mod b (2 ^ k))
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hdiv
    linear_combination -(M : ℤ) * hdiv
  rcases accelIter_period_b24 p M c k (x + (M : ℤ) * ((a % (2 ^ k) : ℕ) : ℤ)) ((a / (2 ^ k) : ℕ) : ℤ) with
    ⟨qa, hqa1, hqa2⟩
  rcases accelIter_period_b24 p M c k (x + (M : ℤ) * ((b % (2 ^ k) : ℕ) : ℤ)) ((b / (2 ^ k) : ℕ) : ℤ) with
    ⟨qb, hqb1, hqb2⟩
  rw [h1, h2, hqa1, hqb1, hqa2, hqb2, hab]
  constructor
  · push_cast; simp
  · rfl

private theorem adelicTransferC_pow_eq_sum_b24 {p M : ℕ} [NeZero M] (hp : p % 2 = 1)
    (hM : M % 2 = 1) {c : ℤ} (hc : c % 2 = 1) (φ : ℂ) :
    ∀ (k : ℕ) (r₀ : ℤ) (r : ZMod M),
      ((1 / ((2 : ℝ) ^ k) : ℝ) : ℂ) *
        ∑ t ∈ Finset.range (2 ^ k),
          (if ((accelIter p c k (r₀ + (M : ℤ) * (t : ℤ))).1 : ZMod M) = r
            then φ ^ (accelIter p c k (r₀ + (M : ℤ) * (t : ℤ))).2 else 0) =
      (adelicTransferC p M c φ ^ k) (r₀ : ZMod M) r := by
  intro k
  induction k with
  | zero =>
      intro r₀ r
      simp only [pow_zero, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, add_zero,
        accelIter, div_one, Complex.ofReal_one, one_mul, Matrix.one_apply]
  | succ k ih =>
      intro r₀ r
      have hcop_p2k : Nat.Coprime p (2 ^ k) :=
        (Nat.prime_two.coprime_iff_not_dvd.2 (by omega)).symm.pow_right k
      have h2k_pos : 0 < 2 ^ k := by positivity
      have hpow_split : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
      rw [hpow_split, sum_range_two_mul_b24]
      have hC_mul : (adelicTransferC p M c φ ^ (k + 1)) (r₀ : ZMod M) r =
          ((1 / 2 : ℝ) : ℂ) * (adelicTransferC p M c φ ^ k) ((2 : ZMod M)⁻¹ * (r₀ : ZMod M)) r +
          φ * ((1 / 2 : ℝ) : ℂ) *
            (adelicTransferC p M c φ ^ k)
              ((2 : ZMod M)⁻¹ * ((p : ZMod M) * (r₀ : ZMod M) + (c : ZMod M))) r := by
        rw [pow_succ', Matrix.mul_apply]
        unfold adelicTransferC
        simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
      have hhalf_factor : ((1 / ((2 : ℝ) ^ (k + 1)) : ℝ) : ℂ) =
          ((1 / 2 : ℝ) : ℂ) * ((1 / ((2 : ℝ) ^ k) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]
        congr 1; rw [pow_succ']; ring
      rw [hC_mul, hhalf_factor, mul_add]
      -- Helper for an even branch at base `b₀` (`b₀ % 2 = 0`, `(b₀ : ZMod M) = (r₀ : ZMod M)`)
      have heven_sum : ∀ b₀ : ℤ, b₀ % 2 = 0 → (b₀ : ZMod M) = (r₀ : ZMod M) →
          ((1 / ((2 : ℝ) ^ k) : ℝ) : ℂ) *
            ∑ s ∈ Finset.range (2 ^ k),
              (if ((accelIter p c (k + 1) (b₀ + (M : ℤ) * ((2 * s : ℕ) : ℤ))).1 : ZMod M) = r
                then φ ^ (accelIter p c (k + 1) (b₀ + (M : ℤ) * ((2 * s : ℕ) : ℤ))).2 else 0) =
          (adelicTransferC p M c φ ^ k) ((2 : ZMod M)⁻¹ * (r₀ : ZMod M)) r := fun b₀ hb0 hbz => by
        have hstep_ev : ∀ s : ℕ,
            accelIter p c (k + 1) (b₀ + (M : ℤ) * ((2 * s : ℕ) : ℤ)) =
              accelIter p c k (accelStep p c b₀ + (M : ℤ) * (s : ℤ)) := fun s => by
          have hrew : b₀ + (M : ℤ) * ((2 * s : ℕ) : ℤ) = b₀ + 2 * ((M : ℤ) * (s : ℤ)) := by
            push_cast; ring
          rw [hrew]
          have hst := accelStep_add_two_mul_b24 p c b₀ ((M : ℤ) * (s : ℤ))
          simp only [accelIter, hst.1, hb0, ↓reduceIte, add_zero, hst.2.1 hb0]
        have hcongr : ∑ s ∈ Finset.range (2 ^ k),
            (if ((accelIter p c (k + 1) (b₀ + (M : ℤ) * ((2 * s : ℕ) : ℤ))).1 : ZMod M) = r
              then φ ^ (accelIter p c (k + 1) (b₀ + (M : ℤ) * ((2 * s : ℕ) : ℤ))).2 else 0) =
            ∑ s ∈ Finset.range (2 ^ k),
              (if ((accelIter p c k (accelStep p c b₀ + (M : ℤ) * (s : ℤ))).1 : ZMod M) = r
                then φ ^ (accelIter p c k (accelStep p c b₀ + (M : ℤ) * (s : ℤ))).2 else 0) :=
          Finset.sum_congr rfl fun s _ => by rw [hstep_ev s]
        rw [hcongr, ih (accelStep p c b₀) r, (accelStep_zmod_b24 hp hM hc b₀).1 hb0, hbz]
      -- Helper for an odd branch at base `b₁` (`b₁ % 2 ≠ 0`, `(b₁ : ZMod M) = (r₀ : ZMod M)`)
      have hodd_sum : ∀ b₁ : ℤ, b₁ % 2 ≠ 0 → (b₁ : ZMod M) = (r₀ : ZMod M) →
          ((1 / ((2 : ℝ) ^ k) : ℝ) : ℂ) *
            ∑ s ∈ Finset.range (2 ^ k),
              (if ((accelIter p c (k + 1) (b₁ + (M : ℤ) * ((2 * s : ℕ) : ℤ))).1 : ZMod M) = r
                then φ ^ (accelIter p c (k + 1) (b₁ + (M : ℤ) * ((2 * s : ℕ) : ℤ))).2 else 0) =
          φ * (adelicTransferC p M c φ ^ k)
            ((2 : ZMod M)⁻¹ * ((p : ZMod M) * (r₀ : ZMod M) + (c : ZMod M))) r := fun b₁ hb1 hbz => by
        let g : ℕ → ℂ := fun u =>
          if ((accelIter p c k (accelStep p c b₁ + (M : ℤ) * (u : ℤ))).1 : ZMod M) = r
          then φ ^ (accelIter p c k (accelStep p c b₁ + (M : ℤ) * (u : ℤ))).2 else 0
        have hstep_od : ∀ s : ℕ,
            (if ((accelIter p c (k + 1) (b₁ + (M : ℤ) * ((2 * s : ℕ) : ℤ))).1 : ZMod M) = r
              then φ ^ (accelIter p c (k + 1) (b₁ + (M : ℤ) * ((2 * s : ℕ) : ℤ))).2 else 0) =
            φ * g (p * s) := fun s => by
          have hrew : b₁ + (M : ℤ) * ((2 * s : ℕ) : ℤ) = b₁ + 2 * ((M : ℤ) * (s : ℤ)) := by
            push_cast; ring
          rw [hrew]
          have hst := accelStep_add_two_mul_b24 p c b₁ ((M : ℤ) * (s : ℤ))
          have hrew2 : accelStep p c b₁ + (p : ℤ) * ((M : ℤ) * (s : ℤ)) =
              accelStep p c b₁ + (M : ℤ) * ((p * s : ℕ) : ℤ) := by push_cast; ring
          simp only [accelIter, hst.1, hb1, ↓reduceIte, hst.2.2 hb1, hrew2]
          dsimp only [g]
          split_ifs
          · rw [pow_succ']
          · rw [mul_zero]
        have hg_per : ∀ a b : ℕ, a % (2 ^ k) = b % (2 ^ k) → g a = g b := fun a b hab => by
          have hper := accelIter_zmod_period_b24 (p := p) (M := M) c k (accelStep p c b₁) a b hab
          dsimp only [g]; rw [hper.1, hper.2]
        have hsum_eq : ∑ s ∈ Finset.range (2 ^ k),
            (if ((accelIter p c (k + 1) (b₁ + (M : ℤ) * ((2 * s : ℕ) : ℤ))).1 : ZMod M) = r
              then φ ^ (accelIter p c (k + 1) (b₁ + (M : ℤ) * ((2 * s : ℕ) : ℤ))).2 else 0) =
            φ * ∑ u ∈ Finset.range (2 ^ k), g u := by
          simp_rw [hstep_od, ← Finset.mul_sum, sum_range_mul_mod_b24 h2k_pos hcop_p2k g hg_per]
        rw [hsum_eq, mul_left_comm]
        congr 1
        dsimp only [g]
        rw [ih (accelStep p c b₁) r, (accelStep_zmod_b24 hp hM hc b₁).2 hb1, hbz]
      have hshift_odd : ∀ s : ℕ,
          r₀ + (M : ℤ) * ((2 * s + 1 : ℕ) : ℤ) = (r₀ + (M : ℤ)) + (M : ℤ) * ((2 * s : ℕ) : ℤ) := fun s => by
        push_cast; ring
      have hcast_r0M : ((r₀ + (M : ℤ) : ℤ) : ZMod M) = (r₀ : ZMod M) := by push_cast; simp
      by_cases hr0 : r₀ % 2 = 0
      · have hr0M : (r₀ + (M : ℤ)) % 2 ≠ 0 := by omega
        have h1 := heven_sum r₀ hr0 rfl
        have h2 := hodd_sum (r₀ + (M : ℤ)) hr0M hcast_r0M
        simp_rw [hshift_odd]
        rw [mul_assoc, h1, mul_assoc, h2]; ring
      · have hr0M : (r₀ + (M : ℤ)) % 2 = 0 := by omega
        have h1 := hodd_sum r₀ hr0 rfl
        have h2 := heven_sum (r₀ + (M : ℤ)) hr0M hcast_r0M
        simp_rw [hshift_odd]
        rw [mul_assoc, h1, mul_assoc, h2]; ring

/-- **§4 (`[KX3B]` + `[KY3C]`): Universal All-Odd-Prime Exact Deterministic `2^k`-Residue Joint
`(T^k mod M, #odd)` Equidistribution Bridge**.

For EVERY odd `p`, odd `M ≥ 1`, odd `c : ℤ`, EVERY starting residue `r₀ : ℤ`, EVERY `k : ℕ`,
EVERY complex weight `φ : ℂ`, and EVERY `r : ZMod M`:
1. **Exact Complex Joint Generating Function**:
   `(1 / 2^k) ∑_{t = 0}^{2^k - 1} 1_{T^k(r₀ + M t) ≡ r (mod M)} φ^{s_odd(k, r₀ + M t)} = (C_{p, M, c}(φ)^k)_{r₀, r}`;
2. **Exact Marginal Distribution (`φ = 1`)**:
   `(detResidueDist p M c r₀ k r : ℂ) = (C_{p, M, c}(1)^k)_{r₀, r}`, with `detResidueDist ≥ 0` and
   `∑_r detResidueDist = 1`;
3. **Exact `L`-Fold `#odd mod L` Fourier Specialization**: for ANY `L ≥ 1`, `ℓ : ℕ`,
   `φ = exp(2π i ℓ / L)` isolates the exact mod-`L` parity Fourier transform via `C_{p, M, c}(φ)^k`! -/
theorem universal_all_odd_prime_exact_deterministic_two_pow_k_joint_equidistribution_bridge
    (p M : ℕ) [NeZero M] (hp : p % 2 = 1) (hM : M % 2 = 1) (c : ℤ) (hc : c % 2 = 1)
    (r₀ : ℤ) (k : ℕ) :
    -- (1) Exact complex joint (T^k mod M, s_odd) generating function for EVERY φ : ℂ
    (∀ (φ : ℂ) (r : ZMod M),
      ((1 / ((2 : ℝ) ^ k) : ℝ) : ℂ) *
        ∑ t ∈ Finset.range (2 ^ k),
          (if ((accelIter p c k (r₀ + (M : ℤ) * (t : ℤ))).1 : ZMod M) = r
            then φ ^ (accelIter p c k (r₀ + (M : ℤ) * (t : ℤ))).2 else 0) =
      (adelicTransferC p M c φ ^ k) (r₀ : ZMod M) r) ∧
    -- (2) Exact φ = 1 marginal distribution bridge + probability simplex laws
    ((∀ r : ZMod M, (detResidueDist p M c r₀ k r : ℂ) =
        (adelicTransferC p M c 1 ^ k) (r₀ : ZMod M) r) ∧
      (∀ r : ZMod M, 0 ≤ detResidueDist p M c r₀ k r) ∧
      ∑ r : ZMod M, detResidueDist p M c r₀ k r = 1) ∧
    -- (3) Exact mod-L #odd Fourier specialization for ALL L ≥ 1, ℓ : ℕ
    (∀ (L ℓ : ℕ) (r : ZMod M),
      let ωL : ℂ := Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) / (L : ℂ))
      ((1 / ((2 : ℝ) ^ k) : ℝ) : ℂ) *
        ∑ t ∈ Finset.range (2 ^ k),
          (if ((accelIter p c k (r₀ + (M : ℤ) * (t : ℤ))).1 : ZMod M) = r
            then ωL ^ (accelIter p c k (r₀ + (M : ℤ) * (t : ℤ))).2 else 0) =
      (adelicTransferC p M c ωL ^ k) (r₀ : ZMod M) r) := by
  have hmain := adelicTransferC_pow_eq_sum_b24 (M := M) hp hM hc
  have hmarg : ∀ r : ZMod M, (detResidueDist p M c r₀ k r : ℂ) =
      (adelicTransferC p M c 1 ^ k) (r₀ : ZMod M) r := fun r => by
    have h1 := hmain 1 k r₀ r
    unfold detResidueDist
    rw [Complex.ofReal_mul, Complex.ofReal_sum]
    convert h1 using 2
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> simp
  have hnn : ∀ r : ZMod M, 0 ≤ detResidueDist p M c r₀ k r := fun r => by
    unfold detResidueDist
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => ?_)
    split_ifs <;> norm_num
  have hsum1 : ∑ r : ZMod M, detResidueDist p M c r₀ k r = 1 := by
    unfold detResidueDist
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hpt : ∀ t ∈ Finset.range (2 ^ k),
        ∑ r : ZMod M, (if ((accelIter p c k (r₀ + (M : ℤ) * (t : ℤ))).1 : ZMod M) = r
          then (1 : ℝ) else 0) = 1 := fun t _ => by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have h2k : ((2 : ℝ) ^ k) ≠ 0 := by positivity
    push_cast; field_simp [h2k]
  exact ⟨fun φ r => hmain φ k r₀ r, ⟨hmarg, hnn, hsum1⟩, fun L ℓ r => hmain _ k r₀ r⟩

/-! ## §5. (`[KX3B]` + `[KY3C]`): Unconditional Deterministic Exponential TV Mixing & Lock B Non-Mixing -/

private theorem adelicTransferC_one_eq_avg_b24 {p M : ℕ} [NeZero M]
    (hcop : Nat.Coprime M (2 * p)) (c : ℤ) :
    adelicTransferC p M c 1 =
      ((1 / 2 : ℝ) : ℂ) • ((doublingPermMat M).conjTranspose + (oddBranchPermMat p M c).conjTranspose) ∧
    (adelicTransferC p M c 1).conjTranspose =
      ((1 / 2 : ℝ) : ℂ) • (doublingPermMat M + oddBranchPermMat p M c) := by
  have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop).1.symm
  have hcopP : Nat.Coprime p M := (Nat.coprime_mul_iff_right.1 hcop).2.symm
  rcases isUnit_natCast_of_coprime_b24 hcop2 with ⟨u2, hu2⟩
  rcases isUnit_natCast_of_coprime_b24 hcopP with ⟨up, hup⟩
  have h2_eq : (2 : ZMod M) = (u2 : ZMod M) := by simpa using hu2.symm
  have hp_eq : (p : ZMod M) = (up : ZMod M) := hup.symm
  have h2_mul_inv : (2 : ZMod M) * (2 : ZMod M)⁻¹ = 1 := by rw [h2_eq, ZMod.inv_coe_unit, Units.mul_inv]
  have h2_inv_mul : (2 : ZMod M)⁻¹ * (2 : ZMod M) = 1 := by rw [h2_eq, ZMod.inv_coe_unit, Units.inv_mul]
  have hp_mul_inv : (p : ZMod M) * (p : ZMod M)⁻¹ = 1 := by rw [hp_eq, ZMod.inv_coe_unit, Units.mul_inv]
  have hp_inv_mul : (p : ZMod M)⁻¹ * (p : ZMod M) = 1 := by rw [hp_eq, ZMod.inv_coe_unit, Units.inv_mul]
  have hC : adelicTransferC p M c 1 =
      ((1 / 2 : ℝ) : ℂ) • ((doublingPermMat M).conjTranspose + (oddBranchPermMat p M c).conjTranspose) := by
    ext r r'
    simp only [adelicTransferC, Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
      smul_eq_mul, one_mul]
    conv_rhs => rw [mul_add]
    have hiff1 : r' = (2 : ZMod M)⁻¹ * r ↔ r = 2 * r' := by
      constructor
      · intro h; rw [h]; linear_combination -r * h2_mul_inv
      · intro h; rw [h]; linear_combination -r' * h2_inv_mul
    have hiff2 : r' = (2 : ZMod M)⁻¹ * ((p : ZMod M) * r + (c : ZMod M)) ↔
        r = (p : ZMod M)⁻¹ * (2 * r' - (c : ZMod M)) := by
      constructor
      · intro h
        have h2r' : 2 * r' = (p : ZMod M) * r + (c : ZMod M) := by
          rw [h]; linear_combination ((p : ZMod M) * r + (c : ZMod M)) * h2_mul_inv
        rw [h2r']; linear_combination -r * hp_inv_mul
      · intro h
        have hpr : (p : ZMod M) * r = 2 * r' - (c : ZMod M) := by
          rw [h]; linear_combination (2 * r' - (c : ZMod M)) * hp_mul_inv
        rw [hpr]; linear_combination -r' * h2_inv_mul
    congr 1
    · unfold doublingPermMat
      by_cases h1 : r' = (2 : ZMod M)⁻¹ * r <;> by_cases h2 : r = 2 * r'
      · conv_lhs => simp only [h1, ↓reduceIte]
        conv_rhs => simp only [h2, ↓reduceIte, star_one, mul_one]
      · exact absurd (hiff1.1 h1) h2
      · exact absurd (hiff1.2 h2) h1
      · conv_lhs => simp only [h1, ↓reduceIte]
        conv_rhs => simp only [h2, ↓reduceIte, star_zero, mul_zero]
    · unfold oddBranchPermMat
      by_cases h1 : r' = (2 : ZMod M)⁻¹ * ((p : ZMod M) * r + (c : ZMod M)) <;>
        by_cases h2 : r = (p : ZMod M)⁻¹ * (2 * r' - (c : ZMod M))
      · conv_lhs => simp only [h1, ↓reduceIte]
        conv_rhs => simp only [h2, ↓reduceIte, star_one, mul_one]
      · exact absurd (hiff2.1 h1) h2
      · exact absurd (hiff2.2 h2) h1
      · conv_lhs => simp only [h1, ↓reduceIte]
        conv_rhs => simp only [h2, ↓reduceIte, star_zero, mul_zero]
  refine ⟨hC, ?_⟩
  rw [hC, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_ofReal]

private theorem adelicTransferC_sos_and_sum_b24 {p M : ℕ} [NeZero M]
    (hcop : Nat.Coprime M (2 * p)) (c : ℤ) (v : ZMod M → ℂ) :
    let C := adelicTransferC p M c 1
    (l2NormSq v - l2NormSq (Matrix.mulVec C.conjTranspose v) =
      (1 / 4) * l2NormSq (Matrix.mulVec (rightUnitW p M c 1 - 1) v)) ∧
    (l2NormSq v - l2NormSq (Matrix.mulVec C v) =
      (1 / 4) * l2NormSq (Matrix.mulVec (leftUnitV p M c 1 - 1) v)) ∧
    (∑ n : ZMod M, Matrix.mulVec C.conjTranspose v n = ∑ n : ZMod M, v n) := by
  dsimp only
  have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop).1.symm
  have hU2 := doublingPermMat_unitary_b24 hcop2
  have hUo := oddBranchPermMat_unitary_b24 hcop c
  have havg := adelicTransferC_one_eq_avg_b24 hcop c
  have hpara : ∀ a b : ℂ, ‖((1 / 2 : ℝ) : ℂ) * (a + b)‖ ^ 2 + (1 / 4) * ‖a - b‖ ^ 2 =
      (1 / 2) * ‖a‖ ^ 2 + (1 / 2) * ‖b‖ ^ 2 := fun a b => by
    have h1 := norm_add_sq_complex_b24 a b
    have h2 := norm_sub_sq_complex_b24 a b
    have hhalf : ‖((1 / 2 : ℝ) : ℂ) * (a + b)‖ ^ 2 = (1 / 4) * ‖a + b‖ ^ 2 := by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; ring
    linarith
  have hL : l2NormSq v - l2NormSq (Matrix.mulVec (adelicTransferC p M c 1).conjTranspose v) =
      (1 / 4) * l2NormSq (Matrix.mulVec (rightUnitW p M c 1 - 1) v) := by
    have hsum : l2NormSq (Matrix.mulVec (adelicTransferC p M c 1).conjTranspose v) +
        (1 / 4) * l2NormSq (Matrix.mulVec (oddBranchPermMat p M c - doublingPermMat M) v) =
        l2NormSq v := by
      have hpt : ∀ n : ZMod M,
          ‖Matrix.mulVec (adelicTransferC p M c 1).conjTranspose v n‖ ^ 2 +
            (1 / 4) * ‖Matrix.mulVec (oddBranchPermMat p M c - doublingPermMat M) v n‖ ^ 2 =
          (1 / 2) * ‖Matrix.mulVec (oddBranchPermMat p M c) v n‖ ^ 2 +
            (1 / 2) * ‖Matrix.mulVec (doublingPermMat M) v n‖ ^ 2 := fun n => by
        have h1 : Matrix.mulVec (adelicTransferC p M c 1).conjTranspose v n =
            ((1 / 2 : ℝ) : ℂ) * (Matrix.mulVec (oddBranchPermMat p M c) v n +
              Matrix.mulVec (doublingPermMat M) v n) := by
          rw [havg.2, Matrix.smul_mulVec, Matrix.add_mulVec]
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
        have h2 : Matrix.mulVec (oddBranchPermMat p M c - doublingPermMat M) v n =
            Matrix.mulVec (oddBranchPermMat p M c) v n - Matrix.mulVec (doublingPermMat M) v n := by
          rw [Matrix.sub_mulVec]; rfl
        rw [h1, h2]; exact hpara _ _
      have htot := Finset.sum_congr (s₁ := (Finset.univ : Finset (ZMod M))) rfl fun n _ => hpt n
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at htot
      change l2NormSq (Matrix.mulVec (adelicTransferC p M c 1).conjTranspose v) +
          (1 / 4) * l2NormSq (Matrix.mulVec (oddBranchPermMat p M c - doublingPermMat M) v) =
        (1 / 2) * l2NormSq (Matrix.mulVec (oddBranchPermMat p M c) v) +
          (1 / 2) * l2NormSq (Matrix.mulVec (doublingPermMat M) v) at htot
      rw [hUo.2.2 v, hU2.2.2 v] at htot; linarith
    have hW_eq : l2NormSq (Matrix.mulVec (oddBranchPermMat p M c - doublingPermMat M) v) =
        l2NormSq (Matrix.mulVec (rightUnitW p M c 1 - 1) v) := by
      have hfac : (doublingPermMat M).conjTranspose * (oddBranchPermMat p M c - doublingPermMat M) =
          rightUnitW p M c 1 - 1 := by
        unfold rightUnitW
        rw [one_smul, Matrix.mul_sub, hU2.2.1]
      rw [← hfac, ← Matrix.mulVec_mulVec]
      exact (unitary_l2NormSq_isometry_b24 (doublingPermMat M).conjTranspose
        (by rw [Matrix.conjTranspose_conjTranspose]; exact hU2.1) _).symm
    linarith
  have hR : l2NormSq v - l2NormSq (Matrix.mulVec (adelicTransferC p M c 1) v) =
      (1 / 4) * l2NormSq (Matrix.mulVec (leftUnitV p M c 1 - 1) v) := by
    have hU2h_iso : ∀ x : ZMod M → ℂ, l2NormSq (Matrix.mulVec (doublingPermMat M).conjTranspose x) = l2NormSq x :=
      unitary_l2NormSq_isometry_b24 _ (by rw [Matrix.conjTranspose_conjTranspose]; exact hU2.1)
    have hUoh_iso : ∀ x : ZMod M → ℂ, l2NormSq (Matrix.mulVec (oddBranchPermMat p M c).conjTranspose x) = l2NormSq x :=
      unitary_l2NormSq_isometry_b24 _ (by rw [Matrix.conjTranspose_conjTranspose]; exact hUo.1)
    have hsum : l2NormSq (Matrix.mulVec (adelicTransferC p M c 1) v) +
        (1 / 4) * l2NormSq (Matrix.mulVec ((oddBranchPermMat p M c).conjTranspose -
          (doublingPermMat M).conjTranspose) v) = l2NormSq v := by
      have hpt : ∀ n : ZMod M,
          ‖Matrix.mulVec (adelicTransferC p M c 1) v n‖ ^ 2 +
            (1 / 4) * ‖Matrix.mulVec ((oddBranchPermMat p M c).conjTranspose -
              (doublingPermMat M).conjTranspose) v n‖ ^ 2 =
          (1 / 2) * ‖Matrix.mulVec (oddBranchPermMat p M c).conjTranspose v n‖ ^ 2 +
            (1 / 2) * ‖Matrix.mulVec (doublingPermMat M).conjTranspose v n‖ ^ 2 := fun n => by
        have h1 : Matrix.mulVec (adelicTransferC p M c 1) v n =
            ((1 / 2 : ℝ) : ℂ) * (Matrix.mulVec (oddBranchPermMat p M c).conjTranspose v n +
              Matrix.mulVec (doublingPermMat M).conjTranspose v n) := by
          rw [havg.1, Matrix.smul_mulVec, Matrix.add_mulVec]
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
        have h2 : Matrix.mulVec ((oddBranchPermMat p M c).conjTranspose -
              (doublingPermMat M).conjTranspose) v n =
            Matrix.mulVec (oddBranchPermMat p M c).conjTranspose v n -
              Matrix.mulVec (doublingPermMat M).conjTranspose v n := by
          rw [Matrix.sub_mulVec]; rfl
        rw [h1, h2]; exact hpara _ _
      have htot := Finset.sum_congr (s₁ := (Finset.univ : Finset (ZMod M))) rfl fun n _ => hpt n
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at htot
      change l2NormSq (Matrix.mulVec (adelicTransferC p M c 1) v) +
          (1 / 4) * l2NormSq (Matrix.mulVec ((oddBranchPermMat p M c).conjTranspose -
            (doublingPermMat M).conjTranspose) v) =
        (1 / 2) * l2NormSq (Matrix.mulVec (oddBranchPermMat p M c).conjTranspose v) +
          (1 / 2) * l2NormSq (Matrix.mulVec (doublingPermMat M).conjTranspose v) at htot
      rw [hUoh_iso v, hU2h_iso v] at htot; linarith
    have hV_eq : l2NormSq (Matrix.mulVec ((oddBranchPermMat p M c).conjTranspose -
          (doublingPermMat M).conjTranspose) v) =
        l2NormSq (Matrix.mulVec (leftUnitV p M c 1 - 1) v) := by
      have hfac : oddBranchPermMat p M c *
          ((oddBranchPermMat p M c).conjTranspose - (doublingPermMat M).conjTranspose) =
          -(leftUnitV p M c 1 - 1) := by
        unfold leftUnitV
        rw [one_smul, Matrix.mul_sub, hUo.1]; abel
      have hneg : l2NormSq (Matrix.mulVec (-(leftUnitV p M c 1 - 1)) v) =
          l2NormSq (Matrix.mulVec (leftUnitV p M c 1 - 1) v) := by
        rw [Matrix.neg_mulVec]; unfold l2NormSq; simp
      rw [← hneg, ← hfac, ← Matrix.mulVec_mulVec]
      exact (hUo.2.2 _).symm
    linarith
  have hsum_pres : ∑ n : ZMod M, Matrix.mulVec (adelicTransferC p M c 1).conjTranspose v n =
      ∑ n : ZMod M, v n := by
    have hcopP : Nat.Coprime p M := (Nat.coprime_mul_iff_right.1 hcop).2.symm
    rcases isUnit_natCast_of_coprime_b24 hcop2 with ⟨u2, hu2⟩
    rcases isUnit_natCast_of_coprime_b24 hcopP with ⟨up, hup⟩
    have h2_eq : (2 : ZMod M) = (u2 : ZMod M) := by simpa using hu2.symm
    have hp_eq : (p : ZMod M) = (up : ZMod M) := hup.symm
    have h2_mul_inv : (2 : ZMod M) * (2 : ZMod M)⁻¹ = 1 := by rw [h2_eq, ZMod.inv_coe_unit, Units.mul_inv]
    have h2_inv_mul : (2 : ZMod M)⁻¹ * (2 : ZMod M) = 1 := by rw [h2_eq, ZMod.inv_coe_unit, Units.inv_mul]
    have hp_mul_inv : (p : ZMod M) * (p : ZMod M)⁻¹ = 1 := by rw [hp_eq, ZMod.inv_coe_unit, Units.mul_inv]
    have hp_inv_mul : (p : ZMod M)⁻¹ * (p : ZMod M) = 1 := by rw [hp_eq, ZMod.inv_coe_unit, Units.inv_mul]
    have hU2_sum : ∑ n : ZMod M, Matrix.mulVec (doublingPermMat M) v n = ∑ n : ZMod M, v n := by
      have hact : ∀ n : ZMod M, Matrix.mulVec (doublingPermMat M) v n = v (2 * n) := fun n => by
        simp only [Matrix.mulVec, dotProduct, doublingPermMat, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp_rw [hact]
      refine Finset.sum_bij (fun n _ => 2 * n) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => by
          have := congrArg (fun x => (2 : ZMod M)⁻¹ * x) h
          linear_combination this - a * h2_inv_mul + b * h2_inv_mul)
        (fun m _ => ⟨(2 : ZMod M)⁻¹ * m, Finset.mem_univ _, by linear_combination m * h2_mul_inv⟩)
        (fun _ _ => rfl)
    have hUo_sum : ∑ n : ZMod M, Matrix.mulVec (oddBranchPermMat p M c) v n = ∑ n : ZMod M, v n := by
      have hact : ∀ n : ZMod M, Matrix.mulVec (oddBranchPermMat p M c) v n =
          v ((p : ZMod M)⁻¹ * (2 * n - (c : ZMod M))) := fun n => by
        simp only [Matrix.mulVec, dotProduct, oddBranchPermMat, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp_rw [hact]
      refine Finset.sum_bij (fun n _ => (p : ZMod M)⁻¹ * (2 * n - (c : ZMod M)))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => by
          have h1 := congrArg (fun x => (p : ZMod M) * x) h
          have h2 : 2 * a = 2 * b := by
            linear_combination h1 - (2 * a - (c : ZMod M)) * hp_mul_inv + (2 * b - (c : ZMod M)) * hp_mul_inv
          have h3 := congrArg (fun x => (2 : ZMod M)⁻¹ * x) h2
          linear_combination h3 - a * h2_inv_mul + b * h2_inv_mul)
        (fun m _ => ⟨(2 : ZMod M)⁻¹ * ((p : ZMod M) * m + (c : ZMod M)), Finset.mem_univ _, by
          have h1 : 2 * ((2 : ZMod M)⁻¹ * ((p : ZMod M) * m + (c : ZMod M))) - (c : ZMod M) = (p : ZMod M) * m := by
            linear_combination ((p : ZMod M) * m + (c : ZMod M)) * h2_mul_inv
          rw [h1]; linear_combination m * hp_inv_mul⟩)
        (fun _ _ => rfl)
    rw [havg.2, Matrix.smul_mulVec, Matrix.add_mulVec]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
      hU2_sum, hUo_sum]
    push_cast; ring
  exact ⟨hL, hR, hsum_pres⟩

private theorem shiftPermMat_spectral_gap_perp_b24 {M : ℕ} [NeZero M] (hM2 : 2 ≤ M)
    {Δ : ZMod M} (hΔ : IsUnit Δ) {v : ZMod M → ℂ} (hsum0 : ∑ n : ZMod M, v n = 0) :
    4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2 * l2NormSq v ≤
      l2NormSq (Matrix.mulVec (shiftPermMat M Δ - 1) v) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have hMneC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have hdft_shift : ∀ k : ZMod M,
      dftVec M (Matrix.mulVec (shiftPermMat M Δ - 1) v) k =
        (dftChar M k (-Δ) - 1) * dftVec M v k := fun k => by
    have hact : ∀ n : ZMod M, Matrix.mulVec (shiftPermMat M Δ - 1) v n = v (n + Δ) - v n := fun n => by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, shiftPermMat, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    unfold dftVec
    simp_rw [hact, mul_sub, Finset.sum_sub_distrib]
    have hreidx : ∑ n : ZMod M, dftChar M k n * v (n + Δ) =
        dftChar M k (-Δ) * ∑ m : ZMod M, dftChar M k m * v m := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun n _ => n + Δ) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => by linear_combination h)
        (fun m _ => ⟨m - Δ, Finset.mem_univ _, by ring⟩)
        (fun n _ => ?_)
      rw [← mul_assoc, ← dftChar_add_b24 k (-Δ) (n + Δ)]
      have : -Δ + (n + Δ) = n := by ring
      rw [this]
    rw [hreidx]; ring
  have h0 : dftVec M v 0 = 0 := by
    unfold dftVec dftChar
    simp only [ZMod.val_zero, zero_mul, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, one_mul]
    exact hsum0
  have hnorm_k : ∀ k : ZMod M, k ≠ 0 →
      4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2 ≤ ‖dftChar M k (-Δ) - 1‖ ^ 2 := fun k hk0 => by
    have hne : k * (-Δ) ≠ 0 := by
      intro h0'
      rcases hΔ with ⟨u, hu⟩
      have h1 : k * (u : ZMod M) = 0 := by
        have : -(k * (u : ZMod M)) = 0 := by rw [← mul_neg, hu]; exact h0'
        exact neg_eq_zero.1 this
      have h2 := congrArg (fun x => x * ((u⁻¹ : (ZMod M)ˣ) : ZMod M)) h1
      simp only [mul_assoc, Units.mul_inv, mul_one, zero_mul] at h2
      exact hk0 h2
    have hval_pos : 1 ≤ (k * (-Δ)).val := by
      have hne0 : (k * (-Δ)).val ≠ 0 := fun hz =>
        hne (by rw [← ZMod.natCast_zmod_val (k * (-Δ)), hz, Nat.cast_zero])
      omega
    have hval_le : (k * (-Δ)).val ≤ M - 1 := by
      have := (k * (-Δ)).val_lt; omega
    have hchar_eq : dftChar M k (-Δ) =
        Complex.exp ((2 * (-Real.pi * ((k * (-Δ)).val : ℝ) / (M : ℝ)) : ℝ) * Complex.I) := by
      unfold dftChar
      have hmod : (k.val * (-Δ).val) % M = (k * (-Δ)).val % M := by
        rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
          ZMod.natCast_zmod_val]
      rw [dftChar_periodic_b24 (k.val * (-Δ).val) (k * (-Δ)).val hmod]
      congr 1; push_cast; ring
    rw [hchar_eq, norm_exp_two_mul_I_sub_one_sq_b24]
    have hsin_neg : Real.sin (-Real.pi * ((k * (-Δ)).val : ℝ) / (M : ℝ)) =
        -Real.sin (Real.pi * ((k * (-Δ)).val : ℝ) / (M : ℝ)) := by
      have : -Real.pi * ((k * (-Δ)).val : ℝ) / (M : ℝ) = -(Real.pi * ((k * (-Δ)).val : ℝ) / (M : ℝ)) := by ring
      rw [this, Real.sin_neg]
    rw [hsin_neg, neg_sq]
    have hM2r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
    have h1r : (1 : ℝ) ≤ ((k * (-Δ)).val : ℝ) := by exact_mod_cast hval_pos
    have hMr : ((k * (-Δ)).val : ℝ) ≤ (M : ℝ) - 1 := by
      have : ((k * (-Δ)).val : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (by omega : (k * (-Δ)).val + 1 ≤ M)
      linarith
    have ha0 : 0 ≤ Real.pi / (M : ℝ) := by positivity
    have ha_le : Real.pi / (M : ℝ) ≤ Real.pi / 2 := by
      exact div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num) hM2r
    have hab : Real.pi / (M : ℝ) ≤ Real.pi * ((k * (-Δ)).val : ℝ) / (M : ℝ) := by
      rw [div_le_div_iff_of_pos_right hMpos]; nlinarith [Real.pi_pos]
    have hb_le : Real.pi * ((k * (-Δ)).val : ℝ) / (M : ℝ) ≤ Real.pi - Real.pi / (M : ℝ) := by
      have hrew : Real.pi - Real.pi / (M : ℝ) = Real.pi * ((M : ℝ) - 1) / (M : ℝ) := by
        field_simp [ne_of_gt hMpos]
      rw [hrew, div_le_div_iff_of_pos_right hMpos]; nlinarith [Real.pi_pos]
    have hsin_le := sin_ge_sin_of_mem_Icc_b24 ha0 ha_le hab hb_le
    have hsin_nn : 0 ≤ Real.sin (Real.pi / (M : ℝ)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi ha0 (by linarith [Real.pi_pos])
    have hsq : (Real.sin (Real.pi / (M : ℝ))) ^ 2 ≤
        (Real.sin (Real.pi * ((k * (-Δ)).val : ℝ) / (M : ℝ))) ^ 2 :=
      sq_le_sq' (by linarith) hsin_le
    linarith
  have hPv : l2NormSq v = (1 / (M : ℝ)) * l2NormSq (dftVec M v) := by
    rw [dft_parseval_b24]; field_simp [ne_of_gt hMpos]
  have hPT : l2NormSq (Matrix.mulVec (shiftPermMat M Δ - 1) v) =
      (1 / (M : ℝ)) * l2NormSq (dftVec M (Matrix.mulVec (shiftPermMat M Δ - 1) v)) := by
    rw [dft_parseval_b24]; field_simp [ne_of_gt hMpos]
  rw [hPv, hPT]
  rw [← mul_assoc, mul_comm (4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2) (1 / (M : ℝ)), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold l2NormSq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [hdft_shift k, norm_mul, mul_pow]
  by_cases hk0 : k = 0
  · subst hk0; simp [h0]
  · exact mul_le_mul_of_nonneg_right (hnorm_k k hk0) (sq_nonneg _)

private theorem adelicTransferC_two_step_poincare_perp_b24 {p M : ℕ} [NeZero M] (hM2 : 2 ≤ M)
    (hcop : Nat.Coprime M (2 * p)) {c : ℤ} (hcop_c : Nat.Coprime c.natAbs M)
    {x : ZMod M → ℂ} (hsum0 : ∑ n : ZMod M, x n = 0) :
    let ρ : ℝ := 1 / (1 + (1 / 2) * (Real.sin (Real.pi / (M : ℝ))) ^ 2)
    l2NormSq (Matrix.mulVec ((adelicTransferC p M c 1).conjTranspose *
        (adelicTransferC p M c 1).conjTranspose) x) ≤ ρ * l2NormSq x := by
  dsimp only
  let C := adelicTransferC p M c 1
  let v := Matrix.mulVec C.conjTranspose x
  let w := Matrix.mulVec C.conjTranspose v
  have h1 := adelicTransferC_sos_and_sum_b24 hcop c v
  have h2 := adelicTransferC_sos_and_sum_b24 hcop c x
  dsimp only at h1 h2
  have hv_sum0 : ∑ n : ZMod M, v n = 0 := by rw [h2.2.2, hsum0]
  have hstep1 : l2NormSq v - l2NormSq (Matrix.mulVec C v) ≤ l2NormSq x - l2NormSq v := by
    have hcs := l2NormSq_mulVec_sq_le_adj_b24 C.conjTranspose x
    rw [Matrix.conjTranspose_conjTranspose] at hcs
    have hnn1 : 0 ≤ l2NormSq v := l2NormSq_nonneg_b24 v
    have hnn2 : 0 ≤ l2NormSq x + l2NormSq (Matrix.mulVec C v) :=
      add_nonneg (l2NormSq_nonneg_b24 x) (l2NormSq_nonneg_b24 _)
    have h4 : (2 * l2NormSq v) ^ 2 ≤ (l2NormSq x + l2NormSq (Matrix.mulVec C v)) ^ 2 := by
      nlinarith [sq_nonneg (l2NormSq x - l2NormSq (Matrix.mulVec C v))]
    nlinarith
  have hVW := leftUnitV_rightUnitW_unitary_b24 hcop c (by simp : ‖(1 : ℂ)‖ = 1)
  have hcomm := unitary_commutator_le_two_b24 (leftUnitV p M c 1) (rightUnitW p M c 1)
    hVW.1.2.2 hVW.2.1 hVW.2.2.2 v
  have hshift := leftV_mul_rightW_conj_eq_shift_b24 hcop c 1 1
  simp only [star_one, mul_one, one_smul] at hshift
  rw [hshift] at hcomm
  have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop).1.symm
  have hΔ_unit : IsUnit ((2 : ZMod M)⁻¹ * (c : ZMod M)) := by
    have h2u : IsUnit (2 : ZMod M) := isUnit_natCast_of_coprime_b24 hcop2
    have h2iu : IsUnit (2 : ZMod M)⁻¹ := by
      rcases h2u with ⟨u, hu⟩
      rw [← hu, ZMod.inv_coe_unit]
      exact (u⁻¹).isUnit
    have hcu : IsUnit (c : ZMod M) := by
      have habs : IsUnit (c.natAbs : ZMod M) := isUnit_natCast_of_coprime_b24 hcop_c
      rcases Int.natAbs_eq c with hc_pos | hc_neg
      · rw [hc_pos]; simpa using habs
      · rw [hc_neg]; simpa using habs.neg
    exact h2iu.mul hcu
  have hgap := shiftPermMat_spectral_gap_perp_b24 hM2 hΔ_unit hv_sum0
  have hw_le_v : l2NormSq w ≤ l2NormSq v := by
    have : 0 ≤ (1 / 4) * l2NormSq (Matrix.mulVec (rightUnitW p M c 1 - 1) v) :=
      mul_nonneg (by positivity) (l2NormSq_nonneg_b24 _)
    linarith [h1.1]
  have hsin_nn : 0 ≤ (Real.sin (Real.pi / (M : ℝ))) ^ 2 := sq_nonneg _
  have hden_pos : 0 < 1 + (1 / 2) * (Real.sin (Real.pi / (M : ℝ))) ^ 2 := by positivity
  have hcomb : (1 + (1 / 2) * (Real.sin (Real.pi / (M : ℝ))) ^ 2) * l2NormSq w ≤ l2NormSq x := by
    have h12 : (1 / 2) * (Real.sin (Real.pi / (M : ℝ))) ^ 2 * l2NormSq v ≤ l2NormSq x - l2NormSq w := by
      linarith [h1.1, h1.2.1, hstep1, hcomm, hgap]
    nlinarith [mul_le_mul_of_nonneg_left hw_le_v (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hsin_nn)]
  have hmw : Matrix.mulVec (C.conjTranspose * C.conjTranspose) x = w := by
    dsimp only [w, v]; rw [Matrix.mulVec_mulVec]
  rw [hmw]
  rw [one_div, inv_mul_eq_div, le_div_iff₀' hden_pos]
  exact hcomb

private theorem accelIter_dvd_of_dvd_b24 {p d : ℕ} (hd_odd : d % 2 = 1) (hp : p % 2 = 1)
    {c : ℤ} (hc : c % 2 = 1) (hdc : (d : ℤ) ∣ c) :
    ∀ (k : ℕ) (x : ℤ), (d : ℤ) ∣ x → (d : ℤ) ∣ (accelIter p c k x).1 := by
  have hd_cop : IsCoprime (d : ℤ) 2 := by
    have hnat : Nat.Coprime d 2 := (Nat.prime_two.coprime_iff_not_dvd.2 (by omega)).symm
    exact_mod_cast hnat.isCoprime
  intro k
  induction k with
  | zero => intro x hx; exact hx
  | succ k ih =>
      intro x hx
      refine ih (accelStep p c x) ?_
      unfold accelStep
      by_cases hx2 : x % 2 = 0
      · simp only [hx2, ↓reduceIte]
        have h2 : (d : ℤ) ∣ 2 * (x / 2) := by
          have : 2 * (x / 2) = x := by omega
          rw [this]; exact hx
        exact hd_cop.dvd_of_dvd_mul_left h2
      · simp only [hx2, ↓reduceIte]
        have hp2 : (p : ℤ) % 2 = 1 := by omega
        have hx1 : x % 2 = 1 := by omega
        have hev : ((p : ℤ) * x + c) % 2 = 0 := by
          rw [Int.add_emod, Int.mul_emod, hp2, hx1, hc]; norm_num
        have h2 : (d : ℤ) ∣ 2 * (((p : ℤ) * x + c) / 2) := by
          have : 2 * (((p : ℤ) * x + c) / 2) = (p : ℤ) * x + c := by omega
          rw [this]; exact dvd_add (dvd_mul_of_dvd_right hx _) hdc
        exact hd_cop.dvd_of_dvd_mul_left h2

/-- **§5 (`[KX3B]` + `[KY3C]`): Unconditional Deterministic Exponential Total-Variation Mixing on `ZMod M`
and Exact Lock B Non-Mixing Falsification**.

For EVERY odd `p`, odd `M ≥ 3` (`gcd(M, 2 p) = 1`), and odd `c : ℤ`:
1. **Exact `k = 2` Poincaré Contraction on `V_⊥`** (when `gcd(|c|, M) = 1`):
   with `ρ_M = 1 / (1 + (1 / 2) sin²(π / M)) < 1`, EVERY mean-zero `x : ZMod M → ℂ` satisfies
   `‖(C_{p, M, c}(1)ᴴ)² x‖₂² ≤ ρ_M ‖x‖₂²` and `‖(C_{p, M, c}(1)ᴴ)^k x‖₂² ≤ ρ_M ^ (k / 2) ‖x‖₂²`;
2. **Unconditional Deterministic Exponential TV Mixing** (when `gcd(|c|, M) = 1`):
   for EVERY starting residue `r₀ : ℤ` and EVERY `k : ℕ`:
   $$\mathrm{TV}\big(\mu_{r_0}^{(k)},\,\mathrm{Unif}_M\big)^2 \;\le\; \frac{M}{4}\,\rho_M^{\lfloor k/2\rfloor}
     \qquad\text{and}\qquad
     \mathrm{TV}\big(\mu_{r_0}^{(k)},\,\mathrm{Unif}_M\big) \;\le\; \frac{\sqrt{M}}{2}\,(\sqrt{\rho_M})^{\lfloor k/2\rfloor}!$$
3. **Exact Lock B Non-Mixing Falsification**: whenever `1 < d`, `d ∣ M`, `d ∣ c.natAbs`, the deterministic
   `r₀ = 0` orbit NEVER leaves `d ℤ / M ℤ`, forcing
   `totalVariationUnif M (detResidueDist p M c 0 k) ≥ 1 - 1 / (d : ℝ)` for ALL `k : ℕ`! -/
theorem universal_all_odd_prime_deterministic_tv_exponential_mixing_and_lockB_nonmixing
    (p M : ℕ) [NeZero M] (hp : p % 2 = 1) (hM : M % 2 = 1) (hM2 : 2 ≤ M)
    (hcop : Nat.Coprime M (2 * p)) (c : ℤ) (hc : c % 2 = 1) :
    let ρ : ℝ := 1 / (1 + (1 / 2) * (Real.sin (Real.pi / (M : ℝ))) ^ 2)
    -- (1) Strict Poincaré constant 0 < ρ < 1 and exact k-step L² contraction on V_⊥ when gcd(|c|, M) = 1
    (0 < ρ ∧ ρ < 1) ∧
    (Nat.Coprime c.natAbs M →
      ∀ (k : ℕ) (x : ZMod M → ℂ), (∑ n : ZMod M, x n = 0) →
        l2NormSq (Matrix.mulVec ((adelicTransferC p M c 1).conjTranspose ^ k) x) ≤
          ρ ^ (k / 2) * l2NormSq x) ∧
    -- (2) Unconditional deterministic exponential TV mixing for ALL r₀ : ℤ, k : ℕ when gcd(|c|, M) = 1
    (Nat.Coprime c.natAbs M →
      ∀ (r₀ : ℤ) (k : ℕ),
        (totalVariationUnif M (detResidueDist p M c r₀ k)) ^ 2 ≤ ((M : ℝ) / 4) * ρ ^ (k / 2) ∧
        totalVariationUnif M (detResidueDist p M c r₀ k) ≤
          (Real.sqrt (M : ℝ) / 2) * (Real.sqrt ρ) ^ (k / 2)) ∧
    -- (3) Exact Lock B non-mixing lower bound TV(μ_0^{(k)}, Unif_M) ≥ 1 - 1 / d for ALL k : ℕ
    (∀ d : ℕ, 1 < d → d ∣ M → d ∣ c.natAbs → ∀ k : ℕ,
      1 - 1 / (d : ℝ) ≤ totalVariationUnif M (detResidueDist p M c 0 k)) := by
  dsimp only
  let C := adelicTransferC p M c 1
  let ρ : ℝ := 1 / (1 + (1 / 2) * (Real.sin (Real.pi / (M : ℝ))) ^ 2)
  have hMpos_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have hsin_pos : 0 < Real.sin (Real.pi / (M : ℝ)) := by
    apply Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hMpos_r)
    rw [div_lt_iff₀ hMpos_r]
    have hM2r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
    nlinarith [Real.pi_pos]
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; positivity
  have hρ_lt : ρ < 1 := by
    dsimp only [ρ]; rw [div_lt_one (by positivity)]; nlinarith [sq_pos_of_pos hsin_pos]
  have hCh_contract : ∀ v : ZMod M → ℂ, l2NormSq (Matrix.mulVec C.conjTranspose v) ≤ l2NormSq v := fun v => by
    have h := (adelicTransferC_sos_and_sum_b24 hcop c v).1
    have hnn : 0 ≤ (1 / 4) * l2NormSq (Matrix.mulVec (rightUnitW p M c 1 - 1) v) :=
      mul_nonneg (by positivity) (l2NormSq_nonneg_b24 _)
    linarith
  have hCh_pow_perp : ∀ (k : ℕ) (x : ZMod M → ℂ), (∑ n : ZMod M, x n = 0) →
      ∑ n : ZMod M, Matrix.mulVec (C.conjTranspose ^ k) x n = 0 := by
    intro k
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
        intro x hx
        rw [pow_succ', ← Matrix.mulVec_mulVec, (adelicTransferC_sos_and_sum_b24 hcop c _).2.2]
        exact ih x hx
  have hpow_bound : Nat.Coprime c.natAbs M →
      ∀ (k : ℕ) (x : ZMod M → ℂ), (∑ n : ZMod M, x n = 0) →
        l2NormSq (Matrix.mulVec (C.conjTranspose ^ k) x) ≤ ρ ^ (k / 2) * l2NormSq x := by
    intro hcop_c k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
        intro x hx
        rcases k with _ | _ | k'
        · simp only [pow_zero, Nat.zero_div, Matrix.one_mulVec, one_mul, le_refl]
        · change l2NormSq (Matrix.mulVec (C.conjTranspose ^ 1) x) ≤ ρ ^ (1 / 2) * l2NormSq x
          rw [pow_one, show (1 : ℕ) / 2 = 0 by norm_num, pow_zero, one_mul]
          exact hCh_contract x
        · have hdiv : (k' + 2) / 2 = k' / 2 + 1 := by omega
          rw [hdiv, pow_succ ρ]
          have hpow_rew : C.conjTranspose ^ (k' + 2) = (C.conjTranspose * C.conjTranspose) * C.conjTranspose ^ k' := by
            rw [pow_succ', pow_succ', Matrix.mul_assoc]
          rw [hpow_rew, ← Matrix.mulVec_mulVec]
          have h1 := adelicTransferC_two_step_poincare_perp_b24 hM2 hcop hcop_c (hCh_pow_perp k' x hx)
          have h2 := ih k' (by omega) x hx
          have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hρ_pos)
          linarith
  have htv_mix : Nat.Coprime c.natAbs M →
      ∀ (r₀ : ℤ) (k : ℕ),
        (totalVariationUnif M (detResidueDist p M c r₀ k)) ^ 2 ≤ ((M : ℝ) / 4) * ρ ^ (k / 2) ∧
        totalVariationUnif M (detResidueDist p M c r₀ k) ≤
          (Real.sqrt (M : ℝ) / 2) * (Real.sqrt ρ) ^ (k / 2) := by
    intro hcop_c r₀ k
    let μ := detResidueDist p M c r₀ k
    let uM : ZMod M → ℂ := fun _ => ((1 / (M : ℝ) : ℝ) : ℂ)
    let δ0 : ZMod M → ℂ := fun n => if n = (r₀ : ZMod M) then 1 else 0
    let x0 : ZMod M → ℂ := δ0 - uM
    have hx0_sum0 : ∑ n : ZMod M, x0 n = 0 := by
      dsimp only [x0, δ0, uM]
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      have hMneC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
      push_cast; field_simp [hMneC]; ring
    have hCh_uM : Matrix.mulVec C.conjTranspose uM = uM := by
      ext r
      have havg := (adelicTransferC_one_eq_avg_b24 hcop c).2
      rw [havg, Matrix.smul_mulVec, Matrix.add_mulVec]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        doublingPermMat, oddBranchPermMat, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, uM]
      push_cast; ring
    have hCh_pow_uM : ∀ m : ℕ, Matrix.mulVec (C.conjTranspose ^ m) uM = uM := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm => rw [pow_succ', ← Matrix.mulVec_mulVec, ihm, hCh_uM]
    have hbridge := (universal_all_odd_prime_exact_deterministic_two_pow_k_joint_equidistribution_bridge
      p M hp hM c hc r₀ k).2.1.1
    have hCh_pow_δ0 : ∀ r : ZMod M, Matrix.mulVec (C.conjTranspose ^ k) δ0 r = (μ r : ℂ) := fun r => by
      have hconj_pow : C.conjTranspose ^ k = (C ^ k).conjTranspose := (Matrix.conjTranspose_pow C k).symm
      rw [hconj_pow]
      simp only [Matrix.mulVec, dotProduct, δ0, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply]
      rw [← hbridge r, Complex.star_def, Complex.conj_ofReal]
    have hvec_eq : ∀ r : ZMod M, Matrix.mulVec (C.conjTranspose ^ k) x0 r = ((μ r - 1 / (M : ℝ) : ℝ) : ℂ) := fun r => by
      dsimp only [x0]
      rw [Matrix.mulVec_sub, Pi.sub_apply, hCh_pow_δ0 r, hCh_pow_uM k]
      dsimp only [uM]; push_cast; rfl
    have hl2_x0 : l2NormSq x0 ≤ 1 := by
      have hcalc : l2NormSq x0 = 1 - 1 / (M : ℝ) := by
        unfold l2NormSq
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (r₀ : ZMod M))]
        have h0 : ‖x0 (r₀ : ZMod M)‖ ^ 2 = (1 - 1 / (M : ℝ)) ^ 2 := by
          dsimp only [x0, δ0, uM]
          simp only [Pi.sub_apply, ↓reduceIte]
          have : (1 : ℂ) - ((1 / (M : ℝ) : ℝ) : ℂ) = ((1 - 1 / (M : ℝ) : ℝ) : ℂ) := by push_cast; rfl
          rw [this, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have hrest : ∑ r ∈ Finset.univ.erase (r₀ : ZMod M), ‖x0 r‖ ^ 2 =
            ((M : ℝ) - 1) * (1 / (M : ℝ)) ^ 2 := by
          have hpt : ∀ r ∈ Finset.univ.erase (r₀ : ZMod M), ‖x0 r‖ ^ 2 = (1 / (M : ℝ)) ^ 2 := fun r hr => by
            have hne : r ≠ (r₀ : ZMod M) := (Finset.mem_erase.1 hr).1
            dsimp only [x0, δ0, uM]
            simp only [Pi.sub_apply, hne, ↓reduceIte, zero_sub, norm_neg, Complex.norm_real,
              Real.norm_eq_abs, sq_abs]
          rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, ZMod.card, nsmul_eq_mul]
          have hM1 : (1 : ℕ) ≤ M := by omega
          rw [Nat.cast_sub hM1, Nat.cast_one]
        rw [h0, hrest]
        field_simp [ne_of_gt hMpos_r]; ring
      rw [hcalc]
      have : 0 ≤ 1 / (M : ℝ) := by positivity
      linarith
    have hl2_μ : ∑ r : ZMod M, |μ r - 1 / (M : ℝ)| ^ 2 ≤ ρ ^ (k / 2) := by
      have h1 : l2NormSq (Matrix.mulVec (C.conjTranspose ^ k) x0) =
          ∑ r : ZMod M, |μ r - 1 / (M : ℝ)| ^ 2 := by
        unfold l2NormSq
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hvec_eq r, Complex.norm_real, Real.norm_eq_abs]
      rw [← h1]
      have hb := hpow_bound hcop_c k x0 hx0_sum0
      have h2 := mul_le_mul_of_nonneg_left hl2_x0 (pow_nonneg (le_of_lt hρ_pos) (k / 2))
      linarith
    have hcs : (∑ r : ZMod M, |μ r - 1 / (M : ℝ)|) ^ 2 ≤ (M : ℝ) * ∑ r : ZMod M, |μ r - 1 / (M : ℝ)| ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod M))
        (fun _ => (1 : ℝ)) (fun r => |μ r - 1 / (M : ℝ)|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one] at h
      exact h
    have htv_sq : (totalVariationUnif M μ) ^ 2 ≤ ((M : ℝ) / 4) * ρ ^ (k / 2) := by
      unfold totalVariationUnif
      rw [mul_pow]
      have h1 := mul_le_mul_of_nonneg_left hl2_μ (le_of_lt hMpos_r)
      nlinarith
    have htv_lin : totalVariationUnif M μ ≤ (Real.sqrt (M : ℝ) / 2) * (Real.sqrt ρ) ^ (k / 2) := by
      have hrhs_nn : 0 ≤ (Real.sqrt (M : ℝ) / 2) * (Real.sqrt ρ) ^ (k / 2) := by positivity
      have hrhs_sq : ((Real.sqrt (M : ℝ) / 2) * (Real.sqrt ρ) ^ (k / 2)) ^ 2 =
          ((M : ℝ) / 4) * ρ ^ (k / 2) := by
        rw [mul_pow, div_pow, Real.sq_sqrt (le_of_lt hMpos_r), ← pow_mul, mul_comm (k / 2) 2,
          pow_mul, Real.sq_sqrt (le_of_lt hρ_pos)]; ring
      have hle_sq : (totalVariationUnif M μ) ^ 2 ≤
          ((Real.sqrt (M : ℝ) / 2) * (Real.sqrt ρ) ^ (k / 2)) ^ 2 := by
        rwa [hrhs_sq]
      exact le_of_sq_le_sq hle_sq hrhs_nn
    exact ⟨htv_sq, htv_lin⟩
  have hlockB : ∀ d : ℕ, 1 < d → d ∣ M → d ∣ c.natAbs → ∀ k : ℕ,
      1 - 1 / (d : ℝ) ≤ totalVariationUnif M (detResidueDist p M c 0 k) := by
    intro d hd1 hdM hdc k
    have hd_pos : 0 < d := by omega
    have hd_odd : d % 2 = 1 := by
      rcases hdM with ⟨q, hq⟩
      have hm := congrArg (· % 2) hq
      rw [hM, Nat.mul_mod] at hm
      rcases Nat.mod_two_eq_zero_or_one d with h0 | h1
      · rw [h0, zero_mul, Nat.zero_mod] at hm; omega
      · exact h1
    have hdcZ : (d : ℤ) ∣ c := Int.natCast_dvd.2 hdc
    let S : Finset (ZMod M) := Finset.univ.filter (fun r : ZMod M => d ∣ r.val)
    have hsupp : ∀ r : ZMod M, r ∉ S → detResidueDist p M c 0 k r = 0 := fun r hr => by
      have hndvd : ¬ (d ∣ r.val) := by simpa [S] using hr
      unfold detResidueDist
      have hzero : ∀ t ∈ Finset.range (2 ^ k),
          (if ((accelIter p c k (0 + (M : ℤ) * (t : ℤ))).1 : ZMod M) = r then (1 : ℝ) else 0) = 0 := fun t _ => by
        have hdiv0 : (d : ℤ) ∣ 0 + (M : ℤ) * (t : ℤ) := by
          rw [zero_add]
          exact dvd_mul_of_dvd_left (Int.ofNat_dvd.2 hdM) _
        have hdivk : (d : ℤ) ∣ (accelIter p c k (0 + (M : ℤ) * (t : ℤ))).1 :=
          accelIter_dvd_of_dvd_b24 hd_odd hp hc hdcZ k _ hdiv0
        have hne : ((accelIter p c k (0 + (M : ℤ) * (t : ℤ))).1 : ZMod M) ≠ r := by
          intro heq
          have hdiff : ((M : ℤ)) ∣ ((accelIter p c k (0 + (M : ℤ) * (t : ℤ))).1 - (r.val : ℤ)) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast; rw [heq, ZMod.natCast_zmod_val, sub_self]
          have hd_diff : (d : ℤ) ∣ ((accelIter p c k (0 + (M : ℤ) * (t : ℤ))).1 - (r.val : ℤ)) :=
            dvd_trans (Int.ofNat_dvd.2 hdM) hdiff
          have hd_rval : (d : ℤ) ∣ (r.val : ℤ) := by
            have := dvd_sub hdivk hd_diff
            simpa using this
          exact hndvd (Int.ofNat_dvd.1 hd_rval)
        simp only [hne, ↓reduceIte]
      rw [Finset.sum_eq_zero hzero, mul_zero]
    rcases hdM with ⟨q, hq⟩
    have hScard : S.card = q := by
      have hbij : S = (Finset.range q).image (fun j => ((d * j : ℕ) : ZMod M)) := by
        ext r
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨j, hj⟩
          have hjlt : j < q := by
            have hlt : d * j < d * q := by rw [← hj, ← hq]; exact r.val_lt
            exact Nat.lt_of_mul_lt_mul_left hlt
          refine ⟨j, hjlt, ?_⟩
          rw [← hj, ZMod.natCast_zmod_val]
        · rintro ⟨j, hj, rfl⟩
          have hlt : d * j < M := by rw [hq]; exact Nat.mul_lt_mul_of_pos_left hj hd_pos
          rw [ZMod.val_natCast_of_lt hlt]
          exact dvd_mul_right d j
      rw [hbij, Finset.card_image_of_injOn]
      · exact Finset.card_range q
      · intro j1 hj1 j2 hj2 heq
        have hlt1 : d * j1 < M := by rw [hq]; exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.1 hj1) hd_pos
        have hlt2 : d * j2 < M := by rw [hq]; exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.1 hj2) hd_pos
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
        exact Nat.eq_of_mul_eq_mul_left hd_pos hv
    have hsum1 := (universal_all_odd_prime_exact_deterministic_two_pow_k_joint_equidistribution_bridge
      p M hp hM c hc 0 k).2.1.2.2
    let μ := detResidueDist p M c 0 k
    have hsplit_sum : ∑ r : ZMod M, |μ r - 1 / (M : ℝ)| =
        (∑ r ∈ S, |μ r - 1 / (M : ℝ)|) + ∑ r ∈ Finset.univ \ S, |μ r - 1 / (M : ℝ)| := by
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
    have hμS : ∑ r ∈ S, μ r = 1 := by
      have htot : ∑ r : ZMod M, μ r = (∑ r ∈ S, μ r) + ∑ r ∈ Finset.univ \ S, μ r := by
        rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
      have h0 : ∑ r ∈ Finset.univ \ S, μ r = 0 :=
        Finset.sum_eq_zero fun r hr => hsupp r (Finset.mem_sdiff.1 hr).2
      linarith
    have hpart1 : 1 - (S.card : ℝ) / (M : ℝ) ≤ ∑ r ∈ S, |μ r - 1 / (M : ℝ)| := by
      calc
        1 - (S.card : ℝ) / (M : ℝ) = (∑ r ∈ S, μ r) - ∑ r ∈ S, (1 / (M : ℝ)) := by
            rw [hμS, Finset.sum_const, nsmul_eq_mul]; ring
        _ = ∑ r ∈ S, (μ r - 1 / (M : ℝ)) := (Finset.sum_sub_distrib _ _).symm
        _ ≤ ∑ r ∈ S, |μ r - 1 / (M : ℝ)| := Finset.sum_le_sum fun r _ => le_abs_self _
    have hpart2 : ∑ r ∈ Finset.univ \ S, |μ r - 1 / (M : ℝ)| = 1 - (S.card : ℝ) / (M : ℝ) := by
      have hpt : ∀ r ∈ Finset.univ \ S, |μ r - 1 / (M : ℝ)| = 1 / (M : ℝ) := fun r hr => by
        dsimp only [μ]
        rw [hsupp r (Finset.mem_sdiff.1 hr).2, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, ZMod.card, nsmul_eq_mul]
      have hle : S.card ≤ M := by
        have := Finset.card_le_univ S; rwa [ZMod.card] at this
      rw [Nat.cast_sub hle]
      field_simp [ne_of_gt hMpos_r]
    have hratio : (S.card : ℝ) / (M : ℝ) = 1 / (d : ℝ) := by
      rw [hScard, hq, Nat.cast_mul]
      have hdne : (d : ℝ) ≠ 0 := by positivity
      have hqne : (q : ℝ) ≠ 0 := by
        have hq0 : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; exact NeZero.ne M hq
        exact Nat.cast_ne_zero.2 hq0
      field_simp [hdne, hqne]
    unfold totalVariationUnif
    change 1 - 1 / (d : ℝ) ≤ (1 / 2) * ∑ r : ZMod M, |μ r - 1 / (M : ℝ)|
    rw [hratio] at hpart1 hpart2
    rw [hsplit_sum, hpart2]
    linarith [hpart1]
  exact ⟨⟨hρ_pos, hρ_lt⟩, hpow_bound, htv_mix, hlockB⟩

/-! ## §6. Unified Phase 25 Pillar 3 Batch 24 Master Theorem & Concrete Benchmarks -/

/-- **§6: Phase 25 Pillar 3 Batch 24 Master Theorem (`[KV3]` + `[KW3A]` + `[KX3B]` + `[KY3C]`)**.

Unifies ALL five pillars of Batch 24 plus concrete Collatz, Lock A, and Lock B instantiations:
1. **Concrete Collatz `(p = 3, L = 2, M = 5, c = 1)` Zero-Lock `k = 3` Floquet Contraction**
   at `(φ₀, φ₁, φ₂) = (1, -1, 1)` (`s₃ = 4 / 5`, strict `< 1` `L²(π_3)` contraction);
2. **Concrete Lock A `(p = 7, L = 2, M = 3, c = 1, r = 1)` Sharp Converse**
   (`Q(ω²) Q(ω) f₁ = f₄`, `Q(ω⁴) Q(ω²) Q(ω) f₁ = f₈`, exact `L²(π_7)` norm `= 3`!);
3. **Concrete Collatz `3x + 1` Deterministic Exponential TV Mixing on `ZMod 5`**
   (`TV(μ_{r₀}^{(k)}, Unif_5) ≤ (√5 / 2) (√ρ_5)^{⌊k/2⌋}` for ALL `r₀ : ℤ`, `k : ℕ`);
4. **Concrete Lock B Non-Mixing Falsification Witnesses**:
   - `B_3(-5)` (`3x - 5`) on `ZMod 35`: `TV(μ_0^{(k)}, Unif_{35}) ≥ 4 / 5` for ALL `k : ℕ`;
   - `3x + 11` on `ZMod 11`: `TV(μ_0^{(k)}, Unif_{11}) ≥ 10 / 11` for ALL `k : ℕ`! -/
theorem universal_all_prime_zero_lock_three_step_poincare_fourier_parallelogram_and_deterministic_bridge_master :
    -- (1) Concrete Collatz (p = 3, L = 2, M = 5, c = 1) zero-lock k = 3 contraction at (1, -1, 1)
    (∃ γ : ℝ, γ < 1 ∧ ∀ f : Fin 2 × ZMod 5 → ℂ,
      l2PiNormSq 3 2 5 (Matrix.mulVec (markovOpQMat 3 2 5 1 1 *
        markovOpQMat 3 2 5 1 (-1) * markovOpQMat 3 2 5 1 1) f) ≤ γ * l2PiNormSq 3 2 5 f) ∧
    -- (2) Concrete Lock A (p = 7, L = 2, M = 3, c = 1) exact k = 2 & k = 3 norm-1 sharp converse
    (let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (3 : ℂ))
     l2PiNormSq 7 2 3 (lockAFourierMode 2 3 1) = 3 ∧
     l2PiNormSq 7 2 3 (Matrix.mulVec (markovOpQMat 7 2 3 1 (ω ^ 2) * markovOpQMat 7 2 3 1 ω)
       (lockAFourierMode 2 3 1)) = 3 ∧
     l2PiNormSq 7 2 3 (Matrix.mulVec (markovOpQMat 7 2 3 1 (ω ^ 4) *
       markovOpQMat 7 2 3 1 (ω ^ 2) * markovOpQMat 7 2 3 1 ω) (lockAFourierMode 2 3 1)) = 3) ∧
    -- (3) Concrete Collatz 3x + 1 deterministic exponential TV mixing on ZMod 5 for ALL r₀, k
    (let ρ5 : ℝ := 1 / (1 + (1 / 2) * (Real.sin (Real.pi / (5 : ℝ))) ^ 2)
     0 < ρ5 ∧ ρ5 < 1 ∧
     ∀ (r₀ : ℤ) (k : ℕ),
       totalVariationUnif 5 (detResidueDist 3 5 1 r₀ k) ≤
         (Real.sqrt 5 / 2) * (Real.sqrt ρ5) ^ (k / 2)) ∧
    -- (4) Concrete Lock B non-mixing falsification: B_3(-5) mod 35 (≥ 4/5) & 3x + 11 mod 11 (≥ 10/11)
    ((∀ k : ℕ, (4 / 5 : ℝ) ≤ totalVariationUnif 35 (detResidueDist 3 35 (-5) 0 k)) ∧
     (∀ k : ℕ, (10 / 11 : ℝ) ≤ totalVariationUnif 11 (detResidueDist 3 11 11 0 k))) := by
  -- (1) Collatz (3, 2, 5, 1) at (1, -1, 1)
  have h1 : ∃ γ : ℝ, γ < 1 ∧ ∀ f : Fin 2 × ZMod 5 → ℂ,
      l2PiNormSq 3 2 5 (Matrix.mulVec (markovOpQMat 3 2 5 1 1 *
        markovOpQMat 3 2 5 1 (-1) * markovOpQMat 3 2 5 1 1) f) ≤ γ * l2PiNormSq 3 2 5 f := by
    have hmain := universal_all_prime_zero_lock_three_step_l2pi_poincare 3 2 5
      (by norm_num) (by norm_num) (by decide) 1 1 (-1) 1 (by simp) (by simp) (by simp)
    have hneq : ((-1 : ℂ) * star (1 : ℂ)) ^ 2 ≠ (1 : ℂ) * star (-1 : ℂ) := by
      simp only [star_one, star_neg, mul_one, mul_neg]
      norm_num
    rcases hmain.2.2.1 hneq with ⟨_, _, _, hlt, hbd⟩
    exact ⟨_, hlt, hbd⟩
  -- (2) Lock A (7, 2, 3, 1, r = 1)
  have h2 :
      let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (3 : ℂ))
      l2PiNormSq 7 2 3 (lockAFourierMode 2 3 1) = 3 ∧
      l2PiNormSq 7 2 3 (Matrix.mulVec (markovOpQMat 7 2 3 1 (ω ^ 2) * markovOpQMat 7 2 3 1 ω)
        (lockAFourierMode 2 3 1)) = 3 ∧
      l2PiNormSq 7 2 3 (Matrix.mulVec (markovOpQMat 7 2 3 1 (ω ^ 4) *
        markovOpQMat 7 2 3 1 (ω ^ 2) * markovOpQMat 7 2 3 1 ω) (lockAFourierMode 2 3 1)) = 3 := by
    have hmain := universal_lockA_geometric_doubling_sharp_converse 7 2 3
      (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) 1
    dsimp only at hmain ⊢
    have hnorm : l2PiNormSq 7 2 3 (lockAFourierMode 2 3 1) = 3 := by
      simpa using hmain.1.1
    have hk2 : l2PiNormSq 7 2 3 (Matrix.mulVec (markovOpQMat 7 2 3 1
        (Complex.exp (2 * Real.pi * Complex.I / (3 : ℂ)) ^ 2) *
        markovOpQMat 7 2 3 1 (Complex.exp (2 * Real.pi * Complex.I / (3 : ℂ))))
        (lockAFourierMode 2 3 1)) = 3 := by
      simpa [hnorm] using hmain.2.2.1.2
    have hk3 : l2PiNormSq 7 2 3 (Matrix.mulVec (markovOpQMat 7 2 3 1
        (Complex.exp (2 * Real.pi * Complex.I / (3 : ℂ)) ^ 4) *
        markovOpQMat 7 2 3 1 (Complex.exp (2 * Real.pi * Complex.I / (3 : ℂ)) ^ 2) *
        markovOpQMat 7 2 3 1 (Complex.exp (2 * Real.pi * Complex.I / (3 : ℂ))))
        (lockAFourierMode 2 3 1)) = 3 := by
      simpa [hnorm] using hmain.2.2.2.2.2
    exact ⟨hnorm, hk2, hk3⟩
  -- (3) Collatz 3x + 1 TV mixing on ZMod 5
  have h3 :
      let ρ5 : ℝ := 1 / (1 + (1 / 2) * (Real.sin (Real.pi / (5 : ℝ))) ^ 2)
      0 < ρ5 ∧ ρ5 < 1 ∧
      ∀ (r₀ : ℤ) (k : ℕ),
        totalVariationUnif 5 (detResidueDist 3 5 1 r₀ k) ≤
          (Real.sqrt 5 / 2) * (Real.sqrt ρ5) ^ (k / 2) := by
    have hmain := universal_all_odd_prime_deterministic_tv_exponential_mixing_and_lockB_nonmixing
      3 5 (by decide) (by decide) (by norm_num) (by decide) 1 (by decide)
    exact ⟨hmain.1.1, hmain.1.2, fun r₀ k => (hmain.2.2.1 (by decide) r₀ k).2⟩
  -- (4) Lock B non-mixing: B_3(-5) mod 35 (≥ 4/5) & 3x + 11 mod 11 (≥ 10/11)
  have h4a : ∀ k : ℕ, (4 / 5 : ℝ) ≤ totalVariationUnif 35 (detResidueDist 3 35 (-5) 0 k) := fun k => by
    have hmain := universal_all_odd_prime_deterministic_tv_exponential_mixing_and_lockB_nonmixing
      3 35 (by decide) (by decide) (by norm_num) (by decide) (-5) (by decide)
    have h := hmain.2.2.2 5 (by norm_num) (by decide) (by decide) k
    norm_num at h
    exact h
  have h4b : ∀ k : ℕ, (10 / 11 : ℝ) ≤ totalVariationUnif 11 (detResidueDist 3 11 11 0 k) := fun k => by
    have hmain := universal_all_odd_prime_deterministic_tv_exponential_mixing_and_lockB_nonmixing
      3 11 (by decide) (by decide) (by norm_num) (by decide) 11 (by decide)
    have h := hmain.2.2.2 11 (by norm_num) (by decide) (by decide) k
    norm_num at h
    exact h
  exact ⟨h1, h2, h3, ⟨h4a, h4b⟩⟩

end UniversalAllPrimeZeroLockThreeStepL2PiPoincareFourierParallelogramAndDeterministicTwoAdicBridge

end
