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
# Universal All-Prime Weighted Markov `L²(π_p)` Poincaré, Schur-Test Fiber Contraction,
# and Base-`2^L` Dyadic Super-Poincaré Converse to Stage 544

Phase 25 Pillar 3 (Batch 20, Reports `[KF3]` + `[KG3]` + `[KH3]`++): 100% pure-theory,
standalone Lean 4.36 formalization delivering the **direct quantitative `L²(π_p)` converse** to
Stage 544's fixed-step Følner amenability obstruction on the true weighted `L · M`-state
Syracuse Markov chain `Q_{p, L, M, c}(φ)` across ALL `p ≥ 2`, ALL fiber lengths `L ≥ 2`
(including `L = ord_p(2)` for every odd prime `p ≥ 3`, primitive root or not!), ALL odd `M ≥ 3`
with `gcd(M, 2 p) = 1`, ALL coprime `c : ℤ`, and ALL `L' ≥ 1`:

1. **Exact Geometric Stationary Law & `k`-Step Trajectory-Space Markov-Variance Identity
   (`§1`, `[KG3A]`)**:
   - Closed-form geometric weights `v_r(j) = (p / (p + 1))^j`, normalization
     `Z = (p + 1)(1 - (p / (p + 1))^L)`, fiber stationary law `π_u(j) = v_r(j) / Z`, and
     universal `(k, L)`-independent stationary odd-transition ratio `(π_u(0) / π_u(k)) p_R(k) = 1 / (p + 1)`.
   - Exact row stochasticity, stationarity `π Q(1) = π`, `L²(π)` contraction for all unit `φ`,
     and exact `k`-step trajectory-space Markov-variance identity.
2. **Universal `L`-Independent `k = 4` `1D_n` Poincaré & `3`-Line Schur-Test Fiber Contraction
   (`§2`, `[KG3B]` Part 1 + `[KH3A]`)**:
   - `L`-independent `k = 4` `V_⊥` bound `√(1 - (2 p (1 - 2 p / (p + 1)³) / (p + 1)⁴) sin²(π / M))`
     holding EVEN when `M ∣ (2^L - 1)` AND EVEN at Mechanism A locked `q ∣ (p - 1)`!
   - `3`-line Schur-test `L`-step fiber contraction (NO square root!):
     `‖G_L(ω)^L‖_{L²(π_u)} ≤ 1 - (2 / (p + 1)) (p / (p + 1))^L sin²(π / L')`,
     yielding a zero-loss `V_0 ⊥ V_⊥` `3D_{ξ = 0, η ≠ 0}` bound at `k = 4 L`.
3. **Sharper `L`-Independent `k = 4` `2D/3D_{ξ ≠ 0}` Markov-Variance Theorem & Exact Lock A
   Converse (`§3`, `[KH3B]`++)**:
   - Combining `4`-step `A_k` vs `B_k` variance (`ε ≥ 1/7`) with `3`-step `R_0 R_0 R_k` vs `R_1 D R_k`
     orthogonality (`ε ≤ 1/7`) proves for ALL `p ≥ 3` and `gcd(M, 2 p (p - 1)) = 1` (EVEN when
     `M ∣ (2^L - 1)`!):
     `‖Q(φ₃) Q(φ₂) Q(φ₁) Q(φ₀)‖_{L²(π)} ≤ √(1 - (2 p (1 - 2 p / (p + 1)³) / (7 (p + 1)⁴)) sin²(π / M))`
     `≤ √(1 - (2 (p - 1) / ((2 p + 1) (p + 1)⁴)) sin²(π / M))` (`1.36×`–`O(p)` sharper than `[KH3B]`!).
   - Exact Mechanism A locked converse: whenever `q ∣ gcd(M, p - 1)` (`q ≥ 2`), an explicit
     nonzero unit-norm mode satisfies `‖Q(φ_{k-1}) ⋯ Q(φ₀) f‖_{L²(π)} = ‖f‖_{L²(π)}` for ALL `k ≥ 0`.
4. **Complete `1D + 2D + 3D` Base-`2^L` Dyadic Super-Poincaré Trilogy Directly on `Q_{p, L, M, c}`
   (`§4`, `[KF3]` + `[KG3B]` Part 2 + NEW `2D/3D_{ξ ≠ 0}` Super-Poincaré)**:
   - Whenever `gcd(M, 2^L - 1) = 1` (automatic for all Mersenne primes `p = 3, 7, 31, ...`!) and
     `M < (2^L)^{r - 1}` (`k = L r + 1`), proves ALL THREE `1D_n`, `3D_{ξ = 0, η ≠ 0}`, AND
     `2D_{z ≠ 0} / 3D_{ξ ≠ 0}` Base-`2^L` Dyadic Super-Poincaré contractions directly on
     `Q_{p, L, M, c}^{L r + 1}`, matching the universal `1 - Ω(M^{-log₂((p + 1) / p)} / log M)`
     decay exponent!
-/

@[expose] public section

namespace UniversalAllPrimeWeightedMarkovL2PiPoincareSchurFiberAndBaseTwoPowLDyadicSuperPoincare

/-! ## §0. Weighted Markov Operator `Q_{p, L, M, c}(φ)`, Stationary Law `π_p`, and Trajectories -/

/-- Geometric right-Perron weight `v_r(j) = (p / (p + 1))^j`. -/
noncomputable def geomWeight (p j : ℕ) : ℝ :=
  ((p : ℝ) / ((p : ℝ) + 1)) ^ j

/-- Normalization constant `Z(p, L) = ∑_{j < L} (p / (p + 1))^j = (p + 1)(1 - (p / (p + 1))^L)`. -/
noncomputable def geomNormZ (p L : ℕ) : ℝ :=
  ∑ j : Fin L, geomWeight p j.val

/-- Stationary fiber probability distribution `π_u(j) = v_r(j) / Z(p, L)`. -/
noncomputable def piFiber (p L : ℕ) (j : Fin L) : ℝ :=
  geomWeight p j.val / geomNormZ p L

/-- Product stationary probability distribution `π(j, n) = π_u(j) / M` on `Fin L × ZMod M`. -/
noncomputable def piState (p L M : ℕ) (x : Fin L × ZMod M) : ℝ :=
  piFiber p L x.1 / (M : ℝ)

/-- Squared `L²(π)` norm on `Fin L × ZMod M → ℂ`. -/
noncomputable def l2PiSqNorm (p L M : ℕ) [NeZero L] [NeZero M] (f : Fin L × ZMod M → ℂ) : ℝ :=
  ∑ x : Fin L × ZMod M, piState p L M x * ‖f x‖ ^ 2

/-- `L²(π)` norm on `Fin L × ZMod M → ℂ`. -/
noncomputable def l2PiNorm (p L M : ℕ) [NeZero L] [NeZero M] (f : Fin L × ZMod M → ℂ) : ℝ :=
  Real.sqrt (l2PiSqNorm p L M f)

/-- Squared fiber `L²(π_u)` norm on `Fin L → ℂ`. -/
noncomputable def fiberL2PiSqNorm (p L : ℕ) [NeZero L] (g : Fin L → ℂ) : ℝ :=
  ∑ j : Fin L, piFiber p L j * ‖g j‖ ^ 2

/-- Fiber `L²(π_u)` norm on `Fin L → ℂ`. -/
noncomputable def fiberL2PiNorm (p L : ℕ) [NeZero L] (g : Fin L → ℂ) : ℝ :=
  Real.sqrt (fiberL2PiSqNorm p L g)

/-- Fiberwise zero-mean subspace `V_⊥ ⊂ L²(π)` (`∀ j, ∑_n f(j, n) = 0`). -/
def IsFiberZeroMean {L M : ℕ} [NeZero M] (f : Fin L × ZMod M → ℂ) : Prop :=
  ∀ j : Fin L, ∑ n : ZMod M, f (j, n) = 0

/-- Additive Fourier character `e_r(n) = exp(2π i (r n).val / M)`. -/
noncomputable def charMod (M : ℕ) [NeZero M] (r n : ZMod M) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (((r * n).val : ℕ) : ℂ) / (M : ℂ))

/-- Unified `3D` phase `φ_t(ξ, η) = exp(2π i ((2^t ξ mod M)/M + η/L'))`. -/
noncomputable def threeDimPhase (M L' : ℕ) [NeZero M] [NeZero L']
    (ξ : ZMod M) (η : ZMod L') (t : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    (((((2 ^ t : ℕ) : ZMod M) * ξ).val : ℂ) / (M : ℂ) + (η.val : ℂ) / (L' : ℂ)))

/-- Single-step fiber transition destination for branch `b : Option (Fin L)` (`none` = `D`, `some k` = `R_k`). -/
def stepFiberNext (L : ℕ) [NeZero L] (j : Fin L) (b : Option (Fin L)) : Fin L :=
  if j.val = 0 then
    match b with
    | none => ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩
    | some k => k
  else
    match b with
    | none => ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
    | some _ => j

/-- Single-step transition probability `P(j, b)` (`none` = `D`, `some k` = `R_k`). -/
noncomputable def stepProb (p L : ℕ) (j : Fin L) (b : Option (Fin L)) : ℝ :=
  if j.val = 0 then
    match b with
    | none => geomWeight p L
    | some k => (1 / ((p : ℝ) + 1)) * geomWeight p k.val
  else
    match b with
    | none => 1
    | some _ => 0

/-- Single-step state transition `(j, n) ↦ (j', n')` under branch `b : Option (Fin L)`. -/
def stepNext (p L M : ℕ) [NeZero L] [NeZero M] (c : ℤ)
    (x : Fin L × ZMod M) (b : Option (Fin L)) : Fin L × ZMod M :=
  if x.1.val = 0 then
    match b with
    | none => (⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩, 2 * x.2)
    | some k => (k, (p : ZMod M)⁻¹ * (2 * x.2 - (c : ZMod M)))
  else
    match b with
    | none => (⟨x.1.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) x.1.isLt⟩, 2 * x.2)
    | some _ => x

/-- Single-step unit phase factor (`φ` on odd transitions `R_k` from fiber `0`, `1` otherwise). -/
def stepPhase {L : ℕ} (j : Fin L) (φ : ℂ) (b : Option (Fin L)) : ℂ :=
  if j.val = 0 then
    match b with
    | none => 1
    | some _ => φ
  else 1

/-- Weighted twisted Markov operator `Q_{p, L, M, c}(φ)` on `Fin L × ZMod M → ℂ`. -/
noncomputable def markovOp (p L M : ℕ) [NeZero L] [NeZero M] (c : ℤ) (φ : ℂ)
    (f : Fin L × ZMod M → ℂ) (x : Fin L × ZMod M) : ℂ :=
  ∑ b : Option (Fin L), (stepProb p L x.1 b : ℂ) * stepPhase x.1 φ b * f (stepNext p L M c x b)

/-- General `k`-step product `Q(φ_{k-1}) ⋯ Q(φ_0)` of twisted weighted Markov operators. -/
noncomputable def kStepMarkovOp (p L M : ℕ) [NeZero L] [NeZero M] (c : ℤ) :
    ∀ {k : ℕ}, (Fin k → ℂ) → (Fin L × ZMod M → ℂ) → (Fin L × ZMod M → ℂ)
  | 0, _, f => f
  | _ + 1, φ, f =>
      markovOp p L M c (φ (Fin.last _)) (kStepMarkovOp p L M c (fun t => φ t.castSucc) f)

/-- `k`-step trajectory endpoint starting from `x` along branch sequence `γ : Fin k → Option (Fin L)`. -/
def pathEnd (p L M : ℕ) [NeZero L] [NeZero M] (c : ℤ) :
    ∀ {k : ℕ}, (Fin L × ZMod M) → (Fin k → Option (Fin L)) → (Fin L × ZMod M)
  | 0, x, _ => x
  | _ + 1, x, γ =>
      pathEnd p L M c (stepNext p L M c x (γ (Fin.last _))) (fun t => γ t.castSucc)

/-- `k`-step trajectory probability starting from fiber `j` along `γ : Fin k → Option (Fin L)`. -/
noncomputable def pathProb (p L : ℕ) [NeZero L] :
    ∀ {k : ℕ}, Fin L → (Fin k → Option (Fin L)) → ℝ
  | 0, _, _ => 1
  | _ + 1, j, γ =>
      stepProb p L j (γ (Fin.last _)) *
        pathProb p L (stepFiberNext L j (γ (Fin.last _))) (fun t => γ t.castSucc)

/-- `k`-step trajectory accumulated phase along `γ : Fin k → Option (Fin L)`. -/
def pathPhase {L : ℕ} [NeZero L] :
    ∀ {k : ℕ}, Fin L → (Fin k → ℂ) → (Fin k → Option (Fin L)) → ℂ
  | 0, _, _, _ => 1
  | _ + 1, j, φ, γ =>
      stepPhase j (φ (Fin.last _)) (γ (Fin.last _)) *
        pathPhase (stepFiberNext L j (γ (Fin.last _)))
          (fun t => φ t.castSucc) (fun t => γ t.castSucc)

/-- Twisted `L × L` fiber operator `G_L(ω)` acting on `Fin L → ℂ` (constant in `n ∈ ZMod M`). -/
noncomputable def fiberOp (p L : ℕ) [NeZero L] (ω : ℂ) (g : Fin L → ℂ) (j : Fin L) : ℂ :=
  ∑ b : Option (Fin L), (stepProb p L j b : ℂ) * stepPhase j ω b * g (stepFiberNext L j b)

/-- `k`-th iterate `G_L(ω)^k` of the twisted fiber operator. -/
noncomputable def kStepFiberOp (p L : ℕ) [NeZero L] (ω : ℂ) : ℕ → (Fin L → ℂ) → (Fin L → ℂ)
  | 0, g => g
  | k + 1, g => fiberOp p L ω (kStepFiberOp p L ω k g)

/-- Base-`B` pair-difference sine-squared sum `∑_{0 ≤ a < b < r} sin²(π (B^b - B^a) m / M)`. -/
noncomputable def baseDyadicSinSqSum (B r M m : ℕ) : ℝ :=
  ∑ a : Fin r, ∑ b : Fin r,
    if a < b then
      (Real.sin (Real.pi * (((B ^ (b : ℕ) - B ^ (a : ℕ)) * m : ℕ) : ℝ) / (M : ℝ))) ^ 2
    else 0

/-! ### Private Algebraic, Stationary-Law, Trajectory-Variance, and Fourier Helpers -/

private theorem geomWeight_pos_b20 {p : ℕ} (hp : 1 ≤ p) (j : ℕ) :
    0 < geomWeight p j := by
  unfold geomWeight
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  positivity

private theorem geomWeight_lt_one_b20 {p : ℕ} (hp : 1 ≤ p) {j : ℕ} (hj : 1 ≤ j) :
    geomWeight p j < 1 := by
  unfold geomWeight
  have hlt : (p : ℝ) / ((p : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hnn : 0 ≤ (p : ℝ) / ((p : ℝ) + 1) := by positivity
  have h1 : ((p : ℝ) / ((p : ℝ) + 1)) ^ j < (1 : ℝ) ^ j :=
    pow_lt_pow_left₀ hlt hnn (by omega)
  simpa using h1

private theorem geomNormZ_eq_b20 (p L : ℕ) :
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

private theorem geomNormZ_pos_b20 {p L : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L) :
    0 < geomNormZ p L := by
  rw [geomNormZ_eq_b20]
  have hlt := geomWeight_lt_one_b20 hp hL
  have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  nlinarith

private theorem piFiber_pos_b20 {p L : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L) (j : Fin L) :
    0 < piFiber p L j :=
  div_pos (geomWeight_pos_b20 hp j.val) (geomNormZ_pos_b20 hp hL)

private theorem piState_pos_b20 {p L M : ℕ} [NeZero M] (hp : 1 ≤ p) (hL : 1 ≤ L)
    (x : Fin L × ZMod M) :
    0 < piState p L M x :=
  div_pos (piFiber_pos_b20 hp hL x.1) (Nat.cast_pos.2 (NeZero.pos M))

private theorem sum_piFiber_eq_one_b20 {p L : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L) :
    ∑ j : Fin L, piFiber p L j = 1 := by
  unfold piFiber
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  exact mul_inv_cancel₀ (ne_of_gt (geomNormZ_pos_b20 hp hL))

private theorem sum_piState_eq_one_b20 {p L M : ℕ} [NeZero M] (hp : 1 ≤ p) (hL : 1 ≤ L) :
    ∑ x : Fin L × ZMod M, piState p L M x = 1 := by
  rw [Fintype.sum_prod_type]
  unfold piState
  simp_rw [Finset.sum_const, Finset.card_univ, ZMod.card M, nsmul_eq_mul]
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have hterm : ∀ j : Fin L, (M : ℝ) * (piFiber p L j / (M : ℝ)) = piFiber p L j := fun j => by
    field_simp [hMne]
  simp_rw [hterm]
  exact sum_piFiber_eq_one_b20 hp hL

private theorem l2PiSqNorm_nonneg_b20 {p L M : ℕ} [NeZero L] [NeZero M]
    (hp : 1 ≤ p) (f : Fin L × ZMod M → ℂ) :
    0 ≤ l2PiSqNorm p L M f :=
  Finset.sum_nonneg fun x _ =>
    mul_nonneg (le_of_lt (piState_pos_b20 hp (NeZero.pos L) x)) (sq_nonneg _)

private theorem l2PiNorm_nonneg_b20 (p L M : ℕ) [NeZero L] [NeZero M]
    (f : Fin L × ZMod M → ℂ) :
    0 ≤ l2PiNorm p L M f :=
  Real.sqrt_nonneg _

private theorem l2PiNorm_sq_b20 {p L M : ℕ} [NeZero L] [NeZero M]
    (hp : 1 ≤ p) (f : Fin L × ZMod M → ℂ) :
    l2PiNorm p L M f ^ 2 = l2PiSqNorm p L M f :=
  Real.sq_sqrt (l2PiSqNorm_nonneg_b20 hp f)

private theorem l2PiNorm_le_of_sq_b20 {p L M : ℕ} [NeZero L] [NeZero M]
    {f g : Fin L × ZMod M → ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : l2PiSqNorm p L M g ≤ c ^ 2 * l2PiSqNorm p L M f) :
    l2PiNorm p L M g ≤ c * l2PiNorm p L M f := by
  unfold l2PiNorm
  calc
    Real.sqrt (l2PiSqNorm p L M g) ≤ Real.sqrt (c ^ 2 * l2PiSqNorm p L M f) :=
      Real.sqrt_le_sqrt h
    _ = Real.sqrt (c ^ 2) * Real.sqrt (l2PiSqNorm p L M f) := Real.sqrt_mul (sq_nonneg c) _
    _ = c * Real.sqrt (l2PiSqNorm p L M f) := by rw [Real.sqrt_sq hc]

private theorem l2PiNorm_le_sqrt_of_sq_b20 {p L M : ℕ} [NeZero L] [NeZero M]
    {f g : Fin L × ZMod M → ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : l2PiSqNorm p L M g ≤ c * l2PiSqNorm p L M f) :
    l2PiNorm p L M g ≤ Real.sqrt c * l2PiNorm p L M f :=
  l2PiNorm_le_of_sq_b20 (Real.sqrt_nonneg c) (by rwa [Real.sq_sqrt hc])

private theorem fiberL2PiSqNorm_nonneg_b20 {p L : ℕ} [NeZero L] (hp : 1 ≤ p) (g : Fin L → ℂ) :
    0 ≤ fiberL2PiSqNorm p L g :=
  Finset.sum_nonneg fun j _ =>
    mul_nonneg (le_of_lt (piFiber_pos_b20 hp (NeZero.pos L) j)) (sq_nonneg _)

private theorem stepProb_nonneg_b20 (p L : ℕ) (j : Fin L) (b : Option (Fin L)) :
    0 ≤ stepProb p L j b := by
  unfold stepProb
  by_cases h0 : j.val = 0
  · simp only [h0, ↓reduceIte]
    cases b with
    | none => unfold geomWeight; positivity
    | some k => unfold geomWeight; positivity
  · simp only [h0, ↓reduceIte]
    cases b <;> norm_num

private theorem sum_stepProb_eq_one_b20 (p L : ℕ) (j : Fin L) :
    ∑ b : Option (Fin L), stepProb p L j b = 1 := by
  rw [Fintype.sum_option]
  unfold stepProb
  by_cases h0 : j.val = 0
  · simp only [h0, ↓reduceIte]
    rw [← Finset.mul_sum]
    have hZ : ∑ k : Fin L, geomWeight p k.val = ((p : ℝ) + 1) * (1 - geomWeight p L) :=
      geomNormZ_eq_b20 p L
    rw [hZ]
    have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hp1]; ring
  · simp [h0]

private theorem norm_stepPhase_b20 {L : ℕ} (j : Fin L) {φ : ℂ} (hφ : ‖φ‖ = 1) (b : Option (Fin L)) :
    ‖stepPhase j φ b‖ = 1 := by
  unfold stepPhase
  by_cases h0 : j.val = 0
  · simp only [h0, ↓reduceIte]
    cases b with
    | none => exact norm_one
    | some _ => exact hφ
  · simp only [h0, ↓reduceIte, norm_one]

private theorem stepNext_fst_eq_b20 (p L M : ℕ) [NeZero L] [NeZero M] (c : ℤ)
    (x : Fin L × ZMod M) (b : Option (Fin L)) :
    (stepNext p L M c x b).1 = stepFiberNext L x.1 b := by
  unfold stepNext stepFiberNext
  by_cases h0 : x.1.val = 0 <;> simp only [h0, ↓reduceIte] <;> cases b <;> rfl

private theorem norm_sq_eq_mul_star_re_b20 (z : ℂ) :
    ‖z‖ ^ 2 = (z * star z).re := by
  have h1 : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  rw [h1, Complex.ofReal_re]

private theorem norm_sub_sq_complex_b20 (z w : ℂ) :
    ‖z - w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * (z * star w).re := by
  rw [norm_sq_eq_mul_star_re_b20 (z - w), norm_sq_eq_mul_star_re_b20 z,
    norm_sq_eq_mul_star_re_b20 w]
  have hre : (w * star z).re = (z * star w).re := by
    have hst : star (z * star w) = w * star z := by
      rw [star_mul, star_star, mul_comm]
    rw [← hst, Complex.star_def, Complex.conj_re]
  have hexp : (z - w) * star (z - w) = z * star z - z * star w - w * star z + w * star w := by
    rw [star_sub]; ring
  rw [hexp, Complex.add_re, Complex.sub_re, Complex.sub_re, hre]
  ring

private theorem pairwise_norm_identity_complex_b20 {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (z : ι → ℂ) :
    (∑ i, w i) * (∑ i, w i * ‖z i‖ ^ 2) - ‖∑ i, (w i : ℂ) * z i‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ i, ∑ j, w i * w j * ‖z i - z j‖ ^ 2 := by
  have hcross :
      ‖∑ i, (w i : ℂ) * z i‖ ^ 2 =
        ∑ i, ∑ j, w i * w j * (z i * star (z j)).re := by
    rw [norm_sq_eq_mul_star_re_b20, star_sum, Finset.sum_mul]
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
    rw [norm_sub_sq_complex_b20]; ring
  rw [hrhs]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 :
      ∑ i, ∑ j, w i * w j * ‖z i‖ ^ 2 = (∑ j, w j) * (∑ i, w i * ‖z i‖ ^ 2) := by
    have hstep : ∀ i, ∑ j, w i * w j * ‖z i‖ ^ 2 = (w i * ‖z i‖ ^ 2) * ∑ j, w j := fun i => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hstep, ← Finset.sum_mul]; ring
  have h2 :
      ∑ i, ∑ j, w i * w j * ‖z j‖ ^ 2 = (∑ i, w i) * (∑ j, w j * ‖z j‖ ^ 2) := by
    have hstep : ∀ i, ∑ j, w i * w j * ‖z j‖ ^ 2 = w i * ∑ j, w j * ‖z j‖ ^ 2 := fun i => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hstep, ← Finset.sum_mul]
  rw [h1, h2, ← hcross]
  ring

private theorem weighted_two_point_centroid_b20 {a b : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b)
    (hab : 0 < a + b) (z u v : ℂ) :
    (a * b / (a + b)) * ‖u - v‖ ^ 2 ≤ a * ‖z - u‖ ^ 2 + b * ‖z - v‖ ^ 2 := by
  let w : Bool → ℝ := fun t => if t then a else b
  let y : Bool → ℂ := fun t => if t then z - u else z - v
  have hid := pairwise_norm_identity_complex_b20 w y
  have hsum : ∑ t : Bool, w t = a + b := by simp [w]
  have h1 : ∑ t : Bool, w t * ‖y t‖ ^ 2 = a * ‖z - u‖ ^ 2 + b * ‖z - v‖ ^ 2 := by
    simp [w, y]
  have hdiff1 : ‖(z - u) - (z - v)‖ ^ 2 = ‖u - v‖ ^ 2 := by
    have heq : (z - u) - (z - v) = -(u - v) := by ring
    rw [heq, norm_neg]
  have hdiff2 : ‖(z - v) - (z - u)‖ ^ 2 = ‖u - v‖ ^ 2 := by
    have heq : (z - v) - (z - u) = u - v := by ring
    rw [heq]
  have hrhs : (1 / 2 : ℝ) * ∑ i : Bool, ∑ j : Bool, w i * w j * ‖y i - y j‖ ^ 2 =
      a * b * ‖u - v‖ ^ 2 := by
    simp only [Fintype.sum_bool, w, y, Bool.false_eq_true, ↓reduceIte, sub_self, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add,
      hdiff1, hdiff2]
    ring
  rw [hsum, h1, hrhs] at hid
  have hnn : 0 ≤ ‖∑ i : Bool, (w i : ℂ) * y i‖ ^ 2 := sq_nonneg _
  have hle : a * b * ‖u - v‖ ^ 2 ≤ (a + b) * (a * ‖z - u‖ ^ 2 + b * ‖z - v‖ ^ 2) := by linarith
  have hdiv : a * b * ‖u - v‖ ^ 2 / (a + b) ≤ a * ‖z - u‖ ^ 2 + b * ‖z - v‖ ^ 2 := by
    rwa [div_le_iff₀ hab, mul_comm (a * ‖z - u‖ ^ 2 + b * ‖z - v‖ ^ 2)]
  have hrew : a * b * ‖u - v‖ ^ 2 / (a + b) = (a * b / (a + b)) * ‖u - v‖ ^ 2 := by ring
  linarith

private theorem unweighted_centroid_complex_b20 {r : ℕ} (z : ℂ) (v : Fin r → ℂ) :
    (∑ a : Fin r, ∑ b : Fin r, if a < b then ‖v a - v b‖ ^ 2 else 0) ≤
      (r : ℝ) * ∑ a : Fin r, ‖z - v a‖ ^ 2 := by
  have hid := pairwise_norm_identity_complex_b20 (fun _ : Fin r => (1 : ℝ)) (fun a => z - v a)
  have hsum : ∑ _ : Fin r, (1 : ℝ) = (r : ℝ) := by simp
  have hdiff : ∀ a b : Fin r, ‖(z - v a) - (z - v b)‖ ^ 2 = ‖v a - v b‖ ^ 2 := fun a b => by
    have : (z - v a) - (z - v b) = -(v a - v b) := by ring
    rw [this, norm_neg]
  simp_rw [hsum, one_mul, hdiff] at hid
  have hhalf :
      (1 / 2 : ℝ) * ∑ a : Fin r, ∑ b : Fin r, ‖v a - v b‖ ^ 2 =
        ∑ a : Fin r, ∑ b : Fin r, if a < b then ‖v a - v b‖ ^ 2 else 0 := by
    have hsplit :
        ∑ a : Fin r, ∑ b : Fin r, ‖v a - v b‖ ^ 2 =
          (∑ a : Fin r, ∑ b : Fin r, if a < b then ‖v a - v b‖ ^ 2 else 0) +
          (∑ a : Fin r, ∑ b : Fin r, if b < a then ‖v a - v b‖ ^ 2 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rcases lt_trichotomy a b with hlt | heq | hgt
      · have hnot : ¬ b < a := not_lt_of_gt hlt
        simp only [hlt, hnot, ↓reduceIte, add_zero]
      · subst heq; simp
      · have hnot : ¬ a < b := not_lt_of_gt hgt
        simp only [hnot, hgt, ↓reduceIte, zero_add]
    have hswap :
        ∑ a : Fin r, ∑ b : Fin r, (if b < a then ‖v a - v b‖ ^ 2 else 0) =
          ∑ a : Fin r, ∑ b : Fin r, (if a < b then ‖v a - v b‖ ^ 2 else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases h : a < b
      · simp only [h, ↓reduceIte, norm_sub_rev]
      · simp only [h, ↓reduceIte]
    rw [hsplit, hswap]; ring
  rw [hhalf] at hid
  have hnn : 0 ≤ ‖∑ i : Fin r, ((1 : ℝ) : ℂ) * (z - v i)‖ ^ 2 := sq_nonneg _
  linarith

/-! ### Exact Stationarity `π Q(1) = π` & General `k`-Step Trajectory-Space Markov-Variance -/

private theorem isUnit_natCast_of_coprime_b20 {a M : ℕ} [NeZero M] (hcop : Nat.Coprime a M) :
    IsUnit (a : ZMod M) :=
  (ZMod.isUnit_iff_coprime a M).2 hcop

private theorem isUnit_intCast_of_coprime_b20 {c : ℤ} {M : ℕ} [NeZero M]
    (hcop : Nat.Coprime c.natAbs M) :
    IsUnit (c : ZMod M) := by
  rcases Int.natAbs_eq c with hc | hc
  · have hcast : (c : ZMod M) = ((c.natAbs : ℕ) : ZMod M) := by
      conv_lhs => rw [hc]
      simp
    rw [hcast]
    exact isUnit_natCast_of_coprime_b20 hcop
  · have hcast : (c : ZMod M) = -((c.natAbs : ℕ) : ZMod M) := by
      conv_lhs => rw [hc]
      simp
    rw [hcast]
    exact (isUnit_natCast_of_coprime_b20 hcop).neg

private theorem isUnit_inv_zmod_b20 {M : ℕ} [NeZero M] {x : ZMod M} (hx : IsUnit x) :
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

private def affineEquiv_b20 {M : ℕ} [NeZero M] (u : (ZMod M)ˣ) (b : ZMod M) :
    ZMod M ≃ ZMod M where
  toFun x := (u : ZMod M) * x + b
  invFun x := ((u⁻¹ : (ZMod M)ˣ) : ZMod M) * (x - b)
  left_inv x := by dsimp only; rw [add_sub_cancel_right, ← mul_assoc, Units.inv_mul, one_mul]
  right_inv x := by dsimp only; rw [← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel]

private theorem affineEquiv_b20_apply {M : ℕ} [NeZero M] (u : (ZMod M)ˣ) (b x : ZMod M) :
    affineEquiv_b20 u b x = (u : ZMod M) * x + b := rfl

private theorem sum_zmod_doubling_b20 {M : ℕ} [NeZero M] (hcop2 : Nat.Coprime 2 M)
    {α : Type*} [AddCommMonoid α] (g : ZMod M → α) :
    ∑ n : ZMod M, g (2 * n) = ∑ n : ZMod M, g n := by
  have hu2 : IsUnit (2 : ZMod M) := by
    simpa using isUnit_natCast_of_coprime_b20 (a := 2) hcop2
  let e : ZMod M ≃ ZMod M := affineEquiv_b20 hu2.unit 0
  have he : ∀ n : ZMod M, 2 * n = e n := fun n => by
    dsimp only [e]; rw [affineEquiv_b20_apply, IsUnit.unit_spec, add_zero]
  simp_rw [he]
  exact Fintype.sum_equiv e (fun n => g (e n)) g (fun _ => rfl)

private theorem sum_zmod_oddBranch_b20 {p M : ℕ} [NeZero M] (hcop : Nat.Coprime M (2 * p)) (c : ℤ)
    {α : Type*} [AddCommMonoid α] (g : ZMod M → α) :
    ∑ n : ZMod M, g ((p : ZMod M)⁻¹ * (2 * n - (c : ZMod M))) = ∑ n : ZMod M, g n := by
  have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop).1.symm
  have hcopp : Nat.Coprime p M := (Nat.coprime_mul_iff_right.1 hcop).2.symm
  have hu2 : IsUnit (2 : ZMod M) := by
    simpa using isUnit_natCast_of_coprime_b20 (a := 2) hcop2
  have hup : IsUnit (p : ZMod M) := isUnit_natCast_of_coprime_b20 hcopp
  have ha : IsUnit ((p : ZMod M)⁻¹ * 2) := (isUnit_inv_zmod_b20 hup).mul hu2
  let e : ZMod M ≃ ZMod M := affineEquiv_b20 ha.unit (-((p : ZMod M)⁻¹ * (c : ZMod M)))
  have he : ∀ n : ZMod M, (p : ZMod M)⁻¹ * (2 * n - (c : ZMod M)) = e n := fun n => by
    dsimp only [e]; rw [affineEquiv_b20_apply, IsUnit.unit_spec]; ring
  simp_rw [he]
  exact Fintype.sum_equiv e (fun n => g (e n)) g (fun _ => rfl)

private theorem fiber_stationarity_real_b20 {p L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (g : Fin L → ℝ) :
    ∑ j : Fin L, piFiber p L j * ∑ b : Option (Fin L), stepProb p L j b * g (stepFiberNext L j b) =
      ∑ j : Fin L, piFiber p L j * g j := by
  have h0_lt : 0 < L := by omega
  let j0 : Fin L := ⟨0, h0_lt⟩
  let jLast : Fin L := ⟨L - 1, by omega⟩
  have hsplit :
      ∑ j : Fin L, piFiber p L j *
          ∑ b : Option (Fin L), stepProb p L j b * g (stepFiberNext L j b) =
        piFiber p L j0 *
          ∑ b : Option (Fin L), stepProb p L j0 b * g (stepFiberNext L j0 b) +
        ∑ j ∈ Finset.univ.erase j0, piFiber p L j *
          ∑ b : Option (Fin L), stepProb p L j b * g (stepFiberNext L j b) :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0)).symm
  rw [hsplit]
  have hzero_row :
      piFiber p L j0 * ∑ b : Option (Fin L), stepProb p L j0 b * g (stepFiberNext L j0 b) =
        piFiber p L j0 * (geomWeight p L * g jLast) +
        ∑ k : Fin L, (piFiber p L j0 * ((1 / ((p : ℝ) + 1)) * geomWeight p k.val)) * g k := by
    rw [Fintype.sum_option]
    have h0val : j0.val = 0 := rfl
    simp only [stepProb, stepFiberNext, h0val, ↓reduceIte]
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => by ring
  have hpos_row :
      ∑ j ∈ Finset.univ.erase j0, piFiber p L j *
          ∑ b : Option (Fin L), stepProb p L j b * g (stepFiberNext L j b) =
        ∑ k ∈ Finset.univ.erase jLast,
          (((p : ℝ) / ((p : ℝ) + 1)) * piFiber p L k) * g k := by
    have hterm : ∀ j ∈ Finset.univ.erase j0,
        piFiber p L j * ∑ b : Option (Fin L), stepProb p L j b * g (stepFiberNext L j b) =
          piFiber p L j * g ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ := by
      intro j hj
      have hjne : j ≠ j0 := (Finset.mem_erase.1 hj).1
      have hjv : j.val ≠ 0 := fun hz => hjne (Fin.ext hz)
      rw [Fintype.sum_option]
      simp [stepProb, stepFiberNext, hjv]
    rw [Finset.sum_congr rfl hterm]
    refine Finset.sum_bij
      (fun j hj => (⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ : Fin L))
      (fun j hj => ?_) (fun j1 hj1 j2 hj2 heq => ?_) (fun k hk => ?_) (fun j hj => ?_)
    · refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
      intro heq
      have hval : j.val - 1 = L - 1 := congrArg Fin.val heq
      have hjlt : j.val < L := j.isLt
      have hjne : j ≠ j0 := (Finset.mem_erase.1 hj).1
      have hjv : j.val ≠ 0 := fun hz => hjne (Fin.ext hz)
      omega
    · have hval : j1.val - 1 = j2.val - 1 := congrArg Fin.val heq
      have hj1ne : j1 ≠ j0 := (Finset.mem_erase.1 hj1).1
      have hj2ne : j2 ≠ j0 := (Finset.mem_erase.1 hj2).1
      have h1 : j1.val ≠ 0 := fun hz => hj1ne (Fin.ext hz)
      have h2 : j2.val ≠ 0 := fun hz => hj2ne (Fin.ext hz)
      exact Fin.ext (by omega)
    · have hkne : k ≠ jLast := (Finset.mem_erase.1 hk).1
      have hklt : k.val < L - 1 := by
        have hlt := k.isLt
        have hne : k.val ≠ L - 1 := fun hz => hkne (Fin.ext hz)
        omega
      refine ⟨⟨k.val + 1, by omega⟩, Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩, ?_⟩
      · intro h0; have := congrArg Fin.val h0; dsimp only [j0] at this; omega
      · exact Fin.ext (by dsimp only; omega)
    · have hjne : j ≠ j0 := (Finset.mem_erase.1 hj).1
      have hjv : j.val ≠ 0 := fun hz => hjne (Fin.ext hz)
      have hpi : piFiber p L j = ((p : ℝ) / ((p : ℝ) + 1)) *
          piFiber p L ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ := by
        unfold piFiber geomWeight
        have hj1 : j.val = (j.val - 1) + 1 := by omega
        conv_lhs => rw [hj1, pow_succ]
        ring
      rw [hpi]
  rw [hzero_row, hpos_row]
  have hpi0_k : ∀ k : Fin L,
      piFiber p L j0 * ((1 / ((p : ℝ) + 1)) * geomWeight p k.val) =
        (1 / ((p : ℝ) + 1)) * piFiber p L k := fun k => by
    unfold piFiber geomWeight
    simp only [j0, pow_zero]
    ring
  simp_rw [hpi0_k]
  have hlast_term : piFiber p L j0 * (geomWeight p L * g jLast) =
      (((p : ℝ) / ((p : ℝ) + 1)) * piFiber p L jLast) * g jLast := by
    unfold piFiber geomWeight
    have hL1 : L = (L - 1) + 1 := by omega
    have hpow : ((p : ℝ) / ((p : ℝ) + 1)) ^ L =
        ((p : ℝ) / ((p : ℝ) + 1)) ^ (L - 1) * ((p : ℝ) / ((p : ℝ) + 1)) := by
      conv_lhs => rw [hL1]
      exact pow_succ _ _
    simp only [j0, jLast, pow_zero]
    rw [hpow]
    ring
  rw [hlast_term]
  have hmerge :
      (((p : ℝ) / ((p : ℝ) + 1)) * piFiber p L jLast) * g jLast +
          ∑ k ∈ Finset.univ.erase jLast, (((p : ℝ) / ((p : ℝ) + 1)) * piFiber p L k) * g k =
        ∑ k : Fin L, (((p : ℝ) / ((p : ℝ) + 1)) * piFiber p L k) * g k :=
    Finset.add_sum_erase Finset.univ (fun k => (((p : ℝ) / ((p : ℝ) + 1)) * piFiber p L k) * g k)
      (Finset.mem_univ jLast)
  have hadd_total :
      (((p : ℝ) / ((p : ℝ) + 1)) * piFiber p L jLast) * g jLast +
          ∑ k : Fin L, ((1 / ((p : ℝ) + 1)) * piFiber p L k) * g k +
          ∑ k ∈ Finset.univ.erase jLast, (((p : ℝ) / ((p : ℝ) + 1)) * piFiber p L k) * g k =
        (∑ k : Fin L, (((p : ℝ) / ((p : ℝ) + 1)) * piFiber p L k) * g k) +
          ∑ k : Fin L, ((1 / ((p : ℝ) + 1)) * piFiber p L k) * g k := by
    linarith [hmerge]
  rw [hadd_total, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  have h1 : ((p : ℝ) / ((p : ℝ) + 1)) + (1 / ((p : ℝ) + 1)) = 1 := by
    field_simp [hp1]
  calc
    ((p : ℝ) / ((p : ℝ) + 1)) * piFiber p L k * g k +
        (1 / ((p : ℝ) + 1)) * piFiber p L k * g k =
        (((p : ℝ) / ((p : ℝ) + 1)) + (1 / ((p : ℝ) + 1))) * (piFiber p L k * g k) := by ring
    _ = piFiber p L k * g k := by rw [h1, one_mul]

private theorem state_stationarity_real_b20 {p L M : ℕ} [NeZero L] [NeZero M]
    (hL : 2 ≤ L) (hcop : Nat.Coprime M (2 * p)) (c : ℤ) (g : Fin L × ZMod M → ℝ) :
    ∑ x : Fin L × ZMod M, piState p L M x *
        ∑ b : Option (Fin L), stepProb p L x.1 b * g (stepNext p L M c x b) =
      ∑ x : Fin L × ZMod M, piState p L M x * g x := by
  have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop).1.symm
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  let G : Fin L → ℝ := fun j => (∑ n : ZMod M, g (j, n)) / (M : ℝ)
  have hstep : ∀ j : Fin L,
      ∑ n : ZMod M, piState p L M (j, n) *
          ∑ b : Option (Fin L), stepProb p L j b * g (stepNext p L M c (j, n) b) =
        piFiber p L j * ∑ b : Option (Fin L), stepProb p L j b * G (stepFiberNext L j b) := by
    intro j
    have hpull :
        ∑ n : ZMod M, piState p L M (j, n) *
            ∑ b : Option (Fin L), stepProb p L j b * g (stepNext p L M c (j, n) b) =
          (piFiber p L j / (M : ℝ)) *
            ∑ b : Option (Fin L), stepProb p L j b *
              ∑ n : ZMod M, g (stepNext p L M c (j, n) b) := by
      unfold piState
      dsimp only
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
    rw [hpull]
    have hinner : ∀ b : Option (Fin L),
        stepProb p L j b * ∑ n : ZMod M, g (stepNext p L M c (j, n) b) =
          stepProb p L j b * ∑ n : ZMod M, g (stepFiberNext L j b, n) := by
      intro b
      by_cases h0 : j.val = 0
      · cases b with
        | none =>
            simp only [stepNext, stepFiberNext, h0, ↓reduceIte]
            congr 1
            exact sum_zmod_doubling_b20 hcop2
              (fun m => g (⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.zero_lt_one⟩, m))
        | some k =>
            simp only [stepNext, stepFiberNext, h0, ↓reduceIte]
            congr 1
            exact sum_zmod_oddBranch_b20 hcop c (fun m => g (k, m))
      · cases b with
        | none =>
            simp only [stepNext, stepFiberNext, h0, ↓reduceIte]
            congr 1
            exact sum_zmod_doubling_b20 hcop2
              (fun m => g (⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩, m))
        | some k =>
            simp only [stepProb, h0, ↓reduceIte, zero_mul]
    simp_rw [hinner]
    dsimp only [G]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  simp_rw [hstep]
  rw [fiber_stationarity_real_b20 hL G]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [G]
  unfold piState
  dsimp only
  rw [← Finset.mul_sum]
  ring

private def pathSplitEquiv_b20 (L k : ℕ) :
    ((Fin k → Option (Fin L)) × Option (Fin L)) ≃ (Fin (k + 1) → Option (Fin L)) where
  toFun p := Fin.snoc p.1 p.2
  invFun γ := (fun t => γ t.castSucc, γ (Fin.last k))
  left_inv p := by
    ext t
    · simp [Fin.snoc_castSucc]
    · simp [Fin.snoc_last]
  right_inv γ := by
    funext t
    refine Fin.lastCases ?_ ?_ t
    · simp [Fin.snoc_last]
    · intro i; simp [Fin.snoc_castSucc]

private theorem pathSplitEquiv_b20_apply (L k : ℕ)
    (q : (Fin k → Option (Fin L)) × Option (Fin L)) :
    pathSplitEquiv_b20 L k q = Fin.snoc q.1 q.2 := rfl

private theorem pathProb_nonneg_b20 (p L : ℕ) [NeZero L] :
    ∀ {k : ℕ} (j : Fin L) (γ : Fin k → Option (Fin L)), 0 ≤ pathProb p L j γ
  | 0, _, _ => zero_le_one
  | _ + 1, j, _ =>
      mul_nonneg (stepProb_nonneg_b20 p L j _) (pathProb_nonneg_b20 p L _ _)

private theorem sum_pathProb_eq_one_b20 (p L : ℕ) [NeZero L] :
    ∀ {k : ℕ} (j : Fin L), ∑ γ : Fin k → Option (Fin L), pathProb p L j γ = 1
  | 0, _ => by simp [pathProb]
  | k + 1, j => by
      let e := pathSplitEquiv_b20 L k
      rw [← Fintype.sum_equiv e (fun q => pathProb p L j (e q)) (fun γ => pathProb p L j γ)
        (fun _ => rfl)]
      rw [Fintype.sum_prod_type_right]
      have hterm : ∀ b : Option (Fin L),
          ∑ γ : Fin k → Option (Fin L), pathProb p L j (e (γ, b)) =
            stepProb p L j b * ∑ γ : Fin k → Option (Fin L),
              pathProb p L (stepFiberNext L j b) γ := by
        intro b
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ _ => ?_
        dsimp only [pathProb, e]
        rw [pathSplitEquiv_b20_apply]
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
      simp_rw [hterm, sum_pathProb_eq_one_b20 p L, mul_one]
      exact sum_stepProb_eq_one_b20 p L j

private theorem norm_pathPhase_b20 {L : ℕ} [NeZero L] :
    ∀ {k : ℕ} (j : Fin L) {φ : Fin k → ℂ}, (∀ t, ‖φ t‖ = 1) →
      ∀ (γ : Fin k → Option (Fin L)), ‖pathPhase j φ γ‖ = 1
  | 0, _, _, _, _ => norm_one
  | _ + 1, j, φ, hφ, γ => by
      dsimp only [pathPhase]
      rw [norm_mul, norm_stepPhase_b20 j (hφ (Fin.last _)),
        norm_pathPhase_b20 _ (fun t => hφ t.castSucc), one_mul]

private theorem kStepMarkovOp_eq_sum_paths_b20 (p L M : ℕ) [NeZero L] [NeZero M] (c : ℤ) :
    ∀ {k : ℕ} (φ : Fin k → ℂ) (f : Fin L × ZMod M → ℂ) (x : Fin L × ZMod M),
      kStepMarkovOp p L M c φ f x =
        ∑ γ : Fin k → Option (Fin L),
          (pathProb p L x.1 γ : ℂ) * pathPhase x.1 φ γ * f (pathEnd p L M c x γ)
  | 0, _, _, _ => by simp [kStepMarkovOp, pathProb, pathPhase, pathEnd]
  | k + 1, φ, f, x => by
      let e := pathSplitEquiv_b20 L k
      rw [← Fintype.sum_equiv e
        (fun q => (pathProb p L x.1 (e q) : ℂ) * pathPhase x.1 φ (e q) * f (pathEnd p L M c x (e q)))
        (fun γ => (pathProb p L x.1 γ : ℂ) * pathPhase x.1 φ γ * f (pathEnd p L M c x γ))
        (fun _ => rfl)]
      rw [Fintype.sum_prod_type_right]
      dsimp only [kStepMarkovOp, markovOp]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [kStepMarkovOp_eq_sum_paths_b20 p L M c (fun t => φ t.castSucc) f (stepNext p L M c x b),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      dsimp only [pathProb, pathPhase, pathEnd, e]
      rw [pathSplitEquiv_b20_apply]
      simp only [Fin.snoc_last, Fin.snoc_castSucc, stepNext_fst_eq_b20]
      push_cast; ring

private theorem kStep_stationarity_real_b20 {p L M : ℕ} [NeZero L] [NeZero M]
    (hL : 2 ≤ L) (hcop : Nat.Coprime M (2 * p)) (c : ℤ) :
    ∀ {k : ℕ} (g : Fin L × ZMod M → ℝ),
      ∑ x : Fin L × ZMod M, piState p L M x *
          ∑ γ : Fin k → Option (Fin L), pathProb p L x.1 γ * g (pathEnd p L M c x γ) =
        ∑ x : Fin L × ZMod M, piState p L M x * g x
  | 0, g => by simp [pathProb, pathEnd]
  | k + 1, g => by
      let e := pathSplitEquiv_b20 L k
      have hsplit : ∀ x : Fin L × ZMod M,
          ∑ γ : Fin (k + 1) → Option (Fin L), pathProb p L x.1 γ * g (pathEnd p L M c x γ) =
            ∑ b : Option (Fin L), stepProb p L x.1 b *
              ∑ γ : Fin k → Option (Fin L),
                pathProb p L (stepNext p L M c x b).1 γ *
                  g (pathEnd p L M c (stepNext p L M c x b) γ) := by
        intro x
        rw [← Fintype.sum_equiv e
          (fun q => pathProb p L x.1 (e q) * g (pathEnd p L M c x (e q)))
          (fun γ => pathProb p L x.1 γ * g (pathEnd p L M c x γ)) (fun _ => rfl)]
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ _ => ?_
        dsimp only [pathProb, pathEnd, e]
        rw [pathSplitEquiv_b20_apply]
        simp only [Fin.snoc_last, Fin.snoc_castSucc, stepNext_fst_eq_b20]
        ring
      simp_rw [hsplit]
      rw [state_stationarity_real_b20 hL hcop c
        (fun y => ∑ γ : Fin k → Option (Fin L), pathProb p L y.1 γ * g (pathEnd p L M c y γ))]
      exact kStep_stationarity_real_b20 hL hcop c g

private theorem kStep_markov_variance_identity_b20 {p L M : ℕ} [NeZero L] [NeZero M]
    (hL : 2 ≤ L) (hcop : Nat.Coprime M (2 * p)) (c : ℤ)
    {k : ℕ} {φ : Fin k → ℂ} (hφ : ∀ t, ‖φ t‖ = 1) (f : Fin L × ZMod M → ℂ) :
    l2PiSqNorm p L M f - l2PiSqNorm p L M (kStepMarkovOp p L M c φ f) =
      (1 / 2 : ℝ) * ∑ x : Fin L × ZMod M, piState p L M x *
        ∑ γ₁ : Fin k → Option (Fin L), ∑ γ₂ : Fin k → Option (Fin L),
          pathProb p L x.1 γ₁ * pathProb p L x.1 γ₂ *
            ‖pathPhase x.1 φ γ₁ * f (pathEnd p L M c x γ₁) -
              pathPhase x.1 φ γ₂ * f (pathEnd p L M c x γ₂)‖ ^ 2 := by
  have hpt : ∀ x : Fin L × ZMod M,
      (∑ γ : Fin k → Option (Fin L), pathProb p L x.1 γ * ‖f (pathEnd p L M c x γ)‖ ^ 2) -
          ‖kStepMarkovOp p L M c φ f x‖ ^ 2 =
        (1 / 2 : ℝ) * ∑ γ₁ : Fin k → Option (Fin L), ∑ γ₂ : Fin k → Option (Fin L),
          pathProb p L x.1 γ₁ * pathProb p L x.1 γ₂ *
            ‖pathPhase x.1 φ γ₁ * f (pathEnd p L M c x γ₁) -
              pathPhase x.1 φ γ₂ * f (pathEnd p L M c x γ₂)‖ ^ 2 := by
    intro x
    have hid := pairwise_norm_identity_complex_b20 (fun γ => pathProb p L x.1 γ)
      (fun γ => pathPhase x.1 φ γ * f (pathEnd p L M c x γ))
    rw [sum_pathProb_eq_one_b20, one_mul] at hid
    have hnorm : ∀ γ : Fin k → Option (Fin L),
        ‖pathPhase x.1 φ γ * f (pathEnd p L M c x γ)‖ ^ 2 = ‖f (pathEnd p L M c x γ)‖ ^ 2 := by
      intro γ
      rw [norm_mul, norm_pathPhase_b20 x.1 hφ γ, one_mul]
    simp_rw [hnorm] at hid
    have hop : (∑ γ : Fin k → Option (Fin L),
        (pathProb p L x.1 γ : ℂ) * (pathPhase x.1 φ γ * f (pathEnd p L M c x γ))) =
        kStepMarkovOp p L M c φ f x := by
      rw [kStepMarkovOp_eq_sum_paths_b20]
      refine Finset.sum_congr rfl fun γ _ => by ring
    rw [hop] at hid
    exact hid
  have hsum :
      ∑ x : Fin L × ZMod M, piState p L M x *
          ((∑ γ : Fin k → Option (Fin L), pathProb p L x.1 γ * ‖f (pathEnd p L M c x γ)‖ ^ 2) -
            ‖kStepMarkovOp p L M c φ f x‖ ^ 2) =
        ∑ x : Fin L × ZMod M, piState p L M x *
          ((1 / 2 : ℝ) * ∑ γ₁ : Fin k → Option (Fin L), ∑ γ₂ : Fin k → Option (Fin L),
            pathProb p L x.1 γ₁ * pathProb p L x.1 γ₂ *
              ‖pathPhase x.1 φ γ₁ * f (pathEnd p L M c x γ₁) -
                pathPhase x.1 φ γ₂ * f (pathEnd p L M c x γ₂)‖ ^ 2) :=
    Finset.sum_congr rfl fun x _ => congrArg (piState p L M x * ·) (hpt x)
  simp_rw [mul_sub, Finset.sum_sub_distrib] at hsum
  have hstat := kStep_stationarity_real_b20 (k := k) hL hcop c (fun x => ‖f x‖ ^ 2)
  rw [hstat] at hsum
  have hrhs :
      ∑ x : Fin L × ZMod M, piState p L M x *
          ((1 / 2 : ℝ) * ∑ γ₁ : Fin k → Option (Fin L), ∑ γ₂ : Fin k → Option (Fin L),
            pathProb p L x.1 γ₁ * pathProb p L x.1 γ₂ *
              ‖pathPhase x.1 φ γ₁ * f (pathEnd p L M c x γ₁) -
                pathPhase x.1 φ γ₂ * f (pathEnd p L M c x γ₂)‖ ^ 2) =
        (1 / 2 : ℝ) * ∑ x : Fin L × ZMod M, piState p L M x *
          ∑ γ₁ : Fin k → Option (Fin L), ∑ γ₂ : Fin k → Option (Fin L),
            pathProb p L x.1 γ₁ * pathProb p L x.1 γ₂ *
              ‖pathPhase x.1 φ γ₁ * f (pathEnd p L M c x γ₁) -
                pathPhase x.1 φ γ₂ * f (pathEnd p L M c x γ₂)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hrhs] at hsum
  exact hsum

private theorem markovOp_contraction_b20 {p L M : ℕ} [NeZero L] [NeZero M]
    (hp : 1 ≤ p) (hL : 2 ≤ L) (hcop : Nat.Coprime M (2 * p)) (c : ℤ)
    {φ : ℂ} (hφ : ‖φ‖ = 1) (f : Fin L × ZMod M → ℂ) :
    l2PiSqNorm p L M (markovOp p L M c φ f) ≤ l2PiSqNorm p L M f := by
  have hid := kStep_markov_variance_identity_b20 hL hcop c (k := 1)
    (φ := fun _ : Fin 1 => φ) (fun _ => hφ) f
  have h1 : kStepMarkovOp p L M c (fun _ : Fin 1 => φ) f = markovOp p L M c φ f := rfl
  rw [h1] at hid
  have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ x : Fin L × ZMod M, piState p L M x *
      ∑ γ₁ : Fin 1 → Option (Fin L), ∑ γ₂ : Fin 1 → Option (Fin L),
        pathProb p L x.1 γ₁ * pathProb p L x.1 γ₂ *
          ‖pathPhase x.1 (fun _ : Fin 1 => φ) γ₁ * f (pathEnd p L M c x γ₁) -
            pathPhase x.1 (fun _ : Fin 1 => φ) γ₂ * f (pathEnd p L M c x γ₂)‖ ^ 2 := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ =>
      mul_nonneg (le_of_lt (piState_pos_b20 hp (by omega) x))
        (Finset.sum_nonneg fun γ₁ _ => Finset.sum_nonneg fun γ₂ _ =>
          mul_nonneg (mul_nonneg (pathProb_nonneg_b20 p L _ _) (pathProb_nonneg_b20 p L _ _))
            (sq_nonneg _)))
  linarith

private theorem kStepMarkovOp_le_prefix_b20 {p L M : ℕ} [NeZero L] [NeZero M]
    (hp : 1 ≤ p) (hL : 2 ≤ L) (hcop : Nat.Coprime M (2 * p)) (c : ℤ) :
    ∀ {k m : ℕ} (hmk : m ≤ k) (φ : Fin k → ℂ), (∀ t, ‖φ t‖ = 1) →
      ∀ f : Fin L × ZMod M → ℂ,
        l2PiSqNorm p L M (kStepMarkovOp p L M c φ f) ≤
          l2PiSqNorm p L M (kStepMarkovOp p L M c (fun t : Fin m => φ ⟨t.val, lt_of_lt_of_le t.isLt hmk⟩) f)
  | k, m, hmk, φ, hφ, f => by
      induction k with
      | zero =>
          have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmk
          subst hm0
          exact le_rfl
      | succ k ih =>
          by_cases hlt : m ≤ k
          · have h1 :
                l2PiSqNorm p L M (kStepMarkovOp p L M c φ f) ≤
                  l2PiSqNorm p L M (kStepMarkovOp p L M c (fun t : Fin k => φ t.castSucc) f) :=
              markovOp_contraction_b20 hp hL hcop c (hφ (Fin.last k)) _
            have h2 := ih hlt (fun t : Fin k => φ t.castSucc) (fun t => hφ t.castSucc)
            exact le_trans h1 h2
          · have hmeq : m = k + 1 := by omega
            subst hmeq
            exact le_rfl

private theorem kStepMarkovOp_const_add_b20 (p L M : ℕ) [NeZero L] [NeZero M] (c : ℤ) (ψ : ℂ) :
    ∀ (a b : ℕ) (f : Fin L × ZMod M → ℂ),
      kStepMarkovOp p L M c (fun _ : Fin (a + b) => ψ) f =
        kStepMarkovOp p L M c (fun _ : Fin b => ψ)
          (kStepMarkovOp p L M c (fun _ : Fin a => ψ) f)
  | _, 0, _ => rfl
  | a, b + 1, f => by
      dsimp only [kStepMarkovOp]
      exact congrArg (markovOp p L M c ψ) (kStepMarkovOp_const_add_b20 p L M c ψ a b f)

/-! ### Fourier Parseval, `3D` Phase Cancellation, and Trigonometric Helpers -/

private theorem norm_exp_two_pi_I_mul_real_b20 (x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))‖ = 1 := by
  have heq : 2 * Real.pi * Complex.I * (x : ℂ) = (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [heq]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

private theorem norm_threeDimPhase_b20 {M L' : ℕ} [NeZero M] [NeZero L']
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
  exact norm_exp_two_pi_I_mul_real_b20 _

private theorem exp_two_pi_I_zmod_eq_b20 {M : ℕ} [NeZero M] (x y : ℤ)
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
    rw [hxq]; field_simp [hMne]
  rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem threeDimPhase_mul_star_b20 {M L' : ℕ} [NeZero M] [NeZero L']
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
  simpa using exp_two_pi_I_zmod_eq_b20 _ _ hmod

private theorem norm_one_sub_exp_two_pi_I_b20 (x : ℝ) :
    ‖(1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))‖ ^ 2 =
      4 * (Real.sin (Real.pi * x)) ^ 2 := by
  have heq : 2 * Real.pi * Complex.I * (x : ℂ) = (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [heq, norm_sub_sq_complex_b20, norm_one, Complex.norm_exp_ofReal_mul_I]
  have hre : ((1 : ℂ) * star (Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I))).re =
      Real.cos (2 * Real.pi * x) := by
    rw [one_mul, Complex.star_def, Complex.conj_re, Complex.exp_ofReal_mul_I_re]
  rw [hre]
  have hcos : Real.cos (2 * Real.pi * x) = 1 - 2 * (Real.sin (Real.pi * x)) ^ 2 := by
    have h2 : 2 * Real.pi * x = 2 * (Real.pi * x) := by ring
    rw [h2, Real.cos_two_mul, Real.cos_sq']; ring
  rw [hcos]; ring

private theorem charMod_norm_b20 {M : ℕ} [NeZero M] (r n : ZMod M) :
    ‖charMod M r n‖ = 1 := by
  unfold charMod
  have hrew : 2 * Real.pi * Complex.I * (((r * n).val : ℕ) : ℂ) / (M : ℂ) =
      2 * Real.pi * Complex.I * Complex.ofReal ((((r * n).val : ℝ) / (M : ℝ))) := by
    simp only [Complex.ofReal_div, Complex.ofReal_natCast]; ring
  rw [hrew]
  exact norm_exp_two_pi_I_mul_real_b20 _

private theorem charMod_mul_add_b20 {M : ℕ} [NeZero M] (r n m : ZMod M) :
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
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
  simpa using exp_two_pi_I_zmod_eq_b20 _ _ hmod

private theorem charMod_add_freq_b20 {M : ℕ} [NeZero M] (r s n : ZMod M) :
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
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
  simpa using exp_two_pi_I_zmod_eq_b20 _ _ hmod

private theorem charMod_star_b20 {M : ℕ} [NeZero M] (r n : ZMod M) :
    star (charMod M r n) = charMod M (-r) n := by
  have h1 : charMod M r n * charMod M (-r) n = 1 := by
    rw [← charMod_add_freq_b20, add_neg_cancel]; simp [charMod]
  have h2 : charMod M r n * star (charMod M r n) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', charMod_norm_b20]; norm_num
  have hne : charMod M r n ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at h1; exact zero_ne_one h1
  exact mul_left_cancel₀ hne (h2.trans h1.symm)

private theorem charMod_sum_eq_b20 {M : ℕ} [NeZero M] (r : ZMod M) :
    ∑ n : ZMod M, charMod M r n = if r = 0 then (M : ℂ) else 0 := by
  by_cases hr : r = 0
  · subst hr; simp [charMod, ZMod.card M]
  · simp only [hr, ↓reduceIte]
    have hshift :
        charMod M r 1 * ∑ n : ZMod M, charMod M r n = ∑ n : ZMod M, charMod M r n := by
      rw [Finset.mul_sum]
      calc
        ∑ n : ZMod M, charMod M r 1 * charMod M r n =
            ∑ n : ZMod M, charMod M r (n + 1) := by
          refine Finset.sum_congr rfl fun n _ => ?_; rw [charMod_mul_add_b20, mul_comm]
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
        unfold charMod; rw [mul_one]; simp only [Complex.ofReal_div, Complex.ofReal_natCast]; ring_nf
      rw [hrew, norm_one_sub_exp_two_pi_I_b20] at hsq
      have hsin_pos : 0 < Real.sin (Real.pi * ((r.val : ℝ) / (M : ℝ))) := by
        apply Real.sin_pos_of_pos_of_lt_pi
        · have : (0 : ℝ) < (r.val : ℝ) := Nat.cast_pos.2 hrval_pos
          have : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (NeZero.pos M)
          positivity
        · have hlt : (r.val : ℝ) / (M : ℝ) < 1 := by
            rw [div_lt_one (Nat.cast_pos.2 (NeZero.pos M))]; exact_mod_cast hrval_lt
          nlinarith [Real.pi_pos]
      have : 0 < 4 * (Real.sin (Real.pi * ((r.val : ℝ) / (M : ℝ)))) ^ 2 := by positivity
      linarith
    have hsub : (charMod M r 1 - 1) * ∑ n : ZMod M, charMod M r n = 0 := by linear_combination hshift
    exact (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 hne1)

private noncomputable def dft_b20 {M : ℕ} [NeZero M] (f : ZMod M → ℂ) (r : ZMod M) : ℂ :=
  ∑ n : ZMod M, f n * star (charMod M r n)

private theorem dft_parseval_b20 {M : ℕ} [NeZero M] (f : ZMod M → ℂ) :
    ∑ r : ZMod M, ‖dft_b20 f r‖ ^ 2 = (M : ℝ) * ∑ n : ZMod M, ‖f n‖ ^ 2 := by
  have hC :
      ∑ r : ZMod M, (dft_b20 f r * star (dft_b20 f r)) =
        (M : ℂ) * ∑ n : ZMod M, f n * star (f n) := by
    have hexp :
        ∀ r : ZMod M,
          dft_b20 f r * star (dft_b20 f r) =
            ∑ n : ZMod M, ∑ m : ZMod M, (f n * star (f m)) * charMod M (m - n) r := by
      intro r
      unfold dft_b20
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [star_mul, star_star, charMod_star_b20]
      have hswap_neg : charMod M (-r) n = charMod M (-n) r := by
        unfold charMod; rw [show (-r) * n = (-n) * r by ring]
      have hswap_pos : charMod M r m = charMod M m r := by
        unfold charMod; rw [show r * m = m * r by ring]
      have hcomb : charMod M (-r) n * charMod M r m = charMod M (m - n) r := by
        rw [hswap_neg, hswap_pos, ← charMod_add_freq_b20]; congr 1; ring
      calc
        f n * charMod M (-r) n * (charMod M r m * star (f m)) =
            (f n * star (f m)) * (charMod M (-r) n * charMod M r m) := by ring
        _ = (f n * star (f m)) * charMod M (m - n) r := by rw [hcomb]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap :
        ∑ n : ZMod M, ∑ r : ZMod M, ∑ m : ZMod M, (f n * star (f m)) * charMod M (m - n) r =
          ∑ n : ZMod M, ∑ m : ZMod M, (f n * star (f m)) * ∑ r : ZMod M, charMod M (m - n) r := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
    rw [hswap]
    simp_rw [charMod_sum_eq_b20]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_eq_single n]
    · simp [mul_comm]
    · intro m _ hmn; simp [sub_ne_zero.2 hmn]
    · intro hn; exact absurd (Finset.mem_univ n) hn
  have hre := congrArg Complex.re hC
  rw [Complex.re_sum, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.re_sum] at hre
  simp_rw [← norm_sq_eq_mul_star_re_b20] at hre
  exact hre

private theorem dft_shift_b20 {M : ℕ} [NeZero M] (s : ZMod M) (f : ZMod M → ℂ) (r : ZMod M) :
    dft_b20 (fun n => f (n + s)) r = charMod M r s * dft_b20 f r := by
  unfold dft_b20
  rw [Finset.mul_sum]
  calc
    ∑ n : ZMod M, f (n + s) * star (charMod M r n) =
        ∑ n : ZMod M, f (n + s) * (charMod M r s * star (charMod M r (n + s))) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [charMod_mul_add_b20, star_mul]
      have hunit : charMod M r s * star (charMod M r s) = 1 := by
        rw [Complex.star_def, Complex.mul_conj', charMod_norm_b20]; norm_num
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
    _ = ∑ m : ZMod M, charMod M r s * (f m * star (charMod M r m)) :=
      Finset.sum_congr rfl fun m _ => by ring

private theorem shift_diff_fourier_b20 {M : ℕ} [NeZero M] (a_shift s_shift : ZMod M) (f : ZMod M → ℂ) :
    (M : ℝ) * ∑ n : ZMod M,
        ‖f n - Complex.exp (2 * Real.pi * Complex.I * ((a_shift.val : ℂ)) / (M : ℂ)) *
          f (n + s_shift)‖ ^ 2 =
      4 * ∑ r : ZMod M, ‖dft_b20 f r‖ ^ 2 *
        (Real.sin (Real.pi * (((a_shift + r * s_shift).val : ℕ) : ℝ) / (M : ℝ))) ^ 2 := by
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((a_shift.val : ℂ)) / (M : ℂ))
  rw [← dft_parseval_b20, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hdft :
      dft_b20 (fun n => f n - ω * f (n + s_shift)) r = (1 - ω * charMod M r s_shift) * dft_b20 f r := by
    have h1 : dft_b20 (fun n => f n - ω * f (n + s_shift)) r =
        dft_b20 f r - ω * dft_b20 (fun n => f (n + s_shift)) r := by
      unfold dft_b20
      simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rw [h1, dft_shift_b20]; ring
  rw [hdft, norm_mul, mul_pow]
  have hphase :
      ω * charMod M r s_shift =
        Complex.exp (2 * Real.pi * Complex.I *
          Complex.ofReal ((((a_shift + r * s_shift).val : ℝ) / (M : ℝ)))) := by
    unfold charMod
    dsimp only [ω]
    rw [← Complex.exp_add]
    have hadd :
        2 * Real.pi * Complex.I * (a_shift.val : ℂ) / (M : ℂ) +
          2 * Real.pi * Complex.I * (((r * s_shift).val : ℕ) : ℂ) / (M : ℂ) =
        2 * Real.pi * Complex.I * ((((a_shift.val + (r * s_shift).val : ℤ) : ℂ))) / (M : ℂ) := by
      push_cast; ring
    rw [hadd]
    have hmod :
        ((((a_shift.val + (r * s_shift).val : ℤ) : ZMod M))) =
          ((((a_shift + r * s_shift).val : ℤ) : ZMod M)) := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [exp_two_pi_I_zmod_eq_b20 _ _ hmod]
    congr 1
    simp only [Complex.ofReal_div, Complex.ofReal_natCast, Int.cast_natCast]; ring
  rw [hphase, norm_one_sub_exp_two_pi_I_b20]
  have harg : Real.pi * (((a_shift + r * s_shift).val : ℝ) / (M : ℝ)) =
      Real.pi * (((a_shift + r * s_shift).val : ℕ) : ℝ) / (M : ℝ) := by ring
  rw [harg]; ring

private theorem sin_sq_ge_sin_sq_pi_div_M_b20 {M : ℕ} [NeZero M] (hM : 2 ≤ M)
    {r : ℕ} (hr1 : 1 ≤ r) (hrM : r < M) :
    (Real.sin (Real.pi / (M : ℝ))) ^ 2 ≤ (Real.sin (Real.pi * (r : ℝ) / (M : ℝ))) ^ 2 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (NeZero.pos M)
  have hsin_nn : 0 ≤ Real.sin (Real.pi / (M : ℝ)) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hM)
    rw [div_le_iff₀ hMpos]; nlinarith [Real.pi_pos]
  by_cases hhalf : 2 * r ≤ M
  · have h1 : Real.pi / (M : ℝ) ≤ Real.pi * (r : ℝ) / (M : ℝ) := by
      have hr1r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      simpa using div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hr1r (le_of_lt Real.pi_pos)) (le_of_lt hMpos)
    have h2 : Real.pi * (r : ℝ) / (M : ℝ) ≤ Real.pi / 2 := by
      have h2r : (2 : ℝ) * (r : ℝ) ≤ (M : ℝ) := by exact_mod_cast hhalf
      rw [div_le_div_iff₀ hMpos (by norm_num : (0 : ℝ) < 2)]; nlinarith [Real.pi_pos]
    have hpiM_pos : 0 < Real.pi / (M : ℝ) := div_pos Real.pi_pos hMpos
    have hsin_le := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos, hpiM_pos]) h2 h1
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
      have hr1r : (1 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hr'1
      simpa using div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hr1r (le_of_lt Real.pi_pos)) (le_of_lt hMpos)
    have h2 : Real.pi * (r' : ℝ) / (M : ℝ) ≤ Real.pi / 2 := by
      have h2r : (2 : ℝ) * (r' : ℝ) ≤ (M : ℝ) := by exact_mod_cast hr'half
      rw [div_le_div_iff₀ hMpos (by norm_num : (0 : ℝ) < 2)]; nlinarith [Real.pi_pos]
    have hpiM_pos : 0 < Real.pi / (M : ℝ) := div_pos Real.pi_pos hMpos
    have hsin_le := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos, hpiM_pos]) h2 h1
    nlinarith

private theorem sin_sq_pi_div_M_le_three_fourths_b20 {M : ℕ} (hM : 3 ≤ M) :
    (Real.sin (Real.pi / (M : ℝ))) ^ 2 ≤ 3 / 4 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hle : Real.pi / (M : ℝ) ≤ Real.pi / 3 := by
    rw [div_le_div_iff₀ hMpos (by norm_num : (0 : ℝ) < 3)]; nlinarith [Real.pi_pos]
  have hpiM_pos : 0 < Real.pi / (M : ℝ) := div_pos Real.pi_pos hMpos
  have hsin_le := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos, hpiM_pos]) (by linarith [Real.pi_pos]) hle
  have hsin_nn : 0 ≤ Real.sin (Real.pi / (M : ℝ)) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    rw [div_le_iff₀ hMpos]; nlinarith [Real.pi_pos]
  have hsin3 : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
  have hsq : (Real.sin (Real.pi / (M : ℝ))) ^ 2 ≤ (Real.sqrt 3 / 2) ^ 2 := by
    rw [hsin3] at hsin_le; nlinarith
  have h34 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  linarith

/-! ### Explicit `4`-Step Path Pair `(A_k, B_k)` & `3`-Step Orthogonality Pair `(P_k, Q_k)` -/

private def path4A_b20 {L : ℕ} (hL : 2 ≤ L) (k : Fin L) : Fin 4 → Option (Fin L) :=
  fun t => match t.val with
    | 0 => some k
    | 1 => none
    | 2 => some ⟨1, by omega⟩
    | _ => some ⟨0, by omega⟩

private def path4B_b20 {L : ℕ} (hL : 2 ≤ L) (k : Fin L) : Fin 4 → Option (Fin L) :=
  fun t => match t.val with
    | 0 => some k
    | 1 => some ⟨0, by omega⟩
    | 2 => none
    | _ => some ⟨1, by omega⟩

private def path3A_b20 {L : ℕ} (hL : 2 ≤ L) (k : Fin L) : Fin 3 → Option (Fin L) :=
  fun t => match t.val with
    | 0 => some k
    | 1 => some ⟨0, by omega⟩
    | _ => some ⟨0, by omega⟩

private def path3B_b20 {L : ℕ} (hL : 2 ≤ L) (k : Fin L) : Fin 3 → Option (Fin L) :=
  fun t => match t.val with
    | 0 => some k
    | 1 => none
    | _ => some ⟨1, by omega⟩

private theorem path4A_prob_b20 {p L : ℕ} [NeZero L] (hL : 2 ≤ L) (k : Fin L) :
    pathProb p L ⟨0, by omega⟩ (path4A_b20 hL k) =
      ((p : ℝ) / ((p : ℝ) + 1) ^ 4) * geomWeight p k.val := by
  dsimp only [pathProb, path4A_b20, stepProb, stepFiberNext, Fin.last, Fin.castSucc, geomWeight]
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  norm_num; field_simp [hp1]

private theorem path4B_prob_b20 {p L : ℕ} [NeZero L] (hL : 2 ≤ L) (k : Fin L) :
    pathProb p L ⟨0, by omega⟩ (path4B_b20 hL k) =
      ((p : ℝ) / ((p : ℝ) + 1) ^ 4) * geomWeight p k.val := by
  dsimp only [pathProb, path4B_b20, stepProb, stepFiberNext, Fin.last, Fin.castSucc, geomWeight]
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  norm_num; field_simp [hp1]

private theorem path4A_phase_b20 {L : ℕ} [NeZero L] (hL : 2 ≤ L) (φ : Fin 4 → ℂ) (k : Fin L) :
    pathPhase ⟨0, by omega⟩ φ (path4A_b20 hL k) = φ 3 * φ 2 * φ 0 := by
  dsimp only [pathPhase, path4A_b20, stepPhase, stepFiberNext, Fin.last, Fin.castSucc]
  norm_num; ring

private theorem path4B_phase_b20 {L : ℕ} [NeZero L] (hL : 2 ≤ L) (φ : Fin 4 → ℂ) (k : Fin L) :
    pathPhase ⟨0, by omega⟩ φ (path4B_b20 hL k) = φ 3 * φ 1 * φ 0 := by
  dsimp only [pathPhase, path4B_b20, stepPhase, stepFiberNext, Fin.last, Fin.castSucc]
  norm_num; ring

private theorem path4A_end_b20 {p L M : ℕ} [NeZero L] [NeZero M] (hL : 2 ≤ L)
    (hup : IsUnit (p : ZMod M)) (c : ℤ) (k : Fin L) (n : ZMod M) :
    pathEnd p L M c (⟨0, by omega⟩, n) (path4A_b20 hL k) =
      (k, (p : ZMod M)⁻¹ ^ 3 * (16 * n - 8 * (c : ZMod M) - 4 * (p : ZMod M) * (c : ZMod M) -
        (p : ZMod M) ^ 2 * (c : ZMod M))) := by
  have hp_mul : (p : ZMod M)⁻¹ * (p : ZMod M) = 1 := ZMod.inv_mul_of_unit _ hup
  have h1 : (p : ZMod M)⁻¹ ^ 3 * (p : ZMod M) = (p : ZMod M)⁻¹ ^ 2 := by
    calc
      (p : ZMod M)⁻¹ ^ 3 * (p : ZMod M) = (p : ZMod M)⁻¹ ^ 2 * ((p : ZMod M)⁻¹ * (p : ZMod M)) := by ring
      _ = (p : ZMod M)⁻¹ ^ 2 := by rw [hp_mul, mul_one]
  have h2 : (p : ZMod M)⁻¹ ^ 3 * (p : ZMod M) ^ 2 = (p : ZMod M)⁻¹ := by
    calc
      (p : ZMod M)⁻¹ ^ 3 * (p : ZMod M) ^ 2 = (p : ZMod M)⁻¹ * ((p : ZMod M)⁻¹ * (p : ZMod M)) ^ 2 := by ring
      _ = (p : ZMod M)⁻¹ := by rw [hp_mul, one_pow, mul_one]
  dsimp only [pathEnd, path4A_b20, stepNext, Fin.last, Fin.castSucc]
  norm_num
  linear_combination 4 * (c : ZMod M) * h1 + (c : ZMod M) * h2

private theorem path4B_end_b20 {p L M : ℕ} [NeZero L] [NeZero M] (hL : 2 ≤ L)
    (hup : IsUnit (p : ZMod M)) (c : ℤ) (k : Fin L) (n : ZMod M) :
    pathEnd p L M c (⟨0, by omega⟩, n) (path4B_b20 hL k) =
      (k, (p : ZMod M)⁻¹ ^ 3 * (16 * n - 8 * (c : ZMod M) - 2 * (p : ZMod M) * (c : ZMod M) -
        (p : ZMod M) ^ 2 * (c : ZMod M))) := by
  have hp_mul : (p : ZMod M)⁻¹ * (p : ZMod M) = 1 := ZMod.inv_mul_of_unit _ hup
  have h1 : (p : ZMod M)⁻¹ ^ 3 * (p : ZMod M) = (p : ZMod M)⁻¹ ^ 2 := by
    calc
      (p : ZMod M)⁻¹ ^ 3 * (p : ZMod M) = (p : ZMod M)⁻¹ ^ 2 * ((p : ZMod M)⁻¹ * (p : ZMod M)) := by ring
      _ = (p : ZMod M)⁻¹ ^ 2 := by rw [hp_mul, mul_one]
  have h2 : (p : ZMod M)⁻¹ ^ 3 * (p : ZMod M) ^ 2 = (p : ZMod M)⁻¹ := by
    calc
      (p : ZMod M)⁻¹ ^ 3 * (p : ZMod M) ^ 2 = (p : ZMod M)⁻¹ * ((p : ZMod M)⁻¹ * (p : ZMod M)) ^ 2 := by ring
      _ = (p : ZMod M)⁻¹ := by rw [hp_mul, one_pow, mul_one]
  dsimp only [pathEnd, path4B_b20, stepNext, Fin.last, Fin.castSucc]
  norm_num
  linear_combination 2 * (c : ZMod M) * h1 + (c : ZMod M) * h2

private theorem path3A_prob_b20 {p L : ℕ} [NeZero L] (hL : 2 ≤ L) (k : Fin L) :
    pathProb p L ⟨0, by omega⟩ (path3A_b20 hL k) =
      (1 / ((p : ℝ) + 1) ^ 3) * geomWeight p k.val := by
  dsimp only [pathProb, path3A_b20, stepProb, stepFiberNext, Fin.last, Fin.castSucc, geomWeight]
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  norm_num; field_simp [hp1]

private theorem path3B_prob_b20 {p L : ℕ} [NeZero L] (hL : 2 ≤ L) (k : Fin L) :
    pathProb p L ⟨0, by omega⟩ (path3B_b20 hL k) =
      ((p : ℝ) / ((p : ℝ) + 1) ^ 3) * geomWeight p k.val := by
  dsimp only [pathProb, path3B_b20, stepProb, stepFiberNext, Fin.last, Fin.castSucc, geomWeight]
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  norm_num; field_simp [hp1]

private theorem path3A_end_b20 {p L M : ℕ} [NeZero L] [NeZero M] (hL : 2 ≤ L)
    (hup : IsUnit (p : ZMod M)) (c : ℤ) (k : Fin L) (n : ZMod M) :
    pathEnd p L M c (⟨0, by omega⟩, n) (path3A_b20 hL k) =
      (k, (p : ZMod M)⁻¹ ^ 3 * (8 * n - 4 * (c : ZMod M) - 2 * (p : ZMod M) * (c : ZMod M) -
        (p : ZMod M) ^ 2 * (c : ZMod M))) := by
  have hp_mul : (p : ZMod M)⁻¹ * (p : ZMod M) = 1 := ZMod.inv_mul_of_unit _ hup
  have h1 : (p : ZMod M)⁻¹ ^ 3 * (p : ZMod M) = (p : ZMod M)⁻¹ ^ 2 := by
    calc
      (p : ZMod M)⁻¹ ^ 3 * (p : ZMod M) = (p : ZMod M)⁻¹ ^ 2 * ((p : ZMod M)⁻¹ * (p : ZMod M)) := by ring
      _ = (p : ZMod M)⁻¹ ^ 2 := by rw [hp_mul, mul_one]
  have h2 : (p : ZMod M)⁻¹ ^ 3 * (p : ZMod M) ^ 2 = (p : ZMod M)⁻¹ := by
    calc
      (p : ZMod M)⁻¹ ^ 3 * (p : ZMod M) ^ 2 = (p : ZMod M)⁻¹ * ((p : ZMod M)⁻¹ * (p : ZMod M)) ^ 2 := by ring
      _ = (p : ZMod M)⁻¹ := by rw [hp_mul, one_pow, mul_one]
  dsimp only [pathEnd, path3A_b20, stepNext, Fin.last, Fin.castSucc]
  norm_num
  linear_combination 2 * (c : ZMod M) * h1 + (c : ZMod M) * h2

private theorem path3B_end_b20 {p L M : ℕ} [NeZero L] [NeZero M] (hL : 2 ≤ L)
    (hup : IsUnit (p : ZMod M)) (c : ℤ) (k : Fin L) (n : ZMod M) :
    pathEnd p L M c (⟨0, by omega⟩, n) (path3B_b20 hL k) =
      (k, (p : ZMod M)⁻¹ ^ 2 * (8 * n - 4 * (c : ZMod M) - (p : ZMod M) * (c : ZMod M))) := by
  have hp_mul : (p : ZMod M)⁻¹ * (p : ZMod M) = 1 := ZMod.inv_mul_of_unit _ hup
  have h1 : (p : ZMod M)⁻¹ ^ 2 * (p : ZMod M) = (p : ZMod M)⁻¹ := by
    calc
      (p : ZMod M)⁻¹ ^ 2 * (p : ZMod M) = (p : ZMod M)⁻¹ * ((p : ZMod M)⁻¹ * (p : ZMod M)) := by ring
      _ = (p : ZMod M)⁻¹ := by rw [hp_mul, mul_one]
  dsimp only [pathEnd, path3B_b20, stepNext, Fin.last, Fin.castSucc]
  norm_num
  linear_combination (c : ZMod M) * h1

private theorem path4_energy_defect_b20 {p L M : ℕ} [NeZero L] [NeZero M]
    (hp : 1 ≤ p) (hL : 2 ≤ L) (hcop : Nat.Coprime M (2 * p)) (c : ℤ)
    {φ : Fin 4 → ℂ} (hφ : ∀ t, ‖φ t‖ = 1) (f : Fin L × ZMod M → ℂ) :
    ((p : ℝ) * (1 - 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3) / (2 * ((p : ℝ) + 1) ^ 4)) *
        ∑ k : Fin L, piFiber p L k * ((1 / (M : ℝ)) *
          ∑ n : ZMod M, ‖f (k, n) - (φ 1 * star (φ 2)) *
            f (k, n + 2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M))‖ ^ 2) ≤
      l2PiSqNorm p L M f - l2PiSqNorm p L M (kStepMarkovOp p L M c φ f) := by
  have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop).1.symm
  have hcopp : Nat.Coprime p M := (Nat.coprime_mul_iff_right.1 hcop).2.symm
  have hup : IsUnit (p : ZMod M) := isUnit_natCast_of_coprime_b20 hcopp
  have hu2 : IsUnit (2 : ZMod M) := by simpa using isUnit_natCast_of_coprime_b20 (a := 2) hcop2
  have hpinv : IsUnit (p : ZMod M)⁻¹ := isUnit_inv_zmod_b20 hup
  have hZpos : 0 < geomNormZ p L := geomNormZ_pos_b20 hp (by omega)
  let j0 : Fin L := ⟨0, by omega⟩
  -- Build the disjoint set S = {path4A k, path4B k : k ∈ Fin L} of size 2 L
  let enc : Fin L × Bool → (Fin 4 → Option (Fin L)) :=
    fun kb => if kb.2 then path4B_b20 hL kb.1 else path4A_b20 hL kb.1
  have henc_inj : Function.Injective enc := by
    intro ⟨k1, b1⟩ ⟨k2, b2⟩ h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    cases b1 <;> cases b2
    · simp only [enc, path4A_b20, Bool.false_eq_true, ↓reduceIte] at h0
      exact Prod.ext (Option.some.inj h0) rfl
    · simp only [enc, path4A_b20, path4B_b20, Bool.false_eq_true, ↓reduceIte] at h1
      exact absurd h1 (by simp)
    · simp only [enc, path4A_b20, path4B_b20, Bool.false_eq_true, ↓reduceIte] at h1
      exact absurd h1 (by simp)
    · simp only [enc, path4B_b20, ↓reduceIte] at h0
      exact Prod.ext (Option.some.inj h0) rfl
  let S : Finset (Fin 4 → Option (Fin L)) := Finset.univ.image enc
  have hW_S : ∑ γ ∈ S, pathProb p L j0 γ =
      (2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3) * (1 - geomWeight p L) := by
    rw [Finset.sum_image (fun _ _ _ _ h => henc_inj h), Fintype.sum_prod_type]
    have hrow : ∀ k : Fin L,
        ∑ b : Bool, pathProb p L j0 (enc (k, b)) =
          (2 * (p : ℝ) / ((p : ℝ) + 1) ^ 4) * geomWeight p k.val := fun k => by
      simp only [Fintype.sum_bool, enc, Bool.false_eq_true, ↓reduceIte]
      rw [path4A_prob_b20, path4B_prob_b20]; ring
    simp_rw [hrow, ← Finset.mul_sum]
    have hZ : ∑ k : Fin L, geomWeight p k.val = ((p : ℝ) + 1) * (1 - geomWeight p L) :=
      geomNormZ_eq_b20 p L
    rw [hZ]
    have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hp1]
  have hW_compl : 1 - 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3 ≤ ∑ γ ∈ Sᶜ, pathProb p L j0 γ := by
    have htot := Finset.sum_add_sum_compl S (fun γ => pathProb p L j0 γ)
    rw [sum_pathProb_eq_one_b20, hW_S] at htot
    have hnn : 0 ≤ (2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3) * geomWeight p L :=
      mul_nonneg (by positivity) (le_of_lt (geomWeight_pos_b20 hp L))
    linarith
  -- At each n : ZMod M, lower-bound the fiber-0 variance sum using cross-pairs Sᶜ × S!
  have hpt_n : ∀ n : ZMod M,
      ((1 - 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3) / 2) *
          ∑ k : Fin L, (((p : ℝ) / ((p : ℝ) + 1) ^ 4) * geomWeight p k.val) *
            ‖pathPhase j0 φ (path4A_b20 hL k) * f (pathEnd p L M c (j0, n) (path4A_b20 hL k)) -
              pathPhase j0 φ (path4B_b20 hL k) * f (pathEnd p L M c (j0, n) (path4B_b20 hL k))‖ ^ 2 ≤
        (1 / 2 : ℝ) * ∑ γ₁ : Fin 4 → Option (Fin L), ∑ γ₂ : Fin 4 → Option (Fin L),
          pathProb p L j0 γ₁ * pathProb p L j0 γ₂ *
            ‖pathPhase j0 φ γ₁ * f (pathEnd p L M c (j0, n) γ₁) -
              pathPhase j0 φ γ₂ * f (pathEnd p L M c (j0, n) γ₂)‖ ^ 2 := by
    intro n
    let v : (Fin 4 → Option (Fin L)) → ℂ :=
      fun γ => pathPhase j0 φ γ * f (pathEnd p L M c (j0, n) γ)
    let F : (Fin 4 → Option (Fin L)) → (Fin 4 → Option (Fin L)) → ℝ :=
      fun γ₁ γ₂ => pathProb p L j0 γ₁ * pathProb p L j0 γ₂ * ‖v γ₁ - v γ₂‖ ^ 2
    have hF_nn : ∀ a b, 0 ≤ F a b := fun a b =>
      mul_nonneg (mul_nonneg (pathProb_nonneg_b20 p L _ _) (pathProb_nonneg_b20 p L _ _))
        (sq_nonneg _)
    have hF_sym : ∀ a b, F a b = F b a := fun a b => by
      dsimp only [F]; rw [norm_sub_rev]; ring
    have hcross_le :
        ∑ γ ∈ Sᶜ, ∑ γ' ∈ S, F γ γ' ≤
          (1 / 2 : ℝ) * ∑ γ₁ : Fin 4 → Option (Fin L), ∑ γ₂ : Fin 4 → Option (Fin L), F γ₁ γ₂ := by
      have h1 := (Finset.sum_add_sum_compl S (fun γ₁ => ∑ γ₂, F γ₁ γ₂)).symm
      have h2 : ∑ γ₁ ∈ S, ∑ γ₂, F γ₁ γ₂ =
          (∑ γ₁ ∈ S, ∑ γ₂ ∈ S, F γ₁ γ₂) + (∑ γ₁ ∈ S, ∑ γ₂ ∈ Sᶜ, F γ₁ γ₂) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun γ₁ _ => (Finset.sum_add_sum_compl S (fun γ₂ => F γ₁ γ₂)).symm
      have h3 : ∑ γ₁ ∈ Sᶜ, ∑ γ₂, F γ₁ γ₂ =
          (∑ γ₁ ∈ Sᶜ, ∑ γ₂ ∈ S, F γ₁ γ₂) + (∑ γ₁ ∈ Sᶜ, ∑ γ₂ ∈ Sᶜ, F γ₁ γ₂) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun γ₁ _ => (Finset.sum_add_sum_compl S (fun γ₂ => F γ₁ γ₂)).symm
      have hsym_sum : ∑ γ₁ ∈ S, ∑ γ₂ ∈ Sᶜ, F γ₁ γ₂ = ∑ γ₁ ∈ Sᶜ, ∑ γ₂ ∈ S, F γ₁ γ₂ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hF_sym b a
      have hnn1 : 0 ≤ ∑ γ₁ ∈ S, ∑ γ₂ ∈ S, F γ₁ γ₂ :=
        Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hF_nn a b
      have hnn2 : 0 ≤ ∑ γ₁ ∈ Sᶜ, ∑ γ₂ ∈ Sᶜ, F γ₁ γ₂ :=
        Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hF_nn a b
      linarith
    have hinner_lb : ∀ γ ∈ Sᶜ,
        pathProb p L j0 γ * ((1 / 2 : ℝ) * ∑ k : Fin L,
            (((p : ℝ) / ((p : ℝ) + 1) ^ 4) * geomWeight p k.val) *
              ‖v (path4A_b20 hL k) - v (path4B_b20 hL k)‖ ^ 2) ≤
          ∑ γ' ∈ S, F γ γ' := by
      intro γ _
      rw [Finset.sum_image (fun _ _ _ _ h => henc_inj h), Fintype.sum_prod_type]
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      simp only [Fintype.sum_bool, F, enc, Bool.false_eq_true, ↓reduceIte]
      rw [path4A_prob_b20, path4B_prob_b20]
      have htri : (1 / 2 : ℝ) * ‖v (path4A_b20 hL k) - v (path4B_b20 hL k)‖ ^ 2 ≤
          ‖v γ - v (path4A_b20 hL k)‖ ^ 2 + ‖v γ - v (path4B_b20 hL k)‖ ^ 2 := by
        have h := weighted_two_point_centroid_b20 (a := 1) (b := 1) zero_le_one zero_le_one
          (by norm_num) (v γ) (v (path4A_b20 hL k)) (v (path4B_b20 hL k))
        norm_num at h; linarith
      have hc_nn : 0 ≤ pathProb p L j0 γ * (((p : ℝ) / ((p : ℝ) + 1) ^ 4) * geomWeight p k.val) :=
        mul_nonneg (pathProb_nonneg_b20 p L _ _)
          (mul_nonneg (by positivity) (le_of_lt (geomWeight_pos_b20 hp k.val)))
      have hmul := mul_le_mul_of_nonneg_left htri hc_nn
      linarith
    have hsum_compl := Finset.sum_le_sum hinner_lb
    rw [← Finset.sum_mul] at hsum_compl
    have hP_nn : 0 ≤ (1 / 2 : ℝ) * ∑ k : Fin L,
        (((p : ℝ) / ((p : ℝ) + 1) ^ 4) * geomWeight p k.val) *
          ‖v (path4A_b20 hL k) - v (path4B_b20 hL k)‖ ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ =>
        mul_nonneg (mul_nonneg (by positivity) (le_of_lt (geomWeight_pos_b20 hp k.val))) (sq_nonneg _))
    have hstep2 := mul_le_mul_of_nonneg_right hW_compl hP_nn
    have hrew : (1 - 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3) *
        ((1 / 2 : ℝ) * ∑ k : Fin L, (((p : ℝ) / ((p : ℝ) + 1) ^ 4) * geomWeight p k.val) *
          ‖v (path4A_b20 hL k) - v (path4B_b20 hL k)‖ ^ 2) =
        ((1 - 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3) / 2) *
          ∑ k : Fin L, (((p : ℝ) / ((p : ℝ) + 1) ^ 4) * geomWeight p k.val) *
            ‖v (path4A_b20 hL k) - v (path4B_b20 hL k)‖ ^ 2 := by ring
    linarith
  -- Keep only the j = j0 fiber in the full Markov-variance identity!
  have hvar := kStep_markov_variance_identity_b20 hL hcop c hφ f
  have hkeep0 :
      ∑ n : ZMod M, piState p L M (j0, n) *
          ((1 / 2 : ℝ) * ∑ γ₁ : Fin 4 → Option (Fin L), ∑ γ₂ : Fin 4 → Option (Fin L),
            pathProb p L j0 γ₁ * pathProb p L j0 γ₂ *
              ‖pathPhase j0 φ γ₁ * f (pathEnd p L M c (j0, n) γ₁) -
                pathPhase j0 φ γ₂ * f (pathEnd p L M c (j0, n) γ₂)‖ ^ 2) ≤
        l2PiSqNorm p L M f - l2PiSqNorm p L M (kStepMarkovOp p L M c φ f) := by
    rw [hvar, Fintype.sum_prod_type, Finset.mul_sum]
    have hsingle := Finset.single_le_sum
      (f := fun j : Fin L => (1 / 2 : ℝ) * ∑ n : ZMod M, piState p L M (j, n) *
        ∑ γ₁ : Fin 4 → Option (Fin L), ∑ γ₂ : Fin 4 → Option (Fin L),
          pathProb p L j γ₁ * pathProb p L j γ₂ *
            ‖pathPhase j φ γ₁ * f (pathEnd p L M c (j, n) γ₁) -
              pathPhase j φ γ₂ * f (pathEnd p L M c (j, n) γ₂)‖ ^ 2)
      (fun j _ => mul_nonneg (by norm_num) (Finset.sum_nonneg fun n _ =>
        mul_nonneg (le_of_lt (piState_pos_b20 hp (by omega) (j, n)))
          (Finset.sum_nonneg fun γ₁ _ => Finset.sum_nonneg fun γ₂ _ =>
            mul_nonneg (mul_nonneg (pathProb_nonneg_b20 p L _ _) (pathProb_nonneg_b20 p L _ _))
              (sq_nonneg _))))
      (Finset.mem_univ j0)
    rw [Finset.mul_sum] at hsingle
    have heq :
        ∑ n : ZMod M, (1 / 2 : ℝ) * (piState p L M (j0, n) *
            ∑ γ₁ : Fin 4 → Option (Fin L), ∑ γ₂ : Fin 4 → Option (Fin L),
              pathProb p L j0 γ₁ * pathProb p L j0 γ₂ *
                ‖pathPhase j0 φ γ₁ * f (pathEnd p L M c (j0, n) γ₁) -
                  pathPhase j0 φ γ₂ * f (pathEnd p L M c (j0, n) γ₂)‖ ^ 2) =
          ∑ n : ZMod M, piState p L M (j0, n) *
            ((1 / 2 : ℝ) * ∑ γ₁ : Fin 4 → Option (Fin L), ∑ γ₂ : Fin 4 → Option (Fin L),
              pathProb p L j0 γ₁ * pathProb p L j0 γ₂ *
                ‖pathPhase j0 φ γ₁ * f (pathEnd p L M c (j0, n) γ₁) -
                  pathPhase j0 φ γ₂ * f (pathEnd p L M c (j0, n) γ₂)‖ ^ 2) :=
      Finset.sum_congr rfl fun n _ => by ring
    linarith
  -- Sum hpt_n over n : ZMod M and reindex n ↦ n_4^A (bijection on ZMod M)!
  have hsum_n :
      ∑ n : ZMod M, piState p L M (j0, n) *
          (((1 - 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3) / 2) *
            ∑ k : Fin L, (((p : ℝ) / ((p : ℝ) + 1) ^ 4) * geomWeight p k.val) *
              ‖pathPhase j0 φ (path4A_b20 hL k) * f (pathEnd p L M c (j0, n) (path4A_b20 hL k)) -
                pathPhase j0 φ (path4B_b20 hL k) * f (pathEnd p L M c (j0, n) (path4B_b20 hL k))‖ ^ 2) ≤
        l2PiSqNorm p L M f - l2PiSqNorm p L M (kStepMarkovOp p L M c φ f) :=
    le_trans (Finset.sum_le_sum fun n _ =>
      mul_le_mul_of_nonneg_left (hpt_n n) (le_of_lt (piState_pos_b20 hp (by omega) (j0, n)))) hkeep0
  -- Simplify each (k, n) norm via phase ratio φ 1 * star (φ 2) and affine reindexing!
  have huA : IsUnit ((p : ZMod M)⁻¹ ^ 3 * 16) := by
    have h16 : (16 : ZMod M) = (2 : ZMod M) ^ 4 := by norm_num
    rw [h16]
    exact (hpinv.pow 3).mul (hu2.pow 4)
  set shiftA : ZMod M := (p : ZMod M)⁻¹ ^ 3 *
    (-8 * (c : ZMod M) - 4 * (p : ZMod M) * (c : ZMod M) - (p : ZMod M) ^ 2 * (c : ZMod M))
  let eA : ZMod M ≃ ZMod M := affineEquiv_b20 huA.unit shiftA
  have hinner_eq : ∀ k : Fin L,
      ∑ n : ZMod M,
          ‖pathPhase j0 φ (path4A_b20 hL k) * f (pathEnd p L M c (j0, n) (path4A_b20 hL k)) -
            pathPhase j0 φ (path4B_b20 hL k) * f (pathEnd p L M c (j0, n) (path4B_b20 hL k))‖ ^ 2 =
        ∑ m : ZMod M,
          ‖f (k, m) - (φ 1 * star (φ 2)) *
            f (k, m + 2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M))‖ ^ 2 := by
    intro k
    have hpt_eq : ∀ n : ZMod M,
        ‖pathPhase j0 φ (path4A_b20 hL k) * f (pathEnd p L M c (j0, n) (path4A_b20 hL k)) -
            pathPhase j0 φ (path4B_b20 hL k) * f (pathEnd p L M c (j0, n) (path4B_b20 hL k))‖ ^ 2 =
          ‖f (k, eA n) - (φ 1 * star (φ 2)) *
            f (k, eA n + 2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M))‖ ^ 2 := by
      intro n
      rw [path4A_phase_b20, path4B_phase_b20, path4A_end_b20 hL hup, path4B_end_b20 hL hup]
      have hp_inv_mul : (p : ZMod M)⁻¹ * (p : ZMod M) = 1 := ZMod.inv_mul_of_unit _ hup
      have hA_eq :
          (p : ZMod M)⁻¹ ^ 3 * (16 * n - 8 * (c : ZMod M) - 4 * (p : ZMod M) * (c : ZMod M) -
              (p : ZMod M) ^ 2 * (c : ZMod M)) = eA n := by
        dsimp only [eA, shiftA]; rw [affineEquiv_b20_apply, IsUnit.unit_spec]; ring
      have hB_eq :
          (p : ZMod M)⁻¹ ^ 3 * (16 * n - 8 * (c : ZMod M) - 2 * (p : ZMod M) * (c : ZMod M) -
              (p : ZMod M) ^ 2 * (c : ZMod M)) =
            eA n + 2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M) := by
        rw [← hA_eq]
        have hstep : (p : ZMod M)⁻¹ ^ 3 * (2 * (p : ZMod M) * (c : ZMod M)) =
            2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M) := by
          calc
            (p : ZMod M)⁻¹ ^ 3 * (2 * (p : ZMod M) * (c : ZMod M)) =
                2 * (p : ZMod M)⁻¹ ^ 2 * ((p : ZMod M)⁻¹ * (p : ZMod M)) * (c : ZMod M) := by ring
            _ = 2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M) := by rw [hp_inv_mul, mul_one]
        linear_combination hstep
      rw [hA_eq, hB_eq]
      have hφ2_u : φ 2 * star (φ 2) = 1 := by
        rw [Complex.star_def, Complex.mul_conj', hφ 2]; norm_num
      have hfac :
          φ 3 * φ 2 * φ 0 * f (k, eA n) -
              φ 3 * φ 1 * φ 0 * f (k, eA n + 2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M)) =
            (φ 3 * φ 2 * φ 0) *
              (f (k, eA n) - (φ 1 * star (φ 2)) *
                f (k, eA n + 2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M))) := by
        have hmid : (φ 3 * φ 2 * φ 0) * (φ 1 * star (φ 2)) = φ 3 * φ 1 * φ 0 := by
          calc
            (φ 3 * φ 2 * φ 0) * (φ 1 * star (φ 2)) =
                (φ 2 * star (φ 2)) * (φ 3 * φ 1 * φ 0) := by ring
            _ = φ 3 * φ 1 * φ 0 := by rw [hφ2_u, one_mul]
        rw [mul_sub, ← mul_assoc, hmid]
      rw [hfac, norm_mul, norm_mul, norm_mul, hφ 3, hφ 2, hφ 0]
      norm_num
    simp_rw [hpt_eq]
    exact Fintype.sum_equiv eA
      (fun n => ‖f (k, eA n) - (φ 1 * star (φ 2)) *
        f (k, eA n + 2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M))‖ ^ 2)
      (fun m => ‖f (k, m) - (φ 1 * star (φ 2)) *
        f (k, m + 2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M))‖ ^ 2) (fun _ => rfl)
  -- Match LHS algebraically!
  have hlhs_eq :
      ∑ n : ZMod M, piState p L M (j0, n) *
          (((1 - 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3) / 2) *
            ∑ k : Fin L, (((p : ℝ) / ((p : ℝ) + 1) ^ 4) * geomWeight p k.val) *
              ‖pathPhase j0 φ (path4A_b20 hL k) * f (pathEnd p L M c (j0, n) (path4A_b20 hL k)) -
                pathPhase j0 φ (path4B_b20 hL k) * f (pathEnd p L M c (j0, n) (path4B_b20 hL k))‖ ^ 2) =
        ((p : ℝ) * (1 - 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3) / (2 * ((p : ℝ) + 1) ^ 4)) *
          ∑ k : Fin L, piFiber p L k * ((1 / (M : ℝ)) *
            ∑ m : ZMod M, ‖f (k, m) - (φ 1 * star (φ 2)) *
              f (k, m + 2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M))‖ ^ 2) := by
    have hpull :
        ∑ n : ZMod M, piState p L M (j0, n) *
            (((1 - 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3) / 2) *
              ∑ k : Fin L, (((p : ℝ) / ((p : ℝ) + 1) ^ 4) * geomWeight p k.val) *
                ‖pathPhase j0 φ (path4A_b20 hL k) * f (pathEnd p L M c (j0, n) (path4A_b20 hL k)) -
                  pathPhase j0 φ (path4B_b20 hL k) * f (pathEnd p L M c (j0, n) (path4B_b20 hL k))‖ ^ 2) =
          (piFiber p L j0 / (M : ℝ)) * ((1 - 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3) / 2) *
            ∑ k : Fin L, (((p : ℝ) / ((p : ℝ) + 1) ^ 4) * geomWeight p k.val) *
              ∑ n : ZMod M,
                ‖pathPhase j0 φ (path4A_b20 hL k) * f (pathEnd p L M c (j0, n) (path4A_b20 hL k)) -
                  pathPhase j0 φ (path4B_b20 hL k) * f (pathEnd p L M c (j0, n) (path4B_b20 hL k))‖ ^ 2 := by
      unfold piState
      dsimp only
      simp_rw [← mul_assoc]
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
    rw [hpull]
    simp_rw [hinner_eq]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold piFiber geomWeight
    simp only [j0, pow_zero]
    have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
    have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
    have hZne : geomNormZ p L ≠ 0 := ne_of_gt hZpos
    field_simp [hp1, hMne, hZne]
  rw [← hlhs_eq]
  exact hsum_n

private theorem k_four_1d_const_phase_contraction_b20 {p L M : ℕ} [NeZero L] [NeZero M]
    (hp : 1 ≤ p) (hL : 2 ≤ L) (hM : 3 ≤ M) (hcop : Nat.Coprime M (2 * p))
    {c : ℤ} (hcopc : Nat.Coprime c.natAbs M) {ψ : ℂ} (hψ : ‖ψ‖ = 1)
    {f : Fin L × ZMod M → ℂ} (hf : IsFiberZeroMean f) :
    l2PiSqNorm p L M (kStepMarkovOp p L M c (fun _ : Fin 4 => ψ) f) ≤
      (1 - (2 * (p : ℝ) * (1 - 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3) / ((p : ℝ) + 1) ^ 4) *
        (Real.sin (Real.pi / (M : ℝ))) ^ 2) * l2PiSqNorm p L M f := by
  have hdef := path4_energy_defect_b20 hp hL hcop c (φ := fun _ : Fin 4 => ψ) (fun _ => hψ) f
  have hpsi_u : ψ * star ψ = 1 := by rw [Complex.star_def, Complex.mul_conj', hψ]; norm_num
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (NeZero.pos M)
  have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop).1.symm
  have hcopp : Nat.Coprime p M := (Nat.coprime_mul_iff_right.1 hcop).2.symm
  have hu2 : IsUnit (2 : ZMod M) := by simpa using isUnit_natCast_of_coprime_b20 (a := 2) hcop2
  have hup : IsUnit (p : ZMod M) := isUnit_natCast_of_coprime_b20 hcopp
  have huc : IsUnit (c : ZMod M) := isUnit_intCast_of_coprime_b20 hcopc
  have hus : IsUnit (2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M)) :=
    (hu2.mul ((isUnit_inv_zmod_b20 hup).pow 2)).mul huc
  have hfiber_lb : ∀ k : Fin L,
      4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2 * ((1 / (M : ℝ)) * ∑ n : ZMod M, ‖f (k, n)‖ ^ 2) ≤
        (1 / (M : ℝ)) * ∑ n : ZMod M,
          ‖f (k, n) - (ψ * star ψ) * f (k, n + 2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M))‖ ^ 2 := by
    intro k
    have hfour := shift_diff_fourier_b20 (0 : ZMod M)
      (2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M)) (fun n => f (k, n))
    simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, zero_add] at hfour
    rw [hpsi_u]
    have hdft0 : dft_b20 (fun n => f (k, n)) 0 = 0 := by
      unfold dft_b20; simp only [charMod, zero_mul, ZMod.val_zero, Nat.cast_zero, mul_zero,
        zero_div, Complex.exp_zero, star_one, mul_one]; exact hf k
    have hsum_le :
        4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2 * ((M : ℝ) * ∑ n : ZMod M, ‖f (k, n)‖ ^ 2) ≤
          (M : ℝ) * ∑ n : ZMod M,
            ‖f (k, n) - 1 * f (k, n + 2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M))‖ ^ 2 := by
      rw [hfour, ← dft_parseval_b20]
      rw [show 4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2 * ∑ r : ZMod M, ‖dft_b20 (fun n => f (k, n)) r‖ ^ 2 =
          4 * ∑ r : ZMod M, ‖dft_b20 (fun n => f (k, n)) r‖ ^ 2 * (Real.sin (Real.pi / (M : ℝ))) ^ 2 by
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) (by norm_num)
      by_cases hr : r = 0
      · subst hr; simp [hdft0]
      · have hrs_ne : r * (2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M)) ≠ 0 := by
          intro h0
          have hr0 : r = 0 := by
            have h1 : (r * (2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M))) *
                ((hus.unit⁻¹ : (ZMod M)ˣ) : ZMod M) = 0 := by rw [h0, zero_mul]
            rw [mul_assoc] at h1
            have hu : (2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M)) *
                ((hus.unit⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := by simp
            rwa [hu, mul_one] at h1
          exact hr hr0
        have hpos : 1 ≤ (r * (2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M))).val :=
          Nat.pos_of_ne_zero fun hz => hrs_ne (by
            rw [← ZMod.natCast_zmod_val (r * (2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M))), hz]; simp)
        have hlt : (r * (2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M))).val < M := ZMod.val_lt _
        exact mul_le_mul_of_nonneg_left
          (sin_sq_ge_sin_sq_pi_div_M_b20 (by omega) hpos hlt) (sq_nonneg _)
    have hmul_M :
        (M : ℝ) * (4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2 *
            ((1 / (M : ℝ)) * ∑ n : ZMod M, ‖f (k, n)‖ ^ 2)) ≤
          (M : ℝ) * ((1 / (M : ℝ)) * ∑ n : ZMod M,
            ‖f (k, n) - 1 * f (k, n + 2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M))‖ ^ 2) := by
      have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
      have h1 : (M : ℝ) * (4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2 *
          ((1 / (M : ℝ)) * ∑ n : ZMod M, ‖f (k, n)‖ ^ 2)) =
          4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2 * ∑ n : ZMod M, ‖f (k, n)‖ ^ 2 := by
        field_simp [hMne]
      have h2 : (M : ℝ) * ((1 / (M : ℝ)) * ∑ n : ZMod M,
          ‖f (k, n) - 1 * f (k, n + 2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M))‖ ^ 2) =
          ∑ n : ZMod M,
            ‖f (k, n) - 1 * f (k, n + 2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M))‖ ^ 2 := by
        field_simp [hMne]
      rw [h1, h2]
      have h3 : (M : ℝ) * (4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2 * ∑ n : ZMod M, ‖f (k, n)‖ ^ 2) =
          4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2 * ((M : ℝ) * ∑ n : ZMod M, ‖f (k, n)‖ ^ 2) := by
        ring
      exact le_of_mul_le_mul_left (by linarith) hMpos
    exact le_of_mul_le_mul_left hmul_M hMpos
  have hsum_k :
      4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2 * l2PiSqNorm p L M f ≤
        ∑ k : Fin L, piFiber p L k * ((1 / (M : ℝ)) * ∑ n : ZMod M,
          ‖f (k, n) - (ψ * star ψ) * f (k, n + 2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M))‖ ^ 2) := by
    have hl2 :
        l2PiSqNorm p L M f = ∑ k : Fin L, piFiber p L k * ((1 / (M : ℝ)) * ∑ n : ZMod M, ‖f (k, n)‖ ^ 2) := by
      unfold l2PiSqNorm piState
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only
      rw [← Finset.mul_sum]; ring
    rw [hl2, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hmul := mul_le_mul_of_nonneg_left (hfiber_lb k)
      (le_of_lt (piFiber_pos_b20 hp (by omega) k))
    linarith
  have hc_nn : 0 ≤ (p : ℝ) * (1 - 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3) / (2 * ((p : ℝ) + 1) ^ 4) := by
    have h1 : 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hp_nn : (0 : ℝ) ≤ (p : ℝ) := by positivity
      nlinarith [sq_nonneg (p : ℝ)]
    have hsub : 0 ≤ 1 - 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3 := by linarith
    positivity
  have hmul := mul_le_mul_of_nonneg_left hsum_k hc_nn
  have hrew :
      ((p : ℝ) * (1 - 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3) / (2 * ((p : ℝ) + 1) ^ 4)) *
          (4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2 * l2PiSqNorm p L M f) =
        (2 * (p : ℝ) * (1 - 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3) / ((p : ℝ) + 1) ^ 4) *
          (Real.sin (Real.pi / (M : ℝ))) ^ 2 * l2PiSqNorm p L M f := by
    have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hp1]; ring
  linarith [hdef, hmul, hrew]

/-! ### `3`-Line Schur-Test `L`-Step Fiber Contraction (`NO √`) & `V_0 ⊥ V_⊥` Decomposition -/

private theorem fiberPath_expand_b20 (p L : ℕ) [NeZero L] (ω : ℂ) :
    ∀ (k : ℕ) (g : Fin L → ℂ) (j : Fin L),
      kStepFiberOp p L ω k g j =
        ∑ γ : Fin k → Option (Fin L),
          (pathProb p L j γ : ℂ) * pathPhase j (fun _ : Fin k => ω) γ *
            g ((pathEnd p L 1 0 (j, 0) γ).1)
  | 0, g, j => by simp [kStepFiberOp, pathProb, pathPhase, pathEnd]
  | k + 1, g, j => by
      let e := pathSplitEquiv_b20 L k
      rw [← Fintype.sum_equiv e
        (fun q => (pathProb p L j (e q) : ℂ) * pathPhase j (fun _ : Fin (k + 1) => ω) (e q) *
          g ((pathEnd p L 1 0 (j, 0) (e q)).1))
        (fun γ => (pathProb p L j γ : ℂ) * pathPhase j (fun _ : Fin (k + 1) => ω) γ *
          g ((pathEnd p L 1 0 (j, 0) γ).1)) (fun _ => rfl)]
      rw [Fintype.sum_prod_type_right]
      dsimp only [kStepFiberOp, fiberOp]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [fiberPath_expand_b20 p L ω k g (stepFiberNext L j b), Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      dsimp only [pathProb, pathPhase, pathEnd, e]
      rw [pathSplitEquiv_b20_apply]
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      have hnext1 : (stepNext p L 1 0 (j, (0 : ZMod 1)) b) = (stepFiberNext L j b, (0 : ZMod 1)) :=
        Prod.ext (stepNext_fst_eq_b20 p L 1 0 (j, 0) b) (Subsingleton.elim _ _)
      rw [hnext1]
      push_cast; ring

private theorem pathEnd_allNone_fiber_b20 (p L : ℕ) [NeZero L] :
    ∀ (m : ℕ) (j : Fin L), m ≤ j.val →
      (pathEnd p L 1 0 (j, 0) (fun _ : Fin m => none)).1 =
        ⟨j.val - m, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ ∧
      pathProb p L j (fun _ : Fin m => none) = 1 ∧
      pathPhase j (fun _ : Fin m => (1 : ℂ)) (fun _ : Fin m => none) = 1
  | 0, j, _ => by simp [pathEnd, pathProb, pathPhase]
  | m + 1, j, hm => by
      have hjne : j.val ≠ 0 := by omega
      have hnext : stepNext p L 1 0 (j, (0 : ZMod 1)) none =
          (⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩, (0 : ZMod 1)) := by
        ext
        · simp [stepNext, hjne]
        · exact Subsingleton.elim _ _
      have hfnext : stepFiberNext L j none =
          ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ := by
        simp [stepFiberNext, hjne]
      have hih := pathEnd_allNone_fiber_b20 p L m
        ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ (by dsimp only; omega)
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [pathEnd]
        rw [hnext, hih.1]
        exact Fin.ext (by dsimp only; omega)
      · dsimp only [pathProb]
        rw [hfnext, hih.2.1]
        simp [stepProb, hjne]
      · dsimp only [pathPhase]
        rw [hfnext, hih.2.2]
        simp [stepPhase, hjne]

private theorem pathPhase_allNone_b20 {L : ℕ} [NeZero L] (ω : ℂ) :
    ∀ (m : ℕ) (j : Fin L),
      pathPhase j (fun _ : Fin m => ω) (fun _ : Fin m => none) = 1
  | 0, _ => rfl
  | m + 1, j => by
      dsimp only [pathPhase]
      have h1 : stepPhase j ω none = 1 := by
        unfold stepPhase; by_cases h0 : j.val = 0 <;> simp [h0]
      rw [h1, one_mul, pathPhase_allNone_b20 ω m]

private theorem pathEnd_L_allNone_b20 {p L : ℕ} [NeZero L] (hL : 2 ≤ L) (j : Fin L) :
    (pathEnd p L 1 0 (j, 0) (fun _ : Fin L => none)).1 = j ∧
      pathProb p L j (fun _ : Fin L => none) = geomWeight p L := by
  -- Split L = j.val + 1 + (L - 1 - j.val) steps of `none`
  have hgen : ∀ (a b : ℕ) (x : Fin L),
      (pathEnd p L 1 0 (x, 0) (fun _ : Fin (a + b) => none)).1 =
        (pathEnd p L 1 0 ((pathEnd p L 1 0 (x, 0) (fun _ : Fin b => none)).1, 0)
          (fun _ : Fin a => none)).1 ∧
      pathProb p L x (fun _ : Fin (a + b) => none) =
        pathProb p L x (fun _ : Fin b => none) *
          pathProb p L (pathEnd p L 1 0 (x, 0) (fun _ : Fin b => none)).1
            (fun _ : Fin a => none) := by
    intro a b
    induction b with
    | zero => intro x; simp [pathEnd, pathProb]
    | succ b ih =>
        intro x
        have hstep : stepNext p L 1 0 (x, (0 : ZMod 1)) none =
            (stepFiberNext L x none, (0 : ZMod 1)) :=
          Prod.ext (stepNext_fst_eq_b20 p L 1 0 (x, 0) none) (Subsingleton.elim _ _)
        have hih := ih (stepFiberNext L x none)
        refine ⟨?_, ?_⟩
        · dsimp only [pathEnd]
          rw [hstep]
          exact hih.1
        · dsimp only [pathProb, pathEnd]
          rw [hstep]
          simp only [Nat.add_eq]
          rw [hih.2]; ring
  have hL_eq : L = (L - 1 - j.val) + (1 + j.val) := by have := j.isLt; omega
  have h1 := hgen (L - 1 - j.val) (1 + j.val) j
  have h2 := hgen 1 j.val j
  have hA := pathEnd_allNone_fiber_b20 p L j.val j le_rfl
  have h0_eq : (⟨j.val - j.val, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ : Fin L) = ⟨0, by omega⟩ :=
    Fin.ext (Nat.sub_self _)
  have hmid_end : (pathEnd p L 1 0 (⟨0, by omega⟩, 0) (fun _ : Fin 1 => none)).1 =
      ⟨L - 1, by omega⟩ := by simp [pathEnd, stepNext]
  have hmid_prob : pathProb p L ⟨0, by omega⟩ (fun _ : Fin 1 => none) = geomWeight p L := by
    simp [pathProb, stepProb]
  have hB := pathEnd_allNone_fiber_b20 p L (L - 1 - j.val) ⟨L - 1, by omega⟩ (by dsimp only; omega)
  have hcast : ∀ m1 m2 : ℕ, m1 = m2 →
      ((pathEnd p L 1 0 (j, 0) (fun _ : Fin m1 => none)).1 =
        (pathEnd p L 1 0 (j, 0) (fun _ : Fin m2 => none)).1 ∧
       pathProb p L j (fun _ : Fin m1 => none) = pathProb p L j (fun _ : Fin m2 => none)) := by
    intro m1 m2 h; subst h; exact ⟨rfl, rfl⟩
  have hrew := hcast L ((L - 1 - j.val) + (1 + j.val)) hL_eq
  rw [hrew.1, hrew.2, h1.1, h1.2, h2.1, h2.2, hA.1, hA.2.1, h0_eq, hmid_end, hmid_prob,
    hB.1, hB.2.1]
  refine ⟨Fin.ext (by dsimp only; have := j.isLt; omega), by ring⟩

private def pathFibR_b20 {L : ℕ} (hL : 2 ≤ L) (j : Fin L) : Fin L → Option (Fin L) :=
  fun t => if t.val = L - 1 - j.val then some ⟨L - 1, by omega⟩ else none

private theorem pathFibR_eval_b20 {p L : ℕ} [NeZero L] (hL : 2 ≤ L) (ω : ℂ) (j : Fin L) :
    (pathEnd p L 1 0 (j, 0) (pathFibR_b20 hL j)).1 = j ∧
      pathProb p L j (pathFibR_b20 hL j) = (1 / ((p : ℝ) + 1)) * geomWeight p (L - 1) ∧
      pathPhase j (fun _ : Fin L => ω) (pathFibR_b20 hL j) = ω := by
  -- Prove a general lemma for a path with a single `some k` at index `m` (so `a` steps of `none`,
  -- then `some k`, then `m` steps of `none`, total length `m + 1 + a`)!
  have hsingle : ∀ (a m : ℕ) (x : Fin L) (ha : a = x.val) (k : Fin L) (hm : m ≤ k.val),
      let γ : Fin (m + 1 + a) → Option (Fin L) := fun t => if t.val = m then some k else none
      (pathEnd p L 1 0 (x, 0) γ).1 = ⟨k.val - m, lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ ∧
      pathProb p L x γ = (1 / ((p : ℝ) + 1)) * geomWeight p k.val ∧
      pathPhase x (fun _ : Fin (m + 1 + a) => ω) γ = ω := by
    intro a
    induction a with
    | zero =>
        intro m x ha k hm
        have hx0 : x = ⟨0, NeZero.pos L⟩ := Fin.ext ha.symm
        clear ha; subst hx0
        dsimp only [pathEnd, pathProb, pathPhase]
        have hlast : (Fin.last m : Fin (m + 1)).val = m := rfl
        have hcast_none : (fun t : Fin m =>
            if (t.castSucc : Fin (m + 1)).val = m then some k else none) =
            fun _ : Fin m => none := by
          funext t
          have hne : t.val ≠ m := ne_of_lt t.isLt
          simp [hne]
        have hstep_n : stepNext p L 1 0 (⟨0, NeZero.pos L⟩, (0 : ZMod 1)) (some k) = (k, 0) := by
          ext
          · simp [stepNext]
          · exact Subsingleton.elim _ _
        have hstep_f : stepFiberNext L ⟨0, NeZero.pos L⟩ (some k) = k := by simp [stepFiberNext]
        have hstep_p : stepProb p L ⟨0, NeZero.pos L⟩ (some k) =
            (1 / ((p : ℝ) + 1)) * geomWeight p k.val := by simp [stepProb]
        have hstep_ph : stepPhase ⟨0, NeZero.pos L⟩ ω (some k) = ω := by simp [stepPhase]
        have hB := pathEnd_allNone_fiber_b20 p L m k hm
        have hphB := pathPhase_allNone_b20 (L := L) ω m k
        simp only [hlast, ↓reduceIte, hcast_none, hstep_n, hstep_f, hstep_p, hstep_ph,
          hB.1, hB.2.1, hphB, mul_one, and_self]
    | succ a ih =>
        intro m x ha k hm
        have hxne : x.val ≠ 0 := by omega
        have hlast_ne : (Fin.last (m + 1 + a) : Fin (m + 1 + a + 1)).val ≠ m := by
          simp only [Fin.val_last]; omega
        have hstep_n : stepNext p L 1 0 (x, (0 : ZMod 1)) none =
            (⟨x.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) x.isLt⟩, 0) := by
          ext
          · simp [stepNext, hxne]
          · exact Subsingleton.elim _ _
        have hstep_f : stepFiberNext L x none =
            ⟨x.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) x.isLt⟩ := by
          simp [stepFiberNext, hxne]
        have hstep_p : stepProb p L x none = 1 := by simp [stepProb, hxne]
        have hstep_ph : stepPhase x ω none = 1 := by simp [stepPhase, hxne]
        have hih := ih m ⟨x.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) x.isLt⟩
          (by dsimp only; omega) k hm
        dsimp only [pathEnd, pathProb, pathPhase]
        simp only [Nat.add_eq, hlast_ne, ↓reduceIte, Fin.val_castSucc, hstep_n, hstep_f, hstep_p,
          hstep_ph, one_mul]
        exact hih
  have hL_eq : L = (L - 1 - j.val) + 1 + j.val := by have := j.isLt; omega
  have hs := hsingle j.val (L - 1 - j.val) j rfl ⟨L - 1, by omega⟩ (by dsimp only; omega)
  have hcast : ∀ (n1 n2 : ℕ) (heq : n1 = n2) (m : ℕ),
      (pathEnd p L 1 0 (j, 0) (fun t : Fin n1 => if t.val = m then some ⟨L - 1, by omega⟩ else none)).1 =
        (pathEnd p L 1 0 (j, 0) (fun t : Fin n2 => if t.val = m then some ⟨L - 1, by omega⟩ else none)).1 ∧
      pathProb p L j (fun t : Fin n1 => if t.val = m then some ⟨L - 1, by omega⟩ else none) =
        pathProb p L j (fun t : Fin n2 => if t.val = m then some ⟨L - 1, by omega⟩ else none) ∧
      pathPhase j (fun _ : Fin n1 => ω) (fun t : Fin n1 => if t.val = m then some ⟨L - 1, by omega⟩ else none) =
        pathPhase j (fun _ : Fin n2 => ω) (fun t : Fin n2 => if t.val = m then some ⟨L - 1, by omega⟩ else none) := by
    intro n1 n2 heq m; subst heq; exact ⟨rfl, rfl, rfl⟩
  have hrew := hcast L ((L - 1 - j.val) + 1 + j.val) hL_eq (L - 1 - j.val)
  unfold pathFibR_b20
  rw [hrew.1, hrew.2.1, hrew.2.2, hs.1, hs.2.1, hs.2.2]
  exact ⟨Fin.ext (by dsimp only; have := j.isLt; omega), rfl, rfl⟩

private theorem fiber_schur_L_step_contraction_b20 {p L L' : ℕ} [NeZero L] [NeZero L']
    (hp : 1 ≤ p) (hL : 2 ≤ L) (hL' : 2 ≤ L') {η : ZMod L'} (hη : η ≠ 0) (g : Fin L → ℂ) :
    fiberL2PiSqNorm p L
        (kStepFiberOp p L (Complex.exp (2 * Real.pi * Complex.I * ((η.val : ℂ) / (L' : ℂ)))) L g) ≤
      (1 - (2 / ((p : ℝ) + 1)) * geomWeight p L * (Real.sin (Real.pi / (L' : ℝ))) ^ 2) ^ 2 *
        fiberL2PiSqNorm p L g := by
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((η.val : ℂ) / (L' : ℂ)))
  have hω_cast : ω = Complex.exp (2 * Real.pi * Complex.I * Complex.ofReal ((η.val : ℝ) / (L' : ℝ))) := by
    dsimp only [ω]; congr 1; simp only [Complex.ofReal_div, Complex.ofReal_natCast]
  have hω_norm : ‖ω‖ = 1 := by rw [hω_cast]; exact norm_exp_two_pi_I_mul_real_b20 _
  -- Define L-step complex transition matrix K(j, k) and nonnegative matrix P(j, k)
  let K : Fin L → Fin L → ℂ := fun j k =>
    ∑ γ : Fin L → Option (Fin L),
      if (pathEnd p L 1 0 (j, 0) γ).1 = k then
        (pathProb p L j γ : ℂ) * pathPhase j (fun _ : Fin L => ω) γ
      else 0
  let P : Fin L → Fin L → ℝ := fun j k =>
    ∑ γ : Fin L → Option (Fin L),
      if (pathEnd p L 1 0 (j, 0) γ).1 = k then pathProb p L j γ else 0
  have haction : ∀ j : Fin L, kStepFiberOp p L ω L g j = ∑ k : Fin L, K j k * g k := by
    intro j
    rw [fiberPath_expand_b20]
    dsimp only [K]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.sum_eq_single (pathEnd p L 1 0 (j, 0) γ).1]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Entrywise bound |K j k| ≤ P j k for all j, k
  have hK_le_P : ∀ j k : Fin L, ‖K j k‖ ≤ P j k := by
    intro j k
    dsimp only [K, P]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun γ _ => ?_)
    by_cases h : (pathEnd p L 1 0 (j, 0) γ).1 = k
    · simp only [h, ↓reduceIte, norm_mul, norm_pathPhase_b20 j (fun _ => hω_norm) γ, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (pathProb_nonneg_b20 p L j γ), le_rfl]
    · simp only [h, ↓reduceIte, norm_zero, le_rfl]
  -- Sharp diagonal cancellation at (j, j): ‖K j j‖ ≤ P j j - δ where δ = (2/(p+1)) q^L sin²(π/L')!
  set δ : ℝ := (2 / ((p : ℝ) + 1)) * geomWeight p L * (Real.sin (Real.pi / (L' : ℝ))) ^ 2
  have hdiag_cancel : ∀ j : Fin L, ‖K j j‖ ≤ P j j - δ := by
    intro j
    let γD : Fin L → Option (Fin L) := fun _ => none
    let γR : Fin L → Option (Fin L) := pathFibR_b20 hL j
    have hne : γD ≠ γR := by
      intro heq
      have hval := congrFun heq ⟨L - 1 - j.val, by omega⟩
      simp [γD, γR, pathFibR_b20] at hval
    have hD := pathEnd_L_allNone_b20 (p := p) hL j
    have hD_ph := pathPhase_allNone_b20 (L := L) ω L j
    have hR := pathFibR_eval_b20 (p := p) hL ω j
    let T : Finset (Fin L → Option (Fin L)) := {γD, γR}
    have hsplitK : K j j =
        ((pathProb p L j γD : ℂ) * pathPhase j (fun _ : Fin L => ω) γD +
          (pathProb p L j γR : ℂ) * pathPhase j (fun _ : Fin L => ω) γR) +
        ∑ γ ∈ Tᶜ, if (pathEnd p L 1 0 (j, 0) γ).1 = j then
          (pathProb p L j γ : ℂ) * pathPhase j (fun _ : Fin L => ω) γ else 0 := by
      dsimp only [K]
      rw [← Finset.sum_add_sum_compl T]
      congr 1
      rw [Finset.sum_pair hne]
      simp only [γD, γR, hD.1, hR.1, ↓reduceIte]
    have hsplitP : P j j =
        (pathProb p L j γD + pathProb p L j γR) +
        ∑ γ ∈ Tᶜ, if (pathEnd p L 1 0 (j, 0) γ).1 = j then pathProb p L j γ else 0 := by
      dsimp only [P]
      rw [← Finset.sum_add_sum_compl T]
      congr 1
      rw [Finset.sum_pair hne]
      simp only [γD, γR, hD.1, hR.1, ↓reduceIte]
    have hrest_le :
        ‖∑ γ ∈ Tᶜ, if (pathEnd p L 1 0 (j, 0) γ).1 = j then
            (pathProb p L j γ : ℂ) * pathPhase j (fun _ : Fin L => ω) γ else 0‖ ≤
          ∑ γ ∈ Tᶜ, if (pathEnd p L 1 0 (j, 0) γ).1 = j then pathProb p L j γ else 0 := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun γ _ => ?_)
      by_cases h : (pathEnd p L 1 0 (j, 0) γ).1 = j
      · simp only [h, ↓reduceIte, norm_mul, norm_pathPhase_b20 j (fun _ => hω_norm) γ, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (pathProb_nonneg_b20 p L j γ), le_rfl]
      · simp only [h, ↓reduceIte, norm_zero, le_rfl]
    -- Cancellation of a + b ω where a = q^L, b = (1/(p+1)) q^{L-1} = (1/p) q^L!
    set a : ℝ := geomWeight p L
    set b : ℝ := (1 / ((p : ℝ) + 1)) * geomWeight p (L - 1)
    have ha_pos : 0 < a := geomWeight_pos_b20 hp L
    have hb_pos : 0 < b := mul_pos (by positivity) (geomWeight_pos_b20 hp (L - 1))
    have hpair_eq :
        (pathProb p L j γD : ℂ) * pathPhase j (fun _ : Fin L => ω) γD +
            (pathProb p L j γR : ℂ) * pathPhase j (fun _ : Fin L => ω) γR =
          (a : ℂ) + (b : ℂ) * ω := by
      dsimp only [γD, γR, a, b]
      rw [hD.2, hD_ph, hR.2.1, hR.2.2, mul_one]
    have hab_cancel : ‖(a : ℂ) + (b : ℂ) * ω‖ ≤ (a + b) - δ := by
      have hsq : ‖(a : ℂ) + (b : ℂ) * ω‖ ^ 2 =
          (a + b) ^ 2 - 4 * a * b * (Real.sin (Real.pi * (η.val : ℝ) / (L' : ℝ))) ^ 2 := by
        have hsub := norm_sub_sq_complex_b20 (a : ℂ) (-(b : ℂ) * ω)
        have hrew : (a : ℂ) - -(b : ℂ) * ω = (a : ℂ) + (b : ℂ) * ω := by ring
        rw [hrew, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt ha_pos), Real.norm_of_nonneg (le_of_lt hb_pos),
          hω_norm, mul_one] at hsub
        have hre : ((a : ℂ) * star (-(b : ℂ) * ω)).re = -(a * b * ω.re) := by
          rw [star_mul, star_neg, Complex.star_def, Complex.conj_ofReal]
          have h1 : (a : ℂ) * (starRingEnd ℂ ω * -(b : ℂ)) =
              Complex.ofReal (-(a * b)) * starRingEnd ℂ ω := by
            simp only [Complex.ofReal_neg, Complex.ofReal_mul]; ring
          rw [h1, Complex.re_ofReal_mul, Complex.conj_re]; ring
        have hω_re : ω.re = Real.cos (2 * Real.pi * (η.val : ℝ) / (L' : ℝ)) := by
          have h2 : 2 * Real.pi * Complex.I * Complex.ofReal ((η.val : ℝ) / (L' : ℝ)) =
              Complex.ofReal (2 * Real.pi * (η.val : ℝ) / (L' : ℝ)) * Complex.I := by
            simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
              Complex.ofReal_natCast]; ring
          rw [hω_cast, h2, Complex.exp_ofReal_mul_I_re]
        have hcos : Real.cos (2 * Real.pi * (η.val : ℝ) / (L' : ℝ)) =
            1 - 2 * (Real.sin (Real.pi * (η.val : ℝ) / (L' : ℝ))) ^ 2 := by
          have h2 : 2 * Real.pi * (η.val : ℝ) / (L' : ℝ) =
              2 * (Real.pi * (η.val : ℝ) / (L' : ℝ)) := by ring
          rw [h2, Real.cos_two_mul, Real.cos_sq']; ring
        rw [hre, hω_re, hcos] at hsub
        linarith
      have hη_pos : 1 ≤ η.val := Nat.pos_of_ne_zero fun hz => hη (by
        rw [← ZMod.natCast_zmod_val η, hz]; simp)
      have hsin := sin_sq_ge_sin_sq_pi_div_M_b20 hL' hη_pos (ZMod.val_lt η)
      have h2ab : 2 * a * b / (a + b) = (2 / ((p : ℝ) + 1)) * geomWeight p L := by
        dsimp only [a, b]
        unfold geomWeight
        have hL1 : L = (L - 1) + 1 := by omega
        have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
        have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
        have hq_pos : 0 < ((p : ℝ) / ((p : ℝ) + 1)) ^ (L - 1) := by positivity
        have hpow : ((p : ℝ) / ((p : ℝ) + 1)) ^ L =
            ((p : ℝ) / ((p : ℝ) + 1)) ^ (L - 1) * ((p : ℝ) / ((p : ℝ) + 1)) := by
          conv_lhs => rw [hL1]
          exact pow_succ _ _
        rw [hpow]
        field_simp [ne_of_gt hp_pos, ne_of_gt hp1_pos, ne_of_gt hq_pos]
      have hδ_le_ab : δ ≤ 2 * a * b / (a + b) * (Real.sin (Real.pi * (η.val : ℝ) / (L' : ℝ))) ^ 2 := by
        dsimp only [δ]; rw [← h2ab]
        exact mul_le_mul_of_nonneg_left hsin (by positivity)
      have hnorm_le_ab : ‖(a : ℂ) + (b : ℂ) * ω‖ ≤ a + b := by
        calc
          ‖(a : ℂ) + (b : ℂ) * ω‖ ≤ ‖(a : ℂ)‖ + ‖(b : ℂ) * ω‖ := norm_add_le _ _
          _ = a + b := by
            rw [norm_mul, hω_norm, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (le_of_lt ha_pos), Real.norm_of_nonneg (le_of_lt hb_pos)]
      have hdiff_sq :
          (a + b - ‖(a : ℂ) + (b : ℂ) * ω‖) * (a + b + ‖(a : ℂ) + (b : ℂ) * ω‖) =
            4 * a * b * (Real.sin (Real.pi * (η.val : ℝ) / (L' : ℝ))) ^ 2 := by linarith [hsq]
      have hden_le : a + b + ‖(a : ℂ) + (b : ℂ) * ω‖ ≤ 2 * (a + b) := by linarith
      have hnn_diff : 0 ≤ a + b - ‖(a : ℂ) + (b : ℂ) * ω‖ := by linarith
      have h1 : (a + b - ‖(a : ℂ) + (b : ℂ) * ω‖) * (2 * (a + b)) ≥
          4 * a * b * (Real.sin (Real.pi * (η.val : ℝ) / (L' : ℝ))) ^ 2 := by nlinarith
      have h2 : (2 * a * b / (a + b)) * (Real.sin (Real.pi * (η.val : ℝ) / (L' : ℝ))) ^ 2 ≤
          a + b - ‖(a : ℂ) + (b : ℂ) * ω‖ := by
        have hpos : 0 < 2 * (a + b) := by linarith
        have hmul : (2 * a * b / (a + b)) * (Real.sin (Real.pi * (η.val : ℝ) / (L' : ℝ))) ^ 2 *
            (2 * (a + b)) = 4 * a * b * (Real.sin (Real.pi * (η.val : ℝ) / (L' : ℝ))) ^ 2 := by
          field_simp [ne_of_gt (add_pos ha_pos hb_pos)]; ring
        nlinarith
      linarith
    calc
      ‖K j j‖ ≤ ‖(a : ℂ) + (b : ℂ) * ω‖ +
          ‖∑ γ ∈ Tᶜ, if (pathEnd p L 1 0 (j, 0) γ).1 = j then
            (pathProb p L j γ : ℂ) * pathPhase j (fun _ : Fin L => ω) γ else 0‖ := by
        rw [hsplitK, hpair_eq]; exact norm_add_le _ _
      _ ≤ ((a + b) - δ) +
          ∑ γ ∈ Tᶜ, if (pathEnd p L 1 0 (j, 0) γ).1 = j then pathProb p L j γ else 0 :=
        add_le_add hab_cancel hrest_le
      _ = P j j - δ := by rw [hsplitP, hD.2, hR.2.1]; dsimp only [a, b]; ring
  -- Row sum of |K| ≤ 1 - δ AND weighted column sum of |K| ≤ (1 - δ) * π_u(k)!
  set ρ : ℝ := 1 - δ
  have hP_row : ∀ j : Fin L, ∑ k : Fin L, P j k = 1 := by
    intro j
    dsimp only [P]
    rw [Finset.sum_comm]
    have hinner : ∀ γ : Fin L → Option (Fin L),
        ∑ k : Fin L, (if (pathEnd p L 1 0 (j, 0) γ).1 = k then pathProb p L j γ else 0) =
          pathProb p L j γ := fun γ => by
      rw [Finset.sum_eq_single (pathEnd p L 1 0 (j, 0) γ).1]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    exact sum_pathProb_eq_one_b20 p L j
  have hP_col : ∀ k : Fin L, ∑ j : Fin L, piFiber p L j * P j k = piFiber p L k := by
    intro k
    have hstat := kStep_stationarity_real_b20 (p := p) (L := L) (M := 1) (k := L)
      hL (Nat.coprime_one_left _) 0 (fun x => if x.1 = k then (1 : ℝ) else 0)
    have h1 :
        ∑ x : Fin L × ZMod 1, piState p L 1 x *
            ∑ γ : Fin L → Option (Fin L), pathProb p L x.1 γ *
              (if (pathEnd p L 1 0 x γ).1 = k then (1 : ℝ) else 0) =
          ∑ j : Fin L, piFiber p L j * P j k := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      have huniq : ∑ n : ZMod 1, piState p L 1 (j, n) *
          ∑ γ : Fin L → Option (Fin L), pathProb p L j γ *
            (if (pathEnd p L 1 0 (j, n) γ).1 = k then (1 : ℝ) else 0) =
          piFiber p L j * P j k := by
        rw [Finset.sum_eq_single (0 : ZMod 1)]
        · unfold piState; simp only [Nat.cast_one, div_one]; dsimp only [P]
          congr 1; refine Finset.sum_congr rfl fun γ _ => by split_ifs <;> ring
        · intro n _ hn; exact absurd (Subsingleton.elim n 0) hn
        · intro h; exact absurd (Finset.mem_univ 0) h
      exact huniq
    have h2 :
        ∑ x : Fin L × ZMod 1, piState p L 1 x * (if x.1 = k then (1 : ℝ) else 0) = piFiber p L k := by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single (0 : ZMod 1)]
        · simp [piState]
        · intro n _ hn; exact absurd (Subsingleton.elim n 0) hn
        · intro h; exact absurd (Finset.mem_univ 0) h
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ k) h
    linarith [hstat, h1, h2]
  have hK_row : ∀ j : Fin L, ∑ k : Fin L, ‖K j k‖ ≤ ρ := by
    intro j
    rw [← Finset.add_sum_erase Finset.univ (fun k => ‖K j k‖) (Finset.mem_univ j)]
    have hrest : ∑ k ∈ Finset.univ.erase j, ‖K j k‖ ≤ ∑ k ∈ Finset.univ.erase j, P j k :=
      Finset.sum_le_sum fun k _ => hK_le_P j k
    have hPsplit := Finset.add_sum_erase Finset.univ (fun k => P j k) (Finset.mem_univ j)
    linarith [hdiag_cancel j, hrest, hPsplit, hP_row j]
  have hK_col : ∀ k : Fin L, ∑ j : Fin L, piFiber p L j * ‖K j k‖ ≤ ρ * piFiber p L k := by
    intro k
    rw [← Finset.add_sum_erase Finset.univ (fun j => piFiber p L j * ‖K j k‖) (Finset.mem_univ k)]
    have hrest : ∑ j ∈ Finset.univ.erase k, piFiber p L j * ‖K j k‖ ≤
        ∑ j ∈ Finset.univ.erase k, piFiber p L j * P j k :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hK_le_P j k) (le_of_lt (piFiber_pos_b20 hp (by omega) j))
    have hdiag := mul_le_mul_of_nonneg_left (hdiag_cancel k)
      (le_of_lt (piFiber_pos_b20 hp (by omega) k))
    have hPsplit := Finset.add_sum_erase Finset.univ (fun j => piFiber p L j * P j k) (Finset.mem_univ k)
    linarith [hdiag, hrest, hPsplit, hP_col k]
  -- 3-line Cauchy-Schwarz Schur test!
  have hρ_nn : 0 ≤ ρ := by
    have h0 := hK_row ⟨0, by omega⟩
    have hnn : 0 ≤ ∑ k : Fin L, ‖K ⟨0, by omega⟩ k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hcs_row : ∀ j : Fin L,
      ‖kStepFiberOp p L ω L g j‖ ^ 2 ≤ ρ * ∑ k : Fin L, ‖K j k‖ * ‖g k‖ ^ 2 := by
    intro j
    rw [haction j]
    have htri : ‖∑ k : Fin L, K j k * g k‖ ≤
        ∑ k : Fin L, Real.sqrt ‖K j k‖ * (Real.sqrt ‖K j k‖ * ‖g k‖) := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_mul, ← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
    have hsq1 : ‖∑ k : Fin L, K j k * g k‖ ^ 2 ≤
        (∑ k : Fin L, Real.sqrt ‖K j k‖ * (Real.sqrt ‖K j k‖ * ‖g k‖)) ^ 2 := by
      have hnn : 0 ≤ ‖∑ k : Fin L, K j k * g k‖ := norm_nonneg _
      nlinarith
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L))
      (fun k => Real.sqrt ‖K j k‖) (fun k => Real.sqrt ‖K j k‖ * ‖g k‖)
    have h1 : ∑ k : Fin L, (Real.sqrt ‖K j k‖) ^ 2 = ∑ k : Fin L, ‖K j k‖ :=
      Finset.sum_congr rfl fun k _ => Real.sq_sqrt (norm_nonneg _)
    have h2 : ∑ k : Fin L, (Real.sqrt ‖K j k‖ * ‖g k‖) ^ 2 = ∑ k : Fin L, ‖K j k‖ * ‖g k‖ ^ 2 :=
      Finset.sum_congr rfl fun k _ => by rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
    rw [h1, h2] at hcs
    have h3 : (∑ k : Fin L, ‖K j k‖) * (∑ k : Fin L, ‖K j k‖ * ‖g k‖ ^ 2) ≤
        ρ * ∑ k : Fin L, ‖K j k‖ * ‖g k‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hK_row j)
        (Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))
    linarith
  calc
    fiberL2PiSqNorm p L (kStepFiberOp p L ω L g) =
        ∑ j : Fin L, piFiber p L j * ‖kStepFiberOp p L ω L g j‖ ^ 2 := rfl
    _ ≤ ∑ j : Fin L, piFiber p L j * (ρ * ∑ k : Fin L, ‖K j k‖ * ‖g k‖ ^ 2) :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hcs_row j) (le_of_lt (piFiber_pos_b20 hp (by omega) j))
    _ = ρ * ∑ k : Fin L, (∑ j : Fin L, piFiber p L j * ‖K j k‖) * ‖g k‖ ^ 2 := by
      have h1 :
          ∑ j : Fin L, piFiber p L j * (ρ * ∑ k : Fin L, ‖K j k‖ * ‖g k‖ ^ 2) =
            ρ * ∑ j : Fin L, ∑ k : Fin L, (piFiber p L j * ‖K j k‖) * ‖g k‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, mul_comm (piFiber p L j) ρ, mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [h1, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
    _ ≤ ρ * ∑ k : Fin L, (ρ * piFiber p L k) * ‖g k‖ ^ 2 :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hK_col k) (sq_nonneg _)) hρ_nn
    _ = ρ ^ 2 * fiberL2PiSqNorm p L g := by
      unfold fiberL2PiSqNorm
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring

private theorem fiberOp_contraction_b20 {p L : ℕ} [NeZero L] (hp : 1 ≤ p) (hL : 2 ≤ L)
    {ω : ℂ} (hω : ‖ω‖ = 1) (g : Fin L → ℂ) :
    fiberL2PiSqNorm p L (fiberOp p L ω g) ≤ fiberL2PiSqNorm p L g := by
  have h1 := markovOp_contraction_b20 (M := 1) hp hL (Nat.coprime_one_left _) 0 hω
    (fun x : Fin L × ZMod 1 => g x.1)
  have hL_eq : ∀ h : Fin L → ℂ,
      l2PiSqNorm p L 1 (fun x : Fin L × ZMod 1 => h x.1) = fiberL2PiSqNorm p L h := by
    intro h
    unfold l2PiSqNorm fiberL2PiSqNorm piState
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (0 : ZMod 1)]
    · simp
    · intro n _ hn; exact absurd (Subsingleton.elim n 0) hn
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  have hop : markovOp p L 1 0 ω (fun x : Fin L × ZMod 1 => g x.1) =
      fun x : Fin L × ZMod 1 => fiberOp p L ω g x.1 := by
    funext ⟨j, n⟩
    unfold markovOp fiberOp
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only; rw [stepNext_fst_eq_b20]
  rw [hop, hL_eq, hL_eq] at h1
  exact h1

private theorem kStepFiberOp_add_b20 (p L : ℕ) [NeZero L] (ω : ℂ) :
    ∀ (a b : ℕ) (g : Fin L → ℂ),
      kStepFiberOp p L ω (a + b) g = kStepFiberOp p L ω b (kStepFiberOp p L ω a g)
  | _, 0, _ => rfl
  | a, b + 1, g => by
      dsimp only [kStepFiberOp]
      exact congrArg (fiberOp p L ω) (kStepFiberOp_add_b20 p L ω a b g)

private theorem kStepFiberOp_mul_L_contraction_b20 {p L L' : ℕ} [NeZero L] [NeZero L']
    (hp : 1 ≤ p) (hL : 2 ≤ L) (hL' : 2 ≤ L') {η : ZMod L'} (hη : η ≠ 0) :
    ∀ (m : ℕ) (g : Fin L → ℂ),
      fiberL2PiSqNorm p L
          (kStepFiberOp p L (Complex.exp (2 * Real.pi * Complex.I * ((η.val : ℂ) / (L' : ℂ))))
            (L * m) g) ≤
        ((1 - (2 / ((p : ℝ) + 1)) * geomWeight p L * (Real.sin (Real.pi / (L' : ℝ))) ^ 2) ^ m) ^ 2 *
          fiberL2PiSqNorm p L g
  | 0, g => by simp [kStepFiberOp]
  | m + 1, g => by
      set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((η.val : ℂ) / (L' : ℂ)))
      set ρ : ℝ := 1 - (2 / ((p : ℝ) + 1)) * geomWeight p L * (Real.sin (Real.pi / (L' : ℝ))) ^ 2
      have hmul : L * (m + 1) = L * m + L := by ring
      rw [hmul, kStepFiberOp_add_b20]
      have h1 := fiber_schur_L_step_contraction_b20 (p := p) (L := L) (L' := L') hp hL hL' hη
        (kStepFiberOp p L ω (L * m) g)
      have h2 := kStepFiberOp_mul_L_contraction_b20 (p := p) (L := L) (L' := L') hp hL hL' hη m g
      have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ρ)
      have hpow : ρ ^ 2 * (ρ ^ m) ^ 2 = (ρ ^ (m + 1)) ^ 2 := by rw [pow_succ]; ring
      have hle := le_trans h1 h3
      rwa [← mul_assoc, hpow] at hle

private theorem markovOp_fiber_const_b20 (p L M : ℕ) [NeZero L] [NeZero M] (c : ℤ) (ω : ℂ)
    (g : Fin L → ℂ) :
    markovOp p L M c ω (fun x => g x.1) = fun x => fiberOp p L ω g x.1 := by
  funext ⟨j, n⟩
  unfold markovOp fiberOp
  refine Finset.sum_congr rfl fun b _ => ?_
  dsimp only; rw [stepNext_fst_eq_b20]

private theorem kStepMarkovOp_fiber_const_b20 (p L M : ℕ) [NeZero L] [NeZero M] (c : ℤ) (ω : ℂ) :
    ∀ (k : ℕ) (g : Fin L → ℂ),
      kStepMarkovOp p L M c (fun _ : Fin k => ω) (fun x => g x.1) =
        fun x => kStepFiberOp p L ω k g x.1
  | 0, _ => rfl
  | k + 1, g => by
      dsimp only [kStepMarkovOp, kStepFiberOp]
      rw [kStepMarkovOp_fiber_const_b20 p L M c ω k g, markovOp_fiber_const_b20]

private theorem markovOp_add_b20 (p L M : ℕ) [NeZero L] [NeZero M] (c : ℤ) (φ : ℂ)
    (f₁ f₂ : Fin L × ZMod M → ℂ) :
    markovOp p L M c φ (fun x => f₁ x + f₂ x) =
      fun x => markovOp p L M c φ f₁ x + markovOp p L M c φ f₂ x := by
  funext x
  unfold markovOp
  simp_rw [mul_add, Finset.sum_add_distrib]

private theorem kStepMarkovOp_add_b20 (p L M : ℕ) [NeZero L] [NeZero M] (c : ℤ) :
    ∀ {k : ℕ} (φ : Fin k → ℂ) (f₁ f₂ : Fin L × ZMod M → ℂ),
      kStepMarkovOp p L M c φ (fun x => f₁ x + f₂ x) =
        fun x => kStepMarkovOp p L M c φ f₁ x + kStepMarkovOp p L M c φ f₂ x
  | 0, _, _, _ => rfl
  | _ + 1, φ, f₁, f₂ => by
      dsimp only [kStepMarkovOp]
      rw [kStepMarkovOp_add_b20 p L M c (fun t => φ t.castSucc) f₁ f₂, markovOp_add_b20]

private theorem markovOp_fiberZeroMean_b20 {p L M : ℕ} [NeZero L] [NeZero M]
    (hcop : Nat.Coprime M (2 * p)) (c : ℤ) (φ : ℂ)
    {f : Fin L × ZMod M → ℂ} (hf : IsFiberZeroMean f) :
    IsFiberZeroMean (markovOp p L M c φ f) := by
  have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop).1.symm
  intro j
  unfold markovOp
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => ?_
  dsimp only
  rw [← Finset.mul_sum]
  have hinner : ∑ n : ZMod M, f (stepNext p L M c (j, n) b) = 0 := by
    by_cases h0 : j.val = 0
    · cases b with
      | none =>
          simp only [stepNext, h0, ↓reduceIte]
          rw [sum_zmod_doubling_b20 hcop2
            (fun m => f (⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.zero_lt_one⟩, m))]
          exact hf _
      | some k =>
          simp only [stepNext, h0, ↓reduceIte]
          rw [sum_zmod_oddBranch_b20 hcop c (fun m => f (k, m))]
          exact hf _
    · cases b with
      | none =>
          simp only [stepNext, h0, ↓reduceIte]
          rw [sum_zmod_doubling_b20 hcop2
            (fun m => f (⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩, m))]
          exact hf _
      | some k =>
          simp only [stepNext, h0, ↓reduceIte]
          exact hf j
  rw [hinner, mul_zero]

private theorem kStepMarkovOp_fiberZeroMean_b20 {p L M : ℕ} [NeZero L] [NeZero M]
    (hcop : Nat.Coprime M (2 * p)) (c : ℤ) :
    ∀ {k : ℕ} (φ : Fin k → ℂ) {f : Fin L × ZMod M → ℂ}, IsFiberZeroMean f →
      IsFiberZeroMean (kStepMarkovOp p L M c φ f)
  | 0, _, _, hf => hf
  | _ + 1, _, _, hf =>
      markovOp_fiberZeroMean_b20 hcop c _ (kStepMarkovOp_fiberZeroMean_b20 hcop c _ hf)

private theorem l2PiSqNorm_orth_decomp_b20 (p L M : ℕ) [NeZero L] [NeZero M]
    (g : Fin L → ℂ) {h : Fin L × ZMod M → ℂ} (hh : IsFiberZeroMean h) :
    l2PiSqNorm p L M (fun x => g x.1 + h x) = fiberL2PiSqNorm p L g + l2PiSqNorm p L M h := by
  unfold l2PiSqNorm fiberL2PiSqNorm piState
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hexp : ∀ n : ZMod M,
      ‖g j + h (j, n)‖ ^ 2 = ‖g j‖ ^ 2 + ‖h (j, n)‖ ^ 2 + 2 * (h (j, n) * star (g j)).re := by
    intro n
    have hsub := norm_sub_sq_complex_b20 (h (j, n)) (-g j)
    have hrew : h (j, n) - -g j = g j + h (j, n) := by ring
    rw [hrew, norm_neg, star_neg, mul_neg, Complex.neg_re] at hsub
    linarith
  simp_rw [hexp, mul_add, Finset.sum_add_distrib]
  have hzero : ∑ n : ZMod M, (piFiber p L j / (M : ℝ)) * (2 * (h (j, n) * star (g j)).re) = 0 := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Complex.re_sum, ← Finset.sum_mul, hh j, zero_mul,
      Complex.zero_re, mul_zero, mul_zero]
  rw [hzero, add_zero, Finset.sum_const, Finset.card_univ, ZMod.card M, nsmul_eq_mul]
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have hconst : (M : ℝ) * (piFiber p L j / (M : ℝ) * ‖g j‖ ^ 2) = piFiber p L j * ‖g j‖ ^ 2 := by
    field_simp [hMne]
  rw [hconst]

private theorem orth_V0_Vperp_max_bound_b20 {p L M : ℕ} [NeZero L] [NeZero M]
    (hp : 1 ≤ p) (hcop : Nat.Coprime M (2 * p)) (c : ℤ) (ω : ℂ) {k : ℕ}
    {ρ0 ρV : ℝ} (hρ0_nn : 0 ≤ ρ0) (hρV_nn : 0 ≤ ρV)
    (h0 : ∀ g : Fin L → ℂ, fiberL2PiSqNorm p L (kStepFiberOp p L ω k g) ≤ ρ0 * fiberL2PiSqNorm p L g)
    (hV : ∀ h : Fin L × ZMod M → ℂ, IsFiberZeroMean h →
      l2PiSqNorm p L M (kStepMarkovOp p L M c (fun _ : Fin k => ω) h) ≤ ρV * l2PiSqNorm p L M h)
    (f : Fin L × ZMod M → ℂ) :
    l2PiSqNorm p L M (kStepMarkovOp p L M c (fun _ : Fin k => ω) f) ≤
      max ρ0 ρV * l2PiSqNorm p L M f := by
  let g : Fin L → ℂ := fun j => (∑ n : ZMod M, f (j, n)) / (M : ℂ)
  let h : Fin L × ZMod M → ℂ := fun x => f x - g x.1
  have hh_zm : IsFiberZeroMean h := by
    intro j
    dsimp only [h, g]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card M, nsmul_eq_mul]
    have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
    field_simp [hMne]; ring
  have hf_eq : f = fun x => g x.1 + h x := by funext x; dsimp only [h]; ring
  have hf_sq : l2PiSqNorm p L M f = fiberL2PiSqNorm p L g + l2PiSqNorm p L M h := by
    conv_lhs => rw [hf_eq]
    exact l2PiSqNorm_orth_decomp_b20 p L M g hh_zm
  have hQ_eq :
      kStepMarkovOp p L M c (fun _ : Fin k => ω) f =
        fun x => kStepFiberOp p L ω k g x.1 +
          kStepMarkovOp p L M c (fun _ : Fin k => ω) h x := by
    conv_lhs => rw [hf_eq]
    rw [kStepMarkovOp_add_b20, kStepMarkovOp_fiber_const_b20]
  have hQ_zm := kStepMarkovOp_fiberZeroMean_b20 hcop c (fun _ : Fin k => ω) hh_zm
  have hQ_sq :
      l2PiSqNorm p L M (kStepMarkovOp p L M c (fun _ : Fin k => ω) f) =
        fiberL2PiSqNorm p L (kStepFiberOp p L ω k g) +
          l2PiSqNorm p L M (kStepMarkovOp p L M c (fun _ : Fin k => ω) h) := by
    rw [hQ_eq]
    exact l2PiSqNorm_orth_decomp_b20 p L M _ hQ_zm
  have h1 := le_trans (h0 g) (mul_le_mul_of_nonneg_right (le_max_left ρ0 ρV)
    (fiberL2PiSqNorm_nonneg_b20 hp g))
  have h2 := le_trans (hV h hh_zm) (mul_le_mul_of_nonneg_right (le_max_right ρ0 ρV)
    (l2PiSqNorm_nonneg_b20 hp h))
  have _ := hρ0_nn; have _ := hρV_nn
  rw [hQ_sq, hf_sq]; linarith

/-! ### `3`-Step Single-Mode Orthogonality (`32 ≤ 36`) for `2D_{z ≠ 0}` & `3D_{ξ ≠ 0}` -/

private theorem three_step_single_mode_orth_defect_b20 {p L M : ℕ} [NeZero L] [NeZero M]
    (hp : 1 ≤ p) (hL : 2 ≤ L) (hcop : Nat.Coprime M (2 * p * (p - 1)))
    (c : ℤ) {φ : Fin 3 → ℂ} (hφ : ∀ t, ‖φ t‖ = 1)
    {rStar : ZMod M} (hrStar : rStar ≠ 0) (f : Fin L × ZMod M → ℂ)
    (heps : l2PiSqNorm p L M f -
        ∑ k : Fin L, piFiber p L k * (‖dft_b20 (fun n => f (k, n)) rStar‖ ^ 2 / ((M : ℝ) ^ 2)) ≤
      (1 / 7 : ℝ) * l2PiSqNorm p L M f) :
    (2 * (p : ℝ) ^ 2 / (7 * ((p : ℝ) + 1) ^ 5)) * l2PiSqNorm p L M f ≤
      l2PiSqNorm p L M f - l2PiSqNorm p L M (kStepMarkovOp p L M c φ f) := by
  have hcop2p : Nat.Coprime M (2 * p) := (Nat.coprime_mul_iff_right.1 hcop).1
  have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop2p).1.symm
  have hcopp : Nat.Coprime p M := (Nat.coprime_mul_iff_right.1 hcop2p).2.symm
  have hcopp1 : Nat.Coprime (p - 1) M := (Nat.coprime_mul_iff_right.1 hcop).2.symm
  have hu2 : IsUnit (2 : ZMod M) := by simpa using isUnit_natCast_of_coprime_b20 (a := 2) hcop2
  have hup : IsUnit (p : ZMod M) := isUnit_natCast_of_coprime_b20 hcopp
  have hup1 : IsUnit (((p - 1 : ℕ) : ZMod M)) := isUnit_natCast_of_coprime_b20 hcopp1
  have hpinv : IsUnit (p : ZMod M)⁻¹ := isUnit_inv_zmod_b20 hup
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (NeZero.pos M)
  let j0 : Fin L := ⟨0, by omega⟩
  -- Step 1: Extract the weighted-centroid cross-pair bound on {path3A k, path3B k} from 3-step variance!
  let enc : Fin L × Bool → (Fin 3 → Option (Fin L)) :=
    fun kb => if kb.2 then path3B_b20 hL kb.1 else path3A_b20 hL kb.1
  have henc_inj : Function.Injective enc := by
    intro ⟨k1, b1⟩ ⟨k2, b2⟩ h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    cases b1 <;> cases b2
    · simp only [enc, path3A_b20, Bool.false_eq_true, ↓reduceIte] at h0
      exact Prod.ext (Option.some.inj h0) rfl
    · simp only [enc, path3A_b20, path3B_b20, Bool.false_eq_true, ↓reduceIte] at h1
      exact absurd h1 (by simp)
    · simp only [enc, path3A_b20, path3B_b20, Bool.false_eq_true, ↓reduceIte] at h1
      exact absurd h1 (by simp)
    · simp only [enc, path3B_b20, ↓reduceIte] at h0
      exact Prod.ext (Option.some.inj h0) rfl
  let S : Finset (Fin 3 → Option (Fin L)) := Finset.univ.image enc
  have hW_S : ∑ γ ∈ S, pathProb p L j0 γ = (1 - geomWeight p L) / ((p : ℝ) + 1) := by
    rw [Finset.sum_image (fun _ _ _ _ h => henc_inj h), Fintype.sum_prod_type]
    have hrow : ∀ k : Fin L,
        ∑ b : Bool, pathProb p L j0 (enc (k, b)) =
          (1 / ((p : ℝ) + 1) ^ 2) * geomWeight p k.val := fun k => by
      simp only [Fintype.sum_bool, enc, Bool.false_eq_true, ↓reduceIte]
      rw [path3A_prob_b20, path3B_prob_b20]
      have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hp1]
    simp_rw [hrow, ← Finset.mul_sum]
    have hZ : ∑ k : Fin L, geomWeight p k.val = ((p : ℝ) + 1) * (1 - geomWeight p L) :=
      geomNormZ_eq_b20 p L
    rw [hZ]
    have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hp1]
  have hW_compl : (p : ℝ) / ((p : ℝ) + 1) ≤ ∑ γ ∈ Sᶜ, pathProb p L j0 γ := by
    have htot := Finset.sum_add_sum_compl S (fun γ => pathProb p L j0 γ)
    rw [sum_pathProb_eq_one_b20, hW_S] at htot
    have hnn : 0 ≤ geomWeight p L / ((p : ℝ) + 1) := by
      exact div_nonneg (le_of_lt (geomWeight_pos_b20 hp L)) (by positivity)
    have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
    have h1 : 1 - (1 - geomWeight p L) / ((p : ℝ) + 1) =
        (p : ℝ) / ((p : ℝ) + 1) + geomWeight p L / ((p : ℝ) + 1) := by
      field_simp [hp1]; ring
    linarith
  -- Define unitary operators U1, U2 on Fin L × ZMod M → ℂ corresponding to path3A and path3B
  let U1 : (Fin L × ZMod M → ℂ) → (Fin L × ZMod M → ℂ) :=
    fun h x => pathPhase j0 φ (path3A_b20 hL x.1) * h (pathEnd p L M c (j0, x.2) (path3A_b20 hL x.1))
  let U2 : (Fin L × ZMod M → ℂ) → (Fin L × ZMod M → ℂ) :=
    fun h x => pathPhase j0 φ (path3B_b20 hL x.1) * h (pathEnd p L M c (j0, x.2) (path3B_b20 hL x.1))
  have hvar3 :
      ((p : ℝ) ^ 2 / ((p : ℝ) + 1) ^ 5) * l2PiSqNorm p L M (fun x => U1 f x - U2 f x) ≤
        l2PiSqNorm p L M f - l2PiSqNorm p L M (kStepMarkovOp p L M c φ f) := by
    have hpt_n : ∀ n : ZMod M,
        ((p : ℝ) ^ 2 / ((p : ℝ) + 1) ^ 5) *
            ∑ k : Fin L, geomWeight p k.val * ‖U1 f (k, n) - U2 f (k, n)‖ ^ 2 ≤
          (1 / 2 : ℝ) * ∑ γ₁ : Fin 3 → Option (Fin L), ∑ γ₂ : Fin 3 → Option (Fin L),
            pathProb p L j0 γ₁ * pathProb p L j0 γ₂ *
              ‖pathPhase j0 φ γ₁ * f (pathEnd p L M c (j0, n) γ₁) -
                pathPhase j0 φ γ₂ * f (pathEnd p L M c (j0, n) γ₂)‖ ^ 2 := by
      intro n
      let v : (Fin 3 → Option (Fin L)) → ℂ :=
        fun γ => pathPhase j0 φ γ * f (pathEnd p L M c (j0, n) γ)
      let F : (Fin 3 → Option (Fin L)) → (Fin 3 → Option (Fin L)) → ℝ :=
        fun γ₁ γ₂ => pathProb p L j0 γ₁ * pathProb p L j0 γ₂ * ‖v γ₁ - v γ₂‖ ^ 2
      have hF_nn : ∀ a b, 0 ≤ F a b := fun a b =>
        mul_nonneg (mul_nonneg (pathProb_nonneg_b20 p L _ _) (pathProb_nonneg_b20 p L _ _))
          (sq_nonneg _)
      have hF_sym : ∀ a b, F a b = F b a := fun a b => by
        dsimp only [F]; rw [norm_sub_rev]; ring
      have hcross_le :
          ∑ γ ∈ Sᶜ, ∑ γ' ∈ S, F γ γ' ≤
            (1 / 2 : ℝ) * ∑ γ₁ : Fin 3 → Option (Fin L), ∑ γ₂ : Fin 3 → Option (Fin L), F γ₁ γ₂ := by
        have h1 := (Finset.sum_add_sum_compl S (fun γ₁ => ∑ γ₂, F γ₁ γ₂)).symm
        have h2 : ∑ γ₁ ∈ S, ∑ γ₂, F γ₁ γ₂ =
            (∑ γ₁ ∈ S, ∑ γ₂ ∈ S, F γ₁ γ₂) + (∑ γ₁ ∈ S, ∑ γ₂ ∈ Sᶜ, F γ₁ γ₂) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun γ₁ _ => (Finset.sum_add_sum_compl S (fun γ₂ => F γ₁ γ₂)).symm
        have h3 : ∑ γ₁ ∈ Sᶜ, ∑ γ₂, F γ₁ γ₂ =
            (∑ γ₁ ∈ Sᶜ, ∑ γ₂ ∈ S, F γ₁ γ₂) + (∑ γ₁ ∈ Sᶜ, ∑ γ₂ ∈ Sᶜ, F γ₁ γ₂) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun γ₁ _ => (Finset.sum_add_sum_compl S (fun γ₂ => F γ₁ γ₂)).symm
        have hsym_sum : ∑ γ₁ ∈ S, ∑ γ₂ ∈ Sᶜ, F γ₁ γ₂ = ∑ γ₁ ∈ Sᶜ, ∑ γ₂ ∈ S, F γ₁ γ₂ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hF_sym b a
        have hnn1 : 0 ≤ ∑ γ₁ ∈ S, ∑ γ₂ ∈ S, F γ₁ γ₂ :=
          Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hF_nn a b
        have hnn2 : 0 ≤ ∑ γ₁ ∈ Sᶜ, ∑ γ₂ ∈ Sᶜ, F γ₁ γ₂ :=
          Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hF_nn a b
        linarith
      have hinner_lb : ∀ γ ∈ Sᶜ,
          pathProb p L j0 γ * (((p : ℝ) / ((p : ℝ) + 1) ^ 4) *
              ∑ k : Fin L, geomWeight p k.val * ‖U1 f (k, n) - U2 f (k, n)‖ ^ 2) ≤
            ∑ γ' ∈ S, F γ γ' := by
        intro γ _
        rw [Finset.sum_image (fun _ _ _ _ h => henc_inj h), Fintype.sum_prod_type]
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        simp only [Fintype.sum_bool, F, enc, Bool.false_eq_true, ↓reduceIte]
        rw [path3A_prob_b20, path3B_prob_b20]
        have hcent := weighted_two_point_centroid_b20 (a := 1) (b := (p : ℝ))
          zero_le_one (by positivity) (by positivity)
          (v γ) (v (path3A_b20 hL k)) (v (path3B_b20 hL k))
        have hscale_nn : 0 ≤ pathProb p L j0 γ * ((1 / ((p : ℝ) + 1) ^ 3) * geomWeight p k.val) :=
          mul_nonneg (pathProb_nonneg_b20 p L _ _)
            (mul_nonneg (by positivity) (le_of_lt (geomWeight_pos_b20 hp k.val)))
        have hmul := mul_le_mul_of_nonneg_left hcent hscale_nn
        have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
        have hl : pathProb p L j0 γ * ((p : ℝ) / ((p : ℝ) + 1) ^ 4) *
            (geomWeight p k.val * ‖U1 f (k, n) - U2 f (k, n)‖ ^ 2) =
            pathProb p L j0 γ * ((1 / ((p : ℝ) + 1) ^ 3) * geomWeight p k.val) *
              (1 * (p : ℝ) / (1 + (p : ℝ)) * ‖v (path3A_b20 hL k) - v (path3B_b20 hL k)‖ ^ 2) := by
          dsimp only [U1, U2, v]; field_simp [hp1]; ring
        have hr : pathProb p L j0 γ * ((1 / ((p : ℝ) + 1) ^ 3) * geomWeight p k.val) *
            (1 * ‖v γ - v (path3A_b20 hL k)‖ ^ 2 + (p : ℝ) * ‖v γ - v (path3B_b20 hL k)‖ ^ 2) =
            pathProb p L j0 γ * ((p : ℝ) / ((p : ℝ) + 1) ^ 3 * geomWeight p k.val) *
              ‖v γ - v (path3B_b20 hL k)‖ ^ 2 +
            pathProb p L j0 γ * (1 / ((p : ℝ) + 1) ^ 3 * geomWeight p k.val) *
              ‖v γ - v (path3A_b20 hL k)‖ ^ 2 := by ring
        linarith
      have hsum_compl := Finset.sum_le_sum hinner_lb
      rw [← Finset.sum_mul] at hsum_compl
      have hP_nn : 0 ≤ ((p : ℝ) / ((p : ℝ) + 1) ^ 4) *
          ∑ k : Fin L, geomWeight p k.val * ‖U1 f (k, n) - U2 f (k, n)‖ ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ =>
          mul_nonneg (le_of_lt (geomWeight_pos_b20 hp k.val)) (sq_nonneg _))
      have hstep2 := mul_le_mul_of_nonneg_right hW_compl hP_nn
      have hrew : ((p : ℝ) / ((p : ℝ) + 1)) *
          (((p : ℝ) / ((p : ℝ) + 1) ^ 4) *
            ∑ k : Fin L, geomWeight p k.val * ‖U1 f (k, n) - U2 f (k, n)‖ ^ 2) =
          ((p : ℝ) ^ 2 / ((p : ℝ) + 1) ^ 5) *
            ∑ k : Fin L, geomWeight p k.val * ‖U1 f (k, n) - U2 f (k, n)‖ ^ 2 := by
        have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hp1]
      linarith
    have hvar := kStep_markov_variance_identity_b20 hL hcop2p c hφ f
    have hkeep0 :
        ∑ n : ZMod M, piState p L M (j0, n) *
            (((p : ℝ) ^ 2 / ((p : ℝ) + 1) ^ 5) *
              ∑ k : Fin L, geomWeight p k.val * ‖U1 f (k, n) - U2 f (k, n)‖ ^ 2) ≤
          l2PiSqNorm p L M f - l2PiSqNorm p L M (kStepMarkovOp p L M c φ f) := by
      have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod M))) fun n _ =>
        mul_le_mul_of_nonneg_left (hpt_n n) (le_of_lt (piState_pos_b20 hp (by omega) (j0, n)))
      rw [hvar, Fintype.sum_prod_type, Finset.mul_sum]
      have hsingle := Finset.single_le_sum
        (f := fun j : Fin L => (1 / 2 : ℝ) * ∑ n : ZMod M, piState p L M (j, n) *
          ∑ γ₁ : Fin 3 → Option (Fin L), ∑ γ₂ : Fin 3 → Option (Fin L),
            pathProb p L j γ₁ * pathProb p L j γ₂ *
              ‖pathPhase j φ γ₁ * f (pathEnd p L M c (j, n) γ₁) -
                pathPhase j φ γ₂ * f (pathEnd p L M c (j, n) γ₂)‖ ^ 2)
        (fun j _ => mul_nonneg (by norm_num) (Finset.sum_nonneg fun n _ =>
          mul_nonneg (le_of_lt (piState_pos_b20 hp (by omega) (j, n)))
            (Finset.sum_nonneg fun γ₁ _ => Finset.sum_nonneg fun γ₂ _ =>
              mul_nonneg (mul_nonneg (pathProb_nonneg_b20 p L _ _) (pathProb_nonneg_b20 p L _ _))
                (sq_nonneg _))))
        (Finset.mem_univ j0)
      rw [Finset.mul_sum] at hsingle
      have heq :
          ∑ n : ZMod M, (1 / 2 : ℝ) * (piState p L M (j0, n) *
              ∑ γ₁ : Fin 3 → Option (Fin L), ∑ γ₂ : Fin 3 → Option (Fin L),
                pathProb p L j0 γ₁ * pathProb p L j0 γ₂ *
                  ‖pathPhase j0 φ γ₁ * f (pathEnd p L M c (j0, n) γ₁) -
                    pathPhase j0 φ γ₂ * f (pathEnd p L M c (j0, n) γ₂)‖ ^ 2) =
            ∑ n : ZMod M, piState p L M (j0, n) *
              ((1 / 2 : ℝ) * ∑ γ₁ : Fin 3 → Option (Fin L), ∑ γ₂ : Fin 3 → Option (Fin L),
                pathProb p L j0 γ₁ * pathProb p L j0 γ₂ *
                  ‖pathPhase j0 φ γ₁ * f (pathEnd p L M c (j0, n) γ₁) -
                    pathPhase j0 φ γ₂ * f (pathEnd p L M c (j0, n) γ₂)‖ ^ 2) :=
        Finset.sum_congr rfl fun n _ => by ring
      linarith
    have hlhs :
        ∑ n : ZMod M, piState p L M (j0, n) *
            (((p : ℝ) ^ 2 / ((p : ℝ) + 1) ^ 5) *
              ∑ k : Fin L, geomWeight p k.val * ‖U1 f (k, n) - U2 f (k, n)‖ ^ 2) =
          ((p : ℝ) ^ 2 / ((p : ℝ) + 1) ^ 5) * l2PiSqNorm p L M (fun x => U1 f x - U2 f x) := by
      unfold l2PiSqNorm piState
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      have hcomm :
          ∑ n : ZMod M, (piFiber p L j0 / (M : ℝ)) *
              (((p : ℝ) ^ 2 / ((p : ℝ) + 1) ^ 5) *
                ∑ k : Fin L, geomWeight p k.val * ‖U1 f (k, n) - U2 f (k, n)‖ ^ 2) =
            ∑ k : Fin L, ∑ n : ZMod M,
              (piFiber p L j0 / (M : ℝ)) * ((p : ℝ) ^ 2 / ((p : ℝ) + 1) ^ 5) *
                geomWeight p k.val * ‖U1 f (k, n) - U2 f (k, n)‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hcomm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      unfold piFiber geomWeight
      simp only [j0, pow_zero]
      ring
    rwa [hlhs] at hkeep0
  -- Step 2: Decompose f(k, n) = α_k charMod M rStar n + g(k, n), prove U1(α e_{r*}) ⊥ U2(α e_{r*}),
  --         and apply 32 ≤ 36 reverse triangle inequality!
  let α : Fin L → ℂ := fun k => dft_b20 (fun n => f (k, n)) rStar / (M : ℂ)
  let hRes : Fin L × ZMod M → ℂ := fun x => α x.1 * charMod M rStar x.2
  let g : Fin L × ZMod M → ℂ := fun x => f x - hRes x
  have hhRes_sq :
      l2PiSqNorm p L M hRes =
        ∑ k : Fin L, piFiber p L k * (‖dft_b20 (fun n => f (k, n)) rStar‖ ^ 2 / ((M : ℝ) ^ 2)) := by
    unfold l2PiSqNorm piState
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpt : ∀ n : ZMod M, ‖hRes (k, n)‖ ^ 2 = ‖dft_b20 (fun m => f (k, m)) rStar‖ ^ 2 / ((M : ℝ) ^ 2) := by
      intro n
      dsimp only [hRes, α]
      rw [norm_mul, charMod_norm_b20, mul_one, norm_div, Complex.norm_natCast, div_pow]
    simp_rw [hpt]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card M, nsmul_eq_mul]
    field_simp [ne_of_gt hMpos]
  have hg_sq : l2PiSqNorm p L M g = l2PiSqNorm p L M f - l2PiSqNorm p L M hRes := by
    have hpyth : l2PiSqNorm p L M f = l2PiSqNorm p L M hRes + l2PiSqNorm p L M g := by
      unfold l2PiSqNorm piState
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hfg : ∀ n : ZMod M, f (k, n) = hRes (k, n) + g (k, n) := fun n => by
        dsimp only [g]; ring
      have hexp : ∀ n : ZMod M,
          ‖f (k, n)‖ ^ 2 = ‖hRes (k, n)‖ ^ 2 + ‖g (k, n)‖ ^ 2 +
            2 * (g (k, n) * star (hRes (k, n))).re := by
        intro n
        rw [hfg n]
        have hsub := norm_sub_sq_complex_b20 (g (k, n)) (-hRes (k, n))
        have hrew : g (k, n) - -hRes (k, n) = hRes (k, n) + g (k, n) := by ring
        rw [hrew, norm_neg, star_neg, mul_neg, Complex.neg_re] at hsub
        linarith
      simp_rw [hexp, mul_add, Finset.sum_add_distrib]
      have horth : ∑ n : ZMod M, g (k, n) * star (charMod M rStar n) = 0 := by
        have h1 : ∑ n : ZMod M, (f (k, n) - α k * charMod M rStar n) * star (charMod M rStar n) =
            dft_b20 (fun m => f (k, m)) rStar -
              α k * ∑ n : ZMod M, charMod M rStar n * star (charMod M rStar n) := by
          unfold dft_b20
          simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
        change ∑ n : ZMod M, (f (k, n) - α k * charMod M rStar n) * star (charMod M rStar n) = 0
        rw [h1]
        have hu : ∀ n : ZMod M, charMod M rStar n * star (charMod M rStar n) = 1 := fun n => by
          rw [Complex.star_def, Complex.mul_conj', charMod_norm_b20]; norm_num
        simp_rw [hu]
        rw [Finset.sum_const, Finset.card_univ, ZMod.card M, nsmul_eq_mul, mul_one]
        have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
        dsimp only [α]; field_simp [hMne]; ring
      have hzero :
          ∑ n : ZMod M, (piFiber p L k / (M : ℝ)) * (2 * (g (k, n) * star (hRes (k, n))).re) = 0 := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← Complex.re_sum]
        have hfac : ∑ n : ZMod M, g (k, n) * star (hRes (k, n)) =
            star (α k) * ∑ n : ZMod M, g (k, n) * star (charMod M rStar n) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => by dsimp only [hRes]; rw [star_mul]; ring
        rw [hfac, horth, mul_zero, Complex.zero_re, mul_zero, mul_zero]
      rw [hzero, add_zero]
    linarith
  -- U1 and U2 are unitary on L²(π)!
  have hU1_unitary : ∀ h : Fin L × ZMod M → ℂ, l2PiSqNorm p L M (U1 h) = l2PiSqNorm p L M h := by
    intro h
    have hu8 : IsUnit ((p : ZMod M)⁻¹ ^ 3 * 8) := by
      have h8 : (8 : ZMod M) = (2 : ZMod M) ^ 3 := by norm_num
      rw [h8]; exact (hpinv.pow 3).mul (hu2.pow 3)
    let e1 : ZMod M ≃ ZMod M := affineEquiv_b20 hu8.unit
      ((p : ZMod M)⁻¹ ^ 3 * (-4 * (c : ZMod M) - 2 * (p : ZMod M) * (c : ZMod M) -
        (p : ZMod M) ^ 2 * (c : ZMod M)))
    unfold l2PiSqNorm piState
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpt : ∀ n : ZMod M, ‖U1 h (k, n)‖ ^ 2 = ‖h (k, e1 n)‖ ^ 2 := fun n => by
      dsimp only [U1]
      rw [norm_mul, norm_pathPhase_b20 j0 hφ _, one_mul, path3A_end_b20 hL hup]
      exact congrArg (fun z => ‖h z‖ ^ 2)
        (Prod.ext rfl (by dsimp only [e1]; rw [affineEquiv_b20_apply, IsUnit.unit_spec]; ring))
    simp_rw [hpt]
    exact Fintype.sum_equiv e1 (fun n => piFiber p L k / (M : ℝ) * ‖h (k, e1 n)‖ ^ 2)
      (fun m => piFiber p L k / (M : ℝ) * ‖h (k, m)‖ ^ 2) (fun _ => rfl)
  have hU2_unitary : ∀ h : Fin L × ZMod M → ℂ, l2PiSqNorm p L M (U2 h) = l2PiSqNorm p L M h := by
    intro h
    have hu8 : IsUnit ((p : ZMod M)⁻¹ ^ 2 * 8) := by
      have h8 : (8 : ZMod M) = (2 : ZMod M) ^ 3 := by norm_num
      rw [h8]; exact (hpinv.pow 2).mul (hu2.pow 3)
    let e2 : ZMod M ≃ ZMod M := affineEquiv_b20 hu8.unit
      ((p : ZMod M)⁻¹ ^ 2 * (-4 * (c : ZMod M) - (p : ZMod M) * (c : ZMod M)))
    unfold l2PiSqNorm piState
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpt : ∀ n : ZMod M, ‖U2 h (k, n)‖ ^ 2 = ‖h (k, e2 n)‖ ^ 2 := fun n => by
      dsimp only [U2]
      rw [norm_mul, norm_pathPhase_b20 j0 hφ _, one_mul, path3B_end_b20 hL hup]
      exact congrArg (fun z => ‖h z‖ ^ 2)
        (Prod.ext rfl (by dsimp only [e2]; rw [affineEquiv_b20_apply, IsUnit.unit_spec]; ring))
    simp_rw [hpt]
    exact Fintype.sum_equiv e2 (fun n => piFiber p L k / (M : ℝ) * ‖h (k, e2 n)‖ ^ 2)
      (fun m => piFiber p L k / (M : ℝ) * ‖h (k, m)‖ ^ 2) (fun _ => rfl)
  -- Key orthogonality: on hRes, U1 has freq 8 p⁻³ rStar and U2 has freq 8 p⁻² rStar (DISTINCT!)
  have hfreq_ne : (8 : ZMod M) * (p : ZMod M)⁻¹ ^ 3 * rStar -
      (8 : ZMod M) * (p : ZMod M)⁻¹ ^ 2 * rStar ≠ 0 := by
    intro h0
    have h8 : (8 : ZMod M) = (2 : ZMod M) ^ 3 := by norm_num
    have hu8 : IsUnit (8 : ZMod M) := by rw [h8]; exact hu2.pow 3
    have hmul_p3 : (p : ZMod M) ^ 3 * ((8 : ZMod M) * (p : ZMod M)⁻¹ ^ 3 * rStar -
        (8 : ZMod M) * (p : ZMod M)⁻¹ ^ 2 * rStar) =
        -((8 : ZMod M) * ((p - 1 : ℕ) : ZMod M) * rStar) := by
      have hp_mul : (p : ZMod M) * (p : ZMod M)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hup
      rw [Nat.cast_sub hp, Nat.cast_one]
      have h1 : (p : ZMod M) ^ 3 * (p : ZMod M)⁻¹ ^ 3 = 1 := by
        rw [← mul_pow, hp_mul, one_pow]
      have h2 : (p : ZMod M) ^ 3 * (p : ZMod M)⁻¹ ^ 2 = (p : ZMod M) := by
        calc
          (p : ZMod M) ^ 3 * (p : ZMod M)⁻¹ ^ 2 =
              (p : ZMod M) * ((p : ZMod M) * (p : ZMod M)⁻¹) ^ 2 := by ring
          _ = (p : ZMod M) := by rw [hp_mul, one_pow, mul_one]
      calc
        (p : ZMod M) ^ 3 * ((8 : ZMod M) * (p : ZMod M)⁻¹ ^ 3 * rStar -
            (8 : ZMod M) * (p : ZMod M)⁻¹ ^ 2 * rStar) =
            8 * ((p : ZMod M) ^ 3 * (p : ZMod M)⁻¹ ^ 3) * rStar -
              8 * ((p : ZMod M) ^ 3 * (p : ZMod M)⁻¹ ^ 2) * rStar := by ring
        _ = 8 * rStar - 8 * (p : ZMod M) * rStar := by rw [h1, h2, mul_one]
        _ = -((8 : ZMod M) * ((p : ZMod M) - 1) * rStar) := by ring
    rw [h0, mul_zero] at hmul_p3
    have hpos0 : (8 : ZMod M) * ((p - 1 : ℕ) : ZMod M) * rStar = 0 := by
      have := congrArg Neg.neg hmul_p3.symm; simpa using this
    have hu8p1 : IsUnit ((8 : ZMod M) * ((p - 1 : ℕ) : ZMod M)) := hu8.mul hup1
    have hr0 : rStar = 0 := by
      have hleft : ((hu8p1.unit⁻¹ : (ZMod M)ˣ) : ZMod M) *
          ((8 : ZMod M) * ((p - 1 : ℕ) : ZMod M) * rStar) = 0 := by rw [hpos0, mul_zero]
      rw [← mul_assoc] at hleft
      have hinv : ((hu8p1.unit⁻¹ : (ZMod M)ˣ) : ZMod M) *
          ((8 : ZMod M) * ((p - 1 : ℕ) : ZMod M)) = 1 := by simp
      rwa [hinv, one_mul] at hleft
    exact hrStar hr0
  have hRes_diff_sq :
      l2PiSqNorm p L M (fun x => U1 hRes x - U2 hRes x) = 2 * l2PiSqNorm p L M hRes := by
    have hcross_zero :
        ∀ k : Fin L, ∑ n : ZMod M, U1 hRes (k, n) * star (U2 hRes (k, n)) = 0 := by
      intro k
      set c1 : ZMod M := (p : ZMod M)⁻¹ ^ 3 *
        (-4 * (c : ZMod M) - 2 * (p : ZMod M) * (c : ZMod M) - (p : ZMod M) ^ 2 * (c : ZMod M))
      set c2 : ZMod M := (p : ZMod M)⁻¹ ^ 2 * (-4 * (c : ZMod M) - (p : ZMod M) * (c : ZMod M))
      set β1 : ℂ := pathPhase j0 φ (path3A_b20 hL k) * α k * charMod M rStar c1
      set β2 : ℂ := pathPhase j0 φ (path3B_b20 hL k) * α k * charMod M rStar c2
      have hpt : ∀ n : ZMod M,
          U1 hRes (k, n) * star (U2 hRes (k, n)) =
            (β1 * star β2) *
              charMod M ((8 : ZMod M) * (p : ZMod M)⁻¹ ^ 3 * rStar -
                (8 : ZMod M) * (p : ZMod M)⁻¹ ^ 2 * rStar) n := by
        intro n
        have hu1 : U1 hRes (k, n) =
            β1 * charMod M ((8 : ZMod M) * (p : ZMod M)⁻¹ ^ 3 * rStar) n := by
          dsimp only [U1, hRes, β1]
          rw [path3A_end_b20 hL hup]
          have harg : (p : ZMod M)⁻¹ ^ 3 * (8 * n - 4 * (c : ZMod M) -
              2 * (p : ZMod M) * (c : ZMod M) - (p : ZMod M) ^ 2 * (c : ZMod M)) =
              c1 + (p : ZMod M)⁻¹ ^ 3 * (8 * n) := by dsimp only [c1]; ring
          rw [harg, charMod_mul_add_b20]
          have hch : charMod M rStar ((p : ZMod M)⁻¹ ^ 3 * (8 * n)) =
              charMod M ((8 : ZMod M) * (p : ZMod M)⁻¹ ^ 3 * rStar) n := by
            unfold charMod
            rw [show rStar * ((p : ZMod M)⁻¹ ^ 3 * (8 * n)) =
                (8 : ZMod M) * (p : ZMod M)⁻¹ ^ 3 * rStar * n by ring]
          rw [hch]; ring
        have hu2_eq : U2 hRes (k, n) =
            β2 * charMod M ((8 : ZMod M) * (p : ZMod M)⁻¹ ^ 2 * rStar) n := by
          dsimp only [U2, hRes, β2]
          rw [path3B_end_b20 hL hup]
          have harg : (p : ZMod M)⁻¹ ^ 2 * (8 * n - 4 * (c : ZMod M) - (p : ZMod M) * (c : ZMod M)) =
              c2 + (p : ZMod M)⁻¹ ^ 2 * (8 * n) := by dsimp only [c2]; ring
          rw [harg, charMod_mul_add_b20]
          have hch : charMod M rStar ((p : ZMod M)⁻¹ ^ 2 * (8 * n)) =
              charMod M ((8 : ZMod M) * (p : ZMod M)⁻¹ ^ 2 * rStar) n := by
            unfold charMod
            rw [show rStar * ((p : ZMod M)⁻¹ ^ 2 * (8 * n)) =
                (8 : ZMod M) * (p : ZMod M)⁻¹ ^ 2 * rStar * n by ring]
          rw [hch]; ring
        rw [hu1, hu2_eq, star_mul, charMod_star_b20]
        have hcomb :
            charMod M ((8 : ZMod M) * (p : ZMod M)⁻¹ ^ 3 * rStar) n *
                charMod M (-((8 : ZMod M) * (p : ZMod M)⁻¹ ^ 2 * rStar)) n =
              charMod M ((8 : ZMod M) * (p : ZMod M)⁻¹ ^ 3 * rStar -
                (8 : ZMod M) * (p : ZMod M)⁻¹ ^ 2 * rStar) n := by
          rw [← charMod_add_freq_b20]; congr 1; ring
        calc
          β1 * charMod M ((8 : ZMod M) * (p : ZMod M)⁻¹ ^ 3 * rStar) n *
              (charMod M (-((8 : ZMod M) * (p : ZMod M)⁻¹ ^ 2 * rStar)) n * star β2) =
              (β1 * star β2) * (charMod M ((8 : ZMod M) * (p : ZMod M)⁻¹ ^ 3 * rStar) n *
                charMod M (-((8 : ZMod M) * (p : ZMod M)⁻¹ ^ 2 * rStar)) n) := by ring
          _ = _ := by rw [hcomb]
      simp only [hpt, ← Finset.mul_sum, charMod_sum_eq_b20, hfreq_ne, ↓reduceIte, mul_zero]
    unfold l2PiSqNorm
    simp_rw [norm_sub_sq_complex_b20, mul_sub, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    have hzero : ∑ x : Fin L × ZMod M,
        piState p L M x * (2 * (U1 hRes x * star (U2 hRes x)).re) = 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun k _ => ?_
      unfold piState
      dsimp only
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Complex.re_sum, hcross_zero k,
        Complex.zero_re, mul_zero, mul_zero]
    rw [hzero, sub_zero]
    have h1 : ∑ x : Fin L × ZMod M, piState p L M x * ‖U1 hRes x‖ ^ 2 = l2PiSqNorm p L M hRes :=
      hU1_unitary hRes
    have h2 : ∑ x : Fin L × ZMod M, piState p L M x * ‖U2 hRes x‖ ^ 2 = l2PiSqNorm p L M hRes :=
      hU2_unitary hRes
    unfold l2PiSqNorm at h1 h2
    linarith
  -- Bound ‖(U1 - U2) g‖_π² ≤ 4 ‖g‖_π² and apply reverse triangle inequality + 32 ≤ 36!
  have hg_diff_sq : l2PiSqNorm p L M (fun x => U1 g x - U2 g x) ≤ 4 * l2PiSqNorm p L M g := by
    have hpt : ∀ x : Fin L × ZMod M,
        ‖U1 g x - U2 g x‖ ^ 2 ≤ 2 * ‖U1 g x‖ ^ 2 + 2 * ‖U2 g x‖ ^ 2 := by
      intro x
      have htri : ‖U1 g x - U2 g x‖ ≤ ‖U1 g x‖ + ‖U2 g x‖ := norm_sub_le _ _
      have hnn : 0 ≤ ‖U1 g x - U2 g x‖ := norm_nonneg _
      nlinarith [sq_nonneg (‖U1 g x‖ - ‖U2 g x‖)]
    calc
      l2PiSqNorm p L M (fun x => U1 g x - U2 g x) ≤
          ∑ x : Fin L × ZMod M, piState p L M x * (2 * ‖U1 g x‖ ^ 2 + 2 * ‖U2 g x‖ ^ 2) :=
        Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (hpt x) (le_of_lt (piState_pos_b20 hp (by omega) x))
      _ = 2 * l2PiSqNorm p L M (U1 g) + 2 * l2PiSqNorm p L M (U2 g) := by
        unfold l2PiSqNorm
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1 <;> (rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring)
      _ = 4 * l2PiSqNorm p L M g := by rw [hU1_unitary, hU2_unitary]; ring
  have htri_l2Pi : ∀ u v : Fin L × ZMod M → ℂ,
      l2PiNorm p L M (fun x => u x + v x) ≤ l2PiNorm p L M u + l2PiNorm p L M v := by
    intro u v
    have hcs :
        ∑ x : Fin L × ZMod M, piState p L M x * (‖u x‖ * ‖v x‖) ≤
          l2PiNorm p L M u * l2PiNorm p L M v := by
      have hrew : ∀ x : Fin L × ZMod M,
          piState p L M x * (‖u x‖ * ‖v x‖) =
            (Real.sqrt (piState p L M x) * ‖u x‖) * (Real.sqrt (piState p L M x) * ‖v x‖) := fun x => by
        have hsq : Real.sqrt (piState p L M x) * Real.sqrt (piState p L M x) = piState p L M x :=
          Real.mul_self_sqrt (le_of_lt (piState_pos_b20 hp (by omega) x))
        calc
          piState p L M x * (‖u x‖ * ‖v x‖) =
              (Real.sqrt (piState p L M x) * Real.sqrt (piState p L M x)) * (‖u x‖ * ‖v x‖) := by
            rw [hsq]
          _ = _ := by ring
      simp_rw [hrew]
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L × ZMod M))
        (fun x => Real.sqrt (piState p L M x) * ‖u x‖)
        (fun x => Real.sqrt (piState p L M x) * ‖v x‖)
      have h1 : ∑ x : Fin L × ZMod M, (Real.sqrt (piState p L M x) * ‖u x‖) ^ 2 = l2PiSqNorm p L M u := by
        unfold l2PiSqNorm
        refine Finset.sum_congr rfl fun x _ => by
          rw [mul_pow, Real.sq_sqrt (le_of_lt (piState_pos_b20 hp (by omega) x))]
      have h2 : ∑ x : Fin L × ZMod M, (Real.sqrt (piState p L M x) * ‖v x‖) ^ 2 = l2PiSqNorm p L M v := by
        unfold l2PiSqNorm
        refine Finset.sum_congr rfl fun x _ => by
          rw [mul_pow, Real.sq_sqrt (le_of_lt (piState_pos_b20 hp (by omega) x))]
      rw [h1, h2] at hsq
      have hnn : 0 ≤ ∑ x : Fin L × ZMod M,
          (Real.sqrt (piState p L M x) * ‖u x‖) * (Real.sqrt (piState p L M x) * ‖v x‖) :=
        Finset.sum_nonneg fun x _ => by positivity
      calc
        ∑ x : Fin L × ZMod M,
            (Real.sqrt (piState p L M x) * ‖u x‖) * (Real.sqrt (piState p L M x) * ‖v x‖) =
            Real.sqrt ((∑ x : Fin L × ZMod M,
              (Real.sqrt (piState p L M x) * ‖u x‖) * (Real.sqrt (piState p L M x) * ‖v x‖)) ^ 2) :=
          (Real.sqrt_sq hnn).symm
        _ ≤ Real.sqrt (l2PiSqNorm p L M u * l2PiSqNorm p L M v) := Real.sqrt_le_sqrt hsq
        _ = l2PiNorm p L M u * l2PiNorm p L M v := Real.sqrt_mul (l2PiSqNorm_nonneg_b20 hp u) _
    have hsq : l2PiSqNorm p L M (fun x => u x + v x) ≤ (l2PiNorm p L M u + l2PiNorm p L M v) ^ 2 := by
      have hpt : ∀ x : Fin L × ZMod M, ‖u x + v x‖ ^ 2 ≤ ‖u x‖ ^ 2 + ‖v x‖ ^ 2 + 2 * (‖u x‖ * ‖v x‖) := by
        intro x
        have h1 : ‖u x + v x‖ ≤ ‖u x‖ + ‖v x‖ := norm_add_le _ _
        have h2 : 0 ≤ ‖u x + v x‖ := norm_nonneg _
        nlinarith
      calc
        l2PiSqNorm p L M (fun x => u x + v x) ≤
            ∑ x : Fin L × ZMod M, piState p L M x * (‖u x‖ ^ 2 + ‖v x‖ ^ 2 + 2 * (‖u x‖ * ‖v x‖)) :=
          Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (hpt x) (le_of_lt (piState_pos_b20 hp (by omega) x))
        _ = l2PiSqNorm p L M u + l2PiSqNorm p L M v +
            2 * ∑ x : Fin L × ZMod M, piState p L M x * (‖u x‖ * ‖v x‖) := by
          unfold l2PiSqNorm
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        _ ≤ l2PiSqNorm p L M u + l2PiSqNorm p L M v + 2 * (l2PiNorm p L M u * l2PiNorm p L M v) := by
          linarith
        _ = (l2PiNorm p L M u + l2PiNorm p L M v) ^ 2 := by
          rw [add_sq, l2PiNorm_sq_b20 hp, l2PiNorm_sq_b20 hp]; ring
    calc
      l2PiNorm p L M (fun x => u x + v x) = Real.sqrt (l2PiSqNorm p L M (fun x => u x + v x)) := rfl
      _ ≤ Real.sqrt ((l2PiNorm p L M u + l2PiNorm p L M v) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = l2PiNorm p L M u + l2PiNorm p L M v :=
        Real.sqrt_sq (add_nonneg (l2PiNorm_nonneg_b20 p L M u) (l2PiNorm_nonneg_b20 p L M v))
  have hrev_tri :
      l2PiNorm p L M (fun x => U1 hRes x - U2 hRes x) -
          l2PiNorm p L M (fun x => U1 g x - U2 g x) ≤
        l2PiNorm p L M (fun x => U1 f x - U2 f x) := by
    have hback : (fun x => U1 hRes x - U2 hRes x) =
        fun x => (U1 f x - U2 f x) + -(U1 g x - U2 g x) := by
      funext x; dsimp only [U1, U2, g]; ring
    have hneg : l2PiNorm p L M (fun x => -(U1 g x - U2 g x)) =
        l2PiNorm p L M (fun x => U1 g x - U2 g x) := by
      unfold l2PiNorm l2PiSqNorm; simp_rw [norm_neg]
    have ht := htri_l2Pi (fun x => U1 f x - U2 f x) (fun x => -(U1 g x - U2 g x))
    rw [← hback, hneg] at ht
    linarith
  have hnf_nn : 0 ≤ l2PiSqNorm p L M f := l2PiSqNorm_nonneg_b20 hp f
  have hRes_ge : (6 / 7 : ℝ) * l2PiSqNorm p L M f ≤ l2PiSqNorm p L M hRes := by
    rw [hhRes_sq]; linarith
  have hg_le : l2PiSqNorm p L M g ≤ (1 / 7 : ℝ) * l2PiSqNorm p L M f := by
    rw [hg_sq, hhRes_sq]; linarith
  have hmain_lb : Real.sqrt ((12 / 7 : ℝ) * l2PiSqNorm p L M f) ≤
      l2PiNorm p L M (fun x => U1 hRes x - U2 hRes x) := by
    unfold l2PiNorm; rw [hRes_diff_sq]; apply Real.sqrt_le_sqrt; linarith
  have herr_ub : l2PiNorm p L M (fun x => U1 g x - U2 g x) ≤
      Real.sqrt ((4 / 7 : ℝ) * l2PiSqNorm p L M f) := by
    unfold l2PiNorm; apply Real.sqrt_le_sqrt; linarith
  have h32_36 :
      Real.sqrt ((2 / 7 : ℝ) * l2PiSqNorm p L M f) + Real.sqrt ((4 / 7 : ℝ) * l2PiSqNorm p L M f) ≤
        Real.sqrt ((12 / 7 : ℝ) * l2PiSqNorm p L M f) := by
    have hsq_le :
        (Real.sqrt ((2 / 7 : ℝ) * l2PiSqNorm p L M f) +
          Real.sqrt ((4 / 7 : ℝ) * l2PiSqNorm p L M f)) ^ 2 ≤ (12 / 7 : ℝ) * l2PiSqNorm p L M f := by
      rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have hprod :
          Real.sqrt ((2 / 7 : ℝ) * l2PiSqNorm p L M f) *
              Real.sqrt ((4 / 7 : ℝ) * l2PiSqNorm p L M f) ≤
            (3 / 7 : ℝ) * l2PiSqNorm p L M f := by
        rw [← Real.sqrt_mul (by positivity)]
        have h32 : ((2 / 7 : ℝ) * l2PiSqNorm p L M f) * ((4 / 7 : ℝ) * l2PiSqNorm p L M f) ≤
            ((3 / 7 : ℝ) * l2PiSqNorm p L M f) ^ 2 := by
          have : ((3 / 7 : ℝ) * l2PiSqNorm p L M f) ^ 2 -
              ((2 / 7 : ℝ) * l2PiSqNorm p L M f) * ((4 / 7 : ℝ) * l2PiSqNorm p L M f) =
                (1 / 49 : ℝ) * (l2PiSqNorm p L M f) ^ 2 := by ring
          nlinarith [sq_nonneg (l2PiSqNorm p L M f)]
        calc
          Real.sqrt (((2 / 7 : ℝ) * l2PiSqNorm p L M f) * ((4 / 7 : ℝ) * l2PiSqNorm p L M f)) ≤
              Real.sqrt (((3 / 7 : ℝ) * l2PiSqNorm p L M f) ^ 2) := Real.sqrt_le_sqrt h32
          _ = (3 / 7 : ℝ) * l2PiSqNorm p L M f := Real.sqrt_sq (by positivity)
      linarith
    calc
      Real.sqrt ((2 / 7 : ℝ) * l2PiSqNorm p L M f) + Real.sqrt ((4 / 7 : ℝ) * l2PiSqNorm p L M f) =
          Real.sqrt ((Real.sqrt ((2 / 7 : ℝ) * l2PiSqNorm p L M f) +
            Real.sqrt ((4 / 7 : ℝ) * l2PiSqNorm p L M f)) ^ 2) :=
        (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).symm
      _ ≤ Real.sqrt ((12 / 7 : ℝ) * l2PiSqNorm p L M f) := Real.sqrt_le_sqrt hsq_le
  have hnorm_ge : Real.sqrt ((2 / 7 : ℝ) * l2PiSqNorm p L M f) ≤
      l2PiNorm p L M (fun x => U1 f x - U2 f x) := by linarith
  have hsq_ge : (2 / 7 : ℝ) * l2PiSqNorm p L M f ≤ l2PiSqNorm p L M (fun x => U1 f x - U2 f x) := by
    have hnn : 0 ≤ Real.sqrt ((2 / 7 : ℝ) * l2PiSqNorm p L M f) := Real.sqrt_nonneg _
    have h1 : (Real.sqrt ((2 / 7 : ℝ) * l2PiSqNorm p L M f)) ^ 2 ≤
        (l2PiNorm p L M (fun x => U1 f x - U2 f x)) ^ 2 := by nlinarith
    rwa [Real.sq_sqrt (by positivity), l2PiNorm_sq_b20 hp] at h1
  have hmul := mul_le_mul_of_nonneg_left hsq_ge (by positivity : 0 ≤ (p : ℝ) ^ 2 / ((p : ℝ) + 1) ^ 5)
  have hrew : ((p : ℝ) ^ 2 / ((p : ℝ) + 1) ^ 5) * ((2 / 7 : ℝ) * l2PiSqNorm p L M f) =
      (2 * (p : ℝ) ^ 2 / (7 * ((p : ℝ) + 1) ^ 5)) * l2PiSqNorm p L M f := by
    have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hp1]
  linarith [hvar3, hmul, hrew]

/-! ### Base-`2^L` Dyadic Paths `γ(a, u)` & Base-`B` Sine-Squared Lower Bound (`[KG3B]` + `[KF3]`++) -/

private theorem path_L_allNone_state_b20 {p L M : ℕ} [NeZero L] [NeZero M] (hL : 2 ≤ L) (c : ℤ)
    (u : Fin L) (n : ZMod M) :
    pathEnd p L M c (u, n) (fun _ : Fin L => none) = (u, ((2 ^ L : ℕ) : ZMod M) * n) ∧
      pathProb p L u (fun _ : Fin L => none) = geomWeight p L ∧
      ∀ (φ : Fin L → ℂ), pathPhase u φ (fun _ : Fin L => none) = 1 := by
  have hstep_none : ∀ (m : ℕ) (x : Fin L × ZMod M) (hm : m ≤ x.1.val),
      pathEnd p L M c x (fun _ : Fin m => none) =
        (⟨x.1.val - m, lt_of_le_of_lt (Nat.sub_le _ _) x.1.isLt⟩, ((2 ^ m : ℕ) : ZMod M) * x.2) ∧
      pathProb p L x.1 (fun _ : Fin m => none) = 1 ∧
      ∀ (φ : Fin m → ℂ), pathPhase x.1 φ (fun _ : Fin m => none) = 1 := by
    intro m
    induction m with
    | zero => intro x _; simp [pathEnd, pathProb, pathPhase]
    | succ m ih =>
        intro x hm
        have hxne : x.1.val ≠ 0 := by omega
        have hsn : stepNext p L M c x none =
            (⟨x.1.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) x.1.isLt⟩, 2 * x.2) := by
          simp [stepNext, hxne]
        have hsf : stepFiberNext L x.1 none =
            ⟨x.1.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) x.1.isLt⟩ := by
          simp [stepFiberNext, hxne]
        have hih := ih (⟨x.1.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) x.1.isLt⟩, 2 * x.2)
          (by dsimp only; omega)
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [pathEnd]
          rw [hsn, hih.1]
          ext
          · dsimp only; omega
          · dsimp only; push_cast; rw [pow_succ]; ring
        · dsimp only [pathProb]
          rw [hsf, hih.2.1]; simp [stepProb, hxne]
        · intro φ
          dsimp only [pathPhase]
          rw [hsf, hih.2.2]; simp [stepPhase, hxne]
  have hsplit : ∀ (a b : ℕ) (x : Fin L × ZMod M) (φ : Fin (a + b) → ℂ),
      pathEnd p L M c x (fun _ : Fin (a + b) => none) =
        pathEnd p L M c (pathEnd p L M c x (fun _ : Fin b => none)) (fun _ : Fin a => none) ∧
      pathProb p L x.1 (fun _ : Fin (a + b) => none) =
        pathProb p L x.1 (fun _ : Fin b => none) *
          pathProb p L (pathEnd p L M c x (fun _ : Fin b => none)).1 (fun _ : Fin a => none) ∧
      pathPhase x.1 φ (fun _ : Fin (a + b) => none) = 1 := by
    intro a b
    induction b with
    | zero =>
        intro x φ
        have hph : ∀ (m : ℕ) (y : Fin L) (ψ : Fin m → ℂ), pathPhase y ψ (fun _ : Fin m => none) = 1 := by
          intro m
          induction m with
          | zero => intro _ _; rfl
          | succ m ihm =>
              intro y ψ; dsimp only [pathPhase]
              have h1 : stepPhase y (ψ (Fin.last m)) none = 1 := by
                unfold stepPhase; by_cases h0 : y.val = 0 <;> simp [h0]
              rw [h1, one_mul, ihm]
        simp [pathEnd, pathProb, hph]
    | succ b ih =>
        intro x φ
        have hih := ih (stepNext p L M c x none) (fun t => φ t.castSucc)
        have h1 : ∀ z : ℂ, stepPhase x.1 z none = 1 := fun z => by
          unfold stepPhase; by_cases h0 : x.1.val = 0 <;> simp [h0]
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [pathEnd]; exact hih.1
        · dsimp only [pathProb, pathEnd]
          simp only [Nat.add_eq]
          rw [← stepNext_fst_eq_b20 p L M c x none, hih.2.1]; ring
        · dsimp only [pathPhase]
          simp only [Nat.add_eq]
          rw [h1, one_mul, ← stepNext_fst_eq_b20 p L M c x none]; exact hih.2.2
  have hL_eq : L = (L - 1 - u.val) + (1 + u.val) := by have := u.isLt; omega
  have hcast : ∀ (n1 n2 : ℕ) (h : n1 = n2),
      pathEnd p L M c (u, n) (fun _ : Fin n1 => none) =
        pathEnd p L M c (u, n) (fun _ : Fin n2 => none) ∧
      pathProb p L u (fun _ : Fin n1 => none) = pathProb p L u (fun _ : Fin n2 => none) := by
    intro n1 n2 h; subst h; exact ⟨rfl, rfl⟩
  have hrew := hcast L ((L - 1 - u.val) + (1 + u.val)) hL_eq
  have hS1 := hsplit (L - 1 - u.val) (1 + u.val) (u, n) (fun _ => 1)
  have hS2 := hsplit 1 u.val (u, n) (fun _ => 1)
  have hA := hstep_none u.val (u, n) le_rfl
  have h0_eq : (⟨u.val - u.val, lt_of_le_of_lt (Nat.sub_le _ _) u.isLt⟩ : Fin L) = ⟨0, by omega⟩ :=
    Fin.ext (Nat.sub_self _)
  have hmid_e : pathEnd p L M c (⟨0, by omega⟩, ((2 ^ u.val : ℕ) : ZMod M) * n) (fun _ : Fin 1 => none) =
      (⟨L - 1, by omega⟩, 2 * (((2 ^ u.val : ℕ) : ZMod M) * n)) := by simp [pathEnd, stepNext]
  have hmid_p : pathProb p L ⟨0, by omega⟩ (fun _ : Fin 1 => none) = geomWeight p L := by
    simp [pathProb, stepProb]
  have hB := hstep_none (L - 1 - u.val)
    (⟨L - 1, by omega⟩, 2 * (((2 ^ u.val : ℕ) : ZMod M) * n)) (by dsimp only; omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [hrew.1, hS1.1, hS2.1, hA.1, h0_eq, hmid_e, hB.1]
    ext
    · dsimp only; have := u.isLt; omega
    · dsimp only
      have hexp : L = (L - 1 - u.val) + 1 + u.val := by have := u.isLt; omega
      conv_rhs => rw [hexp, pow_add, pow_add, pow_one]
      push_cast; ring
  · rw [hrew.2, hS1.2.1, hS2.2.1, hS2.1, hA.1, hA.2.1, h0_eq]
    dsimp only
    rw [hmid_e, hmid_p]
    dsimp only
    rw [hB.2.1]; ring
  · intro φ
    have hph : ∀ (m : ℕ) (y : Fin L) (ψ : Fin m → ℂ), pathPhase y ψ (fun _ : Fin m => none) = 1 := by
      intro m
      induction m with
      | zero => intro _ _; rfl
      | succ m ihm =>
          intro y ψ; dsimp only [pathPhase]
          have h1 : stepPhase y (ψ (Fin.last m)) none = 1 := by
            unfold stepPhase; by_cases h0 : y.val = 0 <;> simp [h0]
          rw [h1, one_mul, ihm]
    exact hph L u φ

private theorem path_mL_allNone_state_b20 {p L M : ℕ} [NeZero L] [NeZero M] (hL : 2 ≤ L) (c : ℤ) :
    ∀ (m : ℕ) (u : Fin L) (n : ZMod M),
      pathEnd p L M c (u, n) (fun _ : Fin (L * m) => none) =
        (u, (((2 ^ L) ^ m : ℕ) : ZMod M) * n) ∧
      pathProb p L u (fun _ : Fin (L * m) => none) = geomWeight p (L * m) ∧
      ∀ (φ : Fin (L * m) → ℂ), pathPhase u φ (fun _ : Fin (L * m) => none) = 1
  | 0, u, n => by simp [pathEnd, pathProb, pathPhase, geomWeight]
  | m + 1, u, n => by
      have hsplit : ∀ (a b : ℕ) (x : Fin L × ZMod M),
          pathEnd p L M c x (fun _ : Fin (a + b) => none) =
            pathEnd p L M c (pathEnd p L M c x (fun _ : Fin b => none)) (fun _ : Fin a => none) ∧
          pathProb p L x.1 (fun _ : Fin (a + b) => none) =
            pathProb p L x.1 (fun _ : Fin b => none) *
              pathProb p L (pathEnd p L M c x (fun _ : Fin b => none)).1 (fun _ : Fin a => none) := by
        intro a b
        induction b with
        | zero => intro x; simp [pathEnd, pathProb]
        | succ b ih =>
            intro x
            have hih := ih (stepNext p L M c x none)
            refine ⟨?_, ?_⟩
            · dsimp only [pathEnd]; exact hih.1
            · dsimp only [pathProb, pathEnd]
              simp only [Nat.add_eq]
              rw [← stepNext_fst_eq_b20 p L M c x none, hih.2]; ring
      have hcast : ∀ (n1 n2 : ℕ) (h : n1 = n2),
          pathEnd p L M c (u, n) (fun _ : Fin n1 => none) =
            pathEnd p L M c (u, n) (fun _ : Fin n2 => none) ∧
          pathProb p L u (fun _ : Fin n1 => none) = pathProb p L u (fun _ : Fin n2 => none) := by
        intro n1 n2 h; subst h; exact ⟨rfl, rfl⟩
      have hmul : L * (m + 1) = L * m + L := by ring
      have hrew := hcast (L * (m + 1)) (L * m + L) hmul
      have hS := hsplit (L * m) L (u, n)
      have h1 := path_L_allNone_state_b20 (p := p) hL c u n
      have hih := path_mL_allNone_state_b20 (p := p) hL c m u (((2 ^ L : ℕ) : ZMod M) * n)
      refine ⟨?_, ?_, ?_⟩
      · rw [hrew.1, hS.1, h1.1, hih.1]
        ext
        · rfl
        · dsimp only; rw [pow_succ]; push_cast; ring
      · rw [hrew.2, hS.2, h1.1, h1.2.1, hih.2.1]
        unfold geomWeight; rw [← pow_add]; congr 1; ring
      · intro φ
        have hph : ∀ (t : ℕ) (y : Fin L) (ψ : Fin t → ℂ), pathPhase y ψ (fun _ : Fin t => none) = 1 := by
          intro t
          induction t with
          | zero => intro _ _; rfl
          | succ t iht =>
              intro y ψ; dsimp only [pathPhase]
              have h0 : stepPhase y (ψ (Fin.last t)) none = 1 := by
                unfold stepPhase; by_cases hz : y.val = 0 <;> simp [hz]
              rw [h0, one_mul, iht]
        exact hph (L * (m + 1)) u φ

private def pathDyadic_b20 (L r : ℕ) (a : Fin r) (u : Fin L) :
    Fin (L * r + 1) → Option (Fin L) :=
  fun t => if t.val = L * (r - a.val) then some u else none

private theorem pathDyadic_eval_b20 {p L M r : ℕ} [NeZero L] [NeZero M] (hL : 2 ≤ L)
    (c : ℤ) (φ : Fin (L * r + 1) → ℂ) (a : Fin r) (u : Fin L) (n : ZMod M) :
    pathEnd p L M c (⟨0, by omega⟩, n) (pathDyadic_b20 L r a u) =
      (u, (p : ZMod M)⁻¹ *
        ((2 : ZMod M) * (((2 ^ L) ^ r : ℕ) : ZMod M) * n -
          (((2 ^ L) ^ (r - a.val) : ℕ) : ZMod M) * (c : ZMod M))) ∧
    pathProb p L ⟨0, by omega⟩ (pathDyadic_b20 L r a u) =
      (1 / ((p : ℝ) + 1)) * geomWeight p (L * r) * geomWeight p u.val ∧
    pathPhase ⟨0, by omega⟩ φ (pathDyadic_b20 L r a u) =
      φ ⟨L * (r - a.val), by
        have : L * (r - a.val) ≤ L * r := Nat.mul_le_mul_left L (Nat.sub_le r a.val)
        omega⟩ := by
  -- Helper: split any path of length (m + b) where the first `b` transitions are `none`!
  have hprefix_none : ∀ (m b : ℕ) (x : Fin L × ZMod M) (ψ : Fin (m + b) → ℂ)
      (γ : Fin (m + b) → Option (Fin L))
      (hnone : ∀ i : Fin b, γ ⟨m + i.val, by omega⟩ = none),
      let x' := pathEnd p L M c x (fun _ : Fin b => none)
      let γ' : Fin m → Option (Fin L) := fun t => γ ⟨t.val, by omega⟩
      let ψ' : Fin m → ℂ := fun t => ψ ⟨t.val, by omega⟩
      pathEnd p L M c x γ = pathEnd p L M c x' γ' ∧
      pathProb p L x.1 γ = pathProb p L x.1 (fun _ : Fin b => none) * pathProb p L x'.1 γ' ∧
      pathPhase x.1 ψ γ = pathPhase x'.1 ψ' γ' := by
    intro m b
    induction b with
    | zero =>
        intro x ψ γ _
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [pathEnd]; congr 1
        · dsimp only [pathProb]; rw [one_mul]; congr 1
        · rfl
    | succ b ih =>
        intro x ψ γ hnone
        have hlast : γ (Fin.last (m + b)) = none := hnone ⟨b, Nat.lt_succ_self b⟩
        have hph1 : ∀ z : ℂ, stepPhase x.1 z none = 1 := fun z => by
          unfold stepPhase; by_cases h0 : x.1.val = 0 <;> simp [h0]
        have hih := ih (stepNext p L M c x none) (fun t => ψ t.castSucc) (fun t => γ t.castSucc)
          (fun i => hnone ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [pathEnd]
          simp only [Nat.add_eq]
          rw [hlast]
          exact hih.1
        · dsimp only [pathProb, pathEnd]
          simp only [Nat.add_eq]
          rw [hlast, ← stepNext_fst_eq_b20 p L M c x none, hih.2.1, ← mul_assoc]
          rfl
        · dsimp only [pathPhase, pathEnd]
          simp only [Nat.add_eq]
          rw [hlast, hph1, one_mul, ← stepNext_fst_eq_b20 p L M c x none]
          exact hih.2.2
  have ha_lt : a.val < r := a.isLt
  have hlen : L * r + 1 = (L * (r - a.val) + 1) + L * a.val := by
    have : (r - a.val) + a.val = r := Nat.sub_add_cancel (le_of_lt ha_lt)
    nlinarith
  -- Cast length L * r + 1 to (L * (r - a.val) + 1) + L * a.val via a generic cast helper
  let m : ℕ := L * (r - a.val)
  let b : ℕ := L * a.val
  have hm_lt : m < m + 1 + b := by omega
  have hgen : ∀ (ψ : Fin (m + 1 + b) → ℂ),
      let γ : Fin (m + 1 + b) → Option (Fin L) := fun t => if t.val = m then some u else none
      pathEnd p L M c (⟨0, by omega⟩, n) γ =
        (u, (p : ZMod M)⁻¹ *
          ((2 : ZMod M) * (((2 ^ L) ^ r : ℕ) : ZMod M) * n -
            (((2 ^ L) ^ (r - a.val) : ℕ) : ZMod M) * (c : ZMod M))) ∧
      pathProb p L ⟨0, by omega⟩ γ =
        (1 / ((p : ℝ) + 1)) * geomWeight p (L * r) * geomWeight p u.val ∧
      pathPhase ⟨0, by omega⟩ ψ γ = ψ ⟨m, hm_lt⟩ := by
    intro ψ
    let γ : Fin (m + 1 + b) → Option (Fin L) := fun t => if t.val = m then some u else none
    have hnone : ∀ i : Fin b, γ ⟨m + 1 + i.val, by omega⟩ = none := fun i => by
      dsimp only [γ]
      have hne : m + 1 + i.val ≠ m := by omega
      simp [hne]
    have hpre := hprefix_none (m + 1) b (⟨0, by omega⟩, n) ψ γ hnone
    have hfirst := path_mL_allNone_state_b20 (p := p) (M := M) hL c a.val ⟨0, by omega⟩ n
    set n1 : ZMod M := (((2 ^ L) ^ a.val : ℕ) : ZMod M) * n
    have hγ'_last : γ ⟨(Fin.last m : Fin (m + 1)).val, by omega⟩ = some u := by
      dsimp only [γ]; simp
    have hγ'_tail : (fun t : Fin m => γ ⟨(t.castSucc : Fin (m + 1)).val, by omega⟩) =
        fun _ : Fin m => none := by
      funext t; dsimp only [γ]
      have hne : t.val ≠ m := ne_of_lt t.isLt
      simp [hne]
    have htail := path_mL_allNone_state_b20 (p := p) (M := M) hL c (r - a.val) u
      ((p : ZMod M)⁻¹ * (2 * n1 - (c : ZMod M)))
    refine ⟨?_, ?_, ?_⟩
    · rw [hpre.1]
      dsimp only [b, n1] at hfirst ⊢
      rw [hfirst.1]
      dsimp only [pathEnd]
      rw [hγ'_last, hγ'_tail]
      have hsn : stepNext p L M c (⟨0, by omega⟩, n1) (some u) =
          (u, (p : ZMod M)⁻¹ * (2 * n1 - (c : ZMod M))) := by simp [stepNext]
      rw [hsn, htail.1]
      ext
      · rfl
      · dsimp only [n1]
        have hpow_r : (2 ^ L) ^ r = (2 ^ L) ^ (r - a.val) * (2 ^ L) ^ a.val := by
          rw [← pow_add, Nat.sub_add_cancel (le_of_lt ha_lt)]
        rw [hpow_r]; push_cast; ring
    · rw [hpre.2.1]
      dsimp only [b] at hfirst ⊢
      rw [hfirst.1, hfirst.2.1]
      dsimp only [pathProb]
      rw [hγ'_last, hγ'_tail]
      have hsf : stepFiberNext L ⟨0, by omega⟩ (some u) = u := by simp [stepFiberNext]
      have hsp : stepProb p L ⟨0, by omega⟩ (some u) =
          (1 / ((p : ℝ) + 1)) * geomWeight p u.val := by simp [stepProb]
      rw [hsf, hsp, htail.2.1]
      unfold geomWeight
      have hexp : L * a.val + L * (r - a.val) = L * r := by
        have : a.val + (r - a.val) = r := Nat.add_sub_of_le (le_of_lt ha_lt)
        nlinarith
      calc
        ((p : ℝ) / ((p : ℝ) + 1)) ^ (L * a.val) *
            (1 / ((p : ℝ) + 1) * ((p : ℝ) / ((p : ℝ) + 1)) ^ u.val *
              ((p : ℝ) / ((p : ℝ) + 1)) ^ (L * (r - a.val))) =
            (1 / ((p : ℝ) + 1)) * (((p : ℝ) / ((p : ℝ) + 1)) ^ (L * a.val) *
              ((p : ℝ) / ((p : ℝ) + 1)) ^ (L * (r - a.val))) *
              ((p : ℝ) / ((p : ℝ) + 1)) ^ u.val := by ring
        _ = (1 / ((p : ℝ) + 1)) * ((p : ℝ) / ((p : ℝ) + 1)) ^ (L * r) *
              ((p : ℝ) / ((p : ℝ) + 1)) ^ u.val := by rw [← pow_add, hexp]
    · rw [hpre.2.2]
      dsimp only [b] at hfirst ⊢
      rw [hfirst.1]
      dsimp only [pathPhase]
      rw [hγ'_last, hγ'_tail]
      have hsf : stepFiberNext L ⟨0, by omega⟩ (some u) = u := by simp [stepFiberNext]
      have hsph : stepPhase ⟨0, by omega⟩ (ψ ⟨(Fin.last m : Fin (m + 1)).val, by omega⟩) (some u) =
          ψ ⟨m, hm_lt⟩ := by simp [stepPhase]
      rw [hsf, hsph, htail.2.2, mul_one]
  -- Transfer across the definitional-after-subst equality L * r + 1 = m + 1 + b
  have htr : ∀ (N1 N2 : ℕ) (hN : N1 = N2) (hm1 : m < N1) (ψ1 : Fin N1 → ℂ),
      let ψ2 : Fin N2 → ℂ := fun t => ψ1 ⟨t.val, by omega⟩
      pathEnd p L M c (⟨0, by omega⟩, n) (fun t : Fin N1 => if t.val = m then some u else none) =
        pathEnd p L M c (⟨0, by omega⟩, n) (fun t : Fin N2 => if t.val = m then some u else none) ∧
      pathProb p L ⟨0, by omega⟩ (fun t : Fin N1 => if t.val = m then some u else none) =
        pathProb p L ⟨0, by omega⟩ (fun t : Fin N2 => if t.val = m then some u else none) ∧
      pathPhase ⟨0, by omega⟩ ψ1 (fun t : Fin N1 => if t.val = m then some u else none) =
        pathPhase ⟨0, by omega⟩ ψ2 (fun t : Fin N2 => if t.val = m then some u else none) ∧
      ψ2 ⟨m, by omega⟩ = ψ1 ⟨m, hm1⟩ := by
    intro N1 N2 hN hm1 ψ1; subst hN; exact ⟨rfl, rfl, rfl, rfl⟩
  have hT := htr (L * r + 1) (m + 1 + b) hlen (by
    dsimp only [m]
    have : L * (r - a.val) ≤ L * r := Nat.mul_le_mul_left L (Nat.sub_le r a.val)
    omega) φ
  have hG := hgen (fun t : Fin (m + 1 + b) => φ ⟨t.val, by omega⟩)
  unfold pathDyadic_b20
  rw [hT.1, hT.2.1, hT.2.2.1, hG.1, hG.2.1, hG.2.2]
  exact ⟨rfl, rfl, rfl⟩

private theorem base_dyadic_sin_sq_lower_bound_b20 {B r M : ℕ} [NeZero M]
    (hB : 4 ≤ B) (hM : 3 ≤ M) (hModd : M % 2 = 1) (hcopB1 : Nat.Coprime M (B - 1))
    (hrM : M < B ^ (r - 1)) {m : ℕ} (hm1 : 1 ≤ m) (hmM : m < M) :
    (Real.sin (Real.pi / ((2 * B : ℕ) : ℝ))) ^ 2 ≤ baseDyadicSinSqSum B r M m := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (NeZero.pos M)
  have hr2 : 2 ≤ r := by
    by_contra hlt
    push Not at hlt
    have hr1 : r - 1 = 0 := by omega
    rw [hr1, pow_zero] at hrM
    omega
  -- Map m ↦ ((B - 1) * m) mod M ∈ {1, ..., M - 1}
  set m1 : ℕ := ((B - 1) * m) % M
  have hm1_lt : m1 < M := Nat.mod_lt _ (NeZero.pos M)
  have hm1_pos : 1 ≤ m1 := by
    apply Nat.pos_of_ne_zero
    intro h0
    have hdvd : M ∣ (B - 1) * m := Nat.dvd_of_mod_eq_zero h0
    have hMdvd_m : M ∣ m := hcopB1.dvd_of_dvd_mul_left hdvd
    have hle : M ≤ m := Nat.le_of_dvd hm1 hMdvd_m
    omega
  -- Symmetrize to m' ∈ [1, M/2) using M odd
  have hsym_exists : ∃ m' : ℕ, 1 ≤ m' ∧ 2 * m' < M ∧
      ∀ j : ℕ, (Real.sin (Real.pi * (((B ^ (j + 1) - B ^ j) * m : ℕ) : ℝ) / (M : ℝ))) ^ 2 =
        (Real.sin (Real.pi * ((B ^ j * m' : ℕ) : ℝ) / (M : ℝ))) ^ 2 := by
    have hmod_sin : ∀ (j : ℕ),
        (Real.sin (Real.pi * (((B ^ (j + 1) - B ^ j) * m : ℕ) : ℝ) / (M : ℝ))) ^ 2 =
          (Real.sin (Real.pi * ((B ^ j * m1 : ℕ) : ℝ) / (M : ℝ))) ^ 2 := by
      intro j
      have hsub : B ^ (j + 1) - B ^ j = B ^ j * (B - 1) := by
        rw [pow_succ, Nat.mul_sub, mul_one]
      have hdiv_eq : (B - 1) * m = M * (((B - 1) * m) / M) + m1 :=
        (Nat.div_add_mod ((B - 1) * m) M).symm
      set q : ℕ := B ^ j * (((B - 1) * m) / M)
      have hmul_eq : (B ^ (j + 1) - B ^ j) * m = M * q + B ^ j * m1 := by
        rw [hsub, mul_assoc, hdiv_eq, mul_add]
        dsimp only [q]; ring
      have harg :
          Real.pi * (((B ^ (j + 1) - B ^ j) * m : ℕ) : ℝ) / (M : ℝ) =
            (q : ℝ) * Real.pi + Real.pi * ((B ^ j * m1 : ℕ) : ℝ) / (M : ℝ) := by
        rw [hmul_eq]; push_cast; field_simp [ne_of_gt hMpos]
      rw [harg, Real.sin_add, Real.sin_nat_mul_pi, zero_mul, zero_add, Real.cos_nat_mul_pi,
        mul_pow]
      have hneg1 : ((-1 : ℝ) ^ q) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm q 2, pow_mul]; norm_num
      rw [hneg1, one_mul]
    by_cases hhalf : 2 * m1 < M
    · exact ⟨m1, hm1_pos, hhalf, hmod_sin⟩
    · refine ⟨M - m1, Nat.sub_pos_of_lt hm1_lt, by omega, fun j => ?_⟩
      rw [hmod_sin j]
      have hcast : ((B ^ j * (M - m1) : ℕ) : ℝ) =
          (B ^ j : ℝ) * (M : ℝ) - ((B ^ j * m1 : ℕ) : ℝ) := by
        have hle : B ^ j * m1 ≤ B ^ j * M := Nat.mul_le_mul_left _ (le_of_lt hm1_lt)
        rw [Nat.mul_sub, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
      have harg :
          Real.pi * ((B ^ j * (M - m1) : ℕ) : ℝ) / (M : ℝ) =
            ((B ^ j : ℕ) : ℝ) * Real.pi - Real.pi * ((B ^ j * m1 : ℕ) : ℝ) / (M : ℝ) := by
        rw [hcast, Nat.cast_pow]; field_simp [ne_of_gt hMpos]
      rw [harg, Real.sin_sub, Real.sin_nat_mul_pi, zero_mul, zero_sub, neg_sq,
        Real.cos_nat_mul_pi, mul_pow]
      have hneg1 : ((-1 : ℝ) ^ (B ^ j)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm (B ^ j) 2, pow_mul]; norm_num
      rw [hneg1, one_mul]
  rcases hsym_exists with ⟨m', hm'1, hm'half, hsin_eq⟩
  -- Find minimal j with M ≤ 2 * B * (B ^ j * m')
  have hex : ∃ j : ℕ, M ≤ 2 * B * (B ^ j * m') := by
    refine ⟨r - 1, ?_⟩
    have h1 : B ^ (r - 1) ≤ B ^ (r - 1) * m' := Nat.le_mul_of_pos_right _ hm'1
    have h2 : B ^ (r - 1) * m' ≤ 2 * B * (B ^ (r - 1) * m') := Nat.le_mul_of_pos_left _ (by omega)
    omega
  classical
  set j : ℕ := Nat.find hex with hj_def
  have hj_ge : M ≤ 2 * B * (B ^ j * m') := Nat.find_spec hex
  have hj_lt : 2 * (B ^ j * m') < M := by
    cases hj0 : j with
    | zero => simpa using hm'half
    | succ j' =>
        have hmin : ¬ (M ≤ 2 * B * (B ^ j' * m')) :=
          Nat.find_min hex (by rw [← hj_def, hj0]; exact Nat.lt_succ_self j')
        have hlt : 2 * B * (B ^ j' * m') < M := Nat.lt_of_not_ge hmin
        have hpow : 2 * (B ^ (j' + 1) * m') = 2 * B * (B ^ j' * m') := by rw [pow_succ]; ring
        omega
  have hj_r : j + 1 < r := by
    cases hj0 : j with
    | zero => omega
    | succ j' =>
        have hmin : ¬ (M ≤ 2 * B * (B ^ j' * m')) :=
          Nat.find_min hex (by rw [← hj_def, hj0]; exact Nat.lt_succ_self j')
        have hlt : 2 * B * (B ^ j' * m') < M := Nat.lt_of_not_ge hmin
        have hpow_lt : B ^ (j' + 1) < B ^ (r - 1) := by
          have h1 : B ^ (j' + 1) = B * B ^ j' := by rw [pow_succ]; ring
          have h2 : B * B ^ j' ≤ 2 * B * (B ^ j' * m') := by
            have h1' : B * B ^ j' * 1 ≤ B * B ^ j' * (2 * m') :=
              Nat.mul_le_mul_left _ (by omega)
            have heq' : 2 * B * (B ^ j' * m') = B * B ^ j' * (2 * m') := by ring
            omega
          omega
        have hexp : j' + 1 < r - 1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < B)).1 hpow_lt
        omega
  let a : Fin r := ⟨j, by omega⟩
  let b : Fin r := ⟨j + 1, hj_r⟩
  have hab : a < b := Nat.lt_succ_self j
  -- Keep the single ordered pair (a, b) = (j, j + 1) inside baseDyadicSinSqSum!
  have hsingle :
      (Real.sin (Real.pi * (((B ^ (j + 1) - B ^ j) * m : ℕ) : ℝ) / (M : ℝ))) ^ 2 ≤
        baseDyadicSinSqSum B r M m := by
    unfold baseDyadicSinSqSum
    have hrow :
        (Real.sin (Real.pi * (((B ^ (j + 1) - B ^ j) * m : ℕ) : ℝ) / (M : ℝ))) ^ 2 ≤
          ∑ b' : Fin r, if a < b' then
            (Real.sin (Real.pi * (((B ^ (b' : ℕ) - B ^ (a : ℕ)) * m : ℕ) : ℝ) / (M : ℝ))) ^ 2
          else 0 := by
      have hs := Finset.single_le_sum
        (f := fun b' : Fin r => if a < b' then
          (Real.sin (Real.pi * (((B ^ (b' : ℕ) - B ^ (a : ℕ)) * m : ℕ) : ℝ) / (M : ℝ))) ^ 2
        else 0)
        (fun b' _ => by by_cases h : a < b' <;> simp [h]; positivity)
        (Finset.mem_univ b)
      simp only [hab, ↓reduceIte] at hs
      exact hs
    have hall := Finset.single_le_sum
      (f := fun a' : Fin r => ∑ b' : Fin r, if a' < b' then
        (Real.sin (Real.pi * (((B ^ (b' : ℕ) - B ^ (a' : ℕ)) * m : ℕ) : ℝ) / (M : ℝ))) ^ 2
      else 0)
      (fun a' _ => Finset.sum_nonneg fun b' _ => by by_cases h : a' < b' <;> simp [h]; positivity)
      (Finset.mem_univ a)
    linarith
  rw [hsin_eq j] at hsingle
  -- Compare θ = π (B^j m') / M ∈ [π / (2 B), π / 2)
  set θ : ℝ := Real.pi * ((B ^ j * m' : ℕ) : ℝ) / (M : ℝ)
  have h2Bpos : (0 : ℝ) < ((2 * B : ℕ) : ℝ) := by positivity
  have hθ_lb : Real.pi / ((2 * B : ℕ) : ℝ) ≤ θ := by
    dsimp only [θ]
    have hge : (M : ℝ) ≤ ((2 * B : ℕ) : ℝ) * ((B ^ j * m' : ℕ) : ℝ) := by
      have : M ≤ (2 * B) * (B ^ j * m') := hj_ge
      exact_mod_cast this
    rw [div_le_div_iff₀ h2Bpos hMpos]
    nlinarith [Real.pi_pos]
  have hθ_ub : θ ≤ Real.pi / 2 := by
    dsimp only [θ]
    have hlt : 2 * ((B ^ j * m' : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_of_lt hj_lt)
    rw [div_le_div_iff₀ hMpos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.pi_pos]
  have hpiB_pos : 0 < Real.pi / ((2 * B : ℕ) : ℝ) := div_pos Real.pi_pos h2Bpos
  have hsin_le := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos, hpiB_pos]) hθ_ub hθ_lb
  have hsin_nn : 0 ≤ Real.sin (Real.pi / ((2 * B : ℕ) : ℝ)) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    have h2B1 : (1 : ℝ) ≤ ((2 * B : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * B)
    rw [div_le_iff₀ h2Bpos]; nlinarith [Real.pi_pos]
  have hsq : (Real.sin (Real.pi / ((2 * B : ℕ) : ℝ))) ^ 2 ≤ (Real.sin θ) ^ 2 := by nlinarith
  linarith

private theorem base_dyadic_WA_lt_one_b20 {p L r : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L) (_hr : 1 ≤ r) :
    0 < 1 - (r : ℝ) * geomWeight p (L * r) * (1 - geomWeight p L) := by
  set t : ℝ := geomWeight p L
  have ht_pos : 0 < t := geomWeight_pos_b20 hp L
  have ht_lt1 : t < 1 := geomWeight_lt_one_b20 hp hL
  have hpow : geomWeight p (L * r) = t ^ r := by
    dsimp only [t]; unfold geomWeight; rw [pow_mul]
  rw [hpow]
  -- (1 - t) * ∑_{i < r} t^i = 1 - t^r, and each t^i ≥ t^{r-1} > t^r!
  have hsum_geom : ∀ k : ℕ, (1 - t) * ∑ i : Fin k, t ^ i.val = 1 - t ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k' ih =>
        rw [Fin.sum_univ_castSucc, mul_add]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih, pow_succ]; ring
  have hsum_geom_r := hsum_geom r
  have hsum_lb : (r : ℝ) * t ^ r ≤ ∑ i : Fin r, t ^ i.val := by
    have hterm : ∀ i : Fin r, t ^ r ≤ t ^ i.val := fun i =>
      pow_le_pow_of_le_one (le_of_lt ht_pos) (le_of_lt ht_lt1) (le_of_lt i.isLt)
    calc
      (r : ℝ) * t ^ r = ∑ _i : Fin r, t ^ r := by simp
      _ ≤ ∑ i : Fin r, t ^ i.val := Finset.sum_le_sum fun i _ => hterm i
  have hmul := mul_le_mul_of_nonneg_left hsum_lb (by linarith : 0 ≤ 1 - t)
  have htr_pos : 0 < t ^ r := pow_pos ht_pos r
  linarith

private theorem base_dyadic_3d_centroid_dft_bound_b20 {p L M L' r : ℕ}
    [NeZero L] [NeZero M] [NeZero L']
    (hp : 1 ≤ p) (hL : 2 ≤ L) (hM : 3 ≤ M) (hModd : M % 2 = 1) (hcop : Nat.Coprime M (2 * p))
    {c : ℤ} (hcopc : Nat.Coprime c.natAbs M) (hcopB1 : Nat.Coprime M (2 ^ L - 1))
    (hrM : M < (2 ^ L) ^ (r - 1)) (ξ : ZMod M) (η : ZMod L') (f : Fin L × ZMod M → ℂ) :
    ((4 / ((p : ℝ) + 1)) * (1 - (r : ℝ) * geomWeight p (L * r) * (1 - geomWeight p L)) *
        (geomWeight p (L * r) / (r : ℝ)) *
        (Real.sin (Real.pi / ((2 * 2 ^ L : ℕ) : ℝ))) ^ 2) *
        (l2PiSqNorm p L M f -
          ∑ u : Fin L, piFiber p L u *
            (‖dft_b20 (fun n => f (u, n)) ((p : ZMod M) * (c : ZMod M)⁻¹ * ξ)‖ ^ 2 / ((M : ℝ) ^ 2))) ≤
      l2PiSqNorm p L M f -
        l2PiSqNorm p L M (kStepMarkovOp p L M c
          (fun t : Fin (L * r + 1) => threeDimPhase M L' ξ η t) f) := by
  have hr2 : 2 ≤ r := by
    by_contra hlt; push Not at hlt
    have : r - 1 = 0 := by omega
    rw [this, pow_zero] at hrM; omega
  have hB4 : 4 ≤ 2 ^ L := by
    have : 2 ^ 2 ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL
    omega
  have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop).1.symm
  have hcopp : Nat.Coprime p M := (Nat.coprime_mul_iff_right.1 hcop).2.symm
  have hu2 : IsUnit (2 : ZMod M) := by simpa using isUnit_natCast_of_coprime_b20 (a := 2) hcop2
  have hup : IsUnit (p : ZMod M) := isUnit_natCast_of_coprime_b20 hcopp
  have huc : IsUnit (c : ZMod M) := isUnit_intCast_of_coprime_b20 hcopc
  have hpinv : IsUnit (p : ZMod M)⁻¹ := isUnit_inv_zmod_b20 hup
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (NeZero.pos M)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  let j0 : Fin L := ⟨0, by omega⟩
  let φ : Fin (L * r + 1) → ℂ := fun t => threeDimPhase M L' ξ η t
  have hφ : ∀ t, ‖φ t‖ = 1 := fun t => norm_threeDimPhase_b20 ξ η t
  -- Build the disjoint set S = {pathDyadic L r a u : a : Fin r, u : Fin L}
  let enc : Fin r × Fin L → (Fin (L * r + 1) → Option (Fin L)) :=
    fun au => pathDyadic_b20 L r au.1 au.2
  have henc_inj : Function.Injective enc := by
    intro ⟨a1, u1⟩ ⟨a2, u2⟩ h
    have hidx : L * (r - a1.val) < L * r + 1 := by
      have : L * (r - a1.val) ≤ L * r := Nat.mul_le_mul_left L (Nat.sub_le r a1.val)
      omega
    have hval := congrFun h ⟨L * (r - a1.val), hidx⟩
    dsimp only [enc, pathDyadic_b20] at hval
    simp only [↓reduceIte] at hval
    by_cases heq : L * (r - a1.val) = L * (r - a2.val)
    · have ha_eq : a1 = a2 := Fin.ext (by
        have h1 : r - a1.val = r - a2.val := Nat.eq_of_mul_eq_mul_left (by omega : 0 < L) heq
        have := a1.isLt; have := a2.isLt; omega)
      simp only [heq, ↓reduceIte] at hval
      exact Prod.ext ha_eq (Option.some.inj hval)
    · simp only [heq, ↓reduceIte] at hval
      exact absurd hval (by simp)
  let S : Finset (Fin (L * r + 1) → Option (Fin L)) := Finset.univ.image enc
  set W_A : ℝ := (r : ℝ) * geomWeight p (L * r) * (1 - geomWeight p L)
  have hW_S : ∑ γ ∈ S, pathProb p L j0 γ = W_A := by
    rw [Finset.sum_image (fun _ _ _ _ h => henc_inj h), Fintype.sum_prod_type]
    have hterm : ∀ a : Fin r, ∑ u : Fin L, pathProb p L j0 (enc (a, u)) =
        geomWeight p (L * r) * (1 - geomWeight p L) := fun a => by
      have h1 : ∀ u : Fin L, pathProb p L j0 (enc (a, u)) =
          ((1 / ((p : ℝ) + 1)) * geomWeight p (L * r)) * geomWeight p u.val := fun u =>
        (pathDyadic_eval_b20 (M := M) hL c φ a u 0).2.1
      simp_rw [h1, ← Finset.mul_sum]
      have hZ : ∑ u : Fin L, geomWeight p u.val = ((p : ℝ) + 1) * (1 - geomWeight p L) :=
        geomNormZ_eq_b20 p L
      rw [hZ]
      have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hp1]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [W_A]; ring
  have hW_compl : ∑ γ ∈ Sᶜ, pathProb p L j0 γ = 1 - W_A := by
    have htot := Finset.sum_add_sum_compl S (fun γ => pathProb p L j0 γ)
    rw [sum_pathProb_eq_one_b20, hW_S] at htot
    linarith
  have h1_WA_pos : 0 < 1 - W_A := base_dyadic_WA_lt_one_b20 hp (by omega) (by omega)
  -- At each n : ZMod M, apply unweighted centroid variance on Sᶜ × S!
  have hpt_n : ∀ n : ZMod M,
      (1 - W_A) * ((1 / ((p : ℝ) + 1)) * (geomWeight p (L * r) / (r : ℝ))) *
          ∑ u : Fin L, geomWeight p u.val *
            ∑ a : Fin r, ∑ b : Fin r, (if a < b then
              ‖pathPhase j0 φ (pathDyadic_b20 L r a u) *
                  f (pathEnd p L M c (j0, n) (pathDyadic_b20 L r a u)) -
                pathPhase j0 φ (pathDyadic_b20 L r b u) *
                  f (pathEnd p L M c (j0, n) (pathDyadic_b20 L r b u))‖ ^ 2
            else 0) ≤
        (1 / 2 : ℝ) * ∑ γ₁ : Fin (L * r + 1) → Option (Fin L),
          ∑ γ₂ : Fin (L * r + 1) → Option (Fin L),
            pathProb p L j0 γ₁ * pathProb p L j0 γ₂ *
              ‖pathPhase j0 φ γ₁ * f (pathEnd p L M c (j0, n) γ₁) -
                pathPhase j0 φ γ₂ * f (pathEnd p L M c (j0, n) γ₂)‖ ^ 2 := by
    intro n
    let v : (Fin (L * r + 1) → Option (Fin L)) → ℂ :=
      fun γ => pathPhase j0 φ γ * f (pathEnd p L M c (j0, n) γ)
    let F : (Fin (L * r + 1) → Option (Fin L)) → (Fin (L * r + 1) → Option (Fin L)) → ℝ :=
      fun γ₁ γ₂ => pathProb p L j0 γ₁ * pathProb p L j0 γ₂ * ‖v γ₁ - v γ₂‖ ^ 2
    have hF_nn : ∀ x y, 0 ≤ F x y := fun x y =>
      mul_nonneg (mul_nonneg (pathProb_nonneg_b20 p L _ _) (pathProb_nonneg_b20 p L _ _))
        (sq_nonneg _)
    have hF_sym : ∀ x y, F x y = F y x := fun x y => by dsimp only [F]; rw [norm_sub_rev]; ring
    have hcross_le :
        ∑ γ ∈ Sᶜ, ∑ γ' ∈ S, F γ γ' ≤
          (1 / 2 : ℝ) * ∑ γ₁, ∑ γ₂, F γ₁ γ₂ := by
      have h1 := (Finset.sum_add_sum_compl S (fun γ₁ => ∑ γ₂, F γ₁ γ₂)).symm
      have h2 : ∑ γ₁ ∈ S, ∑ γ₂, F γ₁ γ₂ =
          (∑ γ₁ ∈ S, ∑ γ₂ ∈ S, F γ₁ γ₂) + (∑ γ₁ ∈ S, ∑ γ₂ ∈ Sᶜ, F γ₁ γ₂) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun γ₁ _ => (Finset.sum_add_sum_compl S (fun γ₂ => F γ₁ γ₂)).symm
      have h3 : ∑ γ₁ ∈ Sᶜ, ∑ γ₂, F γ₁ γ₂ =
          (∑ γ₁ ∈ Sᶜ, ∑ γ₂ ∈ S, F γ₁ γ₂) + (∑ γ₁ ∈ Sᶜ, ∑ γ₂ ∈ Sᶜ, F γ₁ γ₂) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun γ₁ _ => (Finset.sum_add_sum_compl S (fun γ₂ => F γ₁ γ₂)).symm
      have hsym_sum : ∑ γ₁ ∈ S, ∑ γ₂ ∈ Sᶜ, F γ₁ γ₂ = ∑ γ₁ ∈ Sᶜ, ∑ γ₂ ∈ S, F γ₁ γ₂ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hF_sym b a
      have hnn1 : 0 ≤ ∑ γ₁ ∈ S, ∑ γ₂ ∈ S, F γ₁ γ₂ :=
        Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hF_nn a b
      have hnn2 : 0 ≤ ∑ γ₁ ∈ Sᶜ, ∑ γ₂ ∈ Sᶜ, F γ₁ γ₂ :=
        Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hF_nn a b
      linarith
    have hinner_lb : ∀ γ ∈ Sᶜ,
        pathProb p L j0 γ * (((1 / ((p : ℝ) + 1)) * (geomWeight p (L * r) / (r : ℝ))) *
            ∑ u : Fin L, geomWeight p u.val *
              ∑ a : Fin r, ∑ b : Fin r, if a < b then
                ‖v (pathDyadic_b20 L r a u) - v (pathDyadic_b20 L r b u)‖ ^ 2 else 0) ≤
          ∑ γ' ∈ S, F γ γ' := by
      intro γ _
      rw [Finset.sum_image (fun _ _ _ _ h => henc_inj h), Fintype.sum_prod_type_right]
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      have hcv := unweighted_centroid_complex_b20 (v γ) (fun a : Fin r => v (pathDyadic_b20 L r a u))
      have hdiv : (∑ a : Fin r, ∑ b : Fin r, if a < b then
            ‖v (pathDyadic_b20 L r a u) - v (pathDyadic_b20 L r b u)‖ ^ 2 else 0) / (r : ℝ) ≤
          ∑ a : Fin r, ‖v γ - v (pathDyadic_b20 L r a u)‖ ^ 2 := by
        rwa [div_le_iff₀ hr_pos, mul_comm]
      have hprob_u : ∀ a : Fin r, pathProb p L j0 (enc (a, u)) =
          (1 / ((p : ℝ) + 1)) * geomWeight p (L * r) * geomWeight p u.val := fun a =>
        (pathDyadic_eval_b20 (M := M) hL c φ a u 0).2.1
      have hrhs_u : ∑ a : Fin r, F γ (enc (a, u)) =
          (pathProb p L j0 γ * ((1 / ((p : ℝ) + 1)) * geomWeight p (L * r) * geomWeight p u.val)) *
            ∑ a : Fin r, ‖v γ - v (pathDyadic_b20 L r a u)‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        dsimp only [F]; rw [hprob_u a]
      rw [hrhs_u]
      have hscale_nn : 0 ≤ pathProb p L j0 γ *
          ((1 / ((p : ℝ) + 1)) * geomWeight p (L * r) * geomWeight p u.val) :=
        mul_nonneg (pathProb_nonneg_b20 p L _ _)
          (mul_nonneg (mul_nonneg (by positivity) (le_of_lt (geomWeight_pos_b20 hp (L * r))))
            (le_of_lt (geomWeight_pos_b20 hp u.val)))
      have hmul := mul_le_mul_of_nonneg_left hdiv hscale_nn
      have hrew : pathProb p L j0 γ *
          ((1 / ((p : ℝ) + 1)) * geomWeight p (L * r) * geomWeight p u.val) *
          ((∑ a : Fin r, ∑ b : Fin r, if a < b then
            ‖v (pathDyadic_b20 L r a u) - v (pathDyadic_b20 L r b u)‖ ^ 2 else 0) / (r : ℝ)) =
          pathProb p L j0 γ * ((1 / ((p : ℝ) + 1)) * (geomWeight p (L * r) / (r : ℝ))) *
            (geomWeight p u.val * ∑ a : Fin r, ∑ b : Fin r, if a < b then
              ‖v (pathDyadic_b20 L r a u) - v (pathDyadic_b20 L r b u)‖ ^ 2 else 0) := by ring
      linarith
    have hsum_compl := Finset.sum_le_sum hinner_lb
    rw [← Finset.sum_mul, hW_compl] at hsum_compl
    linarith
  -- Keep j = j0 fiber and reindex each pair (a < b, u) via Fourier Parseval!
  have hvar := kStep_markov_variance_identity_b20 hL hcop c hφ f
  have hkeep0 :
      ((1 - W_A) * ((1 / ((p : ℝ) + 1)) * (geomWeight p (L * r) / (r : ℝ)))) *
          ∑ u : Fin L, piFiber p L u * ((1 / (M : ℝ)) *
            ∑ a : Fin r, ∑ b : Fin r, if a < b then
              ∑ n : ZMod M,
                ‖pathPhase j0 φ (pathDyadic_b20 L r a u) *
                    f (pathEnd p L M c (j0, n) (pathDyadic_b20 L r a u)) -
                  pathPhase j0 φ (pathDyadic_b20 L r b u) *
                    f (pathEnd p L M c (j0, n) (pathDyadic_b20 L r b u))‖ ^ 2
            else 0) ≤
        l2PiSqNorm p L M f - l2PiSqNorm p L M (kStepMarkovOp p L M c φ f) := by
    have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod M))) fun n _ =>
      mul_le_mul_of_nonneg_left (hpt_n n) (le_of_lt (piState_pos_b20 hp (by omega) (j0, n)))
    have hsingle :
        ∑ n : ZMod M, piState p L M (j0, n) *
            ((1 / 2 : ℝ) * ∑ γ₁ : Fin (L * r + 1) → Option (Fin L),
              ∑ γ₂ : Fin (L * r + 1) → Option (Fin L),
                pathProb p L j0 γ₁ * pathProb p L j0 γ₂ *
                  ‖pathPhase j0 φ γ₁ * f (pathEnd p L M c (j0, n) γ₁) -
                    pathPhase j0 φ γ₂ * f (pathEnd p L M c (j0, n) γ₂)‖ ^ 2) ≤
          l2PiSqNorm p L M f - l2PiSqNorm p L M (kStepMarkovOp p L M c φ f) := by
      rw [hvar, Fintype.sum_prod_type, Finset.mul_sum]
      have hs := Finset.single_le_sum
        (f := fun j : Fin L => (1 / 2 : ℝ) * ∑ n : ZMod M, piState p L M (j, n) *
          ∑ γ₁ : Fin (L * r + 1) → Option (Fin L), ∑ γ₂ : Fin (L * r + 1) → Option (Fin L),
            pathProb p L j γ₁ * pathProb p L j γ₂ *
              ‖pathPhase j φ γ₁ * f (pathEnd p L M c (j, n) γ₁) -
                pathPhase j φ γ₂ * f (pathEnd p L M c (j, n) γ₂)‖ ^ 2)
        (fun j _ => mul_nonneg (by norm_num) (Finset.sum_nonneg fun n _ =>
          mul_nonneg (le_of_lt (piState_pos_b20 hp (by omega) (j, n)))
            (Finset.sum_nonneg fun γ₁ _ => Finset.sum_nonneg fun γ₂ _ =>
              mul_nonneg (mul_nonneg (pathProb_nonneg_b20 p L _ _) (pathProb_nonneg_b20 p L _ _))
                (sq_nonneg _))))
        (Finset.mem_univ j0)
      rw [Finset.mul_sum] at hs
      have heq :
          ∑ n : ZMod M, (1 / 2 : ℝ) * (piState p L M (j0, n) *
              ∑ γ₁ : Fin (L * r + 1) → Option (Fin L), ∑ γ₂ : Fin (L * r + 1) → Option (Fin L),
                pathProb p L j0 γ₁ * pathProb p L j0 γ₂ *
                  ‖pathPhase j0 φ γ₁ * f (pathEnd p L M c (j0, n) γ₁) -
                    pathPhase j0 φ γ₂ * f (pathEnd p L M c (j0, n) γ₂)‖ ^ 2) =
            ∑ n : ZMod M, piState p L M (j0, n) *
              ((1 / 2 : ℝ) * ∑ γ₁ : Fin (L * r + 1) → Option (Fin L),
                ∑ γ₂ : Fin (L * r + 1) → Option (Fin L),
                  pathProb p L j0 γ₁ * pathProb p L j0 γ₂ *
                    ‖pathPhase j0 φ γ₁ * f (pathEnd p L M c (j0, n) γ₁) -
                      pathPhase j0 φ γ₂ * f (pathEnd p L M c (j0, n) γ₂)‖ ^ 2) :=
        Finset.sum_congr rfl fun n _ => by ring
      linarith
    have hlhs :
        ∑ n : ZMod M, piState p L M (j0, n) *
            ((1 - W_A) * ((1 / ((p : ℝ) + 1)) * (geomWeight p (L * r) / (r : ℝ))) *
              ∑ u : Fin L, geomWeight p u.val *
                ∑ a : Fin r, ∑ b : Fin r, if a < b then
                  ‖pathPhase j0 φ (pathDyadic_b20 L r a u) *
                      f (pathEnd p L M c (j0, n) (pathDyadic_b20 L r a u)) -
                    pathPhase j0 φ (pathDyadic_b20 L r b u) *
                      f (pathEnd p L M c (j0, n) (pathDyadic_b20 L r b u))‖ ^ 2
                else 0) =
          ((1 - W_A) * ((1 / ((p : ℝ) + 1)) * (geomWeight p (L * r) / (r : ℝ)))) *
            ∑ u : Fin L, piFiber p L u * ((1 / (M : ℝ)) *
              ∑ a : Fin r, ∑ b : Fin r, if a < b then
                ∑ n : ZMod M,
                  ‖pathPhase j0 φ (pathDyadic_b20 L r a u) *
                      f (pathEnd p L M c (j0, n) (pathDyadic_b20 L r a u)) -
                    pathPhase j0 φ (pathDyadic_b20 L r b u) *
                      f (pathEnd p L M c (j0, n) (pathDyadic_b20 L r b u))‖ ^ 2
              else 0) := by
      unfold piState
      have hstep1 :
          ∑ n : ZMod M, (piFiber p L j0 / (M : ℝ)) *
              ((1 - W_A) * ((1 / ((p : ℝ) + 1)) * (geomWeight p (L * r) / (r : ℝ))) *
                ∑ u : Fin L, geomWeight p u.val *
                  ∑ a : Fin r, ∑ b : Fin r, if a < b then
                    ‖pathPhase j0 φ (pathDyadic_b20 L r a u) *
                        f (pathEnd p L M c (j0, n) (pathDyadic_b20 L r a u)) -
                      pathPhase j0 φ (pathDyadic_b20 L r b u) *
                        f (pathEnd p L M c (j0, n) (pathDyadic_b20 L r b u))‖ ^ 2
                  else 0) =
            (piFiber p L j0 / (M : ℝ)) *
              ((1 - W_A) * ((1 / ((p : ℝ) + 1)) * (geomWeight p (L * r) / (r : ℝ)))) *
              ∑ u : Fin L, geomWeight p u.val *
                ∑ n : ZMod M, ∑ a : Fin r, ∑ b : Fin r, if a < b then
                  ‖pathPhase j0 φ (pathDyadic_b20 L r a u) *
                      f (pathEnd p L M c (j0, n) (pathDyadic_b20 L r a u)) -
                    pathPhase j0 φ (pathDyadic_b20 L r b u) *
                      f (pathEnd p L M c (j0, n) (pathDyadic_b20 L r b u))‖ ^ 2
                else 0 := by
        simp_rw [← mul_assoc]
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1; refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
      rw [hstep1]
      have hswap_n : ∀ u : Fin L,
          ∑ n : ZMod M, ∑ a : Fin r, ∑ b : Fin r, (if a < b then
              ‖pathPhase j0 φ (pathDyadic_b20 L r a u) *
                  f (pathEnd p L M c (j0, n) (pathDyadic_b20 L r a u)) -
                pathPhase j0 φ (pathDyadic_b20 L r b u) *
                  f (pathEnd p L M c (j0, n) (pathDyadic_b20 L r b u))‖ ^ 2
            else 0) =
          ∑ a : Fin r, ∑ b : Fin r, if a < b then
            ∑ n : ZMod M,
              ‖pathPhase j0 φ (pathDyadic_b20 L r a u) *
                  f (pathEnd p L M c (j0, n) (pathDyadic_b20 L r a u)) -
                pathPhase j0 φ (pathDyadic_b20 L r b u) *
                  f (pathEnd p L M c (j0, n) (pathDyadic_b20 L r b u))‖ ^ 2
          else 0 := fun u => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hab : a < b <;> simp [hab]
      simp_rw [hswap_n]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      unfold piFiber geomWeight
      simp only [j0, pow_zero]
      ring
    linarith
  -- Now evaluate the Fourier Parseval sum for each fiber u : Fin L!
  set rStar : ZMod M := (p : ZMod M) * (c : ZMod M)⁻¹ * ξ
  have hfiber_parseval : ∀ u : Fin L,
      4 * (Real.sin (Real.pi / ((2 * 2 ^ L : ℕ) : ℝ))) ^ 2 *
          ((1 / (M : ℝ)) * ∑ m : ZMod M, ‖f (u, m)‖ ^ 2 -
            ‖dft_b20 (fun m => f (u, m)) rStar‖ ^ 2 / ((M : ℝ) ^ 2)) ≤
        (1 / (M : ℝ)) *
          ∑ a : Fin r, ∑ b : Fin r, (if a < b then
            ∑ n : ZMod M,
              ‖pathPhase j0 φ (pathDyadic_b20 L r a u) *
                  f (pathEnd p L M c (j0, n) (pathDyadic_b20 L r a u)) -
                pathPhase j0 φ (pathDyadic_b20 L r b u) *
                  f (pathEnd p L M c (j0, n) (pathDyadic_b20 L r b u))‖ ^ 2
          else 0) := by
    intro u
    -- For each a < b, compute the inner n-sum via shift_diff_fourier_b20
    have hpair_fourier : ∀ a b : Fin r, a < b →
        (M : ℝ) * ∑ n : ZMod M,
            ‖pathPhase j0 φ (pathDyadic_b20 L r a u) *
                f (pathEnd p L M c (j0, n) (pathDyadic_b20 L r a u)) -
              pathPhase j0 φ (pathDyadic_b20 L r b u) *
                f (pathEnd p L M c (j0, n) (pathDyadic_b20 L r b u))‖ ^ 2 =
          4 * ∑ q : ZMod M, ‖dft_b20 (fun m => f (u, m)) q‖ ^ 2 *
            (Real.sin (Real.pi *
              (((((2 ^ L) ^ (r - a.val) - (2 ^ L) ^ (r - b.val)) *
                (((p : ZMod M)⁻¹ * (c : ZMod M) * (q - rStar)).val)) : ℕ) : ℝ) / (M : ℝ))) ^ 2 := by
      intro a b hab
      have hrb_le : r - b.val ≤ r - a.val := by have := a.isLt; have := b.isLt; omega
      have hpow_le : (2 ^ L) ^ (r - b.val) ≤ (2 ^ L) ^ (r - a.val) :=
        Nat.pow_le_pow_right (by positivity) hrb_le
      set D : ℕ := (2 ^ L) ^ (r - a.val) - (2 ^ L) ^ (r - b.val)
      -- Reindex n ↦ end(a, u)_2 (affine bijection on ZMod M)
      have huA : IsUnit ((p : ZMod M)⁻¹ * ((2 : ZMod M) * (((2 ^ L) ^ r : ℕ) : ZMod M))) := by
        have h2B : (((2 ^ L) ^ r : ℕ) : ZMod M) = (2 : ZMod M) ^ (L * r) := by
          rw [← pow_mul]; push_cast; rfl
        rw [h2B]
        exact hpinv.mul (hu2.mul (hu2.pow (L * r)))
      let eB : ZMod M ≃ ZMod M := affineEquiv_b20 huA.unit
        (-((p : ZMod M)⁻¹ * ((((2 ^ L) ^ (r - a.val) : ℕ) : ZMod M) * (c : ZMod M))))
      have hshift_eq :
          ∑ n : ZMod M,
              ‖pathPhase j0 φ (pathDyadic_b20 L r a u) *
                  f (pathEnd p L M c (j0, n) (pathDyadic_b20 L r a u)) -
                pathPhase j0 φ (pathDyadic_b20 L r b u) *
                  f (pathEnd p L M c (j0, n) (pathDyadic_b20 L r b u))‖ ^ 2 =
            ∑ m : ZMod M,
              ‖f (u, m) - Complex.exp (2 * Real.pi * Complex.I *
                  ((((-(D : ZMod M) * ξ).val : ℂ))) / (M : ℂ)) *
                f (u, m + (p : ZMod M)⁻¹ * ((D : ZMod M) * (c : ZMod M)))‖ ^ 2 := by
        have hpt_n : ∀ n : ZMod M,
            ‖pathPhase j0 φ (pathDyadic_b20 L r a u) *
                f (pathEnd p L M c (j0, n) (pathDyadic_b20 L r a u)) -
              pathPhase j0 φ (pathDyadic_b20 L r b u) *
                f (pathEnd p L M c (j0, n) (pathDyadic_b20 L r b u))‖ ^ 2 =
              ‖f (u, eB n) - Complex.exp (2 * Real.pi * Complex.I *
                  ((((-(D : ZMod M) * ξ).val : ℂ))) / (M : ℂ)) *
                f (u, eB n + (p : ZMod M)⁻¹ * ((D : ZMod M) * (c : ZMod M)))‖ ^ 2 := by
          intro n
          have hEa := pathDyadic_eval_b20 (p := p) (M := M) hL c φ a u n
          have hEb := pathDyadic_eval_b20 (p := p) (M := M) hL c φ b u n
          rw [hEa.1, hEb.1, hEa.2.2, hEb.2.2]
          have heA : (p : ZMod M)⁻¹ * ((2 : ZMod M) * (((2 ^ L) ^ r : ℕ) : ZMod M) * n -
              (((2 ^ L) ^ (r - a.val) : ℕ) : ZMod M) * (c : ZMod M)) = eB n := by
            dsimp only [eB]; rw [affineEquiv_b20_apply, IsUnit.unit_spec]; ring
          have heB : (p : ZMod M)⁻¹ * ((2 : ZMod M) * (((2 ^ L) ^ r : ℕ) : ZMod M) * n -
              (((2 ^ L) ^ (r - b.val) : ℕ) : ZMod M) * (c : ZMod M)) =
              eB n + (p : ZMod M)⁻¹ * ((D : ZMod M) * (c : ZMod M)) := by
            rw [← heA]; dsimp only [D]; rw [Nat.cast_sub hpow_le]; ring
          rw [heA, heB]
          -- Compute phase ratio φ(L*(r-b)) * star (φ(L*(r-a))) = exp(2π i (-(D * ξ)).val / M)!
          have hidx_a : L * (r - a.val) < L * r + 1 := by
            have : L * (r - a.val) ≤ L * r := Nat.mul_le_mul_left L (Nat.sub_le r a.val); omega
          have hidx_b : L * (r - b.val) < L * r + 1 := by
            have : L * (r - b.val) ≤ L * r := Nat.mul_le_mul_left L (Nat.sub_le r b.val); omega
          have hph_ratio :
              φ ⟨L * (r - b.val), hidx_b⟩ * star (φ ⟨L * (r - a.val), hidx_a⟩) =
                Complex.exp (2 * Real.pi * Complex.I *
                  ((((-(D : ZMod M) * ξ).val : ℂ))) / (M : ℂ)) := by
            have hle_exp : L * (r - b.val) ≤ L * (r - a.val) := Nat.mul_le_mul_left L hrb_le
            have h1 := threeDimPhase_mul_star_b20 ξ η hle_exp
            have hstar_swap :
                threeDimPhase M L' ξ η (L * (r - b.val)) *
                    star (threeDimPhase M L' ξ η (L * (r - a.val))) =
                  star (threeDimPhase M L' ξ η (L * (r - a.val)) *
                    star (threeDimPhase M L' ξ η (L * (r - b.val)))) := by
              rw [star_mul, star_star, mul_comm]
            dsimp only [φ]
            rw [hstar_swap, h1, Complex.star_def, ← Complex.exp_conj]
            have hconj :
                (starRingEnd ℂ) (2 * Real.pi * Complex.I *
                    ((((2 ^ (L * (r - a.val)) - 2 ^ (L * (r - b.val)) : ℕ) : ZMod M) * ξ).val : ℂ) /
                      (M : ℂ)) =
                  2 * Real.pi * Complex.I *
                    (((-((((2 ^ (L * (r - a.val)) - 2 ^ (L * (r - b.val)) : ℕ) : ZMod M) * ξ).val : ℤ)) : ℤ) : ℂ) /
                      (M : ℂ) := by
              simp only [map_div₀, map_mul, map_ofNat, map_natCast, Complex.conj_ofReal,
                Complex.conj_I, Int.cast_neg, Int.cast_natCast]; ring
            rw [hconj]
            have hD_eq : 2 ^ (L * (r - a.val)) - 2 ^ (L * (r - b.val)) = D := by
              dsimp only [D]; rw [pow_mul, pow_mul]
            have hmod :
                (((-((((2 ^ (L * (r - a.val)) - 2 ^ (L * (r - b.val)) : ℕ) : ZMod M) * ξ).val : ℤ)) : ℤ) : ZMod M) =
                  ((((-(D : ZMod M) * ξ).val : ℤ) : ZMod M)) := by
              rw [hD_eq, Int.cast_neg, Int.cast_natCast, Int.cast_natCast,
                ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
            simpa using exp_two_pi_I_zmod_eq_b20 _ _ hmod
          have hφa_u : φ ⟨L * (r - a.val), hidx_a⟩ * star (φ ⟨L * (r - a.val), hidx_a⟩) = 1 := by
            rw [Complex.star_def, Complex.mul_conj', hφ _]; norm_num
          have hfac :
              φ ⟨L * (r - a.val), hidx_a⟩ * f (u, eB n) -
                  φ ⟨L * (r - b.val), hidx_b⟩ *
                    f (u, eB n + (p : ZMod M)⁻¹ * ((D : ZMod M) * (c : ZMod M))) =
                φ ⟨L * (r - a.val), hidx_a⟩ *
                  (f (u, eB n) - (φ ⟨L * (r - b.val), hidx_b⟩ *
                    star (φ ⟨L * (r - a.val), hidx_a⟩)) *
                    f (u, eB n + (p : ZMod M)⁻¹ * ((D : ZMod M) * (c : ZMod M)))) := by
            have hmid :
                φ ⟨L * (r - a.val), hidx_a⟩ *
                    (φ ⟨L * (r - b.val), hidx_b⟩ * star (φ ⟨L * (r - a.val), hidx_a⟩)) =
                  φ ⟨L * (r - b.val), hidx_b⟩ := by
              calc
                _ = (φ ⟨L * (r - a.val), hidx_a⟩ * star (φ ⟨L * (r - a.val), hidx_a⟩)) *
                    φ ⟨L * (r - b.val), hidx_b⟩ := by ring
                _ = _ := by rw [hφa_u, one_mul]
            rw [mul_sub, ← mul_assoc, ← mul_assoc, hmid]
          rw [hfac, hph_ratio, norm_mul, hφ _, one_mul]
        simp_rw [hpt_n]
        exact Fintype.sum_equiv eB _ _ (fun _ => rfl)
      rw [hshift_eq, shift_diff_fourier_b20]
      congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      congr 1
      -- Identify sin²(π (( -D ξ + q p⁻¹ D c ).val) / M) == sin²(π (D * (p⁻¹ c (q - rStar)).val) / M)!
      set δ : ZMod M := (p : ZMod M)⁻¹ * (c : ZMod M) * (q - rStar)
      have hzmod : -(D : ZMod M) * ξ + q * ((p : ZMod M)⁻¹ * ((D : ZMod M) * (c : ZMod M))) =
          ((D * δ.val : ℕ) : ZMod M) := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val]
        dsimp only [δ, rStar]
        have hp_mul : (p : ZMod M)⁻¹ * (p : ZMod M) = 1 := ZMod.inv_mul_of_unit _ hup
        have hc_mul : (c : ZMod M) * (c : ZMod M)⁻¹ = 1 := ZMod.mul_inv_of_unit _ huc
        have hterm : (p : ZMod M)⁻¹ * (c : ZMod M) * ((p : ZMod M) * (c : ZMod M)⁻¹ * ξ) = ξ := by
          calc
            _ = ((p : ZMod M)⁻¹ * (p : ZMod M)) * ((c : ZMod M) * (c : ZMod M)⁻¹) * ξ := by ring
            _ = ξ := by rw [hp_mul, hc_mul, one_mul, one_mul]
        calc
          -(D : ZMod M) * ξ + q * ((p : ZMod M)⁻¹ * ((D : ZMod M) * (c : ZMod M))) =
              (D : ZMod M) * ((p : ZMod M)⁻¹ * (c : ZMod M) * q - ξ) := by ring
          _ = (D : ZMod M) * ((p : ZMod M)⁻¹ * (c : ZMod M) * q -
                (p : ZMod M)⁻¹ * (c : ZMod M) * ((p : ZMod M) * (c : ZMod M)⁻¹ * ξ)) := by rw [hterm]
          _ = (D : ZMod M) * ((p : ZMod M)⁻¹ * (c : ZMod M) * (q - (p : ZMod M) * (c : ZMod M)⁻¹ * ξ)) := by
            ring
      rw [hzmod, ZMod.val_natCast]
      have hdiv_eq : D * δ.val = M * ((D * δ.val) / M) + (D * δ.val) % M :=
        (Nat.div_add_mod (D * δ.val) M).symm
      set quot : ℕ := (D * δ.val) / M
      have harg : Real.pi * ((D * δ.val : ℕ) : ℝ) / (M : ℝ) =
          (quot : ℝ) * Real.pi + Real.pi * (((D * δ.val) % M : ℕ) : ℝ) / (M : ℝ) := by
        conv_lhs => rw [hdiv_eq]
        dsimp only [quot]; push_cast; field_simp [ne_of_gt hMpos]
      rw [harg, Real.sin_add, Real.sin_nat_mul_pi, zero_mul, zero_add, Real.cos_nat_mul_pi,
        mul_pow]
      have hneg1 : ((-1 : ℝ) ^ quot) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm quot 2, pow_mul]; norm_num
      rw [hneg1, one_mul]
    -- Sum hpair_fourier over a < b in Fin r and reindex (a, b) ↦ (r - 1 - b, r - 1 - a)!
    have hsum_fourier :
        (M : ℝ) * ∑ a : Fin r, ∑ b : Fin r, (if a < b then
            ∑ n : ZMod M,
              ‖pathPhase j0 φ (pathDyadic_b20 L r a u) *
                  f (pathEnd p L M c (j0, n) (pathDyadic_b20 L r a u)) -
                pathPhase j0 φ (pathDyadic_b20 L r b u) *
                  f (pathEnd p L M c (j0, n) (pathDyadic_b20 L r b u))‖ ^ 2
          else 0) =
          4 * ∑ q : ZMod M, ‖dft_b20 (fun m => f (u, m)) q‖ ^ 2 *
            baseDyadicSinSqSum (2 ^ L) r M
              ((((2 ^ L : ℕ) : ZMod M) * ((p : ZMod M)⁻¹ * (c : ZMod M) * (q - rStar))).val) := by
      rw [Finset.mul_sum]
      have h1 :
          ∑ a : Fin r, (M : ℝ) * ∑ b : Fin r, (if a < b then
              ∑ n : ZMod M,
                ‖pathPhase j0 φ (pathDyadic_b20 L r a u) *
                    f (pathEnd p L M c (j0, n) (pathDyadic_b20 L r a u)) -
                  pathPhase j0 φ (pathDyadic_b20 L r b u) *
                    f (pathEnd p L M c (j0, n) (pathDyadic_b20 L r b u))‖ ^ 2
            else 0) =
            ∑ a : Fin r, ∑ b : Fin r, ∑ q : ZMod M, (4 * ‖dft_b20 (fun m => f (u, m)) q‖ ^ 2) *
              (if a < b then
                (Real.sin (Real.pi *
                  (((((2 ^ L) ^ (r - a.val) - (2 ^ L) ^ (r - b.val)) *
                    (((p : ZMod M)⁻¹ * (c : ZMod M) * (q - rStar)).val)) : ℕ) : ℝ) / (M : ℝ))) ^ 2
              else 0) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hab : a < b
        · simp only [hab, ↓reduceIte]
          rw [hpair_fourier a b hab, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring
        · simp only [hab, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      rw [h1]
      have hswap1 :
          ∑ a : Fin r, ∑ b : Fin r, ∑ q : ZMod M, (4 * ‖dft_b20 (fun m => f (u, m)) q‖ ^ 2) *
              (if a < b then
                (Real.sin (Real.pi *
                  (((((2 ^ L) ^ (r - a.val) - (2 ^ L) ^ (r - b.val)) *
                    (((p : ZMod M)⁻¹ * (c : ZMod M) * (q - rStar)).val)) : ℕ) : ℝ) / (M : ℝ))) ^ 2
              else 0) =
            ∑ q : ZMod M, (4 * ‖dft_b20 (fun m => f (u, m)) q‖ ^ 2) *
              ∑ a : Fin r, ∑ b : Fin r, if a < b then
                (Real.sin (Real.pi *
                  (((((2 ^ L) ^ (r - a.val) - (2 ^ L) ^ (r - b.val)) *
                    (((p : ZMod M)⁻¹ * (c : ZMod M) * (q - rStar)).val)) : ℕ) : ℝ) / (M : ℝ))) ^ 2
              else 0 := by
        have hst :
            ∑ a : Fin r, ∑ b : Fin r, ∑ q : ZMod M, (4 * ‖dft_b20 (fun m => f (u, m)) q‖ ^ 2) *
                (if a < b then
                  (Real.sin (Real.pi *
                    (((((2 ^ L) ^ (r - a.val) - (2 ^ L) ^ (r - b.val)) *
                      (((p : ZMod M)⁻¹ * (c : ZMod M) * (q - rStar)).val)) : ℕ) : ℝ) / (M : ℝ))) ^ 2
                else 0) =
              ∑ a : Fin r, ∑ q : ZMod M, ∑ b : Fin r, (4 * ‖dft_b20 (fun m => f (u, m)) q‖ ^ 2) *
                (if a < b then
                  (Real.sin (Real.pi *
                    (((((2 ^ L) ^ (r - a.val) - (2 ^ L) ^ (r - b.val)) *
                      (((p : ZMod M)⁻¹ * (c : ZMod M) * (q - rStar)).val)) : ℕ) : ℝ) / (M : ℝ))) ^ 2
                else 0) := Finset.sum_congr rfl fun a _ => Finset.sum_comm
        rw [hst, Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
      rw [hswap1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      -- Reindex (a, b) ↦ (Fin.rev b, Fin.rev a) and factor out 2^L!
      set δ : ZMod M := (p : ZMod M)⁻¹ * (c : ZMod M) * (q - rStar)
      have hrev_sum :
          ∑ a : Fin r, ∑ b : Fin r, (if a < b then
              (Real.sin (Real.pi *
                (((((2 ^ L) ^ (r - a.val) - (2 ^ L) ^ (r - b.val)) * δ.val) : ℕ) : ℝ) / (M : ℝ))) ^ 2
            else 0) =
            baseDyadicSinSqSum (2 ^ L) r M ((((2 ^ L : ℕ) : ZMod M) * δ).val) := by
        unfold baseDyadicSinSqSum
        let revE : Fin r ≃ Fin r :=
          ⟨fun i => ⟨r - 1 - i.val, by have := i.isLt; omega⟩,
           fun i => ⟨r - 1 - i.val, by have := i.isLt; omega⟩,
           fun i => Fin.ext (by dsimp only; have := i.isLt; omega),
           fun i => Fin.ext (by dsimp only; have := i.isLt; omega)⟩
        have hrev_val : ∀ x : Fin r, (revE x).val = r - 1 - x.val := fun _ => rfl
        rw [Finset.sum_comm]
        rw [← Fintype.sum_equiv revE
          (fun b => ∑ a : Fin r, if a < revE b then
            (Real.sin (Real.pi * (((((2 ^ L) ^ (r - a.val) - (2 ^ L) ^ (r - (revE b).val)) * δ.val) : ℕ) : ℝ) / (M : ℝ))) ^ 2
          else 0)
          (fun b => ∑ a : Fin r, if a < b then
            (Real.sin (Real.pi * (((((2 ^ L) ^ (r - a.val) - (2 ^ L) ^ (r - b.val)) * δ.val) : ℕ) : ℝ) / (M : ℝ))) ^ 2
          else 0) (fun _ => rfl)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Fintype.sum_equiv revE
          (fun j => if revE j < revE i then
            (Real.sin (Real.pi * (((((2 ^ L) ^ (r - (revE j).val) - (2 ^ L) ^ (r - (revE i).val)) * δ.val) : ℕ) : ℝ) / (M : ℝ))) ^ 2
          else 0)
          (fun a => if a < revE i then
            (Real.sin (Real.pi * (((((2 ^ L) ^ (r - a.val) - (2 ^ L) ^ (r - (revE i).val)) * δ.val) : ℕ) : ℝ) / (M : ℝ))) ^ 2
          else 0) (fun _ => rfl)]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hlt_iff : revE j < revE i ↔ i < j := by
          simp only [Fin.lt_def, hrev_val]
          have := i.isLt; have := j.isLt; omega
        by_cases hij : i < j
        · have hji : revE j < revE i := hlt_iff.2 hij
          simp only [hij, hji, ↓reduceIte]
          have hri : r - (revE i).val = i.val + 1 := by
            rw [hrev_val]; have := i.isLt; omega
          have hrj : r - (revE j).val = j.val + 1 := by
            rw [hrev_val]; have := j.isLt; omega
          rw [hri, hrj]
          have hfac : ((2 ^ L) ^ (j.val + 1) - (2 ^ L) ^ (i.val + 1)) * δ.val =
              ((2 ^ L) ^ j.val - (2 ^ L) ^ i.val) * (2 ^ L * δ.val) := by
            rw [pow_succ, pow_succ, ← Nat.sub_mul]; ring
          rw [hfac]
          have hmod_val : (((2 ^ L : ℕ) : ZMod M) * δ).val = (2 ^ L * δ.val) % M := by
            have h1 : (((2 ^ L : ℕ) : ZMod M) * δ) = ((2 ^ L * δ.val : ℕ) : ZMod M) := by
              rw [Nat.cast_mul, ZMod.natCast_zmod_val]
            rw [h1, ZMod.val_natCast]
          rw [hmod_val]
          set D0 : ℕ := (2 ^ L) ^ j.val - (2 ^ L) ^ i.val
          have hdiv_eq : 2 ^ L * δ.val = M * ((2 ^ L * δ.val) / M) + (2 ^ L * δ.val) % M :=
            (Nat.div_add_mod (2 ^ L * δ.val) M).symm
          set quot : ℕ := D0 * ((2 ^ L * δ.val) / M)
          have harg : Real.pi * ((D0 * (2 ^ L * δ.val) : ℕ) : ℝ) / (M : ℝ) =
              (quot : ℝ) * Real.pi + Real.pi * ((D0 * ((2 ^ L * δ.val) % M) : ℕ) : ℝ) / (M : ℝ) := by
            conv_lhs => rw [hdiv_eq, mul_add]
            dsimp only [quot]; push_cast; field_simp [ne_of_gt hMpos]
          rw [harg, Real.sin_add, Real.sin_nat_mul_pi, zero_mul, zero_add, Real.cos_nat_mul_pi,
            mul_pow]
          have hneg1 : ((-1 : ℝ) ^ quot) ^ 2 = 1 := by
            rw [← pow_mul, mul_comm quot 2, pow_mul]; norm_num
          rw [hneg1, one_mul]
        · have hnji : ¬ revE j < revE i := fun h => hij (hlt_iff.1 h)
          simp only [hij, hnji, ↓reduceIte]
      rw [hrev_sum]; ring
    -- Apply base_dyadic_sin_sq_lower_bound_b20 to every q ≠ rStar!
    have hlb_M2 :
        4 * (Real.sin (Real.pi / ((2 * 2 ^ L : ℕ) : ℝ))) ^ 2 *
            ((M : ℝ) * ∑ m : ZMod M, ‖f (u, m)‖ ^ 2 - ‖dft_b20 (fun m => f (u, m)) rStar‖ ^ 2) ≤
          (M : ℝ) * ∑ a : Fin r, ∑ b : Fin r, if a < b then
            ∑ n : ZMod M,
              ‖pathPhase j0 φ (pathDyadic_b20 L r a u) *
                  f (pathEnd p L M c (j0, n) (pathDyadic_b20 L r a u)) -
                pathPhase j0 φ (pathDyadic_b20 L r b u) *
                  f (pathEnd p L M c (j0, n) (pathDyadic_b20 L r b u))‖ ^ 2
          else 0 := by
      rw [hsum_fourier]
      have hsplit :
          ∑ q : ZMod M, ‖dft_b20 (fun m => f (u, m)) q‖ ^ 2 =
            ‖dft_b20 (fun m => f (u, m)) rStar‖ ^ 2 +
            ∑ q ∈ Finset.univ.erase rStar, ‖dft_b20 (fun m => f (u, m)) q‖ ^ 2 :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ rStar)).symm
      have hcomp :
          ∑ q ∈ Finset.univ.erase rStar, ‖dft_b20 (fun m => f (u, m)) q‖ ^ 2 =
            (M : ℝ) * ∑ m : ZMod M, ‖f (u, m)‖ ^ 2 - ‖dft_b20 (fun m => f (u, m)) rStar‖ ^ 2 := by
        linarith [dft_parseval_b20 (fun m => f (u, m)), hsplit]
      have hsplit2 :
          ∑ q : ZMod M, ‖dft_b20 (fun m => f (u, m)) q‖ ^ 2 *
              baseDyadicSinSqSum (2 ^ L) r M
                ((((2 ^ L : ℕ) : ZMod M) * ((p : ZMod M)⁻¹ * (c : ZMod M) * (q - rStar))).val) =
            ‖dft_b20 (fun m => f (u, m)) rStar‖ ^ 2 *
              baseDyadicSinSqSum (2 ^ L) r M
                ((((2 ^ L : ℕ) : ZMod M) * ((p : ZMod M)⁻¹ * (c : ZMod M) * (rStar - rStar))).val) +
            ∑ q ∈ Finset.univ.erase rStar, ‖dft_b20 (fun m => f (u, m)) q‖ ^ 2 *
              baseDyadicSinSqSum (2 ^ L) r M
                ((((2 ^ L : ℕ) : ZMod M) * ((p : ZMod M)⁻¹ * (c : ZMod M) * (q - rStar))).val) :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ rStar)).symm
      have hz0 : baseDyadicSinSqSum (2 ^ L) r M
          ((((2 ^ L : ℕ) : ZMod M) * ((p : ZMod M)⁻¹ * (c : ZMod M) * (rStar - rStar))).val) = 0 := by
        simp [baseDyadicSinSqSum]
      rw [hsplit2, hz0, mul_zero, zero_add]
      have herase :
          (Real.sin (Real.pi / ((2 * 2 ^ L : ℕ) : ℝ))) ^ 2 *
              ∑ q ∈ Finset.univ.erase rStar, ‖dft_b20 (fun m => f (u, m)) q‖ ^ 2 ≤
            ∑ q ∈ Finset.univ.erase rStar, ‖dft_b20 (fun m => f (u, m)) q‖ ^ 2 *
              baseDyadicSinSqSum (2 ^ L) r M
                ((((2 ^ L : ℕ) : ZMod M) * ((p : ZMod M)⁻¹ * (c : ZMod M) * (q - rStar))).val) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun q hq => ?_
        have hqne : q ≠ rStar := (Finset.mem_erase.1 hq).1
        have hu_all : IsUnit (((2 ^ L : ℕ) : ZMod M) * ((p : ZMod M)⁻¹ * (c : ZMod M))) := by
          have h2L : IsUnit (((2 ^ L : ℕ) : ZMod M)) :=
            isUnit_natCast_of_coprime_b20 (hcop2.pow_left L)
          exact h2L.mul (hpinv.mul huc)
        have hδne : ((2 ^ L : ℕ) : ZMod M) * ((p : ZMod M)⁻¹ * (c : ZMod M) * (q - rStar)) ≠ 0 := by
          intro h0
          have hsub0 : q - rStar = 0 := by
            have h1 : ((hu_all.unit⁻¹ : (ZMod M)ˣ) : ZMod M) *
                (((2 ^ L : ℕ) : ZMod M) * ((p : ZMod M)⁻¹ * (c : ZMod M)) * (q - rStar)) = 0 := by
              have hre : ((2 ^ L : ℕ) : ZMod M) * ((p : ZMod M)⁻¹ * (c : ZMod M)) * (q - rStar) = 0 := by
                linear_combination h0
              rw [hre, mul_zero]
            rw [← mul_assoc] at h1
            have hinv : ((hu_all.unit⁻¹ : (ZMod M)ˣ) : ZMod M) *
                (((2 ^ L : ℕ) : ZMod M) * ((p : ZMod M)⁻¹ * (c : ZMod M))) = 1 := by simp
            rwa [hinv, one_mul] at h1
          exact hqne (sub_eq_zero.1 hsub0)
        have hv1 : 1 ≤ (((2 ^ L : ℕ) : ZMod M) * ((p : ZMod M)⁻¹ * (c : ZMod M) * (q - rStar))).val :=
          Nat.pos_of_ne_zero fun hz => hδne (by
            rw [← ZMod.natCast_zmod_val (((2 ^ L : ℕ) : ZMod M) *
              ((p : ZMod M)⁻¹ * (c : ZMod M) * (q - rStar))), hz]; simp)
        have hvM := ZMod.val_lt (((2 ^ L : ℕ) : ZMod M) * ((p : ZMod M)⁻¹ * (c : ZMod M) * (q - rStar)))
        have hbd := base_dyadic_sin_sq_lower_bound_b20 hB4 hM hModd hcopB1 hrM hv1 hvM
        calc
          _ = ‖dft_b20 (fun m => f (u, m)) q‖ ^ 2 * (Real.sin (Real.pi / ((2 * 2 ^ L : ℕ) : ℝ))) ^ 2 :=
            mul_comm _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left hbd (sq_nonneg _)
      rw [hcomp] at herase
      linarith
    have hM2pos : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
    have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
    have hmul_M2 :
        (M : ℝ) ^ 2 * (4 * (Real.sin (Real.pi / ((2 * 2 ^ L : ℕ) : ℝ))) ^ 2 *
            ((1 / (M : ℝ)) * ∑ m : ZMod M, ‖f (u, m)‖ ^ 2 -
              ‖dft_b20 (fun m => f (u, m)) rStar‖ ^ 2 / ((M : ℝ) ^ 2))) ≤
          (M : ℝ) ^ 2 * ((1 / (M : ℝ)) * ∑ a : Fin r, ∑ b : Fin r, if a < b then
            ∑ n : ZMod M,
              ‖pathPhase j0 φ (pathDyadic_b20 L r a u) *
                  f (pathEnd p L M c (j0, n) (pathDyadic_b20 L r a u)) -
                pathPhase j0 φ (pathDyadic_b20 L r b u) *
                  f (pathEnd p L M c (j0, n) (pathDyadic_b20 L r b u))‖ ^ 2
          else 0) := by
      have h1 : (M : ℝ) ^ 2 * (4 * (Real.sin (Real.pi / ((2 * 2 ^ L : ℕ) : ℝ))) ^ 2 *
          ((1 / (M : ℝ)) * ∑ m : ZMod M, ‖f (u, m)‖ ^ 2 -
            ‖dft_b20 (fun m => f (u, m)) rStar‖ ^ 2 / ((M : ℝ) ^ 2))) =
          4 * (Real.sin (Real.pi / ((2 * 2 ^ L : ℕ) : ℝ))) ^ 2 *
            ((M : ℝ) * ∑ m : ZMod M, ‖f (u, m)‖ ^ 2 - ‖dft_b20 (fun m => f (u, m)) rStar‖ ^ 2) := by
        field_simp [hMne]
      have h2 : (M : ℝ) ^ 2 * ((1 / (M : ℝ)) * ∑ a : Fin r, ∑ b : Fin r, if a < b then
          ∑ n : ZMod M,
            ‖pathPhase j0 φ (pathDyadic_b20 L r a u) *
                f (pathEnd p L M c (j0, n) (pathDyadic_b20 L r a u)) -
              pathPhase j0 φ (pathDyadic_b20 L r b u) *
                f (pathEnd p L M c (j0, n) (pathDyadic_b20 L r b u))‖ ^ 2
        else 0) =
          (M : ℝ) * ∑ a : Fin r, ∑ b : Fin r, if a < b then
            ∑ n : ZMod M,
              ‖pathPhase j0 φ (pathDyadic_b20 L r a u) *
                  f (pathEnd p L M c (j0, n) (pathDyadic_b20 L r a u)) -
                pathPhase j0 φ (pathDyadic_b20 L r b u) *
                  f (pathEnd p L M c (j0, n) (pathDyadic_b20 L r b u))‖ ^ 2
          else 0 := by field_simp [hMne]
      rw [h1, h2]; exact hlb_M2
    exact le_of_mul_le_mul_left hmul_M2 hM2pos
  -- Sum hfiber_parseval over u : Fin L with weights piFiber p L u!
  have hsum_u :
      4 * (Real.sin (Real.pi / ((2 * 2 ^ L : ℕ) : ℝ))) ^ 2 *
          (l2PiSqNorm p L M f -
            ∑ u : Fin L, piFiber p L u *
              (‖dft_b20 (fun n => f (u, n)) rStar‖ ^ 2 / ((M : ℝ) ^ 2))) ≤
        ∑ u : Fin L, piFiber p L u * ((1 / (M : ℝ)) *
          ∑ a : Fin r, ∑ b : Fin r, if a < b then
            ∑ n : ZMod M,
              ‖pathPhase j0 φ (pathDyadic_b20 L r a u) *
                  f (pathEnd p L M c (j0, n) (pathDyadic_b20 L r a u)) -
                pathPhase j0 φ (pathDyadic_b20 L r b u) *
                  f (pathEnd p L M c (j0, n) (pathDyadic_b20 L r b u))‖ ^ 2
          else 0) := by
    have hl2 :
        l2PiSqNorm p L M f = ∑ u : Fin L, piFiber p L u * ((1 / (M : ℝ)) * ∑ m : ZMod M, ‖f (u, m)‖ ^ 2) := by
      unfold l2PiSqNorm piState; rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => by dsimp only; rw [← Finset.mul_sum]; ring
    rw [hl2, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    have hmul := mul_le_mul_of_nonneg_left (hfiber_parseval u)
      (le_of_lt (piFiber_pos_b20 hp (by omega) u))
    linarith
  have hc_nn : 0 ≤ (1 - W_A) * ((1 / ((p : ℝ) + 1)) * (geomWeight p (L * r) / (r : ℝ))) :=
    mul_nonneg (le_of_lt h1_WA_pos) (mul_nonneg (by positivity)
      (div_nonneg (le_of_lt (geomWeight_pos_b20 hp (L * r))) (le_of_lt hr_pos)))
  have hmul := mul_le_mul_of_nonneg_left hsum_u hc_nn
  have hrew :
      ((1 - W_A) * ((1 / ((p : ℝ) + 1)) * (geomWeight p (L * r) / (r : ℝ)))) *
          (4 * (Real.sin (Real.pi / ((2 * 2 ^ L : ℕ) : ℝ))) ^ 2 *
            (l2PiSqNorm p L M f -
              ∑ u : Fin L, piFiber p L u *
                (‖dft_b20 (fun n => f (u, n)) rStar‖ ^ 2 / ((M : ℝ) ^ 2)))) =
        ((4 / ((p : ℝ) + 1)) * (1 - W_A) * (geomWeight p (L * r) / (r : ℝ)) *
            (Real.sin (Real.pi / ((2 * 2 ^ L : ℕ) : ℝ))) ^ 2) *
          (l2PiSqNorm p L M f -
            ∑ u : Fin L, piFiber p L u *
              (‖dft_b20 (fun n => f (u, n)) rStar‖ ^ 2 / ((M : ℝ) ^ 2))) := by ring
  linarith [hkeep0, hmul, hrew]

/-! ## §1. Exact Geometric Stationary Law & `k`-Step Trajectory-Space Markov-Variance (`[KG3A]`) -/

/--
**§1 (`[KG3A]`): Exact Closed-Form Geometric Stationary Law, Universal `(k, L)`-Independent
Odd-Transition Ratio, `L²(π)` Contraction, & General `k`-Step Trajectory-Space Markov-Variance.**

For ALL `p ≥ 2`, `L ≥ 2`, odd `M ≥ 3` (`gcd(M, 2 p) = 1`), and arbitrary `c : ℤ`:
1. `geomNormZ p L = (p + 1)(1 - (p / (p + 1))^L) > 0` and `∑ j, piFiber p L j = 1`, `∑ x, piState p L M x = 1`.
2. Row stochasticity `∀ j, ∑ b, stepProb p L j b = 1` AND universal `(k, L)`-independent ratio
   `(piFiber p L 0 / piFiber p L k) * stepProb p L 0 (some k) = 1 / (p + 1)`.
3. Exact stationarity `π Q(1) = π` and `L²(π)` contraction `‖Q(φ) f‖_π ≤ ‖f‖_π` for ALL `‖φ‖ = 1`.
4. Exact `k`-step trajectory-space Markov-variance identity for ALL `k ≥ 0` and ALL unit `φ : Fin k → ℂ`.
-/
theorem universal_all_prime_geometric_stationary_law_and_k_step_markov_variance_identity
    {p L M : ℕ} [NeZero L] [NeZero M] (hp : 2 ≤ p) (hL : 2 ≤ L)
    (hcop : Nat.Coprime M (2 * p)) (c : ℤ) :
    -- (1) Closed-form geometric normalization and probability sums
    (geomNormZ p L = ((p : ℝ) + 1) * (1 - geomWeight p L) ∧
      0 < geomNormZ p L ∧
      ∑ j : Fin L, piFiber p L j = 1 ∧
      ∑ x : Fin L × ZMod M, piState p L M x = 1) ∧
    -- (2) Row stochasticity and universal (k, L)-independent stationary odd-transition ratio
    ((∀ j : Fin L, ∑ b : Option (Fin L), stepProb p L j b = 1) ∧
      (∀ k : Fin L,
        (piFiber p L ⟨0, by omega⟩ / piFiber p L k) *
            stepProb p L ⟨0, by omega⟩ (some k) =
          1 / ((p : ℝ) + 1))) ∧
    -- (3) Exact stationarity π Q(1) = π and L²(π) contraction for all unit φ
    ((∀ g : Fin L × ZMod M → ℝ,
        ∑ x : Fin L × ZMod M, piState p L M x *
            ∑ b : Option (Fin L), stepProb p L x.1 b * g (stepNext p L M c x b) =
          ∑ x : Fin L × ZMod M, piState p L M x * g x) ∧
      (∀ (φ : ℂ), ‖φ‖ = 1 → ∀ (f : Fin L × ZMod M → ℂ),
        l2PiNorm p L M (markovOp p L M c φ f) ≤ l2PiNorm p L M f)) ∧
    -- (4) Exact k-step trajectory-space Markov-variance identity
    (∀ {k : ℕ} (φ : Fin k → ℂ), (∀ t, ‖φ t‖ = 1) → ∀ (f : Fin L × ZMod M → ℂ),
      l2PiSqNorm p L M f - l2PiSqNorm p L M (kStepMarkovOp p L M c φ f) =
        (1 / 2 : ℝ) * ∑ x : Fin L × ZMod M, piState p L M x *
          ∑ γ₁ : Fin k → Option (Fin L), ∑ γ₂ : Fin k → Option (Fin L),
            pathProb p L x.1 γ₁ * pathProb p L x.1 γ₂ *
              ‖pathPhase x.1 φ γ₁ * f (pathEnd p L M c x γ₁) -
                pathPhase x.1 φ γ₂ * f (pathEnd p L M c x γ₂)‖ ^ 2) := by
  refine ⟨⟨geomNormZ_eq_b20 p L, geomNormZ_pos_b20 (by omega) (by omega),
      sum_piFiber_eq_one_b20 (by omega) (by omega),
      sum_piState_eq_one_b20 (by omega) (by omega)⟩,
    ⟨sum_stepProb_eq_one_b20 p L, ?_⟩,
    ⟨state_stationarity_real_b20 hL hcop c, ?_⟩,
    fun φ hφ f => kStep_markov_variance_identity_b20 hL hcop c hφ f⟩
  · intro k
    unfold piFiber stepProb
    simp only [↓reduceIte]
    have hZne : geomNormZ p L ≠ 0 := ne_of_gt (geomNormZ_pos_b20 (by omega) (by omega))
    have hwk_ne : geomWeight p k.val ≠ 0 := ne_of_gt (geomWeight_pos_b20 (by omega) k.val)
    have hw0 : geomWeight p 0 = 1 := by simp [geomWeight]
    rw [hw0]
    field_simp [hZne, hwk_ne]
  · intro φ hφ f
    unfold l2PiNorm
    exact Real.sqrt_le_sqrt (markovOp_contraction_b20 (by omega) hL hcop c hφ f)

/-! ## §2. Universal `L`-Independent `k = 4` `1D` Poincaré & `3`-Line Schur Fiber Bound (`[KG3B]` + `[KH3A]`) -/

/--
**§2 (`[KG3B]` Part 1 + `[KH3A]`): Universal `L`-Independent `k = 4` `1D_n` Poincaré, `3`-Line
Schur-Test `L`-Step Fiber Contraction (No `√`), & Complete Zero-Loss `3D_{ξ = 0, η ≠ 0}` Bound.**

Works for ALL `p ≥ 2`, `L ≥ 2`, odd `M ≥ 3` (`gcd(M, 2 p) = 1`), coprime `c : ℤ`, and `L' ≥ 1`
— **EVEN when `M ∣ (2^L - 1)` AND EVEN at Mechanism A locked `q ∣ (p - 1)`!**
-/
theorem universal_all_prime_k_four_1d_poincare_and_schur_fiber_3d_eta_contraction
    {p L M L' : ℕ} [NeZero L] [NeZero M] [NeZero L']
    (hp : 2 ≤ p) (hL : 2 ≤ L) (hM : 3 ≤ M) (hcop : Nat.Coprime M (2 * p))
    {c : ℤ} (hcopc : Nat.Coprime c.natAbs M) :
    -- (1) Universal L-independent k = 4 1D_n (V_⊥) contraction (EVEN at M ∣ (2^L - 1) & q ∣ (p - 1)!)
    (Real.sqrt (1 - (2 * (p : ℝ) * (1 - 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3) / ((p : ℝ) + 1) ^ 4) *
        (Real.sin (Real.pi / (M : ℝ))) ^ 2) < 1 ∧
      ∀ (f : Fin L × ZMod M → ℂ), IsFiberZeroMean f →
        l2PiNorm p L M (kStepMarkovOp p L M c (fun _ : Fin 4 => (1 : ℂ)) f) ≤
          Real.sqrt (1 - (2 * (p : ℝ) * (1 - 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3) / ((p : ℝ) + 1) ^ 4) *
            (Real.sin (Real.pi / (M : ℝ))) ^ 2) * l2PiNorm p L M f) ∧
    -- (2) 3-line Schur-test L-step fiber contraction (NO √!) & zero-loss V_0 ⊥ V_⊥ 3D_{ξ=0, η≠0} at k = 4L
    (2 ≤ L' →
      (1 - (2 / ((p : ℝ) + 1)) * geomWeight p L * (Real.sin (Real.pi / (L' : ℝ))) ^ 2) < 1 ∧
      (∀ (η : ZMod L'), η ≠ 0 → ∀ (g : Fin L → ℂ),
        fiberL2PiNorm p L
            (kStepFiberOp p L (Complex.exp (2 * Real.pi * Complex.I * ((η.val : ℂ) / (L' : ℂ)))) L g) ≤
          (1 - (2 / ((p : ℝ) + 1)) * geomWeight p L * (Real.sin (Real.pi / (L' : ℝ))) ^ 2) *
            fiberL2PiNorm p L g) ∧
      max ((1 - (2 / ((p : ℝ) + 1)) * geomWeight p L * (Real.sin (Real.pi / (L' : ℝ))) ^ 2) ^ 4)
          ((Real.sqrt (1 - (2 * (p : ℝ) * (1 - 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3) / ((p : ℝ) + 1) ^ 4) *
            (Real.sin (Real.pi / (M : ℝ))) ^ 2)) ^ L) < 1 ∧
      (∀ (η : ZMod L'), η ≠ 0 → ∀ (f : Fin L × ZMod M → ℂ),
        l2PiNorm p L M (kStepMarkovOp p L M c (fun t : Fin (4 * L) => threeDimPhase M L' 0 η t) f) ≤
          max ((1 - (2 / ((p : ℝ) + 1)) * geomWeight p L * (Real.sin (Real.pi / (L' : ℝ))) ^ 2) ^ 4)
            ((Real.sqrt (1 - (2 * (p : ℝ) * (1 - 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3) / ((p : ℝ) + 1) ^ 4) *
              (Real.sin (Real.pi / (M : ℝ))) ^ 2)) ^ L) * l2PiNorm p L M f)) := by
  have hp_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (NeZero.pos M)
  have hsinM_pos : 0 < Real.sin (Real.pi / (M : ℝ)) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    have hM1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
    rw [div_lt_iff₀ hMpos]; nlinarith [Real.pi_pos]
  set c4 : ℝ := 2 * (p : ℝ) * (1 - 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3) / ((p : ℝ) + 1) ^ 4
  have h1sub_pos : 0 < 1 - 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3 := by
    have : 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3 < 1 := by
      rw [div_lt_one (by positivity)]
      have hsq : 1 ≤ ((p : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
      have hcub : ((p : ℝ) + 1) ^ 3 = ((p : ℝ) + 1) * ((p : ℝ) + 1) ^ 2 := by ring
      nlinarith
    linarith
  have hc4_pos : 0 < c4 := by dsimp only [c4]; positivity
  have hc4_lt1 : c4 < 1 := by
    dsimp only [c4]
    have h1 : 1 - 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3 < 1 := by
      have : 0 < 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3 := by positivity
      linarith
    have h2 : 2 * (p : ℝ) * (1 - 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3) < 2 * (p : ℝ) := by nlinarith
    have h3 : 2 * (p : ℝ) < ((p : ℝ) + 1) ^ 4 := by
      have hcb : 2 ≤ ((p : ℝ) + 1) ^ 3 := by
        have h1' : 1 ≤ ((p : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
        have h2' : ((p : ℝ) + 1) ^ 3 = ((p : ℝ) + 1) * ((p : ℝ) + 1) ^ 2 := by ring
        nlinarith
      have h4' : ((p : ℝ) + 1) ^ 4 = ((p : ℝ) + 1) * ((p : ℝ) + 1) ^ 3 := by ring
      nlinarith
    rw [div_lt_one (by positivity)]; linarith
  have hrad_pos : 0 < 1 - c4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2 := by
    have hle1 : (Real.sin (Real.pi / (M : ℝ))) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have hnn : 0 ≤ (Real.sin (Real.pi / (M : ℝ))) ^ 2 := sq_nonneg _
    nlinarith
  have hrad_lt1 : 1 - c4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2 < 1 := by
    have : 0 < c4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2 := by positivity
    linarith
  have hsqrt4_lt1 : Real.sqrt (1 - c4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2) < 1 := by
    calc
      Real.sqrt (1 - c4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2) < Real.sqrt 1 :=
        Real.sqrt_lt_sqrt (le_of_lt hrad_pos) hrad_lt1
      _ = 1 := Real.sqrt_one
  refine ⟨⟨hsqrt4_lt1, ?_⟩, ?_⟩
  · intro f hf
    exact l2PiNorm_le_sqrt_of_sq_b20 (le_of_lt hrad_pos)
      (k_four_1d_const_phase_contraction_b20 (by omega) hL hM hcop hcopc norm_one hf)
  · intro hL'
    have hL'pos : (0 : ℝ) < (L' : ℝ) := Nat.cast_pos.2 (NeZero.pos L')
    have hsinL_pos : 0 < Real.sin (Real.pi / (L' : ℝ)) := by
      apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
      have hL1 : (1 : ℝ) < (L' : ℝ) := by exact_mod_cast (by omega : 1 < L')
      rw [div_lt_iff₀ hL'pos]; nlinarith [Real.pi_pos]
    set ρF : ℝ := 1 - (2 / ((p : ℝ) + 1)) * geomWeight p L * (Real.sin (Real.pi / (L' : ℝ))) ^ 2
    have hρF_pos : 0 < ρF := by
      have hgw_lt : geomWeight p L < 1 := geomWeight_lt_one_b20 (by omega) (by omega)
      have hgw_nn : 0 ≤ geomWeight p L := le_of_lt (geomWeight_pos_b20 (by omega) L)
      have h2p_lt : 2 / ((p : ℝ) + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
      have hsin_le1 : (Real.sin (Real.pi / (L' : ℝ))) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      have hprod : (2 / ((p : ℝ) + 1)) * geomWeight p L < 1 := by nlinarith
      have hprod_nn : 0 ≤ (2 / ((p : ℝ) + 1)) * geomWeight p L := by positivity
      dsimp only [ρF]; nlinarith
    have hρF_lt1 : ρF < 1 := by
      have hpos : 0 < (2 / ((p : ℝ) + 1)) * geomWeight p L * (Real.sin (Real.pi / (L' : ℝ))) ^ 2 :=
        mul_pos (mul_pos (by positivity) (geomWeight_pos_b20 (by omega) L)) (by positivity)
      dsimp only [ρF]; linarith
    have hmax_lt1 :
        max (ρF ^ 4) ((Real.sqrt (1 - c4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2)) ^ L) < 1 := by
      refine max_lt ?_ ?_
      · simpa using pow_lt_pow_left₀ hρF_lt1 (le_of_lt hρF_pos) (by norm_num : 4 ≠ 0)
      · simpa using pow_lt_pow_left₀ hsqrt4_lt1 (Real.sqrt_nonneg _) (by omega : L ≠ 0)
    refine ⟨hρF_lt1, ?_, hmax_lt1, ?_⟩
    · intro η hη g
      have hsq := fiber_schur_L_step_contraction_b20 (p := p) (L := L) (L' := L')
        (by omega) hL hL' hη g
      unfold fiberL2PiNorm
      calc
        Real.sqrt (fiberL2PiSqNorm p L _) ≤ Real.sqrt (ρF ^ 2 * fiberL2PiSqNorm p L g) :=
          Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (ρF ^ 2) * Real.sqrt (fiberL2PiSqNorm p L g) := Real.sqrt_mul (sq_nonneg _) _
        _ = ρF * Real.sqrt (fiberL2PiSqNorm p L g) := by rw [Real.sqrt_sq (le_of_lt hρF_pos)]
    · intro η hη f
      set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((η.val : ℂ) / (L' : ℂ)))
      have hω_norm : ‖ω‖ = 1 := by
        simpa [threeDimPhase, ω] using norm_threeDimPhase_b20 (0 : ZMod M) η 0
      have hph_const : (fun t : Fin (4 * L) => threeDimPhase M L' 0 η t) = fun _ => ω := by
        funext t; simp [threeDimPhase, ω]
      rw [hph_const]
      -- Iterate 4-step V_⊥ contraction L times!
      have hV_iter : ∀ (m : ℕ) (h : Fin L × ZMod M → ℂ), IsFiberZeroMean h →
          l2PiSqNorm p L M (kStepMarkovOp p L M c (fun _ : Fin (4 * m) => ω) h) ≤
            ((Real.sqrt (1 - c4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2)) ^ m) ^ 2 *
              l2PiSqNorm p L M h := by
        intro m
        induction m with
        | zero => intro h _; simp [kStepMarkovOp]
        | succ m ih =>
            intro h hh
            have heq : 4 * (m + 1) = 4 * m + 4 := by ring
            have hcast : ∀ (n1 n2 : ℕ) (hn : n1 = n2),
                kStepMarkovOp p L M c (fun _ : Fin n1 => ω) h =
                  kStepMarkovOp p L M c (fun _ : Fin n2 => ω) h := by
              intro n1 n2 hn; subst hn; rfl
            rw [hcast (4 * (m + 1)) (4 * m + 4) heq, kStepMarkovOp_const_add_b20]
            have hzm := kStepMarkovOp_fiberZeroMean_b20 hcop c (fun _ : Fin (4 * m) => ω) hh
            have h1 := k_four_1d_const_phase_contraction_b20 (by omega) hL hM hcop hcopc hω_norm hzm
            have h2 := ih h hh
            have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hrad_pos)
            have hpow : (1 - c4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2) *
                ((Real.sqrt (1 - c4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2)) ^ m) ^ 2 =
                ((Real.sqrt (1 - c4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2)) ^ (m + 1)) ^ 2 := by
              conv_rhs => arg 1; rw [pow_succ]
              rw [mul_pow, Real.sq_sqrt (le_of_lt hrad_pos)]
              ring
            have hle := le_trans h1 h3
            rwa [← mul_assoc, hpow] at hle
      have h0_4L : ∀ g : Fin L → ℂ,
          fiberL2PiSqNorm p L (kStepFiberOp p L ω (4 * L) g) ≤
            (ρF ^ 4) ^ 2 * fiberL2PiSqNorm p L g := by
        intro g
        rw [show 4 * L = L * 4 by ring]
        exact kStepFiberOp_mul_L_contraction_b20 (p := p) (L := L) (L' := L')
          (by omega) hL hL' hη 4 g
      have hsq := orth_V0_Vperp_max_bound_b20 (by omega) hcop c ω (k := 4 * L)
        (sq_nonneg _) (sq_nonneg _) h0_4L (hV_iter L) f
      set a := ρF ^ 4
      set b := (Real.sqrt (1 - c4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2)) ^ L
      have ha_nn : 0 ≤ a := pow_nonneg (le_of_lt hρF_pos) 4
      have hb_nn : 0 ≤ b := pow_nonneg (Real.sqrt_nonneg _) L
      have hmax_sq : max (a ^ 2) (b ^ 2) = (max a b) ^ 2 := by
        rcases le_total a b with hle | hle
        · rw [max_eq_right hle, max_eq_right (by nlinarith)]
        · rw [max_eq_left hle, max_eq_left (by nlinarith)]
      rw [hmax_sq] at hsq
      exact l2PiNorm_le_of_sq_b20 (le_trans ha_nn (le_max_left _ _)) hsq

/-! ## §3. Sharper `k = 4` `2D/3D_{ξ ≠ 0}` Markov-Variance & Exact Mechanism A Converse (`[KH3B]`++) -/

/--
**§3 (`[KH3B]`++): Sharper `L`-Independent `k = 4` `2D_{z ≠ 0}` & `3D_{ξ ≠ 0}` Markov-Variance
Contraction (EVEN at `M ∣ (2^L - 1)`) & Exact Mechanism A Locked Converse.**

1. For ALL `p ≥ 3`, `L ≥ 2`, odd `M ≥ 3` (`gcd(M, 2 p (p - 1)) = 1`), coprime `c : ℤ`, `L' ≥ 1`,
   `ξ ≠ 0`, and ALL `η : ZMod L'`, proves BOTH our `1.36×`–`O(p)` sharper bound AND `[KH3B]`'s
   `2(p - 1) / ((2 p + 1)(p + 1)⁴)` bound:
   `‖Q(φ₃) Q(φ₂) Q(φ₁) Q(φ₀) f‖_π ≤ √(1 - (2 p (1 - 2 p / (p + 1)³) / (7 (p + 1)⁴)) sin²(π / M)) ‖f‖_π`
   `≤ √(1 - (2 (p - 1) / ((2 p + 1)(p + 1)⁴)) sin²(π / M)) ‖f‖_π < ‖f‖_π`.
2. **Exact Mechanism A Locked Converse (`q ∣ gcd(M, p - 1), q ≥ 2`)**:
   Whenever `q ∣ M`, `q ∣ (p - 1)`, `q ≥ 2`, there exists an explicit nonzero unit-norm mode `f`
   with `ξ ≠ 0` such that `‖Q(φ_{k-1}) ⋯ Q(φ₀) f‖_π = ‖f‖_π` for ALL `k ≥ 0`!
-/
theorem universal_all_prime_k_four_2d_3d_xi_markov_variance_and_lock_a_converse
    {p L M L' : ℕ} [NeZero L] [NeZero M] [NeZero L']
    (hp : 3 ≤ p) (hL : 2 ≤ L) (hM : 3 ≤ M) (hcop2p : Nat.Coprime M (2 * p))
    {c : ℤ} (hcopc : Nat.Coprime c.natAbs M) :
    -- (1) Unlocked gcd(M, 2p(p-1)) = 1: L-independent k = 4 sharper bound + [KH3B] bound
    (Nat.Coprime M (2 * p * (p - 1)) →
      Real.sqrt (1 - (2 * (p : ℝ) * (1 - 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3) /
          (7 * ((p : ℝ) + 1) ^ 4)) * (Real.sin (Real.pi / (M : ℝ))) ^ 2) ≤
        Real.sqrt (1 - (2 * ((p : ℝ) - 1) / ((2 * (p : ℝ) + 1) * ((p : ℝ) + 1) ^ 4)) *
          (Real.sin (Real.pi / (M : ℝ))) ^ 2) ∧
      Real.sqrt (1 - (2 * ((p : ℝ) - 1) / ((2 * (p : ℝ) + 1) * ((p : ℝ) + 1) ^ 4)) *
          (Real.sin (Real.pi / (M : ℝ))) ^ 2) < 1 ∧
      ∀ (ξ : ZMod M), ξ ≠ 0 → ∀ (η : ZMod L') (f : Fin L × ZMod M → ℂ),
        l2PiNorm p L M (kStepMarkovOp p L M c (fun t : Fin 4 => threeDimPhase M L' ξ η t) f) ≤
          Real.sqrt (1 - (2 * (p : ℝ) * (1 - 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3) /
            (7 * ((p : ℝ) + 1) ^ 4)) * (Real.sin (Real.pi / (M : ℝ))) ^ 2) *
            l2PiNorm p L M f) ∧
    -- (2) Mechanism A locked converse: q ∣ gcd(M, p - 1), q ≥ 2 ⇒ EXACT norm-1 lock ∀ k ≥ 0!
    (∀ q : ℕ, 2 ≤ q → q ∣ M → q ∣ (p - 1) →
      ∃ (ξ : ZMod M) (f : Fin L × ZMod M → ℂ),
        ξ ≠ 0 ∧ l2PiNorm p L M f = 1 ∧
        ∀ k : ℕ,
          l2PiNorm p L M (kStepMarkovOp p L M c
            (fun t : Fin k => threeDimPhase M L' ξ 0 t) f) = l2PiNorm p L M f) := by
  have hp_r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (NeZero.pos M)
  have hsinM_pos : 0 < Real.sin (Real.pi / (M : ℝ)) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    have hM1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
    rw [div_lt_iff₀ hMpos]; nlinarith [Real.pi_pos]
  set c_ours : ℝ := 2 * (p : ℝ) * (1 - 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3) / (7 * ((p : ℝ) + 1) ^ 4)
  set c_kh3 : ℝ := 2 * ((p : ℝ) - 1) / ((2 * (p : ℝ) + 1) * ((p : ℝ) + 1) ^ 4)
  have hkh3_le_ours : c_kh3 ≤ c_ours := by
    dsimp only [c_kh3, c_ours]
    have hden1 : 0 < (2 * (p : ℝ) + 1) * ((p : ℝ) + 1) ^ 4 := by positivity
    have hden2 : 0 < 7 * ((p : ℝ) + 1) ^ 4 := by positivity
    have hsub : 1 - 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3 ≥ 29 / 32 := by
      have h1 : 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3 ≤ 3 / 32 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 32)]
        have h3 : (p : ℝ) - 3 ≥ 0 := by linarith
        nlinarith [sq_nonneg ((p : ℝ) - 3), sq_nonneg (p : ℝ)]
      linarith
    rw [div_le_div_iff₀ hden1 hden2]
    have hpoly : 2 * ((p : ℝ) - 1) * 7 ≤ 2 * (p : ℝ) * (29 / 32 : ℝ) * (2 * (p : ℝ) + 1) := by
      nlinarith
    have hmono : 2 * (p : ℝ) * (29 / 32 : ℝ) * (2 * (p : ℝ) + 1) ≤
        2 * (p : ℝ) * (1 - 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3) * (2 * (p : ℝ) + 1) := by
      have hfac : 0 ≤ 2 * (p : ℝ) * (2 * (p : ℝ) + 1) := by positivity
      have := mul_le_mul_of_nonneg_left hsub hfac
      linarith
    have hpow4 : 0 < ((p : ℝ) + 1) ^ 4 := by positivity
    have htot : 2 * ((p : ℝ) - 1) * 7 ≤
        2 * (p : ℝ) * (1 - 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3) * (2 * (p : ℝ) + 1) := le_trans hpoly hmono
    have hmul := mul_le_mul_of_nonneg_right htot (le_of_lt hpow4)
    linarith
  have hours_lt1 : c_ours < 1 := by
    dsimp only [c_ours]
    have h1 : 1 - 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3 < 1 := by
      have : 0 < 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3 := by positivity
      linarith
    have h2 : 2 * (p : ℝ) * (1 - 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3) < 2 * (p : ℝ) := by nlinarith
    have h3 : 2 * (p : ℝ) < 7 * ((p : ℝ) + 1) ^ 4 := by
      have hcb : 1 ≤ ((p : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
      have h4' : ((p : ℝ) + 1) ^ 4 = ((p : ℝ) + 1) * ((p : ℝ) + 1) ^ 3 := by ring
      nlinarith
    rw [div_lt_one (by positivity)]; linarith
  have hkh3_pos : 0 < c_kh3 := by
    dsimp only [c_kh3]
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity
  have hrad_ours_pos : 0 < 1 - c_ours * (Real.sin (Real.pi / (M : ℝ))) ^ 2 := by
    have hc_nn : 0 ≤ c_ours := le_trans (le_of_lt hkh3_pos) hkh3_le_ours
    have hle1 : (Real.sin (Real.pi / (M : ℝ))) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have hnn : 0 ≤ (Real.sin (Real.pi / (M : ℝ))) ^ 2 := sq_nonneg _
    nlinarith
  refine ⟨?_, ?_⟩
  · intro hcop3
    have hcmp :
        Real.sqrt (1 - c_ours * (Real.sin (Real.pi / (M : ℝ))) ^ 2) ≤
          Real.sqrt (1 - c_kh3 * (Real.sin (Real.pi / (M : ℝ))) ^ 2) := by
      apply Real.sqrt_le_sqrt
      have := mul_le_mul_of_nonneg_right hkh3_le_ours (sq_nonneg (Real.sin (Real.pi / (M : ℝ))))
      linarith
    have hlt1 : Real.sqrt (1 - c_kh3 * (Real.sin (Real.pi / (M : ℝ))) ^ 2) < 1 := by
      have hpos : 0 < c_kh3 * (Real.sin (Real.pi / (M : ℝ))) ^ 2 := by positivity
      have hnn : 0 ≤ 1 - c_kh3 * (Real.sin (Real.pi / (M : ℝ))) ^ 2 := by
        have := mul_le_mul_of_nonneg_right hkh3_le_ours (sq_nonneg (Real.sin (Real.pi / (M : ℝ))))
        linarith
      calc
        Real.sqrt (1 - c_kh3 * (Real.sin (Real.pi / (M : ℝ))) ^ 2) < Real.sqrt 1 :=
          Real.sqrt_lt_sqrt hnn (by linarith)
        _ = 1 := Real.sqrt_one
    refine ⟨hcmp, hlt1, ?_⟩
    intro ξ hξ η f
    have hcop2 : Nat.Coprime 2 M := (Nat.coprime_mul_iff_right.1 hcop2p).1.symm
    have hcopp : Nat.Coprime p M := (Nat.coprime_mul_iff_right.1 hcop2p).2.symm
    have hu2 : IsUnit (2 : ZMod M) := by simpa using isUnit_natCast_of_coprime_b20 (a := 2) hcop2
    have hup : IsUnit (p : ZMod M) := isUnit_natCast_of_coprime_b20 hcopp
    have huc : IsUnit (c : ZMod M) := isUnit_intCast_of_coprime_b20 hcopc
    have hpinv : IsUnit (p : ZMod M)⁻¹ := isUnit_inv_zmod_b20 hup
    set rStar : ZMod M := (p : ZMod M) ^ 2 * (c : ZMod M)⁻¹ * ξ
    have hrStar : rStar ≠ 0 := by
      intro h0
      have hp_mul : (p : ZMod M)⁻¹ * (p : ZMod M) = 1 := ZMod.inv_mul_of_unit _ hup
      have hc_mul : (c : ZMod M) * (c : ZMod M)⁻¹ = 1 := ZMod.mul_inv_of_unit _ huc
      have h1 : ((c : ZMod M) * (p : ZMod M)⁻¹ ^ 2) * rStar = ξ := by
        dsimp only [rStar]
        calc
          _ = ((c : ZMod M) * (c : ZMod M)⁻¹) * ((p : ZMod M)⁻¹ * (p : ZMod M)) ^ 2 * ξ := by ring
          _ = ξ := by rw [hc_mul, hp_mul, one_pow, one_mul, one_mul]
      rw [h0, mul_zero] at h1
      exact hξ h1.symm
    let φ4 : Fin 4 → ℂ := fun t => threeDimPhase M L' ξ η t
    have hφ4 : ∀ t, ‖φ4 t‖ = 1 := fun t => norm_threeDimPhase_b20 ξ η t
    apply l2PiNorm_le_sqrt_of_sq_b20 (le_of_lt hrad_ours_pos)
    by_cases heps :
        l2PiSqNorm p L M f -
            ∑ k : Fin L, piFiber p L k * (‖dft_b20 (fun n => f (k, n)) rStar‖ ^ 2 / ((M : ℝ) ^ 2)) ≤
          (1 / 7 : ℝ) * l2PiSqNorm p L M f
    · -- Case 1 (ε ≤ 1/7): 3-step orthogonality bound ≥ 2 p² / (7 (p+1)^5) ≥ c_ours * sin²(π/M)!
      have hpre := kStepMarkovOp_le_prefix_b20 (by omega) hL hcop2p c (k := 4) (m := 3)
        (by norm_num) φ4 hφ4 f
      have horth := three_step_single_mode_orth_defect_b20 (by omega) hL hcop3 c
        (φ := fun t : Fin 3 => φ4 ⟨t.val, by omega⟩) (fun t => hφ4 _) hrStar f heps
      -- Show c_ours * sin²(π/M) ≤ c_ours * (3/4) ≤ 2 p² / (7 (p+1)^5) for all p ≥ 3!
      have hsin34 := sin_sq_pi_div_M_le_three_fourths_b20 hM
      have hbound_cmp : c_ours * (3 / 4 : ℝ) ≤ 2 * (p : ℝ) ^ 2 / (7 * ((p : ℝ) + 1) ^ 5) := by
        dsimp only [c_ours]
        have h1 : 1 - 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3 ≤ 1 := by
          have : 0 ≤ 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3 := by positivity
          linarith
        have h2 : (2 * (p : ℝ) * (1 - 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3) / (7 * ((p : ℝ) + 1) ^ 4)) * (3 / 4 : ℝ) ≤
            (2 * (p : ℝ) / (7 * ((p : ℝ) + 1) ^ 4)) * (3 / 4 : ℝ) := by
          have hfac : 0 ≤ (2 * (p : ℝ) / (7 * ((p : ℝ) + 1) ^ 4)) * (3 / 4 : ℝ) := by positivity
          have hrew : (2 * (p : ℝ) * (1 - 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3) / (7 * ((p : ℝ) + 1) ^ 4)) * (3 / 4 : ℝ) =
              ((2 * (p : ℝ) / (7 * ((p : ℝ) + 1) ^ 4)) * (3 / 4 : ℝ)) * (1 - 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3) := by
            ring
          rw [hrew]; nlinarith
        have h3 : (2 * (p : ℝ) / (7 * ((p : ℝ) + 1) ^ 4)) * (3 / 4 : ℝ) ≤
            2 * (p : ℝ) ^ 2 / (7 * ((p : ℝ) + 1) ^ 5) := by
          have hrew : (2 * (p : ℝ) / (7 * ((p : ℝ) + 1) ^ 4)) * (3 / 4 : ℝ) =
              3 * (p : ℝ) / (14 * ((p : ℝ) + 1) ^ 4) := by
            have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hp1]; ring
          rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
          have hpow5 : ((p : ℝ) + 1) ^ 5 = ((p : ℝ) + 1) ^ 4 * ((p : ℝ) + 1) := by rw [pow_succ]
          rw [hpow5]
          have hlin : 3 * (p : ℝ) * (7 * ((p : ℝ) + 1)) ≤ 2 * (p : ℝ) ^ 2 * 14 := by nlinarith
          have hfac : 0 < ((p : ℝ) + 1) ^ 4 := by positivity
          have hmul := mul_le_mul_of_nonneg_right hlin (le_of_lt hfac)
          linarith
        linarith
      have hgap_le : c_ours * (Real.sin (Real.pi / (M : ℝ))) ^ 2 ≤
          2 * (p : ℝ) ^ 2 / (7 * ((p : ℝ) + 1) ^ 5) := by
        have hc_nn : 0 ≤ c_ours := le_trans (le_of_lt hkh3_pos) hkh3_le_ours
        have h1 : c_ours * (Real.sin (Real.pi / (M : ℝ))) ^ 2 ≤ c_ours * (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hsin34 hc_nn
        linarith
      have hmul_f := mul_le_mul_of_nonneg_right hgap_le (l2PiSqNorm_nonneg_b20 (p := p) (by omega) f)
      linarith [hpre, horth, hmul_f]
    · -- Case 2 (ε ≥ 1/7): 4-step path4_energy_defect_b20 gives ≥ c_ours * sin²(π/M)!
      push Not at heps
      have hdef := path4_energy_defect_b20 (by omega) hL hcop2p c hφ4 f
      -- Evaluate phase ratio φ4 1 * star (φ4 2) = exp(2π i (-(2 * ξ)).val / M)!
      have hph12 :
          φ4 1 * star (φ4 2) =
            Complex.exp (2 * Real.pi * Complex.I * ((((-(2 : ZMod M) * ξ).val : ℂ))) / (M : ℂ)) := by
        have h1 := threeDimPhase_mul_star_b20 ξ η (a := 1) (b := 2) (by norm_num)
        have hswap : threeDimPhase M L' ξ η 1 * star (threeDimPhase M L' ξ η 2) =
            star (threeDimPhase M L' ξ η 2 * star (threeDimPhase M L' ξ η 1)) := by
          rw [star_mul, star_star, mul_comm]
        dsimp only [φ4]
        change threeDimPhase M L' ξ η 1 * star (threeDimPhase M L' ξ η 2) = _
        rw [hswap, h1, Complex.star_def, ← Complex.exp_conj]
        have hconj :
            (starRingEnd ℂ) (2 * Real.pi * Complex.I *
                ((((2 ^ 2 - 2 ^ 1 : ℕ) : ZMod M) * ξ).val : ℂ) / (M : ℂ)) =
              2 * Real.pi * Complex.I *
                (((-((((2 ^ 2 - 2 ^ 1 : ℕ) : ZMod M) * ξ).val : ℤ)) : ℤ) : ℂ) / (M : ℂ) := by
          simp only [map_div₀, map_mul, map_ofNat, map_natCast, Complex.conj_ofReal,
            Complex.conj_I, Int.cast_neg, Int.cast_natCast]; ring
        rw [hconj]
        have hmod :
            (((-((((2 ^ 2 - 2 ^ 1 : ℕ) : ZMod M) * ξ).val : ℤ)) : ℤ) : ZMod M) =
              ((((-(2 : ZMod M) * ξ).val : ℤ) : ZMod M)) := by
          rw [Int.cast_neg, Int.cast_natCast, Int.cast_natCast,
            ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          norm_num
        simpa using exp_two_pi_I_zmod_eq_b20 _ _ hmod
      -- Bound each fiber k via shift_diff_fourier_b20!
      have hfiber_lb : ∀ k : Fin L,
          4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2 *
              ((1 / (M : ℝ)) * ∑ n : ZMod M, ‖f (k, n)‖ ^ 2 -
                ‖dft_b20 (fun n => f (k, n)) rStar‖ ^ 2 / ((M : ℝ) ^ 2)) ≤
            (1 / (M : ℝ)) * ∑ n : ZMod M,
              ‖f (k, n) - (φ4 1 * star (φ4 2)) *
                f (k, n + 2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M))‖ ^ 2 := by
        intro k
        rw [hph12]
        have hfour := shift_diff_fourier_b20 (-(2 : ZMod M) * ξ)
          (2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M)) (fun n => f (k, n))
        have hsplit :
            ∑ r : ZMod M, ‖dft_b20 (fun n => f (k, n)) r‖ ^ 2 =
              ‖dft_b20 (fun n => f (k, n)) rStar‖ ^ 2 +
              ∑ r ∈ Finset.univ.erase rStar, ‖dft_b20 (fun n => f (k, n)) r‖ ^ 2 :=
          (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ rStar)).symm
        have hcomp :
            ∑ r ∈ Finset.univ.erase rStar, ‖dft_b20 (fun n => f (k, n)) r‖ ^ 2 =
              (M : ℝ) * ∑ n : ZMod M, ‖f (k, n)‖ ^ 2 - ‖dft_b20 (fun n => f (k, n)) rStar‖ ^ 2 := by
          linarith [dft_parseval_b20 (fun n => f (k, n)), hsplit]
        have hsum_ge :
            4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2 *
                ((M : ℝ) * ∑ n : ZMod M, ‖f (k, n)‖ ^ 2 - ‖dft_b20 (fun n => f (k, n)) rStar‖ ^ 2) ≤
              (M : ℝ) * ∑ n : ZMod M,
                ‖f (k, n) - Complex.exp (2 * Real.pi * Complex.I *
                    (((-(2 : ZMod M) * ξ).val : ℂ)) / (M : ℂ)) *
                  f (k, n + 2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M))‖ ^ 2 := by
          rw [hfour, ← hcomp]
          have hsub_le :
              ∑ r ∈ Finset.univ.erase rStar, ‖dft_b20 (fun n => f (k, n)) r‖ ^ 2 *
                  (Real.sin (Real.pi / (M : ℝ))) ^ 2 ≤
                ∑ r : ZMod M, ‖dft_b20 (fun n => f (k, n)) r‖ ^ 2 *
                  (Real.sin (Real.pi *
                    (((-(2 : ZMod M) * ξ + r * (2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M))).val : ℕ) : ℝ) /
                      (M : ℝ))) ^ 2 := by
            have h1 :
                ∑ r ∈ Finset.univ.erase rStar, ‖dft_b20 (fun n => f (k, n)) r‖ ^ 2 *
                    (Real.sin (Real.pi / (M : ℝ))) ^ 2 ≤
                  ∑ r ∈ Finset.univ.erase rStar, ‖dft_b20 (fun n => f (k, n)) r‖ ^ 2 *
                    (Real.sin (Real.pi *
                      (((-(2 : ZMod M) * ξ + r * (2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M))).val : ℕ) : ℝ) /
                        (M : ℝ))) ^ 2 := by
              refine Finset.sum_le_sum fun r hr => ?_
              have hrne : r ≠ rStar := (Finset.mem_erase.1 hr).1
              have hu_s : IsUnit (2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M)) :=
                (hu2.mul (hpinv.pow 2)).mul huc
              have hfac : -(2 : ZMod M) * ξ + r * (2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M)) =
                  (2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M)) * (r - rStar) := by
                dsimp only [rStar]
                have hp_mul : (p : ZMod M)⁻¹ * (p : ZMod M) = 1 := ZMod.inv_mul_of_unit _ hup
                have hc_mul : (c : ZMod M) * (c : ZMod M)⁻¹ = 1 := ZMod.mul_inv_of_unit _ huc
                have ht : (2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M)) * ((p : ZMod M) ^ 2 * (c : ZMod M)⁻¹ * ξ) =
                    2 * ξ := by
                  calc
                    _ = 2 * ((p : ZMod M)⁻¹ * (p : ZMod M)) ^ 2 * ((c : ZMod M) * (c : ZMod M)⁻¹) * ξ := by
                      ring
                    _ = 2 * ξ := by rw [hp_mul, hc_mul, one_pow, mul_one, mul_one]
                linear_combination ht
              have harg_ne : -(2 : ZMod M) * ξ + r * (2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M)) ≠ 0 := by
                rw [hfac]
                intro h0
                have hsub0 : r - rStar = 0 := by
                  have hl : ((hu_s.unit⁻¹ : (ZMod M)ˣ) : ZMod M) *
                      ((2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M)) * (r - rStar)) = 0 := by
                    rw [h0, mul_zero]
                  rw [← mul_assoc] at hl
                  have hi : ((hu_s.unit⁻¹ : (ZMod M)ˣ) : ZMod M) *
                      (2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M)) = 1 := by simp
                  rwa [hi, one_mul] at hl
                exact hrne (sub_eq_zero.1 hsub0)
              have hv1 : 1 ≤ (-(2 : ZMod M) * ξ + r * (2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M))).val :=
                Nat.pos_of_ne_zero fun hz => harg_ne (by
                  rw [← ZMod.natCast_zmod_val (-(2 : ZMod M) * ξ +
                    r * (2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M))), hz]; simp)
              have hvM := ZMod.val_lt (-(2 : ZMod M) * ξ + r * (2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M)))
              exact mul_le_mul_of_nonneg_left
                (sin_sq_ge_sin_sq_pi_div_M_b20 (by omega) hv1 hvM) (sq_nonneg _)
            have h2 := Finset.sum_le_sum_of_subset_of_nonneg
              (f := fun r : ZMod M => ‖dft_b20 (fun n => f (k, n)) r‖ ^ 2 *
                (Real.sin (Real.pi *
                  (((-(2 : ZMod M) * ξ + r * (2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M))).val : ℕ) : ℝ) /
                    (M : ℝ))) ^ 2)
              (Finset.erase_subset rStar Finset.univ) (fun _ _ _ => by positivity)
            exact le_trans h1 h2
          rw [← Finset.sum_mul] at hsub_le
          linarith
        have hM2pos : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
        have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
        have hmul_M2 :
            (M : ℝ) ^ 2 * (4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2 *
                ((1 / (M : ℝ)) * ∑ n : ZMod M, ‖f (k, n)‖ ^ 2 -
                  ‖dft_b20 (fun n => f (k, n)) rStar‖ ^ 2 / ((M : ℝ) ^ 2))) ≤
              (M : ℝ) ^ 2 * ((1 / (M : ℝ)) * ∑ n : ZMod M,
                ‖f (k, n) - Complex.exp (2 * Real.pi * Complex.I *
                    (((-(2 : ZMod M) * ξ).val : ℂ)) / (M : ℂ)) *
                  f (k, n + 2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M))‖ ^ 2) := by
          have h1 : (M : ℝ) ^ 2 * (4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2 *
              ((1 / (M : ℝ)) * ∑ n : ZMod M, ‖f (k, n)‖ ^ 2 -
                ‖dft_b20 (fun n => f (k, n)) rStar‖ ^ 2 / ((M : ℝ) ^ 2))) =
              4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2 *
                ((M : ℝ) * ∑ n : ZMod M, ‖f (k, n)‖ ^ 2 - ‖dft_b20 (fun n => f (k, n)) rStar‖ ^ 2) := by
            field_simp [hMne]
          have h2 : (M : ℝ) ^ 2 * ((1 / (M : ℝ)) * ∑ n : ZMod M,
              ‖f (k, n) - Complex.exp (2 * Real.pi * Complex.I *
                  (((-(2 : ZMod M) * ξ).val : ℂ)) / (M : ℂ)) *
                f (k, n + 2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M))‖ ^ 2) =
              (M : ℝ) * ∑ n : ZMod M,
                ‖f (k, n) - Complex.exp (2 * Real.pi * Complex.I *
                    (((-(2 : ZMod M) * ξ).val : ℂ)) / (M : ℂ)) *
                  f (k, n + 2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M))‖ ^ 2 := by field_simp [hMne]
          rw [h1, h2]; exact hsum_ge
        exact le_of_mul_le_mul_left hmul_M2 hM2pos
      have hsum_k :
          4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2 * ((1 / 7 : ℝ) * l2PiSqNorm p L M f) ≤
            ∑ k : Fin L, piFiber p L k * ((1 / (M : ℝ)) * ∑ n : ZMod M,
              ‖f (k, n) - (φ4 1 * star (φ4 2)) *
                f (k, n + 2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M))‖ ^ 2) := by
        have hl2 :
            l2PiSqNorm p L M f = ∑ k : Fin L, piFiber p L k * ((1 / (M : ℝ)) * ∑ n : ZMod M, ‖f (k, n)‖ ^ 2) := by
          unfold l2PiSqNorm piState; rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun k _ => by dsimp only; rw [← Finset.mul_sum]; ring
        have hstep1 :
            4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2 *
                (l2PiSqNorm p L M f -
                  ∑ k : Fin L, piFiber p L k * (‖dft_b20 (fun n => f (k, n)) rStar‖ ^ 2 / ((M : ℝ) ^ 2))) ≤
              ∑ k : Fin L, piFiber p L k * ((1 / (M : ℝ)) * ∑ n : ZMod M,
                ‖f (k, n) - (φ4 1 * star (φ4 2)) *
                  f (k, n + 2 * (p : ZMod M)⁻¹ ^ 2 * (c : ZMod M))‖ ^ 2) := by
          rw [hl2, ← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          have hmul := mul_le_mul_of_nonneg_left (hfiber_lb k)
            (le_of_lt (piFiber_pos_b20 (p := p) (by omega) (by omega) k))
          linarith
        have hstep2 := mul_le_mul_of_nonneg_left (le_of_lt heps)
          (by positivity : 0 ≤ 4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2)
        linarith
      have h1sub_nn : 0 ≤ 1 - 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3 := by
        have : 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3 ≤ 1 := by
          rw [div_le_one (by positivity)]
          have hsq : 1 ≤ ((p : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
          have hcub : ((p : ℝ) + 1) ^ 3 = ((p : ℝ) + 1) * ((p : ℝ) + 1) ^ 2 := by ring
          nlinarith
        linarith
      have hc_nn : 0 ≤ (p : ℝ) * (1 - 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3) / (2 * ((p : ℝ) + 1) ^ 4) := by
        positivity
      have hmul := mul_le_mul_of_nonneg_left hsum_k hc_nn
      have hrew :
          ((p : ℝ) * (1 - 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3) / (2 * ((p : ℝ) + 1) ^ 4)) *
              (4 * (Real.sin (Real.pi / (M : ℝ))) ^ 2 * ((1 / 7 : ℝ) * l2PiSqNorm p L M f)) =
            c_ours * (Real.sin (Real.pi / (M : ℝ))) ^ 2 * l2PiSqNorm p L M f := by
        dsimp only [c_ours]
        have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hp1]; ring
      linarith [hdef, hmul, hrew]
  · -- (2) Exact Mechanism A locked converse: q ∣ M, q ∣ (p - 1), q ≥ 2!
    intro q hq2 hqM hqp1
    rcases hqM with ⟨tM, htM⟩
    rcases hqp1 with ⟨tp, htp⟩
    have htM_pos : 0 < tM := by
      have hM0 : 0 < M := NeZero.pos M
      by_contra h0; push Not at h0; have : tM = 0 := Nat.eq_zero_of_le_zero h0
      rw [this, mul_zero] at htM; omega
    have htM_lt : tM < M := by nlinarith
    set ξ : ZMod M := ((tM : ℕ) : ZMod M)
    have hξ_ne : ξ ≠ 0 := by
      intro h0
      have hv : ξ.val = tM := ZMod.val_natCast_of_lt htM_lt
      rw [h0, ZMod.val_zero] at hv; omega
    have hqξ : (q : ZMod M) * ξ = 0 := by
      dsimp only [ξ]
      rw [← Nat.cast_mul, ← htM, ZMod.natCast_self]
    have hp_fix_ξ : (p : ZMod M) * ξ = ξ := by
      have hp_eq : p = 1 + q * tp := by omega
      have hcast : (p : ZMod M) = 1 + (q : ZMod M) * (tp : ZMod M) := by
        conv_lhs => rw [hp_eq]
        push_cast; rfl
      rw [hcast]
      calc
        (1 + (q : ZMod M) * (tp : ZMod M)) * ξ = ξ + (tp : ZMod M) * ((q : ZMod M) * ξ) := by ring
        _ = ξ := by rw [hqξ, mul_zero, add_zero]
    have hcopp : Nat.Coprime p M := (Nat.coprime_mul_iff_right.1 hcop2p).2.symm
    have hup : IsUnit (p : ZMod M) := isUnit_natCast_of_coprime_b20 hcopp
    have huc : IsUnit (c : ZMod M) := isUnit_intCast_of_coprime_b20 hcopc
    set r0 : ZMod M := (p : ZMod M) * (c : ZMod M)⁻¹ * ξ
    have hpinv_r0 : ∀ s : ZMod M, (p : ZMod M)⁻¹ * (s * r0) = s * r0 := by
      intro s
      have hpr0 : (p : ZMod M) * r0 = r0 := by
        dsimp only [r0]
        calc
          (p : ZMod M) * ((p : ZMod M) * (c : ZMod M)⁻¹ * ξ) =
              (p : ZMod M) * (c : ZMod M)⁻¹ * ((p : ZMod M) * ξ) := by ring
          _ = (p : ZMod M) * (c : ZMod M)⁻¹ * ξ := by rw [hp_fix_ξ]
      have hinv_r0 : (p : ZMod M)⁻¹ * r0 = r0 := by
        have hp_mul : (p : ZMod M)⁻¹ * (p : ZMod M) = 1 := ZMod.inv_mul_of_unit _ hup
        calc
          (p : ZMod M)⁻¹ * r0 = (p : ZMod M)⁻¹ * ((p : ZMod M) * r0) := by rw [hpr0]
          _ = ((p : ZMod M)⁻¹ * (p : ZMod M)) * r0 := by ring
          _ = r0 := by rw [hp_mul, one_mul]
      calc
        (p : ZMod M)⁻¹ * (s * r0) = s * ((p : ZMod M)⁻¹ * r0) := by ring
        _ = s * r0 := by rw [hinv_r0]
    let f : Fin L × ZMod M → ℂ := fun x => charMod M r0 x.2
    have hnorm_char : ∀ r : ZMod M, l2PiNorm p L M (fun x : Fin L × ZMod M => charMod M r x.2) = 1 := by
      intro r
      unfold l2PiNorm l2PiSqNorm
      simp_rw [charMod_norm_b20, one_pow, mul_one]
      rw [sum_piState_eq_one_b20 (by omega) (by omega), Real.sqrt_one]
    -- Show Q(φ_t) (1_L ⊗ e_{2^t r0}) = 1_L ⊗ e_{2^{t+1} r0}!
    have hstep_char : ∀ t : ℕ,
        markovOp p L M c (threeDimPhase M L' ξ 0 t)
          (fun x : Fin L × ZMod M => charMod M (((2 ^ t : ℕ) : ZMod M) * r0) x.2) =
          fun x : Fin L × ZMod M => charMod M (((2 ^ (t + 1) : ℕ) : ZMod M) * r0) x.2 := by
      intro t
      funext ⟨j, n⟩
      unfold markovOp
      have hphase_cancel :
          threeDimPhase M L' ξ 0 t *
              charMod M (((2 ^ t : ℕ) : ZMod M) * r0) (-((p : ZMod M)⁻¹ * (c : ZMod M))) = 1 := by
        unfold threeDimPhase charMod
        simp only [ZMod.val_zero, Nat.cast_zero, zero_div, add_zero]
        rw [← Complex.exp_add]
        have hadd :
            2 * Real.pi * Complex.I * (((((2 ^ t : ℕ) : ZMod M) * ξ).val : ℂ) / (M : ℂ)) +
              2 * Real.pi * Complex.I *
                ((((((2 ^ t : ℕ) : ZMod M) * r0 * -((p : ZMod M)⁻¹ * (c : ZMod M))).val : ℕ) : ℂ)) / (M : ℂ) =
            2 * Real.pi * Complex.I *
              (((((((2 ^ t : ℕ) : ZMod M) * ξ).val : ℤ) +
                (((((2 ^ t : ℕ) : ZMod M) * r0 * -((p : ZMod M)⁻¹ * (c : ZMod M))).val : ℤ)) : ℤ) : ℂ)) / (M : ℂ) := by
          push_cast; ring
        rw [hadd]
        have hmod :
            (((((((2 ^ t : ℕ) : ZMod M) * ξ).val : ℤ) +
                (((((2 ^ t : ℕ) : ZMod M) * r0 * -((p : ZMod M)⁻¹ * (c : ZMod M))).val : ℤ)) : ℤ) : ZMod M)) =
              ((0 : ℤ) : ZMod M) := by
          push_cast
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          have hp_mul : (p : ZMod M)⁻¹ * (p : ZMod M) = 1 := ZMod.inv_mul_of_unit _ hup
          have hc_mul : (c : ZMod M) * (c : ZMod M)⁻¹ = 1 := ZMod.mul_inv_of_unit _ huc
          dsimp only [r0]
          calc
            (2 : ZMod M) ^ t * ξ +
                (2 : ZMod M) ^ t * ((p : ZMod M) * (c : ZMod M)⁻¹ * ξ) *
                  -((p : ZMod M)⁻¹ * (c : ZMod M)) =
                (2 : ZMod M) ^ t * ξ -
                  (2 : ZMod M) ^ t * ((p : ZMod M)⁻¹ * (p : ZMod M)) *
                    ((c : ZMod M) * (c : ZMod M)⁻¹) * ξ := by ring
            _ = 0 := by rw [hp_mul, hc_mul, mul_one, mul_one, sub_self]
        rw [exp_two_pi_I_zmod_eq_b20 _ _ hmod]; simp
      have hterm_eq : ∀ b : Option (Fin L),
          (stepProb p L j b : ℂ) * stepPhase j (threeDimPhase M L' ξ 0 t) b *
              charMod M (((2 ^ t : ℕ) : ZMod M) * r0) (stepNext p L M c (j, n) b).2 =
            (stepProb p L j b : ℂ) * charMod M (((2 ^ (t + 1) : ℕ) : ZMod M) * r0) n := by
        intro b
        by_cases h0 : j.val = 0
        · cases b with
          | none =>
              simp only [stepPhase, stepNext, h0, ↓reduceIte, mul_one]
              congr 1; unfold charMod
              rw [show (((2 ^ t : ℕ) : ZMod M) * r0) * (2 * n) =
                  ((2 ^ (t + 1) : ℕ) : ZMod M) * r0 * n by rw [pow_succ]; push_cast; ring]
          | some k =>
              simp only [stepPhase, stepNext, h0, ↓reduceIte]
              have harg : (p : ZMod M)⁻¹ * (2 * n - (c : ZMod M)) =
                  -((p : ZMod M)⁻¹ * (c : ZMod M)) + (p : ZMod M)⁻¹ * (2 * n) := by ring
              rw [harg, charMod_mul_add_b20]
              have hch2 : charMod M (((2 ^ t : ℕ) : ZMod M) * r0) ((p : ZMod M)⁻¹ * (2 * n)) =
                  charMod M (((2 ^ (t + 1) : ℕ) : ZMod M) * r0) n := by
                unfold charMod
                have hfreq : (((2 ^ t : ℕ) : ZMod M) * r0) * ((p : ZMod M)⁻¹ * (2 * n)) =
                    ((2 ^ (t + 1) : ℕ) : ZMod M) * r0 * n := by
                  have h1 := hpinv_r0 ((2 ^ t : ℕ) : ZMod M)
                  calc
                    _ = ((p : ZMod M)⁻¹ * (((2 ^ t : ℕ) : ZMod M) * r0)) * (2 * n) := by ring
                    _ = (((2 ^ t : ℕ) : ZMod M) * r0) * (2 * n) := by rw [h1]
                    _ = ((2 ^ (t + 1) : ℕ) : ZMod M) * r0 * n := by rw [pow_succ]; push_cast; ring
                rw [hfreq]
              rw [hch2]
              calc
                (stepProb p L j (some k) : ℂ) * threeDimPhase M L' ξ 0 t *
                    (charMod M (((2 ^ t : ℕ) : ZMod M) * r0) (-((p : ZMod M)⁻¹ * (c : ZMod M))) *
                      charMod M (((2 ^ (t + 1) : ℕ) : ZMod M) * r0) n) =
                    (stepProb p L j (some k) : ℂ) *
                      (threeDimPhase M L' ξ 0 t *
                        charMod M (((2 ^ t : ℕ) : ZMod M) * r0) (-((p : ZMod M)⁻¹ * (c : ZMod M)))) *
                      charMod M (((2 ^ (t + 1) : ℕ) : ZMod M) * r0) n := by ring
                _ = (stepProb p L j (some k) : ℂ) *
                      charMod M (((2 ^ (t + 1) : ℕ) : ZMod M) * r0) n := by
                  rw [hphase_cancel, mul_one]
        · cases b with
          | none =>
              simp only [stepPhase, stepNext, h0, ↓reduceIte, mul_one]
              congr 1; unfold charMod
              rw [show (((2 ^ t : ℕ) : ZMod M) * r0) * (2 * n) =
                  ((2 ^ (t + 1) : ℕ) : ZMod M) * r0 * n by rw [pow_succ]; push_cast; ring]
          | some k =>
              simp only [stepProb, h0, ↓reduceIte, Complex.ofReal_zero, zero_mul]
      simp_rw [hterm_eq, ← Finset.sum_mul]
      have hsum1 : ∑ b : Option (Fin L), (stepProb p L j b : ℂ) = 1 := by
        rw [← Complex.ofReal_sum, sum_stepProb_eq_one_b20, Complex.ofReal_one]
      rw [hsum1, one_mul]
    have hiter : ∀ k : ℕ,
        kStepMarkovOp p L M c (fun t : Fin k => threeDimPhase M L' ξ 0 t) f =
          fun x : Fin L × ZMod M => charMod M (((2 ^ k : ℕ) : ZMod M) * r0) x.2 := by
      intro k
      induction k with
      | zero => funext x; simp [kStepMarkovOp, f]
      | succ k ih =>
          dsimp only [kStepMarkovOp]
          simp only [Fin.val_last, Fin.val_castSucc]
          rw [ih, hstep_char k]
    refine ⟨ξ, f, hξ_ne, hnorm_char r0, fun k => ?_⟩
    rw [hiter k, hnorm_char, hnorm_char]

/-! ## §4. Complete `1D + 2D + 3D` Base-`2^L` Dyadic Super-Poincaré Trilogy on `Q_{p, L, M, c}` (`[KF3]` + `[KG3B]`++) -/

/--
**§4 (`[KF3]` + `[KG3B]` Part 2 + NEW `2D/3D_{ξ ≠ 0}` Base-`2^L` Super-Poincaré): Complete
`1D + 2D + 3D` Base-`2^L` Dyadic Super-Poincaré Trilogy Directly on `Q_{p, L, M, c}^{L r + 1}`.**

For ALL `p ≥ 2`, `L ≥ 2`, odd `M ≥ 3` (`gcd(M, 2 p) = 1`), coprime `c : ℤ`, `gcd(M, 2^L - 1) = 1`
(100% automatic for ALL Mersenne primes `p = 3, 7, 31, 127, ...`!), ALL `r` with `M < (2^L)^{r-1}`,
and ALL `L' ≥ 1`, setting `α_r := (p / (p + 1))^{L r}` and `W_A := r α_r (1 - (p / (p + 1))^L)`:
1. `0 < 1 - W_A` AND `∀ 1 ≤ m < M, sin²(π / (2 · 2^L)) ≤ baseDyadicSinSqSum (2^L) r M m`.
2. **`1D_n` (`V_⊥`, even at locked `q ∣ p - 1`)**:
   `‖Q(1)^{L r + 1} f‖_π ≤ √(1 - (4 / (p + 1)) (1 - W_A) (α_r / r) sin²(π / 2^{L + 1})) ‖f‖_π < ‖f‖_π`
   (exact universal exponent `1 - Ω(M^{-log₂((p + 1)/p)} / log M)`!).
3. **`3D_{ξ = 0, η ≠ 0}` (`L' ≥ 2`, `η ≠ 0`, even at locked `q ∣ p - 1`)**:
   Zero-loss `V_0 ⊥ V_⊥` orthogonal max-bound with `3`-line Schur fiber bound `ρ_fib^r`.
4. **NEW `2D_{z ≠ 0}` & `3D_{ξ ≠ 0}` Base-`2^L` Super-Poincaré Directly on `Q_{p, L, M, c}^{L r + 1}`**
   (`gcd(M, 2 p (p - 1)) = 1`, `L'`-independent, matching `1D`'s exact exponent `-log₂((p+1)/p)`!):
   `‖Q(φ_{L r}) ⋯ Q(φ₀) f‖_π ≤ √(1 - min (2 p² / (7 (p + 1)^5)) ((4 / (7 (p + 1))) (1 - W_A) (α_r / r) sin²(π / 2^{L + 1}))) ‖f‖_π < ‖f‖_π`!
-/
theorem universal_all_prime_base_two_pow_l_dyadic_super_poincare_trilogy_on_markov_chain
    {p L M L' r : ℕ} [NeZero L] [NeZero M] [NeZero L']
    (hp : 2 ≤ p) (hL : 2 ≤ L) (hM : 3 ≤ M) (hModd : M % 2 = 1) (hcop : Nat.Coprime M (2 * p))
    {c : ℤ} (hcopc : Nat.Coprime c.natAbs M) (hcopB1 : Nat.Coprime M (2 ^ L - 1))
    (hrM : M < (2 ^ L) ^ (r - 1)) :
    let α_r := geomWeight p (L * r)
    let W_A := (r : ℝ) * α_r * (1 - geomWeight p L)
    let sB := (Real.sin (Real.pi / ((2 * 2 ^ L : ℕ) : ℝ))) ^ 2
    let d1 := (4 / ((p : ℝ) + 1)) * (1 - W_A) * (α_r / (r : ℝ)) * sB
    -- (1) Positivity of 1 - W_A and Base-2^L dyadic sine-squared lower bound
    (0 < 1 - W_A ∧
      ∀ m : ℕ, 1 ≤ m → m < M → sB ≤ baseDyadicSinSqSum (2 ^ L) r M m) ∧
    -- (2) 1D_n (V_⊥) Base-2^L Dyadic Super-Poincaré on Q^{L*r+1} (even at locked q ∣ p - 1!)
    (Real.sqrt (1 - d1) < 1 ∧
      ∀ f : Fin L × ZMod M → ℂ, IsFiberZeroMean f →
        l2PiNorm p L M (kStepMarkovOp p L M c (fun _ : Fin (L * r + 1) => (1 : ℂ)) f) ≤
          Real.sqrt (1 - d1) * l2PiNorm p L M f) ∧
    -- (3) 3D_{ξ = 0, η ≠ 0} zero-loss V_0 ⊥ V_⊥ Base-2^L Dyadic Super-Poincaré (even at locked q ∣ p - 1!)
    (2 ≤ L' →
      max ((1 - (2 / ((p : ℝ) + 1)) * geomWeight p L * (Real.sin (Real.pi / (L' : ℝ))) ^ 2) ^ r)
          (Real.sqrt (1 - d1)) < 1 ∧
      ∀ (η : ZMod L'), η ≠ 0 → ∀ (f : Fin L × ZMod M → ℂ),
        l2PiNorm p L M (kStepMarkovOp p L M c
            (fun t : Fin (L * r + 1) => threeDimPhase M L' 0 η t) f) ≤
          max ((1 - (2 / ((p : ℝ) + 1)) * geomWeight p L * (Real.sin (Real.pi / (L' : ℝ))) ^ 2) ^ r)
            (Real.sqrt (1 - d1)) * l2PiNorm p L M f) ∧
    -- (4) NEW 2D_{z≠0} & 3D_{ξ≠0} Base-2^L Dyadic Super-Poincaré directly on Q^{L*r+1} (L'-indep!)
    (Nat.Coprime M (2 * p * (p - 1)) →
      Real.sqrt (1 - min (2 * (p : ℝ) ^ 2 / (7 * ((p : ℝ) + 1) ^ 5)) (d1 / 7)) < 1 ∧
      ∀ (ξ : ZMod M), ξ ≠ 0 → ∀ (η : ZMod L') (f : Fin L × ZMod M → ℂ),
        l2PiNorm p L M (kStepMarkovOp p L M c
            (fun t : Fin (L * r + 1) => threeDimPhase M L' ξ η t) f) ≤
          Real.sqrt (1 - min (2 * (p : ℝ) ^ 2 / (7 * ((p : ℝ) + 1) ^ 5)) (d1 / 7)) *
            l2PiNorm p L M f) := by
  dsimp only
  have hr2 : 2 ≤ r := by
    by_contra hlt; push Not at hlt
    have : r - 1 = 0 := by omega
    rw [this, pow_zero] at hrM; omega
  have hB4 : 4 ≤ 2 ^ L := by
    have : 2 ^ 2 ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL
    omega
  set α_r : ℝ := geomWeight p (L * r)
  set W_A : ℝ := (r : ℝ) * α_r * (1 - geomWeight p L)
  set sB : ℝ := (Real.sin (Real.pi / ((2 * 2 ^ L : ℕ) : ℝ))) ^ 2
  set d1 : ℝ := (4 / ((p : ℝ) + 1)) * (1 - W_A) * (α_r / (r : ℝ)) * sB
  have h1_WA_pos : 0 < 1 - W_A := base_dyadic_WA_lt_one_b20 (by omega) (by omega) (by omega)
  have hWA_pos : 0 < W_A := by
    have h1 : 0 < 1 - geomWeight p L := by
      linarith [geomWeight_lt_one_b20 (p := p) (by omega) (by omega : 1 ≤ L)]
    have h2 : 0 < α_r := geomWeight_pos_b20 (p := p) (by omega) (L * r)
    dsimp only [W_A]; positivity
  have hsB_pos : 0 < sB := by
    dsimp only [sB]
    have hden : (0 : ℝ) < ((2 * 2 ^ L : ℕ) : ℝ) := by positivity
    have hsin : 0 < Real.sin (Real.pi / ((2 * 2 ^ L : ℕ) : ℝ)) := by
      apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
      have hgt1 : (1 : ℝ) < ((2 * 2 ^ L : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 2 * 2 ^ L)
      rw [div_lt_iff₀ hden]; nlinarith [Real.pi_pos]
    positivity
  have hd1_pos : 0 < d1 := by
    have hα_pos : 0 < α_r := geomWeight_pos_b20 (by omega) (L * r)
    dsimp only [d1]; positivity
  have hd1_lt1 : d1 < 1 := by
    have hα_lt1 : α_r < 1 := geomWeight_lt_one_b20 (by omega) (by nlinarith)
    have h1_WA_lt1 : 1 - W_A < 1 := by linarith
    have hsB_le1 : sB ≤ 1 := Real.sin_sq_le_one _
    have h4_r : (4 / ((p : ℝ) + 1)) * (1 / (r : ℝ)) < 1 := by
      have hp_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      have hr_r : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
      have hrew : (4 / ((p : ℝ) + 1)) * (1 / (r : ℝ)) = 4 / (((p : ℝ) + 1) * (r : ℝ)) := by
        have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
        have hr0 : (r : ℝ) ≠ 0 := by positivity
        field_simp [hp1, hr0]
      rw [hrew, div_lt_one (by positivity)]; nlinarith
    have hrew : d1 = ((4 / ((p : ℝ) + 1)) * (1 / (r : ℝ))) * ((1 - W_A) * α_r * sB) := by
      dsimp only [d1]; ring
    have hprod_le1 : (1 - W_A) * α_r * sB ≤ 1 := by
      have hα_pos : 0 < α_r := geomWeight_pos_b20 (p := p) (by omega) (L * r)
      have h1 : (1 - W_A) * α_r ≤ 1 := by nlinarith
      nlinarith
    have hprod_nn : 0 ≤ (1 - W_A) * α_r * sB := by
      have hα_pos : 0 < α_r := geomWeight_pos_b20 (p := p) (by omega) (L * r)
      positivity
    have h4_nn : 0 ≤ (4 / ((p : ℝ) + 1)) * (1 / (r : ℝ)) := by positivity
    rw [hrew]; nlinarith
  have hsqrt_d1_lt1 : Real.sqrt (1 - d1) < 1 := by
    calc
      Real.sqrt (1 - d1) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
      _ = 1 := Real.sqrt_one
  -- Helper: V_⊥ contraction for ANY constant unit phase ψ (gives BOTH 1D and 3D_{ξ=0, η≠0}!)
  have hV_const : ∀ (η : ZMod L') (f : Fin L × ZMod M → ℂ), IsFiberZeroMean f →
      l2PiSqNorm p L M (kStepMarkovOp p L M c
          (fun t : Fin (L * r + 1) => threeDimPhase M L' 0 η t) f) ≤
        (1 - d1) * l2PiSqNorm p L M f := by
    intro η f hf
    have hbd := base_dyadic_3d_centroid_dft_bound_b20 (by omega) hL hM hModd hcop hcopc hcopB1 hrM
      (0 : ZMod M) η f
    have hdft0 : ∀ u : Fin L, dft_b20 (fun n => f (u, n)) ((p : ZMod M) * (c : ZMod M)⁻¹ * 0) = 0 := by
      intro u
      simp only [mul_zero]
      unfold dft_b20
      simp only [charMod, zero_mul, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div,
        Complex.exp_zero, star_one, mul_one]
      exact hf u
    simp_rw [hdft0, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, mul_zero,
      Finset.sum_const_zero, sub_zero] at hbd
    linarith
  refine ⟨⟨h1_WA_pos, fun m hm1 hmM => base_dyadic_sin_sq_lower_bound_b20 hB4 hM hModd hcopB1 hrM hm1 hmM⟩,
    ⟨hsqrt_d1_lt1, ?_⟩, ?_, ?_⟩
  · intro f hf
    have h1 : (fun _ : Fin (L * r + 1) => (1 : ℂ)) =
        fun t : Fin (L * r + 1) => threeDimPhase M L' 0 0 t := by
      funext t; simp [threeDimPhase]
    rw [h1]
    exact l2PiNorm_le_sqrt_of_sq_b20 (by linarith) (hV_const 0 f hf)
  · intro hL'
    have hL'pos : (0 : ℝ) < (L' : ℝ) := Nat.cast_pos.2 (NeZero.pos L')
    have hsinL_pos : 0 < Real.sin (Real.pi / (L' : ℝ)) := by
      apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
      have hL1 : (1 : ℝ) < (L' : ℝ) := by exact_mod_cast (by omega : 1 < L')
      rw [div_lt_iff₀ hL'pos]; nlinarith [Real.pi_pos]
    set ρF : ℝ := 1 - (2 / ((p : ℝ) + 1)) * geomWeight p L * (Real.sin (Real.pi / (L' : ℝ))) ^ 2
    have hρF_pos : 0 < ρF := by
      have hp_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      have hgw_lt : geomWeight p L < 1 := geomWeight_lt_one_b20 (by omega) (by omega)
      have hgw_nn : 0 ≤ geomWeight p L := le_of_lt (geomWeight_pos_b20 (by omega) L)
      have h2p_lt : 2 / ((p : ℝ) + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
      have hsin_le1 : (Real.sin (Real.pi / (L' : ℝ))) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      have hprod : (2 / ((p : ℝ) + 1)) * geomWeight p L < 1 := by nlinarith
      have hprod_nn : 0 ≤ (2 / ((p : ℝ) + 1)) * geomWeight p L := by positivity
      dsimp only [ρF]; nlinarith
    have hρF_lt1 : ρF < 1 := by
      have hpos : 0 < (2 / ((p : ℝ) + 1)) * geomWeight p L * (Real.sin (Real.pi / (L' : ℝ))) ^ 2 :=
        mul_pos (mul_pos (by positivity) (geomWeight_pos_b20 (by omega) L)) (by positivity)
      dsimp only [ρF]; linarith
    have hmax_lt1 : max (ρF ^ r) (Real.sqrt (1 - d1)) < 1 :=
      max_lt (by simpa using pow_lt_pow_left₀ hρF_lt1 (le_of_lt hρF_pos) (by omega : r ≠ 0))
        hsqrt_d1_lt1
    refine ⟨hmax_lt1, ?_⟩
    intro η hη f
    set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((η.val : ℂ) / (L' : ℂ)))
    have hω_norm : ‖ω‖ = 1 := by
      simpa [threeDimPhase, ω] using norm_threeDimPhase_b20 (0 : ZMod M) η 0
    have hph_const : (fun t : Fin (L * r + 1) => threeDimPhase M L' 0 η t) = fun _ => ω := by
      funext t; simp [threeDimPhase, ω]
    rw [hph_const]
    have h0_k : ∀ g : Fin L → ℂ,
        fiberL2PiSqNorm p L (kStepFiberOp p L ω (L * r + 1) g) ≤
          (ρF ^ r) ^ 2 * fiberL2PiSqNorm p L g := by
      intro g
      dsimp only [kStepFiberOp]
      exact le_trans (fiberOp_contraction_b20 (by omega) hL hω_norm _)
        (kStepFiberOp_mul_L_contraction_b20 (p := p) (L := L) (L' := L') (by omega) hL hL' hη r g)
    have hV_k : ∀ h : Fin L × ZMod M → ℂ, IsFiberZeroMean h →
        l2PiSqNorm p L M (kStepMarkovOp p L M c (fun _ : Fin (L * r + 1) => ω) h) ≤
          (1 - d1) * l2PiSqNorm p L M h := by
      intro h hh; rw [← hph_const]; exact hV_const η h hh
    have hsq := orth_V0_Vperp_max_bound_b20 (by omega) hcop c ω (k := L * r + 1)
      (sq_nonneg _) (by linarith) h0_k hV_k f
    have hmax_sq : max ((ρF ^ r) ^ 2) (1 - d1) = (max (ρF ^ r) (Real.sqrt (1 - d1))) ^ 2 := by
      have ha_nn : 0 ≤ ρF ^ r := pow_nonneg (le_of_lt hρF_pos) r
      rcases le_total (ρF ^ r) (Real.sqrt (1 - d1)) with hle | hle
      · rw [max_eq_right hle, Real.sq_sqrt (by linarith)]
        have h1 : (ρF ^ r) ^ 2 ≤ 1 - d1 := by
          have : (ρF ^ r) ^ 2 ≤ (Real.sqrt (1 - d1)) ^ 2 := by nlinarith
          rwa [Real.sq_sqrt (by linarith)] at this
        exact max_eq_right h1
      · rw [max_eq_left hle]
        have h1 : 1 - d1 ≤ (ρF ^ r) ^ 2 := by
          have hnn : 0 ≤ Real.sqrt (1 - d1) := Real.sqrt_nonneg _
          have : (Real.sqrt (1 - d1)) ^ 2 ≤ (ρF ^ r) ^ 2 := by nlinarith
          rwa [Real.sq_sqrt (by linarith)] at this
        exact max_eq_left h1
    rw [hmax_sq] at hsq
    exact l2PiNorm_le_of_sq_b20 (le_trans (pow_nonneg (le_of_lt hρF_pos) r) (le_max_left _ _)) hsq
  · intro hcop3
    set d_xi : ℝ := min (2 * (p : ℝ) ^ 2 / (7 * ((p : ℝ) + 1) ^ 5)) (d1 / 7)
    have hd_xi_pos : 0 < d_xi := lt_min (by positivity) (by linarith)
    have hd_xi_lt1 : d_xi < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hsqrt_xi_lt1 : Real.sqrt (1 - d_xi) < 1 := by
      calc
        Real.sqrt (1 - d_xi) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
        _ = 1 := Real.sqrt_one
    refine ⟨hsqrt_xi_lt1, ?_⟩
    intro ξ hξ η f
    have hcopp : Nat.Coprime p M := (Nat.coprime_mul_iff_right.1 hcop).2.symm
    have hup : IsUnit (p : ZMod M) := isUnit_natCast_of_coprime_b20 hcopp
    have huc : IsUnit (c : ZMod M) := isUnit_intCast_of_coprime_b20 hcopc
    set rStar : ZMod M := (p : ZMod M) * (c : ZMod M)⁻¹ * ξ
    have hrStar : rStar ≠ 0 := by
      intro h0
      have hp_mul : (p : ZMod M)⁻¹ * (p : ZMod M) = 1 := ZMod.inv_mul_of_unit _ hup
      have hc_mul : (c : ZMod M) * (c : ZMod M)⁻¹ = 1 := ZMod.mul_inv_of_unit _ huc
      have h1 : ((c : ZMod M) * (p : ZMod M)⁻¹) * rStar = ξ := by
        dsimp only [rStar]
        calc
          _ = ((c : ZMod M) * (c : ZMod M)⁻¹) * ((p : ZMod M)⁻¹ * (p : ZMod M)) * ξ := by ring
          _ = ξ := by rw [hc_mul, hp_mul, one_mul, one_mul]
      rw [h0, mul_zero] at h1
      exact hξ h1.symm
    let φk : Fin (L * r + 1) → ℂ := fun t => threeDimPhase M L' ξ η t
    have hφk : ∀ t, ‖φk t‖ = 1 := fun t => norm_threeDimPhase_b20 ξ η t
    apply l2PiNorm_le_sqrt_of_sq_b20 (by linarith)
    by_cases heps :
        l2PiSqNorm p L M f -
            ∑ u : Fin L, piFiber p L u * (‖dft_b20 (fun n => f (u, n)) rStar‖ ^ 2 / ((M : ℝ) ^ 2)) ≤
          (1 / 7 : ℝ) * l2PiSqNorm p L M f
    · -- Case 1 (ε ≤ 1/7): 3-step prefix contraction (since L*r+1 ≥ 5 ≥ 3!) gives ≥ 2 p² / (7 (p+1)^5) ≥ d_xi!
      have h3_le : 3 ≤ L * r + 1 := by nlinarith
      have hpre := kStepMarkovOp_le_prefix_b20 (by omega) hL hcop c h3_le φk hφk f
      have horth := three_step_single_mode_orth_defect_b20 (by omega) hL hcop3 c
        (φ := fun t : Fin 3 => φk ⟨t.val, lt_of_lt_of_le t.isLt h3_le⟩) (fun t => hφk _) hrStar f heps
      have hd_le := mul_le_mul_of_nonneg_right (min_le_left (2 * (p : ℝ) ^ 2 / (7 * ((p : ℝ) + 1) ^ 5)) (d1 / 7))
        (l2PiSqNorm_nonneg_b20 (p := p) (by omega) f)
      linarith [hpre, horth, hd_le]
    · -- Case 2 (ε ≥ 1/7): Base-2^L dyadic centroid-variance gives ≥ d1 / 7 ≥ d_xi!
      push Not at heps
      have hbd := base_dyadic_3d_centroid_dft_bound_b20 (by omega) hL hM hModd hcop hcopc hcopB1 hrM ξ η f
      have hmul := mul_le_mul_of_nonneg_left (le_of_lt heps) (le_of_lt hd1_pos)
      have hrew : d1 * ((1 / 7 : ℝ) * l2PiSqNorm p L M f) = (d1 / 7) * l2PiSqNorm p L M f := by ring
      have hd_le := mul_le_mul_of_nonneg_right (min_le_right (2 * (p : ℝ) ^ 2 / (7 * ((p : ℝ) + 1) ^ 5)) (d1 / 7))
        (l2PiSqNorm_nonneg_b20 (p := p) (by omega) f)
      linarith [hbd, hmul, hrew, hd_le]

/-! ## §5. Unified Phase 25 Pillar 3 Batch 20 Master Theorem -/

/--
**§5: Unified Phase 25 Pillar 3 Batch 20 Master Theorem — Direct Quantitative All-Prime `1D + 2D + 3D`
`L²(π_p)` Converse to Stage 544 on `Q_{p, L, M, c}(φ)`.**

Packages in one universal theorem (across ALL `p ≥ 3`, `L ≥ 2`, odd `M ≥ 3`, `gcd(M, 2 p) = 1`,
coprime `c : ℤ`, and `L' ≥ 1`):
- `§1` (`[KG3A]`): Exact geometric stationary law `π_p`, row stochasticity, `π Q(1) = π`, and
  universal `(k, L)`-independent ratio `(π_u(0) / π_u(k)) p_R(k) = 1 / (p + 1)`,
- `§2` (`[KG3B]` + `[KH3A]`): `L`-independent `k = 4` `1D_n` Poincaré, `3`-line Schur-test `L`-step
  fiber contraction (NO `√`), and zero-loss `V_0 ⊥ V_⊥` `3D_{ξ = 0, η ≠ 0}` bound at `k = 4 L`,
- `§3` (`[KH3B]`++): `1.36×`–`O(p)` sharper `L`-independent `k = 4` `2D/3D_{ξ ≠ 0}` Markov-variance
  bound AND exact Mechanism A locked converse (`q ∣ gcd(M, p - 1)` ⇒ exact norm-`1` lock `∀ k ≥ 0`),
- `§4` (`[KF3]` + `[KG3B]`++): Complete `1D + 2D + 3D` Base-`2^L` Dyadic Super-Poincaré Trilogy on
  `Q_{p, L, M, c}^{L r + 1}` matching the exact `-log₂((p + 1) / p)` decay exponent!
-/
theorem universal_all_prime_weighted_markov_l2_pi_converse_to_stage_544_master
    {p L M L' : ℕ} [NeZero L] [NeZero M] [NeZero L']
    (hp : 3 ≤ p) (hL : 2 ≤ L) (hM : 3 ≤ M) (hModd : M % 2 = 1) (hcop : Nat.Coprime M (2 * p))
    {c : ℤ} (hcopc : Nat.Coprime c.natAbs M) :
    -- [§1] Exact geometric stationary law & (k, L)-independent ratio 1 / (p + 1)
    (geomNormZ p L = ((p : ℝ) + 1) * (1 - geomWeight p L) ∧
      ∑ x : Fin L × ZMod M, piState p L M x = 1 ∧
      ∀ k : Fin L, (piFiber p L ⟨0, by omega⟩ / piFiber p L k) *
        stepProb p L ⟨0, by omega⟩ (some k) = 1 / ((p : ℝ) + 1)) ∧
    -- [§2] Universal L-independent k = 4 1D_n Poincaré & 3-line Schur-test L-step fiber bound
    ((∀ f : Fin L × ZMod M → ℂ, IsFiberZeroMean f →
        l2PiNorm p L M (kStepMarkovOp p L M c (fun _ : Fin 4 => (1 : ℂ)) f) ≤
          Real.sqrt (1 - (2 * (p : ℝ) * (1 - 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3) / ((p : ℝ) + 1) ^ 4) *
            (Real.sin (Real.pi / (M : ℝ))) ^ 2) * l2PiNorm p L M f) ∧
      (2 ≤ L' → ∀ (η : ZMod L'), η ≠ 0 → ∀ (g : Fin L → ℂ),
        fiberL2PiNorm p L
            (kStepFiberOp p L (Complex.exp (2 * Real.pi * Complex.I * ((η.val : ℂ) / (L' : ℂ)))) L g) ≤
          (1 - (2 / ((p : ℝ) + 1)) * geomWeight p L * (Real.sin (Real.pi / (L' : ℝ))) ^ 2) *
            fiberL2PiNorm p L g)) ∧
    -- [§3] Sharper k = 4 2D/3D_{ξ≠0} bound + Exact Mechanism A locked converse
    ((Nat.Coprime M (2 * p * (p - 1)) →
        ∀ (ξ : ZMod M), ξ ≠ 0 → ∀ (η : ZMod L') (f : Fin L × ZMod M → ℂ),
          l2PiNorm p L M (kStepMarkovOp p L M c (fun t : Fin 4 => threeDimPhase M L' ξ η t) f) ≤
            Real.sqrt (1 - (2 * (p : ℝ) * (1 - 2 * (p : ℝ) / ((p : ℝ) + 1) ^ 3) /
              (7 * ((p : ℝ) + 1) ^ 4)) * (Real.sin (Real.pi / (M : ℝ))) ^ 2) *
              l2PiNorm p L M f) ∧
      (∀ q : ℕ, 2 ≤ q → q ∣ M → q ∣ (p - 1) →
        ∃ (ξ : ZMod M) (f : Fin L × ZMod M → ℂ),
          ξ ≠ 0 ∧ l2PiNorm p L M f = 1 ∧
          ∀ k : ℕ,
            l2PiNorm p L M (kStepMarkovOp p L M c
              (fun t : Fin k => threeDimPhase M L' ξ 0 t) f) = l2PiNorm p L M f)) ∧
    -- [§4] Complete 1D + 2D + 3D Base-2^L Dyadic Super-Poincaré Trilogy on Q^{L*r+1}
    (Nat.Coprime M (2 ^ L - 1) → ∀ r : ℕ, M < (2 ^ L) ^ (r - 1) →
      let α_r := geomWeight p (L * r)
      let W_A := (r : ℝ) * α_r * (1 - geomWeight p L)
      let sB := (Real.sin (Real.pi / ((2 * 2 ^ L : ℕ) : ℝ))) ^ 2
      let d1 := (4 / ((p : ℝ) + 1)) * (1 - W_A) * (α_r / (r : ℝ)) * sB
      (∀ f : Fin L × ZMod M → ℂ, IsFiberZeroMean f →
        l2PiNorm p L M (kStepMarkovOp p L M c (fun _ : Fin (L * r + 1) => (1 : ℂ)) f) ≤
          Real.sqrt (1 - d1) * l2PiNorm p L M f) ∧
      (Nat.Coprime M (2 * p * (p - 1)) →
        ∀ (ξ : ZMod M), ξ ≠ 0 → ∀ (η : ZMod L') (f : Fin L × ZMod M → ℂ),
          l2PiNorm p L M (kStepMarkovOp p L M c
              (fun t : Fin (L * r + 1) => threeDimPhase M L' ξ η t) f) ≤
            Real.sqrt (1 - min (2 * (p : ℝ) ^ 2 / (7 * ((p : ℝ) + 1) ^ 5)) (d1 / 7)) *
              l2PiNorm p L M f)) := by
  have h1 := universal_all_prime_geometric_stationary_law_and_k_step_markov_variance_identity
    (by omega : 2 ≤ p) hL hcop c
  have h2 := universal_all_prime_k_four_1d_poincare_and_schur_fiber_3d_eta_contraction
    (L' := L') (by omega : 2 ≤ p) hL hM hcop hcopc
  have h3 := universal_all_prime_k_four_2d_3d_xi_markov_variance_and_lock_a_converse
    (L' := L') hp hL hM hcop hcopc
  refine ⟨⟨h1.1.1, h1.1.2.2.2, h1.2.1.2⟩,
    ⟨h2.1.2, fun hL' => (h2.2 hL').2.1⟩,
    ⟨fun hcop3 => (h3.1 hcop3).2.2, h3.2⟩, ?_⟩
  intro hcopB1 r hrM
  dsimp only
  have h4 := universal_all_prime_base_two_pow_l_dyadic_super_poincare_trilogy_on_markov_chain
    (L' := L') (by omega : 2 ≤ p) hL hM hModd hcop hcopc hcopB1 hrM
  exact ⟨h4.2.1.2, fun hcop3 => (h4.2.2.2 hcop3).2⟩

end UniversalAllPrimeWeightedMarkovL2PiPoincareSchurFiberAndBaseTwoPowLDyadicSuperPoincare

end
