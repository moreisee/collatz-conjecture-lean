module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

/-!
# Phase 25 Pillar 3 Batch 16: Universal `3D` `(n, z, d)` Adelic Transfer Operator, Exact Closed-Form Odd-Depth `d(n) mod L'` Spectral Gap, & Exact `(p - 1) M → M` Scalar Quotient Collapse (`[JS3]` + `[JT3]` + `[JU3]`++)

## Main Results
1. **§1 (`[JU3A]`): Exact `(p - 1) M → M` Scalar Quotient Collapse & Universal Spectral Floor `≥ p / (p + 1)`**
   (`universal_scalar_quotient_collapse_and_spectral_floor`):
   - For EVERY odd prime `p ≥ 3`, EVERY `M ≥ 1` (`Nat.Coprime M (2 * p)`), and EVERY `φ : ℂ`:
     * Exact intertwining `Π_u (T_φ g) = C_φ (Π_u g)` where `(Π_u g)(n) = ∑_u g(u, n)` and
       `(C_φ S)(n) = S(2n) + (φ / p) S(p⁻¹(2n - 1))`;
     * On `V_0 = ker(Π_u)`, the odd-branching term vanishes identically and `T_φ` collapses to the
       `φ`-independent unitary bijection `(u, n) ↦ (2u, 2n)`, so every eigenvalue on `V_0` has `‖λ‖ = 1`;
     * Exact spectrum decomposition: `λ` is an eigenvalue of `T_φ` ↔ `λ` is an eigenvalue of `C_φ` OR
       `λ` is an eigenvalue of `A_D|_{V_0}` (`‖λ‖ = 1`);
     * **Unconditional Universal Spectral Floor**: For EVERY `p ≥ 3`, `M ≥ 2`, `c : ℤ`, `L' ≥ 1`,
       explicit nonzero `F_floor ∈ V_⊥^{(3D)}` satisfies `M^{(3D)} F_floor = ω_2 · F_floor` with `‖ω_2‖ = 1`
       (normalized modulus **EXACTLY `p / (p + 1)`**)!
2. **§2 (`[JS3A]`): Exact Closed-Form Odd-Depth `d(n) mod L'` Spectrum & Spectral Gap Formula**
   (`universal_odd_depth_exact_spectrum_and_closed_form_gap`):
   - For EVERY odd prime `p ≥ 3` and EVERY `L' ≥ 2`:
     * Exact `d`-Fourier diagonalization `M^{(d)} (g ⊗ e_{L'}(η·)) = (G_p(e_{L'}(η)) g) ⊗ e_{L'}(η·)`;
     * Complete exact spectrum of `G_p(ω)`: `λ = 1 + ω / p` (explicit closed-form right eigenvector
       `v_{p, ω}(2^j) = (1 + ω / p)^j` on `⟨2⟩_p`, `0` outside) together with unit-modulus roots `‖λ‖ = 1`;
     * **EXACT CLOSED-FORM ODD-DEPTH SPECTRAL GAP**:
       `oddDepthGap p L' = max(p / (p + 1), sqrt(p^2 + 2p cos(2π / L') + 1) / (p + 1)) < 1`,
       proved BOTH as a sharp upper bound on ALL eigenmodes in `V_⊥^{(d)}` AND explicitly ATTAINED,
       with exact plateau `oddDepthGap p L' = p / (p + 1)` for `L' ∈ {2, 3}` and strict crossover
       `p / (p + 1) < oddDepthGap p L'` for all `L' ≥ 4`!
3. **§3 (`[JS3B]` + `[JT3]`): Universal `3D` `(n, z, d)` Adelic Transfer Operator — Joint `(z, d)`-Fourier Monodromy & `(dM ∣ M, dL ∣ L')` Tower Split**
   (`universal_3d_joint_fourier_monodromy_and_tower_split`):
   - Exact `1^T M^{(3D)} = ((p + 1)/p) 1^T`, Perron eigenvector `v_p`, `V_⊥^{(3D)}` invariance, & `‖λ‖ ≤ (p + 1)/p`;
   - Exact joint `(z, d)`-Fourier shift `M^{(3D)} (g ⊗ e_M(ξ·) ⊗ e_{L'}(η·)) = (T_{e_M(cξ) e_{L'}(η)} g) ⊗ e_M((2ξ)·) ⊗ e_{L'}(η·)`
     and `L`-step monodromy when `2^L ξ = ξ`;
   - Exact `3D` `(dM ∣ M, dL ∣ L')` tower pullback & fiber-average commutation (`spec(M^{(3D)}_{dM, dL}) ⊆ spec(M^{(3D)}_{M, L'})`)!
4. **§4 (`[JT3]` + `[JS3B]`++): Universal `3D` Commutator Zero-Depth-Drift Transitivity, Unconditional `3D` Primitivity & Exponential Mixing, & Complete `3D` Lock Classification**:
   - `universal_3d_commutator_zero_depth_drift_and_transitivity`: Pure horizontal `H_3 = τ_1^2 τ_2⁻¹`
     and pure vertical `V_3 = τ_2^p τ_1^{-2}` lie in the commutator subgroup `⟨D_3, R_3⟩'` and therefore
     act with **EXACTLY ZERO `d`-drift (`Δd = 0`)**, proving `⟨D_3, R_3⟩` is `100%` transitive on
     `ZMod M × ZMod M × ZMod L'` for **EVERY `L' ≥ 1`** (explaining WHY `d mod L'` creates ZERO new locks!);
   - `universal_unlocked_3d_primitivity_and_exponential_spectral_gap`: Unconditional `3D` primitivity,
     exponential `3D` mixing `‖P^t F‖_∞ ≤ C · θ^t · ‖F‖_∞` (`θ < 1`) on `V_⊥^{(3D)}`, strict `3D` spectral
     gap `‖λ‖ < (p + 1)/p`, & exact `3D` peripheral rigidity for ALL `gcd(M, 2 p (p - 1)) = 1`,
     `IsUnit (c : ZMod M)`, and **ALL `L' ≥ 1`**;
   - `universal_3d_locked_zero_gap_obstruction_and_unique_collatz_dichotomy`: Sharp `3D` converse for BOTH
     `q ∣ (p - 1)` and `q ∣ c`, plus complete `3D` specialization to Collatz `3x + 1` (`B_3(1)`), `B_3(-5)`,
     `5x + 1`, and `7x + 1`!
5. **§5. Master Capstone**:
   `universal_3d_adelic_transfer_operator_odd_depth_closed_gap_and_scalar_quotient_collapse_master`.
-/

@[expose] public section

open scoped BigOperators Classical

namespace UniversalThreeDimensionalAdelicTransferOperatorOddDepthClosedGapAndScalarQuotientCollapse

/-! ## §0. Public Definitions & Core Arithmetic Helpers -/

/-- The unit `2 ∈ (ZMod p)ˣ` for any odd prime `p`. -/
def unitTwo3D (p : ℕ) [Fact (Nat.Prime p)] (hp_odd : p % 2 = 1) : (ZMod p)ˣ :=
  ZMod.unitOfCoprime 2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega))

/-- The unique odd-branching trigger residue `r_trig = 2⁻¹ ∈ (ZMod p)ˣ`. -/
def trigUnit3D (p : ℕ) [Fact (Nat.Prime p)] (hp_odd : p % 2 = 1) : (ZMod p)ˣ :=
  (unitTwo3D p hp_odd)⁻¹

/-- Exact additive character `e_K(t) = exp(2 π i · t.val / K)` on `ZMod K`. -/
noncomputable def charMod (K : ℕ) [NeZero K] (t : ZMod K) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t.val : ℂ) / (K : ℂ))

/-- Twisted `((p - 1) M) × ((p - 1) M)` Fourier-mode transfer operator `T_φ` on `(ZMod p)ˣ × ZMod M → ℂ`:
`(T_φ g)(u, n) = g(2u, 2n) + [u = 2⁻¹] · (φ / p) ∑_{u'} g(u', p⁻¹(2n - 1))`. -/
noncomputable def twistedModeOp (p M : ℕ) [Fact (Nat.Prime p)] [NeZero M]
    (hp_odd : p % 2 = 1) (hcoppM : Nat.Coprime p M) (φ : ℂ)
    (g : (ZMod p)ˣ × ZMod M → ℂ) (x : (ZMod p)ˣ × ZMod M) : ℂ :=
  let upInv : ZMod M := ((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ)
  g (unitTwo3D p hp_odd * x.1, 2 * x.2) +
    if x.1 = trigUnit3D p hp_odd then
      (φ / (p : ℂ)) * ∑ u' : (ZMod p)ˣ, g (u', upInv * (2 * x.2 - 1))
    else 0

/-- Collapsed `M × M` scalar transfer operator `C_φ` on `ZMod M → ℂ`:
`(C_φ S)(n) = S(2n) + (φ / p) S(p⁻¹(2n - 1))`. -/
noncomputable def scalarModeOp (p M : ℕ) [NeZero M] (hcoppM : Nat.Coprime p M) (φ : ℂ)
    (S : ZMod M → ℂ) (n : ZMod M) : ℂ :=
  let upInv : ZMod M := ((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ)
  S (2 * n) + (φ / (p : ℂ)) * S (upInv * (2 * n - 1))

/-- Exact `u`-sum quotient projection `Π_u : ((ZMod p)ˣ × ZMod M → ℂ) → (ZMod M → ℂ)`. -/
def uSumProj (p M : ℕ) [Fact (Nat.Prime p)] (g : (ZMod p)ˣ × ZMod M → ℂ) (n : ZMod M) : ℂ :=
  ∑ u : (ZMod p)ˣ, g (u, n)

/-- Twisted `(ℤ/pℤ)^×` odd-depth branching operator `G_p(ω)` on `(ZMod p)ˣ → ℂ`:
`(G_p(ω) f)(u) = f(2u) + [u = 2⁻¹] · (ω / p) ∑_{u'} f(u')`. -/
noncomputable def oddDepthBranchOp (p : ℕ) [Fact (Nat.Prime p)] (hp_odd : p % 2 = 1) (ω : ℂ)
    (f : (ZMod p)ˣ → ℂ) (u : (ZMod p)ˣ) : ℂ :=
  f (unitTwo3D p hp_odd * u) +
    if u = trigUnit3D p hp_odd then (ω / (p : ℂ)) * ∑ u' : (ZMod p)ˣ, f u' else 0

/-- Exact odd-depth `d(n) mod L'` transfer operator `M^{(d)}_{p, L'}` on `(ZMod p)ˣ × ZMod L' → ℂ`:
`(M^{(d)} f)(u, d) = f(2u, d) + [u = 2⁻¹] · (1 / p) ∑_{u'} f(u', d + 1)`. -/
noncomputable def oddDepthTransferOp (p L' : ℕ) [Fact (Nat.Prime p)] [NeZero L']
    (hp_odd : p % 2 = 1) (f : (ZMod p)ˣ × ZMod L' → ℂ) (x : (ZMod p)ˣ × ZMod L') : ℂ :=
  f (unitTwo3D p hp_odd * x.1, x.2) +
    if x.1 = trigUnit3D p hp_odd then
      ((1 : ℂ) / (p : ℂ)) * ∑ u' : (ZMod p)ˣ, f (u', x.2 + 1)
    else 0

/-- Odd-depth zero-mean subspace `V_⊥^{(d)} = {f : ∀ u, ∑_d f(u, d) = 0}`. -/
def IsOddDepthZeroMean (p L' : ℕ) [Fact (Nat.Prime p)] [NeZero L']
    (f : (ZMod p)ˣ × ZMod L' → ℂ) : Prop :=
  ∀ u : (ZMod p)ˣ, ∑ d : ZMod L', f (u, d) = 0

/-- Exact closed-form odd-depth `d(n) mod L'` spectral gap formula (`[JS3A]`):
`oddDepthGap p L' = max(p / (p + 1), sqrt(p^2 + 2p cos(2π / L') + 1) / (p + 1))`. -/
noncomputable def oddDepthGap (p L' : ℕ) : ℝ :=
  max ((p : ℝ) / ((p : ℝ) + 1))
    (Real.sqrt ((p : ℝ) ^ 2 + 2 * (p : ℝ) * Real.cos (2 * Real.pi / (L' : ℝ)) + 1) / ((p : ℝ) + 1))

/-- Exact closed-form nonnegative right Perron eigenvector `v_p(u)` on `(ZMod p)ˣ`:
`v_p(2^j) = ((p + 1) / p)^j` for `0 ≤ j < orderOf (2 : (ZMod p)ˣ)`, and `0` outside `⟨2⟩_p`. -/
noncomputable def perronWeight3D (p : ℕ) [Fact (Nat.Prime p)] (hp_odd : p % 2 = 1)
    (u : (ZMod p)ˣ) : ℝ :=
  if h : ∃ j < orderOf (unitTwo3D p hp_odd), (unitTwo3D p hp_odd) ^ j = u then
    (((p + 1 : ℝ) / (p : ℝ)) ^ (Nat.find h))
  else 0

/-- Exact `3D` `(n, z, d)` adelic backward-tree transfer operator `M^{(3D)}_{p, M, c, L'}` on
`(ZMod p)ˣ × ZMod M × ZMod M × ZMod L' → ℂ`:
`(M^{(3D)} F)(u, n, z, d) = F(2u, 2n, 2z, d) + [u = 2⁻¹] · (1 / p) ∑_{u'} F(u', p⁻¹(2n - 1), 2z + c, d + 1)`. -/
noncomputable def adelicTransferOp3D (p M L' : ℕ) (c : ℤ) [Fact (Nat.Prime p)] [NeZero M] [NeZero L']
    (hp_odd : p % 2 = 1) (hcoppM : Nat.Coprime p M)
    (F : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L' → ℂ)
    (x : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L') : ℂ :=
  let upInv : ZMod M := ((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ)
  F (unitTwo3D p hp_odd * x.1, 2 * x.2.1, 2 * x.2.2.1, x.2.2.2) +
    if x.1 = trigUnit3D p hp_odd then
      ((1 : ℂ) / (p : ℂ)) *
        ∑ u' : (ZMod p)ˣ, F (u', upInv * (2 * x.2.1 - 1), 2 * x.2.2.1 + (c : ZMod M), x.2.2.2 + 1)
    else 0

/-- `3D` zero-mean subspace `V_⊥^{(3D)} = {F : ∀ u, ∑ n, ∑ z, ∑ d, F (u, n, z, d) = 0}`. -/
def IsThreeDimZeroMean (p M L' : ℕ) [Fact (Nat.Prime p)] [NeZero M] [NeZero L']
    (F : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L' → ℂ) : Prop :=
  ∀ u : (ZMod p)ˣ, ∑ n : ZMod M, ∑ z : ZMod M, ∑ d : ZMod L', F (u, n, z, d) = 0

/-- Exact `L`-step joint `(z, d)`-Fourier monodromy `U^{(3D)}_{L, ξ, η} = T_{e_M(2^{L-1}cξ) e_{L'}(η)} ∘ ⋯ ∘ T_{e_M(cξ) e_{L'}(η)}`. -/
noncomputable def jointFourierMonodromy3D (p M L' : ℕ) (c : ℤ) [Fact (Nat.Prime p)] [NeZero M] [NeZero L']
    (hp_odd : p % 2 = 1) (hcoppM : Nat.Coprime p M) :
    ℕ → ZMod M → ZMod L' → ((ZMod p)ˣ × ZMod M → ℂ) → ((ZMod p)ˣ × ZMod M → ℂ)
  | 0, _, _, g => g
  | L + 1, ξ, η, g =>
      twistedModeOp p M hp_odd hcoppM
        (charMod M ((c : ZMod M) * ((2 : ZMod M) ^ L * ξ)) * charMod L' η)
        (jointFourierMonodromy3D p M L' c hp_odd hcoppM L ξ η g)

/-- Exact `3D` tower pullback from level `(dM, dL)` to `(M, L')` (`dM ∣ M`, `dL ∣ L'`). -/
def towerPullback3D {p dM M dL L' : ℕ} (hdM : dM ∣ M) (hdL : dL ∣ L')
    (f : (ZMod p)ˣ × ZMod dM × ZMod dM × ZMod dL → ℂ)
    (x : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L') : ℂ :=
  f (x.1, ZMod.castHom hdM (ZMod dM) x.2.1, ZMod.castHom hdM (ZMod dM) x.2.2.1,
    ZMod.castHom hdL (ZMod dL) x.2.2.2)

/-- Exact `3D` fiber-average projector `avg_{dM, dL}` onto `Im(towerPullback3D hdM hdL)`. -/
noncomputable def towerFiberAvg3D {p dM M dL L' : ℕ} [NeZero M] [NeZero L']
    (hdM : dM ∣ M) (hdL : dL ∣ L')
    (F : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L' → ℂ)
    (x : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L') : ℂ :=
  let stepM : ℕ := M / dM
  let stepL : ℕ := L' / dL
  ((1 : ℂ) / (((stepM : ℂ) ^ 2) * (stepL : ℂ))) *
    ∑ n' ∈ Finset.univ.filter (fun t : ZMod M => ZMod.castHom hdM (ZMod dM) t = ZMod.castHom hdM (ZMod dM) x.2.1),
      ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => ZMod.castHom hdM (ZMod dM) t = ZMod.castHom hdM (ZMod dM) x.2.2.1),
        ∑ d' ∈ Finset.univ.filter (fun t : ZMod L' => ZMod.castHom hdL (ZMod dL) t = ZMod.castHom hdL (ZMod dL) x.2.2.2),
          F (x.1, n', z', d')

/-! ### Private Core Arithmetic & Spectral Helpers -/

private def markovPow_b16 {α : Type*} [Fintype α] [DecidableEq α] (Q : α → α → ℝ) : ℕ → α → α → ℝ
  | 0, x, y => if x = y then 1 else 0
  | k + 1, x, y => ∑ z : α, markovPow_b16 Q k x z * Q z y

private theorem charMod_add_b16 {K : ℕ} [NeZero K] (a b : ZMod K) :
    charMod K (a + b) = charMod K a * charMod K b := by
  have hK : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  have hKC : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  unfold charMod
  rw [← Complex.exp_add]
  have hval : (a + b).val = (a.val + b.val) % K := ZMod.val_add a b
  have hdiv : (a.val + b.val) % K + K * ((a.val + b.val) / K) = a.val + b.val := Nat.mod_add_div _ K
  set q : ℕ := (a.val + b.val) / K
  have hcast : ((a.val + b.val : ℕ) : ℂ) = (((a + b).val : ℕ) : ℂ) + (K : ℂ) * (q : ℂ) := by
    rw [hval]; exact_mod_cast hdiv.symm
  have hexp_diff :
      2 * Real.pi * Complex.I * (a.val : ℂ) / (K : ℂ) + 2 * Real.pi * Complex.I * (b.val : ℂ) / (K : ℂ) =
        2 * Real.pi * Complex.I * ((a + b).val : ℂ) / (K : ℂ) + (q : ℤ) * (2 * Real.pi * Complex.I) := by
    have h1 : (a.val : ℂ) + (b.val : ℂ) = ((a + b).val : ℂ) + (K : ℂ) * (q : ℂ) := by
      simpa [Nat.cast_add] using hcast
    calc 2 * Real.pi * Complex.I * (a.val : ℂ) / (K : ℂ) + 2 * Real.pi * Complex.I * (b.val : ℂ) / (K : ℂ)
        = 2 * Real.pi * Complex.I * ((a.val : ℂ) + (b.val : ℂ)) / (K : ℂ) := by ring
      _ = 2 * Real.pi * Complex.I * (((a + b).val : ℂ) + (K : ℂ) * (q : ℂ)) / (K : ℂ) := by rw [h1]
      _ = 2 * Real.pi * Complex.I * ((a + b).val : ℂ) / (K : ℂ) + (q : ℤ) * (2 * Real.pi * Complex.I) := by
            push_cast; field_simp [hKC]
  rw [hexp_diff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem charMod_zero_b16 (K : ℕ) [NeZero K] : charMod K 0 = 1 := by
  unfold charMod; simp

private theorem charMod_ne_one_of_ne_zero_b16 {K : ℕ} [NeZero K] {t : ZMod K} (ht : t ≠ 0) :
    charMod K t ≠ 1 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  have htpos : 0 < t.val := Nat.pos_of_ne_zero fun h0 => ht (by rw [← ZMod.natCast_zmod_val t, h0]; simp)
  have htlt : t.val < K := t.val_lt
  unfold charMod
  intro h1
  have harg : 2 * Real.pi * Complex.I * (t.val : ℂ) / (K : ℂ) =
      (((2 * Real.pi * (t.val : ℝ) / (K : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_eq_one_iff] at h1
  rcases h1 with ⟨n, hn⟩
  have hmul : (((2 * Real.pi * (t.val : ℝ) / (K : ℝ) : ℝ) : ℂ)) = (n : ℂ) * (2 * Real.pi : ℂ) := by
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    apply mul_right_cancel₀ hI
    calc (((2 * Real.pi * (t.val : ℝ) / (K : ℝ) : ℝ) : ℂ) * Complex.I)
        = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
      _ = ((n : ℂ) * (2 * Real.pi : ℂ)) * Complex.I := by ring
  have hR : 2 * Real.pi * (t.val : ℝ) / (K : ℝ) = (n : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.re hmul
    simpa using this
  have hpi : 0 < 2 * Real.pi := by positivity
  have hfrac : (t.val : ℝ) / (K : ℝ) = (n : ℝ) := by
    apply mul_left_cancel₀ (ne_of_gt hpi)
    calc (2 * Real.pi) * ((t.val : ℝ) / (K : ℝ))
        = 2 * Real.pi * (t.val : ℝ) / (K : ℝ) := by ring
      _ = (n : ℝ) * (2 * Real.pi) := hR
      _ = (2 * Real.pi) * (n : ℝ) := by ring
  have h0lt : (0 : ℝ) < (n : ℝ) := by rw [← hfrac]; exact div_pos (by exact_mod_cast htpos) hKpos
  have hlt1 : (n : ℝ) < 1 := by rw [← hfrac, div_lt_one hKpos]; exact_mod_cast htlt
  have hn_pos : 0 < n := by exact_mod_cast h0lt
  have hn_lt1 : n < 1 := by exact_mod_cast hlt1
  omega

private theorem charMod_sum_eq_b16 {K : ℕ} [NeZero K] (t : ZMod K) :
    (∑ η : ZMod K, charMod K (η * t)) = if t = 0 then (K : ℂ) else 0 := by
  by_cases ht : t = 0
  · subst ht
    simp only [mul_zero, charMod_zero_b16, Finset.sum_const, Finset.card_univ, ZMod.card K,
      nsmul_eq_mul, mul_one, ↓reduceIte]
  · simp only [ht, ↓reduceIte]
    have hne : charMod K t - 1 ≠ 0 := sub_ne_zero.mpr (charMod_ne_one_of_ne_zero_b16 ht)
    apply mul_left_cancel₀ hne
    rw [mul_zero, sub_mul, one_mul, Finset.mul_sum]
    have hshift : (∑ η : ZMod K, charMod K t * charMod K (η * t)) = ∑ η : ZMod K, charMod K (η * t) := by
      have h1 : ∀ η : ZMod K, charMod K t * charMod K (η * t) = charMod K ((η + 1) * t) := fun η => by
        rw [← charMod_add_b16]; congr 1; ring
      simp_rw [h1]
      exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod K)) _ _ (fun _ => rfl)
    rw [hshift, sub_self]

private theorem charMod_neg_mul_b16 {K : ℕ} [NeZero K] (a b : ZMod K) :
    charMod K (a + b) * charMod K (-b) = charMod K a := by
  rw [← charMod_add_b16]; simp

private theorem unitTwo3D_order_ge_two_b16 {p : ℕ} [Fact (Nat.Prime p)] (_hp3 : 3 ≤ p)
    (hp_odd : p % 2 = 1) : 2 ≤ orderOf (unitTwo3D p hp_odd) := by
  have hp : Nat.Prime p := Fact.out
  have hfin : IsOfFinOrder (unitTwo3D p hp_odd) := isOfFinOrder_of_finite _
  have hpos : 0 < orderOf (unitTwo3D p hp_odd) := orderOf_pos_iff.mpr hfin
  by_contra hlt
  have h1 : orderOf (unitTwo3D p hp_odd) = 1 := by omega
  have heq1 : unitTwo3D p hp_odd = 1 := orderOf_eq_one_iff.mp h1
  have hval : ((unitTwo3D p hp_odd : (ZMod p)ˣ) : ZMod p) = 1 := congrArg Units.val heq1
  have h2eq1 : (2 : ZMod p) = 1 := by simpa [unitTwo3D] using hval
  have h10 : (1 : ZMod p) = 0 := by
    have hsub : (2 : ZMod p) - 1 = 0 := sub_eq_zero.mpr h2eq1
    have h21 : (2 : ZMod p) - 1 = 1 := by ring
    exact h21.symm.trans hsub
  exact one_ne_zero h10

private theorem trigUnit3D_eq_pow_b16 {p : ℕ} [Fact (Nat.Prime p)] (hp3 : 3 ≤ p)
    (hp_odd : p % 2 = 1) :
    trigUnit3D p hp_odd = (unitTwo3D p hp_odd) ^ (orderOf (unitTwo3D p hp_odd) - 1) := by
  have hge2 := unitTwo3D_order_ge_two_b16 hp3 hp_odd
  apply mul_left_cancel (a := unitTwo3D p hp_odd)
  rw [trigUnit3D, mul_inv_cancel, ← pow_succ', show orderOf (unitTwo3D p hp_odd) - 1 + 1 = orderOf (unitTwo3D p hp_odd) by omega,
    pow_orderOf_eq_one]

private theorem perronWeight3D_pow_b16 {p : ℕ} [Fact (Nat.Prime p)] (hp_odd : p % 2 = 1)
    {j : ℕ} (hj : j < orderOf (unitTwo3D p hp_odd)) :
    perronWeight3D p hp_odd ((unitTwo3D p hp_odd) ^ j) = (((p + 1 : ℝ) / (p : ℝ)) ^ j) := by
  have hex : ∃ k < orderOf (unitTwo3D p hp_odd), (unitTwo3D p hp_odd) ^ k = (unitTwo3D p hp_odd) ^ j :=
    ⟨j, hj, rfl⟩
  unfold perronWeight3D
  simp only [hex, ↓reduceDIte]
  have hspec := Nat.find_spec hex
  have hle : Nat.find hex ≤ j := Nat.find_min' hex ⟨hj, rfl⟩
  have hEq : Nat.find hex = j := by
    by_contra hne
    have hlt : Nat.find hex < j := lt_of_le_of_ne hle hne
    have hpow : (unitTwo3D p hp_odd) ^ (j - Nat.find hex) = 1 := by
      apply mul_left_cancel (a := (unitTwo3D p hp_odd) ^ Nat.find hex)
      rw [← pow_add, show Nat.find hex + (j - Nat.find hex) = j by omega, mul_one, hspec.2]
    have hge := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hpow)
    omega
  rw [hEq]

private theorem perronWeight3D_nonneg_b16 {p : ℕ} [Fact (Nat.Prime p)] (hp_odd : p % 2 = 1)
    (u : (ZMod p)ˣ) : 0 ≤ perronWeight3D p hp_odd u := by
  unfold perronWeight3D
  split_ifs
  · positivity
  · exact le_refl 0

private theorem perronWeight3D_pos_iff_b16 {p : ℕ} [Fact (Nat.Prime p)] (hp_odd : p % 2 = 1)
    (u : (ZMod p)ˣ) :
    0 < perronWeight3D p hp_odd u ↔ u ∈ Subgroup.zpowers (unitTwo3D p hp_odd) := by
  have hp : Nat.Prime p := Fact.out
  have hfin : IsOfFinOrder (unitTwo3D p hp_odd) := isOfFinOrder_of_finite _
  have hord_pos : 0 < orderOf (unitTwo3D p hp_odd) := orderOf_pos_iff.mpr hfin
  have hiff : (∃ j < orderOf (unitTwo3D p hp_odd), (unitTwo3D p hp_odd) ^ j = u) ↔
      u ∈ Subgroup.zpowers (unitTwo3D p hp_odd) := by
    constructor
    · rintro ⟨j, _, rfl⟩; exact ⟨(j : ℤ), by simp⟩
    · rintro ⟨k, rfl⟩
      set d : ℕ := orderOf (unitTwo3D p hp_odd)
      have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hord_pos
      set r : ℤ := k % (d : ℤ)
      have hr_nn : 0 ≤ r := Int.emod_nonneg k (ne_of_gt hdZ)
      have hr_lt : r < (d : ℤ) := Int.emod_lt_of_pos k hdZ
      refine ⟨r.toNat, by omega, ?_⟩
      have hk_split : k = (d : ℤ) * (k / (d : ℤ)) + r := (Int.mul_ediv_add_emod k (d : ℤ)).symm
      have hr_nat : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr_nn
      change (unitTwo3D p hp_odd) ^ (r.toNat : ℕ) = (unitTwo3D p hp_odd) ^ k
      rw [← zpow_natCast, hr_nat, hk_split, zpow_add, zpow_mul, zpow_natCast,
        pow_orderOf_eq_one, one_zpow, one_mul]
  unfold perronWeight3D
  split_ifs with h
  · constructor
    · intro _; exact hiff.mp h
    · intro _
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      exact pow_pos (div_pos (by linarith) hp_pos) _
  · constructor
    · intro h0; exact absurd h0 (lt_irrefl 0)
    · intro hmem; exact absurd (hiff.mpr hmem) h

private theorem twistedWeight_eig_b16 {p : ℕ} [Fact (Nat.Prime p)] (hp3 : 3 ≤ p)
    (hp_odd : p % 2 = 1) (ω : ℂ) (hω : ω ≠ 0) :
    let g := unitTwo3D p hp_odd
    let d := orderOf g
    let v : (ZMod p)ˣ → ℂ := fun u =>
      if h : ∃ j < d, g ^ j = u then (1 + ω / (p : ℂ)) ^ (Nat.find h) else 0
    v 1 = 1 ∧ ∀ u : (ZMod p)ˣ, oddDepthBranchOp p hp_odd ω v u = (1 + ω / (p : ℂ)) * v u := by
  dsimp only
  have hp : Nat.Prime p := Fact.out
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  set g : (ZMod p)ˣ := unitTwo3D p hp_odd
  set d : ℕ := orderOf g
  have hge2 : 2 ≤ d := unitTwo3D_order_ge_two_b16 hp3 hp_odd
  let v : (ZMod p)ˣ → ℂ := fun u =>
    if h : ∃ j < d, g ^ j = u then (1 + ω / (p : ℂ)) ^ (Nat.find h) else 0
  have hv_pow : ∀ {j : ℕ}, j < d → v (g ^ j) = (1 + ω / (p : ℂ)) ^ j := by
    intro j hj
    have hex : ∃ k < d, g ^ k = g ^ j := ⟨j, hj, rfl⟩
    dsimp only [v]; simp only [hex, ↓reduceDIte]
    have hspec := Nat.find_spec hex
    have hle : Nat.find hex ≤ j := Nat.find_min' hex ⟨hj, rfl⟩
    have hEq : Nat.find hex = j := by
      by_contra hne
      have hlt : Nat.find hex < j := lt_of_le_of_ne hle hne
      have hpow : g ^ (j - Nat.find hex) = 1 := by
        apply mul_left_cancel (a := g ^ Nat.find hex)
        rw [← pow_add, show Nat.find hex + (j - Nat.find hex) = j by omega, mul_one, hspec.2]
      have hge := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hpow)
      omega
    rw [hEq]
  have hv1 : v 1 = 1 := by
    have h := hv_pow (j := 0) (by omega)
    simpa using h
  have hsum_v : (∑ u : (ZMod p)ˣ, v u) = ((p : ℂ) / ω) * ((1 + ω / (p : ℂ)) ^ d - 1) := by
    set S : Finset (ZMod p)ˣ := (Finset.range d).image (fun j => g ^ j)
    have hsub : ∑ u : (ZMod p)ˣ, v u = ∑ u ∈ S, v u := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro u _ hu_not
      have hno : ¬ ∃ j < d, g ^ j = u := by
        rintro ⟨j, hj, rfl⟩
        exact hu_not (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)
      dsimp only [v]; simp only [hno, ↓reduceDIte]
    have hinj : Set.InjOn (fun j => g ^ j) (Finset.range d : Set ℕ) := by
      intro a ha b hb heq
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      dsimp only at heq
      rcases le_total a b with hle | hle
      · by_contra hne
        have hpow : g ^ (b - a) = 1 := by
          apply mul_left_cancel (a := g ^ a)
          rw [← pow_add, show a + (b - a) = b by omega, mul_one, heq]
        have hge := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hpow)
        omega
      · by_contra hne
        have hpow : g ^ (a - b) = 1 := by
          apply mul_left_cancel (a := g ^ b)
          rw [← pow_add, show b + (a - b) = a by omega, mul_one, heq.symm]
        have hge := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hpow)
        omega
    rw [hsub, Finset.sum_image hinj]
    have hcongr : ∑ j ∈ Finset.range d, v (g ^ j) = ∑ j ∈ Finset.range d, (1 + ω / (p : ℂ)) ^ j :=
      Finset.sum_congr rfl fun j hj => hv_pow (Finset.mem_range.mp hj)
    rw [hcongr]
    have hgeom : ∀ k : ℕ, ∑ j ∈ Finset.range k, (1 + ω / (p : ℂ)) ^ j =
        ((p : ℂ) / ω) * ((1 + ω / (p : ℂ)) ^ k - 1) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        field_simp [hpC, hω]; ring
    exact hgeom d
  refine ⟨hv1, ?_⟩
  intro u
  unfold oddDepthBranchOp
  by_cases hex : ∃ j < d, g ^ j = u
  · rcases hex with ⟨j, hj, rfl⟩
    by_cases hlast : j = d - 1
    · subst hlast
      have htrig : g ^ (d - 1) = trigUnit3D p hp_odd := (trigUnit3D_eq_pow_b16 hp3 hp_odd).symm
      have hite : (if g ^ (d - 1) = trigUnit3D p hp_odd then (ω / (p : ℂ)) * ∑ u', v u' else 0) =
          (ω / (p : ℂ)) * ∑ u', v u' := by simp [htrig]
      rw [hite]
      have h2u : g * g ^ (d - 1) = g ^ 0 := by
        rw [← pow_succ', show d - 1 + 1 = d by omega, pow_orderOf_eq_one, pow_zero]
      change v (g * g ^ (d - 1)) + ω / (p : ℂ) * ∑ u', v u' = (1 + ω / (p : ℂ)) * v (g ^ (d - 1))
      rw [h2u, hv_pow (by omega : 0 < d), pow_zero, hsum_v, hv_pow hj]
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
      field_simp [hpC, hω]; ring
    · have hj1 : j + 1 < d := by omega
      have hntrig : g ^ j ≠ trigUnit3D p hp_odd := by
        rw [trigUnit3D_eq_pow_b16 hp3 hp_odd]
        intro heq
        have hpow : g ^ (d - 1 - j) = 1 := by
          apply mul_left_cancel (a := g ^ j)
          rw [← pow_add, show j + (d - 1 - j) = d - 1 by omega, mul_one, heq]
        have hge := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hpow)
        omega
      simp only [hntrig, ↓reduceIte, add_zero]
      change v (g * g ^ j) = (1 + ω / (p : ℂ)) * v (g ^ j)
      rw [← pow_succ', hv_pow hj1, hv_pow hj, pow_succ']
  · have hv0 : v u = 0 := by dsimp only [v]; simp only [hex, ↓reduceDIte]
    have h2no : ¬ ∃ j < d, g ^ j = g * u := by
      rintro ⟨j, hj, hju⟩
      apply hex
      by_cases hj0 : j = 0
      · subst hj0
        refine ⟨d - 1, by omega, ?_⟩
        apply mul_left_cancel (a := g)
        rw [← pow_succ', show d - 1 + 1 = d by omega, pow_orderOf_eq_one, ← hju, pow_zero]
      · refine ⟨j - 1, by omega, ?_⟩
        apply mul_left_cancel (a := g)
        rw [← pow_succ', show j - 1 + 1 = j by omega, hju]
    have hv20 : v (g * u) = 0 := by dsimp only [v]; simp only [h2no, ↓reduceDIte]
    have hntrig : u ≠ trigUnit3D p hp_odd := by
      intro heq; apply hex; exact ⟨d - 1, by omega, (trigUnit3D_eq_pow_b16 hp3 hp_odd).symm.trans heq.symm⟩
    simp only [hntrig, ↓reduceIte, add_zero]
    change v (g * u) = (1 + ω / (p : ℂ)) * v u
    rw [hv0, hv20, mul_zero]

private theorem floorUnitEig_b16 {p : ℕ} [Fact (Nat.Prime p)] (hp3 : 3 ≤ p)
    (hp_odd : p % 2 = 1) :
    ∃ (ω2 : ℂ) (g0 : (ZMod p)ˣ → ℂ),
      ‖ω2‖ = 1 ∧ g0 1 = 1 ∧ (∑ u : (ZMod p)ˣ, g0 u = 0) ∧
      (∀ u : (ZMod p)ˣ, g0 (unitTwo3D p hp_odd * u) = ω2 * g0 u) := by
  set g : (ZMod p)ˣ := unitTwo3D p hp_odd
  set d : ℕ := orderOf g
  have hge2 : 2 ≤ d := unitTwo3D_order_ge_two_b16 hp3 hp_odd
  have : NeZero d := ⟨by omega⟩
  set ω2 : ℂ := charMod d (1 : ZMod d)
  have hω2_norm : ‖ω2‖ = 1 := by
    dsimp only [ω2, charMod]
    have harg : 2 * Real.pi * Complex.I * (((1 : ZMod d).val : ℕ) : ℂ) / (d : ℂ) =
        (((2 * Real.pi * (((1 : ZMod d).val : ℕ) : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hω2_ne1 : ω2 ≠ 1 := by
    apply charMod_ne_one_of_ne_zero_b16
    intro h0
    have h1 : ((1 : ℕ) : ZMod d) = 0 := by simpa using h0
    have hdvd : d ∣ 1 := (ZMod.natCast_eq_zero_iff 1 d).mp h1
    exact absurd (Nat.le_of_dvd (by decide) hdvd) (by omega)
  have hω2_pow : ω2 ^ d = 1 := by
    have hpow : ∀ k : ℕ, ω2 ^ k = charMod d (k : ZMod d) := by
      intro k; induction k with
      | zero => simp [charMod_zero_b16]
      | succ k ih => rw [pow_succ, ih, ← charMod_add_b16]; push_cast; rfl
    rw [hpow, ZMod.natCast_self, charMod_zero_b16]
  let g0 : (ZMod p)ˣ → ℂ := fun u =>
    if h : ∃ j < d, g ^ j = u then ω2 ^ (Nat.find h) else 0
  have hg0_pow : ∀ {j : ℕ}, j < d → g0 (g ^ j) = ω2 ^ j := by
    intro j hj
    have hex : ∃ k < d, g ^ k = g ^ j := ⟨j, hj, rfl⟩
    dsimp only [g0]; simp only [hex, ↓reduceDIte]
    have hspec := Nat.find_spec hex
    have hle : Nat.find hex ≤ j := Nat.find_min' hex ⟨hj, rfl⟩
    have hEq : Nat.find hex = j := by
      by_contra hne
      have hlt : Nat.find hex < j := lt_of_le_of_ne hle hne
      have hpow : g ^ (j - Nat.find hex) = 1 := by
        apply mul_left_cancel (a := g ^ Nat.find hex)
        rw [← pow_add, show Nat.find hex + (j - Nat.find hex) = j by omega, mul_one, hspec.2]
      have hge := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hpow)
      omega
    rw [hEq]
  refine ⟨ω2, g0, hω2_norm, ?_, ?_, ?_⟩
  · simpa using hg0_pow (j := 0) (by omega)
  · set S : Finset (ZMod p)ˣ := (Finset.range d).image (fun j => g ^ j)
    have hsub : ∑ u : (ZMod p)ˣ, g0 u = ∑ u ∈ S, g0 u := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro u _ hu_not
      have hno : ¬ ∃ j < d, g ^ j = u := by
        rintro ⟨j, hj, rfl⟩
        exact hu_not (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)
      dsimp only [g0]; simp only [hno, ↓reduceDIte]
    have hinj : Set.InjOn (fun j => g ^ j) (Finset.range d : Set ℕ) := by
      intro a ha b hb heq
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      dsimp only at heq
      rcases le_total a b with hle | hle
      · by_contra hne
        have hpow : g ^ (b - a) = 1 := by
          apply mul_left_cancel (a := g ^ a)
          rw [← pow_add, show a + (b - a) = b by omega, mul_one, heq]
        have hge := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hpow)
        omega
      · by_contra hne
        have hpow : g ^ (a - b) = 1 := by
          apply mul_left_cancel (a := g ^ b)
          rw [← pow_add, show b + (a - b) = a by omega, mul_one, heq.symm]
        have hge := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hpow)
        omega
    rw [hsub, Finset.sum_image hinj]
    have hcongr : ∑ j ∈ Finset.range d, g0 (g ^ j) = ∑ j ∈ Finset.range d, ω2 ^ j :=
      Finset.sum_congr rfl fun j hj => hg0_pow (Finset.mem_range.mp hj)
    rw [hcongr]
    apply mul_left_cancel₀ (sub_ne_zero.mpr hω2_ne1)
    rw [mul_zero, mul_comm, geom_sum_mul, hω2_pow, sub_self]
  · intro u
    by_cases hex : ∃ j < d, g ^ j = u
    · rcases hex with ⟨j, hj, rfl⟩
      by_cases hlast : j = d - 1
      · subst hlast
        have h2u : g * g ^ (d - 1) = g ^ 0 := by
          rw [← pow_succ', show d - 1 + 1 = d by omega, pow_orderOf_eq_one, pow_zero]
        change g0 (g * g ^ (d - 1)) = ω2 * g0 (g ^ (d - 1))
        rw [h2u, hg0_pow (by omega : 0 < d), pow_zero, hg0_pow hj, ← pow_succ',
          show d - 1 + 1 = d by omega, hω2_pow]
      · have hj1 : j + 1 < d := by omega
        change g0 (g * g ^ j) = ω2 * g0 (g ^ j)
        rw [← pow_succ', hg0_pow hj1, hg0_pow hj, pow_succ']
    · have h0 : g0 u = 0 := by dsimp only [g0]; simp only [hex, ↓reduceDIte]
      have h2no : ¬ ∃ j < d, g ^ j = g * u := by
        rintro ⟨j, hj, hju⟩
        apply hex
        by_cases hj0 : j = 0
        · subst hj0
          refine ⟨d - 1, by omega, ?_⟩
          apply mul_left_cancel (a := g)
          rw [← pow_succ', show d - 1 + 1 = d by omega, pow_orderOf_eq_one, ← hju, pow_zero]
        · refine ⟨j - 1, by omega, ?_⟩
          apply mul_left_cancel (a := g)
          rw [← pow_succ', show j - 1 + 1 = j by omega, hju]
      have h20 : g0 (g * u) = 0 := by dsimp only [g0]; simp only [h2no, ↓reduceDIte]
      change g0 (g * u) = ω2 * g0 u
      rw [h0, h20, mul_zero]

private theorem equiv_D3_zmod_b16 {M L' : ℕ} [NeZero M] [NeZero L'] (hcop2M : Nat.Coprime 2 M) :
    ∃ e : ZMod M × ZMod M × ZMod L' ≃ ZMod M × ZMod M × ZMod L',
      ∀ s, e s = (2 * s.1, 2 * s.2.1, s.2.2) := by
  let u2 : (ZMod M)ˣ := ZMod.unitOfCoprime 2 hcop2M
  have hu2_val : (u2 : ZMod M) = 2 := by simp [u2]
  refine ⟨{
    toFun := fun s => (2 * s.1, 2 * s.2.1, s.2.2)
    invFun := fun s => ((u2⁻¹ : (ZMod M)ˣ) * s.1, (u2⁻¹ : (ZMod M)ˣ) * s.2.1, s.2.2)
    left_inv := fun ⟨a, b, d⟩ => by
      dsimp only
      simp only [← hu2_val]
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · dsimp only; rw [← mul_assoc, Units.inv_mul, one_mul]
      · dsimp only; rw [← mul_assoc, Units.inv_mul, one_mul]
    right_inv := fun ⟨a, b, d⟩ => by
      dsimp only
      simp only [← hu2_val]
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · dsimp only; rw [← mul_assoc, Units.mul_inv, one_mul]
      · dsimp only; rw [← mul_assoc, Units.mul_inv, one_mul]
  }, fun _ => rfl⟩

private theorem equiv_R3_zmod_b16 {p M L' : ℕ} (c : ℤ) [NeZero M] [NeZero L']
    (hcop2M : Nat.Coprime 2 M) (hcoppM : Nat.Coprime p M) :
    ∃ e : ZMod M × ZMod M × ZMod L' ≃ ZMod M × ZMod M × ZMod L',
      ∀ s, e s = (((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) * (2 * s.1 - 1),
        2 * s.2.1 + (c : ZMod M), s.2.2 + 1) := by
  let u2 : (ZMod M)ˣ := ZMod.unitOfCoprime 2 hcop2M
  let up : (ZMod M)ˣ := ZMod.unitOfCoprime p hcoppM
  have hu2_val : (u2 : ZMod M) = 2 := by simp [u2]
  refine ⟨{
    toFun := fun s => ((up⁻¹ : (ZMod M)ˣ) * (2 * s.1 - 1), 2 * s.2.1 + (c : ZMod M), s.2.2 + 1)
    invFun := fun s => ((u2⁻¹ : (ZMod M)ˣ) * ((up : ZMod M) * s.1 + 1),
      (u2⁻¹ : (ZMod M)ˣ) * (s.2.1 - (c : ZMod M)), s.2.2 - 1)
    left_inv := fun ⟨a, b, d⟩ => by
      refine Prod.ext ?_ (Prod.ext ?_ (by ring))
      · calc ((u2⁻¹ : (ZMod M)ˣ) : ZMod M) * ((up : ZMod M) * (((up⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * a - 1)) + 1)
            = ((u2⁻¹ : (ZMod M)ˣ) : ZMod M) * ((((up : ZMod M) * ((up⁻¹ : (ZMod M)ˣ) : ZMod M)) * (2 * a - 1)) + 1) := by ring
          _ = ((u2⁻¹ : (ZMod M)ˣ) : ZMod M) * ((u2 : ZMod M) * a) := by rw [Units.mul_inv, one_mul, hu2_val]; ring
          _ = a := by rw [← mul_assoc, Units.inv_mul, one_mul]
      · calc ((u2⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * b + (c : ZMod M) - (c : ZMod M))
            = ((u2⁻¹ : (ZMod M)ˣ) : ZMod M) * ((u2 : ZMod M) * b) := by rw [hu2_val]; ring
          _ = b := by rw [← mul_assoc, Units.inv_mul, one_mul]
    right_inv := fun ⟨a, b, d⟩ => by
      refine Prod.ext ?_ (Prod.ext ?_ (by ring))
      · calc ((up⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * (((u2⁻¹ : (ZMod M)ˣ) : ZMod M) * ((up : ZMod M) * a + 1)) - 1)
            = ((up⁻¹ : (ZMod M)ˣ) : ZMod M) * ((((u2 : ZMod M) * ((u2⁻¹ : (ZMod M)ˣ) : ZMod M)) * ((up : ZMod M) * a + 1)) - 1) := by
                rw [hu2_val]; ring
          _ = (((up⁻¹ : (ZMod M)ˣ) : ZMod M) * (up : ZMod M)) * a := by rw [Units.mul_inv, one_mul]; ring
          _ = a := by rw [Units.inv_mul, one_mul]
      · calc 2 * (((u2⁻¹ : (ZMod M)ˣ) : ZMod M) * (b - (c : ZMod M))) + (c : ZMod M)
            = ((u2 : ZMod M) * ((u2⁻¹ : (ZMod M)ˣ) : ZMod M)) * (b - (c : ZMod M)) + (c : ZMod M) := by
                rw [hu2_val]; ring
          _ = b := by rw [Units.mul_inv, one_mul]; ring
  }, fun _ => rfl⟩

private theorem zmod_castHom_fiber_card_b16 {d M : ℕ} [NeZero d] [NeZero M] (hdM : d ∣ M)
    (a : ZMod d) :
    (Finset.univ.filter (fun t : ZMod M => ZMod.castHom hdM (ZMod d) t = a)).card = M / d := by
  set step : ℕ := M / d
  have hM_eq : d * step = M := Nat.mul_div_cancel' hdM
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  let emb : ℕ → ZMod M := fun j => ((a.val + d * j : ℕ) : ZMod M)
  have hEq : Finset.univ.filter (fun t : ZMod M => ZMod.castHom hdM (ZMod d) t = a) =
      (Finset.range step).image emb := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ht
      have hmod : t.val % d = a.val := by
        have h1 : (t.val : ZMod d) = (a.val : ZMod d) := by
          calc (t.val : ZMod d) = ZMod.castHom hdM (ZMod d) (t.val : ZMod M) := (map_natCast _ _).symm
            _ = ZMod.castHom hdM (ZMod d) t := by rw [ZMod.natCast_zmod_val]
            _ = a := ht
            _ = (a.val : ZMod d) := (ZMod.natCast_zmod_val a).symm
        have h2 := (ZMod.natCast_eq_natCast_iff t.val a.val d).mp h1
        rwa [Nat.ModEq, Nat.mod_eq_of_lt a.val_lt] at h2
      refine ⟨t.val / d, ?_, ?_⟩
      · have hlt : t.val < d * step := by rw [hM_eq]; exact t.val_lt
        exact Nat.div_lt_of_lt_mul hlt
      · dsimp only [emb]
        have hrecon : a.val + d * (t.val / d) = t.val := by
          have := Nat.mod_add_div t.val d; omega
        rw [hrecon, ZMod.natCast_zmod_val]
    · rintro ⟨j, _, rfl⟩
      dsimp only [emb]
      rw [map_natCast]; push_cast
      rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
  rw [hEq, Finset.card_image_of_injOn, Finset.card_range]
  intro j1 hj1 j2 hj2 heq
  simp only [Finset.coe_range, Set.mem_Iio] at hj1 hj2
  have hlt1 : a.val + d * j1 < M := by
    have h1 : d * (j1 + 1) ≤ d * step := Nat.mul_le_mul_left d hj1
    rw [hM_eq, mul_add, mul_one] at h1
    have := a.val_lt; omega
  have hlt2 : a.val + d * j2 < M := by
    have h1 : d * (j2 + 1) ≤ d * step := Nat.mul_le_mul_left d hj2
    rw [hM_eq, mul_add, mul_one] at h1
    have := a.val_lt; omega
  have hv := congrArg ZMod.val heq
  dsimp only [emb] at hv
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
  exact Nat.eq_of_mul_eq_mul_left hd_pos (by omega)

private theorem bernoulli_linear_decay_b16 {ρ θ : ℝ} (hρ0 : 0 ≤ ρ) (hρlt : ρ < θ) (t : ℕ) :
    (t : ℝ) * (θ - ρ) * ρ ^ (t - 1) ≤ θ ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    cases t with
    | zero => simp; linarith
    | succ t' =>
      have hsub : t' + 1 + 1 - 1 = t' + 1 := rfl
      have hsub' : t' + 1 - 1 = t' := rfl
      rw [hsub]
      rw [hsub'] at ih
      have hρ_le_θ : ρ ^ (t' + 1) ≤ θ ^ (t' + 1) := pow_le_pow_left₀ hρ0 (le_of_lt hρlt) _
      calc ((t' + 1 + 1 : ℕ) : ℝ) * (θ - ρ) * ρ ^ (t' + 1)
          = (((t' + 1 : ℕ) : ℝ) * (θ - ρ) * ρ ^ t') * ρ + (θ - ρ) * ρ ^ (t' + 1) := by
              push_cast; rw [pow_succ]; ring
        _ ≤ θ ^ (t' + 1) * ρ + (θ - ρ) * θ ^ (t' + 1) := by
              have h1 := mul_le_mul_of_nonneg_right ih hρ0
              have h2 := mul_le_mul_of_nonneg_left hρ_le_θ (by linarith : 0 ≤ θ - ρ)
              linarith
        _ = θ ^ (t' + 1 + 1) := by rw [pow_succ]; ring

private theorem rpow_div_decay_b16 {r : ℝ} {K0 : ℕ} (hr0 : 0 < r) (hr1 : r < 1) (hK0 : 1 ≤ K0) :
    let θ1 : ℝ := r ^ ((1 : ℝ) / (K0 : ℝ))
    0 < θ1 ∧ θ1 < 1 ∧ ∀ t : ℕ, r ^ (t / K0) ≤ (1 / r) * θ1 ^ t := by
  intro θ1
  have hK0R : (0 : ℝ) < (K0 : ℝ) := by exact_mod_cast (by omega : 0 < K0)
  have hθ1_pos : 0 < θ1 := Real.rpow_pos_of_pos hr0 _
  have hθ1_lt1 : θ1 < 1 := Real.rpow_lt_one hr0.le hr1 (by positivity)
  have hθ1_pow : θ1 ^ K0 = r := by
    dsimp only [θ1]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le, one_div_mul_cancel (ne_of_gt hK0R), Real.rpow_one]
  refine ⟨hθ1_pos, hθ1_lt1, ?_⟩
  intro t
  have hle : t ≤ K0 * (t / K0) + K0 := by
    have hdiv := Nat.div_add_mod t K0
    have hmod := Nat.mod_lt t (by omega : 0 < K0)
    omega
  have hpow_le : θ1 ^ (K0 * (t / K0) + K0) ≤ θ1 ^ t :=
    pow_le_pow_of_le_one hθ1_pos.le hθ1_lt1.le hle
  have hlhs : r * r ^ (t / K0) = θ1 ^ (K0 * (t / K0) + K0) := by
    rw [pow_add, pow_mul, hθ1_pow]; ring
  have hmul : r * r ^ (t / K0) ≤ θ1 ^ t := hlhs.symm ▸ hpow_le
  have hinv : r⁻¹ * (r * r ^ (t / K0)) ≤ r⁻¹ * θ1 ^ t := mul_le_mul_of_nonneg_left hmul (by positivity)
  rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hr0), one_mul] at hinv
  simpa [one_div] using hinv

/-! ## §1 (`[JU3A]`): Exact `(p - 1) M → M` Scalar Quotient Collapse & Universal Spectral Floor `≥ p / (p + 1)` -/

/-- **§1 (`[JU3A]`): Exact `(p - 1) M → M` Scalar Quotient Collapse & Universal Spectral Floor**.
For **EVERY** odd prime `p ≥ 3`, **EVERY** `M ≥ 1` (`Nat.Coprime M (2 * p)`), and **EVERY** `φ : ℂ`:
1. **Exact `(p - 1) M → M` Scalar Intertwining**: `Π_u (T_φ g) = C_φ (Π_u g)`;
2. **Exact `V_0 = ker(Π_u)` Unitary Collapse**: If `Π_u g = 0`, then `(T_φ g)(u, n) = g(2u, 2n)`
   (independent of `φ`), `Π_u (T_φ g) = 0`, AND every eigenvalue `λ` on `V_0` satisfies **`‖λ‖ = 1`**;
3. **Complete Exact Spectrum Identity**: `λ` is an eigenvalue of `T_φ` if and only if EITHER `λ` is an
   eigenvalue of the `M × M` scalar operator `C_φ` OR `λ` is an eigenvalue of the pure shift `A_D` on `V_0`
   (necessarily `‖λ‖ = 1`)!
4. **Unconditional Universal Spectral Floor (`≥ p / (p + 1)`)**:
   - On `T_φ`: explicit nonzero `g_fl ∈ V_0` with `T_φ g_fl = ω_2 · g_fl` and `‖ω_2‖ = 1`;
   - On the full `3D` operator `M^{(3D)}_{p, M, c, L'}` (for EVERY `M ≥ 2`, `c : ℤ`, `L' ≥ 1`): explicit
     nonzero `F_fl` with `∀ u n d, ∑ z, F_fl (u, n, z, d) = 0` (hence `IsThreeDimZeroMean p M L' F_fl`)
     and `M^{(3D)} F_fl = ω_2 · F_fl` with **`‖ω_2‖ = 1`** (normalized modulus **EXACTLY `p / (p + 1)`**)! -/
theorem universal_scalar_quotient_collapse_and_spectral_floor {p M : ℕ}
    [Fact (Nat.Prime p)] [NeZero M] (hp3 : 3 ≤ p) (hp_odd : p % 2 = 1)
    (hcopM : Nat.Coprime M (2 * p)) (φ : ℂ) :
    let hcoppM : Nat.Coprime p M := (hcopM.coprime_dvd_right (dvd_mul_left p 2)).symm
    (∀ (g : (ZMod p)ˣ × ZMod M → ℂ) (n : ZMod M),
      uSumProj p M (twistedModeOp p M hp_odd hcoppM φ g) n = scalarModeOp p M hcoppM φ (uSumProj p M g) n) ∧
    (∀ (g : (ZMod p)ˣ × ZMod M → ℂ), (∀ n, uSumProj p M g n = 0) →
      (∀ x, twistedModeOp p M hp_odd hcoppM φ g x = g (unitTwo3D p hp_odd * x.1, 2 * x.2)) ∧
      (∀ n, uSumProj p M (twistedModeOp p M hp_odd hcoppM φ g) n = 0)) ∧
    (∀ (lam : ℂ),
      (∃ g : (ZMod p)ˣ × ZMod M → ℂ, (∃ x, g x ≠ 0) ∧ ∀ x, twistedModeOp p M hp_odd hcoppM φ g x = lam * g x) →
      (∃ S : ZMod M → ℂ, (∃ n, S n ≠ 0) ∧ ∀ n, scalarModeOp p M hcoppM φ S n = lam * S n) ∨ ‖lam‖ = 1) ∧
    (∀ (lam : ℂ),
      (∃ S : ZMod M → ℂ, (∃ n, S n ≠ 0) ∧ ∀ n, scalarModeOp p M hcoppM φ S n = lam * S n) →
      ∃ g : (ZMod p)ˣ × ZMod M → ℂ, (∃ x, g x ≠ 0) ∧ ∀ x, twistedModeOp p M hp_odd hcoppM φ g x = lam * g x) ∧
    (∃ (ω2 : ℂ) (g_fl : (ZMod p)ˣ × ZMod M → ℂ),
      ‖ω2‖ = 1 ∧ (∃ x, g_fl x ≠ 0) ∧ (∀ n, uSumProj p M g_fl n = 0) ∧
      ∀ x, twistedModeOp p M hp_odd hcoppM φ g_fl x = ω2 * g_fl x) ∧
    (2 ≤ M → ∀ (c : ℤ) (L' : ℕ) [NeZero L'],
      ∃ (ω2 : ℂ) (F_fl : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L' → ℂ),
        ‖ω2‖ = 1 ∧ (∃ x, F_fl x ≠ 0) ∧
        (∀ u n d, ∑ z : ZMod M, F_fl (u, n, z, d) = 0) ∧
        IsThreeDimZeroMean p M L' F_fl ∧
        ∀ x, adelicTransferOp3D p M L' c hp_odd hcoppM F_fl x = ω2 * F_fl x) := by
  dsimp only
  have hcop2M : Nat.Coprime 2 M := (hcopM.coprime_dvd_right (dvd_mul_right 2 p)).symm
  have hcoppM : Nat.Coprime p M := (hcopM.coprime_dvd_right (dvd_mul_left p 2)).symm
  -- Part 1: Exact intertwining `Π_u (T_φ g) = C_φ (Π_u g)`!
  have hInter : ∀ (g : (ZMod p)ˣ × ZMod M → ℂ) (n : ZMod M),
      uSumProj p M (twistedModeOp p M hp_odd hcoppM φ g) n = scalarModeOp p M hcoppM φ (uSumProj p M g) n := by
    intro g n
    unfold uSumProj twistedModeOp scalarModeOp
    rw [Finset.sum_add_distrib]
    congr 1
    · exact Fintype.sum_equiv (Equiv.mulLeft (unitTwo3D p hp_odd)) _ _ (fun _ => rfl)
    · simp
  -- Part 2: Exact `V_0 = ker(Π_u)` unitary collapse!
  have hV0 : ∀ (g : (ZMod p)ˣ × ZMod M → ℂ), (∀ n, uSumProj p M g n = 0) →
      (∀ x, twistedModeOp p M hp_odd hcoppM φ g x = g (unitTwo3D p hp_odd * x.1, 2 * x.2)) ∧
      (∀ n, uSumProj p M (twistedModeOp p M hp_odd hcoppM φ g) n = 0) := by
    intro g hg
    constructor
    · intro ⟨u, n⟩
      unfold twistedModeOp
      have hzero : ∑ u' : (ZMod p)ˣ, g (u', ((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) * (2 * n - 1)) = 0 :=
        hg _
      simp [hzero]
    · intro n
      rw [hInter]
      unfold scalarModeOp; dsimp only
      rw [hg, hg]; simp
  -- Part 3: Forward spectrum decomposition (`spec(T_φ) ⊆ spec(C_φ) ∪ {‖λ‖ = 1}`)!
  have hSpec_fwd : ∀ (lam : ℂ),
      (∃ g : (ZMod p)ˣ × ZMod M → ℂ, (∃ x, g x ≠ 0) ∧ ∀ x, twistedModeOp p M hp_odd hcoppM φ g x = lam * g x) →
      (∃ S : ZMod M → ℂ, (∃ n, S n ≠ 0) ∧ ∀ n, scalarModeOp p M hcoppM φ S n = lam * S n) ∨ ‖lam‖ = 1 := by
    rintro lam ⟨g, ⟨x0, hx0⟩, heig⟩
    by_cases hS : ∃ n : ZMod M, uSumProj p M g n ≠ 0
    · left
      refine ⟨uSumProj p M g, hS, fun n => ?_⟩
      rw [← hInter]
      unfold uSumProj
      simp_rw [heig, ← Finset.mul_sum]
    · right
      push Not at hS
      have hshift : ∀ x : (ZMod p)ˣ × ZMod M, g (unitTwo3D p hp_odd * x.1, 2 * x.2) = lam * g x := fun x => by
        rw [← (hV0 g hS).1 x, heig x]
      -- `A_D : (u, n) ↦ (2u, 2n)` is a finite permutation, so `A_D^K = id` forces `lam^K = 1` hence `‖lam‖ = 1`!
      let u2M : (ZMod M)ˣ := ZMod.unitOfCoprime 2 hcop2M
      have hu2M_val : (u2M : ZMod M) = 2 := by simp [u2M]
      let eAD : Equiv.Perm ((ZMod p)ˣ × ZMod M) :=
        { toFun := fun x => (unitTwo3D p hp_odd * x.1, 2 * x.2)
          invFun := fun x => ((unitTwo3D p hp_odd)⁻¹ * x.1, ((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * x.2)
          left_inv := fun ⟨u, n⟩ => Prod.ext (by simp) (by
            dsimp only; rw [← hu2M_val, ← mul_assoc, Units.inv_mul, one_mul])
          right_inv := fun ⟨u, n⟩ => Prod.ext (by simp) (by
            dsimp only; rw [← hu2M_val, ← mul_assoc, Units.mul_inv, one_mul]) }
      have hiter : ∀ k : ℕ, ∀ x, g ((eAD ^ k) x) = lam ^ k * g x := by
        intro k; induction k with
        | zero => intro x; simp
        | succ k ih =>
          intro x
          rw [pow_succ', Equiv.Perm.mul_apply]
          have h1 : g (eAD ((eAD ^ k) x)) = lam * g ((eAD ^ k) x) := hshift _
          rw [h1, ih x, pow_succ', mul_assoc]
      have hfin : IsOfFinOrder eAD := isOfFinOrder_of_finite eAD
      set K : ℕ := orderOf eAD
      have hKpos : 0 < K := orderOf_pos_iff.mpr hfin
      have hpow1 : lam ^ K = 1 := by
        have h := hiter K x0
        rw [pow_orderOf_eq_one, Equiv.Perm.one_apply] at h
        apply mul_right_cancel₀ hx0
        rw [one_mul, ← h]
      have hnorm_pow : ‖lam‖ ^ K = 1 := by
        rw [← norm_pow, hpow1, norm_one]
      have hnn : 0 ≤ ‖lam‖ := norm_nonneg lam
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpow_lt : ‖lam‖ ^ K < 1 := by
          calc ‖lam‖ ^ K < 1 ^ K := pow_lt_pow_left₀ hlt hnn (by omega)
            _ = 1 := one_pow K
        linarith
      · have hpow_gt : 1 < ‖lam‖ ^ K := by
          calc (1 : ℝ) = 1 ^ K := (one_pow K).symm
            _ < ‖lam‖ ^ K := pow_lt_pow_left₀ hgt (by norm_num) (by omega)
        linarith
  -- Part 4: Reverse inclusion `spec(C_φ) ⊆ spec(T_φ)` via finite-dimensional `injective ↔ surjective`!
  have hSpec_rev : ∀ (lam : ℂ),
      (∃ S : ZMod M → ℂ, (∃ n, S n ≠ 0) ∧ ∀ n, scalarModeOp p M hcoppM φ S n = lam * S n) →
      ∃ g : (ZMod p)ˣ × ZMod M → ℂ, (∃ x, g x ≠ 0) ∧ ∀ x, twistedModeOp p M hp_odd hcoppM φ g x = lam * g x := by
    rintro lam ⟨S, ⟨n0, hn0⟩, hSeig⟩
    let L_T : ((ZMod p)ˣ × ZMod M → ℂ) →ₗ[ℂ] ((ZMod p)ˣ × ZMod M → ℂ) :=
      { toFun := fun g x => twistedModeOp p M hp_odd hcoppM φ g x - lam * g x
        map_add' := fun g1 g2 => by
          funext x; unfold twistedModeOp
          by_cases hx : x.1 = trigUnit3D p hp_odd
          · simp [hx, Finset.sum_add_distrib]; ring
          · simp [hx]; ring
        map_smul' := fun a g => by
          funext x; unfold twistedModeOp; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          by_cases hx : x.1 = trigUnit3D p hp_odd
          · simp [hx, ← Finset.mul_sum]; ring
          · simp [hx]; ring }
    let L_C : (ZMod M → ℂ) →ₗ[ℂ] (ZMod M → ℂ) :=
      { toFun := fun f n => scalarModeOp p M hcoppM φ f n - lam * f n
        map_add' := fun f1 f2 => by funext n; unfold scalarModeOp; simp only [Pi.add_apply]; ring
        map_smul' := fun a f => by funext n; unfold scalarModeOp; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    have hnot_inj : ¬ Function.Injective L_T := by
      intro hinj
      have hsurj : Function.Surjective L_T := LinearMap.injective_iff_surjective.mp hinj
      have hLC_surj : Function.Surjective L_C := by
        intro target
        let lift : (ZMod p)ˣ × ZMod M → ℂ := fun x => if x.1 = 1 then target x.2 else 0
        have hlift_sum : uSumProj p M lift = target := by
          funext n; unfold uSumProj; dsimp only [lift]; simp
        obtain ⟨h, hh⟩ := hsurj lift
        refine ⟨uSumProj p M h, ?_⟩
        funext n
        have h1 : uSumProj p M (L_T h) n = L_C (uSumProj p M h) n := by
          change uSumProj p M (fun x => twistedModeOp p M hp_odd hcoppM φ h x - lam * h x) n =
            scalarModeOp p M hcoppM φ (uSumProj p M h) n - lam * uSumProj p M h n
          unfold uSumProj
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
          congr 1
          exact hInter h n
        rw [← h1, hh, hlift_sum]
      have hLC_inj : Function.Injective L_C := LinearMap.injective_iff_surjective.mpr hLC_surj
      have hS_ker : L_C S = L_C 0 := by
        funext n
        change scalarModeOp p M hcoppM φ S n - lam * S n = scalarModeOp p M hcoppM φ 0 n - lam * 0
        rw [hSeig n]; unfold scalarModeOp; simp
      have hS0 : S = 0 := hLC_inj hS_ker
      exact hn0 (congrFun hS0 n0)
    have hker_ne : ∃ g : (ZMod p)ˣ × ZMod M → ℂ, g ≠ 0 ∧ L_T g = 0 := by
      by_contra hnone
      push Not at hnone
      apply hnot_inj
      intro g1 g2 hEq
      have hsub : L_T (g1 - g2) = 0 := by rw [map_sub, hEq, sub_self]
      by_contra hne
      exact hnone (g1 - g2) (sub_ne_zero.mpr hne) hsub
    rcases hker_ne with ⟨g, hg_ne, hg_ker⟩
    have hex : ∃ x, g x ≠ 0 := by
      by_contra hall; push Not at hall; exact hg_ne (funext hall)
    refine ⟨g, hex, fun x => ?_⟩
    have h0 := congrFun hg_ker x
    change twistedModeOp p M hp_odd hcoppM φ g x - lam * g x = 0 at h0
    exact sub_eq_zero.mp h0
  -- Part 5: Explicit spectral floor eigenfunction on `T_φ` AND on full `3D` `M^{(3D)}`!
  obtain ⟨ω2, g0, hω2_norm, hg0_1, hg0_sum, hg0_mul⟩ := floorUnitEig_b16 hp3 hp_odd
  have hFloor_T : ∃ (ω2 : ℂ) (g_fl : (ZMod p)ˣ × ZMod M → ℂ),
      ‖ω2‖ = 1 ∧ (∃ x, g_fl x ≠ 0) ∧ (∀ n, uSumProj p M g_fl n = 0) ∧
      ∀ x, twistedModeOp p M hp_odd hcoppM φ g_fl x = ω2 * g_fl x := by
    let g_fl : (ZMod p)ˣ × ZMod M → ℂ := fun x => g0 x.1
    have hsum0 : ∀ n, uSumProj p M g_fl n = 0 := fun _ => hg0_sum
    refine ⟨ω2, g_fl, hω2_norm, ⟨(1, 0), by simp [g_fl, hg0_1]⟩, hsum0, fun x => ?_⟩
    rw [(hV0 g_fl hsum0).1 x]
    exact hg0_mul x.1
  have hFloor_3D : 2 ≤ M → ∀ (c : ℤ) (L' : ℕ) [NeZero L'],
      ∃ (ω2 : ℂ) (F_fl : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L' → ℂ),
        ‖ω2‖ = 1 ∧ (∃ x, F_fl x ≠ 0) ∧
        (∀ u n d, ∑ z : ZMod M, F_fl (u, n, z, d) = 0) ∧
        IsThreeDimZeroMean p M L' F_fl ∧
        ∀ x, adelicTransferOp3D p M L' c hp_odd hcoppM F_fl x = ω2 * F_fl x := by
    intro hM2 c L' _
    have hu2M : IsUnit (2 : ZMod M) := (ZMod.isUnit_iff_coprime 2 M).mpr hcop2M
    let ψ : ZMod M → ℂ := fun z => (if z = 0 then 1 else 0) - (1 : ℂ) / (M : ℂ)
    have hψ0 : ψ 0 ≠ 0 := by
      dsimp only [ψ]; simp only [↓reduceIte]
      have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      intro h0
      have h1 : (1 : ℂ) = 1 / (M : ℂ) := sub_eq_zero.mp h0
      have h2 : (M : ℂ) = 1 := by field_simp [hMC] at h1; exact h1
      have h3 : M = 1 := by exact_mod_cast h2
      omega
    have hψ_sum : ∑ z : ZMod M, ψ z = 0 := by
      dsimp only [ψ]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card M, nsmul_eq_mul]
      have h1 : ∑ z : ZMod M, (if z = 0 then (1 : ℂ) else 0) = 1 := by simp
      have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [h1]; field_simp [hMC]; ring
    have hψ_2 : ∀ z : ZMod M, ψ (2 * z) = ψ z := fun z => by
      dsimp only [ψ]; simp [hu2M.mul_right_eq_zero]
    let F_fl : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L' → ℂ := fun x => g0 x.1 * ψ x.2.2.1
    refine ⟨ω2, F_fl, hω2_norm, ⟨(1, 0, 0, 0), by dsimp only [F_fl]; rw [hg0_1, one_mul]; exact hψ0⟩, ?_, ?_, ?_⟩
    · intro u n d; dsimp only [F_fl]; rw [← Finset.mul_sum, hψ_sum, mul_zero]
    · intro u
      have hz0 : ∀ n : ZMod M, ∑ z : ZMod M, ∑ d : ZMod L', F_fl (u, n, z, d) = 0 := by
        intro n; rw [Finset.sum_comm]
        apply Finset.sum_eq_zero; intro d _
        dsimp only [F_fl]; rw [← Finset.mul_sum, hψ_sum, mul_zero]
      simp [hz0]
    · intro ⟨u, n, z, d⟩
      unfold adelicTransferOp3D
      dsimp only [F_fl]
      have hR0 : ∑ u' : (ZMod p)ˣ, g0 u' * ψ (2 * z + (c : ZMod M)) = 0 := by
        rw [← Finset.sum_mul, hg0_sum, zero_mul]
      rw [hR0, mul_zero, ite_self, add_zero, hg0_mul u, hψ_2 z]; ring
  exact ⟨hInter, hV0, hSpec_fwd, hSpec_rev, hFloor_T, hFloor_3D⟩

/-! ## §2 (`[JS3A]`): Exact Closed-Form Odd-Depth `d(n) mod L'` Spectrum & Spectral Gap Formula -/

/-- **§2 (`[JS3A]`): Exact Universal Closed-Form Odd-Depth `d(n) mod L'` Spectrum & Spectral Gap Theorem**.
For **EVERY** odd prime `p ≥ 3` and **EVERY** `L' ≥ 2`:
1. **Exact `d`-Fourier Diagonalization**: `M^{(d)}_{p, L'} (g ⊗ e_{L'}(η·)) = (G_p(e_{L'}(η)) g) ⊗ e_{L'}(η·)`;
2. **Complete Exact Spectrum of `G_p(ω)`**: Every eigenvalue `λ` of `G_p(ω)` satisfies `λ = 1 + ω / p ∨ ‖λ‖ = 1`,
   AND for every `ω ≠ 0`, `1 + ω / p` is explicitly attained by `v_{p, ω}(2^j) = (1 + ω / p)^j` on `⟨2⟩_p`;
3. **Strict Contraction**: `oddDepthGap p L' < 1`;
4. **EXACT CLOSED-FORM UPPER BOUND ON `V_⊥^{(d)}`**: For EVERY `λ : ℂ` and EVERY nonzero `f` with
   `IsOddDepthZeroMean p L' f` and `M^{(d)}_{p, L'} f = λ • f`:
   `‖λ‖ / (((p : ℝ) + 1) / (p : ℝ)) ≤ oddDepthGap p L'`;
5. **EXACT ATTAINMENT (SHARPNESS!)**: There exist `λ_max : ℂ` and nonzero `f_max` with
   `IsOddDepthZeroMean p L' f_max`, `M^{(d)}_{p, L'} f_max = λ_max • f_max`, AND
   `‖λ_max‖ / (((p : ℝ) + 1) / (p : ℝ)) = oddDepthGap p L'`;
6. **Exact `L' ∈ {2, 3}` Plateau vs `L' ≥ 4` Crossover**:
   - `L' = 2 ∨ L' = 3` ⇒ `oddDepthGap p L' = p / (p + 1)`;
   - `4 ≤ L'` ⇒ `p / (p + 1) < oddDepthGap p L'`! -/
theorem universal_odd_depth_exact_spectrum_and_closed_form_gap {p L' : ℕ}
    [Fact (Nat.Prime p)] [NeZero L'] (hp3 : 3 ≤ p) (hp_odd : p % 2 = 1) (hL2 : 2 ≤ L') :
    (∀ (η : ZMod L') (g : (ZMod p)ˣ → ℂ) (x : (ZMod p)ˣ × ZMod L'),
      oddDepthTransferOp p L' hp_odd (fun y => g y.1 * charMod L' (η * y.2)) x =
        oddDepthBranchOp p hp_odd (charMod L' η) g x.1 * charMod L' (η * x.2)) ∧
    (∀ (ω : ℂ),
      (∀ (lam : ℂ) (g : (ZMod p)ˣ → ℂ), (∃ u, g u ≠ 0) →
        (∀ u, oddDepthBranchOp p hp_odd ω g u = lam * g u) → lam = 1 + ω / (p : ℂ) ∨ ‖lam‖ = 1) ∧
      (ω ≠ 0 → ∃ g : (ZMod p)ˣ → ℂ, (∃ u, g u ≠ 0) ∧
        ∀ u, oddDepthBranchOp p hp_odd ω g u = (1 + ω / (p : ℂ)) * g u)) ∧
    (oddDepthGap p L' < 1) ∧
    (∀ (lam : ℂ) (f : (ZMod p)ˣ × ZMod L' → ℂ),
      IsOddDepthZeroMean p L' f → (∃ x, f x ≠ 0) →
      (∀ x, oddDepthTransferOp p L' hp_odd f x = lam * f x) →
      ‖lam‖ / (((p : ℝ) + 1) / (p : ℝ)) ≤ oddDepthGap p L') ∧
    (∃ (lam : ℂ) (f : (ZMod p)ˣ × ZMod L' → ℂ),
      IsOddDepthZeroMean p L' f ∧ (∃ x, f x ≠ 0) ∧
      (∀ x, oddDepthTransferOp p L' hp_odd f x = lam * f x) ∧
      ‖lam‖ / (((p : ℝ) + 1) / (p : ℝ)) = oddDepthGap p L') ∧
    (((L' = 2 ∨ L' = 3) → oddDepthGap p L' = (p : ℝ) / ((p : ℝ) + 1)) ∧
      (4 ≤ L' → (p : ℝ) / ((p : ℝ) + 1) < oddDepthGap p L')) := by
  have hp : Nat.Prime p := Fact.out
  have hpR_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1R_pos : (0 : ℝ) < (p : ℝ) + 1 := by linarith
  have hL'R_pos : (0 : ℝ) < (L' : ℝ) := by exact_mod_cast (by omega : 0 < L')
  -- Part 1: Exact `d`-Fourier diagonalization!
  have hDiag : ∀ (η : ZMod L') (g : (ZMod p)ˣ → ℂ) (x : (ZMod p)ˣ × ZMod L'),
      oddDepthTransferOp p L' hp_odd (fun y => g y.1 * charMod L' (η * y.2)) x =
        oddDepthBranchOp p hp_odd (charMod L' η) g x.1 * charMod L' (η * x.2) := by
    intro η g ⟨u, d⟩
    unfold oddDepthTransferOp oddDepthBranchOp
    by_cases hu : u = trigUnit3D p hp_odd
    · simp only [hu, ↓reduceIte]
      have harg : η * (d + 1) = η + η * d := by ring
      rw [harg, charMod_add_b16]
      simp_rw [← mul_assoc, ← Finset.sum_mul]
      ring
    · simp only [hu, ↓reduceIte, add_zero]
  -- Part 2: Complete exact spectrum of `G_p(ω)` via §1 at `M = 1`!
  have hSpec_Gp : ∀ (ω : ℂ),
      (∀ (lam : ℂ) (g : (ZMod p)ˣ → ℂ), (∃ u, g u ≠ 0) →
        (∀ u, oddDepthBranchOp p hp_odd ω g u = lam * g u) → lam = 1 + ω / (p : ℂ) ∨ ‖lam‖ = 1) ∧
      (ω ≠ 0 → ∃ g : (ZMod p)ˣ → ℂ, (∃ u, g u ≠ 0) ∧
        ∀ u, oddDepthBranchOp p hp_odd ω g u = (1 + ω / (p : ℂ)) * g u) := by
    intro ω
    constructor
    · intro lam g ⟨u0, hu0⟩ heig
      have hS1 := universal_scalar_quotient_collapse_and_spectral_floor (p := p) (M := 1) hp3 hp_odd (Nat.coprime_one_left (2 * p)) ω
      let g1 : (ZMod p)ˣ × ZMod 1 → ℂ := fun x => g x.1
      have h1 : ∀ x, twistedModeOp p 1 hp_odd (Nat.coprime_one_right p) ω g1 x = lam * g1 x := by
        intro ⟨u, n⟩; exact heig u
      rcases hS1.2.2.1 lam ⟨g1, ⟨(u0, 0), hu0⟩, h1⟩ with ⟨S, ⟨n0, hn0⟩, hSeig⟩ | hnorm1
      · left
        have hS0 := hSeig n0
        unfold scalarModeOp at hS0; dsimp only at hS0
        have heq1 : (2 : ZMod 1) * n0 = n0 := Subsingleton.elim _ _
        have heq2 : (((ZMod.unitOfCoprime p (Nat.coprime_one_right p))⁻¹ : (ZMod 1)ˣ) : ZMod 1) * (n0 - 1) = n0 :=
          Subsingleton.elim _ _
        rw [heq1, heq2] at hS0
        apply mul_right_cancel₀ hn0
        calc lam * S n0 = S n0 + ω / (p : ℂ) * S n0 := hS0.symm
          _ = (1 + ω / (p : ℂ)) * S n0 := by ring
      · exact Or.inr hnorm1
    · intro hω
      obtain ⟨hv1, hveig⟩ := twistedWeight_eig_b16 hp3 hp_odd ω hω
      exact ⟨_, ⟨1, fun h => one_ne_zero (hv1.symm.trans h)⟩, hveig⟩
  -- Helper: exact norm formula `‖1 + charMod L' η / p‖`!
  have hNorm_formula : ∀ (η : ZMod L'),
      ‖(1 : ℂ) + charMod L' η / (p : ℂ)‖ =
        Real.sqrt ((p : ℝ) ^ 2 + 2 * (p : ℝ) * Real.cos (2 * Real.pi * (η.val : ℝ) / (L' : ℝ)) + 1) / (p : ℝ) := by
    intro η
    set t : ℝ := 2 * Real.pi * (η.val : ℝ) / (L' : ℝ)
    have hchar : charMod L' η = Complex.cos t + Complex.sin t * Complex.I := by
      unfold charMod
      have harg : 2 * Real.pi * Complex.I * (η.val : ℂ) / (L' : ℂ) = (t : ℂ) * Complex.I := by
        dsimp only [t]; push_cast; ring
      rw [harg, Complex.exp_mul_I]
    have hsplit : (1 : ℂ) + charMod L' η / (p : ℂ) =
        ((1 + Real.cos t / (p : ℝ) : ℝ) : ℂ) + ((Real.sin t / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
      rw [hchar, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
    have hre : ((1 : ℂ) + charMod L' η / (p : ℂ)).re = 1 + Real.cos t / (p : ℝ) := by
      rw [hsplit, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im]; ring
    have him : ((1 : ℂ) + charMod L' η / (p : ℂ)).im = Real.sin t / (p : ℝ) := by
      rw [hsplit, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re]; ring
    have hsq : (1 + Real.cos t / (p : ℝ)) ^ 2 + (Real.sin t / (p : ℝ)) ^ 2 =
        ((p : ℝ) ^ 2 + 2 * (p : ℝ) * Real.cos t + 1) / (p : ℝ) ^ 2 := by
      have hcs := Real.cos_sq_add_sin_sq t
      have hpne : (p : ℝ) ≠ 0 := ne_of_gt hpR_pos
      field_simp [hpne]
      nlinarith
    have hnn : 0 ≤ (p : ℝ) ^ 2 + 2 * (p : ℝ) * Real.cos t + 1 := by
      have h1 : -1 ≤ Real.cos t := Real.neg_one_le_cos t
      nlinarith [sq_nonneg ((p : ℝ) - 1), hpR_pos]
    rw [Complex.norm_def, Complex.normSq_apply, ← sq, ← sq, hre, him, hsq,
      Real.sqrt_div hnn, Real.sqrt_sq hpR_pos.le]
  -- Helper: `cos(2π η.val / L') ≤ cos(2π / L')` for all `η ≠ 0` (`1 ≤ η.val ≤ L' - 1`)!
  have hcos_le : ∀ {η : ZMod L'}, η ≠ 0 →
      Real.cos (2 * Real.pi * (η.val : ℝ) / (L' : ℝ)) ≤ Real.cos (2 * Real.pi / (L' : ℝ)) := by
    intro η hη
    have hη_pos : 1 ≤ η.val := Nat.pos_of_ne_zero fun h0 => hη (by rw [← ZMod.natCast_zmod_val η, h0]; simp)
    have hη_le : η.val ≤ L' - 1 := by have := η.val_lt; omega
    set α : ℝ := 2 * Real.pi / (L' : ℝ)
    set θ : ℝ := 2 * Real.pi * (η.val : ℝ) / (L' : ℝ)
    have hα_nn : 0 ≤ α := by dsimp only [α]; positivity
    have hα_le_θ : α ≤ θ := by
      dsimp only [α, θ]
      have h1 : (1 : ℝ) ≤ (η.val : ℝ) := by exact_mod_cast hη_pos
      have h2 : 2 * Real.pi * 1 ≤ 2 * Real.pi * (η.val : ℝ) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 := div_le_div_of_nonneg_right h2 hL'R_pos.le
      simpa using h3
    by_cases hθ_le : θ ≤ Real.pi
    · exact Real.cos_le_cos_of_nonneg_of_le_pi hα_nn hθ_le hα_le_θ
    · have hθ_gt : Real.pi < θ := lt_of_not_ge hθ_le
      set θ' : ℝ := 2 * Real.pi - θ
      have hθ'_le_pi : θ' ≤ Real.pi := by dsimp only [θ']; linarith
      have hα_le_θ' : α ≤ θ' := by
        dsimp only [α, θ, θ']
        have h1 : (η.val : ℝ) ≤ (L' : ℝ) - 1 := by
          have : η.val + 1 ≤ L' := by omega
          have hcast : ((η.val + 1 : ℕ) : ℝ) ≤ (L' : ℝ) := by exact_mod_cast this
          push_cast at hcast; linarith
        have h2 : 2 * Real.pi * (η.val : ℝ) / (L' : ℝ) ≤ 2 * Real.pi * ((L' : ℝ) - 1) / (L' : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hL'R_pos.le
        have h3 : 2 * Real.pi * ((L' : ℝ) - 1) / (L' : ℝ) = 2 * Real.pi - 2 * Real.pi / (L' : ℝ) := by
          field_simp [ne_of_gt hL'R_pos]
        linarith
      rw [← Real.cos_two_pi_sub θ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hα_nn hθ'_le_pi hα_le_θ'
  -- Part 3: Strict contraction `oddDepthGap p L' < 1`!
  have hGap_lt1 : oddDepthGap p L' < 1 := by
    unfold oddDepthGap
    apply max_lt
    · rw [div_lt_one hp1R_pos]; linarith
    · rw [div_lt_one hp1R_pos]
      have hα_pos : 0 < 2 * Real.pi / (L' : ℝ) := by positivity
      have hα_le_pi : 2 * Real.pi / (L' : ℝ) ≤ Real.pi := by
        rw [div_le_iff₀ hL'R_pos]
        have h2 : (2 : ℝ) ≤ (L' : ℝ) := by exact_mod_cast hL2
        nlinarith [Real.pi_pos]
      have hcos_lt1 : Real.cos (2 * Real.pi / (L' : ℝ)) < 1 := by
        rw [← Real.cos_zero]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hα_le_pi hα_pos
      have hrad_lt : (p : ℝ) ^ 2 + 2 * (p : ℝ) * Real.cos (2 * Real.pi / (L' : ℝ)) + 1 < ((p : ℝ) + 1) ^ 2 := by
        nlinarith
      calc Real.sqrt ((p : ℝ) ^ 2 + 2 * (p : ℝ) * Real.cos (2 * Real.pi / (L' : ℝ)) + 1)
          < Real.sqrt (((p : ℝ) + 1) ^ 2) := Real.sqrt_lt_sqrt (by nlinarith [sq_nonneg ((p : ℝ) - 1), hpR_pos, Real.neg_one_le_cos (2 * Real.pi / (L' : ℝ))]) hrad_lt
        _ = (p : ℝ) + 1 := Real.sqrt_sq hp1R_pos.le
  -- Part 4: Exact upper bound on ALL of `V_⊥^{(d)}` via finite `d`-Fourier projection!
  have hUpper : ∀ (lam : ℂ) (f : (ZMod p)ˣ × ZMod L' → ℂ),
      IsOddDepthZeroMean p L' f → (∃ x, f x ≠ 0) →
      (∀ x, oddDepthTransferOp p L' hp_odd f x = lam * f x) →
      ‖lam‖ / (((p : ℝ) + 1) / (p : ℝ)) ≤ oddDepthGap p L' := by
    intro lam f hf ⟨⟨u0, d0⟩, hne0⟩ heig
    let fhat : ZMod L' → (ZMod p)ˣ → ℂ := fun η u => ∑ d : ZMod L', f (u, d) * charMod L' (-(η * d))
    -- Fourier inversion shows `∃ η ≠ 0, fhat η u0 ≠ 0`!
    have hinv : ∑ η : ZMod L', charMod L' (η * d0) * fhat η u0 = (L' : ℂ) * f (u0, d0) := by
      dsimp only [fhat]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ d : ZMod L', (∑ η : ZMod L', charMod L' (η * d0) * (f (u0, d) * charMod L' (-(η * d)))) =
          f (u0, d) * (if d0 - d = 0 then (L' : ℂ) else 0) := by
        intro d
        have h1 : ∀ η : ZMod L', charMod L' (η * d0) * (f (u0, d) * charMod L' (-(η * d))) =
            f (u0, d) * charMod L' (η * (d0 - d)) := fun η => by
          calc charMod L' (η * d0) * (f (u0, d) * charMod L' (-(η * d)))
              = f (u0, d) * (charMod L' (η * d0) * charMod L' (-(η * d))) := by ring
            _ = f (u0, d) * charMod L' (η * d0 + -(η * d)) := by rw [← charMod_add_b16]
            _ = f (u0, d) * charMod L' (η * (d0 - d)) := by congr 2; ring
        simp_rw [h1, ← Finset.mul_sum, charMod_sum_eq_b16]
      simp_rw [hinner]
      rw [Finset.sum_eq_single d0]
      · simp [mul_comm]
      · intro d _ hd
        have hsub : d0 - d ≠ 0 := sub_ne_zero.mpr (Ne.symm hd)
        simp [hsub]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hex_η : ∃ η : ZMod L', fhat η u0 ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ η : ZMod L', charMod L' (η * d0) * fhat η u0 = 0 := by simp [hall]
      rw [hinv] at h0
      have hLC : (L' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact mul_ne_zero hLC hne0 h0
    rcases hex_η with ⟨η, hη_ne0⟩
    have hη_nz : η ≠ 0 := by
      intro h0; subst h0
      apply hη_ne0
      dsimp only [fhat]; simp only [zero_mul, neg_zero, charMod_zero_b16, mul_one]
      exact hf u0
    -- Project `M^{(d)} f = lam • f` onto mode `η`: `G_p(e_{L'}(η)) (fhat η) = lam • (fhat η)`!
    have hfhat_eig : ∀ u : (ZMod p)ˣ, oddDepthBranchOp p hp_odd (charMod L' η) (fhat η) u = lam * fhat η u := by
      intro u
      have hsum_eq : ∑ d : ZMod L', oddDepthTransferOp p L' hp_odd f (u, d) * charMod L' (-(η * d)) =
          lam * fhat η u := by
        dsimp only [fhat]
        simp_rw [heig, mul_assoc, ← Finset.mul_sum]
      rw [← hsum_eq]
      unfold oddDepthTransferOp oddDepthBranchOp
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      by_cases hu : u = trigUnit3D p hp_odd
      · simp only [hu, ↓reduceIte]
        dsimp only [fhat]
        simp_rw [mul_assoc, ← Finset.mul_sum]
        have hR : ∀ u' : (ZMod p)ˣ,
            charMod L' η * ∑ d : ZMod L', f (u', d) * charMod L' (-(η * d)) =
              ∑ d : ZMod L', f (u', d + 1) * charMod L' (-(η * d)) := by
          intro u'
          rw [Finset.mul_sum]
          symm
          refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod L')) _ _ (fun d => ?_)
          have h1 : charMod L' η * charMod L' (-(η * (d + 1))) = charMod L' (-(η * d)) := by
            rw [← charMod_add_b16]; congr 1; ring
          calc f (u', d + 1) * charMod L' (-(η * d))
              = f (u', d + 1) * (charMod L' η * charMod L' (-(η * (d + 1)))) := by rw [h1]
            _ = charMod L' η * (f (u', d + 1) * charMod L' (-(η * (d + 1)))) := by ring
        have htot : (charMod L' η / (p : ℂ)) * ∑ u' : (ZMod p)ˣ, ∑ d : ZMod L', f (u', d) * charMod L' (-(η * d)) =
            (1 / (p : ℂ)) * ∑ u' : (ZMod p)ˣ, charMod L' η * ∑ d : ZMod L', f (u', d) * charMod L' (-(η * d)) := by
          rw [← Finset.mul_sum]; ring
        rw [htot]
        simp_rw [hR]
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_mul]
      · simp [hu]
    rcases (hSpec_Gp (charMod L' η)).1 lam (fhat η) ⟨u0, hη_ne0⟩ hfhat_eig with hlam_eq | hnorm1
    · rw [hlam_eq, hNorm_formula η]
      have hdiv_eq : (Real.sqrt ((p : ℝ) ^ 2 + 2 * (p : ℝ) * Real.cos (2 * Real.pi * (η.val : ℝ) / (L' : ℝ)) + 1) / (p : ℝ)) /
          (((p : ℝ) + 1) / (p : ℝ)) =
          Real.sqrt ((p : ℝ) ^ 2 + 2 * (p : ℝ) * Real.cos (2 * Real.pi * (η.val : ℝ) / (L' : ℝ)) + 1) / ((p : ℝ) + 1) := by
        field_simp [ne_of_gt hpR_pos, ne_of_gt hp1R_pos]
      rw [hdiv_eq]
      have hmono : Real.sqrt ((p : ℝ) ^ 2 + 2 * (p : ℝ) * Real.cos (2 * Real.pi * (η.val : ℝ) / (L' : ℝ)) + 1) ≤
          Real.sqrt ((p : ℝ) ^ 2 + 2 * (p : ℝ) * Real.cos (2 * Real.pi / (L' : ℝ)) + 1) := by
        apply Real.sqrt_le_sqrt
        have := hcos_le hη_nz
        nlinarith
      have hle2 : Real.sqrt ((p : ℝ) ^ 2 + 2 * (p : ℝ) * Real.cos (2 * Real.pi * (η.val : ℝ) / (L' : ℝ)) + 1) / ((p : ℝ) + 1) ≤
          Real.sqrt ((p : ℝ) ^ 2 + 2 * (p : ℝ) * Real.cos (2 * Real.pi / (L' : ℝ)) + 1) / ((p : ℝ) + 1) :=
        div_le_div_of_nonneg_right hmono hp1R_pos.le
      exact le_trans hle2 (le_max_right _ _)
    · rw [hnorm1]
      have heq : (1 : ℝ) / (((p : ℝ) + 1) / (p : ℝ)) = (p : ℝ) / ((p : ℝ) + 1) := by
        field_simp [ne_of_gt hpR_pos, ne_of_gt hp1R_pos]
      rw [heq]; exact le_max_left _ _
  -- Part 5: Exact attainment of `oddDepthGap p L'` on `V_⊥^{(d)}`!
  have hAttain : ∃ (lam : ℂ) (f : (ZMod p)ˣ × ZMod L' → ℂ),
      IsOddDepthZeroMean p L' f ∧ (∃ x, f x ≠ 0) ∧
      (∀ x, oddDepthTransferOp p L' hp_odd f x = lam * f x) ∧
      ‖lam‖ / (((p : ℝ) + 1) / (p : ℝ)) = oddDepthGap p L' := by
    have h1_nz : (1 : ZMod L') ≠ 0 := by
      intro h0
      have h1 : ((1 : ℕ) : ZMod L') = 0 := by simpa using h0
      have hdvd : L' ∣ 1 := (ZMod.natCast_eq_zero_iff 1 L').mp h1
      exact absurd (Nat.le_of_dvd (by decide) hdvd) (by omega)
    have h1_val : (1 : ZMod L').val = 1 := by
      have : ((1 : ℕ) : ZMod L').val = 1 % L' := ZMod.val_natCast L' 1
      simpa [Nat.mod_eq_of_lt (by omega : 1 < L')] using this
    have hchar_sum0 : ∑ d : ZMod L', charMod L' ((1 : ZMod L') * d) = 0 := by
      have h := charMod_sum_eq_b16 (1 : ZMod L')
      simp only [h1_nz, ↓reduceIte] at h
      simpa [mul_comm] using h
    rcases le_total ((p : ℝ) / ((p : ℝ) + 1))
        (Real.sqrt ((p : ℝ) ^ 2 + 2 * (p : ℝ) * Real.cos (2 * Real.pi / (L' : ℝ)) + 1) / ((p : ℝ) + 1)) with hle | hge
    · -- Attained by `v_{p, e_{L'}(1)} ⊗ e_{L'}(1·)`!
      have hω_ne0 : charMod L' (1 : ZMod L') ≠ 0 := Complex.exp_ne_zero _
      obtain ⟨g, ⟨u0, hu0⟩, hgeig⟩ := (hSpec_Gp (charMod L' (1 : ZMod L'))).2 hω_ne0
      let f : (ZMod p)ˣ × ZMod L' → ℂ := fun y => g y.1 * charMod L' ((1 : ZMod L') * y.2)
      refine ⟨1 + charMod L' (1 : ZMod L') / (p : ℂ), f, ?_, ?_, ?_, ?_⟩
      · intro u; dsimp only [f]; rw [← Finset.mul_sum, hchar_sum0, mul_zero]
      · refine ⟨(u0, 0), ?_⟩
        dsimp only [f]; rw [mul_zero, charMod_zero_b16, mul_one]; exact hu0
      · intro x
        rw [hDiag (1 : ZMod L') g x, hgeig x.1]; dsimp only [f]; ring
      · rw [hNorm_formula (1 : ZMod L'), h1_val]
        simp only [Nat.cast_one, mul_one]
        have hdiv_eq : (Real.sqrt ((p : ℝ) ^ 2 + 2 * (p : ℝ) * Real.cos (2 * Real.pi / (L' : ℝ)) + 1) / (p : ℝ)) /
            (((p : ℝ) + 1) / (p : ℝ)) =
            Real.sqrt ((p : ℝ) ^ 2 + 2 * (p : ℝ) * Real.cos (2 * Real.pi / (L' : ℝ)) + 1) / ((p : ℝ) + 1) := by
          field_simp [ne_of_gt hpR_pos, ne_of_gt hp1R_pos]
        rw [hdiv_eq, oddDepthGap, max_eq_right hle]
    · -- Attained by `g_floor ⊗ e_{L'}(1·)`!
      obtain ⟨ω2, g0, hω2_norm, hg0_1, hg0_sum, hg0_mul⟩ := floorUnitEig_b16 hp3 hp_odd
      let f : (ZMod p)ˣ × ZMod L' → ℂ := fun y => g0 y.1 * charMod L' ((1 : ZMod L') * y.2)
      refine ⟨ω2, f, ?_, ?_, ?_, ?_⟩
      · intro u; dsimp only [f]; rw [← Finset.mul_sum, hchar_sum0, mul_zero]
      · refine ⟨(1, 0), ?_⟩
        dsimp only [f]; rw [mul_zero, charMod_zero_b16, mul_one, hg0_1]; exact one_ne_zero
      · intro ⟨u, d⟩
        unfold oddDepthTransferOp
        dsimp only [f]
        have hR0 : ∑ u' : (ZMod p)ˣ, g0 u' * charMod L' ((1 : ZMod L') * (d + 1)) = 0 := by
          rw [← Finset.sum_mul, hg0_sum, zero_mul]
        rw [hR0, mul_zero, ite_self, add_zero, hg0_mul u]; ring
      · rw [hω2_norm]
        have hdiv_eq : (1 : ℝ) / (((p : ℝ) + 1) / (p : ℝ)) = (p : ℝ) / ((p : ℝ) + 1) := by
          field_simp [ne_of_gt hpR_pos, ne_of_gt hp1R_pos]
        rw [hdiv_eq, oddDepthGap, max_eq_left hge]
  -- Part 6: Exact `L' ∈ {2, 3}` plateau vs `L' ≥ 4` crossover!
  have hPlateau : (L' = 2 ∨ L' = 3) → oddDepthGap p L' = (p : ℝ) / ((p : ℝ) + 1) := by
    intro h23
    unfold oddDepthGap
    apply max_eq_left
    apply div_le_div_of_nonneg_right _ hp1R_pos.le
    have hrad_le : (p : ℝ) ^ 2 + 2 * (p : ℝ) * Real.cos (2 * Real.pi / (L' : ℝ)) + 1 ≤ (p : ℝ) ^ 2 := by
      rcases h23 with rfl | rfl
      · have hcos : Real.cos (2 * Real.pi / (2 : ℕ)) = -1 := by
          have : 2 * Real.pi / ((2 : ℕ) : ℝ) = Real.pi := by push_cast; ring
          rw [this, Real.cos_pi]
        rw [hcos]
        have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
        nlinarith
      · have hcos : Real.cos (2 * Real.pi / (3 : ℕ)) = -(1 / 2) := by
          have : 2 * Real.pi / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 := by push_cast; ring
          rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
        rw [hcos]
        have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
        nlinarith
    calc Real.sqrt ((p : ℝ) ^ 2 + 2 * (p : ℝ) * Real.cos (2 * Real.pi / (L' : ℝ)) + 1)
        ≤ Real.sqrt ((p : ℝ) ^ 2) := Real.sqrt_le_sqrt hrad_le
      _ = (p : ℝ) := Real.sqrt_sq hpR_pos.le
  have hCross : 4 ≤ L' → (p : ℝ) / ((p : ℝ) + 1) < oddDepthGap p L' := by
    intro hL4
    unfold oddDepthGap
    apply lt_max_of_lt_right
    apply div_lt_div_of_pos_right _ hp1R_pos
    have hα_le : 2 * Real.pi / (L' : ℝ) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ hL'R_pos (by norm_num)]
      have h4R : (4 : ℝ) ≤ (L' : ℝ) := by exact_mod_cast hL4
      nlinarith [Real.pi_pos]
    have hcos_nn : 0 ≤ Real.cos (2 * Real.pi / (L' : ℝ)) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, div_pos (mul_pos (by norm_num : (0:ℝ) < 2) Real.pi_pos) hL'R_pos], hα_le⟩
    have hrad_gt : (p : ℝ) ^ 2 < (p : ℝ) ^ 2 + 2 * (p : ℝ) * Real.cos (2 * Real.pi / (L' : ℝ)) + 1 := by
      nlinarith
    calc (p : ℝ) = Real.sqrt ((p : ℝ) ^ 2) := (Real.sqrt_sq hpR_pos.le).symm
      _ < Real.sqrt ((p : ℝ) ^ 2 + 2 * (p : ℝ) * Real.cos (2 * Real.pi / (L' : ℝ)) + 1) :=
            Real.sqrt_lt_sqrt (by positivity) hrad_gt
  exact ⟨hDiag, hSpec_Gp, hGap_lt1, hUpper, hAttain, hPlateau, hCross⟩

/-! ## §3 (`[JS3B]` + `[JT3]`): Universal `3D` Joint `(z, d)`-Fourier Monodromy & `(dM ∣ M, dL ∣ L')` Tower Split -/

/-- **§3 (`[JS3B]` + `[JT3]`): Universal `3D` Growth Law, Joint `(z, d)`-Fourier Monodromy, & `(dM ∣ M, dL ∣ L')` Tower Split**.
For **EVERY** odd prime `p ≥ 3`, **EVERY** `M ≥ 1` (`Nat.Coprime M (2 * p)`), **EVERY** `c : ℤ`, and **EVERY** `L' ≥ 1`:
1. Exact `3D` total-sum growth `1^T M^{(3D)} = ((p + 1) / p) 1^T`, exact Perron eigenvector `v_p ⊗ 1`,
   `V_⊥^{(3D)}` invariance, and universal spectral radius bound `‖λ‖ ≤ (p + 1) / p`;
2. Exact `1`-step joint `(z, d)`-Fourier shift:
   `M^{(3D)} (g ⊗ e_M(ξ·) ⊗ e_{L'}(η·)) = (T_{e_M(cξ) e_{L'}(η)} g) ⊗ e_M((2ξ)·) ⊗ e_{L'}(η·)`,
   plus `L`-step monodromy when `2^L ξ = ξ`;
3. Exact `3D` `(dM ∣ M, dL ∣ L')` tower pullback & fiber-average commutation (`M^{(3D)}_{M, L'}` commutes with
   BOTH `towerPullback3D` and `towerFiberAvg3D`; `Ker(avg)` is invariant; `pull` is injective & preserves
   `IsThreeDimZeroMean`, giving exact `3D` tower embedding `spec(M^{(3D)}_{dM, dL}) ⊆ spec(M^{(3D)}_{M, L'})`)! -/
theorem universal_3d_joint_fourier_monodromy_and_tower_split {p M L' : ℕ} {c : ℤ}
    [Fact (Nat.Prime p)] [NeZero M] [NeZero L'] (hp3 : 3 ≤ p) (hp_odd : p % 2 = 1)
    (hcopM : Nat.Coprime M (2 * p)) :
    let hcoppM : Nat.Coprime p M := (hcopM.coprime_dvd_right (dvd_mul_left p 2)).symm
    ((∀ F : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L' → ℂ,
        ∑ x, adelicTransferOp3D p M L' c hp_odd hcoppM F x = (((p : ℂ) + 1) / (p : ℂ)) * ∑ x, F x) ∧
      (∀ F : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L' → ℂ,
        IsThreeDimZeroMean p M L' F → IsThreeDimZeroMean p M L' (adelicTransferOp3D p M L' c hp_odd hcoppM F)) ∧
      (∀ x : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L',
        adelicTransferOp3D p M L' c hp_odd hcoppM (fun y => (perronWeight3D p hp_odd y.1 : ℂ)) x =
          (((p : ℂ) + 1) / (p : ℂ)) * (perronWeight3D p hp_odd x.1 : ℂ)) ∧
      (∀ (lam : ℂ) (F : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L' → ℂ),
        (∃ x, F x ≠ 0) → (∀ x, adelicTransferOp3D p M L' c hp_odd hcoppM F x = lam * F x) →
        ‖lam‖ ≤ ((p : ℝ) + 1) / (p : ℝ))) ∧
    ((∀ (ξ : ZMod M) (η : ZMod L') (g : (ZMod p)ˣ × ZMod M → ℂ) (x : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L'),
        adelicTransferOp3D p M L' c hp_odd hcoppM
            (fun y => g (y.1, y.2.1) * charMod M (ξ * y.2.2.1) * charMod L' (η * y.2.2.2)) x =
          twistedModeOp p M hp_odd hcoppM (charMod M ((c : ZMod M) * ξ) * charMod L' η) g (x.1, x.2.1) *
            charMod M ((2 * ξ) * x.2.2.1) * charMod L' (η * x.2.2.2)) ∧
      (∀ (L : ℕ) (ξ : ZMod M) (η : ZMod L'), (2 : ZMod M) ^ L * ξ = ξ →
        ∀ (g : (ZMod p)ˣ × ZMod M → ℂ) (x : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L'),
          (adelicTransferOp3D p M L' c hp_odd hcoppM)^[L]
              (fun y => g (y.1, y.2.1) * charMod M (ξ * y.2.2.1) * charMod L' (η * y.2.2.2)) x =
            jointFourierMonodromy3D p M L' c hp_odd hcoppM L ξ η g (x.1, x.2.1) *
              charMod M (ξ * x.2.2.1) * charMod L' (η * x.2.2.2))) ∧
    (∀ {dM dL : ℕ} [NeZero dM] [NeZero dL] (hdM : dM ∣ M) (hdL : dL ∣ L'),
      let hcoppdM : Nat.Coprime p dM := (hcopM.coprime_dvd_left hdM |>.coprime_dvd_right (dvd_mul_left p 2)).symm
      (∀ (f : (ZMod p)ˣ × ZMod dM × ZMod dM × ZMod dL → ℂ) (x : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L'),
        adelicTransferOp3D p M L' c hp_odd hcoppM (towerPullback3D hdM hdL f) x =
          towerPullback3D hdM hdL (adelicTransferOp3D p dM dL c hp_odd hcoppdM f) x) ∧
      (∀ (F : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L' → ℂ) (x : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L'),
        towerFiberAvg3D hdM hdL (adelicTransferOp3D p M L' c hp_odd hcoppM F) x =
          adelicTransferOp3D p M L' c hp_odd hcoppM (towerFiberAvg3D hdM hdL F) x) ∧
      (Function.Injective (towerPullback3D (p := p) hdM hdL) ∧
        ∀ f, IsThreeDimZeroMean p dM dL f → IsThreeDimZeroMean p M L' (towerPullback3D hdM hdL f))) := by
  dsimp only
  have hp : Nat.Prime p := Fact.out
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hcop2M : Nat.Coprime 2 M := (hcopM.coprime_dvd_right (dvd_mul_right 2 p)).symm
  have hcoppM : Nat.Coprime p M := (hcopM.coprime_dvd_right (dvd_mul_left p 2)).symm
  obtain ⟨eD3, heD3⟩ := equiv_D3_zmod_b16 (L' := L') hcop2M
  obtain ⟨eR3, heR3⟩ := equiv_R3_zmod_b16 (L' := L') c hcop2M hcoppM
  -- Part 1: Total sum, `V_⊥^{(3D)}` invariance, Perron eigenvector, & `L^1` spectral radius!
  have hInter3 : ∀ (F : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L' → ℂ) (u : (ZMod p)ˣ),
      (∑ s : ZMod M × ZMod M × ZMod L', adelicTransferOp3D p M L' c hp_odd hcoppM F (u, s)) =
        oddDepthBranchOp p hp_odd 1 (fun u' => ∑ s : ZMod M × ZMod M × ZMod L', F (u', s)) u := by
    intro F u
    unfold adelicTransferOp3D oddDepthBranchOp
    rw [Finset.sum_add_distrib]
    congr 1
    · exact Fintype.sum_equiv eD3 _ _ (fun s => by rw [heD3])
    · by_cases hu : u = trigUnit3D p hp_odd
      · simp only [hu, ↓reduceIte, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro u' _
        exact Fintype.sum_equiv eR3 _ _ (fun s => by rw [heR3])
      · simp [hu]
  have hM3_sum : ∀ F : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L' → ℂ,
      ∑ x, adelicTransferOp3D p M L' c hp_odd hcoppM F x = (((p : ℂ) + 1) / (p : ℂ)) * ∑ x, F x := by
    intro F
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [hInter3]
    unfold oddDepthBranchOp
    rw [Finset.sum_add_distrib]
    have hD : ∑ u : (ZMod p)ˣ, ∑ s : ZMod M × ZMod M × ZMod L', F (unitTwo3D p hp_odd * u, s) =
        ∑ u : (ZMod p)ˣ, ∑ s : ZMod M × ZMod M × ZMod L', F (u, s) :=
      Fintype.sum_equiv (Equiv.mulLeft (unitTwo3D p hp_odd)) _ _ (fun _ => rfl)
    have hR : (∑ u : (ZMod p)ˣ, if u = trigUnit3D p hp_odd then
        (1 / (p : ℂ)) * ∑ u', ∑ s : ZMod M × ZMod M × ZMod L', F (u', s) else 0) =
        (1 / (p : ℂ)) * ∑ u', ∑ s : ZMod M × ZMod M × ZMod L', F (u', s) := by simp
    rw [hD, hR]; field_simp [hpC]
  have hVperp3 : ∀ F : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L' → ℂ,
      IsThreeDimZeroMean p M L' F → IsThreeDimZeroMean p M L' (adelicTransferOp3D p M L' c hp_odd hcoppM F) := by
    intro F hF u
    have hsum_eq : ∀ G : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L' → ℂ, ∀ v,
        (∑ n : ZMod M, ∑ z : ZMod M, ∑ d : ZMod L', G (v, n, z, d)) =
          ∑ s : ZMod M × ZMod M × ZMod L', G (v, s) := by
      intro G v
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro n _; exact (Fintype.sum_prod_type (fun zd : ZMod M × ZMod L' => G (v, n, zd.1, zd.2))).symm
    rw [hsum_eq, hInter3]
    unfold oddDepthBranchOp
    have hF' : ∀ u', ∑ s : ZMod M × ZMod M × ZMod L', F (u', s) = 0 := fun u' => by
      rw [← hsum_eq]; exact hF u'
    simp [hF']
  have hM3_perron : ∀ x : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L',
      adelicTransferOp3D p M L' c hp_odd hcoppM (fun y => (perronWeight3D p hp_odd y.1 : ℂ)) x =
        (((p : ℂ) + 1) / (p : ℂ)) * (perronWeight3D p hp_odd x.1 : ℂ) := by
    obtain ⟨_, hveig⟩ := twistedWeight_eig_b16 hp3 hp_odd (1 : ℂ) one_ne_zero
    have hv_eq : ∀ u : (ZMod p)ˣ, (perronWeight3D p hp_odd u : ℂ) =
        if h : ∃ j < orderOf (unitTwo3D p hp_odd), (unitTwo3D p hp_odd) ^ j = u then
          (((p : ℂ) + 1) / (p : ℂ)) ^ (Nat.find h) else 0 := by
      intro u
      unfold perronWeight3D
      split_ifs with h
      · push_cast; rfl
      · simp
    intro ⟨u, n, z, d⟩
    have h1 := hveig u
    have hrew : (1 : ℂ) + 1 / (p : ℂ) = ((p : ℂ) + 1) / (p : ℂ) := by field_simp [hpC]
    rw [hrew] at h1
    unfold adelicTransferOp3D
    unfold oddDepthBranchOp at h1
    simpa [hv_eq, one_div] using h1
  have hSpec3_le : ∀ (lam : ℂ) (F : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L' → ℂ),
      (∃ x, F x ≠ 0) → (∀ x, adelicTransferOp3D p M L' c hp_odd hcoppM F x = lam * F x) →
      ‖lam‖ ≤ ((p : ℝ) + 1) / (p : ℝ) := by
    intro lam F ⟨x0, hx0⟩ heig
    have hL1_pos : 0 < ∑ x : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L', ‖F x‖ :=
      Finset.sum_pos' (fun x _ => norm_nonneg (F x)) ⟨x0, Finset.mem_univ x0, norm_pos_iff.mpr hx0⟩
    have hL1_lhs : ∑ x, ‖adelicTransferOp3D p M L' c hp_odd hcoppM F x‖ = ‖lam‖ * ∑ x, ‖F x‖ := by
      simp_rw [heig, norm_mul, ← Finset.mul_sum]
    have hpt : ∀ x : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L',
        ‖adelicTransferOp3D p M L' c hp_odd hcoppM F x‖ ≤
          ‖F (unitTwo3D p hp_odd * x.1, eD3 x.2)‖ +
            if x.1 = trigUnit3D p hp_odd then
              ((1 : ℝ) / (p : ℝ)) * ∑ u' : (ZMod p)ˣ, ‖F (u', eR3 x.2)‖
            else 0 := by
      intro ⟨u, s⟩
      unfold adelicTransferOp3D
      rw [heD3 s, heR3 s]
      calc ‖F (unitTwo3D p hp_odd * u, 2 * s.1, 2 * s.2.1, s.2.2) +
              if u = trigUnit3D p hp_odd then
                ((1 : ℂ) / (p : ℂ)) *
                  ∑ u' : (ZMod p)ˣ, F (u', ((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) * (2 * s.1 - 1),
                    2 * s.2.1 + (c : ZMod M), s.2.2 + 1)
              else 0‖
          ≤ ‖F (unitTwo3D p hp_odd * u, 2 * s.1, 2 * s.2.1, s.2.2)‖ +
              ‖if u = trigUnit3D p hp_odd then
                ((1 : ℂ) / (p : ℂ)) *
                  ∑ u' : (ZMod p)ˣ, F (u', ((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) * (2 * s.1 - 1),
                    2 * s.2.1 + (c : ZMod M), s.2.2 + 1)
              else 0‖ := norm_add_le _ _
        _ ≤ _ := by
              gcongr
              split_ifs
              · rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
                exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
              · simp
    have hsum_le := Finset.sum_le_sum (s := (Finset.univ : Finset ((ZMod p)ˣ × ZMod M × ZMod M × ZMod L'))) (fun x _ => hpt x)
    rw [Finset.sum_add_distrib] at hsum_le
    have hD_sum : ∑ x : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L', ‖F (unitTwo3D p hp_odd * x.1, eD3 x.2)‖ =
        ∑ x : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L', ‖F x‖ :=
      Fintype.sum_equiv (Equiv.prodCongr (Equiv.mulLeft (unitTwo3D p hp_odd)) eD3) _ _ (fun _ => rfl)
    have hR_sum : (∑ x : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L',
        if x.1 = trigUnit3D p hp_odd then ((1 : ℝ) / (p : ℝ)) * ∑ u' : (ZMod p)ˣ, ‖F (u', eR3 x.2)‖ else 0) =
        ((1 : ℝ) / (p : ℝ)) * ∑ x : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L', ‖F x‖ := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hinner : ∀ s : ZMod M × ZMod M × ZMod L',
          (∑ u : (ZMod p)ˣ, if u = trigUnit3D p hp_odd then ((1 : ℝ) / (p : ℝ)) * ∑ u', ‖F (u', eR3 s)‖ else 0) =
            ((1 : ℝ) / (p : ℝ)) * ∑ u', ‖F (u', eR3 s)‖ := fun s => by simp
      simp_rw [hinner, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro u' _
      exact Fintype.sum_equiv eR3 _ _ (fun _ => rfl)
    rw [hD_sum, hR_sum, hL1_lhs] at hsum_le
    have hrhs : (∑ x, ‖F x‖) + ((1 : ℝ) / (p : ℝ)) * ∑ x, ‖F x‖ = (((p : ℝ) + 1) / (p : ℝ)) * ∑ x, ‖F x‖ := by
      field_simp [hpR]
    rw [hrhs] at hsum_le
    exact le_of_mul_le_mul_right hsum_le hL1_pos
  -- Part 2: Exact `3D` joint `(z, d)`-Fourier shift & `L`-step monodromy!
  have hF1 : ∀ (ξ : ZMod M) (η : ZMod L') (g : (ZMod p)ˣ × ZMod M → ℂ) (x : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L'),
      adelicTransferOp3D p M L' c hp_odd hcoppM
          (fun y => g (y.1, y.2.1) * charMod M (ξ * y.2.2.1) * charMod L' (η * y.2.2.2)) x =
        twistedModeOp p M hp_odd hcoppM (charMod M ((c : ZMod M) * ξ) * charMod L' η) g (x.1, x.2.1) *
          charMod M ((2 * ξ) * x.2.2.1) * charMod L' (η * x.2.2.2) := by
    intro ξ η g ⟨u, n, z, d⟩
    unfold adelicTransferOp3D twistedModeOp; dsimp only
    have hm1 : ξ * (2 * z) = (2 * ξ) * z := by ring
    have hm2 : ξ * (2 * z + (c : ZMod M)) = (c : ZMod M) * ξ + (2 * ξ) * z := by ring
    have hm3 : η * (d + 1) = η + η * d := by ring
    rw [hm1]
    by_cases hu : u = trigUnit3D p hp_odd
    · simp only [hu, ↓reduceIte, hm2, hm3, charMod_add_b16]
      have hfac : ∀ u' : (ZMod p)ˣ,
          g (u', ((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) * (2 * n - 1)) *
              (charMod M ((c : ZMod M) * ξ) * charMod M (2 * ξ * z)) *
              (charMod L' η * charMod L' (η * d)) =
            g (u', ((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) * (2 * n - 1)) *
              (charMod M ((c : ZMod M) * ξ) * charMod L' η * charMod M (2 * ξ * z) * charMod L' (η * d)) :=
        fun _ => by ring
      simp_rw [hfac, ← Finset.sum_mul]; ring
    · simp only [hu, ↓reduceIte, add_zero]
  have hFL : ∀ (L : ℕ) (ξ : ZMod M) (η : ZMod L') (g : (ZMod p)ˣ × ZMod M → ℂ) (x : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L'),
      (adelicTransferOp3D p M L' c hp_odd hcoppM)^[L]
          (fun y => g (y.1, y.2.1) * charMod M (ξ * y.2.2.1) * charMod L' (η * y.2.2.2)) x =
        jointFourierMonodromy3D p M L' c hp_odd hcoppM L ξ η g (x.1, x.2.1) *
          charMod M (((2 : ZMod M) ^ L * ξ) * x.2.2.1) * charMod L' (η * x.2.2.2) := by
    intro L; induction L with
    | zero => intro ξ η g x; simp [jointFourierMonodromy3D]
    | succ L ih =>
      intro ξ η g x
      rw [Function.iterate_succ_apply']
      have hfun : (adelicTransferOp3D p M L' c hp_odd hcoppM)^[L]
          (fun y => g (y.1, y.2.1) * charMod M (ξ * y.2.2.1) * charMod L' (η * y.2.2.2)) =
          fun y => jointFourierMonodromy3D p M L' c hp_odd hcoppM L ξ η g (y.1, y.2.1) *
            charMod M (((2 : ZMod M) ^ L * ξ) * y.2.2.1) * charMod L' (η * y.2.2.2) :=
        funext (ih ξ η g)
      rw [hfun, hF1, jointFourierMonodromy3D, pow_succ']
      congr 2; congr 1; ring
  -- Part 3: Exact `3D` `(dM ∣ M, dL ∣ L')` tower pullback & fiber-average commutation!
  have hTower3 : ∀ {dM dL : ℕ} [NeZero dM] [NeZero dL] (hdM : dM ∣ M) (hdL : dL ∣ L'),
      let hcoppdM : Nat.Coprime p dM := (hcopM.coprime_dvd_left hdM |>.coprime_dvd_right (dvd_mul_left p 2)).symm
      (∀ (f : (ZMod p)ˣ × ZMod dM × ZMod dM × ZMod dL → ℂ) (x : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L'),
        adelicTransferOp3D p M L' c hp_odd hcoppM (towerPullback3D hdM hdL f) x =
          towerPullback3D hdM hdL (adelicTransferOp3D p dM dL c hp_odd hcoppdM f) x) ∧
      (∀ (F : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L' → ℂ) (x : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L'),
        towerFiberAvg3D hdM hdL (adelicTransferOp3D p M L' c hp_odd hcoppM F) x =
          adelicTransferOp3D p M L' c hp_odd hcoppM (towerFiberAvg3D hdM hdL F) x) ∧
      (Function.Injective (towerPullback3D (p := p) hdM hdL) ∧
        ∀ f, IsThreeDimZeroMean p dM dL f → IsThreeDimZeroMean p M L' (towerPullback3D hdM hdL f)) := by
    intro dM dL _ _ hdM hdL
    dsimp only
    have hcoppdM : Nat.Coprime p dM := (hcopM.coprime_dvd_left hdM |>.coprime_dvd_right (dvd_mul_left p 2)).symm
    set πM : ZMod M →+* ZMod dM := ZMod.castHom hdM (ZMod dM)
    set πL : ZMod L' →+* ZMod dL := ZMod.castHom hdL (ZMod dL)
    have hπM_upInv : πM (((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) : ZMod M) =
        (((ZMod.unitOfCoprime p hcoppdM)⁻¹ : (ZMod dM)ˣ) : ZMod dM) := by
      have hp_u : IsUnit (p : ZMod dM) := (ZMod.isUnit_iff_coprime p dM).mpr hcoppdM
      apply hp_u.mul_left_cancel
      have h1 : (p : ZMod dM) * πM (((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := by
        have hM1 : ((p : ZMod M) * (((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) : ZMod M)) = 1 := by
          rw [show (p : ZMod M) = ((ZMod.unitOfCoprime p hcoppM : (ZMod M)ˣ) : ZMod M) by simp]
          exact Units.mul_inv _
        simpa [map_mul, map_natCast, map_one] using congrArg πM hM1
      have h2 : (p : ZMod dM) * (((ZMod.unitOfCoprime p hcoppdM)⁻¹ : (ZMod dM)ˣ) : ZMod dM) = 1 := by
        rw [show (p : ZMod dM) = ((ZMod.unitOfCoprime p hcoppdM : (ZMod dM)ˣ) : ZMod dM) by simp]
        exact Units.mul_inv _
      rw [h1, h2]
    have h1d_bij : ∀ {A B : ℕ} [NeZero A] [NeZero B] (hBA : B ∣ A) (a α β : ZMod A) (hα : IsUnit α)
        (g : ZMod A → ℂ),
        ∑ t ∈ Finset.univ.filter (fun t : ZMod A => ZMod.castHom hBA (ZMod B) t = ZMod.castHom hBA (ZMod B) a),
          g (α * t + β) =
        ∑ t' ∈ Finset.univ.filter (fun t' : ZMod A => ZMod.castHom hBA (ZMod B) t' = ZMod.castHom hBA (ZMod B) (α * a + β)),
          g t' := by
      intro A B _ _ hBA a α β hα g
      set π := ZMod.castHom hBA (ZMod B)
      rcases hα with ⟨uα, rfl⟩
      let φ : ZMod A ≃ ZMod A :=
        { toFun := fun t => (uα : ZMod A) * t + β
          invFun := fun t' => (uα⁻¹ : (ZMod A)ˣ) * (t' - β)
          left_inv := fun t => by
            calc ((uα⁻¹ : (ZMod A)ˣ) : ZMod A) * ((uα : ZMod A) * t + β - β)
                = (((uα⁻¹ : (ZMod A)ˣ) : ZMod A) * (uα : ZMod A)) * t := by ring
              _ = t := by rw [Units.inv_mul, one_mul]
          right_inv := fun t' => by
            calc (uα : ZMod A) * (((uα⁻¹ : (ZMod A)ˣ) : ZMod A) * (t' - β)) + β
                = ((uα : ZMod A) * ((uα⁻¹ : (ZMod A)ˣ) : ZMod A)) * (t' - β) + β := by ring
              _ = t' := by rw [Units.mul_inv, one_mul]; ring }
      have hmap : (Finset.univ.filter (fun t : ZMod A => π t = π a)).map φ.toEmbedding =
          Finset.univ.filter (fun t' : ZMod A => π t' = π ((uα : ZMod A) * a + β)) := by
        ext t'
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨t, ht, rfl⟩
          change π ((uα : ZMod A) * t + β) = π ((uα : ZMod A) * a + β)
          simp only [map_add, map_mul, ht]
        · intro ht'
          refine ⟨φ.symm t', ?_, φ.apply_symm_apply t'⟩
          have hπu : IsUnit (π (uα : ZMod A)) := (Units.isUnit uα).map π
          apply hπu.mul_left_cancel
          have h1 : π (uα : ZMod A) * π (φ.symm t') + π β = π t' := by
            have h0 : π ((uα : ZMod A) * φ.symm t' + β) = π t' := congrArg π (φ.apply_symm_apply t')
            rwa [map_add, map_mul] at h0
          have h2 : π (uα : ZMod A) * π a + π β = π t' := by rw [ht', map_add, map_mul]
          exact add_right_cancel (h1.trans h2.symm)
      rw [← hmap, Finset.sum_map]; rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro f ⟨u, n, z, d⟩
      unfold adelicTransferOp3D towerPullback3D
      dsimp only [πM] at hπM_upInv
      simp only [map_mul, map_ofNat, map_sub, map_one, map_add, map_intCast, hπM_upInv]
    · intro F ⟨u, n, z, d⟩
      have hu2 : IsUnit (2 : ZMod M) := (ZMod.isUnit_iff_coprime 2 M).mpr hcop2M
      have huR : IsUnit ((((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) : ZMod M) * 2) := (Units.isUnit _).mul hu2
      unfold towerFiberAvg3D adelicTransferOp3D
      dsimp only
      simp only [Finset.sum_add_distrib, mul_add]
      congr 1
      · congr 1
        change ∑ n' ∈ Finset.univ.filter (fun t : ZMod M => πM t = πM n),
            ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => πM t = πM z),
              ∑ d' ∈ Finset.univ.filter (fun t : ZMod L' => πL t = πL d),
                F (unitTwo3D p hp_odd * u, 2 * n', 2 * z', d') =
          ∑ n' ∈ Finset.univ.filter (fun t : ZMod M => πM t = πM (2 * n)),
            ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => πM t = πM (2 * z)),
              ∑ d' ∈ Finset.univ.filter (fun t : ZMod L' => πL t = πL d),
                F (unitTwo3D p hp_odd * u, n', z', d')
        have hinnerZ : ∀ n' : ZMod M,
            ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => πM t = πM z),
              ∑ d' ∈ Finset.univ.filter (fun t : ZMod L' => πL t = πL d),
                F (unitTwo3D p hp_odd * u, 2 * n', 2 * z', d') =
            ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => πM t = πM (2 * z)),
              ∑ d' ∈ Finset.univ.filter (fun t : ZMod L' => πL t = πL d),
                F (unitTwo3D p hp_odd * u, 2 * n', z', d') := fun n' => by
          simpa only [add_zero] using h1d_bij hdM z 2 0 hu2 (fun t =>
            ∑ d' ∈ Finset.univ.filter (fun s : ZMod L' => πL s = πL d), F (unitTwo3D p hp_odd * u, 2 * n', t, d'))
        simp_rw [hinnerZ]
        simpa only [add_zero] using h1d_bij hdM n 2 0 hu2 (fun t =>
          ∑ z' ∈ Finset.univ.filter (fun s : ZMod M => πM s = πM (2 * z)),
            ∑ d' ∈ Finset.univ.filter (fun s : ZMod L' => πL s = πL d), F (unitTwo3D p hp_odd * u, t, z', d'))
      · by_cases hu : u = trigUnit3D p hp_odd
        · simp only [hu, ↓reduceIte]
          set fac : ℂ := 1 / ((((M / dM : ℕ) : ℂ) ^ 2) * ((L' / dL : ℕ) : ℂ))
          change fac * ∑ n' ∈ Finset.univ.filter (fun t : ZMod M => πM t = πM n),
              ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => πM t = πM z),
                ∑ d' ∈ Finset.univ.filter (fun t : ZMod L' => πL t = πL d),
                  (1 / (p : ℂ)) * ∑ u' : (ZMod p)ˣ,
                    F (u', ((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) * (2 * n' - 1),
                      2 * z' + (c : ZMod M), d' + 1) =
            (1 / (p : ℂ)) * ∑ u' : (ZMod p)ˣ, fac *
              ∑ n' ∈ Finset.univ.filter (fun t : ZMod M => πM t = πM (((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) * (2 * n - 1))),
                ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => πM t = πM (2 * z + (c : ZMod M))),
                  ∑ d' ∈ Finset.univ.filter (fun t : ZMod L' => πL t = πL (d + 1)),
                    F (u', n', z', d')
          simp_rw [← Finset.mul_sum]
          have hswap : fac * ((1 / (p : ℂ)) *
              ∑ n' ∈ Finset.univ.filter (fun t : ZMod M => πM t = πM n),
                ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => πM t = πM z),
                  ∑ d' ∈ Finset.univ.filter (fun t : ZMod L' => πL t = πL d),
                    ∑ u' : (ZMod p)ˣ,
                      F (u', ((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) * (2 * n' - 1),
                        2 * z' + (c : ZMod M), d' + 1)) =
              (1 / (p : ℂ)) * (fac * ∑ u' : (ZMod p)ˣ,
                ∑ n' ∈ Finset.univ.filter (fun t : ZMod M => πM t = πM n),
                  ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => πM t = πM z),
                    ∑ d' ∈ Finset.univ.filter (fun t : ZMod L' => πL t = πL d),
                      F (u', ((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) * (2 * n' - 1),
                        2 * z' + (c : ZMod M), d' + 1)) := by
            have hcomm : ∑ n' ∈ Finset.univ.filter (fun t : ZMod M => πM t = πM n),
                ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => πM t = πM z),
                  ∑ d' ∈ Finset.univ.filter (fun t : ZMod L' => πL t = πL d),
                    ∑ u' : (ZMod p)ˣ,
                      F (u', ((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) * (2 * n' - 1),
                        2 * z' + (c : ZMod M), d' + 1) =
                ∑ u' : (ZMod p)ˣ,
                  ∑ n' ∈ Finset.univ.filter (fun t : ZMod M => πM t = πM n),
                    ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => πM t = πM z),
                      ∑ d' ∈ Finset.univ.filter (fun t : ZMod L' => πL t = πL d),
                        F (u', ((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) * (2 * n' - 1),
                          2 * z' + (c : ZMod M), d' + 1) := by
              conv_lhs =>
                arg 2; ext n'
                arg 2; ext z'
                rw [Finset.sum_comm]
              conv_lhs =>
                arg 2; ext n'
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
            rw [hcomm]; ring
          rw [hswap]
          congr 2
          apply Finset.sum_congr rfl; intro u' _
          have hinnerD : ∀ n' z' : ZMod M,
              ∑ d' ∈ Finset.univ.filter (fun t : ZMod L' => πL t = πL d),
                F (u', ((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) * (2 * n' - 1),
                  2 * z' + (c : ZMod M), d' + 1) =
              ∑ d' ∈ Finset.univ.filter (fun t : ZMod L' => πL t = πL (d + 1)),
                F (u', ((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) * (2 * n' - 1),
                  2 * z' + (c : ZMod M), d') := fun n' z' => by
            simpa only [one_mul] using h1d_bij hdL d 1 1 isUnit_one (fun t =>
              F (u', ((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) * (2 * n' - 1), 2 * z' + (c : ZMod M), t))
          simp_rw [hinnerD]
          have hinnerZ : ∀ n' : ZMod M,
              ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => πM t = πM z),
                ∑ d' ∈ Finset.univ.filter (fun t : ZMod L' => πL t = πL (d + 1)),
                  F (u', ((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) * (2 * n' - 1), 2 * z' + (c : ZMod M), d') =
              ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => πM t = πM (2 * z + (c : ZMod M))),
                ∑ d' ∈ Finset.univ.filter (fun t : ZMod L' => πL t = πL (d + 1)),
                  F (u', ((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) * (2 * n' - 1), z', d') := fun n' =>
            h1d_bij hdM z 2 (c : ZMod M) hu2 (fun t =>
              ∑ d' ∈ Finset.univ.filter (fun s : ZMod L' => πL s = πL (d + 1)),
                F (u', ((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) * (2 * n' - 1), t, d'))
          simp_rw [hinnerZ]
          have haff : ∀ t : ZMod M,
              (((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * t - 1) =
                ((((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) : ZMod M) * 2) * t +
                  (-(((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) : ZMod M)) := fun t => by ring
          simp_rw [haff]
          exact h1d_bij hdM n _ _ huR (fun t =>
            ∑ z' ∈ Finset.univ.filter (fun s : ZMod M => πM s = πM (2 * z + (c : ZMod M))),
              ∑ d' ∈ Finset.univ.filter (fun s : ZMod L' => πL s = πL (d + 1)), F (u', t, z', d'))
        · simp [hu]
    · intro f1 f2 hEq
      have hsurjM : Function.Surjective πM := fun a => ⟨(a.val : ZMod M), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
      have hsurjL : Function.Surjective πL := fun a => ⟨(a.val : ZMod L'), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
      funext ⟨u, a, b, e⟩
      rcases hsurjM a with ⟨n, rfl⟩
      rcases hsurjM b with ⟨z, rfl⟩
      rcases hsurjL e with ⟨d, rfl⟩
      exact congrFun hEq (u, n, z, d)
    · intro f hf u
      have hgroup : ∀ {A B : ℕ} [NeZero A] [NeZero B] (hBA : B ∣ A) (g : ZMod B → ℂ),
          ∑ t : ZMod A, g (ZMod.castHom hBA (ZMod B) t) = ((A / B : ℕ) : ℂ) * ∑ a : ZMod B, g a := by
        intro A B _ _ hBA g
        set π := ZMod.castHom hBA (ZMod B)
        rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        have h1 : ∀ a ∈ (Finset.univ : Finset (ZMod B)),
            ∑ t ∈ Finset.univ.filter (fun t : ZMod A => π t = a), g (π t) = ((A / B : ℕ) : ℂ) * g a := by
          intro a _
          have h2 : ∑ t ∈ Finset.univ.filter (fun t : ZMod A => π t = a), g (π t) =
              ∑ _t ∈ Finset.univ.filter (fun t : ZMod A => π t = a), g a :=
            Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
          rw [h2, Finset.sum_const, zmod_castHom_fiber_card_b16 hBA a, nsmul_eq_mul]
        rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
      change ∑ n : ZMod M, ∑ z : ZMod M, ∑ d : ZMod L', f (u, πM n, πM z, πL d) = 0
      have hD : ∀ n z : ZMod M, ∑ d : ZMod L', f (u, πM n, πM z, πL d) =
          ((L' / dL : ℕ) : ℂ) * ∑ e : ZMod dL, f (u, πM n, πM z, e) := fun n z =>
        hgroup hdL (fun e => f (u, πM n, πM z, e))
      simp_rw [hD, ← Finset.mul_sum]
      have hZ : ∀ n : ZMod M, ∑ z : ZMod M, ∑ e : ZMod dL, f (u, πM n, πM z, e) =
          ((M / dM : ℕ) : ℂ) * ∑ b : ZMod dM, ∑ e : ZMod dL, f (u, πM n, b, e) := fun n =>
        hgroup hdM (fun b => ∑ e : ZMod dL, f (u, πM n, b, e))
      simp_rw [hZ, ← Finset.mul_sum]
      rw [hgroup hdM (fun a => ∑ b : ZMod dM, ∑ e : ZMod dL, f (u, a, b, e)), hf u, mul_zero, mul_zero, mul_zero]
  exact ⟨⟨hM3_sum, hVperp3, hM3_perron, hSpec3_le⟩,
    ⟨hF1, fun L ξ η hfix g x => by rw [hFL L ξ η g x, hfix]⟩,
    fun hdM hdL => hTower3 hdM hdL⟩

/-! ## §4 (`[JT3]` + `[JS3B]`++): Universal `3D` Commutator Zero-Depth-Drift Transitivity, `3D` Primitivity & Exponential Mixing, & Complete `3D` Lock Dichotomy -/

/-- **§4A (`[JT3]`): Universal `3D` Commutator Zero-Depth-Drift & Full `(ZMod M)^2 × ZMod L'` Transitivity**.
For **EVERY** odd prime `p ≥ 3`, **EVERY** `M ≥ 1` (`Nat.Coprime M (2 * p)`), **EVERY** `c : ℤ`, and
**EVERY** `L' ≥ 1` (NO coprimality restriction on `L'`!):
1. In `Equiv.Perm (ZMod M × ZMod M × ZMod L')`, the pure horizontal commutator `H_3 = τ_1^2 τ_2⁻¹`
   and pure vertical commutator `V_3 = τ_2^p τ_1^{-2}` (where `τ_1 = R D R⁻¹ D⁻¹`, `τ_2 = R τ_1 R⁻¹`)
   translate `(n, z)` by `(2(p - 1)/p^2, 0)` and `(0, -2(p - 1) c)` respectively while having
   **EXACTLY ZERO `d`-DRIFT (`Δd = 0 mod L'`)**!
2. Consequently, whenever `Nat.Coprime M (p - 1)` AND `IsUnit (c : ZMod M)`, the subgroup generated by
   `{D_3, R_3}` acts **`100%` transitively on `ZMod M × ZMod M × ZMod L'`** for **EVERY `L' ≥ 1`**! -/
theorem universal_3d_commutator_zero_depth_drift_and_transitivity {p M L' : ℕ} {c : ℤ}
    [NeZero M] [NeZero L'] (hcopM : Nat.Coprime M (2 * p)) :
    let hcoppM : Nat.Coprime p M := (hcopM.coprime_dvd_right (dvd_mul_left p 2)).symm
    let upInv : ZMod M := ((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ)
    ∃ (eD eR : Equiv.Perm (ZMod M × ZMod M × ZMod L')),
      (∀ s, eD s = (2 * s.1, 2 * s.2.1, s.2.2)) ∧
      (∀ s, eR s = (upInv * (2 * s.1 - 1), 2 * s.2.1 + (c : ZMod M), s.2.2 + 1)) ∧
      (let τ1 : Equiv.Perm (ZMod M × ZMod M × ZMod L') := eR * eD * eR⁻¹ * eD⁻¹
       let τ2 : Equiv.Perm (ZMod M × ZMod M × ZMod L') := eR * τ1 * eR⁻¹
       let H3 : Equiv.Perm (ZMod M × ZMod M × ZMod L') := τ1 ^ 2 * τ2⁻¹
       let V3 : Equiv.Perm (ZMod M × ZMod M × ZMod L') := τ2 ^ p * (τ1 ^ 2)⁻¹
       (∀ s, τ1 s = (s.1 + upInv, s.2.1 - (c : ZMod M), s.2.2)) ∧
       (∀ s, τ2 s = (s.1 + 2 * upInv ^ 2, s.2.1 - 2 * (c : ZMod M), s.2.2)) ∧
       (∀ s, H3 s = (s.1 + 2 * ((p : ZMod M) - 1) * upInv ^ 2, s.2.1, s.2.2)) ∧
       (∀ s, V3 s = (s.1, s.2.1 - 2 * ((p : ZMod M) - 1) * (c : ZMod M), s.2.2)) ∧
       (Nat.Coprime M (p - 1) → IsUnit (c : ZMod M) → 3 ≤ p →
         ∀ s1 s2 : ZMod M × ZMod M × ZMod L',
           ∃ g ∈ Subgroup.closure ({eD, eR} : Set (Equiv.Perm (ZMod M × ZMod M × ZMod L'))), g s1 = s2)) := by
  dsimp only
  have hcop2M : Nat.Coprime 2 M := (hcopM.coprime_dvd_right (dvd_mul_right 2 p)).symm
  have hcoppM : Nat.Coprime p M := (hcopM.coprime_dvd_right (dvd_mul_left p 2)).symm
  set upInv : ZMod M := (((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) : ZMod M)
  set u2Inv : ZMod M := (((ZMod.unitOfCoprime 2 hcop2M)⁻¹ : (ZMod M)ˣ) : ZMod M)
  have hup_mul : (p : ZMod M) * upInv = 1 := by
    rw [show (p : ZMod M) = ((ZMod.unitOfCoprime p hcoppM : (ZMod M)ˣ) : ZMod M) by simp]
    exact Units.mul_inv _
  have hu2_mul : (2 : ZMod M) * u2Inv = 1 := by
    rw [show (2 : ZMod M) = ((ZMod.unitOfCoprime 2 hcop2M : (ZMod M)ˣ) : ZMod M) by simp]
    exact Units.mul_inv _
  obtain ⟨eD, heD⟩ := equiv_D3_zmod_b16 (L' := L') hcop2M
  obtain ⟨eR, heR⟩ := equiv_R3_zmod_b16 (L' := L') c hcop2M hcoppM
  have heD_inv : ∀ s : ZMod M × ZMod M × ZMod L', eD⁻¹ s = (u2Inv * s.1, u2Inv * s.2.1, s.2.2) := by
    intro ⟨a, b, d⟩
    apply eD.injective
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, heD]
    symm
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · dsimp only; rw [← mul_assoc, hu2_mul, one_mul]
    · dsimp only; rw [← mul_assoc, hu2_mul, one_mul]
  have heR_inv : ∀ s : ZMod M × ZMod M × ZMod L',
      eR⁻¹ s = (u2Inv * ((p : ZMod M) * s.1 + 1), u2Inv * (s.2.1 - (c : ZMod M)), s.2.2 - 1) := by
    intro ⟨a, b, d⟩
    apply eR.injective
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, heR]
    symm
    refine Prod.ext ?_ (Prod.ext ?_ (by dsimp only; ring))
    · dsimp only
      calc upInv * (2 * (u2Inv * ((p : ZMod M) * a + 1)) - 1)
          = upInv * (((2 * u2Inv) * ((p : ZMod M) * a + 1)) - 1) := by ring
        _ = ((p : ZMod M) * upInv) * a := by rw [hu2_mul, one_mul]; ring
        _ = a := by rw [hup_mul, one_mul]
    · dsimp only
      calc 2 * (u2Inv * (b - (c : ZMod M))) + (c : ZMod M)
          = (2 * u2Inv) * (b - (c : ZMod M)) + (c : ZMod M) := by ring
        _ = b := by rw [hu2_mul, one_mul]; ring
  let τ1 : Equiv.Perm (ZMod M × ZMod M × ZMod L') := eR * eD * eR⁻¹ * eD⁻¹
  let τ2 : Equiv.Perm (ZMod M × ZMod M × ZMod L') := eR * τ1 * eR⁻¹
  let H3 : Equiv.Perm (ZMod M × ZMod M × ZMod L') := τ1 ^ 2 * τ2⁻¹
  let V3 : Equiv.Perm (ZMod M × ZMod M × ZMod L') := τ2 ^ p * (τ1 ^ 2)⁻¹
  have hτ1 : ∀ s, τ1 s = (s.1 + upInv, s.2.1 - (c : ZMod M), s.2.2) := by
    intro ⟨a, b, d⟩
    change eR (eD (eR⁻¹ (eD⁻¹ (a, b, d)))) = _
    rw [heD_inv, heR_inv, heD, heR]
    refine Prod.ext ?_ (Prod.ext ?_ (by ring))
    · calc upInv * (2 * (2 * (u2Inv * ((p : ZMod M) * (u2Inv * a) + 1))) - 1)
          = upInv * ((2 * u2Inv) * (2 * u2Inv * ((p : ZMod M) * a) + 2) - 1) := by ring
        _ = ((p : ZMod M) * upInv) * a + upInv := by rw [hu2_mul, one_mul, one_mul]; ring
        _ = a + upInv := by rw [hup_mul, one_mul]
    · calc 2 * (2 * (u2Inv * (u2Inv * b - (c : ZMod M)))) + (c : ZMod M)
          = (2 * u2Inv) * ((2 * u2Inv) * b - 2 * (c : ZMod M)) + (c : ZMod M) := by ring
        _ = b - (c : ZMod M) := by rw [hu2_mul, one_mul, one_mul]; ring
  have hτ1_pow : ∀ (k : ℕ) (s : ZMod M × ZMod M × ZMod L'),
      (τ1 ^ k) s = (s.1 + (k : ZMod M) * upInv, s.2.1 - (k : ZMod M) * (c : ZMod M), s.2.2) := by
    intro k; induction k with
    | zero => intro s; simp
    | succ k ih =>
      intro ⟨a, b, d⟩
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hτ1]
      refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> (push_cast; ring)
  have hτ2 : ∀ s, τ2 s = (s.1 + 2 * upInv ^ 2, s.2.1 - 2 * (c : ZMod M), s.2.2) := by
    intro ⟨a, b, d⟩
    change eR (τ1 (eR⁻¹ (a, b, d))) = _
    rw [heR_inv, hτ1, heR]
    refine Prod.ext ?_ (Prod.ext ?_ (by ring))
    · calc upInv * (2 * (u2Inv * ((p : ZMod M) * a + 1) + upInv) - 1)
          = upInv * ((2 * u2Inv) * ((p : ZMod M) * a + 1) + 2 * upInv - 1) := by ring
        _ = ((p : ZMod M) * upInv) * a + 2 * upInv ^ 2 := by rw [hu2_mul, one_mul]; ring
        _ = a + 2 * upInv ^ 2 := by rw [hup_mul, one_mul]
    · calc 2 * (u2Inv * (b - (c : ZMod M)) - (c : ZMod M)) + (c : ZMod M)
          = (2 * u2Inv) * (b - (c : ZMod M)) - 2 * (c : ZMod M) + (c : ZMod M) := by ring
        _ = b - 2 * (c : ZMod M) := by rw [hu2_mul, one_mul]; ring
  have hτ2_pow : ∀ (k : ℕ) (s : ZMod M × ZMod M × ZMod L'),
      (τ2 ^ k) s = (s.1 + (k : ZMod M) * (2 * upInv ^ 2), s.2.1 - (k : ZMod M) * (2 * (c : ZMod M)), s.2.2) := by
    intro k; induction k with
    | zero => intro s; simp
    | succ k ih =>
      intro ⟨a, b, d⟩
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hτ2]
      refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> (push_cast; ring)
  have hτ2_inv : ∀ s, τ2⁻¹ s = (s.1 - 2 * upInv ^ 2, s.2.1 + 2 * (c : ZMod M), s.2.2) := by
    intro ⟨a, b, d⟩
    apply τ2.injective; rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, hτ2]
    refine Prod.ext (by ring) (Prod.ext (by ring) rfl)
  have hτ1sq_inv : ∀ s, (τ1 ^ 2)⁻¹ s = (s.1 - 2 * upInv, s.2.1 + 2 * (c : ZMod M), s.2.2) := by
    intro ⟨a, b, d⟩
    apply (τ1 ^ 2).injective; rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, hτ1_pow]
    refine Prod.ext (by push_cast; ring) (Prod.ext (by push_cast; ring) rfl)
  have hH3 : ∀ s, H3 s = (s.1 + 2 * ((p : ZMod M) - 1) * upInv ^ 2, s.2.1, s.2.2) := by
    intro ⟨a, b, d⟩
    change (τ1 ^ 2) (τ2⁻¹ (a, b, d)) = _
    rw [hτ2_inv, hτ1_pow]
    refine Prod.ext ?_ (Prod.ext (by push_cast; ring) rfl)
    calc a - 2 * upInv ^ 2 + ((2 : ℕ) : ZMod M) * upInv
        = a - 2 * upInv ^ 2 + 2 * (((p : ZMod M) * upInv) * upInv) := by rw [hup_mul, one_mul]; push_cast; ring
      _ = a + 2 * ((p : ZMod M) - 1) * upInv ^ 2 := by ring
  have hV3 : ∀ s, V3 s = (s.1, s.2.1 - 2 * ((p : ZMod M) - 1) * (c : ZMod M), s.2.2) := by
    intro ⟨a, b, d⟩
    change (τ2 ^ p) ((τ1 ^ 2)⁻¹ (a, b, d)) = _
    rw [hτ1sq_inv, hτ2_pow]
    refine Prod.ext ?_ (Prod.ext (by ring) rfl)
    calc a - 2 * upInv + (p : ZMod M) * (2 * upInv ^ 2)
        = a - 2 * upInv + 2 * (((p : ZMod M) * upInv) * upInv) := by ring
      _ = a := by rw [hup_mul, one_mul]; ring
  have hH3_pow : ∀ (k : ℕ) (s : ZMod M × ZMod M × ZMod L'),
      (H3 ^ k) s = (s.1 + (k : ZMod M) * (2 * ((p : ZMod M) - 1) * upInv ^ 2), s.2.1, s.2.2) := by
    intro k; induction k with
    | zero => intro s; simp
    | succ k ih =>
      intro ⟨a, b, d⟩; rw [pow_succ', Equiv.Perm.mul_apply, ih, hH3]
      refine Prod.ext (by push_cast; ring) (Prod.ext rfl rfl)
  have hV3_pow : ∀ (k : ℕ) (s : ZMod M × ZMod M × ZMod L'),
      (V3 ^ k) s = (s.1, s.2.1 - (k : ZMod M) * (2 * ((p : ZMod M) - 1) * (c : ZMod M)), s.2.2) := by
    intro k; induction k with
    | zero => intro s; simp
    | succ k ih =>
      intro ⟨a, b, d⟩; rw [pow_succ', Equiv.Perm.mul_apply, ih, hV3]
      refine Prod.ext rfl (Prod.ext (by push_cast; ring) rfl)
  refine ⟨eD, eR, heD, heR, hτ1, hτ2, hH3, hV3, ?_⟩
  intro hcop_pm1 huc hp3 s1 s2
  let G := Subgroup.closure ({eD, eR} : Set (Equiv.Perm (ZMod M × ZMod M × ZMod L')))
  have heD_mem : eD ∈ G := Subgroup.subset_closure (by simp)
  have heR_mem : eR ∈ G := Subgroup.subset_closure (by simp)
  have hτ1_mem : τ1 ∈ G :=
    Subgroup.mul_mem G (Subgroup.mul_mem G (Subgroup.mul_mem G heR_mem heD_mem) (Subgroup.inv_mem G heR_mem))
      (Subgroup.inv_mem G heD_mem)
  have hτ2_mem : τ2 ∈ G := Subgroup.mul_mem G (Subgroup.mul_mem G heR_mem hτ1_mem) (Subgroup.inv_mem G heR_mem)
  have hH3_mem : H3 ∈ G := Subgroup.mul_mem G (Subgroup.pow_mem G hτ1_mem 2) (Subgroup.inv_mem G hτ2_mem)
  have hV3_mem : V3 ∈ G := Subgroup.mul_mem G (Subgroup.pow_mem G hτ2_mem p) (Subgroup.inv_mem G (Subgroup.pow_mem G hτ1_mem 2))
  have hpm1_unit : IsUnit ((p : ZMod M) - 1) := by
    have hcast : ((p - 1 : ℕ) : ZMod M) = (p : ZMod M) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    rw [← hcast]
    exact (ZMod.isUnit_iff_coprime (p - 1) M).mpr hcop_pm1.symm
  have hu2 : IsUnit (2 : ZMod M) := (ZMod.isUnit_iff_coprime 2 M).mpr hcop2M
  have hupInv_u : IsUnit upInv := Units.isUnit _
  have hα_u : IsUnit (2 * ((p : ZMod M) - 1) * upInv ^ 2) := (hu2.mul hpm1_unit).mul (hupInv_u.pow 2)
  have hβ_u : IsUnit (2 * ((p : ZMod M) - 1) * (c : ZMod M)) := (hu2.mul hpm1_unit).mul huc
  -- Step 1: Any `(n1, z1, d) ↦ (n2, z2, d)` (same `d`) is achieved by `V3^k2 * H3^k1 ∈ G`!
  have hSameD : ∀ (a1 b1 a2 b2 : ZMod M) (d : ZMod L'),
      ∃ g ∈ G, g (a1, b1, d) = (a2, b2, d) := by
    intro a1 b1 a2 b2 d
    rcases hα_u with ⟨uα, huα⟩
    rcases hβ_u with ⟨uβ, huβ⟩
    set k1 : ℕ := ((a2 - a1) * ((uα⁻¹ : (ZMod M)ˣ) : ZMod M)).val
    set k2 : ℕ := ((b1 - b2) * ((uβ⁻¹ : (ZMod M)ˣ) : ZMod M)).val
    refine ⟨V3 ^ k2 * H3 ^ k1, Subgroup.mul_mem G (Subgroup.pow_mem G hV3_mem k2) (Subgroup.pow_mem G hH3_mem k1), ?_⟩
    rw [Equiv.Perm.mul_apply, hH3_pow, hV3_pow]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · dsimp only; rw [ZMod.natCast_zmod_val, ← huα, mul_assoc, Units.inv_mul, mul_one]; ring
    · dsimp only; rw [ZMod.natCast_zmod_val, ← huβ, mul_assoc, Units.inv_mul, mul_one]; ring
  -- Step 2: Shift `d` from `s1.2.2` to `s2.2.2` via `eR^kD`, then align `(n, z)` via `hSameD`!
  set kD : ℕ := (s2.2.2 - s1.2.2).val
  have heR_d : ∀ (k : ℕ) (s : ZMod M × ZMod M × ZMod L'), ((eR ^ k) s).2.2 = s.2.2 + (k : ZMod L') := by
    intro k; induction k with
    | zero => intro s; simp
    | succ k ih => intro s; rw [pow_succ', Equiv.Perm.mul_apply, heR, ih]; push_cast; ring
  have hd_match : ((eR ^ kD) s1).2.2 = s2.2.2 := by
    rw [heR_d, ZMod.natCast_zmod_val]; ring
  obtain ⟨g0, hg0_mem, hg0_eq⟩ := hSameD ((eR ^ kD) s1).1 ((eR ^ kD) s1).2.1 s2.1 s2.2.1 s2.2.2
  refine ⟨g0 * eR ^ kD, Subgroup.mul_mem G hg0_mem (Subgroup.pow_mem G heR_mem kD), ?_⟩
  rw [Equiv.Perm.mul_apply]
  have hmid : (eR ^ kD) s1 = (((eR ^ kD) s1).1, ((eR ^ kD) s1).2.1, s2.2.2) :=
    Prod.ext rfl (Prod.ext rfl hd_match)
  rw [hmid, hg0_eq]

/-- **§4B (`[JS3B]` + `[JT3]`++): Universal Unlocked `3D` Primitivity, Exponential `3D` Mixing, & Strict `3D` Spectral Gap**.
For **EVERY** odd prime `p ≥ 3`, **EVERY** `M ≥ 1` with `Nat.Coprime M (2 * p * (p - 1))`, **EVERY** `c : ℤ`
with `IsUnit (c : ZMod M)`, and **EVERY `L' ≥ 1`** (ARBITRARY `L'`, ZERO extra locks!):
1. **Unconditional Exponential `3D` Mixing on `V_⊥^{(3D)}`**: `∃ C > 0, θ ∈ [0, 1)` such that for EVERY `F`
   with `IsThreeDimZeroMean p M L' F`, EVERY `t : ℕ`, and EVERY `x`:
   `‖((p : ℂ) / ((p : ℂ) + 1)) ^ t * ((M^{(3D)})^[t] F x)‖ ≤ C * θ ^ t * sup_y ‖F y‖`;
2. **Strict `3D` Spectral Gap on `V_⊥^{(3D)}`**: For EVERY eigenvalue `λ` on `V_⊥^{(3D)}`, **`‖λ‖ < (p + 1) / p`**;
3. **Exact `3D` Peripheral Rigidity**: `‖λ‖ = (p + 1) / p ⇒ λ = (p + 1) / p ∧ ∃ α ≠ 0, ∀ x, F x = α * v_p(x.1)`! -/
theorem universal_unlocked_3d_primitivity_and_exponential_spectral_gap {p M L' : ℕ} {c : ℤ}
    [Fact (Nat.Prime p)] [NeZero M] [NeZero L'] (hp3 : 3 ≤ p) (hp_odd : p % 2 = 1)
    (hcopM : Nat.Coprime M (2 * p * (p - 1))) (huc : IsUnit (c : ZMod M)) :
    let hcoppM : Nat.Coprime p M := (hcopM.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left p 2) _)).symm
    (∃ (C θ : ℝ), 0 < C ∧ 0 ≤ θ ∧ θ < 1 ∧
      ∀ (F : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L' → ℂ), IsThreeDimZeroMean p M L' F →
        ∀ (t : ℕ) (x : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L'),
          ‖(((p : ℂ) / ((p : ℂ) + 1)) ^ t) * ((adelicTransferOp3D p M L' c hp_odd hcoppM)^[t] F x)‖ ≤
            C * θ ^ t * (Finset.univ.sup' Finset.univ_nonempty (fun y => ‖F y‖))) ∧
    (∀ (lam : ℂ) (F : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L' → ℂ),
      IsThreeDimZeroMean p M L' F → (∃ x, F x ≠ 0) →
      (∀ x, adelicTransferOp3D p M L' c hp_odd hcoppM F x = lam * F x) →
      ‖lam‖ < ((p : ℝ) + 1) / (p : ℝ)) ∧
    (∀ (lam : ℂ) (F : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L' → ℂ),
      (∃ x, F x ≠ 0) →
      (∀ x, adelicTransferOp3D p M L' c hp_odd hcoppM F x = lam * F x) →
      ‖lam‖ = ((p : ℝ) + 1) / (p : ℝ) →
      lam = ((p : ℂ) + 1) / (p : ℂ) ∧
        ∃ α : ℂ, α ≠ 0 ∧ ∀ x, F x = α * (perronWeight3D p hp_odd x.1 : ℂ)) := by
  dsimp only
  have hp : Nat.Prime p := Fact.out
  have hcop2pM : Nat.Coprime M (2 * p) := hcopM.coprime_dvd_right (dvd_mul_right (2 * p) (p - 1))
  have hcop_pm1 : Nat.Coprime M (p - 1) := hcopM.coprime_dvd_right (dvd_mul_left (p - 1) (2 * p))
  have hcoppM : Nat.Coprime p M := (hcop2pM.coprime_dvd_right (dvd_mul_left p 2)).symm
  have hpR_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1R_pos : (0 : ℝ) < (p : ℝ) + 1 := by linarith
  have hpC_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp1C_ne : ((p : ℂ) + 1) ≠ 0 := by
    have : ((p + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa using this
  have hS3 := universal_3d_joint_fourier_monodromy_and_tower_split (p := p) (M := M) (L' := L') (c := c) hp3 hp_odd hcop2pM
  obtain ⟨⟨hM3_sum, hVperp3_inv, hM3_perron, _⟩, _, _⟩ := hS3
  obtain ⟨eD, eR, heD, heR, _, _, _, _, h3D_trans⟩ :=
    universal_3d_commutator_zero_depth_drift_and_transitivity (p := p) (M := M) (L' := L') (c := c) hcop2pM
  -- Active `3D` state space `Ω := ⟨2⟩_p × ZMod M × ZMod M × ZMod L'`!
  let G2 : Subgroup (ZMod p)ˣ := Subgroup.zpowers (unitTwo3D p hp_odd)
  let Ωu := { u : (ZMod p)ˣ // u ∈ G2 }
  let S3 := ZMod M × ZMod M × ZMod L'
  let Ω := Ωu × S3
  have h2_mem : unitTwo3D p hp_odd ∈ G2 := Subgroup.mem_zpowers _
  have htrig_mem : trigUnit3D p hp_odd ∈ G2 := Subgroup.inv_mem G2 h2_mem
  let trigΩ : Ωu := ⟨trigUnit3D p hp_odd, htrig_mem⟩
  let s0 : S3 := (0, 0, 0)
  let x0Ω : Ω := (trigΩ, s0)
  have : Nonempty Ω := ⟨x0Ω⟩
  let mul2Ω : Ωu → Ωu := fun u => ⟨unitTwo3D p hp_odd * u.1, Subgroup.mul_mem G2 h2_mem u.2⟩
  let vΩ : Ωu → ℝ := fun u => perronWeight3D p hp_odd u.1
  have hv_nn := perronWeight3D_nonneg_b16 (p := p) hp_odd
  have hv_pos_iff := perronWeight3D_pos_iff_b16 (p := p) hp_odd
  have hvΩ_pos : ∀ u : Ωu, 0 < vΩ u := fun u => (hv_pos_iff u.1).mpr u.2
  have hvΩ_ne : ∀ u : Ωu, vΩ u ≠ 0 := fun u => ne_of_gt (hvΩ_pos u)
  -- Exact row-stochastic `3D` Markov kernel `Q_ker` on `Ω`!
  let Q_ker : Ω → Ω → ℝ := fun x y =>
    (if y = (mul2Ω x.1, eD x.2) then ((p : ℝ) / ((p : ℝ) + 1)) * (vΩ y.1 / vΩ x.1) else 0) +
    (if x.1 = trigΩ ∧ y.2 = eR x.2 then ((1 : ℝ) / ((p : ℝ) + 1)) * (vΩ y.1 / vΩ x.1) else 0)
  have hQ_nn : ∀ x y : Ω, 0 ≤ Q_ker x y := by
    intro x y; dsimp only [Q_ker]
    have h1 : 0 ≤ if y = (mul2Ω x.1, eD x.2) then ((p : ℝ) / ((p : ℝ) + 1)) * (vΩ y.1 / vΩ x.1) else 0 := by
      split_ifs
      · exact mul_nonneg (by positivity) (div_nonneg (hvΩ_pos _).le (hvΩ_pos _).le)
      · exact le_refl 0
    have h2 : 0 ≤ if x.1 = trigΩ ∧ y.2 = eR x.2 then ((1 : ℝ) / ((p : ℝ) + 1)) * (vΩ y.1 / vΩ x.1) else 0 := by
      split_ifs
      · exact mul_nonneg (by positivity) (div_nonneg (hvΩ_pos _).le (hvΩ_pos _).le)
      · exact le_refl 0
    linarith
  have hQ_op_eq : ∀ (g : Ω → ℂ) (x : Ω),
      (∑ y : Ω, (Q_ker x y : ℂ) * g y) =
        (((p : ℂ) / ((p : ℂ) + 1)) * ((vΩ (mul2Ω x.1) : ℂ) / (vΩ x.1 : ℂ))) * g (mul2Ω x.1, eD x.2) +
        if x.1 = trigΩ then
          ((1 : ℂ) / ((p : ℂ) + 1)) * ∑ u' : Ωu, ((vΩ u' : ℂ) / (vΩ x.1 : ℂ)) * g (u', eR x.2)
        else 0 := by
    intro g x; dsimp only [Q_ker]
    simp only [Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single (mul2Ω x.1, eD x.2)]
      · simp
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hx : x.1 = trigΩ
      · simp only [hx, true_and, ↓reduceIte]
        rw [Fintype.sum_prod_type]
        have hinner : ∀ u' : Ωu,
            (∑ s : S3, ((if s = eR x.2 then ((1 : ℝ) / ((p : ℝ) + 1)) * (vΩ u' / vΩ trigΩ) else 0 : ℝ) : ℂ) * g (u', s)) =
              (((1 : ℂ) / ((p : ℂ) + 1)) * ((vΩ u' : ℂ) / (vΩ trigΩ : ℂ))) * g (u', eR x.2) := by
          intro u'
          rw [Finset.sum_eq_single (eR x.2)]
          · simp
          · intro s _ hs; simp [hs]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hinner, mul_assoc, ← Finset.mul_sum]
      · simp [hx]
  let extΩ : (Ω → ℂ) → ((ZMod p)ˣ × S3 → ℂ) := fun h x =>
    if hx : x.1 ∈ G2 then h (⟨x.1, hx⟩, x.2) else 0
  have hP_to_Q : ∀ (h : Ω → ℂ) (x : Ω),
      (((p : ℂ) / ((p : ℂ) + 1)) * adelicTransferOp3D p M L' c hp_odd hcoppM (extΩ h) (x.1.1, x.2)) / (vΩ x.1 : ℂ) =
        ∑ y : Ω, (Q_ker x y : ℂ) * (h y / (vΩ y.1 : ℂ)) := by
    intro h x
    rw [hQ_op_eq]
    have hvC : ∀ u : Ωu, (vΩ u : ℂ) ≠ 0 := fun u => Complex.ofReal_ne_zero.mpr (hvΩ_ne u)
    unfold adelicTransferOp3D
    simp only [mul_add, add_div]
    congr 1
    · have hmem2 : unitTwo3D p hp_odd * x.1.1 ∈ G2 := (mul2Ω x.1).2
      have h1 : extΩ h (unitTwo3D p hp_odd * x.1.1, 2 * x.2.1, 2 * x.2.2.1, x.2.2.2) = h (mul2Ω x.1, eD x.2) := by
        rw [heD x.2]; dsimp only [extΩ]; simp only [hmem2, ↓reduceDIte]; rfl
      rw [h1]
      have hne := hvC (mul2Ω x.1)
      field_simp [hne, hvC x.1, hp1C_ne]
    · have htrig_iff : x.1.1 = trigUnit3D p hp_odd ↔ x.1 = trigΩ :=
        ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      by_cases hx : x.1 = trigΩ
      · simp only [hx, ↓reduceIte]
        have htrig_val : (trigΩ : (ZMod p)ˣ) = trigUnit3D p hp_odd := rfl
        simp only [htrig_val, ↓reduceIte]
        have hsum_Ω : (∑ u' : (ZMod p)ˣ, extΩ h (u', ((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) * (2 * x.2.1 - 1),
            2 * x.2.2.1 + (c : ZMod M), x.2.2.2 + 1)) = ∑ u' : Ωu, h (u', eR x.2) := by
          have hrew : ∀ u' : (ZMod p)ˣ,
              extΩ h (u', ((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) * (2 * x.2.1 - 1),
                2 * x.2.2.1 + (c : ZMod M), x.2.2.2 + 1) =
              if hu' : u' ∈ G2 then h (⟨u', hu'⟩, eR x.2) else 0 := fun u' => by
            rw [heR x.2]
          simp_rw [hrew]
          have hsub : (∑ u' : (ZMod p)ˣ, if hu' : u' ∈ G2 then h (⟨u', hu'⟩, eR x.2) else 0) =
              ∑ u' ∈ Finset.univ.filter (· ∈ G2), if hu' : u' ∈ G2 then h (⟨u', hu'⟩, eR x.2) else 0 := by
            symm
            apply Finset.sum_subset (Finset.filter_subset _ _)
            intro u' _ hu'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu'
            simp only [hu', ↓reduceDIte]
          rw [hsub, ← Finset.sum_attach (Finset.univ.filter (· ∈ G2))]
          let e : { u' // u' ∈ Finset.univ.filter (· ∈ G2) } ≃ Ωu :=
            { toFun := fun u => ⟨u.1, (Finset.mem_filter.mp u.2).2⟩
              invFun := fun u => ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          refine Fintype.sum_equiv e _ _ (fun u => ?_)
          have hu' : u.1 ∈ G2 := (Finset.mem_filter.mp u.2).2
          simp only [hu', ↓reduceDIte]; rfl
        rw [hsum_Ω]
        have hterm : ∀ u' : Ωu, ((vΩ u' : ℂ) / (vΩ trigΩ : ℂ)) * (h (u', eR x.2) / (vΩ u' : ℂ)) =
            h (u', eR x.2) / (vΩ trigΩ : ℂ) := fun u' => by
          have hne := hvC u'; field_simp [hne, hvC trigΩ]
        simp_rw [hterm, ← Finset.sum_div]
        field_simp [hpC_ne, hp1C_ne, hvC trigΩ]
      · have hx1 : x.1.1 ≠ trigUnit3D p hp_odd := fun h' => hx (htrig_iff.mp h')
        simp [hx, hx1]
  have hQ_row : ∀ x : Ω, ∑ y : Ω, Q_ker x y = 1 := by
    intro x
    have h1 := hP_to_Q (fun y => (vΩ y.1 : ℂ)) x
    have hext_eq : extΩ (fun y => (vΩ y.1 : ℂ)) = fun z => (perronWeight3D p hp_odd z.1 : ℂ) := by
      funext ⟨u, s⟩; dsimp only [extΩ, vΩ]
      by_cases hu : u ∈ G2
      · simp only [hu, ↓reduceDIte]
      · simp only [hu, ↓reduceDIte]
        have h0 : perronWeight3D p hp_odd u = 0 := by
          have ha := hv_nn u
          have hb : ¬ 0 < perronWeight3D p hp_odd u := fun hp0 => hu ((hv_pos_iff u).mp hp0)
          linarith
        simp [h0]
    rw [hext_eq, hM3_perron] at h1
    have hsimp_r : ∀ y : Ω, (Q_ker x y : ℂ) * ((vΩ y.1 : ℂ) / (vΩ y.1 : ℂ)) = (Q_ker x y : ℂ) := fun y => by
      rw [div_self (Complex.ofReal_ne_zero.mpr (hvΩ_ne y.1)), mul_one]
    simp_rw [hsimp_r] at h1
    have hEqC : ((∑ y : Ω, Q_ker x y : ℝ) : ℂ) = 1 := by
      push_cast; rw [← h1]
      have hne := Complex.ofReal_ne_zero.mpr (hvΩ_ne x.1)
      dsimp only [vΩ] at hne ⊢
      field_simp [hpC_ne, hp1C_ne, hne]
    exact Complex.ofReal_injective hEqC
  have hQ_stat : ∀ y : Ω, ∑ x : Ω, vΩ x.1 * Q_ker x y = vΩ y.1 := by
    intro y; dsimp only [Q_ker]
    simp only [mul_add, Finset.sum_add_distrib]
    have hD_term : (∑ x : Ω, vΩ x.1 * if y = (mul2Ω x.1, eD x.2) then ((p : ℝ) / ((p : ℝ) + 1)) * (vΩ y.1 / vΩ x.1) else 0) =
        ((p : ℝ) / ((p : ℝ) + 1)) * vΩ y.1 := by
      let pre : Ω := (⟨(unitTwo3D p hp_odd)⁻¹ * y.1.1, Subgroup.mul_mem G2 (Subgroup.inv_mem G2 h2_mem) y.1.2⟩, eD.symm y.2)
      have hpre_eq : y = (mul2Ω pre.1, eD pre.2) :=
        Prod.ext (Subtype.ext (by change y.1.1 = unitTwo3D p hp_odd * ((unitTwo3D p hp_odd)⁻¹ * y.1.1); simp))
          (eD.apply_symm_apply y.2).symm
      rw [Finset.sum_eq_single pre]
      · simp only [hpre_eq, ↓reduceIte]; have hne := hvΩ_ne pre.1; field_simp [hne]
      · intro x _ hx
        have hne_y : y ≠ (mul2Ω x.1, eD x.2) := by
          intro heq; apply hx
          have h1 : x.1 = pre.1 := Subtype.ext (by
            have hu := congrArg (fun t : Ω => t.1.1) heq
            change y.1.1 = unitTwo3D p hp_odd * x.1.1 at hu
            change x.1.1 = (unitTwo3D p hp_odd)⁻¹ * y.1.1
            rw [hu, inv_mul_cancel_left])
          have h2 : x.2 = pre.2 := by
            have hs : y.2 = eD x.2 := congrArg Prod.snd heq
            change x.2 = eD.symm y.2; rw [hs, eD.symm_apply_apply]
          exact Prod.ext h1 h2
        simp [hne_y]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR_term : (∑ x : Ω, vΩ x.1 * if x.1 = trigΩ ∧ y.2 = eR x.2 then ((1 : ℝ) / ((p : ℝ) + 1)) * (vΩ y.1 / vΩ x.1) else 0) =
        ((1 : ℝ) / ((p : ℝ) + 1)) * vΩ y.1 := by
      let pre : Ω := (trigΩ, eR.symm y.2)
      have hpre_eq : pre.1 = trigΩ ∧ y.2 = eR pre.2 := ⟨rfl, (eR.apply_symm_apply y.2).symm⟩
      rw [Finset.sum_eq_single pre]
      · simp only [hpre_eq, and_self, ↓reduceIte]; have hne := hvΩ_ne trigΩ; field_simp [hne]
      · intro x _ hx
        have hne_y : ¬ (x.1 = trigΩ ∧ y.2 = eR x.2) := by
          rintro ⟨hx1, hx2⟩; apply hx
          exact Prod.ext hx1 (by change x.2 = eR.symm y.2; rw [hx2, eR.symm_apply_apply])
        simp [hne_y]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hD_term, hR_term]; field_simp [ne_of_gt hp1R_pos]
  -- Powers of `Q_ker` via `markovPow_b16`!
  let Q_pow : ℕ → Ω → Ω → ℝ := markovPow_b16 Q_ker
  have hQpow_nn : ∀ k x y, 0 ≤ Q_pow k x y := by
    intro k; induction k with
    | zero => intro x y; dsimp only [Q_pow, markovPow_b16]; split_ifs <;> norm_num
    | succ k ih => intro x y; dsimp only [Q_pow, markovPow_b16]; exact Finset.sum_nonneg fun z _ => mul_nonneg (ih x z) (hQ_nn z y)
  have hQpow_add : ∀ k1 k2 x y, Q_pow (k1 + k2) x y = ∑ z : Ω, Q_pow k1 x z * Q_pow k2 z y := by
    intro k1 k2; induction k2 with
    | zero =>
      intro x y; change Q_pow k1 x y = ∑ z : Ω, Q_pow k1 x z * (if z = y then 1 else 0)
      rw [Finset.sum_eq_single y]
      · simp
      · intro z _ hz; simp [hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    | succ k2 ih =>
      intro x y
      change ∑ w : Ω, Q_pow (k1 + k2) x w * Q_ker w y = ∑ z : Ω, Q_pow k1 x z * ∑ w : Ω, Q_pow k2 z w * Q_ker w y
      simp_rw [ih, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro z _; apply Finset.sum_congr rfl; intro w _; ring
  have hQpow_pos_trans : ∀ {k1 k2 : ℕ} {x z y : Ω}, 0 < Q_pow k1 x z → 0 < Q_pow k2 z y → 0 < Q_pow (k1 + k2) x y := by
    intro k1 k2 x z y h1 h2; rw [hQpow_add]
    exact Finset.sum_pos' (fun w _ => mul_nonneg (hQpow_nn k1 x w) (hQpow_nn k2 w y)) ⟨z, Finset.mem_univ z, mul_pos h1 h2⟩
  have hQpow_row : ∀ k x, ∑ y : Ω, Q_pow k x y = 1 := by
    intro k; induction k with
    | zero => intro x; dsimp only [Q_pow, markovPow_b16]; simp
    | succ k ih =>
      intro x; change ∑ y : Ω, ∑ z : Ω, Q_pow k x z * Q_ker z y = 1
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hQ_row, mul_one, ih]
  have hQpow_stat : ∀ k y, ∑ x : Ω, vΩ x.1 * Q_pow k x y = vΩ y.1 := by
    intro k; induction k with
    | zero =>
      intro y; dsimp only [Q_pow, markovPow_b16]
      rw [Finset.sum_eq_single y]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    | succ k ih =>
      intro y; change ∑ x : Ω, vΩ x.1 * ∑ z : Ω, Q_pow k x z * Q_ker z y = vΩ y.1
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      have h1 : ∀ z : Ω, ∑ x : Ω, vΩ x.1 * (Q_pow k x z * Q_ker z y) = vΩ z.1 * Q_ker z y := fun z => by
        simp_rw [← mul_assoc, ← Finset.sum_mul, ih]
      simp_rw [h1]; exact hQ_stat y
  have hQpow_one : ∀ x y : Ω, Q_pow 1 x y = Q_ker x y := by
    intro x y; dsimp only [Q_pow, markovPow_b16]
    rw [Finset.sum_eq_single x]
    · simp
    · intro z _ hz; simp [Ne.symm hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- `3D` PRIMITIVITY VIA `eD, eR` GROUP CLOSURE + CONSECUTIVE RETURN LENGTHS `oR3, oR3 + 1`!
  have hQ1_D : ∀ x : Ω, 0 < Q_pow 1 x (mul2Ω x.1, eD x.2) := by
    intro x; rw [hQpow_one]; dsimp only [Q_ker]; simp only [↓reduceIte]
    have hpos1 : 0 < ((p : ℝ) / ((p : ℝ) + 1)) * (vΩ (mul2Ω x.1) / vΩ x.1) :=
      mul_pos (by positivity) (div_pos (hvΩ_pos _) (hvΩ_pos _))
    have hnn2 : 0 ≤ if x.1 = trigΩ ∧ eD x.2 = eR x.2 then
        ((1 : ℝ) / ((p : ℝ) + 1)) * (vΩ (mul2Ω x.1) / vΩ x.1) else 0 := by
      split_ifs
      · exact mul_nonneg (by positivity) (div_nonneg (hvΩ_pos _).le (hvΩ_pos _).le)
      · exact le_refl 0
    linarith
  have hQ1_R : ∀ (s : S3) (u' : Ωu), 0 < Q_pow 1 (trigΩ, s) (u', eR s) := by
    intro s u'; rw [hQpow_one]; dsimp only [Q_ker]; simp only [true_and, ↓reduceIte]
    have hpos2 : 0 < ((1 : ℝ) / ((p : ℝ) + 1)) * (vΩ u' / vΩ trigΩ) :=
      mul_pos (by positivity) (div_pos (hvΩ_pos _) (hvΩ_pos _))
    have hnn1 : 0 ≤ if (u', eR s) = (mul2Ω trigΩ, eD s) then
        ((p : ℝ) / ((p : ℝ) + 1)) * (vΩ u' / vΩ trigΩ) else 0 := by
      split_ifs
      · exact mul_nonneg (by positivity) (div_nonneg (hvΩ_pos _).le (hvΩ_pos _).le)
      · exact le_refl 0
    linarith
  have hQ2_DR : ∀ s : S3, 0 < Q_pow 2 (trigΩ, s) (trigΩ, eD (eR s)) := by
    intro s
    let u_prev : Ωu := ⟨(unitTwo3D p hp_odd)⁻¹ * trigΩ.1, Subgroup.mul_mem G2 (Subgroup.inv_mem G2 h2_mem) trigΩ.2⟩
    have hmul_prev : mul2Ω u_prev = trigΩ :=
      Subtype.ext (by change unitTwo3D p hp_odd * ((unitTwo3D p hp_odd)⁻¹ * trigΩ.1) = trigΩ.1; simp)
    have hstep1 := hQ1_R s u_prev
    have hstep2 : 0 < Q_pow 1 (u_prev, eR s) (trigΩ, eD (eR s)) := by
      have := hQ1_D (u_prev, eR s); rwa [hmul_prev] at this
    exact hQpow_pos_trans (k1 := 1) (k2 := 1) hstep1 hstep2
  have hfin_eR : IsOfFinOrder eR := isOfFinOrder_of_finite eR
  set oR : ℕ := orderOf eR
  have hoR_pos : 1 ≤ oR := orderOf_pos_iff.mpr hfin_eR
  have hQ_Rpow : ∀ (k : ℕ) (s : S3), 0 < Q_pow k (trigΩ, s) (trigΩ, (eR ^ k) s) := by
    intro k; induction k with
    | zero => intro s; dsimp only [Q_pow, markovPow_b16]; simp
    | succ k ih =>
      intro s; have h1 := ih s; have h2 := hQ1_R ((eR ^ k) s) trigΩ
      have heq : eR ((eR ^ k) s) = (eR ^ (k + 1)) s := by rw [pow_succ', Equiv.Perm.mul_apply]
      rw [heq] at h2
      exact hQpow_pos_trans (k1 := k) (k2 := 1) h1 h2
  have hQ_D_loop : ∀ s : S3, 0 < Q_pow (oR + 1) (trigΩ, s) (trigΩ, eD s) := by
    intro s
    have h1 := hQ_Rpow (oR - 1) s
    have h2 := hQ2_DR ((eR ^ (oR - 1)) s)
    have hcancel : eR ((eR ^ (oR - 1)) s) = s := by
      have hstep : eR ((eR ^ (oR - 1)) s) = (eR ^ oR) s := by
        conv_rhs => rw [show oR = (oR - 1) + 1 by omega, pow_succ', Equiv.Perm.mul_apply]
      rw [hstep, pow_orderOf_eq_one]; rfl
    rw [hcancel] at h2
    have hcomb := hQpow_pos_trans (k1 := oR - 1) (k2 := 2) h1 h2
    rwa [show oR - 1 + 2 = oR + 1 by omega] at hcomb
  -- Consecutive return lengths `oR` and `oR + 1` at `x0Ω = (trigΩ, 0, 0, 0)`!
  have hRet_oR : 0 < Q_pow oR x0Ω x0Ω := by
    have h := hQ_Rpow oR s0
    rwa [pow_orderOf_eq_one] at h
  have hRet_oR1 : 0 < Q_pow (oR + 1) x0Ω x0Ω := by
    have h := hQ_D_loop s0
    have hD0 : eD s0 = s0 := by rw [heD]; simp [s0]
    rwa [hD0] at h
  -- Every `g ∈ Subgroup.closure {eD, eR}` is realized as a positive `Q_pow` path at `trigΩ`!
  have hGroup_reach : ∀ g ∈ Subgroup.closure ({eD, eR} : Set (Equiv.Perm S3)),
      ∃ L : ℕ, ∀ s : S3, 0 < Q_pow L (trigΩ, s) (trigΩ, g s) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨oR + 1, hQ_D_loop⟩
      · exact ⟨1, fun s => hQ1_R s trigΩ⟩
    | one => exact ⟨0, fun s => by dsimp only [Q_pow, markovPow_b16]; simp⟩
    | mul x y _ _ ihx ihy =>
      rcases ihx with ⟨Lx, hLx⟩; rcases ihy with ⟨Ly, hLy⟩
      refine ⟨Ly + Lx, fun s => ?_⟩
      exact hQpow_pos_trans (k1 := Ly) (k2 := Lx) (hLy s) (hLx (y s))
    | inv x _ ihx =>
      rcases ihx with ⟨Lx, hLx⟩
      have hfin_x : IsOfFinOrder x := isOfFinOrder_of_finite x
      set ox : ℕ := orderOf x
      have hox_pos : 1 ≤ ox := orderOf_pos_iff.mpr hfin_x
      have hpow_reach : ∀ k : ℕ, ∀ s : S3, 0 < Q_pow (k * Lx) (trigΩ, s) (trigΩ, (x ^ k) s) := by
        intro k; induction k with
        | zero => intro s; rw [zero_mul]; dsimp only [Q_pow, markovPow_b16]; simp
        | succ k ihk =>
          intro s
          rw [show (k + 1) * Lx = k * Lx + Lx by ring, pow_succ', Equiv.Perm.mul_apply]
          exact hQpow_pos_trans (k1 := k * Lx) (k2 := Lx) (ihk s) (hLx ((x ^ k) s))
      refine ⟨(ox - 1) * Lx, fun s => ?_⟩
      have hinv_eq : x ^ (ox - 1) = x⁻¹ := by
        apply mul_left_cancel (a := x)
        rw [← pow_succ', show ox - 1 + 1 = ox by omega, pow_orderOf_eq_one, mul_inv_cancel]
      simpa [hinv_eq] using hpow_reach (ox - 1) s
  have hTrig_trans : ∀ s1 s2 : S3, ∃ L : ℕ, 0 < Q_pow L (trigΩ, s1) (trigΩ, s2) := by
    intro s1 s2
    obtain ⟨g, hg_mem, hg_eq⟩ := h3D_trans hcop_pm1 huc hp3 s1 s2
    obtain ⟨L, hL⟩ := hGroup_reach g hg_mem
    exact ⟨L, hg_eq ▸ hL s1⟩
  have hReach_in : ∀ x : Ω, ∃ L : ℕ, 0 < Q_pow L x x0Ω := by
    intro ⟨u, s⟩
    have hpos := hvΩ_pos u
    have hex : ∃ j < orderOf (unitTwo3D p hp_odd), (unitTwo3D p hp_odd) ^ j = u.1 := by
      by_contra hno
      unfold vΩ perronWeight3D at hpos; simp only [hno, ↓reduceDIte] at hpos; exact lt_irrefl 0 hpos
    rcases hex with ⟨j, hj, hu_eq⟩
    have hDpow : ∀ (k : ℕ) (x : Ω), ∃ s' : S3,
        0 < Q_pow k x (⟨(unitTwo3D p hp_odd) ^ k * x.1.1,
          Subgroup.mul_mem G2 (Subgroup.pow_mem G2 h2_mem k) x.1.2⟩, s') := by
      intro k; induction k with
      | zero =>
        intro x; refine ⟨x.2, ?_⟩
        have hEq : (⟨(unitTwo3D p hp_odd) ^ 0 * x.1.1,
            Subgroup.mul_mem G2 (Subgroup.pow_mem G2 h2_mem 0) x.1.2⟩, x.2) = x :=
          Prod.ext (Subtype.ext (by simp)) rfl
        rw [hEq]; dsimp only [Q_pow, markovPow_b16]; simp
      | succ k ih =>
        intro x; rcases ih x with ⟨s', hs'⟩
        refine ⟨eD s', ?_⟩
        have hstep := hQ1_D (⟨(unitTwo3D p hp_odd) ^ k * x.1.1,
          Subgroup.mul_mem G2 (Subgroup.pow_mem G2 h2_mem k) x.1.2⟩, s')
        have hEq : mul2Ω ⟨(unitTwo3D p hp_odd) ^ k * x.1.1,
            Subgroup.mul_mem G2 (Subgroup.pow_mem G2 h2_mem k) x.1.2⟩ =
            ⟨(unitTwo3D p hp_odd) ^ (k + 1) * x.1.1,
              Subgroup.mul_mem G2 (Subgroup.pow_mem G2 h2_mem (k + 1)) x.1.2⟩ := by
          apply Subtype.ext
          change unitTwo3D p hp_odd * ((unitTwo3D p hp_odd) ^ k * x.1.1) = (unitTwo3D p hp_odd) ^ (k + 1) * x.1.1
          rw [pow_succ', mul_assoc]
        rw [hEq] at hstep
        exact hQpow_pos_trans (k1 := k) (k2 := 1) hs' hstep
    set steps : ℕ := orderOf (unitTwo3D p hp_odd) - 1 - j
    rcases hDpow steps (u, s) with ⟨s1, hs1⟩
    have hhit_trig : (⟨(unitTwo3D p hp_odd) ^ steps * u.1,
        Subgroup.mul_mem G2 (Subgroup.pow_mem G2 h2_mem steps) u.2⟩ : Ωu) = trigΩ := by
      apply Subtype.ext
      change (unitTwo3D p hp_odd) ^ steps * u.1 = trigUnit3D p hp_odd
      rw [← hu_eq, ← pow_add, show steps + j = orderOf (unitTwo3D p hp_odd) - 1 by omega,
        ← trigUnit3D_eq_pow_b16 hp3 hp_odd]
    rw [hhit_trig] at hs1
    rcases hTrig_trans s1 s0 with ⟨L2, hL2⟩
    exact ⟨steps + L2, hQpow_pos_trans (k1 := steps) (k2 := L2) hs1 hL2⟩
  have hReach_out : ∀ y : Ω, ∃ L : ℕ, 0 < Q_pow L x0Ω y := by
    intro ⟨u', s'⟩
    rcases hTrig_trans s0 (eR.symm s') with ⟨L1, hL1⟩
    have hstep := hQ1_R (eR.symm s') u'
    rw [eR.apply_symm_apply] at hstep
    exact ⟨L1 + 1, hQpow_pos_trans (k1 := L1) (k2 := 1) hL1 hstep⟩
  choose Lin hLin using hReach_in
  choose Lout hLout using hReach_out
  set LmaxIn : ℕ := Finset.univ.sup Lin
  set LmaxOut : ℕ := Finset.univ.sup Lout
  set K0 : ℕ := LmaxIn + LmaxOut + oR * oR + 1
  have hK0_pos : 1 ≤ K0 := by dsimp only [K0]; omega
  have hRet_comb : ∀ a b : ℕ, 0 < Q_pow (a * oR + b * (oR + 1)) x0Ω x0Ω := by
    have hpow_self : ∀ {L : ℕ}, 0 < Q_pow L x0Ω x0Ω → ∀ m : ℕ, 0 < Q_pow (m * L) x0Ω x0Ω := by
      intro L hL m; induction m with
      | zero => rw [zero_mul]; dsimp only [Q_pow, markovPow_b16]; simp
      | succ m ih =>
        rw [show (m + 1) * L = m * L + L by ring]
        exact hQpow_pos_trans (k1 := m * L) (k2 := L) ih hL
    intro a b
    exact hQpow_pos_trans (k1 := a * oR) (k2 := b * (oR + 1)) (hpow_self hRet_oR a) (hpow_self hRet_oR1 b)
  have hQ_prim : ∀ x y : Ω, 0 < Q_pow K0 x y := by
    intro x y
    have hle1 : Lin x ≤ LmaxIn := Finset.le_sup (f := Lin) (Finset.mem_univ x)
    have hle2 : Lout y ≤ LmaxOut := Finset.le_sup (f := Lout) (Finset.mem_univ y)
    set m : ℕ := K0 - Lin x - Lout y
    have hm_ge : oR * oR ≤ m := by dsimp only [m, K0]; omega
    set qm : ℕ := m / oR
    set rm : ℕ := m % oR
    have hrm_lt : rm < oR := Nat.mod_lt m (by omega)
    have hqm_ge : oR ≤ qm := by
      by_contra hlt
      have h1 : qm + 1 ≤ oR := by omega
      have h2 : (qm + 1) * oR ≤ oR * oR := Nat.mul_le_mul_right oR h1
      have hdiv : oR * qm + rm = m := Nat.div_add_mod m oR
      have hmul2 : (qm + 1) * oR = oR * qm + oR := by ring
      have h3 : m < (qm + 1) * oR := by omega
      omega
    have hm_split : (qm - rm) * oR + rm * (oR + 1) = m := by
      have hdiv : oR * qm + rm = m := Nat.div_add_mod m oR
      have h1 : (qm - rm) * oR + rm * (oR + 1) = oR * qm + rm := by
        zify [show rm ≤ qm by omega]; ring
      omega
    have hmid : 0 < Q_pow m x0Ω x0Ω := hm_split ▸ hRet_comb (qm - rm) rm
    have htot := hQpow_pos_trans (k1 := Lin x + m) (k2 := Lout y)
      (hQpow_pos_trans (k1 := Lin x) (k2 := m) (hLin x) hmid) (hLout y)
    have hlen : Lin x + m + Lout y = K0 := by dsimp only [m, K0]; omega
    rwa [hlen] at htot
  -- DOEBLIN EXPONENTIAL CONTRACTION + DUHAMEL LIFT TO `V_⊥^{(3D)}`!
  set piTot : ℝ := ∑ y : Ω, vΩ y.1
  have hpiTot_pos : 0 < piTot := Finset.sum_pos (fun y _ => hvΩ_pos y.1) Finset.univ_nonempty
  let piNorm : Ω → ℝ := fun y => vΩ y.1 / piTot
  have hpiNorm_pos : ∀ y : Ω, 0 < piNorm y := fun y => div_pos (hvΩ_pos y.1) hpiTot_pos
  have hpiNorm_sum : ∑ y : Ω, piNorm y = 1 := by
    dsimp only [piNorm]; rw [← Finset.sum_div, div_self (ne_of_gt hpiTot_pos)]
  set c0 : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun p : Ω × Ω => Q_pow K0 p.1 p.2 / piNorm p.2)
  have hc0_pos : 0 < c0 := by
    rw [Finset.lt_inf'_iff]; intro ⟨x, y⟩ _; exact div_pos (hQ_prim x y) (hpiNorm_pos y)
  have hc0_le : ∀ x y : Ω, c0 * piNorm y ≤ Q_pow K0 x y := by
    intro x y
    exact (le_div_iff₀ (hpiNorm_pos y)).mp
      (Finset.inf'_le (f := fun p : Ω × Ω => Q_pow K0 p.1 p.2 / piNorm p.2) (Finset.mem_univ (x, y)))
  set c1 : ℝ := min c0 (1 / 2)
  have hc1_pos : 0 < c1 := lt_min hc0_pos (by norm_num)
  have hc1_le_half : c1 ≤ 1 / 2 := min_le_right _ _
  have hc1_le_c0 : c1 ≤ c0 := min_le_left _ _
  set r0 : ℝ := 1 - c1
  have hr0_pos : 0 < r0 := by dsimp only [r0]; linarith
  have hr0_lt1 : r0 < 1 := by dsimp only [r0]; linarith
  let Qop : (Ω → ℂ) → (Ω → ℂ) := fun g x => ∑ y : Ω, (Q_ker x y : ℂ) * g y
  have hQop_iter : ∀ (k : ℕ) (g : Ω → ℂ) (x : Ω), (Qop^[k] g) x = ∑ y : Ω, Complex.ofReal (Q_pow k x y) * g y := by
    intro k; induction k with
    | zero =>
      intro g x; simp only [Function.iterate_zero_apply]
      dsimp only [Q_pow, markovPow_b16]
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    | succ k ih =>
      intro g x; rw [Function.iterate_succ_apply']
      change ∑ z : Ω, (Q_ker x z : ℂ) * (Qop^[k] g) z = ∑ y : Ω, Complex.ofReal (Q_pow (k + 1) x y) * g y
      have hcomm : ∀ y : Ω, Q_pow (k + 1) x y = ∑ z : Ω, Q_ker x z * Q_pow k z y := by
        intro y; rw [show k + 1 = 1 + k by omega, hQpow_add 1 k x y]
        apply Finset.sum_congr rfl; intro z _; rw [hQpow_one]
      simp_rw [ih, hcomm, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro z _; apply Finset.sum_congr rfl; intro y _; ring
  have hQop_stat : ∀ (k : ℕ) (g : Ω → ℂ), (∑ x : Ω, (vΩ x.1 : ℂ) * (Qop^[k] g) x) = ∑ y : Ω, (vΩ y.1 : ℂ) * g y := by
    intro k g; simp_rw [hQop_iter, Finset.mul_sum]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y _; simp_rw [← mul_assoc, ← Finset.sum_mul]; congr 1
    have hC := congrArg (Complex.ofReal : ℝ → ℂ) (hQpow_stat k y); push_cast at hC; exact hC
  have hQop_Linf : ∀ (k : ℕ) (g : Ω → ℂ) (B : ℝ), (∀ y, ‖g y‖ ≤ B) → ∀ x, ‖(Qop^[k] g) x‖ ≤ B := by
    intro k g B hB x; rw [hQop_iter]
    calc ‖∑ y : Ω, (Q_pow k x y : ℂ) * g y‖ ≤ ∑ y : Ω, ‖(Q_pow k x y : ℂ) * g y‖ := norm_sum_le _ _
      _ = ∑ y : Ω, Q_pow k x y * ‖g y‖ := Finset.sum_congr rfl fun y _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hQpow_nn k x y)]
      _ ≤ ∑ y : Ω, Q_pow k x y * B := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hB y) (hQpow_nn k x y)
      _ = B := by rw [← Finset.sum_mul, hQpow_row, one_mul]
  have hDoeblin_step : ∀ (g : Ω → ℂ), (∑ y : Ω, (vΩ y.1 : ℂ) * g y = 0) →
      ∀ (B : ℝ), (∀ y, ‖g y‖ ≤ B) → ∀ x, ‖(Qop^[K0] g) x‖ ≤ r0 * B := by
    intro g hmean B hB x; rw [hQop_iter]
    have hpi_zero : ∑ y : Ω, ((c1 * piNorm y : ℝ) : ℂ) * g y = 0 := by
      have h1 : ∀ y : Ω, ((c1 * piNorm y : ℝ) : ℂ) * g y = ((c1 / piTot : ℝ) : ℂ) * ((vΩ y.1 : ℂ) * g y) := fun y => by
        dsimp only [piNorm]; push_cast; ring
      simp_rw [h1, ← Finset.mul_sum, hmean, mul_zero]
    have hrew : ∑ y : Ω, (Q_pow K0 x y : ℂ) * g y = ∑ y : Ω, ((Q_pow K0 x y - c1 * piNorm y : ℝ) : ℂ) * g y := by
      have hdiff : ∑ y : Ω, ((Q_pow K0 x y - c1 * piNorm y : ℝ) : ℂ) * g y =
          (∑ y : Ω, (Q_pow K0 x y : ℂ) * g y) - (∑ y : Ω, ((c1 * piNorm y : ℝ) : ℂ) * g y) := by
        simp_rw [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
      rw [hdiff, hpi_zero, sub_zero]
    rw [hrew]
    have hnn : ∀ y : Ω, 0 ≤ Q_pow K0 x y - c1 * piNorm y := fun y => by
      have h1 := hc0_le x y; have h2 := mul_le_mul_of_nonneg_right hc1_le_c0 (hpiNorm_pos y).le; linarith
    calc ‖∑ y : Ω, ((Q_pow K0 x y - c1 * piNorm y : ℝ) : ℂ) * g y‖
        ≤ ∑ y : Ω, ‖((Q_pow K0 x y - c1 * piNorm y : ℝ) : ℂ) * g y‖ := norm_sum_le _ _
      _ = ∑ y : Ω, (Q_pow K0 x y - c1 * piNorm y) * ‖g y‖ := Finset.sum_congr rfl fun y _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnn y)]
      _ ≤ ∑ y : Ω, (Q_pow K0 x y - c1 * piNorm y) * B :=
            Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hB y) (hnn y)
      _ = (∑ y : Ω, (Q_pow K0 x y - c1 * piNorm y)) * B := (Finset.sum_mul _ _ _).symm
      _ = r0 * B := by rw [Finset.sum_sub_distrib, hQpow_row, ← Finset.mul_sum, hpiNorm_sum, mul_one]
  have hDoeblin_iter : ∀ (m : ℕ) (g : Ω → ℂ), (∑ y : Ω, (vΩ y.1 : ℂ) * g y = 0) →
      ∀ (B : ℝ), (∀ y, ‖g y‖ ≤ B) → ∀ x, ‖(Qop^[m * K0] g) x‖ ≤ r0 ^ m * B := by
    intro m; induction m with
    | zero => intro g _ B hB x; simpa using hB x
    | succ m ih =>
      intro g hmean B hB x
      rw [show (m + 1) * K0 = K0 + m * K0 by ring, Function.iterate_add_apply]
      have hmean_m : ∑ y : Ω, (vΩ y.1 : ℂ) * (Qop^[m * K0] g) y = 0 := by rw [hQop_stat, hmean]
      calc ‖(Qop^[K0]) ((Qop^[m * K0]) g) x‖ ≤ r0 * (r0 ^ m * B) := hDoeblin_step _ hmean_m _ (ih g hmean B hB) x
        _ = r0 ^ (m + 1) * B := by rw [pow_succ']; ring
  have hDoeblin_all : ∀ (t : ℕ) (g : Ω → ℂ), (∑ y : Ω, (vΩ y.1 : ℂ) * g y = 0) →
      ∀ (B : ℝ), (∀ y, ‖g y‖ ≤ B) → ∀ x, ‖(Qop^[t] g) x‖ ≤ r0 ^ (t / K0) * B := by
    intro t g hmean B hB x
    have hsplit : t = t % K0 + (t / K0) * K0 := by have h := Nat.div_add_mod t K0; rw [mul_comm] at h; omega
    conv_lhs => rw [hsplit, Function.iterate_add_apply]
    exact hQop_Linf (t % K0) _ (r0 ^ (t / K0) * B) (hDoeblin_iter (t / K0) g hmean B hB) x
  let Pop : ((ZMod p)ˣ × S3 → ℂ) → ((ZMod p)ˣ × S3 → ℂ) :=
    fun F x => ((p : ℂ) / ((p : ℂ) + 1)) * adelicTransferOp3D p M L' c hp_odd hcoppM F x
  have hM3_lin : ∀ (α : ℂ) (F : (ZMod p)ˣ × S3 → ℂ) (x : (ZMod p)ˣ × S3),
      adelicTransferOp3D p M L' c hp_odd hcoppM (fun y => α * F y) x =
        α * adelicTransferOp3D p M L' c hp_odd hcoppM F x := by
    intro α F x; unfold adelicTransferOp3D
    by_cases hx : x.1 = trigUnit3D p hp_odd
    · simp [hx, ← Finset.mul_sum]; ring
    · simp [hx]
  have hPop_iter_eq : ∀ (t : ℕ) (F : (ZMod p)ˣ × S3 → ℂ) (x : (ZMod p)ˣ × S3),
      (Pop^[t] F) x = (((p : ℂ) / ((p : ℂ) + 1)) ^ t) * ((adelicTransferOp3D p M L' c hp_odd hcoppM)^[t] F x) := by
    intro t; induction t with
    | zero => intro F x; simp
    | succ t ih =>
      intro F x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hfun : Pop^[t] F = fun y => (((p : ℂ) / ((p : ℂ) + 1)) ^ t) * ((adelicTransferOp3D p M L' c hp_odd hcoppM)^[t] F y) :=
        funext (ih F)
      dsimp only [Pop]; rw [hfun, hM3_lin, pow_succ']; ring
  have hPop_extΩ : ∀ (h : Ω → ℂ),
      Pop (extΩ h) = extΩ (fun x => (vΩ x.1 : ℂ) * Qop (fun y => h y / (vΩ y.1 : ℂ)) x) := by
    intro h; funext ⟨u, s⟩
    by_cases hu : u ∈ G2
    · dsimp only [extΩ]; simp only [hu, ↓reduceDIte]
      have h1 := hP_to_Q h (⟨u, hu⟩, s)
      have hvC : (vΩ ⟨u, hu⟩ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hvΩ_ne ⟨u, hu⟩)
      change Pop (extΩ h) (u, s) = (vΩ ⟨u, hu⟩ : ℂ) * ∑ y : Ω, (Q_ker (⟨u, hu⟩, s) y : ℂ) * (h y / (vΩ y.1 : ℂ))
      rw [← h1, mul_div_cancel₀ _ hvC]
    · dsimp only [extΩ, Pop, adelicTransferOp3D]; simp only [hu, ↓reduceDIte]
      have h2u : unitTwo3D p hp_odd * u ∉ G2 := by
        intro h2m; have hm := Subgroup.mul_mem G2 (Subgroup.inv_mem G2 h2_mem) h2m
        rw [inv_mul_cancel_left] at hm; exact hu hm
      have hntrig : u ≠ trigUnit3D p hp_odd := fun heq => hu (heq ▸ htrig_mem)
      simp only [h2u, hntrig, ↓reduceDIte, ↓reduceIte, add_zero, mul_zero]
  have hPop_extΩ_iter : ∀ (t : ℕ) (h : Ω → ℂ),
      (Pop^[t]) (extΩ h) = extΩ (fun x => (vΩ x.1 : ℂ) * (Qop^[t] (fun y => h y / (vΩ y.1 : ℂ))) x) := by
    intro t; induction t with
    | zero =>
      intro h; funext ⟨u, s⟩; simp only [Function.iterate_zero_apply]; dsimp only [extΩ]
      by_cases hu : u ∈ G2
      · simp only [hu, ↓reduceDIte, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hvΩ_ne ⟨u, hu⟩))]
      · simp only [hu, ↓reduceDIte]
    | succ t ih =>
      intro h; rw [Function.iterate_succ_apply', ih h]
      rw [hPop_extΩ (fun x => (vΩ x.1 : ℂ) * (Qop^[t] (fun y => h y / (vΩ y.1 : ℂ))) x)]
      have hdiv : (fun y : Ω => (vΩ y.1 : ℂ) * (Qop^[t] (fun z => h z / (vΩ z.1 : ℂ))) y / (vΩ y.1 : ℂ)) =
          Qop^[t] (fun z => h z / (vΩ z.1 : ℂ)) := by
        funext y; exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (hvΩ_ne y.1))
      have harg : (fun x => (vΩ x.1 : ℂ) * Qop (fun y => (vΩ y.1 : ℂ) * (Qop^[t] (fun y => h y / (vΩ y.1 : ℂ))) y / (vΩ y.1 : ℂ)) x) =
          (fun x => (vΩ x.1 : ℂ) * (Qop^[t + 1] (fun y => h y / (vΩ y.1 : ℂ))) x) := by
        funext x; rw [hdiv, ← Function.iterate_succ_apply' Qop]
      rw [harg]
  set θ1 : ℝ := r0 ^ ((1 : ℝ) / (K0 : ℝ))
  obtain ⟨hθ1_pos, hθ1_lt1, hθ1_bound⟩ := rpow_div_decay_b16 hr0_pos hr0_lt1 hK0_pos
  set vMin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun u : Ωu => vΩ u)
  set vMax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun u : Ωu => vΩ u)
  have hvMin_pos : 0 < vMin := by rw [Finset.lt_inf'_iff]; intro u _; exact hvΩ_pos u
  have hvMax_pos : 0 < vMax := lt_of_lt_of_le (hvΩ_pos trigΩ) (Finset.le_sup' (f := vΩ) (Finset.mem_univ trigΩ))
  set C1 : ℝ := (vMax / vMin) * (1 / r0)
  have hC1_pos : 0 < C1 := by positivity
  have hPΩ_decay : ∀ (h : Ω → ℂ), (∑ y : Ω, h y = 0) →
      ∀ (B : ℝ), (∀ y, ‖h y‖ ≤ B) → ∀ (t : ℕ) (x : (ZMod p)ˣ × S3),
        ‖(Pop^[t]) (extΩ h) x‖ ≤ C1 * θ1 ^ t * B := by
    intro h hsum B hB t ⟨u, s⟩
    have hB_nn : 0 ≤ B := le_trans (norm_nonneg (h x0Ω)) (hB x0Ω)
    rw [hPop_extΩ_iter]; dsimp only [extΩ]
    by_cases hu : u ∈ G2
    · simp only [hu, ↓reduceDIte]
      let g : Ω → ℂ := fun y => h y / (vΩ y.1 : ℂ)
      have hg_mean : ∑ y : Ω, (vΩ y.1 : ℂ) * g y = 0 := by
        have h1 : ∀ y : Ω, (vΩ y.1 : ℂ) * g y = h y := fun y =>
          mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hvΩ_ne y.1))
        simp_rw [h1]; exact hsum
      have hg_bound : ∀ y : Ω, ‖g y‖ ≤ B / vMin := fun y => by
        dsimp only [g]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hvΩ_pos y.1).le]
        have hv_ge : vMin ≤ vΩ y.1 := Finset.inf'_le (f := vΩ) (Finset.mem_univ y.1)
        exact div_le_div₀ hB_nn (hB y) hvMin_pos hv_ge
      have hQ_dec := hDoeblin_all t g hg_mean (B / vMin) hg_bound (⟨u, hu⟩, s)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hvΩ_pos ⟨u, hu⟩).le]
      have hv_le : vΩ ⟨u, hu⟩ ≤ vMax := Finset.le_sup' (f := vΩ) (Finset.mem_univ ⟨u, hu⟩)
      calc vΩ ⟨u, hu⟩ * ‖(Qop^[t] g) (⟨u, hu⟩, s)‖
          ≤ vMax * (r0 ^ (t / K0) * (B / vMin)) := mul_le_mul hv_le hQ_dec (norm_nonneg _) hvMax_pos.le
        _ ≤ vMax * (((1 / r0) * θ1 ^ t) * (B / vMin)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hθ1_bound t) (div_nonneg hB_nn hvMin_pos.le)) hvMax_pos.le
        _ = C1 * θ1 ^ t * B := by dsimp only [C1]; ring
    · simp only [hu, ↓reduceDIte, norm_zero]; positivity
  set ρ : ℝ := max ((p : ℝ) / ((p : ℝ) + 1)) θ1
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hρ_lt1 : ρ < 1 := max_lt (by rw [div_lt_one hp1R_pos]; linarith) hθ1_lt1
  set θ : ℝ := (1 + ρ) / 2
  have hρ_lt_θ : ρ < θ := by dsimp only [θ]; linarith
  have hθ_nn : 0 ≤ θ := by linarith
  have hθ_lt1 : θ < 1 := by dsimp only [θ]; linarith
  set C : ℝ := max 1 (C1 + C1 / (θ - ρ))
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hnorm_p1 : ‖((p : ℂ) + 1)‖ = (p : ℝ) + 1 := by
    have : ((p : ℂ) + 1) = (((p + 1 : ℕ) : ℂ)) := by push_cast; rfl
    rw [this, Complex.norm_natCast]; push_cast; rfl
  have hExp_mix : ∀ (F : (ZMod p)ˣ × S3 → ℂ), IsThreeDimZeroMean p M L' F →
      ∀ (t : ℕ) (x : (ZMod p)ˣ × S3),
        ‖(((p : ℂ) / ((p : ℂ) + 1)) ^ t) * ((adelicTransferOp3D p M L' c hp_odd hcoppM)^[t] F x)‖ ≤
          C * θ ^ t * (Finset.univ.sup' Finset.univ_nonempty (fun y => ‖F y‖)) := by
    intro F hF t x; rw [← hPop_iter_eq]
    set MF : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun y => ‖F y‖)
    have hMF_nn : 0 ≤ MF := le_trans (norm_nonneg (F (x0Ω.1.1, x0Ω.2))) (Finset.le_sup' (f := fun y => ‖F y‖) (Finset.mem_univ _))
    let projΩ : ((ZMod p)ˣ × S3 → ℂ) → (Ω → ℂ) := fun G y => G (y.1.1, y.2)
    let projC : ((ZMod p)ˣ × S3 → ℂ) → ((ZMod p)ˣ × S3 → ℂ) := fun G y => if y.1 ∈ G2 then 0 else G y
    have hsplit_F : ∀ G y, G y = extΩ (projΩ G) y + projC G y := fun G ⟨u, s⟩ => by
      dsimp only [extΩ, projΩ, projC]; by_cases hu : u ∈ G2 <;> simp [hu]
    have hPop_add : ∀ F1 F2 y, Pop (fun z => F1 z + F2 z) y = Pop F1 y + Pop F2 y := fun F1 F2 y => by
      dsimp only [Pop, adelicTransferOp3D]
      by_cases hy : y.1 = trigUnit3D p hp_odd
      · simp [hy, Finset.sum_add_distrib]; ring
      · simp [hy]; ring
    have hC_decay : ∀ (k : ℕ) (y : (ZMod p)ˣ × S3), y.1 ∉ G2 → ‖(Pop^[k] F) y‖ ≤ ((p : ℝ) / ((p : ℝ) + 1)) ^ k * MF := by
      intro k; induction k with
      | zero => intro y _; simp only [Function.iterate_zero_apply, pow_zero, one_mul]; exact Finset.le_sup' (f := fun z => ‖F z‖) (Finset.mem_univ y)
      | succ k ih =>
        intro ⟨u, s⟩ hu; rw [Function.iterate_succ_apply']
        have hntrig : u ≠ trigUnit3D p hp_odd := fun heq => hu (heq ▸ htrig_mem)
        have h2u : unitTwo3D p hp_odd * u ∉ G2 := by
          intro h2m; have hm := Subgroup.mul_mem G2 (Subgroup.inv_mem G2 h2_mem) h2m
          rw [inv_mul_cancel_left] at hm; exact hu hm
        dsimp only [Pop, adelicTransferOp3D]
        simp only [hntrig, ↓reduceIte, add_zero, norm_mul, norm_div, Complex.norm_natCast, hnorm_p1, pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left (ih (unitTwo3D p hp_odd * u, 2 * s.1, 2 * s.2.1, s.2.2) h2u) (by positivity)
    by_cases hxG : x.1 ∈ G2
    · have hPop_zeroMean : ∀ k, IsThreeDimZeroMean p M L' (Pop^[k] F) := by
        intro k; induction k with
        | zero => exact hF
        | succ k ih =>
          intro u; rw [Function.iterate_succ_apply']; dsimp only [Pop]
          simp_rw [← Finset.mul_sum]; rw [hVperp3_inv _ ih u, mul_zero]
      have hcross_bound : ∀ j : ℕ, ∀ y : Ω, ‖projΩ (Pop (projC (Pop^[j] F))) y‖ ≤ ρ ^ j * MF := by
        intro j ⟨⟨u, hu⟩, n, z, d⟩
        dsimp only [projΩ, Pop, adelicTransferOp3D, projC]
        have h2u : unitTwo3D p hp_odd * u ∈ G2 := Subgroup.mul_mem G2 h2_mem hu
        simp only [h2u, ↓reduceIte, zero_add]
        by_cases htr : u = trigUnit3D p hp_odd
        · simp only [htr, ↓reduceIte]
          have hfac : ((p : ℂ) / ((p : ℂ) + 1)) * ((1 : ℂ) / (p : ℂ)) = 1 / ((p : ℂ) + 1) := by field_simp [hpC_ne, hp1C_ne]
          rw [← mul_assoc, hfac, norm_mul, norm_div, norm_one, hnorm_p1]
          let fterm : (ZMod p)ˣ → ℂ := fun u' => if u' ∈ G2 then 0 else
              (Pop^[j] F) (u', ((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) * (2 * n - 1), 2 * z + (c : ZMod M), d + 1)
          have hsum_le : ‖∑ u' : (ZMod p)ˣ, fterm u'‖ ≤
              (Fintype.card (ZMod p)ˣ : ℝ) * (((p : ℝ) / ((p : ℝ) + 1)) ^ j * MF) := by
            calc ‖∑ u' : (ZMod p)ˣ, fterm u'‖ ≤ ∑ u' : (ZMod p)ˣ, ‖fterm u'‖ := norm_sum_le _ _
              _ ≤ ∑ _u' : (ZMod p)ˣ, (((p : ℝ) / ((p : ℝ) + 1)) ^ j * MF) := by
                    apply Finset.sum_le_sum; intro u' _
                    dsimp only [fterm]
                    split_ifs with hu'
                    · rw [norm_zero]; positivity
                    · exact hC_decay j (u', ((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) * (2 * n - 1),
                        2 * z + (c : ZMod M), d + 1) hu'
              _ = (Fintype.card (ZMod p)ˣ : ℝ) * (((p : ℝ) / ((p : ℝ) + 1)) ^ j * MF) := by
                    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hcard_le : (Fintype.card (ZMod p)ˣ : ℝ) ≤ (p : ℝ) + 1 := by
            have hc : Fintype.card (ZMod p)ˣ = p - 1 := by rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
            rw [hc]; exact_mod_cast (by omega : p - 1 ≤ p + 1)
          have hrat_le : ((p : ℝ) / ((p : ℝ) + 1)) ^ j ≤ ρ ^ j := pow_le_pow_left₀ (by positivity) (le_max_left _ _) j
          calc (1 / ((p : ℝ) + 1)) * ‖∑ u' : (ZMod p)ˣ, fterm u'‖
              ≤ (1 / ((p : ℝ) + 1)) * ((Fintype.card (ZMod p)ˣ : ℝ) * (((p : ℝ) / ((p : ℝ) + 1)) ^ j * MF)) :=
                  mul_le_mul_of_nonneg_left hsum_le (by positivity)
            _ ≤ (1 / ((p : ℝ) + 1)) * (((p : ℝ) + 1) * (ρ ^ j * MF)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul hcard_le (mul_le_mul_of_nonneg_right hrat_le hMF_nn) (by positivity) (by positivity)) (by positivity)
            _ = ρ ^ j * MF := by field_simp [ne_of_gt hp1R_pos]
        · simp only [htr, ↓reduceIte, mul_zero, norm_zero]; positivity
      have hzm_sum : ∀ (G : (ZMod p)ˣ × S3 → ℂ), IsThreeDimZeroMean p M L' G → ∑ y : Ω, projΩ G y = 0 := by
        intro G hG
        rw [Fintype.sum_prod_type]
        apply Finset.sum_eq_zero; intro u _
        dsimp only [projΩ]
        rw [Fintype.sum_prod_type]
        have h1 : ∀ n : ZMod M, ∑ zd : ZMod M × ZMod L', G (u.1, n, zd) = ∑ z : ZMod M, ∑ d : ZMod L', G (u.1, n, z, d) :=
          fun n => Fintype.sum_prod_type _
        simp_rw [h1]; exact hG u.1
      have hcross_sum : ∀ j : ℕ, ∑ y : Ω, projΩ (Pop (projC (Pop^[j] F))) y = 0 := by
        intro j
        exact hzm_sum (Pop (projC (Pop^[j] F))) (by
          have hpc_zm : IsThreeDimZeroMean p M L' (projC (Pop^[j] F)) := fun u => by
            dsimp only [projC]
            by_cases hu : u ∈ G2
            · simp [hu]
            · simp only [hu, ↓reduceIte]; exact hPop_zeroMean j u
          intro u; dsimp only [Pop]; simp_rw [← Finset.mul_sum]; rw [hVperp3_inv _ hpc_zm u, mul_zero])
      have hDuhamel : ∀ k : ℕ, ∀ y : (ZMod p)ˣ × S3, y.1 ∈ G2 →
          (Pop^[k] F) y = (Pop^[k]) (extΩ (projΩ F)) y +
            ∑ j ∈ Finset.range k, (Pop^[k - 1 - j]) (extΩ (projΩ (Pop (projC (Pop^[j] F))))) y := by
        intro k; induction k with
        | zero => intro y hy; simp only [Function.iterate_zero_apply, Finset.range_zero, Finset.sum_empty, add_zero]; dsimp only [extΩ, projΩ]; simp only [hy, ↓reduceDIte]
        | succ k ih =>
          intro y hy; rw [Function.iterate_succ_apply']
          have hfun : Pop^[k] F = fun z => extΩ (projΩ (Pop^[k] F)) z + projC (Pop^[k] F) z := funext (hsplit_F (Pop^[k] F))
          have hstep1 : Pop (Pop^[k] F) y = Pop (extΩ (projΩ (Pop^[k] F))) y + extΩ (projΩ (Pop (projC (Pop^[k] F)))) y := by
            conv_lhs => rw [hfun]
            rw [hPop_add]; congr 1; dsimp only [extΩ, projΩ]; simp only [hy, ↓reduceDIte]
          have hlin_sum : ∀ (S : Finset ℕ) (G : ℕ → (ZMod p)ˣ × S3 → ℂ) (z : (ZMod p)ˣ × S3),
              Pop (fun w => ∑ j ∈ S, G j w) z = ∑ j ∈ S, Pop (G j) z := by
            intro S G z; induction S using Finset.induction_on with
            | empty => dsimp only [Pop, adelicTransferOp3D]; simp
            | insert a S ha ihS => simp only [Finset.sum_insert ha]; rw [hPop_add, ihS]
          have hinner_eq : extΩ (projΩ (Pop^[k] F)) =
              fun z => (Pop^[k]) (extΩ (projΩ F)) z +
                ∑ j ∈ Finset.range k, (Pop^[k - 1 - j]) (extΩ (projΩ (Pop (projC (Pop^[j] F))))) z := by
            funext z; by_cases hz : z.1 ∈ G2
            · dsimp only [extΩ, projΩ]; simp only [hz, ↓reduceDIte]; exact ih z hz
            · dsimp only [extΩ]; simp only [hz, ↓reduceDIte]
              have h0a : (Pop^[k]) (extΩ (projΩ F)) z = 0 := by rw [hPop_extΩ_iter]; dsimp only [extΩ]; simp only [hz, ↓reduceDIte]
              have h0b : ∀ j ∈ Finset.range k, (Pop^[k - 1 - j]) (extΩ (projΩ (Pop (projC (Pop^[j] F))))) z = 0 := fun j _ => by
                rw [hPop_extΩ_iter]; dsimp only [extΩ]; simp only [hz, ↓reduceDIte]
              rw [h0a, Finset.sum_eq_zero h0b, add_zero]
          rw [hstep1, hinner_eq, hPop_add, hlin_sum, Finset.sum_range_succ, add_assoc]
          congr 1
          · rw [← Function.iterate_succ_apply' Pop]
          · congr 1
            · apply Finset.sum_congr rfl; intro j hj
              have hjlt : j < k := Finset.mem_range.mp hj
              rw [← Function.iterate_succ_apply' Pop, show (k - 1 - j).succ = k + 1 - 1 - j by omega]
            · simp
      rw [hDuhamel t x hxG]
      have hterm1 : ‖(Pop^[t]) (extΩ (projΩ F)) x‖ ≤ C1 * θ ^ t * MF := by
        have h1 := hPΩ_decay (projΩ F) (hzm_sum F hF) MF
          (fun y => Finset.le_sup' (f := fun z => ‖F z‖) (Finset.mem_univ (y.1.1, y.2))) t x
        have hpow : θ1 ^ t ≤ θ ^ t := pow_le_pow_left₀ hθ1_pos.le (le_trans (le_max_right _ _) hρ_lt_θ.le) t
        exact le_trans h1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC1_pos.le) hMF_nn)
      have hterm2 : ‖∑ j ∈ Finset.range t, (Pop^[t - 1 - j]) (extΩ (projΩ (Pop (projC (Pop^[j] F))))) x‖ ≤
          (C1 / (θ - ρ)) * θ ^ t * MF := by
        calc ‖∑ j ∈ Finset.range t, _‖
            ≤ ∑ j ∈ Finset.range t, ‖(Pop^[t - 1 - j]) (extΩ (projΩ (Pop (projC (Pop^[j] F))))) x‖ := norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.range t, C1 * θ1 ^ (t - 1 - j) * (ρ ^ j * MF) :=
                Finset.sum_le_sum fun j _ => hPΩ_decay _ (hcross_sum j) (ρ ^ j * MF) (hcross_bound j) (t - 1 - j) x
          _ ≤ ∑ _j ∈ Finset.range t, C1 * ρ ^ (t - 1) * MF := by
                apply Finset.sum_le_sum; intro j hj
                have hjlt : j < t := Finset.mem_range.mp hj
                have hpow1 : θ1 ^ (t - 1 - j) ≤ ρ ^ (t - 1 - j) := pow_le_pow_left₀ hθ1_pos.le (le_max_right _ _) _
                have hmul : C1 * θ1 ^ (t - 1 - j) * (ρ ^ j * MF) ≤ C1 * ρ ^ (t - 1 - j) * (ρ ^ j * MF) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow1 hC1_pos.le) (by positivity)
                have hcomb : C1 * ρ ^ (t - 1 - j) * (ρ ^ j * MF) = C1 * ρ ^ (t - 1) * MF := by
                  calc C1 * ρ ^ (t - 1 - j) * (ρ ^ j * MF) = C1 * (ρ ^ (t - 1 - j) * ρ ^ j) * MF := by ring
                    _ = C1 * ρ ^ (t - 1 - j + j) * MF := by rw [← pow_add]
                    _ = C1 * ρ ^ (t - 1) * MF := by rw [show t - 1 - j + j = t - 1 by omega]
                linarith
          _ = C1 * ((t : ℝ) * ρ ^ (t - 1)) * MF := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
          _ ≤ (C1 / (θ - ρ)) * θ ^ t * MF := by
                have hbern := bernoulli_linear_decay_b16 hρ_pos.le hρ_lt_θ t
                have hdiff_pos : 0 < θ - ρ := by linarith
                have hdiv : (t : ℝ) * ρ ^ (t - 1) ≤ (1 / (θ - ρ)) * θ ^ t := by
                  have h1 : ((t : ℝ) * ρ ^ (t - 1)) * (θ - ρ) ≤ θ ^ t := by linarith
                  rw [one_div, mul_comm (θ - ρ)⁻¹, ← div_eq_mul_inv]
                  exact (le_div_iff₀ hdiff_pos).mpr h1
                calc C1 * ((t : ℝ) * ρ ^ (t - 1)) * MF ≤ C1 * ((1 / (θ - ρ)) * θ ^ t) * MF :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv hC1_pos.le) hMF_nn
                  _ = (C1 / (θ - ρ)) * θ ^ t * MF := by ring
      have hC_ge : C1 + C1 / (θ - ρ) ≤ C := le_max_right _ _
      calc ‖(Pop^[t]) (extΩ (projΩ F)) x + ∑ j ∈ Finset.range t, _‖
          ≤ ‖(Pop^[t]) (extΩ (projΩ F)) x‖ + ‖∑ j ∈ Finset.range t, _‖ := norm_add_le _ _
        _ ≤ C1 * θ ^ t * MF + (C1 / (θ - ρ)) * θ ^ t * MF := add_le_add hterm1 hterm2
        _ = (C1 + C1 / (θ - ρ)) * (θ ^ t * MF) := by ring
        _ ≤ C * (θ ^ t * MF) := mul_le_mul_of_nonneg_right hC_ge (by positivity)
        _ = C * θ ^ t * MF := by ring
    · have h1 := hC_decay t x hxG
      have hpow : ((p : ℝ) / ((p : ℝ) + 1)) ^ t ≤ θ ^ t :=
        pow_le_pow_left₀ (by positivity) (le_trans (le_max_left _ _) hρ_lt_θ.le) t
      have hC1 : 1 ≤ C := le_max_left _ _
      calc ‖(Pop^[t] F) x‖ ≤ ((p : ℝ) / ((p : ℝ) + 1)) ^ t * MF := h1
        _ ≤ 1 * (θ ^ t * MF) := by rw [one_mul]; exact mul_le_mul_of_nonneg_right hpow hMF_nn
        _ ≤ C * (θ ^ t * MF) := mul_le_mul_of_nonneg_right hC1 (by positivity)
        _ = C * θ ^ t * MF := by ring
  -- Part 2: Strict `3D` spectral gap on `V_⊥^{(3D)}`!
  have hStrict_gap : ∀ (lam : ℂ) (F : (ZMod p)ˣ × S3 → ℂ),
      IsThreeDimZeroMean p M L' F → (∃ x, F x ≠ 0) →
      (∀ x, adelicTransferOp3D p M L' c hp_odd hcoppM F x = lam * F x) →
      ‖lam‖ < ((p : ℝ) + 1) / (p : ℝ) := by
    intro lam F hF ⟨x0, hx0⟩ heig
    have hiter : ∀ t : ℕ, ∀ x, (adelicTransferOp3D p M L' c hp_odd hcoppM)^[t] F x = lam ^ t * F x := by
      intro t; induction t with
      | zero => intro x; simp
      | succ t ih =>
        intro x; rw [Function.iterate_succ_apply']
        have hfun : (adelicTransferOp3D p M L' c hp_odd hcoppM)^[t] F = fun y => lam ^ t * F y := funext ih
        rw [hfun, hM3_lin, heig, pow_succ]; ring
    by_contra hge; push Not at hge
    set MF : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun y => ‖F y‖)
    have hx0_pos : 0 < ‖F x0‖ := norm_pos_iff.mpr hx0
    have hMF_pos : 0 < MF := lt_of_lt_of_le hx0_pos (Finset.le_sup' (f := fun y => ‖F y‖) (Finset.mem_univ x0))
    have hmul_ge1 : 1 ≤ ((p : ℝ) / ((p : ℝ) + 1)) * ‖lam‖ := by
      have h1 := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ (p : ℝ) / ((p : ℝ) + 1))
      have h2 : ((p : ℝ) / ((p : ℝ) + 1)) * (((p : ℝ) + 1) / (p : ℝ)) = 1 := by field_simp [ne_of_gt hpR_pos, ne_of_gt hp1R_pos]
      linarith
    obtain ⟨t0, ht0⟩ := exists_pow_lt_of_lt_one (div_pos hx0_pos (mul_pos hC_pos hMF_pos)) hθ_lt1
    have hbound := hExp_mix F hF t0 x0
    rw [hiter t0 x0, ← mul_assoc, ← mul_pow, norm_mul, norm_pow, norm_mul, norm_div, Complex.norm_natCast, hnorm_p1] at hbound
    have hlhs_ge : ‖F x0‖ ≤ (((p : ℝ) / ((p : ℝ) + 1)) * ‖lam‖) ^ t0 * ‖F x0‖ :=
      le_mul_of_one_le_left hx0_pos.le (one_le_pow₀ hmul_ge1)
    have hrhs_lt : C * θ ^ t0 * MF < ‖F x0‖ := by
      have h1 : θ ^ t0 * (C * MF) < ‖F x0‖ := (lt_div_iff₀ (mul_pos hC_pos hMF_pos)).mp ht0
      linarith
    linarith
  -- Part 3: Exact `3D` peripheral rigidity!
  have hPeriph : ∀ (lam : ℂ) (F : (ZMod p)ˣ × S3 → ℂ),
      (∃ x, F x ≠ 0) →
      (∀ x, adelicTransferOp3D p M L' c hp_odd hcoppM F x = lam * F x) →
      ‖lam‖ = ((p : ℝ) + 1) / (p : ℝ) →
      lam = ((p : ℂ) + 1) / (p : ℂ) ∧
        ∃ α : ℂ, α ≠ 0 ∧ ∀ x, F x = α * (perronWeight3D p hp_odd x.1 : ℂ) := by
    intro lam F ⟨x0, hx0⟩ heig hlam_norm
    have hf_out0 : ∀ u : (ZMod p)ˣ, u ∉ G2 → ∀ s : S3, F (u, s) = 0 := by
      by_contra hnot; push Not at hnot
      rcases hnot with ⟨u1, hu1, s1, hne1⟩
      set Sc : Finset ((ZMod p)ˣ × S3) := Finset.univ.filter (fun y => y.1 ∉ G2)
      have hSc_ne : Sc.Nonempty := ⟨(u1, s1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1⟩⟩
      set M_out : ℝ := Sc.sup' hSc_ne (fun y => ‖F y‖)
      obtain ⟨ym, hym_mem, hym_eq⟩ := Finset.exists_mem_eq_sup' hSc_ne (fun y => ‖F y‖)
      have hMout_pos : 0 < M_out :=
        lt_of_lt_of_le (norm_pos_iff.mpr hne1) (Finset.le_sup' (f := fun y => ‖F y‖) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1⟩))
      have hym_not : ym.1 ∉ G2 := (Finset.mem_filter.mp hym_mem).2
      have hntrig : ym.1 ≠ trigUnit3D p hp_odd := fun heq => hym_not (heq ▸ htrig_mem)
      have h2not : unitTwo3D p hp_odd * ym.1 ∉ G2 := by
        intro h2m; have hm := Subgroup.mul_mem G2 (Subgroup.inv_mem G2 h2_mem) h2m
        rw [inv_mul_cancel_left] at hm; exact hym_not hm
      have heq_ym := heig ym
      unfold adelicTransferOp3D at heq_ym
      simp only [hntrig, ↓reduceIte, add_zero] at heq_ym
      have hnorm_eq := congrArg norm heq_ym
      rw [norm_mul, hlam_norm, ← hym_eq] at hnorm_eq
      have hle_next : ‖F (unitTwo3D p hp_odd * ym.1, 2 * ym.2.1, 2 * ym.2.2.1, ym.2.2.2)‖ ≤ M_out :=
        Finset.le_sup' (f := fun y => ‖F y‖) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2not⟩)
      have hgt1 : 1 < ((p : ℝ) + 1) / (p : ℝ) := by rw [one_lt_div hpR_pos]; linarith
      have hstrict : M_out < (((p : ℝ) + 1) / (p : ℝ)) * M_out := lt_mul_of_one_lt_left hMout_pos hgt1
      linarith
    let hΩ : Ω → ℂ := fun y => F (y.1.1, y.2)
    have hf_eq_ext : F = extΩ hΩ := by
      funext ⟨u, s⟩; dsimp only [extΩ, hΩ]
      by_cases hu : u ∈ G2
      · simp only [hu, ↓reduceDIte]
      · simp only [hu, ↓reduceDIte]; exact hf_out0 u hu s
    have hzero_sum_kill : ∀ (h : Ω → ℂ), (∑ y : Ω, h y = 0) →
        (∀ x, adelicTransferOp3D p M L' c hp_odd hcoppM (extΩ h) x = lam * extΩ h x) →
        ∀ x, extΩ h x = 0 := by
      intro h hsum heig_h x; by_contra hne
      have hiter_h : ∀ t : ℕ, ∀ z, (Pop^[t]) (extΩ h) z = (((p : ℂ) / ((p : ℂ) + 1)) * lam) ^ t * extΩ h z := by
        intro t; induction t with
        | zero => intro z; simp
        | succ t ih =>
          intro z; rw [Function.iterate_succ_apply']
          have hfun : (Pop^[t]) (extΩ h) = fun w => (((p : ℂ) / ((p : ℂ) + 1)) * lam) ^ t * extΩ h w := funext ih
          dsimp only [Pop]; rw [hfun, hM3_lin, heig_h z, pow_succ']; ring
      have hmu_norm : ‖((p : ℂ) / ((p : ℂ) + 1)) * lam‖ = 1 := by
        rw [norm_mul, norm_div, Complex.norm_natCast, hnorm_p1, hlam_norm]
        field_simp [ne_of_gt hpR_pos, ne_of_gt hp1R_pos]
      set Bh : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun y : Ω => ‖h y‖)
      have hx_pos : 0 < ‖extΩ h x‖ := norm_pos_iff.mpr hne
      have hBh_pos : 0 < Bh := by
        by_cases hxG : x.1 ∈ G2
        · have h1 : extΩ h x = h (⟨x.1, hxG⟩, x.2) := by dsimp only [extΩ]; simp only [hxG, ↓reduceDIte]
          rw [h1] at hx_pos
          exact lt_of_lt_of_le hx_pos (Finset.le_sup' (f := fun y : Ω => ‖h y‖) (Finset.mem_univ (⟨x.1, hxG⟩, x.2)))
        · dsimp only [extΩ] at hne; simp only [hxG, ↓reduceDIte] at hne; exact absurd trivial hne
      obtain ⟨t0, ht0⟩ := exists_pow_lt_of_lt_one (div_pos hx_pos (mul_pos hC1_pos hBh_pos)) hθ1_lt1
      have hdec := hPΩ_decay h hsum Bh (fun y => Finset.le_sup' (f := fun z : Ω => ‖h z‖) (Finset.mem_univ y)) t0 x
      rw [hiter_h t0 x, norm_mul, norm_pow, hmu_norm, one_pow, one_mul] at hdec
      have hrhs_lt : C1 * θ1 ^ t0 * Bh < ‖extΩ h x‖ := by
        have h1 : θ1 ^ t0 * (C1 * Bh) < ‖extΩ h x‖ := (lt_div_iff₀ (mul_pos hC1_pos hBh_pos)).mp ht0
        linarith
      linarith
    have hsum_ne : ∑ y : Ω, hΩ y ≠ 0 := fun h0 => hx0 (by rw [hf_eq_ext]; exact hzero_sum_kill hΩ h0 (by simpa [← hf_eq_ext] using heig) x0)
    have hsum_tot_eq : ∑ y : Ω, hΩ y = ∑ z : (ZMod p)ˣ × S3, F z := by
      rw [hf_eq_ext]
      have h1 : ∀ z : (ZMod p)ˣ × S3, extΩ hΩ z = if hz : z.1 ∈ G2 then hΩ (⟨z.1, hz⟩, z.2) else 0 := fun _ => rfl
      simp_rw [h1]; rw [Fintype.sum_prod_type, Fintype.sum_prod_type]; symm
      have hsub : (∑ u : (ZMod p)ˣ, ∑ s : S3, if hu : u ∈ G2 then hΩ (⟨u, hu⟩, s) else 0) =
          ∑ u ∈ Finset.univ.filter (· ∈ G2), ∑ s : S3, if hu : u ∈ G2 then hΩ (⟨u, hu⟩, s) else 0 := by
        symm; apply Finset.sum_subset (Finset.filter_subset _ _)
        intro u _ hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu; simp [hu]
      change (∑ u : (ZMod p)ˣ, ∑ s : S3, if hu : u ∈ G2 then hΩ (⟨u, hu⟩, s) else 0) = _
      rw [hsub, ← Finset.sum_attach (Finset.univ.filter (· ∈ G2))]
      let e : { u // u ∈ Finset.univ.filter (· ∈ G2) } ≃ Ωu :=
        { toFun := fun u => ⟨u.1, (Finset.mem_filter.mp u.2).2⟩
          invFun := fun u => ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      refine Fintype.sum_equiv e _ _ (fun u => ?_)
      have hu : u.1 ∈ G2 := (Finset.mem_filter.mp u.2).2
      apply Finset.sum_congr rfl; intro s _; simp only [hu, ↓reduceDIte]; rfl
    have hMsum_f := hM3_sum F
    have hMsum_lam : ∑ z : (ZMod p)ˣ × S3, adelicTransferOp3D p M L' c hp_odd hcoppM F z = lam * ∑ z, F z := by
      simp_rw [heig, ← Finset.mul_sum]
    have hlam_eq : lam = ((p : ℂ) + 1) / (p : ℂ) := by
      apply mul_right_cancel₀ (hsum_tot_eq ▸ hsum_ne); rw [← hMsum_lam, hMsum_f]
    set α : ℂ := (∑ y : Ω, hΩ y) / (piTot : ℂ)
    have hα_ne : α ≠ 0 := div_ne_zero hsum_ne (Complex.ofReal_ne_zero.mpr (ne_of_gt hpiTot_pos))
    let diffΩ : Ω → ℂ := fun y => hΩ y - α * (vΩ y.1 : ℂ)
    have hdiff_sum : ∑ y : Ω, diffΩ y = 0 := by
      dsimp only [diffΩ]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hpiC : (∑ y : Ω, (vΩ y.1 : ℂ)) = (piTot : ℂ) := by dsimp only [piTot]; push_cast; rfl
      rw [hpiC]; dsimp only [α]
      rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hpiTot_pos)), sub_self]
    have hdiff_ext : extΩ diffΩ = fun z => F z - α * (perronWeight3D p hp_odd z.1 : ℂ) := by
      funext ⟨u, s⟩; dsimp only [extΩ, diffΩ, hΩ, vΩ]
      by_cases hu : u ∈ G2
      · simp only [hu, ↓reduceDIte]
      · simp only [hu, ↓reduceDIte, hf_out0 u hu s]
        have h0 : perronWeight3D p hp_odd u = 0 := by
          have ha := hv_nn u; have hb : ¬ 0 < perronWeight3D p hp_odd u := fun hp0 => hu ((hv_pos_iff u).mp hp0); linarith
        simp [h0]
    have hdiff_eig : ∀ x, adelicTransferOp3D p M L' c hp_odd hcoppM (extΩ diffΩ) x = lam * extΩ diffΩ x := by
      intro x
      have hM_sub : ∀ (F1 F2 : (ZMod p)ˣ × S3 → ℂ) (y : (ZMod p)ˣ × S3),
          adelicTransferOp3D p M L' c hp_odd hcoppM (fun z => F1 z - F2 z) y =
            adelicTransferOp3D p M L' c hp_odd hcoppM F1 y - adelicTransferOp3D p M L' c hp_odd hcoppM F2 y := by
        intro F1 F2 y; unfold adelicTransferOp3D
        by_cases hy : y.1 = trigUnit3D p hp_odd
        · simp [hy, Finset.sum_sub_distrib]; ring
        · simp [hy]
      rw [hdiff_ext, hM_sub, hM3_lin, heig x, hM3_perron x, hlam_eq]; ring
    have hall0 := hzero_sum_kill diffΩ hdiff_sum hdiff_eig
    refine ⟨hlam_eq, α, hα_ne, fun x => ?_⟩
    have hx0' := hall0 x; rw [hdiff_ext] at hx0'; exact sub_eq_zero.mp hx0'
  exact ⟨⟨C, θ, hC_pos, hθ_nn, hθ_lt1, hExp_mix⟩, hStrict_gap, hPeriph⟩

/-- **§4C (`[JT3]`): Complete `3D` Locked Zero-Gap Converse & Collatz `B_3(1)` / `B_3(-5)` / `5x + 1` / `7x + 1` Dichotomy**.
1. **Universal `3D` Locked Zero-Gap Obstruction (Sharp Converse!)**: For EVERY odd prime `p ≥ 3`,
   EVERY `M ≥ 2` (`Nat.Coprime M (2 * p)`), EVERY `c : ℤ`, EVERY `L' ≥ 1`, and EVERY `q ≥ 2` with
   `q ∣ M ∧ (q ∣ (p - 1) ∨ (q : ℤ) ∣ c)`: constructs an explicit nonzero pure `z ≠ 0` eigenfunction
   `F ∈ V_⊥^{(3D)}` (`∀ u n d, ∑ z, F (u, n, z, d) = 0`) with exact eigenvalue `(p + 1) / p`!
2. **Complete `3D` Lock Dichotomy across Classic Basins (`∀ L' ≥ 1`)**:
   - **Collatz `3x + 1` on `B_3(1)` (`p = 3, c = 3`)**: STRICT `3D` spectral gap (`‖λ‖ < 4 / 3`) for EVERY `gcd(M, 6) = 1` AND EVERY `L' ≥ 1`;
   - **`3x + 1` on `B_3(-5)` (`p = 3, c = 7`)**: STRICT `3D` gap for EVERY `gcd(M, 42) = 1, ∀ L' ≥ 1` vs EXACT ZERO `3D` GAP at `q = 7, ∀ L' ≥ 1`;
   - **`5x + 1` on `B_5(1)` (`p = 5, c = 31`)**: STRICT `3D` gap for EVERY `gcd(M, 310) = 1, ∀ L' ≥ 1` vs EXACT ZERO `3D` GAP at `q = 31, ∀ L' ≥ 1`;
   - **`7x + 1` on `B_7(1)` (`p = 7, c = 7`)**: EXACT ZERO `3D` GAP at `q = 3, ∀ L' ≥ 1` vs STRICT `3D` gap at `q = 5, ∀ L' ≥ 1`! -/
theorem universal_3d_locked_zero_gap_obstruction_and_unique_collatz_dichotomy :
    (∀ {p M L' : ℕ} {c : ℤ} [Fact (Nat.Prime p)] [NeZero M] [NeZero L']
      (hp3 : 3 ≤ p) (hp_odd : p % 2 = 1) (hcopM : Nat.Coprime M (2 * p)),
      let hcoppM : Nat.Coprime p M := (hcopM.coprime_dvd_right (dvd_mul_left p 2)).symm
      ∀ {q : ℕ}, 2 ≤ q → q ∣ M → (q ∣ (p - 1) ∨ (q : ℤ) ∣ c) →
        ∃ F : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L' → ℂ,
          (∃ x, F x ≠ 0) ∧
          (∀ u n d, ∑ z : ZMod M, F (u, n, z, d) = 0) ∧
          IsThreeDimZeroMean p M L' F ∧
          ∀ x, adelicTransferOp3D p M L' c hp_odd hcoppM F x = (((p : ℂ) + 1) / (p : ℂ)) * F x) ∧
    (∀ {M L' : ℕ} [NeZero M] [NeZero L'] (hcop6 : Nat.Coprime M 6),
      let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      let hcop3M : Nat.Coprime 3 M := (hcop6.coprime_dvd_right (by decide : 3 ∣ 6)).symm
      ∀ (lam : ℂ) (F : (ZMod 3)ˣ × ZMod M × ZMod M × ZMod L' → ℂ),
        IsThreeDimZeroMean 3 M L' F → (∃ x, F x ≠ 0) →
        (∀ x, adelicTransferOp3D 3 M L' 3 (by decide) hcop3M F x = lam * F x) →
        ‖lam‖ < (4 : ℝ) / 3) ∧
    (∀ {L' : ℕ} [NeZero L'],
      let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      (∀ {M : ℕ} [NeZero M] (hcop42 : Nat.Coprime M 42),
        let hcop3M : Nat.Coprime 3 M := (hcop42.coprime_dvd_right (by decide : 3 ∣ 42)).symm
        ∀ (lam : ℂ) (F : (ZMod 3)ˣ × ZMod M × ZMod M × ZMod L' → ℂ),
          IsThreeDimZeroMean 3 M L' F → (∃ x, F x ≠ 0) →
          (∀ x, adelicTransferOp3D 3 M L' 7 (by decide) hcop3M F x = lam * F x) →
          ‖lam‖ < (4 : ℝ) / 3) ∧
      (∃ F : (ZMod 3)ˣ × ZMod 7 × ZMod 7 × ZMod L' → ℂ,
        (∃ x, F x ≠ 0) ∧ (∀ u n d, ∑ z : ZMod 7, F (u, n, z, d) = 0) ∧
        IsThreeDimZeroMean 3 7 L' F ∧
        ∀ x, adelicTransferOp3D 3 7 L' 7 (by decide) (by decide) F x = ((4 : ℂ) / 3) * F x)) ∧
    (∀ {L' : ℕ} [NeZero L'],
      let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
      (∀ {M : ℕ} [NeZero M] (hcop310 : Nat.Coprime M 310),
        let hcop5M : Nat.Coprime 5 M := (hcop310.coprime_dvd_right (by decide : 5 ∣ 310)).symm
        ∀ (lam : ℂ) (F : (ZMod 5)ˣ × ZMod M × ZMod M × ZMod L' → ℂ),
          IsThreeDimZeroMean 5 M L' F → (∃ x, F x ≠ 0) →
          (∀ x, adelicTransferOp3D 5 M L' 31 (by decide) hcop5M F x = lam * F x) →
          ‖lam‖ < (6 : ℝ) / 5) ∧
      (∃ F : (ZMod 5)ˣ × ZMod 31 × ZMod 31 × ZMod L' → ℂ,
        (∃ x, F x ≠ 0) ∧ (∀ u n d, ∑ z : ZMod 31, F (u, n, z, d) = 0) ∧
        IsThreeDimZeroMean 5 31 L' F ∧
        ∀ x, adelicTransferOp3D 5 31 L' 31 (by decide) (by decide) F x = ((6 : ℂ) / 5) * F x)) ∧
    (∀ {L' : ℕ} [NeZero L'],
      let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
      (∃ F : (ZMod 7)ˣ × ZMod 3 × ZMod 3 × ZMod L' → ℂ,
        (∃ x, F x ≠ 0) ∧ (∀ u n d, ∑ z : ZMod 3, F (u, n, z, d) = 0) ∧
        IsThreeDimZeroMean 7 3 L' F ∧
        ∀ x, adelicTransferOp3D 7 3 L' 7 (by decide) (by decide) F x = ((8 : ℂ) / 7) * F x) ∧
      (∀ (lam : ℂ) (F : (ZMod 7)ˣ × ZMod 5 × ZMod 5 × ZMod L' → ℂ),
        IsThreeDimZeroMean 7 5 L' F → (∃ x, F x ≠ 0) →
        (∀ x, adelicTransferOp3D 7 5 L' 7 (by decide) (by decide) F x = lam * F x) →
        ‖lam‖ < (8 : ℝ) / 7)) := by
  -- Part 1: Universal `3D` locked zero-gap builder (`towerPullback3D` from `(q, 1)` to `(M, L')`!)
  have hLock3D : ∀ {p M L' : ℕ} {c : ℤ} [Fact (Nat.Prime p)] [NeZero M] [NeZero L']
      (hp3 : 3 ≤ p) (hp_odd : p % 2 = 1) (hcopM : Nat.Coprime M (2 * p)),
      let hcoppM : Nat.Coprime p M := (hcopM.coprime_dvd_right (dvd_mul_left p 2)).symm
      ∀ {q : ℕ}, 2 ≤ q → q ∣ M → (q ∣ (p - 1) ∨ (q : ℤ) ∣ c) →
        ∃ F : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L' → ℂ,
          (∃ x, F x ≠ 0) ∧
          (∀ u n d, ∑ z : ZMod M, F (u, n, z, d) = 0) ∧
          IsThreeDimZeroMean p M L' F ∧
          ∀ x, adelicTransferOp3D p M L' c hp_odd hcoppM F x = (((p : ℂ) + 1) / (p : ℂ)) * F x := by
    intro p M L' c _ _ _ hp3 hp_odd hcopM
    dsimp only
    intro q hq2 hqM hlock
    have : NeZero q := ⟨by omega⟩
    have hcoppM : Nat.Coprime p M := (hcopM.coprime_dvd_right (dvd_mul_left p 2)).symm
    have hcoppq : Nat.Coprime p q := (hcopM.coprime_dvd_left hqM |>.coprime_dvd_right (dvd_mul_left p 2)).symm
    have hcop2q : Nat.Coprime 2 q := (hcopM.coprime_dvd_left hqM |>.coprime_dvd_right (dvd_mul_right 2 p)).symm
    have hu2q : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).mpr hcop2q
    have hS3_q := universal_3d_joint_fourier_monodromy_and_tower_split (p := p) (M := M) (L' := L') (c := c) hp3 hp_odd hcopM
    have hM3_perron_q := (universal_3d_joint_fourier_monodromy_and_tower_split (p := p) (M := q) (L' := 1) (c := c)
      hp3 hp_odd (hcopM.coprime_dvd_left hqM)).1.2.2.1
    have hv1_pos : 0 < perronWeight3D p hp_odd 1 := (perronWeight3D_pos_iff_b16 hp_odd 1).mpr (Subgroup.one_mem _)
    have hBuild : ∀ (g : ZMod q × ZMod q → ℂ),
        (∃ a b, g (a, b) ≠ 0) →
        (∀ a : ZMod q, ∑ b : ZMod q, g (a, b) = 0) →
        (∀ a b : ZMod q, g (2 * a, 2 * b) = g (a, b)) →
        (∀ a b : ZMod q, g (((ZMod.unitOfCoprime p hcoppq)⁻¹ : (ZMod q)ˣ) * (2 * a - 1), 2 * b + (c : ZMod q)) = g (a, b)) →
        ∃ F : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L' → ℂ,
          (∃ x, F x ≠ 0) ∧ (∀ u n d, ∑ z : ZMod M, F (u, n, z, d) = 0) ∧
          IsThreeDimZeroMean p M L' F ∧
          ∀ x, adelicTransferOp3D p M L' c hp_odd hcoppM F x = (((p : ℂ) + 1) / (p : ℂ)) * F x := by
      intro g ⟨a0, b0, hg_ne⟩ hg_zsum hg_D hg_R
      let fq : (ZMod p)ˣ × ZMod q × ZMod q × ZMod 1 → ℂ := fun x => (perronWeight3D p hp_odd x.1 : ℂ) * g (x.2.1, x.2.2.1)
      let F : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L' → ℂ := towerPullback3D hqM (one_dvd L') fq
      have hfq_eig : ∀ x : (ZMod p)ˣ × ZMod q × ZMod q × ZMod 1,
          adelicTransferOp3D p q 1 c hp_odd hcoppq fq x = (((p : ℂ) + 1) / (p : ℂ)) * fq x := by
        intro ⟨u, a, b, e⟩
        unfold adelicTransferOp3D; dsimp only [fq]
        rw [hg_D a b, hg_R a b]
        have hP := hM3_perron_q (u, a, b, e)
        unfold adelicTransferOp3D at hP
        by_cases hu : u = trigUnit3D p hp_odd
        · simp only [hu, ↓reduceIte] at hP ⊢
          rw [← Finset.sum_mul]; linear_combination g (a, b) * hP
        · simp only [hu, ↓reduceIte, add_zero] at hP ⊢
          linear_combination g (a, b) * hP
      have hπ_surj : Function.Surjective (ZMod.castHom hqM (ZMod q)) :=
        fun a => ⟨(a.val : ZMod M), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
      rcases hπ_surj a0 with ⟨n0, hn0⟩
      rcases hπ_surj b0 with ⟨z0, hz0⟩
      have hZsum : ∀ u n d, ∑ z : ZMod M, F (u, n, z, d) = 0 := by
        intro u n d
        dsimp only [F, towerPullback3D, fq]
        rw [← Finset.mul_sum]
        set π := ZMod.castHom hqM (ZMod q)
        have hgroup : ∑ z : ZMod M, g (π n, π z) = ((M / q : ℕ) : ℂ) * ∑ b : ZMod q, g (π n, b) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
          have h1 : ∀ b ∈ (Finset.univ : Finset (ZMod q)),
              ∑ z ∈ Finset.univ.filter (fun t : ZMod M => π t = b), g (π n, π z) = ((M / q : ℕ) : ℂ) * g (π n, b) := by
            intro b _
            have h2 : ∑ z ∈ Finset.univ.filter (fun t : ZMod M => π t = b), g (π n, π z) =
                ∑ _z ∈ Finset.univ.filter (fun t : ZMod M => π t = b), g (π n, b) :=
              Finset.sum_congr rfl fun z hz => by rw [(Finset.mem_filter.mp hz).2]
            rw [h2, Finset.sum_const, zmod_castHom_fiber_card_b16 hqM b, nsmul_eq_mul]
          rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
        rw [hgroup, hg_zsum (π n), mul_zero, mul_zero]
      refine ⟨F, ⟨(1, n0, z0, 0), ?_⟩, hZsum, ?_, ?_⟩
      · dsimp only [F, towerPullback3D, fq]; rw [hn0, hz0]
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hv1_pos)) hg_ne
      · intro u
        have h1 : ∀ n : ZMod M, ∑ z : ZMod M, ∑ d : ZMod L', F (u, n, z, d) = 0 := fun n => by
          rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun d _ => hZsum u n d
        simp [h1]
      · intro x
        dsimp only [F]
        rw [(hS3_q.2.2 hqM (one_dvd L')).1 fq x]
        exact hfq_eig _
    rcases hlock with hq_pm1 | hqc
    · have hp_eq1 : (p : ZMod q) = 1 := by
        have h1 : p - 1 + 1 = p := by omega
        have h0 : ((p - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff (p - 1) q).mpr hq_pm1
        have hc := congrArg (Nat.cast : ℕ → ZMod q) h1
        push_cast at hc; rw [h0, zero_add] at hc; exact hc.symm
      have hupInv_eq1 : (((ZMod.unitOfCoprime p hcoppq)⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
        have h1 : (p : ZMod q) * (((ZMod.unitOfCoprime p hcoppq)⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
          rw [show (p : ZMod q) = ((ZMod.unitOfCoprime p hcoppq : (ZMod q)ˣ) : ZMod q) by simp]
          exact Units.mul_inv _
        rwa [hp_eq1, one_mul] at h1
      let gA : ZMod q × ZMod q → ℂ := fun s => (if (c : ZMod q) * s.1 + s.2 = 0 then 1 else 0) - (1 : ℂ) / (q : ℂ)
      apply hBuild gA
      · refine ⟨0, 0, ?_⟩; dsimp only [gA]; simp only [mul_zero, add_zero, ↓reduceIte]
        have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        intro h0; have h1 : (1 : ℂ) = 1 / (q : ℂ) := sub_eq_zero.mp h0
        have h2 : (q : ℂ) = 1 := by field_simp [hqC] at h1; exact h1
        have h3 : q = 1 := by exact_mod_cast h2
        omega
      · intro a; dsimp only [gA]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card q, nsmul_eq_mul]
        have h1 : ∑ b : ZMod q, (if (c : ZMod q) * a + b = 0 then (1 : ℂ) else 0) = 1 := by
          rw [Finset.sum_eq_single (-(c : ZMod q) * a)]
          · simp
          · intro b _ hb; have hne : (c : ZMod q) * a + b ≠ 0 := fun h0 => hb (by linear_combination h0); simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [h1]; field_simp [hqC]; ring
      · intro a b; dsimp only [gA]
        have hiff : (c : ZMod q) * (2 * a) + 2 * b = 0 ↔ (c : ZMod q) * a + b = 0 := by
          rw [show (c : ZMod q) * (2 * a) + 2 * b = 2 * ((c : ZMod q) * a + b) by ring]; exact hu2q.mul_right_eq_zero
        simp [hiff]
      · intro a b; dsimp only [gA]
        have hrew : (c : ZMod q) * ((((ZMod.unitOfCoprime p hcoppq)⁻¹ : (ZMod q)ˣ) : ZMod q) * (2 * a - 1)) +
            (2 * b + (c : ZMod q)) = 2 * ((c : ZMod q) * a + b) := by rw [hupInv_eq1]; ring
        have hiff : (c : ZMod q) * ((((ZMod.unitOfCoprime p hcoppq)⁻¹ : (ZMod q)ˣ) : ZMod q) * (2 * a - 1)) +
            (2 * b + (c : ZMod q)) = 0 ↔ (c : ZMod q) * a + b = 0 := by rw [hrew]; exact hu2q.mul_right_eq_zero
        simp [hiff]
    · have hc0 : (c : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd c q).mpr hqc
      let gB : ZMod q × ZMod q → ℂ := fun s => (if s.2 = 0 then 1 else 0) - (1 : ℂ) / (q : ℂ)
      apply hBuild gB
      · refine ⟨0, 0, ?_⟩; dsimp only [gB]; simp only [↓reduceIte]
        have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        intro h0; have h1 : (1 : ℂ) = 1 / (q : ℂ) := sub_eq_zero.mp h0
        have h2 : (q : ℂ) = 1 := by field_simp [hqC] at h1; exact h1
        have h3 : q = 1 := by exact_mod_cast h2
        omega
      · intro a; dsimp only [gB]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card q, nsmul_eq_mul]
        have h1 : ∑ b : ZMod q, (if b = 0 then (1 : ℂ) else 0) = 1 := by simp
        have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [h1]; field_simp [hqC]; ring
      · intro a b; dsimp only [gB]; simp [hu2q.mul_right_eq_zero]
      · intro a b; dsimp only [gB]; rw [hc0, add_zero]; simp [hu2q.mul_right_eq_zero]
  refine ⟨fun hp3 hp_odd hcopM => hLock3D hp3 hp_odd hcopM, ?_, ?_, ?_, ?_⟩
  · -- Collatz `3x + 1` on `B_3(1)` (`p = 3, c = 3`): ALL `gcd(M, 6) = 1, ∀ L' ≥ 1`!
    intro M L' _ _ hcop6; dsimp only
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hcop2 : Nat.Coprime M 2 := hcop6.coprime_dvd_right (by decide)
    have hcop3 : Nat.Coprime M 3 := hcop6.coprime_dvd_right (by decide)
    have hcop12 : Nat.Coprime M (2 * 3 * (3 - 1)) := by
      have : 2 * 3 * (3 - 1) = (2 * 2) * 3 := by decide
      rw [this]; exact (hcop2.mul_right hcop2).mul_right hcop3
    have huc3 : IsUnit ((3 : ℤ) : ZMod M) := by simpa using (ZMod.isUnit_iff_coprime 3 M).mpr hcop3.symm
    have h := (universal_unlocked_3d_primitivity_and_exponential_spectral_gap (p := 3) (M := M) (L' := L') (c := 3)
      (by decide) (by decide) hcop12 huc3).2.1
    intro lam F hF hne heig
    have hlt := h lam F hF hne heig; norm_num at hlt; exact hlt
  · -- `B_3(-5)` (`p = 3, c = 7`): unlocked for `gcd(M, 42) = 1` vs locked at `q = 7`!
    intro L' _; dsimp only
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    refine ⟨?_, ?_⟩
    · intro M _ hcop42
      have hcop2 : Nat.Coprime M 2 := hcop42.coprime_dvd_right (by decide)
      have hcop3 : Nat.Coprime M 3 := hcop42.coprime_dvd_right (by decide)
      have hcop7 : Nat.Coprime M 7 := hcop42.coprime_dvd_right (by decide)
      have hcop12 : Nat.Coprime M (2 * 3 * (3 - 1)) := by
        have : 2 * 3 * (3 - 1) = (2 * 2) * 3 := by decide
        rw [this]; exact (hcop2.mul_right hcop2).mul_right hcop3
      have huc7 : IsUnit ((7 : ℤ) : ZMod M) := by simpa using (ZMod.isUnit_iff_coprime 7 M).mpr hcop7.symm
      have h := (universal_unlocked_3d_primitivity_and_exponential_spectral_gap (p := 3) (M := M) (L' := L') (c := 7)
        (by decide) (by decide) hcop12 huc7).2.1
      intro lam F hF hne heig
      have hlt := h lam F hF hne heig; norm_num at hlt; exact hlt
    · rcases hLock3D (p := 3) (M := 7) (L' := L') (c := 7) (by decide) (by decide) (by decide)
        (q := 7) (by decide) (dvd_refl 7) (Or.inr (dvd_refl 7)) with ⟨F, h1, h2, h3, h4⟩
      refine ⟨F, h1, h2, h3, fun x => ?_⟩
      have hx := h4 x; norm_num at hx; exact hx
  · -- `5x + 1` (`p = 5, c = 31`): unlocked for `gcd(M, 310) = 1` vs locked at `q = 31`!
    intro L' _; dsimp only
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    refine ⟨?_, ?_⟩
    · intro M _ hcop310
      have hcop2 : Nat.Coprime M 2 := hcop310.coprime_dvd_right (by decide)
      have hcop5 : Nat.Coprime M 5 := hcop310.coprime_dvd_right (by decide)
      have hcop31 : Nat.Coprime M 31 := hcop310.coprime_dvd_right (by decide)
      have hcop40 : Nat.Coprime M (2 * 5 * (5 - 1)) := by
        have : 2 * 5 * (5 - 1) = (2 * (2 * 2)) * 5 := by decide
        rw [this]; exact (hcop2.mul_right (hcop2.mul_right hcop2)).mul_right hcop5
      have huc31 : IsUnit ((31 : ℤ) : ZMod M) := by simpa using (ZMod.isUnit_iff_coprime 31 M).mpr hcop31.symm
      have h := (universal_unlocked_3d_primitivity_and_exponential_spectral_gap (p := 5) (M := M) (L' := L') (c := 31)
        (by decide) (by decide) hcop40 huc31).2.1
      intro lam F hF hne heig
      have hlt := h lam F hF hne heig; norm_num at hlt; exact hlt
    · rcases hLock3D (p := 5) (M := 31) (L' := L') (c := 31) (by decide) (by decide) (by decide)
        (q := 31) (by decide) (dvd_refl 31) (Or.inr (dvd_refl 31)) with ⟨F, h1, h2, h3, h4⟩
      refine ⟨F, h1, h2, h3, fun x => ?_⟩
      have hx := h4 x; norm_num at hx; exact hx
  · -- `7x + 1` (`p = 7, c = 7`): locked at `q = 3` vs unlocked at `q = 5`!
    intro L' _; dsimp only
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    refine ⟨?_, ?_⟩
    · rcases hLock3D (p := 7) (M := 3) (L' := L') (c := 7) (by decide) (by decide) (by decide)
        (q := 3) (by decide) (dvd_refl 3) (Or.inl (by decide)) with ⟨F, h1, h2, h3, h4⟩
      refine ⟨F, h1, h2, h3, fun x => ?_⟩
      have hx := h4 x; norm_num at hx; exact hx
    · have h := (universal_unlocked_3d_primitivity_and_exponential_spectral_gap (p := 7) (M := 5) (L' := L') (c := 7)
        (by decide) (by decide) (by decide) (by simpa using (ZMod.isUnit_iff_coprime 7 5).mpr (by decide))).2.1
      intro lam F hF hne heig
      have hlt := h lam F hF hne heig; norm_num at hlt; exact hlt

/-! ## §5. Master Capstone -/

/-- **Phase 25 Pillar 3 Batch 16 Master Theorem (`[JS3]` + `[JT3]` + `[JU3]`++)**:
Packages all five pillars of the Universal `3D` `(n, z, d)` Adelic Transfer Operator, Closed-Form Odd-Depth
Spectral Gap, & Scalar Quotient Collapse Theory into one unified statement:
1. Exact `(p - 1) M → M` scalar quotient collapse `Π_u (T_φ g) = C_φ (Π_u g)` & unconditional universal
   spectral floor `‖ω_2‖ = 1` (normalized `p / (p + 1)`) on `V_⊥^{(3D)}` for EVERY `p ≥ 3, M ≥ 2, L' ≥ 1`;
2. Exact closed-form odd-depth `d(n) mod L'` spectral gap `oddDepthGap p L' = max(p/(p+1), sqrt(p^2 + 2p cos(2π/L') + 1)/(p+1)) < 1`
   (both sharp upper bound on `V_⊥^{(d)}` AND exact attainment, with `L' ∈ {2, 3}` plateau vs `L' ≥ 4` crossover);
3. Exact `3D` joint `(z, d)`-Fourier monodromy & `(dM ∣ M, dL ∣ L')` tower pullback-shell commutation;
4. Universal unlocked `3D` primitivity, exponential `3D` mixing, & strict `3D` spectral gap `‖λ‖ < (p + 1)/p`
   for EVERY `gcd(M, 2 p (p - 1)) = 1`, `IsUnit (c : ZMod M)`, AND EVERY `L' ≥ 1` (ZERO `d`-locks!);
5. Sharp `3D` locked zero-gap converse for BOTH `q ∣ (p - 1)` AND `q ∣ c`! -/
theorem universal_3d_adelic_transfer_operator_odd_depth_closed_gap_and_scalar_quotient_collapse_master :
    (∀ {p M : ℕ} [Fact (Nat.Prime p)] [NeZero M], 3 ≤ p → ∀ (hp_odd : p % 2 = 1)
      (hcopM : Nat.Coprime M (2 * p)) (φ : ℂ),
      let hcoppM : Nat.Coprime p M := (hcopM.coprime_dvd_right (dvd_mul_left p 2)).symm
      (∀ g n, uSumProj p M (twistedModeOp p M hp_odd hcoppM φ g) n = scalarModeOp p M hcoppM φ (uSumProj p M g) n) ∧
      (2 ≤ M → ∀ (c : ℤ) (L' : ℕ) [NeZero L'],
        ∃ (ω2 : ℂ) (F_fl : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L' → ℂ),
          ‖ω2‖ = 1 ∧ (∃ x, F_fl x ≠ 0) ∧ IsThreeDimZeroMean p M L' F_fl ∧
          ∀ x, adelicTransferOp3D p M L' c hp_odd hcoppM F_fl x = ω2 * F_fl x)) ∧
    (∀ {p L' : ℕ} [Fact (Nat.Prime p)] [NeZero L'], 3 ≤ p → ∀ (hp_odd : p % 2 = 1), 2 ≤ L' →
      oddDepthGap p L' < 1 ∧
      (∀ (lam : ℂ) (f : (ZMod p)ˣ × ZMod L' → ℂ),
        IsOddDepthZeroMean p L' f → (∃ x, f x ≠ 0) →
        (∀ x, oddDepthTransferOp p L' hp_odd f x = lam * f x) →
        ‖lam‖ / (((p : ℝ) + 1) / (p : ℝ)) ≤ oddDepthGap p L') ∧
      (∃ (lam : ℂ) (f : (ZMod p)ˣ × ZMod L' → ℂ),
        IsOddDepthZeroMean p L' f ∧ (∃ x, f x ≠ 0) ∧
        (∀ x, oddDepthTransferOp p L' hp_odd f x = lam * f x) ∧
        ‖lam‖ / (((p : ℝ) + 1) / (p : ℝ)) = oddDepthGap p L')) ∧
    (∀ {p M L' : ℕ} {c : ℤ} [Fact (Nat.Prime p)] [NeZero M] [NeZero L'], 3 ≤ p → ∀ (hp_odd : p % 2 = 1)
      (hcopM : Nat.Coprime M (2 * p * (p - 1))), IsUnit (c : ZMod M) →
      let hcoppM : Nat.Coprime p M := (hcopM.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left p 2) _)).symm
      ∀ (lam : ℂ) (F : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L' → ℂ),
        IsThreeDimZeroMean p M L' F → (∃ x, F x ≠ 0) →
        (∀ x, adelicTransferOp3D p M L' c hp_odd hcoppM F x = lam * F x) →
        ‖lam‖ < ((p : ℝ) + 1) / (p : ℝ)) ∧
    (∀ {p M L' : ℕ} {c : ℤ} [Fact (Nat.Prime p)] [NeZero M] [NeZero L'], 3 ≤ p → ∀ (hp_odd : p % 2 = 1)
      (hcopM : Nat.Coprime M (2 * p)),
      let hcoppM : Nat.Coprime p M := (hcopM.coprime_dvd_right (dvd_mul_left p 2)).symm
      ∀ {q : ℕ}, 2 ≤ q → q ∣ M → (q ∣ (p - 1) ∨ (q : ℤ) ∣ c) →
        ∃ F : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L' → ℂ,
          (∃ x, F x ≠ 0) ∧ (∀ u n d, ∑ z : ZMod M, F (u, n, z, d) = 0) ∧
          IsThreeDimZeroMean p M L' F ∧
          ∀ x, adelicTransferOp3D p M L' c hp_odd hcoppM F x = (((p : ℂ) + 1) / (p : ℂ)) * F x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p M _ _ hp3 hp_odd hcopM φ
    have hS1 := universal_scalar_quotient_collapse_and_spectral_floor hp3 hp_odd hcopM φ
    refine ⟨hS1.1, fun hM2 c L' _ => ?_⟩
    rcases hS1.2.2.2.2.2 hM2 c L' with ⟨ω2, F_fl, h1, h2, _, h3, h4⟩
    exact ⟨ω2, F_fl, h1, h2, h3, h4⟩
  · intro p L' _ _ hp3 hp_odd hL2
    have hS2 := universal_odd_depth_exact_spectrum_and_closed_form_gap (p := p) (L' := L') hp3 hp_odd hL2
    exact ⟨hS2.2.2.1, hS2.2.2.2.1, hS2.2.2.2.2.1⟩
  · intro p M L' c _ _ _ hp3 hp_odd hcopM huc
    exact (universal_unlocked_3d_primitivity_and_exponential_spectral_gap hp3 hp_odd hcopM huc).2.1
  · intro p M L' c _ _ _ hp3 hp_odd hcopM
    exact universal_3d_locked_zero_gap_obstruction_and_unique_collatz_dichotomy.1 hp3 hp_odd hcopM

end UniversalThreeDimensionalAdelicTransferOperatorOddDepthClosedGapAndScalarQuotientCollapse

end
