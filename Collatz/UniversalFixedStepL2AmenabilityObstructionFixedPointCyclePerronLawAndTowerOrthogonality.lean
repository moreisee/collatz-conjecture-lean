module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

@[expose] public section

/-!
# Phase 25 Pillar 3 Batch 17 — Universal Fixed-Step `L²(π)` Solvable-Amenability Obstruction,
# Universal `(-1/(p - 2))`-Cycle Perron Submatrix Law & Mersenne Exactness Dichotomy,
# and Universal `3D` Tower `L²(π)`-Orthogonal Direct-Sum Decomposition (`[JR3B]` + `[JV3A]` + `[JW3A]`)

100% standalone pure-Mathlib formalization proving four sharp, universal structural theorems
around the `px + 1` (`p ≥ 3` odd prime) adelic transfer and Markov operators:

1. **§1 (`[JR3B]` Part 1 — Exact `k = 1` Collision Identity & Quantitative `3D` Dephasing Obstruction)**:
   - Universal `L²(π)` Markov contraction (`1D` and `3D`) for EVERY `k : ℕ`;
   - Exact `k = 1` zero-dissipation collision identity `Q(δ_{n_t} - 1/M) = δ_{n_c} - 1/M` at
     `n_c = -(2(p - 1))⁻¹`, `n_t = -(p - 1)⁻¹` ⇒ `‖Q_{p, M}|_{V_⊥}‖_{L²(π)} = 1` IDENTICALLY
     for EVERY odd prime `p ≥ 3` and EVERY unlocked `M ≥ 2` (`gcd(M, 2p(p - 1)) = 1`);
   - Exact quantitative `k`-step `z`-dephasing lower bound on `V_⊥^{(3D)}`:
     `‖(Q^{(3D)}_{p, M, L'})^k (e_M(z))‖_{L²(π)} ≥ 1 - 2π|c|(2^k - 1) / M → 1` as `M → ∞`.

2. **§2 (`[JR3B]` Part 2 — Explicit `1D` Solvable-Amenability Følner Box Theorem)**:
   - Using the explicit `2`-`p` solvable Følner box
     `F_N = { m · 2^{-a} · p^{-b} mod M : 2 ≤ a ≤ N + 1, 1 ≤ b ≤ N, 1 ≤ m ≤ L, gcd(m, 2p) = 1 }`,
     we prove constructively (ZERO abstract amenability black boxes!) that for EVERY odd prime `p ≥ 3`,
     EVERY fixed `k : ℕ`, and EVERY `ε > 0`, there exists `M₀` such that for ALL `M ≥ M₀` with
     `gcd(M, 2p) = 1`, the explicit `1D` zero-mean indicator `g = 1_{F_N} - |F_N|/M ∈ V_⊥^{(1D)}`
     satisfies `‖(Q^{(1D)}_{p, M})^k g‖_{L²(π)} ≥ (1 - ε) ‖g‖_{L²(π)}`!
   - Corollary (**Pillar 3 Fixed-Step `L²(π)` Amenability Barrier**): No uniform-in-`M` fixed-`k`
     `L²(π)` contraction bound `‖Q_{p, M}^k|_{V_⊥}‖_{L²(π)} ≤ θ < 1` exists for ANY `p ≥ 3` and ANY fixed `k`.

3. **§3 (`[JV3A]` — Universal `(-1/(p - 2))`-Cycle Perron Submatrix Law & Infinite Mersenne Dichotomy)**:
   - Complete spectral theory of the minimal `L`-cycle Perron matrix `B_{p, L} = S_L + (1/p) E_{0,0}`:
     exact characteristic equation `λ^L - (1/p) λ^{L-1} = 1`, unique Perron root `λ*(p, L) ∈ (1, (p+1)/p)`,
     strictly positive eigenvector, spectral-radius dominance over all complex eigenvalues,
     **exact two-sided analytic bounds `((p + 1)/p)^{1/L} < λ*(p, L) < (p/(p - 1))^{1/L}`**,
     exact `L = 2` closed form `(1 + √(1 + 4p²))/(2p)`, and strict monotonicity `L₁ < L₂ ⇒ λ*(p, L₂) < λ*(p, L₁)`;
   - Universal embedding on the `⟨2⟩`-orbit `O*` of the unique `r_p`-fixed point `n* = -(p - 2)⁻¹`
     (`gcd(M, 2p(p - 2)) = 1`), entrywise Collatz–Wielandt domination `(C|_{O*})^k v* ≥ (λ*)^k v*`,
     and exact extra-edge criterion `2^{j+1} + (p - 2) ≡ p · 2^k (mod M)`;
   - **Infinite Mersenne `M = 2^L - 1` Exactness Dichotomy**: `p = 3` ALWAYS has the extra edge
     `(L - 2) → (L - 1)` for every `L ≥ 3`, whereas `p = 5` (ALL `L ≥ 3`, `gcd(2^L - 1, 15) = 1`)
     and `p = 7` (ALL `L ≥ 2`, `gcd(2^L - 1, 70) = 1`) have **ZERO extra edges** (`C|_{O*} = B_{p, L}` identically!).

4. **§4 (`[JW3A]` — Universal `3D` Tower `L²(π)`-Orthogonal Direct-Sum & Pure-Shell Spectral Split)**:
   - Idempotent fiber-average projection `P = towerFiberAvg3D`, exact `L²(π)` orthogonality
     `⟨towerPullback3D f, G⟩_{L²(π)} = 0` for all `G ∈ ker(P)`, Pythagorean norm identity,
     exact `M^{(3D)}` & `Q^{(3D)}` invariance of both pullback and pure-shell subspaces, complete
     spectral union `spec(M_{M, L'}) = spec(M_{dM, dL}) ∪ spec(M_{M, L'}|_{ker P})`, and exact
     inclusion of every primitive `z`-shell (`q ∤ ξ.val` at `M = q^{e+1}`) inside `ker(P)`.
-/

namespace UniversalFixedStepL2AmenabilityObstructionFixedPointCyclePerronLawAndTowerOrthogonality

/-! ## §0. Standalone Definitions & Private Helpers -/

/-- The unit `2 ∈ (ZMod p)ˣ` for any odd prime `p`. -/
def unitTwo (p : ℕ) [Fact (Nat.Prime p)] (hp_odd : p % 2 = 1) : (ZMod p)ˣ :=
  ZMod.unitOfCoprime 2 (by
    have h1 : Nat.gcd 2 p = Nat.gcd (p % 2) 2 := Nat.gcd_rec 2 p
    rw [Nat.Coprime, h1, hp_odd]; decide)

/-- The trigger unit `2⁻¹ ∈ (ZMod p)ˣ`. -/
def trigUnit (p : ℕ) [Fact (Nat.Prime p)] (hp_odd : p % 2 = 1) : (ZMod p)ˣ :=
  (unitTwo p hp_odd)⁻¹

/-- The doubling subgroup `⟨2⟩_p = { u ∈ (ZMod p)ˣ : ∃ j < p, 2^j = u }` (decidable `Fintype`). -/
abbrev perronSubgroup (p : ℕ) [Fact (Nat.Prime p)] (hp_odd : p % 2 = 1) :=
  { u : (ZMod p)ˣ // ∃ j < p, (unitTwo p hp_odd) ^ j = u }

/-- The Perron right-eigenvector weight `v_p(u)` supported on `⟨2⟩_p`. -/
noncomputable def perronWeight (p : ℕ) [Fact (Nat.Prime p)] (hp_odd : p % 2 = 1) (u : (ZMod p)ˣ) : ℝ :=
  if h : ∃ j < orderOf (unitTwo p hp_odd), (unitTwo p hp_odd) ^ j = u then
    (((p : ℝ) + 1) / (p : ℝ)) ^ (Nat.find h)
  else 0

/-- Additive character `e_K(a) = exp(2π i · a.val / K)` on `ZMod K`. -/
noncomputable def charMod (K : ℕ) [NeZero K] (a : ZMod K) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (K : ℂ))

/-- Stationary probability weight on `⟨2⟩_p`: `π_u(u) = v_p(u) / ∑ v_p`. -/
noncomputable def stationaryUnitProb (p : ℕ) [Fact (Nat.Prime p)] (hp_odd : p % 2 = 1)
    (u : perronSubgroup p hp_odd) : ℝ :=
  perronWeight p hp_odd u.1 / ∑ w : perronSubgroup p hp_odd, perronWeight p hp_odd w.1

/-- Stationary probability distribution `π_{1D}(u, n) = π_u(u) / M` on `⟨2⟩_p × ZMod M`. -/
noncomputable def stationaryProb1D (p M : ℕ) [Fact (Nat.Prime p)] [NeZero M] (hp_odd : p % 2 = 1)
    (x : perronSubgroup p hp_odd × ZMod M) : ℝ :=
  stationaryUnitProb p hp_odd x.1 / (M : ℝ)

/-- Stationary probability distribution `π_{3D}(u, n, z, d) = π_u(u) / (M² L')` on `⟨2⟩_p × (ZMod M)² × ZMod L'`. -/
noncomputable def stationaryProb3D (p M L' : ℕ) [Fact (Nat.Prime p)] [NeZero M] [NeZero L']
    (hp_odd : p % 2 = 1) (x : perronSubgroup p hp_odd × ZMod M × ZMod M × ZMod L') : ℝ :=
  stationaryUnitProb p hp_odd x.1 / ((M : ℝ) * (M : ℝ) * (L' : ℝ))

/-- `1D` Perron-conjugated Markov transition kernel `Q^{(1D)}_{p, M}` on `⟨2⟩_p × ZMod M`. -/
noncomputable def markovKernel1D (p M : ℕ) [Fact (Nat.Prime p)] [NeZero M]
    (hp_odd : p % 2 = 1) (hcoppM : Nat.Coprime p M)
    (x y : perronSubgroup p hp_odd × ZMod M) : ℝ :=
  (if y.1.1 = unitTwo p hp_odd * x.1.1 ∧ y.2 = 2 * x.2 then
    ((p : ℝ) / ((p : ℝ) + 1)) * (perronWeight p hp_odd y.1.1 / perronWeight p hp_odd x.1.1)
  else 0) +
  (if x.1.1 = trigUnit p hp_odd ∧
      y.2 = (((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * x.2 - 1) then
    ((1 : ℝ) / ((p : ℝ) + 1)) * (perronWeight p hp_odd y.1.1 / perronWeight p hp_odd x.1.1)
  else 0)

/-- `1D` Perron-conjugated Markov operator `(Q^{(1D)}_{p, M} g)(x) = ∑_y Q(x, y) g(y)`. -/
noncomputable def markovOp1D (p M : ℕ) [Fact (Nat.Prime p)] [NeZero M]
    (hp_odd : p % 2 = 1) (hcoppM : Nat.Coprime p M)
    (g : perronSubgroup p hp_odd × ZMod M → ℂ)
    (x : perronSubgroup p hp_odd × ZMod M) : ℂ :=
  ∑ y : perronSubgroup p hp_odd × ZMod M, (markovKernel1D p M hp_odd hcoppM x y : ℂ) * g y

/-- `3D` Perron-conjugated Markov transition kernel `Q^{(3D)}_{p, M, L', c}` on `⟨2⟩_p × (ZMod M)² × ZMod L'`. -/
noncomputable def markovKernel3D (p M L' : ℕ) (c : ℤ) [Fact (Nat.Prime p)] [NeZero M] [NeZero L']
    (hp_odd : p % 2 = 1) (hcoppM : Nat.Coprime p M)
    (x y : perronSubgroup p hp_odd × ZMod M × ZMod M × ZMod L') : ℝ :=
  (if y.1.1 = unitTwo p hp_odd * x.1.1 ∧
      y.2 = (2 * x.2.1, 2 * x.2.2.1, x.2.2.2) then
    ((p : ℝ) / ((p : ℝ) + 1)) * (perronWeight p hp_odd y.1.1 / perronWeight p hp_odd x.1.1)
  else 0) +
  (if x.1.1 = trigUnit p hp_odd ∧
      y.2 = ((((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * x.2.1 - 1),
        2 * x.2.2.1 + (c : ZMod M), x.2.2.2 + 1) then
    ((1 : ℝ) / ((p : ℝ) + 1)) * (perronWeight p hp_odd y.1.1 / perronWeight p hp_odd x.1.1)
  else 0)

/-- `3D` Perron-conjugated Markov operator `(Q^{(3D)}_{p, M, L', c} F)(x) = ∑_y Q(x, y) F(y)`. -/
noncomputable def markovOp3D (p M L' : ℕ) (c : ℤ) [Fact (Nat.Prime p)] [NeZero M] [NeZero L']
    (hp_odd : p % 2 = 1) (hcoppM : Nat.Coprime p M)
    (F : perronSubgroup p hp_odd × ZMod M × ZMod M × ZMod L' → ℂ)
    (x : perronSubgroup p hp_odd × ZMod M × ZMod M × ZMod L') : ℂ :=
  ∑ y : perronSubgroup p hp_odd × ZMod M × ZMod M × ZMod L',
    (markovKernel3D p M L' c hp_odd hcoppM x y : ℂ) * F y

/-- Squared `L²(π_{1D})` norm on `⟨2⟩_p × ZMod M`. -/
noncomputable def l2PiSqNorm1D (p M : ℕ) [Fact (Nat.Prime p)] [NeZero M] (hp_odd : p % 2 = 1)
    (g : perronSubgroup p hp_odd × ZMod M → ℂ) : ℝ :=
  ∑ x : perronSubgroup p hp_odd × ZMod M, stationaryProb1D p M hp_odd x * ‖g x‖ ^ 2

/-- `L²(π_{1D})` norm on `⟨2⟩_p × ZMod M`. -/
noncomputable def l2PiNorm1D (p M : ℕ) [Fact (Nat.Prime p)] [NeZero M] (hp_odd : p % 2 = 1)
    (g : perronSubgroup p hp_odd × ZMod M → ℂ) : ℝ :=
  Real.sqrt (l2PiSqNorm1D p M hp_odd g)

/-- Squared `L²(π_{3D})` norm on `⟨2⟩_p × (ZMod M)² × ZMod L'`. -/
noncomputable def l2PiSqNorm3D (p M L' : ℕ) [Fact (Nat.Prime p)] [NeZero M] [NeZero L']
    (hp_odd : p % 2 = 1) (F : perronSubgroup p hp_odd × ZMod M × ZMod M × ZMod L' → ℂ) : ℝ :=
  ∑ x : perronSubgroup p hp_odd × ZMod M × ZMod M × ZMod L',
    stationaryProb3D p M L' hp_odd x * ‖F x‖ ^ 2

/-- `L²(π_{3D})` norm on `⟨2⟩_p × (ZMod M)² × ZMod L'`. -/
noncomputable def l2PiNorm3D (p M L' : ℕ) [Fact (Nat.Prime p)] [NeZero M] [NeZero L']
    (hp_odd : p % 2 = 1) (F : perronSubgroup p hp_odd × ZMod M × ZMod M × ZMod L' → ℂ) : ℝ :=
  Real.sqrt (l2PiSqNorm3D p M L' hp_odd F)

/-- `L²(π_{3D})` Hermitian inner product on `⟨2⟩_p × (ZMod M)² × ZMod L'`. -/
noncomputable def l2PiInner3D (p M L' : ℕ) [Fact (Nat.Prime p)] [NeZero M] [NeZero L']
    (hp_odd : p % 2 = 1)
    (F G : perronSubgroup p hp_odd × ZMod M × ZMod M × ZMod L' → ℂ) : ℂ :=
  ∑ x : perronSubgroup p hp_odd × ZMod M × ZMod M × ZMod L',
    (stationaryProb3D p M L' hp_odd x : ℂ) * star (F x) * G x

/-- `1D` zero-mean subspace `V_⊥^{(1D)}`. -/
def IsZeroMean1D (p M : ℕ) [Fact (Nat.Prime p)] [NeZero M] (hp_odd : p % 2 = 1)
    (g : perronSubgroup p hp_odd × ZMod M → ℂ) : Prop :=
  ∀ u : perronSubgroup p hp_odd, ∑ n : ZMod M, g (u, n) = 0

/-- `3D` zero-mean subspace `V_⊥^{(3D)}` on `⟨2⟩_p × (ZMod M)² × ZMod L'`. -/
def IsZeroMean3D (p M L' : ℕ) [Fact (Nat.Prime p)] [NeZero M] [NeZero L'] (hp_odd : p % 2 = 1)
    (F : perronSubgroup p hp_odd × ZMod M × ZMod M × ZMod L' → ℂ) : Prop :=
  ∀ u : perronSubgroup p hp_odd,
    ∑ n : ZMod M, ∑ z : ZMod M, ∑ d : ZMod L', F (u, n, z, d) = 0

/-- Full `3D` adelic transfer operator `M^{(3D)}_{p, M, L', c}` on `(ZMod p)ˣ × (ZMod M)² × ZMod L'`. -/
noncomputable def adelicTransferOp3D (p M L' : ℕ) (c : ℤ)
    [Fact (Nat.Prime p)] [NeZero M] [NeZero L']
    (hp_odd : p % 2 = 1) (hcoppM : Nat.Coprime p M)
    (F : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L' → ℂ)
    (x : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L') : ℂ :=
  have upInv : ZMod M := ((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ)
  F (unitTwo p hp_odd * x.1, 2 * x.2.1, 2 * x.2.2.1, x.2.2.2) +
  if x.1 = trigUnit p hp_odd then
    ((1 : ℂ) / (p : ℂ)) *
      ∑ u' : (ZMod p)ˣ, F (u', upInv * (2 * x.2.1 - 1), 2 * x.2.2.1 + (c : ZMod M), x.2.2.2 + 1)
  else 0

/-- Full `3D` zero-mean subspace on `(ZMod p)ˣ × (ZMod M)² × ZMod L'`. -/
def IsThreeDimZeroMeanFull (p M L' : ℕ) [Fact (Nat.Prime p)] [NeZero M] [NeZero L']
    (F : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L' → ℂ) : Prop :=
  ∀ u : (ZMod p)ˣ, ∑ n : ZMod M, ∑ z : ZMod M, ∑ d : ZMod L', F (u, n, z, d) = 0

/-- `3D` tower pullback from `(dM, dL)` to `(M, L')` (for any index type `U`). -/
def towerPullback3D {U : Type*} {dM M dL L' : ℕ} [NeZero dM] [NeZero M] [NeZero dL] [NeZero L']
    (hdM : dM ∣ M) (hdL : dL ∣ L')
    (f : U × ZMod dM × ZMod dM × ZMod dL → ℂ)
    (x : U × ZMod M × ZMod M × ZMod L') : ℂ :=
  f (x.1, ZMod.castHom hdM (ZMod dM) x.2.1, ZMod.castHom hdM (ZMod dM) x.2.2.1,
    ZMod.castHom hdL (ZMod dL) x.2.2.2)

/-- `3D` tower fiber-average projection over `(dM ∣ M, dL ∣ L')`-fibers (for any index type `U`). -/
noncomputable def towerFiberAvg3D {U : Type*} {dM M dL L' : ℕ}
    [NeZero dM] [NeZero M] [NeZero dL] [NeZero L']
    (hdM : dM ∣ M) (hdL : dL ∣ L')
    (F : U × ZMod M × ZMod M × ZMod L' → ℂ)
    (x : U × ZMod M × ZMod M × ZMod L') : ℂ :=
  (1 / ((((M / dM : ℕ) : ℂ) ^ 2) * ((L' / dL : ℕ) : ℂ))) *
    ∑ n' ∈ Finset.univ.filter (fun t : ZMod M => ZMod.castHom hdM (ZMod dM) t = ZMod.castHom hdM (ZMod dM) x.2.1),
      ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => ZMod.castHom hdM (ZMod dM) t = ZMod.castHom hdM (ZMod dM) x.2.2.1),
        ∑ d' ∈ Finset.univ.filter (fun t : ZMod L' => ZMod.castHom hdL (ZMod dL) t = ZMod.castHom hdL (ZMod dL) x.2.2.2),
          F (x.1, n', z', d')

/-- Untwisted `M × M` scalar quotient operator `(C_{p, M}(1) f)(n) = f(2n) + (1/p) f(p⁻¹ (2n - 1))`. -/
noncomputable def scalarOp (p M : ℕ) [NeZero M] (hcoppM : Nat.Coprime p M)
    (f : ZMod M → ℝ) (n : ZMod M) : ℝ :=
  f (2 * n) + ((1 : ℝ) / (p : ℝ)) * f ((((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * n - 1))

/-- Minimal `L`-cycle Perron submatrix `B_{p, L}` on `Fin L → ℂ`: cyclic shift plus `1/p` self-loop at `0`. -/
noncomputable def cycleSubmatrixOp (p L : ℕ) [NeZero L] (v : Fin L → ℂ) (j : Fin L) : ℂ :=
  v ⟨(j.val + 1) % L, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne L))⟩ +
    if j.val = 0 then ((1 : ℂ) / (p : ℂ)) * v j else 0

/-- Real-valued minimal `L`-cycle Perron submatrix `B_{p, L}` on `Fin L → ℝ`. -/
noncomputable def cycleSubmatrixOpReal (p L : ℕ) [NeZero L] (v : Fin L → ℝ) (j : Fin L) : ℝ :=
  v ⟨(j.val + 1) % L, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne L))⟩ +
    if j.val = 0 then ((1 : ℝ) / (p : ℝ)) * v j else 0

/-- Real characteristic polynomial `P_{p, L}(r) = r^L - (1/p) r^{L - 1} - 1` of `B_{p, L}`. -/
noncomputable def cycleCharPoly (p L : ℕ) (r : ℝ) : ℝ :=
  r ^ L - ((1 : ℝ) / (p : ℝ)) * r ^ (L - 1) - 1

/-- Restriction of `C_{p, M}(1)` to the `⟨2⟩`-orbit `O* = {2^j n* : 0 ≤ j < L}` of `n* = -(p - 2)⁻¹`. -/
noncomputable def orbitRestrictedScalarOp (p M : ℕ) [NeZero M]
    (hcop2M : Nat.Coprime 2 M) (hcoppM : Nat.Coprime p M) (hcoppm2M : Nat.Coprime (p - 2) M)
    (f : Fin (orderOf (ZMod.unitOfCoprime 2 hcop2M)) → ℝ)
    (j : Fin (orderOf (ZMod.unitOfCoprime 2 hcop2M))) : ℝ :=
  let u2 : (ZMod M)ˣ := ZMod.unitOfCoprime 2 hcop2M
  let up : (ZMod M)ˣ := ZMod.unitOfCoprime p hcoppM
  let upm2 : (ZMod M)ˣ := ZMod.unitOfCoprime (p - 2) hcoppm2M
  let nStar : ZMod M := -(((upm2⁻¹ : (ZMod M)ˣ) : ZMod M))
  let ext : ZMod M → ℝ := fun n =>
    if h : ∃ k : Fin (orderOf u2), (2 : ZMod M) ^ k.val * nStar = n then f (Classical.choose h) else 0
  ext (2 * ((2 : ZMod M) ^ j.val * nStar)) +
    ((1 : ℝ) / (p : ℝ)) * ext (((up⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * ((2 : ZMod M) ^ j.val * nStar) - 1))

/-! ### Private Helpers -/

private theorem unitTwo_order_ge_two_b17 {p : ℕ} [Fact (Nat.Prime p)] (hp_odd : p % 2 = 1) :
    2 ≤ orderOf (unitTwo p hp_odd) := by
  have hfin : IsOfFinOrder (unitTwo p hp_odd) := isOfFinOrder_of_finite _
  have hpos : 0 < orderOf (unitTwo p hp_odd) := orderOf_pos_iff.mpr hfin
  by_contra hlt
  have h1 : orderOf (unitTwo p hp_odd) = 1 := by omega
  have heq1 : unitTwo p hp_odd = 1 := orderOf_eq_one_iff.mp h1
  have hval : ((unitTwo p hp_odd : (ZMod p)ˣ) : ZMod p) = 1 := congrArg Units.val heq1
  have h2eq1 : (2 : ZMod p) = 1 := by simpa [unitTwo] using hval
  have h10 : (1 : ZMod p) = 0 := by
    have hsub : (2 : ZMod p) - 1 = 0 := sub_eq_zero.mpr h2eq1
    have h21 : (2 : ZMod p) - 1 = 1 := by ring
    exact h21.symm.trans hsub
  exact one_ne_zero h10

private theorem trigUnit_eq_pow_b17 {p : ℕ} [Fact (Nat.Prime p)] (hp_odd : p % 2 = 1) :
    trigUnit p hp_odd = (unitTwo p hp_odd) ^ (orderOf (unitTwo p hp_odd) - 1) := by
  have hge2 := unitTwo_order_ge_two_b17 hp_odd
  apply mul_left_cancel (a := unitTwo p hp_odd)
  rw [trigUnit, mul_inv_cancel, ← pow_succ',
    show orderOf (unitTwo p hp_odd) - 1 + 1 = orderOf (unitTwo p hp_odd) by omega,
    pow_orderOf_eq_one]

private theorem perronWeight_pow_b17 {p : ℕ} [Fact (Nat.Prime p)] (hp_odd : p % 2 = 1)
    {j : ℕ} (hj : j < orderOf (unitTwo p hp_odd)) :
    perronWeight p hp_odd ((unitTwo p hp_odd) ^ j) = (((p : ℝ) + 1) / (p : ℝ)) ^ j := by
  have hex : ∃ k < orderOf (unitTwo p hp_odd), (unitTwo p hp_odd) ^ k = (unitTwo p hp_odd) ^ j :=
    ⟨j, hj, rfl⟩
  unfold perronWeight
  simp only [hex, ↓reduceDIte]
  have hspec := Nat.find_spec hex
  have hle : Nat.find hex ≤ j := Nat.find_min' hex ⟨hj, rfl⟩
  have hEq : Nat.find hex = j := by
    by_contra hne
    have hlt : Nat.find hex < j := lt_of_le_of_ne hle hne
    have hpow : (unitTwo p hp_odd) ^ (j - Nat.find hex) = 1 := by
      apply mul_left_cancel (a := (unitTwo p hp_odd) ^ Nat.find hex)
      rw [← pow_add, show Nat.find hex + (j - Nat.find hex) = j by omega, mul_one, hspec.2]
    have hge := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hpow)
    omega
  rw [hEq]

private theorem orderOf_unitTwo_lt_p_b17 {p : ℕ} [Fact (Nat.Prime p)] (hp_odd : p % 2 = 1) :
    orderOf (unitTwo p hp_odd) < p := by
  have hp : Nat.Prime p := Fact.out
  have hdvd : orderOf (unitTwo p hp_odd) ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
  rw [hcard] at hdvd
  have hle : orderOf (unitTwo p hp_odd) ≤ p - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) hdvd
  have := hp.two_le; omega

private theorem perronSubgroup_mul_mem_b17 {p : ℕ} [Fact (Nat.Prime p)] (hp_odd : p % 2 = 1)
    (u : perronSubgroup p hp_odd) :
    ∃ j < p, (unitTwo p hp_odd) ^ j = unitTwo p hp_odd * u.1 := by
  set g := unitTwo p hp_odd
  set d := orderOf g
  have hd_pos : 0 < d := orderOf_pos_iff.mpr (isOfFinOrder_of_finite g)
  have hd_lt : d < p := orderOf_unitTwo_lt_p_b17 hp_odd
  rcases u.2 with ⟨k, _, hku⟩
  refine ⟨(k + 1) % d, lt_trans (Nat.mod_lt _ hd_pos) hd_lt, ?_⟩
  rw [← hku, ← pow_succ']
  have hdiv := (Nat.mod_add_div (k + 1) d).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, pow_orderOf_eq_one, one_pow, mul_one]

private theorem perronSubgroup_inv_mul_mem_b17 {p : ℕ} [Fact (Nat.Prime p)] (hp_odd : p % 2 = 1)
    (u : perronSubgroup p hp_odd) :
    ∃ j < p, (unitTwo p hp_odd) ^ j = (unitTwo p hp_odd)⁻¹ * u.1 := by
  set g := unitTwo p hp_odd
  set d := orderOf g
  have hd_ge2 : 2 ≤ d := unitTwo_order_ge_two_b17 hp_odd
  have hd_lt : d < p := orderOf_unitTwo_lt_p_b17 hp_odd
  rcases u.2 with ⟨k, _, hku⟩
  refine ⟨(k + (d - 1)) % d, lt_trans (Nat.mod_lt _ (by omega)) hd_lt, ?_⟩
  have hinv : g⁻¹ = g ^ (d - 1) := trigUnit_eq_pow_b17 hp_odd
  rw [← hku, hinv, ← pow_add, add_comm (d - 1) k]
  have hdiv := (Nat.mod_add_div (k + (d - 1)) d).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, pow_orderOf_eq_one, one_pow, mul_one]

private theorem perronSubgroup_trig_mem_b17 {p : ℕ} [Fact (Nat.Prime p)] (hp_odd : p % 2 = 1) :
    ∃ j < p, (unitTwo p hp_odd) ^ j = trigUnit p hp_odd := by
  have hd_ge2 : 2 ≤ orderOf (unitTwo p hp_odd) := unitTwo_order_ge_two_b17 hp_odd
  have hd_lt : orderOf (unitTwo p hp_odd) < p := orderOf_unitTwo_lt_p_b17 hp_odd
  exact ⟨orderOf (unitTwo p hp_odd) - 1, by omega, (trigUnit_eq_pow_b17 hp_odd).symm⟩

private theorem perronSubgroup_univ_nonempty_b17 {p : ℕ} [Fact (Nat.Prime p)] (hp_odd : p % 2 = 1) :
    (Finset.univ : Finset (perronSubgroup p hp_odd)).Nonempty :=
  ⟨⟨1, ⟨0, (Fact.out : Nat.Prime p).pos, pow_zero _⟩⟩, Finset.mem_univ _⟩

private theorem perronWeight_pos_b17 {p : ℕ} [Fact (Nat.Prime p)] (hp_odd : p % 2 = 1)
    (u : perronSubgroup p hp_odd) : 0 < perronWeight p hp_odd u.1 := by
  have hp : Nat.Prime p := Fact.out
  set g := unitTwo p hp_odd
  set d := orderOf g
  have hd_pos : 0 < d := orderOf_pos_iff.mpr (isOfFinOrder_of_finite g)
  rcases u.2 with ⟨k, _, hku⟩
  have hex : ∃ j < orderOf (unitTwo p hp_odd), (unitTwo p hp_odd) ^ j = u.1 := by
    refine ⟨k % d, Nat.mod_lt k hd_pos, ?_⟩
    rw [← hku]
    have hdiv := (Nat.mod_add_div k d).symm
    conv_rhs => rw [hdiv, pow_add, pow_mul, pow_orderOf_eq_one, one_pow, mul_one]
  unfold perronWeight
  simp only [hex, ↓reduceDIte]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  exact pow_pos (div_pos (by linarith) hp_pos) _

private theorem perronWeight_eig_b17 {p : ℕ} [Fact (Nat.Prime p)] (hp_odd : p % 2 = 1)
    (u : perronSubgroup p hp_odd) :
    perronWeight p hp_odd (unitTwo p hp_odd * u.1) +
      (if u.1 = trigUnit p hp_odd then
        ((1 : ℝ) / (p : ℝ)) * ∑ w : perronSubgroup p hp_odd, perronWeight p hp_odd w.1
      else 0) =
    (((p : ℝ) + 1) / (p : ℝ)) * perronWeight p hp_odd u.1 := by
  have hp : Nat.Prime p := Fact.out
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  set g := unitTwo p hp_odd
  set d := orderOf g
  have hge2 : 2 ≤ d := unitTwo_order_ge_two_b17 hp_odd
  have hd_lt : d < p := orderOf_unitTwo_lt_p_b17 hp_odd
  have hu_pow : ∃ j < d, g ^ j = u.1 := by
    have hpos := perronWeight_pos_b17 hp_odd u
    by_contra hno
    dsimp only [d, g] at hno
    unfold perronWeight at hpos; simp only [hno, ↓reduceDIte] at hpos; exact lt_irrefl 0 hpos
  rcases hu_pow with ⟨j, hj, hju⟩
  have hsum : ∑ w : perronSubgroup p hp_odd, perronWeight p hp_odd w.1 =
      (p : ℝ) * ((((p : ℝ) + 1) / (p : ℝ)) ^ d - 1) := by
    let φ : Fin d → perronSubgroup p hp_odd :=
      fun i => ⟨g ^ i.val, ⟨i.val, lt_trans i.isLt hd_lt, rfl⟩⟩
    have hbij : Function.Bijective φ := by
      constructor
      · intro a b hab
        have hval : g ^ a.val = g ^ b.val := congrArg Subtype.val hab
        ext
        rcases le_total a.val b.val with hle | hle
        · by_contra hne
          have hpow : g ^ (b.val - a.val) = 1 := by
            apply mul_left_cancel (a := g ^ a.val)
            rw [← pow_add, show a.val + (b.val - a.val) = b.val by omega, mul_one, hval]
          have hge := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hpow)
          omega
        · by_contra hne
          have hpow : g ^ (a.val - b.val) = 1 := by
            apply mul_left_cancel (a := g ^ b.val)
            rw [← pow_add, show b.val + (a.val - b.val) = a.val by omega, mul_one, hval.symm]
          have hge := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hpow)
          omega
      · intro w
        have hpos := perronWeight_pos_b17 hp_odd w
        have hex : ∃ k < d, g ^ k = w.1 := by
          by_contra hno
          dsimp only [d, g] at hno
          unfold perronWeight at hpos; simp only [hno, ↓reduceDIte] at hpos; exact lt_irrefl 0 hpos
        rcases hex with ⟨k, hk, hkw⟩
        exact ⟨⟨k, hk⟩, Subtype.ext hkw⟩
    rw [← Fintype.sum_equiv (Equiv.ofBijective φ hbij) (fun i => perronWeight p hp_odd (φ i).1)
      (fun w => perronWeight p hp_odd w.1) (fun _ => rfl)]
    have hterm : ∀ i : Fin d, perronWeight p hp_odd (φ i).1 = (((p : ℝ) + 1) / (p : ℝ)) ^ i.val :=
      fun i => perronWeight_pow_b17 hp_odd i.isLt
    simp_rw [hterm, Fin.sum_univ_eq_sum_range]
    have hgeom : ∀ k : ℕ, ∑ i ∈ Finset.range k, (((p : ℝ) + 1) / (p : ℝ)) ^ i =
        (p : ℝ) * ((((p : ℝ) + 1) / (p : ℝ)) ^ k - 1) := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; field_simp [hpR]; ring
    exact hgeom d
  rw [← hju]
  by_cases hlast : j = d - 1
  · subst hlast
    have htrig : g ^ (d - 1) = trigUnit p hp_odd := (trigUnit_eq_pow_b17 hp_odd).symm
    have hite : (if g ^ (d - 1) = trigUnit p hp_odd then
        ((1 : ℝ) / (p : ℝ)) * ∑ w : perronSubgroup p hp_odd, perronWeight p hp_odd w.1 else 0) =
        ((1 : ℝ) / (p : ℝ)) * ∑ w : perronSubgroup p hp_odd, perronWeight p hp_odd w.1 := by
      rw [htrig]; simp
    rw [hite]
    have h2u : unitTwo p hp_odd * g ^ (d - 1) = g ^ 0 := by
      change g * g ^ (d - 1) = g ^ 0
      rw [← pow_succ', show d - 1 + 1 = d by omega, pow_orderOf_eq_one, pow_zero]
    rw [h2u, perronWeight_pow_b17 hp_odd (by omega : 0 < d), pow_zero, hsum,
      perronWeight_pow_b17 hp_odd hj]
    have hpowd : (((p : ℝ) + 1) / (p : ℝ)) ^ d = (((p : ℝ) + 1) / (p : ℝ)) * (((p : ℝ) + 1) / (p : ℝ)) ^ (d - 1) := by
      rw [← pow_succ', show d - 1 + 1 = d by omega]
    rw [hpowd]
    field_simp [hpR]; ring
  · have hj1 : j + 1 < d := by omega
    have hntrig : g ^ j ≠ trigUnit p hp_odd := by
      rw [trigUnit_eq_pow_b17 hp_odd]
      intro heq
      have hpow : g ^ (d - 1 - j) = 1 := by
        apply mul_left_cancel (a := g ^ j)
        rw [← pow_add, show j + (d - 1 - j) = d - 1 by omega, mul_one, heq]
      have hge := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hpow)
      omega
    simp only [hntrig, ↓reduceIte, add_zero]
    rw [← pow_succ', perronWeight_pow_b17 hp_odd hj1, perronWeight_pow_b17 hp_odd hj, pow_succ']

private theorem stationaryUnitProb_pos_b17 {p : ℕ} [Fact (Nat.Prime p)] (hp_odd : p % 2 = 1)
    (u : perronSubgroup p hp_odd) : 0 < stationaryUnitProb p hp_odd u := by
  unfold stationaryUnitProb
  have hden : 0 < ∑ w : perronSubgroup p hp_odd, perronWeight p hp_odd w.1 :=
    Finset.sum_pos (fun w _ => perronWeight_pos_b17 hp_odd w) (perronSubgroup_univ_nonempty_b17 hp_odd)
  exact div_pos (perronWeight_pos_b17 hp_odd u) hden

private theorem stationaryUnitProb_sum_b17 {p : ℕ} [Fact (Nat.Prime p)] (hp_odd : p % 2 = 1) :
    ∑ u : perronSubgroup p hp_odd, stationaryUnitProb p hp_odd u = 1 := by
  unfold stationaryUnitProb
  have hden : 0 < ∑ w : perronSubgroup p hp_odd, perronWeight p hp_odd w.1 :=
    Finset.sum_pos (fun w _ => perronWeight_pos_b17 hp_odd w) (perronSubgroup_univ_nonempty_b17 hp_odd)
  rw [← Finset.sum_div, div_self (ne_of_gt hden)]

private theorem charMod_add_b17 {K : ℕ} [NeZero K] (a b : ZMod K) :
    charMod K (a + b) = charMod K a * charMod K b := by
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

private theorem charMod_zero_b17 (K : ℕ) [NeZero K] : charMod K 0 = 1 := by
  unfold charMod; simp

private theorem charMod_norm_b17 {K : ℕ} [NeZero K] (a : ZMod K) : ‖charMod K a‖ = 1 := by
  unfold charMod
  have harg : 2 * Real.pi * Complex.I * (a.val : ℂ) / (K : ℂ) =
      (((2 * Real.pi * (a.val : ℝ) / (K : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private theorem charMod_ne_one_of_ne_zero_b17 {K : ℕ} [NeZero K] {t : ZMod K} (ht : t ≠ 0) :
    charMod K t ≠ 1 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  have htpos : 0 < t.val := Nat.pos_of_ne_zero fun h0 => ht (by rw [← ZMod.natCast_zmod_val t, h0]; simp)
  have htlt : t.val < K := t.val_lt
  unfold charMod
  intro h1
  have harg : 2 * Real.pi * Complex.I * (t.val : ℂ) / (K : ℂ) =
      (((2 * Real.pi * (t.val : ℝ) / (K : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [harg, Complex.exp_eq_one_iff] at h1
  rcases h1 with ⟨n, hn⟩
  have hmul : (((2 * Real.pi * (t.val : ℝ) / (K : ℝ) : ℝ) : ℂ)) = (n : ℂ) * (2 * Real.pi : ℂ) := by
    apply mul_right_cancel₀ Complex.I_ne_zero
    calc (((2 * Real.pi * (t.val : ℝ) / (K : ℝ) : ℝ) : ℂ) * Complex.I)
        = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
      _ = ((n : ℂ) * (2 * Real.pi : ℂ)) * Complex.I := by ring
  have hR : 2 * Real.pi * (t.val : ℝ) / (K : ℝ) = (n : ℝ) * (2 * Real.pi) := by
    simpa using congrArg Complex.re hmul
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

private theorem charMod_sum_eq_b17 {K : ℕ} [NeZero K] (t : ZMod K) :
    (∑ η : ZMod K, charMod K (η * t)) = if t = 0 then (K : ℂ) else 0 := by
  by_cases ht : t = 0
  · subst ht
    simp only [mul_zero, charMod_zero_b17, Finset.sum_const, Finset.card_univ, ZMod.card K,
      nsmul_eq_mul, mul_one, ↓reduceIte]
  · simp only [ht, ↓reduceIte]
    have hne : charMod K t - 1 ≠ 0 := sub_ne_zero.mpr (charMod_ne_one_of_ne_zero_b17 ht)
    apply mul_left_cancel₀ hne
    rw [mul_zero, sub_mul, one_mul, Finset.mul_sum]
    have hshift : (∑ η : ZMod K, charMod K t * charMod K (η * t)) = ∑ η : ZMod K, charMod K (η * t) := by
      have h1 : ∀ η : ZMod K, charMod K t * charMod K (η * t) = charMod K ((η + 1) * t) := fun η => by
        rw [← charMod_add_b17]; congr 1; ring
      simp_rw [h1]
      exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod K)) _ _ (fun _ => rfl)
    rw [hshift, sub_self]

private theorem charMod_intCast_b17 {K : ℕ} [NeZero K] (a : ℤ) :
    charMod K (a : ZMod K) = Complex.exp ((((2 * Real.pi * (a : ℝ) / (K : ℝ) : ℝ) : ℂ) * Complex.I)) := by
  have hKC : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hEqZ : ((a : ZMod K).val : ZMod K) = (a : ZMod K) := ZMod.natCast_zmod_val _
  have hsub0 : (((((a : ZMod K).val : ℤ) - a) : ℤ) : ZMod K) = 0 := by
    push_cast; rw [hEqZ, sub_self]
  have hdvd : (K : ℤ) ∣ (((a : ZMod K).val : ℤ) - a) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ K).mp hsub0
  rcases hdvd with ⟨q, hq⟩
  have hdiff : 2 * Real.pi * Complex.I * ((a : ZMod K).val : ℂ) / (K : ℂ) =
      (((2 * Real.pi * (a : ℝ) / (K : ℝ) : ℝ) : ℂ) * Complex.I) + (q : ℂ) * (2 * Real.pi * Complex.I) := by
    have hqC : (((a : ZMod K).val : ℕ) : ℂ) = (a : ℂ) + (K : ℂ) * (q : ℂ) := by
      have h1 : (((a : ZMod K).val : ℤ) : ℂ) = (a : ℂ) + (K : ℂ) * (q : ℂ) := by
        exact_mod_cast (by linarith : ((a : ZMod K).val : ℤ) = a + (K : ℤ) * q)
      simpa using h1
    rw [hqC]; push_cast; field_simp [hKC]
  unfold charMod
  rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem norm_exp_mul_I_sub_one_le_b17 (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hsplit : Complex.exp ((θ : ℂ) * Complex.I) - 1 =
      ((Real.cos θ - 1 : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
  have hre : (Complex.exp ((θ : ℂ) * Complex.I) - 1).re = Real.cos θ - 1 := by
    rw [hsplit, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im]; ring
  have him : (Complex.exp ((θ : ℂ) * Complex.I) - 1).im = Real.sin θ := by
    rw [hsplit, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re]; ring
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (θ / 2)
    have h2 := Real.cos_sq_add_sin_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h1
    linarith
  have hsq : (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    have hcs := Real.cos_sq_add_sin_sq θ
    nlinarith [hcos, hcs]
  rw [Complex.norm_def, Complex.normSq_apply, ← sq, ← sq, hre, him, hsq, Real.sqrt_sq_eq_abs,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs (x := θ / 2)
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hsin
  linarith

/-- Universal weighted `L²` triangle inequality for any finite nonnegative weight `π`. -/
private theorem weighted_l2_add_le_b17 {ι : Type*} [Fintype ι] (π : ι → ℝ) (hπ : ∀ i, 0 ≤ π i)
    (f g : ι → ℂ) :
    Real.sqrt (∑ i, π i * ‖f i + g i‖ ^ 2) ≤
      Real.sqrt (∑ i, π i * ‖f i‖ ^ 2) + Real.sqrt (∑ i, π i * ‖g i‖ ^ 2) := by
  have hnnF : 0 ≤ ∑ i, π i * ‖f i‖ ^ 2 := Finset.sum_nonneg fun i _ => mul_nonneg (hπ i) (sq_nonneg _)
  have hnnG : 0 ≤ ∑ i, π i * ‖g i‖ ^ 2 := Finset.sum_nonneg fun i _ => mul_nonneg (hπ i) (sq_nonneg _)
  have hcs : (∑ i, π i * (‖f i‖ * ‖g i‖)) ^ 2 ≤ (∑ i, π i * ‖f i‖ ^ 2) * (∑ i, π i * ‖g i‖ ^ 2) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun i => Real.sqrt (π i) * ‖f i‖) (fun i => Real.sqrt (π i) * ‖g i‖)
    have hL : (∑ i, (Real.sqrt (π i) * ‖f i‖) * (Real.sqrt (π i) * ‖g i‖)) =
        ∑ i, π i * (‖f i‖ * ‖g i‖) := Finset.sum_congr rfl fun i _ => by
      calc (Real.sqrt (π i) * ‖f i‖) * (Real.sqrt (π i) * ‖g i‖)
          = (Real.sqrt (π i) * Real.sqrt (π i)) * (‖f i‖ * ‖g i‖) := by ring
        _ = π i * (‖f i‖ * ‖g i‖) := by rw [Real.mul_self_sqrt (hπ i)]
    have hR1 : (∑ i, (Real.sqrt (π i) * ‖f i‖) ^ 2) = ∑ i, π i * ‖f i‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (hπ i)]
    have hR2 : (∑ i, (Real.sqrt (π i) * ‖g i‖) ^ 2) = ∑ i, π i * ‖g i‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (hπ i)]
    rwa [hL, hR1, hR2] at h1
  have hcross : ∑ i, π i * (‖f i‖ * ‖g i‖) ≤
      Real.sqrt (∑ i, π i * ‖f i‖ ^ 2) * Real.sqrt (∑ i, π i * ‖g i‖ ^ 2) := by
    rw [← Real.sqrt_mul hnnF]
    exact Real.le_sqrt_of_sq_le hcs
  have hsum_le : ∑ i, π i * ‖f i + g i‖ ^ 2 ≤
      (Real.sqrt (∑ i, π i * ‖f i‖ ^ 2) + Real.sqrt (∑ i, π i * ‖g i‖ ^ 2)) ^ 2 := by
    have hpt : ∀ i, π i * ‖f i + g i‖ ^ 2 ≤
        π i * ‖f i‖ ^ 2 + 2 * (π i * (‖f i‖ * ‖g i‖)) + π i * ‖g i‖ ^ 2 := fun i => by
      have htri : ‖f i + g i‖ ≤ ‖f i‖ + ‖g i‖ := norm_add_le _ _
      have hsq : ‖f i + g i‖ ^ 2 ≤ (‖f i‖ + ‖g i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hmul := mul_le_mul_of_nonneg_left hsq (hπ i)
      linarith
    have hsum1 := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (fun i _ => hpt i)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum1
    have hsqR : (Real.sqrt (∑ i, π i * ‖f i‖ ^ 2) + Real.sqrt (∑ i, π i * ‖g i‖ ^ 2)) ^ 2 =
        (∑ i, π i * ‖f i‖ ^ 2) + 2 * (Real.sqrt (∑ i, π i * ‖f i‖ ^ 2) * Real.sqrt (∑ i, π i * ‖g i‖ ^ 2)) +
          (∑ i, π i * ‖g i‖ ^ 2) := by
      ring_nf; rw [Real.sq_sqrt hnnF, Real.sq_sqrt hnnG]
    linarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsum_le⟩

/-- Universal weighted `L²` reverse triangle inequality. -/
private theorem weighted_l2_sub_ge_b17 {ι : Type*} [Fintype ι] (π : ι → ℝ) (hπ : ∀ i, 0 ≤ π i)
    (f g : ι → ℂ) :
    Real.sqrt (∑ i, π i * ‖g i‖ ^ 2) - Real.sqrt (∑ i, π i * ‖f i - g i‖ ^ 2) ≤
      Real.sqrt (∑ i, π i * ‖f i‖ ^ 2) := by
  have h1 := weighted_l2_add_le_b17 π hπ f (fun i => g i - f i)
  have hsum : (fun i => f i + (g i - f i)) = g := funext fun i => by ring
  have hneg : ∑ i, π i * ‖g i - f i‖ ^ 2 = ∑ i, π i * ‖f i - g i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [norm_sub_rev]
  simp only [show ∀ i, f i + (g i - f i) = g i from fun i => by ring] at h1
  rw [hneg] at h1
  linarith

/-- Universal `L²(π)` contraction of ANY finite Markov kernel `Q` with stationary measure `π`! -/
private theorem markov_l2_sq_contraction_b17 {ι : Type*} [Fintype ι]
    (Q : ι → ι → ℝ) (π : ι → ℝ)
    (hQ_nn : ∀ x y, 0 ≤ Q x y)
    (hQ_row : ∀ x, ∑ y, Q x y = 1)
    (hπ_nn : ∀ x, 0 ≤ π x)
    (hQ_stat : ∀ y, ∑ x, π x * Q x y = π y)
    (f : ι → ℂ) :
    ∑ x, π x * ‖∑ y, (Q x y : ℂ) * f y‖ ^ 2 ≤ ∑ y, π y * ‖f y‖ ^ 2 := by
  have hpt : ∀ x, ‖∑ y, (Q x y : ℂ) * f y‖ ^ 2 ≤ ∑ y, Q x y * ‖f y‖ ^ 2 := by
    intro x
    have htri : ‖∑ y, (Q x y : ℂ) * f y‖ ≤ ∑ y, Q x y * ‖f y‖ := by
      calc ‖∑ y, (Q x y : ℂ) * f y‖ ≤ ∑ y, ‖(Q x y : ℂ) * f y‖ := norm_sum_le _ _
        _ = ∑ y, Q x y * ‖f y‖ := Finset.sum_congr rfl fun y _ => by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hQ_nn x y)]
    have hsq1 : ‖∑ y, (Q x y : ℂ) * f y‖ ^ 2 ≤ (∑ y, Q x y * ‖f y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun y => Real.sqrt (Q x y)) (fun y => Real.sqrt (Q x y) * ‖f y‖)
    have hL : (∑ y, Real.sqrt (Q x y) * (Real.sqrt (Q x y) * ‖f y‖)) = ∑ y, Q x y * ‖f y‖ :=
      Finset.sum_congr rfl fun y _ => by rw [← mul_assoc, Real.mul_self_sqrt (hQ_nn x y)]
    have hR1 : (∑ y, Real.sqrt (Q x y) ^ 2) = 1 := by
      simp_rw [Real.sq_sqrt (hQ_nn x _)]; exact hQ_row x
    have hR2 : (∑ y, (Real.sqrt (Q x y) * ‖f y‖) ^ 2) = ∑ y, Q x y * ‖f y‖ ^ 2 :=
      Finset.sum_congr rfl fun y _ => by rw [mul_pow, Real.sq_sqrt (hQ_nn x y)]
    rw [hL, hR1, hR2, one_mul] at hcs
    exact le_trans hsq1 hcs
  calc ∑ x, π x * ‖∑ y, (Q x y : ℂ) * f y‖ ^ 2
      ≤ ∑ x, π x * ∑ y, Q x y * ‖f y‖ ^ 2 :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (hπ_nn x)
    _ = ∑ y, (∑ x, π x * Q x y) * ‖f y‖ ^ 2 := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro y _; simp_rw [← mul_assoc, ← Finset.sum_mul]
    _ = ∑ y, π y * ‖f y‖ ^ 2 := Finset.sum_congr rfl fun y _ => by rw [hQ_stat y]

/-- Universal `k`-step telescoping for any linear `L²(π)`-contractive Markov operator. -/
private theorem markov_l2_kstep_telescope_b17 {ι : Type*} [Fintype ι]
    (Q : ι → ι → ℝ) (π : ι → ℝ)
    (hQ_nn : ∀ x y, 0 ≤ Q x y) (hQ_row : ∀ x, ∑ y, Q x y = 1)
    (hπ_nn : ∀ x, 0 ≤ π x) (hQ_stat : ∀ y, ∑ x, π x * Q x y = π y)
    (k : ℕ) (f : ι → ℂ) :
    let Qop : (ι → ℂ) → (ι → ℂ) := fun g x => ∑ y, (Q x y : ℂ) * g y
    Real.sqrt (∑ x, π x * ‖(Qop^[k] f) x - f x‖ ^ 2) ≤
      (k : ℝ) * Real.sqrt (∑ x, π x * ‖Qop f x - f x‖ ^ 2) := by
  dsimp only
  let Qop : (ι → ℂ) → (ι → ℂ) := fun g x => ∑ y, (Q x y : ℂ) * g y
  have hlin_sub : ∀ g1 g2 x, Qop (fun y => g1 y - g2 y) x = Qop g1 x - Qop g2 x := fun g1 g2 x => by
    dsimp only [Qop]; simp_rw [mul_sub, Finset.sum_sub_distrib]
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : ∀ x, (Qop^[k + 1] f) x - f x =
        Qop (fun y => (Qop^[k] f) y - f y) x + (Qop f x - f x) := fun x => by
      rw [Function.iterate_succ_apply', hlin_sub]; ring
    have h1 := weighted_l2_add_le_b17 π hπ_nn (fun x => Qop (fun y => (Qop^[k] f) y - f y) x)
      (fun x => Qop f x - f x)
    simp_rw [← hsplit] at h1
    have hcon : Real.sqrt (∑ x, π x * ‖Qop (fun y => (Qop^[k] f) y - f y) x‖ ^ 2) ≤
        Real.sqrt (∑ x, π x * ‖(Qop^[k] f) x - f x‖ ^ 2) :=
      Real.sqrt_le_sqrt (markov_l2_sq_contraction_b17 Q π hQ_nn hQ_row hπ_nn hQ_stat _)
    push_cast
    linarith

private theorem markovKernel1D_props_b17 {p M : ℕ} [Fact (Nat.Prime p)] [NeZero M]
    (hp_odd : p % 2 = 1) (hcopM : Nat.Coprime M (2 * p)) :
    let hcoppM : Nat.Coprime p M := (hcopM.coprime_dvd_right (dvd_mul_left p 2)).symm
    (∀ x y, 0 ≤ markovKernel1D p M hp_odd hcoppM x y) ∧
    (∀ x, ∑ y, markovKernel1D p M hp_odd hcoppM x y = 1) ∧
    (∀ y, ∑ x, stationaryProb1D p M hp_odd x * markovKernel1D p M hp_odd hcoppM x y =
      stationaryProb1D p M hp_odd y) := by
  dsimp only
  have hp : Nat.Prime p := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by linarith
  have hcop2M : Nat.Coprime 2 M := (hcopM.coprime_dvd_right (dvd_mul_right 2 p)).symm
  have hcoppM : Nat.Coprime p M := (hcopM.coprime_dvd_right (dvd_mul_left p 2)).symm
  let u2M : (ZMod M)ˣ := ZMod.unitOfCoprime 2 hcop2M
  let upM : (ZMod M)ˣ := ZMod.unitOfCoprime p hcoppM
  have hu2_val : (u2M : ZMod M) = 2 := by simp [u2M]
  have hup_val : (upM : ZMod M) = (p : ZMod M) := by simp [upM]
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    unfold markovKernel1D
    apply add_nonneg
    · split_ifs
      · exact mul_nonneg (by positivity) (div_nonneg (perronWeight_pos_b17 hp_odd y.1).le (perronWeight_pos_b17 hp_odd x.1).le)
      · exact le_refl 0
    · split_ifs
      · exact mul_nonneg (by positivity) (div_nonneg (perronWeight_pos_b17 hp_odd y.1).le (perronWeight_pos_b17 hp_odd x.1).le)
      · exact le_refl 0
  · intro x
    unfold markovKernel1D
    rw [Finset.sum_add_distrib]
    let yD : perronSubgroup p hp_odd × ZMod M :=
      (⟨unitTwo p hp_odd * x.1.1, perronSubgroup_mul_mem_b17 hp_odd x.1⟩, 2 * x.2)
    have hD : (∑ y : perronSubgroup p hp_odd × ZMod M,
        if y.1.1 = unitTwo p hp_odd * x.1.1 ∧ y.2 = 2 * x.2 then
          ((p : ℝ) / ((p : ℝ) + 1)) * (perronWeight p hp_odd y.1.1 / perronWeight p hp_odd x.1.1)
        else 0) =
        ((p : ℝ) / ((p : ℝ) + 1)) * (perronWeight p hp_odd (unitTwo p hp_odd * x.1.1) / perronWeight p hp_odd x.1.1) := by
      rw [Finset.sum_eq_single yD]
      · simp [yD]
      · intro y _ hy
        have hne : ¬ (y.1.1 = unitTwo p hp_odd * x.1.1 ∧ y.2 = 2 * x.2) := by
          rintro ⟨h1, h2⟩; apply hy; exact Prod.ext (Subtype.ext h1) h2
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR : (∑ y : perronSubgroup p hp_odd × ZMod M,
        if x.1.1 = trigUnit p hp_odd ∧ y.2 = ((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * x.2 - 1) then
          ((1 : ℝ) / ((p : ℝ) + 1)) * (perronWeight p hp_odd y.1.1 / perronWeight p hp_odd x.1.1)
        else 0) =
        if x.1.1 = trigUnit p hp_odd then
          ((1 : ℝ) / ((p : ℝ) + 1)) *
            ((∑ w : perronSubgroup p hp_odd, perronWeight p hp_odd w.1) / perronWeight p hp_odd x.1.1)
        else 0 := by
      by_cases hx : x.1.1 = trigUnit p hp_odd
      · simp only [hx, true_and, ↓reduceIte]
        rw [Fintype.sum_prod_type]
        have hinner : ∀ w : perronSubgroup p hp_odd,
            (∑ n : ZMod M, if n = ((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * x.2 - 1) then
              ((1 : ℝ) / ((p : ℝ) + 1)) * (perronWeight p hp_odd w.1 / perronWeight p hp_odd (trigUnit p hp_odd))
            else 0) =
            ((1 : ℝ) / ((p : ℝ) + 1)) * (perronWeight p hp_odd w.1 / perronWeight p hp_odd (trigUnit p hp_odd)) := by
          intro w; simp
        simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_div]
      · simp only [hx, false_and, ↓reduceIte, Finset.sum_const_zero]
    rw [hD, hR]
    have heig := perronWeight_eig_b17 hp_odd x.1
    have hvx : perronWeight p hp_odd x.1.1 ≠ 0 := ne_of_gt (perronWeight_pos_b17 hp_odd x.1)
    by_cases hx : x.1.1 = trigUnit p hp_odd
    · simp only [hx, ↓reduceIte] at heig hvx ⊢
      field_simp [ne_of_gt hp_pos, ne_of_gt hp1_pos, hvx] at heig ⊢
      linarith
    · simp only [hx, ↓reduceIte, add_zero] at heig ⊢
      field_simp [ne_of_gt hp_pos, ne_of_gt hp1_pos, hvx] at heig ⊢
      linarith
  · intro y
    unfold stationaryProb1D stationaryUnitProb markovKernel1D
    set Z : ℝ := ∑ w : perronSubgroup p hp_odd, perronWeight p hp_odd w.1
    have hZ_pos : 0 < Z := Finset.sum_pos (fun w _ => perronWeight_pos_b17 hp_odd w) (perronSubgroup_univ_nonempty_b17 hp_odd)
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    simp_rw [mul_add, Finset.sum_add_distrib]
    let preD : perronSubgroup p hp_odd × ZMod M :=
      (⟨(unitTwo p hp_odd)⁻¹ * y.1.1, perronSubgroup_inv_mul_mem_b17 hp_odd y.1⟩,
        ((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * y.2)
    have hD_term : (∑ x : perronSubgroup p hp_odd × ZMod M,
        (perronWeight p hp_odd x.1.1 / Z / (M : ℝ)) *
          if y.1.1 = unitTwo p hp_odd * x.1.1 ∧ y.2 = 2 * x.2 then
            ((p : ℝ) / ((p : ℝ) + 1)) * (perronWeight p hp_odd y.1.1 / perronWeight p hp_odd x.1.1)
          else 0) =
        ((p : ℝ) / ((p : ℝ) + 1)) * (perronWeight p hp_odd y.1.1 / Z / (M : ℝ)) := by
      have hcond : y.1.1 = unitTwo p hp_odd * preD.1.1 ∧ y.2 = 2 * preD.2 := by
        refine ⟨by change y.1.1 = unitTwo p hp_odd * ((unitTwo p hp_odd)⁻¹ * y.1.1); simp, ?_⟩
        change y.2 = 2 * (((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * y.2)
        rw [← hu2_val, ← mul_assoc, Units.mul_inv, one_mul]
      rw [Finset.sum_eq_single preD]
      · simp only [hcond, and_self, ↓reduceIte]
        have hv : perronWeight p hp_odd preD.1.1 ≠ 0 := ne_of_gt (perronWeight_pos_b17 hp_odd preD.1)
        field_simp [hv, ne_of_gt hZ_pos, hM_ne, ne_of_gt hp1_pos]
      · intro x _ hx
        have hne : ¬ (y.1.1 = unitTwo p hp_odd * x.1.1 ∧ y.2 = 2 * x.2) := by
          rintro ⟨h1, h2⟩; apply hx
          refine Prod.ext (Subtype.ext ?_) ?_
          · change x.1.1 = (unitTwo p hp_odd)⁻¹ * y.1.1; rw [h1, inv_mul_cancel_left]
          · change x.2 = ((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * y.2
            rw [h2, ← hu2_val, ← mul_assoc, Units.inv_mul, one_mul]
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    let preR : perronSubgroup p hp_odd × ZMod M :=
      (⟨trigUnit p hp_odd, perronSubgroup_trig_mem_b17 hp_odd⟩, ((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * ((p : ZMod M) * y.2 + 1))
    have hR_term : (∑ x : perronSubgroup p hp_odd × ZMod M,
        (perronWeight p hp_odd x.1.1 / Z / (M : ℝ)) *
          if x.1.1 = trigUnit p hp_odd ∧ y.2 = ((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * x.2 - 1) then
            ((1 : ℝ) / ((p : ℝ) + 1)) * (perronWeight p hp_odd y.1.1 / perronWeight p hp_odd x.1.1)
          else 0) =
        ((1 : ℝ) / ((p : ℝ) + 1)) * (perronWeight p hp_odd y.1.1 / Z / (M : ℝ)) := by
      have hcond : preR.1.1 = trigUnit p hp_odd ∧ y.2 = ((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * preR.2 - 1) := by
        refine ⟨rfl, ?_⟩
        change y.2 = ((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * (((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * ((p : ZMod M) * y.2 + 1)) - 1)
        rw [← hu2_val, ← hup_val]
        calc y.2 = 1 * y.2 := (one_mul _).symm
          _ = (((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * (upM : ZMod M)) * y.2 := by rw [Units.inv_mul]
          _ = ((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * (1 * ((upM : ZMod M) * y.2 + 1) - 1) := by ring
          _ = ((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * (((u2M : ZMod M) * ((u2M⁻¹ : (ZMod M)ˣ) : ZMod M)) * ((upM : ZMod M) * y.2 + 1) - 1) := by rw [Units.mul_inv]
          _ = ((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * ((u2M : ZMod M) * (((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * ((upM : ZMod M) * y.2 + 1)) - 1) := by ring
      rw [Finset.sum_eq_single preR]
      · simp only [hcond, and_self, ↓reduceIte]
        have hv : perronWeight p hp_odd (trigUnit p hp_odd) ≠ 0 :=
          ne_of_gt (perronWeight_pos_b17 hp_odd ⟨trigUnit p hp_odd, perronSubgroup_trig_mem_b17 hp_odd⟩)
        field_simp [hv, ne_of_gt hZ_pos, hM_ne, ne_of_gt hp1_pos]
      · intro x _ hx
        have hne : ¬ (x.1.1 = trigUnit p hp_odd ∧ y.2 = ((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * x.2 - 1)) := by
          rintro ⟨h1, h2⟩; apply hx
          refine Prod.ext (Subtype.ext h1) ?_
          change x.2 = ((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * ((p : ZMod M) * y.2 + 1)
          rw [h2, ← hu2_val, ← hup_val]
          calc x.2 = (((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * (u2M : ZMod M)) * x.2 := by rw [Units.inv_mul, one_mul]
            _ = ((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * (1 * ((u2M : ZMod M) * x.2 - 1) + 1) := by ring
            _ = ((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * (((upM : ZMod M) * ((upM⁻¹ : (ZMod M)ˣ) : ZMod M)) * ((u2M : ZMod M) * x.2 - 1) + 1) := by rw [Units.mul_inv]
            _ = ((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * ((upM : ZMod M) * (((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * ((u2M : ZMod M) * x.2 - 1)) + 1) := by ring
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hD_term, hR_term, ← add_mul]
    field_simp [ne_of_gt hp1_pos, ne_of_gt hZ_pos, hM_ne]

private theorem markovKernel3D_props_b17 {p M L' : ℕ} {c : ℤ} [Fact (Nat.Prime p)] [NeZero M] [NeZero L']
    (hp_odd : p % 2 = 1) (hcopM : Nat.Coprime M (2 * p)) :
    let hcoppM : Nat.Coprime p M := (hcopM.coprime_dvd_right (dvd_mul_left p 2)).symm
    (∀ x y, 0 ≤ markovKernel3D p M L' c hp_odd hcoppM x y) ∧
    (∀ x, ∑ y, markovKernel3D p M L' c hp_odd hcoppM x y = 1) ∧
    (∀ y, ∑ x, stationaryProb3D p M L' hp_odd x * markovKernel3D p M L' c hp_odd hcoppM x y =
      stationaryProb3D p M L' hp_odd y) := by
  dsimp only
  have hp : Nat.Prime p := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by linarith
  have hcop2M : Nat.Coprime 2 M := (hcopM.coprime_dvd_right (dvd_mul_right 2 p)).symm
  have hcoppM : Nat.Coprime p M := (hcopM.coprime_dvd_right (dvd_mul_left p 2)).symm
  let u2M : (ZMod M)ˣ := ZMod.unitOfCoprime 2 hcop2M
  let upM : (ZMod M)ˣ := ZMod.unitOfCoprime p hcoppM
  have hu2_val : (u2M : ZMod M) = 2 := by simp [u2M]
  have hup_val : (upM : ZMod M) = (p : ZMod M) := by simp [upM]
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    unfold markovKernel3D
    apply add_nonneg
    · split_ifs
      · exact mul_nonneg (by positivity) (div_nonneg (perronWeight_pos_b17 hp_odd y.1).le (perronWeight_pos_b17 hp_odd x.1).le)
      · exact le_refl 0
    · split_ifs
      · exact mul_nonneg (by positivity) (div_nonneg (perronWeight_pos_b17 hp_odd y.1).le (perronWeight_pos_b17 hp_odd x.1).le)
      · exact le_refl 0
  · intro x
    unfold markovKernel3D
    rw [Finset.sum_add_distrib]
    let yD : perronSubgroup p hp_odd × ZMod M × ZMod M × ZMod L' :=
      (⟨unitTwo p hp_odd * x.1.1, perronSubgroup_mul_mem_b17 hp_odd x.1⟩, (2 * x.2.1, 2 * x.2.2.1, x.2.2.2))
    have hD : (∑ y : perronSubgroup p hp_odd × ZMod M × ZMod M × ZMod L',
        if y.1.1 = unitTwo p hp_odd * x.1.1 ∧ y.2 = (2 * x.2.1, 2 * x.2.2.1, x.2.2.2) then
          ((p : ℝ) / ((p : ℝ) + 1)) * (perronWeight p hp_odd y.1.1 / perronWeight p hp_odd x.1.1)
        else 0) =
        ((p : ℝ) / ((p : ℝ) + 1)) * (perronWeight p hp_odd (unitTwo p hp_odd * x.1.1) / perronWeight p hp_odd x.1.1) := by
      rw [Finset.sum_eq_single yD]
      · simp [yD]
      · intro y _ hy
        have hne : ¬ (y.1.1 = unitTwo p hp_odd * x.1.1 ∧ y.2 = (2 * x.2.1, 2 * x.2.2.1, x.2.2.2)) := by
          rintro ⟨h1, h2⟩; apply hy; exact Prod.ext (Subtype.ext h1) h2
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR : (∑ y : perronSubgroup p hp_odd × ZMod M × ZMod M × ZMod L',
        if x.1.1 = trigUnit p hp_odd ∧
            y.2 = (((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * x.2.1 - 1), 2 * x.2.2.1 + (c : ZMod M), x.2.2.2 + 1) then
          ((1 : ℝ) / ((p : ℝ) + 1)) * (perronWeight p hp_odd y.1.1 / perronWeight p hp_odd x.1.1)
        else 0) =
        if x.1.1 = trigUnit p hp_odd then
          ((1 : ℝ) / ((p : ℝ) + 1)) *
            ((∑ w : perronSubgroup p hp_odd, perronWeight p hp_odd w.1) / perronWeight p hp_odd x.1.1)
        else 0 := by
      by_cases hx : x.1.1 = trigUnit p hp_odd
      · simp only [hx, true_and, ↓reduceIte]
        rw [Fintype.sum_prod_type]
        have hinner : ∀ w : perronSubgroup p hp_odd,
            (∑ s : ZMod M × ZMod M × ZMod L',
              if s = (((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * x.2.1 - 1), 2 * x.2.2.1 + (c : ZMod M), x.2.2.2 + 1) then
                ((1 : ℝ) / ((p : ℝ) + 1)) * (perronWeight p hp_odd w.1 / perronWeight p hp_odd (trigUnit p hp_odd))
              else 0) =
            ((1 : ℝ) / ((p : ℝ) + 1)) * (perronWeight p hp_odd w.1 / perronWeight p hp_odd (trigUnit p hp_odd)) := by
          intro w; simp
        simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_div]
      · simp only [hx, false_and, ↓reduceIte, Finset.sum_const_zero]
    rw [hD, hR]
    have heig := perronWeight_eig_b17 hp_odd x.1
    have hvx : perronWeight p hp_odd x.1.1 ≠ 0 := ne_of_gt (perronWeight_pos_b17 hp_odd x.1)
    by_cases hx : x.1.1 = trigUnit p hp_odd
    · simp only [hx, ↓reduceIte] at heig hvx ⊢
      field_simp [ne_of_gt hp_pos, ne_of_gt hp1_pos, hvx] at heig ⊢
      linarith
    · simp only [hx, ↓reduceIte, add_zero] at heig ⊢
      field_simp [ne_of_gt hp_pos, ne_of_gt hp1_pos, hvx] at heig ⊢
      linarith
  · intro y
    unfold stationaryProb3D stationaryUnitProb markovKernel3D
    set Z : ℝ := ∑ w : perronSubgroup p hp_odd, perronWeight p hp_odd w.1
    have hZ_pos : 0 < Z := Finset.sum_pos (fun w _ => perronWeight_pos_b17 hp_odd w) (perronSubgroup_univ_nonempty_b17 hp_odd)
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    have hL_ne : (L' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L')
    simp_rw [mul_add, Finset.sum_add_distrib]
    let preD : perronSubgroup p hp_odd × ZMod M × ZMod M × ZMod L' :=
      (⟨(unitTwo p hp_odd)⁻¹ * y.1.1, perronSubgroup_inv_mul_mem_b17 hp_odd y.1⟩,
        (((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * y.2.1, ((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * y.2.2.1, y.2.2.2))
    have hD_term : (∑ x : perronSubgroup p hp_odd × ZMod M × ZMod M × ZMod L',
        (perronWeight p hp_odd x.1.1 / Z / ((M : ℝ) * (M : ℝ) * (L' : ℝ))) *
          if y.1.1 = unitTwo p hp_odd * x.1.1 ∧ y.2 = (2 * x.2.1, 2 * x.2.2.1, x.2.2.2) then
            ((p : ℝ) / ((p : ℝ) + 1)) * (perronWeight p hp_odd y.1.1 / perronWeight p hp_odd x.1.1)
          else 0) =
        ((p : ℝ) / ((p : ℝ) + 1)) * (perronWeight p hp_odd y.1.1 / Z / ((M : ℝ) * (M : ℝ) * (L' : ℝ))) := by
      have hcond : y.1.1 = unitTwo p hp_odd * preD.1.1 ∧ y.2 = (2 * preD.2.1, 2 * preD.2.2.1, preD.2.2.2) := by
        refine ⟨by change y.1.1 = unitTwo p hp_odd * ((unitTwo p hp_odd)⁻¹ * y.1.1); simp,
          Prod.ext ?_ (Prod.ext ?_ rfl)⟩
        · change y.2.1 = 2 * (((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * y.2.1)
          rw [← hu2_val, ← mul_assoc, Units.mul_inv, one_mul]
        · change y.2.2.1 = 2 * (((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * y.2.2.1)
          rw [← hu2_val, ← mul_assoc, Units.mul_inv, one_mul]
      rw [Finset.sum_eq_single preD]
      · simp only [hcond, and_self, ↓reduceIte]
        have hv : perronWeight p hp_odd preD.1.1 ≠ 0 := ne_of_gt (perronWeight_pos_b17 hp_odd preD.1)
        field_simp [hv, ne_of_gt hZ_pos, hM_ne, hL_ne, ne_of_gt hp1_pos]
      · intro x _ hx
        have hne : ¬ (y.1.1 = unitTwo p hp_odd * x.1.1 ∧ y.2 = (2 * x.2.1, 2 * x.2.2.1, x.2.2.2)) := by
          rintro ⟨h1, h2⟩; apply hx
          have h2a : y.2.1 = 2 * x.2.1 := congrArg Prod.fst h2
          have h2b : y.2.2.1 = 2 * x.2.2.1 := congrArg (fun t => t.2.1) h2
          have h2c : y.2.2.2 = x.2.2.2 := congrArg (fun t => t.2.2) h2
          refine Prod.ext (Subtype.ext ?_) (Prod.ext ?_ (Prod.ext ?_ h2c.symm))
          · change x.1.1 = (unitTwo p hp_odd)⁻¹ * y.1.1; rw [h1, inv_mul_cancel_left]
          · change x.2.1 = ((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * y.2.1
            rw [h2a, ← hu2_val, ← mul_assoc, Units.inv_mul, one_mul]
          · change x.2.2.1 = ((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * y.2.2.1
            rw [h2b, ← hu2_val, ← mul_assoc, Units.inv_mul, one_mul]
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    let preR : perronSubgroup p hp_odd × ZMod M × ZMod M × ZMod L' :=
      (⟨trigUnit p hp_odd, perronSubgroup_trig_mem_b17 hp_odd⟩,
        (((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * ((p : ZMod M) * y.2.1 + 1),
          ((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * (y.2.2.1 - (c : ZMod M)),
          y.2.2.2 - 1))
    have hR_term : (∑ x : perronSubgroup p hp_odd × ZMod M × ZMod M × ZMod L',
        (perronWeight p hp_odd x.1.1 / Z / ((M : ℝ) * (M : ℝ) * (L' : ℝ))) *
          if x.1.1 = trigUnit p hp_odd ∧
              y.2 = (((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * x.2.1 - 1), 2 * x.2.2.1 + (c : ZMod M), x.2.2.2 + 1) then
            ((1 : ℝ) / ((p : ℝ) + 1)) * (perronWeight p hp_odd y.1.1 / perronWeight p hp_odd x.1.1)
          else 0) =
        ((1 : ℝ) / ((p : ℝ) + 1)) * (perronWeight p hp_odd y.1.1 / Z / ((M : ℝ) * (M : ℝ) * (L' : ℝ))) := by
      have hcond : preR.1.1 = trigUnit p hp_odd ∧
          y.2 = (((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * preR.2.1 - 1), 2 * preR.2.2.1 + (c : ZMod M), preR.2.2.2 + 1) := by
        refine ⟨rfl, Prod.ext ?_ (Prod.ext ?_ (by change y.2.2.2 = y.2.2.2 - 1 + 1; ring))⟩
        · change y.2.1 = ((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * (((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * ((p : ZMod M) * y.2.1 + 1)) - 1)
          rw [← hu2_val, ← hup_val]
          calc y.2.1 = (((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * (upM : ZMod M)) * y.2.1 := by rw [Units.inv_mul, one_mul]
            _ = ((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * (((u2M : ZMod M) * ((u2M⁻¹ : (ZMod M)ˣ) : ZMod M)) * ((upM : ZMod M) * y.2.1 + 1) - 1) := by rw [Units.mul_inv]; ring
            _ = ((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * ((u2M : ZMod M) * (((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * ((upM : ZMod M) * y.2.1 + 1)) - 1) := by ring
        · change y.2.2.1 = 2 * (((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * (y.2.2.1 - (c : ZMod M))) + (c : ZMod M)
          rw [← hu2_val]
          calc y.2.2.1 = ((u2M : ZMod M) * ((u2M⁻¹ : (ZMod M)ˣ) : ZMod M)) * (y.2.2.1 - (c : ZMod M)) + (c : ZMod M) := by rw [Units.mul_inv, one_mul]; ring
            _ = (u2M : ZMod M) * (((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * (y.2.2.1 - (c : ZMod M))) + (c : ZMod M) := by ring
      rw [Finset.sum_eq_single preR]
      · simp only [hcond, and_self, ↓reduceIte]
        have hv : perronWeight p hp_odd (trigUnit p hp_odd) ≠ 0 :=
          ne_of_gt (perronWeight_pos_b17 hp_odd ⟨trigUnit p hp_odd, perronSubgroup_trig_mem_b17 hp_odd⟩)
        field_simp [hv, ne_of_gt hZ_pos, hM_ne, hL_ne, ne_of_gt hp1_pos]
      · intro x _ hx
        have hne : ¬ (x.1.1 = trigUnit p hp_odd ∧
            y.2 = (((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * x.2.1 - 1), 2 * x.2.2.1 + (c : ZMod M), x.2.2.2 + 1)) := by
          rintro ⟨h1, h2⟩; apply hx
          have h2a : y.2.1 = ((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * x.2.1 - 1) := congrArg Prod.fst h2
          have h2b : y.2.2.1 = 2 * x.2.2.1 + (c : ZMod M) := congrArg (fun t => t.2.1) h2
          have h2c : y.2.2.2 = x.2.2.2 + 1 := congrArg (fun t => t.2.2) h2
          refine Prod.ext (Subtype.ext h1) (Prod.ext ?_ (Prod.ext ?_ (by change x.2.2.2 = y.2.2.2 - 1; rw [h2c]; ring)))
          · change x.2.1 = ((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * ((p : ZMod M) * y.2.1 + 1)
            rw [h2a, ← hu2_val, ← hup_val]
            calc x.2.1 = (((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * (u2M : ZMod M)) * x.2.1 := by rw [Units.inv_mul, one_mul]
              _ = ((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * (((upM : ZMod M) * ((upM⁻¹ : (ZMod M)ˣ) : ZMod M)) * ((u2M : ZMod M) * x.2.1 - 1) + 1) := by rw [Units.mul_inv]; ring
              _ = ((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * ((upM : ZMod M) * (((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * ((u2M : ZMod M) * x.2.1 - 1)) + 1) := by ring
          · change x.2.2.1 = ((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * (y.2.2.1 - (c : ZMod M))
            rw [h2b, ← hu2_val]
            calc x.2.2.1 = (((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * (u2M : ZMod M)) * x.2.2.1 := by rw [Units.inv_mul, one_mul]
              _ = ((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * ((u2M : ZMod M) * x.2.2.1 + (c : ZMod M) - (c : ZMod M)) := by ring
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hD_term, hR_term, ← add_mul]
    field_simp [ne_of_gt hp1_pos, ne_of_gt hZ_pos, hM_ne, hL_ne]

/-- Exact block counting of integers coprime to `K` in `Finset.Icc 1 (Q * K)`. -/
private theorem card_coprime_mul_blocks_b17 (K Q : ℕ) (_hK : 1 ≤ K) :
    ((Finset.Icc 1 (Q * K)).filter (fun m => Nat.Coprime m K)).card =
      Q * ((Finset.Icc 1 K).filter (fun m => Nat.Coprime m K)).card := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    have hsplit : Finset.Icc 1 ((Q + 1) * K) =
        Finset.Icc 1 (Q * K) ∪ Finset.Icc (Q * K + 1) ((Q + 1) * K) := by
      ext m
      simp only [Finset.mem_union, Finset.mem_Icc]
      have hle : Q * K ≤ (Q + 1) * K := Nat.mul_le_mul_right K (Nat.le_succ Q)
      omega
    have hdisj : Disjoint (Finset.Icc 1 (Q * K)) (Finset.Icc (Q * K + 1) ((Q + 1) * K)) := by
      rw [Finset.disjoint_left]
      intro m h1 h2
      simp only [Finset.mem_Icc] at h1 h2
      omega
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj), ih]
    have hblock : ((Finset.Icc (Q * K + 1) ((Q + 1) * K)).filter (fun m => Nat.Coprime m K)).card =
        ((Finset.Icc 1 K).filter (fun m => Nat.Coprime m K)).card := by
      let f : ℕ ↪ ℕ := ⟨fun r => Q * K + r, fun _ _ h => Nat.add_left_cancel h⟩
      have hmap : ((Finset.Icc 1 K).filter (fun m => Nat.Coprime m K)).map f =
          (Finset.Icc (Q * K + 1) ((Q + 1) * K)).filter (fun m => Nat.Coprime m K) := by
        ext m
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_Icc]
        have hf_apply : ∀ r, f r = Q * K + r := fun _ => rfl
        simp_rw [hf_apply]
        have hQ1 : (Q + 1) * K = Q * K + K := by ring
        constructor
        · rintro ⟨r, ⟨⟨h1, h2⟩, hcop⟩, rfl⟩
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          rw [add_comm]
          exact (Nat.coprime_add_mul_right_left r K Q).mpr hcop
        · rintro ⟨⟨h1, h2⟩, hcop⟩
          refine ⟨m - Q * K, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
          have hm : m = (m - Q * K) + Q * K := by omega
          rw [hm] at hcop
          exact (Nat.coprime_add_mul_right_left (m - Q * K) K Q).mp hcop
      rw [← hmap, Finset.card_map]
    rw [hblock]; ring

private theorem zmod_castHom_fiber_card_b17 {A B : ℕ} [NeZero A] [NeZero B] (hBA : B ∣ A) (a : ZMod B) :
    (Finset.univ.filter (fun t : ZMod A => ZMod.castHom hBA (ZMod B) t = a)).card = A / B := by
  have hBpos : 0 < B := Nat.pos_of_ne_zero (NeZero.ne B)
  have hAeq : B * (A / B) = A := Nat.mul_div_cancel' hBA
  let φ : Fin (A / B) → ZMod A := fun k => ((a.val + B * k.val : ℕ) : ZMod A)
  have hsub : Finset.univ.image φ = Finset.univ.filter (fun t : ZMod A => ZMod.castHom hBA (ZMod B) t = a) := by
    ext t
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, φ]
    constructor
    · rintro ⟨k, rfl⟩
      rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
    · intro ht
      have hcast : ((t.val : ℕ) : ZMod B) = a := by
        rw [← ht, ← map_natCast (ZMod.castHom hBA (ZMod B)), ZMod.natCast_zmod_val]
      have hmod : t.val % B = a.val := by
        have hv := congrArg ZMod.val hcast
        rwa [ZMod.val_natCast] at hv
      have hlt_q : t.val / B < A / B := by
        have hlt := t.val_lt
        have : B * (t.val / B) < B * (A / B) := by
          have h1 := Nat.mod_add_div t.val B
          omega
        exact (Nat.mul_lt_mul_left hBpos).mp this
      refine ⟨⟨t.val / B, hlt_q⟩, ?_⟩
      have hEq : a.val + B * (t.val / B) = t.val := by rw [← hmod]; exact Nat.mod_add_div t.val B
      rw [hEq, ZMod.natCast_zmod_val]
  have hinj : Function.Injective φ := by
    intro k1 k2 heq
    have hlt1 : a.val + B * k1.val < A := by
      have ha : a.val < B := a.val_lt
      have hk : k1.val + 1 ≤ A / B := k1.isLt
      have h1 : B * (k1.val + 1) ≤ B * (A / B) := Nat.mul_le_mul_left B hk
      linarith
    have hlt2 : a.val + B * k2.val < A := by
      have ha : a.val < B := a.val_lt
      have hk : k2.val + 1 ≤ A / B := k2.isLt
      have h1 : B * (k2.val + 1) ≤ B * (A / B) := Nat.mul_le_mul_left B hk
      linarith
    have hv := congrArg ZMod.val heq
    dsimp only [φ] at hv
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
    have hk : k1.val = k2.val := Nat.eq_of_mul_eq_mul_left hBpos (Nat.add_left_cancel hv)
    exact Fin.ext hk
  rw [← hsub, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private theorem folner_r_diff_bound_b17 (a b n : ℕ) (hn : 1 ≤ n) (hba : b ≤ a) (hnb : n * b ≤ a) :
    n * n * a - (n - 1) * (n - 1) * (a - b) ≤ 3 * n * a := by
  have hle_prod : (n - 1) * (n - 1) * (a - b) ≤ n * n * a :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.sub_le n 1) (Nat.sub_le n 1)) (Nat.sub_le a b)
  zify [hle_prod, hn, hba]
  have hnbZ : (n : ℤ) * (b : ℤ) ≤ (a : ℤ) := by exact_mod_cast hnb
  have hbZ : (0 : ℤ) ≤ (b : ℤ) := Int.natCast_nonneg b
  have hnZ : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hsq : ((n : ℤ) - 1) ^ 2 ≤ (n : ℤ) * (n : ℤ) := by nlinarith
  have hcub : ((n : ℤ) - 1) ^ 2 * (b : ℤ) ≤ (n : ℤ) * (a : ℤ) := by
    calc ((n : ℤ) - 1) ^ 2 * (b : ℤ)
        ≤ ((n : ℤ) * (n : ℤ)) * (b : ℤ) := mul_le_mul_of_nonneg_right hsq hbZ
      _ = (n : ℤ) * ((n : ℤ) * (b : ℤ)) := by ring
      _ ≤ (n : ℤ) * (a : ℤ) := mul_le_mul_of_nonneg_left hnbZ (by linarith)
  have hexp : (n : ℤ) * (n : ℤ) * (a : ℤ) - ((n : ℤ) - 1) * ((n : ℤ) - 1) * ((a : ℤ) - (b : ℤ)) =
      (2 * (n : ℤ) - 1) * (a : ℤ) + ((n : ℤ) - 1) ^ 2 * (b : ℤ) := by ring
  have haZ : (0 : ℤ) ≤ (a : ℤ) := Int.natCast_nonneg a
  linarith

/-! ## §1 (`[JR3B]` Part 1): Exact `k = 1` Collision Identity & Quantitative `3D` Dephasing Obstruction -/

/-- **§1 (`[JR3B]` Part 1): Exact `k = 1` Zero-Dissipation Collision & Quantitative `3D` `z`-Dephasing Obstruction**.
For **EVERY** odd prime `p ≥ 3`, **EVERY** `c : ℤ`, **EVERY** `L' ≥ 1`, and **EVERY** `M ≥ 2` with `Nat.Coprime M (2 * p)`:
1. **Universal `L²(π)` Markov Contraction**: Both `Q^{(1D)}_{p, M}` and `Q^{(3D)}_{p, M, L', c}` are
   exact `L²(π)` contractions for ALL `k : ℕ`;
2. **Exact `k = 1` Zero-Dissipation Collision Identity**: Whenever `Nat.Coprime M (p - 1)`, with
   `n_t = -(p - 1)⁻¹` and `n_c = -(2(p - 1))⁻¹`, the zero-mean spike `g_sp(u, n) = [n = n_t] - 1/M`
   satisfies `IsZeroMean1D g_sp`, `0 < l2PiNorm1D g_sp`, AND `Q^{(1D)} g_sp (u, n) = [n = n_c] - 1/M`,
   hence **`l2PiNorm1D (Q^{(1D)} g_sp) = l2PiNorm1D g_sp` EXACTLY** (and identically for its `3D` lift!);
3. **Exact Quantitative `k`-Step `3D` `z`-Dephasing Lower Bound**: The explicit zero-mean wave
   `F_M(u, n, z, d) = charMod M z` satisfies `IsZeroMean3D F_M`, `l2PiNorm3D F_M = 1`, AND for **EVERY `k : ℕ`**:
   `1 - 2 * Real.pi * |(c : ℝ)| * ((2 : ℝ) ^ k - 1) / (M : ℝ) ≤ l2PiNorm3D ((Q^{(3D)})^[k] F_M)`! -/
theorem universal_exact_one_step_collision_and_3d_dephasing_l2_obstruction
    {p M L' : ℕ} {c : ℤ} [Fact (Nat.Prime p)] [NeZero M] [NeZero L']
    (hp_odd : p % 2 = 1) (hM2 : 2 ≤ M) (hcopM : Nat.Coprime M (2 * p)) :
    let hcoppM : Nat.Coprime p M := (hcopM.coprime_dvd_right (dvd_mul_left p 2)).symm
    (∀ (k : ℕ) (g : perronSubgroup p hp_odd × ZMod M → ℂ),
      l2PiNorm1D p M hp_odd ((markovOp1D p M hp_odd hcoppM)^[k] g) ≤ l2PiNorm1D p M hp_odd g) ∧
    (∀ (k : ℕ) (F : perronSubgroup p hp_odd × ZMod M × ZMod M × ZMod L' → ℂ),
      l2PiNorm3D p M L' hp_odd ((markovOp3D p M L' c hp_odd hcoppM)^[k] F) ≤ l2PiNorm3D p M L' hp_odd F) ∧
    (Nat.Coprime M (p - 1) → 3 ≤ p →
      ∃ g : perronSubgroup p hp_odd × ZMod M → ℂ,
        IsZeroMean1D p M hp_odd g ∧
        0 < l2PiNorm1D p M hp_odd g ∧
        l2PiNorm1D p M hp_odd (markovOp1D p M hp_odd hcoppM g) = l2PiNorm1D p M hp_odd g) ∧
    (∃ F : perronSubgroup p hp_odd × ZMod M × ZMod M × ZMod L' → ℂ,
      IsZeroMean3D p M L' hp_odd F ∧
      l2PiNorm3D p M L' hp_odd F = 1 ∧
      ∀ k : ℕ, 1 - 2 * Real.pi * |(c : ℝ)| * (((2 : ℝ) ^ k) - 1) / (M : ℝ) ≤
        l2PiNorm3D p M L' hp_odd ((markovOp3D p M L' c hp_odd hcoppM)^[k] F)) := by
  dsimp only
  have hcop2M : Nat.Coprime 2 M := (hcopM.coprime_dvd_right (dvd_mul_right 2 p)).symm
  have hcoppM : Nat.Coprime p M := (hcopM.coprime_dvd_right (dvd_mul_left p 2)).symm
  obtain ⟨hQ1_nn, hQ1_row, hQ1_stat⟩ := markovKernel1D_props_b17 (p := p) (M := M) hp_odd hcopM
  obtain ⟨hQ3_nn, hQ3_row, hQ3_stat⟩ := markovKernel3D_props_b17 (p := p) (M := M) (L' := L') (c := c) hp_odd hcopM
  have hπ1_nn : ∀ x : perronSubgroup p hp_odd × ZMod M, 0 ≤ stationaryProb1D p M hp_odd x := fun x =>
    div_nonneg (stationaryUnitProb_pos_b17 hp_odd x.1).le (Nat.cast_nonneg M)
  have hπ3_nn : ∀ x : perronSubgroup p hp_odd × ZMod M × ZMod M × ZMod L',
      0 ≤ stationaryProb3D p M L' hp_odd x := fun x =>
    div_nonneg (stationaryUnitProb_pos_b17 hp_odd x.1).le (by positivity)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hLpos : (0 : ℝ) < (L' : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L')
  -- Part 1: Universal `L²(π)` contraction (`1D` and `3D`)
  have hCon1 : ∀ (k : ℕ) (g : perronSubgroup p hp_odd × ZMod M → ℂ),
      l2PiNorm1D p M hp_odd ((markovOp1D p M hp_odd hcoppM)^[k] g) ≤ l2PiNorm1D p M hp_odd g := by
    intro k; induction k with
    | zero => intro g; simp
    | succ k ih =>
      intro g
      rw [Function.iterate_succ_apply']
      refine le_trans ?_ (ih g)
      exact Real.sqrt_le_sqrt (markov_l2_sq_contraction_b17 _ _ hQ1_nn hQ1_row hπ1_nn hQ1_stat _)
  have hCon3 : ∀ (k : ℕ) (F : perronSubgroup p hp_odd × ZMod M × ZMod M × ZMod L' → ℂ),
      l2PiNorm3D p M L' hp_odd ((markovOp3D p M L' c hp_odd hcoppM)^[k] F) ≤ l2PiNorm3D p M L' hp_odd F := by
    intro k; induction k with
    | zero => intro F; simp
    | succ k ih =>
      intro F
      rw [Function.iterate_succ_apply']
      refine le_trans ?_ (ih F)
      exact Real.sqrt_le_sqrt (markov_l2_sq_contraction_b17 _ _ hQ3_nn hQ3_row hπ3_nn hQ3_stat _)
  -- Part 2: Exact `k = 1` zero-dissipation collision spike at `n_c = -(2(p - 1))⁻¹`, `n_t = -(p - 1)⁻¹`
  have hColl : Nat.Coprime M (p - 1) → 3 ≤ p →
      ∃ g : perronSubgroup p hp_odd × ZMod M → ℂ,
        IsZeroMean1D p M hp_odd g ∧
        0 < l2PiNorm1D p M hp_odd g ∧
        l2PiNorm1D p M hp_odd (markovOp1D p M hp_odd hcoppM g) = l2PiNorm1D p M hp_odd g := by
    intro hcop_pm1 hp3
    let u2M : (ZMod M)ˣ := ZMod.unitOfCoprime 2 hcop2M
    let upM : (ZMod M)ˣ := ZMod.unitOfCoprime p hcoppM
    let upm1 : (ZMod M)ˣ := ZMod.unitOfCoprime (p - 1) hcop_pm1.symm
    have hu2_val : (u2M : ZMod M) = 2 := by simp [u2M]
    have hup_val : (upM : ZMod M) = (p : ZMod M) := by simp [upM]
    have hpm1_val : (upm1 : ZMod M) = (p : ZMod M) - 1 := by
      have h1 : (upm1 : ZMod M) = ((p - 1 : ℕ) : ZMod M) := by simp [upm1]
      rw [h1, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    let n_t : ZMod M := -(((upm1⁻¹ : (ZMod M)ˣ) : ZMod M))
    let n_c : ZMod M := -(((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * ((upm1⁻¹ : (ZMod M)ˣ) : ZMod M))
    have h2nc : 2 * n_c = n_t := by
      dsimp only [n_c, n_t]
      rw [← hu2_val]
      calc (u2M : ZMod M) * -(((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * ((upm1⁻¹ : (ZMod M)ˣ) : ZMod M))
          = -(((u2M : ZMod M) * ((u2M⁻¹ : (ZMod M)ˣ) : ZMod M)) * ((upm1⁻¹ : (ZMod M)ˣ) : ZMod M)) := by ring
        _ = -((upm1⁻¹ : (ZMod M)ˣ) : ZMod M) := by rw [Units.mul_inv, one_mul]
    have hRnc : ((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * n_c - 1) = n_t := by
      rw [h2nc]
      have hmul : (p : ZMod M) * n_t = n_t - 1 := by
        dsimp only [n_t]
        have hpm1_mul : ((p : ZMod M) - 1) * ((upm1⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := by
          rw [← hpm1_val]; exact Units.mul_inv _
        linear_combination -hpm1_mul
      calc ((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * (n_t - 1)
          = ((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * ((p : ZMod M) * n_t) := by rw [hmul]
        _ = (((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * (upM : ZMod M)) * n_t := by rw [← hup_val]; ring
        _ = n_t := by rw [Units.inv_mul, one_mul]
    have h2_iff : ∀ n : ZMod M, 2 * n = n_t ↔ n = n_c := fun n => by
      constructor
      · intro h
        have h1 : ((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * n) = ((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * n_c) := by
          rw [h, h2nc]
        rw [← hu2_val, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, one_mul] at h1
        exact h1
      · intro h; rw [h, h2nc]
    have hR_iff : ∀ n : ZMod M, ((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * n - 1) = n_t ↔ n = n_c := fun n => by
      constructor
      · intro h
        have h1 : (p : ZMod M) * (((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * n - 1)) =
            (p : ZMod M) * (((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * n_c - 1)) := by
          rw [h, hRnc]
        rw [← hup_val, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, one_mul] at h1
        have h2 : 2 * n = 2 * n_c := sub_left_inj.mp h1
        exact (h2_iff n).mp (h2.trans h2nc)
      · intro h; rw [h, hRnc]
    let spike : ZMod M → perronSubgroup p hp_odd × ZMod M → ℂ := fun a x =>
      (if x.2 = a then (1 : ℂ) else 0) - (1 : ℂ) / (M : ℂ)
    have hspike_norm : ∀ a : ZMod M, l2PiSqNorm1D p M hp_odd (spike a) = ((M : ℝ) - 1) / ((M : ℝ) ^ 2) := by
      intro a
      unfold l2PiSqNorm1D stationaryProb1D
      rw [Fintype.sum_prod_type]
      have hinner : ∀ u : perronSubgroup p hp_odd,
          (∑ n : ZMod M, stationaryUnitProb p hp_odd u / (M : ℝ) * ‖spike a (u, n)‖ ^ 2) =
            stationaryUnitProb p hp_odd u * (((M : ℝ) - 1) / ((M : ℝ) ^ 2)) := by
        intro u
        rw [← Finset.mul_sum]
        have hsum_n : ∑ n : ZMod M, ‖spike a (u, n)‖ ^ 2 = ((M : ℝ) - 1) / (M : ℝ) := by
          have h1 : ∀ n : ZMod M, ‖spike a (u, n)‖ ^ 2 =
              if n = a then (1 - 1 / (M : ℝ)) ^ 2 else (1 / (M : ℝ)) ^ 2 := fun n => by
            dsimp only [spike]
            by_cases hn : n = a
            · simp only [hn, ↓reduceIte]
              have hrew : (1 : ℂ) - 1 / (M : ℂ) = ((1 - 1 / (M : ℝ) : ℝ) : ℂ) := by push_cast; ring
              rw [hrew, Complex.norm_real, Real.norm_of_nonneg (by
                have : (1 : ℝ) / (M : ℝ) ≤ 1 := by rw [div_le_one hMpos]; exact_mod_cast (by omega : 1 ≤ M)
                linarith)]
            · simp only [hn, ↓reduceIte, zero_sub, norm_neg]
              have hrew : (1 : ℂ) / (M : ℂ) = ((1 / (M : ℝ) : ℝ) : ℂ) := by push_cast; ring
              rw [hrew, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          simp_rw [h1]
          rw [← Finset.add_sum_erase (Finset.univ : Finset (ZMod M)) _ (Finset.mem_univ a)]
          simp only [↓reduceIte]
          have hrest : ∑ n ∈ Finset.univ.erase a,
              (if n = a then (1 - 1 / (M : ℝ)) ^ 2 else (1 / (M : ℝ)) ^ 2) =
              ((M - 1 : ℕ) : ℝ) * (1 / (M : ℝ)) ^ 2 := by
            have hcongr : ∑ n ∈ Finset.univ.erase a,
                (if n = a then (1 - 1 / (M : ℝ)) ^ 2 else (1 / (M : ℝ)) ^ 2) =
                ∑ _n ∈ Finset.univ.erase a, (1 / (M : ℝ)) ^ 2 :=
              Finset.sum_congr rfl fun n hn => by simp [(Finset.mem_erase.mp hn).1]
            rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
              Finset.card_univ, ZMod.card M, nsmul_eq_mul]
          rw [hrest, Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
          field_simp [ne_of_gt hMpos]; ring
        rw [hsum_n]; field_simp [ne_of_gt hMpos]
      simp_rw [hinner, ← Finset.sum_mul, stationaryUnitProb_sum_b17 hp_odd, one_mul]
    have hQ_spike : markovOp1D p M hp_odd hcoppM (spike n_t) = spike n_c := by
      funext x
      unfold markovOp1D
      have hterm : ∀ y : perronSubgroup p hp_odd × ZMod M,
          (markovKernel1D p M hp_odd hcoppM x y : ℂ) * spike n_t y =
            (markovKernel1D p M hp_odd hcoppM x y : ℂ) * spike n_c x := by
        intro y
        by_cases h0 : markovKernel1D p M hp_odd hcoppM x y = 0
        · rw [h0]; simp
        · have hy : y.2 = 2 * x.2 ∨ y.2 = ((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * x.2 - 1) := by
            by_contra hno
            push Not at hno
            apply h0
            unfold markovKernel1D
            have h1 : ¬ (y.1.1 = unitTwo p hp_odd * x.1.1 ∧ y.2 = 2 * x.2) := fun h => hno.1 h.2
            have h2 : ¬ (x.1.1 = trigUnit p hp_odd ∧
                y.2 = (((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * x.2 - 1)) :=
              fun h => hno.2 h.2
            simp [h1, h2]
          have hiff : y.2 = n_t ↔ x.2 = n_c := by
            rcases hy with hD | hR
            · rw [hD]; exact h2_iff x.2
            · rw [hR]; exact hR_iff x.2
          congr 1; dsimp only [spike]; simp [hiff]
      simp_rw [hterm, ← Finset.sum_mul]
      have hrowC : ∑ y : perronSubgroup p hp_odd × ZMod M, (markovKernel1D p M hp_odd hcoppM x y : ℂ) = 1 := by
        have hC := congrArg (Complex.ofReal : ℝ → ℂ) (hQ1_row x)
        simpa using hC
      rw [hrowC, one_mul]
    refine ⟨spike n_t, ?_, ?_, ?_⟩
    · intro u; dsimp only [spike]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card M, nsmul_eq_mul]
      have h1 : ∑ n : ZMod M, (if n = n_t then (1 : ℂ) else 0) = 1 := by simp
      have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [h1]; field_simp [hMC]; ring
    · unfold l2PiNorm1D
      rw [hspike_norm n_t]
      apply Real.sqrt_pos.mpr
      have h1 : (0 : ℝ) < (M : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
        linarith
      exact div_pos h1 (pow_pos hMpos 2)
    · unfold l2PiNorm1D
      rw [hQ_spike, hspike_norm n_c, hspike_norm n_t]
  -- Part 3: Quantitative `k`-step `3D` `z`-dephasing wave `F_M(u, n, z, d) = charMod M z`!
  let wave : ℕ → perronSubgroup p hp_odd × ZMod M × ZMod M × ZMod L' → ℂ :=
    fun j x => charMod M ((2 : ZMod M) ^ j * x.2.2.1)
  have hwave_norm : ∀ j : ℕ, l2PiNorm3D p M L' hp_odd (wave j) = 1 := by
    intro j
    unfold l2PiNorm3D l2PiSqNorm3D stationaryProb3D
    have h1 : ∀ x : perronSubgroup p hp_odd × ZMod M × ZMod M × ZMod L',
        ‖wave j x‖ ^ 2 = 1 := fun x => by dsimp only [wave]; rw [charMod_norm_b17, one_pow]
    simp_rw [h1, mul_one]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ u : perronSubgroup p hp_odd,
        (∑ _s : ZMod M × ZMod M × ZMod L', stationaryUnitProb p hp_odd u / ((M : ℝ) * (M : ℝ) * (L' : ℝ))) =
          stationaryUnitProb p hp_odd u := by
      intro u
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
        ZMod.card M, ZMod.card L', nsmul_eq_mul]
      push_cast; field_simp [ne_of_gt hMpos, ne_of_gt hLpos]
    simp_rw [hinner, stationaryUnitProb_sum_b17 hp_odd, Real.sqrt_one]
  have hstep_diff : ∀ j : ℕ,
      l2PiNorm3D p M L' hp_odd (fun x => markovOp3D p M L' c hp_odd hcoppM (wave j) x - wave (j + 1) x) ≤
        2 * Real.pi * |(c : ℝ)| * ((2 : ℝ) ^ j) / (M : ℝ) := by
    intro j
    set δ : ℝ := 2 * Real.pi * |(c : ℝ)| * ((2 : ℝ) ^ j) / (M : ℝ)
    have hδ_nn : 0 ≤ δ := by dsimp only [δ]; positivity
    have hphase_le : ‖charMod M ((2 : ZMod M) ^ j * (c : ZMod M)) - 1‖ ≤ δ := by
      have hcast : (2 : ZMod M) ^ j * (c : ZMod M) = (((c * ((2 : ℤ) ^ j) : ℤ)) : ZMod M) := by
        push_cast; ring
      rw [hcast, charMod_intCast_b17]
      refine le_trans (norm_exp_mul_I_sub_one_le_b17 _) ?_
      dsimp only [δ]
      have habs : |2 * Real.pi * (((c * (2 : ℤ) ^ j : ℤ) : ℝ)) / (M : ℝ)| =
          2 * Real.pi * |(c : ℝ)| * ((2 : ℝ) ^ j) / (M : ℝ) := by
        push_cast
        rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos Real.pi_pos, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ j),
          abs_of_pos hMpos]
        ring
      rw [habs]
    have hpt : ∀ x : perronSubgroup p hp_odd × ZMod M × ZMod M × ZMod L',
        ‖markovOp3D p M L' c hp_odd hcoppM (wave j) x - wave (j + 1) x‖ ≤ δ := by
      intro x
      have hrowC : ∑ y : perronSubgroup p hp_odd × ZMod M × ZMod M × ZMod L',
          (markovKernel3D p M L' c hp_odd hcoppM x y : ℂ) = 1 := by
        simpa using congrArg (Complex.ofReal : ℝ → ℂ) (hQ3_row x)
      have hdiff_eq : markovOp3D p M L' c hp_odd hcoppM (wave j) x - wave (j + 1) x =
          ∑ y : perronSubgroup p hp_odd × ZMod M × ZMod M × ZMod L',
            (markovKernel3D p M L' c hp_odd hcoppM x y : ℂ) * (wave j y - wave (j + 1) x) := by
        unfold markovOp3D
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hrowC, one_mul]
      rw [hdiff_eq]
      have hterm_le : ∀ y : perronSubgroup p hp_odd × ZMod M × ZMod M × ZMod L',
          ‖(markovKernel3D p M L' c hp_odd hcoppM x y : ℂ) * (wave j y - wave (j + 1) x)‖ ≤
            markovKernel3D p M L' c hp_odd hcoppM x y * δ := by
        intro y
        by_cases h0 : markovKernel3D p M L' c hp_odd hcoppM x y = 0
        · rw [h0]; simp
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hQ3_nn x y)]
          apply mul_le_mul_of_nonneg_left _ (hQ3_nn x y)
          have hyz : y.2.2.1 = 2 * x.2.2.1 ∨ y.2.2.1 = 2 * x.2.2.1 + (c : ZMod M) := by
            by_contra hno; push Not at hno; apply h0
            unfold markovKernel3D
            have h1 : ¬ (y.1.1 = unitTwo p hp_odd * x.1.1 ∧ y.2 = (2 * x.2.1, 2 * x.2.2.1, x.2.2.2)) :=
              fun h => hno.1 (congrArg (fun t => t.2.1) h.2)
            have h2 : ¬ (x.1.1 = trigUnit p hp_odd ∧
                y.2 = ((((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * x.2.1 - 1),
                  2 * x.2.2.1 + (c : ZMod M), x.2.2.2 + 1)) :=
              fun h => hno.2 (congrArg (fun t => t.2.1) h.2)
            simp [h1, h2]
          rcases hyz with hD | hR
          · have heq : wave j y = wave (j + 1) x := by
              dsimp only [wave]; rw [hD]; congr 1; rw [pow_succ']; ring
            rw [heq, sub_self, norm_zero]; exact hδ_nn
          · have hfac : wave j y - wave (j + 1) x =
                wave (j + 1) x * (charMod M ((2 : ZMod M) ^ j * (c : ZMod M)) - 1) := by
              dsimp only [wave]
              have harg : (2 : ZMod M) ^ j * y.2.2.1 =
                  (2 : ZMod M) ^ (j + 1) * x.2.2.1 + (2 : ZMod M) ^ j * (c : ZMod M) := by
                rw [hR, pow_succ']; ring
              rw [harg, charMod_add_b17]; ring
            rw [hfac, norm_mul, show ‖wave (j + 1) x‖ = 1 from charMod_norm_b17 _, one_mul]
            exact hphase_le
      calc ‖∑ y, (markovKernel3D p M L' c hp_odd hcoppM x y : ℂ) * (wave j y - wave (j + 1) x)‖
          ≤ ∑ y, ‖(markovKernel3D p M L' c hp_odd hcoppM x y : ℂ) * (wave j y - wave (j + 1) x)‖ := norm_sum_le _ _
        _ ≤ ∑ y, markovKernel3D p M L' c hp_odd hcoppM x y * δ := Finset.sum_le_sum fun y _ => hterm_le y
        _ = δ := by rw [← Finset.sum_mul, hQ3_row x, one_mul]
    unfold l2PiNorm3D l2PiSqNorm3D
    have hsum_le : ∑ x : perronSubgroup p hp_odd × ZMod M × ZMod M × ZMod L',
        stationaryProb3D p M L' hp_odd x *
          ‖markovOp3D p M L' c hp_odd hcoppM (wave j) x - wave (j + 1) x‖ ^ 2 ≤ δ ^ 2 := by
      calc ∑ x, stationaryProb3D p M L' hp_odd x *
              ‖markovOp3D p M L' c hp_odd hcoppM (wave j) x - wave (j + 1) x‖ ^ 2
          ≤ ∑ x, stationaryProb3D p M L' hp_odd x * δ ^ 2 :=
              Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) (hpt x) 2) (hπ3_nn x)
        _ = (∑ x, stationaryProb3D p M L' hp_odd x) * δ ^ 2 := (Finset.sum_mul _ _ _).symm
        _ = δ ^ 2 := by
              have hprob_sum : ∑ x : perronSubgroup p hp_odd × ZMod M × ZMod M × ZMod L',
                  stationaryProb3D p M L' hp_odd x = 1 := by
                unfold stationaryProb3D; rw [Fintype.sum_prod_type]
                have hinner : ∀ u : perronSubgroup p hp_odd,
                    (∑ _s : ZMod M × ZMod M × ZMod L', stationaryUnitProb p hp_odd u / ((M : ℝ) * (M : ℝ) * (L' : ℝ))) =
                      stationaryUnitProb p hp_odd u := by
                  intro u; rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
                    ZMod.card M, ZMod.card L', nsmul_eq_mul]; push_cast; field_simp [ne_of_gt hMpos, ne_of_gt hLpos]
                simp_rw [hinner, stationaryUnitProb_sum_b17 hp_odd]
              rw [hprob_sum, one_mul]
    exact Real.sqrt_le_iff.mpr ⟨hδ_nn, hsum_le⟩
  have hwave_err : ∀ k : ℕ,
      l2PiNorm3D p M L' hp_odd (fun x => (markovOp3D p M L' c hp_odd hcoppM)^[k] (wave 0) x - wave k x) ≤
        2 * Real.pi * |(c : ℝ)| * (((2 : ℝ) ^ k) - 1) / (M : ℝ) := by
    intro k; induction k with
    | zero => simp [l2PiNorm3D, l2PiSqNorm3D]
    | succ k ih =>
      have hlin_sub : ∀ G1 G2 x,
          markovOp3D p M L' c hp_odd hcoppM (fun y => G1 y - G2 y) x =
            markovOp3D p M L' c hp_odd hcoppM G1 x - markovOp3D p M L' c hp_odd hcoppM G2 x := fun G1 G2 x => by
        unfold markovOp3D; simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hsplit : ∀ x, (markovOp3D p M L' c hp_odd hcoppM)^[k + 1] (wave 0) x - wave (k + 1) x =
          markovOp3D p M L' c hp_odd hcoppM
            (fun y => (markovOp3D p M L' c hp_odd hcoppM)^[k] (wave 0) y - wave k y) x +
          (markovOp3D p M L' c hp_odd hcoppM (wave k) x - wave (k + 1) x) := fun x => by
        rw [Function.iterate_succ_apply', hlin_sub]; ring
      have htri := weighted_l2_add_le_b17 (stationaryProb3D p M L' hp_odd) hπ3_nn
        (fun x => markovOp3D p M L' c hp_odd hcoppM
          (fun y => (markovOp3D p M L' c hp_odd hcoppM)^[k] (wave 0) y - wave k y) x)
        (fun x => markovOp3D p M L' c hp_odd hcoppM (wave k) x - wave (k + 1) x)
      simp_rw [← hsplit] at htri
      have hcon := hCon3 1 (fun y => (markovOp3D p M L' c hp_odd hcoppM)^[k] (wave 0) y - wave k y)
      simp only [Function.iterate_one] at hcon
      have hstep := hstep_diff k
      have halg : 2 * Real.pi * |(c : ℝ)| * (((2 : ℝ) ^ k) - 1) / (M : ℝ) +
          2 * Real.pi * |(c : ℝ)| * ((2 : ℝ) ^ k) / (M : ℝ) =
          2 * Real.pi * |(c : ℝ)| * (((2 : ℝ) ^ (k + 1)) - 1) / (M : ℝ) := by
        rw [pow_succ']; ring
      change l2PiNorm3D p M L' hp_odd _ ≤ _
      unfold l2PiNorm3D l2PiSqNorm3D at hcon ih hstep ⊢
      linarith
  refine ⟨hCon1, hCon3, hColl, ⟨wave 0, ?_, hwave_norm 0, ?_⟩⟩
  · intro u
    have h1_nz : (1 : ZMod M) ≠ 0 := by
      intro h0
      have h1 : ((1 : ℕ) : ZMod M) = 0 := by simpa using h0
      have hdvd : M ∣ 1 := (ZMod.natCast_eq_zero_iff 1 M).mp h1
      exact absurd (Nat.le_of_dvd (by decide) hdvd) (by omega)
    have hz_sum : ∑ z : ZMod M, charMod M z = 0 := by
      have h := charMod_sum_eq_b17 (1 : ZMod M)
      simp only [h1_nz, ↓reduceIte, mul_one] at h
      exact h
    apply Finset.sum_eq_zero; intro n _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro d _
    dsimp only [wave]; simp only [pow_zero, one_mul]; exact hz_sum
  · intro k
    have hrev := weighted_l2_sub_ge_b17 (stationaryProb3D p M L' hp_odd) hπ3_nn
      (fun x => (markovOp3D p M L' c hp_odd hcoppM)^[k] (wave 0) x) (wave k)
    have hn := hwave_norm k
    have he := hwave_err k
    unfold l2PiNorm3D l2PiSqNorm3D at hn he ⊢
    linarith

/-! ## §2 (`[JR3B]` Part 2): Explicit `1D` Solvable-Amenability Følner Box Obstruction -/

private theorem folner_box_exists_b17 {p M N : ℕ} [NeZero M]
    (hp3 : 3 ≤ p) (hp_odd : p % 2 = 1) (hN2 : 2 ≤ N)
    (hM_ge : 2 * (2 * p * N * 2 ^ N * p ^ N) * 2 ^ N * p ^ N + 1 ≤ M)
    (hcopM : Nat.Coprime M (2 * p)) :
    let hcoppM : Nat.Coprime p M := (hcopM.coprime_dvd_right (dvd_mul_left p 2)).symm
    let upM : (ZMod M)ˣ := ZMod.unitOfCoprime p hcoppM
    ∃ F : Finset (ZMod M),
      0 < F.card ∧
      2 * F.card ≤ M ∧
      N * (Finset.univ.filter (fun n : ZMod M => (2 * n ∈ F) ≠ (n ∈ F))).card ≤ 2 * F.card ∧
      N * (Finset.univ.filter (fun n : ZMod M =>
        (((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * n - 1) ∈ F) ≠ (n ∈ F))).card ≤ 6 * F.card := by
  dsimp only
  set L : ℕ := 2 * p * N * 2 ^ N * p ^ N
  set M0 : ℕ := 2 * L * 2 ^ N * p ^ N + 1
  have hcop2M : Nat.Coprime 2 M := (hcopM.coprime_dvd_right (dvd_mul_right 2 p)).symm
  have hcoppM : Nat.Coprime p M := (hcopM.coprime_dvd_right (dvd_mul_left p 2)).symm
  let u2M : (ZMod M)ˣ := ZMod.unitOfCoprime 2 hcop2M
  let upM : (ZMod M)ˣ := ZMod.unitOfCoprime p hcoppM
  have hu2_val : (u2M : ZMod M) = 2 := by simp [u2M]
  have hup_val : (upM : ZMod M) = (p : ZMod M) := by simp [upM]
  let Ia : Finset ℕ := Finset.Icc 2 (N + 1)
  let Ib : Finset ℕ := Finset.Icc 1 N
  let Im : Finset ℕ := (Finset.Icc 1 L).filter (fun m => Nat.Coprime m (2 * p))
  let T : Finset (ℕ × ℕ × ℕ) := Ia ×ˢ (Ib ×ˢ Im)
  let φ : ℕ × ℕ × ℕ → ZMod M := fun t =>
    (t.2.2 : ZMod M) * (((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) ^ t.1) * (((upM⁻¹ : (ZMod M)ˣ) : ZMod M) ^ t.2.1)
  have hIa_card : Ia.card = N := by dsimp only [Ia]; rw [Nat.card_Icc]; omega
  have hIb_card : Ib.card = N := by dsimp only [Ib]; rw [Nat.card_Icc]; omega
  have hIm_pos : 0 < Im.card := Finset.card_pos.mpr ⟨1, by
    dsimp only [Im]; simp only [Finset.mem_filter, Finset.mem_Icc]
    have hL1 : 1 ≤ L := Nat.succ_le_of_lt (by dsimp only [L]; positivity)
    exact ⟨⟨le_refl 1, hL1⟩, Nat.coprime_one_left _⟩⟩
  have hIm_le_L : Im.card ≤ L := by
    have h1 : Im.card ≤ (Finset.Icc 1 L).card := Finset.card_filter_le (Finset.Icc 1 L) _
    rw [Nat.card_Icc] at h1; omega
  have hT_card : T.card = N * N * Im.card := by
    dsimp only [T]; rw [Finset.card_product, Finset.card_product, hIa_card, hIb_card]; ring
  have hφ_inj : Set.InjOn φ (T : Set (ℕ × ℕ × ℕ)) := by
    intro t1 ht1 t2 ht2 hEq
    simp only [Finset.mem_coe, T, Finset.mem_product, Ia, Ib, Im, Finset.mem_Icc, Finset.mem_filter] at ht1 ht2
    rcases ht1 with ⟨⟨ha1_lo, ha1_hi⟩, ⟨hb1_lo, hb1_hi⟩, ⟨hm1_lo, hm1_hi⟩, hcop1⟩
    rcases ht2 with ⟨⟨ha2_lo, ha2_hi⟩, ⟨hb2_lo, hb2_hi⟩, ⟨hm2_lo, hm2_hi⟩, hcop2⟩
    have hmul_eq : (((t1.2.2 * 2 ^ (N + 1 - t1.1) * p ^ (N - t1.2.1) : ℕ) : ZMod M)) =
        (((t2.2.2 * 2 ^ (N + 1 - t2.1) * p ^ (N - t2.2.1) : ℕ) : ZMod M)) := by
      have hclear : ∀ (t : ℕ × ℕ × ℕ), t.1 ≤ N + 1 → t.2.1 ≤ N →
          φ t * ((2 : ZMod M) ^ (N + 1) * (p : ZMod M) ^ N) =
            (((t.2.2 * 2 ^ (N + 1 - t.1) * p ^ (N - t.2.1) : ℕ) : ZMod M)) := by
        intro t ha hb
        dsimp only [φ]
        have h2split : (2 : ZMod M) ^ (N + 1) = (u2M : ZMod M) ^ t.1 * (2 : ZMod M) ^ (N + 1 - t.1) := by
          rw [hu2_val, ← pow_add, show t.1 + (N + 1 - t.1) = N + 1 by omega]
        have hpsplit : (p : ZMod M) ^ N = (upM : ZMod M) ^ t.2.1 * (p : ZMod M) ^ (N - t.2.1) := by
          rw [hup_val, ← pow_add, show t.2.1 + (N - t.2.1) = N by omega]
        rw [h2split, hpsplit]
        have h2c : (((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) ^ t.1) * ((u2M : ZMod M) ^ t.1) = 1 := by
          rw [← mul_pow, Units.inv_mul, one_pow]
        have hpc : (((upM⁻¹ : (ZMod M)ˣ) : ZMod M) ^ t.2.1) * ((upM : ZMod M) ^ t.2.1) = 1 := by
          rw [← mul_pow, Units.inv_mul, one_pow]
        push_cast
        calc (t.2.2 : ZMod M) * (((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) ^ t.1) * (((upM⁻¹ : (ZMod M)ˣ) : ZMod M) ^ t.2.1) *
                ((u2M : ZMod M) ^ t.1 * (2 : ZMod M) ^ (N + 1 - t.1) * ((upM : ZMod M) ^ t.2.1 * (p : ZMod M) ^ (N - t.2.1)))
            = (t.2.2 : ZMod M) * ((((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) ^ t.1) * ((u2M : ZMod M) ^ t.1)) *
                ((((upM⁻¹ : (ZMod M)ˣ) : ZMod M) ^ t.2.1) * ((upM : ZMod M) ^ t.2.1)) *
                (2 : ZMod M) ^ (N + 1 - t.1) * (p : ZMod M) ^ (N - t.2.1) := by ring
          _ = (t.2.2 : ZMod M) * (2 : ZMod M) ^ (N + 1 - t.1) * (p : ZMod M) ^ (N - t.2.1) := by
                rw [h2c, hpc]; ring
      rw [← hclear t1 ha1_hi hb1_hi, ← hclear t2 ha2_hi hb2_hi, hEq]
    have hlt_M : ∀ (t : ℕ × ℕ × ℕ), 2 ≤ t.1 → 1 ≤ t.2.1 → t.2.2 ≤ L →
        t.2.2 * 2 ^ (N + 1 - t.1) * p ^ (N - t.2.1) < M := by
      intro t ha hb hm
      have h2le : 2 ^ (N + 1 - t.1) ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) (by omega)
      have hple : p ^ (N - t.2.1) ≤ p ^ N := Nat.pow_le_pow_right (by omega) (by omega)
      have h1 : t.2.2 * 2 ^ (N + 1 - t.1) * p ^ (N - t.2.1) ≤ L * 2 ^ N * p ^ N :=
        Nat.mul_le_mul (Nat.mul_le_mul hm h2le) hple
      have h2 : L * 2 ^ N * p ^ N < M0 := by
        have hM0_eq : M0 = 2 * (L * 2 ^ N * p ^ N) + 1 := by dsimp only [M0]; ring
        omega
      omega
    have hNat_eq : t1.2.2 * 2 ^ (N + 1 - t1.1) * p ^ (N - t1.2.1) =
        t2.2.2 * 2 ^ (N + 1 - t2.1) * p ^ (N - t2.2.1) := by
      have hv := congrArg ZMod.val hmul_eq
      rw [ZMod.val_natCast_of_lt (hlt_M t1 ha1_lo hb1_lo hm1_hi),
        ZMod.val_natCast_of_lt (hlt_M t2 ha2_lo hb2_lo hm2_hi)] at hv
      exact hv
    have ha_eq : t1.1 = t2.1 := by
      by_contra hne
      have hcop_2p : ∀ m k, Nat.Coprime m (2 * p) → ¬ (2 ∣ m * p ^ k) := by
        intro m k hcop hd
        rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp hd with h2m | h2p
        · have h1 : Nat.Coprime m 2 := hcop.coprime_dvd_right (dvd_mul_right 2 p)
          have h2 := Nat.dvd_gcd h2m (dvd_refl 2)
          rw [h1.gcd_eq_one] at h2; omega
        · have h2p' : 2 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2p
          omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsub : N + 1 - t1.1 = (N + 1 - t2.1) + (t2.1 - t1.1) := by omega
        have hcancel : t1.2.2 * 2 ^ (t2.1 - t1.1) * p ^ (N - t1.2.1) = t2.2.2 * p ^ (N - t2.2.1) := by
          apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2) (n := N + 1 - t2.1))
          calc 2 ^ (N + 1 - t2.1) * (t1.2.2 * 2 ^ (t2.1 - t1.1) * p ^ (N - t1.2.1))
              = t1.2.2 * (2 ^ (N + 1 - t2.1) * 2 ^ (t2.1 - t1.1)) * p ^ (N - t1.2.1) := by ring
            _ = t1.2.2 * 2 ^ (N + 1 - t1.1) * p ^ (N - t1.2.1) := by rw [← pow_add, ← hsub]
            _ = t2.2.2 * 2 ^ (N + 1 - t2.1) * p ^ (N - t2.2.1) := hNat_eq
            _ = 2 ^ (N + 1 - t2.1) * (t2.2.2 * p ^ (N - t2.2.1)) := by ring
        have hd : 2 ∣ t2.2.2 * p ^ (N - t2.2.1) := by
          rw [← hcancel]
          have h2pow : 2 ∣ 2 ^ (t2.1 - t1.1) := dvd_pow_self 2 (by omega)
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2pow _) _
        exact hcop_2p t2.2.2 (N - t2.2.1) hcop2 hd
      · have hsub : N + 1 - t2.1 = (N + 1 - t1.1) + (t1.1 - t2.1) := by omega
        have hcancel : t2.2.2 * 2 ^ (t1.1 - t2.1) * p ^ (N - t2.2.1) = t1.2.2 * p ^ (N - t1.2.1) := by
          apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2) (n := N + 1 - t1.1))
          calc 2 ^ (N + 1 - t1.1) * (t2.2.2 * 2 ^ (t1.1 - t2.1) * p ^ (N - t2.2.1))
              = t2.2.2 * (2 ^ (N + 1 - t1.1) * 2 ^ (t1.1 - t2.1)) * p ^ (N - t2.2.1) := by ring
            _ = t2.2.2 * 2 ^ (N + 1 - t2.1) * p ^ (N - t2.2.1) := by rw [← pow_add, ← hsub]
            _ = t1.2.2 * 2 ^ (N + 1 - t1.1) * p ^ (N - t1.2.1) := hNat_eq.symm
            _ = 2 ^ (N + 1 - t1.1) * (t1.2.2 * p ^ (N - t1.2.1)) := by ring
        have hd : 2 ∣ t1.2.2 * p ^ (N - t1.2.1) := by
          rw [← hcancel]
          have h2pow : 2 ∣ 2 ^ (t1.1 - t2.1) := dvd_pow_self 2 (by omega)
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2pow _) _
        exact hcop_2p t1.2.2 (N - t1.2.1) hcop1 hd
    have hNat_eq2 : t1.2.2 * p ^ (N - t1.2.1) = t2.2.2 * p ^ (N - t2.2.1) := by
      rw [ha_eq] at hNat_eq
      apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2) (n := N + 1 - t2.1))
      calc 2 ^ (N + 1 - t2.1) * (t1.2.2 * p ^ (N - t1.2.1))
          = t1.2.2 * 2 ^ (N + 1 - t2.1) * p ^ (N - t1.2.1) := by ring
        _ = t2.2.2 * 2 ^ (N + 1 - t2.1) * p ^ (N - t2.2.1) := hNat_eq
        _ = 2 ^ (N + 1 - t2.1) * (t2.2.2 * p ^ (N - t2.2.1)) := by ring
    have hb_eq : t1.2.1 = t2.2.1 := by
      by_contra hne
      have hcop_pm : ∀ m, Nat.Coprime m (2 * p) → ¬ (p ∣ m) := by
        intro m hcop hd
        have h1 : Nat.Coprime m p := hcop.coprime_dvd_right (dvd_mul_left p 2)
        have h2 := Nat.dvd_gcd hd (dvd_refl p)
        rw [h1.gcd_eq_one] at h2
        exact absurd (Nat.le_of_dvd (by decide) h2) (by omega)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsub : N - t1.2.1 = (N - t2.2.1) + (t2.2.1 - t1.2.1) := by omega
        have hcancel : t1.2.2 * p ^ (t2.2.1 - t1.2.1) = t2.2.2 := by
          apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < p) (n := N - t2.2.1))
          calc p ^ (N - t2.2.1) * (t1.2.2 * p ^ (t2.2.1 - t1.2.1))
              = t1.2.2 * (p ^ (N - t2.2.1) * p ^ (t2.2.1 - t1.2.1)) := by ring
            _ = t1.2.2 * p ^ (N - t1.2.1) := by rw [← pow_add, ← hsub]
            _ = t2.2.2 * p ^ (N - t2.2.1) := hNat_eq2
            _ = p ^ (N - t2.2.1) * t2.2.2 := by ring
        exact hcop_pm t2.2.2 hcop2 (hcancel ▸ dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _)
      · have hsub : N - t2.2.1 = (N - t1.2.1) + (t1.2.1 - t2.2.1) := by omega
        have hcancel : t2.2.2 * p ^ (t1.2.1 - t2.2.1) = t1.2.2 := by
          apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < p) (n := N - t1.2.1))
          calc p ^ (N - t1.2.1) * (t2.2.2 * p ^ (t1.2.1 - t2.2.1))
              = t2.2.2 * (p ^ (N - t1.2.1) * p ^ (t1.2.1 - t2.2.1)) := by ring
            _ = t2.2.2 * p ^ (N - t2.2.1) := by rw [← pow_add, ← hsub]
            _ = t1.2.2 * p ^ (N - t1.2.1) := hNat_eq2.symm
            _ = p ^ (N - t1.2.1) * t1.2.2 := by ring
        exact hcop_pm t1.2.2 hcop1 (hcancel ▸ dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _)
    have hm_eq : t1.2.2 = t2.2.2 := by
      rw [hb_eq] at hNat_eq2
      exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega : 0 < p)) hNat_eq2
    exact Prod.ext ha_eq (Prod.ext hb_eq hm_eq)
  let F : Finset (ZMod M) := T.image φ
  have hF_card : F.card = N * N * Im.card := by
    dsimp only [F]; rw [Finset.card_image_of_injOn hφ_inj, hT_card]
  have hF_pos : 0 < F.card := by rw [hF_card]; positivity
  have h2Nsq : ∀ n : ℕ, 1 ≤ n → 2 * n * n ≤ 2 ^ n * p ^ n := by
    intro n hn; induction n with
    | zero => omega
    | succ n ih =>
      by_cases h0 : n = 0
      · subst h0; simp; omega
      · have hn1 : 1 ≤ n := by omega
        have ih' := ih hn1
        have hsq_le : (n + 1) * (n + 1) ≤ 4 * (n * n) := by nlinarith
        have hpow : 2 ^ (n + 1) * p ^ (n + 1) = (2 * p) * (2 ^ n * p ^ n) := by
          rw [pow_succ', pow_succ']; ring
        rw [hpow]
        have h2p6 : 6 ≤ 2 * p := by omega
        nlinarith
  have h2F_le_M : 2 * F.card ≤ M := by
    have h1 : 2 * F.card ≤ 2 * (N * N * L) := by
      rw [hF_card]
      have := Nat.mul_le_mul_left (N * N) hIm_le_L
      omega
    have h2 : 2 * N * N ≤ 2 ^ N * p ^ N := h2Nsq N (by omega)
    have h3 : 2 * (N * N * L) ≤ L * 2 ^ N * p ^ N := by
      calc 2 * (N * N * L) = L * (2 * N * N) := by ring
        _ ≤ L * (2 ^ N * p ^ N) := Nat.mul_le_mul_left L h2
        _ = L * 2 ^ N * p ^ N := by ring
    have h4 : L * 2 ^ N * p ^ N < M0 := by
      have hM0_eq : M0 = 2 * (L * 2 ^ N * p ^ N) + 1 := by dsimp only [M0]; ring
      omega
    omega
  have hsym_card : ∀ (e : Equiv.Perm (ZMod M)),
      (Finset.univ.filter (fun n : ZMod M => (e n ∈ F) ≠ (n ∈ F))).card =
        2 * (F.card - (F.filter (fun n => e n ∈ F)).card) := by
    intro e
    let A : Finset (ZMod M) := F
    let B : Finset (ZMod M) := Finset.univ.filter (fun n : ZMod M => e n ∈ F)
    have hB_card : B.card = F.card := by
      have hmap : F.map e.symm.toEmbedding = B := by
        ext n; simp only [Finset.mem_map, Equiv.coe_toEmbedding, B, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨y, hy, rfl⟩; simpa using hy
        · intro hn; exact ⟨e n, hn, e.symm_apply_apply n⟩
      rw [← hmap, Finset.card_map]
    have hAB_inter : (A ∩ B).card = (F.filter (fun n => e n ∈ F)).card := by
      congr 1; ext n; simp [A, B]
    have hset : Finset.univ.filter (fun n : ZMod M => (e n ∈ F) ≠ (n ∈ F)) = (A \ B) ∪ (B \ A) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_sdiff, A, B]
      by_cases h1 : e n ∈ F <;> by_cases h2 : n ∈ F <;> simp [h1, h2]
    have hdisj : Disjoint (A \ B) (B \ A) := by
      rw [Finset.disjoint_left]; intro n h1 h2; exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    rw [hset, Finset.card_union_of_disjoint hdisj]
    have hsd1 := Finset.card_sdiff_add_card_inter A B
    have hsd2 := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm B A, hAB_inter, hB_card] at hsd2
    rw [hAB_inter] at hsd1
    have hA_eq : A.card = F.card := rfl
    have hle : (F.filter (fun n => e n ∈ F)).card ≤ F.card := Finset.card_filter_le _ _
    omega
  let eD : Equiv.Perm (ZMod M) :=
    { toFun := fun n => 2 * n
      invFun := fun n => ((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * n
      left_inv := fun n => by dsimp only; rw [← hu2_val, ← mul_assoc, Units.inv_mul, one_mul]
      right_inv := fun n => by dsimp only; rw [← hu2_val, ← mul_assoc, Units.mul_inv, one_mul] }
  let eR : Equiv.Perm (ZMod M) :=
    { toFun := fun n => ((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * n - 1)
      invFun := fun n => ((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * ((p : ZMod M) * n + 1)
      left_inv := fun n => by
        dsimp only; rw [← hu2_val, ← hup_val]
        calc ((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * ((upM : ZMod M) * (((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * ((u2M : ZMod M) * n - 1)) + 1)
            = ((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * (((upM : ZMod M) * ((upM⁻¹ : (ZMod M)ˣ) : ZMod M)) * ((u2M : ZMod M) * n - 1) + 1) := by ring
          _ = (((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * (u2M : ZMod M)) * n := by rw [Units.mul_inv]; ring
          _ = n := by rw [Units.inv_mul, one_mul]
      right_inv := fun n => by
        dsimp only; rw [← hu2_val, ← hup_val]
        calc ((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * ((u2M : ZMod M) * (((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * ((upM : ZMod M) * n + 1)) - 1)
            = ((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * (((u2M : ZMod M) * ((u2M⁻¹ : (ZMod M)ˣ) : ZMod M)) * ((upM : ZMod M) * n + 1) - 1) := by ring
          _ = (((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * (upM : ZMod M)) * n := by rw [Units.mul_inv]; ring
          _ = n := by rw [Units.inv_mul, one_mul] }
  have hD_sym : (Finset.univ.filter (fun n : ZMod M => (eD n ∈ F) ≠ (n ∈ F))).card ≤ 2 * N * Im.card := by
    rw [hsym_card eD]
    let TD : Finset (ℕ × ℕ × ℕ) := (Finset.Icc 3 (N + 1)) ×ˢ (Ib ×ˢ Im)
    have hTD_sub : TD ⊆ T := by
      intro t ht
      simp only [TD, T, Finset.mem_product, Ia, Finset.mem_Icc] at ht ⊢
      exact ⟨⟨by omega, ht.1.2⟩, ht.2⟩
    have hTD_img : TD.image φ ⊆ F.filter (fun n => eD n ∈ F) := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨t, ht, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_image.mpr ⟨t, hTD_sub ht, rfl⟩, ?_⟩
      simp only [TD, Finset.mem_product, Finset.mem_Icc] at ht
      refine Finset.mem_image.mpr ⟨(t.1 - 1, t.2.1, t.2.2), ?_, ?_⟩
      · simp only [T, Finset.mem_product, Ia, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, ht.2⟩
      · dsimp only [φ, eD]
        have h2_u2 : (2 : ZMod M) * ((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := by
          rw [← hu2_val]; exact Units.mul_inv _
        have hpow : (((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) ^ t.1) =
            ((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * (((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) ^ (t.1 - 1)) := by
          have h1 : t.1 = (t.1 - 1) + 1 := by omega
          rw [← pow_succ', ← h1]
        rw [hpow]
        calc (t.2.2 : ZMod M) * (((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) ^ (t.1 - 1)) * (((upM⁻¹ : (ZMod M)ˣ) : ZMod M) ^ t.2.1)
            = ((2 : ZMod M) * ((u2M⁻¹ : (ZMod M)ˣ) : ZMod M)) *
                ((t.2.2 : ZMod M) * (((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) ^ (t.1 - 1)) * (((upM⁻¹ : (ZMod M)ˣ) : ZMod M) ^ t.2.1)) := by
                  rw [h2_u2, one_mul]
          _ = 2 * ((t.2.2 : ZMod M) * (((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * (((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) ^ (t.1 - 1))) *
                (((upM⁻¹ : (ZMod M)ˣ) : ZMod M) ^ t.2.1)) := by ring
    have hTD_card : (TD.image φ).card = (N - 1) * N * Im.card := by
      rw [Finset.card_image_of_injOn (hφ_inj.mono (by exact_mod_cast hTD_sub))]
      dsimp only [TD]; rw [Finset.card_product, Finset.card_product, Nat.card_Icc, hIb_card]
      rw [show N + 1 + 1 - 3 = N - 1 by omega]; ring
    have hge := Finset.card_le_card hTD_img
    rw [hTD_card] at hge
    rw [hF_card]
    have hsub : N * N * Im.card - (N - 1) * N * Im.card = N * Im.card := by
      have h1 : (N - 1) * N * Im.card + N * Im.card = N * N * Im.card := by
        zify [show 1 ≤ N by omega]; ring
      omega
    have hdiff1 : N * N * Im.card - (F.filter (fun n => eD n ∈ F)).card ≤ N * Im.card := by omega
    have hmul2 : 2 * (N * N * Im.card - (F.filter (fun n => eD n ∈ F)).card) ≤ 2 * (N * Im.card) :=
      Nat.mul_le_mul_left 2 hdiff1
    linarith
  have hR_sym : (Finset.univ.filter (fun n : ZMod M => (eR n ∈ F) ≠ (n ∈ F))).card ≤ 6 * N * Im.card := by
    rw [hsym_card eR]
    set S0 : ℕ := 2 ^ N * p ^ N
    let ImGood : Finset ℕ := (Finset.Icc (S0 + 1) L).filter (fun m => Nat.Coprime m (2 * p))
    let ImBad : Finset ℕ := (Finset.Icc 1 S0).filter (fun m => Nat.Coprime m (2 * p))
    have hS0_le_L : S0 ≤ L := by
      dsimp only [S0, L]
      have h1 : 1 ≤ 2 * p * N := Nat.succ_le_of_lt (by positivity)
      calc 2 ^ N * p ^ N = 1 * (2 ^ N * p ^ N) := (one_mul _).symm
        _ ≤ (2 * p * N) * (2 ^ N * p ^ N) := Nat.mul_le_mul_right _ h1
        _ = 2 * p * N * 2 ^ N * p ^ N := by ring
    have hIm_split : Im.card = ImBad.card + ImGood.card := by
      have hU : Finset.Icc 1 L = Finset.Icc 1 S0 ∪ Finset.Icc (S0 + 1) L := by
        ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hD : Disjoint (Finset.Icc 1 S0) (Finset.Icc (S0 + 1) L) := by
        rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      dsimp only [Im, ImBad, ImGood]
      rw [hU, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hD)]
    have hBad_mul : (2 * p * N) * ImBad.card = Im.card := by
      have hS0_eq : S0 = (2 ^ (N - 1) * p ^ (N - 1)) * (2 * p) := by
        dsimp only [S0]
        conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ', pow_succ']
        ring
      have hL_eq : L = (2 * p * N * (2 ^ (N - 1) * p ^ (N - 1))) * (2 * p) := by
        dsimp only [L]
        conv_lhs => rw [show 2 * p * N * 2 ^ N * p ^ N = (2 * p * N) * S0 by dsimp only [S0]; ring, hS0_eq]
        ring
      dsimp only [ImBad, Im]
      rw [hS0_eq, hL_eq, card_coprime_mul_blocks_b17 (2 * p) _ (by omega),
        card_coprime_mul_blocks_b17 (2 * p) _ (by omega)]
      ring
    have hNBad_le : N * ImBad.card ≤ Im.card := by
      have h1 : 1 ≤ 2 * p := by omega
      calc N * ImBad.card = 1 * (N * ImBad.card) := (one_mul _).symm
        _ ≤ (2 * p) * (N * ImBad.card) := Nat.mul_le_mul_right _ h1
        _ = (2 * p * N) * ImBad.card := by ring
        _ = Im.card := hBad_mul
    let TR : Finset (ℕ × ℕ × ℕ) := (Finset.Icc 3 (N + 1)) ×ˢ ((Finset.Icc 1 (N - 1)) ×ˢ ImGood)
    have hTR_sub : TR ⊆ T := by
      intro t ht
      simp only [TR, T, Finset.mem_product, Ia, Ib, Im, ImGood, Finset.mem_Icc, Finset.mem_filter] at ht ⊢
      exact ⟨⟨by omega, ht.1.2⟩, ⟨ht.2.1.1, by omega⟩, ⟨by omega, ht.2.2.1.2⟩, ht.2.2.2⟩
    have hTR_img : TR.image φ ⊆ F.filter (fun n => eR n ∈ F) := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨t, ht, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_image.mpr ⟨t, hTR_sub ht, rfl⟩, ?_⟩
      simp only [TR, Finset.mem_product, ImGood, Finset.mem_Icc, Finset.mem_filter] at ht
      rcases ht with ⟨⟨ha_lo, ha_hi⟩, ⟨hb_lo, hb_hi⟩, ⟨hm_lo, hm_hi⟩, hcop_m⟩
      set sh : ℕ := 2 ^ (t.1 - 1) * p ^ t.2.1
      have hsh_le : sh ≤ S0 := by
        dsimp only [sh, S0]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
          (Nat.pow_le_pow_right (by omega) (by omega))
      have hsh_lt : sh < t.2.2 := by omega
      have h2p_dvd_sh : (2 * p) ∣ sh := by
        dsimp only [sh]
        have h2d : 2 ∣ 2 ^ (t.1 - 1) := dvd_pow_self 2 (by omega)
        have hpd : p ∣ p ^ t.2.1 := dvd_pow_self p (by omega)
        exact mul_dvd_mul h2d hpd
      have hcop_m' : Nat.Coprime (t.2.2 - sh) (2 * p) := by
        rcases h2p_dvd_sh with ⟨q, hq⟩
        have hm_eq : t.2.2 = (t.2.2 - sh) + q * (2 * p) := by
          have hq' : sh = q * (2 * p) := by rw [hq, mul_comm]
          omega
        rw [hm_eq] at hcop_m
        exact (Nat.coprime_add_mul_right_left (t.2.2 - sh) (2 * p) q).mp hcop_m
      refine Finset.mem_image.mpr ⟨(t.1 - 1, t.2.1 + 1, t.2.2 - sh), ?_, ?_⟩
      · simp only [T, Finset.mem_product, Ia, Ib, Im, Finset.mem_Icc, Finset.mem_filter]
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, hcop_m'⟩
      · dsimp only [φ, eR]
        rw [Nat.cast_sub (le_of_lt hsh_lt)]
        have h2_u2 : (2 : ZMod M) * ((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := by
          rw [← hu2_val]; exact Units.mul_inv _
        have h2pow : (((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) ^ t.1) =
            ((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * (((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) ^ (t.1 - 1)) := by
          have h1 : t.1 = (t.1 - 1) + 1 := by omega
          rw [← pow_succ', ← h1]
        have hsh_cancel : (sh : ZMod M) * (((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) ^ (t.1 - 1)) *
            (((upM⁻¹ : (ZMod M)ˣ) : ZMod M) ^ t.2.1) = 1 := by
          dsimp only [sh]; push_cast
          have h1 : ((2 : ZMod M) ^ (t.1 - 1)) * (((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) ^ (t.1 - 1)) = 1 := by
            rw [← mul_pow, h2_u2, one_pow]
          have hp_up : (p : ZMod M) * ((upM⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := by
            rw [← hup_val]; exact Units.mul_inv _
          have h2 : ((p : ZMod M) ^ t.2.1) * (((upM⁻¹ : (ZMod M)ˣ) : ZMod M) ^ t.2.1) = 1 := by
            rw [← mul_pow, hp_up, one_pow]
          calc (2 : ZMod M) ^ (t.1 - 1) * (p : ZMod M) ^ t.2.1 *
                  (((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) ^ (t.1 - 1)) * (((upM⁻¹ : (ZMod M)ˣ) : ZMod M) ^ t.2.1)
              = ((2 : ZMod M) ^ (t.1 - 1) * (((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) ^ (t.1 - 1))) *
                  ((p : ZMod M) ^ t.2.1 * (((upM⁻¹ : (ZMod M)ˣ) : ZMod M) ^ t.2.1)) := by ring
            _ = 1 := by rw [h1, h2, mul_one]
        rw [h2pow, pow_succ']
        calc ((t.2.2 : ZMod M) - (sh : ZMod M)) * (((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) ^ (t.1 - 1)) *
                (((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * (((upM⁻¹ : (ZMod M)ˣ) : ZMod M) ^ t.2.1))
            = ((upM⁻¹ : (ZMod M)ˣ) : ZMod M) *
                ((t.2.2 : ZMod M) * (((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) ^ (t.1 - 1)) * (((upM⁻¹ : (ZMod M)ˣ) : ZMod M) ^ t.2.1) -
                  (sh : ZMod M) * (((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) ^ (t.1 - 1)) * (((upM⁻¹ : (ZMod M)ˣ) : ZMod M) ^ t.2.1)) := by ring
          _ = ((upM⁻¹ : (ZMod M)ˣ) : ZMod M) *
                (((2 : ZMod M) * ((u2M⁻¹ : (ZMod M)ˣ) : ZMod M)) *
                  ((t.2.2 : ZMod M) * (((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) ^ (t.1 - 1)) * (((upM⁻¹ : (ZMod M)ˣ) : ZMod M) ^ t.2.1)) - 1) := by
                rw [hsh_cancel, h2_u2, one_mul]
          _ = ((upM⁻¹ : (ZMod M)ˣ) : ZMod M) *
                (2 * ((t.2.2 : ZMod M) * (((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) * (((u2M⁻¹ : (ZMod M)ˣ) : ZMod M) ^ (t.1 - 1))) *
                  (((upM⁻¹ : (ZMod M)ˣ) : ZMod M) ^ t.2.1)) - 1) := by ring
    have hTR_card : (TR.image φ).card = (N - 1) * (N - 1) * ImGood.card := by
      rw [Finset.card_image_of_injOn (hφ_inj.mono (by exact_mod_cast hTR_sub))]
      dsimp only [TR]; rw [Finset.card_product, Finset.card_product, Nat.card_Icc, Nat.card_Icc]
      rw [show N + 1 + 1 - 3 = N - 1 by omega, show N - 1 + 1 - 1 = N - 1 by omega]; ring
    have hge := Finset.card_le_card hTR_img
    rw [hTR_card] at hge
    rw [hF_card]
    have hGood_eq : ImGood.card = Im.card - ImBad.card := by omega
    have hdiff_le : N * N * Im.card - (N - 1) * (N - 1) * ImGood.card ≤ 3 * N * Im.card := by
      rw [hGood_eq]; exact folner_r_diff_bound_b17 Im.card ImBad.card N (by omega) (by omega) hNBad_le
    have hdiff2 : N * N * Im.card - (F.filter (fun n => eR n ∈ F)).card ≤ 3 * N * Im.card := by omega
    have hmul2 : 2 * (N * N * Im.card - (F.filter (fun n => eR n ∈ F)).card) ≤ 2 * (3 * N * Im.card) :=
      Nat.mul_le_mul_left 2 hdiff2
    linarith
  refine ⟨F, hF_pos, h2F_le_M, ?_, ?_⟩
  · calc N * (Finset.univ.filter (fun n : ZMod M => (2 * n ∈ F) ≠ (n ∈ F))).card
        ≤ N * (2 * N * Im.card) := Nat.mul_le_mul_left N hD_sym
      _ = 2 * (N * N * Im.card) := by ring
      _ = 2 * F.card := by rw [hF_card]
  · calc N * (Finset.univ.filter (fun n : ZMod M =>
            (((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * n - 1) ∈ F) ≠ (n ∈ F))).card
        ≤ N * (6 * N * Im.card) := Nat.mul_le_mul_left N hR_sym
      _ = 6 * (N * N * Im.card) := by ring
      _ = 6 * F.card := by rw [hF_card]

/-- **§2 (`[JR3B]` Part 2): Explicit `1D` Solvable-Amenability Følner Box Fixed-`k` `L²(π)` Obstruction**.
For **EVERY** odd prime `p ≥ 3`, **EVERY** fixed `k : ℕ`, and **EVERY** `ε > 0`, there exists an explicit
threshold `M₀ : ℕ` such that for **EVERY** modulus `M ≥ M₀` with `Nat.Coprime M (2 * p)`:
1. There exists an explicit `1D` zero-mean indicator function `g ∈ V_⊥^{(1D)}` (built directly from the
   `2`-`p` solvable Følner box `F_N = { m · 2^{-a} p^{-b} mod M }`, independent of `u` and needing ZERO
   `z`-coordinate!) with `0 < l2PiNorm1D g` AND **`(1 - ε) * l2PiNorm1D g ≤ l2PiNorm1D ((Q^{(1D)})^[k] g)`**;
2. **Pillar 3 Fixed-Step `L²(π)` Amenability Barrier**: For **EVERY** odd prime `p ≥ 3`, **EVERY** fixed `k : ℕ`,
   and **EVERY** `θ < 1`, there is NO uniform-in-`M` `k`-step `L²(π)` contraction bound
   `∀ M ≥ 2, gcd(M, 2p) = 1 → ∀ g ∈ V_⊥^{(1D)}, l2PiNorm1D ((Q^{(1D)})^[k] g) ≤ θ * l2PiNorm1D g`! -/
theorem universal_1d_solvable_folner_fixed_k_l2_obstruction {p : ℕ}
    [Fact (Nat.Prime p)] (hp3 : 3 ≤ p) (hp_odd : p % 2 = 1) :
    (∀ (k : ℕ) (ε : ℝ), 0 < ε →
      ∃ M0 : ℕ, ∀ (M : ℕ) [NeZero M], M0 ≤ M → ∀ (hcopM : Nat.Coprime M (2 * p)),
        let hcoppM : Nat.Coprime p M := (hcopM.coprime_dvd_right (dvd_mul_left p 2)).symm
        ∃ g : perronSubgroup p hp_odd × ZMod M → ℂ,
          IsZeroMean1D p M hp_odd g ∧
          0 < l2PiNorm1D p M hp_odd g ∧
          (1 - ε) * l2PiNorm1D p M hp_odd g ≤
            l2PiNorm1D p M hp_odd ((markovOp1D p M hp_odd hcoppM)^[k] g)) ∧
    (∀ (k : ℕ) (θ : ℝ), θ < 1 →
      ¬ ∀ (M : ℕ) [NeZero M], 2 ≤ M → ∀ (hcopM : Nat.Coprime M (2 * p)),
        let hcoppM : Nat.Coprime p M := (hcopM.coprime_dvd_right (dvd_mul_left p 2)).symm
        ∀ g : perronSubgroup p hp_odd × ZMod M → ℂ,
          IsZeroMean1D p M hp_odd g →
          l2PiNorm1D p M hp_odd ((markovOp1D p M hp_odd hcoppM)^[k] g) ≤ θ * l2PiNorm1D p M hp_odd g) := by
  have hp : Nat.Prime p := Fact.out
  have hMain : ∀ (k : ℕ) (ε : ℝ), 0 < ε →
      ∃ M0 : ℕ, ∀ (M : ℕ) [NeZero M], M0 ≤ M → ∀ (hcopM : Nat.Coprime M (2 * p)),
        let hcoppM : Nat.Coprime p M := (hcopM.coprime_dvd_right (dvd_mul_left p 2)).symm
        ∃ g : perronSubgroup p hp_odd × ZMod M → ℂ,
          IsZeroMean1D p M hp_odd g ∧
          0 < l2PiNorm1D p M hp_odd g ∧
          (1 - ε) * l2PiNorm1D p M hp_odd g ≤
            l2PiNorm1D p M hp_odd ((markovOp1D p M hp_odd hcoppM)^[k] g) := by
    intro k ε hε
    obtain ⟨N0, hN0⟩ := exists_nat_gt (12 * ((k : ℝ) ^ 2) / (ε ^ 2))
    set N : ℕ := max 2 N0
    have hN2 : 2 ≤ N := le_max_left 2 N0
    have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN_err : (k : ℝ) * Real.sqrt (12 / (N : ℝ)) ≤ ε := by
      have h1 : 12 * ((k : ℝ) ^ 2) / (ε ^ 2) < (N : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast le_max_right 2 N0)
      have h2 : 12 * ((k : ℝ) ^ 2) / (N : ℝ) ≤ ε ^ 2 := by
        rw [div_le_iff₀ hNR_pos]
        have h3 := (div_lt_iff₀ (pow_pos hε 2)).mp h1
        linarith
      have hsq : ((k : ℝ) * Real.sqrt (12 / (N : ℝ))) ^ 2 ≤ ε ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        calc (k : ℝ) ^ 2 * (12 / (N : ℝ)) = 12 * ((k : ℝ) ^ 2) / (N : ℝ) := by ring
          _ ≤ ε ^ 2 := h2
      have hnn1 : 0 ≤ (k : ℝ) * Real.sqrt (12 / (N : ℝ)) := by positivity
      nlinarith
    set M0 : ℕ := 2 * (2 * p * N * 2 ^ N * p ^ N) * 2 ^ N * p ^ N + 1
    refine ⟨M0, ?_⟩
    intro M _ hM_ge hcopM
    dsimp only
    have hcoppM : Nat.Coprime p M := (hcopM.coprime_dvd_right (dvd_mul_left p 2)).symm
    have hM_pos : 0 < M := by dsimp only [M0] at hM_ge; omega
    have hMR_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    let upM : (ZMod M)ˣ := ZMod.unitOfCoprime p hcoppM
    obtain ⟨F, hF_pos, h2F_le_M, hD_bd, hR_bd⟩ := folner_box_exists_b17 hp3 hp_odd hN2 hM_ge hcopM
    let eD : ZMod M → ZMod M := fun n => 2 * n
    let eR : ZMod M → ZMod M := fun n => ((upM⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * n - 1)
    -- Step 2E: Assemble `g(u, n) = [n ∈ F] - |F|/M` and prove `(1 - ε) ‖g‖ ≤ ‖Q^k g‖`!
    let indF : perronSubgroup p hp_odd × ZMod M → ℂ := fun x => if x.2 ∈ F then 1 else 0
    let g : perronSubgroup p hp_odd × ZMod M → ℂ := fun x => indF x - (F.card : ℂ) / (M : ℂ)
    obtain ⟨hQ1_nn, hQ1_row, hQ1_stat⟩ := markovKernel1D_props_b17 (p := p) (M := M) hp_odd hcopM
    have hπ1_nn : ∀ x : perronSubgroup p hp_odd × ZMod M, 0 ≤ stationaryProb1D p M hp_odd x := fun x =>
      div_nonneg (stationaryUnitProb_pos_b17 hp_odd x.1).le (Nat.cast_nonneg M)
    have hg_zm : IsZeroMean1D p M hp_odd g := by
      intro u; dsimp only [g, indF]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card M, nsmul_eq_mul]
      have h1 : ∑ n : ZMod M, (if n ∈ F then (1 : ℂ) else 0) = (F.card : ℂ) := by simp
      have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [h1]; field_simp [hMC]; ring
    have hg_sq : l2PiSqNorm1D p M hp_odd g = ((F.card : ℝ) / (M : ℝ)) * (1 - (F.card : ℝ) / (M : ℝ)) := by
      unfold l2PiSqNorm1D stationaryProb1D
      rw [Fintype.sum_prod_type]
      have hinner : ∀ u : perronSubgroup p hp_odd,
          (∑ n : ZMod M, stationaryUnitProb p hp_odd u / (M : ℝ) * ‖g (u, n)‖ ^ 2) =
            stationaryUnitProb p hp_odd u * (((F.card : ℝ) / (M : ℝ)) * (1 - (F.card : ℝ) / (M : ℝ))) := by
        intro u; rw [← Finset.mul_sum]
        have hF_le_M : (F.card : ℝ) / (M : ℝ) ≤ 1 := by
          rw [div_le_one hMR_pos]; exact_mod_cast (by omega : F.card ≤ M)
        have hpt : ∀ n : ZMod M, ‖g (u, n)‖ ^ 2 =
            if n ∈ F then (1 - (F.card : ℝ) / (M : ℝ)) ^ 2 else ((F.card : ℝ) / (M : ℝ)) ^ 2 := fun n => by
          dsimp only [g, indF]
          by_cases hn : n ∈ F
          · simp only [hn, ↓reduceIte]
            have hrew : (1 : ℂ) - (F.card : ℂ) / (M : ℂ) = ((1 - (F.card : ℝ) / (M : ℝ) : ℝ) : ℂ) := by push_cast; ring
            rw [hrew, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          · simp only [hn, ↓reduceIte, zero_sub, norm_neg]
            have hrew : (F.card : ℂ) / (M : ℂ) = (((F.card : ℝ) / (M : ℝ) : ℝ) : ℂ) := by push_cast; ring
            rw [hrew, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        simp_rw [hpt]
        have hsum_split : ∑ n : ZMod M, (if n ∈ F then (1 - (F.card : ℝ) / (M : ℝ)) ^ 2 else ((F.card : ℝ) / (M : ℝ)) ^ 2) =
            (F.card : ℝ) * (1 - (F.card : ℝ) / (M : ℝ)) ^ 2 +
              ((M - F.card : ℕ) : ℝ) * ((F.card : ℝ) / (M : ℝ)) ^ 2 := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ F)]
          have h1 : (Finset.univ.filter (· ∈ F)) = F := by ext n; simp
          have h2 : (Finset.univ.filter (fun n : ZMod M => n ∉ F)).card = M - F.card := by
            have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod M))) (· ∈ F)
            rw [h1, Finset.card_univ, ZMod.card M] at hc; omega
          have hS1 : ∑ n ∈ Finset.univ.filter (· ∈ F),
              (if n ∈ F then (1 - (F.card : ℝ) / (M : ℝ)) ^ 2 else ((F.card : ℝ) / (M : ℝ)) ^ 2) =
              (F.card : ℝ) * (1 - (F.card : ℝ) / (M : ℝ)) ^ 2 := by
            rw [h1]
            have hrew : ∑ n ∈ F, (if n ∈ F then (1 - (F.card : ℝ) / (M : ℝ)) ^ 2 else ((F.card : ℝ) / (M : ℝ)) ^ 2) =
                ∑ _n ∈ F, (1 - (F.card : ℝ) / (M : ℝ)) ^ 2 :=
              Finset.sum_congr rfl fun n hn => by simp only [hn, ↓reduceIte]
            rw [hrew, Finset.sum_const, nsmul_eq_mul]
          have hS2 : ∑ n ∈ Finset.univ.filter (fun n : ZMod M => n ∉ F),
              (if n ∈ F then (1 - (F.card : ℝ) / (M : ℝ)) ^ 2 else ((F.card : ℝ) / (M : ℝ)) ^ 2) =
              ((M - F.card : ℕ) : ℝ) * ((F.card : ℝ) / (M : ℝ)) ^ 2 := by
            have hrew : ∑ n ∈ Finset.univ.filter (fun n : ZMod M => n ∉ F),
                  (if n ∈ F then (1 - (F.card : ℝ) / (M : ℝ)) ^ 2 else ((F.card : ℝ) / (M : ℝ)) ^ 2) =
                ∑ _n ∈ Finset.univ.filter (fun n : ZMod M => n ∉ F), ((F.card : ℝ) / (M : ℝ)) ^ 2 :=
              Finset.sum_congr rfl fun n hn => by simp only [(Finset.mem_filter.mp hn).2, ↓reduceIte]
            rw [hrew, Finset.sum_const, h2, nsmul_eq_mul]
          rw [hS1, hS2]
        rw [hsum_split, Nat.cast_sub (by omega : F.card ≤ M)]
        field_simp [ne_of_gt hMR_pos]; ring
      simp_rw [hinner, ← Finset.sum_mul, stationaryUnitProb_sum_b17 hp_odd, one_mul]
    have hg_sq_ge : ((F.card : ℝ) / (2 * (M : ℝ))) ≤ l2PiSqNorm1D p M hp_odd g := by
      rw [hg_sq]
      have hhalf : (1 : ℝ) / 2 ≤ 1 - (F.card : ℝ) / (M : ℝ) := by
        have h1 : 2 * (F.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast h2F_le_M
        have h2 : (F.card : ℝ) / (M : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hMR_pos]; linarith
        linarith
      have hmul := mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ (F.card : ℝ) / (M : ℝ))
      calc (F.card : ℝ) / (2 * (M : ℝ)) = (F.card : ℝ) / (M : ℝ) * (1 / 2) := by ring
        _ ≤ (F.card : ℝ) / (M : ℝ) * (1 - (F.card : ℝ) / (M : ℝ)) := hmul
    have hg_norm_pos : 0 < l2PiNorm1D p M hp_odd g := by
      unfold l2PiNorm1D
      apply Real.sqrt_pos.mpr
      have hposF : (0 : ℝ) < (F.card : ℝ) / (2 * (M : ℝ)) := by
        exact div_pos (by exact_mod_cast hF_pos) (by positivity)
      linarith
    -- Pointwise Jensen bound on `l2PiSqNorm1D (markovOp1D g - g)`!
    have h1step_sq : l2PiSqNorm1D p M hp_odd (fun x => markovOp1D p M hp_odd hcoppM g x - g x) ≤
        (12 / (N : ℝ)) * l2PiSqNorm1D p M hp_odd g := by
      have hdiff_eq : ∀ x, markovOp1D p M hp_odd hcoppM g x - g x =
          ∑ y : perronSubgroup p hp_odd × ZMod M,
            (markovKernel1D p M hp_odd hcoppM x y : ℂ) * (indF y - indF x) := by
        intro x
        have hrowC : ∑ y : perronSubgroup p hp_odd × ZMod M,
            (markovKernel1D p M hp_odd hcoppM x y : ℂ) = 1 := by
          simpa using congrArg (Complex.ofReal : ℝ → ℂ) (hQ1_row x)
        have hg_sub : ∀ y, g y - g x = indF y - indF x := fun y => by dsimp only [g]; ring
        unfold markovOp1D
        calc (∑ y, (markovKernel1D p M hp_odd hcoppM x y : ℂ) * g y) - g x
            = (∑ y, (markovKernel1D p M hp_odd hcoppM x y : ℂ) * g y) -
                (∑ y, (markovKernel1D p M hp_odd hcoppM x y : ℂ)) * g x := by rw [hrowC, one_mul]
          _ = ∑ y, (markovKernel1D p M hp_odd hcoppM x y : ℂ) * (g y - g x) := by
                rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
                apply Finset.sum_congr rfl; intro y _; ring
          _ = ∑ y, (markovKernel1D p M hp_odd hcoppM x y : ℂ) * (indF y - indF x) := by
                simp_rw [hg_sub]
      -- Apply Jensen per `x`: `‖∑ y, Q x y * (indF y - indF x)‖^2 ≤ ∑ y, Q x y * ‖indF y - indF x‖^2`!
      have hjensen : ∀ x : perronSubgroup p hp_odd × ZMod M,
          ‖markovOp1D p M hp_odd hcoppM g x - g x‖ ^ 2 ≤
            ∑ y : perronSubgroup p hp_odd × ZMod M,
              markovKernel1D p M hp_odd hcoppM x y * ‖indF y - indF x‖ ^ 2 := by
        intro x; rw [hdiff_eq x]
        have htri : ‖∑ y, (markovKernel1D p M hp_odd hcoppM x y : ℂ) * (indF y - indF x)‖ ≤
            ∑ y, markovKernel1D p M hp_odd hcoppM x y * ‖indF y - indF x‖ := by
          calc ‖∑ y, (markovKernel1D p M hp_odd hcoppM x y : ℂ) * (indF y - indF x)‖
              ≤ ∑ y, ‖(markovKernel1D p M hp_odd hcoppM x y : ℂ) * (indF y - indF x)‖ := norm_sum_le _ _
            _ = ∑ y, markovKernel1D p M hp_odd hcoppM x y * ‖indF y - indF x‖ :=
                  Finset.sum_congr rfl fun y _ => by
                    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hQ1_nn x y)]
        have hsq1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (perronSubgroup p hp_odd × ZMod M))
          (fun y => Real.sqrt (markovKernel1D p M hp_odd hcoppM x y))
          (fun y => Real.sqrt (markovKernel1D p M hp_odd hcoppM x y) * ‖indF y - indF x‖)
        have hL : (∑ y, Real.sqrt (markovKernel1D p M hp_odd hcoppM x y) *
            (Real.sqrt (markovKernel1D p M hp_odd hcoppM x y) * ‖indF y - indF x‖)) =
            ∑ y, markovKernel1D p M hp_odd hcoppM x y * ‖indF y - indF x‖ :=
          Finset.sum_congr rfl fun y _ => by rw [← mul_assoc, Real.mul_self_sqrt (hQ1_nn x y)]
        have hR1 : (∑ y, Real.sqrt (markovKernel1D p M hp_odd hcoppM x y) ^ 2) = 1 := by
          simp_rw [Real.sq_sqrt (hQ1_nn x _)]; exact hQ1_row x
        have hR2 : (∑ y, (Real.sqrt (markovKernel1D p M hp_odd hcoppM x y) * ‖indF y - indF x‖) ^ 2) =
            ∑ y, markovKernel1D p M hp_odd hcoppM x y * ‖indF y - indF x‖ ^ 2 :=
          Finset.sum_congr rfl fun y _ => by rw [mul_pow, Real.sq_sqrt (hQ1_nn x y)]
        rw [hL, hR1, hR2, one_mul] at hcs
        exact le_trans hsq1 hcs
      -- Split `markovKernel1D = kD + kR` cleanly using convex weights `wD + wR = 1` so bound stays `6 / N`!
      have hsum_u : ∀ u : perronSubgroup p hp_odd,
          (∑ n : ZMod M, ∑ y : perronSubgroup p hp_odd × ZMod M,
            markovKernel1D p M hp_odd hcoppM (u, n) y * ‖indF y - indF (u, n)‖ ^ 2) ≤
          ((6 : ℝ) / (N : ℝ)) * (F.card : ℝ) := by
        intro u
        -- Split `markovKernel1D = kD + kR` cleanly!
        have hQ_split : ∀ (n : ZMod M),
            (∑ y : perronSubgroup p hp_odd × ZMod M,
              markovKernel1D p M hp_odd hcoppM (u, n) y * ‖indF y - indF (u, n)‖ ^ 2) =
            (((p : ℝ) / ((p : ℝ) + 1)) * (perronWeight p hp_odd (unitTwo p hp_odd * u.1) / perronWeight p hp_odd u.1)) *
              (if (eD n ∈ F) ≠ (n ∈ F) then (1 : ℝ) else 0) +
            (if u.1 = trigUnit p hp_odd then
              ((1 : ℝ) / ((p : ℝ) + 1)) *
                ((∑ w : perronSubgroup p hp_odd, perronWeight p hp_odd w.1) / perronWeight p hp_odd u.1)
            else 0) * (if (eR n ∈ F) ≠ (n ∈ F) then (1 : ℝ) else 0) := by
          intro n
          unfold markovKernel1D
          simp_rw [add_mul, Finset.sum_add_distrib]
          congr 1
          · let yD : perronSubgroup p hp_odd × ZMod M :=
              (⟨unitTwo p hp_odd * u.1, perronSubgroup_mul_mem_b17 hp_odd u⟩, 2 * n)
            rw [Finset.sum_eq_single yD]
            · simp only [yD, and_self, ↓reduceIte]
              congr 1; dsimp only [indF, eD]
              by_cases h1 : 2 * n ∈ F <;> by_cases h2 : n ∈ F <;> simp [h1, h2]
            · intro y _ hy
              have hne : ¬ (y.1.1 = unitTwo p hp_odd * u.1 ∧ y.2 = 2 * n) := by
                rintro ⟨h1, h2⟩; apply hy; exact Prod.ext (Subtype.ext h1) h2
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · by_cases hu : u.1 = trigUnit p hp_odd
            · simp only [hu, true_and, ↓reduceIte]
              rw [Fintype.sum_prod_type]
              have hinner : ∀ w : perronSubgroup p hp_odd,
                  (∑ m : ZMod M, (if m = eR n then
                    ((1 : ℝ) / ((p : ℝ) + 1)) * (perronWeight p hp_odd w.1 / perronWeight p hp_odd (trigUnit p hp_odd))
                  else 0) * ‖indF (w, m) - indF (u, n)‖ ^ 2) =
                  (((1 : ℝ) / ((p : ℝ) + 1)) * (perronWeight p hp_odd w.1 / perronWeight p hp_odd (trigUnit p hp_odd))) *
                    (if (eR n ∈ F) ≠ (n ∈ F) then (1 : ℝ) else 0) := by
                intro w
                rw [Finset.sum_eq_single (eR n)]
                · simp only [↓reduceIte]
                  congr 1; dsimp only [indF]
                  by_cases h1 : eR n ∈ F <;> by_cases h2 : n ∈ F <;> simp [h1, h2]
                · intro m _ hm; simp [hm]
                · intro h; exact absurd (Finset.mem_univ _) h
              simp_rw [show ∀ (w : perronSubgroup p hp_odd) (m : ZMod M),
                (if m = (((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * n - 1) then
                  ((1 : ℝ) / ((p : ℝ) + 1)) * (perronWeight p hp_odd w.1 / perronWeight p hp_odd (trigUnit p hp_odd)) else 0) =
                (if m = eR n then ((1 : ℝ) / ((p : ℝ) + 1)) * (perronWeight p hp_odd w.1 / perronWeight p hp_odd (trigUnit p hp_odd)) else 0)
                from fun _ _ => rfl]
              simp_rw [hinner, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div]
            · simp [hu]
        simp_rw [hQ_split, Finset.sum_add_distrib, ← Finset.mul_sum]
        set wD : ℝ := ((p : ℝ) / ((p : ℝ) + 1)) * (perronWeight p hp_odd (unitTwo p hp_odd * u.1) / perronWeight p hp_odd u.1)
        set wR : ℝ := if u.1 = trigUnit p hp_odd then
          ((1 : ℝ) / ((p : ℝ) + 1)) * ((∑ w : perronSubgroup p hp_odd, perronWeight p hp_odd w.1) / perronWeight p hp_odd u.1)
        else 0
        have hwD_nn : 0 ≤ wD := by
          dsimp only [wD]
          have h1 : 0 < perronWeight p hp_odd (unitTwo p hp_odd * u.1) :=
            perronWeight_pos_b17 hp_odd ⟨unitTwo p hp_odd * u.1, perronSubgroup_mul_mem_b17 hp_odd u⟩
          have h2 : 0 < perronWeight p hp_odd u.1 := perronWeight_pos_b17 hp_odd u
          positivity
        have hwR_nn : 0 ≤ wR := by
          dsimp only [wR]
          by_cases hu : u.1 = trigUnit p hp_odd
          · simp only [hu, ↓reduceIte]
            have h1 : 0 < ∑ w : perronSubgroup p hp_odd, perronWeight p hp_odd w.1 :=
              Finset.sum_pos (fun w _ => perronWeight_pos_b17 hp_odd w) (perronSubgroup_univ_nonempty_b17 hp_odd)
            have h2 : 0 < perronWeight p hp_odd (trigUnit p hp_odd) := hu ▸ perronWeight_pos_b17 hp_odd u
            positivity
          · simp only [hu, ↓reduceIte]; exact le_refl 0
        have hw_sum : wD + wR = 1 := by
          have heig := perronWeight_eig_b17 hp_odd u
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
          have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by linarith
          have hvu : perronWeight p hp_odd u.1 ≠ 0 := ne_of_gt (perronWeight_pos_b17 hp_odd u)
          dsimp only [wD, wR]
          by_cases hu : u.1 = trigUnit p hp_odd
          · simp only [hu, ↓reduceIte] at heig ⊢
            rw [hu] at hvu
            field_simp [ne_of_gt hp_pos, ne_of_gt hp1_pos, hvu] at heig ⊢; linarith
          · simp only [hu, ↓reduceIte, add_zero] at heig ⊢
            field_simp [ne_of_gt hp_pos, ne_of_gt hp1_pos, hvu] at heig ⊢; linarith
        have hsumD_eq : ∑ n : ZMod M, (if (eD n ∈ F) ≠ (n ∈ F) then (1 : ℝ) else 0) =
            ((Finset.univ.filter (fun n : ZMod M => (eD n ∈ F) ≠ (n ∈ F))).card : ℝ) := by
          rw [Finset.sum_boole]
        have hsumR_eq : ∑ n : ZMod M, (if (eR n ∈ F) ≠ (n ∈ F) then (1 : ℝ) else 0) =
            ((Finset.univ.filter (fun n : ZMod M => (eR n ∈ F) ≠ (n ∈ F))).card : ℝ) := by
          rw [Finset.sum_boole]
        have hD_le : ((Finset.univ.filter (fun n : ZMod M => (eD n ∈ F) ≠ (n ∈ F))).card : ℝ) ≤
            ((6 : ℝ) / (N : ℝ)) * (F.card : ℝ) := by
          have h1 : (N : ℝ) * ((Finset.univ.filter (fun n : ZMod M => (eD n ∈ F) ≠ (n ∈ F))).card : ℝ) ≤
              2 * (F.card : ℝ) := by exact_mod_cast hD_bd
          have hF_nn : (0 : ℝ) ≤ (F.card : ℝ) := Nat.cast_nonneg _
          rw [div_mul_eq_mul_div, le_div_iff₀ hNR_pos]; nlinarith
        have hR_le : ((Finset.univ.filter (fun n : ZMod M => (eR n ∈ F) ≠ (n ∈ F))).card : ℝ) ≤
            ((6 : ℝ) / (N : ℝ)) * (F.card : ℝ) := by
          have h1 : (N : ℝ) * ((Finset.univ.filter (fun n : ZMod M => (eR n ∈ F) ≠ (n ∈ F))).card : ℝ) ≤
              6 * (F.card : ℝ) := by exact_mod_cast hR_bd
          rw [div_mul_eq_mul_div, le_div_iff₀ hNR_pos]; linarith
        rw [hsumD_eq, hsumR_eq]
        calc wD * ((Finset.univ.filter (fun n : ZMod M => (eD n ∈ F) ≠ (n ∈ F))).card : ℝ) +
                wR * ((Finset.univ.filter (fun n : ZMod M => (eR n ∈ F) ≠ (n ∈ F))).card : ℝ)
            ≤ wD * (((6 : ℝ) / (N : ℝ)) * (F.card : ℝ)) + wR * (((6 : ℝ) / (N : ℝ)) * (F.card : ℝ)) :=
                add_le_add (mul_le_mul_of_nonneg_left hD_le hwD_nn) (mul_le_mul_of_nonneg_left hR_le hwR_nn)
          _ = (wD + wR) * (((6 : ℝ) / (N : ℝ)) * (F.card : ℝ)) := by ring
          _ = ((6 : ℝ) / (N : ℝ)) * (F.card : ℝ) := by rw [hw_sum, one_mul]
      unfold l2PiSqNorm1D stationaryProb1D
      calc ∑ x : perronSubgroup p hp_odd × ZMod M,
              stationaryUnitProb p hp_odd x.1 / (M : ℝ) * ‖markovOp1D p M hp_odd hcoppM g x - g x‖ ^ 2
          ≤ ∑ x : perronSubgroup p hp_odd × ZMod M,
              stationaryUnitProb p hp_odd x.1 / (M : ℝ) *
                ∑ y : perronSubgroup p hp_odd × ZMod M,
                  markovKernel1D p M hp_odd hcoppM x y * ‖indF y - indF x‖ ^ 2 :=
              Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hjensen x)
                (div_nonneg (stationaryUnitProb_pos_b17 hp_odd x.1).le hMR_pos.le)
        _ = ∑ u : perronSubgroup p hp_odd, (stationaryUnitProb p hp_odd u / (M : ℝ)) *
              ∑ n : ZMod M, ∑ y : perronSubgroup p hp_odd × ZMod M,
                markovKernel1D p M hp_odd hcoppM (u, n) y * ‖indF y - indF (u, n)‖ ^ 2 := by
              rw [Fintype.sum_prod_type]
              apply Finset.sum_congr rfl; intro u _; dsimp only; rw [← Finset.mul_sum]
        _ ≤ ∑ u : perronSubgroup p hp_odd, (stationaryUnitProb p hp_odd u / (M : ℝ)) *
              (((6 : ℝ) / (N : ℝ)) * (F.card : ℝ)) :=
              Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hsum_u u)
                (div_nonneg (stationaryUnitProb_pos_b17 hp_odd u).le hMR_pos.le)
        _ = ((6 : ℝ) / (N : ℝ)) * ((F.card : ℝ) / (M : ℝ)) := by
              rw [← Finset.sum_mul, ← Finset.sum_div, stationaryUnitProb_sum_b17 hp_odd]; ring
        _ = (12 / (N : ℝ)) * ((F.card : ℝ) / (2 * (M : ℝ))) := by ring
        _ ≤ (12 / (N : ℝ)) * l2PiSqNorm1D p M hp_odd g :=
              mul_le_mul_of_nonneg_left hg_sq_ge (by positivity)
    have h1step_norm : l2PiNorm1D p M hp_odd (fun x => markovOp1D p M hp_odd hcoppM g x - g x) ≤
        Real.sqrt (12 / (N : ℝ)) * l2PiNorm1D p M hp_odd g := by
      unfold l2PiNorm1D
      rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 12 / (N : ℝ))]
      exact Real.sqrt_le_sqrt h1step_sq
    have htele := markov_l2_kstep_telescope_b17 (markovKernel1D p M hp_odd hcoppM)
      (stationaryProb1D p M hp_odd) hQ1_nn hQ1_row hπ1_nn hQ1_stat k g
    have hrev := weighted_l2_sub_ge_b17 (stationaryProb1D p M hp_odd) hπ1_nn
      (fun x => (markovOp1D p M hp_odd hcoppM)^[k] g x) g
    refine ⟨g, hg_zm, hg_norm_pos, ?_⟩
    have hk_le : l2PiNorm1D p M hp_odd (fun x => (markovOp1D p M hp_odd hcoppM)^[k] g x - g x) ≤
        ε * l2PiNorm1D p M hp_odd g := by
      calc l2PiNorm1D p M hp_odd (fun x => (markovOp1D p M hp_odd hcoppM)^[k] g x - g x)
          ≤ (k : ℝ) * l2PiNorm1D p M hp_odd (fun x => markovOp1D p M hp_odd hcoppM g x - g x) := htele
        _ ≤ (k : ℝ) * (Real.sqrt (12 / (N : ℝ)) * l2PiNorm1D p M hp_odd g) :=
              mul_le_mul_of_nonneg_left h1step_norm (Nat.cast_nonneg k)
        _ = ((k : ℝ) * Real.sqrt (12 / (N : ℝ))) * l2PiNorm1D p M hp_odd g := by ring
        _ ≤ ε * l2PiNorm1D p M hp_odd g := mul_le_mul_of_nonneg_right hN_err hg_norm_pos.le
    unfold l2PiNorm1D l2PiSqNorm1D at hk_le ⊢
    linarith
  refine ⟨hMain, ?_⟩
  intro k θ hθ hUnif
  set ε : ℝ := (1 - θ) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨M0, hM0⟩ := hMain k ε hε_pos
  -- Pick explicit `M := (max 2 M0) * (2 * p) + 1 ≥ max 2 M0`, which is ALWAYS coprime to `2 * p`!
  set M : ℕ := (max 2 M0) * (2 * p) + 1
  have hM_ge2 : 2 ≤ M := by dsimp only [M]; have : 2 ≤ max 2 M0 := le_max_left 2 M0; nlinarith
  have hM_geM0 : M0 ≤ M := by dsimp only [M]; have : M0 ≤ max 2 M0 := le_max_right 2 M0; nlinarith
  have hcopM : Nat.Coprime M (2 * p) := by
    dsimp only [M]
    rw [add_comm]
    exact (Nat.coprime_add_mul_right_left 1 (2 * p) (max 2 M0)).mpr (Nat.coprime_one_left _)
  have : NeZero M := ⟨by omega⟩
  obtain ⟨g, hg_zm, hg_pos, hg_ge⟩ := hM0 M hM_geM0 hcopM
  have hg_le := hUnif M hM_ge2 hcopM g hg_zm
  have hcontr : (1 - ε) * l2PiNorm1D p M hp_odd g ≤ θ * l2PiNorm1D p M hp_odd g := le_trans hg_ge hg_le
  have h1 : 1 - ε ≤ θ := le_of_mul_le_mul_right hcontr hg_pos
  dsimp only [ε] at h1
  linarith

/-! ## §3 (`[JV3A]`): Universal `(-1/(p - 2))`-Cycle Perron Submatrix Law & Infinite Mersenne Exactness Dichotomy -/

/-- **§3 (`[JV3A]`): Universal `(-1/(p - 2))`-Cycle Perron Submatrix Law, Exact Two-Sided Analytic Bounds,
& Infinite Mersenne `M = 2^L - 1` Exactness Dichotomy**.
1. **Complete Spectral Theory of `B_{p, L}` (`∀ p ≥ 2, ∀ L ≥ 2`)**:
   - Exact characteristic equation: `lam : ℂ` is an eigenvalue of `B_{p, L}` iff `lam ^ L - (1/p) lam ^ (L - 1) = 1`;
   - Unique Perron root `lamStar ∈ (1, (p + 1)/p)` of `cycleCharPoly p L r = 0`, with strictly positive eigenvector
     `v*` (`B_{p, L} v* = lamStar • v*`), dominating EVERY complex eigenvalue `μ` (`‖μ‖ ≤ lamStar`);
   - **Exact Two-Sided Analytic Bounds**: `((p + 1)/p)^(1/L) < lamStar < (p/(p - 1))^(1/L)`;
   - **Exact `L = 2` Closed Form**: `lamStar = (1 + √(1 + 4 p²)) / (2 p)`;
   - **Strict Monotonicity in `L`**: `2 ≤ L₁ < L₂ ⇒ lamStar(p, L₂) < lamStar(p, L₁)`!
2. **Universal `(-1/(p - 2))`-Cycle Submatrix Embedding & Collatz–Wielandt Domination (`∀ p ≥ 3, ∀ M ≥ 3, gcd(M, 2p(p-2)) = 1`)**:
   - On the `⟨2⟩`-orbit `O*` (exact size `L = ord_M(2) ≥ 2`) of the unique `r_p`-fixed point `n* = -(p - 2)⁻¹`,
     `orbitRestrictedScalarOp` dominates `cycleSubmatrixOpReal` entrywise, hence for EVERY `k : ℕ`,
     `((orbitRestrictedScalarOp)^[k] v*) j ≥ lamStar ^ k * v* j`;
   - Exact equality `orbitRestrictedScalarOp = cycleSubmatrixOpReal` iff
     `∀ j ∈ {1..L-1}, ∀ k ∈ {0..L-1}, (2 ^ (j + 1) + (p - 2) : ZMod M) ≠ (p : ZMod M) * 2 ^ k`!
3. **Infinite Mersenne `M = 2^L - 1` Exactness Dichotomy**:
   - **`p = 3`**: For EVERY `L ≥ 3`, `(j, k) = (L - 2, L - 1)` ALWAYS gives an extra edge `2^{L - 1} + 1 ≡ 3 · 2^{L - 1} (mod 2^L - 1)`;
   - **`p = 5`**: For EVERY `L ≥ 3` with `Nat.Coprime (2 ^ L - 1) 15`, ZERO extra edges (`C_{5, 2^L - 1}(1)|_{O*} = B_{5, L}` identically!);
   - **`p = 7`**: For EVERY `L ≥ 2` with `Nat.Coprime (2 ^ L - 1) 70`, ZERO extra edges (`C_{7, 2^L - 1}(1)|_{O*} = B_{7, L}` identically!)! -/
theorem universal_fixed_point_cycle_perron_law_and_mersenne_exactness_dichotomy :
    (∀ (p L : ℕ) [NeZero L], 2 ≤ p → 2 ≤ L →
      (∀ lam : ℂ,
        (∃ v : Fin L → ℂ, (∃ j, v j ≠ 0) ∧ ∀ j, cycleSubmatrixOp p L v j = lam * v j) ↔
          lam ^ L - ((1 : ℂ) / (p : ℂ)) * lam ^ (L - 1) = 1) ∧
      ∃! lamStar : ℝ, 1 < lamStar ∧ cycleCharPoly p L lamStar = 0 ∧
        lamStar < ((p : ℝ) + 1) / (p : ℝ) ∧
        (((p : ℝ) + 1) / (p : ℝ)) ^ ((1 : ℝ) / (L : ℝ)) < lamStar ∧
        lamStar < ((p : ℝ) / ((p : ℝ) - 1)) ^ ((1 : ℝ) / (L : ℝ)) ∧
        (∃ v : Fin L → ℝ, (∀ j, 0 < v j) ∧ ∀ j, cycleSubmatrixOpReal p L v j = lamStar * v j) ∧
        (∀ (μ : ℂ) (w : Fin L → ℂ), (∃ j, w j ≠ 0) → (∀ j, cycleSubmatrixOp p L w j = μ * w j) →
          ‖μ‖ ≤ lamStar) ∧
        (L = 2 → lamStar = (1 + Real.sqrt (1 + 4 * (p : ℝ) ^ 2)) / (2 * (p : ℝ)))) ∧
    (∀ (p L1 L2 : ℕ) (lam1 lam2 : ℝ), 2 ≤ p → 2 ≤ L1 → L1 < L2 →
      1 < lam1 → cycleCharPoly p L1 lam1 = 0 →
      1 < lam2 → cycleCharPoly p L2 lam2 = 0 → lam2 < lam1) ∧
    (∀ (p M : ℕ) [NeZero M], 3 ≤ p → 3 ≤ M →
      ∀ (hcop2M : Nat.Coprime 2 M) (hcoppM : Nat.Coprime p M) (hcoppm2M : Nat.Coprime (p - 2) M),
      let L : ℕ := orderOf (ZMod.unitOfCoprime 2 hcop2M)
      have : NeZero L := ⟨Nat.ne_of_gt (orderOf_pos_iff.mpr (isOfFinOrder_of_finite _))⟩
      2 ≤ L ∧
      (∀ (f : Fin L → ℝ), (∀ j, 0 ≤ f j) → ∀ j,
        cycleSubmatrixOpReal p L f j ≤ orbitRestrictedScalarOp p M hcop2M hcoppM hcoppm2M f j) ∧
      (∀ (lamStar : ℝ), 1 < lamStar → cycleCharPoly p L lamStar = 0 →
        ∃ v : Fin L → ℝ, (∀ j, 0 < v j) ∧ ∀ (k : ℕ) (j : Fin L),
          lamStar ^ k * v j ≤ ((orbitRestrictedScalarOp p M hcop2M hcoppM hcoppm2M)^[k] v) j) ∧
      ((∀ f j, orbitRestrictedScalarOp p M hcop2M hcoppM hcoppm2M f j = cycleSubmatrixOpReal p L f j) ↔
        ∀ (j k : ℕ), 1 ≤ j → j < L → k < L →
          ((2 : ZMod M) ^ (j + 1) + ((p - 2 : ℕ) : ZMod M)) ≠ (p : ZMod M) * (2 : ZMod M) ^ k)) ∧
    ((∀ L : ℕ, 3 ≤ L →
        ((2 : ZMod (2 ^ L - 1)) ^ ((L - 2) + 1) + ((3 - 2 : ℕ) : ZMod (2 ^ L - 1))) =
          (3 : ZMod (2 ^ L - 1)) * (2 : ZMod (2 ^ L - 1)) ^ (L - 1)) ∧
     (∀ L : ℕ, 3 ≤ L → Nat.Coprime (2 ^ L - 1) 15 →
        ∀ (j k : ℕ), 1 ≤ j → j < L → k < L →
          ((2 : ZMod (2 ^ L - 1)) ^ (j + 1) + ((5 - 2 : ℕ) : ZMod (2 ^ L - 1))) ≠
            (5 : ZMod (2 ^ L - 1)) * (2 : ZMod (2 ^ L - 1)) ^ k) ∧
     (∀ L : ℕ, 2 ≤ L → Nat.Coprime (2 ^ L - 1) 70 →
        ∀ (j k : ℕ), 1 ≤ j → j < L → k < L →
          ((2 : ZMod (2 ^ L - 1)) ^ (j + 1) + ((7 - 2 : ℕ) : ZMod (2 ^ L - 1))) ≠
            (7 : ZMod (2 ^ L - 1)) * (2 : ZMod (2 ^ L - 1)) ^ k)) := by
  -- Helper: strict monotonicity of `cycleCharPoly p L` on `[1, ∞)` for `2 ≤ p, 2 ≤ L`!
  have hMono_poly : ∀ (p L : ℕ), 2 ≤ p → 2 ≤ L →
      ∀ {x y : ℝ}, 1 ≤ x → x < y → cycleCharPoly p L x < cycleCharPoly p L y := by
    intro p L hp2 hL2 x y hx1 hxy
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have hfac : ∀ r : ℝ, cycleCharPoly p L r = r ^ (L - 1) * (r - 1 / (p : ℝ)) - 1 := fun r => by
      unfold cycleCharPoly
      have hpow : r ^ L = r ^ (L - 1) * r := by rw [← pow_succ, show L - 1 + 1 = L by omega]
      rw [hpow]; ring
    rw [hfac x, hfac y]
    have hx_pos : 0 < x := by linarith
    have hpow_lt : x ^ (L - 1) < y ^ (L - 1) := pow_lt_pow_left₀ hxy hx_pos.le (by omega)
    have h1p_lt1 : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hsub_pos : 0 < x - 1 / (p : ℝ) := by linarith
    have hsub_lt : x - 1 / (p : ℝ) < y - 1 / (p : ℝ) := by linarith
    have hmul := mul_lt_mul'' hpow_lt hsub_lt (pow_nonneg hx_pos.le _) hsub_pos.le
    linarith
  -- Part 1: Complete spectral theory of `B_{p, L}`!
  have hPart1 : ∀ (p L : ℕ) [NeZero L], 2 ≤ p → 2 ≤ L →
      (∀ lam : ℂ,
        (∃ v : Fin L → ℂ, (∃ j, v j ≠ 0) ∧ ∀ j, cycleSubmatrixOp p L v j = lam * v j) ↔
          lam ^ L - ((1 : ℂ) / (p : ℂ)) * lam ^ (L - 1) = 1) ∧
      ∃! lamStar : ℝ, 1 < lamStar ∧ cycleCharPoly p L lamStar = 0 ∧
        lamStar < ((p : ℝ) + 1) / (p : ℝ) ∧
        (((p : ℝ) + 1) / (p : ℝ)) ^ ((1 : ℝ) / (L : ℝ)) < lamStar ∧
        lamStar < ((p : ℝ) / ((p : ℝ) - 1)) ^ ((1 : ℝ) / (L : ℝ)) ∧
        (∃ v : Fin L → ℝ, (∀ j, 0 < v j) ∧ ∀ j, cycleSubmatrixOpReal p L v j = lamStar * v j) ∧
        (∀ (μ : ℂ) (w : Fin L → ℂ), (∃ j, w j ≠ 0) → (∀ j, cycleSubmatrixOp p L w j = μ * w j) →
          ‖μ‖ ≤ lamStar) ∧
        (L = 2 → lamStar = (1 + Real.sqrt (1 + 4 * (p : ℝ) ^ 2)) / (2 * (p : ℝ))) := by
    intro p L _ hp2 hL2
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hLR : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
    have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
    have hChar : ∀ lam : ℂ,
        (∃ v : Fin L → ℂ, (∃ j, v j ≠ 0) ∧ ∀ j, cycleSubmatrixOp p L v j = lam * v j) ↔
          lam ^ L - ((1 : ℂ) / (p : ℂ)) * lam ^ (L - 1) = 1 := by
      intro lam
      constructor
      · rintro ⟨v, ⟨j0, hj0⟩, heig⟩
        have hstep : ∀ m : ℕ, (hm : 1 ≤ m) → (hlt : m < L) →
            v ⟨m, hlt⟩ = lam ^ (m - 1) * v ⟨1, by omega⟩ := by
          intro m hm; induction m with
          | zero => omega
          | succ m ih =>
            intro hlt
            by_cases hm0 : m = 0
            · subst hm0; simp
            · have he := heig ⟨m, by omega⟩
              unfold cycleSubmatrixOp at he
              have hm_ne0 : m ≠ 0 := hm0
              simp only [hm_ne0, ↓reduceIte, add_zero] at he
              have hmod : (m + 1) % L = m + 1 := Nat.mod_eq_of_lt hlt
              have hidx : (⟨(m + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨m + 1, hlt⟩ := Fin.ext hmod
              rw [hidx, ih (by omega) (by omega)] at he
              rw [he, show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ', mul_assoc]
        have hv0 : v ⟨0, by omega⟩ = lam ^ (L - 1) * v ⟨1, by omega⟩ := by
          have he := heig ⟨L - 1, by omega⟩
          unfold cycleSubmatrixOp at he
          have hne0 : L - 1 ≠ 0 := by omega
          simp only [hne0, ↓reduceIte, add_zero] at he
          have hmod : (L - 1 + 1) % L = 0 := by rw [show L - 1 + 1 = L by omega, Nat.mod_self]
          have hidx : (⟨(L - 1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, by omega⟩ := Fin.ext hmod
          rw [hidx, hstep (L - 1) (by omega) (by omega)] at he
          rw [he, ← mul_assoc, ← pow_succ', show L - 1 - 1 + 1 = L - 1 by omega]
        have hv1_ne : v ⟨1, by omega⟩ ≠ 0 := by
          intro h0
          apply hj0
          by_cases hj : j0.val = 0
          · have : j0 = ⟨0, by omega⟩ := Fin.ext hj
            rw [this, hv0, h0, mul_zero]
          · have : j0 = ⟨j0.val, j0.isLt⟩ := rfl
            rw [this, hstep j0.val (by omega) j0.isLt, h0, mul_zero]
        have he0 := heig ⟨0, by omega⟩
        unfold cycleSubmatrixOp at he0
        simp only [↓reduceIte] at he0
        have hmod : (0 + 1) % L = 1 := Nat.mod_eq_of_lt (by omega)
        have hidx : (⟨(0 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨1, by omega⟩ := Fin.ext hmod
        rw [hidx, hv0] at he0
        apply mul_right_cancel₀ hv1_ne
        rw [one_mul]
        have hpowL : lam * (lam ^ (L - 1) * v ⟨1, by omega⟩) = lam ^ L * v ⟨1, by omega⟩ := by
          rw [← mul_assoc, ← pow_succ', show L - 1 + 1 = L by omega]
        rw [hpowL] at he0
        linear_combination -he0
      · intro hpoly
        let v : Fin L → ℂ := fun j => if j.val = 0 then lam ^ (L - 1) else lam ^ (j.val - 1)
        refine ⟨v, ⟨⟨1, by omega⟩, by dsimp only [v]; simp⟩, fun j => ?_⟩
        unfold cycleSubmatrixOp
        by_cases hj0 : j.val = 0
        · simp only [hj0, ↓reduceIte]
          have hmod : (0 + 1) % L = 1 := Nat.mod_eq_of_lt (by omega)
          dsimp only [v]
          simp only [hj0, hmod, ↓reduceIte]
          have h1ne0 : (1 : ℕ) ≠ 0 := by decide
          simp only [h1ne0, ↓reduceIte, Nat.sub_self, pow_zero]
          have hL : lam * lam ^ (L - 1) = lam ^ L := by
            rw [← pow_succ', show L - 1 + 1 = L by omega]
          rw [hL]; linear_combination -hpoly
        · simp only [hj0, ↓reduceIte, add_zero]
          dsimp only [v]
          simp only [hj0, ↓reduceIte]
          by_cases hlast : j.val = L - 1
          · have hmod : (j.val + 1) % L = 0 := by rw [hlast, show L - 1 + 1 = L by omega, Nat.mod_self]
            simp only [hmod, ↓reduceIte]
            rw [hlast, ← pow_succ', show L - 1 - 1 + 1 = L - 1 by omega]
          · have hlt : j.val + 1 < L := by omega
            have hmod : (j.val + 1) % L = j.val + 1 := Nat.mod_eq_of_lt hlt
            have hne0 : j.val + 1 ≠ 0 := by omega
            simp only [hmod, hne0, ↓reduceIte]
            rw [show j.val + 1 - 1 = (j.val - 1) + 1 by omega, pow_succ']
    -- Existence & uniqueness of Perron root `lamStar ∈ (1, (p + 1) / p)` via `intermediate_value_Icc`!
    have hcont : Continuous (cycleCharPoly p L) := by
      unfold cycleCharPoly; fun_prop
    have hf1 : cycleCharPoly p L 1 < 0 := by
      unfold cycleCharPoly; simp only [one_pow, mul_one]
      have : (0 : ℝ) < 1 / (p : ℝ) := by positivity
      linarith
    have hfp1 : 0 < cycleCharPoly p L (((p : ℝ) + 1) / (p : ℝ)) := by
      unfold cycleCharPoly
      have hfac : (((p : ℝ) + 1) / (p : ℝ)) ^ L - (1 / (p : ℝ)) * (((p : ℝ) + 1) / (p : ℝ)) ^ (L - 1) - 1 =
          (((p : ℝ) + 1) / (p : ℝ)) ^ (L - 1) - 1 := by
        have hpow : (((p : ℝ) + 1) / (p : ℝ)) ^ L = (((p : ℝ) + 1) / (p : ℝ)) ^ (L - 1) * (((p : ℝ) + 1) / (p : ℝ)) := by
          rw [← pow_succ, show L - 1 + 1 = L by omega]
        rw [hpow]; field_simp [ne_of_gt hp_pos]; ring
      rw [hfac]
      have hgt1 : (1 : ℝ) < ((p : ℝ) + 1) / (p : ℝ) := by rw [one_lt_div hp_pos]; linarith
      have hpow_gt1 : (1 : ℝ) < (((p : ℝ) + 1) / (p : ℝ)) ^ (L - 1) := by
        calc (1 : ℝ) = 1 ^ (L - 1) := (one_pow _).symm
          _ < (((p : ℝ) + 1) / (p : ℝ)) ^ (L - 1) := pow_lt_pow_left₀ hgt1 (by norm_num) (by omega)
      linarith
    have hle_end : (1 : ℝ) ≤ ((p : ℝ) + 1) / (p : ℝ) := by rw [le_div_iff₀ hp_pos]; linarith
    have h0_mem : (0 : ℝ) ∈ Set.Icc (cycleCharPoly p L 1) (cycleCharPoly p L (((p : ℝ) + 1) / (p : ℝ))) :=
      ⟨hf1.le, hfp1.le⟩
    obtain ⟨lamStar, ⟨hge1, hle_p1⟩, hroot⟩ :=
      intermediate_value_Icc hle_end hcont.continuousOn h0_mem
    have hgt1 : 1 < lamStar := lt_of_le_of_ne hge1 fun heq => by rw [← heq] at hroot; linarith
    have hlt_p1 : lamStar < ((p : ℝ) + 1) / (p : ℝ) := lt_of_le_of_ne hle_p1 fun heq => by rw [heq] at hroot; linarith
    -- Exact two-sided analytic bounds: `((p + 1) / p)^(1 / L) < lamStar < (p / (p - 1))^(1 / L)`!
    have hlo_lt : (((p : ℝ) + 1) / (p : ℝ)) ^ ((1 : ℝ) / (L : ℝ)) < lamStar := by
      set r : ℝ := (((p : ℝ) + 1) / (p : ℝ)) ^ ((1 : ℝ) / (L : ℝ))
      have hbase_gt1 : (1 : ℝ) < ((p : ℝ) + 1) / (p : ℝ) := by rw [one_lt_div hp_pos]; linarith
      have hr_gt1 : 1 < r := Real.one_lt_rpow hbase_gt1 (by positivity)
      have hr_pow : r ^ L = ((p : ℝ) + 1) / (p : ℝ) := by
        dsimp only [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          one_div_mul_cancel (ne_of_gt hL_pos), Real.rpow_one]
      have hr_lt_base : r < ((p : ℝ) + 1) / (p : ℝ) := by
        dsimp only [r]
        calc (((p : ℝ) + 1) / (p : ℝ)) ^ ((1 : ℝ) / (L : ℝ))
            < (((p : ℝ) + 1) / (p : ℝ)) ^ (1 : ℝ) :=
              Real.rpow_lt_rpow_of_exponent_lt hbase_gt1 (by rw [div_lt_one hL_pos]; linarith)
          _ = ((p : ℝ) + 1) / (p : ℝ) := Real.rpow_one _
      have hfr_neg : cycleCharPoly p L r < 0 := by
        unfold cycleCharPoly
        have hr_ne : r ≠ 0 := by linarith
        have hpow_m1 : r ^ (L - 1) = r ^ L / r := by
          rw [eq_div_iff hr_ne, ← pow_succ, show L - 1 + 1 = L by omega]
        rw [hpow_m1, hr_pow]
        have h1 : (p : ℝ) * r < (p : ℝ) + 1 := by
          have := mul_lt_mul_of_pos_left hr_lt_base hp_pos
          rwa [mul_div_cancel₀ _ (ne_of_gt hp_pos)] at this
        have h2 : (1 : ℝ) < ((p : ℝ) + 1) / ((p : ℝ) * r) := by
          rw [one_lt_div (by positivity)]; exact h1
        have h3 : ((p : ℝ) + 1) / (p : ℝ) - 1 / (p : ℝ) * (((p : ℝ) + 1) / (p : ℝ) / r) - 1 =
            (1 / (p : ℝ)) * (1 - ((p : ℝ) + 1) / ((p : ℝ) * r)) := by
          field_simp [ne_of_gt hp_pos, hr_ne]; ring
        rw [h3]
        exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
      by_contra hge
      have hle : lamStar ≤ r := le_of_not_gt hge
      rcases eq_or_lt_of_le hle with rfl | hlt
      · linarith
      · have := hMono_poly p L hp2 hL2 hgt1.le hlt
        linarith
    have hhi_gt : lamStar < ((p : ℝ) / ((p : ℝ) - 1)) ^ ((1 : ℝ) / (L : ℝ)) := by
      set r : ℝ := ((p : ℝ) / ((p : ℝ) - 1)) ^ ((1 : ℝ) / (L : ℝ))
      have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hbase_gt1 : (1 : ℝ) < (p : ℝ) / ((p : ℝ) - 1) := by rw [one_lt_div hpm1_pos]; linarith
      have hr_gt1 : 1 < r := Real.one_lt_rpow hbase_gt1 (by positivity)
      have hr_pow : r ^ L = (p : ℝ) / ((p : ℝ) - 1) := by
        dsimp only [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          one_div_mul_cancel (ne_of_gt hL_pos), Real.rpow_one]
      have hfr_pos : 0 < cycleCharPoly p L r := by
        unfold cycleCharPoly
        have hr_ne : r ≠ 0 := by linarith
        have hpow_m1 : r ^ (L - 1) = r ^ L / r := by
          rw [eq_div_iff hr_ne, ← pow_succ, show L - 1 + 1 = L by omega]
        rw [hpow_m1, hr_pow]
        have hrew : (p : ℝ) / ((p : ℝ) - 1) - 1 / (p : ℝ) * ((p : ℝ) / ((p : ℝ) - 1) / r) - 1 =
            (r - 1) / (((p : ℝ) - 1) * r) := by
          field_simp [ne_of_gt hp_pos, ne_of_gt hpm1_pos, hr_ne]; ring
        rw [hrew]
        exact div_pos (by linarith) (by positivity)
      by_contra hge
      have hle : r ≤ lamStar := le_of_not_gt hge
      rcases eq_or_lt_of_le hle with rfl | hlt
      · linarith
      · have := hMono_poly p L hp2 hL2 hr_gt1.le hlt
        linarith
    -- Strictly positive Perron eigenvector `v*` of `B_{p, L}`!
    have hPos_eig : ∃ v : Fin L → ℝ, (∀ j, 0 < v j) ∧ ∀ j, cycleSubmatrixOpReal p L v j = lamStar * v j := by
      let v : Fin L → ℝ := fun j => if j.val = 0 then lamStar ^ (L - 1) else lamStar ^ (j.val - 1)
      refine ⟨v, fun j => by dsimp only [v]; by_cases hj : j.val = 0 <;> simp only [hj, ↓reduceIte] <;> positivity, fun j => ?_⟩
      unfold cycleSubmatrixOpReal
      by_cases hj0 : j.val = 0
      · simp only [hj0, ↓reduceIte]
        have hmod : (0 + 1) % L = 1 := Nat.mod_eq_of_lt (by omega)
        dsimp only [v]
        simp only [hj0, hmod, ↓reduceIte]
        have h1ne0 : (1 : ℕ) ≠ 0 := by decide
        simp only [h1ne0, ↓reduceIte, Nat.sub_self, pow_zero]
        have hL : lamStar * lamStar ^ (L - 1) = lamStar ^ L := by
          rw [← pow_succ', show L - 1 + 1 = L by omega]
        unfold cycleCharPoly at hroot
        rw [hL]; linarith
      · simp only [hj0, ↓reduceIte, add_zero]
        dsimp only [v]
        simp only [hj0, ↓reduceIte]
        by_cases hlast : j.val = L - 1
        · have hmod : (j.val + 1) % L = 0 := by rw [hlast, show L - 1 + 1 = L by omega, Nat.mod_self]
          simp only [hmod, ↓reduceIte]
          rw [hlast, ← pow_succ', show L - 1 - 1 + 1 = L - 1 by omega]
        · have hlt : j.val + 1 < L := by omega
          have hmod : (j.val + 1) % L = j.val + 1 := Nat.mod_eq_of_lt hlt
          have hne0 : j.val + 1 ≠ 0 := by omega
          simp only [hmod, hne0, ↓reduceIte]
          rw [show j.val + 1 - 1 = (j.val - 1) + 1 by omega, pow_succ']
    -- Spectral dominance: every complex eigenvalue `μ` satisfies `‖μ‖ ≤ lamStar`!
    have hDom : ∀ (μ : ℂ) (w : Fin L → ℂ), (∃ j, w j ≠ 0) →
        (∀ j, cycleSubmatrixOp p L w j = μ * w j) → ‖μ‖ ≤ lamStar := by
      intro μ w hne heig
      have hpoly := (hChar μ).mp ⟨w, hne, heig⟩
      by_contra hgt
      have hlt : lamStar < ‖μ‖ := lt_of_not_ge hgt
      have h1_eq : (1 : ℝ) = ‖μ ^ L - ((1 : ℂ) / (p : ℂ)) * μ ^ (L - 1)‖ := by rw [hpoly, norm_one]
      have hrev : ‖μ ^ L‖ - ‖((1 : ℂ) / (p : ℂ)) * μ ^ (L - 1)‖ ≤ ‖μ ^ L - ((1 : ℂ) / (p : ℂ)) * μ ^ (L - 1)‖ :=
        norm_sub_norm_le _ _
      have hn1 : ‖μ ^ L‖ = ‖μ‖ ^ L := norm_pow μ L
      have hn2 : ‖((1 : ℂ) / (p : ℂ)) * μ ^ (L - 1)‖ = (1 / (p : ℝ)) * ‖μ‖ ^ (L - 1) := by
        rw [norm_mul, norm_div, norm_one, Complex.norm_natCast, norm_pow]
      have hmono := hMono_poly p L hp2 hL2 hgt1.le hlt
      unfold cycleCharPoly at hmono hroot
      linarith
    -- Exact `L = 2` closed form!
    have hL2_exact : L = 2 → lamStar = (1 + Real.sqrt (1 + 4 * (p : ℝ) ^ 2)) / (2 * (p : ℝ)) := by
      intro hEq2; subst hEq2
      unfold cycleCharPoly at hroot
      simp only [Nat.reduceSub, pow_one] at hroot
      have hquad : (2 * (p : ℝ) * lamStar - 1) ^ 2 = 1 + 4 * (p : ℝ) ^ 2 := by
        have h1 : (p : ℝ) * lamStar ^ 2 - lamStar - (p : ℝ) = 0 := by
          field_simp [ne_of_gt hp_pos] at hroot; linarith
        nlinarith
      have hpos_lhs : 0 ≤ 2 * (p : ℝ) * lamStar - 1 := by nlinarith
      have hsqrt : 2 * (p : ℝ) * lamStar - 1 = Real.sqrt (1 + 4 * (p : ℝ) ^ 2) := by
        rw [← Real.sqrt_sq hpos_lhs, hquad]
      field_simp [ne_of_gt hp_pos]; linarith
    refine ⟨hChar, lamStar, ⟨hgt1, hroot, hlt_p1, hlo_lt, hhi_gt, hPos_eig, hDom, hL2_exact⟩, ?_⟩
    rintro r ⟨hr1, hr_root, _⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hMono_poly p L hp2 hL2 hr1.le hlt; linarith
    · have := hMono_poly p L hp2 hL2 hgt1.le hgt; linarith
  -- Part 2: Strict monotonicity in `L`!
  have hPart2 : ∀ (p L1 L2 : ℕ) (lam1 lam2 : ℝ), 2 ≤ p → 2 ≤ L1 → L1 < L2 →
      1 < lam1 → cycleCharPoly p L1 lam1 = 0 →
      1 < lam2 → cycleCharPoly p L2 lam2 = 0 → lam2 < lam1 := by
    intro p L1 L2 lam1 lam2 hp2 hL1 hlt12 h1 hroot1 h2 hroot2
    have hval1 : 0 < cycleCharPoly p L2 lam1 := by
      unfold cycleCharPoly at hroot1 ⊢
      have hfac : lam1 ^ L2 - (1 / (p : ℝ)) * lam1 ^ (L2 - 1) =
          lam1 ^ (L2 - L1) * (lam1 ^ L1 - (1 / (p : ℝ)) * lam1 ^ (L1 - 1)) := by
        rw [mul_sub, ← pow_add, show L2 - L1 + L1 = L2 by omega,
          mul_left_comm, ← pow_add, show L2 - L1 + (L1 - 1) = L2 - 1 by omega]
      rw [hfac, show lam1 ^ L1 - (1 / (p : ℝ)) * lam1 ^ (L1 - 1) = 1 by linarith, mul_one]
      have hpow_gt1 : (1 : ℝ) < lam1 ^ (L2 - L1) := by
        calc (1 : ℝ) = 1 ^ (L2 - L1) := (one_pow _).symm
          _ < lam1 ^ (L2 - L1) := pow_lt_pow_left₀ h1 (by norm_num) (by omega)
      linarith
    by_contra hge
    have hle : lam1 ≤ lam2 := le_of_not_gt hge
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith
    · have := hMono_poly p L2 hp2 (by omega) h1.le hlt; linarith
  -- Part 3: Universal `(-1/(p - 2))`-cycle embedding, Collatz–Wielandt domination, & exact extra-edge criterion!
  have hPart3 : ∀ (p M : ℕ) [NeZero M], 3 ≤ p → 3 ≤ M →
      ∀ (hcop2M : Nat.Coprime 2 M) (hcoppM : Nat.Coprime p M) (hcoppm2M : Nat.Coprime (p - 2) M),
      let L : ℕ := orderOf (ZMod.unitOfCoprime 2 hcop2M)
      have : NeZero L := ⟨Nat.ne_of_gt (orderOf_pos_iff.mpr (isOfFinOrder_of_finite _))⟩
      2 ≤ L ∧
      (∀ (f : Fin L → ℝ), (∀ j, 0 ≤ f j) → ∀ j,
        cycleSubmatrixOpReal p L f j ≤ orbitRestrictedScalarOp p M hcop2M hcoppM hcoppm2M f j) ∧
      (∀ (lamStar : ℝ), 1 < lamStar → cycleCharPoly p L lamStar = 0 →
        ∃ v : Fin L → ℝ, (∀ j, 0 < v j) ∧ ∀ (k : ℕ) (j : Fin L),
          lamStar ^ k * v j ≤ ((orbitRestrictedScalarOp p M hcop2M hcoppM hcoppm2M)^[k] v) j) ∧
      ((∀ f j, orbitRestrictedScalarOp p M hcop2M hcoppM hcoppm2M f j = cycleSubmatrixOpReal p L f j) ↔
        ∀ (j k : ℕ), 1 ≤ j → j < L → k < L →
          ((2 : ZMod M) ^ (j + 1) + ((p - 2 : ℕ) : ZMod M)) ≠ (p : ZMod M) * (2 : ZMod M) ^ k) := by
    intro p M _ hp3 hM3 hcop2M hcoppM hcoppm2M
    dsimp only
    let u2 : (ZMod M)ˣ := ZMod.unitOfCoprime 2 hcop2M
    let up : (ZMod M)ˣ := ZMod.unitOfCoprime p hcoppM
    let upm2 : (ZMod M)ˣ := ZMod.unitOfCoprime (p - 2) hcoppm2M
    set L : ℕ := orderOf u2
    have hL_pos : 0 < L := orderOf_pos_iff.mpr (isOfFinOrder_of_finite u2)
    have : NeZero L := ⟨Nat.ne_of_gt hL_pos⟩
    have hu2_val : (u2 : ZMod M) = 2 := by simp [u2]
    have hup_val : (up : ZMod M) = (p : ZMod M) := by simp [up]
    have hupm2_val : (upm2 : ZMod M) = ((p - 2 : ℕ) : ZMod M) := by simp [upm2]
    have hL_ge2 : 2 ≤ L := by
      by_contra hlt
      have hL1 : L = 1 := by omega
      have heq1 : u2 = 1 := orderOf_eq_one_iff.mp hL1
      have h2eq1 : (2 : ZMod M) = 1 := by rw [← hu2_val, heq1]; simp
      have h10 : ((1 : ℕ) : ZMod M) = 0 := by
        have hsub : (2 : ZMod M) - 1 = 0 := sub_eq_zero.mpr h2eq1
        have h21 : (2 : ZMod M) - 1 = 1 := by ring
        simpa using h21.symm.trans hsub
      have hdvd : M ∣ 1 := (ZMod.natCast_eq_zero_iff 1 M).mp h10
      exact absurd (Nat.le_of_dvd (by decide) hdvd) (by omega)
    let nStar : ZMod M := -(((upm2⁻¹ : (ZMod M)ˣ) : ZMod M))
    have hnStar_unit : IsUnit nStar := (Units.isUnit _).neg
    have h2pow_val : ∀ k : ℕ, (2 : ZMod M) ^ k = ((u2 ^ k : (ZMod M)ˣ) : ZMod M) := fun k => by
      rw [← hu2_val, Units.val_pow_eq_pow_val]
    have horb_inj : Function.Injective (fun k : Fin L => (2 : ZMod M) ^ k.val * nStar) := by
      intro a b hab
      have hpow_eq : (2 : ZMod M) ^ a.val = (2 : ZMod M) ^ b.val := hnStar_unit.mul_right_cancel hab
      rw [h2pow_val, h2pow_val] at hpow_eq
      have hu_eq : u2 ^ a.val = u2 ^ b.val := Units.ext hpow_eq
      ext
      rcases le_total a.val b.val with hle | hle
      · by_contra hne
        have hpow : u2 ^ (b.val - a.val) = 1 := by
          apply mul_left_cancel (a := u2 ^ a.val)
          rw [← pow_add, show a.val + (b.val - a.val) = b.val by omega, mul_one, hu_eq]
        have hge := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hpow)
        omega
      · by_contra hne
        have hpow : u2 ^ (a.val - b.val) = 1 := by
          apply mul_left_cancel (a := u2 ^ b.val)
          rw [← pow_add, show b.val + (a.val - b.val) = a.val by omega, mul_one, hu_eq.symm]
        have hge := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hpow)
        omega
    have hD_shift : ∀ j : Fin L,
        2 * ((2 : ZMod M) ^ j.val * nStar) =
          (2 : ZMod M) ^ ((j.val + 1) % L) * nStar := by
      intro j
      have h1 : 2 * ((2 : ZMod M) ^ j.val * nStar) = (2 : ZMod M) ^ (j.val + 1) * nStar := by
        rw [pow_succ']; ring
      rw [h1, h2pow_val, h2pow_val]
      congr 1; apply congrArg Units.val
      have hdiv := (Nat.mod_add_div (j.val + 1) L).symm
      conv_lhs => rw [hdiv, pow_add, pow_mul, pow_orderOf_eq_one, one_pow, mul_one]
    have hR_fix : ((up⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * nStar - 1) = nStar := by
      have hpm2_cast : ((p - 2 : ℕ) : ZMod M) = (p : ZMod M) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ p)]; simp
      have hmul : ((p : ZMod M) - 2) * nStar = -1 := by
        dsimp only [nStar]
        rw [← hpm2_cast, ← hupm2_val, mul_neg, Units.mul_inv]
      have h2n : 2 * nStar - 1 = (p : ZMod M) * nStar := by linear_combination -hmul
      rw [h2n, ← hup_val, ← mul_assoc, Units.inv_mul, one_mul]
    have hR_mem_iff : ∀ (j k : Fin L),
        ((up⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * ((2 : ZMod M) ^ j.val * nStar) - 1) = (2 : ZMod M) ^ k.val * nStar ↔
        ((2 : ZMod M) ^ (j.val + 1) + ((p - 2 : ℕ) : ZMod M)) = (p : ZMod M) * (2 : ZMod M) ^ k.val := by
      intro j k
      have hpm2_mul : ((p - 2 : ℕ) : ZMod M) * nStar = -1 := by
        dsimp only [nStar]; rw [← hupm2_val, mul_neg, Units.mul_inv]
      have hup_u : IsUnit (p : ZMod M) := by rw [← hup_val]; exact Units.isUnit up
      constructor
      · intro h
        have h1 := congrArg (fun t => (p : ZMod M) * t) h
        rw [← hup_val, ← mul_assoc, Units.mul_inv, one_mul, hup_val] at h1
        apply hnStar_unit.mul_right_cancel
        calc ((2 : ZMod M) ^ (j.val + 1) + ((p - 2 : ℕ) : ZMod M)) * nStar
            = 2 * ((2 : ZMod M) ^ j.val * nStar) + ((p - 2 : ℕ) : ZMod M) * nStar := by rw [pow_succ']; ring
          _ = 2 * ((2 : ZMod M) ^ j.val * nStar) - 1 := by rw [hpm2_mul]; ring
          _ = (p : ZMod M) * ((2 : ZMod M) ^ k.val * nStar) := h1
          _ = (p : ZMod M) * (2 : ZMod M) ^ k.val * nStar := by ring
      · intro h
        apply hup_u.mul_left_cancel
        rw [← hup_val, ← mul_assoc, Units.mul_inv, one_mul, hup_val]
        calc 2 * ((2 : ZMod M) ^ j.val * nStar) - 1
            = 2 * ((2 : ZMod M) ^ j.val * nStar) + ((p - 2 : ℕ) : ZMod M) * nStar := by rw [hpm2_mul]; ring
          _ = ((2 : ZMod M) ^ (j.val + 1) + ((p - 2 : ℕ) : ZMod M)) * nStar := by rw [pow_succ']; ring
          _ = ((p : ZMod M) * (2 : ZMod M) ^ k.val) * nStar := by rw [h]
          _ = (p : ZMod M) * ((2 : ZMod M) ^ k.val * nStar) := by ring
    have hext_at : ∀ (f : Fin L → ℝ) (k : Fin L),
        (if h : ∃ m : Fin L, (2 : ZMod M) ^ m.val * nStar = (2 : ZMod M) ^ k.val * nStar then f (Classical.choose h) else 0) =
          f k := by
      intro f k
      have hex : ∃ m : Fin L, (2 : ZMod M) ^ m.val * nStar = (2 : ZMod M) ^ k.val * nStar := ⟨k, rfl⟩
      simp only [hex, ↓reduceDIte]
      exact congrArg f (horb_inj (Classical.choose_spec hex))
    have hDom_op : ∀ (f : Fin L → ℝ), (∀ j, 0 ≤ f j) → ∀ j,
        cycleSubmatrixOpReal p L f j ≤ orbitRestrictedScalarOp p M hcop2M hcoppM hcoppm2M f j := by
      intro f hf j
      unfold cycleSubmatrixOpReal orbitRestrictedScalarOp
      change f ⟨(j.val + 1) % L, Nat.mod_lt _ hL_pos⟩ + (if j.val = 0 then (1 / (p : ℝ)) * f j else 0) ≤
        (if h : ∃ k : Fin L, (2 : ZMod M) ^ k.val * nStar = 2 * ((2 : ZMod M) ^ j.val * nStar) then f (Classical.choose h) else 0) +
          (1 / (p : ℝ)) *
            (if h : ∃ k : Fin L, (2 : ZMod M) ^ k.val * nStar =
              ((up⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * ((2 : ZMod M) ^ j.val * nStar) - 1) then f (Classical.choose h) else 0)
      conv_rhs => arg 1; rw [hD_shift j, hext_at f ⟨(j.val + 1) % L, Nat.mod_lt _ hL_pos⟩]
      apply add_le_add_right
      by_cases hj0 : j.val = 0
      · simp only [hj0, ↓reduceIte]
        have hR0' : ((up⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * ((2 : ZMod M) ^ 0 * nStar) - 1) =
            (2 : ZMod M) ^ j.val * nStar := by rw [pow_zero, one_mul, hR_fix, hj0, pow_zero, one_mul]
        simp_rw [hR0']
        rw [hext_at f j]
      · simp only [hj0, ↓reduceIte]
        have hp_nn : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
        apply mul_nonneg hp_nn
        split_ifs with hex
        · exact hf _
        · exact le_refl 0
    have hCW : ∀ (lamStar : ℝ), 1 < lamStar → cycleCharPoly p L lamStar = 0 →
        ∃ v : Fin L → ℝ, (∀ j, 0 < v j) ∧ ∀ (k : ℕ) (j : Fin L),
          lamStar ^ k * v j ≤ ((orbitRestrictedScalarOp p M hcop2M hcoppM hcoppm2M)^[k] v) j := by
      intro lamStar hlam1 hroot
      have hP1 := (hPart1 p L (by omega) hL_ge2).2
      rcases hP1 with ⟨lam0, ⟨h0_1, h0_root, _, _, _, ⟨v, hv_pos, hv_eig⟩, _, _⟩, huniq⟩
      have hlam_eq : lamStar = lam0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := hMono_poly p L (by omega) hL_ge2 hlam1.le hlt; linarith
        · have := hMono_poly p L (by omega) hL_ge2 h0_1.le hgt; linarith
      subst hlam_eq
      refine ⟨v, hv_pos, fun k => ?_⟩
      have hmono_op : ∀ (f1 f2 : Fin L → ℝ), (∀ j, f1 j ≤ f2 j) → ∀ j,
          orbitRestrictedScalarOp p M hcop2M hcoppM hcoppm2M f1 j ≤
            orbitRestrictedScalarOp p M hcop2M hcoppM hcoppm2M f2 j := by
        intro f1 f2 hle j
        change (if h : ∃ k : Fin L, (2 : ZMod M) ^ k.val * nStar = 2 * ((2 : ZMod M) ^ j.val * nStar) then f1 (Classical.choose h) else 0) +
            (1 / (p : ℝ)) * (if h : ∃ k : Fin L, (2 : ZMod M) ^ k.val * nStar =
              ((up⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * ((2 : ZMod M) ^ j.val * nStar) - 1) then f1 (Classical.choose h) else 0) ≤
          (if h : ∃ k : Fin L, (2 : ZMod M) ^ k.val * nStar = 2 * ((2 : ZMod M) ^ j.val * nStar) then f2 (Classical.choose h) else 0) +
            (1 / (p : ℝ)) * (if h : ∃ k : Fin L, (2 : ZMod M) ^ k.val * nStar =
              ((up⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * ((2 : ZMod M) ^ j.val * nStar) - 1) then f2 (Classical.choose h) else 0)
        apply add_le_add
        · by_cases h : ∃ k : Fin L, (2 : ZMod M) ^ k.val * nStar = 2 * ((2 : ZMod M) ^ j.val * nStar)
          · simp only [h, ↓reduceDIte]; exact hle _
          · simp only [h, ↓reduceDIte]; exact le_refl 0
        · apply mul_le_mul_of_nonneg_left _ (by positivity)
          by_cases h : ∃ k : Fin L, (2 : ZMod M) ^ k.val * nStar =
              ((up⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * ((2 : ZMod M) ^ j.val * nStar) - 1)
          · simp only [h, ↓reduceDIte]; exact hle _
          · simp only [h, ↓reduceDIte]; exact le_refl 0
      have hlin_op : ∀ (c : ℝ) (f : Fin L → ℝ) (j : Fin L),
          orbitRestrictedScalarOp p M hcop2M hcoppM hcoppm2M (fun i => c * f i) j =
            c * orbitRestrictedScalarOp p M hcop2M hcoppM hcoppm2M f j := by
        intro c f j
        change (if h : ∃ k : Fin L, (2 : ZMod M) ^ k.val * nStar = 2 * ((2 : ZMod M) ^ j.val * nStar) then c * f (Classical.choose h) else 0) +
            (1 / (p : ℝ)) * (if h : ∃ k : Fin L, (2 : ZMod M) ^ k.val * nStar =
              ((up⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * ((2 : ZMod M) ^ j.val * nStar) - 1) then c * f (Classical.choose h) else 0) =
          c * ((if h : ∃ k : Fin L, (2 : ZMod M) ^ k.val * nStar = 2 * ((2 : ZMod M) ^ j.val * nStar) then f (Classical.choose h) else 0) +
            (1 / (p : ℝ)) * (if h : ∃ k : Fin L, (2 : ZMod M) ^ k.val * nStar =
              ((up⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * ((2 : ZMod M) ^ j.val * nStar) - 1) then f (Classical.choose h) else 0))
        by_cases h1 : ∃ k : Fin L, (2 : ZMod M) ^ k.val * nStar = 2 * ((2 : ZMod M) ^ j.val * nStar)
        · simp only [h1, ↓reduceDIte]
          by_cases h2 : ∃ k : Fin L, (2 : ZMod M) ^ k.val * nStar =
              ((up⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * ((2 : ZMod M) ^ j.val * nStar) - 1)
          · simp only [h2, ↓reduceDIte]; ring
          · simp only [h2, ↓reduceDIte]; ring
        · simp only [h1, ↓reduceDIte]
          by_cases h2 : ∃ k : Fin L, (2 : ZMod M) ^ k.val * nStar =
              ((up⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * ((2 : ZMod M) ^ j.val * nStar) - 1)
          · simp only [h2, ↓reduceDIte]; ring
          · simp only [h2, ↓reduceDIte]; ring
      induction k with
      | zero => intro j; simp
      | succ k ih =>
        intro j
        rw [Function.iterate_succ_apply']
        have hstep1 : orbitRestrictedScalarOp p M hcop2M hcoppM hcoppm2M (fun i => lamStar ^ k * v i) j ≤
            orbitRestrictedScalarOp p M hcop2M hcoppM hcoppm2M ((orbitRestrictedScalarOp p M hcop2M hcoppM hcoppm2M)^[k] v) j :=
          hmono_op _ _ ih j
        rw [hlin_op] at hstep1
        have hstep2 : lamStar * v j ≤ orbitRestrictedScalarOp p M hcop2M hcoppM hcoppm2M v j := by
          rw [← hv_eig j]; exact hDom_op v (fun i => (hv_pos i).le) j
        have hstep3 : lamStar ^ k * (lamStar * v j) ≤ lamStar ^ k * orbitRestrictedScalarOp p M hcop2M hcoppM hcoppm2M v j :=
          mul_le_mul_of_nonneg_left hstep2 (by positivity)
        have hpow : lamStar ^ (k + 1) * v j = lamStar ^ k * (lamStar * v j) := by rw [pow_succ]; ring
        linarith
    have hEq_iff : (∀ f j, orbitRestrictedScalarOp p M hcop2M hcoppM hcoppm2M f j = cycleSubmatrixOpReal p L f j) ↔
        ∀ (j k : ℕ), 1 ≤ j → j < L → k < L →
          ((2 : ZMod M) ^ (j + 1) + ((p - 2 : ℕ) : ZMod M)) ≠ (p : ZMod M) * (2 : ZMod M) ^ k := by
      constructor
      · intro hall j k hj1 hjL hkL hEq
        have heq_f := hall (fun _ => 1) ⟨j, hjL⟩
        change (if h : ∃ m : Fin L, (2 : ZMod M) ^ m.val * nStar = 2 * ((2 : ZMod M) ^ j * nStar) then (1 : ℝ) else 0) +
            (1 / (p : ℝ)) * (if h : ∃ m : Fin L, (2 : ZMod M) ^ m.val * nStar =
              ((up⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * ((2 : ZMod M) ^ j * nStar) - 1) then (1 : ℝ) else 0) =
          (1 : ℝ) + (if j = 0 then (1 / (p : ℝ)) * 1 else 0) at heq_f
        have hD_ex : ∃ m : Fin L, (2 : ZMod M) ^ m.val * nStar = 2 * ((2 : ZMod M) ^ j * nStar) :=
          ⟨⟨(j + 1) % L, Nat.mod_lt _ hL_pos⟩, (hD_shift ⟨j, hjL⟩).symm⟩
        have hj0 : j ≠ 0 := by omega
        have hex : ∃ m : Fin L, (2 : ZMod M) ^ m.val * nStar =
            ((up⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * ((2 : ZMod M) ^ j * nStar) - 1) :=
          ⟨⟨k, hkL⟩, ((hR_mem_iff ⟨j, hjL⟩ ⟨k, hkL⟩).mpr hEq).symm⟩
        simp only [hD_ex, hj0, hex, ↓reduceDIte, ↓reduceIte, add_zero, mul_one] at heq_f
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
        have h1p_pos : (0 : ℝ) < 1 / (p : ℝ) := by positivity
        linarith
      · intro hno f j
        change (if h : ∃ k : Fin L, (2 : ZMod M) ^ k.val * nStar = 2 * ((2 : ZMod M) ^ j.val * nStar) then f (Classical.choose h) else 0) +
            (1 / (p : ℝ)) * (if h : ∃ k : Fin L, (2 : ZMod M) ^ k.val * nStar =
              ((up⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * ((2 : ZMod M) ^ j.val * nStar) - 1) then f (Classical.choose h) else 0) =
          f ⟨(j.val + 1) % L, Nat.mod_lt _ hL_pos⟩ + (if j.val = 0 then (1 / (p : ℝ)) * f j else 0)
        conv_lhs => arg 1; rw [hD_shift j, hext_at f ⟨(j.val + 1) % L, Nat.mod_lt _ hL_pos⟩]
        congr 1
        by_cases hj0 : j.val = 0
        · simp only [hj0, ↓reduceIte]
          have hR0' : ((up⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * ((2 : ZMod M) ^ 0 * nStar) - 1) =
              (2 : ZMod M) ^ j.val * nStar := by rw [pow_zero, one_mul, hR_fix, hj0, pow_zero, one_mul]
          simp_rw [hR0']
          rw [hext_at f j]
        · simp only [hj0, ↓reduceIte]
          have hnot : ¬ ∃ k : Fin L, (2 : ZMod M) ^ k.val * nStar =
              ((up⁻¹ : (ZMod M)ˣ) : ZMod M) * (2 * ((2 : ZMod M) ^ j.val * nStar) - 1) := by
            rintro ⟨k, hk⟩
            exact hno j.val k.val (by omega) j.isLt k.isLt ((hR_mem_iff j k).mp hk.symm)
          simp only [hnot, ↓reduceDIte, mul_zero]
    exact ⟨hL_ge2, hDom_op, hCW, hEq_iff⟩
  -- Part 4: Infinite Mersenne `M = 2^L - 1` Exactness Dichotomy (`p = 3` vs `p = 5` & `p = 7`)!
  have hMers_pow : ∀ (L : ℕ), 1 ≤ L → ((2 : ZMod (2 ^ L - 1)) ^ L) = 1 := by
    intro L hL
    have h1 : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
    have hcast : (((2 ^ L - 1 : ℕ) : ZMod (2 ^ L - 1))) = 0 := ZMod.natCast_self _
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hcast
    exact sub_eq_zero.mp hcast
  have hMers_p3 : ∀ L : ℕ, 3 ≤ L →
      ((2 : ZMod (2 ^ L - 1)) ^ ((L - 2) + 1) + ((3 - 2 : ℕ) : ZMod (2 ^ L - 1))) =
        (3 : ZMod (2 ^ L - 1)) * (2 : ZMod (2 ^ L - 1)) ^ (L - 1) := by
    intro L hL
    have h2L := hMers_pow L (by omega)
    have hsplit : (2 : ZMod (2 ^ L - 1)) ^ L = 2 * (2 : ZMod (2 ^ L - 1)) ^ (L - 1) := by
      rw [← pow_succ', show L - 1 + 1 = L by omega]
    have hidx : L - 2 + 1 = L - 1 := by omega
    rw [hidx]
    calc (2 : ZMod (2 ^ L - 1)) ^ (L - 1) + ((3 - 2 : ℕ) : ZMod (2 ^ L - 1))
        = (2 : ZMod (2 ^ L - 1)) ^ (L - 1) + 1 := by simp
      _ = (2 : ZMod (2 ^ L - 1)) ^ (L - 1) + (2 : ZMod (2 ^ L - 1)) ^ L := by rw [h2L]
      _ = (2 : ZMod (2 ^ L - 1)) ^ (L - 1) + 2 * (2 : ZMod (2 ^ L - 1)) ^ (L - 1) := by rw [hsplit]
      _ = 3 * (2 : ZMod (2 ^ L - 1)) ^ (L - 1) := by ring
  -- Helper for `p = 5` & `p = 7`: equality in `ZMod M` of naturals `< M` implies equality in `ℕ`!
  have hZMod_nat_eq : ∀ {M a b : ℕ}, a < M → b < M → (a : ZMod M) = (b : ZMod M) → a = b := by
    intro M a b ha hb hEq
    have hMpos : 0 < M := by omega
    have : NeZero M := ⟨by omega⟩
    have hv := congrArg ZMod.val hEq
    rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
  -- Helper: no odd number `≥ 3` equals `2 ^ r`!
  have hodd_ne_pow2 : ∀ (n r : ℕ), n % 2 = 1 → 3 ≤ n → n ≠ 2 ^ r := by
    intro n r hodd h3 hEq
    cases r with
    | zero => simp at hEq; omega
    | succ r =>
      have : (2 ^ (r + 1)) % 2 = 0 := by rw [pow_succ']; omega
      omega
  have hMers_p5 : ∀ L : ℕ, 3 ≤ L → Nat.Coprime (2 ^ L - 1) 15 →
      ∀ (j k : ℕ), 1 ≤ j → j < L → k < L →
        ((2 : ZMod (2 ^ L - 1)) ^ (j + 1) + ((5 - 2 : ℕ) : ZMod (2 ^ L - 1))) ≠
          (5 : ZMod (2 ^ L - 1)) * (2 : ZMod (2 ^ L - 1)) ^ k := by
    intro L hL hcop15 j k hj1 hjL hkL hEq
    set M : ℕ := 2 ^ L - 1
    have h2L := hMers_pow L (by omega)
    have hEq' : ((2 ^ (j + 1) + 3 : ℕ) : ZMod M) = ((5 * 2 ^ k : ℕ) : ZMod M) := by
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using hEq
    by_cases hL3 : L = 3
    · subst hL3
      have hEq7 : ((2 ^ (j + 1) + 3 : ℕ) : ZMod 7) = ((5 * 2 ^ k : ℕ) : ZMod 7) := hEq'
      interval_cases j <;> interval_cases k <;> exact absurd hEq7 (by decide)
    · have hL4 : 4 ≤ L := by omega
      have h2L_ge16 : 16 ≤ 2 ^ L := by
        calc 16 = 2 ^ 4 := by decide
          _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hL4
      by_cases hj_last : j = L - 1
      · -- `j = L - 1`: `2^L + 3 ≡ 4 (mod M)`, multiply by `2^(L - k)` gives `5 ≡ 2^r (mod M)`!
        have hLHS4 : ((2 ^ (j + 1) + 3 : ℕ) : ZMod M) = (4 : ZMod M) := by
          rw [hj_last, show L - 1 + 1 = L by omega, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, h2L]; norm_num
        rw [hLHS4] at hEq'
        have hmul := congrArg (fun t : ZMod M => t * (2 : ZMod M) ^ (L - k)) hEq'
        have hRHS5 : ((5 * 2 ^ k : ℕ) : ZMod M) * (2 : ZMod M) ^ (L - k) = (5 : ZMod M) := by
          push_cast; rw [mul_assoc, ← pow_add, show k + (L - k) = L by omega, h2L, mul_one]
        rw [hRHS5] at hmul
        set r : ℕ := (2 + (L - k)) % L
        have hr_lt : r < L := Nat.mod_lt _ (by omega)
        have hLHSr : (4 : ZMod M) * (2 : ZMod M) ^ (L - k) = ((2 ^ r : ℕ) : ZMod M) := by
          have h1 : (4 : ZMod M) * (2 : ZMod M) ^ (L - k) = (2 : ZMod M) ^ (2 + (L - k)) := by
            rw [pow_add]; norm_num
          rw [h1, show 2 + (L - k) = r + L * ((2 + (L - k)) / L) from (Nat.mod_add_div _ L).symm,
            pow_add, pow_mul, h2L, one_pow, mul_one]; push_cast; rfl
        rw [hLHSr] at hmul
        have h2r_lt : 2 ^ r < M := by
          have h1 : 2 ^ r ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          have h2 : 2 * 2 ^ (L - 1) = 2 ^ L := by rw [← pow_succ', show L - 1 + 1 = L by omega]
          dsimp only [M]; omega
        have h5_lt : 5 < M := by dsimp only [M]; omega
        have hNat := hZMod_nat_eq h2r_lt h5_lt hmul
        exact hodd_ne_pow2 5 r (by decide) (by decide) hNat.symm
      · -- `1 ≤ j ≤ L - 2`: `2^(j+1) + 3 < M`!
        have hLHS_lt : 2 ^ (j + 1) + 3 < M := by
          have h1 : 2 ^ (j + 1) ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          have h2 : 2 * 2 ^ (L - 1) = 2 ^ L := by rw [← pow_succ', show L - 1 + 1 = L by omega]
          dsimp only [M]; omega
        have h2Lm2 : 4 * 2 ^ (L - 2) = 2 ^ L := by
          rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, show 2 + (L - 2) = L by omega]
        have h2Lm1 : 2 * 2 ^ (L - 1) = 2 ^ L := by
          rw [← pow_succ', show L - 1 + 1 = L by omega]
        by_cases hk_small : k ≤ L - 3
        · have hRHS_lt : 5 * 2 ^ k < M := by
            have h1 : 2 ^ k ≤ 2 ^ (L - 3) := Nat.pow_le_pow_right (by decide) hk_small
            have h2 : 8 * 2 ^ (L - 3) = 2 ^ L := by
              rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add, show 3 + (L - 3) = L by omega]
            dsimp only [M]; omega
          have hNat := hZMod_nat_eq hLHS_lt hRHS_lt hEq'
          by_cases hk0 : k = 0
          · subst hk0; simp at hNat
            have hge4 : 4 ≤ 2 ^ (j + 1) := by
              calc 4 = 2 ^ 2 := by decide
                _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          · have h2j : 2 ∣ 2 ^ (j + 1) := dvd_pow_self 2 (by omega)
            have h2k : 2 ∣ 2 ^ k := dvd_pow_self 2 hk0
            omega
        · by_cases hk2 : k = L - 2
          · subst hk2
            have hRHS_red : ((5 * 2 ^ (L - 2) : ℕ) : ZMod M) = ((2 ^ (L - 2) + 1 : ℕ) : ZMod M) := by
              have hsplit : 5 * 2 ^ (L - 2) = 2 ^ L + 2 ^ (L - 2) := by omega
              rw [hsplit, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, h2L, Nat.cast_add, Nat.cast_one, add_comm]
            rw [hRHS_red] at hEq'
            have hRHS_lt : 2 ^ (L - 2) + 1 < M := by dsimp only [M]; omega
            have hNat := hZMod_nat_eq hLHS_lt hRHS_lt hEq'
            have hpow_j : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ']
            have hpow_L : 2 ^ (L - 2) = 2 * 2 ^ (L - 3) := by
              conv_lhs => rw [show L - 2 = (L - 3) + 1 by omega, pow_succ']
            have hdiv2 : 2 ^ j + 1 = 2 ^ (L - 3) := by omega
            have h2j_dvd : 2 ∣ 2 ^ j := dvd_pow_self 2 (by omega)
            have hge3 : 3 ≤ 2 ^ j + 1 := by
              have : 2 ≤ 2 ^ j := by
                calc 2 = 2 ^ 1 := by decide
                  _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj1
              omega
            exact hodd_ne_pow2 (2 ^ j + 1) (L - 3) (by omega) hge3 hdiv2
          · have hk1 : k = L - 1 := by omega
            subst hk1
            have hRHS_red : ((5 * 2 ^ (L - 1) : ℕ) : ZMod M) = ((2 ^ (L - 1) + 2 : ℕ) : ZMod M) := by
              have hsplit : 5 * 2 ^ (L - 1) = 2 * 2 ^ L + 2 ^ (L - 1) := by omega
              rw [hsplit, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, h2L, mul_one,
                Nat.cast_add, Nat.cast_ofNat, add_comm]
            rw [hRHS_red] at hEq'
            have hRHS_lt : 2 ^ (L - 1) + 2 < M := by dsimp only [M]; omega
            have hNat := hZMod_nat_eq hLHS_lt hRHS_lt hEq'
            have h2j : 2 ∣ 2 ^ (j + 1) := dvd_pow_self 2 (by omega)
            have h2L1 : 2 ∣ 2 ^ (L - 1) := dvd_pow_self 2 (by omega)
            omega
  have hMers_p7 : ∀ L : ℕ, 2 ≤ L → Nat.Coprime (2 ^ L - 1) 70 →
      ∀ (j k : ℕ), 1 ≤ j → j < L → k < L →
        ((2 : ZMod (2 ^ L - 1)) ^ (j + 1) + ((7 - 2 : ℕ) : ZMod (2 ^ L - 1))) ≠
          (7 : ZMod (2 ^ L - 1)) * (2 : ZMod (2 ^ L - 1)) ^ k := by
    intro L hL hcop70 j k hj1 hjL hkL hEq
    by_cases hL_small : L ≤ 4
    · interval_cases L
      · -- `L = 2, M = 3`
        have hEq3 : ((2 ^ (j + 1) + 5 : ℕ) : ZMod 3) = ((7 * 2 ^ k : ℕ) : ZMod 3) := by
          simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using hEq
        interval_cases j; interval_cases k <;> exact absurd hEq3 (by decide)
      · -- `L = 3, M = 7`, contradicts `Coprime 7 70`!
        have hnc : ¬ Nat.Coprime (2 ^ 3 - 1) 70 := by decide
        exact hnc hcop70
      · -- `L = 4, M = 15`, contradicts `Coprime 15 70`!
        have hnc : ¬ Nat.Coprime (2 ^ 4 - 1) 70 := by decide
        exact hnc hcop70
    · set M : ℕ := 2 ^ L - 1
      have h2L := hMers_pow L (by omega)
      have hEq' : ((2 ^ (j + 1) + 5 : ℕ) : ZMod M) = ((7 * 2 ^ k : ℕ) : ZMod M) := by
        simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using hEq
      have hL5 : 5 ≤ L := by omega
      have h2L_ge32 : 32 ≤ 2 ^ L := by
        calc 32 = 2 ^ 5 := by decide
          _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hL5
      by_cases hj_last : j = L - 1
      · -- `j = L - 1`: `2^L + 5 ≡ 6 = 3 * 2 (mod M)` ⇒ `7 ≡ 3 * 2^r (mod M)`!
        have hLHS6 : ((2 ^ (j + 1) + 5 : ℕ) : ZMod M) = (6 : ZMod M) := by
          rw [hj_last, show L - 1 + 1 = L by omega, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, h2L]; norm_num
        rw [hLHS6] at hEq'
        have hmul := congrArg (fun t : ZMod M => t * (2 : ZMod M) ^ (L - k)) hEq'
        have hRHS7 : ((7 * 2 ^ k : ℕ) : ZMod M) * (2 : ZMod M) ^ (L - k) = (7 : ZMod M) := by
          push_cast; rw [mul_assoc, ← pow_add, show k + (L - k) = L by omega, h2L, mul_one]
        rw [hRHS7] at hmul
        set r : ℕ := (1 + (L - k)) % L
        have hr_lt : r < L := Nat.mod_lt _ (by omega)
        have hLHSr : (6 : ZMod M) * (2 : ZMod M) ^ (L - k) = ((3 * 2 ^ r : ℕ) : ZMod M) := by
          have h1 : (6 : ZMod M) * (2 : ZMod M) ^ (L - k) = (3 : ZMod M) * (2 : ZMod M) ^ (1 + (L - k)) := by
            rw [pow_add]; norm_num; ring
          rw [h1, show 1 + (L - k) = r + L * ((1 + (L - k)) / L) from (Nat.mod_add_div _ L).symm,
            pow_add, pow_mul, h2L, one_pow, mul_one]; push_cast; rfl
        rw [hLHSr] at hmul
        have h7_lt : 7 < M := by dsimp only [M]; omega
        by_cases hr_last : r = L - 1
        · rw [hr_last] at hmul
          have h2Lm1 : 2 * 2 ^ (L - 1) = 2 ^ L := by rw [← pow_succ', show L - 1 + 1 = L by omega]
          have hred : ((3 * 2 ^ (L - 1) : ℕ) : ZMod M) = ((2 ^ (L - 1) + 1 : ℕ) : ZMod M) := by
            have hsplit : 3 * 2 ^ (L - 1) = 2 ^ L + 2 ^ (L - 1) := by omega
            rw [hsplit, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, h2L, Nat.cast_add, Nat.cast_one, add_comm]
          rw [hred] at hmul
          have hlt : 2 ^ (L - 1) + 1 < M := by dsimp only [M]; omega
          have hNat := hZMod_nat_eq hlt h7_lt hmul
          have : 16 ≤ 2 ^ (L - 1) := by omega
          omega
        · have h3_lt : 3 * 2 ^ r < M := by
            have h1 : 2 ^ r ≤ 2 ^ (L - 2) := Nat.pow_le_pow_right (by decide) (by omega)
            have h2 : 4 * 2 ^ (L - 2) = 2 ^ L := by
              rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, show 2 + (L - 2) = L by omega]
            dsimp only [M]; omega
          have hNat := hZMod_nat_eq h3_lt h7_lt hmul
          omega
      · -- `1 ≤ j ≤ L - 2`: `2^(j+1) + 5 < M`!
        have h2Lm1 : 2 * 2 ^ (L - 1) = 2 ^ L := by rw [← pow_succ', show L - 1 + 1 = L by omega]
        have h2Lm2 : 4 * 2 ^ (L - 2) = 2 ^ L := by
          rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, show 2 + (L - 2) = L by omega]
        have hLHS_lt : 2 ^ (j + 1) + 5 < M := by
          have h1 : 2 ^ (j + 1) ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          dsimp only [M]; omega
        by_cases hk_small : k ≤ L - 3
        · have hRHS_lt : 7 * 2 ^ k < M := by
            have h1 : 2 ^ k ≤ 2 ^ (L - 3) := Nat.pow_le_pow_right (by decide) hk_small
            have h2 : 8 * 2 ^ (L - 3) = 2 ^ L := by
              rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add, show 3 + (L - 3) = L by omega]
            dsimp only [M]; omega
          have hNat := hZMod_nat_eq hLHS_lt hRHS_lt hEq'
          by_cases hk0 : k = 0
          · subst hk0; simp at hNat
            have hge4 : 4 ≤ 2 ^ (j + 1) := by
              calc 4 = 2 ^ 2 := by decide
                _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          · have h2j : 2 ∣ 2 ^ (j + 1) := dvd_pow_self 2 (by omega)
            have h2k : 2 ∣ 2 ^ k := dvd_pow_self 2 hk0
            omega
        · by_cases hk2 : k = L - 2
          · subst hk2
            have hRHS_red : ((7 * 2 ^ (L - 2) : ℕ) : ZMod M) = ((3 * 2 ^ (L - 2) + 1 : ℕ) : ZMod M) := by
              have hsplit : 7 * 2 ^ (L - 2) = 2 ^ L + 3 * 2 ^ (L - 2) := by omega
              rw [hsplit, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, h2L, Nat.cast_add, Nat.cast_one, add_comm]
            rw [hRHS_red] at hEq'
            have hRHS_lt : 3 * 2 ^ (L - 2) + 1 < M := by dsimp only [M]; omega
            have hNat := hZMod_nat_eq hLHS_lt hRHS_lt hEq'
            have hpow_L : 2 ^ (L - 2) = 4 * 2 ^ (L - 4) := by
              calc 2 ^ (L - 2) = 2 ^ (2 + (L - 4)) := by congr 1; omega
                _ = 4 * 2 ^ (L - 4) := by rw [pow_add]; norm_num
            have hpow_j : 2 ^ (j + 1) = 4 * 2 ^ (j - 1) := by
              calc 2 ^ (j + 1) = 2 ^ (2 + (j - 1)) := by congr 1; omega
                _ = 4 * 2 ^ (j - 1) := by rw [pow_add]; norm_num
            have hdiv4 : 2 ^ (j - 1) + 1 = 3 * 2 ^ (L - 4) := by omega
            have h2L4 : 2 ∣ 2 ^ (L - 4) := dvd_pow_self 2 (by omega)
            by_cases hj_one : j = 1
            · subst hj_one; simp at hdiv4; omega
            · have h2jm1 : 2 ∣ 2 ^ (j - 1) := dvd_pow_self 2 (by omega)
              omega
          · have hk1 : k = L - 1 := by omega
            subst hk1
            have hRHS_red : ((7 * 2 ^ (L - 1) : ℕ) : ZMod M) = ((2 ^ (L - 1) + 3 : ℕ) : ZMod M) := by
              have hsplit : 7 * 2 ^ (L - 1) = 3 * 2 ^ L + 2 ^ (L - 1) := by omega
              rw [hsplit]; push_cast; rw [h2L]; ring
            rw [hRHS_red] at hEq'
            have hRHS_lt : 2 ^ (L - 1) + 3 < M := by dsimp only [M]; omega
            have hNat := hZMod_nat_eq hLHS_lt hRHS_lt hEq'
            have hpow_j : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ']
            have hpow_L : 2 ^ (L - 1) = 2 * 2 ^ (L - 2) := by
              conv_lhs => rw [show L - 1 = (L - 2) + 1 by omega, pow_succ']
            have hdiv2 : 2 ^ j + 1 = 2 ^ (L - 2) := by omega
            have h2j : 2 ∣ 2 ^ j := dvd_pow_self 2 (by omega)
            have hge3 : 3 ≤ 2 ^ j + 1 := by
              have : 2 ≤ 2 ^ j := by
                calc 2 = 2 ^ 1 := by decide
                  _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj1
              omega
            exact hodd_ne_pow2 (2 ^ j + 1) (L - 2) (by omega) hge3 hdiv2
  exact ⟨hPart1, hPart2, hPart3, ⟨hMers_p3, hMers_p5, hMers_p7⟩⟩

/-! ## §4 (`[JW3A]`): Universal `3D` Tower `L²(π)`-Orthogonal Direct-Sum & Pure-Shell Spectral Split -/

/-- **§4 (`[JW3A]`): Universal `3D` Tower `L²(π)`-Orthogonal Direct-Sum Decomposition & Pure-Shell Spectral Split**.
For **EVERY** odd prime `p ≥ 3`, `c : ℤ`, `M, L' ≥ 1` (`Nat.Coprime M (2 * p)`), and **EVERY** divisor pair
`(dM ∣ M, dL ∣ L')`:
1. **Idempotent Projection**: `P := towerFiberAvg3D hdM hdL` satisfies `P (towerPullback3D f) = towerPullback3D f`,
   `P (P F) = P F`, and `∃ f, P F = towerPullback3D hdM hdL f`;
2. **Exact `L²(π)` Orthogonality & Pythagorean Identity**: For EVERY pullback `towerPullback3D f` and EVERY
   pure-shell function `G` (`P G = 0`), **`l2PiInner3D (towerPullback3D f) G = 0`**, and for EVERY `F`,
   `l2PiSqNorm3D F = l2PiSqNorm3D (P F) + l2PiSqNorm3D (F - P F)`!
3. **Exact `M^{(3D)}` Invariance & Complete Spectral Split**:
   - Both `im(towerPullback3D)` and `ker(towerFiberAvg3D)` are `M^{(3D)}`-invariant;
   - Every eigenvalue of `M^{(3D)}_{dM, dL}` on `V_⊥` is an eigenvalue of `M^{(3D)}_{M, L'}` on `V_⊥` (tower monotonicity!);
   - Every eigenvalue `λ` of `M^{(3D)}_{M, L'}` on `V_⊥` is EITHER an eigenvalue of `M^{(3D)}_{dM, dL}` on `V_⊥`
     OR an eigenvalue of `M^{(3D)}_{M, L'}` restricted to the pure shell `ker(towerFiberAvg3D) ∩ V_⊥`!
4. **Primitive `z`-Shell Inclusion**: For `M = q ^ (e + 1)`, `dM = q ^ e`, `dL = L'` (`2 ≤ q`), EVERY primitive
   `z`-Fourier wave `g(u, n, d) * charMod (q ^ (e + 1)) (ξ * z)` with `¬ (q ∣ ξ.val)` lies ENTIRELY inside the
   pure shell `ker(towerFiberAvg3D)`! -/
theorem universal_3d_tower_orthogonal_direct_sum_and_pure_shell_split
    {p M L' dM dL : ℕ} {c : ℤ} [Fact (Nat.Prime p)] [NeZero M] [NeZero L'] [NeZero dM] [NeZero dL]
    (hp_odd : p % 2 = 1) (hcopM : Nat.Coprime M (2 * p)) (hdM : dM ∣ M) (hdL : dL ∣ L') :
    let hcoppM : Nat.Coprime p M := (hcopM.coprime_dvd_right (dvd_mul_left p 2)).symm
    let hcoppdM : Nat.Coprime p dM := (hcopM.coprime_dvd_left hdM |>.coprime_dvd_right (dvd_mul_left p 2)).symm
    ((∀ f : perronSubgroup p hp_odd × ZMod dM × ZMod dM × ZMod dL → ℂ,
        towerFiberAvg3D hdM hdL (towerPullback3D hdM hdL f) = towerPullback3D hdM hdL f) ∧
     (∀ F : perronSubgroup p hp_odd × ZMod M × ZMod M × ZMod L' → ℂ,
        towerFiberAvg3D hdM hdL (towerFiberAvg3D hdM hdL F) = towerFiberAvg3D hdM hdL F ∧
        ∃ f, towerFiberAvg3D hdM hdL F = towerPullback3D hdM hdL f)) ∧
    ((∀ (f : perronSubgroup p hp_odd × ZMod dM × ZMod dM × ZMod dL → ℂ)
        (G : perronSubgroup p hp_odd × ZMod M × ZMod M × ZMod L' → ℂ),
        towerFiberAvg3D hdM hdL G = 0 →
        l2PiInner3D p M L' hp_odd (towerPullback3D hdM hdL f) G = 0) ∧
     (∀ F : perronSubgroup p hp_odd × ZMod M × ZMod M × ZMod L' → ℂ,
        l2PiSqNorm3D p M L' hp_odd F =
          l2PiSqNorm3D p M L' hp_odd (towerFiberAvg3D hdM hdL F) +
          l2PiSqNorm3D p M L' hp_odd (fun x => F x - towerFiberAvg3D hdM hdL F x))) ∧
    ((∀ (lam : ℂ) (f : (ZMod p)ˣ × ZMod dM × ZMod dM × ZMod dL → ℂ),
        IsThreeDimZeroMeanFull p dM dL f → (∃ x, f x ≠ 0) →
        (∀ x, adelicTransferOp3D p dM dL c hp_odd hcoppdM f x = lam * f x) →
        ∃ F : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L' → ℂ,
          IsThreeDimZeroMeanFull p M L' F ∧ (∃ x, F x ≠ 0) ∧
          ∀ x, adelicTransferOp3D p M L' c hp_odd hcoppM F x = lam * F x) ∧
     (∀ (lam : ℂ) (F : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L' → ℂ),
        IsThreeDimZeroMeanFull p M L' F → (∃ x, F x ≠ 0) →
        (∀ x, adelicTransferOp3D p M L' c hp_odd hcoppM F x = lam * F x) →
        (∃ f : (ZMod p)ˣ × ZMod dM × ZMod dM × ZMod dL → ℂ,
          IsThreeDimZeroMeanFull p dM dL f ∧ (∃ x, f x ≠ 0) ∧
          ∀ x, adelicTransferOp3D p dM dL c hp_odd hcoppdM f x = lam * f x) ∨
        (∃ G : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L' → ℂ,
          IsThreeDimZeroMeanFull p M L' G ∧ towerFiberAvg3D hdM hdL G = 0 ∧ (∃ x, G x ≠ 0) ∧
          ∀ x, adelicTransferOp3D p M L' c hp_odd hcoppM G x = lam * G x))) ∧
    (∀ (q e : ℕ) [NeZero (q ^ (e + 1))] [NeZero (q ^ e)],
      2 ≤ q →
      ∀ (ξ : ZMod (q ^ (e + 1))), ¬ (q ∣ ξ.val) →
      ∀ (g : (ZMod p)ˣ × ZMod (q ^ (e + 1)) × ZMod L' → ℂ),
        towerFiberAvg3D (⟨q, by rw [pow_succ]⟩ : q ^ e ∣ q ^ (e + 1)) (dvd_refl L')
          (fun x : (ZMod p)ˣ × ZMod (q ^ (e + 1)) × ZMod (q ^ (e + 1)) × ZMod L' =>
            g (x.1, x.2.1, x.2.2.2) * charMod (q ^ (e + 1)) (ξ * x.2.2.1)) = 0) := by
  dsimp only
  have hcop2M : Nat.Coprime 2 M := (hcopM.coprime_dvd_right (dvd_mul_right 2 p)).symm
  have hcoppM : Nat.Coprime p M := (hcopM.coprime_dvd_right (dvd_mul_left p 2)).symm
  have hcoppdM : Nat.Coprime p dM := (hcopM.coprime_dvd_left hdM |>.coprime_dvd_right (dvd_mul_left p 2)).symm
  set πM : ZMod M →+* ZMod dM := ZMod.castHom hdM (ZMod dM)
  set πL : ZMod L' →+* ZMod dL := ZMod.castHom hdL (ZMod dL)
  have hqM_pos : 0 < M / dM := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne M)) hdM)
    (Nat.pos_of_ne_zero (NeZero.ne dM))
  have hqL_pos : 0 < L' / dL := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne L')) hdL)
    (Nat.pos_of_ne_zero (NeZero.ne dL))
  have hqMC : ((M / dM : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqLC : ((L' / dL : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdenC : (((M / dM : ℕ) : ℂ) ^ 2) * ((L' / dL : ℕ) : ℂ) ≠ 0 := by positivity
  have hsurjM : Function.Surjective πM := fun a => ⟨(a.val : ZMod M), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
  have hsurjL : Function.Surjective πL := fun a => ⟨(a.val : ZMod L'), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
  -- Generic idempotent / pullback / factor lemmas for ANY `Type 0` index type `U`!
  have hP_pull : ∀ {U : Type} (f : U × ZMod dM × ZMod dM × ZMod dL → ℂ),
      towerFiberAvg3D hdM hdL (towerPullback3D hdM hdL f) = towerPullback3D hdM hdL f := by
    intro U f; funext ⟨u, n, z, d⟩
    unfold towerFiberAvg3D towerPullback3D; dsimp only
    have hD : ∀ n' z' : ZMod M, πM n' = πM n → πM z' = πM z →
        ∑ d' ∈ Finset.univ.filter (fun t : ZMod L' => πL t = πL d), f (u, πM n', πM z', πL d') =
          ((L' / dL : ℕ) : ℂ) * f (u, πM n, πM z, πL d) := by
      intro n' z' hn' hz'
      have h1 : ∑ d' ∈ Finset.univ.filter (fun t : ZMod L' => πL t = πL d), f (u, πM n', πM z', πL d') =
          ∑ _d' ∈ Finset.univ.filter (fun t : ZMod L' => πL t = πL d), f (u, πM n, πM z, πL d) :=
        Finset.sum_congr rfl fun d' hd' => by rw [hn', hz', (Finset.mem_filter.mp hd').2]
      rw [h1, Finset.sum_const, zmod_castHom_fiber_card_b17 hdL (πL d), nsmul_eq_mul]
    have hZ : ∀ n' : ZMod M, πM n' = πM n →
        ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => πM t = πM z),
          ∑ d' ∈ Finset.univ.filter (fun t : ZMod L' => πL t = πL d), f (u, πM n', πM z', πL d') =
        ((M / dM : ℕ) : ℂ) * (((L' / dL : ℕ) : ℂ) * f (u, πM n, πM z, πL d)) := by
      intro n' hn'
      have h1 : ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => πM t = πM z),
          ∑ d' ∈ Finset.univ.filter (fun t : ZMod L' => πL t = πL d), f (u, πM n', πM z', πL d') =
          ∑ _z' ∈ Finset.univ.filter (fun t : ZMod M => πM t = πM z),
            ((L' / dL : ℕ) : ℂ) * f (u, πM n, πM z, πL d) :=
        Finset.sum_congr rfl fun z' hz' => hD n' z' hn' (Finset.mem_filter.mp hz').2
      rw [h1, Finset.sum_const, zmod_castHom_fiber_card_b17 hdM (πM z), nsmul_eq_mul]
    have hN : ∑ n' ∈ Finset.univ.filter (fun t : ZMod M => πM t = πM n),
        ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => πM t = πM z),
          ∑ d' ∈ Finset.univ.filter (fun t : ZMod L' => πL t = πL d), f (u, πM n', πM z', πL d') =
        ((M / dM : ℕ) : ℂ) * (((M / dM : ℕ) : ℂ) * (((L' / dL : ℕ) : ℂ) * f (u, πM n, πM z, πL d))) := by
      have h1 : ∑ n' ∈ Finset.univ.filter (fun t : ZMod M => πM t = πM n),
          ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => πM t = πM z),
            ∑ d' ∈ Finset.univ.filter (fun t : ZMod L' => πL t = πL d), f (u, πM n', πM z', πL d') =
          ∑ _n' ∈ Finset.univ.filter (fun t : ZMod M => πM t = πM n),
            ((M / dM : ℕ) : ℂ) * (((L' / dL : ℕ) : ℂ) * f (u, πM n, πM z, πL d)) :=
        Finset.sum_congr rfl fun n' hn' => hZ n' (Finset.mem_filter.mp hn').2
      rw [h1, Finset.sum_const, zmod_castHom_fiber_card_b17 hdM (πM n), nsmul_eq_mul]
    change (1 / ((((M / dM : ℕ) : ℂ) ^ 2) * ((L' / dL : ℕ) : ℂ))) *
        ∑ n' ∈ Finset.univ.filter (fun t : ZMod M => πM t = πM n),
          ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => πM t = πM z),
            ∑ d' ∈ Finset.univ.filter (fun t : ZMod L' => πL t = πL d), f (u, πM n', πM z', πL d') =
      f (u, πM n, πM z, πL d)
    rw [hN]; field_simp [hqMC, hqLC]
  have hP_factor : ∀ {U : Type} (F : U × ZMod M × ZMod M × ZMod L' → ℂ),
      ∃ f : U × ZMod dM × ZMod dM × ZMod dL → ℂ, towerFiberAvg3D hdM hdL F = towerPullback3D hdM hdL f := by
    intro U F
    refine ⟨fun y => (1 / ((((M / dM : ℕ) : ℂ) ^ 2) * ((L' / dL : ℕ) : ℂ))) *
      ∑ n' ∈ Finset.univ.filter (fun t : ZMod M => πM t = y.2.1),
        ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => πM t = y.2.2.1),
          ∑ d' ∈ Finset.univ.filter (fun t : ZMod L' => πL t = y.2.2.2), F (y.1, n', z', d'), ?_⟩
    funext ⟨u, n, z, d⟩; rfl
  have hP_idem : ∀ {U : Type} (F : U × ZMod M × ZMod M × ZMod L' → ℂ),
      towerFiberAvg3D hdM hdL (towerFiberAvg3D hdM hdL F) = towerFiberAvg3D hdM hdL F := by
    intro U F
    rcases hP_factor F with ⟨f, hf⟩
    rw [hf, hP_pull]
  -- Part 2: Exact `L²(π)` orthogonality & Pythagorean identity!
  have hOrth : ∀ (f : perronSubgroup p hp_odd × ZMod dM × ZMod dM × ZMod dL → ℂ)
      (G : perronSubgroup p hp_odd × ZMod M × ZMod M × ZMod L' → ℂ),
      towerFiberAvg3D hdM hdL G = 0 →
      l2PiInner3D p M L' hp_odd (towerPullback3D hdM hdL f) G = 0 := by
    intro f G hG0
    have hfib0 : ∀ (u : perronSubgroup p hp_odd) (a b : ZMod dM) (e : ZMod dL),
        ∑ n' ∈ Finset.univ.filter (fun t : ZMod M => πM t = a),
          ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => πM t = b),
            ∑ d' ∈ Finset.univ.filter (fun t : ZMod L' => πL t = e), G (u, n', z', d') = 0 := by
      intro u a b e
      rcases hsurjM a with ⟨n, rfl⟩
      rcases hsurjM b with ⟨z, rfl⟩
      rcases hsurjL e with ⟨d, rfl⟩
      have h0 := congrFun hG0 (u, n, z, d)
      unfold towerFiberAvg3D at h0; dsimp only at h0
      have hfac_ne : (1 / ((((M / dM : ℕ) : ℂ) ^ 2) * ((L' / dL : ℕ) : ℂ))) ≠ 0 := one_div_ne_zero hdenC
      exact (mul_eq_zero.mp h0).resolve_left hfac_ne
    unfold l2PiInner3D stationaryProb3D towerPullback3D
    rw [Fintype.sum_prod_type]
    apply Finset.sum_eq_zero; intro u _
    have hpull_u : (∑ s : ZMod M × ZMod M × ZMod L',
        ((stationaryUnitProb p hp_odd u / ((M : ℝ) * (M : ℝ) * (L' : ℝ)) : ℝ) : ℂ) *
          star (f (u, πM s.1, πM s.2.1, πL s.2.2)) * G (u, s)) =
        ((stationaryUnitProb p hp_odd u / ((M : ℝ) * (M : ℝ) * (L' : ℝ)) : ℝ) : ℂ) *
          ∑ n : ZMod M, ∑ z : ZMod M, ∑ d : ZMod L',
            star (f (u, πM n, πM z, πL d)) * G (u, n, z, d) := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type (fun zd : ZMod M × ZMod L' => _), mul_assoc, ← Finset.mul_sum]
    rw [hpull_u]
    suffices hsum0 : ∑ n : ZMod M, ∑ z : ZMod M, ∑ d : ZMod L',
        star (f (u, πM n, πM z, πL d)) * G (u, n, z, d) = 0 by rw [hsum0, mul_zero]
    rw [← Finset.sum_fiberwise_of_maps_to (g := πM) (t := (Finset.univ : Finset (ZMod dM)))
      (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_eq_zero; intro a _
    have hZ_fib : ∀ n ∈ Finset.univ.filter (fun t : ZMod M => πM t = a),
        ∑ z : ZMod M, ∑ d : ZMod L', star (f (u, πM n, πM z, πL d)) * G (u, n, z, d) =
        ∑ b : ZMod dM, ∑ z ∈ Finset.univ.filter (fun t : ZMod M => πM t = b),
          ∑ d : ZMod L', star (f (u, a, b, πL d)) * G (u, n, z, d) := by
      intro n hn
      rw [← Finset.sum_fiberwise_of_maps_to (g := πM) (t := (Finset.univ : Finset (ZMod dM)))
        (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro z hz
      apply Finset.sum_congr rfl; intro d _
      rw [(Finset.mem_filter.mp hn).2, (Finset.mem_filter.mp hz).2]
    rw [Finset.sum_congr rfl hZ_fib, Finset.sum_comm]
    apply Finset.sum_eq_zero; intro b _
    have hD_fib : ∀ n ∈ Finset.univ.filter (fun t : ZMod M => πM t = a),
        ∑ z ∈ Finset.univ.filter (fun t : ZMod M => πM t = b),
          ∑ d : ZMod L', star (f (u, a, b, πL d)) * G (u, n, z, d) =
        ∑ e : ZMod dL, star (f (u, a, b, e)) *
          ∑ z ∈ Finset.univ.filter (fun t : ZMod M => πM t = b),
            ∑ d ∈ Finset.univ.filter (fun t : ZMod L' => πL t = e), G (u, n, z, d) := by
      intro n _
      have h1 : ∀ z ∈ Finset.univ.filter (fun t : ZMod M => πM t = b),
          ∑ d : ZMod L', star (f (u, a, b, πL d)) * G (u, n, z, d) =
          ∑ e : ZMod dL, star (f (u, a, b, e)) *
            ∑ d ∈ Finset.univ.filter (fun t : ZMod L' => πL t = e), G (u, n, z, d) := by
        intro z _
        rw [← Finset.sum_fiberwise_of_maps_to (g := πL) (t := (Finset.univ : Finset (ZMod dL)))
          (fun _ _ => Finset.mem_univ _)]
        apply Finset.sum_congr rfl; intro e _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro d hd
        rw [(Finset.mem_filter.mp hd).2]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro e _; rw [← Finset.mul_sum]
    rw [Finset.sum_congr rfl hD_fib, Finset.sum_comm]
    apply Finset.sum_eq_zero; intro e _
    rw [← Finset.mul_sum, hfib0 u a b e, mul_zero]
  have hPyth : ∀ F : perronSubgroup p hp_odd × ZMod M × ZMod M × ZMod L' → ℂ,
      l2PiSqNorm3D p M L' hp_odd F =
        l2PiSqNorm3D p M L' hp_odd (towerFiberAvg3D hdM hdL F) +
        l2PiSqNorm3D p M L' hp_odd (fun x => F x - towerFiberAvg3D hdM hdL F x) := by
    intro F
    set PF := towerFiberAvg3D hdM hdL F
    set SF : perronSubgroup p hp_odd × ZMod M × ZMod M × ZMod L' → ℂ := fun x => F x - PF x
    have hP_SF : towerFiberAvg3D hdM hdL SF = 0 := by
      funext x
      have hsub : towerFiberAvg3D hdM hdL SF x = towerFiberAvg3D hdM hdL F x - towerFiberAvg3D hdM hdL PF x := by
        unfold towerFiberAvg3D; dsimp only [SF]
        simp_rw [Finset.sum_sub_distrib, mul_sub]
      rw [hsub, show towerFiberAvg3D hdM hdL PF = PF from hP_idem F]; simp [PF]
    rcases hP_factor F with ⟨f, hf⟩
    have hip0 : l2PiInner3D p M L' hp_odd PF SF = 0 := by dsimp only [PF]; rw [hf]; exact hOrth f SF hP_SF
    have hip0_sym : l2PiInner3D p M L' hp_odd SF PF = 0 := by
      have hconj : star (l2PiInner3D p M L' hp_odd PF SF) = l2PiInner3D p M L' hp_odd SF PF := by
        unfold l2PiInner3D
        rw [star_sum]
        apply Finset.sum_congr rfl; intro x _
        rw [star_mul, star_mul, star_star, Complex.star_def, Complex.conj_ofReal]; ring
      rw [← hconj, hip0, star_zero]
    have hpt : ∀ x : perronSubgroup p hp_odd × ZMod M × ZMod M × ZMod L',
        ((‖F x‖ ^ 2 : ℝ) : ℂ) =
          ((‖PF x‖ ^ 2 : ℝ) : ℂ) + ((‖SF x‖ ^ 2 : ℝ) : ℂ) +
            star (PF x) * SF x + star (SF x) * PF x := fun x => by
      have hsplit : F x = PF x + SF x := by dsimp only [SF]; ring
      have hnormC : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
      rw [hnormC (F x), hnormC (PF x), hnormC (SF x), hsplit, star_add]
      ring
    have hC : ((l2PiSqNorm3D p M L' hp_odd F : ℝ) : ℂ) =
        ((l2PiSqNorm3D p M L' hp_odd PF + l2PiSqNorm3D p M L' hp_odd SF : ℝ) : ℂ) := by
      unfold l2PiSqNorm3D
      rw [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_sum, Complex.ofReal_sum]
      simp_rw [Complex.ofReal_mul, hpt, mul_add, Finset.sum_add_distrib]
      have hcross1 : ∑ x : perronSubgroup p hp_odd × ZMod M × ZMod M × ZMod L',
          (stationaryProb3D p M L' hp_odd x : ℂ) * (star (PF x) * SF x) = 0 := by
        have : ∑ x, (stationaryProb3D p M L' hp_odd x : ℂ) * (star (PF x) * SF x) =
            l2PiInner3D p M L' hp_odd PF SF := Finset.sum_congr rfl fun x _ => by ring
        rw [this, hip0]
      have hcross2 : ∑ x : perronSubgroup p hp_odd × ZMod M × ZMod M × ZMod L',
          (stationaryProb3D p M L' hp_odd x : ℂ) * (star (SF x) * PF x) = 0 := by
        have : ∑ x, (stationaryProb3D p M L' hp_odd x : ℂ) * (star (SF x) * PF x) =
            l2PiInner3D p M L' hp_odd SF PF := Finset.sum_congr rfl fun x _ => by ring
        rw [this, hip0_sym]
      rw [hcross1, hcross2, add_zero, add_zero]
    exact Complex.ofReal_injective hC
  -- Part 3: `M^{(3D)}` pullback/fiber-average commutation & complete spectral split!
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
  have hM_pull : ∀ (f : (ZMod p)ˣ × ZMod dM × ZMod dM × ZMod dL → ℂ)
      (x : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L'),
      adelicTransferOp3D p M L' c hp_odd hcoppM (towerPullback3D hdM hdL f) x =
        towerPullback3D hdM hdL (adelicTransferOp3D p dM dL c hp_odd hcoppdM f) x := by
    intro f ⟨u, n, z, d⟩
    unfold adelicTransferOp3D towerPullback3D
    dsimp only [πM] at hπM_upInv
    simp only [map_mul, map_ofNat, map_sub, map_one, map_add, map_intCast, hπM_upInv]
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
        invFun := fun t' => ((uα⁻¹ : (ZMod A)ˣ) : ZMod A) * (t' - β)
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
  have hM_avg : ∀ (F : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L' → ℂ)
      (x : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L'),
      towerFiberAvg3D hdM hdL (adelicTransferOp3D p M L' c hp_odd hcoppM F) x =
        adelicTransferOp3D p M L' c hp_odd hcoppM (towerFiberAvg3D hdM hdL F) x := by
    intro F ⟨u, n, z, d⟩
    have hu2 : IsUnit (2 : ZMod M) := (ZMod.isUnit_iff_coprime 2 M).mpr hcop2M
    have huR : IsUnit ((((ZMod.unitOfCoprime p hcoppM)⁻¹ : (ZMod M)ˣ) : ZMod M) * 2) := (Units.isUnit _).mul hu2
    unfold towerFiberAvg3D adelicTransferOp3D; dsimp only
    simp only [Finset.sum_add_distrib, mul_add]
    congr 1
    · congr 1
      change ∑ n' ∈ Finset.univ.filter (fun t : ZMod M => πM t = πM n),
          ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => πM t = πM z),
            ∑ d' ∈ Finset.univ.filter (fun t : ZMod L' => πL t = πL d),
              F (unitTwo p hp_odd * u, 2 * n', 2 * z', d') =
        ∑ n' ∈ Finset.univ.filter (fun t : ZMod M => πM t = πM (2 * n)),
          ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => πM t = πM (2 * z)),
            ∑ d' ∈ Finset.univ.filter (fun t : ZMod L' => πL t = πL d),
              F (unitTwo p hp_odd * u, n', z', d')
      have hinnerZ : ∀ n' : ZMod M,
          ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => πM t = πM z),
            ∑ d' ∈ Finset.univ.filter (fun t : ZMod L' => πL t = πL d),
              F (unitTwo p hp_odd * u, 2 * n', 2 * z', d') =
          ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => πM t = πM (2 * z)),
            ∑ d' ∈ Finset.univ.filter (fun t : ZMod L' => πL t = πL d),
              F (unitTwo p hp_odd * u, 2 * n', z', d') := fun n' => by
        simpa only [add_zero] using h1d_bij hdM z 2 0 hu2 (fun t =>
          ∑ d' ∈ Finset.univ.filter (fun s : ZMod L' => πL s = πL d), F (unitTwo p hp_odd * u, 2 * n', t, d'))
      simp_rw [hinnerZ]
      simpa only [add_zero] using h1d_bij hdM n 2 0 hu2 (fun t =>
        ∑ z' ∈ Finset.univ.filter (fun s : ZMod M => πM s = πM (2 * z)),
          ∑ d' ∈ Finset.univ.filter (fun s : ZMod L' => πL s = πL d), F (unitTwo p hp_odd * u, t, z', d'))
    · by_cases hu : u = trigUnit p hp_odd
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
          conv_lhs => arg 2; ext n'; arg 2; ext z'; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext n'; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
        rw [hcomm, ← mul_assoc, mul_comm fac, mul_assoc]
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
  have hPull_inj : Function.Injective (towerPullback3D (U := (ZMod p)ˣ) hdM hdL) := by
    intro f1 f2 hEq
    funext ⟨u, a, b, e⟩
    rcases hsurjM a with ⟨n, rfl⟩
    rcases hsurjM b with ⟨z, rfl⟩
    rcases hsurjL e with ⟨d, rfl⟩
    exact congrFun hEq (u, n, z, d)
  have hPull_sum : ∀ (f : (ZMod p)ˣ × ZMod dM × ZMod dM × ZMod dL → ℂ) (u : (ZMod p)ˣ),
      (∑ n : ZMod M, ∑ z : ZMod M, ∑ d : ZMod L', towerPullback3D hdM hdL f (u, n, z, d)) =
        (((M / dM : ℕ) : ℂ) ^ 2) * ((L' / dL : ℕ) : ℂ) *
          ∑ a : ZMod dM, ∑ b : ZMod dM, ∑ e : ZMod dL, f (u, a, b, e) := by
    intro f u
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
        rw [h2, Finset.sum_const, zmod_castHom_fiber_card_b17 hBA a, nsmul_eq_mul]
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    change ∑ n : ZMod M, ∑ z : ZMod M, ∑ d : ZMod L', f (u, πM n, πM z, πL d) = _
    have hD : ∀ n z : ZMod M, ∑ d : ZMod L', f (u, πM n, πM z, πL d) =
        ((L' / dL : ℕ) : ℂ) * ∑ e : ZMod dL, f (u, πM n, πM z, e) := fun n z =>
      hgroup hdL (fun e => f (u, πM n, πM z, e))
    simp_rw [hD, ← Finset.mul_sum]
    have hZ : ∀ n : ZMod M, ∑ z : ZMod M, ∑ e : ZMod dL, f (u, πM n, πM z, e) =
        ((M / dM : ℕ) : ℂ) * ∑ b : ZMod dM, ∑ e : ZMod dL, f (u, πM n, b, e) := fun n =>
      hgroup hdM (fun b => ∑ e : ZMod dL, f (u, πM n, b, e))
    simp_rw [hZ, ← Finset.mul_sum]
    rw [hgroup hdM (fun a => ∑ b : ZMod dM, ∑ e : ZMod dL, f (u, a, b, e))]; ring
  have hPull_zm_iff : ∀ f : (ZMod p)ˣ × ZMod dM × ZMod dM × ZMod dL → ℂ,
      IsThreeDimZeroMeanFull p M L' (towerPullback3D hdM hdL f) ↔ IsThreeDimZeroMeanFull p dM dL f := by
    intro f
    constructor
    · intro hM u
      have h1 := hM u
      rw [hPull_sum f u] at h1
      exact (mul_eq_zero.mp h1).resolve_left hdenC
    · intro hd u; rw [hPull_sum f u, hd u, mul_zero]
  have hP_zm : ∀ F : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L' → ℂ,
      IsThreeDimZeroMeanFull p M L' F → IsThreeDimZeroMeanFull p M L' (towerFiberAvg3D hdM hdL F) := by
    intro F hF u
    rcases hP_factor F with ⟨f, hf⟩
    rw [hf, hPull_sum f u]
    have hsum_f : ∑ a : ZMod dM, ∑ b : ZMod dM, ∑ e : ZMod dL, f (u, a, b, e) =
        (1 / ((((M / dM : ℕ) : ℂ) ^ 2) * ((L' / dL : ℕ) : ℂ))) *
          ∑ n : ZMod M, ∑ z : ZMod M, ∑ d : ZMod L', F (u, n, z, d) := by
      have hf_eq : ∀ a b e, f (u, a, b, e) =
          (1 / ((((M / dM : ℕ) : ℂ) ^ 2) * ((L' / dL : ℕ) : ℂ))) *
            ∑ n' ∈ Finset.univ.filter (fun t : ZMod M => πM t = a),
              ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => πM t = b),
                ∑ d' ∈ Finset.univ.filter (fun t : ZMod L' => πL t = e), F (u, n', z', d') := by
        intro a b e
        rcases hsurjM a with ⟨n, rfl⟩
        rcases hsurjM b with ⟨z, rfl⟩
        rcases hsurjL e with ⟨d, rfl⟩
        have h := congrFun hf (u, n, z, d)
        exact h.symm
      simp_rw [hf_eq, ← Finset.mul_sum]
      congr 1
      have h1 : ∀ n' z' : ZMod M,
          ∑ e : ZMod dL, ∑ d' ∈ Finset.univ.filter (fun t : ZMod L' => πL t = e), F (u, n', z', d') =
            ∑ d' : ZMod L', F (u, n', z', d') := fun n' z' =>
        Finset.sum_fiberwise_of_maps_to (g := πL) (t := Finset.univ) (fun _ _ => Finset.mem_univ _) _
      have h2 : ∀ n' : ZMod M,
          ∑ b : ZMod dM, ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => πM t = b),
            ∑ d' : ZMod L', F (u, n', z', d') = ∑ z' : ZMod M, ∑ d' : ZMod L', F (u, n', z', d') := fun n' =>
        Finset.sum_fiberwise_of_maps_to (g := πM) (t := Finset.univ) (fun _ _ => Finset.mem_univ _) _
      have h3 : ∑ a : ZMod dM, ∑ n' ∈ Finset.univ.filter (fun t : ZMod M => πM t = a),
          ∑ z' : ZMod M, ∑ d' : ZMod L', F (u, n', z', d') =
          ∑ n' : ZMod M, ∑ z' : ZMod M, ∑ d' : ZMod L', F (u, n', z', d') :=
        Finset.sum_fiberwise_of_maps_to (g := πM) (t := Finset.univ) (fun _ _ => Finset.mem_univ _) _
      have hswap1 : ∀ a b, ∑ e : ZMod dL,
          ∑ n' ∈ Finset.univ.filter (fun t : ZMod M => πM t = a),
            ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => πM t = b),
              ∑ d' ∈ Finset.univ.filter (fun t : ZMod L' => πL t = e), F (u, n', z', d') =
          ∑ n' ∈ Finset.univ.filter (fun t : ZMod M => πM t = a),
            ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => πM t = b), ∑ d' : ZMod L', F (u, n', z', d') := by
        intro a b
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro n' _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro z' _
        exact h1 n' z'
      simp_rw [hswap1]
      have hswap2 : ∀ a, ∑ b : ZMod dM,
          ∑ n' ∈ Finset.univ.filter (fun t : ZMod M => πM t = a),
            ∑ z' ∈ Finset.univ.filter (fun t : ZMod M => πM t = b), ∑ d' : ZMod L', F (u, n', z', d') =
          ∑ n' ∈ Finset.univ.filter (fun t : ZMod M => πM t = a),
            ∑ z' : ZMod M, ∑ d' : ZMod L', F (u, n', z', d') := by
        intro a; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro n' _; exact h2 n'
      simp_rw [hswap2]; exact h3
    rw [hsum_f, hF u, mul_zero, mul_zero]
  have hSpec_up : ∀ (lam : ℂ) (f : (ZMod p)ˣ × ZMod dM × ZMod dM × ZMod dL → ℂ),
      IsThreeDimZeroMeanFull p dM dL f → (∃ x, f x ≠ 0) →
      (∀ x, adelicTransferOp3D p dM dL c hp_odd hcoppdM f x = lam * f x) →
      ∃ F : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L' → ℂ,
        IsThreeDimZeroMeanFull p M L' F ∧ (∃ x, F x ≠ 0) ∧
        ∀ x, adelicTransferOp3D p M L' c hp_odd hcoppM F x = lam * F x := by
    intro lam f hf ⟨⟨u0, a0, b0, e0⟩, hne⟩ heig
    rcases hsurjM a0 with ⟨n0, rfl⟩
    rcases hsurjM b0 with ⟨z0, rfl⟩
    rcases hsurjL e0 with ⟨d0, rfl⟩
    refine ⟨towerPullback3D hdM hdL f, (hPull_zm_iff f).mpr hf, ⟨(u0, n0, z0, d0), hne⟩, fun x => ?_⟩
    rw [hM_pull f x]; exact heig _
  have hSpec_split : ∀ (lam : ℂ) (F : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L' → ℂ),
      IsThreeDimZeroMeanFull p M L' F → (∃ x, F x ≠ 0) →
      (∀ x, adelicTransferOp3D p M L' c hp_odd hcoppM F x = lam * F x) →
      (∃ f : (ZMod p)ˣ × ZMod dM × ZMod dM × ZMod dL → ℂ,
        IsThreeDimZeroMeanFull p dM dL f ∧ (∃ x, f x ≠ 0) ∧
        ∀ x, adelicTransferOp3D p dM dL c hp_odd hcoppdM f x = lam * f x) ∨
      (∃ G : (ZMod p)ˣ × ZMod M × ZMod M × ZMod L' → ℂ,
        IsThreeDimZeroMeanFull p M L' G ∧ towerFiberAvg3D hdM hdL G = 0 ∧ (∃ x, G x ≠ 0) ∧
        ∀ x, adelicTransferOp3D p M L' c hp_odd hcoppM G x = lam * G x) := by
    intro lam F hF hne heig
    by_cases hPF : towerFiberAvg3D hdM hdL F = 0
    · exact Or.inr ⟨F, hF, hPF, hne, heig⟩
    · left
      rcases hP_factor F with ⟨f, hf⟩
      have hf_ne : ∃ y, f y ≠ 0 := by
        by_contra hall; push Not at hall
        apply hPF; rw [hf]; funext x; exact hall _
      have hf_zm : IsThreeDimZeroMeanFull p dM dL f := (hPull_zm_iff f).mp (hf ▸ hP_zm F hF)
      have hf_eig : ∀ y, adelicTransferOp3D p dM dL c hp_odd hcoppdM f y = lam * f y := by
        have hEq_fun : towerPullback3D hdM hdL (adelicTransferOp3D p dM dL c hp_odd hcoppdM f) =
            towerPullback3D hdM hdL (fun y => lam * f y) := by
          funext x
          rw [← hM_pull f x, ← hf, ← hM_avg F x]
          have hlin : towerFiberAvg3D hdM hdL (adelicTransferOp3D p M L' c hp_odd hcoppM F) x =
              lam * towerFiberAvg3D hdM hdL F x := by
            unfold towerFiberAvg3D
            simp_rw [heig, ← Finset.mul_sum]; ring
          rw [hlin, hf]; rfl
        exact fun y => congrFun (hPull_inj hEq_fun) y
      exact ⟨f, hf_zm, hf_ne, hf_eig⟩
  -- Part 4: Primitive `z`-shell inclusion inside `ker(towerFiberAvg3D)`!
  have hPrimZ : ∀ (q e : ℕ) [NeZero (q ^ (e + 1))] [NeZero (q ^ e)],
      2 ≤ q →
      ∀ (ξ : ZMod (q ^ (e + 1))), ¬ (q ∣ ξ.val) →
      ∀ (g : (ZMod p)ˣ × ZMod (q ^ (e + 1)) × ZMod L' → ℂ),
        towerFiberAvg3D (⟨q, by rw [pow_succ]⟩ : q ^ e ∣ q ^ (e + 1)) (dvd_refl L')
          (fun x : (ZMod p)ˣ × ZMod (q ^ (e + 1)) × ZMod (q ^ (e + 1)) × ZMod L' =>
            g (x.1, x.2.1, x.2.2.2) * charMod (q ^ (e + 1)) (ξ * x.2.2.1)) = 0 := by
    intro q e _ _ hq2 ξ hq_ndvd g
    have : NeZero q := ⟨by omega⟩
    have hq_pos : 0 < q := by omega
    have hqe_pos : 0 < q ^ e := Nat.pow_pos hq_pos
    set hdq : q ^ e ∣ q ^ (e + 1) := ⟨q, by rw [pow_succ]⟩
    set πq : ZMod (q ^ (e + 1)) →+* ZMod (q ^ e) := ZMod.castHom hdq (ZMod (q ^ e))
    funext ⟨u, n, z, d⟩
    unfold towerFiberAvg3D; dsimp only
    suffices hz0 : ∀ n' d', ∑ z' ∈ Finset.univ.filter (fun t : ZMod (q ^ (e + 1)) => πq t = πq z),
        g (u, n', d') * charMod (q ^ (e + 1)) (ξ * z') = 0 by
      have h1 : ∀ n' ∈ Finset.univ.filter (fun t : ZMod (q ^ (e + 1)) => πq t = πq n),
          ∑ z' ∈ Finset.univ.filter (fun t : ZMod (q ^ (e + 1)) => πq t = πq z),
            ∑ d' ∈ Finset.univ.filter (fun t : ZMod L' => ZMod.castHom (dvd_refl L') (ZMod L') t = ZMod.castHom (dvd_refl L') (ZMod L') d),
              g (u, n', d') * charMod (q ^ (e + 1)) (ξ * z') = 0 := by
        intro n' _
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero; intro d' _; exact hz0 n' d'
      rw [Finset.sum_congr rfl h1, Finset.sum_const_zero, mul_zero]; rfl
    intro n' d'
    rw [← Finset.mul_sum]
    suffices hchar0 : ∑ z' ∈ Finset.univ.filter (fun t : ZMod (q ^ (e + 1)) => πq t = πq z),
        charMod (q ^ (e + 1)) (ξ * z') = 0 by rw [hchar0, mul_zero]
    let ψ : ZMod q → ZMod (q ^ (e + 1)) := fun k => z + ((q ^ e * k.val : ℕ) : ZMod (q ^ (e + 1)))
    have hψ_inj : Function.Injective ψ := by
      intro k1 k2 hEq
      have hdiff : ((q ^ e * k1.val : ℕ) : ZMod (q ^ (e + 1))) = ((q ^ e * k2.val : ℕ) : ZMod (q ^ (e + 1))) :=
        add_left_cancel hEq
      have hlt1 : q ^ e * k1.val < q ^ (e + 1) := by
        rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_left k1.val_lt hqe_pos
      have hlt2 : q ^ e * k2.val < q ^ (e + 1) := by
        rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_left k2.val_lt hqe_pos
      have hv := congrArg ZMod.val hdiff
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
      have hk_val : k1.val = k2.val := Nat.eq_of_mul_eq_mul_left hqe_pos hv
      rw [← ZMod.natCast_zmod_val k1, ← ZMod.natCast_zmod_val k2, hk_val]
    have hψ_img : Finset.univ.image ψ = Finset.univ.filter (fun t : ZMod (q ^ (e + 1)) => πq t = πq z) := by
      apply Finset.eq_of_subset_of_card_le
      · intro t ht
        rcases Finset.mem_image.mp ht with ⟨k, _, rfl⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp only [ψ]
        rw [map_add, map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
      · rw [Finset.card_image_of_injective _ hψ_inj, Finset.card_univ, ZMod.card q,
          zmod_castHom_fiber_card_b17 hdq (πq z), pow_succ, Nat.mul_div_cancel_left q hqe_pos]
    rw [← hψ_img, Finset.sum_image (fun a _ b _ h => hψ_inj h)]
    have hterm : ∀ k : ZMod q,
        charMod (q ^ (e + 1)) (ξ * ψ k) = charMod (q ^ (e + 1)) (ξ * z) * charMod q ((ξ.val : ZMod q) * k) := by
      intro k
      dsimp only [ψ]
      rw [mul_add, charMod_add_b17]
      congr 1
      have harg_eq : ξ * ((q ^ e * k.val : ℕ) : ZMod (q ^ (e + 1))) =
          ((((q ^ e * (ξ.val * k.val) : ℕ) : ℤ)) : ZMod (q ^ (e + 1))) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val ξ]
        push_cast; ring
      have harg_q : (ξ.val : ZMod q) * k = ((((ξ.val * k.val : ℕ) : ℤ)) : ZMod q) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val k]
        push_cast; rfl
      rw [harg_eq, harg_q, charMod_intCast_b17, charMod_intCast_b17]
      congr 2; push_cast
      have hqeC : ((q : ℂ) ^ e) ≠ 0 := pow_ne_zero e (by exact_mod_cast (by omega : q ≠ 0))
      have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      have hqpow : ((q : ℂ) ^ (e + 1)) = (q : ℂ) ^ e * (q : ℂ) := pow_succ (q : ℂ) e
      rw [hqpow]; field_simp [hqeC, hqC]
    simp_rw [hterm, ← Finset.mul_sum]
    have hξq_nz : (ξ.val : ZMod q) ≠ 0 := by
      intro h0; exact hq_ndvd ((ZMod.natCast_eq_zero_iff ξ.val q).mp h0)
    have hsum_q : ∑ k : ZMod q, charMod q ((ξ.val : ZMod q) * k) = 0 := by
      have h := charMod_sum_eq_b17 (ξ.val : ZMod q)
      simp only [hξq_nz, ↓reduceIte] at h
      simpa [mul_comm] using h
    rw [hsum_q, mul_zero]
  exact ⟨⟨hP_pull, fun F => ⟨hP_idem F, hP_factor F⟩⟩, ⟨hOrth, hPyth⟩, ⟨hSpec_up, hSpec_split⟩, hPrimZ⟩

/-! ## §5. Master Capstone -/

/-- **Phase 25 Pillar 3 Batch 17 Master Capstone**:
Unifies the exact `k = 1` zero-dissipation collision & quantitative `3D` `z`-dephasing obstruction (`§1`),
the explicit `1D` solvable-amenability Følner box fixed-`k` `L²(π)` obstruction & uniform contraction barrier (`§2`),
the universal `(-1/(p - 2))`-cycle Perron submatrix law with exact two-sided analytic bounds & infinite
`3x+1` vs `5x+1`/`7x+1` Mersenne exactness dichotomy (`§3`), and the universal `3D` tower `L²(π)`-orthogonal
direct-sum & pure-shell spectral split (`§4`). -/
theorem universal_fixed_step_l2_amenability_fixed_point_cycle_perron_and_tower_orthogonality_master :
    (∀ (p M L' : ℕ) (c : ℤ) [Fact (Nat.Prime p)] [NeZero M] [NeZero L']
      (hp_odd : p % 2 = 1), 2 ≤ M → ∀ (hcopM : Nat.Coprime M (2 * p)),
      let hcoppM : Nat.Coprime p M := (hcopM.coprime_dvd_right (dvd_mul_left p 2)).symm
      ∃ F : perronSubgroup p hp_odd × ZMod M × ZMod M × ZMod L' → ℂ,
        IsZeroMean3D p M L' hp_odd F ∧
        l2PiNorm3D p M L' hp_odd F = 1 ∧
        ∀ k : ℕ, 1 - 2 * Real.pi * |(c : ℝ)| * (((2 : ℝ) ^ k) - 1) / (M : ℝ) ≤
          l2PiNorm3D p M L' hp_odd ((markovOp3D p M L' c hp_odd hcoppM)^[k] F)) ∧
    (∀ (p : ℕ) [Fact (Nat.Prime p)], 3 ≤ p → ∀ (hp_odd : p % 2 = 1) (k : ℕ) (θ : ℝ), θ < 1 →
      ¬ ∀ (M : ℕ) [NeZero M], 2 ≤ M → ∀ (hcopM : Nat.Coprime M (2 * p)),
        let hcoppM : Nat.Coprime p M := (hcopM.coprime_dvd_right (dvd_mul_left p 2)).symm
        ∀ g : perronSubgroup p hp_odd × ZMod M → ℂ,
          IsZeroMean1D p M hp_odd g →
          l2PiNorm1D p M hp_odd ((markovOp1D p M hp_odd hcoppM)^[k] g) ≤ θ * l2PiNorm1D p M hp_odd g) ∧
    (∀ (p L : ℕ) [NeZero L], 2 ≤ p → 2 ≤ L →
      ∃! lamStar : ℝ, 1 < lamStar ∧ cycleCharPoly p L lamStar = 0 ∧
        (((p : ℝ) + 1) / (p : ℝ)) ^ ((1 : ℝ) / (L : ℝ)) < lamStar ∧
        lamStar < ((p : ℝ) / ((p : ℝ) - 1)) ^ ((1 : ℝ) / (L : ℝ))) ∧
    ((∀ L : ℕ, 3 ≤ L →
        ((2 : ZMod (2 ^ L - 1)) ^ ((L - 2) + 1) + ((3 - 2 : ℕ) : ZMod (2 ^ L - 1))) =
          (3 : ZMod (2 ^ L - 1)) * (2 : ZMod (2 ^ L - 1)) ^ (L - 1)) ∧
     (∀ L : ℕ, 3 ≤ L → Nat.Coprime (2 ^ L - 1) 15 →
        ∀ (j k : ℕ), 1 ≤ j → j < L → k < L →
          ((2 : ZMod (2 ^ L - 1)) ^ (j + 1) + ((5 - 2 : ℕ) : ZMod (2 ^ L - 1))) ≠
            (5 : ZMod (2 ^ L - 1)) * (2 : ZMod (2 ^ L - 1)) ^ k) ∧
     (∀ L : ℕ, 2 ≤ L → Nat.Coprime (2 ^ L - 1) 70 →
        ∀ (j k : ℕ), 1 ≤ j → j < L → k < L →
          ((2 : ZMod (2 ^ L - 1)) ^ (j + 1) + ((7 - 2 : ℕ) : ZMod (2 ^ L - 1))) ≠
            (7 : ZMod (2 ^ L - 1)) * (2 : ZMod (2 ^ L - 1)) ^ k)) ∧
    (∀ (p M L' dM dL : ℕ) [Fact (Nat.Prime p)] [NeZero M] [NeZero L'] [NeZero dM] [NeZero dL]
      (hp_odd : p % 2 = 1), Nat.Coprime M (2 * p) → ∀ (hdM : dM ∣ M) (hdL : dL ∣ L')
      (F : perronSubgroup p hp_odd × ZMod M × ZMod M × ZMod L' → ℂ),
      l2PiSqNorm3D p M L' hp_odd F =
        l2PiSqNorm3D p M L' hp_odd (towerFiberAvg3D hdM hdL F) +
        l2PiSqNorm3D p M L' hp_odd (fun x => F x - towerFiberAvg3D hdM hdL F x)) := by
  have hS3 := universal_fixed_point_cycle_perron_law_and_mersenne_exactness_dichotomy
  refine ⟨?_, ?_, ?_, hS3.2.2.2, ?_⟩
  · intro p M L' c _ _ _ hp_odd hM2 hcopM
    exact (universal_exact_one_step_collision_and_3d_dephasing_l2_obstruction (p := p) (M := M) (L' := L') (c := c)
      hp_odd hM2 hcopM).2.2.2
  · intro p _ hp3 hp_odd k θ hθ
    exact (universal_1d_solvable_folner_fixed_k_l2_obstruction hp3 hp_odd).2 k θ hθ
  · intro p L _ hp2 hL2
    obtain ⟨lamStar, ⟨h1, h2, _, hlo, hhi, _, _, _⟩, _⟩ := (hS3.1 p L hp2 hL2).2
    refine ⟨lamStar, ⟨h1, h2, hlo, hhi⟩, ?_⟩
    rintro r ⟨hr1, hr2, _, _⟩
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    by_contra hne
    have hmono : ∀ {x y : ℝ}, 1 ≤ x → x < y → cycleCharPoly p L x < cycleCharPoly p L y := by
      intro x y hx1 hxy
      have hfac : ∀ z : ℝ, cycleCharPoly p L z = z ^ (L - 1) * (z - 1 / (p : ℝ)) - 1 := fun z => by
        unfold cycleCharPoly
        have hpow : z ^ L = z ^ (L - 1) * z := by rw [← pow_succ, show L - 1 + 1 = L by omega]
        rw [hpow]; ring
      rw [hfac x, hfac y]
      have h1p_lt1 : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
      have hmul := mul_lt_mul'' (pow_lt_pow_left₀ (n := L - 1) hxy (by linarith) (by omega))
        (by linarith : x - 1 / (p : ℝ) < y - 1 / (p : ℝ)) (pow_nonneg (by linarith) _) (by linarith)
      linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hmono hr1.le hlt; linarith
    · have := hmono h1.le hgt; linarith
  · intro p M L' dM dL _ _ _ _ _ hp_odd hcopM hdM hdL F
    exact (universal_3d_tower_orthogonal_direct_sum_and_pure_shell_split (p := p) (M := M) (L' := L')
      (dM := dM) (dL := dL) (c := 0) hp_odd hcopM hdM hdL).2.1.2 F

end UniversalFixedStepL2AmenabilityObstructionFixedPointCyclePerronLawAndTowerOrthogonality

end
