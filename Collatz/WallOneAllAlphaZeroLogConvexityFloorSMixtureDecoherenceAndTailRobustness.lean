module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Wall 1 — All-`α` Zero-Log Convexity Floor, Exact `4`-Term Excess-Cancellation Budget,
# Exact `i_2 = D̄ · η` S-Mixture De-Coherence, Closed-Form `m = 2` Syracuse Carry, & Calibrations (`[NX1 + NY1 + NZ1a]`)

100% pure real-valued theory (no `Collatz/` dependencies, no finite lookup tables):
- **Section 0**: Finite probability laws, `α`-Rényi moments, fluctuation energy, variance,
  and the `m = 2` Syracuse carry action on `ZMod (3 ^ (k + 2))`.
- **Section 1**: Exact Cauchy–Lagrange mean-value representation of the scalar `α`-Bregman
  divergence `u^α - v^α - α v^{α-1}(u - v) = (α(α-1)/2) d^{α-2} (u - v)^2` (`d ∈ (min u v, max u v)`)
  for all `α > 1` and `u, v ≥ 0`, yielding the refined per-slice zero-log lower bound for all
  `α ∈ (1, 2]`, exact `α = 2` equality, strictness for `α < 2`, and the complementary `α ≥ 2`
  two-sided sandwich.
- **Section 2**: Universal multi-residue `S`-mixture Rényi-`α` gap `I_α` and hierarchy
  `0 ≤ LB_coarse ≤ LB_refined ≤ I_α`, exact `α = 2` zero-slack identity, `α = 3/2` square-root
  specialization, strict positivity criterion, and all-`α` carry+mixture subadditivity gain.
- **Section 3**: Exact `α = 2` `S`-mixture de-coherence factorization `i_2 = D̄ · η`, carry-damping
  energy cap `η ≤ 1 - 1/(N · Coll_k)`, pairwise `L^2` slice-overlap identities, orthonormal-mode
  antenna-subset decomposition & enrichment identity, and the closed-form `m = 2` Syracuse carry
  law `C_2 = 2^{-S}(3 + 2^{S_1})` with automatic `3ℤ`-voidness on `ZMod 9`.
- **Section 4**: Three mandatory sharp calibrations & epistemic falsifications:
  - (4A) Analytic tail-lift family proving the coarse max-over-slices floor collapses arbitrarily
    close to `0` (`< δ`) while `[NY1]`'s refined per-slice floor stays uniformly bounded below by
    `(7/128) α(α - 1) > 0`;
  - (4B) Exact rational decoupling witness proving `D̄(B) > D̄(A)` can coexist with `i_2(A) > i_2(B)`
    via higher fluctuation energy `η(A) > η(B)` (explicitly keeping large-`k` `SHIFT` vs `TRUE`
    `D̄` crossing marked as open);
  - (4C) Exact `α = 3/2` strict separation witness `0 < LB_coarse < LB_refined < I_{3/2}`.
- **Section 5**: Unified Wave 43 Grand Master Capstone.
-/

@[expose] public section

namespace WallOneAllAlphaZeroLogConvexityFloorSMixtureDecoherenceAndTailRobustness

open Finset BigOperators

-- =================================================================================================
-- SECTION 0: Shared Finite-State Probability, Fluctuation Energy, & Syracuse Carry Primitives
-- =================================================================================================

/-- A finite probability distribution on a `Fintype`. -/
def IsProbDist {α : Type*} [Fintype α] (μ : α → ℝ) : Prop :=
  (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1

/-- The unnormalized `a`-th Rényi power sum `Φ_a(μ) = ∑_x μ(x)^a`. -/
noncomputable def renyiMoment {α : Type*} [Fintype α] (a : ℝ) (μ : α → ℝ) : ℝ :=
  ∑ x, (μ x) ^ a

/-- The normalized density `a`-moment `E_a(μ) = E[h^a] = |α|^{a - 1} ∑_x μ(x)^a`. -/
noncomputable def renyiDensityMoment {α : Type*} [Fintype α] (a : ℝ) (μ : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ) ^ (a - 1) * renyiMoment a μ

/-- The `a`-th carry-smoothing deficit `C_a = ∑_r p_r^a ∑_s lam_{r,s} (Φ_a(p_k) - Φ_a(μ_{r,s}))`. -/
noncomputable def sMixCarryDeficit {ρ σ Y : Type*} [Fintype ρ] [Fintype σ] [Fintype Y]
    (a : ℝ) (pr : ρ → ℝ) (pk : Y → ℝ) (lam : ρ → σ → ℝ) (μ : ρ → σ → Y → ℝ) : ℝ :=
  ∑ r, (pr r) ^ a * ∑ s, lam r s * (renyiMoment a pk - renyiMoment a (μ r s))

/-- The collision probability `Coll(μ) = ∑_x μ(x)^2`. -/
def collProb {α : Type*} [Fintype α] (μ : α → ℝ) : ℝ :=
  ∑ x, (μ x) ^ 2

/-- The centered `L^2` fluctuation energy `∑_x (μ(x) - 1/|α|)^2`. -/
noncomputable def fluctEnergy {α : Type*} [Fintype α] (μ : α → ℝ) : ℝ :=
  ∑ x, (μ x - 1 / (Fintype.card α : ℝ)) ^ 2

/-- Weighted mean of a real observable `f` under weights `w`. -/
def weightedMean {σ : Type*} [Fintype σ] (w f : σ → ℝ) : ℝ :=
  ∑ s, w s * f s

/-- Weighted variance `∑_s w(s) (f(s) - ∑_t w(t) f(t))^2`. -/
def weightedVar {σ : Type*} [Fintype σ] (w f : σ → ℝ) : ℝ :=
  ∑ s, w s * (f s - weightedMean w f) ^ 2

/-- Scalar `a`-Bregman divergence `u^a - v^a - a v^{a-1}(u - v)`. -/
noncomputable def bregmanPow (a u v : ℝ) : ℝ :=
  u ^ a - v ^ a - a * v ^ (a - 1) * (u - v)

/-- Zero-guarded refined quadratic weight `max(u, v)^{a-2} (u - v)^2`. -/
noncomputable def refinedQuad (a u v : ℝ) : ℝ :=
  if max u v = 0 then 0 else (max u v) ^ (a - 2) * (u - v) ^ 2

/-- Pointwise mixture `ν(r, y) = ∑_s lam(r, s) μ(r, s, y)`. -/
def sliceMixture {ρ σ Y : Type*} [Fintype σ]
    (lam : ρ → σ → ℝ) (μ : ρ → σ → Y → ℝ) (r : ρ) (y : Y) : ℝ :=
  ∑ s, lam r s * μ r s y

/-- Exact multi-residue `S`-mixture Rényi-`a` gap `I_a`. -/
noncomputable def sMixGap {ρ σ Y : Type*} [Fintype ρ] [Fintype σ] [Fintype Y]
    (a : ℝ) (pr : ρ → ℝ) (lam : ρ → σ → ℝ) (μ : ρ → σ → Y → ℝ) : ℝ :=
  ∑ r, (pr r) ^ a *
    ((∑ s, lam r s * renyiMoment a (μ r s)) - renyiMoment a (sliceMixture lam μ r))

/-- Refined per-slice zero-log convexity floor (`[NY1]`) for `I_a`. -/
noncomputable def sMixRefinedFloor {ρ σ Y : Type*} [Fintype ρ] [Fintype σ] [Fintype Y]
    (a : ℝ) (pr : ρ → ℝ) (lam : ρ → σ → ℝ) (μ : ρ → σ → Y → ℝ) : ℝ :=
  (a * (a - 1) / 2) * ∑ r, (pr r) ^ a *
    ∑ y, ∑ s, lam r s * refinedQuad a (μ r s y) (sliceMixture lam μ r y)

/-- Coarse envelope-max zero-log convexity floor (`[NX1]`) for `I_a`. -/
noncomputable def sMixCoarseFloor {ρ σ Y : Type*} [Fintype ρ] [Fintype σ] [Fintype Y]
    (a : ℝ) (pr : ρ → ℝ) (lam : ρ → σ → ℝ) (μ : ρ → σ → Y → ℝ) (M : ρ → Y → ℝ) : ℝ :=
  (a * (a - 1) / 2) * ∑ r, (pr r) ^ a *
    ∑ y, (if M r y = 0 then 0 else (M r y) ^ (a - 2)) *
      weightedVar (lam r) (fun s => μ r s y)

/-- Total `α = 2` carry-surviving slice fluctuation energy `En`. -/
noncomputable def sMixFluctEnergy {ρ σ Y : Type*} [Fintype ρ] [Fintype σ] [Fintype Y]
    (pr : ρ → ℝ) (lam : ρ → σ → ℝ) (μ : ρ → σ → Y → ℝ) : ℝ :=
  ∑ r, (pr r) ^ 2 * ∑ s, lam r s * fluctEnergy (μ r s)

/-- Normalized `α = 2` `S`-mixture gap `i_2 = I_2 / (Coll(p_r) · Coll(p_k))`. -/
noncomputable def sMixNormGap {ρ σ Y : Type*} [Fintype ρ] [Fintype σ] [Fintype Y]
    (pr : ρ → ℝ) (pk : Y → ℝ) (lam : ρ → σ → ℝ) (μ : ρ → σ → Y → ℝ) : ℝ :=
  sMixGap 2 pr lam μ / (collProb pr * collProb pk)

/-- Normalized carry-surviving fluctuation energy `η = En / (Coll(p_r) · Coll(p_k))`. -/
noncomputable def sMixEta {ρ σ Y : Type*} [Fintype ρ] [Fintype σ] [Fintype Y]
    (pr : ρ → ℝ) (pk : Y → ℝ) (lam : ρ → σ → ℝ) (μ : ρ → σ → Y → ℝ) : ℝ :=
  sMixFluctEnergy pr lam μ / (collProb pr * collProb pk)

/-- Energy-weighted mean de-coherence `D̄ = I_2 / En` (zero when `En = 0`). -/
noncomputable def sMixMeanDecoh {ρ σ Y : Type*} [Fintype ρ] [Fintype σ] [Fintype Y]
    (pr : ρ → ℝ) (lam : ρ → σ → ℝ) (μ : ρ → σ → Y → ℝ) : ℝ :=
  if sMixFluctEnergy pr lam μ = 0 then 0 else sMixGap 2 pr lam μ / sMixFluctEnergy pr lam μ

/-- Canonical unit `2` in `ZMod (3 ^ L)`. -/
def twoUnit3 (L : ℕ) : (ZMod (3 ^ L))ˣ :=
  ZMod.unitOfCoprime 2 (Nat.Coprime.pow_right L (by decide : Nat.Coprime 2 3))

/-- Multiplicative inverse of `2^v` in `ZMod (3 ^ L)`. -/
def invTwoPow3 (L v : ℕ) : ZMod (3 ^ L) :=
  (((twoUnit3 L)⁻¹ ^ v : (ZMod (3 ^ L))ˣ) : ZMod (3 ^ L))

/-- Single affine Syracuse step `x ↦ 2^{-v}(3x + 1)` on `ZMod (3 ^ L)`. -/
def syrStepZMod3 (L v : ℕ) (x : ZMod (3 ^ L)) : ZMod (3 ^ L) :=
  invTwoPow3 L v * (3 * x + 1)

/-- Closed-form `m = 2` Syracuse carry `C_2(S_1, S) = 2^{-S}(3 + 2^{S_1})` in `ZMod (3 ^ L)`. -/
def syrCarry2ZMod3 (L S1 S : ℕ) : ZMod (3 ^ L) :=
  invTwoPow3 L S * (3 + (2 : ZMod (3 ^ L)) ^ S1)

-- Basic elementary helpers on `IsProbDist`, `fluctEnergy`, `weightedVar`, `sliceMixture`

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)

private lemma sliceMixture_isProb {ρ σ Y : Type*} [Fintype σ] [Fintype Y]
    (lam : ρ → σ → ℝ) (μ : ρ → σ → Y → ℝ)
    (hlam : ∀ r, IsProbDist (lam r)) (hμ : ∀ r s, IsProbDist (μ r s)) (r : ρ) :
    IsProbDist (sliceMixture lam μ r) := by
  refine ⟨fun y => Finset.sum_nonneg fun s _ => mul_nonneg ((hlam r).1 s) ((hμ r s).1 y), ?_⟩
  unfold sliceMixture
  rw [Finset.sum_comm]
  calc
    ∑ s, ∑ y, lam r s * μ r s y
        = ∑ s, lam r s * ∑ y, μ r s y := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Finset.mul_sum]
    _ = ∑ s, lam r s * 1 := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [(hμ r s).2]
    _ = 1 := by simp only [mul_one, (hlam r).2]

private lemma fluctEnergy_eq_collProb_sub {α : Type*} [Fintype α] [Nonempty α]
    (μ : α → ℝ) (hμ : IsProbDist μ) :
    fluctEnergy μ = collProb μ - 1 / (Fintype.card α : ℝ) := by
  have hN : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold fluctEnergy collProb
  have hexp : ∀ x : α,
      (μ x - 1 / (Fintype.card α : ℝ)) ^ 2 =
        (μ x) ^ 2 - 2 * (1 / (Fintype.card α : ℝ)) * μ x + (1 / (Fintype.card α : ℝ)) ^ 2 := by
    intro x; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hμ.2]
  field_simp [hN]
  ring

private lemma fluctEnergy_nonneg {α : Type*} [Fintype α] (μ : α → ℝ) :
    0 ≤ fluctEnergy μ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma collProb_pos_of_isProb {α : Type*} [Fintype α] [Nonempty α]
    (μ : α → ℝ) (hμ : IsProbDist μ) : 0 < collProb μ := by
  have hN : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hf := fluctEnergy_eq_collProb_sub μ hμ
  have hnn := fluctEnergy_nonneg μ
  have h1 : 0 < 1 / (Fintype.card α : ℝ) := one_div_pos.mpr hN
  linarith

private lemma weightedVar_eq_sub_sq {σ : Type*} [Fintype σ] (w f : σ → ℝ) (hw : IsProbDist w) :
    weightedVar w f = (∑ s, w s * (f s) ^ 2) - (weightedMean w f) ^ 2 := by
  unfold weightedVar weightedMean
  set m := ∑ s, w s * f s
  have hexp : ∀ s : σ, w s * (f s - m) ^ 2 =
      w s * (f s) ^ 2 - 2 * m * (w s * f s) + m ^ 2 * w s := by
    intro s; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw.2]
  change (∑ s, w s * f s ^ 2) - 2 * m * m + m ^ 2 * 1 = (∑ s, w s * f s ^ 2) - m ^ 2
  ring

private lemma weightedVar_nonneg {σ : Type*} [Fintype σ] (w f : σ → ℝ) (hw : ∀ s, 0 ≤ w s) :
    0 ≤ weightedVar w f :=
  Finset.sum_nonneg fun s _ => mul_nonneg (hw s) (sq_nonneg _)

private lemma weightedVar_eq_half_pairwise {σ : Type*} [Fintype σ] (w f : σ → ℝ)
    (hw : IsProbDist w) :
    weightedVar w f = (1 / 2) * ∑ s, ∑ t, w s * w t * (f s - f t) ^ 2 := by
  rw [weightedVar_eq_sub_sq w f hw]
  have hpair :
      ∑ s, ∑ t, w s * w t * (f s - f t) ^ 2 =
        2 * ((∑ s, w s * (f s) ^ 2) - (weightedMean w f) ^ 2) := by
    have hexp : ∀ s t : σ,
        w s * w t * (f s - f t) ^ 2 =
          (w s * (f s) ^ 2) * w t - 2 * ((w s * f s) * (w t * f t)) + w s * (w t * (f t) ^ 2) := by
      intro s t; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hw.2]
    unfold weightedMean
    ring
  rw [hpair]
  ring

private lemma renyiMoment_two_eq_collProb {α : Type*} [Fintype α] (μ : α → ℝ) :
    renyiMoment 2 μ = collProb μ := by
  unfold renyiMoment collProb
  refine Finset.sum_congr rfl fun x _ => ?_
  exact Real.rpow_two (μ x)

-- =================================================================================================
-- SECTION 1: Exact Cauchy–Lagrange Mean-Value Representation of Scalar `α`-Bregman Divergence
-- =================================================================================================

/-- Core 1D mean-value identity (zero-logarithm): for EVERY `a > 1` and `u, v ≥ 0` with `u ≠ v`,
there exists `d ∈ (min u v, max u v)` such that
`u^a - v^a - a v^{a-1}(u - v) = (a(a-1)/2) d^{a-2} (u - v)^2`. -/
private lemma bregmanPow_exists_midpt {a u v : ℝ} (ha : 1 < a)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u ≠ v) :
    ∃ d : ℝ, min u v < d ∧ d < max u v ∧
      bregmanPow a u v = (a * (a - 1) / 2) * d ^ (a - 2) * (u - v) ^ 2 := by
  let F : ℝ → ℝ := fun t => t ^ a - v ^ a - a * v ^ (a - 1) * (t - v)
  let F' : ℝ → ℝ := fun t => a * t ^ (a - 1) - a * v ^ (a - 1)
  let G : ℝ → ℝ := fun t => (t - v) ^ 2 / 2
  let G' : ℝ → ℝ := fun t => t - v
  have hF_cont : Continuous F := by
    have h1 : Continuous (fun t : ℝ => t ^ a) := Real.continuous_rpow_const (by linarith)
    have h2 : Continuous (fun t : ℝ => a * v ^ (a - 1) * (t - v)) :=
      continuous_const.mul (continuous_id.sub continuous_const)
    exact (h1.sub continuous_const).sub h2
  have hG_cont : Continuous G :=
    ((continuous_id.sub continuous_const).pow 2).div_const 2
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (F' t) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => x ^ a) (a * t ^ (a - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inr (le_of_lt ha))
    have h2 : HasDerivAt (fun x : ℝ => a * v ^ (a - 1) * (x - v)) (a * v ^ (a - 1) * 1) t :=
      ((hasDerivAt_id t).sub_const v).const_mul (a * v ^ (a - 1))
    have h3 : HasDerivAt F (a * t ^ (a - 1) - a * v ^ (a - 1) * 1) t :=
      (h1.sub_const (v ^ a)).sub h2
    simpa only [mul_one] using h3
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (G' t) t := by
    intro t
    have hsub : HasDerivAt (fun x : ℝ => x - v) 1 t := (hasDerivAt_id t).sub_const v
    have hmul : HasDerivAt (fun x : ℝ => (x - v) * (x - v)) (1 * (t - v) + (t - v) * 1) t :=
      hsub.mul hsub
    have hsq : (fun x : ℝ => (x - v) ^ 2 / 2) = (fun x : ℝ => (x - v) * (x - v) / 2) := by
      ext x; rw [sq]
    have h2 : HasDerivAt G ((1 * (t - v) + (t - v) * 1) / 2) t := by
      change HasDerivAt (fun x : ℝ => (x - v) ^ 2 / 2) _ t
      rw [hsq]
      exact hmul.div_const 2
    have heq : (1 * (t - v) + (t - v) * 1) / 2 = t - v := by ring
    rwa [heq] at h2
  have hFv : F v = 0 := by simp only [F, sub_self, mul_zero]
  have hGv : G v = 0 := by simp only [G, sub_self, sq, zero_mul, zero_div]
  have hCauchy : ∃ c : ℝ, min u v < c ∧ c < max u v ∧
      ((u - v) ^ 2 / 2) * (a * (c ^ (a - 1) - v ^ (a - 1))) = F u * (c - v) := by
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · rcases exists_ratio_hasDerivAt_eq_ratio_slope F F' hlt
        hF_cont.continuousOn (fun x _ => hF_deriv x) G G'
        hG_cont.continuousOn (fun x _ => hG_deriv x) with ⟨c, ⟨huc, hcv⟩, hc⟩
      refine ⟨c, by rwa [min_eq_left hlt.le], by rwa [max_eq_right hlt.le], ?_⟩
      rw [hFv, hGv] at hc
      dsimp only [F', G', G] at hc
      linarith
    · rcases exists_ratio_hasDerivAt_eq_ratio_slope F F' hgt
        hF_cont.continuousOn (fun x _ => hF_deriv x) G G'
        hG_cont.continuousOn (fun x _ => hG_deriv x) with ⟨c, ⟨hvc, hcu⟩, hc⟩
      refine ⟨c, by rwa [min_eq_right hgt.le], by rwa [max_eq_left hgt.le], ?_⟩
      rw [hFv, hGv] at hc
      dsimp only [F', G', G] at hc
      linarith
  rcases hCauchy with ⟨c, hmin_c, hc_max, hceq⟩
  have hcv_ne : c - v ≠ 0 := by
    intro h0
    have hcv : c = v := sub_eq_zero.mp h0
    subst hcv
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · rw [max_eq_right hlt.le] at hc_max; exact lt_irrefl _ hc_max
    · rw [min_eq_right hgt.le] at hmin_c; exact lt_irrefl _ hmin_c
  let h : ℝ → ℝ := fun t => t ^ (a - 1)
  let h' : ℝ → ℝ := fun t => (a - 1) * t ^ (a - 2)
  have hh_cont : Continuous h := Real.continuous_rpow_const (by linarith)
  have hh_deriv : ∀ t : ℝ, 0 < t → HasDerivAt h (h' t) t := by
    intro t ht
    have h1 := Real.hasDerivAt_rpow_const (x := t) (p := a - 1) (Or.inl ht.ne')
    have hexp : a - 1 - 1 = a - 2 := by ring
    rwa [hexp] at h1
  have hLagrange : ∃ d : ℝ, min u v < d ∧ d < max u v ∧
      c ^ (a - 1) - v ^ (a - 1) = (c - v) * ((a - 1) * d ^ (a - 2)) := by
    rcases lt_or_gt_of_ne hcv_ne with hlt0 | hgt0
    · have hcv : c < v := sub_lt_zero.mp hlt0
      have hc0 : 0 ≤ c := le_trans (le_min hu hv) hmin_c.le
      rcases exists_hasDerivAt_eq_slope h h' hcv hh_cont.continuousOn
        (fun x hx => hh_deriv x (lt_of_le_of_lt hc0 hx.1)) with ⟨d, ⟨hcd, hdv⟩, hd⟩
      refine ⟨d, lt_trans hmin_c hcd, lt_of_lt_of_le hdv (le_max_right u v), ?_⟩
      dsimp only [h, h'] at hd
      have hvc_ne : v - c ≠ 0 := sub_ne_zero.mpr hcv.ne'
      have hmul : (a - 1) * d ^ (a - 2) * (v - c) = v ^ (a - 1) - c ^ (a - 1) := by
        rw [hd, div_mul_cancel₀ _ hvc_ne]
      linarith
    · have hvc : v < c := sub_pos.mp hgt0
      rcases exists_hasDerivAt_eq_slope h h' hvc hh_cont.continuousOn
        (fun x hx => hh_deriv x (lt_of_le_of_lt hv hx.1)) with ⟨d, ⟨hvd, hdc⟩, hd⟩
      refine ⟨d, lt_of_le_of_lt (min_le_right u v) hvd, lt_trans hdc hc_max, ?_⟩
      dsimp only [h, h'] at hd
      have hmul : (a - 1) * d ^ (a - 2) * (c - v) = c ^ (a - 1) - v ^ (a - 1) := by
        rw [hd, div_mul_cancel₀ _ hcv_ne]
      linarith
  rcases hLagrange with ⟨d, hmin_d, hd_max, hdeq⟩
  refine ⟨d, hmin_d, hd_max, ?_⟩
  rw [hdeq] at hceq
  have hprod : F u * (c - v) = ((a * (a - 1) / 2) * d ^ (a - 2) * (u - v) ^ 2) * (c - v) := by
    linarith
  exact mul_right_cancel₀ hcv_ne hprod

/-- **Theorem 1 (All-`α > 1` Scalar Bregman–Taylor Quantitative Sandwich & Refined Floor)**:
Unconditional, zero-logarithm scalar bounds for `bregmanPow a u v = u^a - v^a - a v^{a-1}(u - v)`:
1. For ALL `a ∈ (1, 2]` and ALL `u, v ≥ 0`,
   `(a(a - 1)/2) · refinedQuad a u v ≤ bregmanPow a u v`, with STRICT inequality whenever
   `a < 2` and `u ≠ v`;
2. Exact zero-slack identity at `a = 2`: `bregmanPow 2 u v = (u - v)^2 = (2*(2-1)/2) * refinedQuad 2 u v`;
3. Complementary upper bound for `a ∈ (1, 2]` and `0 < u, 0 < v`:
   `bregmanPow a u v ≤ (a(a - 1)/2) · (min u v)^{a - 2} · (u - v)^2`;
4. Dual two-sided sandwich for ALL `a ≥ 2` and `u, v ≥ 0`:
   `(a(a - 1)/2) (min u v)^{a - 2} (u - v)^2 ≤ bregmanPow a u v ≤ (a(a - 1)/2) (max u v)^{a - 2} (u - v)^2`. -/
theorem wall_one_scalar_bregman_taylor_all_alpha_sandwich :
    -- (1) Refined lower bound on (1, 2] + strictness when a < 2 and u ≠ v
    (∀ a u v : ℝ, 1 < a → a ≤ 2 → 0 ≤ u → 0 ≤ v →
      (a * (a - 1) / 2) * refinedQuad a u v ≤ bregmanPow a u v ∧
      (a < 2 → u ≠ v → (a * (a - 1) / 2) * refinedQuad a u v < bregmanPow a u v)) ∧
    -- (2) Exact a = 2 equality
    (∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      bregmanPow 2 u v = (u - v) ^ 2 ∧
      (2 * (2 - 1) / 2 : ℝ) * refinedQuad 2 u v = (u - v) ^ 2) ∧
    -- (3) Complementary upper bound on (1, 2] for positive arguments
    (∀ a u v : ℝ, 1 < a → a ≤ 2 → 0 < u → 0 < v →
      bregmanPow a u v ≤ (a * (a - 1) / 2) * (min u v) ^ (a - 2) * (u - v) ^ 2) ∧
    -- (4) Complete dual two-sided sandwich for a ≥ 2
    (∀ a u v : ℝ, 2 ≤ a → 0 ≤ u → 0 ≤ v →
      (a * (a - 1) / 2) * (min u v) ^ (a - 2) * (u - v) ^ 2 ≤ bregmanPow a u v ∧
      bregmanPow a u v ≤ (a * (a - 1) / 2) * (max u v) ^ (a - 2) * (u - v) ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a u v ha ha2 hu hv
    by_cases huv : u = v
    · subst huv
      have hb : bregmanPow a u u = 0 := by unfold bregmanPow; ring
      have hq : refinedQuad a u u = 0 := by
        unfold refinedQuad
        split_ifs <;> ring
      rw [hb, hq, mul_zero]
      exact ⟨le_refl 0, fun _ hne => absurd rfl hne⟩
    · rcases bregmanPow_exists_midpt ha hu hv huv with ⟨d, hmin_d, hd_max, hrepr⟩
      have hd_pos : 0 < d := lt_of_le_of_lt (le_min hu hv) hmin_d
      have hmax_pos : 0 < max u v := lt_trans hd_pos hd_max
      have hmax_ne : max u v ≠ 0 := hmax_pos.ne'
      have hcoef_pos : 0 < a * (a - 1) / 2 := by nlinarith
      have hsq_pos : 0 < (u - v) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr huv)
      have hq : refinedQuad a u v = (max u v) ^ (a - 2) * (u - v) ^ 2 := by
        unfold refinedQuad
        simp [hmax_ne]
      rw [hq, hrepr]
      refine ⟨?_, ?_⟩
      · have hrpow : (max u v) ^ (a - 2) ≤ d ^ (a - 2) :=
          Real.rpow_le_rpow_of_nonpos hd_pos hd_max.le (by linarith)
        have h1 : (a * (a - 1) / 2) * ((max u v) ^ (a - 2) * (u - v) ^ 2) =
            ((a * (a - 1) / 2) * (u - v) ^ 2) * (max u v) ^ (a - 2) := by ring
        have h2 : (a * (a - 1) / 2) * d ^ (a - 2) * (u - v) ^ 2 =
            ((a * (a - 1) / 2) * (u - v) ^ 2) * d ^ (a - 2) := by ring
        rw [h1, h2]
        exact mul_le_mul_of_nonneg_left hrpow (mul_pos hcoef_pos hsq_pos).le
      · intro ha_lt _
        have hrpow : (max u v) ^ (a - 2) < d ^ (a - 2) :=
          Real.rpow_lt_rpow_of_neg hd_pos hd_max (by linarith)
        have h1 : (a * (a - 1) / 2) * ((max u v) ^ (a - 2) * (u - v) ^ 2) =
            ((a * (a - 1) / 2) * (u - v) ^ 2) * (max u v) ^ (a - 2) := by ring
        have h2 : (a * (a - 1) / 2) * d ^ (a - 2) * (u - v) ^ 2 =
            ((a * (a - 1) / 2) * (u - v) ^ 2) * d ^ (a - 2) := by ring
        rw [h1, h2]
        exact mul_lt_mul_of_pos_left hrpow (mul_pos hcoef_pos hsq_pos)
  · intro u v hu hv
    have hb : bregmanPow 2 u v = (u - v) ^ 2 := by
      unfold bregmanPow
      have h21 : (2 : ℝ) - 1 = 1 := by norm_num
      rw [h21, Real.rpow_two, Real.rpow_two, Real.rpow_one]
      ring
    have hq : (2 * (2 - 1) / 2 : ℝ) * refinedQuad 2 u v = (u - v) ^ 2 := by
      unfold refinedQuad
      by_cases h0 : max u v = 0
      · have hu0 : u = 0 := le_antisymm (le_trans (le_max_left u v) h0.le) hu
        have hv0 : v = 0 := le_antisymm (le_trans (le_max_right u v) h0.le) hv
        simp [hu0, hv0]
      · simp only [h0, ↓reduceIte, sub_self, Real.rpow_zero, one_mul]
        ring
    exact ⟨hb, hq⟩
  · intro a u v ha ha2 hu hv
    by_cases huv : u = v
    · subst huv
      have hb : bregmanPow a u u = 0 := by unfold bregmanPow; ring
      rw [hb, sub_self, sq, zero_mul, mul_zero]
    · rcases bregmanPow_exists_midpt ha hu.le hv.le huv with ⟨d, hmin_d, _, hrepr⟩
      rw [hrepr]
      have hmin_pos : 0 < min u v := lt_min hu hv
      have hrpow : d ^ (a - 2) ≤ (min u v) ^ (a - 2) :=
        Real.rpow_le_rpow_of_nonpos hmin_pos hmin_d.le (by linarith)
      have hcoef : 0 ≤ a * (a - 1) / 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hcoef) (sq_nonneg _)
  · intro a u v ha2 hu hv
    by_cases huv : u = v
    · subst huv
      have hb : bregmanPow a u u = 0 := by unfold bregmanPow; ring
      rw [hb, sub_self, sq, zero_mul, mul_zero, mul_zero]
      exact ⟨le_refl 0, le_refl 0⟩
    · have ha1 : 1 < a := by linarith
      rcases bregmanPow_exists_midpt ha1 hu hv huv with ⟨d, hmin_d, hd_max, hrepr⟩
      rw [hrepr]
      have hmin_nn : 0 ≤ min u v := le_min hu hv
      have hd_nn : 0 ≤ d := le_trans hmin_nn hmin_d.le
      have hcoef : 0 ≤ a * (a - 1) / 2 := by nlinarith
      have hlo : (min u v) ^ (a - 2) ≤ d ^ (a - 2) :=
        Real.rpow_le_rpow hmin_nn hmin_d.le (by linarith)
      have hhi : d ^ (a - 2) ≤ (max u v) ^ (a - 2) :=
        Real.rpow_le_rpow hd_nn hd_max.le (by linarith)
      exact ⟨mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlo hcoef) (sq_nonneg _),
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhi hcoef) (sq_nonneg _)⟩

-- =================================================================================================
-- SECTION 2: Multi-Residue All-`α ∈ (1, 2]` S-Mixture Gap & Refined Zero-Log Floor (`[NY1]`)
-- =================================================================================================

/-- Exact Bregman–Jensen identity for any weighted finite mixture. -/
private lemma jensen_gap_eq_sum_bregman {σ : Type*} [Fintype σ]
    (a : ℝ) (w x : σ → ℝ) (hw : IsProbDist w) :
    (∑ s, w s * (x s) ^ a) - (weightedMean w x) ^ a =
      ∑ s, w s * bregmanPow a (x s) (weightedMean w x) := by
  set m := weightedMean w x
  have hexp : ∀ s : σ,
      w s * bregmanPow a (x s) m =
        w s * (x s) ^ a - m ^ a * w s - (a * m ^ (a - 1)) * (w s * x s - m * w s) := by
    intro s; unfold bregmanPow; ring
  simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, hw.2]
  have hzero : ∑ s, (w s * x s - m * w s) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw.2, mul_one]
    exact sub_self m
  rw [hzero]
  ring

/-- Single-mixture refined vs coarse zero-log Jensen floor hierarchy on `(1, 2]`. -/
private lemma single_mixture_refined_vs_coarse {σ : Type*} [Fintype σ]
    {a M : ℝ} (ha1 : 1 < a) (ha2 : a ≤ 2)
    (w x : σ → ℝ) (hw : IsProbDist w) (hx : ∀ s, 0 ≤ x s) (hM : ∀ s, x s ≤ M) :
    0 ≤ (a * (a - 1) / 2) * (if M = 0 then 0 else M ^ (a - 2)) * weightedVar w x ∧
    (a * (a - 1) / 2) * (if M = 0 then 0 else M ^ (a - 2)) * weightedVar w x ≤
      (a * (a - 1) / 2) * ∑ s, w s * refinedQuad a (x s) (weightedMean w x) ∧
    (a * (a - 1) / 2) * ∑ s, w s * refinedQuad a (x s) (weightedMean w x) ≤
      (∑ s, w s * (x s) ^ a) - (weightedMean w x) ^ a := by
  set m := weightedMean w x
  have hm_nn : 0 ≤ m := Finset.sum_nonneg fun s _ => mul_nonneg (hw.1 s) (hx s)
  have hm_le_M : m ≤ M := by
    calc
      m = ∑ s, w s * x s := rfl
      _ ≤ ∑ s, w s * M :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hM s) (hw.1 s)
      _ = M := by rw [← Finset.sum_mul, hw.2, one_mul]
  have hM_nn : 0 ≤ M := le_trans hm_nn hm_le_M
  have hcoef_nn : 0 ≤ a * (a - 1) / 2 := by nlinarith
  have h1 : 0 ≤ (a * (a - 1) / 2) * (if M = 0 then 0 else M ^ (a - 2)) * weightedVar w x := by
    have hif : 0 ≤ (if M = 0 then (0 : ℝ) else M ^ (a - 2)) := by
      split_ifs
      · exact le_refl 0
      · exact Real.rpow_nonneg hM_nn _
    exact mul_nonneg (mul_nonneg hcoef_nn hif) (weightedVar_nonneg w x hw.1)
  have h2 : (a * (a - 1) / 2) * (if M = 0 then 0 else M ^ (a - 2)) * weightedVar w x ≤
      (a * (a - 1) / 2) * ∑ s, w s * refinedQuad a (x s) m := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hcoef_nn
    unfold weightedVar
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    have hterm : (if M = 0 then 0 else M ^ (a - 2)) * (w s * (x s - m) ^ 2) =
        w s * ((if M = 0 then 0 else M ^ (a - 2)) * (x s - m) ^ 2) := by ring
    rw [hterm]
    refine mul_le_mul_of_nonneg_left ?_ (hw.1 s)
    unfold refinedQuad
    by_cases hM0 : M = 0
    · simp only [hM0, ↓reduceIte, zero_mul]
      split_ifs
      · exact le_refl 0
      · exact mul_nonneg (Real.rpow_nonneg (le_max_of_le_right hm_nn) _) (sq_nonneg _)
    · by_cases hmax0 : max (x s) m = 0
      · have hxs0 : x s = 0 := le_antisymm (le_trans (le_max_left _ _) hmax0.le) (hx s)
        have hm0 : m = 0 := le_antisymm (le_trans (le_max_right _ _) hmax0.le) hm_nn
        simp [hxs0, hm0]
      · simp only [hM0, hmax0, ↓reduceIte]
        have hmax_pos : 0 < max (x s) m :=
          lt_of_le_of_ne (le_max_of_le_right hm_nn) (Ne.symm hmax0)
        have hmax_le_M : max (x s) m ≤ M := max_le (hM s) hm_le_M
        have hrpow : M ^ (a - 2) ≤ (max (x s) m) ^ (a - 2) :=
          Real.rpow_le_rpow_of_nonpos hmax_pos hmax_le_M (by linarith)
        exact mul_le_mul_of_nonneg_right hrpow (sq_nonneg _)
  have h3 : (a * (a - 1) / 2) * ∑ s, w s * refinedQuad a (x s) m ≤
      (∑ s, w s * (x s) ^ a) - m ^ a := by
    rw [jensen_gap_eq_sum_bregman a w x hw, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    have hpt := (wall_one_scalar_bregman_taylor_all_alpha_sandwich.1 a (x s) m ha1 ha2 (hx s) hm_nn).1
    have hmul : (a * (a - 1) / 2) * (w s * refinedQuad a (x s) m) =
        w s * ((a * (a - 1) / 2) * refinedQuad a (x s) m) := by ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_left hpt (hw.1 s)
  exact ⟨h1, h2, h3⟩

/-- **Theorem 2 (Universal Multi-Residue All-`α ∈ (1, 2]` Refined Zero-Log `S`-Mixture Floor `[NY1]`)**:
For ANY finite residue space `ρ`, slice space `σ`, state space `Y`, probability laws `pr, lam, μ`,
and ANY `a ∈ (1, 2]`:
1. **Unconditional Hierarchy (`0 ≤ LB_coarse ≤ LB_refined ≤ I_a`)** for every valid upper envelope `M`;
2. **Exact `a = 2` Zero-Slack Equality**: `LB_coarse = LB_refined = I_2 = ∑_r p_r^2 ∑_y Var_{lam_r}(μ_{r,·}(y))`;
3. **Exact `a = 3/2` Square-Root Specialization (`[NX1 + NY1]`)**:
   `I_{3/2} ≥ (3/8) ∑_r p_r^{3/2} ∑_y ∑_s λ_{r,s} (if max(μ, ν)=0 then 0 else (√max(μ, ν))⁻¹ (μ - ν)^2)`;
4. **Exact All-`a` Carry + `S`-Mixture Subadditivity Gain**:
   for the joint law `P(r, y) = p_r(r) ν_r(y)` and carry-smoothing deficit `C_a`,
   `Φ_a(P) = Φ_a(p_r) Φ_a(p_k) - C_a - I_a ≤ Φ_a(p_r) Φ_a(p_k) - C_a - LB_refined`;
5. **Exact Strict Positivity Criterion**: whenever any active residue `r` has an active slice `s`
   differing from `ν_r` at some state `y`, `0 < LB_refined ≤ I_a` (and `LB_refined < I_a` when `a < 2`). -/
theorem wall_one_all_alpha_smixture_refined_zero_log_convexity_floor
    {ρ σ Y : Type*} [Fintype ρ] [Fintype σ] [Fintype Y]
    (pr : ρ → ℝ) (lam : ρ → σ → ℝ) (μ : ρ → σ → Y → ℝ)
    (hpr : IsProbDist pr) (hlam : ∀ r, IsProbDist (lam r)) (hμ : ∀ r s, IsProbDist (μ r s)) :
    -- (1) Full hierarchy for all a ∈ (1, 2] and any envelope M
    (∀ a : ℝ, 1 < a → a ≤ 2 → ∀ M : ρ → Y → ℝ, (∀ r s y, μ r s y ≤ M r y) →
      0 ≤ sMixCoarseFloor a pr lam μ M ∧
      sMixCoarseFloor a pr lam μ M ≤ sMixRefinedFloor a pr lam μ ∧
      sMixRefinedFloor a pr lam μ ≤ sMixGap a pr lam μ) ∧
    -- (2) Exact a = 2 identity (zero slack for both floors)
    (∀ M : ρ → Y → ℝ, (∀ r s y, μ r s y ≤ M r y) →
      sMixCoarseFloor 2 pr lam μ M = ∑ r, (pr r) ^ 2 * ∑ y, weightedVar (lam r) (fun s => μ r s y) ∧
      sMixRefinedFloor 2 pr lam μ = ∑ r, (pr r) ^ 2 * ∑ y, weightedVar (lam r) (fun s => μ r s y) ∧
      sMixGap 2 pr lam μ = ∑ r, (pr r) ^ 2 * ∑ y, weightedVar (lam r) (fun s => μ r s y)) ∧
    -- (3) Exact a = 3/2 square-root specialization
    ((3 / 8 : ℝ) * ∑ r, (pr r) ^ (3 / 2 : ℝ) *
        ∑ y, ∑ s, lam r s *
          (if max (μ r s y) (sliceMixture lam μ r y) = 0 then 0
           else (Real.sqrt (max (μ r s y) (sliceMixture lam μ r y)))⁻¹ *
             (μ r s y - sliceMixture lam μ r y) ^ 2) ≤
      sMixGap (3 / 2) pr lam μ) ∧
    -- (4) Exact Rényi-a joint-law subadditivity gain with carry deficit
    (∀ a : ℝ, 1 < a → a ≤ 2 → ∀ pk : Y → ℝ,
      let P : ρ × Y → ℝ := fun ry => pr ry.1 * sliceMixture lam μ ry.1 ry.2
      let carryDef : ℝ :=
        ∑ r, (pr r) ^ a * ∑ s, lam r s * (renyiMoment a pk - renyiMoment a (μ r s))
      renyiMoment a P = renyiMoment a pr * renyiMoment a pk - carryDef - sMixGap a pr lam μ ∧
      renyiMoment a P ≤
        renyiMoment a pr * renyiMoment a pk - carryDef - sMixRefinedFloor a pr lam μ) ∧
    -- (5) Strict positivity whenever any active slice differs from the mixture
    (∀ a : ℝ, 1 < a → a ≤ 2 →
      (∃ r s y, 0 < pr r ∧ 0 < lam r s ∧ μ r s y ≠ sliceMixture lam μ r y) →
      0 < sMixRefinedFloor a pr lam μ ∧
      (a < 2 → sMixRefinedFloor a pr lam μ < sMixGap a pr lam μ)) := by
  have hν_prob : ∀ r, IsProbDist (sliceMixture lam μ r) := sliceMixture_isProb lam μ hlam hμ
  -- Rewrite sMixGap by swapping sums over s and y
  have hgap_rw : ∀ a : ℝ,
      sMixGap a pr lam μ =
        ∑ r, (pr r) ^ a * ∑ y,
          ((∑ s, lam r s * (μ r s y) ^ a) - (sliceMixture lam μ r y) ^ a) := by
    intro a
    unfold sMixGap renyiMoment
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    rw [Finset.sum_sub_distrib]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  -- Part (1)
  · intro a ha1 ha2 M hM
    have hcoef_nn : 0 ≤ a * (a - 1) / 2 := by nlinarith
    have hpt : ∀ r y,
        0 ≤ (a * (a - 1) / 2) * (if M r y = 0 then 0 else (M r y) ^ (a - 2)) *
              weightedVar (lam r) (fun s => μ r s y) ∧
        (a * (a - 1) / 2) * (if M r y = 0 then 0 else (M r y) ^ (a - 2)) *
              weightedVar (lam r) (fun s => μ r s y) ≤
          (a * (a - 1) / 2) * ∑ s, lam r s * refinedQuad a (μ r s y) (sliceMixture lam μ r y) ∧
        (a * (a - 1) / 2) * ∑ s, lam r s * refinedQuad a (μ r s y) (sliceMixture lam μ r y) ≤
          (∑ s, lam r s * (μ r s y) ^ a) - (sliceMixture lam μ r y) ^ a := by
      intro r y
      exact single_mixture_refined_vs_coarse ha1 ha2 (lam r) (fun s => μ r s y)
        (hlam r) (fun s => (hμ r s).1 y) (fun s => hM r s y)
    refine ⟨?_, ?_, ?_⟩
    · unfold sMixCoarseFloor
      rw [Finset.mul_sum]
      refine Finset.sum_nonneg fun r _ => ?_
      have hpr_nn : 0 ≤ (pr r) ^ a := Real.rpow_nonneg (hpr.1 r) a
      have hrw : (a * (a - 1) / 2) * ((pr r) ^ a *
          ∑ y, (if M r y = 0 then 0 else (M r y) ^ (a - 2)) *
            weightedVar (lam r) (fun s => μ r s y)) =
          (pr r) ^ a * ∑ y, (a * (a - 1) / 2) *
            (if M r y = 0 then 0 else (M r y) ^ (a - 2)) *
              weightedVar (lam r) (fun s => μ r s y) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hrw]
      exact mul_nonneg hpr_nn (Finset.sum_nonneg fun y _ => (hpt r y).1)
    · unfold sMixCoarseFloor sMixRefinedFloor
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      have hpr_nn : 0 ≤ (pr r) ^ a := Real.rpow_nonneg (hpr.1 r) a
      have hL : (a * (a - 1) / 2) * ((pr r) ^ a *
          ∑ y, (if M r y = 0 then 0 else (M r y) ^ (a - 2)) *
            weightedVar (lam r) (fun s => μ r s y)) =
          (pr r) ^ a * ∑ y, (a * (a - 1) / 2) *
            (if M r y = 0 then 0 else (M r y) ^ (a - 2)) *
              weightedVar (lam r) (fun s => μ r s y) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      have hR : (a * (a - 1) / 2) * ((pr r) ^ a *
          ∑ y, ∑ s, lam r s * refinedQuad a (μ r s y) (sliceMixture lam μ r y)) =
          (pr r) ^ a * ∑ y, (a * (a - 1) / 2) *
            ∑ s, lam r s * refinedQuad a (μ r s y) (sliceMixture lam μ r y) := by
        rw [← Finset.mul_sum]; ring
      rw [hL, hR]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => (hpt r y).2.1) hpr_nn
    · rw [hgap_rw a]
      unfold sMixRefinedFloor
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      have hpr_nn : 0 ≤ (pr r) ^ a := Real.rpow_nonneg (hpr.1 r) a
      have hL : (a * (a - 1) / 2) * ((pr r) ^ a *
          ∑ y, ∑ s, lam r s * refinedQuad a (μ r s y) (sliceMixture lam μ r y)) =
          (pr r) ^ a * ∑ y, (a * (a - 1) / 2) *
            ∑ s, lam r s * refinedQuad a (μ r s y) (sliceMixture lam μ r y) := by
        rw [← Finset.mul_sum]; ring
      rw [hL]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => (hpt r y).2.2) hpr_nn
  -- Part (2): Exact a = 2 identity
  · intro M hM
    have hc2 : ((2 : ℝ) * (2 - 1) / 2) = 1 := by norm_num
    have hcoarse : sMixCoarseFloor 2 pr lam μ M =
        ∑ r, (pr r) ^ 2 * ∑ y, weightedVar (lam r) (fun s => μ r s y) := by
      unfold sMixCoarseFloor
      rw [hc2, one_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Real.rpow_two]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hM0 : M r y = 0
      · have hzero : ∀ s, μ r s y = 0 := fun s =>
          le_antisymm (by simpa [hM0] using hM r s y) ((hμ r s).1 y)
        have hvar0 : weightedVar (lam r) (fun s => μ r s y) = 0 := by
          unfold weightedVar weightedMean
          simp [hzero]
        simp [hM0, hvar0]
      · simp [hM0]
    have href : sMixRefinedFloor 2 pr lam μ =
        ∑ r, (pr r) ^ 2 * ∑ y, weightedVar (lam r) (fun s => μ r s y) := by
      unfold sMixRefinedFloor
      rw [hc2, one_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Real.rpow_two]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      unfold weightedVar
      refine Finset.sum_congr rfl fun s _ => ?_
      have hq := (wall_one_scalar_bregman_taylor_all_alpha_sandwich.2.1
        (μ r s y) (sliceMixture lam μ r y) ((hμ r s).1 y) ((hν_prob r).1 y)).2
      rw [hc2, one_mul] at hq
      rw [hq]
      rfl
    have hgap2 : sMixGap 2 pr lam μ =
        ∑ r, (pr r) ^ 2 * ∑ y, weightedVar (lam r) (fun s => μ r s y) := by
      rw [hgap_rw 2]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Real.rpow_two]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [weightedVar_eq_sub_sq (lam r) (fun s => μ r s y) (hlam r)]
      simp_rw [Real.rpow_two]
      rfl
    exact ⟨hcoarse, href, hgap2⟩
  -- Part (3): Exact a = 3/2 square-root specialization
  · have h32 := single_mixture_refined_vs_coarse (σ := σ) (a := (3 / 2 : ℝ)) (M := 1)
      (by norm_num) (by norm_num)
    have hsub : sMixRefinedFloor (3 / 2) pr lam μ ≤ sMixGap (3 / 2) pr lam μ := by
      rw [hgap_rw (3 / 2)]
      unfold sMixRefinedFloor
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      have hpr_nn : 0 ≤ (pr r) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (hpr.1 r) _
      have hL : ((3 / 2 : ℝ) * (3 / 2 - 1) / 2) * ((pr r) ^ (3 / 2 : ℝ) *
          ∑ y, ∑ s, lam r s * refinedQuad (3 / 2) (μ r s y) (sliceMixture lam μ r y)) =
          (pr r) ^ (3 / 2 : ℝ) * ∑ y, ((3 / 2 : ℝ) * (3 / 2 - 1) / 2) *
            ∑ s, lam r s * refinedQuad (3 / 2) (μ r s y) (sliceMixture lam μ r y) := by
        rw [← Finset.mul_sum]; ring
      rw [hL]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) hpr_nn
      exact (h32 (lam r) (fun s => μ r s y) (hlam r) (fun s => (hμ r s).1 y)
        (fun s => by
          have hle := Finset.single_le_sum (f := fun z => μ r s z)
            (fun z _ => (hμ r s).1 z) (Finset.mem_univ y)
          linarith [(hμ r s).2])).2.2
    refine le_trans ?_ hsub
    unfold sMixRefinedFloor
    have hc32 : (3 / 2 : ℝ) * (3 / 2 - 1) / 2 = 3 / 8 := by norm_num
    rw [hc32]
    refine le_of_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    unfold refinedQuad
    by_cases h0 : max (μ r s y) (sliceMixture lam μ r y) = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hnn : 0 ≤ max (μ r s y) (sliceMixture lam μ r y) := le_max_of_le_left ((hμ r s).1 y)
      have hexp : (3 / 2 : ℝ) - 2 = -(1 / 2 : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg hnn, ← Real.sqrt_eq_rpow]
  -- Part (4): Exact joint-law Rényi-a subadditivity gain
  · intro a ha1 ha2 pk
    dsimp only
    have hP_eq : renyiMoment a (fun ry : ρ × Y => pr ry.1 * sliceMixture lam μ ry.1 ry.2) =
        ∑ r, (pr r) ^ a * renyiMoment a (sliceMixture lam μ r) := by
      unfold renyiMoment
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      exact Real.mul_rpow (hpr.1 r) ((hν_prob r).1 y)
    have hprod_eq : renyiMoment a pr * renyiMoment a pk =
        ∑ r, (pr r) ^ a * ∑ s, lam r s * renyiMoment a pk := by
      unfold renyiMoment
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_mul, (hlam r).2, one_mul]
    have heq : renyiMoment a (fun ry : ρ × Y => pr ry.1 * sliceMixture lam μ ry.1 ry.2) =
        renyiMoment a pr * renyiMoment a pk -
          (∑ r, (pr r) ^ a * ∑ s, lam r s * (renyiMoment a pk - renyiMoment a (μ r s))) -
          sMixGap a pr lam μ := by
      rw [hP_eq, hprod_eq]
      unfold sMixGap
      have hsub1 : ∀ r : ρ,
          (pr r) ^ a * (∑ s, lam r s * renyiMoment a pk) -
            (pr r) ^ a * (∑ s, lam r s * (renyiMoment a pk - renyiMoment a (μ r s))) -
            (pr r) ^ a * ((∑ s, lam r s * renyiMoment a (μ r s)) -
              renyiMoment a (sliceMixture lam μ r)) =
            (pr r) ^ a * renyiMoment a (sliceMixture lam μ r) := by
        intro r
        have h1 : ∑ s, lam r s * (renyiMoment a pk - renyiMoment a (μ r s)) =
            (∑ s, lam r s * renyiMoment a pk) - (∑ s, lam r s * renyiMoment a (μ r s)) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
        rw [h1]
        ring
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact (Finset.sum_congr rfl fun r _ => hsub1 r).symm
    have hfloor_le : sMixRefinedFloor a pr lam μ ≤ sMixGap a pr lam μ := by
      rw [hgap_rw a]
      unfold sMixRefinedFloor
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      have hpr_nn : 0 ≤ (pr r) ^ a := Real.rpow_nonneg (hpr.1 r) a
      have hL : (a * (a - 1) / 2) * ((pr r) ^ a *
          ∑ y, ∑ s, lam r s * refinedQuad a (μ r s y) (sliceMixture lam μ r y)) =
          (pr r) ^ a * ∑ y, (a * (a - 1) / 2) *
            ∑ s, lam r s * refinedQuad a (μ r s y) (sliceMixture lam μ r y) := by
        rw [← Finset.mul_sum]; ring
      rw [hL]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) hpr_nn
      exact (single_mixture_refined_vs_coarse ha1 ha2 (lam r) (fun s => μ r s y)
        (hlam r) (fun s => (hμ r s).1 y) (M := 1) (fun s => by
          have hle := Finset.single_le_sum (f := fun z => μ r s z)
            (fun z _ => (hμ r s).1 z) (Finset.mem_univ y)
          linarith [(hμ r s).2])).2.2
    exact ⟨heq, by linarith⟩
  -- Part (5): Strict positivity and strictness when a < 2
  · intro a ha1 ha2 ⟨r0, s0, y0, hpr0, hlam0, hne0⟩
    have hcoef_pos : 0 < a * (a - 1) / 2 := by nlinarith
    have hq_nn : ∀ r y s, 0 ≤ lam r s * refinedQuad a (μ r s y) (sliceMixture lam μ r y) := by
      intro r y s
      refine mul_nonneg ((hlam r).1 s) ?_
      unfold refinedQuad
      split_ifs
      · exact le_refl 0
      · exact mul_nonneg (Real.rpow_nonneg (le_max_of_le_left ((hμ r s).1 y)) _) (sq_nonneg _)
    have hq_pos0 : 0 < lam r0 s0 * refinedQuad a (μ r0 s0 y0) (sliceMixture lam μ r0 y0) := by
      refine mul_pos hlam0 ?_
      unfold refinedQuad
      have hmax_pos : 0 < max (μ r0 s0 y0) (sliceMixture lam μ r0 y0) := by
        rcases lt_or_gt_of_ne hne0 with hlt | hgt
        · exact lt_of_le_of_lt ((hμ r0 s0).1 y0) (lt_of_lt_of_le hlt (le_max_right _ _))
        · exact lt_of_le_of_lt ((hν_prob r0).1 y0) (lt_of_lt_of_le hgt (le_max_left _ _))
      simp only [hmax_pos.ne', ↓reduceIte]
      exact mul_pos (Real.rpow_pos_of_pos hmax_pos _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne0))
    have href_pos : 0 < sMixRefinedFloor a pr lam μ := by
      unfold sMixRefinedFloor
      refine mul_pos hcoef_pos ?_
      refine Finset.sum_pos' (fun r _ => mul_nonneg (Real.rpow_nonneg (hpr.1 r) a)
        (Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun s _ => hq_nn r y s)) ?_
      refine ⟨r0, Finset.mem_univ r0, mul_pos (Real.rpow_pos_of_pos hpr0 a) ?_⟩
      refine Finset.sum_pos' (fun y _ => Finset.sum_nonneg fun s _ => hq_nn r0 y s) ?_
      exact ⟨y0, Finset.mem_univ y0,
        Finset.sum_pos' (fun s _ => hq_nn r0 y0 s) ⟨s0, Finset.mem_univ s0, hq_pos0⟩⟩
    refine ⟨href_pos, fun ha_lt => ?_⟩
    rw [hgap_rw a]
    unfold sMixRefinedFloor
    rw [Finset.mul_sum]
    refine Finset.sum_lt_sum ?_ ?_
    · intro r _
      have hpr_nn : 0 ≤ (pr r) ^ a := Real.rpow_nonneg (hpr.1 r) a
      have hL : (a * (a - 1) / 2) * ((pr r) ^ a *
          ∑ y, ∑ s, lam r s * refinedQuad a (μ r s y) (sliceMixture lam μ r y)) =
          (pr r) ^ a * ∑ y, (a * (a - 1) / 2) *
            ∑ s, lam r s * refinedQuad a (μ r s y) (sliceMixture lam μ r y) := by
        rw [← Finset.mul_sum]; ring
      rw [hL]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) hpr_nn
      change (a * (a - 1) / 2) * ∑ s, lam r s * refinedQuad a (μ r s y) (sliceMixture lam μ r y) ≤
        (∑ s, lam r s * (μ r s y) ^ a) - (weightedMean (lam r) (fun s => μ r s y)) ^ a
      rw [jensen_gap_eq_sum_bregman a (lam r) (fun s => μ r s y) (hlam r), Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      have hpt := (wall_one_scalar_bregman_taylor_all_alpha_sandwich.1 a (μ r s y)
        (sliceMixture lam μ r y) ha1 ha2 ((hμ r s).1 y) ((hν_prob r).1 y)).1
      have hm : (a * (a - 1) / 2) * (lam r s * refinedQuad a (μ r s y) (sliceMixture lam μ r y)) =
          lam r s * ((a * (a - 1) / 2) * refinedQuad a (μ r s y) (sliceMixture lam μ r y)) := by ring
      rw [hm]
      exact mul_le_mul_of_nonneg_left hpt ((hlam r).1 s)
    · refine ⟨r0, Finset.mem_univ r0, ?_⟩
      have hL : (a * (a - 1) / 2) * ((pr r0) ^ a *
          ∑ y, ∑ s, lam r0 s * refinedQuad a (μ r0 s y) (sliceMixture lam μ r0 y)) =
          (pr r0) ^ a * ∑ y, (a * (a - 1) / 2) *
            ∑ s, lam r0 s * refinedQuad a (μ r0 s y) (sliceMixture lam μ r0 y) := by
        rw [← Finset.mul_sum]; ring
      rw [hL]
      refine mul_lt_mul_of_pos_left ?_ (Real.rpow_pos_of_pos hpr0 a)
      refine Finset.sum_lt_sum ?_ ?_
      · intro y _
        change (a * (a - 1) / 2) * ∑ s, lam r0 s * refinedQuad a (μ r0 s y) (sliceMixture lam μ r0 y) ≤
          (∑ s, lam r0 s * (μ r0 s y) ^ a) - (weightedMean (lam r0) (fun s => μ r0 s y)) ^ a
        rw [jensen_gap_eq_sum_bregman a (lam r0) (fun s => μ r0 s y) (hlam r0), Finset.mul_sum]
        refine Finset.sum_le_sum fun s _ => ?_
        have hpt := (wall_one_scalar_bregman_taylor_all_alpha_sandwich.1 a (μ r0 s y)
          (sliceMixture lam μ r0 y) ha1 ha2 ((hμ r0 s).1 y) ((hν_prob r0).1 y)).1
        have hm : (a * (a - 1) / 2) *
            (lam r0 s * refinedQuad a (μ r0 s y) (sliceMixture lam μ r0 y)) =
            lam r0 s * ((a * (a - 1) / 2) *
              refinedQuad a (μ r0 s y) (sliceMixture lam μ r0 y)) := by ring
        rw [hm]
        exact mul_le_mul_of_nonneg_left hpt ((hlam r0).1 s)
      · refine ⟨y0, Finset.mem_univ y0, ?_⟩
        change (a * (a - 1) / 2) * ∑ s, lam r0 s * refinedQuad a (μ r0 s y0) (sliceMixture lam μ r0 y0) <
          (∑ s, lam r0 s * (μ r0 s y0) ^ a) - (weightedMean (lam r0) (fun s => μ r0 s y0)) ^ a
        rw [jensen_gap_eq_sum_bregman a (lam r0) (fun s => μ r0 s y0) (hlam r0), Finset.mul_sum]
        refine Finset.sum_lt_sum ?_ ?_
        · intro s _
          have hpt := (wall_one_scalar_bregman_taylor_all_alpha_sandwich.1 a (μ r0 s y0)
            (sliceMixture lam μ r0 y0) ha1 ha2 ((hμ r0 s).1 y0) ((hν_prob r0).1 y0)).1
          have hm : (a * (a - 1) / 2) *
              (lam r0 s * refinedQuad a (μ r0 s y0) (sliceMixture lam μ r0 y0)) =
              lam r0 s * ((a * (a - 1) / 2) *
                refinedQuad a (μ r0 s y0) (sliceMixture lam μ r0 y0)) := by ring
          rw [hm]
          exact mul_le_mul_of_nonneg_left hpt ((hlam r0).1 s)
        · refine ⟨s0, Finset.mem_univ s0, ?_⟩
          have hpt := (wall_one_scalar_bregman_taylor_all_alpha_sandwich.1 a (μ r0 s0 y0)
            (sliceMixture lam μ r0 y0) ha1 ha2 ((hμ r0 s0).1 y0) ((hν_prob r0).1 y0)).2 ha_lt hne0
          have hm : (a * (a - 1) / 2) *
              (lam r0 s0 * refinedQuad a (μ r0 s0 y0) (sliceMixture lam μ r0 y0)) =
              lam r0 s0 * ((a * (a - 1) / 2) *
                refinedQuad a (μ r0 s0 y0) (sliceMixture lam μ r0 y0)) := by ring
          rw [hm]
          exact mul_lt_mul_of_pos_left hpt hlam0

/-- Positivity of `Φ_a(μ)` for any finite probability distribution and `a : ℝ`. -/
private lemma renyiMoment_pos_of_isProb {α : Type*} [Fintype α] [Nonempty α]
    (a : ℝ) (μ : α → ℝ) (hμ : IsProbDist μ) : 0 < renyiMoment a μ := by
  have hex : ∃ x : α, 0 < μ x := by
    by_contra hall
    have hz : ∀ x : α, μ x = 0 := fun x =>
      le_antisymm (le_of_not_gt fun hx => hall ⟨x, hx⟩) (hμ.1 x)
    have hsum : ∑ x : α, μ x = 0 := Finset.sum_eq_zero fun x _ => hz x
    linarith [hμ.2]
  rcases hex with ⟨x0, hx0⟩
  unfold renyiMoment
  exact Finset.sum_pos' (fun x _ => Real.rpow_nonneg (hμ.1 x) a)
    ⟨x0, Finset.mem_univ x0, Real.rpow_pos_of_pos hx0 a⟩

/-- Convexity of `u ↦ u^a` for `a > 1`: `Φ_a` contracts under convex combinations of permutations. -/
private lemma renyiMoment_convex_perm_le {ι Y : Type*} [Fintype ι] [Fintype Y]
    {a : ℝ} (ha : 1 < a) (κ : ι → ℝ) (hκ : IsProbDist κ)
    (π : ι → Y ≃ Y) (pk : Y → ℝ) (hpk : ∀ y, 0 ≤ pk y) :
    renyiMoment a (fun y => ∑ i, κ i * pk (π i y)) ≤ renyiMoment a pk := by
  have hb_nn : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ bregmanPow a u v := by
    intro u v hu hv
    by_cases huv : u = v
    · subst huv; unfold bregmanPow; ring_nf; exact le_refl 0
    · rcases bregmanPow_exists_midpt ha hu hv huv with ⟨d, hmin_d, _, hrepr⟩
      rw [hrepr]
      have hd_nn : 0 ≤ d := le_trans (le_min hu hv) hmin_d.le
      exact mul_nonneg (mul_nonneg (by nlinarith) (Real.rpow_nonneg hd_nn _)) (sq_nonneg _)
  unfold renyiMoment
  have hpoint : ∀ y : Y, (∑ i, κ i * pk (π i y)) ^ a ≤ ∑ i, κ i * (pk (π i y)) ^ a := by
    intro y
    have hm_nn : 0 ≤ weightedMean κ (fun i => pk (π i y)) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hκ.1 i) (hpk (π i y))
    have hgap : 0 ≤ (∑ i, κ i * (pk (π i y)) ^ a) - (weightedMean κ (fun i => pk (π i y))) ^ a := by
      rw [jensen_gap_eq_sum_bregman a κ (fun i => pk (π i y)) hκ]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hκ.1 i) (hb_nn _ _ (hpk (π i y)) hm_nn)
    unfold weightedMean at hgap
    linarith
  calc
    ∑ y, (∑ i, κ i * pk (π i y)) ^ a
        ≤ ∑ y, ∑ i, κ i * (pk (π i y)) ^ a := Finset.sum_le_sum fun y _ => hpoint y
    _ = ∑ i, κ i * ∑ y, (pk (π i y)) ^ a := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ i, κ i * ∑ y, (pk y) ^ a := by
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        exact Equiv.sum_comp (π i) (fun y => (pk y) ^ a)
    _ = ∑ y, (pk y) ^ a := by rw [← Finset.sum_mul, hκ.2, one_mul]

/-- **Theorem 2B (Exact All-`α ∈ (1, 2]` 4-Term Excess-Cancellation Budget `[NZ1a]`)**:
For ANY finite nonempty spaces `ρ, Y`, slice space `σ`, probability laws `pr, pk, lam, μ`,
and `a ∈ (1, 2]`, with joint law `P(r, y) = pr(r) · ν_r(y)`:
1. **Exact Multiplicative Identity**:
   `E_a(P) / E_a(p_k) = E_a(p_r) · (1 - i_a - c_a)`;
2. **Exact 4-Term Excess-Cancellation Budget (`1 = f_floor + f_rest + f_C + f_net`)**:
   whenever `1 < E_a(p_r)`, dividing by the raw excess `E_a(p_r) - 1 > 0` yields
   - `f_floor + f_rest + f_C + f_net = 1` identically,
   - `0 ≤ f_floor` and `0 ≤ f_rest` unconditionally,
   - `0 ≤ f_C` whenever every slice is a convex combination of bijective permutations of `p_k`,
   - `f_C = 0` identically for point-mass carries (`∀ r s, ∃ π : Y ≃ Y, μ r s = pk ∘ π`, e.g. `m = 1`),
   - Exact growth-vs-contraction equivalence:
     `E_a(P) ≤ E_a(p_k) ↔ f_net ≤ 0 ↔ 1 ≤ f_floor + f_rest + f_C`,
     and sufficient zero-log condition `1 ≤ f_floor + f_C → E_a(P) ≤ E_a(p_k)`. -/
theorem wall_one_all_alpha_excess_cancellation_budget
    {ρ σ Y : Type*} [Fintype ρ] [Fintype σ] [Fintype Y] [Nonempty ρ] [Nonempty Y]
    {a : ℝ} (ha1 : 1 < a) (ha2 : a ≤ 2)
    (pr : ρ → ℝ) (pk : Y → ℝ) (lam : ρ → σ → ℝ) (μ : ρ → σ → Y → ℝ)
    (hpr : IsProbDist pr) (hpk : IsProbDist pk)
    (hlam : ∀ r, IsProbDist (lam r)) (hμ : ∀ r s, IsProbDist (μ r s)) :
    let P : ρ × Y → ℝ := fun ry => pr ry.1 * sliceMixture lam μ ry.1 ry.2
    let Em : ℝ := renyiDensityMoment a pr
    let Ek : ℝ := renyiDensityMoment a pk
    let Ekm : ℝ := renyiDensityMoment a P
    let normDen : ℝ := renyiMoment a pr * renyiMoment a pk
    let i_all : ℝ := sMixGap a pr lam μ / normDen
    let i_floor : ℝ := sMixRefinedFloor a pr lam μ / normDen
    let i_rest : ℝ := (sMixGap a pr lam μ - sMixRefinedFloor a pr lam μ) / normDen
    let c_carry : ℝ := sMixCarryDeficit a pr pk lam μ / normDen
    -- (1) Exact multiplicative density-moment identity
    (Ekm / Ek = Em * (1 - i_all - c_carry)) ∧
    -- (2) Exact 4-term excess-cancellation budget whenever Em > 1
    (1 < Em →
      let f_floor : ℝ := Em * i_floor / (Em - 1)
      let f_rest : ℝ := Em * i_rest / (Em - 1)
      let f_C : ℝ := Em * c_carry / (Em - 1)
      let f_net : ℝ := (Ekm / Ek - 1) / (Em - 1)
      f_floor + f_rest + f_C + f_net = 1 ∧
      0 ≤ f_floor ∧ 0 ≤ f_rest ∧
      ((∀ r s, ∃ (ι : Type) (_ : Fintype ι) (κ : ι → ℝ) (π : ι → Y ≃ Y),
          IsProbDist κ ∧ ∀ y, μ r s y = ∑ i, κ i * pk (π i y)) → 0 ≤ f_C) ∧
      ((∀ r s, ∃ π : Y ≃ Y, ∀ y, μ r s y = pk (π y)) → f_C = 0) ∧
      (Ekm ≤ Ek ↔ f_net ≤ 0) ∧
      (Ekm ≤ Ek ↔ 1 ≤ f_floor + f_rest + f_C) ∧
      (1 ≤ f_floor + f_C → Ekm ≤ Ek)) := by
  intro P Em Ek Ekm normDen i_all i_floor i_rest c_carry
  have hΦr_pos : 0 < renyiMoment a pr := renyiMoment_pos_of_isProb a pr hpr
  have hΦk_pos : 0 < renyiMoment a pk := renyiMoment_pos_of_isProb a pk hpk
  have hden_pos : 0 < normDen := mul_pos hΦr_pos hΦk_pos
  have hNρ_pos : (0 : ℝ) < (Fintype.card ρ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hNY_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hEm_pos : 0 < Em := mul_pos (Real.rpow_pos_of_pos hNρ_pos _) hΦr_pos
  have hEk_pos : 0 < Ek := mul_pos (Real.rpow_pos_of_pos hNY_pos _) hΦk_pos
  have hcard_rpow : ((Fintype.card (ρ × Y) : ℝ)) ^ (a - 1) =
      (Fintype.card ρ : ℝ) ^ (a - 1) * (Fintype.card Y : ℝ) ^ (a - 1) := by
    rw [Fintype.card_prod, Nat.cast_mul, Real.mul_rpow hNρ_pos.le hNY_pos.le]
  have hsub_eq :=
    ((wall_one_all_alpha_smixture_refined_zero_log_convexity_floor pr lam μ hpr hlam hμ).2.2.2.1
      a ha1 ha2 pk).1
  have hmult : Ekm / Ek = Em * (1 - i_all - c_carry) := by
    dsimp only [Ekm, Ek, Em, renyiDensityMoment, i_all, c_carry, normDen]
    rw [hcard_rpow]
    have hPeq : renyiMoment a P =
        renyiMoment a pr * renyiMoment a pk - sMixCarryDeficit a pr pk lam μ -
          sMixGap a pr lam μ := hsub_eq
    rw [hPeq]
    have h1 : ((Fintype.card Y : ℝ) ^ (a - 1)) ≠ 0 := (Real.rpow_pos_of_pos hNY_pos _).ne'
    field_simp [h1, hΦr_pos.ne', hΦk_pos.ne']
    ring
  refine ⟨hmult, ?_⟩
  intro hEm_gt1 f_floor f_rest f_C f_net
  have hex_pos : 0 < Em - 1 := by linarith
  have hsum1 : f_floor + f_rest + f_C + f_net = 1 := by
    dsimp only [f_floor, f_rest, f_C, f_net]
    rw [hmult]
    have hi_split : i_floor + i_rest = i_all := by
      dsimp only [i_floor, i_rest, i_all]
      field_simp [hden_pos.ne']
      ring
    have hnum : Em * i_floor + Em * i_rest + Em * c_carry + (Em * (1 - i_all - c_carry) - 1) =
        Em - 1 := by
      have : Em * i_floor + Em * i_rest = Em * i_all := by rw [← mul_add, hi_split]
      linarith
    calc
      Em * i_floor / (Em - 1) + Em * i_rest / (Em - 1) + Em * c_carry / (Em - 1) +
          (Em * (1 - i_all - c_carry) - 1) / (Em - 1)
          = (Em * i_floor + Em * i_rest + Em * c_carry + (Em * (1 - i_all - c_carry) - 1)) /
              (Em - 1) := by ring
      _ = (Em - 1) / (Em - 1) := by rw [hnum]
      _ = 1 := div_self hex_pos.ne'
  have hfloor_hier :=
    (wall_one_all_alpha_smixture_refined_zero_log_convexity_floor pr lam μ hpr hlam hμ).1
      a ha1 ha2 (fun _ _ => 1) (fun r s y => by
        have hle := Finset.single_le_sum (f := fun z => μ r s z)
          (fun z _ => (hμ r s).1 z) (Finset.mem_univ y)
        linarith [(hμ r s).2])
  have hf_floor_nn : 0 ≤ f_floor := by
    dsimp only [f_floor, i_floor]
    exact div_nonneg (mul_nonneg hEm_pos.le (div_nonneg (le_trans hfloor_hier.1 hfloor_hier.2.1) hden_pos.le))
      hex_pos.le
  have hf_rest_nn : 0 ≤ f_rest := by
    dsimp only [f_rest, i_rest]
    have hdiff_nn : 0 ≤ sMixGap a pr lam μ - sMixRefinedFloor a pr lam μ := by
      linarith [hfloor_hier.2.2]
    exact div_nonneg (mul_nonneg hEm_pos.le (div_nonneg hdiff_nn hden_pos.le)) hex_pos.le
  have hf_C_nn :
      (∀ r s, ∃ (ι : Type) (_ : Fintype ι) (κ : ι → ℝ) (π : ι → Y ≃ Y),
        IsProbDist κ ∧ ∀ y, μ r s y = ∑ i, κ i * pk (π i y)) → 0 ≤ f_C := by
    intro hcarry
    dsimp only [f_C, c_carry]
    refine div_nonneg (mul_nonneg hEm_pos.le (div_nonneg ?_ hden_pos.le)) hex_pos.le
    unfold sMixCarryDeficit
    refine Finset.sum_nonneg fun r _ =>
      mul_nonneg (Real.rpow_nonneg (hpr.1 r) a) (Finset.sum_nonneg fun s _ =>
        mul_nonneg ((hlam r).1 s) ?_)
    rcases hcarry r s with ⟨ι, _, κ, π, hκ, hrepr⟩
    have hfun : μ r s = fun y => ∑ i, κ i * pk (π i y) := funext hrepr
    rw [hfun]
    linarith [renyiMoment_convex_perm_le ha1 κ hκ π pk hpk.1]
  have hf_C_zero : (∀ r s, ∃ π : Y ≃ Y, ∀ y, μ r s y = pk (π y)) → f_C = 0 := by
    intro hpt
    dsimp only [f_C, c_carry]
    have hC0 : sMixCarryDeficit a pr pk lam μ = 0 := by
      unfold sMixCarryDeficit
      refine Finset.sum_eq_zero fun r _ => ?_
      suffices ∑ s, lam r s * (renyiMoment a pk - renyiMoment a (μ r s)) = 0 by simp [this]
      refine Finset.sum_eq_zero fun s _ => ?_
      rcases hpt r s with ⟨π, hrepr⟩
      have heq : renyiMoment a (μ r s) = renyiMoment a pk := by
        unfold renyiMoment
        have hfun : ∀ y, (μ r s y) ^ a = (pk (π y)) ^ a := fun y => by rw [hrepr y]
        simp_rw [hfun]
        exact Equiv.sum_comp π (fun y => (pk y) ^ a)
      rw [heq, sub_self, mul_zero]
    rw [hC0, zero_div, mul_zero, zero_div]
  have hle_iff_net : Ekm ≤ Ek ↔ f_net ≤ 0 := by
    dsimp only [f_net]
    rw [div_nonpos_iff]
    constructor
    · intro hle
      right
      refine ⟨?_, hex_pos.le⟩
      have : Ekm / Ek ≤ 1 := (div_le_one hEk_pos).mpr hle
      linarith
    · intro h
      rcases h with ⟨_, hbad⟩ | ⟨hnum, _⟩
      · linarith
      · exact (div_le_one hEk_pos).mp (by linarith)
  have hle_iff_sum : Ekm ≤ Ek ↔ 1 ≤ f_floor + f_rest + f_C := by
    rw [hle_iff_net]
    constructor <;> intro h <;> linarith [hsum1]
  have hsuff : 1 ≤ f_floor + f_C → Ekm ≤ Ek := by
    intro h
    rw [hle_iff_sum]
    linarith [hf_rest_nn]
  exact ⟨hsum1, hf_floor_nn, hf_rest_nn, hf_C_nn, hf_C_zero, hle_iff_net, hle_iff_sum, hsuff⟩

-- =================================================================================================
-- SECTION 3: Exact `α = 2` `i_2 = D̄ · η` Factorization, Carry-Damping Cap, Orthonormal Antenna
--            Enrichment, & Closed-Form `m = 2` Syracuse Carry Law (`[NX1 + NY1]`)
-- =================================================================================================

/-- Convex combination of bijective permutations of `p_k` cannot increase `Coll` (`L^2` contraction). -/
private lemma collProb_convex_perm_le {ι Y : Type*} [Fintype ι] [Fintype Y]
    (κ : ι → ℝ) (hκ : IsProbDist κ) (π : ι → Y ≃ Y) (pk : Y → ℝ) :
    collProb (fun y => ∑ i, κ i * pk (π i y)) ≤ collProb pk := by
  unfold collProb
  have hpoint : ∀ y : Y, (∑ i, κ i * pk (π i y)) ^ 2 ≤ ∑ i, κ i * (pk (π i y)) ^ 2 := by
    intro y
    have hv := weightedVar_nonneg κ (fun i => pk (π i y)) hκ.1
    rw [weightedVar_eq_sub_sq κ (fun i => pk (π i y)) hκ] at hv
    unfold weightedMean at hv
    linarith
  calc
    ∑ y, (∑ i, κ i * pk (π i y)) ^ 2
        ≤ ∑ y, ∑ i, κ i * (pk (π i y)) ^ 2 := Finset.sum_le_sum fun y _ => hpoint y
    _ = ∑ i, κ i * ∑ y, (pk (π i y)) ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ i, κ i * ∑ y, (pk y) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        exact Equiv.sum_comp (π i) (fun y => (pk y) ^ 2)
    _ = ∑ y, (pk y) ^ 2 := by rw [← Finset.sum_mul, hκ.2, one_mul]

/-- Exact `α = 2` gap vs fluctuation energy difference identity. -/
private lemma sMixFluctEnergy_sub_gap {ρ σ Y : Type*} [Fintype ρ] [Fintype σ] [Fintype Y]
    [Nonempty Y] (pr : ρ → ℝ) (lam : ρ → σ → ℝ) (μ : ρ → σ → Y → ℝ)
    (hlam : ∀ r, IsProbDist (lam r)) (hμ : ∀ r s, IsProbDist (μ r s)) :
    sMixFluctEnergy pr lam μ - sMixGap 2 pr lam μ =
      ∑ r, (pr r) ^ 2 * fluctEnergy (sliceMixture lam μ r) := by
  have hν := sliceMixture_isProb lam μ hlam hμ
  unfold sMixFluctEnergy sMixGap
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Real.rpow_two, fluctEnergy_eq_collProb_sub _ (hν r), renyiMoment_two_eq_collProb]
  have h1 : ∑ s, lam r s * fluctEnergy (μ r s) =
      (∑ s, lam r s * renyiMoment 2 (μ r s)) - 1 / (Fintype.card Y : ℝ) := by
    have hfl : ∀ s, lam r s * fluctEnergy (μ r s) =
        lam r s * renyiMoment 2 (μ r s) - (1 / (Fintype.card Y : ℝ)) * lam r s := by
      intro s
      rw [fluctEnergy_eq_collProb_sub _ (hμ r s), renyiMoment_two_eq_collProb]
      ring
    simp_rw [hfl, Finset.sum_sub_distrib, ← Finset.mul_sum, (hlam r).2, mul_one]
  rw [h1]
  ring

/-- **Theorem 3A (Exact `α = 2` S-Mixture De-Coherence Factorization `i_2 = D̄ · η`,
Carry-Damping Energy Cap, & Pairwise Slice Overlap `[NX1]`)**:
1. Unconditional bounds `0 ≤ I_2 ≤ En`, exact residual `En - I_2 = ∑_r p_r^2 fluctEnergy(ν_r) ≥ 0`,
   and **`i_2 = D̄ · η`** identically (including `En = 0`);
2. `0 ≤ D̄ ≤ 1`, with exact extremality characterizations when `En > 0`:
   - `D̄ = 0 ↔ ∀ r s, 0 < p_r(r) → 0 < lam(r, s) → μ(r, s) = ν_r`,
   - `D̄ = 1 ↔ ∀ r, 0 < p_r(r) → ∀ y, ν_r(y) = 1 / |Y|`;
3. **Carry-Damping Energy Cap**: whenever each slice `μ(r, s)` is a convex combination of
   bijective permutations of `p_k` (e.g., `κ_{r,s} * (π_S p_k)` on `ZMod (3^k)`),
   `η ≤ 1 - 1 / (|Y| · Coll(p_k))` and `i_2 ≤ D̄ · (1 - 1 / (|Y| · Coll(p_k)))`;
4. **Exact Pairwise `L^2` Slice-Overlap Identity**:
   `I_2 = (1/2) ∑_r p_r^2 ∑_{s,t} lam(r,s) lam(r,t) ∑_y (μ(r,s,y) - μ(r,t,y))^2` and
   `En - I_2 = ∑_r p_r^2 ∑_{s,t} lam(r,s) lam(r,t) ∑_y (μ(r,s,y) - 1/|Y|)(μ(r,t,y) - 1/|Y|)`. -/
theorem wall_one_alpha_two_smixture_decoherence_factorization_and_carry_cap
    {ρ σ Y : Type*} [Fintype ρ] [Fintype σ] [Fintype Y] [Nonempty ρ] [Nonempty Y]
    (pr : ρ → ℝ) (pk : Y → ℝ) (lam : ρ → σ → ℝ) (μ : ρ → σ → Y → ℝ)
    (hpr : IsProbDist pr) (hpk : IsProbDist pk)
    (hlam : ∀ r, IsProbDist (lam r)) (hμ : ∀ r s, IsProbDist (μ r s)) :
    -- (1) Exact i_2 = D̄ · η factorization and 0 ≤ I_2 ≤ En
    (0 ≤ sMixGap 2 pr lam μ ∧
      sMixGap 2 pr lam μ ≤ sMixFluctEnergy pr lam μ ∧
      sMixFluctEnergy pr lam μ - sMixGap 2 pr lam μ =
        ∑ r, (pr r) ^ 2 * fluctEnergy (sliceMixture lam μ r) ∧
      sMixNormGap pr pk lam μ = sMixMeanDecoh pr lam μ * sMixEta pr pk lam μ) ∧
    -- (2) Exact range 0 ≤ D̄ ≤ 1 and extremality characterizations
    (0 ≤ sMixMeanDecoh pr lam μ ∧ sMixMeanDecoh pr lam μ ≤ 1 ∧
      (0 < sMixFluctEnergy pr lam μ →
        (sMixMeanDecoh pr lam μ = 0 ↔
          ∀ r s y, 0 < pr r → 0 < lam r s → μ r s y = sliceMixture lam μ r y) ∧
        (sMixMeanDecoh pr lam μ = 1 ↔
          ∀ r y, 0 < pr r → sliceMixture lam μ r y = 1 / (Fintype.card Y : ℝ)))) ∧
    -- (3) Carry-damping fluctuation energy cap η ≤ 1 - 1/(|Y| · Coll(p_k))
    ((∀ r s, ∃ (ι : Type) (_ : Fintype ι) (κ : ι → ℝ) (π : ι → Y ≃ Y),
        IsProbDist κ ∧ ∀ y, μ r s y = ∑ i, κ i * pk (π i y)) →
      sMixEta pr pk lam μ ≤ 1 - 1 / ((Fintype.card Y : ℝ) * collProb pk) ∧
      sMixNormGap pr pk lam μ ≤
        sMixMeanDecoh pr lam μ * (1 - 1 / ((Fintype.card Y : ℝ) * collProb pk))) ∧
    -- (4) Exact pairwise L^2 slice-difference and centered-overlap identities
    (sMixGap 2 pr lam μ =
        (1 / 2) * ∑ r, (pr r) ^ 2 *
          ∑ s, ∑ t, lam r s * lam r t * ∑ y, (μ r s y - μ r t y) ^ 2 ∧
      sMixFluctEnergy pr lam μ - sMixGap 2 pr lam μ =
        ∑ r, (pr r) ^ 2 *
          ∑ s, ∑ t, lam r s * lam r t *
            ∑ y, (μ r s y - 1 / (Fintype.card Y : ℝ)) *
              (μ r t y - 1 / (Fintype.card Y : ℝ))) := by
  have hres := sMixFluctEnergy_sub_gap pr lam μ hlam hμ
  have hres_nn : 0 ≤ ∑ r, (pr r) ^ 2 * fluctEnergy (sliceMixture lam μ r) :=
    Finset.sum_nonneg fun r _ => mul_nonneg (sq_nonneg _) (fluctEnergy_nonneg _)
  have hgap2_eq : sMixGap 2 pr lam μ =
      ∑ r, (pr r) ^ 2 * ∑ y, weightedVar (lam r) (fun s => μ r s y) := by
    have h := (wall_one_all_alpha_smixture_refined_zero_log_convexity_floor pr lam μ hpr hlam hμ).2.1
      (fun _ _ => 1) (fun r s y => by
        have hle := Finset.single_le_sum (f := fun z => μ r s z)
          (fun z _ => (hμ r s).1 z) (Finset.mem_univ y)
        linarith [(hμ r s).2])
    exact h.2.2
  have hI2_nn : 0 ≤ sMixGap 2 pr lam μ := by
    rw [hgap2_eq]
    exact Finset.sum_nonneg fun r _ => mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun y _ => weightedVar_nonneg _ _ (hlam r).1)
  have hI2_le_En : sMixGap 2 pr lam μ ≤ sMixFluctEnergy pr lam μ := by linarith
  have hD_nn : 0 ≤ sMixMeanDecoh pr lam μ := by
    unfold sMixMeanDecoh
    split_ifs with h0
    · exact le_refl 0
    · exact div_nonneg hI2_nn (le_trans hI2_nn hI2_le_En)
  have hD_le_one : sMixMeanDecoh pr lam μ ≤ 1 := by
    unfold sMixMeanDecoh
    split_ifs with h0
    · norm_num
    · have hEn_pos : 0 < sMixFluctEnergy pr lam μ :=
        lt_of_le_of_ne (le_trans hI2_nn hI2_le_En) (Ne.symm h0)
      exact (div_le_one hEn_pos).mpr hI2_le_En
  have hfact : sMixNormGap pr pk lam μ = sMixMeanDecoh pr lam μ * sMixEta pr pk lam μ := by
    unfold sMixNormGap sMixMeanDecoh sMixEta
    by_cases h0 : sMixFluctEnergy pr lam μ = 0
    · have hI0 : sMixGap 2 pr lam μ = 0 := le_antisymm (h0 ▸ hI2_le_En) hI2_nn
      simp [h0, hI0]
    · simp only [h0, ↓reduceIte]
      field_simp [h0]
  refine ⟨⟨hI2_nn, hI2_le_En, hres, hfact⟩, ⟨hD_nn, hD_le_one, ?_⟩, ?_, ?_⟩
  -- Part (2): Extremality characterizations when En > 0
  · intro hEn_pos
    have hEn_ne : sMixFluctEnergy pr lam μ ≠ 0 := hEn_pos.ne'
    refine ⟨?_, ?_⟩
    · -- D̄ = 0 ↔ all active slices equal ν_r
      unfold sMixMeanDecoh
      simp only [↓reduceIte, div_eq_zero_iff, hEn_ne, or_false, hgap2_eq]
      constructor
      · intro hsum0 r s y hpr_pos hlam_pos
        have hr0 : (pr r) ^ 2 * ∑ z, weightedVar (lam r) (fun t => μ r t z) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun r' _ =>
            mul_nonneg (sq_nonneg _)
              (Finset.sum_nonneg fun z _ => weightedVar_nonneg _ _ (hlam r').1)).mp
            hsum0 r (Finset.mem_univ r)
        have hvar_sum0 : ∑ z, weightedVar (lam r) (fun t => μ r t z) = 0 :=
          (mul_eq_zero.mp hr0).resolve_left (sq_pos_of_pos hpr_pos).ne'
        have hvar0 : weightedVar (lam r) (fun t => μ r t y) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun z _ =>
            weightedVar_nonneg _ _ (hlam r).1).mp hvar_sum0 y (Finset.mem_univ y)
        have ht0 : lam r s * (μ r s y - weightedMean (lam r) (fun t => μ r t y)) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun t _ =>
            mul_nonneg ((hlam r).1 t) (sq_nonneg _)).mp hvar0 s (Finset.mem_univ s)
        have hsq0 : (μ r s y - weightedMean (lam r) (fun t => μ r t y)) ^ 2 = 0 :=
          (mul_eq_zero.mp ht0).resolve_left hlam_pos.ne'
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      · intro hall
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hpr0 : pr r = 0
        · simp [hpr0]
        · have hpr_pos : 0 < pr r := lt_of_le_of_ne (hpr.1 r) (Ne.symm hpr0)
          suffices ∑ y, weightedVar (lam r) (fun s => μ r s y) = 0 by simp [this]
          refine Finset.sum_eq_zero fun y _ => ?_
          refine Finset.sum_eq_zero fun s _ => ?_
          by_cases hlam0 : lam r s = 0
          · simp [hlam0]
          · have hlam_pos : 0 < lam r s := lt_of_le_of_ne ((hlam r).1 s) (Ne.symm hlam0)
            have heq := hall r s y hpr_pos hlam_pos
            change lam r s * (μ r s y - sliceMixture lam μ r y) ^ 2 = 0
            rw [heq, sub_self, sq, zero_mul, mul_zero]
    · -- D̄ = 1 ↔ all active ν_r are exact uniform 1/|Y|
      unfold sMixMeanDecoh
      simp only [hEn_ne, ↓reduceIte, div_eq_one_iff_eq hEn_ne]
      constructor
      · intro hEq r y hpr_pos
        have hsum0 : ∑ r', (pr r') ^ 2 * fluctEnergy (sliceMixture lam μ r') = 0 := by
          linarith [hres, hEq]
        have hr0 : (pr r) ^ 2 * fluctEnergy (sliceMixture lam μ r) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun r' _ =>
            mul_nonneg (sq_nonneg _) (fluctEnergy_nonneg _)).mp
            hsum0 r (Finset.mem_univ r)
        have hfl0 : fluctEnergy (sliceMixture lam μ r) = 0 :=
          (mul_eq_zero.mp hr0).resolve_left (sq_pos_of_pos hpr_pos).ne'
        have hy0 : (sliceMixture lam μ r y - 1 / (Fintype.card Y : ℝ)) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun z _ => sq_nonneg _).mp hfl0 y (Finset.mem_univ y)
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hy0)
      · intro hall
        have hsum0 : ∑ r, (pr r) ^ 2 * fluctEnergy (sliceMixture lam μ r) = 0 := by
          refine Finset.sum_eq_zero fun r _ => ?_
          by_cases hpr0 : pr r = 0
          · simp [hpr0]
          · have hpr_pos : 0 < pr r := lt_of_le_of_ne (hpr.1 r) (Ne.symm hpr0)
            suffices fluctEnergy (sliceMixture lam μ r) = 0 by simp [this]
            refine Finset.sum_eq_zero fun y _ => ?_
            rw [hall r y hpr_pos, sub_self, sq, zero_mul]
        linarith [hres, hsum0]
  -- Part (3): Carry-damping fluctuation energy cap
  · intro hcarry
    have hcoll_pr_pos : 0 < collProb pr := collProb_pos_of_isProb pr hpr
    have hcoll_pk_pos : 0 < collProb pk := collProb_pos_of_isProb pk hpk
    have hN_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hEn_le : sMixFluctEnergy pr lam μ ≤ collProb pr * fluctEnergy pk := by
      unfold sMixFluctEnergy collProb
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun r _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      calc
        ∑ s, lam r s * fluctEnergy (μ r s)
            ≤ ∑ s, lam r s * fluctEnergy pk := by
              refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ ((hlam r).1 s)
              rcases hcarry r s with ⟨ι, _, κ, π, hκ, hrepr⟩
              rw [fluctEnergy_eq_collProb_sub _ (hμ r s), fluctEnergy_eq_collProb_sub _ hpk]
              have hfun : μ r s = fun y => ∑ i, κ i * pk (π i y) := funext hrepr
              rw [hfun]
              linarith [collProb_convex_perm_le κ hκ π pk]
        _ = fluctEnergy pk := by rw [← Finset.sum_mul, (hlam r).2, one_mul]
    have heta_le : sMixEta pr pk lam μ ≤ 1 - 1 / ((Fintype.card Y : ℝ) * collProb pk) := by
      unfold sMixEta
      have hden_pos : 0 < collProb pr * collProb pk := mul_pos hcoll_pr_pos hcoll_pk_pos
      calc
        sMixFluctEnergy pr lam μ / (collProb pr * collProb pk)
            ≤ (collProb pr * fluctEnergy pk) / (collProb pr * collProb pk) :=
              div_le_div_of_nonneg_right hEn_le hden_pos.le
        _ = fluctEnergy pk / collProb pk := by
              field_simp [hcoll_pr_pos.ne', hcoll_pk_pos.ne']
        _ = 1 - 1 / ((Fintype.card Y : ℝ) * collProb pk) := by
              rw [fluctEnergy_eq_collProb_sub pk hpk]
              field_simp [hN_pos.ne', hcoll_pk_pos.ne']
    exact ⟨heta_le, by rw [hfact]; exact mul_le_mul_of_nonneg_left heta_le hD_nn⟩
  -- Part (4): Pairwise L^2 slice difference and centered overlap
  · refine ⟨?_, ?_⟩
    · rw [hgap2_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hswap :
          ∑ y, weightedVar (lam r) (fun s => μ r s y) =
            (1 / 2) * ∑ s, ∑ t, lam r s * lam r t * ∑ y, (μ r s y - μ r t y) ^ 2 := by
        simp_rw [weightedVar_eq_half_pairwise (lam r) _ (hlam r)]
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.mul_sum]
      rw [hswap]
      ring
    · rw [hres]
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      unfold fluctEnergy
      have hcenter : ∀ y : Y,
          sliceMixture lam μ r y - 1 / (Fintype.card Y : ℝ) =
            ∑ s, lam r s * (μ r s y - 1 / (Fintype.card Y : ℝ)) := by
        intro y
        unfold sliceMixture
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hlam r).2, one_mul]
      simp_rw [hcenter, sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      refine Finset.sum_congr rfl fun y _ => by ring

/-- **Theorem 3B (Real Orthonormal-Mode Parseval Split & Antenna-Subset Enrichment `[NX1 + NY1]`)**:
For ANY finite real mode basis `{e_ξ}_{ξ ∈ Ξ}` giving a Parseval identity on mean-zero vectors
(`∀ f, ∑_y f(y) = 0 → ∑_y f(y)^2 = ∑_ξ (∑_y f(y) e_ξ(y))^2`), and ANY antenna subset `Ω ⊆ Ξ`:
1. `En = ∑_ξ En_ξ`, `I_2 = ∑_ξ I_ξ`, with `0 ≤ I_ξ ≤ En_ξ` for every mode `ξ`;
2. Additive split `I_2 = I_2(Ω) + I_2(Ω^c)` and `En = En(Ω) + En(Ω^c)`;
3. Exact convex-combination law `D̄ = (En(Ω)/En) · D̄|_Ω + (En(Ω^c)/En) · D̄|_{Ω^c}` (when
   `En(Ω) > 0` and `En(Ω^c) > 0`);
4. Exact antenna enrichment identity:
   `(I_2(Ω) / I_2) / (|Ω| / |Ξ|) = (D̄|_Ω / D̄) · ((En(Ω) / En) / (|Ω| / |Ξ|))`. -/
theorem wall_one_orthonormal_mode_parseval_and_antenna_enrichment
    {ρ σ Y Ξ : Type*} [Fintype ρ] [Fintype σ] [Fintype Y] [Fintype Ξ] [DecidableEq Ξ] [Nonempty Y]
    (pr : ρ → ℝ) (lam : ρ → σ → ℝ) (μ : ρ → σ → Y → ℝ)
    (hlam : ∀ r, IsProbDist (lam r)) (hμ : ∀ r s, IsProbDist (μ r s))
    (e : Ξ → Y → ℝ)
    (hParseval : ∀ f : Y → ℝ, (∑ y, f y = 0) →
      ∑ y, (f y) ^ 2 = ∑ ξ, (∑ y, f y * e ξ y) ^ 2)
    (Ω : Finset Ξ) :
    let coeff : ρ → σ → Ξ → ℝ := fun r s ξ =>
      ∑ y, (μ r s y - 1 / (Fintype.card Y : ℝ)) * e ξ y
    let modeEn : Ξ → ℝ := fun ξ => ∑ r, (pr r) ^ 2 * ∑ s, lam r s * (coeff r s ξ) ^ 2
    let modeI2 : Ξ → ℝ := fun ξ => ∑ r, (pr r) ^ 2 * weightedVar (lam r) (fun s => coeff r s ξ)
    let En_on : ℝ := ∑ ξ ∈ Ω, modeEn ξ
    let En_off : ℝ := ∑ ξ ∈ Ωᶜ, modeEn ξ
    let I2_on : ℝ := ∑ ξ ∈ Ω, modeI2 ξ
    let I2_off : ℝ := ∑ ξ ∈ Ωᶜ, modeI2 ξ
    (sMixFluctEnergy pr lam μ = ∑ ξ, modeEn ξ) ∧
    (sMixGap 2 pr lam μ = ∑ ξ, modeI2 ξ) ∧
    (∀ ξ, 0 ≤ modeI2 ξ ∧ modeI2 ξ ≤ modeEn ξ) ∧
    (sMixFluctEnergy pr lam μ = En_on + En_off ∧ sMixGap 2 pr lam μ = I2_on + I2_off) ∧
    (0 < En_on → 0 < En_off →
      sMixMeanDecoh pr lam μ =
        (En_on / sMixFluctEnergy pr lam μ) * (I2_on / En_on) +
        (En_off / sMixFluctEnergy pr lam μ) * (I2_off / En_off)) ∧
    (0 < sMixGap 2 pr lam μ → 0 < En_on → (Ω.card : ℝ) ≠ 0 → (Fintype.card Ξ : ℝ) ≠ 0 →
      (I2_on / sMixGap 2 pr lam μ) / ((Ω.card : ℝ) / (Fintype.card Ξ : ℝ)) =
        ((I2_on / En_on) / sMixMeanDecoh pr lam μ) *
        ((En_on / sMixFluctEnergy pr lam μ) / ((Ω.card : ℝ) / (Fintype.card Ξ : ℝ)))) := by
  intro coeff modeEn modeI2 En_on En_off I2_on I2_off
  have hν := sliceMixture_isProb lam μ hlam hμ
  have hN_ne : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmean0 : ∀ f : Y → ℝ, IsProbDist f →
      ∑ y, (f y - 1 / (Fintype.card Y : ℝ)) = 0 := by
    intro f hf
    rw [Finset.sum_sub_distrib, hf.2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hN_ne]
    ring
  have hEn_parseval : sMixFluctEnergy pr lam μ = ∑ ξ, modeEn ξ := by
    unfold sMixFluctEnergy
    have h1 : ∀ r s, fluctEnergy (μ r s) = ∑ ξ, (coeff r s ξ) ^ 2 := fun r s =>
      hParseval _ (hmean0 _ (hμ r s))
    calc
      ∑ r, (pr r) ^ 2 * ∑ s, lam r s * fluctEnergy (μ r s)
          = ∑ r, (pr r) ^ 2 * ∑ s, ∑ ξ, lam r s * (coeff r s ξ) ^ 2 := by
            refine Finset.sum_congr rfl fun r _ => ?_
            congr 1
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [h1 r s, Finset.mul_sum]
      _ = ∑ r, ∑ ξ, (pr r) ^ 2 * ∑ s, lam r s * (coeff r s ξ) ^ 2 := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_comm, Finset.mul_sum]
      _ = ∑ ξ, modeEn ξ := Finset.sum_comm
  have hν_coeff : ∀ r ξ,
      ∑ y, (sliceMixture lam μ r y - 1 / (Fintype.card Y : ℝ)) * e ξ y =
        weightedMean (lam r) (fun s => coeff r s ξ) := by
    intro r ξ
    have hcenter : ∀ y : Y,
        sliceMixture lam μ r y - 1 / (Fintype.card Y : ℝ) =
          ∑ s, lam r s * (μ r s y - 1 / (Fintype.card Y : ℝ)) := by
      intro y
      unfold sliceMixture
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hlam r).2, one_mul]
    simp_rw [hcenter, Finset.sum_mul]
    rw [Finset.sum_comm]
    unfold weightedMean
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  have hres_parseval :
      ∑ r, (pr r) ^ 2 * fluctEnergy (sliceMixture lam μ r) =
        ∑ ξ, ∑ r, (pr r) ^ 2 * (weightedMean (lam r) (fun s => coeff r s ξ)) ^ 2 := by
    have h1 : ∀ r, fluctEnergy (sliceMixture lam μ r) =
        ∑ ξ, (weightedMean (lam r) (fun s => coeff r s ξ)) ^ 2 := by
      intro r
      unfold fluctEnergy
      rw [hParseval _ (hmean0 _ (hν r))]
      exact Finset.sum_congr rfl fun ξ _ => by rw [hν_coeff r ξ]
    calc
      ∑ r, (pr r) ^ 2 * fluctEnergy (sliceMixture lam μ r)
          = ∑ r, ∑ ξ, (pr r) ^ 2 * (weightedMean (lam r) (fun s => coeff r s ξ)) ^ 2 := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [h1 r, Finset.mul_sum]
      _ = _ := Finset.sum_comm
  have hI2_parseval : sMixGap 2 pr lam μ = ∑ ξ, modeI2 ξ := by
    have hres := sMixFluctEnergy_sub_gap pr lam μ hlam hμ
    have hdiff : sMixGap 2 pr lam μ =
        sMixFluctEnergy pr lam μ - ∑ r, (pr r) ^ 2 * fluctEnergy (sliceMixture lam μ r) := by
      linarith
    rw [hdiff, hEn_parseval, hres_parseval, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    dsimp only [modeEn, modeI2]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [weightedVar_eq_sub_sq (lam r) (fun s => coeff r s ξ) (hlam r)]
    ring
  have hmode_bounds : ∀ ξ, 0 ≤ modeI2 ξ ∧ modeI2 ξ ≤ modeEn ξ := by
    intro ξ
    refine ⟨Finset.sum_nonneg fun r _ =>
        mul_nonneg (sq_nonneg _) (weightedVar_nonneg _ _ (hlam r).1), ?_⟩
    refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [weightedVar_eq_sub_sq (lam r) (fun s => coeff r s ξ) (hlam r)]
    linarith [sq_nonneg (weightedMean (lam r) (fun s => coeff r s ξ))]
  have hsplit_En : sMixFluctEnergy pr lam μ = En_on + En_off := by
    rw [hEn_parseval]
    exact (Finset.sum_add_sum_compl Ω modeEn).symm
  have hsplit_I2 : sMixGap 2 pr lam μ = I2_on + I2_off := by
    rw [hI2_parseval]
    exact (Finset.sum_add_sum_compl Ω modeI2).symm
  refine ⟨hEn_parseval, hI2_parseval, hmode_bounds, ⟨hsplit_En, hsplit_I2⟩, ?_, ?_⟩
  · intro hOn hOff
    have hEn_pos : 0 < sMixFluctEnergy pr lam μ := by linarith
    unfold sMixMeanDecoh
    simp only [hEn_pos.ne', ↓reduceIte]
    rw [hsplit_I2]
    field_simp [hEn_pos.ne', hOn.ne', hOff.ne']
  · intro hI2_pos hOn hΩ hΞ
    have hI2_le_En : sMixGap 2 pr lam μ ≤ sMixFluctEnergy pr lam μ := by
      have hres := sMixFluctEnergy_sub_gap pr lam μ hlam hμ
      have hnn : 0 ≤ ∑ r, (pr r) ^ 2 * fluctEnergy (sliceMixture lam μ r) :=
        Finset.sum_nonneg fun r _ => mul_nonneg (sq_nonneg _) (fluctEnergy_nonneg _)
      linarith
    have hEn_pos : 0 < sMixFluctEnergy pr lam μ := lt_of_lt_of_le hI2_pos hI2_le_En
    unfold sMixMeanDecoh
    simp only [hEn_pos.ne', ↓reduceIte]
    field_simp [hI2_pos.ne', hEn_pos.ne', hOn.ne', hΩ, hΞ]

/-- **Theorem 3C (Closed-Form `m = 2` Syracuse Carry Law `C_2 = 2^{-S}(3 + 2^{S_1})` & Automatic
`3ℤ`-Voidness on `ZMod 9`, `[NY1]`)**:
1. Exact `ZMod (3^(k+2))` 2-step composition:
   `syrStepZMod3 (k+2) v2 (syrStepZMod3 (k+2) v1 x) = invTwoPow3 (k+2) (v1+v2) * (9*x) + syrCarry2ZMod3 (k+2) v1 (v1+v2)`;
2. Exact rational lift on `ℚ`:
   `((3 * ((3 * x + 1) / 2^v1) + 1) / 2^v2) = (9 * x + 3 + 2^v1) / 2^(v1 + v2)`;
3. Automatic `3ℤ`-voidness: for EVERY `k, S1, S : ℕ`, `¬ (3 ∣ (syrCarry2ZMod3 (k + 2) S1 S).val)`
   (equivalently `((syrCarry2ZMod3 (k + 2) S1 S).val % 9) % 3 ≠ 0`), with exact residue-carry
   decomposition `C_2.val = (C_2.val % 9) + 9 * (C_2.val / 9)`. -/
theorem wall_one_closed_form_m2_syracuse_carry_and_three_z_voidness :
    (∀ k v1 v2 : ℕ, ∀ x : ZMod (3 ^ (k + 2)),
      syrStepZMod3 (k + 2) v2 (syrStepZMod3 (k + 2) v1 x) =
        invTwoPow3 (k + 2) (v1 + v2) * (9 * x) + syrCarry2ZMod3 (k + 2) v1 (v1 + v2)) ∧
    (∀ (v1 v2 : ℕ) (x : ℚ),
      (3 * ((3 * x + 1) / (2 : ℚ) ^ v1) + 1) / (2 : ℚ) ^ v2 =
        (9 * x + 3 + (2 : ℚ) ^ v1) / (2 : ℚ) ^ (v1 + v2)) ∧
    (∀ k S1 S : ℕ,
      ¬ (3 ∣ (syrCarry2ZMod3 (k + 2) S1 S).val) ∧
      ((syrCarry2ZMod3 (k + 2) S1 S).val % 9) % 3 ≠ 0 ∧
      (syrCarry2ZMod3 (k + 2) S1 S).val =
        (syrCarry2ZMod3 (k + 2) S1 S).val % 9 + 9 * ((syrCarry2ZMod3 (k + 2) S1 S).val / 9)) := by
  have htwo_val : ∀ L : ℕ, ((twoUnit3 L : (ZMod (3 ^ L))ˣ) : ZMod (3 ^ L)) = 2 := by
    intro L
    unfold twoUnit3
    exact ZMod.coe_unitOfCoprime 2 _
  have hinv_add : ∀ L a b : ℕ, invTwoPow3 L (a + b) = invTwoPow3 L a * invTwoPow3 L b := by
    intro L a b
    unfold invTwoPow3
    rw [pow_add, Units.val_mul]
  have hinv_mul_two : ∀ L v : ℕ, invTwoPow3 L v * (2 : ZMod (3 ^ L)) ^ v = 1 := by
    intro L v
    unfold invTwoPow3
    rw [← htwo_val L, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow, inv_mul_cancel,
      one_pow, Units.val_one]
  refine ⟨?_, ?_, ?_⟩
  · intro k v1 v2 x
    unfold syrStepZMod3 syrCarry2ZMod3
    have hmul : invTwoPow3 (k + 2) (v1 + v2) * (2 : ZMod (3 ^ (k + 2))) ^ v1 =
        invTwoPow3 (k + 2) v2 := by
      rw [hinv_add, mul_comm (invTwoPow3 (k + 2) v1), mul_assoc, hinv_mul_two, mul_one]
    calc
      invTwoPow3 (k + 2) v2 * (3 * (invTwoPow3 (k + 2) v1 * (3 * x + 1)) + 1)
          = invTwoPow3 (k + 2) v2 * invTwoPow3 (k + 2) v1 * (9 * x + 3) +
              invTwoPow3 (k + 2) v2 := by ring
      _ = invTwoPow3 (k + 2) (v1 + v2) * (9 * x + 3) +
              invTwoPow3 (k + 2) (v1 + v2) * (2 : ZMod (3 ^ (k + 2))) ^ v1 := by
            have h1 : invTwoPow3 (k + 2) v2 * invTwoPow3 (k + 2) v1 =
                invTwoPow3 (k + 2) (v1 + v2) := by
              rw [hinv_add, mul_comm]
            rw [h1, ← hmul]
      _ = invTwoPow3 (k + 2) (v1 + v2) * (9 * x) +
            invTwoPow3 (k + 2) (v1 + v2) * (3 + (2 : ZMod (3 ^ (k + 2))) ^ v1) := by ring
  · intro v1 v2 x
    have h2v1 : ((2 : ℚ) ^ v1) ≠ 0 := by positivity
    have h2v2 : ((2 : ℚ) ^ v2) ≠ 0 := by positivity
    rw [pow_add]
    field_simp [h2v1, h2v2]
    ring
  · intro k S1 S
    have h3dvd : 3 ∣ 3 ^ (k + 2) := dvd_pow_self 3 (by omega)
    have hnot3 : ¬ (3 ∣ (syrCarry2ZMod3 (k + 2) S1 S).val) := by
      intro hdvd
      have hcast0 : (ZMod.castHom h3dvd (ZMod 3)) (syrCarry2ZMod3 (k + 2) S1 S) = 0 := by
        have hnat : ((syrCarry2ZMod3 (k + 2) S1 S).val : ZMod (3 ^ (k + 2))) =
            syrCarry2ZMod3 (k + 2) S1 S := ZMod.natCast_zmod_val _
        rw [← hnat, map_natCast, ZMod.natCast_eq_zero_iff]
        exact hdvd
      -- Multiply by 2^S in ZMod (3^(k+2)) first to obtain 3 + 2^S1
      have hmul2 : (2 : ZMod (3 ^ (k + 2))) ^ S * syrCarry2ZMod3 (k + 2) S1 S =
          3 + (2 : ZMod (3 ^ (k + 2))) ^ S1 := by
        unfold syrCarry2ZMod3
        rw [← mul_assoc, mul_comm ((2 : ZMod (3 ^ (k + 2))) ^ S), hinv_mul_two, one_mul]
      have hmap := congrArg (ZMod.castHom h3dvd (ZMod 3)) hmul2
      rw [map_mul, hcast0, mul_zero, map_add, map_pow] at hmap
      have h3z : (ZMod.castHom h3dvd (ZMod 3)) (3 : ZMod (3 ^ (k + 2))) = (3 : ZMod 3) := by
        change (ZMod.castHom h3dvd (ZMod 3)) ((3 : ℕ) : ZMod (3 ^ (k + 2))) = ((3 : ℕ) : ZMod 3)
        exact map_natCast _ 3
      have h2z : (ZMod.castHom h3dvd (ZMod 3)) (2 : ZMod (3 ^ (k + 2))) = (2 : ZMod 3) := by
        change (ZMod.castHom h3dvd (ZMod 3)) ((2 : ℕ) : ZMod (3 ^ (k + 2))) = ((2 : ℕ) : ZMod 3)
        exact map_natCast _ 2
      rw [h3z, h2z] at hmap
      have h3eq0 : (3 : ZMod 3) = 0 := by decide
      rw [h3eq0, zero_add] at hmap
      have h2pow_ne : ((2 : ZMod 3) ^ S1) ≠ 0 := by
        have h12 : ∀ n : ℕ, (2 : ZMod 3) ^ n = 1 ∨ (2 : ZMod 3) ^ n = 2 := by
          intro n
          induction n with
          | zero => exact Or.inl rfl
          | succ n ih =>
            rcases ih with h | h
            · right; rw [pow_succ, h]; decide
            · left; rw [pow_succ, h]; decide
        rcases h12 S1 with h | h <;> rw [h] <;> decide
      exact h2pow_ne hmap.symm
    have hmod9 : ((syrCarry2ZMod3 (k + 2) S1 S).val % 9) % 3 ≠ 0 := by
      intro h0
      apply hnot3
      omega
    have hsplit : (syrCarry2ZMod3 (k + 2) S1 S).val =
        (syrCarry2ZMod3 (k + 2) S1 S).val % 9 + 9 * ((syrCarry2ZMod3 (k + 2) S1 S).val / 9) := by
      omega
    exact ⟨hnot3, hmod9, hsplit⟩

-- =================================================================================================
-- SECTION 4: Mandatory Sharp Calibrations & Epistemic Falsifications (`[NX1 + NY1]`)
-- =================================================================================================

/-- **Theorem 4A (Analytic Tail-Lift Falsification of the Coarse Max-Over-Slices Floor `[NY1]`)**:
On the 3-slice family `x(H) = (0, 1, H)` (`H ≥ 2`) with weights
`w(H) = ((1 - H^{-3})/2, (1 - H^{-3})/2, H^{-3})`:
1. `w(H)` is a valid probability distribution for every `H ≥ 2`;
2. For EVERY `a ∈ (1, 2)` and EVERY `H ≥ 2`:
   - Refined per-slice floor stays UNIFORMLY bounded below:
     `(7 / 128) * a * (a - 1) ≤ (a(a-1)/2) ∑_s w_s refinedQuad a (x_s) μ̄`,
   - Coarse max-over-slices floor decays as `H^{a - 2}`:
     `(a(a-1)/2) * H^{a - 2} * Var_w(x) ≤ (a(a-1)/2) * H^{a - 2}`;
3. **Arbitrary Collapse of the Coarse Floor**: for EVERY `a ∈ (1, 2)` and EVERY `δ > 0`,
   there exists `H ≥ 2` with `LB_coarse(a, H) < δ`, `LB_coarse(a, H) / LB_refined(a, H) < δ`,
   and `(7 / 128) * a * (a - 1) ≤ LB_refined(a, H)`. -/
theorem wall_one_coarse_max_floor_tail_lift_collapse_vs_refined_robustness :
    let wTail : ℝ → Fin 3 → ℝ := fun H s =>
      if s = 0 then (1 - 1 / H ^ 3) / 2
      else if s = 1 then (1 - 1 / H ^ 3) / 2
      else 1 / H ^ 3
    let xTail : ℝ → Fin 3 → ℝ := fun H s =>
      if s = 0 then 0 else if s = 1 then 1 else H
    (∀ H : ℝ, 2 ≤ H → IsProbDist (wTail H) ∧ (∀ s, 0 ≤ xTail H s) ∧ (∀ s, xTail H s ≤ H)) ∧
    (∀ a : ℝ, 1 < a → a < 2 → ∀ H : ℝ, 2 ≤ H →
      (7 / 128 : ℝ) * a * (a - 1) ≤
        (a * (a - 1) / 2) *
          ∑ s : Fin 3, wTail H s * refinedQuad a (xTail H s) (weightedMean (wTail H) (xTail H)) ∧
      (a * (a - 1) / 2) * H ^ (a - 2) * weightedVar (wTail H) (xTail H) ≤
        (a * (a - 1) / 2) * H ^ (a - 2)) ∧
    (∀ a : ℝ, 1 < a → a < 2 → ∀ δ : ℝ, 0 < δ →
      ∃ H : ℝ, 2 ≤ H ∧
        (a * (a - 1) / 2) * H ^ (a - 2) * weightedVar (wTail H) (xTail H) < δ ∧
        (7 / 128 : ℝ) * a * (a - 1) ≤
          (a * (a - 1) / 2) *
            ∑ s : Fin 3, wTail H s *
              refinedQuad a (xTail H s) (weightedMean (wTail H) (xTail H)) ∧
        ((a * (a - 1) / 2) * H ^ (a - 2) * weightedVar (wTail H) (xTail H)) /
          ((a * (a - 1) / 2) *
            ∑ s : Fin 3, wTail H s *
              refinedQuad a (xTail H s) (weightedMean (wTail H) (xTail H))) < δ) := by
  intro wTail xTail
  have hvalid : ∀ H : ℝ, 2 ≤ H →
      IsProbDist (wTail H) ∧ (∀ s, 0 ≤ xTail H s) ∧ (∀ s, xTail H s ≤ H) := by
    intro H hH
    have hH3_ge : (8 : ℝ) ≤ H ^ 3 := by nlinarith [sq_nonneg (H - 2)]
    have hinv_le : 1 / H ^ 3 ≤ 1 / 8 := by
      have : (0 : ℝ) < H ^ 3 := by linarith
      rw [div_le_div_iff₀ this (by norm_num : (0 : ℝ) < 8)]
      linarith
    have hinv_nn : 0 ≤ 1 / H ^ 3 := by positivity
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    refine ⟨⟨fun s => ?_, ?_⟩, fun s => ?_, fun s => ?_⟩
    · rcases fin3_cases s with rfl | rfl | rfl <;>
        simp only [wTail, ↓reduceIte, h10, h20, h21] <;> linarith
    · rw [Fin.sum_univ_three]
      simp only [wTail, ↓reduceIte, h10, h20, h21]
      ring
    · rcases fin3_cases s with rfl | rfl | rfl <;>
        simp only [xTail, ↓reduceIte, h10, h20, h21] <;> linarith
    · rcases fin3_cases s with rfl | rfl | rfl <;>
        simp only [xTail, ↓reduceIte, h10, h20, h21] <;> linarith
  have hbounds : ∀ a : ℝ, 1 < a → a < 2 → ∀ H : ℝ, 2 ≤ H →
      (7 / 128 : ℝ) * a * (a - 1) ≤
        (a * (a - 1) / 2) *
          ∑ s : Fin 3, wTail H s * refinedQuad a (xTail H s) (weightedMean (wTail H) (xTail H)) ∧
      (a * (a - 1) / 2) * H ^ (a - 2) * weightedVar (wTail H) (xTail H) ≤
        (a * (a - 1) / 2) * H ^ (a - 2) := by
    intro a ha1 ha2 H hH
    have hH_pos : 0 < H := by linarith
    have hH_ne : H ≠ 0 := hH_pos.ne'
    have hH3_ge : (8 : ℝ) ≤ H ^ 3 := by nlinarith [sq_nonneg (H - 2)]
    have hH2_ge : (4 : ℝ) ≤ H ^ 2 := by nlinarith
    have hinv3_le : 1 / H ^ 3 ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < H ^ 3) (by norm_num : (0 : ℝ) < 8)]
      linarith
    have hinv2_le : 1 / H ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < H ^ 2) (by norm_num : (0 : ℝ) < 4)]
      linarith
    have hinv1_le : 1 / H ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hH_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hm_eq : weightedMean (wTail H) (xTail H) = 1 / 2 - 1 / (2 * H ^ 3) + 1 / H ^ 2 := by
      unfold weightedMean
      rw [Fin.sum_univ_three]
      dsimp only [wTail, xTail]
      norm_num
      field_simp [hH_ne]
    have hm_ge : (1 / 2 : ℝ) ≤ weightedMean (wTail H) (xTail H) := by
      rw [hm_eq]
      have hcmp : 1 / (2 * H ^ 3) ≤ 1 / H ^ 2 := by
        rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * H ^ 3) (by positivity : (0 : ℝ) < H ^ 2)]
        nlinarith
      linarith
    have hm_le : weightedMean (wTail H) (xTail H) ≤ 1 := by
      rw [hm_eq]
      have : 0 ≤ 1 / (2 * H ^ 3) := by positivity
      linarith
    have hcoef_pos : 0 < a * (a - 1) / 2 := by nlinarith
    refine ⟨?_, ?_⟩
    · -- Refined floor lower bound from slice 0 alone
      have hterm_nn : ∀ s : Fin 3,
          0 ≤ wTail H s * refinedQuad a (xTail H s) (weightedMean (wTail H) (xTail H)) := by
        intro s
        refine mul_nonneg ((hvalid H hH).1.1 s) ?_
        unfold refinedQuad
        split_ifs
        · exact le_refl 0
        · exact mul_nonneg (Real.rpow_nonneg (le_max_of_le_right (by linarith)) _) (sq_nonneg _)
      have hsum_ge0 :
          wTail H 0 * refinedQuad a (xTail H 0) (weightedMean (wTail H) (xTail H)) ≤
            ∑ s : Fin 3, wTail H s *
              refinedQuad a (xTail H s) (weightedMean (wTail H) (xTail H)) :=
        Finset.single_le_sum (fun s _ => hterm_nn s) (Finset.mem_univ (0 : Fin 3))
      have hm_pos : 0 < weightedMean (wTail H) (xTail H) := by linarith
      have hmax0 : max (xTail H 0) (weightedMean (wTail H) (xTail H)) =
          weightedMean (wTail H) (xTail H) := by
        dsimp only [xTail]
        simp only [↓reduceIte]
        exact max_eq_right hm_pos.le
      have hq0_ge : (1 / 4 : ℝ) ≤ refinedQuad a (xTail H 0) (weightedMean (wTail H) (xTail H)) := by
        unfold refinedQuad
        simp only [hmax0, hm_pos.ne', ↓reduceIte]
        have hx0 : xTail H 0 = 0 := by dsimp only [xTail]; simp
        rw [hx0, zero_sub, neg_sq]
        have hrpow_ge1 : (1 : ℝ) ≤ (weightedMean (wTail H) (xTail H)) ^ (a - 2) := by
          have := Real.rpow_le_rpow_of_nonpos hm_pos hm_le (by linarith : a - 2 ≤ 0)
          rwa [Real.one_rpow] at this
        have hsq_ge : (1 / 4 : ℝ) ≤ (weightedMean (wTail H) (xTail H)) ^ 2 := by nlinarith
        nlinarith
      have hw0_ge : (7 / 16 : ℝ) ≤ wTail H 0 := by
        dsimp only [wTail]; simp only [↓reduceIte]; linarith
      have hprod0 : (7 / 64 : ℝ) ≤
          wTail H 0 * refinedQuad a (xTail H 0) (weightedMean (wTail H) (xTail H)) := by
        nlinarith
      have hfinal := mul_le_mul_of_nonneg_left (le_trans hprod0 hsum_ge0) hcoef_pos.le
      linarith
    · -- Coarse floor upper bound: Var ≤ ∑ w x^2 ≤ 1
      have hvar_le1 : weightedVar (wTail H) (xTail H) ≤ 1 := by
        rw [weightedVar_eq_sub_sq _ _ (hvalid H hH).1]
        have hsec : ∑ s : Fin 3, wTail H s * (xTail H s) ^ 2 =
            (1 - 1 / H ^ 3) / 2 + 1 / H := by
          rw [Fin.sum_univ_three]
          dsimp only [wTail, xTail]
          norm_num
          field_simp [hH_ne]
        rw [hsec]
        have h13 : 0 ≤ 1 / H ^ 3 := by positivity
        nlinarith [sq_nonneg (weightedMean (wTail H) (xTail H))]
      have hfac_nn : 0 ≤ (a * (a - 1) / 2) * H ^ (a - 2) :=
        mul_nonneg hcoef_pos.le (Real.rpow_nonneg hH_pos.le _)
      have := mul_le_mul_of_nonneg_left hvar_le1 hfac_nn
      simpa only [mul_one] using this
  refine ⟨hvalid, hbounds, ?_⟩
  -- Part (3): Arbitrary collapse < δ
  intro a ha1 ha2 δ hδ
  have hcoef_pos : 0 < a * (a - 1) / 2 := by nlinarith
  have href_const_pos : 0 < (7 / 128 : ℝ) * a * (a - 1) := by nlinarith
  have hexp_pos : 0 < 2 - a := by linarith
  -- Choose M0 large enough so both (a(a-1)/2) * H^(a-2) < δ AND (64/7) * H^(a-2) < δ
  let C : ℝ := max (a * (a - 1) / 2) (64 / 7)
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 64 / 7) (le_max_right _ _)
  let H : ℝ := max 2 ((C / δ) ^ (1 / (2 - a)) + 1)
  have hH2 : 2 ≤ H := le_max_left _ _
  have hH_pos : 0 < H := by linarith
  have hH_gt : (C / δ) ^ (1 / (2 - a)) < H := by
    have h1 : (C / δ) ^ (1 / (2 - a)) + 1 ≤ H := le_max_right _ _
    linarith
  have hpow_gt : C / δ < H ^ (2 - a) := by
    have hcd_nn : 0 ≤ C / δ := (div_pos hC_pos hδ).le
    have h1 : ((C / δ) ^ (1 / (2 - a))) ^ (2 - a) < H ^ (2 - a) :=
      Real.rpow_lt_rpow (Real.rpow_nonneg hcd_nn _) hH_gt hexp_pos
    rw [← Real.rpow_mul hcd_nn, one_div_mul_cancel hexp_pos.ne', Real.rpow_one] at h1
    exact h1
  have hneg_lt : H ^ (a - 2) < δ / C := by
    have hrew : a - 2 = -(2 - a) := by ring
    rw [hrew, Real.rpow_neg hH_pos.le]
    have hHpow_pos : 0 < H ^ (2 - a) := Real.rpow_pos_of_pos hH_pos _
    rw [inv_eq_one_div, div_lt_div_iff₀ hHpow_pos hC_pos]
    have h2 : C < H ^ (2 - a) * δ := (div_lt_iff₀ hδ).mp hpow_gt
    linarith
  have hCH_lt : C * H ^ (a - 2) < δ := by
    have := mul_lt_mul_of_pos_left hneg_lt hC_pos
    rwa [mul_div_cancel₀ _ hC_pos.ne'] at this
  rcases hbounds a ha1 ha2 H hH2 with ⟨href_ge, hcoarse_le⟩
  have hcoarse_lt : (a * (a - 1) / 2) * H ^ (a - 2) * weightedVar (wTail H) (xTail H) < δ := by
    have hleC : (a * (a - 1) / 2) * H ^ (a - 2) ≤ C * H ^ (a - 2) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hH_pos.le _)
    linarith
  have hratio_lt :
      ((a * (a - 1) / 2) * H ^ (a - 2) * weightedVar (wTail H) (xTail H)) /
        ((a * (a - 1) / 2) *
          ∑ s : Fin 3, wTail H s *
            refinedQuad a (xTail H s) (weightedMean (wTail H) (xTail H))) < δ := by
    have href_pos : 0 < (a * (a - 1) / 2) *
        ∑ s : Fin 3, wTail H s *
          refinedQuad a (xTail H s) (weightedMean (wTail H) (xTail H)) :=
      lt_of_lt_of_le href_const_pos href_ge
    rw [div_lt_iff₀ href_pos]
    have h64 : (64 / 7 : ℝ) * H ^ (a - 2) ≤ C * H ^ (a - 2) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hH_pos.le _)
    have h64_lt : (64 / 7 : ℝ) * H ^ (a - 2) < δ := lt_of_le_of_lt h64 hCH_lt
    have hkey : (a * (a - 1) / 2) * H ^ (a - 2) < δ * ((7 / 128 : ℝ) * a * (a - 1)) := by
      have hm := mul_lt_mul_of_pos_right h64_lt href_const_pos
      have hlhs : (64 / 7 : ℝ) * H ^ (a - 2) * ((7 / 128 : ℝ) * a * (a - 1)) =
          (a * (a - 1) / 2) * H ^ (a - 2) := by ring
      rwa [hlhs] at hm
    have hmulδ : δ * ((7 / 128 : ℝ) * a * (a - 1)) ≤
        δ * ((a * (a - 1) / 2) *
          ∑ s : Fin 3, wTail H s *
            refinedQuad a (xTail H s) (weightedMean (wTail H) (xTail H))) :=
      mul_le_mul_of_nonneg_left href_ge hδ.le
    linarith
  exact ⟨H, hH2, hcoarse_lt, href_ge, hratio_lt⟩

/-- **Theorem 4B (Exact Rational `i_2 = D̄ · η` Decoupling Calibration `[NX1]`)**:
Constructs two explicit `Fin 2` mixtures `μA, μB` on `Fin 3` (with common uniform slice weights
`(1/2, 1/2)` and common reference `pk = (1, 0, 0)`) demonstrating algebraically that:
- `D̄(B) = 1 > 3/4 = D̄(A)` (`B` de-coheres MORE!),
- `η(A) = 2/3 > 2/9 = η(B)` (`A` has higher fluctuation energy!),
- `i_2(A) = 1/2 > 2/9 = i_2(B)` (`A` achieves strictly larger `i_2` despite lower `D̄`!).
Note: whether `SHIFT`'s `D̄` eventually crosses below `TRUE`'s at large `k` remains OPEN. -/
theorem wall_one_decoherence_vs_fluctuation_energy_decoupling_witness :
    let pr : Fin 1 → ℝ := fun _ => 1
    let pk : Fin 3 → ℝ := fun y => if y = 0 then 1 else 0
    let lam : Fin 1 → Fin 2 → ℝ := fun _ _ => 1 / 2
    let μA : Fin 1 → Fin 2 → Fin 3 → ℝ := fun _ s y =>
      if s = 0 then (if y = 0 then 1 else 0) else (if y = 1 then 1 else 0)
    let μB : Fin 1 → Fin 2 → Fin 3 → ℝ := fun _ s y =>
      if s = 0 then (if y = 0 then 2 / 3 else if y = 1 then 1 / 3 else 0)
      else (if y = 0 then 0 else if y = 1 then 1 / 3 else 2 / 3)
    IsProbDist pr ∧ IsProbDist pk ∧ (∀ r, IsProbDist (lam r)) ∧
    (∀ r s, IsProbDist (μA r s)) ∧ (∀ r s, IsProbDist (μB r s)) ∧
    sMixMeanDecoh pr lam μA = 3 / 4 ∧ sMixEta pr pk lam μA = 2 / 3 ∧
      sMixNormGap pr pk lam μA = 1 / 2 ∧
    sMixMeanDecoh pr lam μB = 1 ∧ sMixEta pr pk lam μB = 2 / 9 ∧
      sMixNormGap pr pk lam μB = 2 / 9 ∧
    sMixMeanDecoh pr lam μA < sMixMeanDecoh pr lam μB ∧
    sMixEta pr pk lam μB < sMixEta pr pk lam μA ∧
    sMixNormGap pr pk lam μB < sMixNormGap pr pk lam μA := by
  intro pr pk lam μA μB
  have hpr : IsProbDist pr := ⟨fun _ => by norm_num, by simp [pr]⟩
  have hpk : IsProbDist pk := ⟨fun y => by rcases fin3_cases y with rfl | rfl | rfl <;> norm_num [pk],
    by rw [Fin.sum_univ_three]; norm_num [pk]⟩
  have hlam : ∀ r, IsProbDist (lam r) := fun r =>
    ⟨fun _ => by norm_num, by rw [Fin.sum_univ_two]; norm_num [lam]⟩
  have hμA : ∀ r s, IsProbDist (μA r s) := by
    intro r s
    refine ⟨fun y => ?_, ?_⟩
    · rcases fin2_cases s with rfl | rfl <;> rcases fin3_cases y with rfl | rfl | rfl <;>
        norm_num [μA]
    · rw [Fin.sum_univ_three]
      rcases fin2_cases s with rfl | rfl <;> norm_num [μA]
  have hμB : ∀ r s, IsProbDist (μB r s) := by
    intro r s
    refine ⟨fun y => ?_, ?_⟩
    · rcases fin2_cases s with rfl | rfl <;> rcases fin3_cases y with rfl | rfl | rfl <;>
        norm_num [μB]
    · rw [Fin.sum_univ_three]
      rcases fin2_cases s with rfl | rfl <;> norm_num [μB]
  have hcoll_pr : collProb pr = 1 := by unfold collProb; simp [pr]
  have hcoll_pk : collProb pk = 1 := by
    unfold collProb; rw [Fin.sum_univ_three]; norm_num [pk]
  have hEnA : sMixFluctEnergy pr lam μA = 2 / 3 := by
    unfold sMixFluctEnergy fluctEnergy
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_three, Fintype.card_fin]
    dsimp only [pr, lam, μA]
    norm_num
  have hI2A : sMixGap 2 pr lam μA = 1 / 2 := by
    unfold sMixGap renyiMoment sliceMixture
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_three, Real.rpow_two]
    dsimp only [pr, lam, μA]
    norm_num
  have hEnB : sMixFluctEnergy pr lam μB = 2 / 9 := by
    unfold sMixFluctEnergy fluctEnergy
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_three, Fintype.card_fin]
    dsimp only [pr, lam, μB]
    norm_num
  have hI2B : sMixGap 2 pr lam μB = 2 / 9 := by
    unfold sMixGap renyiMoment sliceMixture
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_three, Real.rpow_two]
    dsimp only [pr, lam, μB]
    norm_num
  have hDA : sMixMeanDecoh pr lam μA = 3 / 4 := by
    unfold sMixMeanDecoh; rw [hEnA, hI2A]; norm_num
  have hEtaA : sMixEta pr pk lam μA = 2 / 3 := by
    unfold sMixEta; rw [hEnA, hcoll_pr, hcoll_pk]; norm_num
  have hi2A : sMixNormGap pr pk lam μA = 1 / 2 := by
    unfold sMixNormGap; rw [hI2A, hcoll_pr, hcoll_pk]; norm_num
  have hDB : sMixMeanDecoh pr lam μB = 1 := by
    unfold sMixMeanDecoh; rw [hEnB, hI2B]; norm_num
  have hEtaB : sMixEta pr pk lam μB = 2 / 9 := by
    unfold sMixEta; rw [hEnB, hcoll_pr, hcoll_pk]; norm_num
  have hi2B : sMixNormGap pr pk lam μB = 2 / 9 := by
    unfold sMixNormGap; rw [hI2B, hcoll_pr, hcoll_pk]; norm_num
  refine ⟨hpr, hpk, hlam, hμA, hμB, hDA, hEtaA, hi2A, hDB, hEtaB, hi2B, ?_, ?_, ?_⟩ <;>
    linarith

/-- **Theorem 4C (Exact `α = 3/2` Strict Separation Witness `0 < LB_coarse < LB_refined < I_{3/2}`)**:
On `w = (1/3, 1/3, 1/3)` and `x = (0, 1/2, 1)` (mean `1/2`, max `1`):
- `LB_coarse(3/2) = 1/16`,
- `LB_refined(3/2) = (Real.sqrt 2 + 1) / 32`,
- `I_{3/2} = 1/3 - Real.sqrt 2 / 6`,
satisfying the strict chain `0 < 1/16 < (Real.sqrt 2 + 1) / 32 < 1/3 - Real.sqrt 2 / 6`. -/
theorem wall_one_alpha_three_halves_strict_floor_separation_witness :
    let w : Fin 3 → ℝ := fun _ => 1 / 3
    let x : Fin 3 → ℝ := fun s => if s = 0 then 0 else if s = 1 then 1 / 2 else 1
    let LBc : ℝ := (3 / 8 : ℝ) * (1 : ℝ) ^ (-(1 / 2 : ℝ)) * weightedVar w x
    let LBr : ℝ := (3 / 8 : ℝ) * ∑ s : Fin 3, w s * refinedQuad (3 / 2) (x s) (weightedMean w x)
    let gap : ℝ := (∑ s : Fin 3, w s * (x s) ^ (3 / 2 : ℝ)) - (weightedMean w x) ^ (3 / 2 : ℝ)
    IsProbDist w ∧
    LBc = 1 / 16 ∧
    LBr = (Real.sqrt 2 + 1) / 32 ∧
    gap = 1 / 3 - Real.sqrt 2 / 6 ∧
    0 < LBc ∧ LBc < LBr ∧ LBr < gap := by
  intro w x LBc LBr gap
  have hw : IsProbDist w :=
    ⟨fun _ => by norm_num, by rw [Fin.sum_univ_three]; norm_num [w]⟩
  have hmean : weightedMean w x = 1 / 2 := by
    unfold weightedMean; rw [Fin.sum_univ_three]; dsimp only [w, x]; norm_num
  have hvar : weightedVar w x = 1 / 6 := by
    unfold weightedVar; rw [hmean, Fin.sum_univ_three]; dsimp only [w, x]; norm_num
  have hLBc : LBc = 1 / 16 := by
    dsimp only [LBc]; rw [hvar, Real.one_rpow]; norm_num
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hhalf_m12 : ((1 / 2 : ℝ) ^ (-(1 / 2 : ℝ))) = Real.sqrt 2 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1 / 2), ← Real.sqrt_eq_rpow,
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one, one_div, inv_inv]
  have hhalf_32 : ((1 / 2 : ℝ) ^ (3 / 2 : ℝ)) = Real.sqrt 2 / 4 := by
    have hsplit : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [hsplit, Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), Real.rpow_one,
      ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
    have : (1 / 2 : ℝ) * (1 / Real.sqrt 2) = Real.sqrt 2 / 4 := by
      field_simp [hsqrt2_pos.ne']
      nlinarith [hsqrt2_sq]
    exact this
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have hLBr : LBr = (Real.sqrt 2 + 1) / 32 := by
    dsimp only [LBr]
    rw [hmean, Fin.sum_univ_three]
    dsimp only [w, x]
    unfold refinedQuad
    have hmax0 : max (0 : ℝ) (1 / 2) = 1 / 2 := by norm_num
    have hmax2 : max (1 : ℝ) (1 / 2) = 1 := by norm_num
    have hexp : (3 / 2 : ℝ) - 2 = -(1 / 2 : ℝ) := by norm_num
    simp only [↓reduceIte, h10, h20, h21, hmax0, hmax2, hexp, hhalf_m12, Real.one_rpow]
    norm_num
    ring
  have hgap : gap = 1 / 3 - Real.sqrt 2 / 6 := by
    dsimp only [gap]
    rw [hmean, Fin.sum_univ_three]
    dsimp only [w, x]
    simp only [↓reduceIte, h10, h20, h21]
    rw [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), hhalf_32, Real.one_rpow]
    ring
  have hsqrt2_gt1 : 1 < Real.sqrt 2 := by nlinarith [hsqrt2_sq, hsqrt2_pos]
  have hsqrt2_lt : 19 * Real.sqrt 2 < 29 := by nlinarith [hsqrt2_sq, hsqrt2_pos]
  refine ⟨hw, hLBc, hLBr, hgap, ?_, ?_, ?_⟩
  · rw [hLBc]; norm_num
  · rw [hLBc, hLBr]; linarith
  · rw [hLBr, hgap]; linarith

-- =================================================================================================
-- SECTION 5: Unified Wave 43 Grand Master Capstone
-- =================================================================================================

/-- **Wave 43 Grand Master Capstone (`[NX1 + NY1]` — Pure Wall-1 All-`α` Zero-Log Convexity Floor,
Exact `i_2 = D̄ · η` De-Coherence Factorization, Closed-Form `m = 2` Syracuse Carry, & Calibrations)**:
Unifies all four pillars with zero `Collatz/` dependencies and zero finite lookup tables:
1. Exact scalar all-`α > 1` Bregman–Taylor quantitative lower bound (`α ∈ (1, 2]`) & dual (`α ≥ 2`);
2. Universal multi-residue all-`α ∈ (1, 2]` refined per-slice zero-log `S`-mixture floor
   `0 ≤ LB_coarse ≤ LB_refined ≤ I_α`, exact `α = 2` zero-slack equality, `α = 3/2` square-root
   specialization, and Rényi-`α` carry+mixture subadditivity gain;
3. Exact `α = 2` `i_2 = D̄ · η` factorization, `0 ≤ D̄ ≤ 1`, carry-damping cap
   `η ≤ 1 - 1/(|Y| · Coll(p_k))`, orthonormal-mode antenna-enrichment law, and closed-form `m = 2`
   Syracuse carry `C_2 = 2^{-S}(3 + 2^{S_1})` with automatic `3ℤ`-voidness on `ZMod 9`;
4. All three sharp calibrations: arbitrary tail-lift collapse of the coarse floor vs uniform
   positivity of `[NY1]`'s refined floor, exact rational `D̄(B) > D̄(A)` with `i_2(A) > i_2(B)`
   decoupling witness, and strict `0 < LB_coarse(3/2) < LB_refined(3/2) < I_{3/2}` separation. -/
theorem wall_one_wave43_all_alpha_convexity_floor_decoherence_and_tail_robustness_master :
    -- (1) Scalar all-α Bregman–Taylor quantitative floor on (1, 2]
    (∀ a u v : ℝ, 1 < a → a ≤ 2 → 0 ≤ u → 0 ≤ v →
      (a * (a - 1) / 2) * refinedQuad a u v ≤ bregmanPow a u v) ∧
    -- (2) Multi-residue all-α ∈ (1, 2] refined zero-log S-mixture hierarchy & exact α = 2 identity
    (∀ (ρ σ Y : Type) [Fintype ρ] [Fintype σ] [Fintype Y]
        (pr : ρ → ℝ) (lam : ρ → σ → ℝ) (μ : ρ → σ → Y → ℝ),
        IsProbDist pr → (∀ r, IsProbDist (lam r)) → (∀ r s, IsProbDist (μ r s)) →
        (∀ a : ℝ, 1 < a → a ≤ 2 → ∀ M : ρ → Y → ℝ, (∀ r s y, μ r s y ≤ M r y) →
          0 ≤ sMixCoarseFloor a pr lam μ M ∧
          sMixCoarseFloor a pr lam μ M ≤ sMixRefinedFloor a pr lam μ ∧
          sMixRefinedFloor a pr lam μ ≤ sMixGap a pr lam μ) ∧
        sMixRefinedFloor 2 pr lam μ = sMixGap 2 pr lam μ) ∧
    -- (2b) Exact [NZ1a] all-α ∈ (1, 2] 4-term excess-cancellation budget 1 = f_floor + f_rest + f_C + f_net
    (∀ (ρ σ Y : Type) [Fintype ρ] [Fintype σ] [Fintype Y] [Nonempty ρ] [Nonempty Y]
        {a : ℝ} (_ : 1 < a) (_ : a ≤ 2)
        (pr : ρ → ℝ) (pk : Y → ℝ) (lam : ρ → σ → ℝ) (μ : ρ → σ → Y → ℝ),
        IsProbDist pr → IsProbDist pk → (∀ r, IsProbDist (lam r)) → (∀ r s, IsProbDist (μ r s)) →
        let P : ρ × Y → ℝ := fun ry => pr ry.1 * sliceMixture lam μ ry.1 ry.2
        let Em : ℝ := renyiDensityMoment a pr
        let Ek : ℝ := renyiDensityMoment a pk
        let Ekm : ℝ := renyiDensityMoment a P
        let normDen : ℝ := renyiMoment a pr * renyiMoment a pk
        Ekm / Ek = Em * (1 - sMixGap a pr lam μ / normDen - sMixCarryDeficit a pr pk lam μ / normDen) ∧
        (1 < Em →
          Em * (sMixRefinedFloor a pr lam μ / normDen) / (Em - 1) +
            Em * ((sMixGap a pr lam μ - sMixRefinedFloor a pr lam μ) / normDen) / (Em - 1) +
            Em * (sMixCarryDeficit a pr pk lam μ / normDen) / (Em - 1) +
            (Ekm / Ek - 1) / (Em - 1) = 1)) ∧
    -- (3) Exact α = 2 i_2 = D̄ · η factorization & closed-form m = 2 3ℤ-void Syracuse carry
    ((∀ (ρ σ Y : Type) [Fintype ρ] [Fintype σ] [Fintype Y] [Nonempty ρ] [Nonempty Y]
        (pr : ρ → ℝ) (pk : Y → ℝ) (lam : ρ → σ → ℝ) (μ : ρ → σ → Y → ℝ),
        IsProbDist pr → IsProbDist pk → (∀ r, IsProbDist (lam r)) → (∀ r s, IsProbDist (μ r s)) →
        sMixNormGap pr pk lam μ = sMixMeanDecoh pr lam μ * sMixEta pr pk lam μ ∧
        0 ≤ sMixMeanDecoh pr lam μ ∧ sMixMeanDecoh pr lam μ ≤ 1) ∧
      (∀ k v1 v2 : ℕ, ∀ x : ZMod (3 ^ (k + 2)),
        syrStepZMod3 (k + 2) v2 (syrStepZMod3 (k + 2) v1 x) =
          invTwoPow3 (k + 2) (v1 + v2) * (9 * x) + syrCarry2ZMod3 (k + 2) v1 (v1 + v2)) ∧
      (∀ k S1 S : ℕ, ¬ (3 ∣ (syrCarry2ZMod3 (k + 2) S1 S).val))) ∧
    -- (4) Sharp calibrations: tail-lift collapse of coarse floor, D̄ vs i_2 decoupling, & α = 3/2 gap
    ((∀ a : ℝ, 1 < a → a < 2 → ∀ δ : ℝ, 0 < δ →
        ∃ H : ℝ, 2 ≤ H ∧
          (let wTail : Fin 3 → ℝ := fun s =>
             if s = 0 then (1 - 1 / H ^ 3) / 2
             else if s = 1 then (1 - 1 / H ^ 3) / 2 else 1 / H ^ 3
           let xTail : Fin 3 → ℝ := fun s => if s = 0 then 0 else if s = 1 then 1 else H
           (a * (a - 1) / 2) * H ^ (a - 2) * weightedVar wTail xTail < δ ∧
           (7 / 128 : ℝ) * a * (a - 1) ≤
             (a * (a - 1) / 2) *
               ∑ s : Fin 3, wTail s * refinedQuad a (xTail s) (weightedMean wTail xTail))) ∧
      (∃ (pr : Fin 1 → ℝ) (pk : Fin 3 → ℝ) (lam : Fin 1 → Fin 2 → ℝ)
          (μA μB : Fin 1 → Fin 2 → Fin 3 → ℝ),
        IsProbDist pr ∧ IsProbDist pk ∧ (∀ r, IsProbDist (lam r)) ∧
        (∀ r s, IsProbDist (μA r s)) ∧ (∀ r s, IsProbDist (μB r s)) ∧
        sMixMeanDecoh pr lam μA < sMixMeanDecoh pr lam μB ∧
        sMixNormGap pr pk lam μB < sMixNormGap pr pk lam μA) ∧
      (0 < (1 / 16 : ℝ) ∧ (1 / 16 : ℝ) < (Real.sqrt 2 + 1) / 32 ∧
        (Real.sqrt 2 + 1) / 32 < 1 / 3 - Real.sqrt 2 / 6)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a u v ha1 ha2 hu hv
    exact (wall_one_scalar_bregman_taylor_all_alpha_sandwich.1 a u v ha1 ha2 hu hv).1
  · intro ρ σ Y _ _ _ pr lam μ hpr hlam hμ
    rcases wall_one_all_alpha_smixture_refined_zero_log_convexity_floor pr lam μ hpr hlam hμ with
      ⟨h1, h2, _, _, _⟩
    have h2' := h2 (fun _ _ => 1) (fun r s y => by
      have hle := Finset.single_le_sum (f := fun z => μ r s z)
        (fun z _ => (hμ r s).1 z) (Finset.mem_univ y)
      linarith [(hμ r s).2])
    exact ⟨h1, by rw [h2'.2.1, h2'.2.2]⟩
  · intro ρ σ Y _ _ _ _ _ a ha1 ha2 pr pk lam μ hpr hpk hlam hμ
    rcases wall_one_all_alpha_excess_cancellation_budget ha1 ha2 pr pk lam μ hpr hpk hlam hμ with
      ⟨hmult, hbud⟩
    exact ⟨hmult, fun hgt => (hbud hgt).1⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro ρ σ Y _ _ _ _ _ pr pk lam μ hpr hpk hlam hμ
      rcases wall_one_alpha_two_smixture_decoherence_factorization_and_carry_cap
        pr pk lam μ hpr hpk hlam hμ with ⟨⟨_, _, _, hfact⟩, ⟨hD0, hD1, _⟩, _, _⟩
      exact ⟨hfact, hD0, hD1⟩
    · exact wall_one_closed_form_m2_syracuse_carry_and_three_z_voidness.1
    · intro k S1 S
      exact (wall_one_closed_form_m2_syracuse_carry_and_three_z_voidness.2.2 k S1 S).1
  · refine ⟨?_, ?_, ?_⟩
    · intro a ha1 ha2 δ hδ
      rcases wall_one_coarse_max_floor_tail_lift_collapse_vs_refined_robustness.2.2
        a ha1 ha2 δ hδ with ⟨H, hH2, hc, hr, _⟩
      exact ⟨H, hH2, hc, hr⟩
    · rcases wall_one_decoherence_vs_fluctuation_energy_decoupling_witness with
        ⟨hpr, hpk, hlam, hμA, hμB, _, _, _, _, _, _, hDlt, _, hi2lt⟩
      exact ⟨_, _, _, _, _, hpr, hpk, hlam, hμA, hμB, hDlt, hi2lt⟩
    · rcases wall_one_alpha_three_halves_strict_floor_separation_witness with
        ⟨_, hLBc, hLBr, hgap, h1, h2, h3⟩
      rw [hLBc] at h1 h2
      rw [hLBr] at h2 h3
      rw [hgap] at h3
      exact ⟨h1, h2, h3⟩

end WallOneAllAlphaZeroLogConvexityFloorSMixtureDecoherenceAndTailRobustness

end
