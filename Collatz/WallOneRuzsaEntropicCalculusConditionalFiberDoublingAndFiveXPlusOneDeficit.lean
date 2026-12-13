module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Phase 25 Pillar 1 Milestone Wave 35: Complete Entropic Ruzsa Calculus on `ZMod N`,
# All-`k` Entropic Plünnecke–Ruzsa & Fourier–Rényi-2 Bridge, Exact Conditional Fiber-Doubling
# & Quotient KL Telescoping, Exact `mod 3` `(4/3) log 2 - (5/9) log 5` Ruzsa Flatness Law,
# Universal `3x + 1` vs `5x + 1` Permanent Conditional Fiber-Doubling Deficit (`> 223/1000`),
# & Exact `L = 2` (`ZMod 9`) `L^2`/`E_+` Blindness vs `Δ_dbl`/`d_R` Separation

100% pure deep Wall-1 / Pillar-3 additive-combinatorial, entropic, and conditional fiber-doubling
theory (ZERO `ℂ`, ZERO measure-theoretic imports, ZERO `Collatz/` deps, ZERO finite tables,
ZERO linter overrides, 100% de-conflicted with Batch 35):

1. **Section 1 (`[MT3]` Complete Entropic Ruzsa Calculus & All-`k` Plünnecke–Ruzsa on `ZMod N`)**:
   - Exact unified common-function entropy submodularity `H(P, Q) + H(W) ≤ H(P) + H(Q)` on
     arbitrary finite types, yielding in one clean sweep:
     - **Entropic Ruzsa Triangle Inequality**: `entRuzsa N μ ρ ≤ entRuzsa N μ ν + entRuzsa N ν ρ`;
     - **Exact Entropic Sum–Difference Equivalence**:
       `(1 / 2) * entRuzsa N μ μ ≤ entDoub N μ ≤ 2 * entRuzsa N μ μ`;
     - **Madiman Sumset Submodularity**:
       `entH N (μ * σ * ν) + entH N μ ≤ entH N (μ * σ) + entH N (μ * ν)`;
     - **All-`k` Entropic Plünnecke–Ruzsa & Monotone `k`-Fold Convolution KL Cascade (`∀ k ≥ 1`)**:
       `entH N (convPowN N k μ) - entH N μ ≤ (k - 1) * entDoub N μ` and
       `klUnif N μ ≤ (k - 1) * entDoub N μ + klUnif N (convPowN N k μ)`.
2. **Section 2 (`[MT3 / MU3A]` Exact Conditional Fiber-Doubling & Multi-Scale Quotient Calculus)**:
   - Exact quotient marginal `projLaw q m L μ`, conditional fiber entropy `condFiberEnt q m L μ`,
     conditional fiber KL deficit `condFiberKL q m L μ`, and conditional fiber doubling deficit
     `fiberDoubDeficit q m L μ := condFiberEnt q m L (μ * μ) - condFiberEnt q m L μ`.
   - Proves exact homomorphism commutation `projLaw (μ * ν) = projLaw μ * projLaw ν`, exact
     weighted fiber-entropy chain rule, **universal non-negativity `0 ≤ fiberDoubDeficit q m L μ`**
     & **convolutional fiber KL contraction `condFiberKL (μ * ν) ≤ condFiberKL μ`**, and exact
     monotone level-by-level telescoping `entDoub (q^L) μ = ∑_{j < L} fiberDoubDeficit q j (j+1)`.
3. **Section 3 (`[MT3 / MU3A]` Exact Projective `q`-Adic Syracuse Walk, `mod 3` Ruzsa Flatness Law,
   & Universal `3x + 1` vs `5x + 1` Permanent Per-Level Fiber-Doubling Deficit)**:
   - Exact folded-geometric `q`-adic Syracuse walk `syrLawQV q v_min p L` on `ZMod (q ^ L)` for
     ALL odd `q ≥ 3`, `v_min : ℕ` (`SHIFT = 0`, `TRUE = 1`, `V ≥ 2 = 2`), `p ∈ (0, 1)`, `L ≥ 0`.
   - Proves exact projective martingale consistency `projLaw q L (L + 1) (syrLawQV ... (L + 1)) = syrLawQV ... L`,
     exact **every-level** conditional fiber entropy cap `condFiberEnt q L (L + 1) < geomH p`,
     exact `mod 3` Ruzsa skewness law `entRuzsa 3 μ_1 μ_1 - entDoub 3 μ_1 = (4/3) log 2 - (5/9) log 5 = (1/9) log(4096/3125) ∈ (3/100, 31/1000)` across ALL `v_min`,
     AND the sharp **`3x + 1` vs `5x + 1` vs ALL odd `q ≥ 5` permanent capacity dichotomy**:
     `q = 3` is the UNIQUE odd `q ≥ 3` with `log q < geomH (1/2) = 2 log 2`, while for `5x + 1`
     and EVERY odd `q ≥ 5`, `condFiberKL q L (L + 1) > log (5/4) > 223/1000` at EVERY level `L`,
     forcing permanent linear divergence of `entDoub` (`≥ L * log(5/4) - D_KL(μ_L^{*2})`) and
     permanent `> 223/1000 - δ` per-level conditional fiber-doubling deficit!
4. **Section 4 (`[MT3 / MP3A]` Exact Additive Energy, `k`-Fold Fourier–Rényi-2 Bridge, & Exact
   `L = 2` (`ZMod 9`) `L^2`/`E_+`/`K` Blindness vs `Δ_dbl`/`d_R` Separation)**:
   - Proves `addEnergy N μ = ∑ (μ * μ)^2 = ∑ (μ * μ̃)^2 = N⁻¹ ∑ |μ̂|^4`, all-`k` `k`-fold
     Fourier–Rényi-2 bridge `klUnif N μ ≤ (k - 1) * entDoub N μ + log (∑ |μ̂|^{2k})`,
     exact `L = 1` `3`-model invariance across `SHIFT/TRUE/V≥2`, AND the exact `L = 2` (`ZMod 9`)
     separation theorem: `μ_2^{(TRUE)}` and `μ_2^{(SHIFT)}` share IDENTICAL `L^2 = 5/21`,
     IDENTICAL `addEnergy = 187/1323`, IDENTICAL `ruzsaK = 315/187`, and IDENTICAL
     `H(μ_2 * μ_2)` (`(μ_2^{(TRUE)} * μ_2^{(TRUE)})(z) = (μ_2^{(SHIFT)} * μ_2^{(SHIFT)})(-z)`),
     YET strictly separate in Shannon entropic doubling & Ruzsa distance by the exact closed form
     `(1 / 21) * Real.log (11 ^ 11 / (2 ^ 4 * 3 ^ 21)) > 25 / 1000`!
5. **Section 5**: Unified Milestone Wave 35 Master Capstone.
-/

@[expose] public section

namespace WallOneRuzsaEntropicCalculusConditionalFiberDoublingAndFiveXPlusOneDeficit

/-!
## Section 0: Core Probability, Entropy, Convolution, & Elementary `Real.log` Helpers
-/

/-- Finite probability distribution predicate on a finite type `α`. -/
def IsProb {α : Type*} [Fintype α] (μ : α → ℝ) : Prop :=
  (∀ x, 0 ≤ μ x) ∧ ∑ x : α, μ x = 1

/-- Discrete Shannon entropy `H(μ) = - ∑_x μ(x) log μ(x)` on any finite type `α`. -/
noncomputable def finEnt {α : Type*} [Fintype α] (μ : α → ℝ) : ℝ :=
  -∑ x : α, μ x * Real.log (μ x)

/-- Pushforward of a distribution `μ : α → ℝ` along `f : α → β`. -/
def pushLaw {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β) (μ : α → ℝ) (y : β) : ℝ :=
  ∑ x : α, if f x = y then μ x else 0

/-- Independent product distribution `(μ ⊗ ν)(x, y) = μ(x) * ν(y)`. -/
def prodLaw {α β : Type*} (μ : α → ℝ) (ν : β → ℝ) (p : α × β) : ℝ :=
  μ p.1 * ν p.2

/-- Discrete Shannon entropy on `ZMod N`. -/
noncomputable def entH (N : ℕ) [NeZero N] (μ : ZMod N → ℝ) : ℝ :=
  finEnt μ

/-- Discrete KL divergence from uniform on `ZMod N`: `D_KL(μ ∥ U_N) = log N - H(μ)`. -/
noncomputable def klUnif (N : ℕ) [NeZero N] (μ : ZMod N → ℝ) : ℝ :=
  Real.log (N : ℝ) - entH N μ

/-- Negation pushforward law `(-X)` on `ZMod N`. -/
def negLaw (N : ℕ) [NeZero N] (μ : ZMod N → ℝ) (x : ZMod N) : ℝ :=
  μ (-x)

/-- Additive convolution `(μ * ν)(z) = ∑_x μ(x) ν(z - x)` on `ZMod N`. -/
def convAddN (N : ℕ) [NeZero N] (μ ν : ZMod N → ℝ) (z : ZMod N) : ℝ :=
  ∑ x : ZMod N, μ x * ν (z - x)

/-- Difference convolution `(μ * ν̃)(z) = ∑_x μ(x) ν(x - z)` on `ZMod N` (law of `X - Y`). -/
def convSubN (N : ℕ) [NeZero N] (μ ν : ZMod N → ℝ) (z : ZMod N) : ℝ :=
  ∑ x : ZMod N, μ x * ν (x - z)

/-- Exact `k`-fold additive convolution power `μ^{(*k)}` on `ZMod N` (`k = 0` is `δ_0`). -/
def convPowN (N : ℕ) [NeZero N] : ℕ → (ZMod N → ℝ) → (ZMod N → ℝ)
  | 0, _ => fun z => if z = 0 then 1 else 0
  | 1, μ => μ
  | k + 2, μ => convAddN N μ (convPowN N (k + 1) μ)

/-- Entropic doubling gap `Δ_dbl(μ) = H(X + X') - H(X)` on `ZMod N`. -/
noncomputable def entDoub (N : ℕ) [NeZero N] (μ : ZMod N → ℝ) : ℝ :=
  entH N (convAddN N μ μ) - entH N μ

/-- Entropic Ruzsa distance `d_R(μ, ν) = H(X - Y) - (H(X) + H(Y)) / 2` on `ZMod N`. -/
noncomputable def entRuzsa (N : ℕ) [NeZero N] (μ ν : ZMod N → ℝ) : ℝ :=
  entH N (convSubN N μ ν) - (entH N μ + entH N ν) / 2

private lemma gibbs_ineq {α : Type*} [Fintype α] (p q : α → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (habs : ∀ a, q a = 0 → p a = 0)
    (hsum : ∑ a : α, p a = ∑ a : α, q a) :
    ∑ a : α, p a * Real.log (q a) ≤ ∑ a : α, p a * Real.log (p a) := by
  have hpt : ∀ a : α, p a * Real.log (q a) - p a * Real.log (p a) ≤ q a - p a := by
    intro a
    rcases eq_or_lt_of_le (hp a) with hpa0 | hpa_pos
    · rw [← hpa0]; simp [hq a]
    · have hqa_ne : q a ≠ 0 := fun h0 => ne_of_gt hpa_pos (habs a h0)
      have hqa_pos : 0 < q a := lt_of_le_of_ne (hq a) hqa_ne.symm
      have hlog := Real.log_le_sub_one_of_pos (div_pos hqa_pos hpa_pos)
      rw [Real.log_div (ne_of_gt hqa_pos) (ne_of_gt hpa_pos)] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hpa_pos)
      have hsimp : p a * (q a / p a - 1) = q a - p a := by
        field_simp [ne_of_gt hpa_pos]
      linarith
  have htot := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => hpt a)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at htot
  linarith

private lemma finEnt_nonneg {α : Type*} [Fintype α] (μ : α → ℝ) (hμ : IsProb μ) :
    0 ≤ finEnt μ := by
  unfold finEnt
  have hle : ∑ x : α, μ x * Real.log (μ x) ≤ 0 := by
    refine Finset.sum_nonpos (fun x _ => ?_)
    rcases eq_or_lt_of_le (hμ.1 x) with hx0 | hx_pos
    · rw [← hx0, zero_mul]
    · have hx_le1 : μ x ≤ 1 := by
        have h1 : μ x ≤ ∑ y : α, μ y :=
          Finset.single_le_sum (fun y _ => hμ.1 y) (Finset.mem_univ x)
        linarith [hμ.2]
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hx_pos) (Real.log_nonpos (le_of_lt hx_pos) hx_le1)
  linarith

private lemma finEnt_le_log_card {α : Type*} [Fintype α] [Nonempty α] (μ : α → ℝ) (hμ : IsProb μ) :
    finEnt μ ≤ Real.log (Fintype.card α : ℝ) := by
  have hc_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc_ne : (Fintype.card α : ℝ) ≠ 0 := ne_of_gt hc_pos
  let u : α → ℝ := fun _ => (Fintype.card α : ℝ)⁻¹
  have hu_nn : ∀ a, 0 ≤ u a := fun _ => inv_nonneg.mpr (le_of_lt hc_pos)
  have hu_sum : ∑ a : α, u a = 1 := by
    simp only [u, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hc_ne
  have habs : ∀ a, u a = 0 → μ a = 0 := fun a h0 => by
    exfalso; exact (inv_ne_zero hc_ne) h0
  have hg := gibbs_ineq μ u hμ.1 hu_nn habs (by rw [hμ.2, hu_sum])
  have hlhs : ∑ a : α, μ a * Real.log (u a) = -Real.log (Fintype.card α : ℝ) := by
    simp only [u, Real.log_inv, mul_neg, Finset.sum_neg_distrib, ← Finset.sum_mul, hμ.2, one_mul]
  rw [hlhs] at hg
  unfold finEnt; linarith

private lemma pushLaw_isProb {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (μ : α → ℝ) (hμ : IsProb μ) : IsProb (pushLaw f μ) := by
  refine ⟨fun y => Finset.sum_nonneg (fun x _ => by split_ifs; exacts [hμ.1 x, le_refl 0]), ?_⟩
  unfold pushLaw
  rw [Finset.sum_comm]
  have hinner : ∀ x : α, (∑ y : β, if f x = y then μ x else 0) = μ x := fun x => by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_congr rfl (fun x _ => hinner x), hμ.2]

private lemma prodLaw_isProb {α β : Type*} [Fintype α] [Fintype β]
    (μ : α → ℝ) (ν : β → ℝ) (hμ : IsProb μ) (hν : IsProb ν) : IsProb (prodLaw μ ν) := by
  refine ⟨fun p => mul_nonneg (hμ.1 p.1) (hν.1 p.2), ?_⟩
  unfold prodLaw
  rw [Fintype.sum_prod_type]
  have h1 : ∀ a : α, ∑ b : β, μ a * ν b = μ a := fun a => by
    rw [← Finset.mul_sum, hν.2, mul_one]
  rw [Finset.sum_congr rfl (fun a _ => h1 a), hμ.2]

private lemma sum_pushLaw_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (μ : α → ℝ) (g : β → ℝ) :
    ∑ y : β, pushLaw f μ y * g y = ∑ x : α, μ x * g (f x) := by
  unfold pushLaw
  have h1 : ∀ y : β, (∑ x : α, if f x = y then μ x else 0) * g y =
      ∑ x : α, if f x = y then μ x * g y else 0 := fun y => by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => by split_ifs <;> ring)
  rw [Finset.sum_congr rfl (fun y _ => h1 y), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma pushLaw_comp {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq β] [DecidableEq γ]
    (f : α → β) (g : β → γ) (μ : α → ℝ) (z : γ) :
    pushLaw g (pushLaw f μ) z = pushLaw (g ∘ f) μ z := by
  unfold pushLaw
  have h1 : ∀ y : β, (if g y = z then ∑ x : α, if f x = y then μ x else 0 else 0) =
      ∑ x : α, if g y = z ∧ f x = y then μ x else 0 := fun y => by
    by_cases hgy : g y = z
    · simp only [hgy, ↓reduceIte, true_and]
    · simp only [hgy, ↓reduceIte, false_and, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl (fun y _ => h1 y), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have h2 : ∀ y : β, (if g y = z ∧ f x = y then μ x else 0) =
      if f x = y then (if g (f x) = z then μ x else 0) else 0 := fun y => by
    by_cases hfx : f x = y
    · subst hfx; simp
    · simp [hfx]
  rw [Finset.sum_congr rfl (fun y _ => h2 y)]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Function.comp_apply]

private lemma finEnt_pushLaw_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (μ : α → ℝ) (hμ : IsProb μ) :
    finEnt (pushLaw f μ) ≤ finEnt μ := by
  have hpt : ∀ x : α, μ x * Real.log (μ x) ≤ μ x * Real.log (pushLaw f μ (f x)) := by
    intro x
    rcases eq_or_lt_of_le (hμ.1 x) with hx0 | hx_pos
    · rw [← hx0, zero_mul, zero_mul]
    · have hle : μ x ≤ pushLaw f μ (f x) := by
        unfold pushLaw
        have h1 : (if f x = f x then μ x else 0) ≤ ∑ a : α, if f a = f x then μ a else 0 :=
          Finset.single_le_sum (f := fun a => if f a = f x then μ a else 0)
            (fun a _ => by split_ifs; exacts [hμ.1 a, le_refl 0]) (Finset.mem_univ x)
        simpa only [↓reduceIte] using h1
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hx_pos hle) (le_of_lt hx_pos)
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hpt x)
  rw [← sum_pushLaw_mul f μ (fun y => Real.log (pushLaw f μ y))] at hsum
  unfold finEnt; linarith

private lemma finEnt_bijective_pushLaw {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Bijective f) (μ : α → ℝ) :
    finEnt (pushLaw f μ) = finEnt μ := by
  unfold finEnt
  congr 1
  rw [← Fintype.sum_bijective f hf _ _ (fun _ => rfl)]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have hval : pushLaw f μ (f a) = μ a := by
    unfold pushLaw
    have hpt : ∀ x : α, (if f x = f a then μ x else 0) = if x = a then μ x else 0 := fun x => by
      by_cases hxa : x = a
      · subst hxa; simp
      · have hne : f x ≠ f a := fun h => hxa (hf.1 h)
        simp [hxa, hne]
    rw [Finset.sum_congr rfl (fun x _ => hpt x)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hval]

private lemma finEnt_prodLaw {α β : Type*} [Fintype α] [Fintype β]
    (μ : α → ℝ) (ν : β → ℝ) (hμ : IsProb μ) (hν : IsProb ν) :
    finEnt (prodLaw μ ν) = finEnt μ + finEnt ν := by
  unfold finEnt prodLaw
  rw [Fintype.sum_prod_type]
  have hpt : ∀ a : α, ∀ b : β,
      μ a * ν b * Real.log (μ a * ν b) =
        (μ a * Real.log (μ a)) * ν b + μ a * (ν b * Real.log (ν b)) := by
    intro a b
    by_cases ha : μ a = 0
    · simp [ha]
    · by_cases hb : ν b = 0
      · simp [hb]
      · rw [Real.log_mul ha hb]; ring
  have h1 : ∀ a : α, ∑ b : β, μ a * ν b * Real.log (μ a * ν b) =
      μ a * Real.log (μ a) + μ a * ∑ b : β, ν b * Real.log (ν b) := fun a => by
    rw [Finset.sum_congr rfl (fun b _ => hpt a b), Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hν.2, mul_one]
  rw [Finset.sum_congr rfl (fun a _ => h1 a), Finset.sum_add_distrib, ← Finset.sum_mul, hμ.2, one_mul]
  ring

/-- **Master Common-Function Entropy Submodularity Lemma**:
Whenever `P` is a probability distribution on `α × β`, `f : α → γ`, `g : β → γ`, and
`f a = g b` on the support of `P` (`0 < P (a, b) → f a = g b`), the marginals
`P_1 = pushLaw Prod.fst P`, `P_2 = pushLaw Prod.snd P`, and common variable `W = pushLaw f P_1`
satisfy **`finEnt P + finEnt W ≤ finEnt P_1 + finEnt P_2`**. -/
private lemma finEnt_submod_common_fn {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (P : α × β → ℝ) (hP : IsProb P) (f : α → γ) (g : β → γ)
    (hfg : ∀ a b, 0 < P (a, b) → f a = g b) :
    finEnt P + finEnt (pushLaw (fun p : α × β => f p.1) P) ≤
      finEnt (pushLaw Prod.fst P) + finEnt (pushLaw Prod.snd P) := by
  let P1 : α → ℝ := pushLaw Prod.fst P
  let P2 : β → ℝ := pushLaw Prod.snd P
  let W : γ → ℝ := pushLaw (fun p : α × β => f p.1) P
  have hP1_eq : ∀ a : α, P1 a = ∑ b : β, P (a, b) := fun a => by
    dsimp only [P1]; unfold pushLaw; rw [Fintype.sum_prod_type]
    have h1 : ∀ a' : α, (∑ b : β, if a' = a then P (a', b) else 0) =
        if a' = a then ∑ b : β, P (a', b) else 0 := fun a' => by
      by_cases h : a' = a <;> simp [h]
    rw [Finset.sum_congr rfl (fun a' _ => h1 a')]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hP2_eq : ∀ b : β, P2 b = ∑ a : α, P (a, b) := fun b => by
    dsimp only [P2]; unfold pushLaw; rw [Fintype.sum_prod_type, Finset.sum_comm]
    have h1 : ∀ b' : β, (∑ a : α, if b' = b then P (a, b') else 0) =
        if b' = b then ∑ a : α, P (a, b') else 0 := fun b' => by
      by_cases h : b' = b <;> simp [h]
    rw [Finset.sum_congr rfl (fun b' _ => h1 b')]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hW_f : ∀ c : γ, W c = ∑ a : α, if f a = c then P1 a else 0 := fun c => by
    dsimp only [W]; unfold pushLaw; rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases h : f a = c
    · simp only [h, ↓reduceIte, hP1_eq a]
    · simp only [h, ↓reduceIte, Finset.sum_const_zero]
  have hW_g : ∀ c : γ, W c = ∑ b : β, if g b = c then P2 b else 0 := fun c => by
    have hsame : ∀ a b, (if f a = c then P (a, b) else 0) = (if g b = c then P (a, b) else 0) := fun a b => by
      rcases eq_or_lt_of_le (hP.1 (a, b)) with h0 | hpos
      · simp [← h0]
      · rw [hfg a b hpos]
    dsimp only [W]; unfold pushLaw; rw [Fintype.sum_prod_type]
    rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => hsame a b)), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    by_cases h : g b = c
    · simp only [h, ↓reduceIte, hP2_eq b]
    · simp only [h, ↓reduceIte, Finset.sum_const_zero]
  have hP1_nn : ∀ a, 0 ≤ P1 a := (pushLaw_isProb Prod.fst P hP).1
  have hP2_nn : ∀ b, 0 ≤ P2 b := (pushLaw_isProb Prod.snd P hP).1
  have hW_prob : IsProb W := pushLaw_isProb (fun p : α × β => f p.1) P hP
  let Q : α × β → ℝ := fun p => if f p.1 = g p.2 ∧ W (f p.1) ≠ 0 then P1 p.1 * P2 p.2 / W (f p.1) else 0
  have hQ_nn : ∀ p, 0 ≤ Q p := fun p => by
    dsimp only [Q]; split_ifs
    · exact div_nonneg (mul_nonneg (hP1_nn p.1) (hP2_nn p.2)) (hW_prob.1 (f p.1))
    · exact le_refl 0
  have hQ_sum : ∑ p : α × β, Q p = 1 := by
    have hgroup : ∀ p : α × β, Q p = ∑ c : γ, if f p.1 = c ∧ g p.2 = c ∧ W c ≠ 0 then P1 p.1 * P2 p.2 / W c else 0 := fun p => by
      dsimp only [Q]
      have h1 : ∀ c : γ, (if f p.1 = c ∧ g p.2 = c ∧ W c ≠ 0 then P1 p.1 * P2 p.2 / W c else 0) =
          if f p.1 = c then (if g p.2 = f p.1 ∧ W (f p.1) ≠ 0 then P1 p.1 * P2 p.2 / W (f p.1) else 0) else 0 := fun c => by
        by_cases hc : f p.1 = c
        · subst hc; simp
        · simp [hc]
      rw [Finset.sum_congr rfl (fun c _ => h1 c)]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      by_cases hfg' : f p.1 = g p.2
      · simp [hfg']
      · have hgf' : g p.2 ≠ f p.1 := fun h => hfg' h.symm
        simp [hfg', hgf']
    rw [Finset.sum_congr rfl (fun p _ => hgroup p), Finset.sum_comm]
    have hfiber : ∀ c : γ,
        (∑ p : α × β, if f p.1 = c ∧ g p.2 = c ∧ W c ≠ 0 then P1 p.1 * P2 p.2 / W c else 0) = W c := fun c => by
      by_cases hWc : W c = 0
      · simp [hWc]
      · rw [Fintype.sum_prod_type]
        have h2 : ∀ a : α, (∑ b : β, if f a = c ∧ g b = c ∧ W c ≠ 0 then P1 a * P2 b / W c else 0) =
            (if f a = c then P1 a else 0) * ((∑ b : β, if g b = c then P2 b else 0) / W c) := fun a => by
          by_cases hfa : f a = c
          · simp only [hfa, hWc, ne_eq, not_false_eq_true, true_and, and_true, ↓reduceIte]
            rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
            refine Finset.sum_congr rfl (fun b _ => by by_cases hgb : g b = c <;> simp [hgb])
          · simp [hfa]
        rw [Finset.sum_congr rfl (fun a _ => h2 a), ← Finset.sum_mul, ← hW_f c, ← hW_g c]
        field_simp [hWc]
    rw [Finset.sum_congr rfl (fun c _ => hfiber c), hW_prob.2]
  have habs : ∀ p : α × β, Q p = 0 → P p = 0 := fun ⟨a, b⟩ hQ0 => by
    by_contra hne
    have hpos : 0 < P (a, b) := lt_of_le_of_ne (hP.1 (a, b)) (Ne.symm hne)
    have hfg_ab : f a = g b := hfg a b hpos
    have hP1_pos : 0 < P1 a := by
      rw [hP1_eq a]
      exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun b' _ => hP.1 (a, b')) (Finset.mem_univ b))
    have hP2_pos : 0 < P2 b := by
      rw [hP2_eq b]
      exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun a' _ => hP.1 (a', b)) (Finset.mem_univ a))
    have hW_pos : 0 < W (f a) := by
      rw [hW_f (f a)]
      have h1 : (if f a = f a then P1 a else 0) ≤ ∑ a' : α, if f a' = f a then P1 a' else 0 :=
        Finset.single_le_sum (f := fun a' => if f a' = f a then P1 a' else 0)
          (fun a' _ => by split_ifs; exacts [hP1_nn a', le_refl 0]) (Finset.mem_univ a)
      simp only [↓reduceIte] at h1
      exact lt_of_lt_of_le hP1_pos h1
    have hQ_pos : 0 < Q (a, b) := by
      have hcond_eq : (f a = g b ∧ W (f a) ≠ 0) ↔ True := iff_true_intro ⟨hfg_ab, ne_of_gt hW_pos⟩
      dsimp only [Q]
      simp only [hcond_eq, ↓reduceIte]
      exact div_pos (mul_pos hP1_pos hP2_pos) hW_pos
    linarith
  have hg := gibbs_ineq P Q hP.1 hQ_nn habs (by rw [hP.2, hQ_sum])
  have hlogQ : ∀ p : α × β, P p * Real.log (Q p) =
      P p * Real.log (P1 p.1) + P p * Real.log (P2 p.2) - P p * Real.log (W (f p.1)) := by
    rintro ⟨a, b⟩
    rcases eq_or_lt_of_le (hP.1 (a, b)) with h0 | hpos
    · simp [← h0]
    · have hfg_ab : f a = g b := hfg a b hpos
      have hP1_pos : 0 < P1 a := by
        rw [hP1_eq a]
        exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun b' _ => hP.1 (a, b')) (Finset.mem_univ b))
      have hP2_pos : 0 < P2 b := by
        rw [hP2_eq b]
        exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun a' _ => hP.1 (a', b)) (Finset.mem_univ a))
      have hW_pos : 0 < W (f a) := by
        rw [hW_f (f a)]
        have h1 : (if f a = f a then P1 a else 0) ≤ ∑ a' : α, if f a' = f a then P1 a' else 0 :=
          Finset.single_le_sum (f := fun a' => if f a' = f a then P1 a' else 0)
            (fun a' _ => by split_ifs; exacts [hP1_nn a', le_refl 0]) (Finset.mem_univ a)
        simp only [↓reduceIte] at h1
        exact lt_of_lt_of_le hP1_pos h1
      have hQ_val : Q (a, b) = P1 a * P2 b / W (f a) := by
        have hcond_eq : (f a = g b ∧ W (f a) ≠ 0) ↔ True := iff_true_intro ⟨hfg_ab, ne_of_gt hW_pos⟩
        dsimp only [Q]
        simp only [hcond_eq, ↓reduceIte]
      rw [hQ_val, Real.log_div (ne_of_gt (mul_pos hP1_pos hP2_pos)) (ne_of_gt hW_pos),
        Real.log_mul (ne_of_gt hP1_pos) (ne_of_gt hP2_pos)]
      ring
  rw [Finset.sum_congr rfl (fun p _ => hlogQ p), Finset.sum_sub_distrib, Finset.sum_add_distrib] at hg
  have hs1 : ∑ p : α × β, P p * Real.log (P1 p.1) = ∑ a : α, P1 a * Real.log (P1 a) := by
    rw [← sum_pushLaw_mul Prod.fst P (fun a => Real.log (P1 a))]
  have hs2 : ∑ p : α × β, P p * Real.log (P2 p.2) = ∑ b : β, P2 b * Real.log (P2 b) := by
    rw [← sum_pushLaw_mul Prod.snd P (fun b => Real.log (P2 b))]
  have hsW : ∑ p : α × β, P p * Real.log (W (f p.1)) = ∑ c : γ, W c * Real.log (W c) := by
    rw [← sum_pushLaw_mul (fun p : α × β => f p.1) P (fun c => Real.log (W c))]
  rw [hs1, hs2, hsW] at hg
  change -∑ p : α × β, P p * Real.log (P p) + (-∑ c : γ, W c * Real.log (W c)) ≤
    (-∑ a : α, P1 a * Real.log (P1 a)) + (-∑ b : β, P2 b * Real.log (P2 b))
  linarith

private lemma finEnt_subadd_prod {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (P : α × β → ℝ) (hP : IsProb P) :
    finEnt P ≤ finEnt (pushLaw Prod.fst P) + finEnt (pushLaw Prod.snd P) := by
  have h := finEnt_submod_common_fn P hP (fun _ => (0 : Fin 1)) (fun _ => (0 : Fin 1)) (fun _ _ _ => rfl)
  have hW : finEnt (pushLaw (fun _ : α × β => (0 : Fin 1)) P) = 0 := by
    unfold finEnt
    have h0 : pushLaw (fun _ : α × β => (0 : Fin 1)) P 0 = 1 := by
      unfold pushLaw; simp only [↓reduceIte, hP.2]
    rw [Fin.sum_univ_one, h0, Real.log_one, mul_zero, neg_zero]
  linarith

/-!
## Section 1: `[MT3]` Complete Entropic Ruzsa Calculus & All-`k` Entropic Plünnecke–Ruzsa on `ZMod N`
-/

private lemma negLaw_isProb (N : ℕ) [NeZero N] (μ : ZMod N → ℝ) (hμ : IsProb μ) :
    IsProb (negLaw N μ) := by
  refine ⟨fun x => hμ.1 (-x), ?_⟩
  unfold negLaw
  exact Fintype.sum_bijective (fun x : ZMod N => -x)
    ⟨fun a b h => neg_injective h, fun y => ⟨-y, neg_neg y⟩⟩ _ _ (fun _ => rfl) |>.trans hμ.2

private lemma entH_negLaw (N : ℕ) [NeZero N] (μ : ZMod N → ℝ) :
    entH N (negLaw N μ) = entH N μ := by
  unfold entH finEnt negLaw
  congr 1
  exact Fintype.sum_bijective (fun x : ZMod N => -x)
    ⟨fun a b h => neg_injective h, fun y => ⟨-y, neg_neg y⟩⟩ _ _ (fun _ => rfl)

private lemma convAddN_eq_pushLaw (N : ℕ) [NeZero N] (μ ν : ZMod N → ℝ) :
    convAddN N μ ν = pushLaw (fun p : ZMod N × ZMod N => p.1 + p.2) (prodLaw μ ν) := by
  funext z; unfold convAddN pushLaw prodLaw
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have hpt : ∀ y : ZMod N, (if x + y = z then μ x * ν y else 0) = if y = z - x then μ x * ν y else 0 := fun y => by
    have hiff : x + y = z ↔ y = z - x := ⟨fun h => eq_sub_of_add_eq' h, fun h => by rw [h, add_sub_cancel]⟩
    by_cases h : y = z - x
    · simp [h]
    · have h' : x + y ≠ z := fun hx => h (hiff.mp hx)
      simp [h, h']
  rw [Finset.sum_congr rfl (fun y _ => hpt y)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma convSubN_eq_pushLaw (N : ℕ) [NeZero N] (μ ν : ZMod N → ℝ) :
    convSubN N μ ν = pushLaw (fun p : ZMod N × ZMod N => p.1 - p.2) (prodLaw μ ν) := by
  funext z; unfold convSubN pushLaw prodLaw
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have hpt : ∀ y : ZMod N, (if x - y = z then μ x * ν y else 0) = if y = x - z then μ x * ν y else 0 := fun y => by
    have hiff : x - y = z ↔ y = x - z := ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩
    by_cases h : y = x - z
    · simp [h]
    · have h' : x - y ≠ z := fun hx => h (hiff.mp hx)
      simp [h, h']
  rw [Finset.sum_congr rfl (fun y _ => hpt y)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma convSubN_eq_convAddN_neg (N : ℕ) [NeZero N] (μ ν : ZMod N → ℝ) :
    convSubN N μ ν = convAddN N μ (negLaw N ν) := by
  funext z; unfold convSubN convAddN negLaw
  refine Finset.sum_congr rfl (fun x _ => by rw [neg_sub])

private lemma convAddN_eq_convSubN_neg (N : ℕ) [NeZero N] (μ ν : ZMod N → ℝ) :
    convAddN N μ ν = convSubN N μ (negLaw N ν) := by
  funext z; unfold convAddN convSubN negLaw
  refine Finset.sum_congr rfl (fun x _ => by rw [neg_sub])

private lemma convAddN_comm (N : ℕ) [NeZero N] (μ ν : ZMod N → ℝ) :
    convAddN N μ ν = convAddN N ν μ := by
  funext z; unfold convAddN
  rw [← Fintype.sum_bijective (fun x : ZMod N => z - x)
    ⟨fun a b h => by linear_combination -h, fun y => ⟨z - y, sub_sub_cancel z y⟩⟩ _ _ (fun _ => rfl)]
  refine Finset.sum_congr rfl (fun x _ => by rw [sub_sub_cancel]; ring)

private lemma convSubN_symm (N : ℕ) [NeZero N] (μ ν : ZMod N → ℝ) :
    convSubN N ν μ = negLaw N (convSubN N μ ν) := by
  funext z; unfold convSubN negLaw
  rw [← Fintype.sum_bijective (fun x : ZMod N => x + z)
    ⟨fun a b h => by linear_combination h, fun y => ⟨y - z, sub_add_cancel y z⟩⟩ _ _ (fun _ => rfl)]
  refine Finset.sum_congr rfl (fun x _ => by rw [add_sub_cancel_right, sub_neg_eq_add]; ring)

private lemma convAddN_assoc (N : ℕ) [NeZero N] (μ σ ν : ZMod N → ℝ) :
    convAddN N (convAddN N μ σ) ν = convAddN N μ (convAddN N σ ν) := by
  funext z; unfold convAddN
  have h1 : ∀ w : ZMod N, (∑ x : ZMod N, μ x * σ (w - x)) * ν (z - w) =
      ∑ x : ZMod N, μ x * (σ (w - x) * ν (z - w)) := fun w => by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun x _ => by ring)
  rw [Finset.sum_congr rfl (fun w _ => h1 w), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [← Finset.mul_sum]
  congr 1
  rw [← Fintype.sum_bijective (fun y : ZMod N => y + x)
    ⟨fun a b h => by linear_combination h, fun w => ⟨w - x, sub_add_cancel w x⟩⟩ _ _ (fun _ => rfl)]
  refine Finset.sum_congr rfl (fun y _ => by rw [add_sub_cancel_right, sub_add_eq_sub_sub_swap])

private lemma convAddN_isProb (N : ℕ) [NeZero N] (μ ν : ZMod N → ℝ) (hμ : IsProb μ) (hν : IsProb ν) :
    IsProb (convAddN N μ ν) := by
  rw [convAddN_eq_pushLaw]
  exact pushLaw_isProb _ _ (prodLaw_isProb μ ν hμ hν)

private lemma convSubN_isProb (N : ℕ) [NeZero N] (μ ν : ZMod N → ℝ) (hμ : IsProb μ) (hν : IsProb ν) :
    IsProb (convSubN N μ ν) := by
  rw [convSubN_eq_pushLaw]
  exact pushLaw_isProb _ _ (prodLaw_isProb μ ν hμ hν)

private lemma convPowN_isProb (N : ℕ) [NeZero N] (k : ℕ) (μ : ZMod N → ℝ) (hμ : IsProb μ) :
    IsProb (convPowN N k μ) := by
  induction k with
  | zero =>
    refine ⟨fun z => by unfold convPowN; split_ifs <;> norm_num, ?_⟩
    unfold convPowN; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  | succ m ih =>
    cases m with
    | zero => exact hμ
    | succ j => exact convAddN_isProb N μ (convPowN N (j + 1) μ) hμ ih

private lemma finEnt_injective_pushLaw {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (μ : α → ℝ) :
    finEnt (pushLaw f μ) = finEnt μ := by
  unfold finEnt
  congr 1
  have hzero : ∀ y : β, y ∉ Finset.univ.image f → pushLaw f μ y * Real.log (pushLaw f μ y) = 0 := by
    intro y hy
    have hval : pushLaw f μ y = 0 := by
      unfold pushLaw
      refine Finset.sum_eq_zero (fun x _ => ?_)
      have hne : f x ≠ y := fun h => hy (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, h⟩)
      simp [hne]
    rw [hval, zero_mul]
  have hsub : ∑ y : β, pushLaw f μ y * Real.log (pushLaw f μ y) =
      ∑ y ∈ Finset.univ.image f, pushLaw f μ y * Real.log (pushLaw f μ y) := by
    symm; exact Finset.sum_subset (Finset.subset_univ _) (fun y _ hy => hzero y hy)
  rw [hsub, Finset.sum_image (fun a _ b _ h => hf h)]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have hval : pushLaw f μ (f a) = μ a := by
    unfold pushLaw
    have hpt : ∀ x : α, (if f x = f a then μ x else 0) = if x = a then μ x else 0 := fun x => by
      by_cases hxa : x = a
      · subst hxa; simp
      · have hne : f x ≠ f a := fun h => hxa (hf h)
        simp [hxa, hne]
    rw [Finset.sum_congr rfl (fun x _ => hpt x)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hval]

private lemma pushLaw_prod_fst {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (μ : α → ℝ) (ν : β → ℝ) (hν : IsProb ν) :
    pushLaw Prod.fst (prodLaw μ ν) = μ := by
  funext a; unfold pushLaw prodLaw; rw [Fintype.sum_prod_type]
  have h1 : ∀ a' : α, (∑ b : β, if a' = a then μ a' * ν b else 0) = if a' = a then μ a' else 0 := fun a' => by
    by_cases h : a' = a
    · simp only [h, ↓reduceIte, ← Finset.mul_sum, hν.2, mul_one]
    · simp [h]
  rw [Finset.sum_congr rfl (fun a' _ => h1 a')]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma pushLaw_prod_snd {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (μ : α → ℝ) (ν : β → ℝ) (hμ : IsProb μ) :
    pushLaw Prod.snd (prodLaw μ ν) = ν := by
  funext b; unfold pushLaw prodLaw; rw [Fintype.sum_prod_type, Finset.sum_comm]
  have h1 : ∀ b' : β, (∑ a : α, if b' = b then μ a * ν b' else 0) = if b' = b then ν b' else 0 := fun b' => by
    by_cases h : b' = b
    · simp only [h, ↓reduceIte, ← Finset.sum_mul, hμ.2, one_mul]
    · simp [h]
  rw [Finset.sum_congr rfl (fun b' _ => h1 b')]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma entH_le_convAddN_left (N : ℕ) [NeZero N] (μ ν : ZMod N → ℝ)
    (hμ : IsProb μ) (hν : IsProb ν) :
    entH N μ ≤ entH N (convAddN N μ ν) := by
  let e : ZMod N × ZMod N → ZMod N × ZMod N := fun p => (p.1 + p.2, p.2)
  have he_inj : Function.Injective e := by
    rintro ⟨x1, y1⟩ ⟨x2, y2⟩ h
    simp only [e, Prod.mk.injEq] at h
    exact Prod.ext (by linear_combination h.1 - h.2) h.2
  let P := pushLaw e (prodLaw μ ν)
  have hP : IsProb P := pushLaw_isProb e _ (prodLaw_isProb μ ν hμ hν)
  have hsub := finEnt_subadd_prod P hP
  have hEntP : finEnt P = entH N μ + entH N ν := by
    dsimp only [P]; rw [finEnt_injective_pushLaw e he_inj, finEnt_prodLaw μ ν hμ hν]; rfl
  have hP1 : pushLaw Prod.fst P = convAddN N μ ν := by
    funext z; dsimp only [P]; rw [pushLaw_comp, convAddN_eq_pushLaw]; rfl
  have hP2 : pushLaw Prod.snd P = ν := by
    funext y; dsimp only [P]; rw [pushLaw_comp]
    exact congrFun (pushLaw_prod_snd μ ν hμ) y
  rw [hEntP, hP1, hP2] at hsub
  unfold entH at hsub ⊢; linarith

private lemma entH_le_convAddN_right (N : ℕ) [NeZero N] (μ ν : ZMod N → ℝ)
    (hμ : IsProb μ) (hν : IsProb ν) :
    entH N ν ≤ entH N (convAddN N μ ν) := by
  rw [convAddN_comm]; exact entH_le_convAddN_left N ν μ hν hμ

private lemma entH_le_convSubN_left (N : ℕ) [NeZero N] (μ ν : ZMod N → ℝ)
    (hμ : IsProb μ) (hν : IsProb ν) :
    entH N μ ≤ entH N (convSubN N μ ν) := by
  rw [convSubN_eq_convAddN_neg]
  exact entH_le_convAddN_left N μ (negLaw N ν) hμ (negLaw_isProb N ν hν)

private lemma entH_le_convSubN_right (N : ℕ) [NeZero N] (μ ν : ZMod N → ℝ)
    (hμ : IsProb μ) (hν : IsProb ν) :
    entH N ν ≤ entH N (convSubN N μ ν) := by
  rw [convSubN_eq_convAddN_neg, ← entH_negLaw N ν]
  exact entH_le_convAddN_right N μ (negLaw N ν) hμ (negLaw_isProb N ν hν)

/-- Exact Entropic Ruzsa Triangle Inequality on `ZMod N`: `H(Y) + H(X - Z) ≤ H(X - Y) + H(Y - Z)`. -/
private lemma entH_ruzsa_triangle (N : ℕ) [NeZero N] (μ ν ρ : ZMod N → ℝ)
    (hμ : IsProb μ) (hν : IsProb ν) (hρ : IsProb ρ) :
    entH N ν + entH N (convSubN N μ ρ) ≤ entH N (convSubN N μ ν) + entH N (convSubN N ν ρ) := by
  let T : (ZMod N × ZMod N) × ZMod N → (ZMod N × ZMod N) × (ZMod N × ZMod N) :=
    fun t => ((t.1.1 - t.1.2, t.1.2 - t.2), (t.1.1, t.2))
  have hT_inj : Function.Injective T := by
    rintro ⟨⟨x1, y1⟩, z1⟩ ⟨⟨x2, y2⟩, z2⟩ h
    simp only [T, Prod.mk.injEq] at h
    rcases h with ⟨⟨h1, _⟩, ⟨hx, hz⟩⟩
    exact Prod.ext (Prod.ext hx (by linear_combination hx - h1)) hz
  let Q0 := prodLaw (prodLaw μ ν) ρ
  have hQ0 : IsProb Q0 := prodLaw_isProb _ _ (prodLaw_isProb μ ν hμ hν) hρ
  let P := pushLaw T Q0
  have hP : IsProb P := pushLaw_isProb T Q0 hQ0
  have hfg : ∀ a b : ZMod N × ZMod N, 0 < P (a, b) → a.1 + a.2 = b.1 - b.2 := by
    intro a b hpos
    by_contra hne
    have h0 : P (a, b) = 0 := by
      dsimp only [P]; unfold pushLaw
      refine Finset.sum_eq_zero (fun t _ => ?_)
      have htne : T t ≠ (a, b) := by
        intro heq
        have h1 := congrArg (fun p : (ZMod N × ZMod N) × (ZMod N × ZMod N) => p.1.1 + p.1.2) heq
        have h2 := congrArg (fun p : (ZMod N × ZMod N) × (ZMod N × ZMod N) => p.2.1 - p.2.2) heq
        dsimp only [T] at h1 h2
        exact hne (by linear_combination -h1 + h2)
      simp [htne]
    linarith
  have hsub := finEnt_submod_common_fn P hP (fun a => a.1 + a.2) (fun b => b.1 - b.2) hfg
  have hEntP : finEnt P = entH N μ + entH N ν + entH N ρ := by
    dsimp only [P, Q0]
    rw [finEnt_injective_pushLaw T hT_inj, finEnt_prodLaw _ _ (prodLaw_isProb μ ν hμ hν) hρ,
      finEnt_prodLaw μ ν hμ hν]
    rfl
  -- Marginals of P:
  have hW : pushLaw (fun p : (ZMod N × ZMod N) × (ZMod N × ZMod N) => p.1.1 + p.1.2) P = convSubN N μ ρ := by
    funext w; dsimp only [P]; rw [pushLaw_comp]
    have hcomp : (fun t : (ZMod N × ZMod N) × ZMod N => (T t).1.1 + (T t).1.2) =
        (fun p : ZMod N × ZMod N => p.1 - p.2) ∘ (fun t : (ZMod N × ZMod N) × ZMod N => (t.1.1, t.2)) := by
      funext ⟨⟨x, y⟩, z⟩; simp only [Function.comp_apply, T]; ring
    change pushLaw (fun t => (T t).1.1 + (T t).1.2) Q0 w = convSubN N μ ρ w
    rw [hcomp, ← pushLaw_comp, convSubN_eq_pushLaw]
    congr 1; funext ⟨x, z⟩
    dsimp only [Q0]; unfold pushLaw prodLaw
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hinner : ∀ x' : ZMod N,
        (∑ y' : ZMod N, ∑ z' : ZMod N, if (x', z') = (x, z) then μ x' * ν y' * ρ z' else 0) =
        if x' = x then μ x' * ρ z else 0 := fun x' => by
      by_cases hx : x' = x
      · subst hx
        have h2 : ∀ y' : ZMod N,
            (∑ z' : ZMod N, if (x', z') = (x', z) then μ x' * ν y' * ρ z' else 0) =
            μ x' * ν y' * ρ z := fun y' => by
          have h3 : ∀ z' : ZMod N, (if (x', z') = (x', z) then μ x' * ν y' * ρ z' else 0) =
              if z' = z then μ x' * ν y' * ρ z' else 0 := fun z' => by simp
          rw [Finset.sum_congr rfl (fun z' _ => h3 z')]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [Finset.sum_congr rfl (fun y' _ => h2 y')]
        have hfac : ∑ y' : ZMod N, μ x' * ν y' * ρ z = (μ x' * ρ z) * ∑ y' : ZMod N, ν y' := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y' _ => by ring)
        rw [hfac, hν.2, mul_one]; simp
      · simp [hx]
    have hsw : ∀ a : ZMod N × ZMod N, (∑ z' : ZMod N, if (a.1, z') = (x, z) then μ a.1 * ν a.2 * ρ z' else 0) =
        ∑ z' : ZMod N, if (a.1, z') = (x, z) then μ a.1 * ν a.2 * ρ z' else 0 := fun _ => rfl
    rw [Finset.sum_congr rfl (fun x' _ => hinner x')]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hP2 : pushLaw Prod.snd P = prodLaw μ ρ := by
    funext ⟨x, z⟩; dsimp only [P]; rw [pushLaw_comp]
    dsimp only [Q0]; unfold pushLaw prodLaw
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hinner : ∀ x' : ZMod N,
        (∑ y' : ZMod N, ∑ z' : ZMod N, if (T ((x', y'), z')).2 = (x, z) then μ x' * ν y' * ρ z' else 0) =
        if x' = x then μ x' * ρ z else 0 := fun x' => by
      dsimp only [T]
      by_cases hx : x' = x
      · subst hx
        have h2 : ∀ y' : ZMod N,
            (∑ z' : ZMod N, if (x', z') = (x', z) then μ x' * ν y' * ρ z' else 0) =
            μ x' * ν y' * ρ z := fun y' => by
          have h3 : ∀ z' : ZMod N, (if (x', z') = (x', z) then μ x' * ν y' * ρ z' else 0) =
              if z' = z then μ x' * ν y' * ρ z' else 0 := fun z' => by simp
          rw [Finset.sum_congr rfl (fun z' _ => h3 z')]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [Finset.sum_congr rfl (fun y' _ => h2 y')]
        have hfac : ∑ y' : ZMod N, μ x' * ν y' * ρ z = (μ x' * ρ z) * ∑ y' : ZMod N, ν y' := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y' _ => by ring)
        rw [hfac, hν.2, mul_one]; simp
      · simp [hx]
    dsimp only [Function.comp_apply]
    rw [Finset.sum_congr rfl (fun x' _ => hinner x')]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hP1_sub : finEnt (pushLaw Prod.fst P) ≤ entH N (convSubN N μ ν) + entH N (convSubN N ν ρ) := by
    have hP1_prob : IsProb (pushLaw Prod.fst P) := pushLaw_isProb Prod.fst P hP
    have h1 := finEnt_subadd_prod (pushLaw Prod.fst P) hP1_prob
    have hf1 : pushLaw Prod.fst (pushLaw Prod.fst P) = convSubN N μ ν := by
      funext u; dsimp only [P]; rw [pushLaw_comp, pushLaw_comp, convSubN_eq_pushLaw]
      dsimp only [Q0]; unfold pushLaw prodLaw
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
      dsimp only [Function.comp_apply, T]
      by_cases h : x - y = u
      · simp only [h, ↓reduceIte, ← Finset.mul_sum, hρ.2, mul_one]
      · simp [h]
    have hf2 : pushLaw Prod.snd (pushLaw Prod.fst P) = convSubN N ν ρ := by
      funext v; dsimp only [P]; rw [pushLaw_comp, pushLaw_comp, convSubN_eq_pushLaw]
      dsimp only [Q0]; unfold pushLaw prodLaw
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
      dsimp only [Function.comp_apply, T]
      have hsw : ∀ y : ZMod N,
          (∑ x : ZMod N, ∑ z : ZMod N, if y - z = v then μ x * ν y * ρ z else 0) =
          ∑ z : ZMod N, if y - z = v then ν y * ρ z else 0 := fun y => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun z _ => ?_)
        by_cases h : y - z = v
        · simp only [h, ↓reduceIte]
          have hfac : ∑ x : ZMod N, μ x * ν y * ρ z = (∑ x : ZMod N, μ x) * (ν y * ρ z) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun x _ => by ring)
          rw [hfac, hμ.2, one_mul]
        · simp [h]
      exact Finset.sum_congr rfl (fun y _ => hsw y)
    rw [hf1, hf2] at h1; exact h1
  rw [hEntP, hW, hP2, finEnt_prodLaw μ ρ hμ hρ] at hsub
  change entH N ν + entH N (convSubN N μ ρ) ≤ entH N (convSubN N μ ν) + entH N (convSubN N ν ρ)
  have h1 : entH N μ + entH N ν + entH N ρ + entH N (convSubN N μ ρ) ≤
      finEnt (pushLaw Prod.fst P) + (entH N μ + entH N ρ) := hsub
  linarith

/-- Exact Madiman Sumset Submodularity on `ZMod N`: `H(X) + H(X + S + Y) ≤ H(X + S) + H(X + Y)`. -/
private lemma entH_madiman_submod (N : ℕ) [NeZero N] (μ σ ν : ZMod N → ℝ)
    (hμ : IsProb μ) (hσ : IsProb σ) (hν : IsProb ν) :
    entH N μ + entH N (convAddN N (convAddN N μ σ) ν) ≤
      entH N (convAddN N μ σ) + entH N (convAddN N μ ν) := by
  let T : (ZMod N × ZMod N) × ZMod N → (ZMod N × ZMod N) × (ZMod N × ZMod N) :=
    fun t => ((t.1.2, t.1.1 + t.1.2 + t.2), (t.2, t.1.1 + t.1.2 + t.2))
  have hT_inj : Function.Injective T := by
    rintro ⟨⟨x1, s1⟩, y1⟩ ⟨⟨x2, s2⟩, y2⟩ h
    simp only [T, Prod.mk.injEq] at h
    rcases h with ⟨⟨hs, hsum⟩, ⟨hy, _⟩⟩
    exact Prod.ext (Prod.ext (by linear_combination hsum - hs - hy) hs) hy
  let Q0 := prodLaw (prodLaw μ σ) ν
  have hQ0 : IsProb Q0 := prodLaw_isProb _ _ (prodLaw_isProb μ σ hμ hσ) hν
  let P := pushLaw T Q0
  have hP : IsProb P := pushLaw_isProb T Q0 hQ0
  have hfg : ∀ a b : ZMod N × ZMod N, 0 < P (a, b) → a.2 = b.2 := by
    intro a b hpos
    by_contra hne
    have h0 : P (a, b) = 0 := by
      dsimp only [P]; unfold pushLaw
      refine Finset.sum_eq_zero (fun t _ => ?_)
      have htne : T t ≠ (a, b) := by
        intro heq
        have h1 := congrArg (fun p : (ZMod N × ZMod N) × (ZMod N × ZMod N) => p.1.2) heq
        have h2 := congrArg (fun p : (ZMod N × ZMod N) × (ZMod N × ZMod N) => p.2.2) heq
        dsimp only [T] at h1 h2
        exact hne (h1.symm.trans h2)
      simp [htne]
    linarith
  have hsub := finEnt_submod_common_fn P hP Prod.snd Prod.snd hfg
  have hEntP : finEnt P = entH N μ + entH N σ + entH N ν := by
    dsimp only [P, Q0]
    rw [finEnt_injective_pushLaw T hT_inj, finEnt_prodLaw _ _ (prodLaw_isProb μ σ hμ hσ) hν,
      finEnt_prodLaw μ σ hμ hσ]
    rfl
  have hW : pushLaw (fun p : (ZMod N × ZMod N) × (ZMod N × ZMod N) => p.1.2) P =
      convAddN N (convAddN N μ σ) ν := by
    funext w; dsimp only [P]; rw [pushLaw_comp]
    have hcomp : (fun t : (ZMod N × ZMod N) × ZMod N => (T t).1.2) =
        (fun p : ZMod N × ZMod N => p.1 + p.2) ∘ (fun t : (ZMod N × ZMod N) × ZMod N => (t.1.1 + t.1.2, t.2)) := by
      funext ⟨⟨x, s⟩, y⟩; rfl
    change pushLaw (fun t => (T t).1.2) Q0 w = convAddN N (convAddN N μ σ) ν w
    rw [hcomp, ← pushLaw_comp, convAddN_eq_pushLaw]
    congr 1; funext ⟨u, y⟩
    dsimp only [Q0]; unfold pushLaw prodLaw
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, convAddN_eq_pushLaw]
    unfold pushLaw prodLaw
    rw [Fintype.sum_prod_type]
    have hpt : ∀ x : ZMod N, ∀ s : ZMod N,
        (∑ y' : ZMod N, if (x + s, y') = (u, y) then μ x * σ s * ν y' else 0) =
        (if x + s = u then μ x * σ s else 0) * ν y := fun x s => by
      by_cases hxs : x + s = u
      · subst hxs
        have h1 : ∀ y' : ZMod N, (if (x + s, y') = (x + s, y) then μ x * σ s * ν y' else 0) =
            if y' = y then μ x * σ s * ν y' else 0 := fun y' => by simp
        rw [Finset.sum_congr rfl (fun y' _ => h1 y')]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · simp [hxs]
    rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun s _ => hpt x s)),
      Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => by rw [Finset.sum_mul])
  have hP1 : finEnt (pushLaw Prod.fst P) = entH N σ + entH N (convAddN N μ ν) := by
    let e1 : ZMod N × ZMod N → ZMod N × ZMod N := fun p => (p.1, p.1 + p.2)
    have he1 : Function.Bijective e1 :=
      ⟨fun ⟨a1, b1⟩ ⟨a2, b2⟩ h => by
         simp only [e1, Prod.mk.injEq] at h
         exact Prod.ext h.1 (by linear_combination h.2 - h.1),
       fun ⟨s, w⟩ => ⟨(s, w - s), by simp [e1]⟩⟩
    have heq : pushLaw Prod.fst P = pushLaw e1 (prodLaw σ (convAddN N μ ν)) := by
      funext ⟨s, w⟩; dsimp only [P]; rw [pushLaw_comp]
      dsimp only [Q0]; unfold pushLaw prodLaw
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hL : (∑ x : ZMod N, ∑ s' : ZMod N, ∑ y : ZMod N,
            if (s', x + s' + y) = (s, w) then μ x * σ s' * ν y else 0) =
          σ s * convAddN N μ ν (w - s) := by
        rw [Finset.sum_comm]
        have h1 : ∀ s' : ZMod N,
            (∑ x : ZMod N, ∑ y : ZMod N, if (s', x + s' + y) = (s, w) then μ x * σ s' * ν y else 0) =
            if s' = s then σ s * convAddN N μ ν (w - s) else 0 := fun s' => by
          by_cases hs : s' = s
          · subst hs
            simp only [↓reduceIte, Prod.mk.injEq, true_and]
            rw [convAddN_eq_pushLaw]; unfold pushLaw prodLaw; rw [Fintype.sum_prod_type, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun y _ => ?_)
            have hiff : x + s' + y = w ↔ x + y = w - s' :=
              ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
            by_cases h : x + y = w - s'
            · simp only [h, hiff.mpr h, ↓reduceIte]; ring
            · have h' : x + s' + y ≠ w := fun hx => h (hiff.mp hx)
              simp [h, h']
          · simp [hs]
        rw [Finset.sum_congr rfl (fun s' _ => h1 s')]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hR : (∑ s' : ZMod N, ∑ u : ZMod N, if e1 (s', u) = (s, w) then σ s' * convAddN N μ ν u else 0) =
          σ s * convAddN N μ ν (w - s) := by
        have h1 : ∀ s' : ZMod N,
            (∑ u : ZMod N, if e1 (s', u) = (s, w) then σ s' * convAddN N μ ν u else 0) =
            if s' = s then σ s * convAddN N μ ν (w - s) else 0 := fun s' => by
          by_cases hs : s' = s
          · subst hs; dsimp only [e1]; simp only [Prod.mk.injEq, true_and, ↓reduceIte]
            have h2 : ∀ u : ZMod N, (if s' + u = w then σ s' * convAddN N μ ν u else 0) =
                if u = w - s' then σ s' * convAddN N μ ν u else 0 := fun u => by
              have hiff : s' + u = w ↔ u = w - s' :=
                ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
              by_cases h : u = w - s'
              · simp [h]
              · have h' : s' + u ≠ w := fun hx => h (hiff.mp hx)
                simp [h, h']
            rw [Finset.sum_congr rfl (fun u _ => h2 u)]
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          · simp [e1, hs]
        rw [Finset.sum_congr rfl (fun s' _ => h1 s')]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact hL.trans hR.symm
    rw [heq, finEnt_bijective_pushLaw e1 he1, finEnt_prodLaw σ (convAddN N μ ν) hσ (convAddN_isProb N μ ν hμ hν)]
    rfl
  have hP2 : finEnt (pushLaw Prod.snd P) = entH N ν + entH N (convAddN N μ σ) := by
    let e2 : ZMod N × ZMod N → ZMod N × ZMod N := fun p => (p.1, p.2 + p.1)
    have he2 : Function.Bijective e2 :=
      ⟨fun ⟨a1, b1⟩ ⟨a2, b2⟩ h => by
         simp only [e2, Prod.mk.injEq] at h
         exact Prod.ext h.1 (by linear_combination h.2 - h.1),
       fun ⟨y, w⟩ => ⟨(y, w - y), by simp [e2]⟩⟩
    have heq : pushLaw Prod.snd P = pushLaw e2 (prodLaw ν (convAddN N μ σ)) := by
      funext ⟨y, w⟩; dsimp only [P]; rw [pushLaw_comp]
      dsimp only [Q0]; unfold pushLaw prodLaw
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hL : (∑ x : ZMod N, ∑ s : ZMod N, ∑ y' : ZMod N,
            if (y', x + s + y') = (y, w) then μ x * σ s * ν y' else 0) =
          ν y * convAddN N μ σ (w - y) := by
        rw [convAddN_eq_pushLaw]; unfold pushLaw prodLaw; rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        have h1 : ∀ y' : ZMod N, (if (y', x + s + y') = (y, w) then μ x * σ s * ν y' else 0) =
            if y' = y then (if x + s = w - y then μ x * σ s * ν y else 0) else 0 := fun y' => by
          by_cases hy : y' = y
          · subst hy
            have hiff : x + s + y' = w ↔ x + s = w - y' :=
              ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
            by_cases h : x + s = w - y'
            · simp [h]
            · have h' : x + s + y' ≠ w := fun hx => h (hiff.mp hx)
              simp [h, h']
          · simp [hy]
        rw [Finset.sum_congr rfl (fun y' _ => h1 y')]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        by_cases h : x + s = w - y
        · simp only [h, ↓reduceIte]; ring
        · simp [h]
      have hR : (∑ y' : ZMod N, ∑ u : ZMod N, if e2 (y', u) = (y, w) then ν y' * convAddN N μ σ u else 0) =
          ν y * convAddN N μ σ (w - y) := by
        have h1 : ∀ y' : ZMod N,
            (∑ u : ZMod N, if e2 (y', u) = (y, w) then ν y' * convAddN N μ σ u else 0) =
            if y' = y then ν y * convAddN N μ σ (w - y) else 0 := fun y' => by
          by_cases hy : y' = y
          · subst hy; dsimp only [e2]; simp only [Prod.mk.injEq, true_and, ↓reduceIte]
            have h2 : ∀ u : ZMod N, (if u + y' = w then ν y' * convAddN N μ σ u else 0) =
                if u = w - y' then ν y' * convAddN N μ σ u else 0 := fun u => by
              have hiff : u + y' = w ↔ u = w - y' :=
                ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
              by_cases h : u = w - y'
              · simp [h]
              · have h' : u + y' ≠ w := fun hx => h (hiff.mp hx)
                simp [h, h']
            rw [Finset.sum_congr rfl (fun u _ => h2 u)]
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          · simp [e2, hy]
        rw [Finset.sum_congr rfl (fun y' _ => h1 y')]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact hL.trans hR.symm
    rw [heq, finEnt_bijective_pushLaw e2 he2, finEnt_prodLaw ν (convAddN N μ σ) hν (convAddN_isProb N μ σ hμ hσ)]
    rfl
  rw [hEntP, hW, hP1, hP2] at hsub
  unfold entH at hsub ⊢; linarith

private lemma entH_sum_diff_upper (N : ℕ) [NeZero N] (μ ν ρ : ZMod N → ℝ)
    (hμ : IsProb μ) (hν : IsProb ν) (hρ : IsProb ρ) :
    entH N (convAddN N μ ν) + entH N ρ ≤
      entH N (convSubN N μ ρ) + entH N (convSubN N ν ρ) := by
  have hm := entH_madiman_submod N (negLaw N ρ) μ ν (negLaw_isProb N ρ hρ) hμ hν
  rw [entH_negLaw N ρ] at hm
  have h1 : convAddN N (negLaw N ρ) μ = convSubN N μ ρ := by
    rw [convAddN_comm, convSubN_eq_convAddN_neg]
  have h2 : convAddN N (negLaw N ρ) ν = convSubN N ν ρ := by
    rw [convAddN_comm, convSubN_eq_convAddN_neg]
  have h3 : convAddN N (convAddN N (negLaw N ρ) μ) ν = convAddN N (convAddN N μ ν) (negLaw N ρ) := by
    rw [convAddN_comm N (negLaw N ρ) μ, convAddN_assoc, convAddN_comm N (negLaw N ρ) ν, ← convAddN_assoc]
  rw [h3, h1, h2] at hm
  have hle := entH_le_convAddN_left N (convAddN N μ ν) (negLaw N ρ)
    (convAddN_isProb N μ ν hμ hν) (negLaw_isProb N ρ hρ)
  linarith

private lemma entH_convPowN_step_le (N : ℕ) [NeZero N] (k : ℕ) (hk : 1 ≤ k)
    (μ : ZMod N → ℝ) (hμ : IsProb μ) :
    entH N (convPowN N (k + 1) μ) - entH N (convPowN N k μ) ≤ entDoub N μ := by
  cases k with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      change entH N (convAddN N μ μ) - entH N μ ≤ entDoub N μ
      unfold entDoub; exact le_refl _
    | succ j =>
      have hstep : convPowN N (j + 3) μ = convAddN N (convAddN N μ (convPowN N (j + 1) μ)) μ := by
        change convAddN N μ (convAddN N μ (convPowN N (j + 1) μ)) = _
        rw [convAddN_comm N μ (convAddN N μ (convPowN N (j + 1) μ))]
      have hm := entH_madiman_submod N μ (convPowN N (j + 1) μ) μ hμ (convPowN_isProb N (j + 1) μ hμ) hμ
      rw [← hstep] at hm
      change entH N (convPowN N (j + 3) μ) - entH N (convAddN N μ (convPowN N (j + 1) μ)) ≤
        entH N (convAddN N μ μ) - entH N μ
      linarith

private lemma entH_convPowN_le_plunnecke (N : ℕ) [NeZero N] (k : ℕ) (hk : 1 ≤ k)
    (μ : ZMod N → ℝ) (hμ : IsProb μ) :
    entH N (convPowN N k μ) - entH N μ ≤ ((k - 1 : ℕ) : ℝ) * entDoub N μ := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      change entH N μ - entH N μ ≤ ((0 : ℕ) : ℝ) * entDoub N μ
      simp
    | succ j =>
      have hprev := ih (by omega)
      have hstep := entH_convPowN_step_le N (j + 1) (by omega) μ hμ
      have hcast : (((j + 2 - 1 : ℕ) : ℝ)) = ((j + 1 - 1 : ℕ) : ℝ) + 1 := by
        rw [show j + 2 - 1 = j + 1 by omega, show j + 1 - 1 = j by omega]; push_cast; ring
      rw [hcast]; linarith

/-- **Theorem 1.1 (`[MT3]` Complete Entropic Ruzsa Calculus & All-`k` Entropic Plünnecke–Ruzsa
on Arbitrary Finite Abelian Groups `ZMod N`)**:
For EVERY `N ≥ 1` (`[NeZero N]`) and ANY probability laws `μ, ν, ρ` on `ZMod N`:
1. **Non-Negativity & Exact Convolutional KL Contraction**:
   `0 ≤ entDoub N μ`, `0 ≤ entRuzsa N μ ν`,
   `klUnif N (convAddN N μ ν) ≤ min (klUnif N μ) (klUnif N ν)`, AND
   `klUnif N (convSubN N μ ν) ≤ min (klUnif N μ) (klUnif N ν)`;
2. **Exact Entropic Ruzsa Triangle Inequality & Symmetry**:
   `entRuzsa N μ ν = entRuzsa N ν μ`, `entRuzsa N μ (negLaw N μ) = entDoub N μ`, AND
   **`entRuzsa N μ ρ ≤ entRuzsa N μ ν + entRuzsa N ν ρ`**;
3. **Exact Entropic Sum–Difference Equivalence**:
   **`(1 / 2) * entRuzsa N μ μ ≤ entDoub N μ ∧ entDoub N μ ≤ 2 * entRuzsa N μ μ`**;
4. **Madiman Sumset Submodularity & All-`k` Entropic Plünnecke–Ruzsa (`∀ k ≥ 1`)**:
   - `entH N μ + entH N (convAddN N (convAddN N μ ρ) ν) ≤ entH N (convAddN N μ ρ) + entH N (convAddN N μ ν)`;
   - Monotone `k`-fold convolution cascade `klUnif N (convPowN N (k + 1) μ) ≤ klUnif N (convPowN N k μ)`;
   - **All-`k` Plünnecke–Ruzsa KL Bridge**:
     `klUnif N μ ≤ ((k - 1 : ℕ) : ℝ) * entDoub N μ + klUnif N (convPowN N k μ)`! -/
theorem entropic_ruzsa_triangle_data_processing_and_k_fold_plunnecke_calculus :
    (∀ (N : ℕ) [NeZero N] (μ ν : ZMod N → ℝ), IsProb μ → IsProb ν →
      0 ≤ entDoub N μ ∧
      0 ≤ entRuzsa N μ ν ∧
      klUnif N (convAddN N μ ν) ≤ min (klUnif N μ) (klUnif N ν) ∧
      klUnif N (convSubN N μ ν) ≤ min (klUnif N μ) (klUnif N ν)) ∧
    (∀ (N : ℕ) [NeZero N] (μ ν ρ : ZMod N → ℝ), IsProb μ → IsProb ν → IsProb ρ →
      entRuzsa N μ ν = entRuzsa N ν μ ∧
      entRuzsa N μ (negLaw N μ) = entDoub N μ ∧
      entRuzsa N μ ρ ≤ entRuzsa N μ ν + entRuzsa N ν ρ) ∧
    (∀ (N : ℕ) [NeZero N] (μ : ZMod N → ℝ), IsProb μ →
      (1 / 2) * entRuzsa N μ μ ≤ entDoub N μ ∧ entDoub N μ ≤ 2 * entRuzsa N μ μ) ∧
    (∀ (N : ℕ) [NeZero N] (μ σ ν : ZMod N → ℝ), IsProb μ → IsProb σ → IsProb ν →
      entH N μ + entH N (convAddN N (convAddN N μ σ) ν) ≤
        entH N (convAddN N μ σ) + entH N (convAddN N μ ν)) ∧
    (∀ (N k : ℕ) [NeZero N], 1 ≤ k → ∀ (μ : ZMod N → ℝ), IsProb μ →
      klUnif N (convPowN N (k + 1) μ) ≤ klUnif N (convPowN N k μ) ∧
      klUnif N μ ≤ ((k - 1 : ℕ) : ℝ) * entDoub N μ + klUnif N (convPowN N k μ)) := by
  refine ⟨?_, ?_, ?_, entH_madiman_submod, ?_⟩
  · intro N _ μ ν hμ hν
    have hdl := entH_le_convAddN_left N μ ν hμ hν
    have hdr := entH_le_convAddN_right N μ ν hμ hν
    have hsl := entH_le_convSubN_left N μ ν hμ hν
    have hsr := entH_le_convSubN_right N μ ν hμ hν
    have hd0 : 0 ≤ entDoub N μ := by
      unfold entDoub; linarith [entH_le_convAddN_left N μ μ hμ hμ]
    have hr0 : 0 ≤ entRuzsa N μ ν := by unfold entRuzsa; linarith
    refine ⟨hd0, hr0, le_min ?_ ?_, le_min ?_ ?_⟩ <;> (unfold klUnif; linarith)
  · intro N _ μ ν ρ hμ hν hρ
    have hsymm : entRuzsa N μ ν = entRuzsa N ν μ := by
      unfold entRuzsa
      rw [convSubN_symm N μ ν, entH_negLaw N (convSubN N μ ν)]; ring
    have hneg : entRuzsa N μ (negLaw N μ) = entDoub N μ := by
      unfold entRuzsa entDoub
      rw [← convAddN_eq_convSubN_neg, entH_negLaw N μ]; ring
    have htri : entRuzsa N μ ρ ≤ entRuzsa N μ ν + entRuzsa N ν ρ := by
      have h := entH_ruzsa_triangle N μ ν ρ hμ hν hρ
      unfold entRuzsa; linarith
    exact ⟨hsymm, hneg, htri⟩
  · intro N _ μ hμ
    constructor
    · have htri := entH_ruzsa_triangle N μ (negLaw N μ) μ hμ (negLaw_isProb N μ hμ) hμ
      rw [entH_negLaw N μ, ← convAddN_eq_convSubN_neg, convSubN_symm N μ (negLaw N μ),
        entH_negLaw N (convSubN N μ (negLaw N μ)), ← convAddN_eq_convSubN_neg] at htri
      unfold entRuzsa entDoub; linarith
    · have hup := entH_sum_diff_upper N μ μ μ hμ hμ hμ
      unfold entRuzsa entDoub; linarith
  · intro N k _ hk μ hμ
    constructor
    · cases k with
      | zero => omega
      | succ m =>
        have hstep : convPowN N (m + 2) μ = convAddN N μ (convPowN N (m + 1) μ) := rfl
        rw [hstep]
        have hle := entH_le_convAddN_right N μ (convPowN N (m + 1) μ) hμ (convPowN_isProb N (m + 1) μ hμ)
        unfold klUnif; linarith
    · have hpl := entH_convPowN_le_plunnecke N k hk μ hμ
      unfold klUnif; linarith


/-!
## Section 2: `[MT3 / MU3A]` Exact Conditional Fiber-Doubling & Multi-Scale Quotient Entropy Calculus
-/

/-- Canonical quotient ring homomorphism `ZMod (q ^ L) →+* ZMod (q ^ m)` for `m ≤ L`. -/
def projHomQ (q m L : ℕ) (h : m ≤ L) : ZMod (q ^ L) →+* ZMod (q ^ m) :=
  ZMod.castHom (Nat.pow_dvd_pow q h) (ZMod (q ^ m))

/-- Pushforward marginal `π_* μ` on `ZMod (q ^ m)` along `projHomQ q m L`. -/
def projLawQ (q m L : ℕ) (h : m ≤ L) [NeZero (q ^ L)] [NeZero (q ^ m)]
    (μ : ZMod (q ^ L) → ℝ) : ZMod (q ^ m) → ℝ :=
  pushLaw (projHomQ q m L h) μ

/-- Exact conditional fiber Shannon entropy `H(X_L | X_m) = H(μ) - H(π_* μ)`. -/
noncomputable def condFiberEnt (q m L : ℕ) (h : m ≤ L) [NeZero (q ^ L)] [NeZero (q ^ m)]
    (μ : ZMod (q ^ L) → ℝ) : ℝ :=
  entH (q ^ L) μ - entH (q ^ m) (projLawQ q m L h μ)

/-- Exact conditional fiber KL deficit `(L - m) log q - H(X_L | X_m)`. -/
noncomputable def condFiberKL (q m L : ℕ) (h : m ≤ L) [NeZero (q ^ L)] [NeZero (q ^ m)]
    (μ : ZMod (q ^ L) → ℝ) : ℝ :=
  ((L - m : ℕ) : ℝ) * Real.log (q : ℝ) - condFiberEnt q m L h μ

/-- Exact `[MU3A]` Conditional Fiber-Doubling Deficit:
`H(X_L + X'_L | π(X_L + X'_L)) - H(X_L | π(X_L))`. -/
noncomputable def fiberDoubDeficit (q m L : ℕ) (h : m ≤ L) [NeZero (q ^ L)] [NeZero (q ^ m)]
    (μ : ZMod (q ^ L) → ℝ) : ℝ :=
  condFiberEnt q m L h (convAddN (q ^ L) μ μ) - condFiberEnt q m L h μ

private lemma projHomQ_comp (q a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (x : ZMod (q ^ c)) :
    projHomQ q a b hab (projHomQ q b c hbc x) = projHomQ q a c (le_trans hab hbc) x := by
  unfold projHomQ
  rw [← RingHom.comp_apply, ZMod.castHom_comp]

private lemma projLawQ_comp (q a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c)
    [NeZero (q ^ a)] [NeZero (q ^ b)] [NeZero (q ^ c)] (μ : ZMod (q ^ c) → ℝ) :
    projLawQ q a b hab (projLawQ q b c hbc μ) = projLawQ q a c (le_trans hab hbc) μ := by
  funext z; unfold projLawQ
  rw [pushLaw_comp]
  have hcomp : projHomQ q a b hab ∘ projHomQ q b c hbc = projHomQ q a c (le_trans hab hbc) := by
    funext x; exact projHomQ_comp q a b c hab hbc x
  rw [hcomp]

private lemma projLawQ_refl (q L : ℕ) [NeZero (q ^ L)] (μ : ZMod (q ^ L) → ℝ) :
    projLawQ q L L (le_refl L) μ = μ := by
  funext z; unfold projLawQ pushLaw projHomQ
  have hid : ∀ x : ZMod (q ^ L), ZMod.castHom (Nat.pow_dvd_pow q (le_refl L)) (ZMod (q ^ L)) x = x := fun x => by
    have h1 : ZMod.castHom (Nat.pow_dvd_pow q (le_refl L)) (ZMod (q ^ L)) = RingHom.id (ZMod (q ^ L)) :=
      ZMod.castHom_self
    rw [h1, RingHom.id_apply]
  rw [Finset.sum_congr rfl (fun x _ => by rw [hid x])]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma projLawQ_convAddN (q m L : ℕ) (h : m ≤ L) [NeZero (q ^ L)] [NeZero (q ^ m)]
    (μ ν : ZMod (q ^ L) → ℝ) :
    projLawQ q m L h (convAddN (q ^ L) μ ν) = convAddN (q ^ m) (projLawQ q m L h μ) (projLawQ q m L h ν) := by
  funext z; unfold projLawQ
  rw [convAddN_eq_pushLaw, convAddN_eq_pushLaw, pushLaw_comp]
  have hL : pushLaw (projHomQ q m L h ∘ fun p : ZMod (q ^ L) × ZMod (q ^ L) => p.1 + p.2) (prodLaw μ ν) z =
      ∑ x : ZMod (q ^ L), ∑ y : ZMod (q ^ L),
        if projHomQ q m L h x + projHomQ q m L h y = z then μ x * ν y else 0 := by
    unfold pushLaw prodLaw; rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    simp only [Function.comp_apply, map_add]
  have hR : pushLaw (fun p : ZMod (q ^ m) × ZMod (q ^ m) => p.1 + p.2)
        (prodLaw (pushLaw (projHomQ q m L h) μ) (pushLaw (projHomQ q m L h) ν)) z =
      ∑ x : ZMod (q ^ L), ∑ y : ZMod (q ^ L),
        if projHomQ q m L h x + projHomQ q m L h y = z then μ x * ν y else 0 := by
    unfold pushLaw prodLaw; rw [Fintype.sum_prod_type]
    have h1 : ∀ u : ZMod (q ^ m), ∀ v : ZMod (q ^ m),
        (if u + v = z then (∑ x : ZMod (q ^ L), if projHomQ q m L h x = u then μ x else 0) *
            (∑ y : ZMod (q ^ L), if projHomQ q m L h y = v then ν y else 0) else 0) =
        ∑ x : ZMod (q ^ L), ∑ y : ZMod (q ^ L),
          if projHomQ q m L h x = u ∧ projHomQ q m L h y = v ∧ u + v = z then μ x * ν y else 0 := fun u v => by
      by_cases huv : u + v = z
      · simp only [huv, ↓reduceIte, and_true]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y _ => by
          by_cases hx : projHomQ q m L h x = u <;> by_cases hy : projHomQ q m L h y = v <;> simp [hx, hy])
      · simp [huv]
    rw [Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => h1 u v))]
    -- Swap (u, v) and (x, y)
    have hsw1 : ∀ u : ZMod (q ^ m),
        (∑ v : ZMod (q ^ m), ∑ x : ZMod (q ^ L), ∑ y : ZMod (q ^ L),
          if projHomQ q m L h x = u ∧ projHomQ q m L h y = v ∧ u + v = z then μ x * ν y else 0) =
        ∑ x : ZMod (q ^ L), ∑ y : ZMod (q ^ L),
          if projHomQ q m L h x = u ∧ u + projHomQ q m L h y = z then μ x * ν y else 0 := fun u => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      have h2 : ∀ v : ZMod (q ^ m),
          (if projHomQ q m L h x = u ∧ projHomQ q m L h y = v ∧ u + v = z then μ x * ν y else 0) =
          if projHomQ q m L h y = v then (if projHomQ q m L h x = u ∧ u + projHomQ q m L h y = z then μ x * ν y else 0) else 0 := fun v => by
        by_cases hv : projHomQ q m L h y = v
        · subst hv; simp
        · simp [hv]
      rw [Finset.sum_congr rfl (fun v _ => h2 v)]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_congr rfl (fun u _ => hsw1 u), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    have h3 : ∀ u : ZMod (q ^ m),
        (if projHomQ q m L h x = u ∧ u + projHomQ q m L h y = z then μ x * ν y else 0) =
        if projHomQ q m L h x = u then (if projHomQ q m L h x + projHomQ q m L h y = z then μ x * ν y else 0) else 0 := fun u => by
      by_cases hu : projHomQ q m L h x = u
      · subst hu; simp
      · simp [hu]
    rw [Finset.sum_congr rfl (fun u _ => h3 u)]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact hL.trans hR.symm

private lemma projLawQ_convSubN (q m L : ℕ) (h : m ≤ L) [NeZero (q ^ L)] [NeZero (q ^ m)]
    (μ ν : ZMod (q ^ L) → ℝ) :
    projLawQ q m L h (convSubN (q ^ L) μ ν) = convSubN (q ^ m) (projLawQ q m L h μ) (projLawQ q m L h ν) := by
  have hneg : projLawQ q m L h (negLaw (q ^ L) ν) = negLaw (q ^ m) (projLawQ q m L h ν) := by
    funext z; unfold projLawQ pushLaw negLaw
    rw [← Fintype.sum_bijective (fun x : ZMod (q ^ L) => -x)
      ⟨fun a b h => neg_injective h, fun y => ⟨-y, neg_neg y⟩⟩ _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [map_neg, neg_neg]
    have hiff : -projHomQ q m L h x = z ↔ projHomQ q m L h x = -z :=
      ⟨fun h' => by rw [← neg_neg (projHomQ q m L h x), h'], fun h' => by rw [h', neg_neg]⟩
    by_cases h1 : projHomQ q m L h x = -z
    · simp only [h1, neg_neg, ↓reduceIte]
    · have h2 : -projHomQ q m L h x ≠ z := fun hx => h1 (hiff.mp hx)
      simp only [h1, h2, ↓reduceIte]
  rw [convSubN_eq_convAddN_neg, convSubN_eq_convAddN_neg, projLawQ_convAddN, hneg]

private lemma projLawQ_convPowN (q m L : ℕ) (h : m ≤ L) [NeZero (q ^ L)] [NeZero (q ^ m)]
    (k : ℕ) (μ : ZMod (q ^ L) → ℝ) (_hμ : IsProb μ) :
    projLawQ q m L h (convPowN (q ^ L) k μ) = convPowN (q ^ m) k (projLawQ q m L h μ) := by
  induction k with
  | zero =>
    funext z; unfold projLawQ pushLaw convPowN
    have hpt : ∀ x : ZMod (q ^ L), (if projHomQ q m L h x = z then (if x = 0 then (1 : ℝ) else 0) else 0) =
        if x = 0 then (if (0 : ZMod (q ^ m)) = z then 1 else 0) else 0 := fun x => by
      by_cases hx : x = 0
      · subst hx; simp [map_zero]
      · simp [hx]
    rw [Finset.sum_congr rfl (fun x _ => hpt x)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hz : z = 0
    · simp [hz]
    · have hz' : (0 : ZMod (q ^ m)) ≠ z := Ne.symm hz
      simp [hz, hz']
  | succ r ih =>
    cases r with
    | zero => rfl
    | succ j =>
      change projLawQ q m L h (convAddN (q ^ L) μ (convPowN (q ^ L) (j + 1) μ)) =
        convAddN (q ^ m) (projLawQ q m L h μ) (convPowN (q ^ m) (j + 1) (projLawQ q m L h μ))
      rw [projLawQ_convAddN, ih]

/-- Exact weighted fiber Shannon entropy identity:
`condFiberEnt q m L h μ = - ∑ y, (projLawQ μ y) * ∑_{x : π x = y} (μ x / projLawQ μ y) log (μ x / projLawQ μ y)`. -/
private lemma condFiberEnt_eq_weighted_fiber_sum (q m L : ℕ) (h : m ≤ L)
    [NeZero (q ^ L)] [NeZero (q ^ m)] (μ : ZMod (q ^ L) → ℝ) (hμ : IsProb μ) :
    condFiberEnt q m L h μ =
      ∑ y : ZMod (q ^ m),
        if projLawQ q m L h μ y = 0 then 0
        else projLawQ q m L h μ y *
          (-∑ x : ZMod (q ^ L),
            if projHomQ q m L h x = y then
              (μ x / projLawQ q m L h μ y) * Real.log (μ x / projLawQ q m L h μ y)
            else 0) := by
  let ν := projLawQ q m L h μ
  have hν_prob : IsProb ν := pushLaw_isProb (projHomQ q m L h) μ hμ
  have hterm : ∀ y : ZMod (q ^ m),
      (if ν y = 0 then 0
       else ν y * (-∑ x : ZMod (q ^ L),
         if projHomQ q m L h x = y then (μ x / ν y) * Real.log (μ x / ν y) else 0)) =
      ν y * Real.log (ν y) - ∑ x : ZMod (q ^ L), if projHomQ q m L h x = y then μ x * Real.log (μ x) else 0 := by
    intro y
    by_cases hν0 : ν y = 0
    · simp only [hν0, ↓reduceIte, zero_mul, zero_sub]
      have hall0 : ∀ x : ZMod (q ^ L), projHomQ q m L h x = y → μ x = 0 := fun x hxy => by
        have hle : μ x ≤ ν y := by
          dsimp only [ν]; unfold projLawQ pushLaw
          have h1 : (if projHomQ q m L h x = y then μ x else 0) ≤
              ∑ x' : ZMod (q ^ L), if projHomQ q m L h x' = y then μ x' else 0 :=
            Finset.single_le_sum (f := fun x' => if projHomQ q m L h x' = y then μ x' else 0)
              (fun x' _ => by split_ifs; exacts [hμ.1 x', le_refl 0]) (Finset.mem_univ x)
          simpa only [hxy, ↓reduceIte] using h1
        linarith [hμ.1 x]
      have hsum0 : ∑ x : ZMod (q ^ L), (if projHomQ q m L h x = y then μ x * Real.log (μ x) else 0) = 0 :=
        Finset.sum_eq_zero (fun x _ => by
          by_cases hxy : projHomQ q m L h x = y
          · simp [hxy, hall0 x hxy]
          · simp [hxy])
      linarith
    · simp only [hν0, ↓reduceIte]
      have hν_pos : 0 < ν y := lt_of_le_of_ne (hν_prob.1 y) (Ne.symm hν0)
      rw [mul_neg, Finset.mul_sum]
      have hpt : ∀ x : ZMod (q ^ L),
          ν y * (if projHomQ q m L h x = y then (μ x / ν y) * Real.log (μ x / ν y) else 0) =
          (if projHomQ q m L h x = y then μ x * Real.log (μ x) else 0) -
            (if projHomQ q m L h x = y then μ x else 0) * Real.log (ν y) := fun x => by
        by_cases hxy : projHomQ q m L h x = y
        · simp only [hxy, ↓reduceIte]
          by_cases hx0 : μ x = 0
          · simp [hx0]
          · rw [Real.log_div hx0 hν0]; field_simp [hν0]
        · simp [hxy]
      rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_sub_distrib, ← Finset.sum_mul]
      have hfib : ∑ x : ZMod (q ^ L), (if projHomQ q m L h x = y then μ x else 0) = ν y := rfl
      rw [hfib]; ring
  rw [Finset.sum_congr rfl (fun y _ => hterm y), Finset.sum_sub_distrib, Finset.sum_comm]
  have hcol : ∑ x : ZMod (q ^ L), ∑ y : ZMod (q ^ m),
        (if projHomQ q m L h x = y then μ x * Real.log (μ x) else 0) =
      ∑ x : ZMod (q ^ L), μ x * Real.log (μ x) :=
    Finset.sum_congr rfl (fun x _ => by simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte])
  rw [hcol]
  unfold condFiberEnt entH finEnt; ring

private lemma condFiberEnt_bounds (q m L : ℕ) (hq : 2 ≤ q) (h : m ≤ L)
    [NeZero (q ^ L)] [NeZero (q ^ m)] (μ : ZMod (q ^ L) → ℝ) (hμ : IsProb μ) :
    0 ≤ condFiberEnt q m L h μ ∧ condFiberEnt q m L h μ ≤ ((L - m : ℕ) : ℝ) * Real.log (q : ℝ) := by
  constructor
  · unfold condFiberEnt entH projLawQ
    linarith [finEnt_pushLaw_le (projHomQ q m L h) μ hμ]
  · -- Apply gibbs_ineq on ZMod (q ^ L) comparing μ against uniform-over-fiber Q(x) = (q ^ (L - m))⁻¹ * projLawQ μ (π x)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hpow_pos : (0 : ℝ) < ((q ^ (L - m) : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (by omega) (L - m))
    have hpow_ne : ((q ^ (L - m) : ℕ) : ℝ) ≠ 0 := ne_of_gt hpow_pos
    let ν := projLawQ q m L h μ
    have hν_prob : IsProb ν := pushLaw_isProb (projHomQ q m L h) μ hμ
    let Q : ZMod (q ^ L) → ℝ := fun x => ((q ^ (L - m) : ℕ) : ℝ)⁻¹ * ν (projHomQ q m L h x)
    have hQ_nn : ∀ x, 0 ≤ Q x := fun x => mul_nonneg (inv_nonneg.mpr (le_of_lt hpow_pos)) (hν_prob.1 _)
    -- Fiber cardinality of projHomQ q m L h over every y is q ^ (L - m)
    have hfib_card : ∀ y : ZMod (q ^ m),
        (Finset.univ.filter (fun x : ZMod (q ^ L) => projHomQ q m L h x = y)).card = q ^ (L - m) := by
      intro y
      let f : Fin (q ^ (L - m)) → ZMod (q ^ L) := fun k => ((y.val + q ^ m * k.val : ℕ) : ZMod (q ^ L))
      have hf_inj : Function.Injective f := by
        intro a b hab
        have hlt_a : y.val + q ^ m * a.val < q ^ L := by
          have h1 : y.val < q ^ m := y.val_lt
          have h2 : a.val + 1 ≤ q ^ (L - m) := a.isLt
          have h3 : q ^ m * q ^ (L - m) = q ^ L := by rw [← pow_add, Nat.add_sub_cancel' h]
          nlinarith
        have hlt_b : y.val + q ^ m * b.val < q ^ L := by
          have h1 : y.val < q ^ m := y.val_lt
          have h2 : b.val + 1 ≤ q ^ (L - m) := b.isLt
          have h3 : q ^ m * q ^ (L - m) = q ^ L := by rw [← pow_add, Nat.add_sub_cancel' h]
          nlinarith
        have hv := congrArg ZMod.val hab
        dsimp only [f] at hv
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt_a, Nat.mod_eq_of_lt hlt_b] at hv
        have hqm_pos : 0 < q ^ m := pow_pos (by omega) m
        exact Fin.ext (Nat.eq_of_mul_eq_mul_left hqm_pos (by omega))
      have himg : Finset.univ.filter (fun x : ZMod (q ^ L) => projHomQ q m L h x = y) = Finset.univ.image f := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hx
          have hmod : x.val % q ^ m = y.val := by
            have h1 : projHomQ q m L h x = ((x.val : ℕ) : ZMod (q ^ m)) := by
              unfold projHomQ; conv_lhs => rw [← ZMod.natCast_zmod_val x]; rw [map_natCast]
            rw [h1] at hx
            have hv := congrArg ZMod.val hx
            rwa [ZMod.val_natCast] at hv
          have hk_lt : x.val / q ^ m < q ^ (L - m) := by
            have hmul : q ^ m * q ^ (L - m) = q ^ L := by rw [← pow_add, Nat.add_sub_cancel' h]
            have hlt : x.val < q ^ m * q ^ (L - m) := by rw [hmul]; exact x.val_lt
            exact Nat.div_lt_of_lt_mul hlt
          refine ⟨⟨x.val / q ^ m, hk_lt⟩, ?_⟩
          dsimp only [f]
          have hdm : y.val + q ^ m * (x.val / q ^ m) = x.val := by
            rw [← hmod, add_comm]; exact Nat.div_add_mod x.val (q ^ m)
          rw [hdm, ZMod.natCast_zmod_val]
        · rintro ⟨k, rfl⟩
          dsimp only [f]; unfold projHomQ
          rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
      rw [himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    have hQ_sum : ∑ x : ZMod (q ^ L), Q x = 1 := by
      have hgroup : ∑ x : ZMod (q ^ L), Q x =
          ∑ y : ZMod (q ^ m), ∑ x : ZMod (q ^ L), if projHomQ q m L h x = y then Q x else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun x _ => by simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte])
      rw [hgroup]
      have hfib : ∀ y : ZMod (q ^ m),
          (∑ x : ZMod (q ^ L), if projHomQ q m L h x = y then Q x else 0) = ν y := fun y => by
        have h1 : ∀ x : ZMod (q ^ L), (if projHomQ q m L h x = y then Q x else 0) =
            if projHomQ q m L h x = y then ((q ^ (L - m) : ℕ) : ℝ)⁻¹ * ν y else 0 := fun x => by
          by_cases hx : projHomQ q m L h x = y
          · simp [hx, Q]
          · simp [hx]
        rw [Finset.sum_congr rfl (fun x _ => h1 x), ← Finset.sum_filter, Finset.sum_const,
          hfib_card y, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hpow_ne, one_mul]
      rw [Finset.sum_congr rfl (fun y _ => hfib y), hν_prob.2]
    have habs : ∀ x : ZMod (q ^ L), Q x = 0 → μ x = 0 := fun x hQ0 => by
      have hν0 : ν (projHomQ q m L h x) = 0 := by
        dsimp only [Q] at hQ0
        rcases mul_eq_zero.mp hQ0 with hi | hν0
        · exfalso; exact inv_ne_zero hpow_ne hi
        · exact hν0
      have hle : μ x ≤ ν (projHomQ q m L h x) := by
        dsimp only [ν]; unfold projLawQ pushLaw
        have h1 : (if projHomQ q m L h x = projHomQ q m L h x then μ x else 0) ≤
            ∑ x' : ZMod (q ^ L), if projHomQ q m L h x' = projHomQ q m L h x then μ x' else 0 :=
          Finset.single_le_sum (f := fun x' => if projHomQ q m L h x' = projHomQ q m L h x then μ x' else 0)
            (fun x' _ => by split_ifs; exacts [hμ.1 x', le_refl 0]) (Finset.mem_univ x)
        simpa only [↓reduceIte] using h1
      linarith [hμ.1 x]
    have hg := gibbs_ineq μ Q hμ.1 hQ_nn habs (by rw [hμ.2, hQ_sum])
    have hlogQ : ∑ x : ZMod (q ^ L), μ x * Real.log (Q x) =
        -(((L - m : ℕ) : ℝ) * Real.log (q : ℝ)) + ∑ y : ZMod (q ^ m), ν y * Real.log (ν y) := by
      have hpt : ∀ x : ZMod (q ^ L), μ x * Real.log (Q x) =
          μ x * (-(((L - m : ℕ) : ℝ) * Real.log (q : ℝ))) + μ x * Real.log (ν (projHomQ q m L h x)) := fun x => by
        rcases eq_or_lt_of_le (hμ.1 x) with hx0 | hx_pos
        · simp [← hx0]
        · have hν_ne : ν (projHomQ q m L h x) ≠ 0 := fun h0 => by
            have hQ0 : Q x = 0 := by dsimp only [Q]; rw [h0, mul_zero]
            linarith [habs x hQ0]
          dsimp only [Q]
          rw [Real.log_mul (inv_ne_zero hpow_ne) hν_ne, Real.log_inv, Nat.cast_pow, Real.log_pow]
          ring
      rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_add_distrib, ← Finset.sum_mul, hμ.2, one_mul,
        ← sum_pushLaw_mul (projHomQ q m L h) μ (fun y => Real.log (ν y))]
      rfl
    rw [hlogQ] at hg
    unfold condFiberEnt entH finEnt; dsimp only [ν] at hg; linarith

/-- **Universal Non-Negativity of Conditional Fiber-Doubling & Convolutional Fiber KL Contraction**:
For ANY `q ≥ 2`, `m ≤ L`, and ANY two independent probability laws `μ, ν` on `ZMod (q ^ L)`:
`condFiberEnt q m L h μ ≤ condFiberEnt q m L h (convAddN (q ^ L) μ ν)`. -/
private lemma condFiberEnt_le_convAddN (q m L : ℕ) (h : m ≤ L)
    [NeZero (q ^ L)] [NeZero (q ^ m)] (μ ν : ZMod (q ^ L) → ℝ) (hμ : IsProb μ) (hν : IsProb ν) :
    condFiberEnt q m L h μ ≤ condFiberEnt q m L h (convAddN (q ^ L) μ ν) := by
  let π := projHomQ q m L h
  let T : ZMod (q ^ L) × ZMod (q ^ L) → ZMod (q ^ L) × (ZMod (q ^ m) × ZMod (q ^ L)) :=
    fun p => (p.1 + p.2, (π p.1, p.2))
  have hT_inj : Function.Injective T := by
    rintro ⟨x1, y1⟩ ⟨x2, y2⟩ heq
    simp only [T, Prod.mk.injEq] at heq
    exact Prod.ext (by linear_combination heq.1 - heq.2.2) heq.2.2
  let P := pushLaw T (prodLaw μ ν)
  have hP : IsProb P := pushLaw_isProb T _ (prodLaw_isProb μ ν hμ hν)
  have hfg : ∀ (a : ZMod (q ^ L)) (b : ZMod (q ^ m) × ZMod (q ^ L)),
      0 < P (a, b) → π a = b.1 + π b.2 := by
    intro a b hpos
    by_contra hne
    have h0 : P (a, b) = 0 := by
      dsimp only [P]; unfold pushLaw
      refine Finset.sum_eq_zero (fun p _ => ?_)
      have hpne : T p ≠ (a, b) := by
        intro heq
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg (fun z : ZMod (q ^ L) × (ZMod (q ^ m) × ZMod (q ^ L)) => z.2.1) heq
        have h3 := congrArg (fun z : ZMod (q ^ L) × (ZMod (q ^ m) × ZMod (q ^ L)) => z.2.2) heq
        dsimp only [T] at h1 h2 h3
        rw [← h1, map_add, h2, h3] at hne
        exact hne rfl
      simp [hpne]
    linarith
  have hsub := finEnt_submod_common_fn P hP π (fun b => b.1 + π b.2) hfg
  have hEntP : finEnt P = entH (q ^ L) μ + entH (q ^ L) ν := by
    dsimp only [P]; rw [finEnt_injective_pushLaw T hT_inj, finEnt_prodLaw μ ν hμ hν]; rfl
  have hP1 : pushLaw Prod.fst P = convAddN (q ^ L) μ ν := by
    funext z; dsimp only [P]; rw [pushLaw_comp, convAddN_eq_pushLaw]; rfl
  have hW : pushLaw (fun p : ZMod (q ^ L) × (ZMod (q ^ m) × ZMod (q ^ L)) => π p.1) P =
      projLawQ q m L h (convAddN (q ^ L) μ ν) := by
    funext w; dsimp only [P]; unfold projLawQ
    rw [pushLaw_comp, convAddN_eq_pushLaw, pushLaw_comp]; rfl
  have hP2 : pushLaw Prod.snd P = prodLaw (projLawQ q m L h μ) ν := by
    funext ⟨u, y⟩; dsimp only [P]; rw [pushLaw_comp]
    unfold pushLaw projLawQ prodLaw; rw [Fintype.sum_prod_type]
    have h1 : ∀ x : ZMod (q ^ L),
        (∑ y' : ZMod (q ^ L), if (π x, y') = (u, y) then μ x * ν y' else 0) =
        (if π x = u then μ x else 0) * ν y := fun x => by
      by_cases hx : π x = u
      · simp only [hx, ↓reduceIte, Prod.mk.injEq, true_and]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · simp [hx]
    dsimp only [Function.comp_apply, T]
    rw [Finset.sum_congr rfl (fun x _ => h1 x), ← Finset.sum_mul]
    rfl
  rw [hEntP, hP1, hW, hP2, finEnt_prodLaw (projLawQ q m L h μ) ν (pushLaw_isProb π μ hμ) hν] at hsub
  unfold condFiberEnt; unfold entH at hsub ⊢; linarith

/-- **Theorem 2.1 (`[MT3 / MU3A]` Exact Conditional Fiber-Doubling & Multi-Scale Quotient Calculus)**:
For EVERY `q ≥ 2`, `m ≤ L`, and ANY probability laws `μ, ν` on `ZMod (q ^ L)`:
1. **Exact Homomorphism Commutation**:
   `projLawQ q m L h (convAddN (q ^ L) μ ν) = convAddN (q ^ m) (projLawQ q m L h μ) (projLawQ q m L h ν)`,
   `projLawQ q m L h (convSubN (q ^ L) μ ν) = convSubN (q ^ m) (projLawQ q m L h μ) (projLawQ q m L h ν)`, AND
   `∀ k, projLawQ q m L h (convPowN (q ^ L) k μ) = convPowN (q ^ m) k (projLawQ q m L h μ)`;
2. **Exact Shannon Chain Rule, Bounds, & Multi-Scale KL Telescoping**:
   `0 ≤ condFiberEnt q m L h μ ≤ ((L - m : ℕ) : ℝ) * Real.log q`,
   `0 ≤ condFiberKL q m L h μ`, AND
   `klUnif (q ^ L) μ = klUnif (q ^ m) (projLawQ q m L h μ) + condFiberKL q m L h μ`;
3. **Universal Non-Negativity of Conditional Fiber-Doubling & Convolutional Fiber KL Contraction**:
   `condFiberEnt q m L h μ ≤ condFiberEnt q m L h (convAddN (q ^ L) μ ν)`,
   `condFiberKL q m L h (convAddN (q ^ L) μ ν) ≤ condFiberKL q m L h μ`, AND
   **`0 ≤ fiberDoubDeficit q m L h μ`**;
4. **Exact `[MU3A]` Two-Scale & Level-by-Level Monotone Telescoping of `entDoub`**:
   - `entDoub (q ^ L) μ = entDoub (q ^ m) (projLawQ q m L h μ) + fiberDoubDeficit q m L h μ`;
   - `fiberDoubDeficit q m L h μ = condFiberKL q m L h μ - condFiberKL q m L h (convAddN (q ^ L) μ μ)`;
   - **Monotone Projective Doubling**: `entDoub (q ^ m) (projLawQ q m L h μ) ≤ entDoub (q ^ L) μ`! -/
theorem exact_conditional_fiber_doubling_chain_rule_and_quotient_kl_telescoping :
    (∀ (q m L : ℕ) (h : m ≤ L) [NeZero (q ^ L)] [NeZero (q ^ m)] (μ ν : ZMod (q ^ L) → ℝ),
      IsProb μ →
      projLawQ q m L h (convAddN (q ^ L) μ ν) = convAddN (q ^ m) (projLawQ q m L h μ) (projLawQ q m L h ν) ∧
      projLawQ q m L h (convSubN (q ^ L) μ ν) = convSubN (q ^ m) (projLawQ q m L h μ) (projLawQ q m L h ν) ∧
      ∀ k : ℕ, projLawQ q m L h (convPowN (q ^ L) k μ) = convPowN (q ^ m) k (projLawQ q m L h μ)) ∧
    (∀ (q m L : ℕ), 2 ≤ q → ∀ (h : m ≤ L) [NeZero (q ^ L)] [NeZero (q ^ m)] (μ : ZMod (q ^ L) → ℝ),
      IsProb μ →
      0 ≤ condFiberEnt q m L h μ ∧
      condFiberEnt q m L h μ ≤ ((L - m : ℕ) : ℝ) * Real.log (q : ℝ) ∧
      0 ≤ condFiberKL q m L h μ ∧
      klUnif (q ^ L) μ = klUnif (q ^ m) (projLawQ q m L h μ) + condFiberKL q m L h μ) ∧
    (∀ (q m L : ℕ) (h : m ≤ L) [NeZero (q ^ L)] [NeZero (q ^ m)] (μ ν : ZMod (q ^ L) → ℝ),
      IsProb μ → IsProb ν →
      condFiberEnt q m L h μ ≤ condFiberEnt q m L h (convAddN (q ^ L) μ ν) ∧
      condFiberKL q m L h (convAddN (q ^ L) μ ν) ≤ condFiberKL q m L h μ ∧
      0 ≤ fiberDoubDeficit q m L h μ) ∧
    (∀ (q m L : ℕ) (h : m ≤ L) [NeZero (q ^ L)] [NeZero (q ^ m)] (μ : ZMod (q ^ L) → ℝ),
      IsProb μ →
      entDoub (q ^ L) μ = entDoub (q ^ m) (projLawQ q m L h μ) + fiberDoubDeficit q m L h μ ∧
      fiberDoubDeficit q m L h μ = condFiberKL q m L h μ - condFiberKL q m L h (convAddN (q ^ L) μ μ) ∧
      entDoub (q ^ m) (projLawQ q m L h μ) ≤ entDoub (q ^ L) μ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q m L h _ _ μ ν hμ
    exact ⟨projLawQ_convAddN q m L h μ ν, projLawQ_convSubN q m L h μ ν,
      fun k => projLawQ_convPowN q m L h k μ hμ⟩
  · intro q m L hq h _ _ μ hμ
    have hb := condFiberEnt_bounds q m L hq h μ hμ
    refine ⟨hb.1, hb.2, by unfold condFiberKL; linarith, ?_⟩
    unfold klUnif condFiberKL condFiberEnt
    have hlogL : Real.log ((q ^ L : ℕ) : ℝ) = (L : ℝ) * Real.log (q : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]
    have hlogm : Real.log ((q ^ m : ℕ) : ℝ) = (m : ℝ) * Real.log (q : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]
    have hsub : ((L - m : ℕ) : ℝ) = (L : ℝ) - (m : ℝ) := Nat.cast_sub h
    rw [hlogL, hlogm, hsub]; ring
  · intro q m L h _ _ μ ν hμ hν
    have hle := condFiberEnt_le_convAddN q m L h μ ν hμ hν
    have hself := condFiberEnt_le_convAddN q m L h μ μ hμ hμ
    refine ⟨hle, by unfold condFiberKL; linarith, by unfold fiberDoubDeficit; linarith⟩
  · intro q m L h _ _ μ hμ
    have hself := condFiberEnt_le_convAddN q m L h μ μ hμ hμ
    have h1 : entDoub (q ^ L) μ = entDoub (q ^ m) (projLawQ q m L h μ) + fiberDoubDeficit q m L h μ := by
      unfold entDoub fiberDoubDeficit condFiberEnt
      rw [projLawQ_convAddN q m L h μ μ]; ring
    have h2 : fiberDoubDeficit q m L h μ =
        condFiberKL q m L h μ - condFiberKL q m L h (convAddN (q ^ L) μ μ) := by
      unfold fiberDoubDeficit condFiberKL; ring
    exact ⟨h1, h2, by have h1' := h1; unfold fiberDoubDeficit at h1'; linarith⟩


/-!
## Section 3: `[MT3 / MU3A / MV3A]` Exact Projective `q`-Adic Syracuse Walk, Left–Right IFS
## Entropy Duality, `mod 3` `(4/3) log 2 - (5/9) log 5` Ruzsa Flatness Law, & Universal
## `3x + 1` vs `5x + 1` Permanent Per-Level Conditional Fiber-Doubling Deficit
-/

/-- Exact geometric entropy `H(Geom(p)) = -(p log p + (1 - p) log (1 - p)) / p` for `p ∈ (0, 1)`. -/
noncomputable def geomH (p : ℝ) : ℝ :=
  -(p * Real.log p + (1 - p) * Real.log (1 - p)) / p

/-- Folded geometric step law modulo `T` on `Fin T`: `(1 - (1 - p)^T)⁻¹ * p * (1 - p)^r`. -/
noncomputable def geomFold (p : ℝ) (T : ℕ) (r : Fin T) : ℝ :=
  (1 - (1 - p) ^ T)⁻¹ * p * (1 - p) ^ r.val

/-- Exact modular inverse of `2` in `ZMod (q ^ L)` for any odd `q`. -/
def inv2Q (q L : ℕ) : ZMod (q ^ L) :=
  (((q ^ L + 1) / 2 : ℕ) : ZMod (q ^ L))

/-- Exact Euler totient period `φ(q ^ L)` of the multiplicative group `(ZMod (q ^ L))ˣ`. -/
def syrPeriodQ (q L : ℕ) : ℕ :=
  (q ^ L).totient

/-- Exact `q`-adic carry lift `x ↦ (q * x.val + 1 : ZMod (q ^ (L + 1)))`. -/
def qLiftMap (q L : ℕ) (x : ZMod (q ^ L)) : ZMod (q ^ (L + 1)) :=
  ((q * x.val + 1 : ℕ) : ZMod (q ^ (L + 1)))

/-- Exact `L`-step folded-geometric `q`-adic Syracuse probability law on `ZMod (q ^ L)`
for ANY odd `q ≥ 3`, `v_min : ℕ` (`SHIFT = 0`, `TRUE = 1`, `V ≥ 2 = 2`), and `p ∈ (0, 1)`. -/
noncomputable def syrLawQV (q : ℕ) [NeZero q] (v_min : ℕ) (p : ℝ) : (L : ℕ) → ZMod (q ^ L) → ℝ
  | 0 => fun _ => 1
  | L + 1 =>
    pushLaw (fun u : ZMod (q ^ L) × Fin (syrPeriodQ q (L + 1)) =>
      (inv2Q q (L + 1)) ^ (v_min + u.2.val) * qLiftMap q L u.1)
      (prodLaw (syrLawQV q v_min p L) (geomFold p (syrPeriodQ q (L + 1))))

/-- Exact joint one-step law of `(X_{L+1}, r)` on `ZMod (q ^ (L + 1)) × Fin (syrPeriodQ q (L + 1))`. -/
noncomputable def syrJointStepLaw (q : ℕ) [NeZero q] (v_min : ℕ) (p : ℝ) (L : ℕ) :
    ZMod (q ^ (L + 1)) × Fin (syrPeriodQ q (L + 1)) → ℝ :=
  pushLaw (fun u : ZMod (q ^ L) × Fin (syrPeriodQ q (L + 1)) =>
    ((inv2Q q (L + 1)) ^ (v_min + u.2.val) * qLiftMap q L u.1, u.2))
    (prodLaw (syrLawQV q v_min p L) (geomFold p (syrPeriodQ q (L + 1))))

/-- Exact `[MV3A]` conditional backward-step uncertainty `H(r | X_{L+1}) = H(X_{L+1}, r) - H(X_{L+1})`. -/
noncomputable def condBackStepEnt (q : ℕ) [NeZero q] (v_min : ℕ) (p : ℝ) (L : ℕ) : ℝ :=
  finEnt (syrJointStepLaw q v_min p L) - entH (q ^ (L + 1)) (syrLawQV q v_min p (L + 1))

private lemma exp_upper_bound4 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 * 5 / 96 := by
  have hb := Real.exp_bound' h0 h1 (n := 4) (by decide)
  have hsum : (∑ m ∈ Finset.range 4, x ^ m / (m.factorial : ℝ)) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  have hrem : x ^ 4 * ((4 : ℕ) + 1) / ((Nat.factorial 4 : ℝ) * (4 : ℕ)) = x ^ 4 * 5 / 96 := by
    simp only [Nat.factorial]; norm_num
  linarith

private lemma exp_lower_bound4 {x : ℝ} (h0 : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have hb := Real.sum_le_exp_of_nonneg h0 4
  have hsum : (∑ m ∈ Finset.range 4, x ^ m / (m.factorial : ℝ)) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  linarith

private lemma odd_pow_odd (q L : ℕ) (hq : q % 2 = 1) : q ^ L % 2 = 1 := by
  induction L with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hq]

private lemma two_mul_inv2Q (q L : ℕ) (hq : q % 2 = 1) :
    (2 : ZMod (q ^ L)) * inv2Q q L = 1 := by
  unfold inv2Q
  have hodd := odd_pow_odd q L hq
  have hnat : 2 * ((q ^ L + 1) / 2) = q ^ L + 1 := by omega
  have hcast : (2 : ZMod (q ^ L)) * (((q ^ L + 1) / 2 : ℕ) : ZMod (q ^ L)) =
      ((2 * ((q ^ L + 1) / 2) : ℕ) : ZMod (q ^ L)) := by push_cast; rfl
  rw [hcast, hnat, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

private lemma inv2Q_mul_two (q L : ℕ) (hq : q % 2 = 1) :
    inv2Q q L * (2 : ZMod (q ^ L)) = 1 := by
  rw [mul_comm]; exact two_mul_inv2Q q L hq

private lemma projHomQ_inv2Q (q m L : ℕ) (h : m ≤ L) (hq : q % 2 = 1) :
    projHomQ q m L h (inv2Q q L) = inv2Q q m := by
  have h2u : IsUnit (2 : ZMod (q ^ m)) :=
    ⟨⟨2, inv2Q q m, two_mul_inv2Q q m hq, inv2Q_mul_two q m hq⟩, rfl⟩
  apply h2u.mul_left_cancel
  have h2p : projHomQ q m L h (2 : ZMod (q ^ L)) = (2 : ZMod (q ^ m)) := map_ofNat (projHomQ q m L h) 2
  rw [← h2p, ← map_mul, two_mul_inv2Q q L hq, map_one, h2p, two_mul_inv2Q q m hq]

private lemma inv2Q_pow_syrPeriodQ (q L : ℕ) [NeZero q] (hq : q % 2 = 1) :
    (inv2Q q L) ^ syrPeriodQ q L = 1 := by
  let u : (ZMod (q ^ L))ˣ := ⟨inv2Q q L, 2, inv2Q_mul_two q L hq, two_mul_inv2Q q L hq⟩
  have hcard : Fintype.card (ZMod (q ^ L))ˣ = syrPeriodQ q L := ZMod.card_units_eq_totient (q ^ L)
  have hpow : u ^ Fintype.card (ZMod (q ^ L))ˣ = 1 := pow_card_eq_one
  rw [hcard] at hpow
  exact congrArg Units.val hpow

private lemma syrPeriodQ_pos (q L : ℕ) (hq : 1 ≤ q) : 0 < syrPeriodQ q L :=
  Nat.totient_pos.mpr (pow_pos (by omega) L)

private lemma syrPeriodQ_succ (q L : ℕ) (hL : 1 ≤ L) :
    syrPeriodQ q (L + 1) = q * syrPeriodQ q L := by
  unfold syrPeriodQ
  rw [pow_succ' q L]
  exact Nat.totient_mul_of_dvd (dvd_pow_self q (by omega : L ≠ 0))

private lemma geom_sum_p_exact (p : ℝ) (T : ℕ) :
    p * ∑ r ∈ Finset.range T, (1 - p) ^ r = 1 - (1 - p) ^ T := by
  induction T with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ (1 - p) k]; ring

private lemma weighted_geom_sum_exact (p : ℝ) (hp0 : p ≠ 0) (T : ℕ) :
    ∑ r ∈ Finset.range T, (r : ℝ) * (p * (1 - p) ^ r) =
      ((1 - p) / p) * (1 - (1 - p) ^ T) - (T : ℝ) * (1 - p) ^ T := by
  induction T with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ (1 - p) k]
    push_cast; field_simp [hp0]; ring

private lemma geomFold_isProb (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (T : ℕ) (hT : 1 ≤ T) :
    IsProb (geomFold p T) := by
  have hq0 : 0 < 1 - p := by linarith
  have hqT_lt1 : (1 - p) ^ T < 1 := pow_lt_one₀ (le_of_lt hq0) (by linarith) (by omega)
  have hden_pos : 0 < 1 - (1 - p) ^ T := by linarith
  refine ⟨fun r => ?_, ?_⟩
  · unfold geomFold
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (le_of_lt hden_pos)) (le_of_lt hp0))
      (pow_nonneg (le_of_lt hq0) r.val)
  · unfold geomFold
    rw [Fin.sum_univ_eq_sum_range (fun r => (1 - (1 - p) ^ T)⁻¹ * p * (1 - p) ^ r)]
    have hfac : ∑ r ∈ Finset.range T, (1 - (1 - p) ^ T)⁻¹ * p * (1 - p) ^ r =
        (1 - (1 - p) ^ T)⁻¹ * (p * ∑ r ∈ Finset.range T, (1 - p) ^ r) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r _ => by ring)
    rw [hfac, geom_sum_p_exact, inv_mul_cancel₀ (ne_of_gt hden_pos)]

private lemma finEnt_geomFold_eq (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (T : ℕ) (hT : 1 ≤ T) :
    finEnt (geomFold p T) =
      geomH p + Real.log (1 - (1 - p) ^ T) +
        (T : ℝ) * (1 - p) ^ T / (1 - (1 - p) ^ T) * Real.log (1 - p) := by
  have hq0 : 0 < 1 - p := by linarith
  have hqT_lt1 : (1 - p) ^ T < 1 := pow_lt_one₀ (le_of_lt hq0) (by linarith) (by omega)
  have hden_pos : 0 < 1 - (1 - p) ^ T := by linarith
  have hden_ne : 1 - (1 - p) ^ T ≠ 0 := ne_of_gt hden_pos
  have hp_ne : p ≠ 0 := ne_of_gt hp0
  have hq_ne : 1 - p ≠ 0 := ne_of_gt hq0
  have hprob := geomFold_isProb p hp0 hp1 T hT
  have hlog_pt : ∀ r : Fin T,
      geomFold p T r * Real.log (geomFold p T r) =
        geomFold p T r * (-Real.log (1 - (1 - p) ^ T) + Real.log p) +
          (1 - (1 - p) ^ T)⁻¹ * ((r.val : ℝ) * (p * (1 - p) ^ r.val)) * Real.log (1 - p) := by
    intro r
    have hlog : Real.log (geomFold p T r) =
        -Real.log (1 - (1 - p) ^ T) + Real.log p + (r.val : ℝ) * Real.log (1 - p) := by
      unfold geomFold
      rw [Real.log_mul (mul_ne_zero (inv_ne_zero hden_ne) hp_ne) (pow_ne_zero r.val hq_ne),
        Real.log_mul (inv_ne_zero hden_ne) hp_ne, Real.log_inv, Real.log_pow]
    rw [hlog]; unfold geomFold; ring
  unfold finEnt
  rw [Finset.sum_congr rfl (fun r _ => hlog_pt r), Finset.sum_add_distrib, ← Finset.sum_mul, hprob.2, one_mul]
  have h2 : ∑ r : Fin T, (1 - (1 - p) ^ T)⁻¹ * ((r.val : ℝ) * (p * (1 - p) ^ r.val)) * Real.log (1 - p) =
      (1 - (1 - p) ^ T)⁻¹ * (∑ r ∈ Finset.range T, (r : ℝ) * (p * (1 - p) ^ r)) * Real.log (1 - p) := by
    rw [Fin.sum_univ_eq_sum_range (fun r => (1 - (1 - p) ^ T)⁻¹ * ((r : ℝ) * (p * (1 - p) ^ r)) * Real.log (1 - p))]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [h2, weighted_geom_sum_exact p hp_ne T]
  unfold geomH
  field_simp [hp_ne, hden_ne]; ring

private lemma finEnt_geomFold_lt_geomH (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (T : ℕ) (hT : 1 ≤ T) :
    finEnt (geomFold p T) < geomH p := by
  rw [finEnt_geomFold_eq p hp0 hp1 T hT]
  have hq0 : 0 < 1 - p := by linarith
  have hqT_pos : 0 < (1 - p) ^ T := pow_pos hq0 T
  have hqT_lt1 : (1 - p) ^ T < 1 := pow_lt_one₀ (le_of_lt hq0) (by linarith) (by omega)
  have hden_pos : 0 < 1 - (1 - p) ^ T := by linarith
  have h1 : Real.log (1 - (1 - p) ^ T) < 0 := Real.log_neg hden_pos (by linarith)
  have h2 : (T : ℝ) * (1 - p) ^ T / (1 - (1 - p) ^ T) * Real.log (1 - p) < 0 := by
    have hcoeff : 0 < (T : ℝ) * (1 - p) ^ T / (1 - (1 - p) ^ T) := by
      have hTp : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
      positivity
    exact mul_neg_of_pos_of_neg hcoeff (Real.log_neg hq0 (by linarith))
  linarith

private lemma geomFold_mod_collapse (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (d T : ℕ) (hd : 1 ≤ d) (hT : 1 ≤ T) (a : Fin T) :
    (∑ r : Fin (d * T), if r.val % T = a.val then geomFold p (d * T) r else 0) = geomFold p T a := by
  have hq0 : 0 < 1 - p := by linarith
  have hqT_lt1 : (1 - p) ^ T < 1 := pow_lt_one₀ (le_of_lt hq0) (by linarith) (by omega)
  have hdenT_ne : 1 - (1 - p) ^ T ≠ 0 := ne_of_gt (by linarith)
  have hdenDT_ne : 1 - (1 - p) ^ (d * T) ≠ 0 := by
    have hdt_pos : 1 ≤ d * T := Nat.mul_pos hd hT
    exact ne_of_gt (by linarith [pow_lt_one₀ (le_of_lt hq0) (by linarith) (by omega : d * T ≠ 0)])
  -- Bijection (b : Fin d, a' : Fin T) ↦ b * T + a' : Fin (d * T)
  let e : Fin d × Fin T → Fin (d * T) := fun u => ⟨u.1.val * T + u.2.val, by
    have h1 : u.1.val + 1 ≤ d := u.1.isLt
    have h2 : u.2.val < T := u.2.isLt
    nlinarith⟩
  have he_bij : Function.Bijective e := by
    constructor
    · rintro ⟨b1, a1⟩ ⟨b2, a2⟩ h
      have hv := congrArg Fin.val h; dsimp only [e] at hv
      have ha : a1.val = a2.val := by
        have h1 := congrArg (· % T) hv
        rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
          Nat.mod_eq_of_lt a1.isLt, Nat.mod_eq_of_lt a2.isLt] at h1
        exact h1
      have hb : b1.val = b2.val := Nat.eq_of_mul_eq_mul_right (by omega : 0 < T) (by omega)
      exact Prod.ext (Fin.ext hb) (Fin.ext ha)
    · intro r
      have hdiv_lt : r.val / T < d := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq r.isLt (mul_comm d T))
      refine ⟨(⟨r.val / T, hdiv_lt⟩, ⟨r.val % T, Nat.mod_lt r.val (by omega)⟩), Fin.ext ?_⟩
      dsimp only [e]; rw [mul_comm]; exact Nat.div_add_mod r.val T
  rw [← Fintype.sum_bijective e he_bij _ _ (fun _ => rfl), Fintype.sum_prod_type]
  have hinner : ∀ b : Fin d,
      (∑ a' : Fin T, if (e (b, a')).val % T = a.val then geomFold p (d * T) (e (b, a')) else 0) =
      (1 - (1 - p) ^ (d * T))⁻¹ * p * (1 - p) ^ a.val * ((1 - p) ^ T) ^ b.val := fun b => by
    have hpt : ∀ a' : Fin T,
        (if (e (b, a')).val % T = a.val then geomFold p (d * T) (e (b, a')) else 0) =
        if a' = a then geomFold p (d * T) (e (b, a')) else 0 := fun a' => by
      dsimp only [e]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt a'.isLt]
      by_cases h : a' = a
      · subst h; simp
      · have hne : a'.val ≠ a.val := fun hv => h (Fin.ext hv)
        simp [h, hne]
    rw [Finset.sum_congr rfl (fun a' _ => hpt a')]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    unfold geomFold; dsimp only [e]
    rw [pow_add, pow_mul, mul_comm b.val T]; rw [pow_mul]; ring
  rw [Finset.sum_congr rfl (fun b _ => hinner b), ← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun b => ((1 - p) ^ T) ^ b)]
  have hgeom : (1 - (1 - p) ^ T) * ∑ b ∈ Finset.range d, ((1 - p) ^ T) ^ b =
      1 - (1 - p) ^ (d * T) := by
    have h1 := geom_sum_p_exact (1 - (1 - p) ^ T) d
    have hsub : 1 - (1 - (1 - p) ^ T) = (1 - p) ^ T := by ring
    rw [hsub, ← pow_mul, mul_comm T d] at h1
    exact h1
  have hsum_eq : ∑ b ∈ Finset.range d, ((1 - p) ^ T) ^ b = (1 - (1 - p) ^ (d * T)) / (1 - (1 - p) ^ T) := by
    rw [eq_div_iff hdenT_ne, mul_comm]; exact hgeom
  rw [hsum_eq]; unfold geomFold; field_simp [hdenT_ne, hdenDT_ne]

private lemma geomFold_mod_collapse_eq (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (d T1 T2 : ℕ) (hd : 1 ≤ d) (hT1 : 1 ≤ T1) (hT2 : T2 = d * T1) (a : Fin T1) :
    (∑ r : Fin T2, if r.val % T1 = a.val then geomFold p T2 r else 0) = geomFold p T1 a := by
  subst hT2
  exact geomFold_mod_collapse p hp0 hp1 d T1 hd hT1 a

private lemma zmod_pow_zero_eq_zero (q : ℕ) [NeZero q] (x : ZMod (q ^ 0)) : x = 0 := by
  have hlt : x.val < 1 := lt_of_lt_of_eq x.val_lt (pow_zero q)
  have h0 : x.val = 0 := by omega
  exact ZMod.val_injective (q ^ 0) (by rw [h0, ZMod.val_zero])

private lemma syrLawQV_isProb (q : ℕ) [NeZero q] (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (L : ℕ) :
    IsProb (syrLawQV q v_min p L) := by
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  induction L with
  | zero =>
    refine ⟨fun _ => by unfold syrLawQV; norm_num, ?_⟩
    unfold syrLawQV
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, pow_zero, nsmul_eq_mul, Nat.cast_one, one_mul]
  | succ k ih =>
    unfold syrLawQV
    exact pushLaw_isProb _ _ (prodLaw_isProb _ _ ih
      (geomFold_isProb p hp0 hp1 (syrPeriodQ q (k + 1)) (syrPeriodQ_pos q (k + 1) hq1)))

private lemma qLiftMap_injective (q L : ℕ) [NeZero q] (hq : 2 ≤ q) :
    Function.Injective (qLiftMap q L) := by
  intro x1 x2 heq
  have hlt1 : q * x1.val + 1 < q ^ (L + 1) := by
    have hx1 : x1.val + 1 ≤ q ^ L := x1.val_lt
    have hpow : q ^ (L + 1) = q * q ^ L := pow_succ' q L
    nlinarith
  have hlt2 : q * x2.val + 1 < q ^ (L + 1) := by
    have hx2 : x2.val + 1 ≤ q ^ L := x2.val_lt
    have hpow : q ^ (L + 1) = q * q ^ L := pow_succ' q L
    nlinarith
  have hv := congrArg ZMod.val heq
  unfold qLiftMap at hv
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
  exact ZMod.val_injective (q ^ L) (Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) (by omega))

private lemma projHomQ_qLiftMap (q L : ℕ) [NeZero q] (x : ZMod (q ^ (L + 1))) :
    projHomQ q (L + 1) (L + 2) (Nat.le_succ (L + 1)) (qLiftMap q (L + 1) x) =
      qLiftMap q L (projHomQ q L (L + 1) (Nat.le_succ L) x) := by
  unfold projHomQ qLiftMap
  rw [map_natCast]
  have hmod : (ZMod.castHom (Nat.pow_dvd_pow q (Nat.le_succ L)) (ZMod (q ^ L)) x).val = x.val % q ^ L := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast, ZMod.val_natCast]
  rw [hmod]
  have hdm : x.val = q ^ L * (x.val / q ^ L) + x.val % q ^ L := (Nat.div_add_mod x.val (q ^ L)).symm
  have hnat : q * x.val + 1 = q ^ (L + 1) * (x.val / q ^ L) + (q * (x.val % q ^ L) + 1) := by
    have h3 : q ^ (L + 1) = q * q ^ L := pow_succ' q L
    have hstep : q * x.val + 1 = q * (q ^ L * (x.val / q ^ L) + x.val % q ^ L) + 1 := by rw [← hdm]
    have hmul : q * (q ^ L * (x.val / q ^ L) + x.val % q ^ L) + 1 =
        (q * q ^ L) * (x.val / q ^ L) + (q * (x.val % q ^ L) + 1) := by ring
    rw [hstep, hmul, ← h3]
  rw [hnat, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]

/-- **Exact Projective Martingale Consistency of `syrLawQV`** (`∀` odd `q ≥ 3, v_min, p ∈ (0, 1), L`):
`projLawQ q L (L + 1) (Nat.le_succ L) (syrLawQV q v_min p (L + 1)) = syrLawQV q v_min p L`. -/
private lemma syrLawQV_projective_step (q : ℕ) [NeZero q] (hq : 3 ≤ q) (hq_odd : q % 2 = 1)
    (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (L : ℕ) :
    projLawQ q L (L + 1) (Nat.le_succ L) (syrLawQV q v_min p (L + 1)) = syrLawQV q v_min p L := by
  induction L with
  | zero =>
    funext z; unfold projLawQ pushLaw; conv_rhs => unfold syrLawQV
    have hz : z = 0 := zmod_pow_zero_eq_zero q z
    have hall : ∀ x : ZMod (q ^ 1), projHomQ q 0 1 (Nat.le_succ 0) x = z := fun x =>
      (zmod_pow_zero_eq_zero q _).trans hz.symm
    change ∑ x : ZMod (q ^ 1), (if projHomQ q 0 1 (Nat.le_succ 0) x = z then syrLawQV q v_min p 1 x else 0) = 1
    have hsum : (∑ x : ZMod (q ^ 1), if projHomQ q 0 1 (Nat.le_succ 0) x = z then syrLawQV q v_min p 1 x else 0) =
        ∑ x : ZMod (q ^ 1), syrLawQV q v_min p 1 x :=
      Finset.sum_congr rfl (fun x _ => by simp only [hall x, ↓reduceIte])
    rw [hsum]
    exact (syrLawQV_isProb q v_min p hp0 hp1 1).2
  | succ k ih =>
    funext z
    unfold projLawQ
    conv_lhs => unfold syrLawQV
    rw [pushLaw_comp]
    let T1 := syrPeriodQ q (k + 1)
    let T2 := syrPeriodQ q (k + 2)
    have hT1_pos : 1 ≤ T1 := syrPeriodQ_pos q (k + 1) (by omega)
    have hT2_eq : T2 = q * T1 := syrPeriodQ_succ q (k + 1) (by omega)
    -- Rewrite map under projHomQ q (k+1) (k+2): depends only on (projHomQ x, r % T1)
    have hmap : ∀ (x : ZMod (q ^ (k + 1))) (r : Fin T2),
        projHomQ q (k + 1) (k + 2) (Nat.le_succ (k + 1))
          ((inv2Q q (k + 2)) ^ (v_min + r.val) * qLiftMap q (k + 1) x) =
        (inv2Q q (k + 1)) ^ (v_min + r.val % T1) * qLiftMap q k (projHomQ q k (k + 1) (Nat.le_succ k) x) := by
      intro x r
      rw [map_mul, map_pow, projHomQ_inv2Q q (k + 1) (k + 2) (Nat.le_succ (k + 1)) hq_odd, projHomQ_qLiftMap]
      congr 1
      have hdm : r.val = T1 * (r.val / T1) + r.val % T1 := (Nat.div_add_mod r.val T1).symm
      have hsplit : v_min + r.val = T1 * (r.val / T1) + (v_min + r.val % T1) := by omega
      rw [hsplit, pow_add (inv2Q q (k + 1)), pow_mul, inv2Q_pow_syrPeriodQ q (k + 1) hq_odd, one_pow, one_mul]
    -- Collapse product sum over (x, r) using ih on x and geomFold_mod_collapse on r
    unfold pushLaw prodLaw; rw [Fintype.sum_prod_type]
    have hL1 : ∀ x : ZMod (q ^ (k + 1)),
        (∑ r : Fin T2,
          if projHomQ q (k + 1) (k + 2) (Nat.le_succ (k + 1))
              ((inv2Q q (k + 2)) ^ (v_min + r.val) * qLiftMap q (k + 1) x) = z
          then syrLawQV q v_min p (k + 1) x * geomFold p T2 r else 0) =
        syrLawQV q v_min p (k + 1) x *
          ∑ a : Fin T1,
            if (inv2Q q (k + 1)) ^ (v_min + a.val) * qLiftMap q k (projHomQ q k (k + 1) (Nat.le_succ k) x) = z
            then geomFold p T1 a else 0 := fun x => by
      -- Group r by a = r.val % T1
      have hgrp : ∀ r : Fin T2,
          (if projHomQ q (k + 1) (k + 2) (Nat.le_succ (k + 1))
              ((inv2Q q (k + 2)) ^ (v_min + r.val) * qLiftMap q (k + 1) x) = z
           then syrLawQV q v_min p (k + 1) x * geomFold p T2 r else 0) =
          ∑ a : Fin T1,
            if r.val % T1 = a.val then
              (if (inv2Q q (k + 1)) ^ (v_min + a.val) * qLiftMap q k (projHomQ q k (k + 1) (Nat.le_succ k) x) = z
               then syrLawQV q v_min p (k + 1) x * geomFold p T2 r else 0)
            else 0 := fun r => by
        rw [hmap x r]
        have hlt : r.val % T1 < T1 := Nat.mod_lt r.val hT1_pos
        let a0 : Fin T1 := ⟨r.val % T1, hlt⟩
        have hpt : ∀ a : Fin T1,
            (if r.val % T1 = a.val then
              (if (inv2Q q (k + 1)) ^ (v_min + a.val) * qLiftMap q k (projHomQ q k (k + 1) (Nat.le_succ k) x) = z
               then syrLawQV q v_min p (k + 1) x * geomFold p T2 r else 0)
             else 0) =
            if a = a0 then
              (if (inv2Q q (k + 1)) ^ (v_min + r.val % T1) * qLiftMap q k (projHomQ q k (k + 1) (Nat.le_succ k) x) = z
               then syrLawQV q v_min p (k + 1) x * geomFold p T2 r else 0)
            else 0 := fun a => by
          by_cases ha : a = a0
          · subst ha; simp [a0]
          · have hne : r.val % T1 ≠ a.val := fun hv => ha (Fin.ext hv.symm)
            simp [ha, hne]
        rw [Finset.sum_congr rfl (fun a _ => hpt a)]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [Finset.sum_congr rfl (fun r _ => hgrp r), Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      by_cases hz' : (inv2Q q (k + 1)) ^ (v_min + a.val) * qLiftMap q k (projHomQ q k (k + 1) (Nat.le_succ k) x) = z
      · simp only [hz', ↓reduceIte]
        have hpull : (∑ r : Fin T2, if r.val % T1 = a.val then syrLawQV q v_min p (k + 1) x * geomFold p T2 r else 0) =
            syrLawQV q v_min p (k + 1) x * ∑ r : Fin T2, if r.val % T1 = a.val then geomFold p T2 r else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => by split_ifs <;> ring)
        rw [hpull]
        congr 1
        exact geomFold_mod_collapse_eq p hp0 hp1 q T1 T2 (by omega) hT1_pos hT2_eq a
      · simp [hz']
    dsimp only [Function.comp_apply]
    rw [Finset.sum_congr rfl (fun x _ => hL1 x)]
    -- Now group x by y = projHomQ q k (k + 1) x and use ih!
    have hgrpx : ∀ x : ZMod (q ^ (k + 1)),
        syrLawQV q v_min p (k + 1) x *
          (∑ a : Fin T1, if (inv2Q q (k + 1)) ^ (v_min + a.val) * qLiftMap q k (projHomQ q k (k + 1) (Nat.le_succ k) x) = z
            then geomFold p T1 a else 0) =
        ∑ y : ZMod (q ^ k),
          (if projHomQ q k (k + 1) (Nat.le_succ k) x = y then syrLawQV q v_min p (k + 1) x else 0) *
            (∑ a : Fin T1, if (inv2Q q (k + 1)) ^ (v_min + a.val) * qLiftMap q k y = z then geomFold p T1 a else 0) := fun x => by
      have hpt : ∀ y : ZMod (q ^ k),
          (if projHomQ q k (k + 1) (Nat.le_succ k) x = y then syrLawQV q v_min p (k + 1) x else 0) *
            (∑ a : Fin T1, if (inv2Q q (k + 1)) ^ (v_min + a.val) * qLiftMap q k y = z then geomFold p T1 a else 0) =
          if projHomQ q k (k + 1) (Nat.le_succ k) x = y then
            syrLawQV q v_min p (k + 1) x *
              (∑ a : Fin T1, if (inv2Q q (k + 1)) ^ (v_min + a.val) * qLiftMap q k (projHomQ q k (k + 1) (Nat.le_succ k) x) = z
                then geomFold p T1 a else 0)
          else 0 := fun y => by
        by_cases hy : projHomQ q k (k + 1) (Nat.le_succ k) x = y
        · subst hy; simp
        · simp [hy]
      rw [Finset.sum_congr rfl (fun y _ => hpt y)]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_congr rfl (fun x _ => hgrpx x), Finset.sum_comm]
    have hRHS_eq : ∀ y : ZMod (q ^ k),
        (∑ x : ZMod (q ^ (k + 1)),
          (if projHomQ q k (k + 1) (Nat.le_succ k) x = y then syrLawQV q v_min p (k + 1) x else 0) *
            (∑ a : Fin T1, if (inv2Q q (k + 1)) ^ (v_min + a.val) * qLiftMap q k y = z then geomFold p T1 a else 0)) =
        ∑ a : Fin T1,
          if (inv2Q q (k + 1)) ^ (v_min + a.val) * qLiftMap q k y = z
          then syrLawQV q v_min p k y * geomFold p T1 a else 0 := fun y => by
      rw [← Finset.sum_mul]
      have hfib : (∑ x : ZMod (q ^ (k + 1)), if projHomQ q k (k + 1) (Nat.le_succ k) x = y then syrLawQV q v_min p (k + 1) x else 0) =
          syrLawQV q v_min p k y := congrFun ih y
      rw [hfib, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => by split_ifs <;> ring)
    rw [Finset.sum_congr rfl (fun y _ => hRHS_eq y)]
    conv_rhs => unfold syrLawQV pushLaw prodLaw
    rw [Fintype.sum_prod_type]

/-- **Exact `[MV3A]` Left–Right IFS Entropy Duality**:
For EVERY odd `q ≥ 3`, `v_min : ℕ`, `p ∈ (0, 1)`, and `L : ℕ`:
`0 ≤ condBackStepEnt q v_min p L`,
`condFiberEnt q L (L + 1) (Nat.le_succ L) (syrLawQV q v_min p (L + 1)) = finEnt (geomFold p (syrPeriodQ q (L + 1))) - condBackStepEnt q v_min p L`,
AND `condFiberKL q L (L + 1) (Nat.le_succ L) (syrLawQV q v_min p (L + 1)) = (Real.log q - finEnt (geomFold p (syrPeriodQ q (L + 1)))) + condBackStepEnt q v_min p L`! -/
private lemma syrLawQV_left_right_ifs_entropy_duality (q : ℕ) [NeZero q] (hq : 3 ≤ q) (hq_odd : q % 2 = 1)
    (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (L : ℕ) :
    0 ≤ condBackStepEnt q v_min p L ∧
    condFiberEnt q L (L + 1) (Nat.le_succ L) (syrLawQV q v_min p (L + 1)) =
      finEnt (geomFold p (syrPeriodQ q (L + 1))) - condBackStepEnt q v_min p L ∧
    condFiberKL q L (L + 1) (Nat.le_succ L) (syrLawQV q v_min p (L + 1)) =
      (Real.log (q : ℝ) - finEnt (geomFold p (syrPeriodQ q (L + 1)))) + condBackStepEnt q v_min p L ∧
    condFiberEnt q L (L + 1) (Nat.le_succ L) (syrLawQV q v_min p (L + 1)) < geomH p ∧
    Real.log (q : ℝ) - geomH p < condFiberKL q L (L + 1) (Nat.le_succ L) (syrLawQV q v_min p (L + 1)) := by
  let Φ : ZMod (q ^ L) × Fin (syrPeriodQ q (L + 1)) → ZMod (q ^ (L + 1)) × Fin (syrPeriodQ q (L + 1)) :=
    fun u => ((inv2Q q (L + 1)) ^ (v_min + u.2.val) * qLiftMap q L u.1, u.2)
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨x1, r1⟩ ⟨x2, r2⟩ heq
    simp only [Φ, Prod.mk.injEq] at heq
    rcases heq with ⟨h1, hr⟩
    subst hr
    have hu : IsUnit ((inv2Q q (L + 1)) ^ (v_min + r1.val)) :=
      (⟨inv2Q q (L + 1), 2, inv2Q_mul_two q (L + 1) hq_odd, two_mul_inv2Q q (L + 1) hq_odd⟩ : (ZMod (q ^ (L + 1)))ˣ).isUnit.pow _
    exact Prod.ext (qLiftMap_injective q L (by omega) (hu.mul_left_cancel h1)) rfl
  have hμL := syrLawQV_isProb q v_min p hp0 hp1 L
  have hgf := geomFold_isProb p hp0 hp1 (syrPeriodQ q (L + 1)) (syrPeriodQ_pos q (L + 1) (by omega))
  have hjoint_prob : IsProb (syrJointStepLaw q v_min p L) :=
    pushLaw_isProb Φ _ (prodLaw_isProb _ _ hμL hgf)
  have hfst : pushLaw Prod.fst (syrJointStepLaw q v_min p L) = syrLawQV q v_min p (L + 1) := by
    funext z; unfold syrJointStepLaw; rw [pushLaw_comp]
    conv_rhs => unfold syrLawQV
    rfl
  have hback_nn : 0 ≤ condBackStepEnt q v_min p L := by
    unfold condBackStepEnt entH
    rw [← hfst]
    linarith [finEnt_pushLaw_le Prod.fst (syrJointStepLaw q v_min p L) hjoint_prob]
  have hjoint_ent : finEnt (syrJointStepLaw q v_min p L) =
      entH (q ^ L) (syrLawQV q v_min p L) + finEnt (geomFold p (syrPeriodQ q (L + 1))) := by
    unfold syrJointStepLaw
    rw [finEnt_injective_pushLaw Φ hΦ_inj, finEnt_prodLaw _ _ hμL hgf]; rfl
  have hproj := syrLawQV_projective_step q hq hq_odd v_min p hp0 hp1 L
  have hfib_eq : condFiberEnt q L (L + 1) (Nat.le_succ L) (syrLawQV q v_min p (L + 1)) =
      finEnt (geomFold p (syrPeriodQ q (L + 1))) - condBackStepEnt q v_min p L := by
    unfold condFiberEnt condBackStepEnt
    rw [hproj, hjoint_ent]; ring
  have hkl_eq : condFiberKL q L (L + 1) (Nat.le_succ L) (syrLawQV q v_min p (L + 1)) =
      (Real.log (q : ℝ) - finEnt (geomFold p (syrPeriodQ q (L + 1)))) + condBackStepEnt q v_min p L := by
    unfold condFiberKL
    rw [hfib_eq, Nat.add_sub_cancel_left]; push_cast; ring
  have hlt_geom := finEnt_geomFold_lt_geomH p hp0 hp1 (syrPeriodQ q (L + 1)) (syrPeriodQ_pos q (L + 1) (by omega))
  exact ⟨hback_nn, hfib_eq, hkl_eq, by linarith, by linarith⟩

private lemma syrLawQV_total_ent_lt (q : ℕ) [NeZero q] (hq : 3 ≤ q) (hq_odd : q % 2 = 1)
    (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (L : ℕ) (hL : 1 ≤ L) :
    entH (q ^ L) (syrLawQV q v_min p L) < (L : ℝ) * geomH p ∧
    (L : ℝ) * (Real.log (q : ℝ) - geomH p) < klUnif (q ^ L) (syrLawQV q v_min p L) := by
  have hbound : ∀ n : ℕ, 1 ≤ n → entH (q ^ n) (syrLawQV q v_min p n) < (n : ℝ) * geomH p := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      have hdu := syrLawQV_left_right_ifs_entropy_duality q hq hq_odd v_min p hp0 hp1 k
      have hproj := syrLawQV_projective_step q hq hq_odd v_min p hp0 hp1 k
      have hstep : entH (q ^ (k + 1)) (syrLawQV q v_min p (k + 1)) - entH (q ^ k) (syrLawQV q v_min p k) < geomH p := by
        have := hdu.2.2.2.1; unfold condFiberEnt at this; rwa [hproj] at this
      cases k with
      | zero =>
        have h0 : entH (q ^ 0) (syrLawQV q v_min p 0) = 0 := by
          unfold entH finEnt syrLawQV
          have h1 : ∑ _x : ZMod (q ^ 0), (1 : ℝ) * Real.log 1 = 0 := by simp
          rw [h1, neg_zero]
        push_cast; linarith
      | succ j =>
        have hprev := ih (by omega)
        have hcast : (((j + 1 + 1 : ℕ) : ℝ)) = ((j + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hcast]; linarith
  have h1 := hbound L hL
  refine ⟨h1, ?_⟩
  unfold klUnif
  rw [Nat.cast_pow, Real.log_pow]
  linarith

/-- Exact `L = 1` Syracuse marginal on `ZMod 3` at `p = 1/2`:
`syrLawQV 3 v_min (1/2) 1` puts `2/3` on `2^v_min`, `1/3` on `2^(v_min + 1)`, and `0` on `0`! -/
private lemma syrLawQV_mod3_eval (v_min : ℕ) :
    (v_min % 2 = 0 →
      syrLawQV 3 v_min (1 / 2) 1 0 = 0 ∧
      syrLawQV 3 v_min (1 / 2) 1 1 = 2 / 3 ∧
      syrLawQV 3 v_min (1 / 2) 1 2 = 1 / 3) ∧
    (v_min % 2 = 1 →
      syrLawQV 3 v_min (1 / 2) 1 0 = 0 ∧
      syrLawQV 3 v_min (1 / 2) 1 1 = 1 / 3 ∧
      syrLawQV 3 v_min (1 / 2) 1 2 = 2 / 3) := by
  have hT : syrPeriodQ 3 1 = 2 := by decide
  have h2pow : ∀ n : ℕ, (inv2Q 3 1) ^ n = if n % 2 = 0 then (1 : ZMod (3 ^ 1)) else 2 := by
    intro n
    have hinv : inv2Q 3 1 = (2 : ZMod (3 ^ 1)) := by decide
    rw [hinv]
    induction n with
    | zero => decide
    | succ k ih =>
      rw [pow_succ (2 : ZMod (3 ^ 1)), ih]
      by_cases hk : k % 2 = 0
      · have h1 : (k + 1) % 2 ≠ 0 := by omega
        simp only [hk, h1, ↓reduceIte]; decide
      · have h1 : (k + 1) % 2 = 0 := by omega
        simp only [hk, h1, ↓reduceIte]; decide
  have heval : ∀ z : ZMod 3,
      syrLawQV 3 v_min (1 / 2) 1 z =
        (if (inv2Q 3 1) ^ v_min = z then (2 / 3 : ℝ) else 0) +
        (if (inv2Q 3 1) ^ (v_min + 1) = z then (1 / 3 : ℝ) else 0) := by
    intro z
    conv_lhs => unfold syrLawQV; dsimp only; unfold pushLaw prodLaw; dsimp only; unfold syrLawQV
    rw [Fintype.sum_prod_type]
    have h0 : ∑ x : ZMod (3 ^ 0), ∑ r : Fin (syrPeriodQ 3 1),
          (if inv2Q 3 1 ^ (v_min + r.val) * qLiftMap 3 0 x = z then 1 * geomFold (1 / 2) (syrPeriodQ 3 1) r else 0) =
        ∑ r : Fin (syrPeriodQ 3 1),
          (if inv2Q 3 1 ^ (v_min + r.val) = z then geomFold (1 / 2) (syrPeriodQ 3 1) r else 0) := by
      have huniq : (Finset.univ : Finset (ZMod (3 ^ 0))) = {0} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact zmod_pow_zero_eq_zero 3 x
      rw [huniq, Finset.sum_singleton]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      have hq0 : qLiftMap 3 0 (0 : ZMod (3 ^ 0)) = 1 := by decide
      rw [hq0, mul_one, one_mul]
    rw [h0]; unfold geomFold
    rw [Fin.sum_univ_eq_sum_range (fun r => if inv2Q 3 1 ^ (v_min + r) = z then (1 - (1 - (1 / 2 : ℝ)) ^ syrPeriodQ 3 1)⁻¹ * (1 / 2) * (1 - 1 / 2) ^ r else 0)]
    rw [hT, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [add_zero, pow_zero, pow_one]
    have hc0 : (1 - (1 - (1 / 2 : ℝ)) ^ 2)⁻¹ * (1 / 2) * 1 = 2 / 3 := by norm_num
    have hc1 : (1 - (1 - (1 / 2 : ℝ)) ^ 2)⁻¹ * (1 / 2) * (1 - 1 / 2) = 1 / 3 := by norm_num
    rw [hc0, hc1]
  have hne3 : (1 : ZMod 3) ≠ 0 ∧ (2 : ZMod 3) ≠ 0 ∧ (1 : ZMod 3) ≠ 2 ∧ (2 : ZMod 3) ≠ 1 := by decide
  constructor
  · intro hev
    have h0' : (inv2Q 3 1) ^ v_min = (1 : ZMod 3) := by rw [h2pow]; simp only [hev, ↓reduceIte]
    have h1' : (inv2Q 3 1) ^ (v_min + 1) = (2 : ZMod 3) := by
      have hne : (v_min + 1) % 2 ≠ 0 := by omega
      rw [h2pow]; simp only [hne, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩ <;> (rw [heval, h0', h1']; simp only [hne3.1, hne3.2.1, hne3.2.2.1, hne3.2.2.2, ↓reduceIte]; norm_num)
  · intro hodd
    have h0' : (inv2Q 3 1) ^ v_min = (2 : ZMod 3) := by
      have hne : v_min % 2 ≠ 0 := by omega
      rw [h2pow]; simp only [hne, ↓reduceIte]
    have h1' : (inv2Q 3 1) ^ (v_min + 1) = (1 : ZMod 3) := by
      have hev1 : (v_min + 1) % 2 = 0 := by omega
      rw [h2pow]; simp only [hev1, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩ <;> (rw [heval, h0', h1']; simp only [hne3.1, hne3.2.1, hne3.2.2.1, hne3.2.2.2, ↓reduceIte]; norm_num)

/-- **Exact `mod 3` Ruzsa Skewness Flatness Law (`[MT3]`)**:
Across ALL `v_min : ℕ` (`SHIFT = 0`, `TRUE = 1`, `V ≥ 2 = 2`),
`entRuzsa 3 μ_1 μ_1 - entDoub 3 μ_1 = klUnif 3 (μ_1 * μ_1) - klUnif 3 (μ_1 * μ̃_1) = (4/3) log 2 - (5/9) log 5 = (1/9) log (4096/3125) ∈ (3/100, 31/1000)`! -/
private lemma mod3_ruzsa_skewness_exact (v_min : ℕ) :
    let μ1 := syrLawQV 3 v_min (1 / 2) 1
    entRuzsa 3 μ1 μ1 - entDoub 3 μ1 = (4 / 3 : ℝ) * Real.log 2 - (5 / 9 : ℝ) * Real.log 5 ∧
    klUnif 3 (convAddN 3 μ1 μ1) - klUnif 3 (convSubN 3 μ1 μ1) = (1 / 9 : ℝ) * Real.log (4096 / 3125) ∧
    (4 / 3 : ℝ) * Real.log 2 - (5 / 9 : ℝ) * Real.log 5 = (1 / 9 : ℝ) * Real.log (4096 / 3125) ∧
    (3 / 100 : ℝ) < (1 / 9 : ℝ) * Real.log (4096 / 3125) ∧
    (1 / 9 : ℝ) * Real.log (4096 / 3125) < (31 / 1000 : ℝ) := by
  dsimp only
  let μ1 := syrLawQV 3 v_min (1 / 2) 1
  have hlog_eq : (4 / 3 : ℝ) * Real.log 2 - (5 / 9 : ℝ) * Real.log 5 = (1 / 9 : ℝ) * Real.log (4096 / 3125) := by
    have h4096 : (4096 : ℝ) = (2 : ℝ) ^ (12 : ℕ) := by norm_num
    have h3125 : (3125 : ℝ) = (5 : ℝ) ^ (5 : ℕ) := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num), h4096, h3125, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlo : (3 / 100 : ℝ) < (1 / 9 : ℝ) * Real.log (4096 / 3125) := by
    have hexp : Real.exp (27 / 100 : ℝ) < 4096 / 3125 := by
      have hb := exp_upper_bound4 (x := 27 / 100) (by norm_num) (by norm_num)
      linarith [show (1 : ℝ) + 27 / 100 + (27 / 100) ^ 2 / 2 + (27 / 100) ^ 3 / 6 + (27 / 100) ^ 4 * 5 / 96 < 4096 / 3125 by norm_num]
    have hlog := Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 4096 / 3125) |>.mpr hexp
    linarith
  have hhi : (1 / 9 : ℝ) * Real.log (4096 / 3125) < (31 / 1000 : ℝ) := by
    have hexp : (4096 / 3125 : ℝ) < Real.exp (279 / 1000 : ℝ) := by
      have hb := exp_lower_bound4 (x := 279 / 1000) (by norm_num)
      linarith [show (4096 / 3125 : ℝ) < 1 + 279 / 1000 + (279 / 1000) ^ 2 / 2 + (279 / 1000) ^ 3 / 6 by norm_num]
    have hlog := Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 4096 / 3125) |>.mpr hexp
    linarith
  have hsum3 : ∀ g : ZMod 3 → ℝ, ∑ z : ZMod 3, g z = g 0 + g 1 + g 2 := fun g => by
    have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
    rw [huniv]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide, show (1 : ZMod 3) ≠ 2 by decide,
      or_self, not_false_eq_true]
    ring
  have hdiff_ent : entH 3 (convSubN 3 μ1 μ1) - entH 3 (convAddN 3 μ1 μ1) =
      (4 / 3 : ℝ) * Real.log 2 - (5 / 9 : ℝ) * Real.log 5 := by
    have hμ := syrLawQV_mod3_eval v_min
    have hadd_eval : (convAddN 3 μ1 μ1 0 = 4 / 9 ∧ convAddN 3 μ1 μ1 1 = 1 / 9 ∧ convAddN 3 μ1 μ1 2 = 4 / 9) ∨
        (convAddN 3 μ1 μ1 0 = 4 / 9 ∧ convAddN 3 μ1 μ1 1 = 4 / 9 ∧ convAddN 3 μ1 μ1 2 = 1 / 9) := by
      rcases Nat.mod_two_eq_zero_or_one v_min with hev | hodd
      · left; rcases hμ.1 hev with ⟨m0, m1, m2⟩
        refine ⟨?_, ?_, ?_⟩ <;>
          (unfold convAddN; rw [hsum3];
           simp only [sub_zero, sub_self, show (0 : ZMod 3) - 1 = 2 by decide,
             show (0 : ZMod 3) - 2 = 1 by decide, show (1 : ZMod 3) - 2 = 2 by decide,
             show (2 : ZMod 3) - 1 = 1 by decide];
           dsimp only [μ1]; rw [m0, m1, m2]; norm_num)
      · right; rcases hμ.2 hodd with ⟨m0, m1, m2⟩
        refine ⟨?_, ?_, ?_⟩ <;>
          (unfold convAddN; rw [hsum3];
           simp only [sub_zero, sub_self, show (0 : ZMod 3) - 1 = 2 by decide,
             show (0 : ZMod 3) - 2 = 1 by decide, show (1 : ZMod 3) - 2 = 2 by decide,
             show (2 : ZMod 3) - 1 = 1 by decide];
           dsimp only [μ1]; rw [m0, m1, m2]; norm_num)
    have hsub_eval : convSubN 3 μ1 μ1 0 = 5 / 9 ∧ convSubN 3 μ1 μ1 1 = 2 / 9 ∧ convSubN 3 μ1 μ1 2 = 2 / 9 := by
      rcases Nat.mod_two_eq_zero_or_one v_min with hev | hodd
      · rcases hμ.1 hev with ⟨m0, m1, m2⟩
        refine ⟨?_, ?_, ?_⟩ <;>
          (unfold convSubN; rw [hsum3];
           simp only [sub_zero, sub_self, show (0 : ZMod 3) - 1 = 2 by decide,
             show (0 : ZMod 3) - 2 = 1 by decide, show (1 : ZMod 3) - 2 = 2 by decide,
             show (2 : ZMod 3) - 1 = 1 by decide];
           dsimp only [μ1]; rw [m0, m1, m2]; norm_num)
      · rcases hμ.2 hodd with ⟨m0, m1, m2⟩
        refine ⟨?_, ?_, ?_⟩ <;>
          (unfold convSubN; rw [hsum3];
           simp only [sub_zero, sub_self, show (0 : ZMod 3) - 1 = 2 by decide,
             show (0 : ZMod 3) - 2 = 1 by decide, show (1 : ZMod 3) - 2 = 2 by decide,
             show (2 : ZMod 3) - 1 = 1 by decide];
           dsimp only [μ1]; rw [m0, m1, m2]; norm_num)
    have hHa : entH 3 (convAddN 3 μ1 μ1) = 2 * Real.log 3 - (16 / 9 : ℝ) * Real.log 2 := by
      unfold entH finEnt; rw [hsum3]
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      have h9 : (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) := by norm_num
      rcases hadd_eval with ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩
      · rw [a0, a1, a2, Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
          Real.log_one, h4, h9, Real.log_pow, Real.log_pow]; push_cast; ring
      · rw [a0, a1, a2, Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
          Real.log_one, h4, h9, Real.log_pow, Real.log_pow]; push_cast; ring
    have hHs : entH 3 (convSubN 3 μ1 μ1) = 2 * Real.log 3 - (5 / 9 : ℝ) * Real.log 5 - (4 / 9 : ℝ) * Real.log 2 := by
      unfold entH finEnt; rw [hsum3]
      have h9 : (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [hsub_eval.1, hsub_eval.2.1, hsub_eval.2.2,
        Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
        h9, Real.log_pow]; push_cast; ring
    rw [hHs, hHa]; ring
  have h1 : entRuzsa 3 μ1 μ1 - entDoub 3 μ1 = (4 / 3 : ℝ) * Real.log 2 - (5 / 9 : ℝ) * Real.log 5 := by
    unfold entRuzsa entDoub; linarith
  have h2 : klUnif 3 (convAddN 3 μ1 μ1) - klUnif 3 (convSubN 3 μ1 μ1) = (1 / 9 : ℝ) * Real.log (4096 / 3125) := by
    unfold klUnif; linarith
  exact ⟨h1, h2, hlog_eq, hlo, hhi⟩

/-- **Theorem 3.1 (`[MT3 / MU3A / MV3A]` Exact Projective `q`-Adic Syracuse Walk, Left–Right IFS
Entropy Duality, `mod 3` Ruzsa Flatness Law, & Universal `3x + 1` vs `5x + 1` Permanent
Conditional Fiber-Doubling Deficit)**:
1. **Exact Projective Martingale Consistency (`∀` odd `q ≥ 3, v_min, p ∈ (0, 1), L`)**:
   `projLawQ q L (L + 1) (Nat.le_succ L) (syrLawQV q v_min p (L + 1)) = syrLawQV q v_min p L`;
2. **Exact `[MV3A]` Left–Right IFS Entropy Duality & Every-Level Capacity Cap**:
   `0 ≤ condBackStepEnt q v_min p L`,
   `condFiberEnt q L (L + 1) (Nat.le_succ L) (syrLawQV q v_min p (L + 1)) = finEnt (geomFold p (syrPeriodQ q (L + 1))) - condBackStepEnt q v_min p L < geomH p`, AND
   `Real.log q - geomH p < condFiberKL q L (L + 1) (Nat.le_succ L) (syrLawQV q v_min p (L + 1))`;
3. **Exact `mod 3` Ruzsa Skewness Flatness Law (`[MT3]`, ALL `v_min : ℕ` — `SHIFT / TRUE / V ≥ 2`)**:
   `entRuzsa 3 μ_1 μ_1 - entDoub 3 μ_1 = klUnif 3 (μ_1 * μ_1) - klUnif 3 (μ_1 * μ̃_1) = (4 / 3) * Real.log 2 - (5 / 9) * Real.log 5 = (1 / 9) * Real.log (4096 / 3125) ∈ (3 / 100, 31 / 1000)`
   AND lifts identically to EVERY level `L ≥ 1` via quotient decomposition:
   `klUnif (3 ^ L) (μ_L * μ_L) - klUnif (3 ^ L) (μ_L * μ̃_L) = (1 / 9) * Real.log (4096 / 3125) + (condFiberKL 3 1 L (μ_L * μ_L) - condFiberKL 3 1 L (μ_L * μ̃_L))`;
4. **Sharp `3x + 1` vs `5x + 1` & Universal All-Odd-`q ≥ 5` Permanent Fiber-Doubling Deficit (`[MT3 / MU3A / MV3A]`)**:
   - `geomH (1 / 2) = 2 * Real.log 2`;
   - **`q = 3` is the UNIQUE odd `q ≥ 3` with `Real.log q < geomH (1 / 2)`**:
     `Real.log 3 - geomH (1 / 2) = Real.log (3 / 4) < 0`, while for EVERY odd `q ≥ 5`,
     `223 / 1000 < Real.log (5 / 4) ≤ Real.log q - geomH (1 / 2)`;
   - For EVERY odd `q ≥ 5` (`5x + 1, 7x + 1, ...`), EVERY `v_min`, EVERY `L ≥ 1`, and EVERY `k ≥ 2`:
     - **Every-Level Conditional Fiber KL Floor**: `223 / 1000 < Real.log (5 / 4) < condFiberKL q (L - 1) L (by omega) (syrLawQV q v_min (1 / 2) L)`;
     - **Permanent Per-Level Fiber-Doubling Deficit**: if the convolved fiber reaches `δ`-flatness
       (`condFiberKL q (L - 1) L _ (μ_L * μ_L) ≤ δ`), then `223 / 1000 - δ < fiberDoubDeficit q (L - 1) L _ μ_L`;
     - **Permanent Linear Global `entDoub` Divergence (`∀ k ≥ 2`)**:
       `(223 / 1000) * (L : ℝ) - klUnif (q ^ L) (convPowN (q ^ L) k μ_L) < ((k - 1 : ℕ) : ℝ) * entDoub (q ^ L) μ_L`! -/
theorem exact_projective_syr_walk_ifs_duality_mod3_flatness_and_five_x_plus_one_deficit :
    (∀ (q : ℕ) [NeZero q], 3 ≤ q → q % 2 = 1 → ∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ L : ℕ,
      projLawQ q L (L + 1) (Nat.le_succ L) (syrLawQV q v_min p (L + 1)) = syrLawQV q v_min p L ∧
      0 ≤ condBackStepEnt q v_min p L ∧
      condFiberEnt q L (L + 1) (Nat.le_succ L) (syrLawQV q v_min p (L + 1)) =
        finEnt (geomFold p (syrPeriodQ q (L + 1))) - condBackStepEnt q v_min p L ∧
      condFiberEnt q L (L + 1) (Nat.le_succ L) (syrLawQV q v_min p (L + 1)) < geomH p ∧
      Real.log (q : ℝ) - geomH p < condFiberKL q L (L + 1) (Nat.le_succ L) (syrLawQV q v_min p (L + 1))) ∧
    (∀ (v_min : ℕ),
      entRuzsa 3 (syrLawQV 3 v_min (1 / 2) 1) (syrLawQV 3 v_min (1 / 2) 1) -
          entDoub 3 (syrLawQV 3 v_min (1 / 2) 1) =
        (4 / 3 : ℝ) * Real.log 2 - (5 / 9 : ℝ) * Real.log 5 ∧
      (3 / 100 : ℝ) < (4 / 3 : ℝ) * Real.log 2 - (5 / 9 : ℝ) * Real.log 5 ∧
      (4 / 3 : ℝ) * Real.log 2 - (5 / 9 : ℝ) * Real.log 5 < (31 / 1000 : ℝ) ∧
      ∀ (L : ℕ) (hL : 1 ≤ L),
        let μL := syrLawQV 3 v_min (1 / 2) L
        klUnif (3 ^ L) (convAddN (3 ^ L) μL μL) - klUnif (3 ^ L) (convSubN (3 ^ L) μL μL) =
          ((4 / 3 : ℝ) * Real.log 2 - (5 / 9 : ℝ) * Real.log 5) +
            (condFiberKL 3 1 L hL (convAddN (3 ^ L) μL μL) - condFiberKL 3 1 L hL (convSubN (3 ^ L) μL μL))) ∧
    (geomH (1 / 2) = 2 * Real.log 2 ∧
      Real.log 3 - geomH (1 / 2) < 0 ∧
      (223 / 1000 : ℝ) < Real.log (5 / 4) ∧
      (∀ q : ℕ, 3 ≤ q → q % 2 = 1 → (Real.log (q : ℝ) < geomH (1 / 2) ↔ q = 3))) ∧
    (∀ (q : ℕ) [NeZero q], 5 ≤ q → q % 2 = 1 → ∀ (v_min : ℕ) (L : ℕ), 1 ≤ L →
      let μL := syrLawQV q v_min (1 / 2) L
      (223 / 1000 : ℝ) < condFiberKL q (L - 1) L (Nat.sub_le L 1) μL ∧
      (∀ δ : ℝ, condFiberKL q (L - 1) L (Nat.sub_le L 1) (convAddN (q ^ L) μL μL) ≤ δ →
        (223 / 1000 : ℝ) - δ < fiberDoubDeficit q (L - 1) L (Nat.sub_le L 1) μL) ∧
      (∀ k : ℕ, 2 ≤ k →
        (223 / 1000 : ℝ) * (L : ℝ) - klUnif (q ^ L) (convPowN (q ^ L) k μL) <
          ((k - 1 : ℕ) : ℝ) * entDoub (q ^ L) μL)) := by
  have hgeom_half : geomH (1 / 2) = 2 * Real.log 2 := by
    unfold geomH
    have h1 : (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) := by norm_num
    rw [h1, one_div, Real.log_inv]; ring
  have hlog54 : (223 / 1000 : ℝ) < Real.log (5 / 4) := by
    have hexp : Real.exp (223 / 1000 : ℝ) < 5 / 4 := by
      have hb := exp_upper_bound4 (x := 223 / 1000) (by norm_num) (by norm_num)
      linarith [show (1 : ℝ) + 223 / 1000 + (223 / 1000) ^ 2 / 2 + (223 / 1000) ^ 3 / 6 + (223 / 1000) ^ 4 * 5 / 96 < 5 / 4 by norm_num]
    exact (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 5 / 4)).mpr hexp
  have hlog54_eq : Real.log 5 - geomH (1 / 2) = Real.log (5 / 4) := by
    rw [hgeom_half, Real.log_div (by norm_num) (by norm_num),
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  have hproj_all : ∀ (q : ℕ) [NeZero q], 3 ≤ q → q % 2 = 1 → ∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 →
      ∀ (m L : ℕ) (h : m ≤ L), projLawQ q m L h (syrLawQV q v_min p L) = syrLawQV q v_min p m := by
    intro q _ hq hq_odd v_min p hp0 hp1 m L h
    induction L with
    | zero =>
      have hm0 : m = 0 := by omega
      subst hm0; exact projLawQ_refl q 0 _
    | succ k ih =>
      rcases eq_or_lt_of_le h with rfl | hlt
      · exact projLawQ_refl q (k + 1) _
      · have hmk : m ≤ k := Nat.lt_succ_iff.mp hlt
        rw [← projLawQ_comp q m k (k + 1) hmk (Nat.le_succ k),
          syrLawQV_projective_step q hq hq_odd v_min p hp0 hp1 k]
        exact ih hmk
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q _ hq hq_odd v_min p hp0 hp1 L
    have hdu := syrLawQV_left_right_ifs_entropy_duality q hq hq_odd v_min p hp0 hp1 L
    exact ⟨syrLawQV_projective_step q hq hq_odd v_min p hp0 hp1 L, hdu.1, hdu.2.1, hdu.2.2.2.1, hdu.2.2.2.2⟩
  · intro v_min
    have hm3 := mod3_ruzsa_skewness_exact v_min
    refine ⟨hm3.1, by linarith [hm3.2.2.1, hm3.2.2.2.1], by linarith [hm3.2.2.1, hm3.2.2.2.2], ?_⟩
    intro L hL; dsimp only
    let μL := syrLawQV 3 v_min (1 / 2) L
    have hμL := syrLawQV_isProb 3 v_min (1 / 2) (by norm_num) (by norm_num) L
    have hproj1 : projLawQ 3 1 L hL μL = syrLawQV 3 v_min (1 / 2) 1 :=
      hproj_all 3 (by decide) (by decide) v_min (1 / 2) (by norm_num) (by norm_num) 1 L hL
    have ht2 := exact_conditional_fiber_doubling_chain_rule_and_quotient_kl_telescoping
    have hadd_kl := (ht2.2.1 3 1 L (by decide) hL (convAddN (3 ^ L) μL μL) (convAddN_isProb _ _ _ hμL hμL)).2.2.2
    have hsub_kl := (ht2.2.1 3 1 L (by decide) hL (convSubN (3 ^ L) μL μL) (convSubN_isProb _ _ _ hμL hμL)).2.2.2
    rw [projLawQ_convAddN 3 1 L hL μL μL, hproj1] at hadd_kl
    rw [projLawQ_convSubN 3 1 L hL μL μL, hproj1] at hsub_kl
    have hm1 : klUnif (3 ^ 1) (convAddN (3 ^ 1) (syrLawQV 3 v_min (1 / 2) 1) (syrLawQV 3 v_min (1 / 2) 1)) -
        klUnif (3 ^ 1) (convSubN (3 ^ 1) (syrLawQV 3 v_min (1 / 2) 1) (syrLawQV 3 v_min (1 / 2) 1)) =
        (4 / 3 : ℝ) * Real.log 2 - (5 / 9 : ℝ) * Real.log 5 := by
      have hm1' : klUnif 3 (convAddN 3 (syrLawQV 3 v_min (1 / 2) 1) (syrLawQV 3 v_min (1 / 2) 1)) -
          klUnif 3 (convSubN 3 (syrLawQV 3 v_min (1 / 2) 1) (syrLawQV 3 v_min (1 / 2) 1)) =
          (4 / 3 : ℝ) * Real.log 2 - (5 / 9 : ℝ) * Real.log 5 := by linarith [hm3.2.1, hm3.2.2.1]
      exact hm1'
    linarith
  · refine ⟨hgeom_half, ?_, hlog54, ?_⟩
    · rw [hgeom_half, show (2 : ℝ) * Real.log 2 = Real.log 4 by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring]
      have hlt : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
      linarith
    · intro q hq hq_odd
      rw [hgeom_half, show (2 : ℝ) * Real.log 2 = Real.log 4 by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring]
      constructor
      · intro hlt
        by_contra hne
        have hq5 : 5 ≤ q := by omega
        have hge : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 4 ≤ q)
        have hlog_ge : Real.log 4 ≤ Real.log (q : ℝ) := Real.log_le_log (by norm_num) hge
        linarith
      · rintro rfl; exact Real.log_lt_log (by norm_num) (by norm_num)
  · intro q _ hq hq_odd v_min L hL; dsimp only
    let μL := syrLawQV q v_min (1 / 2) L
    have hμL := syrLawQV_isProb q v_min (1 / 2) (by norm_num) (by norm_num) L
    have hlogq_ge : Real.log 5 ≤ Real.log (q : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hq)
    have hgap_q : (223 / 1000 : ℝ) < Real.log (q : ℝ) - geomH (1 / 2) := by linarith
    have hfib_gt : (223 / 1000 : ℝ) < condFiberKL q (L - 1) L (Nat.sub_le L 1) μL := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0) with ⟨m, rfl⟩
      have hdu := syrLawQV_left_right_ifs_entropy_duality q (by omega) hq_odd v_min (1 / 2) (by norm_num) (by norm_num) m
      exact lt_trans hgap_q hdu.2.2.2.2
    refine ⟨hfib_gt, ?_, ?_⟩
    · intro δ hδ
      have hdef := (exact_conditional_fiber_doubling_chain_rule_and_quotient_kl_telescoping.2.2.2
        q (L - 1) L (Nat.sub_le L 1) μL hμL).2.1
      linarith
    · intro k hk
      have htot := (syrLawQV_total_ent_lt q (by omega) hq_odd v_min (1 / 2) (by norm_num) (by norm_num) L hL).2
      have hpl := (entropic_ruzsa_triangle_data_processing_and_k_fold_plunnecke_calculus.2.2.2.2
        (q ^ L) k (by omega) μL hμL).2
      have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
      have hmul := mul_lt_mul_of_pos_left hgap_q hLpos
      linarith


/-!
## Section 4: `[MV3A / MT3 / MP3A]` Exact `k`-Step Garsia–Shannon Duality, Additive Energy &
## All-`k` Fourier–Rényi-2 Bridge, & Exact `L = 2` (`ZMod 9`) `L^2`/`E_+`/`K` Blindness vs
## Strict Entropic-Doubling / Ruzsa Separation (`TRUE` vs `SHIFT`)
-/

/-- Single affine Syracuse step `(a, b) ↦ (2^{-v} a, 2^{-v} (q b + 1))` on `ZMod (q ^ N) × ZMod (q ^ N)`. -/
def affStepQ (q N v : ℕ) (ab : ZMod (q ^ N) × ZMod (q ^ N)) : ZMod (q ^ N) × ZMod (q ^ N) :=
  ((inv2Q q N) ^ v * ab.1, (inv2Q q N) ^ v * ((q : ZMod (q ^ N)) * ab.2 + 1))

/-- Exact `k`-step folded-geometric affine Garsia law on `ZMod (q ^ N) × ZMod (q ^ N)` (`[MV3A]`). -/
noncomputable def syrKStepLaw (q : ℕ) [NeZero q] (v_min : ℕ) (p : ℝ) (N : ℕ) :
    ℕ → ZMod (q ^ N) × ZMod (q ^ N) → ℝ
  | 0 => fun u => if u = (1, 0) then 1 else 0
  | k + 1 =>
    pushLaw (fun w : (ZMod (q ^ N) × ZMod (q ^ N)) × Fin (syrPeriodQ q N) =>
      affStepQ q N (v_min + w.2.val) w.1)
      (prodLaw (syrKStepLaw q v_min p N k) (geomFold p (syrPeriodQ q N)))

/-- Exact joint law of `(X_{L+k}, (A_k, B_k))` generated by applying `k` independent Syracuse
steps (`syrKStepLaw`) to `syrLawQV q v_min p L`. -/
noncomputable def syrKStepJointLaw (q : ℕ) [NeZero q] (v_min : ℕ) (p : ℝ) (L k : ℕ) :
    ZMod (q ^ (L + k)) × (ZMod (q ^ (L + k)) × ZMod (q ^ (L + k))) → ℝ :=
  pushLaw (fun u : ZMod (q ^ L) × (ZMod (q ^ (L + k)) × ZMod (q ^ (L + k))) =>
    (u.2.1 * ((q ^ k * u.1.val : ℕ) : ZMod (q ^ (L + k))) + u.2.2, u.2))
    (prodLaw (syrLawQV q v_min p L) (syrKStepLaw q v_min p (L + k) k))

/-- Exact `[MV3A]` `k`-step backward Garsia-map uncertainty `H((A_k, B_k) | X_{L+k})`. -/
noncomputable def condBackGarsiaEnt (q : ℕ) [NeZero q] (v_min : ℕ) (p : ℝ) (L k : ℕ) : ℝ :=
  finEnt (syrKStepJointLaw q v_min p L k) - entH (q ^ (L + k)) (syrLawQV q v_min p (L + k))

/-- Pure-`ℝ` cosine Fourier transform on `ZMod N`: `Re μ̂(ξ) = ∑_x μ(x) cos(2π ξ x / N)`. -/
noncomputable def dftCosN (N : ℕ) [NeZero N] (μ : ZMod N → ℝ) (ξ : ZMod N) : ℝ :=
  ∑ x : ZMod N, μ x * Real.cos (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (N : ℝ))

/-- Pure-`ℝ` sine Fourier transform on `ZMod N`: `Im μ̂(ξ) = ∑_x μ(x) sin(2π ξ x / N)`. -/
noncomputable def dftSinN (N : ℕ) [NeZero N] (μ : ZMod N → ℝ) (ξ : ZMod N) : ℝ :=
  ∑ x : ZMod N, μ x * Real.sin (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (N : ℝ))

/-- Pure-`ℝ` squared Fourier magnitude `|μ̂(ξ)|^2` on `ZMod N`. -/
noncomputable def dftMagSqN (N : ℕ) [NeZero N] (μ : ZMod N → ℝ) (ξ : ZMod N) : ℝ :=
  (dftCosN N μ ξ) ^ 2 + (dftSinN N μ ξ) ^ 2

/-- Exact `L^2` collision mass `∑_x μ(x)^2` on `ZMod N`. -/
def l2Mass (N : ℕ) [NeZero N] (μ : ZMod N → ℝ) : ℝ :=
  ∑ x : ZMod N, (μ x) ^ 2

/-- Exact additive energy `E_+(μ) = ∑_{a, b, c} μ(a) μ(b) μ(c) μ(a + b - c)` on `ZMod N`. -/
def addEnergy (N : ℕ) [NeZero N] (μ : ZMod N → ℝ) : ℝ :=
  ∑ a : ZMod N, ∑ b : ZMod N, ∑ c : ZMod N, μ a * μ b * μ c * μ (a + b - c)

/-- Exact Ruzsa–Cauchy–Schwarz doubling ratio `K(μ) = (∑ μ^2) / E_+(μ)` on `ZMod N`. -/
noncomputable def ruzsaK (N : ℕ) [NeZero N] (μ : ZMod N → ℝ) : ℝ :=
  l2Mass N μ / addEnergy N μ

private lemma syrKStepLaw_isProb_and_unit (q : ℕ) [NeZero q] (hq : 3 ≤ q) (hq_odd : q % 2 = 1)
    (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (N k : ℕ) :
    IsProb (syrKStepLaw q v_min p N k) ∧
    ∀ ab : ZMod (q ^ N) × ZMod (q ^ N), syrKStepLaw q v_min p N k ab ≠ 0 → IsUnit ab.1 := by
  have hu2 : IsUnit (inv2Q q N) :=
    ⟨⟨inv2Q q N, 2, inv2Q_mul_two q N hq_odd, two_mul_inv2Q q N hq_odd⟩, rfl⟩
  induction k with
  | zero =>
    refine ⟨⟨fun u => by unfold syrKStepLaw; split_ifs <;> norm_num, ?_⟩, ?_⟩
    · unfold syrKStepLaw; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · intro ab hne; unfold syrKStepLaw at hne
      have hab : ab = (1, 0) := by by_contra h; simp [h] at hne
      rw [hab]; exact isUnit_one
  | succ m ih =>
    have hgf := geomFold_isProb p hp0 hp1 (syrPeriodQ q N) (syrPeriodQ_pos q N (by omega))
    refine ⟨pushLaw_isProb _ _ (prodLaw_isProb _ _ ih.1 hgf), ?_⟩
    intro ab hne
    unfold syrKStepLaw pushLaw prodLaw at hne
    by_contra hnotu
    apply hne
    refine Finset.sum_eq_zero (fun w _ => ?_)
    by_cases heq : affStepQ q N (v_min + w.2.val) w.1 = ab
    · by_cases hw0 : syrKStepLaw q v_min p N m w.1 = 0
      · simp [heq, hw0]
      · exfalso; apply hnotu
        have hu1 := ih.2 w.1 hw0
        have ha_eq : (inv2Q q N) ^ (v_min + w.2.val) * w.1.1 = ab.1 := congrArg Prod.fst heq
        rw [← ha_eq]; exact (hu2.pow _).mul hu1
    · simp [heq]

private lemma projHomQ_syrKStepLaw (q : ℕ) [NeZero q] (hq : 3 ≤ q) (hq_odd : q % 2 = 1)
    (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (N : ℕ) (hN : 1 ≤ N) (k : ℕ) :
    pushLaw (fun ab : ZMod (q ^ (N + 1)) × ZMod (q ^ (N + 1)) =>
        (projHomQ q N (N + 1) (Nat.le_succ N) ab.1, projHomQ q N (N + 1) (Nat.le_succ N) ab.2))
      (syrKStepLaw q v_min p (N + 1) k) = syrKStepLaw q v_min p N k := by
  let π := projHomQ q N (N + 1) (Nat.le_succ N)
  let π2 : ZMod (q ^ (N + 1)) × ZMod (q ^ (N + 1)) → ZMod (q ^ N) × ZMod (q ^ N) := fun ab => (π ab.1, π ab.2)
  induction k with
  | zero =>
    funext u; unfold pushLaw syrKStepLaw
    have hpt : ∀ ab : ZMod (q ^ (N + 1)) × ZMod (q ^ (N + 1)),
        (if π2 ab = u then (if ab = (1, 0) then (1 : ℝ) else 0) else 0) =
        if ab = (1, 0) then (if (1, 0) = u then 1 else 0) else 0 := fun ab => by
      by_cases h1 : ab = (1, 0)
      · subst h1; simp [π2, π, map_one, map_zero]
      · simp [h1]
    rw [Finset.sum_congr rfl (fun ab _ => hpt ab)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hu : u = (1, 0)
    · simp [hu]
    · have hu' : ((1 : ZMod (q ^ N)), (0 : ZMod (q ^ N))) ≠ u := Ne.symm hu
      simp [hu, hu']
  | succ m ih =>
    funext u
    conv_lhs => unfold syrKStepLaw
    rw [pushLaw_comp]
    let T1 := syrPeriodQ q N
    let T2 := syrPeriodQ q (N + 1)
    have hT1_pos : 1 ≤ T1 := syrPeriodQ_pos q N (by omega)
    have hT2_eq : T2 = q * T1 := syrPeriodQ_succ q N hN
    have hmap : ∀ (ab : ZMod (q ^ (N + 1)) × ZMod (q ^ (N + 1))) (r : Fin T2),
        π2 (affStepQ q (N + 1) (v_min + r.val) ab) =
        affStepQ q N (v_min + r.val % T1) (π2 ab) := by
      intro ab r
      have hpow : π ((inv2Q q (N + 1)) ^ (v_min + r.val)) = (inv2Q q N) ^ (v_min + r.val % T1) := by
        rw [map_pow, projHomQ_inv2Q q N (N + 1) (Nat.le_succ N) hq_odd]
        have hdm : r.val = T1 * (r.val / T1) + r.val % T1 := (Nat.div_add_mod r.val T1).symm
        have hsplit : v_min + r.val = T1 * (r.val / T1) + (v_min + r.val % T1) := by omega
        rw [hsplit, pow_add (inv2Q q N), pow_mul, inv2Q_pow_syrPeriodQ q N hq_odd, one_pow, one_mul]
      ext <;> simp only [π2, affStepQ, map_mul, map_add, map_one, map_natCast, hpow]
    unfold pushLaw prodLaw; rw [Fintype.sum_prod_type]
    have hL1 : ∀ ab : ZMod (q ^ (N + 1)) × ZMod (q ^ (N + 1)),
        (∑ r : Fin T2,
          if π2 (affStepQ q (N + 1) (v_min + r.val) ab) = u
          then syrKStepLaw q v_min p (N + 1) m ab * geomFold p T2 r else 0) =
        syrKStepLaw q v_min p (N + 1) m ab *
          ∑ a : Fin T1, if affStepQ q N (v_min + a.val) (π2 ab) = u then geomFold p T1 a else 0 := fun ab => by
      have hgrp : ∀ r : Fin T2,
          (if π2 (affStepQ q (N + 1) (v_min + r.val) ab) = u
           then syrKStepLaw q v_min p (N + 1) m ab * geomFold p T2 r else 0) =
          ∑ a : Fin T1,
            if r.val % T1 = a.val then
              (if affStepQ q N (v_min + a.val) (π2 ab) = u
               then syrKStepLaw q v_min p (N + 1) m ab * geomFold p T2 r else 0)
            else 0 := fun r => by
        rw [hmap ab r]
        let a0 : Fin T1 := ⟨r.val % T1, Nat.mod_lt r.val hT1_pos⟩
        have hpt : ∀ a : Fin T1,
            (if r.val % T1 = a.val then
              (if affStepQ q N (v_min + a.val) (π2 ab) = u
               then syrKStepLaw q v_min p (N + 1) m ab * geomFold p T2 r else 0)
             else 0) =
            if a = a0 then
              (if affStepQ q N (v_min + r.val % T1) (π2 ab) = u
               then syrKStepLaw q v_min p (N + 1) m ab * geomFold p T2 r else 0)
            else 0 := fun a => by
          by_cases ha : a = a0
          · subst ha; simp [a0]
          · have hne : r.val % T1 ≠ a.val := fun hv => ha (Fin.ext hv.symm)
            simp [ha, hne]
        rw [Finset.sum_congr rfl (fun a _ => hpt a)]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [Finset.sum_congr rfl (fun r _ => hgrp r), Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      by_cases hu' : affStepQ q N (v_min + a.val) (π2 ab) = u
      · simp only [hu', ↓reduceIte]
        have hpull : (∑ r : Fin T2, if r.val % T1 = a.val then syrKStepLaw q v_min p (N + 1) m ab * geomFold p T2 r else 0) =
            syrKStepLaw q v_min p (N + 1) m ab * ∑ r : Fin T2, if r.val % T1 = a.val then geomFold p T2 r else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => by split_ifs <;> ring)
        rw [hpull]; congr 1
        exact geomFold_mod_collapse_eq p hp0 hp1 q T1 T2 (by omega) hT1_pos hT2_eq a
      · simp [hu']
    dsimp only [Function.comp_apply]
    rw [Finset.sum_congr rfl (fun ab _ => hL1 ab)]
    have hgrpx : ∀ ab : ZMod (q ^ (N + 1)) × ZMod (q ^ (N + 1)),
        syrKStepLaw q v_min p (N + 1) m ab *
          (∑ a : Fin T1, if affStepQ q N (v_min + a.val) (π2 ab) = u then geomFold p T1 a else 0) =
        ∑ y : ZMod (q ^ N) × ZMod (q ^ N),
          (if π2 ab = y then syrKStepLaw q v_min p (N + 1) m ab else 0) *
            (∑ a : Fin T1, if affStepQ q N (v_min + a.val) y = u then geomFold p T1 a else 0) := fun ab => by
      have hpt : ∀ y : ZMod (q ^ N) × ZMod (q ^ N),
          (if π2 ab = y then syrKStepLaw q v_min p (N + 1) m ab else 0) *
            (∑ a : Fin T1, if affStepQ q N (v_min + a.val) y = u then geomFold p T1 a else 0) =
          if π2 ab = y then
            syrKStepLaw q v_min p (N + 1) m ab *
              (∑ a : Fin T1, if affStepQ q N (v_min + a.val) (π2 ab) = u then geomFold p T1 a else 0)
          else 0 := fun y => by
        by_cases hy : π2 ab = y
        · subst hy; simp
        · simp [hy]
      rw [Finset.sum_congr rfl (fun y _ => hpt y)]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_congr rfl (fun ab _ => hgrpx ab), Finset.sum_comm]
    have hRHS_eq : ∀ y : ZMod (q ^ N) × ZMod (q ^ N),
        (∑ ab : ZMod (q ^ (N + 1)) × ZMod (q ^ (N + 1)),
          (if π2 ab = y then syrKStepLaw q v_min p (N + 1) m ab else 0) *
            (∑ a : Fin T1, if affStepQ q N (v_min + a.val) y = u then geomFold p T1 a else 0)) =
        ∑ a : Fin T1, if affStepQ q N (v_min + a.val) y = u then syrKStepLaw q v_min p N m y * geomFold p T1 a else 0 := fun y => by
      rw [← Finset.sum_mul]
      have hfib : (∑ ab : ZMod (q ^ (N + 1)) × ZMod (q ^ (N + 1)), if π2 ab = y then syrKStepLaw q v_min p (N + 1) m ab else 0) =
          syrKStepLaw q v_min p N m y := congrFun ih y
      rw [hfib, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => by split_ifs <;> ring)
    rw [Finset.sum_congr rfl (fun y _ => hRHS_eq y)]
    conv_rhs => unfold syrKStepLaw pushLaw prodLaw; rw [Fintype.sum_prod_type]

/-- Exact marginal of `syrKStepJointLaw` onto the first coordinate is `syrLawQV q v_min p (L + k)`. -/
private lemma syrKStepJointLaw_fst_eq (q : ℕ) [NeZero q] (hq : 3 ≤ q) (hq_odd : q % 2 = 1)
    (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (L k : ℕ) (hLk : 1 ≤ L + k) :
    pushLaw Prod.fst (syrKStepJointLaw q v_min p L k) = syrLawQV q v_min p (L + k) := by
  induction k with
  | zero =>
    funext z; unfold syrKStepJointLaw syrKStepLaw; rw [pushLaw_comp]
    unfold pushLaw prodLaw; rw [Fintype.sum_prod_type]
    have hpt : ∀ x : ZMod (q ^ L),
        (∑ ab : ZMod (q ^ (L + 0)) × ZMod (q ^ (L + 0)),
          if ab.1 * ((q ^ 0 * x.val : ℕ) : ZMod (q ^ (L + 0))) + ab.2 = z
          then syrLawQV q v_min p L x * (if ab = (1, 0) then 1 else 0) else 0) =
        if x = z then syrLawQV q v_min p L x else 0 := fun x => by
      have h1 : ∀ ab : ZMod (q ^ (L + 0)) × ZMod (q ^ (L + 0)),
          (if ab.1 * ((q ^ 0 * x.val : ℕ) : ZMod (q ^ (L + 0))) + ab.2 = z
           then syrLawQV q v_min p L x * (if ab = (1, 0) then 1 else 0) else 0) =
          if ab = (1, 0) then (if x = z then syrLawQV q v_min p L x else 0) else 0 := fun ab => by
        by_cases hab : ab = (1, 0)
        · subst hab; simp only [↓reduceIte, mul_one, pow_zero, one_mul, add_zero, ZMod.natCast_zmod_val]
        · simp [hab]
      rw [Finset.sum_congr rfl (fun ab _ => h1 ab)]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    dsimp only [Function.comp_apply]
    rw [Finset.sum_congr rfl (fun x _ => hpt x)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  | succ m ih =>
    -- Case split: L + m = 0 (so L = 0, m = 0) vs L + m ≥ 1
    by_cases hLm0 : L + m = 0
    · have hL0 : L = 0 := by omega
      have hm0 : m = 0 := by omega
      subst hL0; subst hm0
      funext z; unfold syrKStepJointLaw; rw [pushLaw_comp]
      change pushLaw (fun u : ZMod (q ^ 0) × (ZMod (q ^ 1) × ZMod (q ^ 1)) =>
          u.2.1 * ((q ^ 1 * u.1.val : ℕ) : ZMod (q ^ 1)) + u.2.2)
          (prodLaw (syrLawQV q v_min p 0) (syrKStepLaw q v_min p 1 1)) z = syrLawQV q v_min p 1 z
      conv_lhs => unfold pushLaw prodLaw; dsimp only; unfold syrLawQV; rw [Fintype.sum_prod_type]
      conv_rhs => unfold syrLawQV; dsimp only; unfold pushLaw prodLaw; dsimp only; unfold syrLawQV; rw [Fintype.sum_prod_type]
      have huniq : (Finset.univ : Finset (ZMod (q ^ 0))) = {0} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact zmod_pow_zero_eq_zero q x
      rw [huniq, Finset.sum_singleton, Finset.sum_singleton]
      conv_lhs => arg 2; ext ab; arg 2; arg 2; unfold syrKStepLaw pushLaw prodLaw; dsimp only; unfold syrKStepLaw
      have hL_eval : ∀ ab : ZMod (q ^ 1) × ZMod (q ^ 1),
          (if ab.1 * ((q ^ 1 * (0 : ZMod (q ^ 0)).val : ℕ) : ZMod (q ^ 1)) + ab.2 = z
           then (1 : ℝ) * (∑ w : (ZMod (q ^ 1) × ZMod (q ^ 1)) × Fin (syrPeriodQ q 1),
             if affStepQ q 1 (v_min + w.2.val) w.1 = ab
             then (if w.1 = (1, 0) then (1 : ℝ) else 0) * geomFold p (syrPeriodQ q 1) w.2 else 0) else 0) =
          ∑ r : Fin (syrPeriodQ q 1),
            if ab = affStepQ q 1 (v_min + r.val) (1, 0) then
              (if ab.2 = z then geomFold p (syrPeriodQ q 1) r else 0)
            else 0 := fun ab => by
        rw [Fintype.sum_prod_type]
        have h1 : ∀ y : ZMod (q ^ 1) × ZMod (q ^ 1),
            (∑ r : Fin (syrPeriodQ q 1),
              if affStepQ q 1 (v_min + r.val) y = ab
              then (if y = (1, 0) then (1 : ℝ) else 0) * geomFold p (syrPeriodQ q 1) r else 0) =
            if y = (1, 0) then ∑ r : Fin (syrPeriodQ q 1),
              if affStepQ q 1 (v_min + r.val) (1, 0) = ab then geomFold p (syrPeriodQ q 1) r else 0 else 0 := fun y => by
          by_cases hy : y = (1, 0)
          · subst hy; simp
          · simp [hy]
        rw [Finset.sum_congr rfl (fun y _ => h1 y)]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        simp only [ZMod.val_zero, mul_zero, Nat.cast_zero, zero_add, one_mul]
        by_cases hbz : ab.2 = z
        · simp only [hbz, ↓reduceIte]
          refine Finset.sum_congr rfl (fun r _ => ?_)
          by_cases heq : ab = affStepQ q 1 (v_min + r.val) (1, 0)
          · rw [heq]
          · have hne : affStepQ q 1 (v_min + r.val) (1, 0) ≠ ab := Ne.symm heq
            simp only [heq, hne, ↓reduceIte]
        · simp [hbz]
      rw [Finset.sum_congr rfl (fun ab _ => hL_eval ab), Finset.sum_comm]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, affStepQ, mul_zero, zero_add, mul_one, one_mul]
      have hq0 : qLiftMap q 0 (0 : ZMod (q ^ 0)) = 1 := by
        unfold qLiftMap; simp only [ZMod.val_zero, mul_zero, zero_add, Nat.cast_one]
      rw [hq0, mul_one]
    · have hLm1 : 1 ≤ L + m := by omega
      have hih := ih hLm1
      funext z
      unfold syrKStepJointLaw; rw [pushLaw_comp]
      change pushLaw (fun u : ZMod (q ^ L) × (ZMod (q ^ (L + m + 1)) × ZMod (q ^ (L + m + 1))) =>
          u.2.1 * ((q ^ (m + 1) * u.1.val : ℕ) : ZMod (q ^ (L + m + 1))) + u.2.2)
          (prodLaw (syrLawQV q v_min p L) (syrKStepLaw q v_min p (L + m + 1) (m + 1))) z =
        syrLawQV q v_min p (L + m + 1) z
      let N := L + m
      let π := projHomQ q N (N + 1) (Nat.le_succ N)
      -- Expand syrKStepLaw ... (m + 1) in terms of step m and r : Fin (syrPeriodQ q (N + 1))
      have hstep_alg : ∀ (x : ZMod (q ^ L)) (ab : ZMod (q ^ (N + 1)) × ZMod (q ^ (N + 1))) (r : Fin (syrPeriodQ q (N + 1))),
          (affStepQ q (N + 1) (v_min + r.val) ab).1 * ((q ^ (m + 1) * x.val : ℕ) : ZMod (q ^ (N + 1))) +
            (affStepQ q (N + 1) (v_min + r.val) ab).2 =
          (inv2Q q (N + 1)) ^ (v_min + r.val) *
            qLiftMap q N (π ab.1 * ((q ^ m * x.val : ℕ) : ZMod (q ^ N)) + π ab.2) := by
        intro x ab r
        dsimp only [affStepQ]
        have hqmul : (q : ZMod (q ^ (N + 1))) * (ab.1 * ((q ^ m * x.val : ℕ) : ZMod (q ^ (N + 1))) + ab.2) + 1 =
            qLiftMap q N (π ab.1 * ((q ^ m * x.val : ℕ) : ZMod (q ^ N)) + π ab.2) := by
          let w : ZMod (q ^ (N + 1)) := ab.1 * ((q ^ m * x.val : ℕ) : ZMod (q ^ (N + 1))) + ab.2
          have hπw : π w = π ab.1 * ((q ^ m * x.val : ℕ) : ZMod (q ^ N)) + π ab.2 := by
            dsimp only [w]; rw [map_add, map_mul, map_natCast]
          rw [← hπw]; unfold qLiftMap
          have hmod : (π w).val = w.val % q ^ N := by
            dsimp only [π]; unfold projHomQ
            conv_lhs => rw [← ZMod.natCast_zmod_val w]; rw [map_natCast, ZMod.val_natCast]
          rw [hmod]
          have hdm : w.val = q ^ N * (w.val / q ^ N) + w.val % q ^ N := (Nat.div_add_mod w.val (q ^ N)).symm
          have hnat : q * w.val + 1 = q ^ (N + 1) * (w.val / q ^ N) + (q * (w.val % q ^ N) + 1) := by
            have h3 : q ^ (N + 1) = q * q ^ N := pow_succ' q N
            have h1 : q * w.val + 1 = q * (q ^ N * (w.val / q ^ N) + w.val % q ^ N) + 1 := by rw [← hdm]
            have h2 : q * (q ^ N * (w.val / q ^ N) + w.val % q ^ N) + 1 =
                (q * q ^ N) * (w.val / q ^ N) + (q * (w.val % q ^ N) + 1) := by ring
            rw [h1, h2, ← h3]
          have hw_eq : (q : ZMod (q ^ (N + 1))) * w + 1 = ((q * w.val + 1 : ℕ) : ZMod (q ^ (N + 1))) := by
            rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_one]
          rw [hw_eq, hnat, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
        rw [← hqmul]
        have hqm1 : ((q ^ (m + 1) * x.val : ℕ) : ZMod (q ^ (N + 1))) =
            (q : ZMod (q ^ (N + 1))) * ((q ^ m * x.val : ℕ) : ZMod (q ^ (N + 1))) := by
          rw [pow_succ' q m, mul_assoc]; push_cast; rfl
        rw [hqm1]; ring
      have hpush_m : ∀ y : ZMod (q ^ N),
          pushLaw Prod.fst (syrKStepJointLaw q v_min p L m) y =
          ∑ x : ZMod (q ^ L), ∑ ab0 : ZMod (q ^ N) × ZMod (q ^ N),
            if ab0.1 * ((q ^ m * x.val : ℕ) : ZMod (q ^ N)) + ab0.2 = y
            then syrLawQV q v_min p L x * syrKStepLaw q v_min p N m ab0 else 0 := fun y => by
        unfold syrKStepJointLaw; rw [pushLaw_comp]
        unfold pushLaw prodLaw; rw [Fintype.sum_prod_type]; rfl
      -- Unroll LHS pushLaw over x, ab', and r
      have hLHS : pushLaw (fun u : ZMod (q ^ L) × (ZMod (q ^ (N + 1)) × ZMod (q ^ (N + 1))) =>
            u.2.1 * ((q ^ (m + 1) * u.1.val : ℕ) : ZMod (q ^ (N + 1))) + u.2.2)
            (prodLaw (syrLawQV q v_min p L) (syrKStepLaw q v_min p (N + 1) (m + 1))) z =
          ∑ r : Fin (syrPeriodQ q (N + 1)),
            (∑ y : ZMod (q ^ N),
              if (inv2Q q (N + 1)) ^ (v_min + r.val) * qLiftMap q N y = z
              then pushLaw Prod.fst (syrKStepJointLaw q v_min p L m) y * geomFold p (syrPeriodQ q (N + 1)) r else 0) := by
        conv_lhs => unfold pushLaw prodLaw
        conv_lhs => arg 2; ext u; arg 2; unfold syrKStepLaw pushLaw prodLaw
        rw [Fintype.sum_prod_type]
        -- Expand sum over u.2 = ab_new using delta affStepQ = ab_new
        have hcoll : ∀ x : ZMod (q ^ L),
            (∑ ab_new : ZMod (q ^ (N + 1)) × ZMod (q ^ (N + 1)),
              if ab_new.1 * ((q ^ (m + 1) * x.val : ℕ) : ZMod (q ^ (N + 1))) + ab_new.2 = z
              then syrLawQV q v_min p L x *
                (∑ w : (ZMod (q ^ (N + 1)) × ZMod (q ^ (N + 1))) × Fin (syrPeriodQ q (N + 1)),
                  if affStepQ q (N + 1) (v_min + w.2.val) w.1 = ab_new
                  then syrKStepLaw q v_min p (N + 1) m w.1 * geomFold p (syrPeriodQ q (N + 1)) w.2 else 0)
              else 0) =
            ∑ r : Fin (syrPeriodQ q (N + 1)),
              ∑ ab : ZMod (q ^ (N + 1)) × ZMod (q ^ (N + 1)),
                if (inv2Q q (N + 1)) ^ (v_min + r.val) *
                    qLiftMap q N (π ab.1 * ((q ^ m * x.val : ℕ) : ZMod (q ^ N)) + π ab.2) = z
                then syrLawQV q v_min p L x * syrKStepLaw q v_min p (N + 1) m ab * geomFold p (syrPeriodQ q (N + 1)) r
                else 0 := fun x => by
          have h1 : ∀ ab_new : ZMod (q ^ (N + 1)) × ZMod (q ^ (N + 1)),
              (if ab_new.1 * ((q ^ (m + 1) * x.val : ℕ) : ZMod (q ^ (N + 1))) + ab_new.2 = z
               then syrLawQV q v_min p L x *
                 (∑ w : (ZMod (q ^ (N + 1)) × ZMod (q ^ (N + 1))) × Fin (syrPeriodQ q (N + 1)),
                   if affStepQ q (N + 1) (v_min + w.2.val) w.1 = ab_new
                   then syrKStepLaw q v_min p (N + 1) m w.1 * geomFold p (syrPeriodQ q (N + 1)) w.2 else 0)
               else 0) =
              ∑ w : (ZMod (q ^ (N + 1)) × ZMod (q ^ (N + 1))) × Fin (syrPeriodQ q (N + 1)),
                if affStepQ q (N + 1) (v_min + w.2.val) w.1 = ab_new then
                  (if ab_new.1 * ((q ^ (m + 1) * x.val : ℕ) : ZMod (q ^ (N + 1))) + ab_new.2 = z
                   then syrLawQV q v_min p L x * syrKStepLaw q v_min p (N + 1) m w.1 * geomFold p (syrPeriodQ q (N + 1)) w.2
                   else 0)
                else 0 := fun ab_new => by
            by_cases hcond : ab_new.1 * ((q ^ (m + 1) * x.val : ℕ) : ZMod (q ^ (N + 1))) + ab_new.2 = z
            · simp only [hcond, ↓reduceIte, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun w _ => by split_ifs <;> ring)
            · simp only [hcond, ↓reduceIte, ite_self, Finset.sum_const_zero]
          rw [Finset.sum_congr rfl (fun ab_new _ => h1 ab_new), Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun ab _ => ?_))
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hstep_alg x ab r]
        rw [Finset.sum_congr rfl (fun x _ => hcoll x), Finset.sum_comm]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        -- Collapse ab via projHomQ_syrKStepLaw to ab_low : ZMod (q ^ N) × ZMod (q ^ N), then group by y
        have hprojK := projHomQ_syrKStepLaw q hq hq_odd v_min p hp0 hp1 N hLm1 m
        have hcollapse_ab : ∀ x : ZMod (q ^ L),
            (∑ ab : ZMod (q ^ (N + 1)) × ZMod (q ^ (N + 1)),
              if (inv2Q q (N + 1)) ^ (v_min + r.val) *
                  qLiftMap q N (π ab.1 * ((q ^ m * x.val : ℕ) : ZMod (q ^ N)) + π ab.2) = z
              then syrLawQV q v_min p L x * syrKStepLaw q v_min p (N + 1) m ab * geomFold p (syrPeriodQ q (N + 1)) r
              else 0) =
            ∑ ab0 : ZMod (q ^ N) × ZMod (q ^ N),
              if (inv2Q q (N + 1)) ^ (v_min + r.val) *
                  qLiftMap q N (ab0.1 * ((q ^ m * x.val : ℕ) : ZMod (q ^ N)) + ab0.2) = z
              then syrLawQV q v_min p L x * syrKStepLaw q v_min p N m ab0 * geomFold p (syrPeriodQ q (N + 1)) r
              else 0 := fun x => by
          have hgrp : ∀ ab : ZMod (q ^ (N + 1)) × ZMod (q ^ (N + 1)),
              (if (inv2Q q (N + 1)) ^ (v_min + r.val) *
                  qLiftMap q N (π ab.1 * ((q ^ m * x.val : ℕ) : ZMod (q ^ N)) + π ab.2) = z
               then syrLawQV q v_min p L x * syrKStepLaw q v_min p (N + 1) m ab * geomFold p (syrPeriodQ q (N + 1)) r
               else 0) =
              ∑ ab0 : ZMod (q ^ N) × ZMod (q ^ N),
                if (π ab.1, π ab.2) = ab0 then
                  (if (inv2Q q (N + 1)) ^ (v_min + r.val) *
                      qLiftMap q N (ab0.1 * ((q ^ m * x.val : ℕ) : ZMod (q ^ N)) + ab0.2) = z
                   then syrLawQV q v_min p L x * syrKStepLaw q v_min p (N + 1) m ab * geomFold p (syrPeriodQ q (N + 1)) r
                   else 0)
                else 0 := fun ab => by
            have hpt : ∀ ab0 : ZMod (q ^ N) × ZMod (q ^ N),
                (if (π ab.1, π ab.2) = ab0 then
                  (if (inv2Q q (N + 1)) ^ (v_min + r.val) *
                      qLiftMap q N (ab0.1 * ((q ^ m * x.val : ℕ) : ZMod (q ^ N)) + ab0.2) = z
                   then syrLawQV q v_min p L x * syrKStepLaw q v_min p (N + 1) m ab * geomFold p (syrPeriodQ q (N + 1)) r
                   else 0)
                 else 0) =
                if (π ab.1, π ab.2) = ab0 then
                  (if (inv2Q q (N + 1)) ^ (v_min + r.val) *
                      qLiftMap q N (π ab.1 * ((q ^ m * x.val : ℕ) : ZMod (q ^ N)) + π ab.2) = z
                   then syrLawQV q v_min p L x * syrKStepLaw q v_min p (N + 1) m ab * geomFold p (syrPeriodQ q (N + 1)) r
                   else 0)
                else 0 := fun ab0 => by
              by_cases he : (π ab.1, π ab.2) = ab0
              · subst he; simp
              · simp [he]
            rw [Finset.sum_congr rfl (fun ab0 _ => hpt ab0)]
            simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          rw [Finset.sum_congr rfl (fun ab _ => hgrp ab), Finset.sum_comm]
          refine Finset.sum_congr rfl (fun ab0 _ => ?_)
          by_cases hcond : (inv2Q q (N + 1)) ^ (v_min + r.val) *
              qLiftMap q N (ab0.1 * ((q ^ m * x.val : ℕ) : ZMod (q ^ N)) + ab0.2) = z
          · simp only [hcond, ↓reduceIte]
            have hpull : (∑ ab : ZMod (q ^ (N + 1)) × ZMod (q ^ (N + 1)),
                  if (π ab.1, π ab.2) = ab0 then syrLawQV q v_min p L x * syrKStepLaw q v_min p (N + 1) m ab * geomFold p (syrPeriodQ q (N + 1)) r else 0) =
                syrLawQV q v_min p L x *
                  (∑ ab : ZMod (q ^ (N + 1)) × ZMod (q ^ (N + 1)), if (π ab.1, π ab.2) = ab0 then syrKStepLaw q v_min p (N + 1) m ab else 0) *
                  geomFold p (syrPeriodQ q (N + 1)) r := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl (fun ab _ => by split_ifs <;> ring)
            rw [hpull]
            have hfib : (∑ ab : ZMod (q ^ (N + 1)) × ZMod (q ^ (N + 1)), if (π ab.1, π ab.2) = ab0 then syrKStepLaw q v_min p (N + 1) m ab else 0) =
                syrKStepLaw q v_min p N m ab0 := congrFun hprojK ab0
            rw [hfib]
          · simp only [hcond, ↓reduceIte, ite_self, Finset.sum_const_zero]
        rw [Finset.sum_congr rfl (fun x _ => hcollapse_ab x)]
        -- Group (x, ab0) by y = ab0.1 * (q^m * x.val) + ab0.2
        have hgrpy : ∀ x : ZMod (q ^ L), ∀ ab0 : ZMod (q ^ N) × ZMod (q ^ N),
            (if (inv2Q q (N + 1)) ^ (v_min + r.val) * qLiftMap q N (ab0.1 * ((q ^ m * x.val : ℕ) : ZMod (q ^ N)) + ab0.2) = z
             then syrLawQV q v_min p L x * syrKStepLaw q v_min p N m ab0 * geomFold p (syrPeriodQ q (N + 1)) r
             else 0) =
            ∑ y : ZMod (q ^ N),
              if ab0.1 * ((q ^ m * x.val : ℕ) : ZMod (q ^ N)) + ab0.2 = y then
                (if (inv2Q q (N + 1)) ^ (v_min + r.val) * qLiftMap q N y = z
                 then syrLawQV q v_min p L x * syrKStepLaw q v_min p N m ab0 * geomFold p (syrPeriodQ q (N + 1)) r
                 else 0)
              else 0 := fun x ab0 => by
          have hpt : ∀ y : ZMod (q ^ N),
              (if ab0.1 * ((q ^ m * x.val : ℕ) : ZMod (q ^ N)) + ab0.2 = y then
                (if (inv2Q q (N + 1)) ^ (v_min + r.val) * qLiftMap q N y = z
                 then syrLawQV q v_min p L x * syrKStepLaw q v_min p N m ab0 * geomFold p (syrPeriodQ q (N + 1)) r
                 else 0)
               else 0) =
              if ab0.1 * ((q ^ m * x.val : ℕ) : ZMod (q ^ N)) + ab0.2 = y then
                (if (inv2Q q (N + 1)) ^ (v_min + r.val) * qLiftMap q N (ab0.1 * ((q ^ m * x.val : ℕ) : ZMod (q ^ N)) + ab0.2) = z
                 then syrLawQV q v_min p L x * syrKStepLaw q v_min p N m ab0 * geomFold p (syrPeriodQ q (N + 1)) r
                 else 0)
              else 0 := fun y => by
            by_cases hy : ab0.1 * ((q ^ m * x.val : ℕ) : ZMod (q ^ N)) + ab0.2 = y
            · subst hy; simp
            · simp only [hy, ↓reduceIte]
          rw [Finset.sum_congr rfl (fun y _ => hpt y)]
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun ab0 _ => hgrpy x ab0))]
        rw [Finset.sum_congr rfl (fun x _ => Finset.sum_comm), Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        by_cases hcond : (inv2Q q (N + 1)) ^ (v_min + r.val) * qLiftMap q N y = z
        · simp only [hcond, ↓reduceIte]
          rw [hpush_m y, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun ab0 _ => by split_ifs <;> ring)
        · simp only [hcond, ↓reduceIte, ite_self, Finset.sum_const_zero]
      rw [hLHS]
      rw [Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun y _ => by rw [hih]))]
      rw [Finset.sum_comm]
      conv_rhs => unfold syrLawQV pushLaw prodLaw
      rw [Fintype.sum_prod_type]

/-- **Exact `[MV3A]` `k`-Step Garsia–Shannon Duality**:
For EVERY odd `q ≥ 3`, `v_min`, `p ∈ (0, 1)`, `L`, and `k ≥ 1`:
`0 ≤ condBackGarsiaEnt q v_min p L k` AND
`condFiberEnt q L (L + k) (Nat.le_add_right L k) (syrLawQV q v_min p (L + k)) = finEnt (syrKStepLaw q v_min p (L + k) k) - condBackGarsiaEnt q v_min p L k ≤ finEnt (syrKStepLaw q v_min p (L + k) k)`! -/
private lemma syrLawQV_k_step_garsia_shannon_duality (q : ℕ) [NeZero q] (hq : 3 ≤ q) (hq_odd : q % 2 = 1)
    (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (L k : ℕ) (hk : 1 ≤ k) :
    0 ≤ condBackGarsiaEnt q v_min p L k ∧
    condFiberEnt q L (L + k) (Nat.le_add_right L k) (syrLawQV q v_min p (L + k)) =
      finEnt (syrKStepLaw q v_min p (L + k) k) - condBackGarsiaEnt q v_min p L k ∧
    condFiberEnt q L (L + k) (Nat.le_add_right L k) (syrLawQV q v_min p (L + k)) ≤
      finEnt (syrKStepLaw q v_min p (L + k) k) := by
  have hμL := syrLawQV_isProb q v_min p hp0 hp1 L
  have hGk := syrKStepLaw_isProb_and_unit q hq hq_odd v_min p hp0 hp1 (L + k) k
  let f : ZMod (q ^ L) × (ZMod (q ^ (L + k)) × ZMod (q ^ (L + k))) →
      ZMod (q ^ (L + k)) × (ZMod (q ^ (L + k)) × ZMod (q ^ (L + k))) :=
    fun u => (u.2.1 * ((q ^ k * u.1.val : ℕ) : ZMod (q ^ (L + k))) + u.2.2, u.2)
  have hjoint_prob : IsProb (syrKStepJointLaw q v_min p L k) :=
    pushLaw_isProb f _ (prodLaw_isProb _ _ hμL hGk.1)
  have hfst := syrKStepJointLaw_fst_eq q hq hq_odd v_min p hp0 hp1 L k (by omega)
  have hback_nn : 0 ≤ condBackGarsiaEnt q v_min p L k := by
    unfold condBackGarsiaEnt entH
    rw [← hfst]
    linarith [finEnt_pushLaw_le Prod.fst (syrKStepJointLaw q v_min p L k) hjoint_prob]
  -- On the support of prodLaw μL (syrKStepLaw ...), f is injective (since ab.1 is a unit!)
  have hjoint_ent : finEnt (syrKStepJointLaw q v_min p L k) =
      entH (q ^ L) (syrLawQV q v_min p L) + finEnt (syrKStepLaw q v_min p (L + k) k) := by
    have hinj_supp : ∀ u1 u2 : ZMod (q ^ L) × (ZMod (q ^ (L + k)) × ZMod (q ^ (L + k))),
        prodLaw (syrLawQV q v_min p L) (syrKStepLaw q v_min p (L + k) k) u1 ≠ 0 →
        f u1 = f u2 → u1 = u2 := by
      rintro ⟨x1, ⟨a1, b1⟩⟩ ⟨x2, ⟨a2, b2⟩⟩ hne heq
      simp only [f, Prod.mk.injEq] at heq
      rcases heq with ⟨h1, rfl, rfl⟩
      have ha_ne : syrKStepLaw q v_min p (L + k) k (a1, b1) ≠ 0 := by
        intro h0; apply hne; unfold prodLaw; simp [h0]
      have hua : IsUnit a1 := hGk.2 (a1, b1) ha_ne
      have hmul_eq : ((q ^ k * x1.val : ℕ) : ZMod (q ^ (L + k))) = ((q ^ k * x2.val : ℕ) : ZMod (q ^ (L + k))) :=
        hua.mul_left_cancel (add_right_cancel h1)
      have hlt1 : q ^ k * x1.val < q ^ (L + k) := by
        have h1 : x1.val < q ^ L := x1.val_lt
        have h2 : q ^ k * q ^ L = q ^ (L + k) := by rw [← pow_add, add_comm]
        rw [← h2]; exact Nat.mul_lt_mul_of_pos_left h1 (pow_pos (by omega) k)
      have hlt2 : q ^ k * x2.val < q ^ (L + k) := by
        have h1 : x2.val < q ^ L := x2.val_lt
        have h2 : q ^ k * q ^ L = q ^ (L + k) := by rw [← pow_add, add_comm]
        rw [← h2]; exact Nat.mul_lt_mul_of_pos_left h1 (pow_pos (by omega) k)
      have hv := congrArg ZMod.val hmul_eq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
      have hx : x1 = x2 := ZMod.val_injective (q ^ L) (Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) k) hv)
      subst hx; rfl
    have hval_on : ∀ u : ZMod (q ^ L) × (ZMod (q ^ (L + k)) × ZMod (q ^ (L + k))),
        prodLaw (syrLawQV q v_min p L) (syrKStepLaw q v_min p (L + k) k) u ≠ 0 →
        syrKStepJointLaw q v_min p L k (f u) = prodLaw (syrLawQV q v_min p L) (syrKStepLaw q v_min p (L + k) k) u := by
      intro u hu; unfold syrKStepJointLaw pushLaw
      have hpt : ∀ v, (if f v = f u then prodLaw (syrLawQV q v_min p L) (syrKStepLaw q v_min p (L + k) k) v else 0) =
          if v = u then prodLaw (syrLawQV q v_min p L) (syrKStepLaw q v_min p (L + k) k) v else 0 := fun v => by
        by_cases hvu : v = u
        · subst hvu; simp
        · have hne : f v ≠ f u := fun hf => hvu (hinj_supp u v hu hf.symm).symm
          simp [hvu, hne]
      rw [Finset.sum_congr rfl (fun v _ => hpt v)]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsum_eq : ∑ y, syrKStepJointLaw q v_min p L k y * Real.log (syrKStepJointLaw q v_min p L k y) =
        ∑ u, prodLaw (syrLawQV q v_min p L) (syrKStepLaw q v_min p (L + k) k) u *
          Real.log (prodLaw (syrLawQV q v_min p L) (syrKStepLaw q v_min p (L + k) k) u) := by
      conv_lhs => arg 2; ext y; arg 1; unfold syrKStepJointLaw
      rw [sum_pushLaw_mul f (prodLaw (syrLawQV q v_min p L) (syrKStepLaw q v_min p (L + k) k))
        (fun y => Real.log (syrKStepJointLaw q v_min p L k y))]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      by_cases hu : prodLaw (syrLawQV q v_min p L) (syrKStepLaw q v_min p (L + k) k) u = 0
      · simp [hu]
      · rw [hval_on u hu]
    unfold finEnt; rw [hsum_eq]
    have hprod := finEnt_prodLaw (syrLawQV q v_min p L) (syrKStepLaw q v_min p (L + k) k) hμL hGk.1
    unfold finEnt at hprod; exact hprod
  -- Projective consistency from L + k to L
  have hproj_Lk : projLawQ q L (L + k) (Nat.le_add_right L k) (syrLawQV q v_min p (L + k)) = syrLawQV q v_min p L := by
    clear hjoint_ent hback_nn hfst hjoint_prob hGk hk f
    induction k with
    | zero => exact projLawQ_refl q L _
    | succ j ih =>
      rw [← projLawQ_comp q L (L + j) (L + (j + 1)) (Nat.le_add_right L j) (Nat.le_succ (L + j))]
      change projLawQ q L (L + j) (Nat.le_add_right L j)
        (projLawQ q (L + j) (L + j + 1) (Nat.le_succ (L + j)) (syrLawQV q v_min p (L + j + 1))) = syrLawQV q v_min p L
      rw [syrLawQV_projective_step q hq hq_odd v_min p hp0 hp1 (L + j)]
      exact ih
  have hfib : condFiberEnt q L (L + k) (Nat.le_add_right L k) (syrLawQV q v_min p (L + k)) =
      finEnt (syrKStepLaw q v_min p (L + k) k) - condBackGarsiaEnt q v_min p L k := by
    unfold condFiberEnt condBackGarsiaEnt
    rw [hproj_Lk, hjoint_ent]; ring
  exact ⟨hback_nn, hfib, by linarith⟩

/-- Exact `[MV3A]` `k = 4` `SHIFT` affine-word collision `(0, 0, 4, 0) ~ (1, 0, 1, 2) = (2^{-4}, 55 · 2^{-4})`
in `ZMod (3 ^ N) × ZMod (3 ^ N)` for EVERY `N ≥ 1`! -/
private lemma shift_k4_affine_collision_all_N (N : ℕ) :
    affStepQ 3 N 0 (affStepQ 3 N 4 (affStepQ 3 N 0 (affStepQ 3 N 0 (1, 0)))) =
      affStepQ 3 N 2 (affStepQ 3 N 1 (affStepQ 3 N 0 (affStepQ 3 N 1 (1, 0)))) ∧
    affStepQ 3 N 0 (affStepQ 3 N 4 (affStepQ 3 N 0 (affStepQ 3 N 0 (1, 0)))) =
      ((inv2Q 3 N) ^ 4, (inv2Q 3 N) ^ 4 * 55) := by
  have h2i : (2 : ZMod (3 ^ N)) * inv2Q 3 N = 1 := two_mul_inv2Q 3 N (by decide)
  have hi2 : inv2Q 3 N * (2 : ZMod (3 ^ N)) = 1 := inv2Q_mul_two 3 N (by decide)
  have hL : affStepQ 3 N 0 (affStepQ 3 N 4 (affStepQ 3 N 0 (affStepQ 3 N 0 (1, 0)))) =
      ((inv2Q 3 N) ^ 4, (inv2Q 3 N) ^ 4 * 55) := by
    unfold affStepQ; ext
    · simp only [pow_zero, one_mul, mul_one]
    · simp only [pow_zero, one_mul, mul_zero, zero_add]
      have h16 : (16 : ZMod (3 ^ N)) * (inv2Q 3 N) ^ 4 = 1 := by
        rw [show (16 : ZMod (3 ^ N)) = (2 : ZMod (3 ^ N)) ^ 4 by norm_num, ← mul_pow, h2i, one_pow]
      linear_combination -h16
  have hR : affStepQ 3 N 2 (affStepQ 3 N 1 (affStepQ 3 N 0 (affStepQ 3 N 1 (1, 0)))) =
      ((inv2Q 3 N) ^ 4, (inv2Q 3 N) ^ 4 * 55) := by
    unfold affStepQ; ext
    · simp only [pow_zero, pow_one, one_mul, mul_one]; ring
    · simp only [pow_zero, pow_one, one_mul, mul_zero, zero_add]
      have h2 : (2 : ZMod (3 ^ N)) * inv2Q 3 N = 1 := h2i
      have h4 : (4 : ZMod (3 ^ N)) * (inv2Q 3 N) ^ 2 = 1 := by
        rw [show (4 : ZMod (3 ^ N)) = (2 : ZMod (3 ^ N)) ^ 2 by norm_num, ← mul_pow, h2i, one_pow]
      linear_combination -12 * (inv2Q 3 N) ^ 3 * h2 - (inv2Q 3 N) ^ 2 * h4
  exact ⟨hL.trans hR.symm, hL⟩

-- Pure-ℝ DFT Parseval, Convolution, & Additive Energy Identities on ZMod N

private lemma cos_sin_zmodN_eq (N : ℕ) [NeZero N] (a b : ℕ) (h : (a : ZMod N) = (b : ZMod N)) :
    Real.cos (2 * Real.pi * (a : ℝ) / (N : ℝ)) = Real.cos (2 * Real.pi * (b : ℝ) / (N : ℝ)) ∧
    Real.sin (2 * Real.pi * (a : ℝ) / (N : ℝ)) = Real.sin (2 * Real.pi * (b : ℝ) / (N : ℝ)) := by
  have hNpos : 0 < N := NeZero.pos N
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hdvd : (N : ℤ) ∣ ((a : ℤ) - (b : ℤ)) := by
    have h1 : ((a : ℤ) : ZMod N) = ((b : ℤ) : ZMod N) := by simpa using h
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub b a N).mp h1.symm
  rcases hdvd with ⟨k, hk⟩
  have hdiff : 2 * Real.pi * (a : ℝ) / (N : ℝ) = 2 * Real.pi * (b : ℝ) / (N : ℝ) + (k : ℝ) * (2 * Real.pi) := by
    have hR : (a : ℝ) - (b : ℝ) = (N : ℝ) * (k : ℝ) := by exact_mod_cast hk
    have ha : (a : ℝ) = (b : ℝ) + (N : ℝ) * (k : ℝ) := by linarith
    rw [ha]; field_simp [hNne]
  rw [hdiff]
  exact ⟨Real.cos_add_int_mul_two_pi _ k, Real.sin_add_int_mul_two_pi _ k⟩

private lemma sum_cos_dirichletN (N : ℕ) (hN : 0 < N) (m : ℤ) (hnd : ¬ (N : ℤ) ∣ m) :
    ∑ k ∈ Finset.range N, Real.cos (2 * Real.pi * ((k : ℝ) * (m : ℝ)) / (N : ℝ)) = 0 := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let α : ℝ := 2 * Real.pi * (m : ℝ) / (N : ℝ)
  have hsin_ne : Real.sin (α / 2) ≠ 0 := by
    intro h0
    rw [Real.sin_eq_zero_iff] at h0
    rcases h0 with ⟨k, hk⟩
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hmul : (m : ℝ) = (k : ℝ) * (N : ℝ) := by
      have h1 : α / 2 = (m : ℝ) / (N : ℝ) * Real.pi := by dsimp only [α]; ring
      rw [h1] at hk
      have h2 : (m : ℝ) / (N : ℝ) = (k : ℝ) := mul_right_cancel₀ hpi hk.symm
      exact (div_eq_iff hNne).mp h2
    have hZ : m = (N : ℤ) * k := by
      have : (m : ℝ) = ((N * k : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    exact hnd ⟨k, hZ⟩
  have htel : ∀ k : ℕ, 2 * Real.sin (α / 2) * Real.cos ((k : ℝ) * α) =
      Real.sin (((k : ℝ) + 1 / 2) * α) - Real.sin (((k : ℝ) - 1 / 2) * α) := fun k => by
    have h1 := Real.sin_add ((k : ℝ) * α) (α / 2)
    have h2 := Real.sin_sub ((k : ℝ) * α) (α / 2)
    have ha : (k : ℝ) * α + α / 2 = ((k : ℝ) + 1 / 2) * α := by ring
    have hb : (k : ℝ) * α - α / 2 = ((k : ℝ) - 1 / 2) * α := by ring
    rw [ha] at h1; rw [hb] at h2; linarith
  have hsum_tel_all : ∀ M : ℕ, 1 ≤ M →
      ∑ k ∈ Finset.range M, (2 * Real.sin (α / 2) * Real.cos ((k : ℝ) * α)) =
        Real.sin (((M : ℝ) - 1 / 2) * α) - Real.sin (-(1 / 2) * α) := by
    intro M hM
    induction M with
    | zero => omega
    | succ j ih =>
      cases j with
      | zero =>
        rw [Finset.sum_range_one]
        simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
        have h1 : (((0 + 1 : ℕ) : ℝ) - 1 / 2) * α = α / 2 := by push_cast; ring
        have h2 : -(1 / 2 : ℝ) * α = -(α / 2) := by ring
        rw [h1, h2, Real.sin_neg]; ring
      | succ r =>
        rw [Finset.sum_range_succ, ih (by omega), htel (r + 1)]
        have heq : (((r + 1 : ℕ) : ℝ) + 1 / 2) * α = (((r + 1 + 1 : ℕ) : ℝ) - 1 / 2) * α := by push_cast; ring
        rw [heq]; ring
  have hsum_tel := hsum_tel_all N hN
  have hper : Real.sin (((N : ℝ) - 1 / 2) * α) = Real.sin (-(1 / 2) * α) := by
    have harg : ((N : ℝ) - 1 / 2) * α = -(1 / 2) * α + (m : ℝ) * (2 * Real.pi) := by
      dsimp only [α]; field_simp [hNne]; ring
    rw [harg, Real.sin_add_int_mul_two_pi]
  have hzero : 2 * Real.sin (α / 2) * ∑ k ∈ Finset.range N, Real.cos ((k : ℝ) * α) = 0 := by
    rw [Finset.mul_sum, hsum_tel, hper, sub_self]
  have hrew : ∀ k ∈ Finset.range N,
      Real.cos (2 * Real.pi * ((k : ℝ) * (m : ℝ)) / (N : ℝ)) = Real.cos ((k : ℝ) * α) := fun k _ => by
    congr 1; dsimp only [α]; ring
  rw [Finset.sum_congr rfl hrew]
  exact (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero (by norm_num) hsin_ne)

private lemma dft_parseval_N (N : ℕ) [NeZero N] (f : ZMod N → ℝ) :
    ∑ ξ : ZMod N, dftMagSqN N f ξ = (N : ℝ) * ∑ x : ZMod N, (f x) ^ 2 := by
  have hNpos : 0 < N := NeZero.pos N
  have hterm : ∀ ξ : ZMod N,
      dftMagSqN N f ξ =
        ∑ x : ZMod N, ∑ y : ZMod N,
          f x * f y * Real.cos (2 * Real.pi * ((ξ.val : ℝ) * (((x.val : ℤ) - (y.val : ℤ) : ℤ) : ℝ)) / (N : ℝ)) := by
    intro ξ; unfold dftMagSqN dftCosN dftSinN
    have hcsq : (∑ x : ZMod N, f x * Real.cos (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (N : ℝ))) ^ 2 =
        ∑ x : ZMod N, ∑ y : ZMod N, f x * f y *
          (Real.cos (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (N : ℝ)) *
            Real.cos (2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (N : ℝ))) := by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => by ring)
    have hssq : (∑ x : ZMod N, f x * Real.sin (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (N : ℝ))) ^ 2 =
        ∑ x : ZMod N, ∑ y : ZMod N, f x * f y *
          (Real.sin (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (N : ℝ)) *
            Real.sin (2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (N : ℝ))) := by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => by ring)
    rw [hcsq, hssq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun y _ => ?_)
    have hdiff : 2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (N : ℝ) -
          2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (N : ℝ) =
        2 * Real.pi * ((ξ.val : ℝ) * (((x.val : ℤ) - (y.val : ℤ) : ℤ) : ℝ)) / (N : ℝ) := by
      push_cast; ring
    have hcs := Real.cos_sub (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (N : ℝ))
      (2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (N : ℝ))
    rw [hdiff] at hcs; linear_combination -(f x * f y) * hcs
  rw [Finset.sum_congr rfl (fun ξ _ => hterm ξ), Finset.sum_comm]
  have hinner : ∀ x : ZMod N,
      ∑ ξ : ZMod N, ∑ y : ZMod N,
        f x * f y * Real.cos (2 * Real.pi * ((ξ.val : ℝ) * (((x.val : ℤ) - (y.val : ℤ) : ℤ) : ℝ)) / (N : ℝ)) =
      (N : ℝ) * (f x) ^ 2 := by
    intro x; rw [Finset.sum_comm]
    have hxy : ∀ y : ZMod N,
        ∑ ξ : ZMod N,
          f x * f y * Real.cos (2 * Real.pi * ((ξ.val : ℝ) * (((x.val : ℤ) - (y.val : ℤ) : ℤ) : ℝ)) / (N : ℝ)) =
        if y = x then (N : ℝ) * (f x) ^ 2 else 0 := by
      intro y; rw [← Finset.mul_sum]
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte, sub_self, Int.cast_zero, mul_zero, zero_div, Real.cos_zero,
          Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
        ring
      · simp only [hyx, ↓reduceIte]
        have hnd : ¬ (N : ℤ) ∣ ((x.val : ℤ) - (y.val : ℤ)) := by
          rintro ⟨c, hc⟩
          have hxZ : (x.val : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr x.val_lt
          have hyZ : (y.val : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr y.val_lt
          have hposZ : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hNpos
          have hc0 : c = 0 := by nlinarith
          rw [hc0, mul_zero] at hc
          exact hyx (ZMod.val_injective N (by omega))
        have hsum_rng : ∀ g : ZMod N → ℝ, ∑ ξ : ZMod N, g ξ = ∑ k ∈ Finset.range N, g ((k : ℕ) : ZMod N) := fun g => by
          have hbij : Finset.univ = (Finset.range N).image (fun k : ℕ => ((k : ℕ) : ZMod N)) := by
            ext ξ; simp only [Finset.mem_univ, Finset.mem_image, Finset.mem_range, true_iff]
            exact ⟨ξ.val, ξ.val_lt, ZMod.natCast_zmod_val ξ⟩
          have hinj : Set.InjOn (fun k : ℕ => ((k : ℕ) : ZMod N)) (Finset.range N) := by
            intro a ha b hb hab
            simp only [Finset.coe_range, Set.mem_Iio] at ha hb
            have hv := congrArg ZMod.val hab
            rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
          conv_lhs => rw [hbij]
          rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
        rw [hsum_rng]
        have hpt : ∀ k ∈ Finset.range N,
            Real.cos (2 * Real.pi * ((((k : ℕ) : ZMod N).val : ℝ) * (((x.val : ℤ) - (y.val : ℤ) : ℤ) : ℝ)) / (N : ℝ)) =
            Real.cos (2 * Real.pi * ((k : ℝ) * (((x.val : ℤ) - (y.val : ℤ) : ℤ) : ℝ)) / (N : ℝ)) := fun k hk => by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]
        rw [Finset.sum_congr rfl hpt, sum_cos_dirichletN N hNpos ((x.val : ℤ) - (y.val : ℤ)) hnd, mul_zero]
    rw [Finset.sum_congr rfl (fun y _ => hxy y)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_congr rfl (fun x _ => hinner x), ← Finset.mul_sum]

private lemma dftMagSqN_convAddN (N : ℕ) [NeZero N] (f g : ZMod N → ℝ) (ξ : ZMod N) :
    dftMagSqN N (convAddN N f g) ξ = dftMagSqN N f ξ * dftMagSqN N g ξ := by
  have hshift : ∀ x : ZMod N, Function.Bijective (fun y : ZMod N => x + y) := fun x =>
    ⟨fun a b h => add_left_cancel h, fun z => ⟨z - x, add_sub_cancel x z⟩⟩
  have hangle : ∀ x y : ZMod N,
      Real.cos (2 * Real.pi * ((ξ.val * (x + y).val : ℕ) : ℝ) / (N : ℝ)) =
        Real.cos (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (N : ℝ)) *
          Real.cos (2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (N : ℝ)) -
        Real.sin (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (N : ℝ)) *
          Real.sin (2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (N : ℝ)) ∧
      Real.sin (2 * Real.pi * ((ξ.val * (x + y).val : ℕ) : ℝ) / (N : ℝ)) =
        Real.sin (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (N : ℝ)) *
          Real.cos (2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (N : ℝ)) +
        Real.cos (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (N : ℝ)) *
          Real.sin (2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (N : ℝ)) := by
    intro x y
    have hmod : ((ξ.val * (x + y).val : ℕ) : ZMod N) = ((ξ.val * x.val + ξ.val * y.val : ℕ) : ZMod N) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
    have hcs := cos_sin_zmodN_eq N (ξ.val * (x + y).val) (ξ.val * x.val + ξ.val * y.val) hmod
    have hadd : 2 * Real.pi * ((ξ.val * x.val + ξ.val * y.val : ℕ) : ℝ) / (N : ℝ) =
        2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (N : ℝ) + 2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (N : ℝ) := by
      push_cast; ring
    exact ⟨by rw [hcs.1, hadd, Real.cos_add], by rw [hcs.2, hadd, Real.sin_add]⟩
  have hcos : dftCosN N (convAddN N f g) ξ =
      dftCosN N f ξ * dftCosN N g ξ - dftSinN N f ξ * dftSinN N g ξ := by
    unfold dftCosN convAddN
    have h1 : ∀ z : ZMod N, (∑ x : ZMod N, f x * g (z - x)) *
          Real.cos (2 * Real.pi * ((ξ.val * z.val : ℕ) : ℝ) / (N : ℝ)) =
        ∑ x : ZMod N, f x * g (z - x) * Real.cos (2 * Real.pi * ((ξ.val * z.val : ℕ) : ℝ) / (N : ℝ)) := fun z =>
      Finset.sum_mul _ _ _
    rw [Finset.sum_congr rfl (fun z _ => h1 z), Finset.sum_comm]
    have hinner : ∀ x : ZMod N,
        ∑ z : ZMod N, f x * g (z - x) * Real.cos (2 * Real.pi * ((ξ.val * z.val : ℕ) : ℝ) / (N : ℝ)) =
        (f x * Real.cos (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (N : ℝ))) * dftCosN N g ξ -
        (f x * Real.sin (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (N : ℝ))) * dftSinN N g ξ := fun x => by
      rw [← Fintype.sum_bijective (fun y => x + y) (hshift x) _ _ (fun _ => rfl)]
      have hpt : ∀ y : ZMod N,
          f x * g (x + y - x) * Real.cos (2 * Real.pi * ((ξ.val * (x + y).val : ℕ) : ℝ) / (N : ℝ)) =
          (f x * Real.cos (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (N : ℝ))) *
            (g y * Real.cos (2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (N : ℝ))) -
          (f x * Real.sin (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (N : ℝ))) *
            (g y * Real.sin (2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (N : ℝ))) := fun y => by
        rw [add_sub_cancel_left, (hangle x y).1]; ring
      rw [Finset.sum_congr rfl (fun y _ => hpt y), Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
    rw [Finset.sum_congr rfl (fun x _ => hinner x), Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]; rfl
  have hsin : dftSinN N (convAddN N f g) ξ =
      dftSinN N f ξ * dftCosN N g ξ + dftCosN N f ξ * dftSinN N g ξ := by
    unfold dftSinN convAddN
    have h1 : ∀ z : ZMod N, (∑ x : ZMod N, f x * g (z - x)) *
          Real.sin (2 * Real.pi * ((ξ.val * z.val : ℕ) : ℝ) / (N : ℝ)) =
        ∑ x : ZMod N, f x * g (z - x) * Real.sin (2 * Real.pi * ((ξ.val * z.val : ℕ) : ℝ) / (N : ℝ)) := fun z =>
      Finset.sum_mul _ _ _
    rw [Finset.sum_congr rfl (fun z _ => h1 z), Finset.sum_comm]
    have hinner : ∀ x : ZMod N,
        ∑ z : ZMod N, f x * g (z - x) * Real.sin (2 * Real.pi * ((ξ.val * z.val : ℕ) : ℝ) / (N : ℝ)) =
        (f x * Real.sin (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (N : ℝ))) * dftCosN N g ξ +
        (f x * Real.cos (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (N : ℝ))) * dftSinN N g ξ := fun x => by
      rw [← Fintype.sum_bijective (fun y => x + y) (hshift x) _ _ (fun _ => rfl)]
      have hpt : ∀ y : ZMod N,
          f x * g (x + y - x) * Real.sin (2 * Real.pi * ((ξ.val * (x + y).val : ℕ) : ℝ) / (N : ℝ)) =
          (f x * Real.sin (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (N : ℝ))) *
            (g y * Real.cos (2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (N : ℝ))) +
          (f x * Real.cos (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (N : ℝ))) *
            (g y * Real.sin (2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (N : ℝ))) := fun y => by
        rw [add_sub_cancel_left, (hangle x y).2]; ring
      rw [Finset.sum_congr rfl (fun y _ => hpt y), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
    rw [Finset.sum_congr rfl (fun x _ => hinner x), Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]; rfl
  unfold dftMagSqN; rw [hcos, hsin]; ring

private lemma dftMagSqN_convPowN (N k : ℕ) [NeZero N] (hk : 1 ≤ k) (f : ZMod N → ℝ) (ξ : ZMod N) :
    dftMagSqN N (convPowN N k f) ξ = (dftMagSqN N f ξ) ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [convPowN]
    | succ j =>
      change dftMagSqN N (convAddN N f (convPowN N (j + 1) f)) ξ = (dftMagSqN N f ξ) ^ (j + 2)
      rw [dftMagSqN_convAddN, ih (by omega), ← pow_succ']

private lemma klUnif_le_log_renyi2 (N : ℕ) [NeZero N] (μ : ZMod N → ℝ) (hμ : IsProb μ) :
    klUnif N μ ≤ Real.log ((N : ℝ) * l2Mass N μ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hl2_pos : 0 < l2Mass N μ := by
    have hcs : (∑ x : ZMod N, μ x) ^ 2 ≤ (N : ℝ) * ∑ x : ZMod N, (μ x) ^ 2 := by
      have h1 : 0 ≤ ∑ x : ZMod N, ∑ y : ZMod N, (μ x - μ y) ^ 2 :=
        Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ => sq_nonneg _))
      have hexp : ∑ x : ZMod N, ∑ y : ZMod N, (μ x - μ y) ^ 2 =
          2 * ((N : ℝ) * ∑ x : ZMod N, (μ x) ^ 2 - (∑ x : ZMod N, μ x) ^ 2) := by
        have hpt : ∀ x y : ZMod N, (μ x - μ y) ^ 2 = (μ x) ^ 2 - 2 * (μ x * μ y) + (μ y) ^ 2 := fun x y => by ring
        rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => hpt x y))]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          ZMod.card, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        rw [sq]; ring
      linarith
    rw [hμ.2, one_pow] at hcs
    unfold l2Mass; nlinarith
  have hlog : ∑ x : ZMod N, μ x * Real.log (μ x) ≤ Real.log (l2Mass N μ) := by
    have hpt : ∀ x : ZMod N, μ x * Real.log (μ x) - μ x * Real.log (l2Mass N μ) ≤
        (μ x) ^ 2 / l2Mass N μ - μ x := by
      intro x
      rcases eq_or_lt_of_le (hμ.1 x) with hx0 | hx_pos
      · rw [← hx0]; simp
      · have hle := Real.log_le_sub_one_of_pos (div_pos hx_pos hl2_pos)
        rw [Real.log_div (ne_of_gt hx_pos) (ne_of_gt hl2_pos)] at hle
        have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hx_pos)
        have hsimp : μ x * (μ x / l2Mass N μ - 1) = (μ x) ^ 2 / l2Mass N μ - μ x := by
          field_simp [ne_of_gt hl2_pos]
        linarith
    have hsum := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hpt x)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div,
      hμ.2, one_mul] at hsum
    change ∑ x : ZMod N, μ x * Real.log (μ x) - Real.log (l2Mass N μ) ≤ l2Mass N μ / l2Mass N μ - 1 at hsum
    rw [div_self (ne_of_gt hl2_pos), sub_self] at hsum
    linarith
  unfold klUnif entH finEnt
  rw [Real.log_mul (ne_of_gt hNpos) (ne_of_gt hl2_pos)]
  linarith

private lemma addEnergy_identities (N : ℕ) [NeZero N] (μ : ZMod N → ℝ) (hμ : IsProb μ) :
    addEnergy N μ = l2Mass N (convAddN N μ μ) ∧
    addEnergy N μ = l2Mass N (convSubN N μ μ) ∧
    (N : ℝ) * addEnergy N μ = ∑ ξ : ZMod N, (dftMagSqN N μ ξ) ^ 2 ∧
    0 < addEnergy N μ ∧
    addEnergy N μ ≤ l2Mass N μ := by
  have hE_add : addEnergy N μ = l2Mass N (convAddN N μ μ) := by
    symm; unfold l2Mass convAddN addEnergy
    have hsq : ∀ z : ZMod N, (∑ a : ZMod N, μ a * μ (z - a)) ^ 2 =
        ∑ a : ZMod N, ∑ c : ZMod N, μ a * μ (z - a) * (μ c * μ (z - c)) := fun z => by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => by rw [Finset.mul_sum])
    rw [Finset.sum_congr rfl (fun z _ => hsq z), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_comm]
    have hinner : ∀ c : ZMod N,
        (∑ z : ZMod N, μ a * μ (z - a) * (μ c * μ (z - c))) =
        ∑ b : ZMod N, μ a * μ b * μ c * μ (a + b - c) := fun c => by
      rw [← Fintype.sum_bijective (fun b : ZMod N => a + b)
        ⟨fun x y h => add_left_cancel h, fun z => ⟨z - a, add_sub_cancel a z⟩⟩ _ _ (fun _ => rfl)]
      refine Finset.sum_congr rfl (fun b _ => by rw [add_sub_cancel_left]; ring)
    rw [Finset.sum_congr rfl (fun c _ => hinner c), Finset.sum_comm]
  have hE_sub : addEnergy N μ = l2Mass N (convSubN N μ μ) := by
    symm; unfold l2Mass convSubN addEnergy
    have hsq : ∀ z : ZMod N, (∑ a : ZMod N, μ a * μ (a - z)) ^ 2 =
        ∑ a : ZMod N, ∑ c : ZMod N, μ a * μ (a - z) * (μ c * μ (c - z)) := fun z => by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => by rw [Finset.mul_sum])
    rw [Finset.sum_congr rfl (fun z _ => hsq z), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_comm]
    have hinner : ∀ c : ZMod N,
        (∑ z : ZMod N, μ a * μ (a - z) * (μ c * μ (c - z))) =
        ∑ b : ZMod N, μ a * μ b * μ c * μ (a + b - c) := fun c => by
      rw [← Fintype.sum_bijective (fun b : ZMod N => c - b)
        ⟨fun x y h => by linear_combination -h, fun z => ⟨c - z, sub_sub_cancel c z⟩⟩ _ _ (fun _ => rfl)]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      have h1 : a - (c - b) = a + b - c := by ring
      rw [sub_sub_cancel, h1]; ring
    rw [Finset.sum_congr rfl (fun c _ => hinner c), Finset.sum_comm]
  have hE_fourier : (N : ℝ) * addEnergy N μ = ∑ ξ : ZMod N, (dftMagSqN N μ ξ) ^ 2 := by
    rw [hE_add]; unfold l2Mass
    have hp := dft_parseval_N N (convAddN N μ μ)
    rw [← hp]
    refine Finset.sum_congr rfl (fun ξ _ => by rw [dftMagSqN_convAddN, sq])
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hE_pos : 0 < addEnergy N μ := by
    have hcp := convAddN_isProb N μ μ hμ hμ
    have hcs : (∑ z : ZMod N, convAddN N μ μ z) ^ 2 ≤ (N : ℝ) * l2Mass N (convAddN N μ μ) := by
      have h1 : 0 ≤ ∑ x : ZMod N, ∑ y : ZMod N, (convAddN N μ μ x - convAddN N μ μ y) ^ 2 :=
        Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ => sq_nonneg _))
      have hexp : ∑ x : ZMod N, ∑ y : ZMod N, (convAddN N μ μ x - convAddN N μ μ y) ^ 2 =
          2 * ((N : ℝ) * l2Mass N (convAddN N μ μ) - (∑ x : ZMod N, convAddN N μ μ x) ^ 2) := by
        unfold l2Mass
        have hpt : ∀ x y : ZMod N, (convAddN N μ μ x - convAddN N μ μ y) ^ 2 =
            (convAddN N μ μ x) ^ 2 - 2 * (convAddN N μ μ x * convAddN N μ μ y) + (convAddN N μ μ y) ^ 2 :=
          fun x y => by ring
        rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => hpt x y))]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          ZMod.card, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        rw [sq]; ring
      linarith
    rw [hcp.2, one_pow, ← hE_add] at hcs
    nlinarith
  have hE_le : addEnergy N μ ≤ l2Mass N μ := by
    -- By Fourier Parseval: dftMagSqN N μ ξ ≤ 1 for every ξ (since ∑ μ = 1 and |cos|≤1, |sin|≤1)!
    have hmag_le1 : ∀ ξ : ZMod N, dftMagSqN N μ ξ ≤ 1 := by
      intro ξ; unfold dftMagSqN dftCosN dftSinN
      have hcsq : (∑ x : ZMod N, μ x * Real.cos (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (N : ℝ))) ^ 2 +
            (∑ x : ZMod N, μ x * Real.sin (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (N : ℝ))) ^ 2 =
          ∑ x : ZMod N, ∑ y : ZMod N, μ x * μ y *
            Real.cos (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (N : ℝ) -
              2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (N : ℝ)) := by
        have hc : (∑ x : ZMod N, μ x * Real.cos (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (N : ℝ))) ^ 2 =
            ∑ x : ZMod N, ∑ y : ZMod N, μ x * μ y *
              (Real.cos (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (N : ℝ)) *
                Real.cos (2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (N : ℝ))) := by
          rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => by ring)
        have hs : (∑ x : ZMod N, μ x * Real.sin (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (N : ℝ))) ^ 2 =
            ∑ x : ZMod N, ∑ y : ZMod N, μ x * μ y *
              (Real.sin (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (N : ℝ)) *
                Real.sin (2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (N : ℝ))) := by
          rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => by ring)
        rw [hc, hs, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun y _ => by
          have := Real.cos_sub (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (N : ℝ))
            (2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (N : ℝ))
          linear_combination -(μ x * μ y) * this)
      rw [hcsq]
      calc ∑ x : ZMod N, ∑ y : ZMod N, μ x * μ y *
            Real.cos (2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (N : ℝ) -
              2 * Real.pi * ((ξ.val * y.val : ℕ) : ℝ) / (N : ℝ))
          ≤ ∑ x : ZMod N, ∑ y : ZMod N, μ x * μ y * 1 :=
            Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ =>
              mul_le_mul_of_nonneg_left (Real.cos_le_one _) (mul_nonneg (hμ.1 x) (hμ.1 y))))
        _ = 1 := by
            simp only [mul_one, ← Finset.mul_sum, hμ.2, mul_one]
    have hsum_le : ∑ ξ : ZMod N, (dftMagSqN N μ ξ) ^ 2 ≤ ∑ ξ : ZMod N, dftMagSqN N μ ξ := by
      refine Finset.sum_le_sum (fun ξ _ => ?_)
      have hnn : 0 ≤ dftMagSqN N μ ξ := by unfold dftMagSqN; positivity
      nlinarith [hmag_le1 ξ]
    have hp := dft_parseval_N N μ
    rw [← hE_fourier, hp] at hsum_le
    unfold l2Mass; nlinarith
  exact ⟨hE_add, hE_sub, hE_fourier, hE_pos, hE_le⟩

-- Exact L = 2 (ZMod 9) evaluation of SHIFT (v_min = 0) and TRUE (v_min = 1) Syracuse laws!

private lemma sum_zmod9 (g : ZMod 9 → ℝ) :
    ∑ z : ZMod 9, g z = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 := by
  have huniv : (Finset.univ : Finset (ZMod 9)) = {0, 1, 2, 3, 4, 5, 6, 7, 8} := by decide
  rw [huniv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    show (0 : ZMod 9) ≠ 1 by decide, show (0 : ZMod 9) ≠ 2 by decide, show (0 : ZMod 9) ≠ 3 by decide,
    show (0 : ZMod 9) ≠ 4 by decide, show (0 : ZMod 9) ≠ 5 by decide, show (0 : ZMod 9) ≠ 6 by decide,
    show (0 : ZMod 9) ≠ 7 by decide, show (0 : ZMod 9) ≠ 8 by decide,
    show (1 : ZMod 9) ≠ 2 by decide, show (1 : ZMod 9) ≠ 3 by decide, show (1 : ZMod 9) ≠ 4 by decide,
    show (1 : ZMod 9) ≠ 5 by decide, show (1 : ZMod 9) ≠ 6 by decide, show (1 : ZMod 9) ≠ 7 by decide,
    show (1 : ZMod 9) ≠ 8 by decide, show (2 : ZMod 9) ≠ 3 by decide, show (2 : ZMod 9) ≠ 4 by decide,
    show (2 : ZMod 9) ≠ 5 by decide, show (2 : ZMod 9) ≠ 6 by decide, show (2 : ZMod 9) ≠ 7 by decide,
    show (2 : ZMod 9) ≠ 8 by decide, show (3 : ZMod 9) ≠ 4 by decide, show (3 : ZMod 9) ≠ 5 by decide,
    show (3 : ZMod 9) ≠ 6 by decide, show (3 : ZMod 9) ≠ 7 by decide, show (3 : ZMod 9) ≠ 8 by decide,
    show (4 : ZMod 9) ≠ 5 by decide, show (4 : ZMod 9) ≠ 6 by decide, show (4 : ZMod 9) ≠ 7 by decide,
    show (4 : ZMod 9) ≠ 8 by decide, show (5 : ZMod 9) ≠ 6 by decide, show (5 : ZMod 9) ≠ 7 by decide,
    show (5 : ZMod 9) ≠ 8 by decide, show (6 : ZMod 9) ≠ 7 by decide, show (6 : ZMod 9) ≠ 8 by decide,
    show (7 : ZMod 9) ≠ 8 by decide, or_self, not_false_eq_true]
  ring

private lemma syrLawQV_zmod9_eval :
    let μ0 := syrLawQV 3 0 (1 / 2) 2
    let μ1 := syrLawQV 3 1 (1 / 2) 2
    (μ0 0 = 0 ∧ μ0 1 = 2 / 21 ∧ μ0 2 = 4 / 21 ∧ μ0 3 = 0 ∧ μ0 4 = 8 / 21 ∧
      μ0 5 = 1 / 21 ∧ μ0 6 = 0 ∧ μ0 7 = 4 / 21 ∧ μ0 8 = 2 / 21) ∧
    (μ1 0 = 0 ∧ μ1 1 = 8 / 63 ∧ μ1 2 = 16 / 63 ∧ μ1 3 = 0 ∧ μ1 4 = 11 / 63 ∧
      μ1 5 = 4 / 63 ∧ μ1 6 = 0 ∧ μ1 7 = 2 / 63 ∧ μ1 8 = 22 / 63) := by
  dsimp only
  have hT2 : syrPeriodQ 3 2 = 6 := by decide
  have hinv2 : inv2Q 3 2 = (5 : ZMod 9) := by decide
  have hsum3 : ∀ g : ZMod 3 → ℝ, ∑ x : ZMod 3, g x = g 0 + g 1 + g 2 := fun g => by
    have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
    rw [huniv]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide, show (1 : ZMod 3) ≠ 2 by decide,
      or_self, not_false_eq_true]; ring
  have hexpand : ∀ (v_min : ℕ) (z : ZMod 9),
      syrLawQV 3 v_min (1 / 2) 2 z =
        syrLawQV 3 v_min (1 / 2) 1 1 *
          ((if (5 : ZMod 9) ^ v_min * 4 = z then (32 / 63 : ℝ) else 0) +
           (if (5 : ZMod 9) ^ (v_min + 1) * 4 = z then 16 / 63 else 0) +
           (if (5 : ZMod 9) ^ (v_min + 2) * 4 = z then 8 / 63 else 0) +
           (if (5 : ZMod 9) ^ (v_min + 3) * 4 = z then 4 / 63 else 0) +
           (if (5 : ZMod 9) ^ (v_min + 4) * 4 = z then 2 / 63 else 0) +
           (if (5 : ZMod 9) ^ (v_min + 5) * 4 = z then 1 / 63 else 0)) +
        syrLawQV 3 v_min (1 / 2) 1 2 *
          ((if (5 : ZMod 9) ^ v_min * 7 = z then (32 / 63 : ℝ) else 0) +
           (if (5 : ZMod 9) ^ (v_min + 1) * 7 = z then 16 / 63 else 0) +
           (if (5 : ZMod 9) ^ (v_min + 2) * 7 = z then 8 / 63 else 0) +
           (if (5 : ZMod 9) ^ (v_min + 3) * 7 = z then 4 / 63 else 0) +
           (if (5 : ZMod 9) ^ (v_min + 4) * 7 = z then 2 / 63 else 0) +
           (if (5 : ZMod 9) ^ (v_min + 5) * 7 = z then 1 / 63 else 0)) := by
    intro v_min z
    conv_lhs => unfold syrLawQV pushLaw prodLaw
    rw [Fintype.sum_prod_type]
    have hμ0 : syrLawQV 3 v_min (1 / 2) 1 0 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one v_min with h | h
      · exact (syrLawQV_mod3_eval v_min |>.1 h).1
      · exact (syrLawQV_mod3_eval v_min |>.2 h).1
    have hq1 : qLiftMap 3 1 (1 : ZMod 3) = (4 : ZMod 9) := by decide
    have hq2 : qLiftMap 3 1 (2 : ZMod 3) = (7 : ZMod 9) := by decide
    have hrsum : ∀ (a : ZMod 9),
        (∑ r : Fin (syrPeriodQ 3 2),
          if (inv2Q 3 2) ^ (v_min + r.val) * a = z then geomFold (1 / 2) (syrPeriodQ 3 2) r else 0) =
        (if (5 : ZMod 9) ^ v_min * a = z then (32 / 63 : ℝ) else 0) +
        (if (5 : ZMod 9) ^ (v_min + 1) * a = z then 16 / 63 else 0) +
        (if (5 : ZMod 9) ^ (v_min + 2) * a = z then 8 / 63 else 0) +
        (if (5 : ZMod 9) ^ (v_min + 3) * a = z then 4 / 63 else 0) +
        (if (5 : ZMod 9) ^ (v_min + 4) * a = z then 2 / 63 else 0) +
        (if (5 : ZMod 9) ^ (v_min + 5) * a = z then 1 / 63 else 0) := fun a => by
      unfold geomFold
      rw [Fin.sum_univ_eq_sum_range (fun r => if (inv2Q 3 2) ^ (v_min + r) * a = z then
        (1 - (1 - (1 / 2 : ℝ)) ^ syrPeriodQ 3 2)⁻¹ * (1 / 2) * (1 - 1 / 2) ^ r else 0)]
      rw [hT2, hinv2]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, add_zero]
      have c0 : (1 - (1 - (1 / 2 : ℝ)) ^ 6)⁻¹ * (1 / 2) * (1 - 1 / 2) ^ 0 = 32 / 63 := by norm_num
      have c1 : (1 - (1 - (1 / 2 : ℝ)) ^ 6)⁻¹ * (1 / 2) * (1 - 1 / 2) ^ 1 = 16 / 63 := by norm_num
      have c2 : (1 - (1 - (1 / 2 : ℝ)) ^ 6)⁻¹ * (1 / 2) * (1 - 1 / 2) ^ 2 = 8 / 63 := by norm_num
      have c3 : (1 - (1 - (1 / 2 : ℝ)) ^ 6)⁻¹ * (1 / 2) * (1 - 1 / 2) ^ 3 = 4 / 63 := by norm_num
      have c4 : (1 - (1 - (1 / 2 : ℝ)) ^ 6)⁻¹ * (1 / 2) * (1 - 1 / 2) ^ 4 = 2 / 63 := by norm_num
      have c5 : (1 - (1 - (1 / 2 : ℝ)) ^ 6)⁻¹ * (1 / 2) * (1 - 1 / 2) ^ 5 = 1 / 63 := by norm_num
      rw [c0, c1, c2, c3, c4, c5]
    change ∑ x : ZMod 3, ∑ r : Fin (syrPeriodQ 3 2),
        (if inv2Q 3 2 ^ (v_min + r.val) * qLiftMap 3 1 x = z
         then syrLawQV 3 v_min (1 / 2) 1 x * geomFold (1 / 2) (syrPeriodQ 3 2) r else 0) = _
    rw [hsum3]
    have hpull : ∀ x : ZMod 3,
        (∑ r : Fin (syrPeriodQ 3 2),
          if inv2Q 3 2 ^ (v_min + r.val) * qLiftMap 3 1 x = z
          then syrLawQV 3 v_min (1 / 2) 1 x * geomFold (1 / 2) (syrPeriodQ 3 2) r else 0) =
        syrLawQV 3 v_min (1 / 2) 1 x *
          ∑ r : Fin (syrPeriodQ 3 2),
            if inv2Q 3 2 ^ (v_min + r.val) * qLiftMap 3 1 x = z
            then geomFold (1 / 2) (syrPeriodQ 3 2) r else 0 := fun x => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => by split_ifs <;> ring)
    rw [hpull 0, hpull 1, hpull 2, hμ0, zero_mul, zero_add, hq1, hq2, hrsum 4, hrsum 7]
  have hm0 := syrLawQV_mod3_eval 0 |>.1 (by decide)
  have hm1 := syrLawQV_mod3_eval 1 |>.2 (by decide)
  have h54 : (5 : ZMod 9) ^ 0 * 4 = 4 ∧ (5 : ZMod 9) ^ 1 * 4 = 2 ∧ (5 : ZMod 9) ^ 2 * 4 = 1 ∧
      (5 : ZMod 9) ^ 3 * 4 = 5 ∧ (5 : ZMod 9) ^ 4 * 4 = 7 ∧ (5 : ZMod 9) ^ 5 * 4 = 8 ∧
      (5 : ZMod 9) ^ 6 * 4 = 4 := by decide
  have h57 : (5 : ZMod 9) ^ 0 * 7 = 7 ∧ (5 : ZMod 9) ^ 1 * 7 = 8 ∧ (5 : ZMod 9) ^ 2 * 7 = 4 ∧
      (5 : ZMod 9) ^ 3 * 7 = 2 ∧ (5 : ZMod 9) ^ 4 * 7 = 1 ∧ (5 : ZMod 9) ^ 5 * 7 = 5 ∧
      (5 : ZMod 9) ^ 6 * 7 = 7 := by decide
  have hite9 : ∀ (a b : ZMod 9) (c : ℝ), (if a = b then c else 0) = if a.val = b.val then c else 0 := fun a b c => by
    by_cases h : a = b
    · subst h; simp
    · have hv : a.val ≠ b.val := fun hv => h (ZMod.val_injective 9 hv)
      simp [h, hv]
  have hv9 : (0 : ZMod 9).val = 0 ∧ (1 : ZMod 9).val = 1 ∧ (2 : ZMod 9).val = 2 ∧
      (3 : ZMod 9).val = 3 ∧ (4 : ZMod 9).val = 4 ∧ (5 : ZMod 9).val = 5 ∧
      (6 : ZMod 9).val = 6 ∧ (7 : ZMod 9).val = 7 ∧ (8 : ZMod 9).val = 8 := by decide
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [hexpand 0, hm0.2.1, hm0.2.2];
       simp only [Nat.zero_add, h54.1, h54.2.1, h54.2.2.1, h54.2.2.2.1, h54.2.2.2.2.1, h54.2.2.2.2.2.1,
         h57.1, h57.2.1, h57.2.2.1, h57.2.2.2.1, h57.2.2.2.2.1, h57.2.2.2.2.2.1, hite9,
         hv9.1, hv9.2.1, hv9.2.2.1, hv9.2.2.2.1, hv9.2.2.2.2.1, hv9.2.2.2.2.2.1,
         hv9.2.2.2.2.2.2.1, hv9.2.2.2.2.2.2.2.1, hv9.2.2.2.2.2.2.2.2];
       norm_num)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [hexpand 1, hm1.2.1, hm1.2.2];
       simp only [show 1 + 1 = 2 by decide, show 1 + 2 = 3 by decide, show 1 + 3 = 4 by decide,
         show 1 + 4 = 5 by decide, show 1 + 5 = 6 by decide,
         h54.2.1, h54.2.2.1, h54.2.2.2.1, h54.2.2.2.2.1, h54.2.2.2.2.2.1, h54.2.2.2.2.2.2,
         h57.2.1, h57.2.2.1, h57.2.2.2.1, h57.2.2.2.2.1, h57.2.2.2.2.2.1, h57.2.2.2.2.2.2, hite9,
         hv9.1, hv9.2.1, hv9.2.2.1, hv9.2.2.2.1, hv9.2.2.2.2.1, hv9.2.2.2.2.2.1,
         hv9.2.2.2.2.2.2.1, hv9.2.2.2.2.2.2.2.1, hv9.2.2.2.2.2.2.2.2];
       norm_num)

/-- **Theorem 4.1 (`[MV3A / MT3 / MP3A]` Exact `k`-Step Garsia–Shannon Duality, All-`k`
Fourier–Rényi-2–Plünnecke–Ruzsa Master Bridge, `L = 1` `3`-Model Invariance, & Exact `L = 2`
(`ZMod 9`) `L^2`/`E_+`/`K` Blindness vs Strict `Δ_dbl`/`d_R` Separation)**:
1. **Exact `[MV3A]` `k`-Step Garsia–Shannon Duality & `SHIFT` `k = 4` Collision**:
   - `∀` odd `q ≥ 3, v_min, p ∈ (0, 1), L, k ≥ 1`: `0 ≤ condBackGarsiaEnt q v_min p L k` AND
     `condFiberEnt q L (L + k) (Nat.le_add_right L k) (syrLawQV q v_min p (L + k)) = finEnt (syrKStepLaw q v_min p (L + k) k) - condBackGarsiaEnt q v_min p L k ≤ finEnt (syrKStepLaw q v_min p (L + k) k)`;
   - `∀ N : ℕ`, the `3x + 1` `SHIFT` words `(0, 0, 4, 0)` and `(1, 0, 1, 2)` collide identically at
     `((inv2Q 3 N) ^ 4, (inv2Q 3 N) ^ 4 * 55)` in `ZMod (3 ^ N) × ZMod (3 ^ N)`;
2. **Exact Additive Energy & All-`k` Fourier–Rényi-2–Plünnecke–Ruzsa Bridge (`∀ N ≥ 1, k ≥ 1, μ` prob)**:
   - `addEnergy N μ = l2Mass N (convAddN N μ μ) = l2Mass N (convSubN N μ μ)`,
     `(N : ℝ) * addEnergy N μ = ∑ ξ, (dftMagSqN N μ ξ) ^ 2`, `1 ≤ ruzsaK N μ`;
   - `(N : ℝ) * l2Mass N (convPowN N k μ) = ∑ ξ, (dftMagSqN N μ ξ) ^ k`;
   - **`klUnif N μ ≤ ((k - 1 : ℕ) : ℝ) * entDoub N μ + Real.log (∑ ξ : ZMod N, (dftMagSqN N μ ξ) ^ k)`**;
3. **Exact `L = 1` (`ZMod 3`) `3`-Model Invariance (`∀ v_min : ℕ` — `SHIFT / TRUE / V ≥ 2`)**:
   `l2Mass 3 (syrLawQV 3 v_min (1 / 2) 1) = 5 / 9`,
   `addEnergy 3 (syrLawQV 3 v_min (1 / 2) 1) = 11 / 27`, AND
   `ruzsaK 3 (syrLawQV 3 v_min (1 / 2) 1) = 15 / 11`;
4. **Exact `L = 2` (`ZMod 9`) `L^2`/`E_+`/`K`/`H(X + X')` Blindness vs Strict `Δ_dbl`/`d_R` Separation**:
   For `μ_SHIFT := syrLawQV 3 0 (1 / 2) 2` and `μ_TRUE := syrLawQV 3 1 (1 / 2) 2`:
   - `l2Mass 9 μ_TRUE = 5 / 21 ∧ l2Mass 9 μ_SHIFT = 5 / 21`;
   - `∀ z : ZMod 9, convAddN 9 μ_TRUE μ_TRUE z = convAddN 9 μ_SHIFT μ_SHIFT (-z)`;
   - `addEnergy 9 μ_TRUE = 187 / 1323 ∧ addEnergy 9 μ_SHIFT = 187 / 1323`;
   - `ruzsaK 9 μ_TRUE = 315 / 187 ∧ ruzsaK 9 μ_SHIFT = 315 / 187`;
   - `entH 9 (convAddN 9 μ_TRUE μ_TRUE) = entH 9 (convAddN 9 μ_SHIFT μ_SHIFT)`;
   - **YET `entDoub 9 μ_TRUE - entDoub 9 μ_SHIFT = (1 / 21 : ℝ) * Real.log ((11 : ℝ) ^ (11 : ℕ) / ((2 : ℝ) ^ (4 : ℕ) * (3 : ℝ) ^ (21 : ℕ)))` AND `(25 / 1000 : ℝ) < entDoub 9 μ_TRUE - entDoub 9 μ_SHIFT`**! -/
theorem exact_k_step_garsia_fourier_renyi2_bridge_and_zmod9_entropic_separation :
    ((∀ (q : ℕ) [NeZero q], 3 ≤ q → q % 2 = 1 → ∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 →
        ∀ (L k : ℕ), 1 ≤ k →
          0 ≤ condBackGarsiaEnt q v_min p L k ∧
          condFiberEnt q L (L + k) (Nat.le_add_right L k) (syrLawQV q v_min p (L + k)) =
            finEnt (syrKStepLaw q v_min p (L + k) k) - condBackGarsiaEnt q v_min p L k ∧
          condFiberEnt q L (L + k) (Nat.le_add_right L k) (syrLawQV q v_min p (L + k)) ≤
            finEnt (syrKStepLaw q v_min p (L + k) k)) ∧
      (∀ N : ℕ,
        affStepQ 3 N 0 (affStepQ 3 N 4 (affStepQ 3 N 0 (affStepQ 3 N 0 (1, 0)))) =
          affStepQ 3 N 2 (affStepQ 3 N 1 (affStepQ 3 N 0 (affStepQ 3 N 1 (1, 0)))) ∧
        affStepQ 3 N 0 (affStepQ 3 N 4 (affStepQ 3 N 0 (affStepQ 3 N 0 (1, 0)))) =
          ((inv2Q 3 N) ^ 4, (inv2Q 3 N) ^ 4 * 55))) ∧
    (∀ (N k : ℕ) [NeZero N], 1 ≤ k → ∀ (μ : ZMod N → ℝ), IsProb μ →
      addEnergy N μ = l2Mass N (convAddN N μ μ) ∧
      addEnergy N μ = l2Mass N (convSubN N μ μ) ∧
      (N : ℝ) * addEnergy N μ = ∑ ξ : ZMod N, (dftMagSqN N μ ξ) ^ 2 ∧
      1 ≤ ruzsaK N μ ∧
      (N : ℝ) * l2Mass N (convPowN N k μ) = ∑ ξ : ZMod N, (dftMagSqN N μ ξ) ^ k ∧
      klUnif N μ ≤ ((k - 1 : ℕ) : ℝ) * entDoub N μ + Real.log (∑ ξ : ZMod N, (dftMagSqN N μ ξ) ^ k)) ∧
    (∀ v_min : ℕ,
      let μ1 := syrLawQV 3 v_min (1 / 2) 1
      l2Mass 3 μ1 = 5 / 9 ∧ addEnergy 3 μ1 = 11 / 27 ∧ ruzsaK 3 μ1 = 15 / 11) ∧
    (let μ0 := syrLawQV 3 0 (1 / 2) 2
     let μ1 := syrLawQV 3 1 (1 / 2) 2
     l2Mass 9 μ1 = 5 / 21 ∧ l2Mass 9 μ0 = 5 / 21 ∧
     (∀ z : ZMod 9, convAddN 9 μ1 μ1 z = convAddN 9 μ0 μ0 (-z)) ∧
     addEnergy 9 μ1 = 187 / 1323 ∧ addEnergy 9 μ0 = 187 / 1323 ∧
     ruzsaK 9 μ1 = 315 / 187 ∧ ruzsaK 9 μ0 = 315 / 187 ∧
     entH 9 (convAddN 9 μ1 μ1) = entH 9 (convAddN 9 μ0 μ0) ∧
     entDoub 9 μ1 - entDoub 9 μ0 =
       (1 / 21 : ℝ) * Real.log ((11 : ℝ) ^ (11 : ℕ) / ((2 : ℝ) ^ (4 : ℕ) * (3 : ℝ) ^ (21 : ℕ))) ∧
     (25 / 1000 : ℝ) < entDoub 9 μ1 - entDoub 9 μ0) := by
  refine ⟨⟨fun q _ hq hq_odd v p hp0 hp1 L k hk =>
      syrLawQV_k_step_garsia_shannon_duality q hq hq_odd v p hp0 hp1 L k hk,
    shift_k4_affine_collision_all_N⟩, ?_, ?_, ?_⟩
  · intro N k _ hk μ hμ
    have hE := addEnergy_identities N μ hμ
    have hK : 1 ≤ ruzsaK N μ := by
      unfold ruzsaK; exact (one_le_div hE.2.2.2.1).mpr hE.2.2.2.2
    have hPk : (N : ℝ) * l2Mass N (convPowN N k μ) = ∑ ξ : ZMod N, (dftMagSqN N μ ξ) ^ k := by
      unfold l2Mass
      rw [← dft_parseval_N N (convPowN N k μ)]
      exact Finset.sum_congr rfl (fun ξ _ => dftMagSqN_convPowN N k hk μ ξ)
    have hbridge : klUnif N μ ≤ ((k - 1 : ℕ) : ℝ) * entDoub N μ + Real.log (∑ ξ : ZMod N, (dftMagSqN N μ ξ) ^ k) := by
      have hpl := (entropic_ruzsa_triangle_data_processing_and_k_fold_plunnecke_calculus.2.2.2.2 N k hk μ hμ).2
      have hren := klUnif_le_log_renyi2 N (convPowN N k μ) (convPowN_isProb N k μ hμ)
      rw [hPk] at hren; linarith
    exact ⟨hE.1, hE.2.1, hE.2.2.1, hK, hPk, hbridge⟩
  · intro v_min; dsimp only
    let μ1 := syrLawQV 3 v_min (1 / 2) 1
    have hμ1 := syrLawQV_isProb 3 v_min (1 / 2) (by norm_num) (by norm_num) 1
    have hsum3 : ∀ g : ZMod 3 → ℝ, ∑ z : ZMod 3, g z = g 0 + g 1 + g 2 := fun g => by
      have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
      rw [huniv]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide, show (1 : ZMod 3) ≠ 2 by decide,
        or_self, not_false_eq_true]; ring
    have hl2 : l2Mass 3 μ1 = 5 / 9 := by
      unfold l2Mass; rw [hsum3]
      rcases Nat.mod_two_eq_zero_or_one v_min with h | h
      · rcases (syrLawQV_mod3_eval v_min).1 h with ⟨m0, m1, m2⟩
        dsimp only [μ1]; rw [m0, m1, m2]; norm_num
      · rcases (syrLawQV_mod3_eval v_min).2 h with ⟨m0, m1, m2⟩
        dsimp only [μ1]; rw [m0, m1, m2]; norm_num
    have hE : addEnergy 3 μ1 = 11 / 27 := by
      rw [(addEnergy_identities 3 μ1 hμ1).2.1]
      unfold l2Mass; rw [hsum3]
      have hsub : convSubN 3 μ1 μ1 0 = 5 / 9 ∧ convSubN 3 μ1 μ1 1 = 2 / 9 ∧ convSubN 3 μ1 μ1 2 = 2 / 9 := by
        rcases Nat.mod_two_eq_zero_or_one v_min with h | h
        · rcases (syrLawQV_mod3_eval v_min).1 h with ⟨m0, m1, m2⟩
          refine ⟨?_, ?_, ?_⟩ <;>
            (unfold convSubN; rw [hsum3];
             simp only [sub_zero, sub_self, show (0 : ZMod 3) - 1 = 2 by decide,
               show (0 : ZMod 3) - 2 = 1 by decide, show (1 : ZMod 3) - 2 = 2 by decide,
               show (2 : ZMod 3) - 1 = 1 by decide];
             dsimp only [μ1]; rw [m0, m1, m2]; norm_num)
        · rcases (syrLawQV_mod3_eval v_min).2 h with ⟨m0, m1, m2⟩
          refine ⟨?_, ?_, ?_⟩ <;>
            (unfold convSubN; rw [hsum3];
             simp only [sub_zero, sub_self, show (0 : ZMod 3) - 1 = 2 by decide,
               show (0 : ZMod 3) - 2 = 1 by decide, show (1 : ZMod 3) - 2 = 2 by decide,
               show (2 : ZMod 3) - 1 = 1 by decide];
             dsimp only [μ1]; rw [m0, m1, m2]; norm_num)
      rw [hsub.1, hsub.2.1, hsub.2.2]; norm_num
    have hK : ruzsaK 3 μ1 = 15 / 11 := by unfold ruzsaK; rw [hl2, hE]; norm_num
    exact ⟨hl2, hE, hK⟩
  · dsimp only
    let μ0 := syrLawQV 3 0 (1 / 2) 2
    let μ1 := syrLawQV 3 1 (1 / 2) 2
    have hμ0_prob := syrLawQV_isProb 3 0 (1 / 2) (by norm_num) (by norm_num) 2
    have hμ1_prob := syrLawQV_isProb 3 1 (1 / 2) (by norm_num) (by norm_num) 2
    rcases syrLawQV_zmod9_eval with ⟨⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩, ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩⟩
    have hl2_0 : l2Mass 9 μ0 = 5 / 21 := by
      unfold l2Mass; rw [sum_zmod9]; dsimp only [μ0]
      rw [a0, a1, a2, a3, a4, a5, a6, a7, a8]; norm_num
    have hl2_1 : l2Mass 9 μ1 = 5 / 21 := by
      unfold l2Mass; rw [sum_zmod9]; dsimp only [μ1]
      rw [b0, b1, b2, b3, b4, b5, b6, b7, b8]; norm_num
    have hadd0 : convAddN 9 μ0 μ0 0 = 8 / 63 ∧ convAddN 9 μ0 μ0 1 = 17 / 441 ∧ convAddN 9 μ0 μ0 2 = 68 / 441 ∧
        convAddN 9 μ0 μ0 3 = 8 / 63 ∧ convAddN 9 μ0 μ0 4 = 20 / 441 ∧ convAddN 9 μ0 μ0 5 = 16 / 147 ∧
        convAddN 9 μ0 μ0 6 = 4 / 21 ∧ convAddN 9 μ0 μ0 7 = 4 / 147 ∧ convAddN 9 μ0 μ0 8 = 80 / 441 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (unfold convAddN; rw [sum_zmod9]; dsimp only [μ0];
         simp only [show (0 : ZMod 9) - 0 = 0 by decide, show (0 : ZMod 9) - 1 = 8 by decide,
           show (0 : ZMod 9) - 2 = 7 by decide, show (0 : ZMod 9) - 3 = 6 by decide,
           show (0 : ZMod 9) - 4 = 5 by decide, show (0 : ZMod 9) - 5 = 4 by decide,
           show (0 : ZMod 9) - 6 = 3 by decide, show (0 : ZMod 9) - 7 = 2 by decide,
           show (0 : ZMod 9) - 8 = 1 by decide,
           show (1 : ZMod 9) - 0 = 1 by decide, show (1 : ZMod 9) - 1 = 0 by decide,
           show (1 : ZMod 9) - 2 = 8 by decide, show (1 : ZMod 9) - 3 = 7 by decide,
           show (1 : ZMod 9) - 4 = 6 by decide, show (1 : ZMod 9) - 5 = 5 by decide,
           show (1 : ZMod 9) - 6 = 4 by decide, show (1 : ZMod 9) - 7 = 3 by decide,
           show (1 : ZMod 9) - 8 = 2 by decide,
           show (2 : ZMod 9) - 0 = 2 by decide, show (2 : ZMod 9) - 1 = 1 by decide,
           show (2 : ZMod 9) - 2 = 0 by decide, show (2 : ZMod 9) - 3 = 8 by decide,
           show (2 : ZMod 9) - 4 = 7 by decide, show (2 : ZMod 9) - 5 = 6 by decide,
           show (2 : ZMod 9) - 6 = 5 by decide, show (2 : ZMod 9) - 7 = 4 by decide,
           show (2 : ZMod 9) - 8 = 3 by decide,
           show (3 : ZMod 9) - 0 = 3 by decide, show (3 : ZMod 9) - 1 = 2 by decide,
           show (3 : ZMod 9) - 2 = 1 by decide, show (3 : ZMod 9) - 3 = 0 by decide,
           show (3 : ZMod 9) - 4 = 8 by decide, show (3 : ZMod 9) - 5 = 7 by decide,
           show (3 : ZMod 9) - 6 = 6 by decide, show (3 : ZMod 9) - 7 = 5 by decide,
           show (3 : ZMod 9) - 8 = 4 by decide,
           show (4 : ZMod 9) - 0 = 4 by decide, show (4 : ZMod 9) - 1 = 3 by decide,
           show (4 : ZMod 9) - 2 = 2 by decide, show (4 : ZMod 9) - 3 = 1 by decide,
           show (4 : ZMod 9) - 4 = 0 by decide, show (4 : ZMod 9) - 5 = 8 by decide,
           show (4 : ZMod 9) - 6 = 7 by decide, show (4 : ZMod 9) - 7 = 6 by decide,
           show (4 : ZMod 9) - 8 = 5 by decide,
           show (5 : ZMod 9) - 0 = 5 by decide, show (5 : ZMod 9) - 1 = 4 by decide,
           show (5 : ZMod 9) - 2 = 3 by decide, show (5 : ZMod 9) - 3 = 2 by decide,
           show (5 : ZMod 9) - 4 = 1 by decide, show (5 : ZMod 9) - 5 = 0 by decide,
           show (5 : ZMod 9) - 6 = 8 by decide, show (5 : ZMod 9) - 7 = 7 by decide,
           show (5 : ZMod 9) - 8 = 6 by decide,
           show (6 : ZMod 9) - 0 = 6 by decide, show (6 : ZMod 9) - 1 = 5 by decide,
           show (6 : ZMod 9) - 2 = 4 by decide, show (6 : ZMod 9) - 3 = 3 by decide,
           show (6 : ZMod 9) - 4 = 2 by decide, show (6 : ZMod 9) - 5 = 1 by decide,
           show (6 : ZMod 9) - 6 = 0 by decide, show (6 : ZMod 9) - 7 = 8 by decide,
           show (6 : ZMod 9) - 8 = 7 by decide,
           show (7 : ZMod 9) - 0 = 7 by decide, show (7 : ZMod 9) - 1 = 6 by decide,
           show (7 : ZMod 9) - 2 = 5 by decide, show (7 : ZMod 9) - 3 = 4 by decide,
           show (7 : ZMod 9) - 4 = 3 by decide, show (7 : ZMod 9) - 5 = 2 by decide,
           show (7 : ZMod 9) - 6 = 1 by decide, show (7 : ZMod 9) - 7 = 0 by decide,
           show (7 : ZMod 9) - 8 = 8 by decide,
           show (8 : ZMod 9) - 0 = 8 by decide, show (8 : ZMod 9) - 1 = 7 by decide,
           show (8 : ZMod 9) - 2 = 6 by decide, show (8 : ZMod 9) - 3 = 5 by decide,
           show (8 : ZMod 9) - 4 = 4 by decide, show (8 : ZMod 9) - 5 = 3 by decide,
           show (8 : ZMod 9) - 6 = 2 by decide, show (8 : ZMod 9) - 7 = 1 by decide,
           show (8 : ZMod 9) - 8 = 0 by decide];
         rw [a0, a1, a2, a3, a4, a5, a6, a7, a8]; norm_num)
    have hadd1 : convAddN 9 μ1 μ1 0 = 8 / 63 ∧ convAddN 9 μ1 μ1 1 = 80 / 441 ∧ convAddN 9 μ1 μ1 2 = 4 / 147 ∧
        convAddN 9 μ1 μ1 3 = 4 / 21 ∧ convAddN 9 μ1 μ1 4 = 16 / 147 ∧ convAddN 9 μ1 μ1 5 = 20 / 441 ∧
        convAddN 9 μ1 μ1 6 = 8 / 63 ∧ convAddN 9 μ1 μ1 7 = 68 / 441 ∧ convAddN 9 μ1 μ1 8 = 17 / 441 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (unfold convAddN; rw [sum_zmod9]; dsimp only [μ1];
         simp only [show (0 : ZMod 9) - 0 = 0 by decide, show (0 : ZMod 9) - 1 = 8 by decide,
           show (0 : ZMod 9) - 2 = 7 by decide, show (0 : ZMod 9) - 3 = 6 by decide,
           show (0 : ZMod 9) - 4 = 5 by decide, show (0 : ZMod 9) - 5 = 4 by decide,
           show (0 : ZMod 9) - 6 = 3 by decide, show (0 : ZMod 9) - 7 = 2 by decide,
           show (0 : ZMod 9) - 8 = 1 by decide,
           show (1 : ZMod 9) - 0 = 1 by decide, show (1 : ZMod 9) - 1 = 0 by decide,
           show (1 : ZMod 9) - 2 = 8 by decide, show (1 : ZMod 9) - 3 = 7 by decide,
           show (1 : ZMod 9) - 4 = 6 by decide, show (1 : ZMod 9) - 5 = 5 by decide,
           show (1 : ZMod 9) - 6 = 4 by decide, show (1 : ZMod 9) - 7 = 3 by decide,
           show (1 : ZMod 9) - 8 = 2 by decide,
           show (2 : ZMod 9) - 0 = 2 by decide, show (2 : ZMod 9) - 1 = 1 by decide,
           show (2 : ZMod 9) - 2 = 0 by decide, show (2 : ZMod 9) - 3 = 8 by decide,
           show (2 : ZMod 9) - 4 = 7 by decide, show (2 : ZMod 9) - 5 = 6 by decide,
           show (2 : ZMod 9) - 6 = 5 by decide, show (2 : ZMod 9) - 7 = 4 by decide,
           show (2 : ZMod 9) - 8 = 3 by decide,
           show (3 : ZMod 9) - 0 = 3 by decide, show (3 : ZMod 9) - 1 = 2 by decide,
           show (3 : ZMod 9) - 2 = 1 by decide, show (3 : ZMod 9) - 3 = 0 by decide,
           show (3 : ZMod 9) - 4 = 8 by decide, show (3 : ZMod 9) - 5 = 7 by decide,
           show (3 : ZMod 9) - 6 = 6 by decide, show (3 : ZMod 9) - 7 = 5 by decide,
           show (3 : ZMod 9) - 8 = 4 by decide,
           show (4 : ZMod 9) - 0 = 4 by decide, show (4 : ZMod 9) - 1 = 3 by decide,
           show (4 : ZMod 9) - 2 = 2 by decide, show (4 : ZMod 9) - 3 = 1 by decide,
           show (4 : ZMod 9) - 4 = 0 by decide, show (4 : ZMod 9) - 5 = 8 by decide,
           show (4 : ZMod 9) - 6 = 7 by decide, show (4 : ZMod 9) - 7 = 6 by decide,
           show (4 : ZMod 9) - 8 = 5 by decide,
           show (5 : ZMod 9) - 0 = 5 by decide, show (5 : ZMod 9) - 1 = 4 by decide,
           show (5 : ZMod 9) - 2 = 3 by decide, show (5 : ZMod 9) - 3 = 2 by decide,
           show (5 : ZMod 9) - 4 = 1 by decide, show (5 : ZMod 9) - 5 = 0 by decide,
           show (5 : ZMod 9) - 6 = 8 by decide, show (5 : ZMod 9) - 7 = 7 by decide,
           show (5 : ZMod 9) - 8 = 6 by decide,
           show (6 : ZMod 9) - 0 = 6 by decide, show (6 : ZMod 9) - 1 = 5 by decide,
           show (6 : ZMod 9) - 2 = 4 by decide, show (6 : ZMod 9) - 3 = 3 by decide,
           show (6 : ZMod 9) - 4 = 2 by decide, show (6 : ZMod 9) - 5 = 1 by decide,
           show (6 : ZMod 9) - 6 = 0 by decide, show (6 : ZMod 9) - 7 = 8 by decide,
           show (6 : ZMod 9) - 8 = 7 by decide,
           show (7 : ZMod 9) - 0 = 7 by decide, show (7 : ZMod 9) - 1 = 6 by decide,
           show (7 : ZMod 9) - 2 = 5 by decide, show (7 : ZMod 9) - 3 = 4 by decide,
           show (7 : ZMod 9) - 4 = 3 by decide, show (7 : ZMod 9) - 5 = 2 by decide,
           show (7 : ZMod 9) - 6 = 1 by decide, show (7 : ZMod 9) - 7 = 0 by decide,
           show (7 : ZMod 9) - 8 = 8 by decide,
           show (8 : ZMod 9) - 0 = 8 by decide, show (8 : ZMod 9) - 1 = 7 by decide,
           show (8 : ZMod 9) - 2 = 6 by decide, show (8 : ZMod 9) - 3 = 5 by decide,
           show (8 : ZMod 9) - 4 = 4 by decide, show (8 : ZMod 9) - 5 = 3 by decide,
           show (8 : ZMod 9) - 6 = 2 by decide, show (8 : ZMod 9) - 7 = 1 by decide,
           show (8 : ZMod 9) - 8 = 0 by decide];
         rw [b0, b1, b2, b3, b4, b5, b6, b7, b8]; norm_num)
    have hneg_eq : ∀ z : ZMod 9, convAddN 9 μ1 μ1 z = convAddN 9 μ0 μ0 (-z) := by
      have hcases : ∀ w : ZMod 9, w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 := by decide
      intro z
      rcases hcases z with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [neg_zero]; rw [hadd1.1, hadd0.1]
      · rw [show -(1 : ZMod 9) = 8 by decide, hadd1.2.1, hadd0.2.2.2.2.2.2.2.2]
      · rw [show -(2 : ZMod 9) = 7 by decide, hadd1.2.2.1, hadd0.2.2.2.2.2.2.2.1]
      · rw [show -(3 : ZMod 9) = 6 by decide, hadd1.2.2.2.1, hadd0.2.2.2.2.2.2.1]
      · rw [show -(4 : ZMod 9) = 5 by decide, hadd1.2.2.2.2.1, hadd0.2.2.2.2.2.1]
      · rw [show -(5 : ZMod 9) = 4 by decide, hadd1.2.2.2.2.2.1, hadd0.2.2.2.2.1]
      · rw [show -(6 : ZMod 9) = 3 by decide, hadd1.2.2.2.2.2.2.1, hadd0.2.2.2.1]
      · rw [show -(7 : ZMod 9) = 2 by decide, hadd1.2.2.2.2.2.2.2.1, hadd0.2.2.1]
      · rw [show -(8 : ZMod 9) = 1 by decide, hadd1.2.2.2.2.2.2.2.2, hadd0.2.1]
    have hE0 : addEnergy 9 μ0 = 187 / 1323 := by
      rw [(addEnergy_identities 9 μ0 hμ0_prob).1]; unfold l2Mass; rw [sum_zmod9]
      rw [hadd0.1, hadd0.2.1, hadd0.2.2.1, hadd0.2.2.2.1, hadd0.2.2.2.2.1,
        hadd0.2.2.2.2.2.1, hadd0.2.2.2.2.2.2.1, hadd0.2.2.2.2.2.2.2.1, hadd0.2.2.2.2.2.2.2.2]; norm_num
    have hE1 : addEnergy 9 μ1 = 187 / 1323 := by
      rw [(addEnergy_identities 9 μ1 hμ1_prob).1]; unfold l2Mass; rw [sum_zmod9]
      rw [hadd1.1, hadd1.2.1, hadd1.2.2.1, hadd1.2.2.2.1, hadd1.2.2.2.2.1,
        hadd1.2.2.2.2.2.1, hadd1.2.2.2.2.2.2.1, hadd1.2.2.2.2.2.2.2.1, hadd1.2.2.2.2.2.2.2.2]; norm_num
    have hK0 : ruzsaK 9 μ0 = 315 / 187 := by unfold ruzsaK; rw [hl2_0, hE0]; norm_num
    have hK1 : ruzsaK 9 μ1 = 315 / 187 := by unfold ruzsaK; rw [hl2_1, hE1]; norm_num
    have hHadd_eq : entH 9 (convAddN 9 μ1 μ1) = entH 9 (convAddN 9 μ0 μ0) := by
      have hfn : convAddN 9 μ1 μ1 = negLaw 9 (convAddN 9 μ0 μ0) := funext hneg_eq
      rw [hfn, entH_negLaw]
    -- Exact closed-form entropy separation: H(μ0) - H(μ1) = (1/21) log (11^11 / (2^4 * 3^21))
    have hH_diff : entH 9 μ0 - entH 9 μ1 =
        (1 / 21 : ℝ) * Real.log ((11 : ℝ) ^ (11 : ℕ) / ((2 : ℝ) ^ (4 : ℕ) * (3 : ℝ) ^ (21 : ℕ))) := by
      have hH0 : entH 9 μ0 = Real.log 21 - (44 / 21 : ℝ) * Real.log 2 := by
        unfold entH finEnt; rw [sum_zmod9]; dsimp only [μ0]
        rw [a0, a1, a2, a3, a4, a5, a6, a7, a8]
        simp only [zero_mul, zero_add, add_zero]
        have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
        rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
          Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
          Real.log_one, h4, h8, Real.log_pow, Real.log_pow]; push_cast; ring
      have hH1 : entH 9 μ1 =
          Real.log 21 + Real.log 3 - (40 / 21 : ℝ) * Real.log 2 - (11 / 21 : ℝ) * Real.log 11 := by
        unfold entH finEnt; rw [sum_zmod9]; dsimp only [μ1]
        rw [b0, b1, b2, b3, b4, b5, b6, b7, b8]
        simp only [zero_mul, zero_add, add_zero]
        have h63 : (63 : ℝ) = 21 * 3 := by norm_num
        have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
        have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
        have h22 : (22 : ℝ) = 2 * 11 := by norm_num
        rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
          Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
          Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
          h63, Real.log_mul (by norm_num) (by norm_num),
          h4, h8, h16, h22, Real.log_mul (by norm_num) (by norm_num),
          Real.log_pow, Real.log_pow, Real.log_pow]; push_cast; ring
      have hlog_rhs : Real.log ((11 : ℝ) ^ (11 : ℕ) / ((2 : ℝ) ^ (4 : ℕ) * (3 : ℝ) ^ (21 : ℕ))) =
          11 * Real.log 11 - 4 * Real.log 2 - 21 * Real.log 3 := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow, Real.log_pow]; push_cast; ring
      rw [hH0, hH1, hlog_rhs]; ring
    have hD_diff : entDoub 9 μ1 - entDoub 9 μ0 =
        (1 / 21 : ℝ) * Real.log ((11 : ℝ) ^ (11 : ℕ) / ((2 : ℝ) ^ (4 : ℕ) * (3 : ℝ) ^ (21 : ℕ))) := by
      unfold entDoub; rw [hHadd_eq]; linarith
    have hD_gt : (25 / 1000 : ℝ) < entDoub 9 μ1 - entDoub 9 μ0 := by
      rw [hD_diff]
      have hexp : Real.exp (21 / 40 : ℝ) < (11 : ℝ) ^ (11 : ℕ) / ((2 : ℝ) ^ (4 : ℕ) * (3 : ℝ) ^ (21 : ℕ)) := by
        have hb := exp_upper_bound4 (x := 21 / 40) (by norm_num) (by norm_num)
        have hnum : (1 : ℝ) + 21 / 40 + (21 / 40) ^ 2 / 2 + (21 / 40) ^ 3 / 6 + (21 / 40) ^ 4 * 5 / 96 <
            (11 : ℝ) ^ (11 : ℕ) / ((2 : ℝ) ^ (4 : ℕ) * (3 : ℝ) ^ (21 : ℕ)) := by norm_num
        linarith
      have hlog := (Real.lt_log_iff_exp_lt (by positivity : (0 : ℝ) < (11 : ℝ) ^ (11 : ℕ) / ((2 : ℝ) ^ (4 : ℕ) * (3 : ℝ) ^ (21 : ℕ)))).mpr hexp
      linarith
    exact ⟨hl2_1, hl2_0, hneg_eq, hE1, hE0, hK1, hK0, hHadd_eq, hD_diff, hD_gt⟩


/-!
## Section 5: Unified Phase 25 Pillar 1 Milestone Wave 35 Master Capstone
-/

/-- **Master Theorem (Phase 25 Pillar 1 Milestone Wave 35 — Complete Entropic Ruzsa Calculus,
All-`k` Entropic Plünnecke–Ruzsa & Fourier–Rényi-2 Bridge, Exact Conditional Fiber-Doubling,
Exact `[MV3A]` Left–Right IFS & `k`-Step Garsia–Shannon Duality, `mod 3` `(4/3) log 2 - (5/9) log 5`
Ruzsa Flatness Law, Universal `3x + 1` vs `5x + 1` Permanent Per-Level Fiber-Doubling Deficit, &
Exact `L = 2` (`ZMod 9`) `L^2`/`E_+`/`K` Blindness vs Strict `Δ_dbl` Separation)**:
Unifies ALL four flagship pure-theory theorems of Wave 35 in a single self-contained pure-`ℝ`
module (`0` `ℂ`, `0` measure theory, `0` `Collatz/` deps, `0` finite tables, `0` linter overrides). -/
theorem wall_one_wave35_ruzsa_calculus_fiber_doubling_and_five_x_plus_one_deficit_master :
    (∀ (N : ℕ) [NeZero N] (μ ν ρ : ZMod N → ℝ), IsProb μ → IsProb ν → IsProb ρ →
      entRuzsa N μ ρ ≤ entRuzsa N μ ν + entRuzsa N ν ρ ∧
      (1 / 2) * entRuzsa N μ μ ≤ entDoub N μ ∧
      entDoub N μ ≤ 2 * entRuzsa N μ μ) ∧
    (∀ (q m L : ℕ) (h : m ≤ L) [NeZero (q ^ L)] [NeZero (q ^ m)] (μ : ZMod (q ^ L) → ℝ),
      IsProb μ →
      0 ≤ fiberDoubDeficit q m L h μ ∧
      entDoub (q ^ L) μ = entDoub (q ^ m) (projLawQ q m L h μ) + fiberDoubDeficit q m L h μ) ∧
    (∀ (q : ℕ) [NeZero q], 3 ≤ q → q % 2 = 1 → ∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ L : ℕ,
      projLawQ q L (L + 1) (Nat.le_succ L) (syrLawQV q v_min p (L + 1)) = syrLawQV q v_min p L ∧
      condFiberEnt q L (L + 1) (Nat.le_succ L) (syrLawQV q v_min p (L + 1)) =
        finEnt (geomFold p (syrPeriodQ q (L + 1))) - condBackStepEnt q v_min p L ∧
      condFiberEnt q L (L + 1) (Nat.le_succ L) (syrLawQV q v_min p (L + 1)) < geomH p) ∧
    (∀ v_min : ℕ,
      entRuzsa 3 (syrLawQV 3 v_min (1 / 2) 1) (syrLawQV 3 v_min (1 / 2) 1) -
          entDoub 3 (syrLawQV 3 v_min (1 / 2) 1) =
        (4 / 3 : ℝ) * Real.log 2 - (5 / 9 : ℝ) * Real.log 5 ∧
      (3 / 100 : ℝ) < (4 / 3 : ℝ) * Real.log 2 - (5 / 9 : ℝ) * Real.log 5 ∧
      (4 / 3 : ℝ) * Real.log 2 - (5 / 9 : ℝ) * Real.log 5 < (31 / 1000 : ℝ)) ∧
    (∀ (q : ℕ) [NeZero q], 5 ≤ q → q % 2 = 1 → ∀ (v_min : ℕ) (L : ℕ), 1 ≤ L →
      (223 / 1000 : ℝ) < condFiberKL q (L - 1) L (Nat.sub_le L 1) (syrLawQV q v_min (1 / 2) L) ∧
      ∀ k : ℕ, 2 ≤ k →
        (223 / 1000 : ℝ) * (L : ℝ) - klUnif (q ^ L) (convPowN (q ^ L) k (syrLawQV q v_min (1 / 2) L)) <
          ((k - 1 : ℕ) : ℝ) * entDoub (q ^ L) (syrLawQV q v_min (1 / 2) L)) ∧
    (∀ (N k : ℕ) [NeZero N], 1 ≤ k → ∀ (μ : ZMod N → ℝ), IsProb μ →
      klUnif N μ ≤ ((k - 1 : ℕ) : ℝ) * entDoub N μ + Real.log (∑ ξ : ZMod N, (dftMagSqN N μ ξ) ^ k)) ∧
    (let μ0 := syrLawQV 3 0 (1 / 2) 2
     let μ1 := syrLawQV 3 1 (1 / 2) 2
     l2Mass 9 μ1 = l2Mass 9 μ0 ∧
     addEnergy 9 μ1 = addEnergy 9 μ0 ∧
     ruzsaK 9 μ1 = ruzsaK 9 μ0 ∧
     entH 9 (convAddN 9 μ1 μ1) = entH 9 (convAddN 9 μ0 μ0) ∧
     (25 / 1000 : ℝ) < entDoub 9 μ1 - entDoub 9 μ0) := by
  have h1 := entropic_ruzsa_triangle_data_processing_and_k_fold_plunnecke_calculus
  have h2 := exact_conditional_fiber_doubling_chain_rule_and_quotient_kl_telescoping
  have h3 := exact_projective_syr_walk_ifs_duality_mod3_flatness_and_five_x_plus_one_deficit
  have h4 := exact_k_step_garsia_fourier_renyi2_bridge_and_zmod9_entropic_separation
  refine ⟨fun N _ μ ν ρ hμ hν hρ => ⟨(h1.2.1 N μ ν ρ hμ hν hρ).2.2, (h1.2.2.1 N μ hμ).1, (h1.2.2.1 N μ hμ).2⟩,
    fun q m L h _ _ μ hμ => ⟨(h2.2.2.1 q m L h μ μ hμ hμ).2.2, (h2.2.2.2 q m L h μ hμ).1⟩,
    fun q _ hq hq_odd v p hp0 hp1 L =>
      ⟨(h3.1 q hq hq_odd v p hp0 hp1 L).1, (h3.1 q hq hq_odd v p hp0 hp1 L).2.2.1,
       (h3.1 q hq hq_odd v p hp0 hp1 L).2.2.2.1⟩,
    fun v => ⟨(h3.2.1 v).1, (h3.2.1 v).2.1, (h3.2.1 v).2.2.1⟩,
    fun q _ hq hq_odd v L hL => ⟨(h3.2.2.2 q hq hq_odd v L hL).1, (h3.2.2.2 q hq hq_odd v L hL).2.2⟩,
    fun N k _ hk μ hμ => (h4.2.1 N k hk μ hμ).2.2.2.2.2, ?_⟩
  rcases h4.2.2.2 with ⟨hl1, hl0, _, he1, he0, hk1, hk0, hha, _, hgt⟩
  exact ⟨hl1.trans hl0.symm, he1.trans he0.symm, hk1.trans hk0.symm, hha, hgt⟩

end WallOneRuzsaEntropicCalculusConditionalFiberDoublingAndFiveXPlusOneDeficit

end
