module

public import Collatz.SUnitAndZsigmondyCycleTheory
public import Collatz.ModularCollatzEquidistribution

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Collatz Modular Expander Digraph `G_m`, Exact `m = 5` Golden-Ratio Eigenvalue, Quotient Spectral Inheritance, Dual Fourier Walk, & Non-Normal `L^2` Cutoff

Establishes the spectral, graph-theoretic, and harmonic-analytic theory of the `2`-regular
Collatz Schreier digraph `G_m` on `ZMod m` (`Nat.Coprime m 6`) and its Markov operator
`(P_m f)(x) = (1/2) f(2⁻¹ x) + (1/2) f(2⁻¹ (3 x + 1))`:

1. **Part 1 — Exact `2`-Regular Collatz Schreier Digraph `G_m`, Girth, Short Cycles, &
   `O(log m)` Diameter Bounds**:
   - Exact `2`-in-regular and `2`-out-regular structure (`modExpDigraph_two_regular`),
   - Exact self-loop classification `{0, -1}` (`modExpAdj_self_iff`, girth `= 1`),
   - Exact shortest length-`≥ 2` directed cycle `{1, 2}` (`modExpDigraph_twoCycle_one_two`,
     and uniqueness for `Nat.Coprime m 30`),
   - Exact logarithmic diameter lower bound `m + 1 ≤ 2^(d + 1)` / `Nat.clog 2 m - 1 ≤ d`
     (`modExpDigraph_diam_lower_bound`), universal constructive diameter upper bound
     `diam(G_m) ≤ 2 (m - 1)` (`modExpDigraph_diam_upper_bound`), and exact certified diameters
     for `m = 5, 7, 11, 13` (`4, 5, 5, 6`).
2. **Part 2 — Exact Symmetrized Operators (`P_m P_m^*`, `P_m^* P_m`), Fixed-Point `x_* = -2⁻¹`
   Unit-Norm Collapse, & Elementary Non-Normal Lower Bounds**:
   - Exact operator identities `P_m P_m^* = (1/2) I + (1/4) (U_{3x+1} + U_{3x+1}^{-1})` and
     `P_m^* P_m = (1/2) I + (1/4) (U_{3y+2⁻¹} + U_{3y+2⁻¹}^{-1})` with unitary conjugation,
   - Unique fixed point `x_* = -2⁻¹` of `3x + 1` yielding `g_0(-2⁻¹) = g_1(-2⁻¹) = -4⁻¹`
     and exact 1-step singular value `‖P_m|_{1^⊥}‖_2 = 1`,
   - Universal TV mixing lower bound `1 - 2^k / m ≤ TV((P_m^*)^k δ_r, unif)` and elementary
     fixed-`k` `L^2` lower bound.
3. **Part 3 — Exact `m = 5` Spectrum (`ρ(P_5|_{1^⊥}) = (1 + √5)/4 = φ/2 > 1/√2`) & Universal
   Quotient Spectral Inheritance (`d ∣ m`)**:
   - Exact characteristic polynomial `λ (λ - 1) (λ - 1/2) (λ^2 + λ/2 - 1/4)`, all 5 explicit
     eigenvectors `{1, 1/2, 0, (√5 - 1)/4, -(1 + √5)/4}`, and exact spectral radius
     `ρ(P_5|_{1^⊥}) = (1 + √5)/4 > 1/√2` exceeding the `2`-regular Ramanujan threshold,
   - Isometric `P`-intertwining pullback `π^* : (ZMod d → ℂ) → (ZMod m → ℂ)` for every `d ∣ m`,
   - Infinite `5 ∣ m` non-Ramanujan lower bound across all `m` with `Nat.Coprime m 6, 5 ∣ m`.
4. **Part 4 — Exact Dual Fourier Walk `(P_m^k e_ξ)(x)`, Sharp `→ 1` Fixed-`k` Non-Normal Cutoff,
   Universal 2-Step Parseval Formula, & Certified Contraction (`m = 5, 7, 11, 13`)**:
   - Exact 1-step & `k`-step Dual Fourier Walk formula and weight-grouped Parseval reduction,
   - Universal 1-step (`‖P_m e_ξ‖_2^2 = 1/2`) and 2-step
     (`‖P_m^2 e_ξ‖_2^2 = 1/8 + (1/4) cos^2(π (4⁻¹ ξ) / m) ≤ 3/8`) Fourier Parseval laws for
     EVERY `m ≥ 5, Nat.Coprime m 6, ξ ≠ 0`,
   - Sharp `→ 1` fixed-`k` non-normal `L^2` cutoff theorem via explicit 1D Fourier Følner witness,
   - Certified exact rational `L^2`, TV, and spectral-radius (`ρ(P_m|_{1^⊥}) < 4/5`) bounds
     for `m = 5, 7, 11, 13`.
5. **Part 5 — Master Capstone (`collatz_modular_expander_and_fourier_walk_master`)**.
-/

@[expose] public section

/-! ## §1. Exact `2`-Regular Collatz Schreier Digraph `G_m`, Girth, Short Cycles, & Diameter Bounds -/

section ModularDigraphAndDiameters

/-- Directed adjacency relation on the `2`-regular Collatz Schreier digraph `G_m`:
there is a directed edge `x → y` iff `y = 2⁻¹ x` or `y = 2⁻¹ (3 x + 1)` in `ZMod m`. -/
def modExpAdj (m : ℕ) (x y : ZMod m) : Prop :=
  y = modStep0 m x ∨ y = modStep1 m x

instance instDecidableModExpAdj (m : ℕ) (x y : ZMod m) : Decidable (modExpAdj m x y) := by
  unfold modExpAdj
  infer_instance

/-- Complex-valued Markov transition operator `P_m` on `ZMod m → ℂ`:
`(modExpMarkovC m f)(x) = (1 / 2) f(2⁻¹ x) + (1 / 2) f(2⁻¹ (3 x + 1))`. -/
noncomputable def modExpMarkovC (m : ℕ) (f : ZMod m → ℂ) (x : ZMod m) : ℂ :=
  (1 / 2 : ℂ) * f (modStep0 m x) + (1 / 2 : ℂ) * f (modStep1 m x)

/-- Exact `k`-step iterate `P_m^k` on `ZMod m → ℂ`. -/
noncomputable def modExpMarkovCIter (m : ℕ) (k : ℕ) (f : ZMod m → ℂ) : ZMod m → ℂ :=
  (modExpMarkovC m)^[k] f

/-- Complex-valued pushforward (Hilbert-space adjoint `P_m^*`) on `ZMod m → ℂ`. -/
noncomputable def modExpPushC (m : ℕ) [NeZero m] (g : ZMod m → ℂ) (y : ZMod m) : ℂ :=
  ∑ x : ZMod m, g x *
    ((if modStep0 m x = y then (1 / 2 : ℂ) else 0) +
     (if modStep1 m x = y then (1 / 2 : ℂ) else 0))

/-- Exact `k`-step reachability sphere `S_k(x) ⊆ ZMod m`: vertices reachable from `x` in
exactly `k` directed steps in `G_m`. -/
def modExpSphere (m : ℕ) : ℕ → ZMod m → Finset (ZMod m)
  | 0, x => {x}
  | k + 1, x =>
    (modExpSphere m k x).image (modStep0 m) ∪ (modExpSphere m k x).image (modStep1 m)

/-- Exact `≤ d`-step reachability ball `B_d(x) ⊆ ZMod m` in `G_m`. -/
def modExpReach (m : ℕ) (d : ℕ) (x : ZMod m) : Finset (ZMod m) :=
  (Finset.range (d + 1)).biUnion (fun k => modExpSphere m k x)

/-- Predicate asserting that the directed diameter of `G_m` is at most `d`. -/
def modExpHasDiamLe (m d : ℕ) [NeZero m] : Prop :=
  ∀ x y : ZMod m, y ∈ modExpReach m d x

instance instDecidableModExpHasDiamLe (m d : ℕ) [NeZero m] :
    Decidable (modExpHasDiamLe m d) := by
  unfold modExpHasDiamLe
  infer_instance

/-! ### 1.1 Basic Linearity, Compatibility with `modCompMarkov`, & Word-Sum Formula -/

theorem modExpMarkovC_ofReal (m : ℕ) (f : ZMod m → ℝ) (x : ZMod m) :
    modExpMarkovC m (fun y => (f y : ℂ)) x = (modCompMarkov m f x : ℂ) := by
  unfold modExpMarkovC modCompMarkov
  push_cast
  ring

theorem modExpMarkovCIter_zero (m : ℕ) (f : ZMod m → ℂ) :
    modExpMarkovCIter m 0 f = f := rfl

theorem modExpMarkovCIter_succ (m k : ℕ) (f : ZMod m → ℂ) :
    modExpMarkovCIter m (k + 1) f = modExpMarkovC m (modExpMarkovCIter m k f) :=
  Function.iterate_succ_apply' (modExpMarkovC m) k f

theorem modExpMarkovCIter_succ_right (m k : ℕ) (f : ZMod m → ℂ) :
    modExpMarkovCIter m (k + 1) f = modExpMarkovCIter m k (modExpMarkovC m f) :=
  Function.iterate_succ_apply (modExpMarkovC m) k f

theorem modExpMarkovCIter_add (m j k : ℕ) (f : ZMod m → ℂ) :
    modExpMarkovCIter m (j + k) f = modExpMarkovCIter m j (modExpMarkovCIter m k f) :=
  Function.iterate_add_apply (modExpMarkovC m) j k f

theorem modExpMarkovCIter_ofReal (m k : ℕ) (f : ZMod m → ℝ) (x : ZMod m) :
    modExpMarkovCIter m k (fun y => (f y : ℂ)) x = (((modCompMarkov m)^[k] f x : ℝ) : ℂ) := by
  induction k generalizing x with
  | zero => simp [modExpMarkovCIter]
  | succ k ih =>
    rw [modExpMarkovCIter_succ, Function.iterate_succ_apply']
    have hfun : modExpMarkovCIter m k (fun y => (f y : ℂ)) =
        fun y => (((modCompMarkov m)^[k] f y : ℝ) : ℂ) := funext ih
    rw [hfun]
    exact modExpMarkovC_ofReal m ((modCompMarkov m)^[k] f) x

theorem modExpMarkovC_add (m : ℕ) (f g : ZMod m → ℂ) (x : ZMod m) :
    modExpMarkovC m (fun y => f y + g y) x = modExpMarkovC m f x + modExpMarkovC m g x := by
  unfold modExpMarkovC; ring

theorem modExpMarkovC_sub (m : ℕ) (f g : ZMod m → ℂ) (x : ZMod m) :
    modExpMarkovC m (fun y => f y - g y) x = modExpMarkovC m f x - modExpMarkovC m g x := by
  unfold modExpMarkovC; ring

theorem modExpMarkovC_smul (m : ℕ) (c : ℂ) (f : ZMod m → ℂ) (x : ZMod m) :
    modExpMarkovC m (fun y => c * f y) x = c * modExpMarkovC m f x := by
  unfold modExpMarkovC; ring

theorem modExpMarkovC_const (m : ℕ) (c : ℂ) (x : ZMod m) :
    modExpMarkovC m (fun _ => c) x = c := by
  unfold modExpMarkovC; ring

theorem modExpMarkovC_finset_sum {ι : Type*} (m : ℕ) (s : Finset ι) (F : ι → ZMod m → ℂ)
    (x : ZMod m) :
    modExpMarkovC m (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, modExpMarkovC m (F i) x := by
  unfold modExpMarkovC
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

theorem modExpMarkovCIter_smul (m k : ℕ) (c : ℂ) (f : ZMod m → ℂ) (x : ZMod m) :
    modExpMarkovCIter m k (fun y => c * f y) x = c * modExpMarkovCIter m k f x := by
  induction k generalizing x with
  | zero => simp [modExpMarkovCIter]
  | succ k ih =>
    rw [modExpMarkovCIter_succ, modExpMarkovCIter_succ]
    have hfun : modExpMarkovCIter m k (fun y => c * f y) =
        fun y => c * modExpMarkovCIter m k f y := funext ih
    rw [hfun, modExpMarkovC_smul]

theorem modExpMarkovCIter_finset_sum {ι : Type*} (m k : ℕ) (s : Finset ι) (F : ι → ZMod m → ℂ)
    (x : ZMod m) :
    modExpMarkovCIter m k (fun y => ∑ i ∈ s, F i y) x =
      ∑ i ∈ s, modExpMarkovCIter m k (F i) x := by
  induction k generalizing x with
  | zero => simp [modExpMarkovCIter]
  | succ k ih =>
    rw [modExpMarkovCIter_succ]
    have hfun : modExpMarkovCIter m k (fun y => ∑ i ∈ s, F i y) =
        fun y => ∑ i ∈ s, modExpMarkovCIter m k (F i) y := funext ih
    rw [hfun, modExpMarkovC_finset_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [modExpMarkovCIter_succ]

theorem modExpMarkovC_sum_preserve {m : ℕ} (hm : Nat.Coprime m 6) [NeZero m]
    (f : ZMod m → ℂ) :
    ∑ x : ZMod m, modExpMarkovC m f x = ∑ y : ZMod m, f y := by
  unfold modExpMarkovC
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h0 : ∑ x : ZMod m, f (modStep0 m x) = ∑ y : ZMod m, f y :=
    Equiv.sum_comp (modStep0Equiv hm) f
  have h1 : ∑ x : ZMod m, f (modStep1 m x) = ∑ y : ZMod m, f y :=
    Equiv.sum_comp (modStep1Equiv hm) f
  rw [h0, h1]
  ring

theorem modExpMarkovCIter_sum_preserve {m : ℕ} (hm : Nat.Coprime m 6) [NeZero m]
    (k : ℕ) (f : ZMod m → ℂ) :
    ∑ x : ZMod m, modExpMarkovCIter m k f x = ∑ y : ZMod m, f y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [modExpMarkovCIter_succ, modExpMarkovC_sum_preserve hm, ih]

/-- **Exact `k`-Step Word-Sum Expansion (`modExpMarkovCIter_wordSum`)**:
`(P_m^k f)(x) = 2^{-k} ∑_{w : Fin k → Bool} f(modWordIter m w x)` for every `k : ℕ`. -/
theorem modExpMarkovCIter_wordSum (m k : ℕ) (f : ZMod m → ℂ) (x : ZMod m) :
    modExpMarkovCIter m k f x =
      ((2 : ℂ) ^ k)⁻¹ * ∑ w : Fin k → Bool, f (modWordIter m w x) := by
  induction k generalizing x with
  | zero =>
    rw [modExpMarkovCIter_zero, pow_zero, inv_one, one_mul]
    rw [Fintype.sum_unique]
    rfl
  | succ k ih =>
    rw [modExpMarkovCIter_succ]
    unfold modExpMarkovC
    rw [ih (modStep0 m x), ih (modStep1 m x)]
    let e : Bool × (Fin k → Bool) ≃ (Fin (k + 1) → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun w => (w 0, fun i => w i.succ)
        left_inv := fun ⟨b, w⟩ => by
          simp
        right_inv := fun w => by
          funext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j; simp }
    have hsum : ∑ w : Fin (k + 1) → Bool, f (modWordIter m w x) =
        (∑ w : Fin k → Bool, f (modWordIter m w (modStep0 m x))) +
        (∑ w : Fin k → Bool, f (modWordIter m w (modStep1 m x))) := by
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
      rfl
    rw [hsum, pow_succ, mul_inv]
    ring

theorem modCompMarkov_iter_wordSum (m k : ℕ) (f : ZMod m → ℝ) (x : ZMod m) :
    (modCompMarkov m)^[k] f x =
      ((2 : ℝ) ^ k)⁻¹ * ∑ w : Fin k → Bool, f (modWordIter m w x) := by
  apply Complex.ofReal_injective
  rw [← modExpMarkovCIter_ofReal, modExpMarkovCIter_wordSum]
  push_cast
  rfl

/-! ### 1.2 `2`-Regularity, Exact Self-Loops `{0, -1}`, & Shortest Length-`≥ 2` Cycle `{1, 2}` -/

/-- **Exact `2`-Regularity of `G_m` (`modExpDigraph_two_regular`)**:
Every vertex in `G_m` (`Nat.Coprime m 6`) has exact out-degree `2` and exact in-degree `2`
in the labeled directed multigraph `(Bool × ZMod m)` with edges `x → modStep m b x`. -/
theorem modExpDigraph_two_regular {m : ℕ} (hm : Nat.Coprime m 6) :
    have : NeZero m := neZero_of_coprime_six hm
    (∀ x : ZMod m, ((Finset.univ : Finset (Bool × ZMod m)).filter (fun e => e.2 = x)).card = 2) ∧
    (∀ y : ZMod m, ((Finset.univ : Finset (Bool × ZMod m)).filter
      (fun e => modStep m e.1 e.2 = y)).card = 2) :=
  modCollatzGraph_two_regular hm

theorem modStep0_fixed_iff {m : ℕ} (hm : Nat.Coprime m 6) (x : ZMod m) :
    modStep0 m x = x ↔ x = 0 := by
  constructor
  · intro h
    have h2 := congrArg (fun z => (2 : ZMod m) * z) h
    dsimp only [modStep0] at h2
    rw [← mul_assoc, two_mul_inv_zmod hm, one_mul] at h2
    have hsub : (2 : ZMod m) * x - x = 0 := sub_eq_zero.mpr h2.symm
    have hx : (2 : ZMod m) * x - x = x := by ring
    rwa [hx] at hsub
  · intro h; rw [h]; unfold modStep0; ring

theorem modStep1_fixed_iff {m : ℕ} (hm : Nat.Coprime m 6) (x : ZMod m) :
    modStep1 m x = x ↔ x = -1 := by
  constructor
  · intro h
    have h2 := congrArg (fun z => (2 : ZMod m) * z) h
    dsimp only [modStep1] at h2
    rw [← mul_assoc, two_mul_inv_zmod hm, one_mul] at h2
    have hsub : (3 : ZMod m) * x + 1 - 2 * x = 0 := sub_eq_zero.mpr h2
    have hx : x + 1 = 0 := by
      have : (3 : ZMod m) * x + 1 - 2 * x = x + 1 := by ring
      rwa [this] at hsub
    exact eq_neg_of_add_eq_zero_left hx
  · intro h
    rw [h]
    unfold modStep1
    calc (2 : ZMod m)⁻¹ * (3 * (-1) + 1)
        = -((2 : ZMod m)⁻¹ * (2 : ZMod m)) := by ring
      _ = -1 := by rw [inv_mul_two_zmod hm]

/-- **Exact Self-Loop Classification & Girth = `1` (`modExpAdj_self_iff`)**:
The self-loops of `G_m` (`Nat.Coprime m 6`) are precisely `{0, -1}` (two distinct vertices for
every `m ≥ 5`), so the directed girth of `G_m` is identically `1`. -/
theorem modExpAdj_self_iff {m : ℕ} (hm : Nat.Coprime m 6) (x : ZMod m) :
    modExpAdj m x x ↔ x = 0 ∨ x = -1 := by
  unfold modExpAdj
  rw [eq_comm (a := x) (b := modStep0 m x), eq_comm (a := x) (b := modStep1 m x),
      modStep0_fixed_iff hm, modStep1_fixed_iff hm]

theorem modExpDigraph_selfLoop_card {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6) :
    letI : NeZero m := neZero_of_coprime_six hm6
    ((Finset.univ : Finset (ZMod m)).filter (fun x => modExpAdj m x x)).card = 2 := by
  have : NeZero m := neZero_of_coprime_six hm6
  have hset : (Finset.univ : Finset (ZMod m)).filter (fun x => modExpAdj m x x) = {0, -1} := by
    ext x
    simp [modExpAdj_self_iff hm6]
  have hne : (0 : ZMod m) ≠ -1 := by
    intro h
    have h1 : ((1 : ℕ) : ZMod m) = 0 := by
      have := congrArg (fun z : ZMod m => -z) h
      simpa using this.symm
    have hdvd : m ∣ 1 := (ZMod.natCast_eq_zero_iff 1 m).mp h1
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  rw [hset, Finset.card_pair hne]

/-- **Exact Shortest Length-`≥ 2` Directed Cycle `{1, 2}` (`modExpDigraph_twoCycle_one_two`)**:
For every `m ≥ 5` with `Nat.Coprime m 6`, the distinct vertices `1, 2 : ZMod m` form a directed
`2`-cycle `1 → 2 → 1` (`modStep1 m 1 = 2` and `modStep0 m 2 = 1`). -/
theorem modExpDigraph_twoCycle_one_two {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6) :
    (1 : ZMod m) ≠ 2 ∧ modExpAdj m 1 2 ∧ modExpAdj m 2 1 := by
  have hne : (1 : ZMod m) ≠ 2 := by
    intro h
    have h1 : ((1 : ℕ) : ZMod m) = 0 := by
      have : (2 : ZMod m) - 1 = 0 := sub_eq_zero.mpr h.symm
      norm_num at this
      simpa using this
    have hdvd : m ∣ 1 := (ZMod.natCast_eq_zero_iff 1 m).mp h1
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have h12 : modStep1 m 1 = 2 := by
    unfold modStep1
    calc (2 : ZMod m)⁻¹ * (3 * 1 + 1)
        = ((2 : ZMod m)⁻¹ * 2) * 2 := by ring
      _ = 2 := by rw [inv_mul_two_zmod hm6, one_mul]
  have h21 : modStep0 m 2 = 1 := by
    unfold modStep0
    exact inv_mul_two_zmod hm6
  exact ⟨hne, Or.inr h12.symm, Or.inl h21.symm⟩

private theorem four_mul_inv_zmod {m : ℕ} (hm : Nat.Coprime m 6) :
    (4 : ZMod m) * ((2 : ZMod m)⁻¹ * (2 : ZMod m)⁻¹) = 1 ∧
    (4 : ZMod m)⁻¹ = (2 : ZMod m)⁻¹ * (2 : ZMod m)⁻¹ ∧
    (4 : ZMod m) * (4 : ZMod m)⁻¹ = 1 := by
  have h2 := two_mul_inv_zmod hm
  have h4eq : (4 : ZMod m) = (2 : ZMod m) * 2 := by norm_num
  have h4u : IsUnit (4 : ZMod m) := by
    rw [h4eq]
    exact (isUnit_two_zmod_of_coprime_six hm).mul (isUnit_two_zmod_of_coprime_six hm)
  have h4inv : (4 : ZMod m) * (4 : ZMod m)⁻¹ = 1 := ZMod.mul_inv_of_unit _ h4u
  have h1 : (4 : ZMod m) * ((2 : ZMod m)⁻¹ * (2 : ZMod m)⁻¹) = 1 := by
    rw [h4eq]
    calc (2 : ZMod m) * 2 * ((2 : ZMod m)⁻¹ * (2 : ZMod m)⁻¹)
        = ((2 : ZMod m) * (2 : ZMod m)⁻¹) * ((2 : ZMod m) * (2 : ZMod m)⁻¹) := by ring
      _ = 1 := by rw [h2, one_mul]
  have heq : (4 : ZMod m)⁻¹ = (2 : ZMod m)⁻¹ * (2 : ZMod m)⁻¹ := by
    calc (4 : ZMod m)⁻¹ = (4 : ZMod m)⁻¹ * 1 := (mul_one _).symm
      _ = (4 : ZMod m)⁻¹ * ((4 : ZMod m) * ((2 : ZMod m)⁻¹ * (2 : ZMod m)⁻¹)) := by rw [h1]
      _ = ((4 : ZMod m) * (4 : ZMod m)⁻¹) * ((2 : ZMod m)⁻¹ * (2 : ZMod m)⁻¹) := by ring
      _ = (2 : ZMod m)⁻¹ * (2 : ZMod m)⁻¹ := by rw [h4inv, one_mul]
  exact ⟨h1, heq, h4inv⟩

/-- **Uniqueness of the Directed `2`-Cycle `{1, 2}` for `Nat.Coprime m 30`**:
Whenever `gcd(m, 30) = 1`, `{1, 2}` is the UNIQUE directed `2`-cycle of distinct vertices in `G_m`
(whereas for `5 ∣ m`, `modStep1` becomes an involution mod `5`, spawning extra `2`-cycles such as
`0 ↔ 3` in `G_5`). -/
theorem modExpDigraph_twoCycle_unique_of_coprime_30 {m : ℕ} (hm30 : Nat.Coprime m 30)
    {x y : ZMod m} (hne : x ≠ y) (hxy : modExpAdj m x y) (hyx : modExpAdj m y x) :
    (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) := by
  have hm6 : Nat.Coprime m 6 := Nat.Coprime.coprime_dvd_right (by decide : 6 ∣ 30) hm30
  have hm5 : Nat.Coprime m 5 := Nat.Coprime.coprime_dvd_right (by decide : 5 ∣ 30) hm30
  have h2 := two_mul_inv_zmod hm6
  have h3 := three_mul_inv_zmod hm6
  have h5u : IsUnit (5 : ZMod m) := (ZMod.isUnit_iff_coprime 5 m).mpr hm5.symm
  have h5inv : (5 : ZMod m) * (5 : ZMod m)⁻¹ = 1 := ZMod.mul_inv_of_unit 5 h5u
  rcases hxy with hy0 | hy1 <;> rcases hyx with hx0 | hx1
  · -- `y = g_0 x`, `x = g_0 y` ⇒ `4 x = x` ⇒ `3 x = 0` ⇒ `x = 0 = y`
    rw [hy0] at hx0
    have h4 := congrArg (fun z => (4 : ZMod m) * z) hx0
    dsimp only [modStep0] at h4
    have h4step : (4 : ZMod m) * ((2 : ZMod m)⁻¹ * ((2 : ZMod m)⁻¹ * x)) = x := by
      calc (4 : ZMod m) * ((2 : ZMod m)⁻¹ * ((2 : ZMod m)⁻¹ * x))
          = ((4 : ZMod m) * ((2 : ZMod m)⁻¹ * (2 : ZMod m)⁻¹)) * x := by ring
        _ = x := by rw [(four_mul_inv_zmod hm6).1, one_mul]
    rw [h4step] at h4
    have h3x : (3 : ZMod m) * x = 0 := by
      have : (4 : ZMod m) * x - x = 0 := sub_eq_zero.mpr h4
      have hring : (4 : ZMod m) * x - x = 3 * x := by ring
      rwa [hring] at this
    have hx_zero : x = 0 := by
      have := congrArg (fun z => (3 : ZMod m)⁻¹ * z) h3x
      rw [← mul_assoc, mul_comm (3 : ZMod m)⁻¹, h3, one_mul, mul_zero] at this
      exact this
    have hy_zero : y = 0 := by rw [hy0, hx_zero]; unfold modStep0; ring
    exact absurd (hx_zero.trans hy_zero.symm) hne
  · -- `y = g_0 x`, `x = g_1 y` ⇒ `4 x = 3 x + 2` ⇒ `x = 2, y = 1`
    rw [hy0] at hx1
    have h4 := congrArg (fun z => (4 : ZMod m) * z) hx1
    dsimp only [modStep0, modStep1] at h4
    have h4step : (4 : ZMod m) * ((2 : ZMod m)⁻¹ * (3 * ((2 : ZMod m)⁻¹ * x) + 1)) = 3 * x + 2 := by
      have h42 : (4 : ZMod m) * (2 : ZMod m)⁻¹ = 2 := by
        calc (4 : ZMod m) * (2 : ZMod m)⁻¹ = 2 * ((2 : ZMod m) * (2 : ZMod m)⁻¹) := by ring
          _ = 2 := by rw [h2, mul_one]
      calc (4 : ZMod m) * ((2 : ZMod m)⁻¹ * (3 * ((2 : ZMod m)⁻¹ * x) + 1))
          = 3 * (((4 : ZMod m) * ((2 : ZMod m)⁻¹ * (2 : ZMod m)⁻¹)) * x) +
              (4 : ZMod m) * (2 : ZMod m)⁻¹ := by ring
        _ = 3 * x + 2 := by rw [(four_mul_inv_zmod hm6).1, one_mul, h42]
    rw [h4step] at h4
    have hx2 : x = 2 := by
      have : (4 : ZMod m) * x - (3 * x + 2) = 0 := sub_eq_zero.mpr h4
      have hring : (4 : ZMod m) * x - (3 * x + 2) = x - 2 := by ring
      rw [hring] at this
      exact sub_eq_zero.mp this
    have hy1' : y = 1 := by rw [hy0, hx2]; unfold modStep0; exact inv_mul_two_zmod hm6
    exact Or.inr ⟨hx2, hy1'⟩
  · -- `y = g_1 x`, `x = g_0 y` ⇒ `4 x = 3 x + 1` ⇒ `x = 1, y = 2`
    rw [hy1] at hx0
    have h4 := congrArg (fun z => (4 : ZMod m) * z) hx0
    dsimp only [modStep0, modStep1] at h4
    have h4step : (4 : ZMod m) * ((2 : ZMod m)⁻¹ * ((2 : ZMod m)⁻¹ * (3 * x + 1))) = 3 * x + 1 := by
      calc (4 : ZMod m) * ((2 : ZMod m)⁻¹ * ((2 : ZMod m)⁻¹ * (3 * x + 1)))
          = ((4 : ZMod m) * ((2 : ZMod m)⁻¹ * (2 : ZMod m)⁻¹)) * (3 * x + 1) := by ring
        _ = 3 * x + 1 := by rw [(four_mul_inv_zmod hm6).1, one_mul]
    rw [h4step] at h4
    have hx1' : x = 1 := by
      have : (4 : ZMod m) * x - (3 * x + 1) = 0 := sub_eq_zero.mpr h4
      have hring : (4 : ZMod m) * x - (3 * x + 1) = x - 1 := by ring
      rw [hring] at this
      exact sub_eq_zero.mp this
    have hy2 : y = 2 := by
      rw [hy1, hx1']; unfold modStep1
      calc (2 : ZMod m)⁻¹ * (3 * 1 + 1) = ((2 : ZMod m)⁻¹ * 2) * 2 := by ring
        _ = 2 := by rw [inv_mul_two_zmod hm6, one_mul]
    exact Or.inl ⟨hx1', hy2⟩
  · -- `y = g_1 x`, `x = g_1 y` ⇒ `4 x = 9 x + 5` ⇒ `5 (x + 1) = 0` ⇒ `x = -1 = y`
    rw [hy1] at hx1
    have h4 := congrArg (fun z => (4 : ZMod m) * z) hx1
    dsimp only [modStep1] at h4
    have h42 : (4 : ZMod m) * (2 : ZMod m)⁻¹ = 2 := by
      calc (4 : ZMod m) * (2 : ZMod m)⁻¹ = 2 * ((2 : ZMod m) * (2 : ZMod m)⁻¹) := by ring
        _ = 2 := by rw [h2, mul_one]
    have h4step :
        (4 : ZMod m) * ((2 : ZMod m)⁻¹ * (3 * ((2 : ZMod m)⁻¹ * (3 * x + 1)) + 1)) = 9 * x + 5 := by
      calc (4 : ZMod m) * ((2 : ZMod m)⁻¹ * (3 * ((2 : ZMod m)⁻¹ * (3 * x + 1)) + 1))
          = 3 * (((4 : ZMod m) * ((2 : ZMod m)⁻¹ * (2 : ZMod m)⁻¹)) * (3 * x + 1)) +
              (4 : ZMod m) * (2 : ZMod m)⁻¹ := by ring
        _ = 3 * (3 * x + 1) + 2 := by rw [(four_mul_inv_zmod hm6).1, one_mul, h42]
        _ = 9 * x + 5 := by ring
    rw [h4step] at h4
    have h5x : (5 : ZMod m) * (x + 1) = 0 := by
      have : (9 : ZMod m) * x + 5 - 4 * x = 0 := sub_eq_zero.mpr h4.symm
      have hring : (9 : ZMod m) * x + 5 - 4 * x = 5 * (x + 1) := by ring
      rwa [hring] at this
    have hx_neg : x = -1 := by
      have hcancel := congrArg (fun z => (5 : ZMod m)⁻¹ * z) h5x
      rw [← mul_assoc, mul_comm (5 : ZMod m)⁻¹, h5inv, one_mul, mul_zero] at hcancel
      exact eq_neg_of_add_eq_zero_left hcancel
    have hy_neg : y = -1 := by
      rw [hy1, hx_neg]
      exact (modStep1_fixed_iff hm6 (-1)).mpr rfl
    exact absurd (hx_neg.trans hy_neg.symm) hne

/-! ### 1.3 Reachability Balls, Logarithmic Diameter Lower Bound, Universal Upper Bound, & Exact Small-Modulus Diameters -/

private theorem modWordIter_snoc (m : ℕ) {k : ℕ} (w : Fin k → Bool) (b : Bool) (x : ZMod m) :
    modWordIter m (Fin.snoc w b) x = modStep m b (modWordIter m w x) := by
  induction k generalizing x with
  | zero =>
    rw [modWordIter_succ, modWordIter_zero, modWordIter_zero]
    simp [Fin.snoc]
  | succ k ih =>
    conv_lhs => rw [modWordIter_succ]
    conv_rhs => rw [modWordIter_succ]
    have h0 : Fin.snoc (α := fun _ => Bool) w b 0 = w 0 := by simp
    have htail : (fun i : Fin (k + 1) => Fin.snoc (α := fun _ => Bool) w b i.succ) =
        Fin.snoc (α := fun _ => Bool) (fun i : Fin k => w i.succ) b := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp
      · intro j
        simp only [Fin.snoc, Fin.val_succ, Fin.val_castSucc, Nat.add_lt_add_iff_right, j.isLt,
          ↓reduceDIte]
        rfl
    rw [h0, htail, ih (fun i => w i.succ) (modStep m (w 0) x)]

theorem mem_modExpSphere_iff_word (m k : ℕ) (x y : ZMod m) :
    y ∈ modExpSphere m k x ↔ ∃ w : Fin k → Bool, modWordIter m w x = y := by
  induction k generalizing y with
  | zero =>
    simp only [modExpSphere, Finset.mem_singleton]
    constructor
    · intro hy; exact ⟨Fin.elim0, by rw [modWordIter_zero, hy]⟩
    · rintro ⟨w, hw⟩; rw [modWordIter_zero] at hw; exact hw.symm
  | succ k ih =>
    simp only [modExpSphere, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      · rcases (ih z).mp hz with ⟨w, rfl⟩
        exact ⟨Fin.snoc w false, by rw [modWordIter_snoc]; rfl⟩
      · rcases (ih z).mp hz with ⟨w, rfl⟩
        exact ⟨Fin.snoc w true, by rw [modWordIter_snoc]; rfl⟩
    · rintro ⟨w, rfl⟩
      have hw : w = Fin.snoc (Fin.init w) (w (Fin.last k)) := (Fin.snoc_init_self w).symm
      rw [hw, modWordIter_snoc]
      cases hb : w (Fin.last k)
      · left
        refine ⟨modWordIter m (Fin.init w) x, (ih _).mpr ⟨Fin.init w, rfl⟩, rfl⟩
      · right
        refine ⟨modWordIter m (Fin.init w) x, (ih _).mpr ⟨Fin.init w, rfl⟩, rfl⟩

theorem modExpSphere_card_le (m k : ℕ) (x : ZMod m) :
    (modExpSphere m k x).card ≤ 2 ^ k := by
  induction k with
  | zero => simp [modExpSphere]
  | succ k ih =>
    simp only [modExpSphere]
    calc ((modExpSphere m k x).image (modStep0 m) ∪
            (modExpSphere m k x).image (modStep1 m)).card
        ≤ ((modExpSphere m k x).image (modStep0 m)).card +
            ((modExpSphere m k x).image (modStep1 m)).card := Finset.card_union_le _ _
      _ ≤ (modExpSphere m k x).card + (modExpSphere m k x).card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add ih ih
      _ = 2 ^ (k + 1) := by ring

private theorem sum_two_pow_range (d : ℕ) :
    ∑ k ∈ Finset.range (d + 1), 2 ^ k = 2 ^ (d + 1) - 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    have hge : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by decide)
    have hpow : 2 ^ (d + 2) = 2 ^ (d + 1) + 2 ^ (d + 1) := by ring
    omega

theorem modExpReach_card_le (m d : ℕ) (x : ZMod m) :
    (modExpReach m d x).card ≤ 2 ^ (d + 1) - 1 := by
  unfold modExpReach
  calc ((Finset.range (d + 1)).biUnion (fun k => modExpSphere m k x)).card
      ≤ ∑ k ∈ Finset.range (d + 1), (modExpSphere m k x).card := Finset.card_biUnion_le
    _ ≤ ∑ k ∈ Finset.range (d + 1), 2 ^ k :=
          Finset.sum_le_sum fun k _ => modExpSphere_card_le m k x
    _ = 2 ^ (d + 1) - 1 := sum_two_pow_range d

/-- **Exact Logarithmic Diameter Lower Bound (`modExpDigraph_diam_lower_bound`)**:
For every `m ≥ 5` (`Nat.Coprime m 6`), any diameter upper bound `modExpHasDiamLe m d` implies
`m + 1 ≤ 2 ^ (d + 1)`, `Nat.clog 2 m - 1 ≤ d`, and `Real.logb 2 (m : ℝ) < (d : ℝ) + 1`. -/
theorem modExpDigraph_diam_lower_bound {m d : ℕ} (hm5 : 5 ≤ m) [NeZero m]
    (hdiam : modExpHasDiamLe m d) :
    m + 1 ≤ 2 ^ (d + 1) ∧ Nat.clog 2 m - 1 ≤ d ∧ Real.logb 2 (m : ℝ) < (d : ℝ) + 1 := by
  have huniv : (Finset.univ : Finset (ZMod m)) ⊆ modExpReach m d 0 := fun y _ => hdiam 0 y
  have hcard : m ≤ 2 ^ (d + 1) - 1 := by
    calc m = (Finset.univ : Finset (ZMod m)).card := by rw [Finset.card_univ, ZMod.card]
      _ ≤ (modExpReach m d 0).card := Finset.card_le_card huniv
      _ ≤ 2 ^ (d + 1) - 1 := modExpReach_card_le m d 0
  have hpow_ge : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by decide)
  have hm_lt : m + 1 ≤ 2 ^ (d + 1) := by omega
  have hclog : Nat.clog 2 m ≤ d + 1 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by omega)
  have hlogb : Real.logb 2 (m : ℝ) < (d : ℝ) + 1 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) (Nat.cast_pos.mpr (by omega))]
    have hcast : ((m : ℕ) : ℝ) < ((2 ^ (d + 1) : ℕ) : ℝ) := by exact_mod_cast (show m < 2 ^ (d + 1) by omega)
    rw [Nat.cast_pow, Nat.cast_ofNat] at hcast
    have hrpow : (2 : ℝ) ^ ((d : ℝ) + 1) = (2 : ℝ) ^ (d + 1) := by
      rw [← Nat.cast_add_one, Real.rpow_natCast]
    rwa [hrpow]
  exact ⟨hm_lt, by omega, hlogb⟩

private theorem modStep_twoStep_comm {m : ℕ} (hm : Nat.Coprime m 6) (z : ZMod m) :
    modStep1 m (modStep0 m z) = modStep0 m (modStep1 m z) + (4 : ZMod m)⁻¹ := by
  have h2 := two_mul_inv_zmod hm
  have h4eq := (four_mul_inv_zmod hm).2.1
  unfold modStep0 modStep1
  rw [h4eq]
  calc (2 : ZMod m)⁻¹ * (3 * ((2 : ZMod m)⁻¹ * z) + 1)
      = (2 : ZMod m)⁻¹ * ((2 : ZMod m)⁻¹ * (3 * z)) + (2 : ZMod m)⁻¹ * 1 := by ring
    _ = (2 : ZMod m)⁻¹ * ((2 : ZMod m)⁻¹ * (3 * z)) +
          (2 : ZMod m)⁻¹ * ((2 : ZMod m) * (2 : ZMod m)⁻¹) := by rw [h2]
    _ = (2 : ZMod m)⁻¹ * ((2 : ZMod m)⁻¹ * (3 * z + 1)) +
          (2 : ZMod m)⁻¹ * (2 : ZMod m)⁻¹ := by ring

private theorem modExpSphere_twoStep_growth {m : ℕ} (hm : Nat.Coprime m 6) [NeZero m]
    (A : Finset (ZMod m)) (hne : A.Nonempty) (hlt : A.card < m) :
    A.card + 1 ≤
      (A.image (fun z => modStep1 m (modStep0 m z)) ∪
        A.image (fun z => modStep0 m (modStep1 m z))).card := by
  set B1 := A.image (fun z => modStep1 m (modStep0 m z))
  set B0 := A.image (fun z => modStep0 m (modStep1 m z))
  have hinj1 : Function.Injective (fun z => modStep1 m (modStep0 m z)) :=
    (modStep1_bijective hm).1.comp (modStep0_bijective hm).1
  have hinj0 : Function.Injective (fun z => modStep0 m (modStep1 m z)) :=
    (modStep0_bijective hm).1.comp (modStep1_bijective hm).1
  have hcard1 : B1.card = A.card := Finset.card_image_of_injective A hinj1
  have hcard0 : B0.card = A.card := Finset.card_image_of_injective A hinj0
  have hshift : B1 = B0.image (fun y => y + (4 : ZMod m)⁻¹) := by
    ext w
    simp only [B1, B0, Finset.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨modStep0 m (modStep1 m z), ⟨z, hz, rfl⟩, (modStep_twoStep_comm hm z).symm⟩
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, modStep_twoStep_comm hm z⟩
  have hneq : B1 ≠ B0 := by
    intro heq
    have hinv : ∀ y ∈ B0, y + (4 : ZMod m)⁻¹ ∈ B0 := by
      intro y hy
      rw [← heq, hshift]
      exact Finset.mem_image_of_mem _ hy
    rcases hne with ⟨a₀, ha₀⟩
    have hy₀ : modStep0 m (modStep1 m a₀) ∈ B0 := Finset.mem_image_of_mem _ ha₀
    set y₀ := modStep0 m (modStep1 m a₀)
    have hstep : ∀ n : ℕ, y₀ + (n : ZMod m) * (4 : ZMod m)⁻¹ ∈ B0 := by
      intro n
      induction n with
      | zero => simpa using hy₀
      | succ n ihn =>
        have hrew : y₀ + ((n + 1 : ℕ) : ZMod m) * (4 : ZMod m)⁻¹ =
            (y₀ + (n : ZMod m) * (4 : ZMod m)⁻¹) + (4 : ZMod m)⁻¹ := by
          push_cast; ring
        rw [hrew]
        exact hinv _ ihn
    have huniv : ∀ w : ZMod m, w ∈ B0 := by
      intro w
      set k : ℕ := (4 * (w - y₀)).val
      have hk : (k : ZMod m) = 4 * (w - y₀) := ZMod.natCast_zmod_val _
      have hw : w = y₀ + (k : ZMod m) * (4 : ZMod m)⁻¹ := by
        rw [hk]
        calc w = y₀ + 1 * (w - y₀) := by ring
          _ = y₀ + ((4 : ZMod m) * (4 : ZMod m)⁻¹) * (w - y₀) := by
                rw [(four_mul_inv_zmod hm).2.2]
          _ = y₀ + 4 * (w - y₀) * (4 : ZMod m)⁻¹ := by ring
      rw [hw]
      exact hstep k
    have hB0_univ : B0 = Finset.univ := Finset.eq_univ_iff_forall.mpr huniv
    have hm_eq : A.card = m := by
      rw [← hcard0, hB0_univ, Finset.card_univ, ZMod.card]
    omega
  have hnot_sub : ¬ (B1 ⊆ B0) := by
    intro hsub
    exact hneq (Finset.eq_of_subset_of_card_le hsub (by rw [hcard1, hcard0]))
  rcases Finset.not_subset.mp hnot_sub with ⟨w, hw1, hw0⟩
  have hsub : insert w B0 ⊆ B1 ∪ B0 := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz0
    · exact Finset.mem_union_left _ hw1
    · exact Finset.mem_union_right _ hz0
  have hcard_ins : (insert w B0).card = B0.card + 1 := Finset.card_insert_of_notMem hw0
  calc A.card + 1 = B0.card + 1 := by rw [hcard0]
    _ = (insert w B0).card := hcard_ins.symm
    _ ≤ (B1 ∪ B0).card := Finset.card_le_card hsub

/-- **Universal Constructive Two-Step Sphere Growth & Primitivity (`modExpSphere_twoStep_card_ge`)**:
For every `m` with `Nat.Coprime m 6`, every `x : ZMod m`, and every `t : ℕ`,
`min m (t + 1) ≤ (modExpSphere m (2 * t) x).card`. -/
theorem modExpSphere_twoStep_card_ge {m : ℕ} (hm : Nat.Coprime m 6) [NeZero m]
    (x : ZMod m) (t : ℕ) :
    min m (t + 1) ≤ (modExpSphere m (2 * t) x).card := by
  induction t with
  | zero =>
    simp only [modExpSphere, Finset.card_singleton]
    exact min_le_right m 1
  | succ t ih =>
    have hstep_sub :
        (modExpSphere m (2 * t) x).image (fun z => modStep1 m (modStep0 m z)) ∪
          (modExpSphere m (2 * t) x).image (fun z => modStep0 m (modStep1 m z)) ⊆
        modExpSphere m (2 * (t + 1)) x := by
      intro y hy
      have h2t : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
      rw [h2t]
      simp only [modExpSphere, Finset.mem_union, Finset.mem_image] at hy ⊢
      rcases hy with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
      · right
        exact ⟨modStep0 m z, Or.inl ⟨z, hz, rfl⟩, rfl⟩
      · left
        exact ⟨modStep1 m z, Or.inr ⟨z, hz, rfl⟩, rfl⟩
    have hne : (modExpSphere m (2 * t) x).Nonempty := by
      have hm_pos : 0 < m := NeZero.pos m
      have hpos : 0 < (modExpSphere m (2 * t) x).card := by omega
      exact Finset.card_pos.mp hpos
    by_cases hlt : (modExpSphere m (2 * t) x).card < m
    · have hgrow := modExpSphere_twoStep_growth hm (modExpSphere m (2 * t) x) hne hlt
      have hle := Finset.card_le_card hstep_sub
      have hcur : t + 1 ≤ (modExpSphere m (2 * t) x).card := by omega
      have hnext : t + 2 ≤ (modExpSphere m (2 * (t + 1)) x).card := by omega
      exact le_trans (min_le_right m (t + 2)) hnext
    · have heq : (modExpSphere m (2 * t) x).card = m := by
        have hle_m : (modExpSphere m (2 * t) x).card ≤ m := by
          simpa [ZMod.card] using Finset.card_le_univ (modExpSphere m (2 * t) x)
        omega
      have hsub1 : (modExpSphere m (2 * t) x).image (fun z => modStep1 m (modStep0 m z)) ⊆
          modExpSphere m (2 * (t + 1)) x :=
        Finset.Subset.trans Finset.subset_union_left hstep_sub
      have hinj1 : Function.Injective (fun z => modStep1 m (modStep0 m z)) :=
        (modStep1_bijective hm).1.comp (modStep0_bijective hm).1
      have hcard1 : ((modExpSphere m (2 * t) x).image
          (fun z => modStep1 m (modStep0 m z))).card = m := by
        rw [Finset.card_image_of_injective _ hinj1, heq]
      have hm_le : m ≤ (modExpSphere m (2 * (t + 1)) x).card := by
        have hle := Finset.card_le_card hsub1
        omega
      exact le_trans (min_le_left m (t + 2)) hm_le

/-- **Universal Constructive Diameter Upper Bound (`modExpDigraph_diam_upper_bound`)**:
For every `m ≥ 1` with `Nat.Coprime m 6`, the exact `2 (m - 1)`-step sphere covers all of `ZMod m`,
so `G_m` is strongly connected, aperiodic, and satisfies `diam(G_m) ≤ 2 (m - 1)`. -/
theorem modExpDigraph_diam_upper_bound {m : ℕ} (hm : Nat.Coprime m 6) [NeZero m] :
    (∀ x : ZMod m, modExpSphere m (2 * (m - 1)) x = Finset.univ) ∧
    modExpHasDiamLe m (2 * (m - 1)) := by
  have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hsphere : ∀ x : ZMod m, modExpSphere m (2 * (m - 1)) x = Finset.univ := by
    intro x
    have hge := modExpSphere_twoStep_card_ge hm x (m - 1)
    have hmin : min m (m - 1 + 1) = m := by omega
    rw [hmin] at hge
    exact Finset.eq_univ_of_card _ (by
      rw [ZMod.card]
      have hle : (modExpSphere m (2 * (m - 1)) x).card ≤ m := by
        simpa [ZMod.card] using Finset.card_le_univ (modExpSphere m (2 * (m - 1)) x)
      exact le_antisymm hle hge)
  refine ⟨hsphere, fun x y => ?_⟩
  unfold modExpReach
  refine Finset.mem_biUnion.mpr ⟨2 * (m - 1), Finset.mem_range.mpr (by omega), ?_⟩
  rw [hsphere x]
  exact Finset.mem_univ y

/-- Fast bitmask BFS step on `Fin m` (`modExpMaskStep m inv2 mask`) computing the bitmask of
vertices reachable in one more step (`mask | step0(mask) | step1(mask)`). -/
def modExpMaskStep (m inv2 mask : ℕ) : ℕ :=
  (List.range m).foldl
    (fun acc x =>
      if mask.testBit x then
        acc ||| (1 <<< ((inv2 * x) % m)) ||| (1 <<< ((inv2 * (3 * x + 1)) % m))
      else acc)
    mask

/-- Exact `d`-step bitmask reachability set from vertex `x < m` in `G_m`. -/
def modExpReachMask (m inv2 : ℕ) : ℕ → ℕ → ℕ
  | 0, x => 1 <<< x
  | d + 1, x => modExpMaskStep m inv2 (modExpReachMask m inv2 d x)

private theorem testBit_foldl_or (m inv2 mask : ℕ) (L : List ℕ) (acc : ℕ) (y : ℕ) :
    (L.foldl
      (fun a x =>
        if mask.testBit x then
          a ||| (1 <<< ((inv2 * x) % m)) ||| (1 <<< ((inv2 * (3 * x + 1)) % m))
        else a)
      acc).testBit y =
    (acc.testBit y ||
      L.any (fun x => mask.testBit x &&
        (y == (inv2 * x) % m || y == (inv2 * (3 * x + 1)) % m))) := by
  induction L generalizing acc with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih]
    by_cases h : mask.testBit a = true
    · simp only [h, ↓reduceIte, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft,
        ge_iff_le]
      have hbit : ∀ k : ℕ, (y ≥ k ∧ Nat.testBit 1 (y - k)) ↔ y = k := by
        intro k
        constructor
        · rintro ⟨hge, ht⟩
          have h1 : y - k = 0 := by
            by_cases hz : y - k = 0
            · exact hz
            · exfalso
              have hgt : 1 ≤ y - k := by omega
              have hdiv : 1 / 2 ^ (y - k) = 0 := by
                apply Nat.div_eq_of_lt
                calc 1 < 2 ^ 1 := by decide
                  _ ≤ 2 ^ (y - k) := Nat.pow_le_pow_right (by decide) hgt
              simp [Nat.testBit_eq_decide_div_mod_eq, hdiv] at ht
          omega
        · intro rfl; simp
      have hb0 : (decide ((inv2 * a) % m ≤ y) && Nat.testBit 1 (y - (inv2 * a) % m)) =
          (y == (inv2 * a) % m) := by
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact hbit ((inv2 * a) % m)
      have hb1 : (decide ((inv2 * (3 * a + 1)) % m ≤ y) &&
          Nat.testBit 1 (y - (inv2 * (3 * a + 1)) % m)) =
          (y == (inv2 * (3 * a + 1)) % m) := by
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact hbit ((inv2 * (3 * a + 1)) % m)
      rw [hb0, hb1]
      cases acc.testBit y <;> cases (y == (inv2 * a) % m) <;>
        cases (y == (inv2 * (3 * a + 1)) % m) <;> simp
    · have hf : mask.testBit a = false := Bool.eq_false_iff.mpr h
      simp [hf]

private theorem testBit_modExpReachMask_iff {m inv2 : ℕ} [NeZero m]
    (hinv2 : (2 : ZMod m)⁻¹ = (inv2 : ZMod m)) (d : ℕ) (x y : ZMod m) :
    (modExpReachMask m inv2 d x.val).testBit y.val = true ↔ y ∈ modExpReach m d x := by
  have hstep0 : ∀ z : ZMod m, (modStep0 m z).val = (inv2 * z.val) % m := by
    intro z
    unfold modStep0
    conv_lhs => rw [hinv2, ← ZMod.natCast_zmod_val z]
    rw [← Nat.cast_mul, ZMod.val_natCast]
  have hstep1 : ∀ z : ZMod m, (modStep1 m z).val = (inv2 * (3 * z.val + 1)) % m := by
    intro z
    unfold modStep1
    have hcast : (inv2 : ZMod m) * (3 * (z.val : ZMod m) + 1) =
        ((inv2 * (3 * z.val + 1) : ℕ) : ZMod m) := by push_cast; ring
    conv_lhs => rw [hinv2, ← ZMod.natCast_zmod_val z, hcast]
    rw [ZMod.val_natCast]
  induction d generalizing y with
  | zero =>
    have hreach0 : modExpReach m 0 x = {x} := by
      unfold modExpReach
      simp [modExpSphere]
    rw [hreach0]
    simp only [modExpReachMask, Finset.mem_singleton, Nat.testBit_shiftLeft, ge_iff_le,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hge, ht⟩
      have h0 : y.val - x.val = 0 := by
        by_cases hz : y.val - x.val = 0
        · exact hz
        · exfalso
          have hdiv : 1 / 2 ^ (y.val - x.val) = 0 := by
            apply Nat.div_eq_of_lt
            calc 1 < 2 ^ 1 := by decide
              _ ≤ 2 ^ (y.val - x.val) := Nat.pow_le_pow_right (by decide) (by omega)
          simp [Nat.testBit_eq_decide_div_mod_eq, hdiv] at ht
      have hval : y.val = x.val := by omega
      exact (ZMod.val_injective m) hval
    · intro rfl; simp
  | succ d ih =>
    simp only [modExpReachMask, modExpMaskStep]
    rw [testBit_foldl_or]
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
    have hreach_succ : y ∈ modExpReach m (d + 1) x ↔
        y ∈ modExpReach m d x ∨
        ∃ z ∈ modExpReach m d x, y = modStep0 m z ∨ y = modStep1 m z := by
      unfold modExpReach
      constructor
      · intro hy
        rcases Finset.mem_biUnion.mp hy with ⟨k, hk, hyk⟩
        rw [Finset.mem_range] at hk
        by_cases hkd : k < d + 1
        · left; exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hkd, hyk⟩
        · have hk_eq : k = d + 1 := by omega
          subst hk_eq
          simp only [modExpSphere, Finset.mem_union, Finset.mem_image] at hyk
          right
          rcases hyk with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
          · exact ⟨z, Finset.mem_biUnion.mpr ⟨d, Finset.mem_range.mpr (by omega), hz⟩, Or.inl rfl⟩
          · exact ⟨z, Finset.mem_biUnion.mpr ⟨d, Finset.mem_range.mpr (by omega), hz⟩, Or.inr rfl⟩
      · rintro (hy | ⟨z, hz, rfl | rfl⟩)
        · rcases Finset.mem_biUnion.mp hy with ⟨k, hk, hyk⟩
          rw [Finset.mem_range] at hk
          exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega), hyk⟩
        · rcases Finset.mem_biUnion.mp hz with ⟨k, hk, hzk⟩
          rw [Finset.mem_range] at hk
          refine Finset.mem_biUnion.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), ?_⟩
          simp only [modExpSphere, Finset.mem_union, Finset.mem_image]
          exact Or.inl ⟨z, hzk, rfl⟩
        · rcases Finset.mem_biUnion.mp hz with ⟨k, hk, hzk⟩
          rw [Finset.mem_range] at hk
          refine Finset.mem_biUnion.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), ?_⟩
          simp only [modExpSphere, Finset.mem_union, Finset.mem_image]
          exact Or.inr ⟨z, hzk, rfl⟩
    have hihy : (modExpReachMask m inv2 d x.val).testBit y.val = true ↔ y ∈ modExpReach m d x :=
      ih y
    rw [hreach_succ, ← hihy]
    constructor
    · rintro (h | ⟨a, ha, hmask, h0 | h1⟩)
      · exact Or.inl h
      · right
        refine ⟨(a : ZMod m), (ih (a : ZMod m)).mp ?_, ?_⟩
        · simpa [ZMod.val_natCast_of_lt ha] using hmask
        · left; apply ZMod.val_injective m
          rw [hstep0, ZMod.val_natCast_of_lt ha]; exact h0
      · right
        refine ⟨(a : ZMod m), (ih (a : ZMod m)).mp ?_, ?_⟩
        · simpa [ZMod.val_natCast_of_lt ha] using hmask
        · right; apply ZMod.val_injective m
          rw [hstep1, ZMod.val_natCast_of_lt ha]; exact h1
    · rintro (h | ⟨z, hz, rfl | rfl⟩)
      · exact Or.inl h
      · right
        exact ⟨z.val, ZMod.val_lt z, (ih z).mpr hz, Or.inl (hstep0 z)⟩
      · right
        exact ⟨z.val, ZMod.val_lt z, (ih z).mpr hz, Or.inr (hstep1 z)⟩

private theorem modExpHasDiamLe_iff_mask {m inv2 d : ℕ} [NeZero m]
    (hinv2 : (2 : ZMod m)⁻¹ = (inv2 : ZMod m)) :
    modExpHasDiamLe m d ↔
      ∀ x : Fin m, modExpReachMask m inv2 d x.val = 2 ^ m - 1 := by
  have hm_pos : 0 < m := NeZero.pos m
  have hfull : ∀ n : ℕ, (n = 2 ^ m - 1) ↔
      (∀ y : ℕ, y < m → n.testBit y = true) ∧ (∀ y : ℕ, m ≤ y → n.testBit y = false) := by
    intro n
    constructor
    · intro rfl
      refine ⟨fun y hy => ?_, fun y hy => ?_⟩
      · rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hy
      · rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false (by omega)
    · rintro ⟨hlt, hge⟩
      apply Nat.eq_of_testBit_eq
      intro y
      rw [Nat.testBit_two_pow_sub_one]
      by_cases hy : y < m
      · rw [hlt y hy, decide_eq_true hy]
      · rw [hge y (by omega), decide_eq_false hy]
  have hbound : ∀ (k x : ℕ), x < m → ∀ y : ℕ, m ≤ y →
      (modExpReachMask m inv2 k x).testBit y = false := by
    intro k x hx
    induction k with
    | zero =>
      intro y hy
      simp only [modExpReachMask, Nat.testBit_shiftLeft, ge_iff_le]
      rw [Bool.and_eq_false_iff]
      right
      have hge1 : 1 ≤ y - x := by omega
      have hdiv : 1 / 2 ^ (y - x) = 0 := by
        apply Nat.div_eq_of_lt
        calc 1 < 2 ^ 1 := by decide
          _ ≤ 2 ^ (y - x) := Nat.pow_le_pow_right (by decide) hge1
      simp [Nat.testBit_eq_decide_div_mod_eq, hdiv]
    | succ k ihk =>
      intro y hy
      simp only [modExpReachMask, modExpMaskStep]
      rw [testBit_foldl_or, ihk y hy, Bool.false_or]
      rw [Bool.eq_false_iff]
      intro h
      rcases List.any_eq_true.mp h with ⟨a, _, ha⟩
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ha
      rcases ha.2 with h0 | h1
      · have := Nat.mod_lt (inv2 * a) hm_pos; omega
      · have := Nat.mod_lt (inv2 * (3 * a + 1)) hm_pos; omega
  constructor
  · intro hdiam x
    rw [hfull]
    refine ⟨fun y hy => ?_, hbound d x.val x.isLt⟩
    have hx : ((x.val : ZMod m)).val = x.val := ZMod.val_natCast_of_lt x.isLt
    have hy' : ((y : ZMod m)).val = y := ZMod.val_natCast_of_lt hy
    rw [← hx, ← hy']
    exact (testBit_modExpReachMask_iff hinv2 d (x.val : ZMod m) (y : ZMod m)).mpr
      (hdiam (x.val : ZMod m) (y : ZMod m))
  · intro hmask x y
    have hm_eq := hmask ⟨x.val, ZMod.val_lt x⟩
    have ht : (modExpReachMask m inv2 d x.val).testBit y.val = true :=
      ((hfull _).mp hm_eq).1 y.val (ZMod.val_lt y)
    exact (testBit_modExpReachMask_iff hinv2 d x y).mp ht

private theorem inv_two_zmod_eq {m inv2 : ℕ} (hm : Nat.Coprime m 6)
    (h : (2 : ZMod m) * (inv2 : ZMod m) = 1) :
    (2 : ZMod m)⁻¹ = (inv2 : ZMod m) := by
  calc (2 : ZMod m)⁻¹ = (2 : ZMod m)⁻¹ * 1 := (mul_one _).symm
    _ = (2 : ZMod m)⁻¹ * ((2 : ZMod m) * (inv2 : ZMod m)) := by rw [h]
    _ = ((2 : ZMod m)⁻¹ * (2 : ZMod m)) * (inv2 : ZMod m) := by ring
    _ = (inv2 : ZMod m) := by rw [inv_mul_two_zmod hm, one_mul]

/-- **Exact Certified Diameters for Small Moduli (`m = 5, 7, 11, 13`)**:
`diam(G_5) = 4`, `diam(G_7) = 5`, `diam(G_11) = 5`, `diam(G_13) = 6` (pure kernel `decide`
via exact bitmask BFS equivalence). -/
theorem modExpDigraph_diam_5 : modExpHasDiamLe 5 4 ∧ ¬ modExpHasDiamLe 5 3 := by
  have hinv : (2 : ZMod 5)⁻¹ = (3 : ZMod 5) := inv_two_zmod_eq (by decide) (by decide)
  rw [modExpHasDiamLe_iff_mask hinv, modExpHasDiamLe_iff_mask hinv]
  decide

theorem modExpDigraph_diam_7 : modExpHasDiamLe 7 5 ∧ ¬ modExpHasDiamLe 7 4 := by
  have hinv : (2 : ZMod 7)⁻¹ = (4 : ZMod 7) := inv_two_zmod_eq (by decide) (by decide)
  rw [modExpHasDiamLe_iff_mask hinv, modExpHasDiamLe_iff_mask hinv]
  decide

theorem modExpDigraph_diam_11 : modExpHasDiamLe 11 5 ∧ ¬ modExpHasDiamLe 11 4 := by
  have hinv : (2 : ZMod 11)⁻¹ = (6 : ZMod 11) := inv_two_zmod_eq (by decide) (by decide)
  rw [modExpHasDiamLe_iff_mask hinv, modExpHasDiamLe_iff_mask hinv]
  decide

theorem modExpDigraph_diam_13 : modExpHasDiamLe 13 6 ∧ ¬ modExpHasDiamLe 13 5 := by
  have hinv : (2 : ZMod 13)⁻¹ = (7 : ZMod 13) := inv_two_zmod_eq (by decide) (by decide)
  rw [modExpHasDiamLe_iff_mask hinv, modExpHasDiamLe_iff_mask hinv]
  decide

end ModularDigraphAndDiameters

/-! ## §2. Exact Symmetrized Operators (`P_m P_m^*`, `P_m^* P_m`), Fixed-Point Collapse, & Non-Normal Bounds -/

section SymmetrizedOperatorsAndCollapse

/-- Unitary affine shift operator `U_{3x+1}` on `ZMod m → ℂ`: `(U_{3x+1} f)(x) = f(3 x + 1)`. -/
def modExpShift3x1 (m : ℕ) (f : ZMod m → ℂ) (x : ZMod m) : ℂ :=
  f (3 * x + 1)

/-- Inverse unitary affine shift `U_{3x+1}^{-1}` on `ZMod m → ℂ`: `f(3⁻¹ (x - 1))`. -/
def modExpShift3x1Inv (m : ℕ) (f : ZMod m → ℂ) (x : ZMod m) : ℂ :=
  f ((3 : ZMod m)⁻¹ * (x - 1))

/-- Dual unitary affine shift `U_{3y+2⁻¹}` on `ZMod m → ℂ`: `f(3 y + 2⁻¹)`. -/
def modExpShift3yHalf (m : ℕ) (f : ZMod m → ℂ) (y : ZMod m) : ℂ :=
  f (3 * y + (2 : ZMod m)⁻¹)

/-- Inverse dual unitary affine shift `U_{3y+2⁻¹}^{-1}` on `ZMod m → ℂ`: `f(3⁻¹ (y - 2⁻¹))`. -/
def modExpShift3yHalfInv (m : ℕ) (f : ZMod m → ℂ) (y : ZMod m) : ℂ :=
  f ((3 : ZMod m)⁻¹ * (y - (2 : ZMod m)⁻¹))

/-- **Exact Closed Form of Adjoint `P_m^*` (`modExpPushC_eq_inv`)**:
For `Nat.Coprime m 6`, `(P_m^* g)(y) = (1/2) g(2 y) + (1/2) g(3⁻¹ (2 y - 1))`. -/
theorem modExpPushC_eq_inv {m : ℕ} (hm : Nat.Coprime m 6) [NeZero m]
    (g : ZMod m → ℂ) (y : ZMod m) :
    modExpPushC m g y =
      (1 / 2 : ℂ) * g (2 * y) + (1 / 2 : ℂ) * g ((3 : ZMod m)⁻¹ * (2 * y - 1)) := by
  unfold modExpPushC
  have hsplit : ∀ x : ZMod m,
      g x * ((if modStep0 m x = y then (1 / 2 : ℂ) else 0) +
        (if modStep1 m x = y then (1 / 2 : ℂ) else 0)) =
      (if modStep0 m x = y then (1 / 2 : ℂ) * g x else 0) +
      (if modStep1 m x = y then (1 / 2 : ℂ) * g x else 0) := by
    intro x; split_ifs <;> ring
  simp only [hsplit, Finset.sum_add_distrib]
  have h0 : ∑ x : ZMod m, (if modStep0 m x = y then (1 / 2 : ℂ) * g x else 0) =
      (1 / 2 : ℂ) * g (2 * y) := by
    have hiff : ∀ x : ZMod m, modStep0 m x = y ↔ x = 2 * y := fun x =>
      (modStep0Equiv hm).eq_symm_apply.symm
    simp [hiff]
  have h1 : ∑ x : ZMod m, (if modStep1 m x = y then (1 / 2 : ℂ) * g x else 0) =
      (1 / 2 : ℂ) * g ((3 : ZMod m)⁻¹ * (2 * y - 1)) := by
    have hiff : ∀ x : ZMod m, modStep1 m x = y ↔ x = (3 : ZMod m)⁻¹ * (2 * y - 1) := fun x =>
      (modStep1Equiv hm).eq_symm_apply.symm
    simp [hiff]
  rw [h0, h1]

/-- **Exact Complex Hilbert-Space Adjoint Identity (`modExpMarkovC_inner_adj`)**:
`⟨P_m f, g⟩ = ⟨f, P_m^* g⟩` on `L^2(ZMod m, ℂ)`. -/
theorem modExpMarkovC_inner_adj {m : ℕ} [NeZero m] (f g : ZMod m → ℂ) :
    ∑ x : ZMod m, modExpMarkovC m f x * star (g x) =
      ∑ y : ZMod m, f y * star (modExpPushC m g y) := by
  unfold modExpMarkovC modExpPushC
  have hl : ∑ x : ZMod m,
        ((1 / 2 : ℂ) * f (modStep0 m x) + (1 / 2 : ℂ) * f (modStep1 m x)) * star (g x) =
      ∑ x : ZMod m, ∑ y : ZMod m,
        f y * (star (g x) *
          ((if modStep0 m x = y then (1 / 2 : ℂ) else 0) +
           (if modStep1 m x = y then (1 / 2 : ℂ) else 0))) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    ring
  rw [hl, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum, star_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [star_mul', star_add]
  have hite0 : star (if modStep0 m x = y then (1 / 2 : ℂ) else 0) =
      if modStep0 m x = y then (1 / 2 : ℂ) else 0 := by
    split_ifs <;> simp
  have hite1 : star (if modStep1 m x = y then (1 / 2 : ℂ) else 0) =
      if modStep1 m x = y then (1 / 2 : ℂ) else 0 := by
    split_ifs <;> simp
  rw [hite0, hite1]

/-- **Exact Symmetrized Identity I (`modExpMarkovC_comp_adj`)**:
For every `m` with `Nat.Coprime m 6` and every `f : ZMod m → ℂ`,
`P_m P_m^* = (1 / 2) I + (1 / 4) (U_{3x+1} + U_{3x+1}^{-1})`,
equivalently `(Q_m^* Q_m)` for the pushforward Markov operator `Q_m = P_m^*`! -/
theorem modExpMarkovC_comp_adj {m : ℕ} (hm : Nat.Coprime m 6) [NeZero m]
    (f : ZMod m → ℂ) (x : ZMod m) :
    modExpMarkovC m (modExpPushC m f) x =
      (1 / 2 : ℂ) * f x +
        (1 / 4 : ℂ) * (modExpShift3x1 m f x + modExpShift3x1Inv m f x) := by
  have h2 := two_mul_inv_zmod hm
  have h3 := inv_mul_three_zmod hm
  unfold modExpMarkovC modExpShift3x1 modExpShift3x1Inv
  rw [modExpPushC_eq_inv hm, modExpPushC_eq_inv hm]
  have h00 : (2 : ZMod m) * modStep0 m x = x := by
    unfold modStep0; rw [← mul_assoc, h2, one_mul]
  have h10 : (2 : ZMod m) * modStep1 m x = 3 * x + 1 := by
    unfold modStep1; rw [← mul_assoc, h2, one_mul]
  have h11 : (3 : ZMod m)⁻¹ * (2 * modStep1 m x - 1) = x := by
    rw [h10, add_sub_cancel_right, ← mul_assoc, h3, one_mul]
  rw [h00, h11, h10]
  ring

/-- **Exact Symmetrized Identity II (`modExpMarkovC_adj_comp`)**:
For every `m` with `Nat.Coprime m 6` and every `f : ZMod m → ℂ`,
`P_m^* P_m = (1 / 2) I + (1 / 4) (U_{3y+2⁻¹} + U_{3y+2⁻¹}^{-1})`. -/
theorem modExpMarkovC_adj_comp {m : ℕ} (hm : Nat.Coprime m 6) [NeZero m]
    (f : ZMod m → ℂ) (y : ZMod m) :
    modExpPushC m (modExpMarkovC m f) y =
      (1 / 2 : ℂ) * f y +
        (1 / 4 : ℂ) * (modExpShift3yHalf m f y + modExpShift3yHalfInv m f y) := by
  have h2 := inv_mul_two_zmod hm
  have h3 := three_mul_inv_zmod hm
  rw [modExpPushC_eq_inv hm]
  unfold modExpMarkovC modExpShift3yHalf modExpShift3yHalfInv
  have h00 : modStep0 m (2 * y) = y := by
    unfold modStep0; rw [← mul_assoc, h2, one_mul]
  have h01 : modStep1 m (2 * y) = 3 * y + (2 : ZMod m)⁻¹ := by
    unfold modStep1
    calc (2 : ZMod m)⁻¹ * (3 * (2 * y) + 1)
        = 3 * (((2 : ZMod m)⁻¹ * 2) * y) + (2 : ZMod m)⁻¹ := by ring
      _ = 3 * y + (2 : ZMod m)⁻¹ := by rw [h2, one_mul]
  have h10 : modStep0 m ((3 : ZMod m)⁻¹ * (2 * y - 1)) = (3 : ZMod m)⁻¹ * (y - (2 : ZMod m)⁻¹) := by
    unfold modStep0
    calc (2 : ZMod m)⁻¹ * ((3 : ZMod m)⁻¹ * (2 * y - 1))
        = (3 : ZMod m)⁻¹ * ((((2 : ZMod m)⁻¹ * 2) * y) - (2 : ZMod m)⁻¹) := by ring
      _ = (3 : ZMod m)⁻¹ * (y - (2 : ZMod m)⁻¹) := by rw [h2, one_mul]
  have h11 : modStep1 m ((3 : ZMod m)⁻¹ * (2 * y - 1)) = y := by
    unfold modStep1
    rw [← mul_assoc, h3, one_mul, sub_add_cancel, ← mul_assoc, h2, one_mul]
  rw [h00, h01, h10, h11]
  ring

/-- **Unitary Conjugation between `P_m^* P_m` and `P_m P_m^*` (`modExpMarkovC_symmetrized_unitary_conj`)**:
`U_{g_0} (P_m^* P_m f) = P_m P_m^* (U_{g_0} f)` where `(U_{g_0} f)(x) = f(2⁻¹ x)`. -/
theorem modExpMarkovC_symmetrized_unitary_conj {m : ℕ} (hm : Nat.Coprime m 6) [NeZero m]
    (f : ZMod m → ℂ) (x : ZMod m) :
    modExpPushC m (modExpMarkovC m f) (modStep0 m x) =
      modExpMarkovC m (modExpPushC m (fun y => f (modStep0 m y))) x := by
  rw [modExpMarkovC_adj_comp hm, modExpMarkovC_comp_adj hm]
  unfold modExpShift3yHalf modExpShift3yHalfInv modExpShift3x1 modExpShift3x1Inv modStep0
  have h1 : 3 * ((2 : ZMod m)⁻¹ * x) + (2 : ZMod m)⁻¹ = (2 : ZMod m)⁻¹ * (3 * x + 1) := by ring
  have h2 : (3 : ZMod m)⁻¹ * ((2 : ZMod m)⁻¹ * x - (2 : ZMod m)⁻¹) =
      (2 : ZMod m)⁻¹ * ((3 : ZMod m)⁻¹ * (x - 1)) := by ring
  rw [h1, h2]

/-! ### 2.1 Unique Fixed Point `x_* = -2⁻¹` Collapse & Exact 1-Step Unit-Norm `‖P_m|_{1^⊥}‖_2 = 1` -/

/-- `x_* = -2⁻¹` is the UNIQUE fixed point of `x ↦ 3 x + 1` in `ZMod m` (`Nat.Coprime m 6`). -/
theorem modExp_threeXPlusOne_fixed_iff {m : ℕ} (hm : Nat.Coprime m 6) (x : ZMod m) :
    (3 : ZMod m) * x + 1 = x ↔ x = -(2 : ZMod m)⁻¹ := by
  have h2 := two_mul_inv_zmod hm
  constructor
  · intro h
    have hsub : (2 : ZMod m) * x = -1 := by
      have : (3 : ZMod m) * x + 1 - x = 0 := sub_eq_zero.mpr h
      have hring : (3 : ZMod m) * x + 1 - x = 2 * x + 1 := by ring
      rw [hring] at this
      exact eq_neg_of_add_eq_zero_left this
    have hmul := congrArg (fun z => (2 : ZMod m)⁻¹ * z) hsub
    rw [← mul_assoc, inv_mul_two_zmod hm, one_mul, mul_neg_one] at hmul
    exact hmul
  · intro h
    rw [h]
    calc (3 : ZMod m) * -(2 : ZMod m)⁻¹ + 1
        = -((2 : ZMod m) * (2 : ZMod m)⁻¹) - (2 : ZMod m)⁻¹ + 1 := by ring
      _ = -(2 : ZMod m)⁻¹ := by rw [h2]; ring

/-- **Exact Branch-Collapse Characterization (`modExp_collapse_at_neg_inv_two`)**:
`g_0(x) = g_1(x)` in `ZMod m` iff `x = -2⁻¹`, at which point BOTH branches collapse onto `-4⁻¹`. -/
theorem modExp_collapse_at_neg_inv_two {m : ℕ} (hm : Nat.Coprime m 6) :
    modStep0 m (-(2 : ZMod m)⁻¹) = -(4 : ZMod m)⁻¹ ∧
    modStep1 m (-(2 : ZMod m)⁻¹) = -(4 : ZMod m)⁻¹ ∧
    ∀ x : ZMod m, modStep0 m x = modStep1 m x ↔ x = -(2 : ZMod m)⁻¹ := by
  have h2 := two_mul_inv_zmod hm
  have h4eq := (four_mul_inv_zmod hm).2.1
  have hg0 : modStep0 m (-(2 : ZMod m)⁻¹) = -(4 : ZMod m)⁻¹ := by
    unfold modStep0; rw [mul_neg, h4eq]
  have hg1 : modStep1 m (-(2 : ZMod m)⁻¹) = -(4 : ZMod m)⁻¹ := by
    unfold modStep1
    rw [(modExp_threeXPlusOne_fixed_iff hm (-(2 : ZMod m)⁻¹)).mpr rfl, mul_neg, h4eq]
  refine ⟨hg0, hg1, fun x => ?_⟩
  constructor
  · intro h
    have hmul := congrArg (fun z => (2 : ZMod m) * z) h
    dsimp only [modStep0, modStep1] at hmul
    rw [← mul_assoc, h2, one_mul, ← mul_assoc, h2, one_mul] at hmul
    exact (modExp_threeXPlusOne_fixed_iff hm x).mp hmul.symm
  · intro hx
    rw [hx, hg0, hg1]

/-- Universal complex `L^2` non-expansiveness `‖P_m f‖_2^2 ≤ ‖f‖_2^2`. -/
theorem modExpMarkovC_l2_contraction {m : ℕ} (hm : Nat.Coprime m 6) [NeZero m]
    (f : ZMod m → ℂ) :
    ∑ x : ZMod m, ‖modExpMarkovC m f x‖ ^ 2 ≤ ∑ y : ZMod m, ‖f y‖ ^ 2 := by
  have hpt : ∀ x : ZMod m,
      ‖modExpMarkovC m f x‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖f (modStep0 m x)‖ ^ 2 + (1 / 2 : ℝ) * ‖f (modStep1 m x)‖ ^ 2 := by
    intro x
    unfold modExpMarkovC
    have htri : ‖(1 / 2 : ℂ) * f (modStep0 m x) + (1 / 2 : ℂ) * f (modStep1 m x)‖ ≤
        (1 / 2 : ℝ) * ‖f (modStep0 m x)‖ + (1 / 2 : ℝ) * ‖f (modStep1 m x)‖ := by
      calc ‖(1 / 2 : ℂ) * f (modStep0 m x) + (1 / 2 : ℂ) * f (modStep1 m x)‖
          ≤ ‖(1 / 2 : ℂ) * f (modStep0 m x)‖ + ‖(1 / 2 : ℂ) * f (modStep1 m x)‖ := norm_add_le _ _
        _ = (1 / 2 : ℝ) * ‖f (modStep0 m x)‖ + (1 / 2 : ℝ) * ‖f (modStep1 m x)‖ := by
              rw [norm_mul, norm_mul]; norm_num
    have hsq : ‖(1 / 2 : ℂ) * f (modStep0 m x) + (1 / 2 : ℂ) * f (modStep1 m x)‖ ^ 2 ≤
        ((1 / 2 : ℝ) * ‖f (modStep0 m x)‖ + (1 / 2 : ℝ) * ‖f (modStep1 m x)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hconv : ((1 / 2 : ℝ) * ‖f (modStep0 m x)‖ + (1 / 2 : ℝ) * ‖f (modStep1 m x)‖) ^ 2 ≤
        (1 / 2 : ℝ) * ‖f (modStep0 m x)‖ ^ 2 + (1 / 2 : ℝ) * ‖f (modStep1 m x)‖ ^ 2 := by
      nlinarith [sq_nonneg (‖f (modStep0 m x)‖ - ‖f (modStep1 m x)‖)]
    exact le_trans hsq hconv
  calc ∑ x : ZMod m, ‖modExpMarkovC m f x‖ ^ 2
      ≤ ∑ x : ZMod m, ((1 / 2 : ℝ) * ‖f (modStep0 m x)‖ ^ 2 +
          (1 / 2 : ℝ) * ‖f (modStep1 m x)‖ ^ 2) := Finset.sum_le_sum fun x _ => hpt x
    _ = (1 / 2 : ℝ) * (∑ x : ZMod m, ‖f (modStep0 m x)‖ ^ 2) +
          (1 / 2 : ℝ) * (∑ x : ZMod m, ‖f (modStep1 m x)‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = (1 / 2 : ℝ) * (∑ y : ZMod m, ‖f y‖ ^ 2) + (1 / 2 : ℝ) * (∑ y : ZMod m, ‖f y‖ ^ 2) := by
          have h0 : ∑ x : ZMod m, ‖f (modStep0 m x)‖ ^ 2 = ∑ y : ZMod m, ‖f y‖ ^ 2 :=
            Equiv.sum_comp (modStep0Equiv hm) (fun y => ‖f y‖ ^ 2)
          have h1 : ∑ x : ZMod m, ‖f (modStep1 m x)‖ ^ 2 = ∑ y : ZMod m, ‖f y‖ ^ 2 :=
            Equiv.sum_comp (modStep1Equiv hm) (fun y => ‖f y‖ ^ 2)
          rw [h0, h1]
    _ = ∑ y : ZMod m, ‖f y‖ ^ 2 := by ring

/-- Universal complex `L^2` non-expansiveness for the adjoint `‖P_m^* g‖_2^2 ≤ ‖g‖_2^2`. -/
theorem modExpPushC_l2_contraction {m : ℕ} (hm : Nat.Coprime m 6) [NeZero m]
    (g : ZMod m → ℂ) :
    ∑ y : ZMod m, ‖modExpPushC m g y‖ ^ 2 ≤ ∑ x : ZMod m, ‖g x‖ ^ 2 := by
  have hpt : ∀ y : ZMod m,
      ‖modExpPushC m g y‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖g ((modStep0Equiv hm).symm y)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖g ((modStep1Equiv hm).symm y)‖ ^ 2 := by
    intro y
    rw [modExpPushC_eq_inv hm]
    have htri :
        ‖(1 / 2 : ℂ) * g (2 * y) + (1 / 2 : ℂ) * g ((3 : ZMod m)⁻¹ * (2 * y - 1))‖ ≤
        (1 / 2 : ℝ) * ‖g (2 * y)‖ + (1 / 2 : ℝ) * ‖g ((3 : ZMod m)⁻¹ * (2 * y - 1))‖ := by
      calc ‖(1 / 2 : ℂ) * g (2 * y) + (1 / 2 : ℂ) * g ((3 : ZMod m)⁻¹ * (2 * y - 1))‖
          ≤ ‖(1 / 2 : ℂ) * g (2 * y)‖ +
              ‖(1 / 2 : ℂ) * g ((3 : ZMod m)⁻¹ * (2 * y - 1))‖ := norm_add_le _ _
        _ = (1 / 2 : ℝ) * ‖g (2 * y)‖ +
              (1 / 2 : ℝ) * ‖g ((3 : ZMod m)⁻¹ * (2 * y - 1))‖ := by
              rw [norm_mul, norm_mul]; norm_num
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hconv :
        ((1 / 2 : ℝ) * ‖g (2 * y)‖ +
          (1 / 2 : ℝ) * ‖g ((3 : ZMod m)⁻¹ * (2 * y - 1))‖) ^ 2 ≤
        (1 / 2 : ℝ) * ‖g (2 * y)‖ ^ 2 +
          (1 / 2 : ℝ) * ‖g ((3 : ZMod m)⁻¹ * (2 * y - 1))‖ ^ 2 := by
      nlinarith [sq_nonneg (‖g (2 * y)‖ - ‖g ((3 : ZMod m)⁻¹ * (2 * y - 1))‖)]
    exact le_trans hsq hconv
  calc ∑ y : ZMod m, ‖modExpPushC m g y‖ ^ 2
      ≤ ∑ y : ZMod m, ((1 / 2 : ℝ) * ‖g ((modStep0Equiv hm).symm y)‖ ^ 2 +
          (1 / 2 : ℝ) * ‖g ((modStep1Equiv hm).symm y)‖ ^ 2) := Finset.sum_le_sum fun y _ => hpt y
    _ = (1 / 2 : ℝ) * (∑ y : ZMod m, ‖g ((modStep0Equiv hm).symm y)‖ ^ 2) +
          (1 / 2 : ℝ) * (∑ y : ZMod m, ‖g ((modStep1Equiv hm).symm y)‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = (1 / 2 : ℝ) * (∑ x : ZMod m, ‖g x‖ ^ 2) + (1 / 2 : ℝ) * (∑ x : ZMod m, ‖g x‖ ^ 2) := by
          rw [Equiv.sum_comp (modStep0Equiv hm).symm (fun x => ‖g x‖ ^ 2),
              Equiv.sum_comp (modStep1Equiv hm).symm (fun x => ‖g x‖ ^ 2)]
    _ = ∑ x : ZMod m, ‖g x‖ ^ 2 := by ring

/-- **Exact 1-Step Unit-Norm Singular Value Collapse (`modExpMarkovC_oneStep_unit_norm_both`)**:
For every `m ≥ 5` (`Nat.Coprime m 6`), BOTH `P_m` and `P_m^*` attain exact operator norm `1` on
`1^⊥` (`P_m (δ_{-4⁻¹} - 1/m) = δ_{-2⁻¹} - 1/m` and `P_m^* (δ_{-2⁻¹} - 1/m) = δ_{-4⁻¹} - 1/m`)! -/
theorem modExpMarkovC_oneStep_unit_norm_both {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6)
    [NeZero m] :
    (let f : ZMod m → ℂ := fun y => (if y = -(4 : ZMod m)⁻¹ then 1 else 0) - 1 / (m : ℂ)
     let g : ZMod m → ℂ := fun x => (if x = -(2 : ZMod m)⁻¹ then 1 else 0) - 1 / (m : ℂ)
     (∑ y : ZMod m, f y = 0) ∧ (∑ x : ZMod m, g x = 0) ∧
     (0 < ∑ y : ZMod m, ‖f y‖ ^ 2) ∧
     (modExpMarkovC m f = g) ∧ (modExpPushC m g = f) ∧
     (∑ x : ZMod m, ‖modExpMarkovC m f x‖ ^ 2 = ∑ y : ZMod m, ‖f y‖ ^ 2) ∧
     (∑ y : ZMod m, ‖modExpPushC m g y‖ ^ 2 = ∑ x : ZMod m, ‖g x‖ ^ 2)) := by
  dsimp only
  set u : ZMod m := -(4 : ZMod m)⁻¹
  set v : ZMod m := -(2 : ZMod m)⁻¹
  set f : ZMod m → ℂ := fun y => (if y = u then (1 : ℂ) else 0) - 1 / (m : ℂ)
  set g : ZMod m → ℂ := fun x => (if x = v then (1 : ℂ) else 0) - 1 / (m : ℂ)
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have ⟨hg0v, hg1v, _⟩ := modExp_collapse_at_neg_inv_two hm6
  have hsum_zero : ∀ a : ZMod m,
      ∑ y : ZMod m, ((if y = a then (1 : ℂ) else 0) - 1 / (m : ℂ)) = 0 := by
    intro a
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    field_simp
    ring
  have h0iff : ∀ x : ZMod m, modStep0 m x = u ↔ x = v := by
    intro x
    constructor
    · intro h
      exact (modStep0_bijective hm6).1 (h.trans hg0v.symm)
    · intro hx; rw [hx, hg0v]
  have h1iff : ∀ x : ZMod m, modStep1 m x = u ↔ x = v := by
    intro x
    constructor
    · intro h
      exact (modStep1_bijective hm6).1 (h.trans hg1v.symm)
    · intro hx; rw [hx, hg1v]
  have hPf : modExpMarkovC m f = g := by
    funext x
    unfold modExpMarkovC
    simp only [f, g, h0iff, h1iff]
    ring
  have hPg : modExpPushC m g = f := by
    funext y
    rw [modExpPushC_eq_inv hm6]
    have h0inv : (2 : ZMod m) * y = v ↔ y = u := by
      have hiff := (modStep0Equiv hm6).symm_apply_eq (x := y) (y := v)
      change (2 : ZMod m) * y = v ↔ y = modStep0 m v at hiff
      rw [hiff, hg0v]
    have h1inv : (3 : ZMod m)⁻¹ * (2 * y - 1) = v ↔ y = u := by
      have hiff := (modStep1Equiv hm6).symm_apply_eq (x := y) (y := v)
      change (3 : ZMod m)⁻¹ * (2 * y - 1) = v ↔ y = modStep1 m v at hiff
      rw [hiff, hg1v]
    simp only [g, f, h0inv, h1inv]
    ring
  have hnorm : ∀ a : ZMod m,
      ∑ y : ZMod m, ‖(if y = a then (1 : ℂ) else 0) - 1 / (m : ℂ)‖ ^ 2 = 1 - 1 / (m : ℝ) := by
    intro a
    have hpt : ∀ y : ZMod m,
        ‖(if y = a then (1 : ℂ) else 0) - 1 / (m : ℂ)‖ ^ 2 =
          ((if y = a then (1 : ℝ) else 0) - 1 / (m : ℝ)) ^ 2 := by
      intro y
      have hcast : (if y = a then (1 : ℂ) else 0) - 1 / (m : ℂ) =
          (((if y = a then (1 : ℝ) else 0) - 1 / (m : ℝ) : ℝ) : ℂ) := by
        split_ifs <;> push_cast <;> ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp only [hpt]
    have hexp : ∀ y : ZMod m,
        ((if y = a then (1 : ℝ) else 0) - 1 / (m : ℝ)) ^ 2 =
          (if y = a then (1 : ℝ) else 0) - 2 / (m : ℝ) * (if y = a then (1 : ℝ) else 0) +
            (1 / (m : ℝ)) ^ 2 := by
      intro y; split_ifs <;> ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul]
    field_simp
    ring
  refine ⟨hsum_zero u, hsum_zero v, ?_, hPf, hPg, ?_, ?_⟩
  · rw [hnorm u]
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
    rw [sub_pos, div_lt_one hm_posR]
    linarith
  · rw [hPf, hnorm v, hnorm u]
  · rw [hPg, hnorm u, hnorm v]

/-! ### 2.2 Universal TV Mixing-Time Lower Bound & Elementary Real-Space Fixed-`k` `L^2` Lower Bound -/

theorem modCompDist_nonneg {m : ℕ} [NeZero m] (k : ℕ) (r y : ZMod m) :
    0 ≤ modCompDist m k r y := by
  induction k generalizing y with
  | zero =>
    unfold modCompDist
    split_ifs <;> norm_num
  | succ k ih =>
    unfold modCompDist modCompPush
    refine Finset.sum_nonneg fun x _ => mul_nonneg (ih x) ?_
    apply add_nonneg <;> (split_ifs <;> norm_num)

theorem modCompDist_sum_one {m : ℕ} [NeZero m] (k : ℕ) (r : ZMod m) :
    ∑ y : ZMod m, modCompDist m k r y = 1 := by
  induction k with
  | zero =>
    unfold modCompDist
    simp
  | succ k ih =>
    unfold modCompDist modCompPush
    rw [Finset.sum_comm]
    have hinner : ∀ x : ZMod m,
        ∑ y : ZMod m, modCompDist m k r x *
          ((if modStep0 m x = y then (1 / 2 : ℝ) else 0) +
           (if modStep1 m x = y then (1 / 2 : ℝ) else 0)) =
        modCompDist m k r x := by
      intro x
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    simp only [hinner]
    exact ih

/-- Every positive-mass vertex of `(P_m^*)^k δ_r` lies in the `k`-step sphere `modExpSphere m k r`. -/
theorem modCompDist_support_subset_sphere {m : ℕ} [NeZero m] (k : ℕ) (r y : ZMod m)
    (hy : y ∉ modExpSphere m k r) :
    modCompDist m k r y = 0 := by
  induction k generalizing y with
  | zero =>
    simp only [modExpSphere, Finset.mem_singleton] at hy
    unfold modCompDist
    simp [Ne.symm hy]
  | succ k ih =>
    unfold modCompDist modCompPush
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : x ∈ modExpSphere m k r
    · have h0 : modStep0 m x ≠ y := by
        intro heq
        apply hy
        simp only [modExpSphere, Finset.mem_union, Finset.mem_image]
        exact Or.inl ⟨x, hx, heq⟩
      have h1 : modStep1 m x ≠ y := by
        intro heq
        apply hy
        simp only [modExpSphere, Finset.mem_union, Finset.mem_image]
        exact Or.inr ⟨x, hx, heq⟩
      simp [h0, h1]
    · rw [ih x hx, zero_mul]

/-- **Universal Logarithmic TV Mixing-Time Lower Bound (`modCompMarkov_tv_lower_bound`)**:
For EVERY `m ≥ 1`, EVERY starting residue `r : ZMod m`, and EVERY step `k : ℕ`,
`1 - 2^k / m ≤ modTV m (modCompDist m k r) (modUnif m)`.
In particular, `modTV ≤ 1 / 4` requires `2^k ≥ (3 / 4) m` (`t_mix(1/4) ≥ log_2(3 m / 4)`). -/
theorem modCompMarkov_tv_lower_bound {m : ℕ} [NeZero m] (r : ZMod m) (k : ℕ) :
    1 - (2 : ℝ) ^ k / (m : ℝ) ≤ modTV m (modCompDist m k r) (modUnif m) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  set S : Finset (ZMod m) := modExpSphere m k r
  set Sc : Finset (ZMod m) := Finset.univ \ S
  have hdisj : Disjoint S Sc := Finset.disjoint_sdiff
  have hunion : S ∪ Sc = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
  have hsum_split :
      ∑ y : ZMod m, |modCompDist m k r y - modUnif m y| =
        (∑ y ∈ S, |modCompDist m k r y - modUnif m y|) +
        (∑ y ∈ Sc, |modCompDist m k r y - modUnif m y|) := by
    rw [← Finset.sum_union hdisj, hunion]
  have hSc_eq :
      ∑ y ∈ Sc, |modCompDist m k r y - modUnif m y| = 1 - (S.card : ℝ) / (m : ℝ) := by
    have hterm : ∀ y ∈ Sc, |modCompDist m k r y - modUnif m y| = 1 / (m : ℝ) := by
      intro y hy
      have hnot : y ∉ S := (Finset.mem_sdiff.mp hy).2
      rw [modCompDist_support_subset_sphere k r y hnot, zero_sub, abs_neg]
      unfold modUnif
      exact abs_of_pos (div_pos one_pos hm_pos)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard : Sc.card = m - S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, ZMod.card]
    have hle : S.card ≤ m := by
      simpa [ZMod.card] using Finset.card_le_univ S
    rw [hcard, Nat.cast_sub hle]
    field_simp
  have hS_ge : 1 - (S.card : ℝ) / (m : ℝ) ≤ ∑ y ∈ S, |modCompDist m k r y - modUnif m y| := by
    have hsum_S : ∑ y ∈ S, modCompDist m k r y = 1 := by
      have h1 := modCompDist_sum_one k r
      rw [← hunion, Finset.sum_union hdisj] at h1
      have hzero : ∑ y ∈ Sc, modCompDist m k r y = 0 :=
        Finset.sum_eq_zero fun y hy =>
          modCompDist_support_subset_sphere k r y (Finset.mem_sdiff.mp hy).2
      linarith
    have hsum_unif : ∑ y ∈ S, modUnif m y = (S.card : ℝ) / (m : ℝ) := by
      unfold modUnif
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    calc 1 - (S.card : ℝ) / (m : ℝ)
        = ∑ y ∈ S, (modCompDist m k r y - modUnif m y) := by
            rw [Finset.sum_sub_distrib, hsum_S, hsum_unif]
      _ ≤ ∑ y ∈ S, |modCompDist m k r y - modUnif m y| :=
            Finset.sum_le_sum fun y _ => le_abs_self _
  have hS_le : (S.card : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast modExpSphere_card_le m k r
  have hdiv_le : (S.card : ℝ) / (m : ℝ) ≤ (2 : ℝ) ^ k / (m : ℝ) :=
    div_le_div_of_nonneg_right hS_le (le_of_lt hm_pos)
  unfold modTV
  rw [hsum_split, hSc_eq]
  linarith

/-- **Elementary Real-Space Fixed-`k` Non-Normal `L^2` Lower Bound (`modCompMarkov_fixed_k_l2_elem_lower`)**:
For every `m, k` with `2 ^ k < m`, the centered indicator `f = 1_{S_k(0)} - |S_k(0)| / m ∈ 1^⊥`
satisfies `((1 - 2^k / m) / 2^k) * ‖f‖_2^2 ≤ ‖P_m^k f‖_2^2`, keeping `‖P_m^k|_{1^⊥}‖_2` strictly
bounded away from `0` uniformly in `m` (sharpened to `→ 1` in §4 via the Dual Fourier Walk!). -/
theorem modCompMarkov_fixed_k_l2_elem_lower {m k : ℕ} [NeZero m] (hkm : 2 ^ k < m) :
    ∃ f : ZMod m → ℝ,
      (∑ y : ZMod m, f y = 0) ∧
      (0 < ∑ y : ZMod m, (f y) ^ 2) ∧
      (((1 - (2 : ℝ) ^ k / (m : ℝ)) / (2 : ℝ) ^ k) * ∑ y : ZMod m, (f y) ^ 2 ≤
        ∑ x : ZMod m, ((modCompMarkov m)^[k] f x) ^ 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  set S : Finset (ZMod m) := modExpSphere m k 0
  have hS_le : S.card ≤ 2 ^ k := modExpSphere_card_le m k 0
  have hS_pos : 0 < S.card := by
    have hne : S.Nonempty := by
      refine ⟨modWordIter m (fun _ : Fin k => false) 0, ?_⟩
      exact (mem_modExpSphere_iff_word m k 0 _).mpr ⟨fun _ => false, rfl⟩
    exact Finset.card_pos.mpr hne
  have hS_posR : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_pos
  have hS_lt_m : (S.card : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_le_of_lt hS_le hkm)
  set p : ℝ := (S.card : ℝ) / (m : ℝ)
  have hp_lt : p < 1 := (div_lt_one hm_pos).mpr hS_lt_m
  set f : ZMod m → ℝ := fun y => (if y ∈ S then (1 : ℝ) else 0) - p
  have hmean : ∑ y : ZMod m, f y = 0 := by
    simp only [f, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul]
    have hfilt : (Finset.univ.filter (fun y : ZMod m => y ∈ S)).card = S.card := by
      congr 1; ext y; simp
    rw [hfilt]
    dsimp only [p]
    field_simp
    ring
  have hnorm : ∑ y : ZMod m, (f y) ^ 2 = (S.card : ℝ) * (1 - p) := by
    have hexp : ∀ y : ZMod m,
        (f y) ^ 2 = (if y ∈ S then (1 : ℝ) else 0) - 2 * p * (if y ∈ S then (1 : ℝ) else 0) +
          p ^ 2 := by
      intro y; dsimp only [f]; split_ifs <;> ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_boole, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have hfilt : (Finset.univ.filter (fun y : ZMod m => y ∈ S)).card = S.card := by
      congr 1; ext y; simp
    rw [hfilt]
    dsimp only [p]
    field_simp
    ring
  have hnorm_pos : 0 < ∑ y : ZMod m, (f y) ^ 2 := by
    rw [hnorm]
    exact mul_pos hS_posR (sub_pos.mpr hp_lt)
  have hval0 : (modCompMarkov m)^[k] f 0 = 1 - p := by
    rw [modCompMarkov_iter_wordSum]
    have hterm : ∀ w : Fin k → Bool, f (modWordIter m w 0) = 1 - p := by
      intro w
      have hmem : modWordIter m w 0 ∈ S :=
        (mem_modExpSphere_iff_word m k 0 _).mpr ⟨w, rfl⟩
      simp [f, hmem]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    have h2k_ne : ((2 : ℝ) ^ k) ≠ 0 := by positivity
    push_cast
    field_simp
  have hsingle : ((modCompMarkov m)^[k] f 0) ^ 2 ≤ ∑ x : ZMod m, ((modCompMarkov m)^[k] f x) ^ 2 :=
    Finset.single_le_sum (fun x _ => sq_nonneg _) (Finset.mem_univ 0)
  have hratio : (1 - (2 : ℝ) ^ k / (m : ℝ)) / (2 : ℝ) ^ k ≤ (1 - p) / (S.card : ℝ) := by
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hS_leR : (S.card : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hS_le
    have hp_le : p ≤ (2 : ℝ) ^ k / (m : ℝ) := div_le_div_of_nonneg_right hS_leR (le_of_lt hm_pos)
    have hnum : 1 - (2 : ℝ) ^ k / (m : ℝ) ≤ 1 - p := by linarith
    have hnum_nn : 0 ≤ 1 - (2 : ℝ) ^ k / (m : ℝ) := by
      have : (2 : ℝ) ^ k / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast le_of_lt hkm)
      linarith
    calc (1 - (2 : ℝ) ^ k / (m : ℝ)) / (2 : ℝ) ^ k
        ≤ (1 - p) / (2 : ℝ) ^ k := div_le_div_of_nonneg_right hnum (le_of_lt h2k_pos)
      _ ≤ (1 - p) / (S.card : ℝ) :=
            div_le_div_of_nonneg_left (by linarith) hS_posR hS_leR
  refine ⟨f, hmean, hnorm_pos, ?_⟩
  calc ((1 - (2 : ℝ) ^ k / (m : ℝ)) / (2 : ℝ) ^ k) * ∑ y : ZMod m, (f y) ^ 2
      ≤ ((1 - p) / (S.card : ℝ)) * ∑ y : ZMod m, (f y) ^ 2 :=
          mul_le_mul_of_nonneg_right hratio (le_of_lt hnorm_pos)
    _ = (1 - p) ^ 2 := by
          rw [hnorm]
          field_simp
    _ = ((modCompMarkov m)^[k] f 0) ^ 2 := by rw [hval0]
    _ ≤ ∑ x : ZMod m, ((modCompMarkov m)^[k] f x) ^ 2 := hsingle

end SymmetrizedOperatorsAndCollapse

/-! ## §3. Exact `m = 5` Golden-Ratio Spectrum (`ρ(P_5|_{1^⊥}) = φ/2`) & Quotient Spectral Inheritance -/

section Mod5SpectrumAndQuotientInheritance

/-- Exact spectral radius of `P_5|_{1^⊥}`: `φ / 2 = (1 + √5) / 4 ≈ 0.809017`. -/
noncomputable def modExpGoldenHalf : ℝ :=
  (1 + Real.sqrt 5) / 4

/-- Conjugate golden-ratio eigenvalue of `P_5|_{1^⊥}`: `(√5 - 1) / 4 ≈ 0.309017`. -/
noncomputable def modExpGoldenConjHalf : ℝ :=
  (Real.sqrt 5 - 1) / 4

/-- **Strict Non-Ramanujan Separation (`modExpGoldenHalf_gt_ramanujan`)**:
`(1 + √5) / 4 > 1 / √2` (strictly exceeding the `2`-regular Ramanujan threshold). -/
theorem modExpGoldenHalf_gt_ramanujan : 1 / Real.sqrt 2 < modExpGoldenHalf := by
  unfold modExpGoldenHalf
  have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h5pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h5gt1 : (1 : ℝ) < Real.sqrt 5 := by
    have : Real.sqrt 1 < Real.sqrt 5 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simpa using this
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hl_nn : 0 ≤ 1 / Real.sqrt 2 := by positivity
  have hr_nn : 0 ≤ (1 + Real.sqrt 5) / 4 := by positivity
  nlinarith [sq_nonneg (1 / Real.sqrt 2 - (1 + Real.sqrt 5) / 4),
    show (1 / Real.sqrt 2) ^ 2 < ((1 + Real.sqrt 5) / 4) ^ 2 by
      rw [div_pow, one_pow, hsq2]
      have : ((1 + Real.sqrt 5) / 4) ^ 2 = (6 + 2 * Real.sqrt 5) / 16 := by nlinarith
      rw [this]
      linarith]

/-- Explicit `5 × 5` complex transition matrix `P_5` indexed by `Fin 5`. -/
noncomputable def modExpMat5 : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 1 / 2
    | 0, 3 => 1 / 2
    | 1, 2 => 1 / 2
    | 1, 3 => 1 / 2
    | 2, 1 => 1
    | 3, 0 => 1 / 2
    | 3, 4 => 1 / 2
    | 4, 2 => 1 / 2
    | 4, 4 => 1 / 2
    | _, _ => 0

private theorem forall_zmod5 {P : ZMod 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : ∀ x : ZMod 5, P x := by
  intro x
  have hlt : x.val < 5 := ZMod.val_lt x
  have hcast : (x.val : ZMod 5) = x := ZMod.natCast_zmod_val x
  rw [← hcast]
  match hx : x.val with
  | 0 => simpa using h0
  | 1 => simpa using h1
  | 2 => simpa using h2
  | 3 => simpa using h3
  | 4 => simpa using h4
  | n + 5 => omega

private theorem sum_zmod5 {α : Type*} [AddCommMonoid α] (g : ZMod 5 → α) :
    ∑ x : ZMod 5, g x = g 0 + g 1 + g 2 + g 3 + g 4 := by
  let e : Fin 5 ≃ ZMod 5 :=
    { toFun := fun i => (i.val : ZMod 5)
      invFun := fun x => ⟨x.val, ZMod.val_lt x⟩
      left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      right_inv := fun x => ZMod.natCast_zmod_val x }
  rw [← Equiv.sum_comp e, Fin.sum_univ_five]
  rfl

private theorem modStep_mod5_table :
    modStep0 5 0 = 0 ∧ modStep1 5 0 = 3 ∧
    modStep0 5 1 = 3 ∧ modStep1 5 1 = 2 ∧
    modStep0 5 2 = 1 ∧ modStep1 5 2 = 1 ∧
    modStep0 5 3 = 4 ∧ modStep1 5 3 = 0 ∧
    modStep0 5 4 = 2 ∧ modStep1 5 4 = 4 := by
  have hinv : (2 : ZMod 5)⁻¹ = (3 : ZMod 5) := inv_two_zmod_eq (by decide) (by decide)
  unfold modStep0 modStep1
  rw [hinv]
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

private theorem modExpMarkovC_mod5_eval (f : ZMod 5 → ℂ) :
    modExpMarkovC 5 f 0 = (1 / 2 : ℂ) * f 0 + (1 / 2 : ℂ) * f 3 ∧
    modExpMarkovC 5 f 1 = (1 / 2 : ℂ) * f 3 + (1 / 2 : ℂ) * f 2 ∧
    modExpMarkovC 5 f 2 = f 1 ∧
    modExpMarkovC 5 f 3 = (1 / 2 : ℂ) * f 4 + (1 / 2 : ℂ) * f 0 ∧
    modExpMarkovC 5 f 4 = (1 / 2 : ℂ) * f 2 + (1 / 2 : ℂ) * f 4 := by
  have ht := modStep_mod5_table
  unfold modExpMarkovC
  rw [ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1,
      ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2]
  exact ⟨rfl, rfl, by ring, rfl, rfl⟩

/-- `modExpMat5` represents the exact linear action of `modExpMarkovC 5` on `ZMod 5 → ℂ`. -/
theorem modExpMat5_mulVec_eq (f : ZMod 5 → ℂ) (i : Fin 5) :
    Matrix.mulVec modExpMat5 (fun j : Fin 5 => f (j.val : ZMod 5)) i =
      modExpMarkovC 5 f (i.val : ZMod 5) := by
  have hev := modExpMarkovC_mod5_eval f
  have hv3 : (3 : Fin 5).val = 3 := rfl
  have hv4 : (4 : Fin 5).val = 4 := rfl
  fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, modExpMat5, Matrix.of_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two, hv3, hv4, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat] <;>
    change _ = modExpMarkovC 5 f _ <;>
    simp only [hev.1, hev.2.1, hev.2.2.1, hev.2.2.2.1, hev.2.2.2.2] <;>
    ring

/-- **Exact `5 × 5` Characteristic Polynomial of `P_5` (`modExpMat5_charpoly_det`)**:
`det(λ I - P_5) = λ (λ - 1) (λ - 1/2) (λ^2 + (1/2) λ - 1/4)`. -/
theorem modExpMat5_charpoly_det (lam : ℂ) :
    Matrix.det (lam • (1 : Matrix (Fin 5) (Fin 5) ℂ) - modExpMat5) =
      lam * (lam - 1) * (lam - 1 / 2) * (lam ^ 2 + (1 / 2 : ℂ) * lam - 1 / 4) := by
  let M : Matrix (Fin 5) (Fin 5) ℂ := lam • (1 : Matrix (Fin 5) (Fin 5) ℂ) - modExpMat5
  change M.det = _
  have hM : ∀ i j : Fin 5, M i j =
      (if i = j then lam else 0) - modExpMat5 i j := by
    intro i j
    simp [M, Matrix.one_apply]
  have h01 : M 0 1 = 0 := by rw [hM]; norm_num [modExpMat5]
  have h02 : M 0 2 = 0 := by rw [hM]; norm_num [modExpMat5]
  have h04 : M 0 4 = 0 := by rw [hM]; norm_num [modExpMat5]
  have h00 : M 0 0 = lam - 1 / 2 := by rw [hM]; norm_num [modExpMat5]
  have h03 : M 0 3 = -(1 / 2 : ℂ) := by rw [hM]; norm_num [modExpMat5]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  rw [h00, h01, h02, h03, h04]
  simp only [mul_zero, zero_mul, add_zero]
  have hdet0 : (M.submatrix Fin.succ (Fin.succAbove 0)).det =
      lam ^ 4 - (1 / 2 : ℂ) * lam ^ 3 - (1 / 2 : ℂ) * lam ^ 2 + (1 / 4 : ℂ) * lam - 1 / 8 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one]
    have c0 : M 1 (Fin.succAbove 0 0) = lam := by rw [hM]; norm_num [Fin.succAbove, modExpMat5]
    have c1 : M 1 (Fin.succAbove 0 1) = -(1 / 2 : ℂ) := by rw [hM]; norm_num [Fin.succAbove, modExpMat5]
    have c2 : M 1 (Fin.succAbove 0 2) = -(1 / 2 : ℂ) := by rw [hM]; norm_num [Fin.succAbove, modExpMat5]
    have c3 : M 1 (Fin.succAbove 0 3) = 0 := by rw [hM]; norm_num [Fin.succAbove, modExpMat5]
    rw [c0, c1, c2, c3]
    simp only [mul_zero, zero_mul, add_zero, Matrix.det_fin_three, Matrix.submatrix_apply, hM]
    norm_num [Fin.succAbove, modExpMat5]
    ring
  have hdet3 : (M.submatrix Fin.succ (Fin.succAbove 3)).det =
      -(1 / 2 : ℂ) * lam ^ 3 + (1 / 4 : ℂ) * lam ^ 2 + (1 / 4 : ℂ) * lam - 1 / 8 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one]
    have c0 : M 1 (Fin.succAbove 3 0) = 0 := by rw [hM]; norm_num [Fin.succAbove, modExpMat5]
    have c1 : M 1 (Fin.succAbove 3 1) = lam := by rw [hM]; norm_num [Fin.succAbove, modExpMat5]
    have c2 : M 1 (Fin.succAbove 3 2) = -(1 / 2 : ℂ) := by rw [hM]; norm_num [Fin.succAbove, modExpMat5]
    have c3 : M 1 (Fin.succAbove 3 3) = 0 := by rw [hM]; norm_num [Fin.succAbove, modExpMat5]
    rw [c0, c1, c2, c3]
    simp only [mul_zero, zero_mul, add_zero, zero_add, Matrix.det_fin_three,
      Matrix.submatrix_apply, hM]
    norm_num [Fin.succAbove, modExpMat5]
    ring
  rw [hdet0, hdet3]
  norm_num
  ring

/-- **Exact Operator Minimal / Cayley–Hamilton Polynomial of `P_5` (`modExpP5_minimal_poly`)**:
For EVERY `f : ZMod 5 → ℂ` and `x : ZMod 5`,
`(P_5^5 - P_5^4 - (1/2) P_5^3 + (5/8) P_5^2 - (1/8) P_5) f x = 0`. -/
theorem modExpP5_minimal_poly (f : ZMod 5 → ℂ) (x : ZMod 5) :
    modExpMarkovCIter 5 5 f x - modExpMarkovCIter 5 4 f x -
      (1 / 2 : ℂ) * modExpMarkovCIter 5 3 f x +
      (5 / 8 : ℂ) * modExpMarkovCIter 5 2 f x -
      (1 / 8 : ℂ) * modExpMarkovC 5 f x = 0 := by
  have hev : ∀ g : ZMod 5 → ℂ,
      modExpMarkovC 5 g 0 = (1 / 2 : ℂ) * g 0 + (1 / 2 : ℂ) * g 3 ∧
      modExpMarkovC 5 g 1 = (1 / 2 : ℂ) * g 3 + (1 / 2 : ℂ) * g 2 ∧
      modExpMarkovC 5 g 2 = g 1 ∧
      modExpMarkovC 5 g 3 = (1 / 2 : ℂ) * g 4 + (1 / 2 : ℂ) * g 0 ∧
      modExpMarkovC 5 g 4 = (1 / 2 : ℂ) * g 2 + (1 / 2 : ℂ) * g 4 :=
    modExpMarkovC_mod5_eval
  have hs : ∀ (k : ℕ) (y : ZMod 5),
      modExpMarkovCIter 5 (k + 1) f y = modExpMarkovC 5 (modExpMarkovCIter 5 k f) y :=
    fun k y => congrFun (modExpMarkovCIter_succ 5 k f) y
  have hs0 : ∀ y : ZMod 5, modExpMarkovCIter 5 0 f y = f y := fun _ => rfl
  have h10 : modExpMarkovC 5 f 0 = (1 / 2 : ℂ) * f 0 + (1 / 2 : ℂ) * f 3 := (hev f).1
  have h11 : modExpMarkovC 5 f 1 = (1 / 2 : ℂ) * f 3 + (1 / 2 : ℂ) * f 2 := (hev f).2.1
  have h12 : modExpMarkovC 5 f 2 = f 1 := (hev f).2.2.1
  have h13 : modExpMarkovC 5 f 3 = (1 / 2 : ℂ) * f 4 + (1 / 2 : ℂ) * f 0 := (hev f).2.2.2.1
  have h14 : modExpMarkovC 5 f 4 = (1 / 2 : ℂ) * f 2 + (1 / 2 : ℂ) * f 4 := (hev f).2.2.2.2
  have h1eq : ∀ y : ZMod 5, modExpMarkovCIter 5 1 f y = modExpMarkovC 5 f y := fun _ => rfl
  have h20 : modExpMarkovCIter 5 2 f 0 = (1 / 2 : ℂ) * modExpMarkovC 5 f 0 + (1 / 2 : ℂ) * modExpMarkovC 5 f 3 := by
    rw [hs 1 0, (hev _).1, h1eq, h1eq]
  have h21 : modExpMarkovCIter 5 2 f 1 = (1 / 2 : ℂ) * modExpMarkovC 5 f 3 + (1 / 2 : ℂ) * modExpMarkovC 5 f 2 := by
    rw [hs 1 1, (hev _).2.1, h1eq, h1eq]
  have h22 : modExpMarkovCIter 5 2 f 2 = modExpMarkovC 5 f 1 := by
    rw [hs 1 2, (hev _).2.2.1, h1eq]
  have h23 : modExpMarkovCIter 5 2 f 3 = (1 / 2 : ℂ) * modExpMarkovC 5 f 4 + (1 / 2 : ℂ) * modExpMarkovC 5 f 0 := by
    rw [hs 1 3, (hev _).2.2.2.1, h1eq, h1eq]
  have h24 : modExpMarkovCIter 5 2 f 4 = (1 / 2 : ℂ) * modExpMarkovC 5 f 2 + (1 / 2 : ℂ) * modExpMarkovC 5 f 4 := by
    rw [hs 1 4, (hev _).2.2.2.2, h1eq, h1eq]
  have h30 : modExpMarkovCIter 5 3 f 0 = (1 / 2 : ℂ) * modExpMarkovCIter 5 2 f 0 + (1 / 2 : ℂ) * modExpMarkovCIter 5 2 f 3 := by
    rw [hs 2 0, (hev _).1]
  have h31 : modExpMarkovCIter 5 3 f 1 = (1 / 2 : ℂ) * modExpMarkovCIter 5 2 f 3 + (1 / 2 : ℂ) * modExpMarkovCIter 5 2 f 2 := by
    rw [hs 2 1, (hev _).2.1]
  have h32 : modExpMarkovCIter 5 3 f 2 = modExpMarkovCIter 5 2 f 1 := by
    rw [hs 2 2, (hev _).2.2.1]
  have h33 : modExpMarkovCIter 5 3 f 3 = (1 / 2 : ℂ) * modExpMarkovCIter 5 2 f 4 + (1 / 2 : ℂ) * modExpMarkovCIter 5 2 f 0 := by
    rw [hs 2 3, (hev _).2.2.2.1]
  have h34 : modExpMarkovCIter 5 3 f 4 = (1 / 2 : ℂ) * modExpMarkovCIter 5 2 f 2 + (1 / 2 : ℂ) * modExpMarkovCIter 5 2 f 4 := by
    rw [hs 2 4, (hev _).2.2.2.2]
  have h40 : modExpMarkovCIter 5 4 f 0 = (1 / 2 : ℂ) * modExpMarkovCIter 5 3 f 0 + (1 / 2 : ℂ) * modExpMarkovCIter 5 3 f 3 := by
    rw [hs 3 0, (hev _).1]
  have h41 : modExpMarkovCIter 5 4 f 1 = (1 / 2 : ℂ) * modExpMarkovCIter 5 3 f 3 + (1 / 2 : ℂ) * modExpMarkovCIter 5 3 f 2 := by
    rw [hs 3 1, (hev _).2.1]
  have h42 : modExpMarkovCIter 5 4 f 2 = modExpMarkovCIter 5 3 f 1 := by
    rw [hs 3 2, (hev _).2.2.1]
  have h43 : modExpMarkovCIter 5 4 f 3 = (1 / 2 : ℂ) * modExpMarkovCIter 5 3 f 4 + (1 / 2 : ℂ) * modExpMarkovCIter 5 3 f 0 := by
    rw [hs 3 3, (hev _).2.2.2.1]
  have h44 : modExpMarkovCIter 5 4 f 4 = (1 / 2 : ℂ) * modExpMarkovCIter 5 3 f 2 + (1 / 2 : ℂ) * modExpMarkovCIter 5 3 f 4 := by
    rw [hs 3 4, (hev _).2.2.2.2]
  have h50 : modExpMarkovCIter 5 5 f 0 = (1 / 2 : ℂ) * modExpMarkovCIter 5 4 f 0 + (1 / 2 : ℂ) * modExpMarkovCIter 5 4 f 3 := by
    rw [hs 4 0, (hev _).1]
  have h51 : modExpMarkovCIter 5 5 f 1 = (1 / 2 : ℂ) * modExpMarkovCIter 5 4 f 3 + (1 / 2 : ℂ) * modExpMarkovCIter 5 4 f 2 := by
    rw [hs 4 1, (hev _).2.1]
  have h52 : modExpMarkovCIter 5 5 f 2 = modExpMarkovCIter 5 4 f 1 := by
    rw [hs 4 2, (hev _).2.2.1]
  have h53 : modExpMarkovCIter 5 5 f 3 = (1 / 2 : ℂ) * modExpMarkovCIter 5 4 f 4 + (1 / 2 : ℂ) * modExpMarkovCIter 5 4 f 0 := by
    rw [hs 4 3, (hev _).2.2.2.1]
  have h54 : modExpMarkovCIter 5 5 f 4 = (1 / 2 : ℂ) * modExpMarkovCIter 5 4 f 2 + (1 / 2 : ℂ) * modExpMarkovCIter 5 4 f 4 := by
    rw [hs 4 4, (hev _).2.2.2.2]
  have _ := hs0
  revert x
  refine forall_zmod5 ?_ ?_ ?_ ?_ ?_
  · rw [h50, h40, h43, h30, h33, h34, h20, h22, h23, h24, h10, h11, h12, h13, h14]; ring
  · rw [h51, h41, h42, h43, h30, h31, h32, h33, h34, h20, h21, h22, h23, h24, h10, h11, h12, h13, h14]; ring
  · rw [h52, h41, h42, h31, h32, h33, h20, h21, h22, h23, h24, h10, h11, h12, h13, h14]; ring
  · rw [h53, h40, h43, h44, h30, h32, h33, h34, h20, h21, h22, h23, h24, h10, h11, h12, h13, h14]; ring
  · rw [h54, h42, h44, h31, h32, h34, h21, h22, h23, h24, h10, h11, h12, h13, h14]; ring

/-- Every `P_5`-invariant function (`P_5 f = f`) is constant on `ZMod 5`. -/
theorem modExpP5_fixed_is_const {f : ZMod 5 → ℂ} (hfix : modExpMarkovC 5 f = f) :
    ∀ x y : ZMod 5, f x = f y := by
  have hev := modExpMarkovC_mod5_eval f
  have h0 : (1 / 2 : ℂ) * f 0 + (1 / 2 : ℂ) * f 3 = f 0 := by rw [← hev.1, hfix]
  have h2 : f 1 = f 2 := by rw [← hev.2.2.1, hfix]
  have h3 : (1 / 2 : ℂ) * f 4 + (1 / 2 : ℂ) * f 0 = f 3 := by rw [← hev.2.2.2.1, hfix]
  have h4 : (1 / 2 : ℂ) * f 2 + (1 / 2 : ℂ) * f 4 = f 4 := by rw [← hev.2.2.2.2, hfix]
  have hf3 : f 3 = f 0 := by linear_combination 2 * h0
  have hf4 : f 4 = f 0 := by linear_combination 2 * h3 + 2 * hf3
  have hf2 : f 2 = f 0 := by linear_combination 2 * h4 + hf4
  have hf1 : f 1 = f 0 := h2.trans hf2
  have hall : ∀ x : ZMod 5, f x = f 0 :=
    forall_zmod5 rfl hf1 hf2 hf3 hf4
  intro x y
  rw [hall x, hall y]

/-- Explicit real eigenvector of `P_5` for eigenvalue `1/2` (`(1, 0, 0, 0, -1)`). -/
def modExpEigVec5_half (x : ZMod 5) : ℝ :=
  match x.val with
  | 0 => 1
  | 4 => -1
  | _ => 0

/-- Explicit real eigenvector of `P_5` for eigenvalue `0` (`(1, 0, 1, -1, -1)`). -/
def modExpEigVec5_zero (x : ZMod 5) : ℝ :=
  match x.val with
  | 0 => 1
  | 2 => 1
  | 3 => -1
  | 4 => -1
  | _ => 0

/-- Parametric real eigenvector family `(1, 2 - 3t, 4t - 2, t - 1, -2t)` for the quadratic factor
`t^2 + t - 1 = 0` of `2 P_5` (giving eigenvalues `t / 2 ∈ {-(1+√5)/4, (√5-1)/4}`). -/
def modExpEigVec5_quad (t : ℝ) (x : ZMod 5) : ℝ :=
  match x.val with
  | 0 => 1
  | 1 => 2 - 3 * t
  | 2 => 4 * t - 2
  | 3 => t - 1
  | _ => -2 * t

/-- Explicit real golden-ratio eigenvector of `P_5` with eigenvalue `-(1 + √5) / 4 = -φ / 2`. -/
noncomputable def modExpEigVec5_negPhiHalf (x : ZMod 5) : ℝ :=
  modExpEigVec5_quad (-(1 + Real.sqrt 5) / 2) x

/-- Explicit real conjugate golden-ratio eigenvector of `P_5` with eigenvalue `(√5 - 1) / 4`. -/
noncomputable def modExpEigVec5_posConjHalf (x : ZMod 5) : ℝ :=
  modExpEigVec5_quad ((Real.sqrt 5 - 1) / 2) x

theorem modExpEigVec5_half_spec :
    (∑ x : ZMod 5, modExpEigVec5_half x = 0) ∧
    (0 < ∑ x : ZMod 5, (modExpEigVec5_half x) ^ 2) ∧
    (modCompMarkov 5 modExpEigVec5_half = fun x => (1 / 2 : ℝ) * modExpEigVec5_half x) := by
  have ht := modStep_mod5_table
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_zmod5]
    change (1 : ℝ) + 0 + 0 + 0 + (-1) = 0
    ring
  · rw [sum_zmod5]
    change (0 : ℝ) < (1 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 + (-1) ^ 2
    norm_num
  · funext x
    revert x
    refine forall_zmod5 ?_ ?_ ?_ ?_ ?_
    · unfold modCompMarkov; rw [ht.1, ht.2.1]; change (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 0 = (1 / 2 : ℝ) * 1; ring
    · unfold modCompMarkov; rw [ht.2.2.1, ht.2.2.2.1]; change (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 0 = (1 / 2 : ℝ) * 0; ring
    · unfold modCompMarkov; rw [ht.2.2.2.2.1, ht.2.2.2.2.2.1]; change (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 0 = (1 / 2 : ℝ) * 0; ring
    · unfold modCompMarkov; rw [ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1]; change (1 / 2 : ℝ) * (-1) + (1 / 2 : ℝ) * 1 = (1 / 2 : ℝ) * 0; ring
    · unfold modCompMarkov; rw [ht.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2]; change (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * (-1) = (1 / 2 : ℝ) * (-1); ring

theorem modExpEigVec5_zero_spec :
    (∑ x : ZMod 5, modExpEigVec5_zero x = 0) ∧
    (0 < ∑ x : ZMod 5, (modExpEigVec5_zero x) ^ 2) ∧
    (modCompMarkov 5 modExpEigVec5_zero = fun _ => 0) := by
  have ht := modStep_mod5_table
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_zmod5]
    change (1 : ℝ) + 0 + 1 + (-1) + (-1) = 0
    ring
  · rw [sum_zmod5]
    change (0 : ℝ) < (1 : ℝ) ^ 2 + 0 ^ 2 + 1 ^ 2 + (-1) ^ 2 + (-1) ^ 2
    norm_num
  · funext x
    revert x
    refine forall_zmod5 ?_ ?_ ?_ ?_ ?_
    · unfold modCompMarkov; rw [ht.1, ht.2.1]; change (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * (-1) = 0; ring
    · unfold modCompMarkov; rw [ht.2.2.1, ht.2.2.2.1]; change (1 / 2 : ℝ) * (-1) + (1 / 2 : ℝ) * 1 = 0; ring
    · unfold modCompMarkov; rw [ht.2.2.2.2.1, ht.2.2.2.2.2.1]; change (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 0 = 0; ring
    · unfold modCompMarkov; rw [ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1]; change (1 / 2 : ℝ) * (-1) + (1 / 2 : ℝ) * 1 = 0; ring
    · unfold modCompMarkov; rw [ht.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2]; change (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * (-1) = 0; ring

theorem modExpEigVec5_quad_spec {t : ℝ} (ht_root : t ^ 2 + t - 1 = 0) :
    (∑ x : ZMod 5, modExpEigVec5_quad t x = 0) ∧
    (0 < ∑ x : ZMod 5, (modExpEigVec5_quad t x) ^ 2) ∧
    (modCompMarkov 5 (modExpEigVec5_quad t) = fun x => (t / 2) * modExpEigVec5_quad t x) := by
  have ht := modStep_mod5_table
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_zmod5]
    change (1 : ℝ) + (2 - 3 * t) + (4 * t - 2) + (t - 1) + (-2 * t) = 0
    ring
  · have hsingle : (modExpEigVec5_quad t 0) ^ 2 ≤ ∑ x : ZMod 5, (modExpEigVec5_quad t x) ^ 2 :=
      Finset.single_le_sum (fun x _ => sq_nonneg _) (Finset.mem_univ 0)
    have h0 : modExpEigVec5_quad t 0 = 1 := rfl
    rw [h0] at hsingle
    linarith
  · funext x
    revert x
    refine forall_zmod5 ?_ ?_ ?_ ?_ ?_
    · unfold modCompMarkov; rw [ht.1, ht.2.1]
      change (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * (t - 1) = (t / 2) * 1
      ring
    · unfold modCompMarkov; rw [ht.2.2.1, ht.2.2.2.1]
      change (1 / 2 : ℝ) * (t - 1) + (1 / 2 : ℝ) * (4 * t - 2) = (t / 2) * (2 - 3 * t)
      linear_combination (3 / 2 : ℝ) * ht_root
    · unfold modCompMarkov; rw [ht.2.2.2.2.1, ht.2.2.2.2.2.1]
      change (1 / 2 : ℝ) * (2 - 3 * t) + (1 / 2 : ℝ) * (2 - 3 * t) = (t / 2) * (4 * t - 2)
      linear_combination (-2 : ℝ) * ht_root
    · unfold modCompMarkov; rw [ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1]
      change (1 / 2 : ℝ) * (-2 * t) + (1 / 2 : ℝ) * 1 = (t / 2) * (t - 1)
      linear_combination (-1 / 2 : ℝ) * ht_root
    · unfold modCompMarkov; rw [ht.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2]
      change (1 / 2 : ℝ) * (4 * t - 2) + (1 / 2 : ℝ) * (-2 * t) = (t / 2) * (-2 * t)
      linear_combination ht_root

/-- **Exact Golden-Ratio Eigenvalue `-φ / 2` of `P_5|_{1^⊥}` (`modExpEigVec5_negPhiHalf_spec`)**. -/
theorem modExpEigVec5_negPhiHalf_spec :
    (∑ x : ZMod 5, modExpEigVec5_negPhiHalf x = 0) ∧
    (0 < ∑ x : ZMod 5, (modExpEigVec5_negPhiHalf x) ^ 2) ∧
    (modCompMarkov 5 modExpEigVec5_negPhiHalf =
      fun x => (-modExpGoldenHalf) * modExpEigVec5_negPhiHalf x) := by
  have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hroot : (-(1 + Real.sqrt 5) / 2) ^ 2 + (-(1 + Real.sqrt 5) / 2) - 1 = 0 := by nlinarith
  have hspec := modExpEigVec5_quad_spec hroot
  have hdiv : (-(1 + Real.sqrt 5) / 2) / 2 = -modExpGoldenHalf := by
    unfold modExpGoldenHalf; ring
  have hfun : modExpEigVec5_negPhiHalf = modExpEigVec5_quad (-(1 + Real.sqrt 5) / 2) := rfl
  rw [hfun, ← hdiv]
  exact hspec

/-- **Exact Conjugate Eigenvalue `(√5 - 1) / 4` of `P_5|_{1^⊥}` (`modExpEigVec5_posConjHalf_spec`)**. -/
theorem modExpEigVec5_posConjHalf_spec :
    (∑ x : ZMod 5, modExpEigVec5_posConjHalf x = 0) ∧
    (0 < ∑ x : ZMod 5, (modExpEigVec5_posConjHalf x) ^ 2) ∧
    (modCompMarkov 5 modExpEigVec5_posConjHalf =
      fun x => modExpGoldenConjHalf * modExpEigVec5_posConjHalf x) := by
  have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hroot : ((Real.sqrt 5 - 1) / 2) ^ 2 + ((Real.sqrt 5 - 1) / 2) - 1 = 0 := by nlinarith
  have hspec := modExpEigVec5_quad_spec hroot
  have hdiv : ((Real.sqrt 5 - 1) / 2) / 2 = modExpGoldenConjHalf := by
    unfold modExpGoldenConjHalf; ring
  have hfun : modExpEigVec5_posConjHalf = modExpEigVec5_quad ((Real.sqrt 5 - 1) / 2) := rfl
  rw [hfun, ← hdiv]
  exact hspec

/-- **Complete Classification of All 5 Eigenvalues of `P_5` (`modExpP5_eigenvalue_mem`)**:
Every eigenvalue `lam ∈ ℂ` of `P_5` on `ZMod 5 → ℂ` belongs to
`{1, 1/2, 0, (√5 - 1)/4, -(1 + √5)/4}`. -/
theorem modExpP5_eigenvalue_mem {lam : ℂ} {f : ZMod 5 → ℂ}
    (hne : ∃ x : ZMod 5, f x ≠ 0) (heig : modExpMarkovC 5 f = fun x => lam * f x) :
    lam = 1 ∨ lam = 1 / 2 ∨ lam = 0 ∨
      lam = (modExpGoldenConjHalf : ℂ) ∨ lam = (-modExpGoldenHalf : ℂ) := by
  have hiter : ∀ k : ℕ, modExpMarkovCIter 5 k f = fun x => lam ^ k * f x := by
    intro k
    induction k with
    | zero => funext x; simp [modExpMarkovCIter]
    | succ k ih =>
      funext x
      rw [modExpMarkovCIter_succ, ih, modExpMarkovC_smul, heig]
      ring
  rcases hne with ⟨x₀, hx₀⟩
  have hmin := modExpP5_minimal_poly f x₀
  rw [hiter 5, hiter 4, hiter 3, hiter 2, heig] at hmin
  have hfac :
      (lam * (lam - 1) * (lam - 1 / 2) *
        ((lam - (modExpGoldenConjHalf : ℂ)) * (lam - (-modExpGoldenHalf : ℂ)))) * f x₀ = 0 := by
    have hsq5 : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by
      exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5))
    have hquad : (lam - (modExpGoldenConjHalf : ℂ)) * (lam - (-modExpGoldenHalf : ℂ)) =
        lam ^ 2 + (1 / 2 : ℂ) * lam - 1 / 4 := by
      unfold modExpGoldenConjHalf modExpGoldenHalf
      push_cast
      linear_combination -(1 / 16 : ℂ) * hsq5
    rw [hquad]
    linear_combination hmin
  have hzero : lam * (lam - 1) * (lam - 1 / 2) *
      ((lam - (modExpGoldenConjHalf : ℂ)) * (lam - (-modExpGoldenHalf : ℂ))) = 0 :=
    (mul_eq_zero.mp hfac).resolve_right hx₀
  rcases mul_eq_zero.mp hzero with h123 | h45
  · rcases mul_eq_zero.mp h123 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h0 | h1
      · exact Or.inr (Or.inr (Or.inl h0))
      · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (Or.inl (sub_eq_zero.mp h3))
  · rcases mul_eq_zero.mp h45 with h4 | h5
    · exact Or.inr (Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h4))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (sub_eq_zero.mp h5))))

/-- **Exact `1^⊥` Spectrum Classification & Exact Spectral Radius `ρ(P_5|_{1^⊥}) = (1 + √5)/4 = φ/2`**
(`modExpP5_orth_spectral_radius_eq`):
1. Every eigenvalue `lam ∈ ℂ` of `P_5` on `1^⊥` satisfies `‖lam‖ ≤ (1 + √5) / 4`,
2. `lam = -(1 + √5) / 4` IS achieved on `1^⊥` with `‖lam‖ = (1 + √5) / 4`,
3. `(1 + √5) / 4 > 1 / √2` (strictly exceeding the `2`-regular Ramanujan bound). -/
theorem modExpP5_orth_spectral_radius_eq :
    (∀ (lam : ℂ) (f : ZMod 5 → ℂ),
      (∑ x : ZMod 5, f x = 0) → (∃ x : ZMod 5, f x ≠ 0) →
      (modExpMarkovC 5 f = fun x => lam * f x) →
      ‖lam‖ ≤ modExpGoldenHalf) ∧
    (∃ f : ZMod 5 → ℂ,
      (∑ x : ZMod 5, f x = 0) ∧ (∃ x : ZMod 5, f x ≠ 0) ∧
      (modExpMarkovC 5 f = fun x => (-modExpGoldenHalf : ℂ) * f x) ∧
      ‖(-modExpGoldenHalf : ℂ)‖ = modExpGoldenHalf) ∧
    (1 / Real.sqrt 2 < modExpGoldenHalf) := by
  have h5gt1 : (1 : ℝ) < Real.sqrt 5 := by
    have : Real.sqrt 1 < Real.sqrt 5 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simpa using this
  have h5lt3 : Real.sqrt 5 < 3 := by
    have : Real.sqrt 5 < Real.sqrt 9 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hgh_pos : 0 < modExpGoldenHalf := by unfold modExpGoldenHalf; linarith
  refine ⟨?_, ?_, modExpGoldenHalf_gt_ramanujan⟩
  · intro lam f hmean hne heig
    have hmem := modExpP5_eigenvalue_mem hne heig
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hfix : modExpMarkovC 5 f = f := by
        funext x; rw [heig]; ring
      have hconst := modExpP5_fixed_is_const hfix
      have hsum : ∑ x : ZMod 5, f x = 5 * f 0 := by
        have hconst0 : ∀ x : ZMod 5, f x = f 0 := fun x => hconst x 0
        simp [hconst0]
      rw [hmean] at hsum
      have hf0 : f 0 = 0 := by
        have h5ne : (5 : ℂ) ≠ 0 := by norm_num
        exact (mul_eq_zero.mp hsum.symm).resolve_left h5ne
      rcases hne with ⟨x, hx⟩
      exact hx ((hconst x 0).trans hf0)
    · have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [hnorm]; unfold modExpGoldenHalf; linarith
    · simp; linarith
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by unfold modExpGoldenConjHalf; linarith)]
      unfold modExpGoldenConjHalf modExpGoldenHalf; linarith
    · have hcast : (-modExpGoldenHalf : ℂ) = (((-modExpGoldenHalf : ℝ) : ℂ)) := by push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hgh_pos]
  · refine ⟨fun x => (modExpEigVec5_negPhiHalf x : ℂ), ?_, ?_, ?_, ?_⟩
    · have h := modExpEigVec5_negPhiHalf_spec.1
      have hcast : ∑ x : ZMod 5, (modExpEigVec5_negPhiHalf x : ℂ) =
          ((∑ x : ZMod 5, modExpEigVec5_negPhiHalf x : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, h, Complex.ofReal_zero]
    · refine ⟨0, ?_⟩
      change ((1 : ℝ) : ℂ) ≠ 0
      norm_num
    · funext x
      rw [modExpMarkovC_ofReal, modExpEigVec5_negPhiHalf_spec.2.2]
      push_cast
      rfl
    · have hcast : (-modExpGoldenHalf : ℂ) = (((-modExpGoldenHalf : ℝ) : ℂ)) := by push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hgh_pos]

/-! ### 3.1 Universal Quotient Spectral Inheritance (`d ∣ m`) & Infinite `5 ∣ m` Non-Ramanujan Lower Bound -/

/-- Complex pullback map `π^* : (ZMod d → ℂ) → (ZMod m → ℂ)` along `ZMod.castHom hd (ZMod d)`
for any divisor `hd : d ∣ m`. -/
def modExpPullback {m d : ℕ} (hd : d ∣ m) (f : ZMod d → ℂ) (x : ZMod m) : ℂ :=
  f (ZMod.castHom hd (ZMod d) x)

/-- Real pullback map `π^* : (ZMod d → ℝ) → (ZMod m → ℝ)` along `ZMod.castHom hd (ZMod d)`. -/
def modExpPullbackR {m d : ℕ} (hd : d ∣ m) (f : ZMod d → ℝ) (x : ZMod m) : ℝ :=
  f (ZMod.castHom hd (ZMod d) x)

private theorem zmod_castHom_inv_two {m d : ℕ} (hd : d ∣ m) (hm6 : Nat.Coprime m 6) :
    ZMod.castHom hd (ZMod d) ((2 : ZMod m)⁻¹) = (2 : ZMod d)⁻¹ := by
  have hd6 : Nat.Coprime d 6 := Nat.Coprime.coprime_dvd_left hd hm6
  have h2m : (2 : ZMod m) * (2 : ZMod m)⁻¹ = 1 := two_mul_inv_zmod hm6
  have hmap := congrArg (ZMod.castHom hd (ZMod d)) h2m
  rw [map_mul, map_one, map_ofNat] at hmap
  calc ZMod.castHom hd (ZMod d) ((2 : ZMod m)⁻¹)
      = ((2 : ZMod d)⁻¹ * 2) * ZMod.castHom hd (ZMod d) ((2 : ZMod m)⁻¹) := by
          rw [inv_mul_two_zmod hd6, one_mul]
    _ = (2 : ZMod d)⁻¹ * (2 * ZMod.castHom hd (ZMod d) ((2 : ZMod m)⁻¹)) := by ring
    _ = (2 : ZMod d)⁻¹ := by rw [hmap, mul_one]

theorem zmod_castHom_modStep0 {m d : ℕ} (hd : d ∣ m) (hm6 : Nat.Coprime m 6) (x : ZMod m) :
    ZMod.castHom hd (ZMod d) (modStep0 m x) = modStep0 d (ZMod.castHom hd (ZMod d) x) := by
  unfold modStep0
  rw [map_mul, zmod_castHom_inv_two hd hm6]

theorem zmod_castHom_modStep1 {m d : ℕ} (hd : d ∣ m) (hm6 : Nat.Coprime m 6) (x : ZMod m) :
    ZMod.castHom hd (ZMod d) (modStep1 m x) = modStep1 d (ZMod.castHom hd (ZMod d) x) := by
  unfold modStep1
  rw [map_mul, map_add, map_mul, map_ofNat, map_one, zmod_castHom_inv_two hd hm6]

/-- **Exact Intertwining Identity (`modExpMarkovC_pullback`)**:
`P_m (π^* f) = π^* (P_d f)` for every `d ∣ m` with `Nat.Coprime m 6`. -/
theorem modExpMarkovC_pullback {m d : ℕ} (hd : d ∣ m) (hm6 : Nat.Coprime m 6)
    (f : ZMod d → ℂ) :
    modExpMarkovC m (modExpPullback hd f) = modExpPullback hd (modExpMarkovC d f) := by
  funext x
  unfold modExpMarkovC modExpPullback
  rw [zmod_castHom_modStep0 hd hm6, zmod_castHom_modStep1 hd hm6]

theorem modExpMarkovCIter_pullback {m d : ℕ} (hd : d ∣ m) (hm6 : Nat.Coprime m 6)
    (k : ℕ) (f : ZMod d → ℂ) :
    modExpMarkovCIter m k (modExpPullback hd f) = modExpPullback hd (modExpMarkovCIter d k f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [modExpMarkovCIter_succ, modExpMarkovCIter_succ, ih, modExpMarkovC_pullback hd hm6]

theorem modCompMarkov_pullback {m d : ℕ} (hd : d ∣ m) (hm6 : Nat.Coprime m 6)
    (f : ZMod d → ℝ) :
    modCompMarkov m (modExpPullbackR hd f) = modExpPullbackR hd (modCompMarkov d f) := by
  funext x
  unfold modCompMarkov modExpPullbackR
  rw [zmod_castHom_modStep0 hd hm6, zmod_castHom_modStep1 hd hm6]

theorem modCompMarkov_iter_pullback {m d : ℕ} (hd : d ∣ m) (hm6 : Nat.Coprime m 6)
    (k : ℕ) (f : ZMod d → ℝ) :
    (modCompMarkov m)^[k] (modExpPullbackR hd f) = modExpPullbackR hd ((modCompMarkov d)^[k] f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, modCompMarkov_pullback hd hm6]

/-- Exact fiber-counting sum identity for `ZMod.castHom hd (ZMod d)`:
`∑_{x : ZMod m} g(π x) = (m / d) • ∑_{y : ZMod d} g y`. -/
theorem sum_zmod_pullback {α : Type*} [AddCommMonoid α] {m d : ℕ} (hd : d ∣ m)
    [NeZero m] [NeZero d] (g : ZMod d → α) :
    ∑ x : ZMod m, g (ZMod.castHom hd (ZMod d) x) = (m / d) • ∑ y : ZMod d, g y := by
  have hd_pos : 0 < d := NeZero.pos d
  have hm_eq : d * (m / d) = m := Nat.mul_div_cancel' hd
  let e : ZMod d × Fin (m / d) ≃ ZMod m :=
    { toFun := fun p => ((p.1.val + d * p.2.val : ℕ) : ZMod m)
      invFun := fun x =>
        (((x.val % d : ℕ) : ZMod d),
         ⟨x.val / d, Nat.div_lt_of_lt_mul (by rw [hm_eq]; exact ZMod.val_lt x)⟩)
      left_inv := fun ⟨y, j⟩ => by
        have hlt : y.val + d * j.val < m := by
          have hy : y.val < d := ZMod.val_lt y
          have hj : j.val + 1 ≤ m / d := j.isLt
          have hmul : d * (j.val + 1) ≤ m := by
            calc d * (j.val + 1) ≤ d * (m / d) := Nat.mul_le_mul_left d hj
              _ = m := hm_eq
          linarith
        have hval : (((y.val + d * j.val : ℕ) : ZMod m)).val = y.val + d * j.val :=
          ZMod.val_natCast_of_lt hlt
        apply Prod.ext
        · dsimp only
          rw [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt y),
              ZMod.natCast_zmod_val]
        · apply Fin.ext
          dsimp only
          rw [hval, Nat.add_mul_div_left _ _ hd_pos, Nat.div_eq_of_lt (ZMod.val_lt y), zero_add]
      right_inv := fun x => by
        dsimp only
        have hmod : (((x.val % d : ℕ) : ZMod d)).val = x.val % d :=
          ZMod.val_natCast_of_lt (Nat.mod_lt x.val hd_pos)
        rw [hmod, Nat.mod_add_div, ZMod.natCast_zmod_val] }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hproj : ∀ (y : ZMod d) (j : Fin (m / d)),
      ZMod.castHom hd (ZMod d) (e (y, j)) = y := by
    intro y j
    change ZMod.castHom hd (ZMod d) ((y.val + d * j.val : ℕ) : ZMod m) = y
    rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_self,
        zero_mul, add_zero]
  simp only [hproj, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.smul_sum]

/-- Pullback preserves mean-zero functions (`1^⊥`), normalized `L^2` norm (exact isometry),
and non-vanishing. -/
theorem modExpPullback_isometry {m d : ℕ} (hd : d ∣ m) [NeZero m] [NeZero d]
    (f : ZMod d → ℂ) :
    (∑ x : ZMod m, modExpPullback hd f x = ((m / d : ℕ) : ℂ) * ∑ y : ZMod d, f y) ∧
    ((1 / (m : ℝ)) * ∑ x : ZMod m, ‖modExpPullback hd f x‖ ^ 2 =
      (1 / (d : ℝ)) * ∑ y : ZMod d, ‖f y‖ ^ 2) := by
  have hm_eq : d * (m / d) = m := Nat.mul_div_cancel' hd
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hq_pos : (0 : ℝ) < ((m / d : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.div_pos (Nat.le_of_dvd (NeZero.pos m) hd) (NeZero.pos d))
  have hmulR : (d : ℝ) * ((m / d : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hm_eq
  constructor
  · unfold modExpPullback
    rw [sum_zmod_pullback hd f, nsmul_eq_mul]
  · unfold modExpPullback
    rw [sum_zmod_pullback hd (fun y => ‖f y‖ ^ 2), nsmul_eq_mul]
    rw [← hmulR]
    field_simp

/-- **Universal Quotient Spectral Inheritance Theorem (`modExp_quotient_spectral_inheritance`)**:
For ANY `d ∣ m` (`d > 1`, `Nat.Coprime m 6`), EVERY eigenvalue `lam ∈ ℂ` of `P_d` on `1^⊥` is an
eigenvalue of `P_m` on `1^⊥`, witnessed explicitly by the isometric pullback `modExpPullback hd f`. -/
theorem modExp_quotient_spectral_inheritance {m d : ℕ} (hd : d ∣ m) (hd1 : 1 < d)
    (hm6 : Nat.Coprime m 6) [NeZero m] [NeZero d] {lam : ℂ} {f : ZMod d → ℂ}
    (hmean : ∑ y : ZMod d, f y = 0) (hne : ∃ y : ZMod d, f y ≠ 0)
    (heig : modExpMarkovC d f = fun y => lam * f y) :
    (∑ x : ZMod m, modExpPullback hd f x = 0) ∧
    (∃ x : ZMod m, modExpPullback hd f x ≠ 0) ∧
    (modExpMarkovC m (modExpPullback hd f) = fun x => lam * modExpPullback hd f x) := by
  have _ := hd1
  refine ⟨?_, ?_, ?_⟩
  · rw [(modExpPullback_isometry hd f).1, hmean, mul_zero]
  · rcases hne with ⟨y, hy⟩
    refine ⟨(y.val : ZMod m), ?_⟩
    unfold modExpPullback
    rw [map_natCast, ZMod.natCast_zmod_val]
    exact hy
  · rw [modExpMarkovC_pullback hd hm6, heig]
    rfl

/-- **Infinite `5 ∣ m` Non-Ramanujan Lower Bound (`modExp_five_dvd_non_ramanujan`)**:
For EVERY `m` with `Nat.Coprime m 6` and `5 ∣ m`, `P_m|_{1^⊥}` has the exact real eigenvalue
`-(1 + √5) / 4 = -φ / 2` (modulus `(1 + √5) / 4 > 1 / √2`), forcing
`‖P_m^k|_{1^⊥}‖_2 ≥ ((1 + √5) / 4)^k` for ALL `k : ℕ`! -/
theorem modExp_five_dvd_non_ramanujan {m : ℕ} (hm6 : Nat.Coprime m 6) (h5 : 5 ∣ m)
    [NeZero m] :
    ∃ f : ZMod m → ℝ,
      (∑ x : ZMod m, f x = 0) ∧
      (0 < ∑ x : ZMod m, (f x) ^ 2) ∧
      (modCompMarkov m f = fun x => (-modExpGoldenHalf) * f x) ∧
      (∀ k : ℕ, ∑ x : ZMod m, ((modCompMarkov m)^[k] f x) ^ 2 =
        modExpGoldenHalf ^ (2 * k) * ∑ x : ZMod m, (f x) ^ 2) ∧
      (1 / Real.sqrt 2 < modExpGoldenHalf) := by
  set f : ZMod m → ℝ := modExpPullbackR h5 modExpEigVec5_negPhiHalf
  have hspec := modExpEigVec5_negPhiHalf_spec
  have hm_pos : 0 < m / 5 := Nat.div_pos (Nat.le_of_dvd (NeZero.pos m) h5) (by decide)
  have hmean : ∑ x : ZMod m, f x = 0 := by
    unfold f modExpPullbackR
    rw [sum_zmod_pullback h5 modExpEigVec5_negPhiHalf, hspec.1, smul_zero]
  have hnorm_pos : 0 < ∑ x : ZMod m, (f x) ^ 2 := by
    unfold f modExpPullbackR
    rw [sum_zmod_pullback h5 (fun y => (modExpEigVec5_negPhiHalf y) ^ 2), nsmul_eq_mul]
    exact mul_pos (Nat.cast_pos.mpr hm_pos) hspec.2.1
  have heig : modCompMarkov m f = fun x => (-modExpGoldenHalf) * f x := by
    unfold f
    rw [modCompMarkov_pullback h5 hm6, hspec.2.2]
    rfl
  have hiter : ∀ k : ℕ, (modCompMarkov m)^[k] f = fun x => (-modExpGoldenHalf) ^ k * f x := by
    intro k
    induction k with
    | zero => funext x; simp
    | succ k ih =>
      funext x
      rw [Function.iterate_succ_apply', ih]
      unfold modCompMarkov
      have he := congrFun heig x
      unfold modCompMarkov at he
      calc (1 / 2 : ℝ) * ((-modExpGoldenHalf) ^ k * f (modStep0 m x)) +
            (1 / 2 : ℝ) * ((-modExpGoldenHalf) ^ k * f (modStep1 m x))
          = (-modExpGoldenHalf) ^ k *
              ((1 / 2 : ℝ) * f (modStep0 m x) + (1 / 2 : ℝ) * f (modStep1 m x)) := by ring
        _ = (-modExpGoldenHalf) ^ k * ((-modExpGoldenHalf) * f x) := by rw [he]
        _ = (-modExpGoldenHalf) ^ (k + 1) * f x := by rw [pow_succ]; ring
  refine ⟨f, hmean, hnorm_pos, heig, fun k => ?_, modExpGoldenHalf_gt_ramanujan⟩
  simp only [hiter k, mul_pow, ← Finset.mul_sum]
  congr 1
  calc ((-modExpGoldenHalf) ^ k) ^ 2
      = ((-modExpGoldenHalf) ^ 2) ^ k := by rw [← pow_mul, mul_comm, pow_mul]
    _ = (modExpGoldenHalf ^ 2) ^ k := by rw [neg_sq]
    _ = modExpGoldenHalf ^ (2 * k) := by rw [← pow_mul]

end Mod5SpectrumAndQuotientInheritance

/-! ## §4. Exact Dual Fourier Walk `(P_m^k e_ξ)(x)`, Universal 2-Step Parseval, Sharp `→ 1` Cutoff, & Certified Contraction -/

section DualFourierWalkAndCertifiedBounds

/-- Additive Fourier character `e_ξ(x) = exp(2 π i (ξ · x).val / m)` on `ZMod m`. -/
noncomputable def modExpChar (m : ℕ) (ξ x : ZMod m) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (((ξ * x).val : ℕ) : ℂ) / (m : ℂ))

private theorem exp_two_pi_I_nat_div_eq_zmod {m : ℕ} [NeZero m] (n : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (m : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (((n : ZMod m).val : ℕ) : ℂ) / (m : ℂ)) := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hval : (n : ZMod m).val = n % m := ZMod.val_natCast m n
  rw [hval]
  have hdiv : n = m * (n / m) + n % m := (Nat.div_add_mod n m).symm
  have hcast : (n : ℂ) = (m : ℂ) * ((n / m : ℕ) : ℂ) + ((n % m : ℕ) : ℂ) := by
    exact_mod_cast hdiv
  rw [hcast]
  have hexp :
      2 * Real.pi * Complex.I * ((m : ℂ) * ((n / m : ℕ) : ℂ) + ((n % m : ℕ) : ℂ)) / (m : ℂ) =
      ((n / m : ℕ) : ℂ) * (2 * Real.pi * Complex.I) +
        2 * Real.pi * Complex.I * ((n % m : ℕ) : ℂ) / (m : ℂ) := by
    field_simp
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]

theorem modExpChar_comm (m : ℕ) (ξ x : ZMod m) :
    modExpChar m ξ x = modExpChar m x ξ := by
  unfold modExpChar; rw [mul_comm ξ x]

theorem modExpChar_zero_left (m : ℕ) (x : ZMod m) :
    modExpChar m 0 x = 1 := by
  unfold modExpChar; simp

theorem modExpChar_zero_right (m : ℕ) (ξ : ZMod m) :
    modExpChar m ξ 0 = 1 := by
  unfold modExpChar; simp

theorem modExpChar_mul_left (m : ℕ) (a ξ x : ZMod m) :
    modExpChar m (a * ξ) x = modExpChar m ξ (a * x) := by
  unfold modExpChar
  have h : a * ξ * x = ξ * (a * x) := by ring
  rw [h]

theorem modExpChar_natCast_eq {m : ℕ} [NeZero m] (a b : ℕ) :
    modExpChar m (a : ZMod m) (b : ZMod m) =
      Complex.exp (2 * Real.pi * Complex.I * ((a * b : ℕ) : ℂ) / (m : ℂ)) := by
  unfold modExpChar
  rw [← Nat.cast_mul, ← exp_two_pi_I_nat_div_eq_zmod (a * b)]

theorem modExpChar_add_right {m : ℕ} [NeZero m] (ξ x y : ZMod m) :
    modExpChar m ξ (x + y) = modExpChar m ξ x * modExpChar m ξ y := by
  unfold modExpChar
  rw [← Complex.exp_add]
  have hsum :
      2 * Real.pi * Complex.I * (((ξ * x).val : ℕ) : ℂ) / (m : ℂ) +
        2 * Real.pi * Complex.I * (((ξ * y).val : ℕ) : ℂ) / (m : ℂ) =
      2 * Real.pi * Complex.I * ((((ξ * x).val + (ξ * y).val : ℕ) : ℂ)) / (m : ℂ) := by
    push_cast; ring
  rw [hsum]
  conv_rhs => rw [exp_two_pi_I_nat_div_eq_zmod]
  have hcast : (((ξ * x).val + (ξ * y).val : ℕ) : ZMod m) = ξ * (x + y) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  rw [hcast]

theorem modExpChar_add_left {m : ℕ} [NeZero m] (ξ η x : ZMod m) :
    modExpChar m (ξ + η) x = modExpChar m ξ x * modExpChar m η x := by
  rw [modExpChar_comm, modExpChar_add_right, modExpChar_comm, modExpChar_comm m x η]

theorem modExpChar_norm (m : ℕ) (ξ x : ZMod m) :
    ‖modExpChar m ξ x‖ = 1 := by
  unfold modExpChar
  have hrew : 2 * Real.pi * Complex.I * (((ξ * x).val : ℕ) : ℂ) / (m : ℂ) =
      ((2 * Real.pi * ((ξ * x).val : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hrew]
  exact Complex.norm_exp_ofReal_mul_I _

theorem modExpChar_conj {m : ℕ} [NeZero m] (ξ x : ZMod m) :
    star (modExpChar m ξ x) = modExpChar m (-ξ) x := by
  have hprod : modExpChar m ξ x * modExpChar m (-ξ) x = 1 := by
    rw [← modExpChar_add_left, add_neg_cancel, modExpChar_zero_left]
  have hstar : star (modExpChar m ξ x) * modExpChar m ξ x = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, modExpChar_norm]
    norm_num
  calc star (modExpChar m ξ x)
      = star (modExpChar m ξ x) * (modExpChar m ξ x * modExpChar m (-ξ) x) := by rw [hprod, mul_one]
    _ = (star (modExpChar m ξ x) * modExpChar m ξ x) * modExpChar m (-ξ) x := by ring
    _ = modExpChar m (-ξ) x := by rw [hstar, one_mul]

/-- **Exact Character Orthogonality on `ZMod m` (`modExpChar_orthogonality`)**:
`∑_{x : ZMod m} e_ξ(x) · conj(e_η(x)) = if ξ = η then m else 0`. -/
theorem modExpChar_orthogonality {m : ℕ} [NeZero m] (ξ η : ZMod m) :
    ∑ x : ZMod m, modExpChar m ξ x * star (modExpChar m η x) =
      if ξ = η then (m : ℂ) else 0 := by
  have hsimp : ∀ x : ZMod m,
      modExpChar m ξ x * star (modExpChar m η x) = modExpChar m (ξ - η) x := by
    intro x
    rw [modExpChar_conj, ← modExpChar_add_left, sub_eq_add_neg]
  simp only [hsimp]
  by_cases h : ξ = η
  · subst h
    simp [modExpChar_zero_left]
  · simp only [h, ↓reduceIte]
    set δ : ZMod m := ξ - η
    have hδ_ne : δ ≠ 0 := sub_ne_zero.mpr h
    have hδ_pos : 0 < δ.val := Nat.pos_of_ne_zero (fun hv => hδ_ne (by
      rw [← ZMod.natCast_zmod_val δ, hv]; simp))
    have hδ_lt : δ.val < m := ZMod.val_lt δ
    have h1_ne : modExpChar m δ 1 ≠ 1 := by
      unfold modExpChar
      intro heq
      rw [mul_one, Complex.exp_eq_one_iff] at heq
      rcases heq with ⟨k, hk⟩
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hI_ne : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
      have hkeq : (δ.val : ℂ) = (k : ℂ) * (m : ℂ) := by
        have hmul := congrArg (fun z : ℂ => z * (m : ℂ)) hk
        have hfac : (2 * Real.pi * Complex.I) * (δ.val : ℂ) =
            (2 * Real.pi * Complex.I) * ((k : ℂ) * (m : ℂ)) := by
          have hl : 2 * Real.pi * Complex.I * (δ.val : ℂ) / (m : ℂ) * (m : ℂ) =
              2 * Real.pi * Complex.I * (δ.val : ℂ) := div_mul_cancel₀ _ hm_ne
          rw [hl] at hmul
          linear_combination hmul
        have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          exact mul_ne_zero (mul_ne_zero two_ne_zero hpi_ne) hI_ne
        exact mul_left_cancel₀ h2piI hfac
      have hkeqR : (δ.val : ℝ) = (k : ℝ) * (m : ℝ) := by exact_mod_cast hkeq
      have hkeqZ : (δ.val : ℤ) = k * (m : ℤ) := by exact_mod_cast hkeqR
      have hk_pos : 0 < k := by nlinarith
      have hk_ge1 : (1 : ℤ) ≤ k := by omega
      have hge : (m : ℤ) ≤ (δ.val : ℤ) := by nlinarith
      omega
    have hshift : modExpChar m δ 1 * (∑ x : ZMod m, modExpChar m δ x) =
        ∑ x : ZMod m, modExpChar m δ x := by
      rw [Finset.mul_sum]
      let e : ZMod m ≃ ZMod m := Equiv.addRight (1 : ZMod m)
      calc ∑ x : ZMod m, modExpChar m δ 1 * modExpChar m δ x
          = ∑ x : ZMod m, modExpChar m δ (x + 1) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [modExpChar_add_right, mul_comm]
        _ = ∑ y : ZMod m, modExpChar m δ y := Equiv.sum_comp e (fun y => modExpChar m δ y)
    have hsub : (modExpChar m δ 1 - 1) * (∑ x : ZMod m, modExpChar m δ x) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr h1_ne)

/-- **Finite Parseval Identity for Linear Combinations of Distinct Characters
(`modExpDft_parseval_finset`)**:
For any `s : Finset ι`, `freq : ι → ZMod m` injective on `s`, and `a : ι → ℂ`,
`∑_{x : ZMod m} ‖∑_{i ∈ s} a i · e_{freq i}(x)‖^2 = m · ∑_{i ∈ s} ‖a i‖^2`. -/
theorem modExpDft_parseval_finset {ι : Type*} [DecidableEq ι] {m : ℕ} [NeZero m]
    (s : Finset ι) (freq : ι → ZMod m) (hinj : Set.InjOn freq s) (a : ι → ℂ) :
    ∑ x : ZMod m, ‖∑ i ∈ s, a i * modExpChar m (freq i) x‖ ^ 2 =
      (m : ℝ) * ∑ i ∈ s, ‖a i‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hnorm_sq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * star z := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  push_cast
  simp only [hnorm_sq]
  have hexp : ∀ x : ZMod m,
      (∑ i ∈ s, a i * modExpChar m (freq i) x) *
        star (∑ j ∈ s, a j * modExpChar m (freq j) x) =
      ∑ i ∈ s, ∑ j ∈ s,
        (a i * star (a j)) * (modExpChar m (freq i) x * star (modExpChar m (freq j) x)) := by
    intro x
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul']
    ring
  simp only [hexp]
  rw [Finset.sum_comm]
  have hswap :
      ∑ i ∈ s, ∑ x : ZMod m, ∑ j ∈ s,
        (a i * star (a j)) * (modExpChar m (freq i) x * star (modExpChar m (freq j) x)) =
      ∑ i ∈ s, ∑ j ∈ s, (a i * star (a j)) *
        (∑ x : ZMod m, modExpChar m (freq i) x * star (modExpChar m (freq j) x)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]
  rw [hswap]
  have horth : ∀ i ∈ s,
      ∑ j ∈ s, (a i * star (a j)) *
        (∑ x : ZMod m, modExpChar m (freq i) x * star (modExpChar m (freq j) x)) =
      (m : ℂ) * (a i * star (a i)) := by
    intro i hi
    have hinner : ∀ j ∈ s,
        (a i * star (a j)) *
          (∑ x : ZMod m, modExpChar m (freq i) x * star (modExpChar m (freq j) x)) =
        if j = i then (m : ℂ) * (a i * star (a i)) else 0 := by
      intro j hj
      rw [modExpChar_orthogonality]
      by_cases hij : j = i
      · subst hij; simp; ring
      · have hne : freq i ≠ freq j := fun heq => hij (hinj hi hj heq).symm
        simp [hij, hne]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' s i]
    simp [hi]
  rw [Finset.sum_congr rfl horth, ← Finset.mul_sum]

/-! ### 4.1 Exact 1-Step & `k`-Step Dual Fourier Walk Formula -/

/-- **Exact 1-Step Dual Fourier Walk (`modExpMarkovC_char_oneStep`)**:
`(P_m e_ξ)(x) = (1 / 2) e_{2⁻¹ ξ}(x) + (1 / 2) e_{2⁻¹ ξ}(1) · e_{3 · 2⁻¹ ξ}(x)`. -/
theorem modExpMarkovC_char_oneStep {m : ℕ} [NeZero m] (ξ x : ZMod m) :
    modExpMarkovC m (modExpChar m ξ) x =
      (1 / 2 : ℂ) * modExpChar m ((2 : ZMod m)⁻¹ * ξ) x +
      (1 / 2 : ℂ) * modExpChar m ((2 : ZMod m)⁻¹ * ξ) 1 *
        modExpChar m (3 * ((2 : ZMod m)⁻¹ * ξ)) x := by
  unfold modExpMarkovC modStep0 modStep1
  have h0 : modExpChar m ξ ((2 : ZMod m)⁻¹ * x) = modExpChar m ((2 : ZMod m)⁻¹ * ξ) x :=
    (modExpChar_mul_left m (2 : ZMod m)⁻¹ ξ x).symm
  have h1 : modExpChar m ξ ((2 : ZMod m)⁻¹ * (3 * x + 1)) =
      modExpChar m ((2 : ZMod m)⁻¹ * ξ) 1 * modExpChar m (3 * ((2 : ZMod m)⁻¹ * ξ)) x := by
    rw [← modExpChar_mul_left m (2 : ZMod m)⁻¹ ξ (3 * x + 1),
        modExpChar_add_right, mul_comm, ← modExpChar_mul_left m 3 ((2 : ZMod m)⁻¹ * ξ) x]
  rw [h0, h1]
  ring

/-- **Exact Universal 1-Step Character Contraction (`modExpMarkovC_char_oneStep_l2`)**:
For EVERY `m` with `Nat.Coprime m 6` and EVERY `ξ ≠ 0`,
`(1 / m) ∑_x ‖(P_m e_ξ)(x)‖^2 = 1 / 2` (exact Ramanujan ratio `1 / √2` on EVERY Fourier mode,
despite `‖P_m|_{1^⊥}‖_2 = 1` on localized delta spikes!). -/
theorem modExpMarkovC_char_oneStep_l2 {m : ℕ} (hm6 : Nat.Coprime m 6) [NeZero m]
    {ξ : ZMod m} (hξ : ξ ≠ 0) :
    (1 / (m : ℝ)) * ∑ x : ZMod m, ‖modExpMarkovC m (modExpChar m ξ) x‖ ^ 2 = 1 / 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  set η : ZMod m := (2 : ZMod m)⁻¹ * ξ
  let freq : Fin 2 → ZMod m := fun i => if i = 0 then η else 3 * η
  let coeff : Fin 2 → ℂ := fun i => if i = 0 then (1 / 2 : ℂ) else (1 / 2 : ℂ) * modExpChar m η 1
  have hne : η ≠ 3 * η := by
    intro heq
    have hsub : (2 : ZMod m) * η = 0 := by
      have : (3 : ZMod m) * η - η = 0 := sub_eq_zero.mpr heq.symm
      have hring : (3 : ZMod m) * η - η = 2 * η := by ring
      rwa [hring] at this
    have hξ0 : ξ = 0 := by
      dsimp only [η] at hsub
      rwa [← mul_assoc, two_mul_inv_zmod hm6, one_mul] at hsub
    exact hξ hξ0
  have hinj : Set.InjOn freq (Finset.univ : Finset (Fin 2)) := by
    intro i _ j _ hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso; exact hne (by simpa [freq] using hij)
    · exfalso; exact hne (by simpa [freq] using hij.symm)
    · rfl
  have hsum : ∀ x : ZMod m,
      modExpMarkovC m (modExpChar m ξ) x = ∑ i : Fin 2, coeff i * modExpChar m (freq i) x := by
    intro x
    rw [Fin.sum_univ_two, modExpMarkovC_char_oneStep]
    simp [freq, coeff, η]
  simp only [hsum]
  rw [modExpDft_parseval_finset Finset.univ freq hinj coeff, Fin.sum_univ_two]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [coeff, ↓reduceIte, h10, norm_mul, modExpChar_norm, mul_one]
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hhalf]
  field_simp
  ring

/-- **Exact `k`-Step Dual Fourier Walk Formula (`modExpMarkovCIter_char`)**:
`(P_m^k e_ξ)(x) = 2^{-k} ∑_{w : Fin k → Bool} e_{2^{-k} ξ}(C(w)) · e_{3^{|w|} 2^{-k} ξ}(x)`. -/
theorem modExpMarkovCIter_char {m : ℕ} (hm6 : Nat.Coprime m 6) [NeZero m]
    (k : ℕ) (ξ x : ZMod m) :
    modExpMarkovCIter m k (modExpChar m ξ) x =
      ((2 : ℂ) ^ k)⁻¹ * ∑ w : Fin k → Bool,
        modExpChar m (((2 : ZMod m) ^ k)⁻¹ * ξ) (bsNum w : ZMod m) *
        modExpChar m ((3 : ZMod m) ^ (bsWordWeight w) * (((2 : ZMod m) ^ k)⁻¹ * ξ)) x := by
  rw [modExpMarkovCIter_wordSum]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [modWordIter_affine hm6,
      ← modExpChar_mul_left m ((2 : ZMod m) ^ k)⁻¹ ξ ((3 : ZMod m) ^ (bsWordWeight w) * x + (bsNum w : ZMod m)),
      modExpChar_add_right, mul_comm,
      ← modExpChar_mul_left m ((3 : ZMod m) ^ (bsWordWeight w)) (((2 : ZMod m) ^ k)⁻¹ * ξ) x]

/-- **Weight-Grouped Dual Fourier Walk Formula (`modExpMarkovCIter_char_grouped`)**:
Groups the `2^k` terms of `(P_m^k e_ξ)(x)` by odd-step weight `s = bsWordWeight w ∈ {0, ..., k}`
into exact fixed-weight Collatz additive exponential sums. -/
theorem modExpMarkovCIter_char_grouped {m : ℕ} (hm6 : Nat.Coprime m 6) [NeZero m]
    (k : ℕ) (ξ x : ZMod m) :
    modExpMarkovCIter m k (modExpChar m ξ) x =
      ((2 : ℂ) ^ k)⁻¹ * ∑ s ∈ Finset.range (k + 1),
        (∑ w ∈ (Finset.univ : Finset (Fin k → Bool)).filter (fun w => bsWordWeight w = s),
          modExpChar m (((2 : ZMod m) ^ k)⁻¹ * ξ) (bsNum w : ZMod m)) *
        modExpChar m ((3 : ZMod m) ^ s * (((2 : ZMod m) ^ k)⁻¹ * ξ)) x := by
  rw [modExpMarkovCIter_char hm6]
  congr 1
  have hmaps : ∀ w ∈ (Finset.univ : Finset (Fin k → Bool)),
      bsWordWeight w ∈ Finset.range (k + 1) := by
    intro w _
    rw [Finset.mem_range]
    have hle : bsWordWeight w ≤ k := by
      unfold bsWordWeight
      calc (Finset.univ.filter (fun i : Fin k => w i = true)).card
          ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
        _ = k := by simp
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [(Finset.mem_filter.mp hw).2]

/-- **Parseval Norm Reduction to Fixed-Weight Collatz Exponential Sums
(`modExpMarkovCIter_char_parseval_distinct`)**:
Whenever the `k + 1` frequencies `3^s · 2^{-k} ξ` (`0 ≤ s ≤ k`) are pairwise distinct in `ZMod m`,
`(1/m) ∑_x ‖(P_m^k e_ξ)(x)‖^2 = 4^{-k} ∑_{s=0}^k ‖∑_{|w|=s} e_{2^{-k} ξ}(C(w))‖^2`. -/
theorem modExpMarkovCIter_char_parseval_distinct {m : ℕ} (hm6 : Nat.Coprime m 6) [NeZero m]
    (k : ℕ) (ξ : ZMod m)
    (hdist : Set.InjOn (fun s : ℕ => (3 : ZMod m) ^ s * (((2 : ZMod m) ^ k)⁻¹ * ξ))
      (Finset.range (k + 1))) :
    (1 / (m : ℝ)) * ∑ x : ZMod m, ‖modExpMarkovCIter m k (modExpChar m ξ) x‖ ^ 2 =
      ((4 : ℝ) ^ k)⁻¹ * ∑ s ∈ Finset.range (k + 1),
        ‖∑ w ∈ (Finset.univ : Finset (Fin k → Bool)).filter (fun w => bsWordWeight w = s),
          modExpChar m (((2 : ZMod m) ^ k)⁻¹ * ξ) (bsNum w : ZMod m)‖ ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  let c : ℕ → ℂ := fun s =>
    ((2 : ℂ) ^ k)⁻¹ *
      ∑ w ∈ (Finset.univ : Finset (Fin k → Bool)).filter (fun w => bsWordWeight w = s),
        modExpChar m (((2 : ZMod m) ^ k)⁻¹ * ξ) (bsNum w : ZMod m)
  have hrew : ∀ x : ZMod m,
      modExpMarkovCIter m k (modExpChar m ξ) x =
        ∑ s ∈ Finset.range (k + 1),
          c s * modExpChar m ((3 : ZMod m) ^ s * (((2 : ZMod m) ^ k)⁻¹ * ξ)) x := by
    intro x
    rw [modExpMarkovCIter_char_grouped hm6, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only [c]; ring
  simp only [hrew]
  rw [modExpDft_parseval_finset (Finset.range (k + 1)) _ hdist c]
  have hnorm_c : ∀ s : ℕ,
      ‖c s‖ ^ 2 = ((4 : ℝ) ^ k)⁻¹ *
        ‖∑ w ∈ (Finset.univ : Finset (Fin k → Bool)).filter (fun w => bsWordWeight w = s),
          modExpChar m (((2 : ZMod m) ^ k)⁻¹ * ξ) (bsNum w : ZMod m)‖ ^ 2 := by
    intro s
    dsimp only [c]
    rw [norm_mul, mul_pow, norm_inv, norm_pow]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2, inv_pow, ← pow_mul, mul_comm k 2, pow_mul]
    norm_num
  simp only [hnorm_c, ← Finset.mul_sum]
  field_simp

/-! ### 4.2 Exact Universal 2-Step Fourier Parseval Law (`∀ m ≥ 5, gcd(m, 6) = 1, ∀ ξ ≠ 0`) -/

private theorem norm_one_add_exp_two_mul_I_sq (θ : ℝ) :
    ‖(1 : ℂ) + Complex.exp ((2 * θ : ℝ) * Complex.I)‖ ^ 2 = 4 * (Real.cos θ) ^ 2 := by
  rw [Complex.exp_mul_I]
  have hsq : ‖(1 : ℂ) + (Complex.cos (2 * θ : ℝ) + Complex.sin (2 * θ : ℝ) * Complex.I)‖ ^ 2 =
      Complex.normSq ((1 + Real.cos (2 * θ) : ℝ) + (Real.sin (2 * θ) : ℝ) * Complex.I) := by
    rw [← Complex.normSq_eq_norm_sq]
    congr 1
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  rw [hsq, Complex.normSq_add_mul_I, Real.cos_two_mul]
  have hpyth := Real.sin_sq_add_cos_sq (2 * θ)
  rw [Real.cos_two_mul] at hpyth
  nlinarith

/-- **Exact Universal 2-Step Fourier Parseval Law (`modExpMarkovCIter_twoStep_char_l2`)**:
For **EVERY** `m` with `Nat.Coprime m 6` and **EVERY** nonzero frequency `ξ : ZMod m` (`ξ ≠ 0`),
`(1 / m) ∑_x ‖(P_m^2 e_ξ)(x)‖^2 = 1 / 8 + (1 / 4) * cos^2(π (4⁻¹ ξ).val / m) ≤ 3 / 8`! -/
theorem modExpMarkovCIter_twoStep_char_l2 {m : ℕ} (hm6 : Nat.Coprime m 6) [NeZero m]
    {ξ : ZMod m} (hξ : ξ ≠ 0) :
    (1 / (m : ℝ)) * ∑ x : ZMod m, ‖modExpMarkovCIter m 2 (modExpChar m ξ) x‖ ^ 2 =
      1 / 8 + (1 / 4 : ℝ) * (Real.cos (Real.pi * (((4 : ZMod m)⁻¹ * ξ).val : ℝ) / (m : ℝ))) ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have h2 := two_mul_inv_zmod hm6
  have h3 := three_mul_inv_zmod hm6
  have h4eq := (four_mul_inv_zmod hm6).2.1
  have h4inv := (four_mul_inv_zmod hm6).2.2
  set η : ZMod m := (4 : ZMod m)⁻¹ * ξ
  have hη_ne : η ≠ 0 := by
    intro h0
    have hmul := congrArg (fun z => (4 : ZMod m) * z) h0
    dsimp only [η] at hmul
    rw [← mul_assoc, h4inv, one_mul, mul_zero] at hmul
    exact hξ hmul
  have hstep2 : ∀ x : ZMod m,
      modExpMarkovCIter m 2 (modExpChar m ξ) x =
        (1 / 4 : ℂ) * modExpChar m η x +
        ((1 / 4 : ℂ) * (modExpChar m η 1 + modExpChar m η 2)) * modExpChar m (3 * η) x +
        ((1 / 4 : ℂ) * modExpChar m η 5) * modExpChar m (9 * η) x := by
    intro x
    change modExpMarkovC m (modExpMarkovC m (modExpChar m ξ)) x = _
    have h1 : modExpMarkovC m (modExpChar m ξ) =
        fun y => (1 / 2 : ℂ) * modExpChar m ((2 : ZMod m)⁻¹ * ξ) y +
          (1 / 2 : ℂ) * modExpChar m ((2 : ZMod m)⁻¹ * ξ) 1 *
            modExpChar m (3 * ((2 : ZMod m)⁻¹ * ξ)) y :=
      funext (modExpMarkovC_char_oneStep ξ)
    rw [h1, modExpMarkovC_add, modExpMarkovC_smul, modExpMarkovC_smul,
        modExpMarkovC_char_oneStep, modExpMarkovC_char_oneStep]
    have ha : (2 : ZMod m)⁻¹ * ((2 : ZMod m)⁻¹ * ξ) = η := by
      dsimp only [η]; rw [h4eq]; ring
    have hb : (2 : ZMod m)⁻¹ * (3 * ((2 : ZMod m)⁻¹ * ξ)) = 3 * η := by
      dsimp only [η]; rw [h4eq]; ring
    have hc : 3 * (3 * η) = 9 * η := by ring
    have hph1 : modExpChar m ((2 : ZMod m)⁻¹ * ξ) 1 = modExpChar m η 2 := by
      have h2η : (2 : ZMod m) * η = (2 : ZMod m)⁻¹ * ξ := by
        dsimp only [η]; rw [h4eq]
        calc (2 : ZMod m) * ((2 : ZMod m)⁻¹ * (2 : ZMod m)⁻¹ * ξ)
            = ((2 : ZMod m) * (2 : ZMod m)⁻¹) * ((2 : ZMod m)⁻¹ * ξ) := by ring
          _ = (2 : ZMod m)⁻¹ * ξ := by rw [h2, one_mul]
      rw [← h2η, modExpChar_mul_left, mul_one]
    have hph2 : modExpChar m η 2 * modExpChar m (3 * η) 1 = modExpChar m η 5 := by
      rw [modExpChar_mul_left m 3 η 1, mul_one, ← modExpChar_add_right]
      congr 1; norm_num
    rw [ha, hb, hc, hph1]
    calc (1 / 2 : ℂ) * ((1 / 2 : ℂ) * modExpChar m η x +
            (1 / 2 : ℂ) * modExpChar m η 1 * modExpChar m (3 * η) x) +
          (1 / 2 : ℂ) * modExpChar m η 2 * ((1 / 2 : ℂ) * modExpChar m (3 * η) x +
            (1 / 2 : ℂ) * modExpChar m (3 * η) 1 * modExpChar m (9 * η) x)
        = (1 / 4 : ℂ) * modExpChar m η x +
          ((1 / 4 : ℂ) * (modExpChar m η 1 + modExpChar m η 2)) * modExpChar m (3 * η) x +
          ((1 / 4 : ℂ) * (modExpChar m η 2 * modExpChar m (3 * η) 1)) * modExpChar m (9 * η) x := by
            ring
      _ = (1 / 4 : ℂ) * modExpChar m η x +
          ((1 / 4 : ℂ) * (modExpChar m η 1 + modExpChar m η 2)) * modExpChar m (3 * η) x +
          ((1 / 4 : ℂ) * modExpChar m η 5) * modExpChar m (9 * η) x := by rw [hph2]
  -- Pairwise distinctness of `η, 3 * η, 9 * η` in `ZMod m`
  have h13 : η ≠ 3 * η := by
    intro heq
    have hsub : (2 : ZMod m) * η = 0 := by
      have : (3 : ZMod m) * η - η = 0 := sub_eq_zero.mpr heq.symm
      have hring : (3 : ZMod m) * η - η = 2 * η := by ring
      rwa [hring] at this
    have := congrArg (fun z => (2 : ZMod m)⁻¹ * z) hsub
    rw [← mul_assoc, inv_mul_two_zmod hm6, one_mul, mul_zero] at this
    exact hη_ne this
  have h39 : 3 * η ≠ 9 * η := by
    intro heq
    have hsub : (2 : ZMod m) * (3 * η) = 0 := by
      have : (9 : ZMod m) * η - 3 * η = 0 := sub_eq_zero.mpr heq.symm
      have hring : (9 : ZMod m) * η - 3 * η = 2 * (3 * η) := by ring
      rwa [hring] at this
    have h3η : (3 : ZMod m) * η = 0 := by
      have := congrArg (fun z => (2 : ZMod m)⁻¹ * z) hsub
      rwa [← mul_assoc, inv_mul_two_zmod hm6, one_mul, mul_zero] at this
    have := congrArg (fun z => (3 : ZMod m)⁻¹ * z) h3η
    rw [← mul_assoc, inv_mul_three_zmod hm6, one_mul, mul_zero] at this
    exact hη_ne this
  have h19 : η ≠ 9 * η := by
    intro heq
    have hsub : (2 : ZMod m) * ((4 : ZMod m) * η) = 0 := by
      have : (9 : ZMod m) * η - η = 0 := sub_eq_zero.mpr heq.symm
      have hring : (9 : ZMod m) * η - η = 2 * (4 * η) := by ring
      rwa [hring] at this
    have h4η : (4 : ZMod m) * η = 0 := by
      have := congrArg (fun z => (2 : ZMod m)⁻¹ * z) hsub
      rwa [← mul_assoc, inv_mul_two_zmod hm6, one_mul, mul_zero] at this
    have := congrArg (fun z => (4 : ZMod m)⁻¹ * z) h4η
    rw [← mul_assoc, mul_comm (4 : ZMod m)⁻¹, h4inv, one_mul, mul_zero] at this
    exact hη_ne this
  let freq : Fin 3 → ZMod m := fun i => match i.val with | 0 => η | 1 => 3 * η | _ => 9 * η
  let coeff : Fin 3 → ℂ := fun i =>
    match i.val with
    | 0 => (1 / 4 : ℂ)
    | 1 => (1 / 4 : ℂ) * (modExpChar m η 1 + modExpChar m η 2)
    | _ => (1 / 4 : ℂ) * modExpChar m η 5
  have hinj : Set.InjOn freq (Finset.univ : Finset (Fin 3)) := by
    intro i _ j _ hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (by simpa [freq] using hij) h13
    · exact absurd (by simpa [freq] using hij) h19
    · exact absurd (by simpa [freq] using hij.symm) h13
    · rfl
    · exact absurd (by simpa [freq] using hij) h39
    · exact absurd (by simpa [freq] using hij.symm) h19
    · exact absurd (by simpa [freq] using hij.symm) h39
    · rfl
  have hsum : ∀ x : ZMod m,
      modExpMarkovCIter m 2 (modExpChar m ξ) x =
        ∑ i : Fin 3, coeff i * modExpChar m (freq i) x := by
    intro x
    rw [Fin.sum_univ_three, hstep2 x]
    rfl
  simp only [hsum]
  rw [modExpDft_parseval_finset Finset.univ freq hinj coeff, Fin.sum_univ_three]
  have hq : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  have hc0 : ‖coeff 0‖ ^ 2 = 1 / 16 := by
    change ‖(1 / 4 : ℂ)‖ ^ 2 = 1 / 16; rw [hq]; norm_num
  have hc2 : ‖coeff 2‖ ^ 2 = 1 / 16 := by
    change ‖(1 / 4 : ℂ) * modExpChar m η 5‖ ^ 2 = 1 / 16
    rw [norm_mul, modExpChar_norm, mul_one, hq]; norm_num
  have hc1 : ‖coeff 1‖ ^ 2 =
      (1 / 4 : ℝ) * (Real.cos (Real.pi * (η.val : ℝ) / (m : ℝ))) ^ 2 := by
    change ‖(1 / 4 : ℂ) * (modExpChar m η 1 + modExpChar m η 2)‖ ^ 2 = _
    have h2eq : modExpChar m η 2 = modExpChar m η 1 * modExpChar m η 1 := by
      have h11 : (2 : ZMod m) = 1 + 1 := by norm_num
      rw [h11, modExpChar_add_right]
    have hfac : modExpChar m η 1 + modExpChar m η 2 =
        modExpChar m η 1 * (1 + modExpChar m η 1) := by
      rw [h2eq]; ring
    rw [hfac, norm_mul, norm_mul, modExpChar_norm, one_mul, mul_pow, hq]
    have hexp_eq : modExpChar m η 1 =
        Complex.exp ((2 * (Real.pi * (η.val : ℝ) / (m : ℝ)) : ℝ) * Complex.I) := by
      unfold modExpChar
      rw [mul_one]
      congr 1
      push_cast
      ring
    rw [hexp_eq, norm_one_add_exp_two_mul_I_sq]
    ring
  rw [hc0, hc1, hc2]
  field_simp
  ring

theorem modExpMarkovCIter_twoStep_char_l2_le {m : ℕ} (hm6 : Nat.Coprime m 6) [NeZero m]
    {ξ : ZMod m} (hξ : ξ ≠ 0) :
    (1 / (m : ℝ)) * ∑ x : ZMod m, ‖modExpMarkovCIter m 2 (modExpChar m ξ) x‖ ^ 2 ≤ 3 / 8 := by
  rw [modExpMarkovCIter_twoStep_char_l2 hm6 hξ]
  have hcos : (Real.cos (Real.pi * (((4 : ZMod m)⁻¹ * ξ).val : ℝ) / (m : ℝ))) ^ 2 ≤ 1 := by
    nlinarith [Real.cos_le_one (Real.pi * (((4 : ZMod m)⁻¹ * ξ).val : ℝ) / (m : ℝ)),
               Real.neg_one_le_cos (Real.pi * (((4 : ZMod m)⁻¹ * ξ).val : ℝ) / (m : ℝ))]
  linarith

/-! ### 4.3 Sharp `→ 1` Fixed-`k` Non-Normal `L^2` Cutoff Theorem (1D Fourier Følner Witness) -/

private theorem bsWordWeight_le {k : ℕ} (w : Fin k → Bool) : bsWordWeight w ≤ k := by
  unfold bsWordWeight
  calc (Finset.univ.filter (fun i : Fin k => w i = true)).card
      ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
    _ = k := by simp

private theorem bsNum_le_three_pow : ∀ {k : ℕ} (w : Fin k → Bool), bsNum w ≤ 3 ^ k
  | 0, w => by simp [bsNum]
  | k + 1, w => by
    have hsucc : bsNum w = (if w 0 then 3 ^ bsWordWeight (fun i => w i.succ) else 0) +
        2 * bsNum (fun i => w i.succ) := by
      unfold bsNum
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      congr 1
      · cases hw0 : w 0
        · simp
        · simp only [↓reduceIte, Fin.val_zero, pow_zero, mul_one]
          congr 1
          unfold bsWordWeight
          refine Finset.card_bij
            (fun j (hj : j ∈ Finset.univ.filter (fun j : Fin (k + 1) => 0 < j.val ∧ w j = true)) =>
              j.pred (fun h0 => by
                have := (Finset.mem_filter.mp hj).2.1
                subst h0; simp at this))
            ?_ ?_ ?_
          · intro j hj
            have hj' := (Finset.mem_filter.mp hj).2
            have hj0 : j ≠ 0 := fun h0 => by subst h0; simp at hj'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [Fin.succ_pred j hj0]
            exact hj'.2
          · intro j₁ hj₁ j₂ hj₂ heq
            have h1 : j₁ ≠ 0 := fun h0 => by have := (Finset.mem_filter.mp hj₁).2.1; subst h0; simp at this
            have h2 : j₂ ≠ 0 := fun h0 => by have := (Finset.mem_filter.mp hj₂).2.1; subst h0; simp at this
            have := congrArg Fin.succ heq
            rwa [Fin.succ_pred j₁ h1, Fin.succ_pred j₂ h2] at this
          · intro i hi
            have hi' := (Finset.mem_filter.mp hi).2
            refine ⟨i.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos _, hi'⟩, Fin.pred_succ i⟩
      · refine Finset.sum_congr rfl fun i _ => ?_
        cases hwi : w i.succ
        · simp [hwi]
        · simp only [hwi, ↓reduceIte, Fin.val_succ, pow_succ']
          have hcnt : (Finset.univ.filter (fun j : Fin (k + 1) => i.val + 1 < j.val ∧ w j = true)).card =
              (Finset.univ.filter (fun j : Fin k => i.val < j.val ∧ w j.succ = true)).card := by
            refine Finset.card_bij
              (fun j (hj : j ∈ Finset.univ.filter (fun j : Fin (k + 1) => i.val + 1 < j.val ∧ w j = true)) =>
                j.pred (fun h0 => by
                  have := (Finset.mem_filter.mp hj).2.1
                  subst h0; simp at this))
              ?_ ?_ ?_
            · intro j hj
              have hj' := (Finset.mem_filter.mp hj).2
              have hj0 : j ≠ 0 := fun h0 => by subst h0; simp at hj'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨by rw [Fin.val_pred]; omega, ?_⟩
              rw [Fin.succ_pred j hj0]
              exact hj'.2
            · intro j₁ hj₁ j₂ hj₂ heq
              have h1 : j₁ ≠ 0 := fun h0 => by have := (Finset.mem_filter.mp hj₁).2.1; subst h0; simp at this
              have h2 : j₂ ≠ 0 := fun h0 => by have := (Finset.mem_filter.mp hj₂).2.1; subst h0; simp at this
              have := congrArg Fin.succ heq
              rwa [Fin.succ_pred j₁ h1, Fin.succ_pred j₂ h2] at this
            · intro j hj
              have hj' := (Finset.mem_filter.mp hj).2
              refine ⟨j.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hj'.1], hj'.2⟩, Fin.pred_succ j⟩
          rw [hcnt]; ring
    rw [hsucc]
    have ih := bsNum_le_three_pow (fun i : Fin k => w i.succ)
    have hwt : 3 ^ bsWordWeight (fun i : Fin k => w i.succ) ≤ 3 ^ k :=
      Nat.pow_le_pow_right (by decide) (bsWordWeight_le _)
    have hfirst : (if w 0 then 3 ^ bsWordWeight (fun i => w i.succ) else 0) ≤ 3 ^ k := by
      split_ifs
      · exact hwt
      · exact Nat.zero_le _
    calc (if w 0 then 3 ^ bsWordWeight (fun i => w i.succ) else 0) +
            2 * bsNum (fun i => w i.succ)
        ≤ 3 ^ k + 2 * 3 ^ k := Nat.add_le_add hfirst (Nat.mul_le_mul_left 2 ih)
      _ = 3 ^ (k + 1) := by ring

/-- **Sharp `→ 1` Fixed-`k` Non-Normal `L^2` Cutoff Theorem (Complex Form,
`modExpMarkovC_fixed_k_l2_cutoff_to_one`)**:
For EVERY fixed step `k ≥ 1` and EVERY `ε > 0`, for all sufficiently large `m` (`Nat.Coprime m 6`),
the explicit 1D Fourier Følner witness `f_{k, N}(x) = ∑_{b < N} e_{2^k · 3^b}(x) ∈ 1^⊥` satisfies
`(1 - ε) * ‖f‖_2^2 ≤ ‖P_m^k f‖_2^2` (proving `lim_{m → ∞} ‖P_m^k|_{1^⊥}‖_2 = 1` for EVERY fixed `k`!). -/
theorem modExpMarkovC_fixed_k_l2_cutoff_to_one (k : ℕ) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ hm6 : Nat.Coprime m 6,
      letI : NeZero m := neZero_of_coprime_six hm6
      ∃ f : ZMod m → ℂ,
        (∑ x : ZMod m, f x = 0) ∧
        (0 < ∑ x : ZMod m, ‖f x‖ ^ 2) ∧
        ((1 - ε) * ∑ x : ZMod m, ‖f x‖ ^ 2 ≤
          ∑ x : ZMod m, ‖modExpMarkovCIter m k f x‖ ^ 2) := by
  by_cases hε1 : 1 ≤ ε
  · refine ⟨5, fun m hm hm6 => ?_⟩
    have : NeZero m := neZero_of_coprime_six hm6
    refine ⟨modExpChar m 1, ?_, ?_, ?_⟩
    · have h := modExpChar_orthogonality (m := m) (1 : ZMod m) 0
      have h10 : (1 : ZMod m) ≠ 0 := by
        intro h0
        have hdvd : m ∣ 1 := (ZMod.natCast_eq_zero_iff 1 m).mp (by simpa using h0)
        have := Nat.le_of_dvd (by decide) hdvd
        omega
      simpa [modExpChar_zero_left, h10] using h
    · simp only [modExpChar_norm, one_pow, Finset.sum_const, Finset.card_univ, ZMod.card,
        nsmul_eq_mul, mul_one]
      exact Nat.cast_pos.mpr (by omega)
    · have hnn : 0 ≤ ∑ x : ZMod m, ‖modExpMarkovCIter m k (modExpChar m 1) x‖ ^ 2 :=
        Finset.sum_nonneg fun x _ => sq_nonneg _
      have hnorm_nn : 0 ≤ ∑ x : ZMod m, ‖modExpChar m 1 x‖ ^ 2 :=
        Finset.sum_nonneg fun x _ => sq_nonneg _
      have hle : (1 - ε) * ∑ x : ZMod m, ‖modExpChar m 1 x‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hnorm_nn
      exact le_trans hle hnn
  · have hε_lt : ε < 1 := lt_of_not_ge hε1
    rcases exists_nat_gt (2 * (k : ℝ) / ε) with ⟨N₀, hN₀⟩
    set N : ℕ := max N₀ (k + 1)
    have hNk : k < N := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hkN : (k : ℝ) / (N : ℝ) ≤ ε / 2 := by
      have hNge : 2 * (k : ℝ) / ε < (N : ℝ) :=
        lt_of_lt_of_le hN₀ (by exact_mod_cast le_max_left N₀ (k + 1))
      rw [div_lt_iff₀ hε] at hNge
      rw [div_le_div_iff₀ hN_pos (by norm_num)]
      linarith
    rcases exists_nat_gt (4 * Real.pi * ((3 ^ (N + k) : ℕ) : ℝ) / Real.sqrt ε) with ⟨M₁, hM₁⟩
    set M : ℕ := max (max M₁ (2 ^ k * 3 ^ N + 1)) (3 ^ (N + k) + 1)
    refine ⟨M, fun m hm hm6 => ?_⟩
    have : NeZero m := neZero_of_coprime_six hm6
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
    have hm_gt1 : 2 ^ k * 3 ^ N < m := by
      have : 2 ^ k * 3 ^ N + 1 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
      omega
    have hm_gt2 : 3 ^ (N + k) < m := by
      have : 3 ^ (N + k) + 1 ≤ M := le_max_right _ _
      omega
    have hm_gt3 : 4 * Real.pi * ((3 ^ (N + k) : ℕ) : ℝ) / Real.sqrt ε < (m : ℝ) := by
      have hM1le : M₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
      exact lt_of_lt_of_le hM₁ (by exact_mod_cast hM1le)
    let f : ZMod m → ℂ := fun x =>
      ∑ b ∈ Finset.range N, modExpChar m ((2 ^ k * 3 ^ b : ℕ) : ZMod m) x
    -- 1. Mean-zero (`f ∈ 1^⊥`)
    have hmean : ∑ x : ZMod m, f x = 0 := by
      dsimp only [f]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [Finset.mem_range] at hb
      have hpos : 0 < 2 ^ k * 3 ^ b := by positivity
      have hlt : 2 ^ k * 3 ^ b < m := by
        calc 2 ^ k * 3 ^ b ≤ 2 ^ k * 3 ^ N :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
          _ < m := hm_gt1
      have hne0 : ((2 ^ k * 3 ^ b : ℕ) : ZMod m) ≠ 0 := by
        intro h0
        have hdvd : m ∣ 2 ^ k * 3 ^ b := (ZMod.natCast_eq_zero_iff _ m).mp h0
        have := Nat.le_of_dvd hpos hdvd
        omega
      have horth := modExpChar_orthogonality (m := m) ((2 ^ k * 3 ^ b : ℕ) : ZMod m) 0
      simpa only [modExpChar_zero_left, star_one, mul_one, hne0, ↓reduceIte] using horth
    -- 2. Exact `L^2` norm `∑ ‖f‖^2 = m * N`
    have hinj_f : Set.InjOn (fun b : ℕ => ((2 ^ k * 3 ^ b : ℕ) : ZMod m)) (Finset.range N) := by
      intro b₁ hb₁ b₂ hb₂ heq
      rw [Finset.mem_coe, Finset.mem_range] at hb₁ hb₂
      have hlt1 : 2 ^ k * 3 ^ b₁ < m :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))) hm_gt1
      have hlt2 : 2 ^ k * 3 ^ b₂ < m :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))) hm_gt1
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
      have h3eq : 3 ^ b₁ = 3 ^ b₂ := Nat.eq_of_mul_eq_mul_left (by positivity) hval
      exact Nat.pow_right_injective (by decide : 1 < 3) h3eq
    have hnorm_f : ∑ x : ZMod m, ‖f x‖ ^ 2 = (m : ℝ) * (N : ℝ) := by
      have hf_eq : ∀ x : ZMod m,
          f x = ∑ b ∈ Finset.range N, (1 : ℂ) * modExpChar m ((2 ^ k * 3 ^ b : ℕ) : ZMod m) x := by
        intro x; simp [f]
      simp only [hf_eq]
      rw [modExpDft_parseval_finset (Finset.range N) _ hinj_f (fun _ => (1 : ℂ))]
      simp
    -- 3. Expand `P_m^k f` in the distinct basis `e_{3^c}` (`c ∈ range (N + k)`)
    let coeff : ℕ → ℂ := fun c =>
      ((2 : ℂ) ^ k)⁻¹ *
        ∑ w : Fin k → Bool,
          if bsWordWeight w ≤ c ∧ c - bsWordWeight w < N then
            modExpChar m ((3 ^ (c - bsWordWeight w) : ℕ) : ZMod m) (bsNum w : ZMod m)
          else 0
    have hPkf : ∀ x : ZMod m,
        modExpMarkovCIter m k f x =
          ∑ c ∈ Finset.range (N + k), coeff c * modExpChar m ((3 ^ c : ℕ) : ZMod m) x := by
      intro x
      dsimp only [f]
      rw [modExpMarkovCIter_finset_sum]
      have hterm : ∀ b ∈ Finset.range N,
          modExpMarkovCIter m k (modExpChar m ((2 ^ k * 3 ^ b : ℕ) : ZMod m)) x =
          ((2 : ℂ) ^ k)⁻¹ * ∑ w : Fin k → Bool,
            modExpChar m ((3 ^ b : ℕ) : ZMod m) (bsNum w : ZMod m) *
            modExpChar m ((3 ^ (b + bsWordWeight w) : ℕ) : ZMod m) x := by
        intro b _
        rw [modExpMarkovCIter_char hm6]
        have h2inv : ((2 : ZMod m) ^ k)⁻¹ * ((2 ^ k * 3 ^ b : ℕ) : ZMod m) =
            ((3 ^ b : ℕ) : ZMod m) := by
          have hu : IsUnit ((2 : ZMod m) ^ k) := (isUnit_two_zmod_of_coprime_six hm6).pow k
          have hmul : ((2 : ZMod m) ^ k)⁻¹ * (2 : ZMod m) ^ k = 1 := by
            rw [mul_comm]; exact ZMod.mul_inv_of_unit _ hu
          push_cast
          rw [← mul_assoc, hmul, one_mul]
        congr 1
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [h2inv]
        congr 2
        push_cast
        rw [pow_add, mul_comm]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
      have hrhs :
          ∑ c ∈ Finset.range (N + k), coeff c * modExpChar m ((3 ^ c : ℕ) : ZMod m) x =
          ((2 : ℂ) ^ k)⁻¹ * ∑ w : Fin k → Bool, ∑ b ∈ Finset.range N,
            modExpChar m ((3 ^ b : ℕ) : ZMod m) (bsNum w : ZMod m) *
            modExpChar m ((3 ^ (b + bsWordWeight w) : ℕ) : ZMod m) x := by
        simp only [coeff, mul_assoc, ← Finset.mul_sum]
        congr 1
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        have hwt_le : bsWordWeight w ≤ k := bsWordWeight_le w
        calc ∑ c ∈ Finset.range (N + k),
              (if bsWordWeight w ≤ c ∧ c - bsWordWeight w < N then
                modExpChar m ((3 ^ (c - bsWordWeight w) : ℕ) : ZMod m) (bsNum w : ZMod m)
              else 0) * modExpChar m ((3 ^ c : ℕ) : ZMod m) x
            = ∑ c ∈ Finset.range (N + k),
                if bsWordWeight w ≤ c ∧ c - bsWordWeight w < N then
                  modExpChar m ((3 ^ (c - bsWordWeight w) : ℕ) : ZMod m) (bsNum w : ZMod m) *
                    modExpChar m ((3 ^ c : ℕ) : ZMod m) x
                else 0 := by
                  refine Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
          _ = ∑ c ∈ (Finset.range (N + k)).filter
                (fun c => bsWordWeight w ≤ c ∧ c - bsWordWeight w < N),
                modExpChar m ((3 ^ (c - bsWordWeight w) : ℕ) : ZMod m) (bsNum w : ZMod m) *
                  modExpChar m ((3 ^ c : ℕ) : ZMod m) x := by
                  rw [Finset.sum_filter]
          _ = ∑ b ∈ Finset.range N,
                modExpChar m ((3 ^ b : ℕ) : ZMod m) (bsNum w : ZMod m) *
                  modExpChar m ((3 ^ (b + bsWordWeight w) : ℕ) : ZMod m) x := by
                  refine Finset.sum_bij (fun c _ => c - bsWordWeight w) ?_ ?_ ?_ ?_
                  · intro c hc
                    rw [Finset.mem_filter] at hc
                    exact Finset.mem_range.mpr hc.2.2
                  · intro c₁ hc₁ c₂ hc₂ heq
                    have h1 := (Finset.mem_filter.mp hc₁).2.1
                    have h2 := (Finset.mem_filter.mp hc₂).2.1
                    omega
                  · intro b hb
                    rw [Finset.mem_range] at hb
                    refine ⟨b + bsWordWeight w, ?_, by omega⟩
                    rw [Finset.mem_filter, Finset.mem_range]
                    omega
                  · intro c hc
                    have h1 := (Finset.mem_filter.mp hc).2.1
                    have hadd : c - bsWordWeight w + bsWordWeight w = c := Nat.sub_add_cancel h1
                    rw [hadd]
      rw [hrhs]
    -- 4. Injectivity of `c ↦ 3^c` on `Finset.range (N + k)`
    have hinj_c : Set.InjOn (fun c : ℕ => ((3 ^ c : ℕ) : ZMod m)) (Finset.range (N + k)) := by
      intro c₁ hc₁ c₂ hc₂ heq
      rw [Finset.mem_coe, Finset.mem_range] at hc₁ hc₂
      have hlt1 : 3 ^ c₁ < m :=
        lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) hm_gt2
      have hlt2 : 3 ^ c₂ < m :=
        lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) hm_gt2
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
      exact Nat.pow_right_injective (by decide : 1 < 3) hval
    -- 5. Interior phase lower bound: for `c ∈ Finset.Ico k N`, `1 - ε / 2 ≤ ‖coeff c‖^2`
    have hinterior : ∀ c ∈ Finset.Ico k N, 1 - ε / 2 ≤ ‖coeff c‖ ^ 2 := by
      intro c hc
      rw [Finset.mem_Ico] at hc
      have hcond : ∀ w : Fin k → Bool, bsWordWeight w ≤ c ∧ c - bsWordWeight w < N := by
        intro w
        have hwt := bsWordWeight_le w
        omega
      have hre_ge : 1 - ε / 4 ≤ (coeff c).re := by
        have hcoeff_eq : coeff c =
            ((2 : ℂ) ^ k)⁻¹ * ∑ w : Fin k → Bool,
              modExpChar m ((3 ^ (c - bsWordWeight w) : ℕ) : ZMod m) (bsNum w : ZMod m) := by
          dsimp only [coeff]
          congr 1
          refine Finset.sum_congr rfl fun w _ => by simp [hcond w]
        rw [hcoeff_eq]
        have h2invR : ((2 : ℂ) ^ k)⁻¹ = ((((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        rw [h2invR, Complex.re_ofReal_mul, Complex.re_sum]
        have hterm_re : ∀ w : Fin k → Bool,
            1 - ε / 4 ≤ (modExpChar m ((3 ^ (c - bsWordWeight w) : ℕ) : ZMod m) (bsNum w : ZMod m)).re := by
          intro w
          rw [modExpChar_natCast_eq]
          set n : ℕ := 3 ^ (c - bsWordWeight w) * bsNum w
          set θ : ℝ := 2 * Real.pi * (n : ℝ) / (m : ℝ)
          have hexp_re : (Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (m : ℂ))).re =
              Real.cos θ := by
            have hrew : 2 * Real.pi * Complex.I * (n : ℂ) / (m : ℂ) = (θ : ℂ) * Complex.I := by
              dsimp only [θ]; push_cast; ring
            rw [hrew, Complex.exp_mul_I]
            simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
          rw [hexp_re]
          have hn_le : n ≤ 3 ^ (N + k) := by
            dsimp only [n]
            calc 3 ^ (c - bsWordWeight w) * bsNum w
                ≤ 3 ^ N * 3 ^ k := Nat.mul_le_mul
                    (Nat.pow_le_pow_right (by decide) (by omega)) (bsNum_le_three_pow w)
              _ = 3 ^ (N + k) := (pow_add 3 N k).symm
          have hθ_nn : 0 ≤ θ := by dsimp only [θ]; positivity
          have hθ_le : θ ≤ Real.sqrt ε / 2 := by
            have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
            have h1 : 4 * Real.pi * ((3 ^ (N + k) : ℕ) : ℝ) < (m : ℝ) * Real.sqrt ε := by
              rwa [div_lt_iff₀ hsqrt_pos] at hm_gt3
            have h2 : (n : ℝ) ≤ ((3 ^ (N + k) : ℕ) : ℝ) := by exact_mod_cast hn_le
            have h3 : 2 * Real.pi * (n : ℝ) ≤ 2 * Real.pi * ((3 ^ (N + k) : ℕ) : ℝ) := by
              nlinarith [Real.pi_pos]
            dsimp only [θ]
            rw [div_le_div_iff₀ hm_pos (by norm_num)]
            nlinarith
          have hθsq : θ ^ 2 / 2 ≤ ε / 4 := by
            have hsq : θ ^ 2 ≤ (Real.sqrt ε / 2) ^ 2 :=
              pow_le_pow_left₀ hθ_nn hθ_le 2
            have hrhs : (Real.sqrt ε / 2) ^ 2 = ε / 4 := by
              rw [div_pow, Real.sq_sqrt (le_of_lt hε)]
              ring
            linarith
          have hcos := Real.one_sub_sq_div_two_le_cos (x := θ)
          linarith
        have hsum_ge :
            ((2 : ℝ) ^ k) * (1 - ε / 4) ≤
              ∑ w : Fin k → Bool,
                (modExpChar m ((3 ^ (c - bsWordWeight w) : ℕ) : ZMod m) (bsNum w : ZMod m)).re := by
          calc ((2 : ℝ) ^ k) * (1 - ε / 4)
              = ∑ _w : Fin k → Bool, (1 - ε / 4) := by
                  simp [Fintype.card_bool, Fintype.card_fin]
                  ring
            _ ≤ ∑ w : Fin k → Bool,
                  (modExpChar m ((3 ^ (c - bsWordWeight w) : ℕ) : ZMod m) (bsNum w : ZMod m)).re :=
                  Finset.sum_le_sum fun w _ => hterm_re w
        have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        calc 1 - ε / 4
            = ((2 : ℝ) ^ k)⁻¹ * (((2 : ℝ) ^ k) * (1 - ε / 4)) := by field_simp
          _ ≤ ((2 : ℝ) ^ k)⁻¹ * ∑ w : Fin k → Bool,
                (modExpChar m ((3 ^ (c - bsWordWeight w) : ℕ) : ZMod m) (bsNum w : ZMod m)).re :=
                mul_le_mul_of_nonneg_left hsum_ge (by positivity)
      have hre_nn : 0 ≤ 1 - ε / 4 := by linarith
      have hre_le_norm : (coeff c).re ≤ ‖coeff c‖ := Complex.re_le_norm (coeff c)
      have hsq1 : (1 - ε / 4) ^ 2 ≤ ‖coeff c‖ ^ 2 :=
        pow_le_pow_left₀ hre_nn (le_trans hre_ge hre_le_norm) 2
      nlinarith [sq_nonneg (ε / 4)]
    -- 6. Combine Parseval with interior sum
    refine ⟨f, hmean, by rw [hnorm_f]; exact mul_pos hm_pos hN_pos, ?_⟩
    simp only [hPkf]
    rw [modExpDft_parseval_finset (Finset.range (N + k)) _ hinj_c coeff, hnorm_f]
    have hsub : Finset.Ico k N ⊆ Finset.range (N + k) := by
      intro c hc
      rw [Finset.mem_Ico] at hc
      rw [Finset.mem_range]; omega
    have hsum_ge :
        ((N - k : ℕ) : ℝ) * (1 - ε / 2) ≤ ∑ c ∈ Finset.range (N + k), ‖coeff c‖ ^ 2 := by
      calc ((N - k : ℕ) : ℝ) * (1 - ε / 2)
          = ∑ _c ∈ Finset.Ico k N, (1 - ε / 2) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ ∑ c ∈ Finset.Ico k N, ‖coeff c‖ ^ 2 := Finset.sum_le_sum hinterior
        _ ≤ ∑ c ∈ Finset.range (N + k), ‖coeff c‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    have hNk_cast : ((N - k : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) :=
      Nat.cast_sub (le_of_lt hNk)
    have hmul_ineq : (1 - ε) * (N : ℝ) ≤ ((N - k : ℕ) : ℝ) * (1 - ε / 2) := by
      rw [hNk_cast]
      have hk_le : (k : ℝ) ≤ (ε / 2) * (N : ℝ) := (div_le_iff₀ hN_pos).mp hkN
      nlinarith
    have hfinal : (1 - ε) * ((m : ℝ) * (N : ℝ)) ≤
        (m : ℝ) * (((N - k : ℕ) : ℝ) * (1 - ε / 2)) := by
      calc (1 - ε) * ((m : ℝ) * (N : ℝ))
          = (m : ℝ) * ((1 - ε) * (N : ℝ)) := by ring
        _ ≤ (m : ℝ) * (((N - k : ℕ) : ℝ) * (1 - ε / 2)) :=
            mul_le_mul_of_nonneg_left hmul_ineq (le_of_lt hm_pos)
    exact le_trans hfinal (mul_le_mul_of_nonneg_left hsum_ge (le_of_lt hm_pos))

/-- **Sharp `→ 1` Fixed-`k` Non-Normal `L^2` Cutoff Theorem (Real Form,
`modCompMarkov_fixed_k_l2_cutoff_to_one`)**:
For EVERY fixed `k ≥ 1` and EVERY `ε > 0`, for all sufficiently large `m` (`Nat.Coprime m 6`),
there exists a REAL mean-zero function `g : ZMod m → ℝ` (`g ∈ 1^⊥`) with `0 < ‖g‖_2^2` and
`(1 - ε) * ‖g‖_2^2 ≤ ‖P_m^k g‖_2^2`! -/
theorem modCompMarkov_fixed_k_l2_cutoff_to_one (k : ℕ) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ hm6 : Nat.Coprime m 6,
      letI : NeZero m := neZero_of_coprime_six hm6
      ∃ g : ZMod m → ℝ,
        (∑ x : ZMod m, g x = 0) ∧
        (0 < ∑ x : ZMod m, (g x) ^ 2) ∧
        ((1 - ε) * ∑ x : ZMod m, (g x) ^ 2 ≤
          ∑ x : ZMod m, ((modCompMarkov m)^[k] g x) ^ 2) := by
  rcases modExpMarkovC_fixed_k_l2_cutoff_to_one k hk hε with ⟨M, hM⟩
  refine ⟨M, fun m hm hm6 => ?_⟩
  have : NeZero m := neZero_of_coprime_six hm6
  rcases hM m hm hm6 with ⟨f, hmean, hpos, hbound⟩
  let fR : ZMod m → ℝ := fun x => (f x).re
  let fI : ZMod m → ℝ := fun x => (f x).im
  have hmeanR : ∑ x : ZMod m, fR x = 0 := by
    have := congrArg Complex.re hmean
    simpa [fR, Complex.re_sum] using this
  have hmeanI : ∑ x : ZMod m, fI x = 0 := by
    have := congrArg Complex.im hmean
    simpa [fI, Complex.im_sum] using this
  have hsplit : ∀ x : ZMod m,
      modExpMarkovCIter m k f x =
        (((modCompMarkov m)^[k] fR x : ℝ) : ℂ) +
        (((modCompMarkov m)^[k] fI x : ℝ) : ℂ) * Complex.I := by
    intro x
    have hf_decomp : f = fun y => ((fR y : ℝ) : ℂ) + Complex.I * ((fI y : ℝ) : ℂ) := by
      funext y
      dsimp only [fR, fI]
      rw [mul_comm, Complex.re_add_im]
    have hadd : ∀ j (a b : ZMod m → ℂ) (y : ZMod m),
        modExpMarkovCIter m j (fun z => a z + b z) y =
          modExpMarkovCIter m j a y + modExpMarkovCIter m j b y := by
      intro j a b
      induction j with
      | zero => intro y; rfl
      | succ j ih =>
        intro y
        rw [modExpMarkovCIter_succ, modExpMarkovCIter_succ, modExpMarkovCIter_succ]
        have hfun : modExpMarkovCIter m j (fun z => a z + b z) =
            fun z => modExpMarkovCIter m j a z + modExpMarkovCIter m j b z := funext ih
        rw [hfun, modExpMarkovC_add]
    rw [hf_decomp, hadd, modExpMarkovCIter_smul, modExpMarkovCIter_ofReal, modExpMarkovCIter_ofReal]
    ring
  have hnorm_split : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hnorm_f : ∑ x : ZMod m, ‖f x‖ ^ 2 =
      (∑ x : ZMod m, (fR x) ^ 2) + (∑ x : ZMod m, (fI x) ^ 2) := by
    simp only [hnorm_split, fR, fI, Finset.sum_add_distrib]
  have hnorm_Pf : ∑ x : ZMod m, ‖modExpMarkovCIter m k f x‖ ^ 2 =
      (∑ x : ZMod m, ((modCompMarkov m)^[k] fR x) ^ 2) +
      (∑ x : ZMod m, ((modCompMarkov m)^[k] fI x) ^ 2) := by
    have hpt : ∀ x : ZMod m,
        ‖modExpMarkovCIter m k f x‖ ^ 2 =
          ((modCompMarkov m)^[k] fR x) ^ 2 + ((modCompMarkov m)^[k] fI x) ^ 2 := by
      intro x
      rw [hsplit x, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    simp only [hpt, Finset.sum_add_distrib]
  rw [hnorm_f, hnorm_Pf] at hbound
  rw [hnorm_f] at hpos
  by_cases hR : (1 - ε) * ∑ x : ZMod m, (fR x) ^ 2 ≤
      ∑ x : ZMod m, ((modCompMarkov m)^[k] fR x) ^ 2 ∧ 0 < ∑ x : ZMod m, (fR x) ^ 2
  · exact ⟨fR, hmeanR, hR.2, hR.1⟩
  · refine ⟨fI, hmeanI, ?_, ?_⟩
    · by_cases hIpos : 0 < ∑ x : ZMod m, (fI x) ^ 2
      · exact hIpos
      · exfalso
        have hI0 : ∑ x : ZMod m, (fI x) ^ 2 = 0 :=
          le_antisymm (le_of_not_gt hIpos) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hIzero : ∀ x : ZMod m, fI x = 0 := fun x => by
          have hsq0 : (fI x) ^ 2 = 0 := by
            have hle := Finset.single_le_sum (f := fun y => (fI y) ^ 2)
              (fun y _ => sq_nonneg _) (Finset.mem_univ x)
            have hnn := sq_nonneg (fI x)
            linarith
          exact sq_eq_zero_iff.mp hsq0
        have hPI0 : ∑ x : ZMod m, ((modCompMarkov m)^[k] fI x) ^ 2 = 0 := by
          have hfun0 : fI = fun _ => 0 := funext hIzero
          have hiter0 : ∀ j : ℕ, (modCompMarkov m)^[j] (fun _ => (0 : ℝ)) = fun _ => 0 := by
            intro j
            induction j with
            | zero => rfl
            | succ j ih =>
              funext x; rw [Function.iterate_succ_apply', ih]; unfold modCompMarkov; norm_num
          rw [hfun0, hiter0 k]; simp
        rw [hI0, hPI0, add_zero, add_zero] at hbound
        rw [hI0, add_zero] at hpos
        exact hR ⟨hbound, hpos⟩
    · by_cases hRpos : 0 < ∑ x : ZMod m, (fR x) ^ 2
      · have hRfail : ¬ ((1 - ε) * ∑ x : ZMod m, (fR x) ^ 2 ≤
            ∑ x : ZMod m, ((modCompMarkov m)^[k] fR x) ^ 2) := fun h => hR ⟨h, hRpos⟩
        linarith
      · have hR0 : ∑ x : ZMod m, (fR x) ^ 2 = 0 :=
          le_antisymm (le_of_not_gt hRpos) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hRzero : ∀ x : ZMod m, fR x = 0 := fun x => by
          have hsq0 : (fR x) ^ 2 = 0 := by
            have hle := Finset.single_le_sum (f := fun y => (fR y) ^ 2)
              (fun y _ => sq_nonneg _) (Finset.mem_univ x)
            have hnn := sq_nonneg (fR x)
            linarith
          exact sq_eq_zero_iff.mp hsq0
        have hPR0 : ∑ x : ZMod m, ((modCompMarkov m)^[k] fR x) ^ 2 = 0 := by
          have hfun0 : fR = fun _ => 0 := funext hRzero
          have hiter0 : ∀ j : ℕ, (modCompMarkov m)^[j] (fun _ => (0 : ℝ)) = fun _ => 0 := by
            intro j
            induction j with
            | zero => rfl
            | succ j ih =>
              funext x; rw [Function.iterate_succ_apply', ih]; unfold modCompMarkov; norm_num
          rw [hfun0, hiter0 k]; simp
        rw [hR0, hPR0, zero_add, zero_add] at hbound
        exact hbound

/-! ### 4.4 Exact Walk-Count Matrices & Certified `L^2` / TV / Spectral-Radius Bounds (`m = 5, 7, 11, 13`) -/

/-- Exact integer `k`-step directed walk-count matrix `A_m(k)[x, y]` of `G_m`
(`2^k * (P_m^k f)(x) = ∑_y A_m(k)[x, y] f(y)`), parameterized by `inv2 ≡ 2⁻¹ (mod m)`. -/
def modExpWalkMat (m inv2 : ℕ) [NeZero m] : ℕ → Fin m → Fin m → ℕ
  | 0, x, y => if x = y then 1 else 0
  | k + 1, x, y =>
    modExpWalkMat m inv2 k ⟨(inv2 * x.val) % m, Nat.mod_lt _ (NeZero.pos m)⟩ y +
    modExpWalkMat m inv2 k ⟨(inv2 * (3 * x.val + 1)) % m, Nat.mod_lt _ (NeZero.pos m)⟩ y

/-- Exact semigroup (matrix multiplication) identity `A_m(j + l) = A_m(j) * A_m(l)`. -/
theorem modExpWalkMat_add (m inv2 : ℕ) [NeZero m] (j l : ℕ) (x y : Fin m) :
    modExpWalkMat m inv2 (j + l) x y =
      ∑ z : Fin m, modExpWalkMat m inv2 j x z * modExpWalkMat m inv2 l z y := by
  induction j generalizing x with
  | zero =>
    simp [modExpWalkMat]
  | succ j ih =>
    rw [Nat.succ_add]
    simp only [modExpWalkMat, ih, add_mul, Finset.sum_add_distrib]

/-- Exact complex Markov representation via `modExpWalkMat`:
`(P_m^k f)(x) = 2^{-k} ∑_y A_m(k)[x, y] · f(y)`. -/
theorem modExpMarkovCIter_eq_walkMat {m inv2 : ℕ} [NeZero m]
    (hinv2 : (2 : ZMod m)⁻¹ = (inv2 : ZMod m)) (k : ℕ) (f : ZMod m → ℂ) (x : Fin m) :
    modExpMarkovCIter m k f (x.val : ZMod m) =
      ((2 : ℂ) ^ k)⁻¹ * ∑ y : Fin m, (modExpWalkMat m inv2 k x y : ℂ) * f (y.val : ZMod m) := by
  have hstep0 : ∀ z : Fin m, modStep0 m (z.val : ZMod m) = (((inv2 * z.val) % m : ℕ) : ZMod m) := by
    intro z
    unfold modStep0
    rw [hinv2, ← Nat.cast_mul]
    have hmod := ZMod.val_natCast m (inv2 * z.val)
    rw [← hmod, ZMod.natCast_zmod_val]
  have hstep1 : ∀ z : Fin m,
      modStep1 m (z.val : ZMod m) = (((inv2 * (3 * z.val + 1)) % m : ℕ) : ZMod m) := by
    intro z
    unfold modStep1
    rw [hinv2]
    have hcast : (inv2 : ZMod m) * (3 * (z.val : ZMod m) + 1) =
        ((inv2 * (3 * z.val + 1) : ℕ) : ZMod m) := by push_cast; ring
    rw [hcast]
    have hmod := ZMod.val_natCast m (inv2 * (3 * z.val + 1))
    rw [← hmod, ZMod.natCast_zmod_val]
  induction k generalizing x with
  | zero =>
    simp [modExpMarkovCIter, modExpWalkMat]
  | succ k ih =>
    rw [modExpMarkovCIter_succ]
    unfold modExpMarkovC
    rw [hstep0 x, hstep1 x]
    have h0 := ih ⟨(inv2 * x.val) % m, Nat.mod_lt _ (NeZero.pos m)⟩
    have h1 := ih ⟨(inv2 * (3 * x.val + 1)) % m, Nat.mod_lt _ (NeZero.pos m)⟩
    dsimp only at h0 h1
    rw [h0, h1]
    simp only [modExpWalkMat, Nat.cast_add, add_mul, Finset.sum_add_distrib, pow_succ, mul_inv]
    ring

/-- Exact distribution identity `modCompDist m k r y = A_m(k)[r, y] / 2^k`. -/
theorem modCompDist_eq_walkMat {m inv2 : ℕ} [NeZero m]
    (hinv2 : (2 : ZMod m)⁻¹ = (inv2 : ZMod m)) (k : ℕ) (r y : Fin m) :
    modCompDist m k (r.val : ZMod m) (y.val : ZMod m) =
      (modExpWalkMat m inv2 k r y : ℝ) / (2 : ℝ) ^ k := by
  -- Use the adjoint identity `∑_x P^k f(x) · δ_r(x) = ∑_y f(y) · modCompDist k r y` with `f = δ_y`!
  have hadj : ∀ (j : ℕ) (f : ZMod m → ℝ) (z : ZMod m),
      (modCompMarkov m)^[j] f z = ∑ w : ZMod m, modCompDist m j z w * f w := by
    intro j
    induction j with
    | zero =>
      intro f z
      simp [modCompDist]
    | succ j ih =>
      intro f z
      rw [Function.iterate_succ_apply]
      rw [ih (modCompMarkov m f) z]
      conv_lhs => unfold modCompMarkov
      conv_rhs => unfold modCompDist modCompPush
      have hl :
          ∑ u : ZMod m, modCompDist m j z u *
            ((1 / 2 : ℝ) * f (modStep0 m u) + (1 / 2 : ℝ) * f (modStep1 m u)) =
          ∑ u : ZMod m, ∑ w : ZMod m,
            (modCompDist m j z u *
              ((if modStep0 m u = w then (1 / 2 : ℝ) else 0) +
               (if modStep1 m u = w then (1 / 2 : ℝ) else 0))) * f w := by
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [mul_add, add_mul, mul_ite, ite_mul, mul_zero, zero_mul,
          Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        ring
      rw [hl, Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.sum_mul]
  let δ : ZMod m → ℝ := fun w => if w = (y.val : ZMod m) then 1 else 0
  have hL := hadj k δ (r.val : ZMod m)
  have hL_eval : ∑ w : ZMod m, modCompDist m k (r.val : ZMod m) w * δ w =
      modCompDist m k (r.val : ZMod m) (y.val : ZMod m) := by
    simp [δ]
  rw [hL_eval] at hL
  have hC := modExpMarkovCIter_eq_walkMat hinv2 k (fun w => (δ w : ℂ)) r
  rw [modExpMarkovCIter_ofReal] at hC
  have hsumC :
      ∑ w : Fin m, (modExpWalkMat m inv2 k r w : ℂ) * (δ (w.val : ZMod m) : ℂ) =
      (modExpWalkMat m inv2 k r y : ℂ) := by
    have hiff : ∀ w : Fin m, ((w.val : ZMod m) = (y.val : ZMod m)) ↔ w = y := fun w => by
      constructor
      · intro heq
        have hval := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt w.isLt, ZMod.val_natCast_of_lt y.isLt] at hval
        exact Fin.ext hval
      · intro rfl; rfl
    have hpt : ∀ w : Fin m,
        (modExpWalkMat m inv2 k r w : ℂ) * (δ (w.val : ZMod m) : ℂ) =
        if w = y then (modExpWalkMat m inv2 k r w : ℂ) else 0 := by
      intro w
      dsimp only [δ]
      by_cases hw : w = y
      · simp [hw]
      · simp [hw, mt (hiff w).mp hw]
    simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsumC] at hC
  have hR : (modCompMarkov m)^[k] δ (r.val : ZMod m) =
      (modExpWalkMat m inv2 k r y : ℝ) / (2 : ℝ) ^ k := by
    apply Complex.ofReal_injective
    rw [hC]
    push_cast
    rw [div_eq_inv_mul]
  exact hL.symm.trans hR

private theorem zmod_sum_eq_fin_sum {α : Type*} [AddCommMonoid α] {m : ℕ} [NeZero m]
    (g : ZMod m → α) :
    ∑ x : ZMod m, g x = ∑ i : Fin m, g (i.val : ZMod m) := by
  let e : Fin m ≃ ZMod m :=
    { toFun := fun i => (i.val : ZMod m)
      invFun := fun x => ⟨x.val, ZMod.val_lt x⟩
      left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      right_inv := fun x => ZMod.natCast_zmod_val x }
  exact (Equiv.sum_comp e g).symm

/-- **General Centered Frobenius `L^2` Contraction Lemma (`modExpMarkovCIter_l2_of_frobSq`)**:
If `∑_{x, y} (m · A_m(k)[x, y] - 2^k)^2 ≤ C`, then for EVERY mean-zero `f : ZMod m → ℂ`,
`‖P_m^k f‖_2^2 ≤ (C / (m · 2^k)^2) · ‖f‖_2^2`. -/
theorem modExpMarkovCIter_l2_of_frobSq {m inv2 k C : ℕ} [NeZero m]
    (hinv2 : (2 : ZMod m)⁻¹ = (inv2 : ZMod m))
    (hfrob : ∑ x : Fin m, ∑ y : Fin m,
      ((m : ℤ) * (modExpWalkMat m inv2 k x y : ℤ) - (2 : ℤ) ^ k) ^ 2 ≤ (C : ℤ))
    {f : ZMod m → ℂ} (hmean : ∑ y : ZMod m, f y = 0) :
    ∑ x : ZMod m, ‖modExpMarkovCIter m k f x‖ ^ 2 ≤
      ((C : ℝ) / ((m : ℝ) * (2 : ℝ) ^ k) ^ 2) * ∑ y : ZMod m, ‖f y‖ ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hmean_fin : ∑ y : Fin m, f (y.val : ZMod m) = 0 := by
    rw [← zmod_sum_eq_fin_sum]; exact hmean
  have hrow : ∀ x : Fin m,
      ‖modExpMarkovCIter m k f (x.val : ZMod m)‖ ^ 2 ≤
        ((∑ y : Fin m,
            (((m : ℤ) * (modExpWalkMat m inv2 k x y : ℤ) - (2 : ℤ) ^ k : ℤ) : ℝ) ^ 2) /
          ((m : ℝ) * (2 : ℝ) ^ k) ^ 2) * ∑ y : Fin m, ‖f (y.val : ZMod m)‖ ^ 2 := by
    intro x
    have hcentered :
        modExpMarkovCIter m k f (x.val : ZMod m) =
        (((m : ℂ) * (2 : ℂ) ^ k)⁻¹) *
          ∑ y : Fin m,
            ((((m : ℤ) * (modExpWalkMat m inv2 k x y : ℤ) - (2 : ℤ) ^ k : ℤ) : ℂ)) *
              f (y.val : ZMod m) := by
      rw [modExpMarkovCIter_eq_walkMat hinv2]
      have hsub :
          ∑ y : Fin m,
            ((((m : ℤ) * (modExpWalkMat m inv2 k x y : ℤ) - (2 : ℤ) ^ k : ℤ) : ℂ)) *
              f (y.val : ZMod m) =
          (m : ℂ) * ∑ y : Fin m, (modExpWalkMat m inv2 k x y : ℂ) * f (y.val : ZMod m) := by
        simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat,
          sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hmean_fin, mul_zero,
          sub_zero]
      rw [hsub]
      have h2ne : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
      field_simp
    rw [hcentered, norm_mul, mul_pow, norm_inv, norm_mul, norm_pow]
    have hnorm_den : ‖(m : ℂ)‖ * ‖(2 : ℂ)‖ ^ k = (m : ℝ) * (2 : ℝ) ^ k := by
      rw [Complex.norm_natCast]
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2]
    rw [hnorm_den, inv_pow]
    have hcs :
        ‖∑ y : Fin m,
            ((((m : ℤ) * (modExpWalkMat m inv2 k x y : ℤ) - (2 : ℤ) ^ k : ℤ) : ℂ)) *
              f (y.val : ZMod m)‖ ^ 2 ≤
        (∑ y : Fin m,
            (((m : ℤ) * (modExpWalkMat m inv2 k x y : ℤ) - (2 : ℤ) ^ k : ℤ) : ℝ) ^ 2) *
          (∑ y : Fin m, ‖f (y.val : ZMod m)‖ ^ 2) := by
      have htri :
          ‖∑ y : Fin m,
              ((((m : ℤ) * (modExpWalkMat m inv2 k x y : ℤ) - (2 : ℤ) ^ k : ℤ) : ℂ)) *
                f (y.val : ZMod m)‖ ≤
          ∑ y : Fin m,
            |(((m : ℤ) * (modExpWalkMat m inv2 k x y : ℤ) - (2 : ℤ) ^ k : ℤ) : ℝ)| *
              ‖f (y.val : ZMod m)‖ := by
        calc ‖∑ y : Fin m,
                ((((m : ℤ) * (modExpWalkMat m inv2 k x y : ℤ) - (2 : ℤ) ^ k : ℤ) : ℂ)) *
                  f (y.val : ZMod m)‖
            ≤ ∑ y : Fin m,
                ‖((((m : ℤ) * (modExpWalkMat m inv2 k x y : ℤ) - (2 : ℤ) ^ k : ℤ) : ℂ)) *
                  f (y.val : ZMod m)‖ := norm_sum_le _ _
          _ = ∑ y : Fin m,
                |(((m : ℤ) * (modExpWalkMat m inv2 k x y : ℤ) - (2 : ℤ) ^ k : ℤ) : ℝ)| *
                  ‖f (y.val : ZMod m)‖ := by
                refine Finset.sum_congr rfl fun y _ => ?_
                rw [norm_mul, Complex.norm_intCast]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hfin_cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
        (fun y => |(((m : ℤ) * (modExpWalkMat m inv2 k x y : ℤ) - (2 : ℤ) ^ k : ℤ) : ℝ)|)
        (fun y => ‖f (y.val : ZMod m)‖)
      simp only [sq_abs] at hfin_cs
      exact le_trans hsq hfin_cs
    have hden_pos : 0 < ((m : ℝ) * (2 : ℝ) ^ k) ^ 2 := by positivity
    calc (((m : ℝ) * (2 : ℝ) ^ k) ^ 2)⁻¹ *
          ‖∑ y : Fin m,
              ((((m : ℤ) * (modExpWalkMat m inv2 k x y : ℤ) - (2 : ℤ) ^ k : ℤ) : ℂ)) *
                f (y.val : ZMod m)‖ ^ 2
        ≤ (((m : ℝ) * (2 : ℝ) ^ k) ^ 2)⁻¹ *
          ((∑ y : Fin m,
              (((m : ℤ) * (modExpWalkMat m inv2 k x y : ℤ) - (2 : ℤ) ^ k : ℤ) : ℝ) ^ 2) *
            (∑ y : Fin m, ‖f (y.val : ZMod m)‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = ((∑ y : Fin m,
              (((m : ℤ) * (modExpWalkMat m inv2 k x y : ℤ) - (2 : ℤ) ^ k : ℤ) : ℝ) ^ 2) /
            ((m : ℝ) * (2 : ℝ) ^ k) ^ 2) * ∑ y : Fin m, ‖f (y.val : ZMod m)‖ ^ 2 := by
            rw [div_eq_mul_inv]; ring
  rw [zmod_sum_eq_fin_sum, zmod_sum_eq_fin_sum (fun y => ‖f y‖ ^ 2)]
  have hfrobR :
      ∑ x : Fin m, ∑ y : Fin m,
        (((m : ℤ) * (modExpWalkMat m inv2 k x y : ℤ) - (2 : ℤ) ^ k : ℤ) : ℝ) ^ 2 ≤ (C : ℝ) := by
    have hcast :
        (((∑ x : Fin m, ∑ y : Fin m,
            ((m : ℤ) * (modExpWalkMat m inv2 k x y : ℤ) - (2 : ℤ) ^ k) ^ 2 : ℤ) : ℝ)) ≤
        ((C : ℤ) : ℝ) := by exact_mod_cast hfrob
    simpa using hcast
  calc ∑ x : Fin m, ‖modExpMarkovCIter m k f (x.val : ZMod m)‖ ^ 2
      ≤ ∑ x : Fin m,
          (((∑ y : Fin m,
              (((m : ℤ) * (modExpWalkMat m inv2 k x y : ℤ) - (2 : ℤ) ^ k : ℤ) : ℝ) ^ 2) /
            ((m : ℝ) * (2 : ℝ) ^ k) ^ 2) * ∑ y : Fin m, ‖f (y.val : ZMod m)‖ ^ 2) :=
          Finset.sum_le_sum fun x _ => hrow x
    _ = ((∑ x : Fin m, ∑ y : Fin m,
            (((m : ℤ) * (modExpWalkMat m inv2 k x y : ℤ) - (2 : ℤ) ^ k : ℤ) : ℝ) ^ 2) /
          ((m : ℝ) * (2 : ℝ) ^ k) ^ 2) * ∑ y : Fin m, ‖f (y.val : ZMod m)‖ ^ 2 := by
          rw [← Finset.sum_mul, Finset.sum_div]
    _ ≤ ((C : ℝ) / ((m : ℝ) * (2 : ℝ) ^ k) ^ 2) * ∑ y : Fin m, ‖f (y.val : ZMod m)‖ ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          exact div_le_div_of_nonneg_right hfrobR (by positivity)

/-- Real `L^2` corollary of `modExpMarkovCIter_l2_of_frobSq`. -/
theorem modCompMarkov_iter_l2_of_frobSq {m inv2 k C : ℕ} [NeZero m]
    (hinv2 : (2 : ZMod m)⁻¹ = (inv2 : ZMod m))
    (hfrob : ∑ x : Fin m, ∑ y : Fin m,
      ((m : ℤ) * (modExpWalkMat m inv2 k x y : ℤ) - (2 : ℤ) ^ k) ^ 2 ≤ (C : ℤ))
    {f : ZMod m → ℝ} (hmean : ∑ y : ZMod m, f y = 0) :
    ∑ x : ZMod m, ((modCompMarkov m)^[k] f x) ^ 2 ≤
      ((C : ℝ) / ((m : ℝ) * (2 : ℝ) ^ k) ^ 2) * ∑ y : ZMod m, (f y) ^ 2 := by
  have hmeanC : ∑ y : ZMod m, (f y : ℂ) = 0 := by
    have hcast : ∑ y : ZMod m, (f y : ℂ) = ((∑ y : ZMod m, f y : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, hmean, Complex.ofReal_zero]
  have hC := modExpMarkovCIter_l2_of_frobSq hinv2 hfrob hmeanC
  have hL : ∀ x : ZMod m, ‖modExpMarkovCIter m k (fun y => (f y : ℂ)) x‖ ^ 2 =
      ((modCompMarkov m)^[k] f x) ^ 2 := fun x => by
    rw [modExpMarkovCIter_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hR : ∀ y : ZMod m, ‖(f y : ℂ)‖ ^ 2 = (f y) ^ 2 := fun y => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simpa only [hL, hR] using hC

/-- **General Centered `L^∞` Eigenvalue & TV Mixing Bound (`modExpMarkovC_eigenvalue_and_tv_of_rowL1`)**:
If `∀ x, ∑_y |m · A_m(k)[x, y] - 2^k| ≤ C`, then:
1. For EVERY eigenvalue `lam ∈ ℂ` of `P_m` on `1^⊥`, `‖lam‖ ^ k ≤ C / (m · 2^k)`,
2. For EVERY starting residue `r : ZMod m`, `modTV m (modCompDist m k r) (modUnif m) ≤ C / (2 m · 2^k)`. -/
theorem modExpMarkovC_eigenvalue_and_tv_of_rowL1 {m inv2 k C : ℕ} [NeZero m]
    (hinv2 : (2 : ZMod m)⁻¹ = (inv2 : ZMod m))
    (hrowL1 : ∀ x : Fin m, ∑ y : Fin m,
      |(m : ℤ) * (modExpWalkMat m inv2 k x y : ℤ) - (2 : ℤ) ^ k| ≤ (C : ℤ)) :
    (∀ (lam : ℂ) (f : ZMod m → ℂ),
      (∑ y : ZMod m, f y = 0) → (∃ y : ZMod m, f y ≠ 0) →
      (modExpMarkovC m f = fun x => lam * f x) →
      ‖lam‖ ^ k ≤ (C : ℝ) / ((m : ℝ) * (2 : ℝ) ^ k)) ∧
    (∀ r : ZMod m,
      modTV m (modCompDist m k r) (modUnif m) ≤ (C : ℝ) / (2 * (m : ℝ) * (2 : ℝ) ^ k)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hrowR : ∀ x : Fin m,
      ∑ y : Fin m, |(((m : ℤ) * (modExpWalkMat m inv2 k x y : ℤ) - (2 : ℤ) ^ k : ℤ) : ℝ)| ≤ (C : ℝ) := by
    intro x
    have hcast :
        (((∑ y : Fin m, |(m : ℤ) * (modExpWalkMat m inv2 k x y : ℤ) - (2 : ℤ) ^ k| : ℤ) : ℝ)) ≤
        ((C : ℤ) : ℝ) := by exact_mod_cast hrowL1 x
    simpa [Int.cast_abs] using hcast
  constructor
  · intro lam f hmean hne heig
    have hiter : ∀ j : ℕ, modExpMarkovCIter m j f = fun x => lam ^ j * f x := by
      intro j
      induction j with
      | zero => funext x; simp [modExpMarkovCIter]
      | succ j ih =>
        funext x
        rw [modExpMarkovCIter_succ, ih, modExpMarkovC_smul, heig]
        ring
    have hmean_fin : ∑ y : Fin m, f (y.val : ZMod m) = 0 := by
      rw [← zmod_sum_eq_fin_sum]; exact hmean
    have huniv_ne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, NeZero.pos m⟩, Finset.mem_univ _⟩
    rcases Finset.exists_max_image (Finset.univ : Finset (Fin m))
      (fun x : Fin m => ‖f (x.val : ZMod m)‖) huniv_ne with ⟨x₀, _, hx₀_max⟩
    have hx₀_pos : 0 < ‖f (x₀.val : ZMod m)‖ := by
      rcases hne with ⟨y, hy⟩
      have hylt : y.val < m := ZMod.val_lt y
      have hge := hx₀_max ⟨y.val, hylt⟩ (Finset.mem_univ _)
      rw [ZMod.natCast_zmod_val y] at hge
      exact lt_of_lt_of_le (norm_pos_iff.mpr hy) hge
    have hcentered :
        modExpMarkovCIter m k f (x₀.val : ZMod m) =
        (((m : ℂ) * (2 : ℂ) ^ k)⁻¹) *
          ∑ y : Fin m,
            ((((m : ℤ) * (modExpWalkMat m inv2 k x₀ y : ℤ) - (2 : ℤ) ^ k : ℤ) : ℂ)) *
              f (y.val : ZMod m) := by
      rw [modExpMarkovCIter_eq_walkMat hinv2]
      have hsub :
          ∑ y : Fin m,
            ((((m : ℤ) * (modExpWalkMat m inv2 k x₀ y : ℤ) - (2 : ℤ) ^ k : ℤ) : ℂ)) *
              f (y.val : ZMod m) =
          (m : ℂ) * ∑ y : Fin m, (modExpWalkMat m inv2 k x₀ y : ℂ) * f (y.val : ZMod m) := by
        simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat,
          sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hmean_fin, mul_zero,
          sub_zero]
      rw [hsub]
      have h2ne : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
      field_simp
    have hlhs : ‖modExpMarkovCIter m k f (x₀.val : ZMod m)‖ =
        ‖lam‖ ^ k * ‖f (x₀.val : ZMod m)‖ := by
      rw [hiter k, norm_mul, norm_pow]
    have hbd :
        ‖lam‖ ^ k * ‖f (x₀.val : ZMod m)‖ ≤
          ((C : ℝ) / ((m : ℝ) * (2 : ℝ) ^ k)) * ‖f (x₀.val : ZMod m)‖ := by
      rw [← hlhs, hcentered, norm_mul, norm_inv, norm_mul, norm_pow]
      have hnorm_den : ‖(m : ℂ)‖ * ‖(2 : ℂ)‖ ^ k = (m : ℝ) * (2 : ℝ) ^ k := by
        rw [Complex.norm_natCast]
        have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [h2]
      rw [hnorm_den]
      have hsum_le :
          ‖∑ y : Fin m,
              ((((m : ℤ) * (modExpWalkMat m inv2 k x₀ y : ℤ) - (2 : ℤ) ^ k : ℤ) : ℂ)) *
                f (y.val : ZMod m)‖ ≤
          (C : ℝ) * ‖f (x₀.val : ZMod m)‖ := by
        calc ‖∑ y : Fin m,
                ((((m : ℤ) * (modExpWalkMat m inv2 k x₀ y : ℤ) - (2 : ℤ) ^ k : ℤ) : ℂ)) *
                  f (y.val : ZMod m)‖
            ≤ ∑ y : Fin m,
                |(((m : ℤ) * (modExpWalkMat m inv2 k x₀ y : ℤ) - (2 : ℤ) ^ k : ℤ) : ℝ)| *
                  ‖f (y.val : ZMod m)‖ := by
                calc _ ≤ ∑ y : Fin m,
                      ‖((((m : ℤ) * (modExpWalkMat m inv2 k x₀ y : ℤ) - (2 : ℤ) ^ k : ℤ) : ℂ)) *
                        f (y.val : ZMod m)‖ := norm_sum_le _ _
                  _ = _ := Finset.sum_congr rfl fun y _ => by
                        rw [norm_mul, Complex.norm_intCast]
          _ ≤ ∑ y : Fin m,
                |(((m : ℤ) * (modExpWalkMat m inv2 k x₀ y : ℤ) - (2 : ℤ) ^ k : ℤ) : ℝ)| *
                  ‖f (x₀.val : ZMod m)‖ :=
                Finset.sum_le_sum fun y _ =>
                  mul_le_mul_of_nonneg_left (hx₀_max y (Finset.mem_univ _)) (abs_nonneg _)
          _ = (∑ y : Fin m,
                |(((m : ℤ) * (modExpWalkMat m inv2 k x₀ y : ℤ) - (2 : ℤ) ^ k : ℤ) : ℝ)|) *
                ‖f (x₀.val : ZMod m)‖ := (Finset.sum_mul _ _ _).symm
          _ ≤ (C : ℝ) * ‖f (x₀.val : ZMod m)‖ :=
                mul_le_mul_of_nonneg_right (hrowR x₀) (le_of_lt hx₀_pos)
      calc ((m : ℝ) * (2 : ℝ) ^ k)⁻¹ *
            ‖∑ y : Fin m,
                ((((m : ℤ) * (modExpWalkMat m inv2 k x₀ y : ℤ) - (2 : ℤ) ^ k : ℤ) : ℂ)) *
                  f (y.val : ZMod m)‖
          ≤ ((m : ℝ) * (2 : ℝ) ^ k)⁻¹ * ((C : ℝ) * ‖f (x₀.val : ZMod m)‖) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = ((C : ℝ) / ((m : ℝ) * (2 : ℝ) ^ k)) * ‖f (x₀.val : ZMod m)‖ := by
              rw [div_eq_mul_inv]; ring
    exact le_of_mul_le_mul_right hbd hx₀_pos
  · intro r
    let rF : Fin m := ⟨r.val, ZMod.val_lt r⟩
    have hr_eq : (rF.val : ZMod m) = r := ZMod.natCast_zmod_val r
    unfold modTV
    rw [zmod_sum_eq_fin_sum]
    have hterm : ∀ y : Fin m,
        |modCompDist m k r (y.val : ZMod m) - modUnif m (y.val : ZMod m)| =
        |(((m : ℤ) * (modExpWalkMat m inv2 k rF y : ℤ) - (2 : ℤ) ^ k : ℤ) : ℝ)| /
          ((m : ℝ) * (2 : ℝ) ^ k) := by
      intro y
      rw [← hr_eq, modCompDist_eq_walkMat hinv2]
      unfold modUnif
      have hdiff :
          (modExpWalkMat m inv2 k rF y : ℝ) / (2 : ℝ) ^ k - 1 / (m : ℝ) =
          (((m : ℤ) * (modExpWalkMat m inv2 k rF y : ℤ) - (2 : ℤ) ^ k : ℤ) : ℝ) /
            ((m : ℝ) * (2 : ℝ) ^ k) := by
        push_cast
        field_simp
      rw [hdiff, abs_div, abs_of_pos (mul_pos hm_pos h2k_pos)]
    simp only [hterm, ← Finset.sum_div]
    have hle := div_le_div_of_nonneg_right (hrowR rF) (le_of_lt (mul_pos hm_pos h2k_pos))
    calc (1 / 2 : ℝ) *
          ((∑ y : Fin m,
              |(((m : ℤ) * (modExpWalkMat m inv2 k rF y : ℤ) - (2 : ℤ) ^ k : ℤ) : ℝ)|) /
            ((m : ℝ) * (2 : ℝ) ^ k))
        ≤ (1 / 2 : ℝ) * ((C : ℝ) / ((m : ℝ) * (2 : ℝ) ^ k)) := by linarith
      _ = (C : ℝ) / (2 * (m : ℝ) * (2 : ℝ) ^ k) := by ring

/-! ### 4.5 Executable List-Matrix Squaring Bridge & Exact Rational Certificates (`m = 5, 7, 11, 13`) -/

/-- Entry lookup `(A.getD x []).getD y 0` on a `List (List ℕ)` matrix. -/
def modExpMatEntry (A : List (List ℕ)) (x y : ℕ) : ℕ :=
  (A.getD x []).getD y 0

/-- Exact 1-step walk-count matrix `A_m(1)` as `List (List ℕ)`. -/
def modExpWalkTable1 (m inv2 : ℕ) : List (List ℕ) :=
  (List.range m).map fun x =>
    (List.range m).map fun y =>
      (if (inv2 * x) % m = y then 1 else 0) +
      (if (inv2 * (3 * x + 1)) % m = y then 1 else 0)

/-- Exact `m × m` integer matrix squaring on `List (List ℕ)`. -/
def modExpMatSq (m : ℕ) (A : List (List ℕ)) : List (List ℕ) :=
  (List.range m).map fun x =>
    (List.range m).map fun y =>
      ((List.range m).map fun z => modExpMatEntry A x z * modExpMatEntry A z y).sum

private theorem list_range_map_getD {α : Type*} (m : ℕ) (f : ℕ → α) (d : α) {i : ℕ} (hi : i < m) :
    ((List.range m).map f).getD i d = f i := by
  have hlen : i < ((List.range m).map f).length := by simp [hi]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some,
      List.getElem_map, List.getElem_range]

private theorem list_range_map_sum_eq_fin_sum {m : ℕ} (g : ℕ → ℕ) :
    ((List.range m).map g).sum = ∑ z : Fin m, g z.val := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        ih, Fin.sum_univ_castSucc]
    rfl

private theorem modExpWalkTable1_entry {m inv2 : ℕ} [NeZero m] (x y : Fin m) :
    modExpMatEntry (modExpWalkTable1 m inv2) x.val y.val = modExpWalkMat m inv2 1 x y := by
  unfold modExpMatEntry modExpWalkTable1
  rw [list_range_map_getD m _ [] x.isLt, list_range_map_getD m _ 0 y.isLt]
  simp only [modExpWalkMat]
  have h0 : (⟨(inv2 * x.val) % m, Nat.mod_lt _ (NeZero.pos m)⟩ = y) ↔ (inv2 * x.val) % m = y.val :=
    ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
  have h1 : (⟨(inv2 * (3 * x.val + 1)) % m, Nat.mod_lt _ (NeZero.pos m)⟩ = y) ↔
      (inv2 * (3 * x.val + 1)) % m = y.val :=
    ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
  simp [h0, h1]

private theorem modExpMatSq_entry {m inv2 k : ℕ} [NeZero m] (A : List (List ℕ))
    (hA : ∀ x y : Fin m, modExpMatEntry A x.val y.val = modExpWalkMat m inv2 k x y) :
    ∀ x y : Fin m, modExpMatEntry (modExpMatSq m A) x.val y.val =
      modExpWalkMat m inv2 (k + k) x y := by
  intro x y
  unfold modExpMatEntry modExpMatSq
  rw [list_range_map_getD m _ [] x.isLt, list_range_map_getD m _ 0 y.isLt,
      list_range_map_sum_eq_fin_sum, modExpWalkMat_add]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [hA x z, hA z y]

private def certWalk5_2 : List (List ℕ) := [[2, 0, 0, 1, 1], [1, 2, 0, 0, 1], [0, 0, 2, 2, 0], [1, 0, 1, 1, 1], [0, 2, 1, 0, 1]]
private def certWalk5_4 : List (List ℕ) := [[5, 2, 2, 3, 4], [4, 6, 1, 1, 4], [2, 0, 6, 6, 2], [3, 2, 4, 4, 3], [2, 6, 3, 2, 3]]
private def certWalk5_8 : List (List ℕ) := [[54, 52, 48, 49, 53], [57, 70, 36, 36, 57], [44, 28, 70, 70, 44], [49, 44, 57, 57, 49], [52, 62, 45, 44, 53]]
private def certWalk7_2 : List (List ℕ) := [[1, 0, 1, 1, 1, 0, 0], [1, 1, 1, 1, 0, 0, 0], [1, 0, 1, 0, 2, 0, 0], [0, 2, 0, 0, 0, 0, 2], [1, 1, 0, 0, 0, 2, 0], [0, 0, 1, 1, 1, 0, 1], [0, 0, 0, 1, 0, 2, 1]]
private def certWalk7_4 : List (List ℕ) := [[3, 3, 2, 1, 3, 2, 2], [3, 3, 3, 2, 3, 0, 2], [4, 2, 2, 1, 3, 4, 0], [2, 2, 2, 4, 0, 4, 2], [2, 1, 4, 4, 3, 0, 2], [2, 3, 1, 1, 2, 4, 3], [0, 2, 2, 3, 2, 2, 5]]
private def certWalk7_8 : List (List ℕ) := [[38, 37, 39, 35, 41, 30, 36], [40, 35, 41, 38, 40, 30, 32], [42, 39, 36, 30, 41, 36, 32], [36, 40, 30, 34, 30, 48, 38], [39, 32, 39, 42, 34, 40, 30], [33, 39, 35, 34, 38, 34, 43], [28, 34, 36, 43, 32, 38, 45]]
private def certWalk11_2 : List (List ℕ) := [[1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0], [0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0], [0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0], [0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0], [0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0], [0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0], [1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1], [1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 1], [0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1]]
private def certWalk11_4 : List (List ℕ) := [[2, 2, 2, 1, 1, 1, 2, 1, 2, 2, 0], [1, 2, 1, 1, 1, 2, 1, 1, 2, 3, 1], [1, 1, 2, 1, 0, 2, 1, 1, 4, 1, 2], [3, 2, 2, 1, 1, 2, 1, 1, 0, 2, 1], [0, 2, 2, 2, 1, 3, 1, 2, 0, 1, 2], [2, 2, 2, 2, 0, 0, 4, 0, 0, 2, 2], [1, 1, 1, 3, 3, 0, 2, 2, 0, 1, 2], [2, 1, 1, 1, 1, 2, 1, 1, 4, 1, 1], [1, 1, 1, 3, 2, 2, 2, 1, 0, 1, 2], [1, 0, 0, 1, 4, 1, 1, 4, 2, 0, 2], [2, 2, 2, 0, 2, 1, 0, 2, 2, 2, 1]]
private def certWalk11_8 : List (List ℕ) := [[21, 21, 21, 26, 25, 23, 25, 24, 24, 22, 24], [22, 21, 20, 24, 27, 22, 25, 26, 22, 22, 25], [24, 22, 23, 26, 23, 22, 26, 20, 22, 23, 25], [24, 24, 24, 20, 21, 21, 25, 23, 28, 25, 21], [26, 25, 25, 20, 18, 22, 24, 20, 26, 26, 24], [24, 22, 22, 22, 30, 18, 20, 28, 24, 24, 22], [24, 25, 25, 21, 24, 27, 17, 26, 22, 23, 22], [23, 23, 23, 28, 23, 23, 28, 20, 18, 23, 24], [26, 26, 26, 22, 22, 22, 23, 23, 18, 25, 23], [22, 25, 25, 25, 21, 29, 21, 22, 22, 21, 23], [20, 22, 22, 22, 22, 27, 22, 24, 30, 22, 23]]
private def certWalk13_2 : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0], [0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0], [0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1], [1, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0], [1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1], [0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1]]
private def certWalk13_4 : List (List ℕ) := [[2, 1, 1, 0, 1, 1, 1, 1, 1, 2, 1, 2, 2], [1, 3, 1, 0, 0, 0, 1, 0, 2, 2, 2, 3, 1], [0, 1, 2, 0, 3, 2, 1, 2, 0, 2, 0, 1, 2], [2, 1, 2, 2, 1, 2, 0, 2, 2, 0, 1, 0, 1], [1, 2, 0, 0, 1, 1, 0, 1, 1, 2, 3, 3, 1], [2, 2, 1, 0, 0, 2, 1, 1, 2, 0, 3, 1, 1], [2, 2, 2, 4, 2, 0, 2, 0, 0, 0, 0, 2, 0], [1, 2, 1, 2, 2, 0, 2, 2, 0, 0, 1, 1, 2], [1, 0, 1, 0, 2, 1, 2, 2, 2, 3, 1, 1, 0], [1, 1, 1, 2, 1, 2, 1, 2, 0, 2, 1, 0, 2], [2, 1, 3, 2, 1, 0, 1, 1, 0, 0, 2, 1, 2], [1, 0, 1, 2, 0, 3, 1, 2, 2, 1, 1, 1, 1], [0, 0, 0, 2, 2, 2, 3, 0, 4, 2, 0, 0, 1]]
private def certWalk13_8 : List (List ℕ) := [[18, 17, 17, 20, 19, 22, 22, 19, 21, 23, 18, 19, 21], [18, 17, 21, 20, 16, 20, 21, 19, 21, 25, 18, 21, 19], [15, 23, 14, 18, 21, 22, 20, 19, 19, 21, 22, 21, 21], [20, 20, 20, 12, 22, 19, 19, 22, 21, 20, 21, 19, 21], [20, 18, 20, 20, 13, 20, 19, 20, 20, 20, 24, 20, 22], [22, 20, 23, 16, 18, 15, 22, 17, 20, 19, 22, 22, 20], [22, 22, 22, 20, 18, 22, 12, 20, 20, 18, 18, 24, 18], [19, 23, 19, 24, 21, 16, 20, 16, 21, 17, 18, 23, 19], [20, 20, 19, 22, 22, 18, 20, 23, 11, 21, 20, 20, 20], [20, 22, 19, 22, 20, 20, 20, 19, 20, 16, 20, 16, 22], [18, 18, 23, 20, 24, 20, 19, 19, 19, 19, 15, 19, 23], [22, 18, 21, 20, 20, 22, 21, 23, 21, 15, 20, 14, 19], [22, 18, 18, 22, 22, 20, 21, 20, 22, 22, 20, 18, 11]]

private theorem certWalk_entries {m inv2 : ℕ} [NeZero m]
    (A2 A4 A8 : List (List ℕ))
    (h2 : modExpMatSq m (modExpWalkTable1 m inv2) = A2)
    (h4 : modExpMatSq m A2 = A4)
    (h8 : modExpMatSq m A4 = A8) :
    (∀ x y : Fin m, modExpMatEntry A2 x.val y.val = modExpWalkMat m inv2 2 x y) ∧
    (∀ x y : Fin m, modExpMatEntry A4 x.val y.val = modExpWalkMat m inv2 4 x y) ∧
    (∀ x y : Fin m, modExpMatEntry A8 x.val y.val = modExpWalkMat m inv2 8 x y) := by
  have he2 : ∀ x y : Fin m, modExpMatEntry A2 x.val y.val = modExpWalkMat m inv2 2 x y := by
    rw [← h2]; exact modExpMatSq_entry (modExpWalkTable1 m inv2) modExpWalkTable1_entry
  have he4 : ∀ x y : Fin m, modExpMatEntry A4 x.val y.val = modExpWalkMat m inv2 4 x y := by
    rw [← h4]; exact modExpMatSq_entry A2 he2
  have he8 : ∀ x y : Fin m, modExpMatEntry A8 x.val y.val = modExpWalkMat m inv2 8 x y := by
    rw [← h8]; exact modExpMatSq_entry A4 he4
  exact ⟨he2, he4, he8⟩

private theorem norm_lt_of_pow_le_lt {x r : ℝ} {k : ℕ} (hr : 0 ≤ r)
    (hpow : x ^ k < r ^ k) : x < r := by
  by_contra hge
  have hle : r ≤ x := le_of_not_gt hge
  have hpow_ge : r ^ k ≤ x ^ k := pow_le_pow_left₀ hr hle k
  linarith

/-- **Certified Sharp Contraction for `m = 5` (`modExpCert_m5`)**:
1. `‖P_5^2|_{1^⊥}‖_2^2 ≤ 7 / 8` (strictly sharper than universal Poincaré `15 / 16`!),
2. `‖P_5^8|_{1^⊥}‖_2^2 ≤ 1299 / 32768` (`< 1 / 25`),
3. `∀ r : ZMod 5, modTV 5 (modCompDist 5 8 r) (modUnif 5) ≤ 47 / 320` (`< 1 / 4`). -/
theorem modExpCert_m5 :
    (∀ f : ZMod 5 → ℂ, ∑ y : ZMod 5, f y = 0 →
      ∑ x : ZMod 5, ‖modExpMarkovCIter 5 2 f x‖ ^ 2 ≤ (7 / 8 : ℝ) * ∑ y : ZMod 5, ‖f y‖ ^ 2) ∧
    (∀ f : ZMod 5 → ℂ, ∑ y : ZMod 5, f y = 0 →
      ∑ x : ZMod 5, ‖modExpMarkovCIter 5 8 f x‖ ^ 2 ≤ (1299 / 32768 : ℝ) * ∑ y : ZMod 5, ‖f y‖ ^ 2) ∧
    (∀ r : ZMod 5, modTV 5 (modCompDist 5 8 r) (modUnif 5) ≤ 47 / 320) := by
  have hinv : (2 : ZMod 5)⁻¹ = (3 : ZMod 5) := inv_two_zmod_eq (by decide) (by decide)
  have ⟨he2, _, he8⟩ := certWalk_entries (m := 5) (inv2 := 3) certWalk5_2 certWalk5_4 certWalk5_8
    (by decide) (by decide) (by decide)
  have hfrob2 : ∑ x : Fin 5, ∑ y : Fin 5,
      ((5 : ℤ) * (modExpWalkMat 5 3 2 x y : ℤ) - (2 : ℤ) ^ 2) ^ 2 ≤ (350 : ℤ) := by
    simp only [← he2]; decide
  have hfrob8 : ∑ x : Fin 5, ∑ y : Fin 5,
      ((5 : ℤ) * (modExpWalkMat 5 3 8 x y : ℤ) - (2 : ℤ) ^ 8) ^ 2 ≤ (64950 : ℤ) := by
    simp only [← he8]; decide
  have hrow8 : ∀ x : Fin 5, ∑ y : Fin 5,
      |(5 : ℤ) * (modExpWalkMat 5 3 8 x y : ℤ) - (2 : ℤ) ^ 8| ≤ (376 : ℤ) := by
    simp only [← he8]; decide
  refine ⟨fun f hmean => ?_, fun f hmean => ?_, fun r => ?_⟩
  · have h := modExpMarkovCIter_l2_of_frobSq hinv hfrob2 hmean
    norm_num at h; exact h
  · have h := modExpMarkovCIter_l2_of_frobSq hinv hfrob8 hmean
    norm_num at h; exact h
  · have h := (modExpMarkovC_eigenvalue_and_tv_of_rowL1 hinv hrow8).2 r
    norm_num at h; exact h

/-- **Certified Sharp Contraction & Spectral-Radius Bound `ρ(P_7|_{1^⊥}) < 4 / 5` (`modExpCert_m7`)**:
1. `‖P_7^4|_{1^⊥}‖_2^2 ≤ 35 / 128` (`< 7 / 25`, over `3.4×` sharper than Poincaré!),
2. `‖P_7^8|_{1^⊥}‖_2^2 ≤ 15 / 1024` (`< 1 / 64`),
3. `∀ r : ZMod 7, modTV 7 (modCompDist 7 8 r) (modUnif 7) ≤ 57 / 896`,
4. `∀ lam ∈ Spec(P_7|_{1^⊥}), ‖lam‖ < 4 / 5`! -/
theorem modExpCert_m7 :
    (∀ f : ZMod 7 → ℂ, ∑ y : ZMod 7, f y = 0 →
      ∑ x : ZMod 7, ‖modExpMarkovCIter 7 4 f x‖ ^ 2 ≤ (35 / 128 : ℝ) * ∑ y : ZMod 7, ‖f y‖ ^ 2) ∧
    (∀ f : ZMod 7 → ℂ, ∑ y : ZMod 7, f y = 0 →
      ∑ x : ZMod 7, ‖modExpMarkovCIter 7 8 f x‖ ^ 2 ≤ (15 / 1024 : ℝ) * ∑ y : ZMod 7, ‖f y‖ ^ 2) ∧
    (∀ r : ZMod 7, modTV 7 (modCompDist 7 8 r) (modUnif 7) ≤ 57 / 896) ∧
    (∀ (lam : ℂ) (f : ZMod 7 → ℂ),
      (∑ y : ZMod 7, f y = 0) → (∃ y : ZMod 7, f y ≠ 0) →
      (modExpMarkovC 7 f = fun x => lam * f x) → ‖lam‖ < 4 / 5) := by
  have hinv : (2 : ZMod 7)⁻¹ = (4 : ZMod 7) := inv_two_zmod_eq (by decide) (by decide)
  have ⟨_, he4, he8⟩ := certWalk_entries (m := 7) (inv2 := 4) certWalk7_2 certWalk7_4 certWalk7_8
    (by decide) (by decide) (by decide)
  have hfrob4 : ∑ x : Fin 7, ∑ y : Fin 7,
      ((7 : ℤ) * (modExpWalkMat 7 4 4 x y : ℤ) - (2 : ℤ) ^ 4) ^ 2 ≤ (3430 : ℤ) := by
    simp only [← he4]; decide
  have hfrob8 : ∑ x : Fin 7, ∑ y : Fin 7,
      ((7 : ℤ) * (modExpWalkMat 7 4 8 x y : ℤ) - (2 : ℤ) ^ 8) ^ 2 ≤ (47040 : ℤ) := by
    simp only [← he8]; decide
  have hrow8 : ∀ x : Fin 7, ∑ y : Fin 7,
      |(7 : ℤ) * (modExpWalkMat 7 4 8 x y : ℤ) - (2 : ℤ) ^ 8| ≤ (228 : ℤ) := by
    simp only [← he8]; decide
  refine ⟨fun f hmean => ?_, fun f hmean => ?_, fun r => ?_, fun lam f hmean hne heig => ?_⟩
  · have h := modExpMarkovCIter_l2_of_frobSq hinv hfrob4 hmean
    norm_num at h; exact h
  · have h := modExpMarkovCIter_l2_of_frobSq hinv hfrob8 hmean
    norm_num at h; exact h
  · have h := (modExpMarkovC_eigenvalue_and_tv_of_rowL1 hinv hrow8).2 r
    norm_num at h; exact h
  · have h := (modExpMarkovC_eigenvalue_and_tv_of_rowL1 hinv hrow8).1 lam f hmean hne heig
    norm_num at h
    exact norm_lt_of_pow_le_lt (k := 8) (by norm_num) (lt_of_le_of_lt h (by norm_num))

/-- **Certified Sharp Contraction & Spectral-Radius Bound `ρ(P_{11}|_{1^⊥}) < 4 / 5` (`modExpCert_m11`)**:
1. `‖P_{11}^4|_{1^⊥}‖_2^2 ≤ 53 / 128` (`< 1 / 2`),
2. `‖P_{11}^8|_{1^⊥}‖_2^2 ≤ 91 / 8192` (`< 1 / 90`),
3. `∀ r : ZMod 11, modTV 11 (modCompDist 11 8 r) (modUnif 11) ≤ 75 / 1408`,
4. `∀ lam ∈ Spec(P_{11}|_{1^⊥}), ‖lam‖ < 4 / 5`! -/
theorem modExpCert_m11 :
    (∀ f : ZMod 11 → ℂ, ∑ y : ZMod 11, f y = 0 →
      ∑ x : ZMod 11, ‖modExpMarkovCIter 11 4 f x‖ ^ 2 ≤ (53 / 128 : ℝ) * ∑ y : ZMod 11, ‖f y‖ ^ 2) ∧
    (∀ f : ZMod 11 → ℂ, ∑ y : ZMod 11, f y = 0 →
      ∑ x : ZMod 11, ‖modExpMarkovCIter 11 8 f x‖ ^ 2 ≤ (91 / 8192 : ℝ) * ∑ y : ZMod 11, ‖f y‖ ^ 2) ∧
    (∀ r : ZMod 11, modTV 11 (modCompDist 11 8 r) (modUnif 11) ≤ 75 / 1408) ∧
    (∀ (lam : ℂ) (f : ZMod 11 → ℂ),
      (∑ y : ZMod 11, f y = 0) → (∃ y : ZMod 11, f y ≠ 0) →
      (modExpMarkovC 11 f = fun x => lam * f x) → ‖lam‖ < 4 / 5) := by
  have hinv : (2 : ZMod 11)⁻¹ = (6 : ZMod 11) := inv_two_zmod_eq (by decide) (by decide)
  have ⟨_, he4, he8⟩ := certWalk_entries (m := 11) (inv2 := 6) certWalk11_2 certWalk11_4 certWalk11_8
    (by decide) (by decide) (by decide)
  have hfrob4 : ∑ x : Fin 11, ∑ y : Fin 11,
      ((11 : ℤ) * (modExpWalkMat 11 6 4 x y : ℤ) - (2 : ℤ) ^ 4) ^ 2 ≤ (12826 : ℤ) := by
    simp only [← he4]; decide
  have hfrob8 : ∑ x : Fin 11, ∑ y : Fin 11,
      ((11 : ℤ) * (modExpWalkMat 11 6 8 x y : ℤ) - (2 : ℤ) ^ 8) ^ 2 ≤ (88088 : ℤ) := by
    simp only [← he8]; decide
  have hrow8 : ∀ x : Fin 11, ∑ y : Fin 11,
      |(11 : ℤ) * (modExpWalkMat 11 6 8 x y : ℤ) - (2 : ℤ) ^ 8| ≤ (300 : ℤ) := by
    simp only [← he8]; decide
  refine ⟨fun f hmean => ?_, fun f hmean => ?_, fun r => ?_, fun lam f hmean hne heig => ?_⟩
  · have h := modExpMarkovCIter_l2_of_frobSq hinv hfrob4 hmean
    norm_num at h; exact h
  · have h := modExpMarkovCIter_l2_of_frobSq hinv hfrob8 hmean
    norm_num at h; exact h
  · have h := (modExpMarkovC_eigenvalue_and_tv_of_rowL1 hinv hrow8).2 r
    norm_num at h; exact h
  · have h := (modExpMarkovC_eigenvalue_and_tv_of_rowL1 hinv hrow8).1 lam f hmean hne heig
    norm_num at h
    exact norm_lt_of_pow_le_lt (k := 8) (by norm_num) (lt_of_le_of_lt h (by norm_num))

/-- **Certified Sharp Contraction & Spectral-Radius Bound `ρ(P_{13}|_{1^⊥}) < 4 / 5` (`modExpCert_m13`)**:
1. `‖P_{13}^4|_{1^⊥}‖_2^2 ≤ 37 / 64` (`< 3 / 5`),
2. `‖P_{13}^8|_{1^⊥}‖_2^2 ≤ 517 / 32768` (`< 1 / 63`),
3. `∀ r : ZMod 13, modTV 13 (modCompDist 13 8 r) (modUnif 13) ≤ 47 / 832`,
4. `∀ lam ∈ Spec(P_{13}|_{1^⊥}), ‖lam‖ < 4 / 5`! -/
theorem modExpCert_m13 :
    (∀ f : ZMod 13 → ℂ, ∑ y : ZMod 13, f y = 0 →
      ∑ x : ZMod 13, ‖modExpMarkovCIter 13 4 f x‖ ^ 2 ≤ (37 / 64 : ℝ) * ∑ y : ZMod 13, ‖f y‖ ^ 2) ∧
    (∀ f : ZMod 13 → ℂ, ∑ y : ZMod 13, f y = 0 →
      ∑ x : ZMod 13, ‖modExpMarkovCIter 13 8 f x‖ ^ 2 ≤ (517 / 32768 : ℝ) * ∑ y : ZMod 13, ‖f y‖ ^ 2) ∧
    (∀ r : ZMod 13, modTV 13 (modCompDist 13 8 r) (modUnif 13) ≤ 47 / 832) ∧
    (∀ (lam : ℂ) (f : ZMod 13 → ℂ),
      (∑ y : ZMod 13, f y = 0) → (∃ y : ZMod 13, f y ≠ 0) →
      (modExpMarkovC 13 f = fun x => lam * f x) → ‖lam‖ < 4 / 5) := by
  have hinv : (2 : ZMod 13)⁻¹ = (7 : ZMod 13) := inv_two_zmod_eq (by decide) (by decide)
  have ⟨_, he4, he8⟩ := certWalk_entries (m := 13) (inv2 := 7) certWalk13_2 certWalk13_4 certWalk13_8
    (by decide) (by decide) (by decide)
  have hfrob4 : ∑ x : Fin 13, ∑ y : Fin 13,
      ((13 : ℤ) * (modExpWalkMat 13 7 4 x y : ℤ) - (2 : ℤ) ^ 4) ^ 2 ≤ (25012 : ℤ) := by
    simp only [← he4]; decide
  have hfrob8 : ∑ x : Fin 13, ∑ y : Fin 13,
      ((13 : ℤ) * (modExpWalkMat 13 7 8 x y : ℤ) - (2 : ℤ) ^ 8) ^ 2 ≤ (174746 : ℤ) := by
    simp only [← he8]; decide
  have hrow8 : ∀ x : Fin 13, ∑ y : Fin 13,
      |(13 : ℤ) * (modExpWalkMat 13 7 8 x y : ℤ) - (2 : ℤ) ^ 8| ≤ (376 : ℤ) := by
    simp only [← he8]; decide
  refine ⟨fun f hmean => ?_, fun f hmean => ?_, fun r => ?_, fun lam f hmean hne heig => ?_⟩
  · have h := modExpMarkovCIter_l2_of_frobSq hinv hfrob4 hmean
    norm_num at h; exact h
  · have h := modExpMarkovCIter_l2_of_frobSq hinv hfrob8 hmean
    norm_num at h; exact h
  · have h := (modExpMarkovC_eigenvalue_and_tv_of_rowL1 hinv hrow8).2 r
    norm_num at h; exact h
  · have h := (modExpMarkovC_eigenvalue_and_tv_of_rowL1 hinv hrow8).1 lam f hmean hne heig
    norm_num at h
    exact norm_lt_of_pow_le_lt (k := 8) (by norm_num) (lt_of_le_of_lt h (by norm_num))

end DualFourierWalkAndCertifiedBounds

/-! ## §5. Master Capstone Theorem -/

section MasterCapstone

/-- **Master Capstone (`collatz_modular_expander_and_fourier_walk_master`)**:
Unifies the complete graph-theoretic, non-normal operator, quotient spectral, and dual Fourier
walk theory of the `2`-regular Collatz Schreier digraph `G_m` (`Nat.Coprime m 6`):

1. **Part 1 — Digraph Structure, Girth, Short Cycles, & Diameters**:
   - Exact self-loops `{0, -1}` (girth `= 1`), exact shortest length-`≥ 2` directed cycle `{1, 2}`,
   - Universal logarithmic diameter lower bound `m + 1 ≤ 2^(d + 1)` & `Nat.clog 2 m - 1 ≤ d`,
   - Universal constructive diameter upper bound `diam(G_m) ≤ 2 (m - 1)`,
   - Exact certified diameters `diam(G_5) = 4`, `diam(G_7) = 5`, `diam(G_11) = 5`, `diam(G_13) = 6`.
2. **Part 2 — Exact Symmetrized Operators & Non-Normal Unit-Norm Collapse**:
   - Exact algebraic identities `P_m P_m^* = (1/2) I + (1/4) (U_{3x+1} + U_{3x+1}^{-1})` and
     `P_m^* P_m = (1/2) I + (1/4) (U_{3y+2⁻¹} + U_{3y+2⁻¹}^{-1})`,
   - Exact branch collapse `g_0(-2⁻¹) = g_1(-2⁻¹) = -4⁻¹` attaining `‖P_m|_{1^⊥}‖_2 = 1`,
   - Universal logarithmic TV mixing lower bound `1 - 2^k / m ≤ TV((P_m^*)^k δ_r, unif)`.
3. **Part 3 — Exact `m = 5` Golden-Ratio Spectrum & Quotient Spectral Inheritance**:
   - Exact `5 × 5` characteristic polynomial `λ (λ - 1) (λ - 1/2) (λ^2 + (1/2) λ - 1/4)`,
   - Exact spectral radius `ρ(P_5|_{1^⊥}) = (1 + √5) / 4 = φ / 2 > 1 / √2` (non-Ramanujan!),
   - Universal quotient spectral inheritance for ALL `d ∣ m`, yielding the exact real eigenvalue
     `-(1 + √5) / 4` on `1^⊥` for EVERY `m` with `Nat.Coprime m 6` and `5 ∣ m`.
4. **Part 4 — Exact Dual Fourier Walk, Sharp `→ 1` Cutoff, & Certified Contraction**:
   - Exact universal 1-step (`1/2`) and 2-step (`1/8 + (1/4) cos^2(π (4⁻¹ ξ) / m) ≤ 3/8`)
     Fourier Parseval laws across ALL `m ≥ 5, Nat.Coprime m 6, ξ ≠ 0`,
   - Sharp `→ 1` fixed-`k` non-normal `L^2` cutoff (`lim_{m → ∞} ‖P_m^k|_{1^⊥}‖_2 = 1`),
   - Certified exact rational contraction & spectral-radius bounds `ρ(P_m|_{1^⊥}) < 4 / 5`
     for `m = 7, 11, 13` (and `‖P_5^2|_{1^⊥}‖_2^2 ≤ 7/8` beating Poincaré). -/
theorem collatz_modular_expander_and_fourier_walk_master :
    -- (1) Digraph girth, 2-cycle, diameter bounds, and exact small-modulus diameters
    (∀ m : ℕ, 5 ≤ m → Nat.Coprime m 6 →
      (∀ x : ZMod m, modExpAdj m x x ↔ x = 0 ∨ x = -1) ∧
      ((1 : ZMod m) ≠ 2 ∧ modExpAdj m 1 2 ∧ modExpAdj m 2 1)) ∧
    (∀ m d : ℕ, 5 ≤ m → ∀ hm6 : Nat.Coprime m 6,
      letI : NeZero m := neZero_of_coprime_six hm6
      (modExpHasDiamLe m d → m + 1 ≤ 2 ^ (d + 1) ∧ Nat.clog 2 m - 1 ≤ d) ∧
      modExpHasDiamLe m (2 * (m - 1))) ∧
    ((modExpHasDiamLe 5 4 ∧ ¬ modExpHasDiamLe 5 3) ∧
     (modExpHasDiamLe 7 5 ∧ ¬ modExpHasDiamLe 7 4) ∧
     (modExpHasDiamLe 11 5 ∧ ¬ modExpHasDiamLe 11 4) ∧
     (modExpHasDiamLe 13 6 ∧ ¬ modExpHasDiamLe 13 5)) ∧
    -- (2) Symmetrized operator identities, exact 1-step collapse, and TV lower bound
    (∀ m : ℕ, 5 ≤ m → ∀ hm6 : Nat.Coprime m 6,
      letI : NeZero m := neZero_of_coprime_six hm6
      (∀ (f : ZMod m → ℂ) (x : ZMod m),
        modExpMarkovC m (modExpPushC m f) x =
          (1 / 2 : ℂ) * f x + (1 / 4 : ℂ) * (modExpShift3x1 m f x + modExpShift3x1Inv m f x)) ∧
      (modStep0 m (-(2 : ZMod m)⁻¹) = -(4 : ZMod m)⁻¹ ∧
       modStep1 m (-(2 : ZMod m)⁻¹) = -(4 : ZMod m)⁻¹) ∧
      (∀ (r : ZMod m) (k : ℕ), 1 - (2 : ℝ) ^ k / (m : ℝ) ≤ modTV m (modCompDist m k r) (modUnif m))) ∧
    -- (3) Exact m = 5 spectrum (ρ = φ/2 > 1/√2) and infinite 5 ∣ m non-Ramanujan inheritance
    ((∀ lam : ℂ, Matrix.det (lam • (1 : Matrix (Fin 5) (Fin 5) ℂ) - modExpMat5) =
        lam * (lam - 1) * (lam - 1 / 2) * (lam ^ 2 + (1 / 2 : ℂ) * lam - 1 / 4)) ∧
     (1 / Real.sqrt 2 < modExpGoldenHalf) ∧
     (∀ m : ℕ, ∀ hm6 : Nat.Coprime m 6, 5 ∣ m →
        letI : NeZero m := neZero_of_coprime_six hm6
        ∃ f : ZMod m → ℝ,
          (∑ x : ZMod m, f x = 0) ∧
          (0 < ∑ x : ZMod m, (f x) ^ 2) ∧
          (modCompMarkov m f = fun x => (-modExpGoldenHalf) * f x))) ∧
    -- (4) Exact universal 2-step Fourier Parseval, sharp → 1 non-normal cutoff, & certified bounds
    ((∀ m : ℕ, ∀ hm6 : Nat.Coprime m 6,
        letI : NeZero m := neZero_of_coprime_six hm6
        ∀ ξ : ZMod m, ξ ≠ 0 →
          (1 / (m : ℝ)) * ∑ x : ZMod m, ‖modExpMarkovCIter m 2 (modExpChar m ξ) x‖ ^ 2 =
            1 / 8 + (1 / 4 : ℝ) * (Real.cos (Real.pi * (((4 : ZMod m)⁻¹ * ξ).val : ℝ) / (m : ℝ))) ^ 2) ∧
     (∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε →
        ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ hm6 : Nat.Coprime m 6,
          letI : NeZero m := neZero_of_coprime_six hm6
          ∃ g : ZMod m → ℝ,
            (∑ x : ZMod m, g x = 0) ∧
            (0 < ∑ x : ZMod m, (g x) ^ 2) ∧
            ((1 - ε) * ∑ x : ZMod m, (g x) ^ 2 ≤
              ∑ x : ZMod m, ((modCompMarkov m)^[k] g x) ^ 2)) ∧
     (∀ (lam : ℂ) (f : ZMod 7 → ℂ),
        (∑ y : ZMod 7, f y = 0) → (∃ y : ZMod 7, f y ≠ 0) →
        (modExpMarkovC 7 f = fun x => lam * f x) → ‖lam‖ < 4 / 5) ∧
     (∀ (lam : ℂ) (f : ZMod 11 → ℂ),
        (∑ y : ZMod 11, f y = 0) → (∃ y : ZMod 11, f y ≠ 0) →
        (modExpMarkovC 11 f = fun x => lam * f x) → ‖lam‖ < 4 / 5) ∧
     (∀ (lam : ℂ) (f : ZMod 13 → ℂ),
        (∑ y : ZMod 13, f y = 0) → (∃ y : ZMod 13, f y ≠ 0) →
        (modExpMarkovC 13 f = fun x => lam * f x) → ‖lam‖ < 4 / 5)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm5 hm6
    exact ⟨modExpAdj_self_iff hm6, modExpDigraph_twoCycle_one_two hm5 hm6⟩
  · intro m d hm5 hm6
    have : NeZero m := neZero_of_coprime_six hm6
    refine ⟨fun hdiam => ?_, (modExpDigraph_diam_upper_bound hm6).2⟩
    have hlb := modExpDigraph_diam_lower_bound hm5 hdiam
    exact ⟨hlb.1, hlb.2.1⟩
  · exact ⟨modExpDigraph_diam_5, modExpDigraph_diam_7, modExpDigraph_diam_11, modExpDigraph_diam_13⟩
  · intro m hm5 hm6
    have : NeZero m := neZero_of_coprime_six hm6
    have hcol := modExp_collapse_at_neg_inv_two hm6
    exact ⟨modExpMarkovC_comp_adj hm6, ⟨hcol.1, hcol.2.1⟩, fun r k => modCompMarkov_tv_lower_bound r k⟩
  · refine ⟨modExpMat5_charpoly_det, modExpGoldenHalf_gt_ramanujan, fun m hm6 h5 => ?_⟩
    have : NeZero m := neZero_of_coprime_six hm6
    rcases modExp_five_dvd_non_ramanujan hm6 h5 with ⟨f, hmean, hpos, heig, _, _⟩
    exact ⟨f, hmean, hpos, heig⟩
  · refine ⟨fun m hm6 ξ hξ => ?_, fun k hk ε hε => modCompMarkov_fixed_k_l2_cutoff_to_one k hk hε,
      modExpCert_m7.2.2.2, modExpCert_m11.2.2.2, modExpCert_m13.2.2.2⟩
    have : NeZero m := neZero_of_coprime_six hm6
    exact modExpMarkovCIter_twoStep_char_l2 hm6 hξ

end MasterCapstone

end

