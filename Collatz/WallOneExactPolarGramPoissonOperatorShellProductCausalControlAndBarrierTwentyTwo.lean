module

public import Collatz.LogDensity
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase 25 Pillar 1 Wave 18: Exact Polar/Gram–Poisson Operator Theorem, Multiplicative Shell-`L^2`
Poisson Product, Tao `syrMeasure` Bridge, Controlled `(5, 2)` vs `(5, 3)` Causal Collision Theorem,
Formal Barrier #22 (Rearrangement-Invariant Blindness), and Exact Asymptotic Cycle Orthogonality

This standalone module (`HEAD`-compatible, pure Wall-1 operator & harmonic analysis theory)
proves five interconnected unconditional theorems:

1. **Exact Polar/Gram–Poisson Operator Theorem & Tao `syrMeasure` Bridge (`[KP1A]`)**:
   - On `L^2(ZMod (m^N))` for EVERY `m ≥ 2`, coprime `g`, `L ≥ 1` with `ord_m(g) = L`, `p ∈ (0, 1)`,
     `v_min ≥ 0`, and `N ≥ 0`:
     * Exact unitary left-shift factorization: `ℒ_{v_min} = U_{g^{v_min}} ℒ_0`;
     * Exact `v_min`-independent Gram–Poisson operator identity:
       `(1 / m) ℒ_{v_min}^* ℒ_{v_min} = Λ_m(p) · P_{q^L}(T_{g^L})`;
     * Exact universal singular-value enclosure:
       `Λ_m(p) (1 - q^L)/(1 + q^L) E[f^2] ≤ E[(ℒ_{v_min} f)^2] ≤ Λ_m(p) (1 + q^L)/(1 - q^L) E[f^2]`
       (specializing to `[3/5, 5/3]` for Collatz `(3, 2)` and `[65/97, 97/65]` for `(5, 2)`/`(5, 3)`);
     * Exact martingale shell lifting `δ_{N+1} = ℒ_{v_min} δ_N`, Pythagorean variance decomposition
       `E[h_{N+1}^2] = E[h_N^2] + shellL2(N+1)`, and the **Exact Multiplicative Shell-`L^2` Poisson
       Product Formula** over the discrete `T_{g^L}`-cycle spectral measure on `S^1`;
     * **Exact Bridge to Tao's `Collatz.LogDensity.syrMeasure`**: projectivity and exact identity
       `∀ N u, iterDensity 3 2 2 (1/2) 1 N u = 3^N * syrMeasure N u`, transferring all of the above
       directly onto `Collatz.LogDensity.syrMeasure`!
2. **Controlled `(5, 2)` vs `(5, 3)` `L = 4` Causal Collision Theorem (`[KP1B]`)**:
   - Both `(5, 2)` and `(5, 3)` share identical `m = 5`, `L = 4`, `p_2 = 1/3`, `q = 2/3`, `q^L = 16/81`,
     `Λ_5(1/3) = 1`, and singular-value enclosure `[65/97, 97/65]`.
   - Exact `3`-adic injectivity proves `(5, 3)` is `L = 4`-collision-free for EVERY `v_min ≥ 0`
     (including `SHIFT` `v_min = 0`!), yielding strict `L^2` and sub-`L^2` contraction `< 1`.
   - Meanwhile `(5, 2)` is `2`-adically injective for `TRUE` (`v_min ≥ 1`, `< 1`) yet exhibits the
     exact `L = 4` collision `W(0, 0, 5, 0) = W(1, 0, 0, 4) = 187` at `SHIFT` (`v_min = 0`), forcing
     `boxL2Trunc 5 2 0 4 V (1/3) > 1` for all sufficiently large `V`.
3. **Formal Barrier #22 (Rearrangement-Invariant / Porter-Thomas Blindness) & Quantitative `S^1`
   Poisson–TV / Peak-Cone Equivalence (`[KN1]` + `[KM1]`)**:
   - Proves that NO rearrangement-invariant functional of the spectral weights `p` (IPR, Shannon
     entropy deficit, `L^q` norms, `‖p‖_∞`) can separate `∑ P_r p > 1` from `∑ P_r p < 1`, AND
     constructs explicit strict reversal witnesses where the strictly flatter distribution explodes
     (`> 1`) while the strictly spikier distribution contracts (`< 1`).
   - Proves exact Poisson–TV control `|∑ P_r p - P̄_n(r)| ≤ (4 r / (1 - r^2)) TV(p, Unif)`
     (`(16/15) TV` at `r = 1/4`) and exact peak-cone necessity/sufficiency on `{cos θ > r}`.
4. **Exact All-Lag Neumann Expansion, Martingale `R_k` Telescoping, & Asymptotic `T_{g^L}`-Cycle
   Orthogonality Reduction (`[KO1]` + `[KJ1A]`)**:
   - Exact `K`-step operator error bound `|shellL2(N+1)/(Λ shellL2(N)) - (1 + 2 ∑_{k=1}^K r^k C_k(N))| ≤ 2 r^{K+1}/(1 - r)`,
   - Exact tangent/secant `C_1(N)` shell-ratio inequalities forcing growth (`C_1 > r`) and decay (`C_1 < -r`),
   - Exact all-lag martingale telescoping `R_k(N) = 1 + ∑_{j=1}^N shellL2(j) C_k(j)`,
   - Unconditional `O(1/N)` orthogonality, Cesàro orthogonality (`C_k → 0 ⇒ ρ_k → 0`), and
     weak-* equidistribution (`∀ k ≥ 1, C_k → 0 ⇒ shellL2(N+1)/shellL2(N) → 1`).
5. **Master Capstone** uniting all four pillars.
-/

@[expose] public section

namespace WallOneExactPolarGramPoissonOperatorShellProductCausalControlAndBarrierTwentyTwo

open scoped BigOperators

/-!
## Section 1: Exact Polar/Gram–Poisson Operator Theorem, Multiplicative Shell-`L^2`
Poisson Product, and Exact Bridge to Tao's `Collatz.LogDensity.syrMeasure` (`[KP1A]`)
-/

/-- The critical `L^2` scaling factor `Λ_m(p) = m p / (2 - p)`. -/
noncomputable def lamMAdic (m : ℕ) (p : ℝ) : ℝ :=
  (m : ℝ) * p / (2 - p)

/-- The `S^1` Poisson kernel `P_r(θ) = (1 - r^2) / (1 - 2 r cos θ + r^2)`. -/
noncomputable def poissonKernel (r θ : ℝ) : ℝ :=
  (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2)

/-- Exact finite-permutation resolvent `(I - r T_e)^{-1} f` on any finite type `α`,
defined via the finite period `D = orderOf e ≥ 1`. -/
noncomputable def permResolvent {α : Type*} [Fintype α] (e : Equiv.Perm α) (r : ℝ)
    (f : α → ℝ) (x : α) : ℝ :=
  (1 - r ^ orderOf e)⁻¹ * ∑ k : Fin (orderOf e), r ^ k.val * f ((e^[k.val]) x)

/-- Exact finite-permutation Poisson operator `P_r(T_e) = G_e + G_{e⁻¹} - I`. -/
noncomputable def permPoisson {α : Type*} [Fintype α] (e : Equiv.Perm α) (r : ℝ)
    (f : α → ℝ) (x : α) : ℝ :=
  permResolvent e r f x + permResolvent e⁻¹ r f x - f x

/-- Discrete Fourier transform on `ZMod d` for `d ≥ 1`. -/
noncomputable def zmodDFT (d : ℕ) [NeZero d] (f : ZMod d → ℝ) (k : ZMod d) : ℂ :=
  ∑ j : ZMod d,
    (f j : ℂ) * Complex.exp (-(2 * Real.pi * (j.val : ℝ) * (k.val : ℝ) / (d : ℝ)) * Complex.I)

/-- Cyclic unit shift `x ↦ x + 1` on `ZMod d`. -/
def zmodShift (d : ℕ) : Equiv.Perm (ZMod d) :=
  Equiv.addRight (1 : ZMod d)

private def mulUnitPerm {R : Type*} [CommRing R] (u : Rˣ) : Equiv.Perm R where
  toFun := fun x => (u : R) * x
  invFun := fun y => ((u⁻¹ : Rˣ) : R) * y
  left_inv := fun x => by
    dsimp only
    rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  right_inv := fun y => by
    dsimp only
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

/-- Exact `m`-adic affine map `y ↦ g^L y + (g^L - 1) / m` on `ZMod (m^N)`.
When `Nat.Coprime g m`, multiplication by `g^L` is a unit, so this is a permutation. -/
noncomputable def affinePerm (m g L N : ℕ) (hcop : Nat.Coprime g m) : Equiv.Perm (ZMod (m ^ N)) :=
  let hcopPow : Nat.Coprime (g ^ L) (m ^ N) := (hcop.pow_left L).pow_right N
  let hu : IsUnit ((g ^ L : ℕ) : ZMod (m ^ N)) :=
    (ZMod.isUnit_iff_coprime (g ^ L) (m ^ N)).mpr hcopPow
  let u := hu.unit
  { toFun := fun y => (u : ZMod (m ^ N)) * y + (((g ^ L - 1) / m : ℕ) : ZMod (m ^ N))
    invFun := fun z => (u⁻¹ : ZMod (m ^ N)) * (z - (((g ^ L - 1) / m : ℕ) : ZMod (m ^ N)))
    left_inv := fun y => by
      simp
    right_inv := fun z => by
      simp }

/-- Exact `1`-step transfer/lifting operator `ℒ_{v_min} : (ZMod (m^N) → ℝ) → (ZMod (m^{N+1}) → ℝ)`. -/
noncomputable def liftOp (m g L : ℕ) [NeZero m] (hcop : Nat.Coprime g m) (p : ℝ) (v_min N : ℕ)
    (f : ZMod (m ^ N) → ℝ) (u : ZMod (m ^ (N + 1))) : ℝ :=
  ∑ j : Fin L,
    if ((g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * u).val % m = 1 then
      (m : ℝ) * p * (1 - p) ^ j.val *
        permResolvent (affinePerm m g L N hcop) ((1 - p) ^ L) f
          ((((g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * u).val / m : ℕ) : ZMod (m ^ N))
    else 0

/-- Canonical ring projection `ZMod (m^{N+1}) →+* ZMod (m^N)`. -/
def zmodProj (m N : ℕ) : ZMod (m ^ (N + 1)) →+* ZMod (m ^ N) :=
  ZMod.castHom (by rw [pow_succ]; exact dvd_mul_right (m ^ N) m) (ZMod (m ^ N))

/-- Pullback of a level-`N` function to level `N + 1`. -/
def pullLevel (m N : ℕ) (f : ZMod (m ^ N) → ℝ) (u : ZMod (m ^ (N + 1))) : ℝ :=
  f (zmodProj m N u)

/-- Conditional expectation `E[f | ℱ_N]` along fibers of `zmodProj m N`. -/
noncomputable def fiberAvg (m N : ℕ) [NeZero m] (f : ZMod (m ^ (N + 1)) → ℝ) (x : ZMod (m ^ N)) : ℝ :=
  (m : ℝ)⁻¹ * ∑ u ∈ Finset.univ.filter (fun u : ZMod (m ^ (N + 1)) => zmodProj m N u = x), f u

/-- Iterated `m`-adic Syracuse density `h_0 ≡ 1`, `h_{N+1} = ℒ_{v_min} h_N`. -/
noncomputable def iterDensity (m g L : ℕ) [NeZero m] (hcop : Nat.Coprime g m) (p : ℝ) (v_min : ℕ) :
    (N : ℕ) → ZMod (m ^ N) → ℝ
  | 0 => fun _ => 1
  | N + 1 => liftOp m g L hcop p v_min N (iterDensity m g L hcop p v_min N)

/-- Martingale shell increment `δ_{N+1} = h_{N+1} - pull h_N` (`δ_0 ≡ 0`). -/
noncomputable def shellIncrement (m g L : ℕ) [NeZero m] (hcop : Nat.Coprime g m) (p : ℝ) (v_min : ℕ) :
    (N : ℕ) → ZMod (m ^ N) → ℝ
  | 0 => fun _ => 0
  | N + 1 => fun u =>
      iterDensity m g L hcop p v_min (N + 1) u -
        pullLevel m N (iterDensity m g L hcop p v_min N) u

/-- Normalized `L^2` expectation `(1 / m^N) ∑_u (f u)^2` on `ZMod (m^N)`. -/
noncomputable def expSq {m N : ℕ} [NeZero m] (f : ZMod (m ^ N) → ℝ) : ℝ :=
  ((m ^ N : ℕ) : ℝ)⁻¹ * ∑ u : ZMod (m ^ N), (f u) ^ 2

/-- Shell `L^2` energy `shellL2(N) = E[δ_N^2]`. -/
noncomputable def shellL2 (m g L : ℕ) [NeZero m] (hcop : Nat.Coprime g m) (p : ℝ) (v_min N : ℕ) : ℝ :=
  expSq (shellIncrement m g L hcop p v_min N)

/-- Lag-`k` `T_{g^L}`-cycle autocorrelation `R_k(N) = E[h_N · (h_N ∘ T^k)]`. -/
noncomputable def lagCorrH (m g L : ℕ) [NeZero m] (hcop : Nat.Coprime g m) (p : ℝ) (v_min N k : ℕ) : ℝ :=
  ((m ^ N : ℕ) : ℝ)⁻¹ *
    ∑ y : ZMod (m ^ N),
      iterDensity m g L hcop p v_min N y *
        iterDensity m g L hcop p v_min N (((affinePerm m g L N hcop)^[k]) y)

/-- Normalized lag-`k` shell cosine correlation `C_k(N) = E[δ_N · (δ_N ∘ T^k)] / shellL2(N)`. -/
noncomputable def shellLagCos (m g L : ℕ) [NeZero m] (hcop : Nat.Coprime g m) (p : ℝ) (v_min N k : ℕ) : ℝ :=
  (((m ^ N : ℕ) : ℝ)⁻¹ *
      ∑ y : ZMod (m ^ N),
        shellIncrement m g L hcop p v_min N y *
          shellIncrement m g L hcop p v_min N (((affinePerm m g L N hcop)^[k]) y)) /
    shellL2 m g L hcop p v_min N

/-- Orthogonality ratio `ρ_k(N) = R_k(N) / E[h_N^2]`. -/
noncomputable def orthRatio (m g L : ℕ) [NeZero m] (hcop : Nat.Coprime g m) (p : ℝ) (v_min N k : ℕ) : ℝ :=
  lagCorrH m g L hcop p v_min N k / expSq (iterDensity m g L hcop p v_min N)

/-!
### Section 1A: Abstract Finite-Permutation Resolvent, Poisson Operator, & Cycle Parseval
-/

private lemma perm_iterate_orderOf {α : Type*} [Fintype α] (e : Equiv.Perm α) (x : α) :
    (e^[orderOf e]) x = x := by
  have h1 : e ^ orderOf e = 1 := pow_orderOf_eq_one e
  have h2 : ∀ n (y : α), (e ^ n) y = (e^[n]) y := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih =>
      intro y
      rw [pow_succ', Function.iterate_succ_apply']
      exact congrArg e (ih y)
  rw [← h2, h1]
  rfl

private lemma perm_orderOf_pos {α : Type*} [Fintype α] (e : Equiv.Perm α) :
    0 < orderOf e :=
  orderOf_pos e

private lemma one_sub_pow_ne_zero_of_abs_lt_one {r : ℝ} (hr : |r| < 1) {D : ℕ} (hD : 0 < D) :
    1 - r ^ D ≠ 0 := by
  have hlt : |r ^ D| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg r) hr (Nat.ne_of_gt hD)
  have hle := (abs_lt.mp hlt).2
  linarith

private lemma permResolvent_spec {α : Type*} [Fintype α] (e : Equiv.Perm α) {r : ℝ}
    (hr : |r| < 1) (f : α → ℝ) (x : α) :
    permResolvent e r f x - r * permResolvent e r f (e x) = f x := by
  unfold permResolvent
  set D := orderOf e with hD_def
  have hD : 0 < D := perm_orderOf_pos e
  have hne : 1 - r ^ D ≠ 0 := one_sub_pow_ne_zero_of_abs_lt_one hr hD
  have hshift : r * ∑ k : Fin D, r ^ k.val * f ((e^[k.val]) (e x)) =
      ∑ k : Fin D, r ^ (k.val + 1) * f ((e^[k.val + 1]) x) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Function.iterate_succ_apply, pow_succ']
    ring
  have htele :
      (∑ k : Fin D, r ^ k.val * f ((e^[k.val]) x)) -
        (∑ k : Fin D, r ^ (k.val + 1) * f ((e^[k.val + 1]) x)) =
      (1 - r ^ D) * f x := by
    have h1 : ∑ k : Fin D, r ^ k.val * f ((e^[k.val]) x) =
        ∑ k ∈ Finset.range D, r ^ k * f ((e^[k]) x) :=
      Fin.sum_univ_eq_sum_range (fun k => r ^ k * f ((e^[k]) x)) D
    have h2 : ∑ k : Fin D, r ^ (k.val + 1) * f ((e^[k.val + 1]) x) =
        ∑ k ∈ Finset.range D, r ^ (k + 1) * f ((e^[k + 1]) x) :=
      Fin.sum_univ_eq_sum_range (fun k => r ^ (k + 1) * f ((e^[k + 1]) x)) D
    rw [h1, h2]
    have hsub :
        (∑ k ∈ Finset.range D, r ^ k * f ((e^[k]) x)) -
          (∑ k ∈ Finset.range D, r ^ (k + 1) * f ((e^[k + 1]) x)) =
        r ^ 0 * f ((e^[0]) x) - r ^ D * f ((e^[D]) x) := by
      clear h1 h2 hshift hne hD hD_def hr
      induction D with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        linarith
    rw [hsub, pow_zero, one_mul, Function.iterate_zero_apply, hD_def, perm_iterate_orderOf]
    ring
  calc
    (1 - r ^ D)⁻¹ * (∑ k : Fin D, r ^ k.val * f ((e^[k.val]) x)) -
        r * ((1 - r ^ D)⁻¹ * ∑ k : Fin D, r ^ k.val * f ((e^[k.val]) (e x)))
        = (1 - r ^ D)⁻¹ *
            ((∑ k : Fin D, r ^ k.val * f ((e^[k.val]) x)) -
              r * ∑ k : Fin D, r ^ k.val * f ((e^[k.val]) (e x))) := by ring
    _ = (1 - r ^ D)⁻¹ * ((1 - r ^ D) * f x) := by rw [hshift, htele]
    _ = f x := inv_mul_cancel_left₀ hne (f x)

private lemma permResolvent_unique {α : Type*} [Fintype α] (e : Equiv.Perm α) {r : ℝ}
    (hr : |r| < 1) (f u : α → ℝ) (hu : ∀ x, u x - r * u (e x) = f x) :
    u = permResolvent e r f := by
  let w : α → ℝ := fun x => u x - permResolvent e r f x
  have hw : ∀ x, w x = r * w (e x) := by
    intro x
    have h1 := hu x
    have h2 := permResolvent_spec e hr f x
    dsimp only [w]
    linarith
  have hsum_eq : ∑ x : α, (w x) ^ 2 = r ^ 2 * ∑ x : α, (w x) ^ 2 := by
    calc
      ∑ x : α, (w x) ^ 2 = ∑ x : α, r ^ 2 * (w (e x)) ^ 2 := by
            apply Finset.sum_congr rfl; intro x _; rw [hw x]; ring
      _ = r ^ 2 * ∑ x : α, (w (e x)) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = r ^ 2 * ∑ x : α, (w x) ^ 2 := by rw [Equiv.sum_comp e (fun y => (w y) ^ 2)]
  have hr2 : 1 - r ^ 2 > 0 := by
    have h := abs_lt.mp hr
    nlinarith
  have hzero : ∑ x : α, (w x) ^ 2 = 0 := by
    have hmul : (1 - r ^ 2) * ∑ x : α, (w x) ^ 2 = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hr2)
  funext x
  have hsq : (w x) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg (w y))).mp hzero x (Finset.mem_univ x)
  have hwx : w x = 0 := sq_eq_zero_iff.mp hsq
  dsimp only [w] at hwx
  linarith

private lemma permResolvent_eq_of_period {α : Type*} [Fintype α] (e : Equiv.Perm α) {r : ℝ}
    (hr : |r| < 1) {P : ℕ} (hP : 0 < P) (hper : ∀ x, (e^[P]) x = x) (f : α → ℝ) (x : α) :
    permResolvent e r f x = (1 - r ^ P)⁻¹ * ∑ k : Fin P, r ^ k.val * f ((e^[k.val]) x) := by
  let u : α → ℝ := fun y => (1 - r ^ P)⁻¹ * ∑ k : Fin P, r ^ k.val * f ((e^[k.val]) y)
  have hu : ∀ y, u y - r * u (e y) = f y := by
    intro y
    dsimp only [u]
    have hne : 1 - r ^ P ≠ 0 := one_sub_pow_ne_zero_of_abs_lt_one hr hP
    have hshift : r * ∑ k : Fin P, r ^ k.val * f ((e^[k.val]) (e y)) =
        ∑ k : Fin P, r ^ (k.val + 1) * f ((e^[k.val + 1]) y) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Function.iterate_succ_apply, pow_succ']
      ring
    have htele :
        (∑ k : Fin P, r ^ k.val * f ((e^[k.val]) y)) -
          (∑ k : Fin P, r ^ (k.val + 1) * f ((e^[k.val + 1]) y)) =
        (1 - r ^ P) * f y := by
      have h1 : ∑ k : Fin P, r ^ k.val * f ((e^[k.val]) y) =
          ∑ k ∈ Finset.range P, r ^ k * f ((e^[k]) y) :=
        Fin.sum_univ_eq_sum_range (fun k => r ^ k * f ((e^[k]) y)) P
      have h2 : ∑ k : Fin P, r ^ (k.val + 1) * f ((e^[k.val + 1]) y) =
          ∑ k ∈ Finset.range P, r ^ (k + 1) * f ((e^[k + 1]) y) :=
        Fin.sum_univ_eq_sum_range (fun k => r ^ (k + 1) * f ((e^[k + 1]) y)) P
      rw [h1, h2]
      have hsub :
          (∑ k ∈ Finset.range P, r ^ k * f ((e^[k]) y)) -
            (∑ k ∈ Finset.range P, r ^ (k + 1) * f ((e^[k + 1]) y)) =
          r ^ 0 * f ((e^[0]) y) - r ^ P * f ((e^[P]) y) := by
        clear h1 h2 hshift hne hP hper hr
        induction P with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          linarith
      rw [hsub, pow_zero, one_mul, Function.iterate_zero_apply, hper y]
      ring
    calc
      (1 - r ^ P)⁻¹ * (∑ k : Fin P, r ^ k.val * f ((e^[k.val]) y)) -
          r * ((1 - r ^ P)⁻¹ * ∑ k : Fin P, r ^ k.val * f ((e^[k.val]) (e y)))
          = (1 - r ^ P)⁻¹ *
              ((∑ k : Fin P, r ^ k.val * f ((e^[k.val]) y)) -
                r * ∑ k : Fin P, r ^ k.val * f ((e^[k.val]) (e y))) := by ring
      _ = (1 - r ^ P)⁻¹ * ((1 - r ^ P) * f y) := by rw [hshift, htele]
      _ = f y := inv_mul_cancel_left₀ hne (f y)
  have heq := permResolvent_unique e hr f u hu
  exact (congrFun heq x).symm

private lemma permResolvent_adjoint {α : Type*} [Fintype α] (e : Equiv.Perm α) {r : ℝ}
    (hr : |r| < 1) (f g : α → ℝ) :
    ∑ x : α, f x * permResolvent e r g x = ∑ x : α, permResolvent e⁻¹ r f x * g x := by
  have hD : 0 < orderOf e := perm_orderOf_pos e
  have hper_inv : ∀ x : α, ((e.symm)^[orderOf e]) x = x := by
    intro x
    have h1 : (e⁻¹) ^ orderOf e = 1 := by rw [inv_pow, pow_orderOf_eq_one, inv_one]
    have h2 : ∀ n (y : α), ((e⁻¹) ^ n) y = ((e.symm)^[n]) y := by
      intro n
      induction n with
      | zero => intro y; rfl
      | succ n ih =>
        intro y
        rw [pow_succ', Function.iterate_succ_apply']
        exact congrArg e.symm (ih y)
    rw [← h2, h1]
    rfl
  have hinv_eq : ∀ x, permResolvent e⁻¹ r f x =
      (1 - r ^ orderOf e)⁻¹ * ∑ k : Fin (orderOf e), r ^ k.val * f (((e.symm)^[k.val]) x) :=
    fun x => permResolvent_eq_of_period e⁻¹ hr hD hper_inv f x
  have hbij : ∀ (k : ℕ), ∑ x : α, f x * g ((e^[k]) x) = ∑ x : α, f (((e.symm)^[k]) x) * g x := by
    intro k
    have hcomp : ∀ y : α, (e^[k]) (((e.symm)^[k]) y) = y := by
      induction k with
      | zero => intro y; rfl
      | succ k ih =>
        intro y
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, Equiv.apply_symm_apply]
    have hcomp' : ∀ y : α, ((e.symm)^[k]) ((e^[k]) y) = y := by
      clear hcomp
      induction k with
      | zero => intro y; rfl
      | succ k ih =>
        intro y
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, Equiv.symm_apply_apply]
    let ek : Equiv.Perm α :=
      { toFun := fun x => (e^[k]) x
        invFun := fun x => ((e.symm)^[k]) x
        left_inv := hcomp'
        right_inv := hcomp }
    calc
      ∑ x : α, f x * g ((e^[k]) x)
          = ∑ x : α, f (ek.symm (ek x)) * g (ek x) := by
            apply Finset.sum_congr rfl; intro x _; rw [ek.symm_apply_apply]; rfl
      _ = ∑ y : α, f (ek.symm y) * g y := Equiv.sum_comp ek (fun y => f (ek.symm y) * g y)
      _ = ∑ y : α, f (((e.symm)^[k]) y) * g y := rfl
  calc
    ∑ x : α, f x * permResolvent e r g x
        = (1 - r ^ orderOf e)⁻¹ *
            ∑ k : Fin (orderOf e), r ^ k.val * ∑ x : α, f x * g ((e^[k.val]) x) := by
          unfold permResolvent
          trans ∑ x : α, ∑ k : Fin (orderOf e),
              (1 - r ^ orderOf e)⁻¹ * (r ^ k.val * (f x * g ((e^[k.val]) x)))
          · apply Finset.sum_congr rfl; intro x _
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro k _; ring
          · rw [Finset.sum_comm]
            have h1 : ∀ k : Fin (orderOf e),
                ∑ x : α, (1 - r ^ orderOf e)⁻¹ * (r ^ k.val * (f x * g ((e^[k.val]) x))) =
                (1 - r ^ orderOf e)⁻¹ * (r ^ k.val * ∑ x : α, f x * g ((e^[k.val]) x)) := by
              intro k
              rw [← Finset.mul_sum, ← Finset.mul_sum]
            simp_rw [h1]
            rw [← Finset.mul_sum]
    _ = (1 - r ^ orderOf e)⁻¹ *
            ∑ k : Fin (orderOf e), r ^ k.val * ∑ x : α, f (((e.symm)^[k.val]) x) * g x := by
          congr 1
          apply Finset.sum_congr rfl
          intro k _
          rw [hbij k.val]
    _ = ∑ x : α, permResolvent e⁻¹ r f x * g x := by
          simp_rw [hinv_eq]
          rw [Finset.mul_sum]
          trans ∑ k : Fin (orderOf e), ∑ x : α,
              (1 - r ^ orderOf e)⁻¹ * (r ^ k.val * f (((e.symm)^[k.val]) x)) * g x
          · apply Finset.sum_congr rfl
            intro k _
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x _
            ring
          · rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro x _
            rw [← Finset.sum_mul, ← Finset.mul_sum]

private lemma permResolvent_gram_eq_permPoisson {α : Type*} [Fintype α] (e : Equiv.Perm α)
    {r : ℝ} (hr : |r| < 1) (f g : α → ℝ) :
    (1 - r ^ 2) * ∑ x : α, permResolvent e r f x * permResolvent e r g x =
      ∑ x : α, f x * permPoisson e r g x := by
  set u := permResolvent e r f
  set v := permResolvent e r g
  have hu : ∀ x, f x = u x - r * u (e x) := fun x => (permResolvent_spec e hr f x).symm
  have hv : ∀ x, g x = v x - r * v (e x) := fun x => (permResolvent_spec e hr g x).symm
  have h1 : ∑ x : α, f x * v x = ∑ x : α, u x * v x - r * ∑ x : α, u (e x) * v x := by
    calc
      ∑ x : α, f x * v x = ∑ x : α, (u x * v x - r * (u (e x) * v x)) := by
            apply Finset.sum_congr rfl; intro x _; rw [hu x]; ring
      _ = ∑ x : α, u x * v x - r * ∑ x : α, u (e x) * v x := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h2 : ∑ x : α, f x * permResolvent e⁻¹ r g x = ∑ x : α, u x * g x := by
    have hadj := permResolvent_adjoint e hr g f
    have hsym1 : ∑ x : α, f x * permResolvent e⁻¹ r g x = ∑ x : α, permResolvent e⁻¹ r g x * f x := by
      apply Finset.sum_congr rfl; intro x _; ring
    have hsym2 : ∑ x : α, g x * u x = ∑ x : α, u x * g x := by
      apply Finset.sum_congr rfl; intro x _; ring
    rw [hsym1, ← hadj, hsym2]
  have h2' : ∑ x : α, u x * g x = ∑ x : α, u x * v x - r * ∑ x : α, u x * v (e x) := by
    calc
      ∑ x : α, u x * g x = ∑ x : α, (u x * v x - r * (u x * v (e x))) := by
            apply Finset.sum_congr rfl; intro x _; rw [hv x]; ring
      _ = ∑ x : α, u x * v x - r * ∑ x : α, u x * v (e x) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h3 : ∑ x : α, f x * g x =
      ∑ x : α, u x * v x - r * ∑ x : α, u (e x) * v x -
        r * ∑ x : α, u x * v (e x) + r ^ 2 * ∑ x : α, u (e x) * v (e x) := by
    calc
      ∑ x : α, f x * g x =
          ∑ x : α, ((u x * v x - r * (u (e x) * v x) - r * (u x * v (e x))) +
            r ^ 2 * (u (e x) * v (e x))) := by
            apply Finset.sum_congr rfl; intro x _; rw [hu x, hv x]; ring
      _ = ∑ x : α, u x * v x - r * ∑ x : α, u (e x) * v x -
            r * ∑ x : α, u x * v (e x) + r ^ 2 * ∑ x : α, u (e x) * v (e x) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have he_sum : ∑ x : α, u (e x) * v (e x) = ∑ x : α, u x * v x :=
    Equiv.sum_comp e (fun y => u y * v y)
  have hP : ∑ x : α, f x * permPoisson e r g x =
      ∑ x : α, f x * v x + ∑ x : α, f x * permResolvent e⁻¹ r g x - ∑ x : α, f x * g x := by
    unfold permPoisson
    calc
      ∑ x : α, f x * (v x + permResolvent e⁻¹ r g x - g x)
          = ∑ x : α, (f x * v x + f x * permResolvent e⁻¹ r g x - f x * g x) := by
            apply Finset.sum_congr rfl; intro x _; ring
      _ = ∑ x : α, f x * v x + ∑ x : α, f x * permResolvent e⁻¹ r g x - ∑ x : α, f x * g x := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hP, h1, h2, h2', h3, he_sum]
  ring

private lemma permResolvent_norm_bounds {α : Type*} [Fintype α] (e : Equiv.Perm α)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (f : α → ℝ) :
    (1 - r) / (1 + r) * (∑ x : α, (f x) ^ 2) ≤
      (1 - r ^ 2) * (∑ x : α, (permResolvent e r f x) ^ 2) ∧
    (1 - r ^ 2) * (∑ x : α, (permResolvent e r f x) ^ 2) ≤
      (1 + r) / (1 - r) * (∑ x : α, (f x) ^ 2) := by
  have hr : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
  set u := permResolvent e r f
  have hu : ∀ x, f x = u x - r * u (e x) := fun x => (permResolvent_spec e hr f x).symm
  have hS_eq : ∑ x : α, (u (e x)) ^ 2 = ∑ x : α, (u x) ^ 2 :=
    Equiv.sum_comp e (fun y => (u y) ^ 2)
  have hcs : |∑ x : α, u x * u (e x)| ≤ ∑ x : α, (u x) ^ 2 := by
    have h1 : ∀ x : α, 2 * (u x * u (e x)) ≤ (u x) ^ 2 + (u (e x)) ^ 2 := fun x => by
      nlinarith [sq_nonneg (u x - u (e x))]
    have h2 : ∀ x : α, -(2 * (u x * u (e x))) ≤ (u x) ^ 2 + (u (e x)) ^ 2 := fun x => by
      nlinarith [sq_nonneg (u x + u (e x))]
    have hsum1 : 2 * ∑ x : α, u x * u (e x) ≤ ∑ x : α, (u x) ^ 2 + ∑ x : α, (u (e x)) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun x _ => h1 x)
    have hsum2 : -(2 * ∑ x : α, u x * u (e x)) ≤ ∑ x : α, (u x) ^ 2 + ∑ x : α, (u (e x)) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun x _ => h2 x)
    rw [hS_eq] at hsum1 hsum2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hfsq : ∑ x : α, (f x) ^ 2 =
      (1 + r ^ 2) * ∑ x : α, (u x) ^ 2 - 2 * r * ∑ x : α, u x * u (e x) := by
    calc
      ∑ x : α, (f x) ^ 2
          = ∑ x : α, ((u x) ^ 2 + r ^ 2 * (u (e x)) ^ 2 - 2 * r * (u x * u (e x))) := by
            apply Finset.sum_congr rfl; intro x _; rw [hu x]; ring
      _ = ∑ x : α, (u x) ^ 2 + r ^ 2 * ∑ x : α, (u (e x)) ^ 2 -
            2 * r * ∑ x : α, u x * u (e x) := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (1 + r ^ 2) * ∑ x : α, (u x) ^ 2 - 2 * r * ∑ x : α, u x * u (e x) := by
            rw [hS_eq]; ring
  have hcs_lo := (abs_le.mp hcs).1
  have hcs_hi := (abs_le.mp hcs).2
  have hlo_f : (1 - r) ^ 2 * ∑ x : α, (u x) ^ 2 ≤ ∑ x : α, (f x) ^ 2 := by
    rw [hfsq]; nlinarith
  have hhi_f : ∑ x : α, (f x) ^ 2 ≤ (1 + r) ^ 2 * ∑ x : α, (u x) ^ 2 := by
    rw [hfsq]; nlinarith
  have h1mr : 0 < 1 - r := by linarith
  have h1pr : 0 < 1 + r := by linarith
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ h1pr]
    have hfac : (1 - r ^ 2) * (∑ x : α, (u x) ^ 2) * (1 + r) =
        (1 - r) * ((1 + r) ^ 2 * ∑ x : α, (u x) ^ 2) := by ring
    rw [hfac]
    exact mul_le_mul_of_nonneg_left hhi_f (le_of_lt h1mr)
  · rw [div_mul_eq_mul_div, le_div_iff₀ h1mr]
    have hfac : (1 - r ^ 2) * (∑ x : α, (u x) ^ 2) * (1 - r) =
        (1 + r) * ((1 - r) ^ 2 * ∑ x : α, (u x) ^ 2) := by ring
    rw [hfac]
    exact mul_le_mul_of_nonneg_left hlo_f (le_of_lt h1pr)

private lemma permResolvent_neumann {α : Type*} [Fintype α] (e : Equiv.Perm α) {r : ℝ}
    (hr : |r| < 1) (f : α → ℝ) (K : ℕ) (x : α) :
    permResolvent e r f x =
      (∑ k ∈ Finset.range (K + 1), r ^ k * f ((e^[k]) x)) +
        r ^ (K + 1) * permResolvent e r f ((e^[K + 1]) x) := by
  induction K generalizing x with
  | zero =>
    change permResolvent e r f x =
      (∑ k ∈ Finset.range 1, r ^ k * f ((e^[k]) x)) + r ^ 1 * permResolvent e r f ((e^[1]) x)
    simp only [Finset.sum_range_one, pow_zero, one_mul, Function.iterate_zero_apply, pow_one,
      Function.iterate_one]
    have h := permResolvent_spec e hr f x
    linarith
  | succ K ih =>
    conv_rhs => rw [Finset.sum_range_succ]
    rw [ih x]
    have hstep := permResolvent_spec e hr f ((e^[K + 1]) x)
    have hiter : e ((e^[K + 1]) x) = (e^[K + 2]) x := (Function.iterate_succ_apply' e (K + 1) x).symm
    rw [hiter] at hstep
    have hG : permResolvent e r f ((e^[K + 1]) x) =
        f ((e^[K + 1]) x) + r * permResolvent e r f ((e^[K + 2]) x) := by linarith
    have hpow : r ^ (K + 1 + 1) = r ^ (K + 1) * r := pow_succ r (K + 1)
    rw [hG, hpow]
    ring

private lemma permResolvent_intertwine {α β : Type*} [Fintype α] [Fintype β]
    (eα : Equiv.Perm α) (eβ : Equiv.Perm β) (π : α → β)
    (hπ : ∀ x, π (eα x) = eβ (π x)) {r : ℝ} (hr : |r| < 1) (f : β → ℝ) (x : α) :
    permResolvent eα r (fun y => f (π y)) x = permResolvent eβ r f (π x) := by
  let u : α → ℝ := fun y => permResolvent eβ r f (π y)
  have hu : ∀ y, u y - r * u (eα y) = f (π y) := by
    intro y
    dsimp only [u]
    rw [hπ y]
    exact permResolvent_spec eβ hr f (π y)
  exact (congrFun (permResolvent_unique eα hr (fun y => f (π y)) u hu) x).symm

private lemma permResolvent_const {α : Type*} [Fintype α] (e : Equiv.Perm α) {r : ℝ}
    (hr : |r| < 1) (c : ℝ) (x : α) :
    permResolvent e r (fun _ => c) x = c / (1 - r) := by
  have h1mr : 1 - r ≠ 0 := by linarith [(abs_lt.mp hr).2]
  have hu : ∀ y : α, c / (1 - r) - r * (c / (1 - r)) = c := by
    intro _; field_simp [h1mr]
  exact (congrFun (permResolvent_unique e hr (fun _ => c) (fun _ => c / (1 - r)) hu) x).symm

private lemma permResolvent_sub {α : Type*} [Fintype α] (e : Equiv.Perm α) {r : ℝ}
    (hr : |r| < 1) (f g : α → ℝ) (x : α) :
    permResolvent e r (fun y => f y - g y) x = permResolvent e r f x - permResolvent e r g x := by
  let u : α → ℝ := fun y => permResolvent e r f y - permResolvent e r g y
  have hu : ∀ y, u y - r * u (e y) = f y - g y := by
    intro y
    have hf := permResolvent_spec e hr f y
    have hg := permResolvent_spec e hr g y
    dsimp only [u]
    linarith
  exact (congrFun (permResolvent_unique e hr (fun y => f y - g y) u hu) x).symm

/-!
### Section 1B: Exact Finite-Cycle Parseval–Poisson Formula on `ZMod d` and General Permutations
-/

private def zmodToFin (d : ℕ) [NeZero d] : Fin d ≃ ZMod d where
  toFun := fun k => (k.val : ZMod d)
  invFun := fun x => ⟨x.val, x.val_lt⟩
  left_inv := fun k => Fin.ext (by dsimp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt])
  right_inv := fun x => ZMod.natCast_zmod_val x

private lemma exp_zmod_phase_add (d : ℕ) [NeZero d] (a b : ℕ) (k : ZMod d) :
    Complex.exp (-(2 * Real.pi * (((a + b) % d : ℕ) : ℝ) * (k.val : ℝ) / (d : ℝ)) * Complex.I) =
      Complex.exp (-(2 * Real.pi * ((a : ℝ) + (b : ℝ)) * (k.val : ℝ) / (d : ℝ)) * Complex.I) := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  set q : ℕ := (a + b) / d
  set rem : ℕ := (a + b) % d
  have hmodC : ((a : ℂ) + (b : ℂ)) = (rem : ℂ) + (d : ℂ) * (q : ℂ) := by
    have hnat : a + b = rem + d * q := (Nat.mod_add_div (a + b) d).symm
    exact_mod_cast hnat
  set mZ : ℤ := -((q * k.val : ℕ) : ℤ)
  have hdiff :
      (-(2 * (Real.pi : ℂ) * (((a : ℝ) + (b : ℝ) : ℝ) : ℂ) * ((k.val : ℝ) : ℂ) / ((d : ℝ) : ℂ)) * Complex.I) =
      (-(2 * (Real.pi : ℂ) * ((rem : ℝ) : ℂ) * ((k.val : ℝ) : ℂ) / ((d : ℝ) : ℂ)) * Complex.I) +
        (mZ : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    dsimp only [mZ]
    push_cast
    rw [hmodC]
    field_simp [hdC]
    ring
  have h1 := Complex.exp_int_mul_two_pi_mul_I mZ
  rw [show (-(2 * Real.pi * ((a : ℝ) + (b : ℝ)) * (k.val : ℝ) / (d : ℝ)) * Complex.I : ℂ) =
      (-(2 * (Real.pi : ℂ) * (((a : ℝ) + (b : ℝ) : ℝ) : ℂ) * ((k.val : ℝ) : ℂ) / ((d : ℝ) : ℂ)) * Complex.I) by
      push_cast; rfl]
  rw [show (-(2 * Real.pi * (((a + b) % d : ℕ) : ℝ) * (k.val : ℝ) / (d : ℝ)) * Complex.I : ℂ) =
      (-(2 * (Real.pi : ℂ) * ((rem : ℝ) : ℂ) * ((k.val : ℝ) : ℂ) / ((d : ℝ) : ℂ)) * Complex.I) by
      push_cast; rfl]
  rw [hdiff, Complex.exp_add, h1, mul_one]

private lemma zmodDFT_shift (d : ℕ) [NeZero d] (f : ZMod d → ℝ) (k : ZMod d) :
    zmodDFT d (fun j => f (j + 1)) k =
      Complex.exp ((2 * Real.pi * (k.val : ℝ) / (d : ℝ)) * Complex.I) * zmodDFT d f k := by
  unfold zmodDFT
  rw [Finset.mul_sum]
  have hbij :
      ∑ j : ZMod d,
          (f (j + 1) : ℂ) *
            Complex.exp (-(2 * Real.pi * (j.val : ℝ) * (k.val : ℝ) / (d : ℝ)) * Complex.I) =
      ∑ y : ZMod d,
          (f y : ℂ) *
            Complex.exp (-(2 * Real.pi * ((y - 1).val : ℝ) * (k.val : ℝ) / (d : ℝ)) * Complex.I) := by
    let e := Equiv.addRight (1 : ZMod d)
    calc
      ∑ j : ZMod d,
          (f (j + 1) : ℂ) *
            Complex.exp (-(2 * Real.pi * (j.val : ℝ) * (k.val : ℝ) / (d : ℝ)) * Complex.I)
          = ∑ j : ZMod d,
              (f (e j) : ℂ) *
                Complex.exp (-(2 * Real.pi * ((e j - 1).val : ℝ) * (k.val : ℝ) / (d : ℝ)) * Complex.I) := by
            apply Finset.sum_congr rfl; intro j _
            have h1 : e j - 1 = j := by simp [e]
            rw [h1]; rfl
      _ = ∑ y : ZMod d,
              (f y : ℂ) *
                Complex.exp (-(2 * Real.pi * ((y - 1).val : ℝ) * (k.val : ℝ) / (d : ℝ)) * Complex.I) :=
            Equiv.sum_comp e (fun y => (f y : ℂ) *
              Complex.exp (-(2 * Real.pi * ((y - 1).val : ℝ) * (k.val : ℝ) / (d : ℝ)) * Complex.I))
  rw [hbij]
  apply Finset.sum_congr rfl
  intro y _
  have hval : (y - 1 + 1 : ZMod d) = y := sub_add_cancel y 1
  have hmod : (((y - 1).val + 1) % d) = y.val := by
    have h1 := ZMod.val_add (y - 1) 1
    rw [hval] at h1
    have h1val : (1 : ZMod d).val = 1 % d := by
      rw [← Nat.cast_one, ZMod.val_natCast]
    rw [h1val, Nat.add_mod_mod] at h1
    exact h1.symm
  have hexp := exp_zmod_phase_add d (y - 1).val 1 k
  rw [hmod] at hexp
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hcomb :
      Complex.exp ((2 * Real.pi * (k.val : ℝ) / (d : ℝ)) * Complex.I) *
        Complex.exp (-(2 * Real.pi * (y.val : ℝ) * (k.val : ℝ) / (d : ℝ)) * Complex.I) =
      Complex.exp (-(2 * Real.pi * ((y - 1).val : ℝ) * (k.val : ℝ) / (d : ℝ)) * Complex.I) := by
    rw [hexp, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp [hd]
    ring
  rw [← hcomb]
  ring

private lemma zmod_orthogonality (d : ℕ) [NeZero d] (j₁ j₂ : ZMod d) :
    ∑ k : ZMod d,
        Complex.exp (-(2 * Real.pi * (j₁.val : ℝ) * (k.val : ℝ) / (d : ℝ)) * Complex.I) *
        Complex.exp ((2 * Real.pi * (j₂.val : ℝ) * (k.val : ℝ) / (d : ℝ)) * Complex.I) =
      if j₁ = j₂ then (d : ℂ) else 0 := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  set ζ : ℂ := Complex.exp ((2 * Real.pi * (((j₂.val : ℤ) - (j₁.val : ℤ)) : ℝ) / (d : ℝ)) * Complex.I)
  have hterm : ∀ k : ZMod d,
      Complex.exp (-(2 * Real.pi * (j₁.val : ℝ) * (k.val : ℝ) / (d : ℝ)) * Complex.I) *
        Complex.exp ((2 * Real.pi * (j₂.val : ℝ) * (k.val : ℝ) / (d : ℝ)) * Complex.I) =
      ζ ^ k.val := by
    intro k
    rw [← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp [hd]
    ring
  have hsum : ∑ k : ZMod d, ζ ^ k.val = ∑ m ∈ Finset.range d, ζ ^ m := by
    have hbij : ∑ k : Fin d, ζ ^ k.val = ∑ k : ZMod d, ζ ^ k.val := by
      refine Fintype.sum_equiv (zmodToFin d) _ _ ?_
      intro k
      change ζ ^ k.val = ζ ^ ((k.val : ZMod d).val)
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt]
    rw [← hbij, Fin.sum_univ_eq_sum_range]
  simp_rw [hterm]
  rw [hsum]
  by_cases hj : j₁ = j₂
  · subst hj
    have hζ : ζ = 1 := by
      dsimp only [ζ]
      simp
    simp [hζ]
  · simp only [hj, ↓reduceIte]
    have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    have hζd : ζ ^ d = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have harg : (d : ℂ) * ((2 * Real.pi * (((j₂.val : ℤ) - (j₁.val : ℤ)) : ℝ) / (d : ℝ)) * Complex.I) =
          ((((j₂.val : ℤ) - (j₁.val : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hdC]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hζne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have hC_eq : (((2 * Real.pi * ((j₂.val : ℝ) - (j₁.val : ℝ)) / (d : ℝ)) : ℝ) : ℂ) * Complex.I =
          (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast at hn ⊢
        linear_combination hn
      have hR_eq : 2 * Real.pi * ((j₂.val : ℝ) - (j₁.val : ℝ)) / (d : ℝ) = (n : ℝ) * (2 * Real.pi) :=
        Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hC_eq)
      have hmul : ((j₂.val : ℝ) - (j₁.val : ℝ)) = (n : ℝ) * (d : ℝ) := by
        have h2pi : 2 * Real.pi ≠ 0 := by positivity
        have h3 : ((j₂.val : ℝ) - (j₁.val : ℝ)) / (d : ℝ) = (n : ℝ) := by
          apply mul_left_cancel₀ h2pi
          have hl : 2 * Real.pi * (((j₂.val : ℝ) - (j₁.val : ℝ)) / (d : ℝ)) =
              2 * Real.pi * ((j₂.val : ℝ) - (j₁.val : ℝ)) / (d : ℝ) := by ring
          rw [hl, hR_eq]; ring
        exact (div_eq_iff hd).mp h3
      have hint : (j₂.val : ℤ) - (j₁.val : ℤ) = n * (d : ℤ) := by exact_mod_cast hmul
      have hlt1 : (j₁.val : ℤ) < (d : ℤ) := by exact_mod_cast j₁.val_lt
      have hlt2 : (j₂.val : ℤ) < (d : ℤ) := by exact_mod_cast j₂.val_lt
      have h01 : (0 : ℤ) ≤ (j₁.val : ℤ) := by positivity
      have h02 : (0 : ℤ) ≤ (j₂.val : ℤ) := by positivity
      have hne_val : (j₂.val : ℤ) ≠ (j₁.val : ℤ) := by
        intro heq
        apply hj
        exact ZMod.val_injective d (by omega)
      have hn0 : n = 0 := by nlinarith
      rw [hn0, zero_mul] at hint
      exact hne_val (sub_eq_zero.mp hint)
    have hgeom : (ζ - 1) * ∑ m ∈ Finset.range d, ζ ^ m = ζ ^ d - 1 := by
      rw [mul_comm]; exact geom_sum_mul ζ d
    rw [hζd, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζne)

private lemma zmod_parseval (d : ℕ) [NeZero d] (f : ZMod d → ℝ) :
    ((d : ℝ)⁻¹) * ∑ k : ZMod d, ‖zmodDFT d f k‖ ^ 2 = ∑ j : ZMod d, (f j) ^ 2 := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hC : ∑ k : ZMod d, ((‖zmodDFT d f k‖ ^ 2 : ℝ) : ℂ) =
      (d : ℂ) * ∑ j : ZMod d, (((f j) ^ 2 : ℝ) : ℂ) := by
    have hnorm : ∀ k : ZMod d, ((‖zmodDFT d f k‖ ^ 2 : ℝ) : ℂ) =
        zmodDFT d f k * starRingEnd ℂ (zmodDFT d f k) := by
      intro k
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hnorm]
    have hconj : ∀ k : ZMod d, starRingEnd ℂ (zmodDFT d f k) =
        ∑ j : ZMod d,
          (f j : ℂ) * Complex.exp ((2 * Real.pi * (j.val : ℝ) * (k.val : ℝ) / (d : ℝ)) * Complex.I) := by
      intro k
      unfold zmodDFT
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      congr 2
      simp only [map_mul, map_div₀, map_neg, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
      ring
    simp_rw [hconj]
    calc
      ∑ k : ZMod d, zmodDFT d f k *
            ∑ j₂ : ZMod d,
              (f j₂ : ℂ) * Complex.exp ((2 * Real.pi * (j₂.val : ℝ) * (k.val : ℝ) / (d : ℝ)) * Complex.I)
          = ∑ k : ZMod d, ∑ j₁ : ZMod d, ∑ j₂ : ZMod d,
              (f j₁ : ℂ) * (f j₂ : ℂ) *
                (Complex.exp (-(2 * Real.pi * (j₁.val : ℝ) * (k.val : ℝ) / (d : ℝ)) * Complex.I) *
                 Complex.exp ((2 * Real.pi * (j₂.val : ℝ) * (k.val : ℝ) / (d : ℝ)) * Complex.I)) := by
            apply Finset.sum_congr rfl; intro k _
            unfold zmodDFT
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro j₁ _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j₂ _
            ring
      _ = ∑ j₁ : ZMod d, ∑ j₂ : ZMod d,
              (f j₁ : ℂ) * (f j₂ : ℂ) *
                ∑ k : ZMod d,
                  Complex.exp (-(2 * Real.pi * (j₁.val : ℝ) * (k.val : ℝ) / (d : ℝ)) * Complex.I) *
                  Complex.exp ((2 * Real.pi * (j₂.val : ℝ) * (k.val : ℝ) / (d : ℝ)) * Complex.I) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro j₁ _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro j₂ _
            rw [Finset.mul_sum]
      _ = ∑ j₁ : ZMod d, ∑ j₂ : ZMod d,
              (f j₁ : ℂ) * (f j₂ : ℂ) * (if j₁ = j₂ then (d : ℂ) else 0) := by
            apply Finset.sum_congr rfl; intro j₁ _
            apply Finset.sum_congr rfl; intro j₂ _
            rw [zmod_orthogonality]
      _ = (d : ℂ) * ∑ j : ZMod d, (((f j) ^ 2 : ℝ) : ℂ) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j₁ _
            simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            push_cast
            ring
  have hR : ∑ k : ZMod d, ‖zmodDFT d f k‖ ^ 2 = (d : ℝ) * ∑ j : ZMod d, (f j) ^ 2 := by
    have hre := congrArg Complex.re hC
    simp only [Complex.re_sum, Complex.ofReal_re, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, zero_mul, sub_zero] at hre
    exact hre
  rw [hR, inv_mul_cancel_left₀ hd]

private lemma norm_sq_one_sub_r_exp (r θ : ℝ) :
    ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 =
      1 - 2 * r * Real.cos θ + r ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.exp_mul_I]
  have hre : ((1 : ℂ) - (r : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I)).re =
      1 - r * Real.cos θ := by
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  have him : ((1 : ℂ) - (r : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I)).im =
      -(r * Real.sin θ) := by
    simp [Complex.cos_ofReal_im, Complex.sin_ofReal_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  rw [Complex.normSq_apply, hre, him]
  have hcs := Real.sin_sq_add_cos_sq θ
  nlinarith

private lemma poisson_denom_pos {r : ℝ} (hr : |r| < 1) (θ : ℝ) :
    0 < 1 - 2 * r * Real.cos θ + r ^ 2 := by
  have h1 : (1 - |r|) ^ 2 > 0 := sq_pos_of_pos (by linarith)
  have hcos : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
  have hmul : r * Real.cos θ ≤ |r| := by
    calc
      r * Real.cos θ ≤ |r * Real.cos θ| := le_abs_self _
      _ = |r| * |Real.cos θ| := abs_mul r (Real.cos θ)
      _ ≤ |r| * 1 := mul_le_mul_of_nonneg_left hcos (abs_nonneg r)
      _ = |r| := mul_one _
  have hr2 : |r| ^ 2 = r ^ 2 := sq_abs r
  nlinarith

private lemma zmod_cycle_parseval_poisson (d : ℕ) [NeZero d] {r : ℝ} (hr : |r| < 1)
    (f : ZMod d → ℝ) :
    ∑ j : ZMod d, f j * permPoisson (zmodShift d) r f j =
      ((d : ℝ)⁻¹) * ∑ k : ZMod d,
        ‖zmodDFT d f k‖ ^ 2 * poissonKernel r (2 * Real.pi * (k.val : ℝ) / (d : ℝ)) := by
  rw [← permResolvent_gram_eq_permPoisson (zmodShift d) hr f f]
  set u := permResolvent (zmodShift d) r f
  have hparse := zmod_parseval d u
  have hdft_rel : ∀ k : ZMod d,
      ((1 : ℂ) - (r : ℂ) * Complex.exp ((2 * Real.pi * (k.val : ℝ) / (d : ℝ)) * Complex.I)) *
        zmodDFT d u k = zmodDFT d f k := by
    intro k
    have hspec : ∀ j : ZMod d, u j - r * u (j + 1) = f j :=
      fun j => permResolvent_spec (zmodShift d) hr f j
    have hlin : zmodDFT d u k - (r : ℂ) * zmodDFT d (fun j => u (j + 1)) k = zmodDFT d f k := by
      unfold zmodDFT
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [← hspec j]
      push_cast
      ring
    rw [zmodDFT_shift d u k] at hlin
    linear_combination hlin
  have hnorm_u : ∀ k : ZMod d,
      (1 - r ^ 2) * ‖zmodDFT d u k‖ ^ 2 =
        ‖zmodDFT d f k‖ ^ 2 * poissonKernel r (2 * Real.pi * (k.val : ℝ) / (d : ℝ)) := by
    intro k
    set θ := 2 * Real.pi * (k.val : ℝ) / (d : ℝ)
    have hmul : ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 * ‖zmodDFT d u k‖ ^ 2 =
        ‖zmodDFT d f k‖ ^ 2 := by
      have hlin_eq := hdft_rel k
      rw [← mul_pow, ← norm_mul]
      dsimp only [θ]
      push_cast at hlin_eq ⊢
      rw [hlin_eq]
    rw [norm_sq_one_sub_r_exp r θ] at hmul
    have hden_pos : 0 < 1 - 2 * r * Real.cos θ + r ^ 2 := poisson_denom_pos hr θ
    have hden_ne : 1 - 2 * r * Real.cos θ + r ^ 2 ≠ 0 := ne_of_gt hden_pos
    unfold poissonKernel
    have hu_sq : ‖zmodDFT d u k‖ ^ 2 = ‖zmodDFT d f k‖ ^ 2 / (1 - 2 * r * Real.cos θ + r ^ 2) :=
      eq_div_of_mul_eq hden_ne (by linarith)
    rw [hu_sq]
    ring
  calc
    (1 - r ^ 2) * ∑ j : ZMod d, u j * u j
        = (1 - r ^ 2) * ∑ j : ZMod d, (u j) ^ 2 := by
          congr 1; apply Finset.sum_congr rfl; intro j _; ring
    _ = (1 - r ^ 2) * (((d : ℝ)⁻¹) * ∑ k : ZMod d, ‖zmodDFT d u k‖ ^ 2) := by rw [← hparse]
    _ = ((d : ℝ)⁻¹) * ∑ k : ZMod d, ((1 - r ^ 2) * ‖zmodDFT d u k‖ ^ 2) := by
          rw [← Finset.mul_sum]; ring
    _ = ((d : ℝ)⁻¹) * ∑ k : ZMod d,
          ‖zmodDFT d f k‖ ^ 2 * poissonKernel r (2 * Real.pi * (k.val : ℝ) / (d : ℝ)) := by
          congr 1; apply Finset.sum_congr rfl; intro k _; exact hnorm_u k

/-- Exact uniform average of the Poisson kernel on `n` roots of unity:
`(1 / n) ∑_{k : ZMod n} P_r(2π k / n) = (1 + r^n) / (1 - r^n)` (2-line corollary of
`zmod_cycle_parseval_poisson` applied to `δ_0`!). -/
theorem poisson_uniform_avg_eq (n : ℕ) [NeZero n] {r : ℝ} (hr : |r| < 1) :
    ((n : ℝ)⁻¹) * ∑ k : ZMod n, poissonKernel r (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) =
      (1 + r ^ n) / (1 - r ^ n) := by
  let δ0 : ZMod n → ℝ := fun j => if j = 0 then 1 else 0
  have h1 := zmod_cycle_parseval_poisson n hr δ0
  have hdft : ∀ k : ZMod n, ‖zmodDFT n δ0 k‖ ^ 2 = 1 := by
    intro k
    unfold zmodDFT
    have hsum : ∑ j : ZMod n,
        (δ0 j : ℂ) * Complex.exp (-(2 * Real.pi * (j.val : ℝ) * (k.val : ℝ) / (n : ℝ)) * Complex.I) = 1 := by
      rw [Finset.sum_eq_single (0 : ZMod n)]
      · simp [δ0]
      · intro j _ hj; simp [δ0, hj]
      · intro h; exact absurd (Finset.mem_univ 0) h
    rw [hsum, norm_one, one_pow]
  simp_rw [hdft, one_mul] at h1
  have hper_pos : 0 < n := NeZero.pos n
  have hper : ∀ x : ZMod n, ((zmodShift n)^[n]) x = x := by
    intro x
    have hiter : ∀ k (y : ZMod n), ((zmodShift n)^[k]) y = y + (k : ZMod n) := by
      intro k
      induction k with
      | zero => intro y; simp
      | succ k ih =>
        intro y
        rw [Function.iterate_succ_apply', ih]
        change y + (k : ZMod n) + 1 = y + ((k + 1 : ℕ) : ZMod n)
        push_cast; ring
    rw [hiter, ZMod.natCast_self, add_zero]
  have hper_inv : ∀ x : ZMod n, (((zmodShift n).symm)^[n]) x = x := by
    intro x
    have hiter : ∀ k (y : ZMod n), (((zmodShift n).symm)^[k]) y = y - (k : ZMod n) := by
      intro k
      induction k with
      | zero => intro y; simp
      | succ k ih =>
        intro y
        rw [Function.iterate_succ_apply', ih]
        simp only [zmodShift, Equiv.addRight_symm_apply, Nat.cast_add, Nat.cast_one]
        ring
    rw [hiter, ZMod.natCast_self, sub_zero]
  have hG0 : permResolvent (zmodShift n) r δ0 0 = (1 - r ^ n)⁻¹ := by
    rw [permResolvent_eq_of_period (zmodShift n) hr hper_pos hper δ0 0]
    have hiter : ∀ k (y : ZMod n), ((zmodShift n)^[k]) y = y + (k : ZMod n) := by
      intro k
      induction k with
      | zero => intro y; simp
      | succ k ih =>
        intro y
        rw [Function.iterate_succ_apply', ih]
        change y + (k : ZMod n) + 1 = y + ((k + 1 : ℕ) : ZMod n)
        push_cast; ring
    have hsum : ∑ k : Fin n, r ^ k.val * δ0 (((zmodShift n)^[k.val]) 0) = 1 := by
      rw [Finset.sum_eq_single ⟨0, hper_pos⟩]
      · simp [δ0, hiter]
      · intro k _ hk
        have hk0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
        have hne : (k.val : ZMod n) ≠ 0 := by
          intro hz
          have hdvd := (ZMod.natCast_eq_zero_iff k.val n).mp hz
          have := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdvd
          omega
        simp [δ0, hiter, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, mul_one]
  have hG0_inv : permResolvent (zmodShift n)⁻¹ r δ0 0 = (1 - r ^ n)⁻¹ := by
    rw [permResolvent_eq_of_period (zmodShift n)⁻¹ hr hper_pos hper_inv δ0 0]
    have hiter : ∀ k (y : ZMod n), (((zmodShift n).symm)^[k]) y = y - (k : ZMod n) := by
      intro k
      induction k with
      | zero => intro y; simp
      | succ k ih =>
        intro y
        rw [Function.iterate_succ_apply', ih]
        simp only [zmodShift, Equiv.addRight_symm_apply, Nat.cast_add, Nat.cast_one]
        ring
    have hsum : ∑ k : Fin n, r ^ k.val * δ0 ((((zmodShift n).symm)^[k.val]) 0) = 1 := by
      rw [Finset.sum_eq_single ⟨0, hper_pos⟩]
      · simp [δ0, hiter]
      · intro k _ hk
        have hk0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
        have hne : -(k.val : ZMod n) ≠ 0 := by
          intro hz
          have hz' : (k.val : ZMod n) = 0 := neg_eq_zero.mp hz
          have hdvd := (ZMod.natCast_eq_zero_iff k.val n).mp hz'
          have := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdvd
          omega
        simp [δ0, hiter, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    change (1 - r ^ n)⁻¹ * ∑ k : Fin n, r ^ k.val * δ0 ((((zmodShift n).symm)^[k.val]) 0) = _
    rw [hsum, mul_one]
  have hlhs : ∑ j : ZMod n, δ0 j * permPoisson (zmodShift n) r δ0 j =
      (1 + r ^ n) / (1 - r ^ n) := by
    rw [Finset.sum_eq_single (0 : ZMod n)]
    · simp only [δ0, ↓reduceIte, one_mul, permPoisson, hG0, hG0_inv]
      have hne : 1 - r ^ n ≠ 0 := one_sub_pow_ne_zero_of_abs_lt_one hr hper_pos
      field_simp [hne]
      ring
    · intro j _ hj; simp [δ0, hj]
    · intro h; exact absurd (Finset.mem_univ 0) h
  linarith

private lemma perm_cycle_spectral_measure_exists {α : Type*} [Fintype α] [DecidableEq α]
    (e : Equiv.Perm α) {r : ℝ} (hr : |r| < 1) (f : α → ℝ) :
    ∃ (atoms : List (ℝ × ℝ)),
      (∀ a ∈ atoms, 0 ≤ a.2) ∧
      (atoms.map Prod.snd).sum = ∑ x : α, (f x) ^ 2 ∧
      (atoms.map (fun a => a.2 * poissonKernel r a.1)).sum =
        ∑ x : α, f x * permPoisson e r f x := by
  have hinv_set : ∀ (n : ℕ) (S : Finset α), S.card = n →
      (∀ x ∈ S, e x ∈ S) →
      ∃ (atoms : List (ℝ × ℝ)),
        (∀ a ∈ atoms, 0 ≤ a.2) ∧
        (atoms.map Prod.snd).sum = ∑ x ∈ S, (f x) ^ 2 ∧
        (atoms.map (fun a => a.2 * poissonKernel r a.1)).sum =
          ∑ x ∈ S, f x * permPoisson e r f x := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S hcard hS_inv
      by_cases hSne : S.Nonempty
      · rcases hSne with ⟨x0, hx0⟩
        have hex : ∃ k : ℕ, 0 < k ∧ (e^[k]) x0 = x0 :=
          ⟨orderOf e, perm_orderOf_pos e, perm_iterate_orderOf e x0⟩
        classical
        let d := Nat.find hex
        have hd_spec : 0 < d ∧ (e^[d]) x0 = x0 := Nat.find_spec hex
        have hd_pos : 0 < d := hd_spec.1
        have hd_per : (e^[d]) x0 = x0 := hd_spec.2
        have hd_min : ∀ k : ℕ, 0 < k → k < d → (e^[k]) x0 ≠ x0 := fun k hk0 hkd => by
          intro heq
          exact Nat.find_min hex hkd ⟨hk0, heq⟩
        have : NeZero d := ⟨Nat.ne_of_gt hd_pos⟩
        let γ : ZMod d → α := fun j => (e^[j.val]) x0
        have hγ_step : ∀ j : ZMod d, γ (j + 1) = e (γ j) := by
          intro j
          dsimp only [γ]
          have hj1 : (j + 1 : ZMod d).val = (j.val + 1) % d := by
            rw [ZMod.val_add, ← Nat.cast_one, ZMod.val_natCast, Nat.add_mod_mod]
          rw [hj1]
          by_cases hlt : j.val + 1 < d
          · rw [Nat.mod_eq_of_lt hlt, Function.iterate_succ_apply']
          · have heq : j.val + 1 = d := by have := j.val_lt; omega
            rw [heq, Nat.mod_self, Function.iterate_zero_apply]
            have h1 : (e^[j.val + 1]) x0 = x0 := by rw [heq, hd_per]
            conv_lhs => rw [← h1, Function.iterate_succ_apply']
        have hγ_inj : Function.Injective γ := by
          intro j₁ j₂ heq
          by_contra hne
          have hval_ne : j₁.val ≠ j₂.val := fun h => hne (ZMod.val_injective d h)
          have hsub_zero : ∀ a b : ℕ, a < b → b < d → (e^[a]) x0 = (e^[b]) x0 → False := by
            intro a b hab hbd hEq
            have h1 : (e^[b]) x0 = (e^[a]) ((e^[b - a]) x0) := by
              rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hab)]
            rw [h1] at hEq
            have h2 : x0 = (e^[b - a]) x0 := (e.injective.iterate a) hEq
            exact hd_min (b - a) (by omega) (by omega) h2.symm
          rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
          · exact hsub_zero j₁.val j₂.val hlt j₂.val_lt heq
          · exact hsub_zero j₂.val j₁.val hgt j₁.val_lt heq.symm
        let C : Finset α := Finset.univ.image γ
        have hC_sub : C ⊆ S := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
          dsimp only [γ]
          have hmem : ∀ k : ℕ, (e^[k]) x0 ∈ S := by
            intro k
            induction k with
            | zero => exact hx0
            | succ k ihk => rw [Function.iterate_succ_apply']; exact hS_inv _ ihk
          exact hmem j.val
        have hC_pos : 0 < C.card := by
          rw [Finset.card_image_of_injective _ hγ_inj, Finset.card_univ, ZMod.card]
          exact hd_pos
        have hC_inv : ∀ y ∈ C, e y ∈ C := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
          exact Finset.mem_image.mpr ⟨j + 1, Finset.mem_univ _, hγ_step j⟩
        have hrest_inv : ∀ y ∈ S \ C, e y ∈ S \ C := by
          intro y hy
          rw [Finset.mem_sdiff] at hy ⊢
          refine ⟨hS_inv y hy.1, ?_⟩
          intro hey
          rcases Finset.mem_image.mp hey with ⟨j, _, hj⟩
          have hj' : e y = e (γ (j - 1)) := by
            rw [← hγ_step (j - 1), sub_add_cancel]
            exact hj.symm
          have hy_eq : y = γ (j - 1) := e.injective hj'
          exact hy.2 (Finset.mem_image.mpr ⟨j - 1, Finset.mem_univ _, hy_eq.symm⟩)
        have hrest_lt : (S \ C).card < n := by
          rw [Finset.card_sdiff_of_subset hC_sub, hcard]
          have hle : C.card ≤ n := by rw [← hcard]; exact Finset.card_le_card hC_sub
          omega
        rcases ih (S \ C).card hrest_lt (S \ C) rfl hrest_inv with ⟨restAtoms, hrest_nn, hrest_sq, hrest_P⟩
        let fC : ZMod d → ℝ := fun j => f (γ j)
        have hG_match : ∀ j : ZMod d, permResolvent e r f (γ j) = permResolvent (zmodShift d) r fC j := by
          intro j
          have hper_e : ∀ m : ℕ, (e^[m]) (γ j) = γ (j + (m : ZMod d)) := by
            intro m
            induction m with
            | zero => simp
            | succ m ihm =>
              rw [Function.iterate_succ_apply', ihm, ← hγ_step]
              push_cast; ring_nf
          have hper_d : (e^[d]) (γ j) = γ j := by
            rw [hper_e d, ZMod.natCast_self, add_zero]
          have hG_step : ∀ y : ZMod d,
              permResolvent e r f (γ y) - r * permResolvent e r f (γ (y + 1)) = fC y := by
            intro y
            rw [hγ_step y]
            exact permResolvent_spec e hr f (γ y)
          have huniq := permResolvent_unique (zmodShift d) hr fC (fun y => permResolvent e r f (γ y)) hG_step
          exact congrFun huniq j
        have hGinv_match : ∀ j : ZMod d,
            permResolvent e⁻¹ r f (γ j) = permResolvent (zmodShift d)⁻¹ r fC j := by
          intro j
          have hγ_inv : ∀ y : ZMod d, γ (y - 1) = e⁻¹ (γ y) := by
            intro y
            have := hγ_step (y - 1)
            rw [sub_add_cancel] at this
            exact (e.symm_apply_eq.mpr this).symm
          have hG_step : ∀ y : ZMod d,
              permResolvent e⁻¹ r f (γ y) - r * permResolvent e⁻¹ r f (γ ((zmodShift d)⁻¹ y)) = fC y := by
            intro y
            have hzm : (zmodShift d)⁻¹ y = y - 1 := by
              change (zmodShift d).symm y = y - 1
              simp [zmodShift, sub_eq_add_neg]
            rw [hzm, hγ_inv y]
            exact permResolvent_spec e⁻¹ hr f (γ y)
          have huniq := permResolvent_unique (zmodShift d)⁻¹ hr fC
            (fun y => permResolvent e⁻¹ r f (γ y)) hG_step
          exact congrFun huniq j
        have hP_match : ∀ j : ZMod d,
            permPoisson e r f (γ j) = permPoisson (zmodShift d) r fC j := by
          intro j
          unfold permPoisson
          rw [hG_match j, hGinv_match j]
        let curAtoms : List (ℝ × ℝ) :=
          (List.finRange d).map (fun k : Fin d =>
            (2 * Real.pi * (k.val : ℝ) / (d : ℝ),
             ((d : ℝ)⁻¹) * ‖zmodDFT d fC (k.val : ZMod d)‖ ^ 2))
        have hcur_nn : ∀ a ∈ curAtoms, 0 ≤ a.2 := by
          intro a ha
          rcases List.mem_map.mp ha with ⟨k, _, rfl⟩
          positivity
        have hsum_fin : ∀ g : ZMod d → ℝ,
            ((List.finRange d).map (fun k : Fin d => g (k.val : ZMod d))).sum =
              ∑ k : ZMod d, g k := by
          intro g
          rw [← Fin.sum_univ_def]
          exact Fintype.sum_equiv (zmodToFin d) _ _ (fun _ => rfl)
        have hcur_sq : (curAtoms.map Prod.snd).sum = ∑ x ∈ C, (f x) ^ 2 := by
          rw [List.map_map]
          have h1 : (List.map (Prod.snd ∘ fun k : Fin d =>
              (2 * Real.pi * (k.val : ℝ) / (d : ℝ),
               ((d : ℝ)⁻¹) * ‖zmodDFT d fC (k.val : ZMod d)‖ ^ 2)) (List.finRange d)).sum =
              ∑ k : ZMod d, ((d : ℝ)⁻¹) * ‖zmodDFT d fC k‖ ^ 2 :=
            hsum_fin (fun k : ZMod d => ((d : ℝ)⁻¹) * ‖zmodDFT d fC k‖ ^ 2)
          rw [h1, ← Finset.mul_sum, zmod_parseval d fC]
          dsimp only [C, fC]
          rw [Finset.sum_image (fun a _ b _ h => hγ_inj h)]
        have hcur_P : (curAtoms.map (fun a => a.2 * poissonKernel r a.1)).sum =
            ∑ x ∈ C, f x * permPoisson e r f x := by
          rw [List.map_map]
          have h1 :
              (List.map ((fun a : ℝ × ℝ => a.2 * poissonKernel r a.1) ∘ fun k : Fin d =>
                (2 * Real.pi * (k.val : ℝ) / (d : ℝ),
                 ((d : ℝ)⁻¹) * ‖zmodDFT d fC (k.val : ZMod d)‖ ^ 2)) (List.finRange d)).sum =
              ∑ k : ZMod d,
                ((d : ℝ)⁻¹) * (‖zmodDFT d fC k‖ ^ 2 * poissonKernel r (2 * Real.pi * (k.val : ℝ) / (d : ℝ))) := by
            have hcast : ∀ k : Fin d, ((k.val : ZMod d).val : ℝ) = (k.val : ℝ) := by
              intro k
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt]
            have hfun :
                (fun k : Fin d =>
                  (((d : ℝ)⁻¹) * ‖zmodDFT d fC (k.val : ZMod d)‖ ^ 2) *
                    poissonKernel r (2 * Real.pi * (k.val : ℝ) / (d : ℝ))) =
                (fun k : Fin d =>
                  ((d : ℝ)⁻¹) * (‖zmodDFT d fC (k.val : ZMod d)‖ ^ 2 *
                    poissonKernel r (2 * Real.pi * ((k.val : ZMod d).val : ℝ) / (d : ℝ)))) := by
              funext k; rw [hcast k]; ring
            change (List.map (fun k : Fin d =>
              (((d : ℝ)⁻¹) * ‖zmodDFT d fC (k.val : ZMod d)‖ ^ 2) *
                poissonKernel r (2 * Real.pi * (k.val : ℝ) / (d : ℝ))) (List.finRange d)).sum = _
            rw [hfun]
            exact hsum_fin (fun k : ZMod d =>
              ((d : ℝ)⁻¹) * (‖zmodDFT d fC k‖ ^ 2 * poissonKernel r (2 * Real.pi * (k.val : ℝ) / (d : ℝ))))
          rw [h1, ← Finset.mul_sum, ← zmod_cycle_parseval_poisson d hr fC]
          dsimp only [C, fC]
          rw [Finset.sum_image (fun a _ b _ h => hγ_inj h)]
          apply Finset.sum_congr rfl
          intro j _
          rw [hP_match j]
        refine ⟨curAtoms ++ restAtoms, ?_, ?_, ?_⟩
        · intro a ha
          rcases List.mem_append.mp ha with h | h
          · exact hcur_nn a h
          · exact hrest_nn a h
        · rw [List.map_append, List.sum_append, hcur_sq, hrest_sq, add_comm,
            Finset.sum_sdiff hC_sub]
        · rw [List.map_append, List.sum_append, hcur_P, hrest_P, add_comm,
            Finset.sum_sdiff hC_sub]
      · rw [Finset.not_nonempty_iff_eq_empty] at hSne
        subst hSne
        exact ⟨[], by simp, by simp, by simp⟩
  exact hinv_set (Fintype.card α) Finset.univ rfl (fun _ _ => Finset.mem_univ _)

/-!
### Section 1C: Exact Polar/Gram–Poisson Operator Theorem & Multiplicative Shell-`L^2` Product
-/

private lemma mod_eq_one_unique_j {m g L N v_min : ℕ} [NeZero m] (_hm : 2 ≤ m) (hcop : Nat.Coprime g m)
    (hord : ∀ j₁ j₂ : Fin L, g ^ j₁.val % m = g ^ j₂.val % m → j₁ = j₂)
    (u : ZMod (m ^ (N + 1))) (j₁ j₂ : Fin L)
    (h1 : ((g : ZMod (m ^ (N + 1))) ^ (v_min + j₁.val) * u).val % m = 1)
    (h2 : ((g : ZMod (m ^ (N + 1))) ^ (v_min + j₂.val) * u).val % m = 1) :
    j₁ = j₂ := by
  have hmdvd : m ∣ m ^ (N + 1) := dvd_pow_self m (Nat.succ_ne_zero N)
  have hmod_val : ∀ k : ℕ, (((g : ZMod (m ^ (N + 1))) ^ k * u).val % m) = (g ^ k * u.val) % m := by
    intro k
    have hval : ((g : ZMod (m ^ (N + 1))) ^ k * u).val = (g ^ k * u.val) % (m ^ (N + 1)) := by
      have hcast : ((g : ZMod (m ^ (N + 1))) ^ k * u) = ((g ^ k * u.val : ℕ) : ZMod (m ^ (N + 1))) := by
        push_cast; simp
      rw [hcast, ZMod.val_natCast]
    rw [hval, Nat.mod_mod_of_dvd _ hmdvd]
  rw [hmod_val] at h1 h2
  have hcong : g ^ (v_min + j₁.val) * u.val ≡ g ^ (v_min + j₂.val) * u.val [MOD m] := by
    change _ % m = _ % m
    rw [h1, h2]
  have hu_cop : Nat.Coprime u.val m := by
    have hmul_cop : Nat.Coprime (g ^ (v_min + j₁.val) * u.val) m := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, h1]
      exact Nat.gcd_one_left m
    exact (Nat.coprime_mul_iff_left.mp hmul_cop).2
  have h1' : g ^ (v_min + j₁.val) ≡ g ^ (v_min + j₂.val) [MOD m] :=
    Nat.ModEq.cancel_right_of_coprime hu_cop.symm hcong
  have hgv_cop : Nat.Coprime (g ^ v_min) m := hcop.pow_left v_min
  rw [pow_add, pow_add] at h1'
  have h2' : g ^ j₁.val ≡ g ^ j₂.val [MOD m] :=
    Nat.ModEq.cancel_left_of_coprime hgv_cop.symm h1'
  exact hord j₁ j₂ h2'

private lemma sum_over_mod_one_fiber (m N : ℕ) [NeZero m] (hm : 2 ≤ m) (F : ZMod (m ^ N) → ℝ) :
    ∑ w : ZMod (m ^ (N + 1)),
        (if w.val % m = 1 then F ((w.val / m : ℕ) : ZMod (m ^ N)) else 0) =
      ∑ y : ZMod (m ^ N), F y := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij
    (fun w _ => ((w.val / m : ℕ) : ZMod (m ^ N)))
    (fun _ _ => Finset.mem_univ _)
    ?_ ?_ (fun _ _ => rfl)
  · intro w₁ hw₁ w₂ hw₂ heq
    have h1 := (Finset.mem_filter.mp hw₁).2
    have h2 := (Finset.mem_filter.mp hw₂).2
    have hlt1 : w₁.val / m < m ^ N :=
      Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using w₁.val_lt)
    have hlt2 : w₂.val / m < m ^ N :=
      Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using w₂.val_lt)
    have hdiv_eq : w₁.val / m = w₂.val / m := by
      have h := congrArg ZMod.val heq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h
      exact h
    apply ZMod.val_injective (m ^ (N + 1))
    rw [← Nat.div_add_mod w₁.val m, ← Nat.div_add_mod w₂.val m, hdiv_eq, h1, h2]
  · intro y _
    let w : ZMod (m ^ (N + 1)) := ((m * y.val + 1 : ℕ) : ZMod (m ^ (N + 1)))
    have hw_lt : m * y.val + 1 < m ^ (N + 1) := by
      have hy := y.val_lt
      rw [pow_succ']
      have hle : m * (y.val + 1) ≤ m * m ^ N := Nat.mul_le_mul_left m hy
      have hmul : m * (y.val + 1) = m * y.val + m := by ring
      omega
    have hw_val : w.val = m * y.val + 1 := by
      dsimp only [w]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hw_lt]
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [hw_val, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    · rw [hw_val, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega : 1 < m), add_zero]
      exact ZMod.natCast_zmod_val y

/-- **Theorem 1.1 (`[KP1A]`): Exact Unitary Left-Shift Factorization, Exact `v_min`-Independent
Polar/Gram–Poisson Operator Theorem, and Exact Singular-Value Enclosure on ALL of `L^2(ZMod (m^N))`**. -/
theorem exact_polar_gram_poisson_operator_and_sv_enclosure
    (m g L : ℕ) [NeZero m] (hm : 2 ≤ m) (hL : 1 ≤ L) (hcop : Nat.Coprime g m)
    (hord : ∀ j₁ j₂ : Fin L, g ^ j₁.val % m = g ^ j₂.val % m → j₁ = j₂)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min N : ℕ) :
    -- (1) Exact unitary left-shift factorization: ℒ_{v_min} f u = ℒ_0 f (g^{v_min} * u)
    (∀ (f : ZMod (m ^ N) → ℝ) (u : ZMod (m ^ (N + 1))),
      liftOp m g L hcop p v_min N f u =
        liftOp m g L hcop p 0 N f ((g : ZMod (m ^ (N + 1))) ^ v_min * u)) ∧
    -- (2) Exact v_min-independent Gram-Poisson bilinear identity: (1/m) ℒ^* ℒ = Λ_m(p) P_{q^L}(T_{g^L})
    (∀ (f f' : ZMod (m ^ N) → ℝ),
      (m : ℝ)⁻¹ * ∑ u : ZMod (m ^ (N + 1)),
          liftOp m g L hcop p v_min N f u * liftOp m g L hcop p v_min N f' u =
        lamMAdic m p *
          ∑ y : ZMod (m ^ N),
            f y * permPoisson (affinePerm m g L N hcop) ((1 - p) ^ L) f' y) ∧
    -- (3) Exact universal singular-value enclosure [√(Λ(1-q^L)/(1+q^L)), √(Λ(1+q^L)/(1-q^L))]
    (∀ (f : ZMod (m ^ N) → ℝ),
      lamMAdic m p * ((1 - (1 - p) ^ L) / (1 + (1 - p) ^ L)) * (∑ y : ZMod (m ^ N), (f y) ^ 2) ≤
        (m : ℝ)⁻¹ * ∑ u : ZMod (m ^ (N + 1)), (liftOp m g L hcop p v_min N f u) ^ 2 ∧
      (m : ℝ)⁻¹ * ∑ u : ZMod (m ^ (N + 1)), (liftOp m g L hcop p v_min N f u) ^ 2 ≤
        lamMAdic m p * ((1 + (1 - p) ^ L) / (1 - (1 - p) ^ L)) * (∑ y : ZMod (m ^ N), (f y) ^ 2)) := by
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  set r : ℝ := (1 - p) ^ L
  have hr0 : 0 ≤ r := pow_nonneg (le_of_lt hq0) L
  have hr1 : r < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by omega)
  have hr_abs : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
  have hpart1 : ∀ (f : ZMod (m ^ N) → ℝ) (u : ZMod (m ^ (N + 1))),
      liftOp m g L hcop p v_min N f u =
        liftOp m g L hcop p 0 N f ((g : ZMod (m ^ (N + 1))) ^ v_min * u) := by
    intro f u
    unfold liftOp
    apply Finset.sum_congr rfl
    intro j _
    have hpow : (g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * u =
        (g : ZMod (m ^ (N + 1))) ^ (0 + j.val) * ((g : ZMod (m ^ (N + 1))) ^ v_min * u) := by
      rw [Nat.zero_add, pow_add (g : ZMod (m ^ (N + 1))) v_min j.val]; ring
    rw [hpow]
  have hpart2 : ∀ (f f' : ZMod (m ^ N) → ℝ),
      (m : ℝ)⁻¹ * ∑ u : ZMod (m ^ (N + 1)),
          liftOp m g L hcop p v_min N f u * liftOp m g L hcop p v_min N f' u =
        lamMAdic m p *
          ∑ y : ZMod (m ^ N),
            f y * permPoisson (affinePerm m g L N hcop) r f' y := by
    intro f f'
    have hprod_u : ∀ u : ZMod (m ^ (N + 1)),
        liftOp m g L hcop p v_min N f u * liftOp m g L hcop p v_min N f' u =
          ∑ j : Fin L,
            if ((g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * u).val % m = 1 then
              ((m : ℝ) * p * (1 - p) ^ j.val) ^ 2 *
                (permResolvent (affinePerm m g L N hcop) r f
                  ((((g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * u).val / m : ℕ) : ZMod (m ^ N)) *
                 permResolvent (affinePerm m g L N hcop) r f'
                  ((((g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * u).val / m : ℕ) : ZMod (m ^ N)))
            else 0 := by
      intro u
      unfold liftOp
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j₁ _
      rw [Finset.mul_sum]
      by_cases h1 : ((g : ZMod (m ^ (N + 1))) ^ (v_min + j₁.val) * u).val % m = 1
      · simp only [h1, ↓reduceIte]
        rw [Finset.sum_eq_single j₁]
        · simp only [h1, ↓reduceIte]; ring
        · intro j₂ _ hjne
          have h2 : ¬ (((g : ZMod (m ^ (N + 1))) ^ (v_min + j₂.val) * u).val % m = 1) := by
            intro h2'
            exact hjne (mod_eq_one_unique_j hm hcop hord u j₂ j₁ h2' h1)
          simp [h2]
        · intro h; exact absurd (Finset.mem_univ j₁) h
      · simp [h1]
    have hsum_j : ∀ j : Fin L,
        ∑ u : ZMod (m ^ (N + 1)),
            (if ((g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * u).val % m = 1 then
              ((m : ℝ) * p * (1 - p) ^ j.val) ^ 2 *
                (permResolvent (affinePerm m g L N hcop) r f
                  ((((g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * u).val / m : ℕ) : ZMod (m ^ N)) *
                 permResolvent (affinePerm m g L N hcop) r f'
                  ((((g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * u).val / m : ℕ) : ZMod (m ^ N)))
            else 0) =
          ((m : ℝ) * p * (1 - p) ^ j.val) ^ 2 *
            ∑ y : ZMod (m ^ N),
              permResolvent (affinePerm m g L N hcop) r f y *
                permResolvent (affinePerm m g L N hcop) r f' y := by
      intro j
      have hcop_j : Nat.Coprime (g ^ (v_min + j.val)) (m ^ (N + 1)) :=
        (hcop.pow_left (v_min + j.val)).pow_right (N + 1)
      have hu_j : IsUnit ((g ^ (v_min + j.val) : ℕ) : ZMod (m ^ (N + 1))) :=
        (ZMod.isUnit_iff_coprime (g ^ (v_min + j.val)) (m ^ (N + 1))).mpr hcop_j
      let e_j : Equiv.Perm (ZMod (m ^ (N + 1))) := mulUnitPerm hu_j.unit
      have he_eq : ∀ u : ZMod (m ^ (N + 1)),
          (g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * u = e_j u := by
        intro u
        change ((g : ZMod (m ^ (N + 1))) ^ (v_min + j.val)) * u =
          ((g ^ (v_min + j.val) : ℕ) : ZMod (m ^ (N + 1))) * u
        push_cast; rfl
      simp_rw [he_eq]
      rw [Equiv.sum_comp e_j (fun w =>
        if w.val % m = 1 then
          ((m : ℝ) * p * (1 - p) ^ j.val) ^ 2 *
            (permResolvent (affinePerm m g L N hcop) r f ((w.val / m : ℕ) : ZMod (m ^ N)) *
             permResolvent (affinePerm m g L N hcop) r f' ((w.val / m : ℕ) : ZMod (m ^ N)))
        else 0)]
      have hpull :
          ∑ w : ZMod (m ^ (N + 1)),
            (if w.val % m = 1 then
              ((m : ℝ) * p * (1 - p) ^ j.val) ^ 2 *
                (permResolvent (affinePerm m g L N hcop) r f ((w.val / m : ℕ) : ZMod (m ^ N)) *
                 permResolvent (affinePerm m g L N hcop) r f' ((w.val / m : ℕ) : ZMod (m ^ N)))
            else 0) =
          ((m : ℝ) * p * (1 - p) ^ j.val) ^ 2 *
            ∑ w : ZMod (m ^ (N + 1)),
              (if w.val % m = 1 then
                permResolvent (affinePerm m g L N hcop) r f ((w.val / m : ℕ) : ZMod (m ^ N)) *
                permResolvent (affinePerm m g L N hcop) r f' ((w.val / m : ℕ) : ZMod (m ^ N))
              else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro w _; split <;> ring
      rw [hpull, sum_over_mod_one_fiber m N hm (fun y =>
        permResolvent (affinePerm m g L N hcop) r f y *
        permResolvent (affinePerm m g L N hcop) r f' y)]
    have hgeom_coeff :
        (m : ℝ)⁻¹ * (∑ j : Fin L, ((m : ℝ) * p * (1 - p) ^ j.val) ^ 2) =
          lamMAdic m p * (1 - r ^ 2) := by
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1mq2 : 1 - (1 - p) ^ 2 ≠ 0 := by nlinarith
      have h2mp : 2 - p ≠ 0 := by linarith
      have hsum_q2 : ∑ j : Fin L, ((1 - p) ^ 2) ^ j.val = (1 - ((1 - p) ^ 2) ^ L) / (1 - (1 - p) ^ 2) := by
        rw [Fin.sum_univ_eq_sum_range]
        have h := geom_sum_mul ((1 - p) ^ 2) L
        have hne : (1 - p) ^ 2 - 1 ≠ 0 := by nlinarith
        have h2 : ∑ i ∈ Finset.range L, ((1 - p) ^ 2) ^ i =
            (((1 - p) ^ 2) ^ L - 1) / ((1 - p) ^ 2 - 1) := eq_div_of_mul_eq hne h
        rw [h2]
        field_simp [h1mq2, hne]
        ring
      have hsq_split : ∑ j : Fin L, ((m : ℝ) * p * (1 - p) ^ j.val) ^ 2 =
          ((m : ℝ) * p) ^ 2 * ∑ j : Fin L, ((1 - p) ^ 2) ^ j.val := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [mul_pow, ← pow_mul, mul_comm j.val 2, pow_mul]
      rw [hsq_split, hsum_q2]
      have hr2_eq : ((1 - p) ^ 2) ^ L = r ^ 2 := by
        dsimp only [r]; rw [← pow_mul, ← pow_mul, mul_comm]
      rw [hr2_eq]
      unfold lamMAdic
      field_simp [hm_ne, h1mq2, h2mp]
      ring
    calc
      (m : ℝ)⁻¹ * ∑ u : ZMod (m ^ (N + 1)),
            liftOp m g L hcop p v_min N f u * liftOp m g L hcop p v_min N f' u
          = (m : ℝ)⁻¹ * ∑ u : ZMod (m ^ (N + 1)), ∑ j : Fin L,
              if ((g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * u).val % m = 1 then
                ((m : ℝ) * p * (1 - p) ^ j.val) ^ 2 *
                  (permResolvent (affinePerm m g L N hcop) r f
                    ((((g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * u).val / m : ℕ) : ZMod (m ^ N)) *
                   permResolvent (affinePerm m g L N hcop) r f'
                    ((((g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * u).val / m : ℕ) : ZMod (m ^ N)))
              else 0 := by
            congr 1; apply Finset.sum_congr rfl; intro u _; exact hprod_u u
      _ = (m : ℝ)⁻¹ * ∑ j : Fin L,
            ((m : ℝ) * p * (1 - p) ^ j.val) ^ 2 *
              ∑ y : ZMod (m ^ N),
                permResolvent (affinePerm m g L N hcop) r f y *
                  permResolvent (affinePerm m g L N hcop) r f' y := by
            congr 1
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro j _; exact hsum_j j
      _ = ((m : ℝ)⁻¹ * ∑ j : Fin L, ((m : ℝ) * p * (1 - p) ^ j.val) ^ 2) *
            ∑ y : ZMod (m ^ N),
              permResolvent (affinePerm m g L N hcop) r f y *
                permResolvent (affinePerm m g L N hcop) r f' y := by
            rw [← Finset.sum_mul, mul_assoc]
      _ = lamMAdic m p * ((1 - r ^ 2) *
            ∑ y : ZMod (m ^ N),
              permResolvent (affinePerm m g L N hcop) r f y *
                permResolvent (affinePerm m g L N hcop) r f' y) := by
            rw [hgeom_coeff, mul_assoc]
      _ = lamMAdic m p * ∑ y : ZMod (m ^ N), f y * permPoisson (affinePerm m g L N hcop) r f' y := by
            rw [permResolvent_gram_eq_permPoisson (affinePerm m g L N hcop) hr_abs f f']
  refine ⟨hpart1, hpart2, ?_⟩
  intro f
  have hgram := hpart2 f f
  have hsq_lhs :
      (m : ℝ)⁻¹ * ∑ u : ZMod (m ^ (N + 1)), (liftOp m g L hcop p v_min N f u) ^ 2 =
      lamMAdic m p * ((1 - r ^ 2) * ∑ y : ZMod (m ^ N), (permResolvent (affinePerm m g L N hcop) r f y) ^ 2) := by
    have h1 : ∑ u : ZMod (m ^ (N + 1)), (liftOp m g L hcop p v_min N f u) ^ 2 =
        ∑ u : ZMod (m ^ (N + 1)), liftOp m g L hcop p v_min N f u * liftOp m g L hcop p v_min N f u := by
      apply Finset.sum_congr rfl; intro u _; ring
    have h2 : ∑ y : ZMod (m ^ N), (permResolvent (affinePerm m g L N hcop) r f y) ^ 2 =
        ∑ y : ZMod (m ^ N), permResolvent (affinePerm m g L N hcop) r f y *
          permResolvent (affinePerm m g L N hcop) r f y := by
      apply Finset.sum_congr rfl; intro y _; ring
    rw [h1, hgram, ← permResolvent_gram_eq_permPoisson (affinePerm m g L N hcop) hr_abs f f, h2]
  have hlam_nn : 0 ≤ lamMAdic m p := by
    unfold lamMAdic
    have h2mp : 0 < 2 - p := by linarith
    positivity
  have hnb := permResolvent_norm_bounds (affinePerm m g L N hcop) hr0 hr1 f
  rw [hsq_lhs]
  constructor
  · calc
      lamMAdic m p * ((1 - r) / (1 + r)) * ∑ y : ZMod (m ^ N), (f y) ^ 2
          = lamMAdic m p * ((1 - r) / (1 + r) * ∑ y : ZMod (m ^ N), (f y) ^ 2) := by ring
      _ ≤ lamMAdic m p * ((1 - r ^ 2) * ∑ y : ZMod (m ^ N), (permResolvent (affinePerm m g L N hcop) r f y) ^ 2) :=
            mul_le_mul_of_nonneg_left hnb.1 hlam_nn
  · calc
      lamMAdic m p * ((1 - r ^ 2) * ∑ y : ZMod (m ^ N), (permResolvent (affinePerm m g L N hcop) r f y) ^ 2)
          ≤ lamMAdic m p * ((1 + r) / (1 - r) * ∑ y : ZMod (m ^ N), (f y) ^ 2) :=
            mul_le_mul_of_nonneg_left hnb.2 hlam_nn
      _ = lamMAdic m p * ((1 + r) / (1 - r)) * ∑ y : ZMod (m ^ N), (f y) ^ 2 := by ring

/-!
### Section 1D: Intertwining, Martingale Property, Shell Lifting, & Multiplicative Poisson Product
-/

private lemma zmodProj_affinePerm (m g L N : ℕ) (hcop : Nat.Coprime g m)
    (y : ZMod (m ^ (N + 1))) :
    zmodProj m N (affinePerm m g L (N + 1) hcop y) =
      affinePerm m g L N hcop (zmodProj m N y) := by
  unfold affinePerm
  simp only [Equiv.coe_fn_mk, IsUnit.unit_spec, map_add, map_mul, map_natCast]

private lemma zmodProj_val (m N : ℕ) [NeZero m] (w : ZMod (m ^ (N + 1))) :
    (zmodProj m N w).val = w.val % m ^ N := by
  have hw : w = (w.val : ZMod (m ^ (N + 1))) := (ZMod.natCast_zmod_val w).symm
  conv_lhs => rw [hw]
  rw [map_natCast, ZMod.val_natCast]

private lemma zmodProj_val_mod (m N : ℕ) [NeZero m] (_hm : 2 ≤ m) (w : ZMod (m ^ (N + 2))) :
    (zmodProj m (N + 1) w).val % m = w.val % m := by
  have hdvd2 : m ∣ m ^ (N + 1) := dvd_pow_self m (Nat.succ_ne_zero N)
  rw [zmodProj_val m (N + 1) w, Nat.mod_mod_of_dvd w.val hdvd2]

private lemma zmodProj_div_m (m N : ℕ) [NeZero m] (hm : 2 ≤ m) (w : ZMod (m ^ (N + 2))) :
    zmodProj m N ((w.val / m : ℕ) : ZMod (m ^ (N + 1))) =
      (((zmodProj m (N + 1) w).val / m : ℕ) : ZMod (m ^ N)) := by
  rw [map_natCast, zmodProj_val m (N + 1) w]
  have hdiv : w.val / m = (w.val % m ^ (N + 1)) / m + m ^ N * (w.val / m ^ (N + 1)) := by
    have hsplit := Nat.mod_add_div w.val (m ^ (N + 1))
    have hpow : m ^ (N + 1) = m * m ^ N := by rw [pow_succ']
    have h1 : w.val = w.val % m ^ (N + 1) + m * (m ^ N * (w.val / m ^ (N + 1))) := by
      calc
        w.val = w.val % m ^ (N + 1) + m ^ (N + 1) * (w.val / m ^ (N + 1)) := hsplit.symm
        _ = w.val % m ^ (N + 1) + m * (m ^ N * (w.val / m ^ (N + 1))) := by rw [hpow]; ring
    conv_lhs => rw [h1]
    rw [Nat.add_mul_div_left _ _ (by omega : 0 < m)]
  rw [hdiv, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]

private lemma liftOp_pullLevel (m g L : ℕ) [NeZero m] (hm : 2 ≤ m) (hL : 1 ≤ L) (hcop : Nat.Coprime g m)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min N : ℕ)
    (f : ZMod (m ^ N) → ℝ) (u : ZMod (m ^ (N + 2))) :
    liftOp m g L hcop p v_min (N + 1) (pullLevel m N f) u =
      pullLevel m (N + 1) (liftOp m g L hcop p v_min N f) u := by
  have hr : |(1 - p) ^ L| < 1 := by
    rw [abs_of_nonneg (pow_nonneg (by linarith) L)]
    exact pow_lt_one₀ (by linarith) (by linarith) (by omega)
  unfold liftOp pullLevel
  apply Finset.sum_congr rfl
  intro j _
  have hproj_mul :
      zmodProj m (N + 1) ((g : ZMod (m ^ (N + 2))) ^ (v_min + j.val) * u) =
        (g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * zmodProj m (N + 1) u := by
    simp only [map_mul, map_pow, map_natCast]
  have hmod :
      (((g : ZMod (m ^ (N + 2))) ^ (v_min + j.val) * u).val % m) =
        (((g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * zmodProj m (N + 1) u).val % m) := by
    rw [← hproj_mul, zmodProj_val_mod m N hm]
  rw [hmod]
  split_ifs with h1
  · congr 1
    rw [permResolvent_intertwine (affinePerm m g L (N + 1) hcop) (affinePerm m g L N hcop)
        (zmodProj m N) (zmodProj_affinePerm m g L N hcop) hr f]
    rw [zmodProj_div_m m N hm, hproj_mul]
  · rfl

private lemma fiber_sum_perm_intertwine {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (eα : Equiv.Perm α) (eβ : Equiv.Perm β) (π : α → β)
    (hπ : ∀ x, π (eα x) = eβ (π x)) (f : α → ℝ) (y : β) :
    ∑ u ∈ Finset.univ.filter (fun u : α => π u = y), f (eα u) =
      ∑ v ∈ Finset.univ.filter (fun v : α => π v = eβ y), f v := by
  refine Finset.sum_bij (fun u _ => eα u) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro u hu
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨Finset.mem_univ _, by rw [hπ u, hu.2]⟩
  · intro u₁ _ u₂ _ h; exact eα.injective h
  · intro v hv
    rw [Finset.mem_filter] at hv
    refine ⟨eα.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eα.apply_symm_apply v⟩
    apply eβ.injective
    rw [← hπ (eα.symm v), eα.apply_symm_apply, hv.2]

private lemma fiberAvg_permResolvent (m g L : ℕ) [NeZero m] (hcop : Nat.Coprime g m)
    {r : ℝ} (hr : |r| < 1) (N : ℕ) (f : ZMod (m ^ (N + 1)) → ℝ) (y : ZMod (m ^ N)) :
    fiberAvg m N (permResolvent (affinePerm m g L (N + 1) hcop) r f) y =
      permResolvent (affinePerm m g L N hcop) r (fiberAvg m N f) y := by
  let u : ZMod (m ^ N) → ℝ := fiberAvg m N (permResolvent (affinePerm m g L (N + 1) hcop) r f)
  have hu : ∀ z, u z - r * u (affinePerm m g L N hcop z) = fiberAvg m N f z := by
    intro z
    dsimp only [u]
    unfold fiberAvg
    have hshift :
        ∑ v ∈ Finset.univ.filter (fun v : ZMod (m ^ (N + 1)) => zmodProj m N v = affinePerm m g L N hcop z),
          permResolvent (affinePerm m g L (N + 1) hcop) r f v =
        ∑ v ∈ Finset.univ.filter (fun v : ZMod (m ^ (N + 1)) => zmodProj m N v = z),
          permResolvent (affinePerm m g L (N + 1) hcop) r f (affinePerm m g L (N + 1) hcop v) :=
      (fiber_sum_perm_intertwine (affinePerm m g L (N + 1) hcop) (affinePerm m g L N hcop)
        (zmodProj m N) (zmodProj_affinePerm m g L N hcop) _ z).symm
    rw [hshift]
    calc
      (m : ℝ)⁻¹ * ∑ v ∈ Finset.univ.filter (fun v => zmodProj m N v = z),
            permResolvent (affinePerm m g L (N + 1) hcop) r f v -
          r * ((m : ℝ)⁻¹ * ∑ v ∈ Finset.univ.filter (fun v => zmodProj m N v = z),
            permResolvent (affinePerm m g L (N + 1) hcop) r f (affinePerm m g L (N + 1) hcop v))
          = (m : ℝ)⁻¹ * ∑ v ∈ Finset.univ.filter (fun v => zmodProj m N v = z),
              (permResolvent (affinePerm m g L (N + 1) hcop) r f v -
                r * permResolvent (affinePerm m g L (N + 1) hcop) r f (affinePerm m g L (N + 1) hcop v)) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
      _ = (m : ℝ)⁻¹ * ∑ v ∈ Finset.univ.filter (fun v => zmodProj m N v = z), f v := by
            congr 1; apply Finset.sum_congr rfl; intro v _
            exact permResolvent_spec (affinePerm m g L (N + 1) hcop) hr f v
  exact congrFun (permResolvent_unique (affinePerm m g L N hcop) hr (fiberAvg m N f) u hu) y

private lemma fiber_div_m_sum (m N : ℕ) [NeZero m] (hm : 2 ≤ m) (F : ZMod (m ^ (N + 1)) → ℝ)
    (w₀ : ZMod (m ^ (N + 1))) :
    ∑ w ∈ Finset.univ.filter (fun w : ZMod (m ^ (N + 2)) => zmodProj m (N + 1) w = w₀),
        F ((w.val / m : ℕ) : ZMod (m ^ (N + 1))) =
      ∑ y ∈ Finset.univ.filter (fun y : ZMod (m ^ (N + 1)) =>
          zmodProj m N y = ((w₀.val / m : ℕ) : ZMod (m ^ N))), F y := by
  refine Finset.sum_bij (fun w _ => ((w.val / m : ℕ) : ZMod (m ^ (N + 1)))) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro w hw
    rw [Finset.mem_filter] at hw ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [zmodProj_div_m m N hm w, hw.2]
  · intro w₁ hw₁ w₂ hw₂ heq
    have h1 := (Finset.mem_filter.mp hw₁).2
    have h2 := (Finset.mem_filter.mp hw₂).2
    have hlt1 : w₁.val / m < m ^ (N + 1) :=
      Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using w₁.val_lt)
    have hlt2 : w₂.val / m < m ^ (N + 1) :=
      Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using w₂.val_lt)
    have hdiv : w₁.val / m = w₂.val / m := by
      have h := congrArg ZMod.val heq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h
      exact h
    have hmod : w₁.val % m = w₂.val % m := by
      rw [← zmodProj_val_mod m N hm w₁, ← zmodProj_val_mod m N hm w₂, h1, h2]
    apply ZMod.val_injective (m ^ (N + 2))
    rw [← Nat.div_add_mod w₁.val m, ← Nat.div_add_mod w₂.val m, hdiv, hmod]
  · intro y hy
    have hy' := (Finset.mem_filter.mp hy).2
    have hy_mod : y.val % m ^ N = w₀.val / m := by
      have h := congrArg ZMod.val hy'
      rw [zmodProj_val m N y, ZMod.val_natCast] at h
      have hlt : w₀.val / m < m ^ N :=
        Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using w₀.val_lt)
      rw [Nat.mod_eq_of_lt hlt] at h
      exact h
    let k : ℕ := y.val / m ^ N
    have hk_lt : k < m :=
      Nat.div_lt_of_lt_mul (by simpa [pow_succ] using y.val_lt)
    let w_nat : ℕ := w₀.val + k * m ^ (N + 1)
    have hw_lt : w_nat < m ^ (N + 2) := by
      have hw0 := w₀.val_lt
      have hpow : m ^ (N + 2) = m * m ^ (N + 1) := by rw [pow_succ']
      have hk1 : (k + 1) * m ^ (N + 1) ≤ m * m ^ (N + 1) := Nat.mul_le_mul_right _ hk_lt
      dsimp only [w_nat]; linarith
    let w : ZMod (m ^ (N + 2)) := (w_nat : ZMod (m ^ (N + 2)))
    have hw_val : w.val = w_nat := by
      dsimp only [w]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hw_lt]
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · apply ZMod.val_injective (m ^ (N + 1))
      rw [zmodProj_val m (N + 1) w, hw_val]
      dsimp only [w_nat]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt w₀.val_lt]
    · apply ZMod.val_injective (m ^ (N + 1))
      have hdiv_w : w.val / m = y.val := by
        rw [hw_val]
        dsimp only [w_nat]
        have hmul_k : k * m ^ (N + 1) = (k * m ^ N) * m := by rw [pow_succ]; ring
        rw [hmul_k, Nat.add_mul_div_right _ _ (by omega : 0 < m), ← hy_mod]
        have hsplit := Nat.mod_add_div y.val (m ^ N)
        dsimp only [k]
        linarith
      rw [hdiv_w, ZMod.val_natCast, Nat.mod_eq_of_lt y.val_lt]

private lemma fiberAvg_liftOp (m g L : ℕ) [NeZero m] (hm : 2 ≤ m) (hL : 1 ≤ L) (hcop : Nat.Coprime g m)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min N : ℕ)
    (f : ZMod (m ^ (N + 1)) → ℝ) (x : ZMod (m ^ (N + 1))) :
    fiberAvg m (N + 1) (liftOp m g L hcop p v_min (N + 1) f) x =
      liftOp m g L hcop p v_min N (fiberAvg m N f) x := by
  have hr : |(1 - p) ^ L| < 1 := by
    rw [abs_of_nonneg (pow_nonneg (by linarith) L)]
    exact pow_lt_one₀ (by linarith) (by linarith) (by omega)
  unfold fiberAvg liftOp
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hmod_fiber : ∀ u ∈ Finset.univ.filter (fun u : ZMod (m ^ (N + 2)) => zmodProj m (N + 1) u = x),
      ((g : ZMod (m ^ (N + 2))) ^ (v_min + j.val) * u).val % m =
        ((g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * x).val % m := by
    intro u hu
    have hux := (Finset.mem_filter.mp hu).2
    rw [← zmodProj_val_mod m N hm, map_mul, map_pow, map_natCast, hux]
  by_cases h1 : ((g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * x).val % m = 1
  · simp only [h1, ↓reduceIte]
    have hsum_eq :
        ∑ u ∈ Finset.univ.filter (fun u : ZMod (m ^ (N + 2)) => zmodProj m (N + 1) u = x),
          (if ((g : ZMod (m ^ (N + 2))) ^ (v_min + j.val) * u).val % m = 1 then
            (m : ℝ) * p * (1 - p) ^ j.val *
              permResolvent (affinePerm m g L (N + 1) hcop) ((1 - p) ^ L) f
                ((((g : ZMod (m ^ (N + 2))) ^ (v_min + j.val) * u).val / m : ℕ) : ZMod (m ^ (N + 1)))
          else 0) =
        ((m : ℝ) * p * (1 - p) ^ j.val) *
          ∑ u ∈ Finset.univ.filter (fun u : ZMod (m ^ (N + 2)) => zmodProj m (N + 1) u = x),
            permResolvent (affinePerm m g L (N + 1) hcop) ((1 - p) ^ L) f
              ((((g : ZMod (m ^ (N + 2))) ^ (v_min + j.val) * u).val / m : ℕ) : ZMod (m ^ (N + 1))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      rw [hmod_fiber u hu, h1]
      simp
    rw [hsum_eq]
    have hcop_j2 : Nat.Coprime (g ^ (v_min + j.val)) (m ^ (N + 2)) :=
      (hcop.pow_left (v_min + j.val)).pow_right (N + 2)
    have hcop_j1 : Nat.Coprime (g ^ (v_min + j.val)) (m ^ (N + 1)) :=
      (hcop.pow_left (v_min + j.val)).pow_right (N + 1)
    have hu2 : IsUnit ((g ^ (v_min + j.val) : ℕ) : ZMod (m ^ (N + 2))) :=
      (ZMod.isUnit_iff_coprime _ _).mpr hcop_j2
    have hu1 : IsUnit ((g ^ (v_min + j.val) : ℕ) : ZMod (m ^ (N + 1))) :=
      (ZMod.isUnit_iff_coprime _ _).mpr hcop_j1
    let e2 : Equiv.Perm (ZMod (m ^ (N + 2))) := mulUnitPerm hu2.unit
    let e1 : Equiv.Perm (ZMod (m ^ (N + 1))) := mulUnitPerm hu1.unit
    have hπ_e : ∀ u : ZMod (m ^ (N + 2)), zmodProj m (N + 1) (e2 u) = e1 (zmodProj m (N + 1) u) := by
      intro u
      change zmodProj m (N + 1) (((g ^ (v_min + j.val) : ℕ) : ZMod (m ^ (N + 2))) * u) =
        ((g ^ (v_min + j.val) : ℕ) : ZMod (m ^ (N + 1))) * zmodProj m (N + 1) u
      simp only [map_mul, map_natCast]
    have he2_eq : ∀ u : ZMod (m ^ (N + 2)), (g : ZMod (m ^ (N + 2))) ^ (v_min + j.val) * u = e2 u := by
      intro u
      change (g : ZMod (m ^ (N + 2))) ^ (v_min + j.val) * u =
        ((g ^ (v_min + j.val) : ℕ) : ZMod (m ^ (N + 2))) * u
      push_cast; rfl
    have he1_eq : (g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * x = e1 x := by
      change (g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * x =
        ((g ^ (v_min + j.val) : ℕ) : ZMod (m ^ (N + 1))) * x
      push_cast; rfl
    simp_rw [he2_eq]
    rw [fiber_sum_perm_intertwine e2 e1 (zmodProj m (N + 1)) hπ_e
          (fun w => permResolvent (affinePerm m g L (N + 1) hcop) ((1 - p) ^ L) f ((w.val / m : ℕ) : ZMod (m ^ (N + 1)))) x]
    rw [fiber_div_m_sum m N hm _ (e1 x), ← he1_eq]
    have havg := fiberAvg_permResolvent m g L hcop hr N f
      ((((g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * x).val / m : ℕ) : ZMod (m ^ N))
    unfold fiberAvg at havg
    calc
      (m : ℝ)⁻¹ * ((m : ℝ) * p * (1 - p) ^ j.val *
          ∑ y ∈ Finset.univ.filter (fun y => zmodProj m N y =
            ((((g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * x).val / m : ℕ) : ZMod (m ^ N))),
            permResolvent (affinePerm m g L (N + 1) hcop) ((1 - p) ^ L) f y)
          = (m : ℝ) * p * (1 - p) ^ j.val *
              ((m : ℝ)⁻¹ * ∑ y ∈ Finset.univ.filter (fun y => zmodProj m N y =
                ((((g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * x).val / m : ℕ) : ZMod (m ^ N))),
                permResolvent (affinePerm m g L (N + 1) hcop) ((1 - p) ^ L) f y) := by ring
      _ = (m : ℝ) * p * (1 - p) ^ j.val *
            permResolvent (affinePerm m g L N hcop) ((1 - p) ^ L)
              (fun z => (m : ℝ)⁻¹ * ∑ u ∈ Finset.univ.filter (fun u => zmodProj m N u = z), f u)
              ((((g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * x).val / m : ℕ) : ZMod (m ^ N)) := by
            rw [havg]
  · simp only [h1, ↓reduceIte]
    have hzero :
        ∑ u ∈ Finset.univ.filter (fun u : ZMod (m ^ (N + 2)) => zmodProj m (N + 1) u = x),
          (if ((g : ZMod (m ^ (N + 2))) ^ (v_min + j.val) * u).val % m = 1 then
            (m : ℝ) * p * (1 - p) ^ j.val *
              permResolvent (affinePerm m g L (N + 1) hcop) ((1 - p) ^ L) f
                ((((g : ZMod (m ^ (N + 2))) ^ (v_min + j.val) * u).val / m : ℕ) : ZMod (m ^ (N + 1)))
          else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      rw [hmod_fiber u hu]
      simp [h1]
    rw [hzero, mul_zero]

private lemma zmod_pow_zero_eq {m : ℕ} [NeZero m] (a b : ZMod (m ^ 0)) : a = b := by
  apply ZMod.val_injective (m ^ 0)
  have ha : a.val < 1 := by simpa [pow_zero] using a.val_lt
  have hb : b.val < 1 := by simpa [pow_zero] using b.val_lt
  omega

private lemma iterDensity_martingale (m g L : ℕ) [NeZero m] (hm : 2 ≤ m) (hL : 1 ≤ L) (hcop : Nat.Coprime g m)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min : ℕ) :
    ∀ (N : ℕ) (x : ZMod (m ^ N)),
      fiberAvg m N (iterDensity m g L hcop p v_min (N + 1)) x =
        iterDensity m g L hcop p v_min N x := by
  intro N
  induction N with
  | zero =>
    intro x
    have hr : |(1 - p) ^ L| < 1 := by
      rw [abs_of_nonneg (pow_nonneg (by linarith) L)]
      exact pow_lt_one₀ (by linarith) (by linarith) (by omega)
    unfold fiberAvg iterDensity liftOp
    have hfilt : Finset.univ.filter (fun u : ZMod (m ^ 1) => zmodProj m 0 u = x) = Finset.univ := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (zmod_pow_zero_eq (m := m) _ _)
    rw [hfilt, Finset.sum_comm]
    have hsum_j : ∀ j : Fin L,
        ∑ u : ZMod (m ^ 1),
          (if ((g : ZMod (m ^ 1)) ^ (v_min + j.val) * u).val % m = 1 then
            (m : ℝ) * p * (1 - p) ^ j.val *
              permResolvent (affinePerm m g L 0 hcop) ((1 - p) ^ L) (fun _ => 1)
                ((((g : ZMod (m ^ 1)) ^ (v_min + j.val) * u).val / m : ℕ) : ZMod (m ^ 0))
          else 0) =
        (m : ℝ) * p * (1 - p) ^ j.val * (1 - (1 - p) ^ L)⁻¹ := by
      intro j
      have hcop_j : Nat.Coprime (g ^ (v_min + j.val)) (m ^ 1) :=
        (hcop.pow_left (v_min + j.val)).pow_right 1
      have hu_j : IsUnit ((g ^ (v_min + j.val) : ℕ) : ZMod (m ^ 1)) :=
        (ZMod.isUnit_iff_coprime _ _).mpr hcop_j
      let e_j : Equiv.Perm (ZMod (m ^ 1)) := mulUnitPerm hu_j.unit
      have he_eq : ∀ u : ZMod (m ^ 1), (g : ZMod (m ^ 1)) ^ (v_min + j.val) * u = e_j u := by
        intro u
        change (g : ZMod (m ^ 1)) ^ (v_min + j.val) * u = ((g ^ (v_min + j.val) : ℕ) : ZMod (m ^ 1)) * u
        push_cast; rfl
      simp_rw [he_eq, permResolvent_const _ hr 1, one_div]
      rw [Equiv.sum_comp e_j (fun w =>
        if w.val % m = 1 then (m : ℝ) * p * (1 - p) ^ j.val * (1 - (1 - p) ^ L)⁻¹ else 0)]
      have hsum1 := sum_over_mod_one_fiber m 0 hm
        (fun _ => (m : ℝ) * p * (1 - p) ^ j.val * (1 - (1 - p) ^ L)⁻¹)
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, pow_zero, one_nsmul] at hsum1
      exact hsum1
    have hgeom : ∑ j : Fin L, (1 - p) ^ j.val = (1 - (1 - p) ^ L) / p := by
      rw [Fin.sum_univ_eq_sum_range]
      have h := geom_sum_mul (1 - p) L
      have hne : (1 - p) - 1 ≠ 0 := by linarith
      have h2 : ∑ i ∈ Finset.range L, (1 - p) ^ i = ((1 - p) ^ L - 1) / ((1 - p) - 1) :=
        eq_div_of_mul_eq hne h
      rw [h2]
      have hpne : p ≠ 0 := ne_of_gt hp0
      field_simp [hne, hpne]
      ring
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1mr : 1 - (1 - p) ^ L ≠ 0 := by
      have : (1 - p) ^ L < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
      linarith
    have hp_ne : p ≠ 0 := ne_of_gt hp0
    have hsum_all :
        ∑ j : Fin L, ∑ u : ZMod (m ^ 1),
          (if ((g : ZMod (m ^ 1)) ^ (v_min + j.val) * u).val % m = 1 then
            (m : ℝ) * p * (1 - p) ^ j.val *
              permResolvent (affinePerm m g L 0 hcop) ((1 - p) ^ L) (fun _ => 1)
                ((((g : ZMod (m ^ 1)) ^ (v_min + j.val) * u).val / m : ℕ) : ZMod (m ^ 0))
          else 0) =
        ∑ j : Fin L, (m : ℝ) * p * (1 - p) ^ j.val * (1 - (1 - p) ^ L)⁻¹ :=
      Finset.sum_congr rfl (fun j _ => hsum_j j)
    calc
      (m : ℝ)⁻¹ * ∑ j : Fin L, ∑ u : ZMod (m ^ 1),
          (if ((g : ZMod (m ^ 1)) ^ (v_min + j.val) * u).val % m = 1 then
            (m : ℝ) * p * (1 - p) ^ j.val *
              permResolvent (affinePerm m g L 0 hcop) ((1 - p) ^ L) (fun _ => 1)
                ((((g : ZMod (m ^ 1)) ^ (v_min + j.val) * u).val / m : ℕ) : ZMod (m ^ 0))
          else 0)
          = (m : ℝ)⁻¹ * ∑ j : Fin L, (m : ℝ) * p * (1 - p) ^ j.val * (1 - (1 - p) ^ L)⁻¹ := by
            rw [hsum_all]
      _ = (m : ℝ)⁻¹ * ((m : ℝ) * p * (1 - (1 - p) ^ L)⁻¹ * ∑ j : Fin L, (1 - p) ^ j.val) := by
            congr 1; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      _ = (m : ℝ)⁻¹ * ((m : ℝ) * p * (1 - (1 - p) ^ L)⁻¹ * ((1 - (1 - p) ^ L) / p)) := by
            rw [hgeom]
      _ = 1 := by field_simp [hm_ne, h1mr, hp_ne]
  | succ N ih =>
    intro x
    change fiberAvg m (N + 1) (liftOp m g L hcop p v_min (N + 1) (iterDensity m g L hcop p v_min (N + 1))) x =
      liftOp m g L hcop p v_min N (iterDensity m g L hcop p v_min N) x
    rw [fiberAvg_liftOp m g L hm hL hcop hp0 hp1 v_min N]
    have hfun : fiberAvg m N (iterDensity m g L hcop p v_min (N + 1)) = iterDensity m g L hcop p v_min N :=
      funext ih
    rw [hfun]

private lemma shellIncrement_orthog_pull (m g L : ℕ) [NeZero m] (hm : 2 ≤ m) (hL : 1 ≤ L)
    (hcop : Nat.Coprime g m) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min N : ℕ)
    (f : ZMod (m ^ N) → ℝ) :
    ∑ u : ZMod (m ^ (N + 1)), shellIncrement m g L hcop p v_min (N + 1) u * pullLevel m N f u = 0 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfib_card : ∀ x : ZMod (m ^ N),
      (Finset.univ.filter (fun u : ZMod (m ^ (N + 1)) => zmodProj m N u = x)).card = m := by
    intro x
    have hbij :
        (Finset.univ.filter (fun u : ZMod (m ^ (N + 1)) => zmodProj m N u = x)).card =
          (Finset.univ : Finset (Fin m)).card := by
      refine Finset.card_bij (fun u _ => ⟨u.val / m ^ N, Nat.div_lt_of_lt_mul (by simpa [pow_succ] using u.val_lt)⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro u₁ hu₁ u₂ hu₂ heq
        have h1 := (Finset.mem_filter.mp hu₁).2
        have h2 := (Finset.mem_filter.mp hu₂).2
        have hmod1 : u₁.val % m ^ N = x.val := by
          have h := congrArg ZMod.val h1; rw [zmodProj_val m N u₁] at h; exact h
        have hmod2 : u₂.val % m ^ N = x.val := by
          have h := congrArg ZMod.val h2; rw [zmodProj_val m N u₂] at h; exact h
        have hdiv : u₁.val / m ^ N = u₂.val / m ^ N := congrArg Fin.val heq
        apply ZMod.val_injective (m ^ (N + 1))
        rw [← Nat.div_add_mod u₁.val (m ^ N), ← Nat.div_add_mod u₂.val (m ^ N), hdiv, hmod1, hmod2]
      · intro k _
        let unat : ℕ := x.val + k.val * m ^ N
        have hlt : unat < m ^ (N + 1) := by
          have hx := x.val_lt
          have hpow : m ^ (N + 1) = m * m ^ N := by rw [pow_succ']
          have hk1 : (k.val + 1) * m ^ N ≤ m * m ^ N := Nat.mul_le_mul_right _ k.isLt
          dsimp only [unat]; linarith
        let u : ZMod (m ^ (N + 1)) := (unat : ZMod (m ^ (N + 1)))
        have hu_val : u.val = unat := by dsimp only [u]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · apply ZMod.val_injective (m ^ N)
          rw [zmodProj_val m N u, hu_val]
          dsimp only [unat]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.val_lt]
        · apply Fin.ext
          dsimp only
          rw [hu_val]
          dsimp only [unat]
          rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega : 0 < m)),
            Nat.div_eq_of_lt x.val_lt, zero_add]
    simpa using hbij
  rw [← Finset.sum_fiberwise_of_maps_to (g := zmodProj m N) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_eq_zero
  intro x _
  have hmart := iterDensity_martingale m g L hm hL hcop hp0 hp1 v_min N x
  unfold fiberAvg at hmart
  have hsum_h :
      ∑ u ∈ Finset.univ.filter (fun u : ZMod (m ^ (N + 1)) => zmodProj m N u = x),
        iterDensity m g L hcop p v_min (N + 1) u =
      (m : ℝ) * iterDensity m g L hcop p v_min N x := by
    have h1 := congrArg ((m : ℝ) * ·) hmart
    rw [mul_inv_cancel_left₀ hm_ne] at h1
    exact h1
  calc
    ∑ u ∈ Finset.univ.filter (fun u => zmodProj m N u = x),
        shellIncrement m g L hcop p v_min (N + 1) u * pullLevel m N f u
        = ∑ u ∈ Finset.univ.filter (fun u => zmodProj m N u = x),
            (iterDensity m g L hcop p v_min (N + 1) u - iterDensity m g L hcop p v_min N x) * f x := by
          apply Finset.sum_congr rfl
          intro u hu
          have hux := (Finset.mem_filter.mp hu).2
          change (iterDensity m g L hcop p v_min (N + 1) u -
            iterDensity m g L hcop p v_min N (zmodProj m N u)) * f (zmodProj m N u) = _
          rw [hux]
    _ = ((∑ u ∈ Finset.univ.filter (fun u => zmodProj m N u = x),
            iterDensity m g L hcop p v_min (N + 1) u) -
          ∑ _u ∈ Finset.univ.filter (fun u => zmodProj m N u = x),
            iterDensity m g L hcop p v_min N x) * f x := by
          rw [← Finset.sum_mul, Finset.sum_sub_distrib]
    _ = ((m : ℝ) * iterDensity m g L hcop p v_min N x -
          (m : ℝ) * iterDensity m g L hcop p v_min N x) * f x := by
          rw [hsum_h, Finset.sum_const, hfib_card x, nsmul_eq_mul]
    _ = 0 := by ring

private lemma sum_pullLevel_eq (m N : ℕ) [NeZero m] (hm : 2 ≤ m) (f : ZMod (m ^ N) → ℝ) :
    ∑ u : ZMod (m ^ (N + 1)), pullLevel m N f u = (m : ℝ) * ∑ x : ZMod (m ^ N), f x := by
  have hfib_card : ∀ x : ZMod (m ^ N),
      (Finset.univ.filter (fun u : ZMod (m ^ (N + 1)) => zmodProj m N u = x)).card = m := by
    intro x
    have hbij :
        (Finset.univ.filter (fun u : ZMod (m ^ (N + 1)) => zmodProj m N u = x)).card =
          (Finset.univ : Finset (Fin m)).card := by
      refine Finset.card_bij (fun u _ => ⟨u.val / m ^ N, Nat.div_lt_of_lt_mul (by simpa [pow_succ] using u.val_lt)⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro u₁ hu₁ u₂ hu₂ heq
        have h1 := (Finset.mem_filter.mp hu₁).2
        have h2 := (Finset.mem_filter.mp hu₂).2
        have hmod1 : u₁.val % m ^ N = x.val := by
          have h := congrArg ZMod.val h1; rw [zmodProj_val m N u₁] at h; exact h
        have hmod2 : u₂.val % m ^ N = x.val := by
          have h := congrArg ZMod.val h2; rw [zmodProj_val m N u₂] at h; exact h
        have hdiv : u₁.val / m ^ N = u₂.val / m ^ N := congrArg Fin.val heq
        apply ZMod.val_injective (m ^ (N + 1))
        rw [← Nat.div_add_mod u₁.val (m ^ N), ← Nat.div_add_mod u₂.val (m ^ N), hdiv, hmod1, hmod2]
      · intro k _
        let unat : ℕ := x.val + k.val * m ^ N
        have hlt : unat < m ^ (N + 1) := by
          have hx := x.val_lt
          have hpow : m ^ (N + 1) = m * m ^ N := by rw [pow_succ']
          have hk1 : (k.val + 1) * m ^ N ≤ m * m ^ N := Nat.mul_le_mul_right _ k.isLt
          dsimp only [unat]; linarith
        let u : ZMod (m ^ (N + 1)) := (unat : ZMod (m ^ (N + 1)))
        have hu_val : u.val = unat := by dsimp only [u]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · apply ZMod.val_injective (m ^ N)
          rw [zmodProj_val m N u, hu_val]
          dsimp only [unat]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.val_lt]
        · apply Fin.ext
          dsimp only
          rw [hu_val]
          dsimp only [unat]
          rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega : 0 < m)),
            Nat.div_eq_of_lt x.val_lt, zero_add]
    simpa using hbij
  rw [← Finset.sum_fiberwise_of_maps_to (g := zmodProj m N) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  calc
    ∑ u ∈ Finset.univ.filter (fun u : ZMod (m ^ (N + 1)) => zmodProj m N u = x), pullLevel m N f u
        = ∑ _u ∈ Finset.univ.filter (fun u : ZMod (m ^ (N + 1)) => zmodProj m N u = x), f x := by
          apply Finset.sum_congr rfl; intro u hu
          unfold pullLevel; rw [(Finset.mem_filter.mp hu).2]
    _ = (m : ℝ) * f x := by rw [Finset.sum_const, hfib_card x, nsmul_eq_mul]

private lemma shellIncrement_lift (m g L : ℕ) [NeZero m] (hm : 2 ≤ m) (hL : 1 ≤ L) (hcop : Nat.Coprime g m)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min N : ℕ) (u : ZMod (m ^ (N + 2))) :
    shellIncrement m g L hcop p v_min (N + 2) u =
      liftOp m g L hcop p v_min (N + 1) (shellIncrement m g L hcop p v_min (N + 1)) u := by
  have hr : |(1 - p) ^ L| < 1 := by
    rw [abs_of_nonneg (pow_nonneg (by linarith) L)]
    exact pow_lt_one₀ (by linarith) (by linarith) (by omega)
  have hpull := liftOp_pullLevel m g L hm hL hcop hp0 hp1 v_min N
    (iterDensity m g L hcop p v_min N) u
  have hsub_lift : ∀ f₁ f₂ : ZMod (m ^ (N + 1)) → ℝ,
      liftOp m g L hcop p v_min (N + 1) (fun y => f₁ y - f₂ y) u =
        liftOp m g L hcop p v_min (N + 1) f₁ u - liftOp m g L hcop p v_min (N + 1) f₂ u := by
    intro f₁ f₂
    unfold liftOp
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs
    · rw [permResolvent_sub _ hr f₁ f₂]; ring
    · ring
  change iterDensity m g L hcop p v_min (N + 2) u -
      pullLevel m (N + 1) (iterDensity m g L hcop p v_min (N + 1)) u =
    liftOp m g L hcop p v_min (N + 1)
      (fun y => iterDensity m g L hcop p v_min (N + 1) y -
        pullLevel m N (iterDensity m g L hcop p v_min N) y) u
  rw [hsub_lift, hpull]
  rfl

/-- **Theorem 1.2 (`[KP1A]`/`[KP1B]`): Exact Martingale Shell Lifting, Pythagorean Variance
Decomposition, and Multiplicative Shell-`L^2` Poisson Product Formula**. -/
theorem exact_martingale_shell_lifting_and_multiplicative_poisson_product
    (m g L : ℕ) [NeZero m] (hm : 2 ≤ m) (hL : 1 ≤ L) (hcop : Nat.Coprime g m)
    (hord : ∀ j₁ j₂ : Fin L, g ^ j₁.val % m = g ^ j₂.val % m → j₁ = j₂)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min : ℕ) :
    -- (1) Exact martingale property E[h_{N+1} | ℱ_N] = h_N
    (∀ (N : ℕ) (x : ZMod (m ^ N)),
      fiberAvg m N (iterDensity m g L hcop p v_min (N + 1)) x =
        iterDensity m g L hcop p v_min N x) ∧
    -- (2) Exact Pythagorean shell variance decomposition E[h_{N+1}^2] = E[h_N^2] + shellL2(N+1)
    (∀ (N : ℕ),
      expSq (iterDensity m g L hcop p v_min (N + 1)) =
        expSq (iterDensity m g L hcop p v_min N) + shellL2 m g L hcop p v_min (N + 1)) ∧
    -- (3) Exact shell lifting δ_{N+2} = ℒ_{v_min} δ_{N+1}
    (∀ (N : ℕ) (u : ZMod (m ^ (N + 2))),
      shellIncrement m g L hcop p v_min (N + 2) u =
        liftOp m g L hcop p v_min (N + 1) (shellIncrement m g L hcop p v_min (N + 1)) u) ∧
    -- (4) Exact Multiplicative Shell-L^2 Poisson Product Formula (with exact S^1 spectral atoms!)
    (∀ (N : ℕ),
      ∃ (atoms : List (ℝ × ℝ)),
        (∀ a ∈ atoms, 0 ≤ a.2) ∧
        (atoms.map Prod.snd).sum = shellL2 m g L hcop p v_min (N + 1) ∧
        shellL2 m g L hcop p v_min (N + 2) =
          lamMAdic m p * (atoms.map (fun a => a.2 * poissonKernel ((1 - p) ^ L) a.1)).sum ∧
        lamMAdic m p * ((1 - (1 - p) ^ L) / (1 + (1 - p) ^ L)) *
            shellL2 m g L hcop p v_min (N + 1) ≤
          shellL2 m g L hcop p v_min (N + 2) ∧
        shellL2 m g L hcop p v_min (N + 2) ≤
          lamMAdic m p * ((1 + (1 - p) ^ L) / (1 - (1 - p) ^ L)) *
            shellL2 m g L hcop p v_min (N + 1)) := by
  have hr : |(1 - p) ^ L| < 1 := by
    rw [abs_of_nonneg (pow_nonneg (by linarith) L)]
    exact pow_lt_one₀ (by linarith) (by linarith) (by omega)
  refine ⟨iterDensity_martingale m g L hm hL hcop hp0 hp1 v_min, ?_,
    shellIncrement_lift m g L hm hL hcop hp0 hp1 v_min, ?_⟩
  · intro N
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow_ne : ((m ^ N : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero N (by omega))
    have horth := shellIncrement_orthog_pull m g L hm hL hcop hp0 hp1 v_min N
      (iterDensity m g L hcop p v_min N)
    have hpull_sq := sum_pullLevel_eq m N hm (fun x => (iterDensity m g L hcop p v_min N x) ^ 2)
    have hsum_sq :
        ∑ u : ZMod (m ^ (N + 1)), (iterDensity m g L hcop p v_min (N + 1) u) ^ 2 =
        (m : ℝ) * ∑ x : ZMod (m ^ N), (iterDensity m g L hcop p v_min N x) ^ 2 +
          ∑ u : ZMod (m ^ (N + 1)), (shellIncrement m g L hcop p v_min (N + 1) u) ^ 2 := by
      have hdecomp : ∀ u : ZMod (m ^ (N + 1)),
          (iterDensity m g L hcop p v_min (N + 1) u) ^ 2 =
            (pullLevel m N (iterDensity m g L hcop p v_min N) u) ^ 2 +
            (shellIncrement m g L hcop p v_min (N + 1) u) ^ 2 +
            2 * (shellIncrement m g L hcop p v_min (N + 1) u *
              pullLevel m N (iterDensity m g L hcop p v_min N) u) := by
        intro u
        unfold shellIncrement
        ring
      simp_rw [hdecomp]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, horth, mul_zero, add_zero]
      congr 1
    unfold expSq shellL2 expSq
    rw [hsum_sq]
    have hcast : ((m ^ (N + 1) : ℕ) : ℝ) = (m : ℝ) * ((m ^ N : ℕ) : ℝ) := by
      push_cast [pow_succ']; ring
    rw [hcast]
    field_simp [hm_ne, hpow_ne]
  · intro N
    have hgram_sv := exact_polar_gram_poisson_operator_and_sv_enclosure
      m g L hm hL hcop hord hp0 hp1 v_min (N + 1)
    set δ := shellIncrement m g L hcop p v_min (N + 1)
    have hstep := hgram_sv.2.1 δ δ
    have hsv := hgram_sv.2.2 δ
    have hlift_sq :
        ∑ u : ZMod (m ^ (N + 2)), (shellIncrement m g L hcop p v_min (N + 2) u) ^ 2 =
        ∑ u : ZMod (m ^ (N + 2)), (liftOp m g L hcop p v_min (N + 1) δ u) ^ 2 := by
      apply Finset.sum_congr rfl
      intro u _
      rw [shellIncrement_lift m g L hm hL hcop hp0 hp1 v_min N u]
    have hcast : ((m ^ (N + 2) : ℕ) : ℝ) = (m : ℝ) * ((m ^ (N + 1) : ℕ) : ℝ) := by
      push_cast [pow_succ']; ring
    have hscale : ((m ^ (N + 1) : ℕ) : ℝ)⁻¹ ≥ 0 := by positivity
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow_ne : ((m ^ (N + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero (N + 1) (by omega))
    rcases perm_cycle_spectral_measure_exists (affinePerm m g L (N + 1) hcop) hr δ with
      ⟨rawAtoms, hraw_nn, hraw_sq, hraw_P⟩
    let atoms : List (ℝ × ℝ) := rawAtoms.map (fun a => (a.1, ((m ^ (N + 1) : ℕ) : ℝ)⁻¹ * a.2))
    refine ⟨atoms, ?_, ?_, ?_, ?_, ?_⟩
    · intro a ha
      rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
      exact mul_nonneg hscale (hraw_nn b hb)
    · dsimp only [atoms]
      rw [List.map_map]
      have hmap : (List.map (Prod.snd ∘ fun a : ℝ × ℝ => (a.1, ((m ^ (N + 1) : ℕ) : ℝ)⁻¹ * a.2)) rawAtoms).sum =
          ((m ^ (N + 1) : ℕ) : ℝ)⁻¹ * (rawAtoms.map Prod.snd).sum := by
        clear hraw_nn hraw_sq hraw_P
        induction rawAtoms with
        | nil => simp
        | cons a tl ih =>
          simp only [List.map_cons, Function.comp_apply, List.sum_cons, ih]
          ring
      rw [hmap, hraw_sq]
      rfl
    · dsimp only [atoms]
      rw [List.map_map]
      have hmap :
          (List.map ((fun a : ℝ × ℝ => a.2 * poissonKernel ((1 - p) ^ L) a.1) ∘
            fun a : ℝ × ℝ => (a.1, ((m ^ (N + 1) : ℕ) : ℝ)⁻¹ * a.2)) rawAtoms).sum =
          ((m ^ (N + 1) : ℕ) : ℝ)⁻¹ *
            (rawAtoms.map (fun a => a.2 * poissonKernel ((1 - p) ^ L) a.1)).sum := by
        clear hraw_nn hraw_sq hraw_P
        induction rawAtoms with
        | nil => simp
        | cons a tl ih =>
          simp only [List.map_cons, Function.comp_apply, List.sum_cons, ih]
          ring
      rw [hmap, hraw_P]
      unfold shellL2 expSq
      rw [hlift_sq, hcast]
      have hsq_eq : ∑ u : ZMod (m ^ (N + 2)), (liftOp m g L hcop p v_min (N + 1) δ u) ^ 2 =
          ∑ u : ZMod (m ^ (N + 2)), liftOp m g L hcop p v_min (N + 1) δ u *
            liftOp m g L hcop p v_min (N + 1) δ u := by
        apply Finset.sum_congr rfl; intro u _; ring
      rw [hsq_eq]
      calc
        ((m : ℝ) * ((m ^ (N + 1) : ℕ) : ℝ))⁻¹ *
            ∑ u : ZMod (m ^ (N + 2)), liftOp m g L hcop p v_min (N + 1) δ u *
              liftOp m g L hcop p v_min (N + 1) δ u
            = ((m ^ (N + 1) : ℕ) : ℝ)⁻¹ *
                ((m : ℝ)⁻¹ * ∑ u : ZMod (m ^ (N + 2)), liftOp m g L hcop p v_min (N + 1) δ u *
                  liftOp m g L hcop p v_min (N + 1) δ u) := by
              rw [mul_inv]; ring
        _ = ((m ^ (N + 1) : ℕ) : ℝ)⁻¹ *
              (lamMAdic m p * ∑ y : ZMod (m ^ (N + 1)), δ y * permPoisson (affinePerm m g L (N + 1) hcop) ((1 - p) ^ L) δ y) := by
              rw [hstep]
        _ = lamMAdic m p * (((m ^ (N + 1) : ℕ) : ℝ)⁻¹ *
              ∑ y : ZMod (m ^ (N + 1)), δ y * permPoisson (affinePerm m g L (N + 1) hcop) ((1 - p) ^ L) δ y) := by
              ring
    · unfold shellL2 expSq
      rw [hlift_sq, hcast, mul_inv]
      have h1 := mul_le_mul_of_nonneg_left hsv.1 hscale
      linarith
    · unfold shellL2 expSq
      rw [hlift_sq, hcast, mul_inv]
      have h2 := mul_le_mul_of_nonneg_left hsv.2 hscale
      linarith

/-!
### Section 1E: Exact Bridge Directly to Tao's `Collatz.LogDensity.syrMeasure`
-/

private lemma four_pow_three_pow_mod (N : ℕ) : 3 ^ (N + 1) ∣ 4 ^ (3 ^ N) - 1 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    have hpos : 1 ≤ 4 ^ (3 ^ N) := Nat.one_le_pow _ _ (by decide)
    rcases ih with ⟨k, hk⟩
    have h4 : 4 ^ (3 ^ N) = 1 + 3 ^ (N + 1) * k := by omega
    have hcube : 4 ^ (3 ^ (N + 1)) = (4 ^ (3 ^ N)) ^ 3 := by
      rw [pow_succ, pow_mul]
    rw [hcube, h4]
    refine ⟨k + 3 ^ (N + 1) * k ^ 2 + 3 ^ (2 * N + 1) * k ^ 3, ?_⟩
    have h3 : (1 + 3 ^ (N + 1) * k) ^ 3 - 1 =
        3 ^ (N + 2) * (k + 3 ^ (N + 1) * k ^ 2 + 3 ^ (2 * N + 1) * k ^ 3) := by
      have hpow1 : 3 ^ (N + 2) = 3 * 3 ^ (N + 1) := by rw [pow_succ']
      have hpow2 : 3 ^ (N + 2) * 3 ^ (N + 1) = 3 * (3 ^ (N + 1)) ^ 2 := by
        rw [hpow1]; ring
      have hpow3 : 3 ^ (N + 2) * 3 ^ (2 * N + 1) = (3 ^ (N + 1)) ^ 3 := by
        rw [← pow_add, ← pow_mul]
        congr 1; omega
      have hexp : (1 + 3 ^ (N + 1) * k) ^ 3 =
          1 + 3 * 3 ^ (N + 1) * k + 3 * (3 ^ (N + 1)) ^ 2 * k ^ 2 + (3 ^ (N + 1)) ^ 3 * k ^ 3 := by
        ring
      have hrhs : 3 ^ (N + 2) * (k + 3 ^ (N + 1) * k ^ 2 + 3 ^ (2 * N + 1) * k ^ 3) =
          3 * 3 ^ (N + 1) * k + 3 * (3 ^ (N + 1)) ^ 2 * k ^ 2 + (3 ^ (N + 1)) ^ 3 * k ^ 3 := by
        calc
          3 ^ (N + 2) * (k + 3 ^ (N + 1) * k ^ 2 + 3 ^ (2 * N + 1) * k ^ 3)
              = 3 ^ (N + 2) * k + (3 ^ (N + 2) * 3 ^ (N + 1)) * k ^ 2 +
                  (3 ^ (N + 2) * 3 ^ (2 * N + 1)) * k ^ 3 := by ring
          _ = 3 * 3 ^ (N + 1) * k + 3 * (3 ^ (N + 1)) ^ 2 * k ^ 2 + (3 ^ (N + 1)) ^ 3 * k ^ 3 := by
                rw [hpow2, hpow3, hpow1]
      omega
    exact h3

private lemma two_pow_syrPeriod_eq_one (N : ℕ) (hN : 1 ≤ N) :
    (2 : ZMod (3 ^ N)) ^ syrPeriod N = 1 := by
  have hdvd : 3 ^ N ∣ 4 ^ (3 ^ (N - 1)) - 1 := by
    have h := four_pow_three_pow_mod (N - 1)
    rwa [Nat.sub_add_cancel hN] at h
  have hpos : 1 ≤ 4 ^ (3 ^ (N - 1)) := Nat.one_le_pow _ _ (by decide)
  have hcast : ((4 ^ (3 ^ (N - 1)) - 1 : ℕ) : ZMod (3 ^ N)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  rw [Nat.cast_sub hpos, Nat.cast_one] at hcast
  have h4eq : ((4 ^ (3 ^ (N - 1)) : ℕ) : ZMod (3 ^ N)) = 1 := sub_eq_zero.mp hcast
  unfold syrPeriod
  have h24 : (2 : ZMod (3 ^ N)) ^ (2 * 3 ^ (N - 1)) = ((4 ^ (3 ^ (N - 1)) : ℕ) : ZMod (3 ^ N)) := by
    rw [pow_mul]
    push_cast
    norm_num
  rw [h24, h4eq]

private lemma inv2_pow_syrPeriod_eq_one (N : ℕ) (hN : 1 ≤ N) :
    inv2ModThreePow N ^ syrPeriod N = 1 := by
  have h2 := two_pow_syrPeriod_eq_one N hN
  calc
    inv2ModThreePow N ^ syrPeriod N
        = (2 : ZMod (3 ^ N)) ^ syrPeriod N * inv2ModThreePow N ^ syrPeriod N := by rw [h2, one_mul]
    _ = ((2 : ZMod (3 ^ N)) * inv2ModThreePow N) ^ syrPeriod N := by rw [← mul_pow]
    _ = 1 := by rw [two_mul_inv2ModThreePow, one_pow]

private lemma zmodProj_inv2ModThreePow (N : ℕ) :
    zmodProj 3 N (inv2ModThreePow (N + 1)) = inv2ModThreePow N := by
  have h1 : (2 : ZMod (3 ^ N)) * zmodProj 3 N (inv2ModThreePow (N + 1)) = 1 := by
    have h := congrArg (zmodProj 3 N) (two_mul_inv2ModThreePow (N + 1))
    simpa only [map_mul, map_ofNat, map_one] using h
  calc
    zmodProj 3 N (inv2ModThreePow (N + 1))
        = (inv2ModThreePow N * 2) * zmodProj 3 N (inv2ModThreePow (N + 1)) := by
          rw [mul_comm (inv2ModThreePow N), two_mul_inv2ModThreePow, one_mul]
    _ = inv2ModThreePow N * ((2 : ZMod (3 ^ N)) * zmodProj 3 N (inv2ModThreePow (N + 1))) := by ring
    _ = inv2ModThreePow N := by rw [h1, mul_one]

private lemma syrMeasure_projective (N : ℕ) (y : ZMod (3 ^ N)) :
    ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ (N + 1)) => zmodProj 3 N x = y),
        syrMeasure (N + 1) x =
      syrMeasure N y := by
  cases N with
  | zero =>
    have hfilt : Finset.univ.filter (fun x : ZMod (3 ^ 1) => zmodProj 3 0 x = y) = Finset.univ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (zmod_pow_zero_eq (m := 3) _ _)
    rw [hfilt, syrMeasure_sum_eq_one 1]
    have h0 : syrMeasure 0 y = 1 := by
      have h := syrMeasure_sum_eq_one 0
      have hsub : y = 0 := zmod_pow_zero_eq y 0
      rw [hsub]
      have hsing : ∑ z : ZMod (3 ^ 0), syrMeasure 0 z = syrMeasure 0 0 := by
        rw [Finset.sum_eq_single (0 : ZMod (3 ^ 0))]
        · intro z _ hz; exact absurd (zmod_pow_zero_eq z 0) hz
        · intro hm; exact absurd (Finset.mem_univ 0) hm
      linarith
    exact h0.symm
  | succ N =>
    let q : ZMod (3 ^ (N + 1)) → ℝ := fun z =>
      ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ (N + 2)) => zmodProj 3 (N + 1) x = z),
        syrMeasure (N + 2) x
    have hq_sum : ∑ z : ZMod (3 ^ (N + 1)), q z = 1 := by
      dsimp only [q]
      rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
      exact syrMeasure_sum_eq_one (N + 2)
    have hq_stat : syrMarkov (N + 1) q = q := by
      funext z
      dsimp only [q]
      have hstat2 := syrMeasure_stationary (N + 2)
      have hper_eq : syrPeriod (N + 2) = 3 * syrPeriod (N + 1) := by
        unfold syrPeriod
        change 2 * 3 ^ (N + 1) = 3 * (2 * 3 ^ N)
        rw [pow_succ]; ring
      set P := syrPeriod (N + 1) with hP_def
      have hP_pos : 0 < P := by rw [hP_def]; unfold syrPeriod; positivity
      have h3P_pos : 0 < 3 * P := by omega
      have hgw_fold : ∀ s : Fin P,
          ∑ b : Fin 3, geomWeight (3 * P) ⟨s.val + b.val * P, by nlinarith [s.isLt, b.isLt]⟩ =
            geomWeight P s := by
        intro s
        unfold geomWeight
        rw [Fin.sum_univ_three]
        have hP2_ne : ((2 ^ P - 1 : ℕ) : ℝ) ≠ 0 := by
          have h2 : 2 ≤ 2 ^ P := by
            calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ P := Nat.pow_le_pow_right (by decide) hP_pos
          exact Nat.cast_ne_zero.mpr (by omega)
        have h3P2_ne : ((2 ^ (3 * P) - 1 : ℕ) : ℝ) ≠ 0 := by
          have h2 : 2 ≤ 2 ^ (3 * P) := by
            calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ (3 * P) := Nat.pow_le_pow_right (by decide) h3P_pos
          exact Nat.cast_ne_zero.mpr (by omega)
        have h1 : 3 * P - 1 - (s.val + 0 * P) = (P - 1 - s.val) + 2 * P := by omega
        have h2 : 3 * P - 1 - (s.val + 1 * P) = (P - 1 - s.val) + P := by omega
        have h3 : 3 * P - 1 - (s.val + 2 * P) = P - 1 - s.val := by omega
        have hsub1 : ((2 ^ P - 1 : ℕ) : ℝ) = (2 : ℝ) ^ P - 1 := by
          have hge : 1 ≤ 2 ^ P := Nat.one_le_two_pow
          rw [Nat.cast_sub hge]; push_cast; rfl
        have hsub3 : ((2 ^ (3 * P) - 1 : ℕ) : ℝ) = ((2 : ℝ) ^ P) ^ 3 - 1 := by
          have hge : 1 ≤ 2 ^ (3 * P) := Nat.one_le_two_pow
          rw [Nat.cast_sub hge, mul_comm 3 P, pow_mul]; push_cast; rfl
        have h2p2 : (2 : ℝ) ^ (2 * P) = ((2 : ℝ) ^ P) ^ 2 := by rw [mul_comm, pow_mul]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h1, h2, h3]
        rw [hsub1] at hP2_ne ⊢
        rw [hsub3] at h3P2_ne ⊢
        push_cast [pow_add]
        rw [h2p2]
        field_simp [hP2_ne, h3P2_ne]
        ring
      have hproj_syrMod : ∀ (a : ℕ) (w : ZMod (3 ^ (N + 2))),
          zmodProj 3 (N + 1) (syrMod (N + 2) a w) = syrMod (N + 1) a (zmodProj 3 (N + 1) w) := by
        intro a w
        unfold syrMod
        simp only [map_mul, map_pow, map_add, map_ofNat, map_one, zmodProj_inv2ModThreePow]
      have hker_proj : ∀ (w : ZMod (3 ^ (N + 2))),
          ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ (N + 2)) => zmodProj 3 (N + 1) x = z),
              syrKernel (N + 2) 1 w x =
            syrKernel (N + 1) 1 (zmodProj 3 (N + 1) w) z := by
        intro w
        unfold syrKernel
        simp only [syrKernel, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_comm]
        have hinner : ∀ r : Fin (syrPeriod (N + 2)),
            ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ (N + 2)) => zmodProj 3 (N + 1) x = z),
              (if syrMod (N + 2) (r.val + 1) w = x then geomWeight (syrPeriod (N + 2)) r else 0) =
            if syrMod (N + 1) (r.val + 1) (zmodProj 3 (N + 1) w) = z then
              geomWeight (syrPeriod (N + 2)) r
            else 0 := by
          intro r
          rw [← Finset.sum_filter, Finset.filter_filter]
          by_cases hhit : syrMod (N + 1) (r.val + 1) (zmodProj 3 (N + 1) w) = z
          · simp only [hhit, ↓reduceIte]
            have hsing :
                Finset.univ.filter (fun x : ZMod (3 ^ (N + 2)) =>
                  zmodProj 3 (N + 1) x = z ∧ syrMod (N + 2) (r.val + 1) w = x) =
                {syrMod (N + 2) (r.val + 1) w} := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · intro hx; exact hx.2.symm
              · intro hx; subst hx; exact ⟨by rw [hproj_syrMod, hhit], rfl⟩
            rw [hsing, Finset.sum_singleton]
          · simp only [hhit, ↓reduceIte]
            apply Finset.sum_eq_zero
            intro x hx
            have hx' := (Finset.mem_filter.mp hx).2
            exfalso
            apply hhit
            rw [← hproj_syrMod, hx'.2, hx'.1]
        simp_rw [hinner]
        have hreindex :
            ∑ r : Fin (syrPeriod (N + 2)),
              (if syrMod (N + 1) (r.val + 1) (zmodProj 3 (N + 1) w) = z then
                geomWeight (syrPeriod (N + 2)) r else 0) =
            ∑ s : Fin P, ∑ b : Fin 3,
              (if syrMod (N + 1) (s.val + b.val * P + 1) (zmodProj 3 (N + 1) w) = z then
                geomWeight (3 * P) ⟨s.val + b.val * P, by nlinarith [s.isLt, b.isLt]⟩ else 0) := by
          have hfin :
              ∑ r : Fin (syrPeriod (N + 2)),
                (if syrMod (N + 1) (r.val + 1) (zmodProj 3 (N + 1) w) = z then
                  geomWeight (syrPeriod (N + 2)) r else 0) =
              ∑ r : Fin (3 * P),
                (if syrMod (N + 1) (r.val + 1) (zmodProj 3 (N + 1) w) = z then
                  geomWeight (3 * P) r else 0) := by
            refine Fintype.sum_equiv (finCongr hper_eq) _ _ ?_
            intro r
            have hv : (finCongr hper_eq r).val = r.val := rfl
            unfold geomWeight
            simp only [hv, hper_eq]
          rw [hfin, ← Fintype.sum_prod_type']
          let e_sb : Fin (3 * P) ≃ Fin P × Fin 3 :=
            { toFun := fun r => (⟨r.val % P, Nat.mod_lt r.val hP_pos⟩,
                ⟨r.val / P, Nat.div_lt_of_lt_mul (by have := r.isLt; linarith)⟩)
              invFun := fun sb => ⟨sb.1.val + sb.2.val * P, by nlinarith [sb.1.isLt, sb.2.isLt]⟩
              left_inv := fun r => Fin.ext (by
                dsimp only
                have := Nat.mod_add_div r.val P
                rw [mul_comm (r.val / P) P]; exact this)
              right_inv := fun sb => by
                ext
                · dsimp only
                  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt sb.1.isLt]
                · dsimp only
                  rw [Nat.add_mul_div_right _ _ hP_pos, Nat.div_eq_of_lt sb.1.isLt, zero_add] }
          refine Fintype.sum_equiv e_sb _ _ ?_
          intro r
          dsimp only [e_sb, Equiv.coe_fn_mk]
          have hsplit : r.val % P + r.val / P * P = r.val := by
            have := Nat.mod_add_div r.val P; rw [mul_comm (r.val / P) P]; exact this
          simp only [hsplit, geomWeight]
        rw [hreindex]
        apply Finset.sum_congr rfl
        intro s _
        have hper_syr : ∀ b : Fin 3,
            syrMod (N + 1) (s.val + b.val * P + 1) (zmodProj 3 (N + 1) w) =
              syrMod (N + 1) (s.val + 1) (zmodProj 3 (N + 1) w) := by
          intro b
          unfold syrMod
          have hper1 : inv2ModThreePow (N + 1) ^ P = 1 :=
            inv2_pow_syrPeriod_eq_one (N + 1) (by omega)
          have hpow : inv2ModThreePow (N + 1) ^ (s.val + b.val * P + 1) =
              inv2ModThreePow (N + 1) ^ (s.val + 1) := by
            calc
              inv2ModThreePow (N + 1) ^ (s.val + b.val * P + 1)
                  = inv2ModThreePow (N + 1) ^ (s.val + 1) * (inv2ModThreePow (N + 1) ^ P) ^ b.val := by
                    rw [← pow_mul, ← pow_add]; congr 1; ring
              _ = inv2ModThreePow (N + 1) ^ (s.val + 1) := by
                    rw [hper1, one_pow, mul_one]
          rw [hpow]
        simp_rw [hper_syr]
        by_cases hhit : syrMod (N + 1) (s.val + 1) (zmodProj 3 (N + 1) w) = z
        · simp only [hhit, ↓reduceIte, hgw_fold s]; rfl
        · simp [hhit]
      have hlhs :
          ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ (N + 2)) => zmodProj 3 (N + 1) x = z),
            syrMeasure (N + 2) x =
          ∑ w : ZMod (3 ^ (N + 2)),
            syrKernel (N + 1) 1 (zmodProj 3 (N + 1) w) z * syrMeasure (N + 2) w := by
        calc
          ∑ x ∈ Finset.univ.filter (fun x => zmodProj 3 (N + 1) x = z), syrMeasure (N + 2) x
              = ∑ x ∈ Finset.univ.filter (fun x => zmodProj 3 (N + 1) x = z),
                  syrMarkov (N + 2) (syrMeasure (N + 2)) x := by
                apply Finset.sum_congr rfl; intro x _; rw [hstat2]
          _ = ∑ w : ZMod (3 ^ (N + 2)),
                (∑ x ∈ Finset.univ.filter (fun x => zmodProj 3 (N + 1) x = z),
                  syrKernel (N + 2) 1 w x) * syrMeasure (N + 2) w := by
                unfold syrMarkov
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro w _; rw [Finset.sum_mul]
          _ = ∑ w : ZMod (3 ^ (N + 2)),
                syrKernel (N + 1) 1 (zmodProj 3 (N + 1) w) z * syrMeasure (N + 2) w := by
                apply Finset.sum_congr rfl; intro w _; rw [hker_proj w]
      rw [hlhs]
      unfold syrMarkov
      rw [← Finset.sum_fiberwise_of_maps_to (g := zmodProj 3 (N + 1)) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl
      intro y₀ _
      dsimp only [q]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w hw
      rw [(Finset.mem_filter.mp hw).2]
    exact congrFun (syrMeasure_unique (N + 1) q hq_sum hq_stat) y

/-- **Theorem 1.3 (Exact Bridge to Tao's Actual `Collatz.LogDensity.syrMeasure`)**:
For EVERY `N : ℕ` and EVERY `u : ZMod (3^N)`, our `ℒ_1`-iterated density at `(m = 3, g = 2, L = 2, p = 1/2, v_min = 1)`
equals **`3^N * syrMeasure N u` IDENTICALLY** — transferring the Exact Polar/Gram–Poisson Theorem,
the `[3/5, 5/3]` singular-value enclosure, and the Exact Multiplicative Shell-`L^2` Poisson Product
Formula directly onto Tao's actual `Collatz.LogDensity.syrMeasure`! -/
theorem tao_syrMeasure_exact_polar_gram_bridge :
    have hcop32 : Nat.Coprime 2 3 := by decide
    -- (1) Exact pointwise identity: iterDensity 3 2 2 (1/2) 1 N u = 3^N * syrMeasure N u
    (∀ (N : ℕ) (u : ZMod (3 ^ N)),
      iterDensity 3 2 2 hcop32 (1 / 2 : ℝ) 1 N u = (3 : ℝ) ^ N * syrMeasure N u) ∧
    -- (2) Direct [3/5, 5/3] shell-L^2 ratio enclosure on Tao's syrMeasure
    (∀ (N : ℕ),
      (3 / 5 : ℝ) * shellL2 3 2 2 hcop32 (1 / 2 : ℝ) 1 (N + 1) ≤
        shellL2 3 2 2 hcop32 (1 / 2 : ℝ) 1 (N + 2) ∧
      shellL2 3 2 2 hcop32 (1 / 2 : ℝ) 1 (N + 2) ≤
        (5 / 3 : ℝ) * shellL2 3 2 2 hcop32 (1 / 2 : ℝ) 1 (N + 1)) := by
  have hcop32 : Nat.Coprime 2 3 := by decide
  have hord32 : ∀ j₁ j₂ : Fin 2, 2 ^ j₁.val % 3 = 2 ^ j₂.val % 3 → j₁ = j₂ := by
    intro j₁ j₂ h; fin_cases j₁ <;> fin_cases j₂ <;> simp_all
  have hbridge : ∀ (N : ℕ) (u : ZMod (3 ^ N)),
      iterDensity 3 2 2 hcop32 (1 / 2 : ℝ) 1 N u = (3 : ℝ) ^ N * syrMeasure N u := by
    intro N
    induction N with
    | zero =>
      intro u
      have hu : u = 0 := zmod_pow_zero_eq u 0
      subst hu
      have h0 : syrMeasure 0 0 = 1 := by
        have h := syrMeasure_sum_eq_one 0
        have hsing : ∑ z : ZMod (3 ^ 0), syrMeasure 0 z = syrMeasure 0 0 := by
          rw [Finset.sum_eq_single (0 : ZMod (3 ^ 0))]
          · intro z _ hz; exact absurd (zmod_pow_zero_eq z 0) hz
          · intro hm; exact absurd (Finset.mem_univ 0) hm
        linarith
      simp [iterDensity, h0]
    | succ N ih =>
      intro u
      change liftOp 3 2 2 hcop32 (1 / 2 : ℝ) 1 N (iterDensity 3 2 2 hcop32 (1 / 2 : ℝ) 1 N) u =
        (3 : ℝ) ^ (N + 1) * syrMeasure (N + 1) u
      have hfun_ih : iterDensity 3 2 2 hcop32 (1 / 2 : ℝ) 1 N =
          fun y => (3 : ℝ) ^ N * syrMeasure N y := funext ih
      rw [hfun_ih]
      by_cases hu0 : u.val % 3 = 0
      · have hdvd3 : (3 : ZMod (3 ^ (N + 1))) ∣ u := by
          refine ⟨((u.val / 3 : ℕ) : ZMod (3 ^ (N + 1))), ?_⟩
          have h1 : 3 * (u.val / 3) = u.val := by omega
          have hcast : ((3 * (u.val / 3) : ℕ) : ZMod (3 ^ (N + 1))) = (u.val : ZMod (3 ^ (N + 1))) :=
            congrArg Nat.cast h1
          simpa only [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val] using hcast.symm
        rw [syrMeasure_zero_of_three_dvd (by omega) hdvd3, mul_zero]
        unfold liftOp
        apply Finset.sum_eq_zero
        intro j _
        have hmod0 : ((2 : ZMod (3 ^ (N + 1))) ^ (1 + j.val) * u).val % 3 = 0 := by
          have hmdvd : 3 ∣ 3 ^ (N + 1) := dvd_pow_self 3 (Nat.succ_ne_zero N)
          have hcast : ((2 : ZMod (3 ^ (N + 1))) ^ (1 + j.val) * u) =
              ((2 ^ (1 + j.val) * u.val : ℕ) : ZMod (3 ^ (N + 1))) := by push_cast; simp
          rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hmdvd, Nat.mul_mod, hu0, mul_zero, Nat.zero_mod]
        simp [hmod0]
      · have hstat := congrFun (syrMeasure_stationary (N + 1)) u
        rw [← hstat]
        unfold syrMarkov syrKernel
        simp only [syrKernel, mul_ite, mul_one, mul_zero]
        have hper_eq : syrPeriod (N + 1) = 2 * 3 ^ N := by unfold syrPeriod; simp
        have hstep_sum :
            ∑ x : ZMod (3 ^ (N + 1)),
              (∑ r : Fin (syrPeriod (N + 1)),
                if syrMod (N + 1) (r.val + 1) x = u then geomWeight (syrPeriod (N + 1)) r else 0) *
                syrMeasure (N + 1) x =
            ∑ r : Fin (2 * 3 ^ N),
              geomWeight (2 * 3 ^ N) r *
                ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ (N + 1)) =>
                    syrMod (N + 1) (r.val + 1) x = u),
                  syrMeasure (N + 1) x := by
          have h1 :
              ∑ x : ZMod (3 ^ (N + 1)),
                (∑ r : Fin (syrPeriod (N + 1)),
                  if syrMod (N + 1) (r.val + 1) x = u then geomWeight (syrPeriod (N + 1)) r else 0) *
                  syrMeasure (N + 1) x =
              ∑ r : Fin (syrPeriod (N + 1)),
                geomWeight (syrPeriod (N + 1)) r *
                  ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ (N + 1)) =>
                      syrMod (N + 1) (r.val + 1) x = u),
                    syrMeasure (N + 1) x := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro r _
            rw [Finset.mul_sum, Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro x _
            split_ifs <;> ring
          rw [h1]
          refine Fintype.sum_equiv (finCongr hper_eq) _ _ ?_
          intro r
          have hv : (finCongr hper_eq r).val = r.val := rfl
          unfold geomWeight
          simp only [hv, hper_eq]
        rw [hstep_sum]
        -- Reindex r ∈ Fin (2 * 3^N) as (j ∈ Fin 2, t ∈ Fin (3^N)) via r = 2 * t + j
        have hsplit_r :
            ∑ r : Fin (2 * 3 ^ N),
              geomWeight (2 * 3 ^ N) r *
                ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ (N + 1)) =>
                    syrMod (N + 1) (r.val + 1) x = u),
                  syrMeasure (N + 1) x =
            ∑ j : Fin 2, ∑ t : Fin (3 ^ N),
              geomWeight (2 * 3 ^ N) ⟨2 * t.val + j.val, by omega⟩ *
                ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ (N + 1)) =>
                    syrMod (N + 1) (2 * t.val + j.val + 1) x = u),
                  syrMeasure (N + 1) x := by
          rw [← Fintype.sum_prod_type']
          let e_jt : Fin (2 * 3 ^ N) ≃ Fin 2 × Fin (3 ^ N) :=
            { toFun := fun r => (⟨r.val % 2, Nat.mod_lt r.val (by decide)⟩,
                ⟨r.val / 2, by have := r.isLt; omega⟩)
              invFun := fun jt => ⟨2 * jt.2.val + jt.1.val, by have := jt.1.isLt; have := jt.2.isLt; omega⟩
              left_inv := fun r => Fin.ext (by dsimp only; omega)
              right_inv := fun jt => by
                have h1 := jt.1.isLt
                ext <;> (dsimp only; omega) }
          refine Fintype.sum_equiv e_jt _ _ ?_
          intro r
          dsimp only [e_jt, Equiv.coe_fn_mk]
          have h2 : 2 * (r.val / 2) + r.val % 2 = r.val := by omega
          unfold geomWeight
          simp only [h2]
        rw [hsplit_r, Finset.mul_sum]
        unfold liftOp
        apply Finset.sum_congr rfl
        intro j _
        -- Check (2^(1 + j) * u).val % 3 = 1
        have hpow_2t : ∀ t : Fin (3 ^ N),
            (2 : ZMod (3 ^ (N + 1))) ^ (2 * t.val + j.val + 1) * u =
              (4 : ZMod (3 ^ (N + 1))) ^ t.val * ((2 : ZMod (3 ^ (N + 1))) ^ (1 + j.val) * u) := by
          intro t
          have h4 : (4 : ZMod (3 ^ (N + 1))) ^ t.val = (2 : ZMod (3 ^ (N + 1))) ^ (2 * t.val) := by
            rw [pow_mul]; norm_num
          rw [h4, ← mul_assoc, ← pow_add]
          congr 2; omega
        have hmod_2t : ∀ t : Fin (3 ^ N),
            ((2 : ZMod (3 ^ (N + 1))) ^ (2 * t.val + j.val + 1) * u).val % 3 =
              ((2 : ZMod (3 ^ (N + 1))) ^ (1 + j.val) * u).val % 3 := by
          intro t
          rw [hpow_2t t]
          have hmdvd : 3 ∣ 3 ^ (N + 1) := dvd_pow_self 3 (Nat.succ_ne_zero N)
          set w0 := (2 : ZMod (3 ^ (N + 1))) ^ (1 + j.val) * u
          have hcast : (4 : ZMod (3 ^ (N + 1))) ^ t.val * w0 =
              ((4 ^ t.val * w0.val : ℕ) : ZMod (3 ^ (N + 1))) := by push_cast; simp
          rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hmdvd, Nat.mul_mod,
            Nat.pow_mod, show 4 % 3 = 1 by decide, one_pow, Nat.one_mod, one_mul, Nat.mod_mod]
        have hsyr_iff : ∀ (a : ℕ) (x : ZMod (3 ^ (N + 1))),
            syrMod (N + 1) a x = u ↔ 3 * x + 1 = (2 : ZMod (3 ^ (N + 1))) ^ a * u := by
          intro a x
          unfold syrMod
          constructor
          · intro h
            calc
              3 * x + 1 = ((2 : ZMod (3 ^ (N + 1))) * inv2ModThreePow (N + 1)) ^ a * (3 * x + 1) := by
                    rw [two_mul_inv2ModThreePow, one_pow, one_mul]
              _ = (2 : ZMod (3 ^ (N + 1))) ^ a * (inv2ModThreePow (N + 1) ^ a * (3 * x + 1)) := by
                    rw [mul_pow]; ring
              _ = (2 : ZMod (3 ^ (N + 1))) ^ a * u := by rw [h]
          · intro h
            calc
              inv2ModThreePow (N + 1) ^ a * (3 * x + 1)
                  = inv2ModThreePow (N + 1) ^ a * ((2 : ZMod (3 ^ (N + 1))) ^ a * u) := by rw [h]
              _ = ((2 : ZMod (3 ^ (N + 1))) * inv2ModThreePow (N + 1)) ^ a * u := by
                    rw [mul_pow]; ring
              _ = u := by rw [two_mul_inv2ModThreePow, one_pow, one_mul]
        by_cases hj1 : ((2 : ZMod (3 ^ (N + 1))) ^ (1 + j.val) * u).val % 3 = 1
        · simp only [Nat.cast_ofNat, hj1, ↓reduceIte]
          -- For every t, 3*x + 1 = 2^(2t+j+1)*u ↔ zmodProj 3 N x = (affinePerm 3 2 2 N)^[t] y0
          set w0 : ZMod (3 ^ (N + 1)) := (2 : ZMod (3 ^ (N + 1))) ^ (1 + j.val) * u
          set y0 : ZMod (3 ^ N) := ((w0.val / 3 : ℕ) : ZMod (3 ^ N))
          have hiter_T : ∀ t : ℕ,
              (((4 : ZMod (3 ^ (N + 1))) ^ t * w0).val / 3 : ℕ) ≡
                (((affinePerm 3 2 2 N hcop32)^[t]) y0).val [MOD 3 ^ N] := by
            intro t
            have hT_step : ∀ z : ZMod (3 ^ N), affinePerm 3 2 2 N hcop32 z = 4 * z + 1 := by
              intro z
              unfold affinePerm
              change ((4 : ℕ) : ZMod (3 ^ N)) * z + ((1 : ℕ) : ZMod (3 ^ N)) = 4 * z + 1
              push_cast; rfl
            induction t with
            | zero =>
              simp only [pow_zero, one_mul, Function.iterate_zero_apply]
              change w0.val / 3 % 3 ^ N = y0.val % 3 ^ N
              dsimp only [y0]
              rw [ZMod.val_natCast, Nat.mod_mod]
            | succ t iht =>
              have hmod_wt : ((4 : ZMod (3 ^ (N + 1))) ^ t * w0).val % 3 = 1 := by
                have hmdvd : 3 ∣ 3 ^ (N + 1) := dvd_pow_self 3 (Nat.succ_ne_zero N)
                have hcast : (4 : ZMod (3 ^ (N + 1))) ^ t * w0 =
                    ((4 ^ t * w0.val : ℕ) : ZMod (3 ^ (N + 1))) := by push_cast; simp
                rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hmdvd, Nat.mul_mod,
                  Nat.pow_mod, show 4 % 3 = 1 by decide, one_pow, Nat.one_mod, one_mul, Nat.mod_mod]
                exact hj1
              set wt := (4 : ZMod (3 ^ (N + 1))) ^ t * w0
              have hwt_next : (4 : ZMod (3 ^ (N + 1))) ^ (t + 1) * w0 = 4 * wt := by
                dsimp only [wt]; rw [pow_succ' (4 : ZMod (3 ^ (N + 1))) t]; ring
              rw [hwt_next, Function.iterate_succ_apply', hT_step]
              have hval_4wt : (4 * wt).val = (4 * wt.val) % 3 ^ (N + 1) := by
                have hcast : 4 * wt = ((4 * wt.val : ℕ) : ZMod (3 ^ (N + 1))) := by push_cast; simp
                rw [hcast, ZMod.val_natCast]
              have hwt_eq : wt.val = 3 * (wt.val / 3) + 1 := by omega
              have h4wt_eq : 4 * wt.val = 3 * (4 * (wt.val / 3) + 1) + 1 := by omega
              have hdiv_4wt : (4 * wt).val / 3 ≡ 4 * (wt.val / 3) + 1 [MOD 3 ^ N] := by
                rw [hval_4wt]
                have hdiv_mod : ∀ a : ℕ, (a % (3 * 3 ^ N)) / 3 = (a / 3) % 3 ^ N := by
                  intro a
                  have h1 : a = a % (3 * 3 ^ N) + 3 * (3 ^ N * (a / (3 * 3 ^ N))) := by
                    have := Nat.mod_add_div a (3 * 3 ^ N); linarith
                  have h2 : a / 3 = (a % (3 * 3 ^ N)) / 3 + 3 ^ N * (a / (3 * 3 ^ N)) := by
                    conv_lhs => rw [h1]
                    rw [Nat.add_mul_div_left _ _ (by decide : 0 < 3)]
                  have hlt : (a % (3 * 3 ^ N)) / 3 < 3 ^ N :=
                    Nat.div_lt_of_lt_mul (Nat.mod_lt a (by positivity))
                  rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
                have hdiv_mod' : (4 * wt.val % 3 ^ (N + 1)) / 3 = (4 * wt.val / 3) % 3 ^ N := by
                  have hgen : ∀ a : ℕ, (a % 3 ^ (N + 1)) / 3 = (a / 3) % 3 ^ N := fun a => by
                    rw [pow_succ']; exact hdiv_mod a
                  exact hgen (4 * wt.val)
                rw [hdiv_mod', h4wt_eq, Nat.mul_add_div (by decide : 0 < 3),
                  Nat.div_eq_of_lt (by decide : 1 < 3), add_zero]
                change _ % _ = _ % _
                rw [Nat.mod_mod]
              have hrhs_mod : (4 * ((affinePerm 3 2 2 N hcop32)^[t]) y0 + 1).val ≡
                  4 * (((affinePerm 3 2 2 N hcop32)^[t]) y0).val + 1 [MOD 3 ^ N] := by
                have hcast : 4 * ((affinePerm 3 2 2 N hcop32)^[t]) y0 + 1 =
                    ((4 * (((affinePerm 3 2 2 N hcop32)^[t]) y0).val + 1 : ℕ) : ZMod (3 ^ N)) := by
                  push_cast; simp
                rw [hcast, ZMod.val_natCast]
                exact Nat.mod_modEq _ _
              exact hdiv_4wt.trans (((iht.mul_left 4).add_right 1).trans hrhs_mod.symm)
          have hfilt_eq : ∀ t : Fin (3 ^ N),
              Finset.univ.filter (fun x : ZMod (3 ^ (N + 1)) =>
                syrMod (N + 1) (2 * t.val + j.val + 1) x = u) =
              Finset.univ.filter (fun x : ZMod (3 ^ (N + 1)) =>
                zmodProj 3 N x = ((affinePerm 3 2 2 N hcop32)^[t.val]) y0) := by
            intro t
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsyr_iff, hpow_2t t]
            set wt := (4 : ZMod (3 ^ (N + 1))) ^ t.val * w0
            have hwt_mod : wt.val % 3 = 1 := by
              have h := hmod_2t t
              rw [hpow_2t t] at h
              rw [h, hj1]
            have hwt_div : ((wt.val / 3 : ℕ) : ZMod (3 ^ N)) =
                ((affinePerm 3 2 2 N hcop32)^[t.val]) y0 := by
              apply ZMod.val_injective (3 ^ N)
              rw [ZMod.val_natCast]
              have h := hiter_T t.val
              change wt.val / 3 % 3 ^ N = (((affinePerm 3 2 2 N hcop32)^[t.val]) y0).val % 3 ^ N at h
              rw [Nat.mod_eq_of_lt (((affinePerm 3 2 2 N hcop32)^[t.val]) y0).val_lt] at h
              exact h
            rw [← hwt_div]
            have hdvd : 3 ^ N ∣ 3 ^ (N + 1) := by rw [pow_succ]; exact dvd_mul_right _ _
            constructor
            · intro hx
              have hval : (3 * x + 1).val = wt.val := congrArg ZMod.val hx
              have hx3 : (3 * x + 1).val = (3 * x.val + 1) % 3 ^ (N + 1) := by
                have hcast : 3 * x + 1 = ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by push_cast; simp
                rw [hcast, ZMod.val_natCast]
              rw [hx3] at hval
              have hdiv_mod : ∀ a : ℕ, (a % (3 * 3 ^ N)) / 3 = (a / 3) % 3 ^ N := by
                intro a
                have h1 : a = a % (3 * 3 ^ N) + 3 * (3 ^ N * (a / (3 * 3 ^ N))) := by
                  have := Nat.mod_add_div a (3 * 3 ^ N); linarith
                have h2 : a / 3 = (a % (3 * 3 ^ N)) / 3 + 3 ^ N * (a / (3 * 3 ^ N)) := by
                  conv_lhs => rw [h1]
                  rw [Nat.add_mul_div_left _ _ (by decide : 0 < 3)]
                have hlt : (a % (3 * 3 ^ N)) / 3 < 3 ^ N :=
                  Nat.div_lt_of_lt_mul (Nat.mod_lt a (by positivity))
                rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
              apply ZMod.val_injective (3 ^ N)
              rw [zmodProj_val 3 N x, ZMod.val_natCast, ← hval]
              have hdiv_mod' : ((3 * x.val + 1) % 3 ^ (N + 1)) / 3 = ((3 * x.val + 1) / 3) % 3 ^ N := by
                have hgen : ∀ a : ℕ, (a % 3 ^ (N + 1)) / 3 = (a / 3) % 3 ^ N := fun a => by
                  rw [pow_succ']; exact hdiv_mod a
                exact hgen (3 * x.val + 1)
              rw [hdiv_mod', Nat.mul_add_div (by decide : 0 < 3),
                Nat.div_eq_of_lt (by decide : 1 < 3), add_zero, Nat.mod_mod]
            · intro hproj
              have hxm : x.val % 3 ^ N = wt.val / 3 := by
                have h := congrArg ZMod.val hproj
                rw [zmodProj_val 3 N x, ZMod.val_natCast] at h
                have hlt : wt.val / 3 < 3 ^ N :=
                  Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using wt.val_lt)
                rw [Nat.mod_eq_of_lt hlt] at h
                exact h
              apply ZMod.val_injective (3 ^ (N + 1))
              have hx3 : (3 * x + 1).val = (3 * x.val + 1) % 3 ^ (N + 1) := by
                have hcast : 3 * x + 1 = ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by push_cast; simp
                rw [hcast, ZMod.val_natCast]
              rw [hx3]
              have hsplit := Nat.mod_add_div x.val (3 ^ N)
              have hpow : 3 ^ (N + 1) = 3 * 3 ^ N := by rw [pow_succ']
              have hmul : 3 * x.val + 1 = wt.val + 3 ^ (N + 1) * (x.val / 3 ^ N) := by
                have hwt_eq : wt.val = 3 * (wt.val / 3) + 1 := by omega
                have hpow_mul : 3 ^ (N + 1) * (x.val / 3 ^ N) = 3 * (3 ^ N * (x.val / 3 ^ N)) := by
                  have hgen : ∀ k : ℕ, 3 ^ (N + 1) * k = 3 * (3 ^ N * k) := fun k => by rw [pow_succ', mul_assoc]
                  exact hgen (x.val / 3 ^ N)
                linarith
              rw [hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt wt.val_lt]
          have hsum_t : ∀ t : Fin (3 ^ N),
              ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ (N + 1)) =>
                  syrMod (N + 1) (2 * t.val + j.val + 1) x = u),
                syrMeasure (N + 1) x =
              syrMeasure N (((affinePerm 3 2 2 N hcop32)^[t.val]) y0) := by
            intro t
            rw [hfilt_eq t, syrMeasure_projective N]
          simp_rw [hsum_t]
          -- Now match permResolvent using period P = 3^N of T_4 on ZMod (3^N)!
          have hper_T : ∀ y : ZMod (3 ^ N), ((affinePerm 3 2 2 N hcop32)^[3 ^ N]) y = y := by
            intro y
            have hiter_formula : ∀ k : ℕ,
                3 * (((affinePerm 3 2 2 N hcop32)^[k]) y).val + 1 ≡
                  4 ^ k * (3 * y.val + 1) [MOD 3 ^ (N + 1)] := by
              intro k
              have hT_step : ∀ z : ZMod (3 ^ N), affinePerm 3 2 2 N hcop32 z = 4 * z + 1 := by
                intro z; unfold affinePerm
                change ((4 : ℕ) : ZMod (3 ^ N)) * z + ((1 : ℕ) : ZMod (3 ^ N)) = 4 * z + 1
                push_cast; rfl
              induction k with
              | zero => simp; rfl
              | succ k ihk =>
                rw [Function.iterate_succ_apply', hT_step]
                set zk := ((affinePerm 3 2 2 N hcop32)^[k]) y
                have hz_mod : (4 * zk + 1).val ≡ 4 * zk.val + 1 [MOD 3 ^ N] := by
                  have hcast : 4 * zk + 1 = ((4 * zk.val + 1 : ℕ) : ZMod (3 ^ N)) := by push_cast; simp
                  rw [hcast, ZMod.val_natCast]
                  exact Nat.mod_modEq _ _
                have h3mul : 3 * (4 * zk + 1).val ≡ 3 * (4 * zk.val + 1) [MOD 3 ^ (N + 1)] := by
                  have hpow : 3 ^ (N + 1) = 3 * 3 ^ N := by rw [pow_succ']
                  rw [hpow]
                  exact hz_mod.mul_left' 3
                have h1 : 3 * (4 * zk + 1).val + 1 ≡ 4 * (3 * zk.val + 1) [MOD 3 ^ (N + 1)] := by
                  have hadd := h3mul.add_right 1
                  have hring : 3 * (4 * zk.val + 1) + 1 = 4 * (3 * zk.val + 1) := by ring
                  rwa [hring] at hadd
                have h2 : 4 * (3 * zk.val + 1) ≡ 4 ^ (k + 1) * (3 * y.val + 1) [MOD 3 ^ (N + 1)] := by
                  rw [pow_succ' 4 k, mul_assoc]
                  exact ihk.mul_left 4
                exact h1.trans h2
            have h3n := hiter_formula (3 ^ N)
            have h4per : 4 ^ (3 ^ N) ≡ 1 [MOD 3 ^ (N + 1)] := by
              have hdvd := four_pow_three_pow_mod N
              have hpos : 1 ≤ 4 ^ (3 ^ N) := Nat.one_le_pow _ _ (by decide)
              exact (Nat.modEq_iff_dvd' hpos).mpr hdvd |>.symm
            have hcong : 3 * (((affinePerm 3 2 2 N hcop32)^[3 ^ N]) y).val + 1 ≡
                3 * y.val + 1 [MOD 3 ^ (N + 1)] := by
              have h1 := (h4per.mul_right (3 * y.val + 1))
              rw [one_mul] at h1
              exact h3n.trans h1
            have hcong3 : 3 * (((affinePerm 3 2 2 N hcop32)^[3 ^ N]) y).val ≡
                3 * y.val [MOD 3 ^ (N + 1)] := Nat.ModEq.add_right_cancel' 1 hcong
            have hcongN : (((affinePerm 3 2 2 N hcop32)^[3 ^ N]) y).val ≡ y.val [MOD 3 ^ N] := by
              have hpow : 3 ^ (N + 1) = 3 * 3 ^ N := by rw [pow_succ']
              rw [hpow] at hcong3
              change _ % 3 ^ N = _ % 3 ^ N
              have h1 : (3 * (((affinePerm 3 2 2 N hcop32)^[3 ^ N]) y).val) % (3 * 3 ^ N) =
                  (3 * y.val) % (3 * 3 ^ N) := hcong3
              rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h1
              exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h1
            apply ZMod.val_injective (3 ^ N)
            change _ % 3 ^ N = _ % 3 ^ N at hcongN
            rw [Nat.mod_eq_of_lt (((affinePerm 3 2 2 N hcop32)^[3 ^ N]) y).val_lt,
              Nat.mod_eq_of_lt y.val_lt] at hcongN
            exact hcongN
          have hr_abs : |(1 - (1 / 2 : ℝ)) ^ 2| < 1 := by norm_num
          have hP_pos : 0 < 3 ^ N := by positivity
          rw [permResolvent_eq_of_period (affinePerm 3 2 2 N hcop32) hr_abs hP_pos hper_T]
          have hgw_match : ∀ t : Fin (3 ^ N),
              (3 : ℝ) ^ (N + 1) * geomWeight (2 * 3 ^ N) ⟨2 * t.val + j.val, by omega⟩ =
                (3 : ℝ) * (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) ^ j.val *
                  ((1 - ((1 - (1 / 2 : ℝ)) ^ 2) ^ (3 ^ N))⁻¹ *
                    (((1 - (1 / 2 : ℝ)) ^ 2) ^ t.val * (3 : ℝ) ^ N)) := by
            intro t
            unfold geomWeight
            have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * 3 ^ N) := by positivity
            have h2_ne : (2 : ℝ) ^ (2 * 3 ^ N) ≠ 0 := ne_of_gt h2pow_pos
            have h2_1_ne : (2 : ℝ) ^ (2 * 3 ^ N) - 1 ≠ 0 := by
              have hge : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * 3 ^ N) := by
                have hnat : 2 ≤ 2 ^ (2 * 3 ^ N) := by
                  calc 2 = 2 ^ 1 := rfl
                  _ ≤ 2 ^ (2 * 3 ^ N) := Nat.pow_le_pow_right (by decide) (by have := Nat.one_le_pow N 3 (by decide); omega)
                exact_mod_cast hnat
              linarith
            have hsub_cast : ((2 ^ (2 * 3 ^ N) - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (2 * 3 ^ N) - 1 := by
              have hge : 1 ≤ 2 ^ (2 * 3 ^ N) := Nat.one_le_two_pow
              rw [Nat.cast_sub hge]; push_cast; rfl
            have h1mq_eq : 1 - ((1 - (1 / 2 : ℝ)) ^ 2) ^ (3 ^ N) =
                ((2 : ℝ) ^ (2 * 3 ^ N) - 1) / (2 : ℝ) ^ (2 * 3 ^ N) := by
              have hq : ((1 - (1 / 2 : ℝ)) ^ 2) ^ (3 ^ N) = ((2 : ℝ) ^ (2 * 3 ^ N))⁻¹ := by
                rw [show (1 - (1 / 2 : ℝ)) ^ 2 = ((2 : ℝ) ^ 2)⁻¹ by norm_num, inv_pow, ← pow_mul]
              rw [hq]
              field_simp [h2_ne]
            have hexp_sum : 2 * 3 ^ N - 1 - (2 * t.val + j.val) + (2 * t.val + j.val + 1) = 2 * 3 ^ N := by
              omega
            have hnum : ((2 ^ (2 * 3 ^ N - 1 - (2 * t.val + j.val)) : ℕ) : ℝ) =
                (2 : ℝ) ^ (2 * 3 ^ N) * ((2 : ℝ) ^ (2 * t.val + j.val + 1))⁻¹ := by
              have hmul : (2 : ℝ) ^ (2 * 3 ^ N - 1 - (2 * t.val + j.val)) * (2 : ℝ) ^ (2 * t.val + j.val + 1) =
                  (2 : ℝ) ^ (2 * 3 ^ N) := by
                rw [← pow_add, hexp_sum]
              push_cast
              have hne : (2 : ℝ) ^ (2 * t.val + j.val + 1) ≠ 0 := by positivity
              rw [← hmul, mul_inv_cancel_right₀ hne]
            rw [hsub_cast, h1mq_eq, hnum, inv_div]
            have hpow_r : (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) ^ j.val * ((1 - (1 / 2 : ℝ)) ^ 2) ^ t.val =
                ((2 : ℝ) ^ (2 * t.val + j.val + 1))⁻¹ := by
              have h1 : (1 - (1 / 2 : ℝ)) = (2 : ℝ)⁻¹ := by norm_num
              rw [h1, ← pow_mul, inv_pow, inv_pow, one_div]
              rw [← mul_inv, ← mul_inv]
              congr 1
              rw [pow_add, pow_add, pow_one]; ring
            have h3pow : (3 : ℝ) ^ (N + 1) = (3 : ℝ) * (3 : ℝ) ^ N := by rw [pow_succ']
            rw [h3pow]
            calc
              (3 : ℝ) * (3 : ℝ) ^ N *
                  ((2 : ℝ) ^ (2 * 3 ^ N) * ((2 : ℝ) ^ (2 * t.val + j.val + 1))⁻¹ /
                    ((2 : ℝ) ^ (2 * 3 ^ N) - 1))
                  = (3 : ℝ) * (3 : ℝ) ^ N *
                      (((2 : ℝ) ^ (2 * 3 ^ N) / ((2 : ℝ) ^ (2 * 3 ^ N) - 1)) *
                        ((2 : ℝ) ^ (2 * t.val + j.val + 1))⁻¹) := by ring
              _ = (3 : ℝ) * (3 : ℝ) ^ N *
                      (((2 : ℝ) ^ (2 * 3 ^ N) / ((2 : ℝ) ^ (2 * 3 ^ N) - 1)) *
                        ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) ^ j.val * ((1 - (1 / 2 : ℝ)) ^ 2) ^ t.val)) := by
                    rw [hpow_r]
              _ = ((3 : ℕ) : ℝ) * (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) ^ j.val *
                      ((2 : ℝ) ^ (2 * 3 ^ N) / ((2 : ℝ) ^ (2 * 3 ^ N) - 1) *
                        (((1 - (1 / 2 : ℝ)) ^ 2) ^ t.val * (3 : ℝ) ^ N)) := by
                    push_cast; ring
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t _
          rw [← mul_assoc ((3 : ℝ) ^ (N + 1)), hgw_match t]
          ring
        · simp only [Nat.cast_ofNat, hj1, ↓reduceIte]
          symm
          rw [mul_eq_zero]
          right
          apply Finset.sum_eq_zero
          intro t _
          rw [mul_eq_zero]
          right
          apply Finset.sum_eq_zero
          intro x hx
          exfalso
          have hx' := (hsyr_iff _ x).mp (Finset.mem_filter.mp hx).2
          have h3_mod : (3 * x + 1).val % 3 = 1 := by
            have hmdvd : 3 ∣ 3 ^ (N + 1) := dvd_pow_self 3 (Nat.succ_ne_zero N)
            have hcast : 3 * x + 1 = ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by push_cast; simp
            rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hmdvd, Nat.mul_add_mod]
          rw [hx', hmod_2t t] at h3_mod
          exact hj1 h3_mod
  refine ⟨hbridge, ?_⟩
  intro N
  have hmain := (exact_martingale_shell_lifting_and_multiplicative_poisson_product
    3 2 2 (by decide) (by decide) hcop32 hord32 (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) 1).2.2.2 N
  rcases hmain with ⟨_, _, _, _, hlo, hhi⟩
  have hlam : lamMAdic 3 (1 / 2 : ℝ) = 1 := by unfold lamMAdic; norm_num
  have hlo_val : lamMAdic 3 (1 / 2 : ℝ) * ((1 - (1 - (1 / 2 : ℝ)) ^ 2) / (1 + (1 - (1 / 2 : ℝ)) ^ 2)) = 3 / 5 := by
    rw [hlam]; norm_num
  have hhi_val : lamMAdic 3 (1 / 2 : ℝ) * ((1 + (1 - (1 / 2 : ℝ)) ^ 2) / (1 - (1 - (1 / 2 : ℝ)) ^ 2)) = 5 / 3 := by
    rw [hlam]; norm_num
  rw [hlo_val] at hlo
  rw [hhi_val] at hhi
  exact ⟨hlo, hhi⟩

/-!
## Section 2: Controlled `(5, 2)` vs `(5, 3)` `L = 4` Causal Collision Theorem (`[KP1B]`)
-/

/-- General `(m, g)` `L`-step Syracuse integer tuple key `(W(a), ∑_i a_i)` where
`W(a) = ∑_{i < L} m^{L-1-i} g^{∑_{j < i} (v_min + a_j)}`. -/
def genSyrTupleKey (m g v_min L : ℕ) (a : Fin L → ℕ) : ℕ × ℕ :=
  (∑ i : Fin L, m ^ (L - 1 - i.val) * g ^ (∑ j : Fin L, if j.val < i.val then v_min + a j else 0),
   ∑ i : Fin L, a i)

/-- Truncated `(m, g)` `L^q` box functional on `a ∈ {0, ..., V - 1}^L`. -/
noncomputable def genBoxLqTrunc (m g v_min L V : ℕ) (p q : ℝ) : ℝ :=
  ((m : ℝ) ^ L) ^ (q - 1) *
    ∑ w ∈ (Finset.univ : Finset (Fin L → Fin V)).image
        (fun a => genSyrTupleKey m g v_min L (fun i => (a i).val)),
      (∑ a ∈ (Finset.univ : Finset (Fin L → Fin V)).filter
          (fun a => genSyrTupleKey m g v_min L (fun i => (a i).val) = w),
        p ^ L * (1 - p) ^ (∑ i : Fin L, (a i).val)) ^ q

/-- Exact `L^q` critical factor `Λ_{m, q}(p) = m^{q-1} p^q / (1 - (1 - p)^q)`. -/
noncomputable def lamLqMAdicW18 (m : ℕ) (p q : ℝ) : ℝ :=
  (m : ℝ) ^ (q - 1) * p ^ q / (1 - (1 - p) ^ q)

private lemma nat_pow_three_ne_21 (n : ℕ) : 3 ^ n ≠ 21 := by
  by_cases h : n ≤ 2
  · interval_cases n <;> decide
  · have hge : 27 ≤ 3 ^ n := by
      calc 27 = 3 ^ 3 := rfl
      _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
    omega

private lemma five_three_L4_key_injective (v_min : ℕ) :
    Function.Injective (fun a : Fin 4 → ℕ => genSyrTupleKey 5 3 v_min 4 a) := by
  have hcore : ∀ s1 s2 s3 t1 t2 t3 : ℕ,
      s1 ≤ s2 → s2 ≤ s3 → t1 ≤ t2 → t2 ≤ t3 →
      25 * 3 ^ s1 + 5 * 3 ^ s2 + 3 ^ s3 = 25 * 3 ^ t1 + 5 * 3 ^ t2 + 3 ^ t3 →
      s1 = t1 ∧ s2 = t2 ∧ s3 = t3 := by
    have haux : ∀ s1 s2 s3 t1 t2 t3 : ℕ,
        s1 ≤ t1 → s1 ≤ s2 → s2 ≤ s3 → t1 ≤ t2 → t2 ≤ t3 →
        25 * 3 ^ s1 + 5 * 3 ^ s2 + 3 ^ s3 = 25 * 3 ^ t1 + 5 * 3 ^ t2 + 3 ^ t3 →
        s1 = t1 ∧ s2 = t2 ∧ s3 = t3 := by
      intro s1 s2 s3 t1 t2 t3 hs1t1 hs12 hs23 ht12 ht23 heq
      set a := s2 - s1
      set b := s3 - s1
      set d := t1 - s1
      set a' := t2 - t1
      set b' := t3 - t1
      have hdiv : 25 + 5 * 3 ^ a + 3 ^ b = 3 ^ d * (25 + 5 * 3 ^ a' + 3 ^ b') := by
        have h3pos : 0 < 3 ^ s1 := by positivity
        have h1 : 3 ^ s1 * (25 + 5 * 3 ^ a + 3 ^ b) = 25 * 3 ^ s1 + 5 * 3 ^ s2 + 3 ^ s3 := by
          have ha : s1 + a = s2 := by omega
          have hb : s1 + b = s3 := by omega
          calc
            3 ^ s1 * (25 + 5 * 3 ^ a + 3 ^ b)
                = 25 * 3 ^ s1 + 5 * (3 ^ s1 * 3 ^ a) + 3 ^ s1 * 3 ^ b := by ring
            _ = 25 * 3 ^ s1 + 5 * 3 ^ (s1 + a) + 3 ^ (s1 + b) := by rw [← pow_add, ← pow_add]
            _ = 25 * 3 ^ s1 + 5 * 3 ^ s2 + 3 ^ s3 := by rw [ha, hb]
        have h2 : 3 ^ s1 * (3 ^ d * (25 + 5 * 3 ^ a' + 3 ^ b')) = 25 * 3 ^ t1 + 5 * 3 ^ t2 + 3 ^ t3 := by
          have hd : s1 + d = t1 := by omega
          have ha' : t1 + a' = t2 := by omega
          have hb' : t1 + b' = t3 := by omega
          calc
            3 ^ s1 * (3 ^ d * (25 + 5 * 3 ^ a' + 3 ^ b'))
                = (3 ^ s1 * 3 ^ d) * (25 + 5 * 3 ^ a' + 3 ^ b') := by ring
            _ = 3 ^ t1 * (25 + 5 * 3 ^ a' + 3 ^ b') := by rw [← pow_add, hd]
            _ = 25 * 3 ^ t1 + 5 * (3 ^ t1 * 3 ^ a') + 3 ^ t1 * 3 ^ b' := by ring
            _ = 25 * 3 ^ t1 + 5 * 3 ^ (t1 + a') + 3 ^ (t1 + b') := by rw [← pow_add, ← pow_add]
            _ = 25 * 3 ^ t1 + 5 * 3 ^ t2 + 3 ^ t3 := by rw [ha', hb']
        exact Nat.eq_of_mul_eq_mul_left h3pos (by rw [h1, h2, heq])
      by_cases hd0 : d = 0
      · have hs1_eq : s1 = t1 := by omega
        rw [hd0, pow_zero, one_mul] at hdiv
        have hsub : 5 * 3 ^ a + 3 ^ b = 5 * 3 ^ a' + 3 ^ b' := by omega
        have h2step : ∀ u v u' v' : ℕ, u ≤ u' → u ≤ v → u' ≤ v' →
            5 * 3 ^ u + 3 ^ v = 5 * 3 ^ u' + 3 ^ v' → u = u' ∧ v = v' := by
          intro u v u' v' huu' huv hu'v' h5
          have h3pos : 0 < 3 ^ u := by positivity
          have hred : 5 + 3 ^ (v - u) = 3 ^ (u' - u) * (5 + 3 ^ (v' - u')) := by
            have h1 : 3 ^ u * (5 + 3 ^ (v - u)) = 5 * 3 ^ u + 3 ^ v := by
              calc
                3 ^ u * (5 + 3 ^ (v - u)) = 5 * 3 ^ u + 3 ^ u * 3 ^ (v - u) := by ring
                _ = 5 * 3 ^ u + 3 ^ (u + (v - u)) := by rw [← pow_add]
                _ = 5 * 3 ^ u + 3 ^ v := by rw [Nat.add_sub_of_le huv]
            have h2 : 3 ^ u * (3 ^ (u' - u) * (5 + 3 ^ (v' - u'))) = 5 * 3 ^ u' + 3 ^ v' := by
              calc
                3 ^ u * (3 ^ (u' - u) * (5 + 3 ^ (v' - u')))
                    = (3 ^ u * 3 ^ (u' - u)) * (5 + 3 ^ (v' - u')) := by ring
                _ = 3 ^ u' * (5 + 3 ^ (v' - u')) := by rw [← pow_add, Nat.add_sub_of_le huu']
                _ = 5 * 3 ^ u' + 3 ^ u' * 3 ^ (v' - u') := by ring
                _ = 5 * 3 ^ u' + 3 ^ (u' + (v' - u')) := by rw [← pow_add]
                _ = 5 * 3 ^ u' + 3 ^ v' := by rw [Nat.add_sub_of_le hu'v']
            exact Nat.eq_of_mul_eq_mul_left h3pos (by rw [h1, h2, h5])
          by_cases hu_eq : u = u'
          · rw [hu_eq, Nat.sub_self, pow_zero, one_mul] at hred
            have hp : 3 ^ (v - u') = 3 ^ (v' - u') := by omega
            have hsub_eq : v - u' = v' - u' := Nat.pow_right_injective (by decide : 2 ≤ 3) hp
            exact ⟨hu_eq, by omega⟩
          · exfalso
            have hdu : 1 ≤ u' - u := by omega
            have h3dvd : 3 ∣ 3 ^ (u' - u) * (5 + 3 ^ (v' - u')) :=
              dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
            rw [← hred] at h3dvd
            by_cases hvu : v = u
            · rw [hvu, Nat.sub_self, pow_zero] at hred
              have hge1 : 3 ≤ 3 ^ (u' - u) := by
                calc 3 = 3 ^ 1 := rfl
                _ ≤ 3 ^ (u' - u) := Nat.pow_le_pow_right (by decide) hdu
              have hge2 : 6 ≤ 5 + 3 ^ (v' - u') := by
                have := Nat.one_le_pow (v' - u') 3 (by decide); omega
              have : 18 ≤ 3 ^ (u' - u) * (5 + 3 ^ (v' - u')) := by nlinarith
              omega
            · have h3vu : 3 ∣ 3 ^ (v - u) := dvd_pow_self 3 (by omega)
              have h3five : 3 ∣ 5 := (Nat.dvd_add_left h3vu).mp h3dvd
              omega
        have ha_b : a = a' ∧ b = b' := by
          rcases le_total a a' with hle | hle
          · exact h2step a b a' b' hle (by omega) (by omega) hsub
          · have h := h2step a' b' a b hle (by omega) (by omega) hsub.symm
            exact ⟨h.1.symm, h.2.symm⟩
        exact ⟨hs1_eq, by omega, by omega⟩
      · exfalso
        have hd1 : 1 ≤ d := by omega
        have h3rhs : 3 ∣ 3 ^ d * (25 + 5 * 3 ^ a' + 3 ^ b') :=
          dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
        rw [← hdiv] at h3rhs
        by_cases ha0 : a = 0
        · by_cases hb0 : b = 0
          · rw [ha0, hb0, pow_zero] at h3rhs; omega
          · have hb1 : 1 ≤ b := by omega
            rw [ha0, pow_zero, mul_one] at hdiv
            have hb_pow : 3 ^ b = 3 * 3 ^ (b - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hb1, pow_succ']
            have hd_pow : 3 ^ d = 3 * 3 ^ (d - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hd1, pow_succ']
            rw [hb_pow, hd_pow] at hdiv
            have hdiv3 : 10 + 3 ^ (b - 1) = 3 ^ (d - 1) * (25 + 5 * 3 ^ a' + 3 ^ b') := by
              apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
              calc
                3 * (10 + 3 ^ (b - 1)) = 25 + 5 + 3 * 3 ^ (b - 1) := by ring
                _ = 3 * 3 ^ (d - 1) * (25 + 5 * 3 ^ a' + 3 ^ b') := hdiv
                _ = 3 * (3 ^ (d - 1) * (25 + 5 * 3 ^ a' + 3 ^ b')) := by ring
            by_cases hd_eq1 : d = 1
            · rw [hd_eq1, Nat.sub_self, pow_zero, one_mul] at hdiv3
              have hpow_eq : 3 ^ (b - 1) = 15 + 5 * 3 ^ a' + 3 ^ b' := by omega
              have hge21 : 21 ≤ 3 ^ (b - 1) := by
                have h1 := Nat.one_le_pow a' 3 (by decide)
                have h2 := Nat.one_le_pow b' 3 (by decide)
                omega
              have hb_ge3 : 3 ≤ b - 1 := by
                by_contra hlt
                have hle2 : b - 1 ≤ 2 := by omega
                have hle9 : 3 ^ (b - 1) ≤ 3 ^ 2 := Nat.pow_le_pow_right (by decide) hle2
                omega
              have h3lhs : 3 ∣ 3 ^ (b - 1) := dvd_pow_self 3 (by omega)
              by_cases ha'0 : a' = 0
              · by_cases hb'0 : b' = 0
                · rw [ha'0, hb'0, pow_zero] at hpow_eq
                  exact nat_pow_three_ne_21 (b - 1) hpow_eq
                · rw [ha'0, pow_zero, mul_one] at hpow_eq
                  rw [hpow_eq] at h3lhs
                  have h3b' : 3 ∣ 3 ^ b' := dvd_pow_self 3 (by omega)
                  have h20 : 15 + 5 + 3 ^ b' = 20 + 3 ^ b' := by omega
                  rw [h20] at h3lhs
                  have h3_20 : 3 ∣ 20 := (Nat.dvd_add_left h3b').mp h3lhs
                  omega
              · have ha'1 : 1 ≤ a' := by omega
                have hb'1 : 1 ≤ b' := by omega
                have h1 : 3 ^ (b - 1) = 3 * 3 ^ (b - 2) := by
                  conv_lhs => rw [show b - 1 = (b - 2) + 1 by omega, pow_succ']
                have h2 : 3 ^ a' = 3 * 3 ^ (a' - 1) := by
                  conv_lhs => rw [← Nat.sub_add_cancel ha'1, pow_succ']
                have h3 : 3 ^ b' = 3 * 3 ^ (b' - 1) := by
                  conv_lhs => rw [← Nat.sub_add_cancel hb'1, pow_succ']
                rw [h1, h2, h3] at hpow_eq
                have hdiv9 : 3 ^ (b - 2) = 5 + 5 * 3 ^ (a' - 1) + 3 ^ (b' - 1) := by omega
                have h3_b2 : 3 ∣ 3 ^ (b - 2) := dvd_pow_self 3 (by omega)
                rw [hdiv9] at h3_b2
                by_cases ha'1_eq : a' - 1 = 0
                · by_cases hb'1_eq : b' - 1 = 0
                  · rw [ha'1_eq, hb'1_eq, pow_zero] at h3_b2; omega
                  · rw [ha'1_eq, pow_zero, mul_one] at h3_b2
                    have h3b'1 : 3 ∣ 3 ^ (b' - 1) := dvd_pow_self 3 (by omega)
                    have h10 : 5 + 5 + 3 ^ (b' - 1) = 10 + 3 ^ (b' - 1) := by omega
                    rw [h10] at h3_b2
                    have h3_10 : 3 ∣ 10 := (Nat.dvd_add_left h3b'1).mp h3_b2
                    omega
                · have h3a'1 : 3 ∣ 5 * 3 ^ (a' - 1) :=
                    dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) 5
                  have h3b'1 : 3 ∣ 3 ^ (b' - 1) := dvd_pow_self 3 (by omega)
                  have h3sum : 3 ∣ 5 * 3 ^ (a' - 1) + 3 ^ (b' - 1) := dvd_add h3a'1 h3b'1
                  rw [add_assoc] at h3_b2
                  have h3_5 : 3 ∣ 5 := (Nat.dvd_add_left h3sum).mp h3_b2
                  omega
            · have h3d1 : 3 ∣ 3 ^ (d - 1) * (25 + 5 * 3 ^ a' + 3 ^ b') :=
                dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
              rw [← hdiv3] at h3d1
              by_cases hb_eq1 : b = 1
              · rw [hb_eq1, Nat.sub_self, pow_zero] at h3d1; omega
              · have h3b1 : 3 ∣ 3 ^ (b - 1) := dvd_pow_self 3 (by omega)
                have h3_10 : 3 ∣ 10 := (Nat.dvd_add_left h3b1).mp h3d1
                omega
        · have ha1 : 1 ≤ a := by omega
          have hb1 : 1 ≤ b := by omega
          have h3a : 3 ∣ 5 * 3 ^ a := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) 5
          have h3b : 3 ∣ 3 ^ b := dvd_pow_self 3 (by omega)
          have h3sum : 3 ∣ 5 * 3 ^ a + 3 ^ b := dvd_add h3a h3b
          rw [add_assoc] at h3rhs
          have h3_25 : 3 ∣ 25 := (Nat.dvd_add_left h3sum).mp h3rhs
          omega
    intro s1 s2 s3 t1 t2 t3 hs12 hs23 ht12 ht23 heq
    rcases le_total s1 t1 with hle | hle
    · exact haux s1 s2 s3 t1 t2 t3 hle hs12 hs23 ht12 ht23 heq
    · have h := haux t1 t2 t3 s1 s2 s3 hle ht12 ht23 hs12 hs23 heq.symm
      exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
  intro a b hab
  have h1 := congrArg Prod.fst hab
  have h2 := congrArg Prod.snd hab
  have hexpand : ∀ f : Fin 4 → ℕ,
      (genSyrTupleKey 5 3 v_min 4 f).1 =
        125 + (25 * 3 ^ (v_min + f 0) + 5 * 3 ^ (2 * v_min + f 0 + f 1) +
          3 ^ (3 * v_min + f 0 + f 1 + f 2)) := by
    intro f
    unfold genSyrTupleKey
    dsimp only
    rw [Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
    have hs0 : (∑ j : Fin 4, if j.val < 0 then v_min + f j else 0) = 0 := by
      rw [Fin.sum_univ_four]; simp
    have hs1 : (∑ j : Fin 4, if j.val < 1 then v_min + f j else 0) = v_min + f 0 := by
      rw [Fin.sum_univ_four]; simp
    have hs2 : (∑ j : Fin 4, if j.val < 2 then v_min + f j else 0) = 2 * v_min + f 0 + f 1 := by
      rw [Fin.sum_univ_four]; simp; omega
    have hs3 : (∑ j : Fin 4, if j.val < 3 then v_min + f j else 0) = 3 * v_min + f 0 + f 1 + f 2 := by
      rw [Fin.sum_univ_four]; simp; omega
    rw [hs0, hs1, hs2, hs3]
    ring
  rw [hexpand a, hexpand b] at h1
  have hsub : 25 * 3 ^ (v_min + a 0) + 5 * 3 ^ (2 * v_min + a 0 + a 1) +
        3 ^ (3 * v_min + a 0 + a 1 + a 2) =
      25 * 3 ^ (v_min + b 0) + 5 * 3 ^ (2 * v_min + b 0 + b 1) +
        3 ^ (3 * v_min + b 0 + b 1 + b 2) := by omega
  have hres := hcore (v_min + a 0) (2 * v_min + a 0 + a 1) (3 * v_min + a 0 + a 1 + a 2)
    (v_min + b 0) (2 * v_min + b 0 + b 1) (3 * v_min + b 0 + b 1 + b 2)
    (by omega) (by omega) (by omega) (by omega) hsub
  have ha0 : a 0 = b 0 := by omega
  have ha1 : a 1 = b 1 := by omega
  have ha2 : a 2 = b 2 := by omega
  dsimp only [genSyrTupleKey] at h2
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at h2
  have ha3 : a 3 = b 3 := by omega
  funext i
  fin_cases i
  · exact ha0
  · exact ha1
  · exact ha2
  · exact ha3

private lemma five_two_true_L4_key_injective {v_min : ℕ} (hv : 1 ≤ v_min) :
    Function.Injective (fun a : Fin 4 → ℕ => genSyrTupleKey 5 2 v_min 4 a) := by
  have h2adic : ∀ s1 s2 s3 t1 t2 t3 : ℕ,
      1 ≤ s1 → s1 < s2 → s2 < s3 → 1 ≤ t1 → t1 < t2 → t2 < t3 →
      25 * 2 ^ s1 + 5 * 2 ^ s2 + 2 ^ s3 = 25 * 2 ^ t1 + 5 * 2 ^ t2 + 2 ^ t3 →
      s1 = t1 ∧ s2 = t2 ∧ s3 = t3 := by
    have hpeel : ∀ u v u' v' : ℕ, u < v → u' < v' →
        5 * 2 ^ u + 2 ^ v = 5 * 2 ^ u' + 2 ^ v' → u = u' ∧ v = v' := by
      intro u v u' v' huv hu'v' heq
      have haux : ∀ a b a' b' : ℕ, a ≤ a' → a < b → a' < b' →
          5 * 2 ^ a + 2 ^ b = 5 * 2 ^ a' + 2 ^ b' → a = a' ∧ b = b' := by
        intro a b a' b' haa' hab ha'b' h5
        have h2pos : 0 < 2 ^ a := by positivity
        have hred : 5 + 2 ^ (b - a) = 2 ^ (a' - a) * (5 + 2 ^ (b' - a')) := by
          have h1 : 2 ^ a * (5 + 2 ^ (b - a)) = 5 * 2 ^ a + 2 ^ b := by
            calc
              2 ^ a * (5 + 2 ^ (b - a)) = 5 * 2 ^ a + 2 ^ a * 2 ^ (b - a) := by ring
              _ = 5 * 2 ^ a + 2 ^ (a + (b - a)) := by rw [← pow_add]
              _ = 5 * 2 ^ a + 2 ^ b := by rw [Nat.add_sub_of_le (le_of_lt hab)]
          have h2 : 2 ^ a * (2 ^ (a' - a) * (5 + 2 ^ (b' - a'))) = 5 * 2 ^ a' + 2 ^ b' := by
            calc
              2 ^ a * (2 ^ (a' - a) * (5 + 2 ^ (b' - a')))
                  = (2 ^ a * 2 ^ (a' - a)) * (5 + 2 ^ (b' - a')) := by ring
              _ = 2 ^ a' * (5 + 2 ^ (b' - a')) := by rw [← pow_add, Nat.add_sub_of_le haa']
              _ = 5 * 2 ^ a' + 2 ^ a' * 2 ^ (b' - a') := by ring
              _ = 5 * 2 ^ a' + 2 ^ (a' + (b' - a')) := by rw [← pow_add]
              _ = 5 * 2 ^ a' + 2 ^ b' := by rw [Nat.add_sub_of_le (le_of_lt ha'b')]
          exact Nat.eq_of_mul_eq_mul_left h2pos (by rw [h1, h2, h5])
        by_cases ha_eq : a = a'
        · rw [ha_eq, Nat.sub_self, pow_zero, one_mul] at hred
          have hp : 2 ^ (b - a') = 2 ^ (b' - a') := by omega
          have hsub : b - a' = b' - a' := Nat.pow_right_injective (by decide : 2 ≤ 2) hp
          exact ⟨ha_eq, by omega⟩
        · exfalso
          have h2rhs : 2 ∣ 2 ^ (a' - a) * (5 + 2 ^ (b' - a')) :=
            dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
          rw [← hred] at h2rhs
          have h2ba : 2 ∣ 2 ^ (b - a) := dvd_pow_self 2 (by omega)
          have h2five : 2 ∣ 5 := (Nat.dvd_add_left h2ba).mp h2rhs
          omega
      rcases le_total u u' with hle | hle
      · exact haux u v u' v' hle huv hu'v' heq
      · have h := haux u' v' u v hle hu'v' huv heq.symm
        exact ⟨h.1.symm, h.2.symm⟩
    have haux3 : ∀ s1 s2 s3 t1 t2 t3 : ℕ,
        s1 ≤ t1 → s1 < s2 → s2 < s3 → t1 < t2 → t2 < t3 →
        25 * 2 ^ s1 + 5 * 2 ^ s2 + 2 ^ s3 = 25 * 2 ^ t1 + 5 * 2 ^ t2 + 2 ^ t3 →
        s1 = t1 ∧ s2 = t2 ∧ s3 = t3 := by
      intro s1 s2 s3 t1 t2 t3 hs1t1 hs12 hs23 ht12 ht23 heq
      have h2pos : 0 < 2 ^ s1 := by positivity
      have hred : 25 + 5 * 2 ^ (s2 - s1) + 2 ^ (s3 - s1) =
          2 ^ (t1 - s1) * (25 + 5 * 2 ^ (t2 - t1) + 2 ^ (t3 - t1)) := by
        have h1 : 2 ^ s1 * (25 + 5 * 2 ^ (s2 - s1) + 2 ^ (s3 - s1)) =
            25 * 2 ^ s1 + 5 * 2 ^ s2 + 2 ^ s3 := by
          calc
            2 ^ s1 * (25 + 5 * 2 ^ (s2 - s1) + 2 ^ (s3 - s1))
                = 25 * 2 ^ s1 + 5 * (2 ^ s1 * 2 ^ (s2 - s1)) + 2 ^ s1 * 2 ^ (s3 - s1) := by ring
            _ = 25 * 2 ^ s1 + 5 * 2 ^ (s1 + (s2 - s1)) + 2 ^ (s1 + (s3 - s1)) := by
                  rw [← pow_add, ← pow_add]
            _ = 25 * 2 ^ s1 + 5 * 2 ^ s2 + 2 ^ s3 := by
                  rw [Nat.add_sub_of_le (le_of_lt hs12), Nat.add_sub_of_le (le_of_lt (lt_trans hs12 hs23))]
        have h2 : 2 ^ s1 * (2 ^ (t1 - s1) * (25 + 5 * 2 ^ (t2 - t1) + 2 ^ (t3 - t1))) =
            25 * 2 ^ t1 + 5 * 2 ^ t2 + 2 ^ t3 := by
          calc
            2 ^ s1 * (2 ^ (t1 - s1) * (25 + 5 * 2 ^ (t2 - t1) + 2 ^ (t3 - t1)))
                = (2 ^ s1 * 2 ^ (t1 - s1)) * (25 + 5 * 2 ^ (t2 - t1) + 2 ^ (t3 - t1)) := by ring
            _ = 2 ^ t1 * (25 + 5 * 2 ^ (t2 - t1) + 2 ^ (t3 - t1)) := by
                  rw [← pow_add, Nat.add_sub_of_le hs1t1]
            _ = 25 * 2 ^ t1 + 5 * (2 ^ t1 * 2 ^ (t2 - t1)) + 2 ^ t1 * 2 ^ (t3 - t1) := by ring
            _ = 25 * 2 ^ t1 + 5 * 2 ^ (t1 + (t2 - t1)) + 2 ^ (t1 + (t3 - t1)) := by
                  rw [← pow_add, ← pow_add]
            _ = 25 * 2 ^ t1 + 5 * 2 ^ t2 + 2 ^ t3 := by
                  rw [Nat.add_sub_of_le (le_of_lt ht12), Nat.add_sub_of_le (le_of_lt (lt_trans ht12 ht23))]
        exact Nat.eq_of_mul_eq_mul_left h2pos (by rw [h1, h2, heq])
      by_cases hs_eq : s1 = t1
      · rw [hs_eq, Nat.sub_self, pow_zero, one_mul] at hred
        have h5 : 5 * 2 ^ (s2 - t1) + 2 ^ (s3 - t1) = 5 * 2 ^ (t2 - t1) + 2 ^ (t3 - t1) := by omega
        have h23 := hpeel (s2 - t1) (s3 - t1) (t2 - t1) (t3 - t1) (by omega) (by omega) h5
        exact ⟨hs_eq, by omega, by omega⟩
      · exfalso
        have h2rhs : 2 ∣ 2 ^ (t1 - s1) * (25 + 5 * 2 ^ (t2 - t1) + 2 ^ (t3 - t1)) :=
          dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
        rw [← hred] at h2rhs
        have h2a : 2 ∣ 5 * 2 ^ (s2 - s1) := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) 5
        have h2b : 2 ∣ 2 ^ (s3 - s1) := dvd_pow_self 2 (by omega)
        have h2sum : 2 ∣ 5 * 2 ^ (s2 - s1) + 2 ^ (s3 - s1) := dvd_add h2a h2b
        rw [add_assoc] at h2rhs
        have h2_25 : 2 ∣ 25 := (Nat.dvd_add_left h2sum).mp h2rhs
        omega
    intro s1 s2 s3 t1 t2 t3 _ hs12 hs23 _ ht12 ht23 heq
    rcases le_total s1 t1 with hle | hle
    · exact haux3 s1 s2 s3 t1 t2 t3 hle hs12 hs23 ht12 ht23 heq
    · have h := haux3 t1 t2 t3 s1 s2 s3 hle ht12 ht23 hs12 hs23 heq.symm
      exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
  intro a b hab
  have h1 := congrArg Prod.fst hab
  have h2 := congrArg Prod.snd hab
  have hexpand : ∀ f : Fin 4 → ℕ,
      (genSyrTupleKey 5 2 v_min 4 f).1 =
        125 + (25 * 2 ^ (v_min + f 0) + 5 * 2 ^ (2 * v_min + f 0 + f 1) +
          2 ^ (3 * v_min + f 0 + f 1 + f 2)) := by
    intro f
    unfold genSyrTupleKey
    dsimp only
    rw [Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
    have hs0 : (∑ j : Fin 4, if j.val < 0 then v_min + f j else 0) = 0 := by
      rw [Fin.sum_univ_four]; simp
    have hs1 : (∑ j : Fin 4, if j.val < 1 then v_min + f j else 0) = v_min + f 0 := by
      rw [Fin.sum_univ_four]; simp
    have hs2 : (∑ j : Fin 4, if j.val < 2 then v_min + f j else 0) = 2 * v_min + f 0 + f 1 := by
      rw [Fin.sum_univ_four]; simp; omega
    have hs3 : (∑ j : Fin 4, if j.val < 3 then v_min + f j else 0) = 3 * v_min + f 0 + f 1 + f 2 := by
      rw [Fin.sum_univ_four]; simp; omega
    rw [hs0, hs1, hs2, hs3]
    ring
  rw [hexpand a, hexpand b] at h1
  have hsub : 25 * 2 ^ (v_min + a 0) + 5 * 2 ^ (2 * v_min + a 0 + a 1) +
        2 ^ (3 * v_min + a 0 + a 1 + a 2) =
      25 * 2 ^ (v_min + b 0) + 5 * 2 ^ (2 * v_min + b 0 + b 1) +
        2 ^ (3 * v_min + b 0 + b 1 + b 2) := by omega
  have hres := h2adic (v_min + a 0) (2 * v_min + a 0 + a 1) (3 * v_min + a 0 + a 1 + a 2)
    (v_min + b 0) (2 * v_min + b 0 + b 1) (3 * v_min + b 0 + b 1 + b 2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hsub
  have ha0 : a 0 = b 0 := by omega
  have ha1 : a 1 = b 1 := by omega
  have ha2 : a 2 = b 2 := by omega
  dsimp only [genSyrTupleKey] at h2
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at h2
  have ha3 : a 3 = b 3 := by omega
  funext i
  fin_cases i
  · exact ha0
  · exact ha1
  · exact ha2
  · exact ha3

private lemma sum_fin_tuple_geom_rpow (L V : ℕ) (_hV : 1 ≤ V) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) :
    ∑ a : Fin L → Fin V, (p ^ L * (1 - p) ^ (∑ i : Fin L, (a i).val)) ^ q =
      (p ^ q * ((1 - ((1 - p) ^ q) ^ V) / (1 - (1 - p) ^ q))) ^ L := by
  have hq_nn : 0 ≤ 1 - p := by linarith
  have hlt1 : (1 - p) ^ q < 1 := Real.rpow_lt_one hq_nn (by linarith) hq0
  have h1mq : 1 - (1 - p) ^ q ≠ 0 := by linarith
  have hterm : ∀ a : Fin L → Fin V,
      (p ^ L * (1 - p) ^ (∑ i : Fin L, (a i).val)) ^ q =
        ∏ i : Fin L, (p ^ q * ((1 - p) ^ q) ^ (a i).val) := by
    intro a
    rw [Real.mul_rpow (pow_nonneg (le_of_lt hp0) L) (pow_nonneg hq_nn _)]
    rw [← Real.rpow_natCast p L, ← Real.rpow_mul (le_of_lt hp0), mul_comm (L : ℝ) q,
      Real.rpow_mul (le_of_lt hp0), Real.rpow_natCast]
    rw [← Real.rpow_natCast (1 - p), ← Real.rpow_mul hq_nn, mul_comm _ q,
      Real.rpow_mul hq_nn, Real.rpow_natCast]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.prod_pow_eq_pow_sum]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin L) (v : Fin V) => p ^ q * ((1 - p) ^ q) ^ v.val)]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
  congr 1
  have h := geom_sum_mul ((1 - p) ^ q) V
  have hne : (1 - p) ^ q - 1 ≠ 0 := by linarith
  have h2 := eq_div_of_mul_eq hne h
  rw [h2]
  field_simp [hne, h1mq]
  ring

private lemma genBoxLqTrunc_eq_of_injective {m g v_min L V : ℕ} (_hm : 2 ≤ m) (_hL : 1 ≤ L)
    (hV : 1 ≤ V) {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q)
    (hinj : Function.Injective (fun a : Fin L → ℕ => genSyrTupleKey m g v_min L a)) :
    genBoxLqTrunc m g v_min L V p q =
      (lamLqMAdicW18 m p q * (1 - ((1 - p) ^ q) ^ V)) ^ L := by
  have hinj_fin : Function.Injective (fun a : Fin L → Fin V =>
      genSyrTupleKey m g v_min L (fun i => (a i).val)) := by
    intro a b hab
    have hnat := hinj hab
    funext i
    exact Fin.ext (congrFun hnat i)
  unfold genBoxLqTrunc
  rw [Finset.sum_image (fun a _ b _ h => hinj_fin h)]
  have hsing : ∀ a : Fin L → Fin V,
      (Finset.univ : Finset (Fin L → Fin V)).filter
        (fun b => genSyrTupleKey m g v_min L (fun i => (b i).val) =
          genSyrTupleKey m g v_min L (fun i => (a i).val)) = {a} := by
    intro a
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => hinj_fin h, fun h => by rw [h]⟩
  simp_rw [hsing, Finset.sum_singleton]
  rw [sum_fin_tuple_geom_rpow L V hV hp0 hp1 hq0]
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by positivity
  have hm_pow : ((m : ℝ) ^ L) ^ (q - 1) = ((m : ℝ) ^ (q - 1)) ^ L := by
    rw [← Real.rpow_natCast (m : ℝ) L, ← Real.rpow_mul hm_nn, mul_comm (L : ℝ) (q - 1),
      Real.rpow_mul hm_nn, Real.rpow_natCast]
  rw [hm_pow, ← mul_pow]
  congr 1
  unfold lamLqMAdicW18
  ring

/-- **Theorem 2.1 (`[KP1B]`): Controlled `(5, 2)` vs `(5, 3)` `L = 4` Causal Collision Theorem**.
Both `(5, 2)` and `(5, 3)` have identical modulus `m = 5`, order `L = 4`, critical `p_2 = 1/3`,
`q = 2/3`, `q^L = 16/81`, `Λ_5(1/3) = 1`, and singular-value enclosure `[65/97, 97/65]`.
Yet `(5, 3)` is `3`-adically `L = 4`-collision-free for EVERY `v_min ≥ 0` (including `SHIFT`!),
while `(5, 2)` separates cleanly: `TRUE` (`v_min ≥ 1`) strictly contracts `< 1`, whereas `SHIFT`
(`v_min = 0`) hits the exact collision `(0, 0, 5, 0) ↔ (1, 0, 0, 4)` (`W = 187, S = 5`) and
strictly exceeds `1` for all large `V`! -/
theorem controlled_five_two_vs_five_three_causal_collision_theorem :
    have hcop52 : Nat.Coprime 2 5 := by decide
    have hcop53 : Nat.Coprime 3 5 := by decide
    -- (1) Identical operator parameters & SV enclosure [65/97, 97/65] for (5, 2) and (5, 3)
    (lamMAdic 5 (1 / 3 : ℝ) = 1 ∧
      (1 - (1 - (1 / 3 : ℝ)) ^ 4) / (1 + (1 - (1 / 3 : ℝ)) ^ 4) = 65 / 97 ∧
      (1 + (1 - (1 / 3 : ℝ)) ^ 4) / (1 - (1 - (1 / 3 : ℝ)) ^ 4) = 97 / 65 ∧
      (∀ (N : ℕ) (v_min : ℕ) (f : ZMod (5 ^ N) → ℝ),
        (65 / 97 : ℝ) * (∑ y : ZMod (5 ^ N), (f y) ^ 2) ≤
          (5 : ℝ)⁻¹ * ∑ u : ZMod (5 ^ (N + 1)), (liftOp 5 2 4 hcop52 (1 / 3 : ℝ) v_min N f u) ^ 2 ∧
        (5 : ℝ)⁻¹ * ∑ u : ZMod (5 ^ (N + 1)), (liftOp 5 2 4 hcop52 (1 / 3 : ℝ) v_min N f u) ^ 2 ≤
          (97 / 65 : ℝ) * (∑ y : ZMod (5 ^ N), (f y) ^ 2)) ∧
      (∀ (N : ℕ) (v_min : ℕ) (f : ZMod (5 ^ N) → ℝ),
        (65 / 97 : ℝ) * (∑ y : ZMod (5 ^ N), (f y) ^ 2) ≤
          (5 : ℝ)⁻¹ * ∑ u : ZMod (5 ^ (N + 1)), (liftOp 5 3 4 hcop53 (1 / 3 : ℝ) v_min N f u) ^ 2 ∧
        (5 : ℝ)⁻¹ * ∑ u : ZMod (5 ^ (N + 1)), (liftOp 5 3 4 hcop53 (1 / 3 : ℝ) v_min N f u) ^ 2 ≤
          (97 / 65 : ℝ) * (∑ y : ZMod (5 ^ N), (f y) ^ 2))) ∧
    -- (2) Control (5, 3): 100% L=4-collision-free for EVERY v_min ≥ 0 (incl. SHIFT v_min = 0!)
    (∀ (v_min V : ℕ), 1 ≤ V →
      genBoxLqTrunc 5 3 v_min 4 V (1 / 3 : ℝ) 2 < 1) ∧
    -- (3) (5, 2) TRUE (v_min ≥ 1): strictly < 1 for ALL V ≥ 1
    (∀ (v_min V : ℕ), 1 ≤ v_min → 1 ≤ V →
      genBoxLqTrunc 5 2 v_min 4 V (1 / 3 : ℝ) 2 < 1) ∧
    -- (4) (5, 2) SHIFT (v_min = 0): exact collision W = 187 forces strictly > 1 for all V ≥ V0
    (∃ V0 : ℕ, 6 ≤ V0 ∧ ∀ V : ℕ, V0 ≤ V →
      1 < genBoxLqTrunc 5 2 0 4 V (1 / 3 : ℝ) 2) := by
  have hcop52 : Nat.Coprime 2 5 := by decide
  have hcop53 : Nat.Coprime 3 5 := by decide
  have hord52 : ∀ j₁ j₂ : Fin 4, 2 ^ j₁.val % 5 = 2 ^ j₂.val % 5 → j₁ = j₂ := by
    intro j₁ j₂ h; fin_cases j₁ <;> fin_cases j₂ <;> simp_all
  have hord53 : ∀ j₁ j₂ : Fin 4, 3 ^ j₁.val % 5 = 3 ^ j₂.val % 5 → j₁ = j₂ := by
    intro j₁ j₂ h; fin_cases j₁ <;> fin_cases j₂ <;> simp_all
  have hlam5 : lamMAdic 5 (1 / 3 : ℝ) = 1 := by unfold lamMAdic; norm_num
  have hlam5_q2 : lamLqMAdicW18 5 (1 / 3 : ℝ) 2 = 1 := by
    unfold lamLqMAdicW18; norm_num
  have hlo5 : (1 - (1 - (1 / 3 : ℝ)) ^ 4) / (1 + (1 - (1 / 3 : ℝ)) ^ 4) = 65 / 97 := by norm_num
  have hhi5 : (1 + (1 - (1 / 3 : ℝ)) ^ 4) / (1 - (1 - (1 / 3 : ℝ)) ^ 4) = 97 / 65 := by norm_num
  refine ⟨⟨hlam5, hlo5, hhi5, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro N v_min f
    have h := (exact_polar_gram_poisson_operator_and_sv_enclosure
      5 2 4 (by decide) (by decide) hcop52 hord52 (p := (1 / 3 : ℝ)) (by norm_num) (by norm_num) v_min N).2.2 f
    simp only [hlam5, one_mul, hlo5, hhi5, Nat.cast_ofNat] at h
    exact h
  · intro N v_min f
    have h := (exact_polar_gram_poisson_operator_and_sv_enclosure
      5 3 4 (by decide) (by decide) hcop53 hord53 (p := (1 / 3 : ℝ)) (by norm_num) (by norm_num) v_min N).2.2 f
    simp only [hlam5, one_mul, hlo5, hhi5, Nat.cast_ofNat] at h
    exact h
  · intro v_min V hV
    rw [genBoxLqTrunc_eq_of_injective (by decide) (by decide) hV (by norm_num) (by norm_num)
      (by norm_num) (five_three_L4_key_injective v_min), hlam5_q2, one_mul]
    have hpow_pos : 0 < ((1 - (1 / 3 : ℝ)) ^ (2 : ℝ)) ^ V := by positivity
    have hpow_lt : ((1 - (1 / 3 : ℝ)) ^ (2 : ℝ)) ^ V < 1 := by
      have hbase : (1 - (1 / 3 : ℝ)) ^ (2 : ℝ) = (4 / 9 : ℝ) := by norm_num
      rw [hbase]
      exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    exact pow_lt_one₀ (by linarith) (by linarith) (by decide)
  · intro v_min V hv hV
    rw [genBoxLqTrunc_eq_of_injective (by decide) (by decide) hV (by norm_num) (by norm_num)
      (by norm_num) (five_two_true_L4_key_injective hv), hlam5_q2, one_mul]
    have hpow_pos : 0 < ((1 - (1 / 3 : ℝ)) ^ (2 : ℝ)) ^ V := by positivity
    have hpow_lt : ((1 - (1 / 3 : ℝ)) ^ (2 : ℝ)) ^ V < 1 := by
      have hbase : (1 - (1 / 3 : ℝ)) ^ (2 : ℝ) = (4 / 9 : ℝ) := by norm_num
      rw [hbase]
      exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    exact pow_lt_one₀ (by linarith) (by linarith) (by decide)
  · -- Exact L=4 collision at (5, 2) SHIFT: a* = (0, 0, 5, 0) and b* = (1, 0, 0, 4) both give (187, 5)!
    -- Excess over diagonal sum is ≥ 2 * 5^4 * w0^2 = 2 * 625 * ((1/3)^4 * (2/3)^5)^2 > 0!
    set w0 : ℝ := (1 / 3 : ℝ) ^ 4 * (2 / 3 : ℝ) ^ 5
    have hexcess_pos : 0 < 2 * (5 : ℝ) ^ 4 * w0 ^ 2 := by positivity
    -- Since (1 - (4/9)^V)^4 → 1 as V → ∞, pick V0 ≥ 6 with (1 - (4/9)^V0)^4 > 1 - 2 * 5^4 * w0^2
    have htend : Filter.Tendsto (fun V : ℕ => ((1 : ℝ) - (4 / 9 : ℝ) ^ V) ^ 4) Filter.atTop (nhds 1) := by
      have h0 : Filter.Tendsto (fun V : ℕ => (4 / 9 : ℝ) ^ V) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h1 : Filter.Tendsto (fun V : ℕ => (1 : ℝ) - (4 / 9 : ℝ) ^ V) Filter.atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub h0
      simpa using h1.pow 4
    have hev := (Metric.tendsto_atTop.mp htend) (2 * (5 : ℝ) ^ 4 * w0 ^ 2) hexcess_pos
    rcases hev with ⟨N1, hN1⟩
    refine ⟨max N1 6, le_max_right N1 6, ?_⟩
    intro V hV
    have hV6 : 6 ≤ V := le_trans (le_max_right N1 6) hV
    have hVN1 : N1 ≤ V := le_trans (le_max_left N1 6) hV
    have hdist := hN1 V hVN1
    rw [Real.dist_eq] at hdist
    have hdiag_gt : 1 - 2 * (5 : ℝ) ^ 4 * w0 ^ 2 < ((1 : ℝ) - (4 / 9 : ℝ) ^ V) ^ 4 := by
      have := (abs_lt.mp hdist).1; linarith
    -- Define the colliding pair aStar = (0, 0, 5, 0) and bStar = (1, 0, 0, 4) in Fin 4 → Fin V
    let aStar : Fin 4 → Fin V := fun i =>
      match i with
      | ⟨0, _⟩ => ⟨0, by omega⟩
      | ⟨1, _⟩ => ⟨0, by omega⟩
      | ⟨2, _⟩ => ⟨5, by omega⟩
      | ⟨3, _⟩ => ⟨0, by omega⟩
    let bStar : Fin 4 → Fin V := fun i =>
      match i with
      | ⟨0, _⟩ => ⟨1, by omega⟩
      | ⟨1, _⟩ => ⟨0, by omega⟩
      | ⟨2, _⟩ => ⟨0, by omega⟩
      | ⟨3, _⟩ => ⟨4, by omega⟩
    have hab_ne : aStar ≠ bStar := by
      intro h
      have h0 := congrArg Fin.val (congrFun h 0)
      simp [aStar, bStar] at h0
    let K : (Fin 4 → Fin V) → ℕ × ℕ := fun a => genSyrTupleKey 5 2 0 4 (fun i => (a i).val)
    have hKa : K aStar = (187, 5) := by
      dsimp only [K, genSyrTupleKey, aStar]
      ext
      · dsimp only
        rw [Fin.sum_univ_four]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
        have hs0 : (∑ j : Fin 4, if j.val < 0 then 0 + (aStar j).val else 0) = 0 := by
          rw [Fin.sum_univ_four]; simp
        have hs1 : (∑ j : Fin 4, if j.val < 1 then 0 + (aStar j).val else 0) = 0 := by
          rw [Fin.sum_univ_four]; simp [aStar]
        have hs2 : (∑ j : Fin 4, if j.val < 2 then 0 + (aStar j).val else 0) = 0 := by
          rw [Fin.sum_univ_four]; simp [aStar]
        have hs3 : (∑ j : Fin 4, if j.val < 3 then 0 + (aStar j).val else 0) = 5 := by
          rw [Fin.sum_univ_four]; simp [aStar]
        rw [hs0, hs1, hs2, hs3]; norm_num
      · dsimp only; rw [Fin.sum_univ_four]; simp
    have hKb : K bStar = (187, 5) := by
      dsimp only [K, genSyrTupleKey, bStar]
      ext
      · dsimp only
        rw [Fin.sum_univ_four]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
        have hs0 : (∑ j : Fin 4, if j.val < 0 then 0 + (bStar j).val else 0) = 0 := by
          rw [Fin.sum_univ_four]; simp
        have hs1 : (∑ j : Fin 4, if j.val < 1 then 0 + (bStar j).val else 0) = 1 := by
          rw [Fin.sum_univ_four]; simp [bStar]
        have hs2 : (∑ j : Fin 4, if j.val < 2 then 0 + (bStar j).val else 0) = 1 := by
          rw [Fin.sum_univ_four]; simp [bStar]
        have hs3 : (∑ j : Fin 4, if j.val < 3 then 0 + (bStar j).val else 0) = 1 := by
          rw [Fin.sum_univ_four]; simp [bStar]
        rw [hs0, hs1, hs2, hs3]; norm_num
      · dsimp only; rw [Fin.sum_univ_four]; simp
    let Wf : (Fin 4 → Fin V) → ℝ := fun a => (1 / 3 : ℝ) ^ 4 * (1 - (1 / 3 : ℝ)) ^ (∑ i : Fin 4, (a i).val)
    have hWf_nn : ∀ a, 0 ≤ Wf a := fun a => by dsimp only [Wf]; positivity
    have hWa : Wf aStar = w0 := by
      dsimp only [Wf, w0, aStar]
      rw [Fin.sum_univ_four]; norm_num
    have hWb : Wf bStar = w0 := by
      dsimp only [Wf, w0, bStar]
      rw [Fin.sum_univ_four]; norm_num
    -- For every fiber F_w, (∑_{a ∈ F_w} Wf a)^2 ≥ ∑_{a ∈ F_w} (Wf a)^2, and at w = (187, 5)
    -- the cross-term 2 * Wf aStar * Wf bStar = 2 * w0^2 adds strictly on top!
    let fib : (ℕ × ℕ) → Finset (Fin 4 → Fin V) := fun w => Finset.univ.filter (fun a => K a = w)
    have hfib_lb : ∀ w : ℕ × ℕ,
        (∑ a ∈ fib w, Wf a) ^ 2 ≥
          (∑ a ∈ fib w, (Wf a) ^ 2) + if w = (187, 5) then 2 * w0 ^ 2 else 0 := by
      intro w
      have hsq_expand : (∑ a ∈ fib w, Wf a) ^ 2 =
          ∑ a ∈ fib w, (Wf a) ^ 2 +
            ∑ a ∈ fib w, ∑ b ∈ (fib w).erase a, Wf a * Wf b := by
        rw [sq, Finset.sum_mul]
        have hsplit : ∀ a ∈ fib w,
            Wf a * ∑ b ∈ fib w, Wf b = (Wf a) ^ 2 + ∑ b ∈ (fib w).erase a, Wf a * Wf b := by
          intro a ha
          rw [← Finset.add_sum_erase (fib w) Wf ha, mul_add, Finset.mul_sum, sq]
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      rw [hsq_expand]
      by_cases hw : w = (187, 5)
      · subst hw
        simp only [↓reduceIte]
        have ha_mem : aStar ∈ fib (187, 5) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKa⟩
        have hb_mem : bStar ∈ fib (187, 5) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKb⟩
        have hb_er : bStar ∈ (fib (187, 5)).erase aStar :=
          Finset.mem_erase.mpr ⟨hab_ne.symm, hb_mem⟩
        have ha_er : aStar ∈ (fib (187, 5)).erase bStar :=
          Finset.mem_erase.mpr ⟨hab_ne, ha_mem⟩
        have h1 : Wf aStar * Wf bStar ≤ ∑ b ∈ (fib (187, 5)).erase aStar, Wf aStar * Wf b :=
          Finset.single_le_sum (fun b _ => mul_nonneg (hWf_nn aStar) (hWf_nn b)) hb_er
        have h2 : Wf bStar * Wf aStar ≤ ∑ b ∈ (fib (187, 5)).erase bStar, Wf bStar * Wf b :=
          Finset.single_le_sum (fun b _ => mul_nonneg (hWf_nn bStar) (hWf_nn b)) ha_er
        have hpair : (∑ b ∈ (fib (187, 5)).erase aStar, Wf aStar * Wf b) +
            (∑ b ∈ (fib (187, 5)).erase bStar, Wf bStar * Wf b) ≤
            ∑ a ∈ fib (187, 5), ∑ b ∈ (fib (187, 5)).erase a, Wf a * Wf b := by
          have hsub : ({aStar, bStar} : Finset (Fin 4 → Fin V)) ⊆ fib (187, 5) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hle := Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun a => ∑ b ∈ (fib (187, 5)).erase a, Wf a * Wf b) hsub
            (fun a _ _ => Finset.sum_nonneg (fun b _ => mul_nonneg (hWf_nn a) (hWf_nn b)))
          rw [Finset.sum_pair hab_ne] at hle
          exact hle
        rw [hWa, hWb] at h1 h2 hpair
        nlinarith
      · simp only [hw, ↓reduceIte, add_zero]
        have hnn : 0 ≤ ∑ a ∈ fib w, ∑ b ∈ (fib w).erase a, Wf a * Wf b :=
          Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => mul_nonneg (hWf_nn a) (hWf_nn b)))
        linarith
    have hsum_all :
        ∑ w ∈ (Finset.univ : Finset (Fin 4 → Fin V)).image K, (∑ a ∈ fib w, Wf a) ^ 2 ≥
          (∑ a : Fin 4 → Fin V, (Wf a) ^ 2) + 2 * w0 ^ 2 := by
      have h1 :
          ∑ w ∈ (Finset.univ : Finset (Fin 4 → Fin V)).image K, (∑ a ∈ fib w, Wf a) ^ 2 ≥
          ∑ w ∈ (Finset.univ : Finset (Fin 4 → Fin V)).image K,
            ((∑ a ∈ fib w, (Wf a) ^ 2) + if w = (187, 5) then 2 * w0 ^ 2 else 0) :=
        Finset.sum_le_sum (fun w _ => hfib_lb w)
      rw [Finset.sum_add_distrib] at h1
      have hfib_sum :
          ∑ w ∈ (Finset.univ : Finset (Fin 4 → Fin V)).image K, ∑ a ∈ fib w, (Wf a) ^ 2 =
          ∑ a : Fin 4 → Fin V, (Wf a) ^ 2 :=
        Finset.sum_fiberwise_of_maps_to (fun a _ => Finset.mem_image_of_mem K (Finset.mem_univ a)) _
      have hmem187 : (187, 5) ∈ (Finset.univ : Finset (Fin 4 → Fin V)).image K :=
        Finset.mem_image.mpr ⟨aStar, Finset.mem_univ _, hKa⟩
      rw [hfib_sum, Finset.sum_ite_eq'] at h1
      simp only [hmem187, ↓reduceIte] at h1
      exact h1
    have hdiag_eval :
        ((5 : ℝ) ^ 4) ^ ((2 : ℝ) - 1) * ∑ a : Fin 4 → Fin V, (Wf a) ^ 2 =
          ((1 : ℝ) - (4 / 9 : ℝ) ^ V) ^ 4 := by
      have hsq_rpow : ∀ a : Fin 4 → Fin V, (Wf a) ^ 2 = (Wf a) ^ (2 : ℝ) := by
        intro a; exact (Real.rpow_two (Wf a)).symm
      simp_rw [hsq_rpow]
      dsimp only [Wf]
      rw [sum_fin_tuple_geom_rpow 4 V (by omega) (by norm_num) (by norm_num) (by norm_num)]
      have hpow5 : ((5 : ℝ) ^ 4) ^ ((2 : ℝ) - 1) = (5 : ℝ) ^ 4 := by norm_num
      have hbase : (1 - (1 / 3 : ℝ)) ^ (2 : ℝ) = (4 / 9 : ℝ) := by norm_num
      have h13 : (1 / 3 : ℝ) ^ (2 : ℝ) = 1 / 9 := by norm_num
      rw [hpow5, hbase, h13]
      ring
    unfold genBoxLqTrunc
    have hsq_eq : ∀ w ∈ (Finset.univ : Finset (Fin 4 → Fin V)).image K,
        (∑ a ∈ fib w, Wf a) ^ (2 : ℝ) = (∑ a ∈ fib w, Wf a) ^ 2 := fun w _ => Real.rpow_two _
    have hgoal_rw :
        ((5 : ℝ) ^ 4) ^ ((2 : ℝ) - 1) *
          ∑ w ∈ (Finset.univ : Finset (Fin 4 → Fin V)).image K, (∑ a ∈ fib w, Wf a) ^ (2 : ℝ) =
        ((5 : ℝ) ^ 4) ^ ((2 : ℝ) - 1) *
          ∑ w ∈ (Finset.univ : Finset (Fin 4 → Fin V)).image K, (∑ a ∈ fib w, Wf a) ^ 2 := by
      congr 1; exact Finset.sum_congr rfl hsq_eq
    change 1 < ((5 : ℝ) ^ 4) ^ ((2 : ℝ) - 1) *
      ∑ w ∈ (Finset.univ : Finset (Fin 4 → Fin V)).image K, (∑ a ∈ fib w, Wf a) ^ (2 : ℝ)
    rw [hgoal_rw]
    have hpow5 : ((5 : ℝ) ^ 4) ^ ((2 : ℝ) - 1) = (5 : ℝ) ^ 4 := by norm_num
    have hmul := mul_le_mul_of_nonneg_left hsum_all (by positivity : (0 : ℝ) ≤ ((5 : ℝ) ^ 4) ^ ((2 : ℝ) - 1))
    rw [mul_add, hdiag_eval, hpow5] at hmul
    rw [hpow5]
    linarith

/-!
## Section 3: Formal Barrier #22 (Rearrangement-Invariant / Porter-Thomas Spectral Blindness)
& Quantitative `S^1` Poisson–TV and Peak-Cone Equivalence (`[KN1]` + `[KM1]`)
-/

/-- Inverse participation ratio `IPR(p) = n ∑_k p_k^2` of a discrete probability vector `p : Fin n → ℝ`. -/
def discreteIPR {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  (n : ℝ) * ∑ k : Fin n, (p k) ^ 2

/-- Shannon entropy deficit `H_def(p) = log n + ∑_k p_k log p_k` of a discrete probability vector. -/
noncomputable def shannonDeficit {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  Real.log (n : ℝ) + ∑ k : Fin n, p k * Real.log (p k)

/-- Total variation distance `TV(p, Unif_n) = (1/2) ∑_k |p_k - 1/n|`. -/
noncomputable def tvUnif {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : Fin n, |p k - (n : ℝ)⁻¹|

/-- Spectral Poisson expectation `∑_{k : Fin n} P_r(2π k / n) p_k`. -/
noncomputable def spectralPoissonAvg {n : ℕ} (r : ℝ) (p : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, poissonKernel r (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) * p k

/-- Peak-cone subset `S_+ = {k ∈ Fin (4 m) | k < m ∨ 3 m ≤ k}` on `4 m` uniform frequencies. -/
def peakHalfSet (m : ℕ) : Finset (Fin (4 * m)) :=
  Finset.univ.filter (fun k : Fin (4 * m) => k.val < m ∨ 3 * m ≤ k.val)

/-- Two-level spectral distribution concentrating `(1 + δ) / (4 m)` on `S_+` and `(1 - δ) / (4 m)` on `S_-`. -/
noncomputable def twoLevelPeakDist (m : ℕ) (δ : ℝ) (k : Fin (4 * m)) : ℝ :=
  if k.val < m ∨ 3 * m ≤ k.val then (1 + δ) / (4 * (m : ℝ)) else (1 - δ) / (4 * (m : ℝ))

/-- Half-circle antipodal involution `k ↦ (k + 2 m) mod (4 m)` on `Fin (4 m)`. -/
def halfTurnPerm (m : ℕ) : Equiv.Perm (Fin (4 * m)) :=
  { toFun := fun k => ⟨(k.val + 2 * m) % (4 * m), Nat.mod_lt _ (by have := k.isLt; omega)⟩
    invFun := fun k => ⟨(k.val + 2 * m) % (4 * m), Nat.mod_lt _ (by have := k.isLt; omega)⟩
    left_inv := fun k => Fin.ext (by
      dsimp only
      have hk := k.isLt
      by_cases h : k.val < 2 * m
      · rw [Nat.mod_eq_of_lt (by omega : k.val + 2 * m < 4 * m)]
        have h1 : k.val + 2 * m + 2 * m = k.val + 4 * m := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      · have h1 : k.val + 2 * m = (k.val - 2 * m) + 4 * m := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k.val - 2 * m < 4 * m)]
        have h2 : k.val - 2 * m + 2 * m = k.val := by omega
        rw [h2, Nat.mod_eq_of_lt hk])
    right_inv := fun k => Fin.ext (by
      dsimp only
      have hk := k.isLt
      by_cases h : k.val < 2 * m
      · rw [Nat.mod_eq_of_lt (by omega : k.val + 2 * m < 4 * m)]
        have h1 : k.val + 2 * m + 2 * m = k.val + 4 * m := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      · have h1 : k.val + 2 * m = (k.val - 2 * m) + 4 * m := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k.val - 2 * m < 4 * m)]
        have h2 : k.val - 2 * m + 2 * m = k.val := by omega
        rw [h2, Nat.mod_eq_of_lt hk]) }

private lemma peakHalfSet_card (m : ℕ) : (peakHalfSet m).card = 2 * m := by
  unfold peakHalfSet
  have hdisj : Disjoint
      (Finset.univ.filter (fun k : Fin (4 * m) => k.val < m))
      (Finset.univ.filter (fun k : Fin (4 * m) => 3 * m ≤ k.val)) := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  have hunion :
      Finset.univ.filter (fun k : Fin (4 * m) => k.val < m ∨ 3 * m ≤ k.val) =
      Finset.univ.filter (fun k : Fin (4 * m) => k.val < m) ∪
        Finset.univ.filter (fun k : Fin (4 * m) => 3 * m ≤ k.val) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hc1 : (Finset.univ.filter (fun k : Fin (4 * m) => k.val < m)).card = m := by
    have hbij : (Finset.univ.filter (fun k : Fin (4 * m) => k.val < m)).card =
        (Finset.univ : Finset (Fin m)).card := by
      refine Finset.card_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
    simpa using hbij
  have hc2 : (Finset.univ.filter (fun k : Fin (4 * m) => 3 * m ≤ k.val)).card = m := by
    have hbij : (Finset.univ.filter (fun k : Fin (4 * m) => 3 * m ≤ k.val)).card =
        (Finset.univ : Finset (Fin m)).card := by
      refine Finset.card_bij (fun k hk => ⟨k.val - 3 * m, by have := k.isLt; have := (Finset.mem_filter.mp hk).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb h => Fin.ext (by
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          have hv := congrArg (Fin.val : Fin m → ℕ) h
          dsimp only at hv; omega))
        (fun j _ => ⟨⟨3 * m + j.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          Fin.ext (by dsimp only; omega)⟩)
    simpa using hbij
  omega

private lemma halfTurnPerm_swaps_peakHalf (m : ℕ) (k : Fin (4 * m)) :
    ((halfTurnPerm m k).val < m ∨ 3 * m ≤ (halfTurnPerm m k).val) ↔
      ¬ (k.val < m ∨ 3 * m ≤ k.val) := by
  dsimp only [halfTurnPerm, Equiv.coe_fn_mk]
  have hk := k.isLt
  by_cases h2 : k.val < 2 * m
  · rw [Nat.mod_eq_of_lt (by omega : k.val + 2 * m < 4 * m)]; omega
  · have h1 : k.val + 2 * m = (k.val - 2 * m) + 4 * m := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k.val - 2 * m < 4 * m)]; omega

private lemma cos_halfTurnPerm (m : ℕ) (hm : 1 ≤ m) (k : Fin (4 * m)) :
    Real.cos (2 * Real.pi * ((halfTurnPerm m k).val : ℝ) / (4 * (m : ℝ))) =
      -Real.cos (2 * Real.pi * (k.val : ℝ) / (4 * (m : ℝ))) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [halfTurnPerm, Equiv.coe_fn_mk]
  have hk := k.isLt
  by_cases h2 : k.val < 2 * m
  · rw [Nat.mod_eq_of_lt (by omega : k.val + 2 * m < 4 * m)]
    have harg : 2 * Real.pi * ((k.val + 2 * m : ℕ) : ℝ) / (4 * (m : ℝ)) =
        2 * Real.pi * (k.val : ℝ) / (4 * (m : ℝ)) + Real.pi := by
      push_cast; field_simp [hm_ne]; ring
    rw [harg, Real.cos_add_pi]
  · have h1 : k.val + 2 * m = (k.val - 2 * m) + 4 * m := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k.val - 2 * m < 4 * m)]
    have harg : 2 * Real.pi * ((k.val - 2 * m : ℕ) : ℝ) / (4 * (m : ℝ)) =
        2 * Real.pi * (k.val : ℝ) / (4 * (m : ℝ)) - Real.pi := by
      have hge : 2 * m ≤ k.val := by omega
      rw [Nat.cast_sub hge]; push_cast; field_simp [hm_ne]; ring
    rw [harg, Real.cos_sub_pi]

private lemma twoLevel_stats (m : ℕ) (hm : 1 ≤ m) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (∀ k : Fin (4 * m), 0 ≤ twoLevelPeakDist m δ k) ∧
    (∑ k : Fin (4 * m), twoLevelPeakDist m δ k = 1) ∧
    (discreteIPR (twoLevelPeakDist m δ) = 1 + δ ^ 2) ∧
    (shannonDeficit (twoLevelPeakDist m δ) =
      (1 / 2 : ℝ) * ((1 + δ) * Real.log (1 + δ) + (1 - δ) * Real.log (1 - δ))) ∧
    (shannonDeficit (twoLevelPeakDist m δ) ≤ δ ^ 2) ∧
    (∀ k : Fin (4 * m), (4 * (m : ℝ)) * twoLevelPeakDist m δ k ≤ 1 + δ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have h4m_pos : (0 : ℝ) < 4 * (m : ℝ) := by positivity
  have h4m_ne : (4 * (m : ℝ)) ≠ 0 := ne_of_gt h4m_pos
  have hc_pos : (peakHalfSet m).card = 2 * m := peakHalfSet_card m
  have hc_neg : (Finset.univ.filter (fun k : Fin (4 * m) => ¬ (k.val < m ∨ 3 * m ≤ k.val))).card = 2 * m := by
    have hadd : (Finset.univ.filter (fun k : Fin (4 * m) => k.val < m ∨ 3 * m ≤ k.val)).card +
        (Finset.univ.filter (fun k : Fin (4 * m) => ¬ (k.val < m ∨ 3 * m ≤ k.val))).card = 4 * m := by
      have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (4 * m)))
        (fun k : Fin (4 * m) => k.val < m ∨ 3 * m ≤ k.val) (fun _ => (1 : ℕ))
      simpa using h
    change (peakHalfSet m).card + _ = 4 * m at hadd
    omega
  have hsplit_sum : ∀ f : ℝ → ℝ,
      ∑ k : Fin (4 * m), f (twoLevelPeakDist m δ k) =
        (2 * (m : ℝ)) * f ((1 + δ) / (4 * (m : ℝ))) +
          (2 * (m : ℝ)) * f ((1 - δ) / (4 * (m : ℝ))) := by
    intro f
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (4 * m) => k.val < m ∨ 3 * m ≤ k.val)]
    have h1 :
        ∑ k ∈ Finset.univ.filter (fun k : Fin (4 * m) => k.val < m ∨ 3 * m ≤ k.val),
          f (twoLevelPeakDist m δ k) = (2 * (m : ℝ)) * f ((1 + δ) / (4 * (m : ℝ))) := by
      have hcongr :
          ∑ k ∈ Finset.univ.filter (fun k : Fin (4 * m) => k.val < m ∨ 3 * m ≤ k.val),
            f (twoLevelPeakDist m δ k) =
          ∑ _k ∈ Finset.univ.filter (fun k : Fin (4 * m) => k.val < m ∨ 3 * m ≤ k.val),
            f ((1 + δ) / (4 * (m : ℝ))) := by
        apply Finset.sum_congr rfl; intro k hk
        unfold twoLevelPeakDist; simp [(Finset.mem_filter.mp hk).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      change ((peakHalfSet m).card : ℝ) * _ = _
      rw [hc_pos]; push_cast; ring
    have h2 :
        ∑ k ∈ Finset.univ.filter (fun k : Fin (4 * m) => ¬ (k.val < m ∨ 3 * m ≤ k.val)),
          f (twoLevelPeakDist m δ k) = (2 * (m : ℝ)) * f ((1 - δ) / (4 * (m : ℝ))) := by
      have hcongr :
          ∑ k ∈ Finset.univ.filter (fun k : Fin (4 * m) => ¬ (k.val < m ∨ 3 * m ≤ k.val)),
            f (twoLevelPeakDist m δ k) =
          ∑ _k ∈ Finset.univ.filter (fun k : Fin (4 * m) => ¬ (k.val < m ∨ 3 * m ≤ k.val)),
            f ((1 - δ) / (4 * (m : ℝ))) := by
        apply Finset.sum_congr rfl; intro k hk
        unfold twoLevelPeakDist; simp [(Finset.mem_filter.mp hk).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, hc_neg]; push_cast; ring
    rw [h1, h2]
  have hshannon : shannonDeficit (twoLevelPeakDist m δ) =
      (1 / 2 : ℝ) * ((1 + δ) * Real.log (1 + δ) + (1 - δ) * Real.log (1 - δ)) := by
    unfold shannonDeficit
    have hs := hsplit_sum (fun x => x * Real.log x)
    rw [hs]
    have h1p : 0 < 1 + δ := by linarith
    have h1m : 0 < 1 - δ := by linarith
    rw [Real.log_div (ne_of_gt h1p) h4m_ne, Real.log_div (ne_of_gt h1m) h4m_ne]
    push_cast
    field_simp [hm_ne]
    ring
  refine ⟨?_, ?_, ?_, hshannon, ?_, ?_⟩
  · intro k
    unfold twoLevelPeakDist
    split_ifs <;> positivity
  · have hsum_id := hsplit_sum id
    dsimp only [id] at hsum_id
    rw [hsum_id]; field_simp [hm_ne]; ring
  · unfold discreteIPR
    rw [hsplit_sum (fun x => x ^ 2)]
    push_cast
    field_simp [hm_ne]
    ring
  · rw [hshannon]
    have h1 : Real.log (1 + δ) ≤ δ := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + δ); linarith
    have h2 : Real.log (1 - δ) ≤ -δ := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 - δ); linarith
    nlinarith
  · intro k
    unfold twoLevelPeakDist
    split_ifs
    · field_simp [hm_ne]; linarith
    · field_simp [hm_ne]; linarith

private lemma binary_entropy_strict_mono {δ₁ δ₂ : ℝ} (h1 : 0 < δ₁) (h12 : δ₁ < δ₂) (h2 : δ₂ < 1) :
    (1 / 2 : ℝ) * ((1 + δ₁) * Real.log (1 + δ₁) + (1 - δ₁) * Real.log (1 - δ₁)) <
      (1 / 2 : ℝ) * ((1 + δ₂) * Real.log (1 + δ₂) + (1 - δ₂) * Real.log (1 - δ₂)) := by
  have hp1 : 0 < 1 + δ₁ := by linarith
  have hm1 : 0 < 1 - δ₁ := by linarith
  have hp2 : 0 < 1 + δ₂ := by linarith
  have hm2 : 0 < 1 - δ₂ := by linarith
  -- Use log(u) ≥ 1 - 1/u (i.e. -log(1/u) ≥ -(1/u - 1)) on (1+δ2)/(1+δ1) and (1-δ2)/(1-δ1)!
  have hlb_p : (1 + δ₂) * Real.log ((1 + δ₂) / (1 + δ₁)) ≥ δ₂ - δ₁ := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos hp1 hp2)
    have hneg : Real.log ((1 + δ₁) / (1 + δ₂)) = -Real.log ((1 + δ₂) / (1 + δ₁)) := by
      rw [Real.log_div (ne_of_gt hp1) (ne_of_gt hp2), Real.log_div (ne_of_gt hp2) (ne_of_gt hp1)]; ring
    rw [hneg] at hlog
    have hge : 1 - (1 + δ₁) / (1 + δ₂) ≤ Real.log ((1 + δ₂) / (1 + δ₁)) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hge (le_of_lt hp2)
    have hsimp : (1 + δ₂) * (1 - (1 + δ₁) / (1 + δ₂)) = δ₂ - δ₁ := by
      field_simp [ne_of_gt hp2]; ring
    linarith
  have hlb_m : (1 - δ₂) * Real.log ((1 - δ₂) / (1 - δ₁)) ≥ -(δ₂ - δ₁) := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos hm1 hm2)
    have hneg : Real.log ((1 - δ₁) / (1 - δ₂)) = -Real.log ((1 - δ₂) / (1 - δ₁)) := by
      rw [Real.log_div (ne_of_gt hm1) (ne_of_gt hm2), Real.log_div (ne_of_gt hm2) (ne_of_gt hm1)]; ring
    rw [hneg] at hlog
    have hge : 1 - (1 - δ₁) / (1 - δ₂) ≤ Real.log ((1 - δ₂) / (1 - δ₁)) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hge (le_of_lt hm2)
    have hsimp : (1 - δ₂) * (1 - (1 - δ₁) / (1 - δ₂)) = -(δ₂ - δ₁) := by
      field_simp [ne_of_gt hm2]; ring
    linarith
  have hratio_gt : 1 < (1 + δ₁) / (1 - δ₁) := by
    rw [one_lt_div hm1]; linarith
  have hlog_pos : 0 < Real.log ((1 + δ₁) / (1 - δ₁)) := Real.log_pos hratio_gt
  have hdiff :
      ((1 + δ₂) * Real.log (1 + δ₂) + (1 - δ₂) * Real.log (1 - δ₂)) -
        ((1 + δ₁) * Real.log (1 + δ₁) + (1 - δ₁) * Real.log (1 - δ₁)) =
      (1 + δ₂) * Real.log ((1 + δ₂) / (1 + δ₁)) +
        (1 - δ₂) * Real.log ((1 - δ₂) / (1 - δ₁)) +
        (δ₂ - δ₁) * Real.log ((1 + δ₁) / (1 - δ₁)) := by
    rw [Real.log_div (ne_of_gt hp2) (ne_of_gt hp1),
      Real.log_div (ne_of_gt hm2) (ne_of_gt hm1),
      Real.log_div (ne_of_gt hp1) (ne_of_gt hm1)]
    ring
  have hpos_term : 0 < (δ₂ - δ₁) * Real.log ((1 + δ₁) / (1 - δ₁)) :=
    mul_pos (by linarith) hlog_pos
  linarith

private lemma twoLevel_poisson_gap (m : ℕ) (hm : 2 ≤ m) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) :
    let p_plus := twoLevelPeakDist m δ
    let p_minus := fun k => twoLevelPeakDist m δ (halfTurnPerm m k)
    spectralPoissonAvg r p_plus - (1 + r ^ (4 * m)) / (1 - r ^ (4 * m)) ≥
      δ * (r * (1 - r ^ 2) / (4 * (1 + r ^ 2) ^ 2)) ∧
    (1 + r ^ (4 * m)) / (1 - r ^ (4 * m)) - spectralPoissonAvg r p_minus ≥
      δ * (r * (1 - r ^ 2) / (4 * (1 + r ^ 2) ^ 2)) := by
  intro p_plus p_minus
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hr_abs : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
  have h4m_ne : 4 * m ≠ 0 := by omega
  let _ : NeZero (4 * m) := ⟨h4m_ne⟩
  have havg : ((4 * (m : ℝ))⁻¹) *
      ∑ k : Fin (4 * m), poissonKernel r (2 * Real.pi * (k.val : ℝ) / (4 * (m : ℝ))) =
      (1 + r ^ (4 * m)) / (1 - r ^ (4 * m)) := by
    have hu := @poisson_uniform_avg_eq (4 * m) ⟨h4m_ne⟩ r hr_abs
    have hbij : ∑ k : ZMod (4 * m), poissonKernel r (2 * Real.pi * (k.val : ℝ) / ((4 * m : ℕ) : ℝ)) =
        ∑ k : Fin (4 * m), poissonKernel r (2 * Real.pi * (k.val : ℝ) / (4 * (m : ℝ))) := by
      refine Fintype.sum_equiv (zmodToFin (4 * m)).symm _ _ ?_
      intro k
      change poissonKernel r (2 * Real.pi * (k.val : ℝ) / ((4 * m : ℕ) : ℝ)) =
        poissonKernel r (2 * Real.pi * (k.val : ℝ) / (4 * (m : ℝ)))
      push_cast; rfl
    rw [hbij] at hu
    push_cast at hu
    exact hu
  -- Define Δ = (1 / (4 m)) * ∑_{k ∈ S_+} (P_r(θ_k) - P_r(θ_k + π))
  set Δ : ℝ := (4 * (m : ℝ))⁻¹ *
    ∑ k ∈ peakHalfSet m,
      (poissonKernel r (2 * Real.pi * (k.val : ℝ) / (4 * (m : ℝ))) -
       poissonKernel r (2 * Real.pi * ((halfTurnPerm m k).val : ℝ) / (4 * (m : ℝ))))
  have hS_minus_sum :
      ∑ k ∈ Finset.univ.filter (fun k : Fin (4 * m) => ¬ (k.val < m ∨ 3 * m ≤ k.val)),
        poissonKernel r (2 * Real.pi * (k.val : ℝ) / (4 * (m : ℝ))) =
      ∑ k ∈ peakHalfSet m,
        poissonKernel r (2 * Real.pi * ((halfTurnPerm m k).val : ℝ) / (4 * (m : ℝ))) := by
    refine Finset.sum_bij (fun k _ => halfTurnPerm m k) ?_ ?_ ?_ ?_
    · intro k hk
      unfold peakHalfSet
      rw [Finset.mem_filter] at hk ⊢
      exact ⟨Finset.mem_univ _, (halfTurnPerm_swaps_peakHalf m k).mpr hk.2⟩
    · intro a _ b _ h; exact (halfTurnPerm m).injective h
    · intro k hk
      unfold peakHalfSet at hk
      have hk' := (Finset.mem_filter.mp hk).2
      refine ⟨halfTurnPerm m k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · exact (halfTurnPerm_swaps_peakHalf m k).not.mpr (not_not.mpr hk')
      · change (halfTurnPerm m).invFun ((halfTurnPerm m).toFun k) = k
        exact (halfTurnPerm m).left_inv k
    · intro k _
      have hinv : halfTurnPerm m (halfTurnPerm m k) = k := by
        change (halfTurnPerm m).invFun ((halfTurnPerm m).toFun k) = k
        exact (halfTurnPerm m).left_inv k
      rw [hinv]
  have hP_plus_eq : spectralPoissonAvg r p_plus = (1 + r ^ (4 * m)) / (1 - r ^ (4 * m)) + δ * Δ := by
    unfold spectralPoissonAvg p_plus
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (4 * m) => k.val < m ∨ 3 * m ≤ k.val)]
    have h1 :
        ∑ k ∈ Finset.univ.filter (fun k : Fin (4 * m) => k.val < m ∨ 3 * m ≤ k.val),
          poissonKernel r (2 * Real.pi * (k.val : ℝ) / (4 * (m : ℝ))) * twoLevelPeakDist m δ k =
        ((1 + δ) / (4 * (m : ℝ))) *
          ∑ k ∈ peakHalfSet m, poissonKernel r (2 * Real.pi * (k.val : ℝ) / (4 * (m : ℝ))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k hk
      unfold twoLevelPeakDist; simp only [(Finset.mem_filter.mp hk).2, ↓reduceIte]; ring
    have h2 :
        ∑ k ∈ Finset.univ.filter (fun k : Fin (4 * m) => ¬ (k.val < m ∨ 3 * m ≤ k.val)),
          poissonKernel r (2 * Real.pi * (k.val : ℝ) / (4 * (m : ℝ))) * twoLevelPeakDist m δ k =
        ((1 - δ) / (4 * (m : ℝ))) *
          ∑ k ∈ peakHalfSet m, poissonKernel r (2 * Real.pi * ((halfTurnPerm m k).val : ℝ) / (4 * (m : ℝ))) := by
      rw [← hS_minus_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k hk
      unfold twoLevelPeakDist; simp only [(Finset.mem_filter.mp hk).2, ↓reduceIte]; ring
    have htot :
        ∑ k : Fin (4 * m), poissonKernel r (2 * Real.pi * (k.val : ℝ) / (4 * (m : ℝ))) =
        (∑ k ∈ peakHalfSet m, poissonKernel r (2 * Real.pi * (k.val : ℝ) / (4 * (m : ℝ)))) +
          ∑ k ∈ peakHalfSet m, poissonKernel r (2 * Real.pi * ((halfTurnPerm m k).val : ℝ) / (4 * (m : ℝ))) := by
      rw [← hS_minus_sum]
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun k : Fin (4 * m) => k.val < m ∨ 3 * m ≤ k.val) _).symm
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    rw [h1, h2, ← havg, htot]
    dsimp only [Δ]
    rw [Finset.sum_sub_distrib]
    ring
  have hP_minus_eq : spectralPoissonAvg r p_minus = (1 + r ^ (4 * m)) / (1 - r ^ (4 * m)) - δ * Δ := by
    unfold spectralPoissonAvg p_minus
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (4 * m) => k.val < m ∨ 3 * m ≤ k.val)]
    have h1 :
        ∑ k ∈ Finset.univ.filter (fun k : Fin (4 * m) => k.val < m ∨ 3 * m ≤ k.val),
          poissonKernel r (2 * Real.pi * (k.val : ℝ) / (4 * (m : ℝ))) * twoLevelPeakDist m δ (halfTurnPerm m k) =
        ((1 - δ) / (4 * (m : ℝ))) *
          ∑ k ∈ peakHalfSet m, poissonKernel r (2 * Real.pi * (k.val : ℝ) / (4 * (m : ℝ))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k hk
      have hsw := (halfTurnPerm_swaps_peakHalf m k).not.mpr (not_not.mpr (Finset.mem_filter.mp hk).2)
      unfold twoLevelPeakDist; simp only [hsw, ↓reduceIte]; ring
    have h2 :
        ∑ k ∈ Finset.univ.filter (fun k : Fin (4 * m) => ¬ (k.val < m ∨ 3 * m ≤ k.val)),
          poissonKernel r (2 * Real.pi * (k.val : ℝ) / (4 * (m : ℝ))) * twoLevelPeakDist m δ (halfTurnPerm m k) =
        ((1 + δ) / (4 * (m : ℝ))) *
          ∑ k ∈ peakHalfSet m, poissonKernel r (2 * Real.pi * ((halfTurnPerm m k).val : ℝ) / (4 * (m : ℝ))) := by
      rw [← hS_minus_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k hk
      have hsw := (halfTurnPerm_swaps_peakHalf m k).mpr (Finset.mem_filter.mp hk).2
      unfold twoLevelPeakDist; simp only [hsw, ↓reduceIte]; ring
    have htot :
        ∑ k : Fin (4 * m), poissonKernel r (2 * Real.pi * (k.val : ℝ) / (4 * (m : ℝ))) =
        (∑ k ∈ peakHalfSet m, poissonKernel r (2 * Real.pi * (k.val : ℝ) / (4 * (m : ℝ)))) +
          ∑ k ∈ peakHalfSet m, poissonKernel r (2 * Real.pi * ((halfTurnPerm m k).val : ℝ) / (4 * (m : ℝ))) := by
      rw [← hS_minus_sum]
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun k : Fin (4 * m) => k.val < m ∨ 3 * m ≤ k.val) _).symm
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    rw [h1, h2, ← havg, htot]
    dsimp only [Δ]
    rw [Finset.sum_sub_distrib]
    ring
  -- Lower bound Δ ≥ r (1 - r^2) / (4 (1 + r^2)^2)
  have hΔ_lb : Δ ≥ r * (1 - r ^ 2) / (4 * (1 + r ^ 2) ^ 2) := by
    have hterm_eq : ∀ k : Fin (4 * m),
        poissonKernel r (2 * Real.pi * (k.val : ℝ) / (4 * (m : ℝ))) -
          poissonKernel r (2 * Real.pi * ((halfTurnPerm m k).val : ℝ) / (4 * (m : ℝ))) =
        4 * r * (1 - r ^ 2) * Real.cos (2 * Real.pi * (k.val : ℝ) / (4 * (m : ℝ))) /
          ((1 + r ^ 2) ^ 2 - 4 * r ^ 2 * (Real.cos (2 * Real.pi * (k.val : ℝ) / (4 * (m : ℝ)))) ^ 2) := by
      intro k
      unfold poissonKernel
      rw [cos_halfTurnPerm m hm1 k]
      set c := Real.cos (2 * Real.pi * (k.val : ℝ) / (4 * (m : ℝ)))
      have hd1 : 1 - 2 * r * c + r ^ 2 ≠ 0 := ne_of_gt (poisson_denom_pos hr_abs _)
      have hd2 : 1 - 2 * r * (-c) + r ^ 2 ≠ 0 := by
        have := poisson_denom_pos hr_abs (2 * Real.pi * ((halfTurnPerm m k).val : ℝ) / (4 * (m : ℝ)))
        rw [cos_halfTurnPerm m hm1 k] at this
        exact ne_of_gt this
      have hd3 : (1 + r ^ 2) ^ 2 - 4 * r ^ 2 * c ^ 2 ≠ 0 := by
        have hmul : (1 - 2 * r * c + r ^ 2) * (1 - 2 * r * (-c) + r ^ 2) =
            (1 + r ^ 2) ^ 2 - 4 * r ^ 2 * c ^ 2 := by ring
        rw [← hmul]; exact mul_ne_zero hd1 hd2
      rw [div_sub_div _ _ hd1 hd2, div_eq_div_iff (mul_ne_zero hd1 hd2) hd3]
      ring
    have hcos_nn : ∀ k ∈ peakHalfSet m, 0 ≤ Real.cos (2 * Real.pi * (k.val : ℝ) / (4 * (m : ℝ))) := by
      intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      have hpi : 0 < Real.pi := Real.pi_pos
      rcases hk' with hlt | hge
      · apply Real.cos_nonneg_of_mem_Icc
        constructor
        · have : 0 ≤ 2 * Real.pi * (k.val : ℝ) / (4 * (m : ℝ)) := by positivity
          linarith
        · rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (m : ℝ))]
          have hkm : (k.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_of_lt hlt
          nlinarith
      · have hshift : 2 * Real.pi * (k.val : ℝ) / (4 * (m : ℝ)) =
            2 * Real.pi - (2 * Real.pi * ((4 * m - k.val : ℕ) : ℝ) / (4 * (m : ℝ))) := by
          rw [Nat.cast_sub (le_of_lt k.isLt)]; push_cast; field_simp [hm_ne]; ring
        rw [hshift, Real.cos_two_pi_sub]
        apply Real.cos_nonneg_of_mem_Icc
        constructor
        · have : 0 ≤ 2 * Real.pi * ((4 * m - k.val : ℕ) : ℝ) / (4 * (m : ℝ)) := by positivity
          linarith
        · rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (m : ℝ))]
          have hkm : ((4 * m - k.val : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 4 * m - k.val ≤ m)
          nlinarith
    have hterm_nn : ∀ k ∈ peakHalfSet m,
        0 ≤ poissonKernel r (2 * Real.pi * (k.val : ℝ) / (4 * (m : ℝ))) -
            poissonKernel r (2 * Real.pi * ((halfTurnPerm m k).val : ℝ) / (4 * (m : ℝ))) := by
      intro k hk
      rw [hterm_eq k]
      have hc := hcos_nn k hk
      have hden_pos : 0 < (1 + r ^ 2) ^ 2 - 4 * r ^ 2 * (Real.cos (2 * Real.pi * (k.val : ℝ) / (4 * (m : ℝ)))) ^ 2 := by
        have hcs : (Real.cos (2 * Real.pi * (k.val : ℝ) / (4 * (m : ℝ)))) ^ 2 ≤ 1 := Real.cos_sq_le_one _
        have h1 : (1 - r ^ 2) ^ 2 > 0 := sq_pos_of_pos (by nlinarith)
        nlinarith [sq_nonneg r]
      have hnum_nn : 0 ≤ 4 * r * (1 - r ^ 2) * Real.cos (2 * Real.pi * (k.val : ℝ) / (4 * (m : ℝ))) := by
        have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
        positivity
      exact div_nonneg hnum_nn (le_of_lt hden_pos)
    let subCone : Finset (Fin (4 * m)) := Finset.univ.filter (fun k : Fin (4 * m) => 2 * k.val ≤ m)
    have hsub : subCone ⊆ peakHalfSet m := by
      intro k hk
      unfold peakHalfSet
      rw [Finset.mem_filter] at hk ⊢
      exact ⟨Finset.mem_univ _, Or.inl (by omega)⟩
    have hcard_sub : m / 2 + 1 ≤ subCone.card := by
      have hcard_eq : subCone.card = m / 2 + 1 := by
        have hbij : subCone.card = (Finset.univ : Finset (Fin (m / 2 + 1))).card := by
          refine Finset.card_bij (fun k hk => ⟨k.val, by have := (Finset.mem_filter.mp hk).2; omega⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin (m / 2 + 1) → ℕ) h))
            (fun j _ => ⟨⟨j.val, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := j.isLt; omega⟩, Fin.ext rfl⟩)
        simpa using hbij
      omega
    have hcard_R : (m : ℝ) / 2 ≤ (subCone.card : ℝ) := by
      have hnat : m ≤ 2 * subCone.card := by omega
      have hR : (m : ℝ) ≤ 2 * (subCone.card : ℝ) := by exact_mod_cast hnat
      linarith
    have hterm_sub : ∀ k ∈ subCone,
        2 * r * (1 - r ^ 2) / (1 + r ^ 2) ^ 2 ≤
          poissonKernel r (2 * Real.pi * (k.val : ℝ) / (4 * (m : ℝ))) -
            poissonKernel r (2 * Real.pi * ((halfTurnPerm m k).val : ℝ) / (4 * (m : ℝ))) := by
      intro k hk
      rw [hterm_eq k]
      have hk2 : 2 * k.val ≤ m := (Finset.mem_filter.mp hk).2
      have hθ_nn : 0 ≤ 2 * Real.pi * (k.val : ℝ) / (4 * (m : ℝ)) := by positivity
      have hθ_le : 2 * Real.pi * (k.val : ℝ) / (4 * (m : ℝ)) ≤ Real.pi / 3 := by
        have hkm : 2 * (k.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk2
        have hpi : 0 < Real.pi := Real.pi_pos
        rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (m : ℝ)) (by norm_num : (0 : ℝ) < 3)]
        nlinarith
      have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * (k.val : ℝ) / (4 * (m : ℝ))) := by
        rw [← Real.cos_pi_div_three]
        exact Real.cos_le_cos_of_nonneg_of_le_pi hθ_nn (by linarith [Real.pi_pos]) hθ_le
      set c := Real.cos (2 * Real.pi * (k.val : ℝ) / (4 * (m : ℝ)))
      have hden_pos : 0 < (1 + r ^ 2) ^ 2 - 4 * r ^ 2 * c ^ 2 := by
        have hcs : c ^ 2 ≤ 1 := Real.cos_sq_le_one _
        have h1 : (1 - r ^ 2) ^ 2 > 0 := sq_pos_of_pos (by nlinarith)
        nlinarith [sq_nonneg r]
      have hden_le : (1 + r ^ 2) ^ 2 - 4 * r ^ 2 * c ^ 2 ≤ (1 + r ^ 2) ^ 2 := by
        nlinarith [sq_nonneg (r * c)]
      have hnum_ge : 2 * r * (1 - r ^ 2) ≤ 4 * r * (1 - r ^ 2) * c := by
        have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
        have hpos : 0 < r * (1 - r ^ 2) := mul_pos hr0 h1mr2
        nlinarith
      calc
        2 * r * (1 - r ^ 2) / (1 + r ^ 2) ^ 2
            ≤ (4 * r * (1 - r ^ 2) * c) / (1 + r ^ 2) ^ 2 :=
              div_le_div_of_nonneg_right hnum_ge (by positivity)
        _ ≤ (4 * r * (1 - r ^ 2) * c) / ((1 + r ^ 2) ^ 2 - 4 * r ^ 2 * c ^ 2) :=
              div_le_div_of_nonneg_left
                (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hr0)) (by nlinarith)) (by linarith))
                hden_pos hden_le
    have hsum_ge :
        (subCone.card : ℝ) * (2 * r * (1 - r ^ 2) / (1 + r ^ 2) ^ 2) ≤
        ∑ k ∈ peakHalfSet m,
          (poissonKernel r (2 * Real.pi * (k.val : ℝ) / (4 * (m : ℝ))) -
           poissonKernel r (2 * Real.pi * ((halfTurnPerm m k).val : ℝ) / (4 * (m : ℝ)))) := by
      calc
        (subCone.card : ℝ) * (2 * r * (1 - r ^ 2) / (1 + r ^ 2) ^ 2)
            = ∑ _k ∈ subCone, (2 * r * (1 - r ^ 2) / (1 + r ^ 2) ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ subCone,
              (poissonKernel r (2 * Real.pi * (k.val : ℝ) / (4 * (m : ℝ))) -
               poissonKernel r (2 * Real.pi * ((halfTurnPerm m k).val : ℝ) / (4 * (m : ℝ)))) :=
              Finset.sum_le_sum hterm_sub
        _ ≤ ∑ k ∈ peakHalfSet m,
              (poissonKernel r (2 * Real.pi * (k.val : ℝ) / (4 * (m : ℝ))) -
               poissonKernel r (2 * Real.pi * ((halfTurnPerm m k).val : ℝ) / (4 * (m : ℝ)))) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => hterm_nn k hk)
    have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
    have hfac_pos : 0 < 2 * r * (1 - r ^ 2) / (1 + r ^ 2) ^ 2 := by positivity
    have hstep1 : ((m : ℝ) / 2) * (2 * r * (1 - r ^ 2) / (1 + r ^ 2) ^ 2) ≤
        (subCone.card : ℝ) * (2 * r * (1 - r ^ 2) / (1 + r ^ 2) ^ 2) :=
      mul_le_mul_of_nonneg_right hcard_R (le_of_lt hfac_pos)
    have hstep2 := le_trans hstep1 hsum_ge
    have hmul := mul_le_mul_of_nonneg_left hstep2 (by positivity : (0 : ℝ) ≤ (4 * (m : ℝ))⁻¹)
    have hlhs_simp : (4 * (m : ℝ))⁻¹ * (((m : ℝ) / 2) * (2 * r * (1 - r ^ 2) / (1 + r ^ 2) ^ 2)) =
        r * (1 - r ^ 2) / (4 * (1 + r ^ 2) ^ 2) := by
      field_simp [hm_ne]
    rw [hlhs_simp] at hmul
    exact hmul
  have hδΔ : δ * (r * (1 - r ^ 2) / (4 * (1 + r ^ 2) ^ 2)) ≤ δ * Δ :=
    mul_le_mul_of_nonneg_left hΔ_lb hδ0
  constructor
  · rw [hP_plus_eq]; linarith
  · rw [hP_minus_eq]; linarith

/-- **Theorem 3.1 (`[KN1]`): Formal Barrier #22 — Rearrangement-Invariant / Porter-Thomas
Spectral Blindness & Strict Flatter-Explodes / Spikier-Contracts Reversal Theorem**. -/
theorem barrier_twenty_two_rearrangement_invariant_blindness_and_reversal
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    -- (1) Complete Rearrangement-Invariant Blindness (arbitrarily small IPR excess δ^2 & entropy deficit ≤ δ^2!)
    (∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ M0 : ℕ, 2 ≤ M0 ∧ ∀ m : ℕ, M0 ≤ m →
        ∃ (p_plus p_minus : Fin (4 * m) → ℝ) (σ : Equiv.Perm (Fin (4 * m))),
          (∀ k, 0 ≤ p_plus k) ∧ (∑ k, p_plus k = 1) ∧
          (∀ k, 0 ≤ p_minus k) ∧ (∑ k, p_minus k = 1) ∧
          (p_minus = fun k => p_plus (σ k)) ∧
          (∀ Φ : (Fin (4 * m) → ℝ) → ℝ,
            (∀ (q : Fin (4 * m) → ℝ) (τ : Equiv.Perm (Fin (4 * m))), Φ (fun k => q (τ k)) = Φ q) →
            Φ p_plus = Φ p_minus) ∧
          discreteIPR p_plus = 1 + δ ^ 2 ∧
          shannonDeficit p_plus ≤ δ ^ 2 ∧
          1 < spectralPoissonAvg r p_plus ∧
          spectralPoissonAvg r p_minus < 1) ∧
    -- (2) Strict Reversal Witness (matching [KN1]'s SHIFT < TRUE in IPR, Shannon deficit, & L^∞!):
    --     p_flat is STRICTLY FLATTER than p_spiky in ALL THREE metrics, YET p_flat > 1 > p_spiky!
    (∀ δ₁ δ₂ : ℝ, 0 < δ₁ → δ₁ < δ₂ → δ₂ < 1 →
      ∃ M0 : ℕ, 2 ≤ M0 ∧ ∀ m : ℕ, M0 ≤ m →
        ∃ (p_flat p_spiky : Fin (4 * m) → ℝ),
          (∀ k, 0 ≤ p_flat k) ∧ (∑ k, p_flat k = 1) ∧
          (∀ k, 0 ≤ p_spiky k) ∧ (∑ k, p_spiky k = 1) ∧
          discreteIPR p_flat < discreteIPR p_spiky ∧
          shannonDeficit p_flat < shannonDeficit p_spiky ∧
          (∀ k, (4 * (m : ℝ)) * p_flat k ≤ 1 + δ₁) ∧
          (∃ k, 1 + δ₂ = (4 * (m : ℝ)) * p_spiky k) ∧
          1 < spectralPoissonAvg r p_flat ∧
          spectralPoissonAvg r p_spiky < 1) := by
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
  set c_r : ℝ := r * (1 - r ^ 2) / (4 * (1 + r ^ 2) ^ 2)
  have hcr_pos : 0 < c_r := by dsimp only [c_r]; positivity
  -- Helper: (1 + r^(4m)) / (1 - r^(4m)) → 1 as m → ∞
  have havg_tend : Filter.Tendsto (fun m : ℕ => (1 + r ^ (4 * m)) / (1 - r ^ (4 * m))) Filter.atTop (nhds 1) := by
    have hr4 : Filter.Tendsto (fun m : ℕ => (r ^ 4) ^ m) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg (le_of_lt hr0) 4)
        (pow_lt_one₀ (le_of_lt hr0) hr1 (by decide))
    have hpow_eq : (fun m : ℕ => (1 + r ^ (4 * m)) / (1 - r ^ (4 * m))) =
        (fun m : ℕ => (1 + (r ^ 4) ^ m) / (1 - (r ^ 4) ^ m)) := by
      funext m; rw [pow_mul]
    rw [hpow_eq]
    have hnum : Filter.Tendsto (fun m : ℕ => 1 + (r ^ 4) ^ m) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add hr4
    have hden : Filter.Tendsto (fun m : ℕ => 1 - (r ^ 4) ^ m) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hr4
    have hdiv := hnum.div hden (by norm_num : (1 : ℝ) - 0 ≠ 0)
    change Filter.Tendsto (fun m : ℕ => (1 + (r ^ 4) ^ m) / (1 - (r ^ 4) ^ m)) Filter.atTop (nhds ((1 + 0) / (1 - 0))) at hdiv
    simpa using hdiv
  constructor
  · intro δ hδ0 hδ1
    rcases (Metric.tendsto_atTop.mp havg_tend) (δ * c_r) (mul_pos hδ0 hcr_pos) with ⟨N1, hN1⟩
    refine ⟨max N1 2, le_max_right N1 2, fun m hm => ?_⟩
    have hm2 : 2 ≤ m := le_trans (le_max_right N1 2) hm
    have hm1 : 1 ≤ m := by omega
    have hN1m : N1 ≤ m := le_trans (le_max_left N1 2) hm
    have hdist := hN1 m hN1m
    rw [Real.dist_eq] at hdist
    have havg_lt : (1 + r ^ (4 * m)) / (1 - r ^ (4 * m)) < 1 + δ * c_r := by
      have := (abs_lt.mp hdist).2; linarith
    have havg_ge : 1 ≤ (1 + r ^ (4 * m)) / (1 - r ^ (4 * m)) := by
      have hrp : 0 < r ^ (4 * m) := pow_pos hr0 (4 * m)
      have hrp1 : r ^ (4 * m) < 1 := pow_lt_one₀ (le_of_lt hr0) hr1 (by omega)
      rw [one_le_div (by linarith)]; linarith
    have hst := twoLevel_stats m hm1 hδ0 hδ1
    have hgap := twoLevel_poisson_gap m hm2 hr0 hr1 (le_of_lt hδ0)
    refine ⟨twoLevelPeakDist m δ, fun k => twoLevelPeakDist m δ (halfTurnPerm m k), halfTurnPerm m,
      hst.1, hst.2.1, ?_, ?_, rfl, ?_, hst.2.2.1, hst.2.2.2.2.1, ?_, ?_⟩
    · intro k; exact hst.1 (halfTurnPerm m k)
    · rw [Equiv.sum_comp (halfTurnPerm m) (twoLevelPeakDist m δ)]; exact hst.2.1
    · intro Φ hΦ; exact (hΦ (twoLevelPeakDist m δ) (halfTurnPerm m)).symm
    · have h1 := hgap.1; linarith [mul_pos hδ0 hcr_pos]
    · have h2 := hgap.2; linarith
  · intro δ₁ δ₂ hδ1 h12 hδ2
    have hδ2_pos : 0 < δ₂ := lt_trans hδ1 h12
    have hδ1_lt1 : δ₁ < 1 := lt_trans h12 hδ2
    rcases (Metric.tendsto_atTop.mp havg_tend) (δ₂ * c_r) (mul_pos hδ2_pos hcr_pos) with ⟨N1, hN1⟩
    refine ⟨max N1 2, le_max_right N1 2, fun m hm => ?_⟩
    have hm2 : 2 ≤ m := le_trans (le_max_right N1 2) hm
    have hm1 : 1 ≤ m := by omega
    have hN1m : N1 ≤ m := le_trans (le_max_left N1 2) hm
    have hdist := hN1 m hN1m
    rw [Real.dist_eq] at hdist
    have havg_lt : (1 + r ^ (4 * m)) / (1 - r ^ (4 * m)) < 1 + δ₂ * c_r := by
      have := (abs_lt.mp hdist).2; linarith
    have havg_ge : 1 ≤ (1 + r ^ (4 * m)) / (1 - r ^ (4 * m)) := by
      have hrp : 0 < r ^ (4 * m) := pow_pos hr0 (4 * m)
      have hrp1 : r ^ (4 * m) < 1 := pow_lt_one₀ (le_of_lt hr0) hr1 (by omega)
      rw [one_le_div (by linarith)]; linarith
    have hst1 := twoLevel_stats m hm1 hδ1 hδ1_lt1
    have hst2 := twoLevel_stats m hm1 hδ2_pos hδ2
    have hgap1 := twoLevel_poisson_gap m hm2 hr0 hr1 (le_of_lt hδ1)
    have hgap2 := twoLevel_poisson_gap m hm2 hr0 hr1 (le_of_lt hδ2_pos)
    let p_flat := twoLevelPeakDist m δ₁
    let p_spiky := fun k => twoLevelPeakDist m δ₂ (halfTurnPerm m k)
    have hipr_spiky : discreteIPR p_spiky = discreteIPR (twoLevelPeakDist m δ₂) := by
      unfold discreteIPR p_spiky
      congr 1
      exact Equiv.sum_comp (halfTurnPerm m) (fun k => (twoLevelPeakDist m δ₂ k) ^ 2)
    have hsh_spiky : shannonDeficit p_spiky = shannonDeficit (twoLevelPeakDist m δ₂) := by
      unfold shannonDeficit p_spiky
      congr 1
      exact Equiv.sum_comp (halfTurnPerm m) (fun k => twoLevelPeakDist m δ₂ k * Real.log (twoLevelPeakDist m δ₂ k))
    refine ⟨p_flat, p_spiky, hst1.1, hst1.2.1, ?_, ?_, ?_, ?_, hst1.2.2.2.2.2, ?_, ?_, ?_⟩
    · intro k; exact hst2.1 (halfTurnPerm m k)
    · rw [Equiv.sum_comp (halfTurnPerm m) (twoLevelPeakDist m δ₂)]; exact hst2.2.1
    · rw [hipr_spiky, hst1.2.2.1, hst2.2.2.1]; nlinarith
    · rw [hsh_spiky, hst1.2.2.2.1, hst2.2.2.2.1]
      exact binary_entropy_strict_mono hδ1 h12 hδ2
    · refine ⟨⟨2 * m, by omega⟩, ?_⟩
      have hv0 : (halfTurnPerm m ⟨2 * m, by omega⟩).val = 0 := by
        dsimp only [halfTurnPerm, Equiv.coe_fn_mk]
        have h : 2 * m + 2 * m = 4 * m := by omega
        rw [h, Nat.mod_self]
      dsimp only [p_spiky, twoLevelPeakDist]
      rw [hv0]
      simp only [show 0 < m ∨ 3 * m ≤ 0 by omega, ↓reduceIte]
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hm_ne]
    · have h1 := hgap1.1; linarith [mul_pos hδ1 hcr_pos]
    · have h2 := hgap2.2; linarith

/-- **Theorem 3.2 (`[KM1]`): Quantitative `S^1` Poisson–TV & Peak-Cone Equivalence Theorem**. -/
theorem s1_poisson_tv_and_peak_cone_equivalence
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    -- (1) Exact global range & peak-cone sign characterization P_r(θ) > 1 ↔ cos θ > r
    (∀ θ : ℝ,
      (1 - r) / (1 + r) ≤ poissonKernel r θ ∧
      poissonKernel r θ ≤ (1 + r) / (1 - r) ∧
      (1 < poissonKernel r θ ↔ r < Real.cos θ) ∧
      (poissonKernel r θ < 1 ↔ Real.cos θ < r)) ∧
    -- (2) Exact Poisson–TV equidistribution bound: |∑ P_r p - P̄_n(r)| ≤ (4 r / (1 - r^2)) TV(p, Unif)
    (∀ (n : ℕ) [NeZero n] (p : Fin n → ℝ),
      (∑ k : Fin n, p k = 1) →
      |spectralPoissonAvg r p - (1 + r ^ n) / (1 - r ^ n)| ≤
        (4 * r / (1 - r ^ 2)) * tvUnif p) ∧
    -- (3) Exact Peak-Cone Necessity: ∑ P_r p ≥ 1 + η ⇒ p({cos θ > r}) ≥ η (1 - r) / (2 r)
    (∀ (n : ℕ) (p : Fin n → ℝ) (η : ℝ),
      (∀ k, 0 ≤ p k) → (∑ k, p k = 1) → 0 ≤ η →
      1 + η ≤ spectralPoissonAvg r p →
      η * (1 - r) / (2 * r) ≤
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => r < Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ))), p k) ∧
    -- (4) Exact Peak-Cone Sufficiency on {cos θ ≥ c} (c > r)
    (∀ (n : ℕ) (p : Fin n → ℝ) (c : ℝ),
      r < c → c ≤ 1 → (∀ k, 0 ≤ p k) → (∑ k, p k = 1) →
      (1 - r ^ 2) / (1 - 2 * r * c + r ^ 2) *
          (∑ k ∈ Finset.univ.filter (fun k : Fin n => c ≤ Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ))), p k) +
        ((1 - r) / (1 + r)) *
          (1 - ∑ k ∈ Finset.univ.filter (fun k : Fin n => c ≤ Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ))), p k) ≤
        spectralPoissonAvg r p) := by
  have hr_abs : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
  have h1mr : 0 < 1 - r := by linarith
  have h1pr : 0 < 1 + r := by linarith
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
  have hpart1 : ∀ θ : ℝ,
      (1 - r) / (1 + r) ≤ poissonKernel r θ ∧
      poissonKernel r θ ≤ (1 + r) / (1 - r) ∧
      (1 < poissonKernel r θ ↔ r < Real.cos θ) ∧
      (poissonKernel r θ < 1 ↔ Real.cos θ < r) := by
    intro θ
    have hden_pos : 0 < 1 - 2 * r * Real.cos θ + r ^ 2 := poisson_denom_pos hr_abs θ
    have hcos_lo : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
    have hcos_hi : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hden_lo : (1 - r) ^ 2 ≤ 1 - 2 * r * Real.cos θ + r ^ 2 := by nlinarith
    have hden_hi : 1 - 2 * r * Real.cos θ + r ^ 2 ≤ (1 + r) ^ 2 := by nlinarith
    unfold poissonKernel
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [div_le_div_iff₀ h1pr hden_pos]; nlinarith
    · rw [div_le_div_iff₀ hden_pos h1mr]; nlinarith
    · rw [lt_div_iff₀ hden_pos]; constructor <;> intro h <;> nlinarith
    · rw [div_lt_iff₀ hden_pos]; constructor <;> intro h <;> nlinarith
  refine ⟨hpart1, ?_, ?_, ?_⟩
  · intro n _ p hp_sum
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have havg : ((n : ℝ)⁻¹) * ∑ k : Fin n, poissonKernel r (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) =
        (1 + r ^ n) / (1 - r ^ n) := by
      have hu := poisson_uniform_avg_eq n hr_abs
      have hbij : ∑ k : ZMod n, poissonKernel r (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) =
          ∑ k : Fin n, poissonKernel r (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) := by
        exact Fintype.sum_equiv (zmodToFin n).symm _ _ (fun _ => rfl)
      rw [hbij] at hu
      exact hu
    set c : ℝ := (1 + r ^ 2) / (1 - r ^ 2)
    have hdiff_eq : spectralPoissonAvg r p - (1 + r ^ n) / (1 - r ^ n) =
        ∑ k : Fin n, (poissonKernel r (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) - c) * (p k - (n : ℝ)⁻¹) := by
      unfold spectralPoissonAvg
      have hsum_zero : ∑ k : Fin n, (p k - (n : ℝ)⁻¹) = 0 := by
        rw [Finset.sum_sub_distrib, hp_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_inv_cancel₀ hn_ne, sub_self]
      rw [← havg, Finset.mul_sum]
      calc
        (∑ k : Fin n, poissonKernel r (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) * p k) -
            ∑ k : Fin n, (n : ℝ)⁻¹ * poissonKernel r (2 * Real.pi * (k.val : ℝ) / (n : ℝ))
            = ∑ k : Fin n, poissonKernel r (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) * (p k - (n : ℝ)⁻¹) := by
              rw [← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl; intro k _; ring
        _ = (∑ k : Fin n, poissonKernel r (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) * (p k - (n : ℝ)⁻¹)) -
              c * ∑ k : Fin n, (p k - (n : ℝ)⁻¹) := by rw [hsum_zero, mul_zero, sub_zero]
        _ = ∑ k : Fin n, (poissonKernel r (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) - c) * (p k - (n : ℝ)⁻¹) := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl; intro k _; ring
    have hosc : ∀ θ : ℝ, |poissonKernel r θ - c| ≤ 2 * r / (1 - r ^ 2) := by
      intro θ
      have hlo := (hpart1 θ).1
      have hhi := (hpart1 θ).2.1
      have hmid_lo : c - 2 * r / (1 - r ^ 2) = (1 - r) / (1 + r) := by
        dsimp only [c]; field_simp [ne_of_gt h1mr2, ne_of_gt h1pr]; ring
      have hmid_hi : c + 2 * r / (1 - r ^ 2) = (1 + r) / (1 - r) := by
        dsimp only [c]; field_simp [ne_of_gt h1mr2, ne_of_gt h1mr]; ring
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [hdiff_eq]
    calc
      |∑ k : Fin n, (poissonKernel r (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) - c) * (p k - (n : ℝ)⁻¹)|
          ≤ ∑ k : Fin n, |(poissonKernel r (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) - c) * (p k - (n : ℝ)⁻¹)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin n, |poissonKernel r (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) - c| * |p k - (n : ℝ)⁻¹| := by
            apply Finset.sum_congr rfl; intro k _; exact abs_mul _ _
      _ ≤ ∑ k : Fin n, (2 * r / (1 - r ^ 2)) * |p k - (n : ℝ)⁻¹| := by
            apply Finset.sum_le_sum; intro k _
            exact mul_le_mul_of_nonneg_right (hosc _) (abs_nonneg _)
      _ = (4 * r / (1 - r ^ 2)) * tvUnif p := by
            unfold tvUnif; rw [← Finset.mul_sum]; ring
  · intro n p η hp_nn hp_sum hη hge
    set A := Finset.univ.filter (fun k : Fin n => r < Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ)))
    have hdiff : η ≤ ∑ k : Fin n, (poissonKernel r (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) - 1) * p k := by
      have h1 : ∑ k : Fin n, (poissonKernel r (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) - 1) * p k =
          spectralPoissonAvg r p - 1 := by
        unfold spectralPoissonAvg
        calc
          ∑ k : Fin n, (poissonKernel r (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) - 1) * p k
              = ∑ k : Fin n, (poissonKernel r (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) * p k - p k) := by
                apply Finset.sum_congr rfl; intro k _; ring
          _ = (∑ k : Fin n, poissonKernel r (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) * p k) - ∑ k : Fin n, p k :=
                Finset.sum_sub_distrib _ _
          _ = _ := by rw [hp_sum]
      linarith
    have hle_A :
        ∑ k : Fin n, (poissonKernel r (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) - 1) * p k ≤
          (2 * r / (1 - r)) * ∑ k ∈ A, p k := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun k : Fin n => r < Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ)))]
      have hpos_part :
          ∑ k ∈ A, (poissonKernel r (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) - 1) * p k ≤
            (2 * r / (1 - r)) * ∑ k ∈ A, p k := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro k _
        have hhi := (hpart1 (2 * Real.pi * (k.val : ℝ) / (n : ℝ))).2.1
        have hsub : (1 + r) / (1 - r) - 1 = 2 * r / (1 - r) := by field_simp [ne_of_gt h1mr]; ring
        exact mul_le_mul_of_nonneg_right (by linarith) (hp_nn k)
      have hneg_part :
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬ (r < Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ)))),
            (poissonKernel r (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) - 1) * p k ≤ 0 := by
        apply Finset.sum_nonpos
        intro k hk
        have hle_cos : Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) ≤ r :=
          le_of_not_gt (Finset.mem_filter.mp hk).2
        have hP_le : poissonKernel r (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) ≤ 1 := by
          by_contra hgt
          have := (hpart1 (2 * Real.pi * (k.val : ℝ) / (n : ℝ))).2.2.1.mp (lt_of_not_ge hgt)
          linarith
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hp_nn k)
      linarith
    have hcomb := le_trans hdiff hle_A
    rw [div_le_iff₀ (by positivity : 0 < 2 * r)]
    have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt h1mr)
    have hsimp : (1 - r) * (2 * r / (1 - r) * ∑ k ∈ A, p k) = (∑ k ∈ A, p k) * (2 * r) := by
      field_simp [ne_of_gt h1mr]
    linarith
  · intro n p c hrc hc1 hp_nn hp_sum
    set Ac := Finset.univ.filter (fun k : Fin n => c ≤ Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ)))
    have hden_c : 0 < 1 - 2 * r * c + r ^ 2 := by nlinarith [sq_nonneg (1 - r)]
    have hcomp_sum :
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬ (c ≤ Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ)))), p k =
          1 - ∑ k ∈ Ac, p k := by
      have htot := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun k : Fin n => c ≤ Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ))) p
      rw [hp_sum] at htot
      linarith
    unfold spectralPoissonAvg
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Fin n => c ≤ Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ)))]
    have hpartA :
        (1 - r ^ 2) / (1 - 2 * r * c + r ^ 2) * ∑ k ∈ Ac, p k ≤
          ∑ k ∈ Ac, poissonKernel r (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) * p k := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro k hk
      have hcos_ge : c ≤ Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) := (Finset.mem_filter.mp hk).2
      have hden_k : 0 < 1 - 2 * r * Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) + r ^ 2 :=
        poisson_denom_pos hr_abs _
      have hP_ge : (1 - r ^ 2) / (1 - 2 * r * c + r ^ 2) ≤
          poissonKernel r (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) := by
        unfold poissonKernel
        exact div_le_div_of_nonneg_left (le_of_lt h1mr2) hden_k (by nlinarith)
      exact mul_le_mul_of_nonneg_right hP_ge (hp_nn k)
    have hpartB :
        ((1 - r) / (1 + r)) * (1 - ∑ k ∈ Ac, p k) ≤
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬ (c ≤ Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ)))),
            poissonKernel r (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) * p k := by
      rw [← hcomp_sum, Finset.mul_sum]
      apply Finset.sum_le_sum; intro k _
      exact mul_le_mul_of_nonneg_right (hpart1 _).1 (hp_nn k)
    linarith

/-!
## Section 4: Exact All-Lag Neumann Expansion, Tangent/Secant `C_1(N)` Bounds, Martingale `R_k`
Telescoping, & Asymptotic `T_{g^L}`-Cycle Orthogonality Reduction (`[KO1]` + `[KJ1A]`)
-/

private lemma perm_cauchy_schwarz {α : Type*} [Fintype α] (f g : α → ℝ) :
    (∑ x : α, f x * g x) ^ 2 ≤ (∑ x : α, (f x) ^ 2) * (∑ x : α, (g x) ^ 2) :=
  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g

private lemma perm_abs_inner_le {α : Type*} [Fintype α] (f g : α → ℝ) :
    |∑ x : α, f x * g x| ≤ Real.sqrt (∑ x : α, (f x) ^ 2) * Real.sqrt (∑ x : α, (g x) ^ 2) := by
  have h1 : 0 ≤ ∑ x : α, (f x) ^ 2 := Finset.sum_nonneg (fun x _ => sq_nonneg _)
  have h2 : 0 ≤ ∑ x : α, (g x) ^ 2 := Finset.sum_nonneg (fun x _ => sq_nonneg _)
  rw [← Real.sqrt_mul h1, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (perm_cauchy_schwarz f g)

private lemma permResolvent_l2_upper {α : Type*} [Fintype α] (e : Equiv.Perm α)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (f : α → ℝ) :
    Real.sqrt (∑ x : α, (permResolvent e r f x) ^ 2) ≤
      (1 - r)⁻¹ * Real.sqrt (∑ x : α, (f x) ^ 2) := by
  have hnb := (permResolvent_norm_bounds e hr0 hr1 f).2
  have h1mr : 0 < 1 - r := by linarith
  have h1pr : 0 < 1 + r := by linarith
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
  have hsq : ∑ x : α, (permResolvent e r f x) ^ 2 ≤
      ((1 - r)⁻¹) ^ 2 * ∑ x : α, (f x) ^ 2 := by
    have hmul : (1 - r ^ 2) * ∑ x : α, (permResolvent e r f x) ^ 2 ≤
        (1 - r ^ 2) * (((1 - r)⁻¹) ^ 2 * ∑ x : α, (f x) ^ 2) := by
      have hfac : (1 - r ^ 2) * ((1 - r)⁻¹) ^ 2 = (1 + r) / (1 - r) := by
        field_simp [ne_of_gt h1mr]; ring
      rw [← mul_assoc, hfac]
      exact hnb
    exact le_of_mul_le_mul_left hmul h1mr2
  calc
    Real.sqrt (∑ x : α, (permResolvent e r f x) ^ 2)
        ≤ Real.sqrt (((1 - r)⁻¹) ^ 2 * ∑ x : α, (f x) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = (1 - r)⁻¹ * Real.sqrt (∑ x : α, (f x) ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt (inv_pos.mpr h1mr))]

private lemma permPoisson_neumann_error {α : Type*} [Fintype α] (e : Equiv.Perm α)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (f : α → ℝ) (K : ℕ) :
    |(∑ x : α, f x * permPoisson e r f x) -
      ((∑ x : α, (f x) ^ 2) +
        2 * ∑ k ∈ Finset.Icc 1 K, r ^ k * ∑ x : α, f x * f ((e^[k]) x))| ≤
      (2 * r ^ (K + 1) / (1 - r)) * ∑ x : α, (f x) ^ 2 := by
  have hr : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
  have h1mr : 0 < 1 - r := by linarith
  have hsym : ∑ x : α, f x * permResolvent e⁻¹ r f x = ∑ x : α, f x * permResolvent e r f x := by
    rw [permResolvent_adjoint e⁻¹ hr f f, inv_inv]
    apply Finset.sum_congr rfl; intro x _; ring
  have hP_eq : ∑ x : α, f x * permPoisson e r f x =
      2 * (∑ x : α, f x * permResolvent e r f x) - ∑ x : α, (f x) ^ 2 := by
    unfold permPoisson
    calc
      ∑ x : α, f x * (permResolvent e r f x + permResolvent e⁻¹ r f x - f x)
          = (∑ x : α, f x * permResolvent e r f x) +
            (∑ x : α, f x * permResolvent e⁻¹ r f x) -
            ∑ x : α, (f x) ^ 2 := by
            simp_rw [mul_sub, mul_add, sq]
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = 2 * (∑ x : α, f x * permResolvent e r f x) - ∑ x : α, (f x) ^ 2 := by
            rw [hsym]; ring
  have hG_expand : ∑ x : α, f x * permResolvent e r f x =
      (∑ x : α, (f x) ^ 2) +
        (∑ k ∈ Finset.Icc 1 K, r ^ k * ∑ x : α, f x * f ((e^[k]) x)) +
        r ^ (K + 1) * ∑ x : α, f x * permResolvent e r f ((e^[K + 1]) x) := by
    have h1 : ∑ x : α, f x * permResolvent e r f x =
        ∑ x : α, (∑ k ∈ Finset.range (K + 1), r ^ k * (f x * f ((e^[k]) x)) +
          r ^ (K + 1) * (f x * permResolvent e r f ((e^[K + 1]) x))) := by
      apply Finset.sum_congr rfl; intro x _
      rw [permResolvent_neumann e hr f K x, mul_add, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl; intro k _; ring
      · ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum]
    have hsplit_range : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit_range, Finset.sum_insert (by simp)]
    simp only [pow_zero, one_mul, Function.iterate_zero_apply]
    have hsq : ∑ x : α, f x * f x = ∑ x : α, (f x) ^ 2 := by
      apply Finset.sum_congr rfl; intro x _; ring
    have hpull : ∀ k ∈ Finset.Icc 1 K,
        ∑ x : α, r ^ k * (f x * f ((e^[k]) x)) = r ^ k * ∑ x : α, f x * f ((e^[k]) x) :=
      fun k _ => (Finset.mul_sum _ _ _).symm
    rw [hsq, Finset.sum_congr rfl hpull]
  have hrem_eq :
      (∑ x : α, f x * permPoisson e r f x) -
        ((∑ x : α, (f x) ^ 2) + 2 * ∑ k ∈ Finset.Icc 1 K, r ^ k * ∑ x : α, f x * f ((e^[k]) x)) =
      2 * r ^ (K + 1) * ∑ x : α, f x * permResolvent e r f ((e^[K + 1]) x) := by
    rw [hP_eq, hG_expand]; ring
  rw [hrem_eq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * r ^ (K + 1))]
  have hshift_norm : ∑ x : α, (permResolvent e r f ((e^[K + 1]) x)) ^ 2 =
      ∑ x : α, (permResolvent e r f x) ^ 2 := by
    have hcomp : ∀ y : α, (e^[K + 1]) (((e.symm)^[K + 1]) y) = y := by
      clear hr hr0 hr1 h1mr hsym hP_eq hG_expand hrem_eq
      induction (K + 1) with
      | zero => intro y; rfl
      | succ n ih => intro y; rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, Equiv.apply_symm_apply]
    have hcomp' : ∀ y : α, ((e.symm)^[K + 1]) ((e^[K + 1]) y) = y := by
      clear hr hr0 hr1 h1mr hsym hP_eq hG_expand hrem_eq
      induction (K + 1) with
      | zero => intro y; rfl
      | succ n ih => intro y; rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, Equiv.symm_apply_apply]
    let eK : Equiv.Perm α := ⟨fun x => (e^[K + 1]) x, fun x => ((e.symm)^[K + 1]) x, hcomp', hcomp⟩
    exact Equiv.sum_comp eK (fun y => (permResolvent e r f y) ^ 2)
  have hcs := perm_abs_inner_le f (fun x => permResolvent e r f ((e^[K + 1]) x))
  rw [hshift_norm] at hcs
  have hG_bd := permResolvent_l2_upper e hr0 hr1 f
  have hS_nn : 0 ≤ ∑ x : α, (f x) ^ 2 := Finset.sum_nonneg (fun x _ => sq_nonneg _)
  have hinner_bd :
      |∑ x : α, f x * permResolvent e r f ((e^[K + 1]) x)| ≤ (1 - r)⁻¹ * ∑ x : α, (f x) ^ 2 := by
    calc
      |∑ x : α, f x * permResolvent e r f ((e^[K + 1]) x)|
          ≤ Real.sqrt (∑ x : α, (f x) ^ 2) * Real.sqrt (∑ x : α, (permResolvent e r f x) ^ 2) := hcs
      _ ≤ Real.sqrt (∑ x : α, (f x) ^ 2) * ((1 - r)⁻¹ * Real.sqrt (∑ x : α, (f x) ^ 2)) :=
            mul_le_mul_of_nonneg_left hG_bd (Real.sqrt_nonneg _)
      _ = (1 - r)⁻¹ * (Real.sqrt (∑ x : α, (f x) ^ 2) * Real.sqrt (∑ x : α, (f x) ^ 2)) := by ring
      _ = (1 - r)⁻¹ * ∑ x : α, (f x) ^ 2 := by rw [Real.mul_self_sqrt hS_nn]
  calc
    2 * r ^ (K + 1) * |∑ x : α, f x * permResolvent e r f ((e^[K + 1]) x)|
        ≤ 2 * r ^ (K + 1) * ((1 - r)⁻¹ * ∑ x : α, (f x) ^ 2) :=
          mul_le_mul_of_nonneg_left hinner_bd (by positivity)
    _ = (2 * r ^ (K + 1) / (1 - r)) * ∑ x : α, (f x) ^ 2 := by ring

private lemma poisson_tangent_secant_ineq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    1 + (2 * r / (1 - r ^ 2)) * (Real.cos θ - r) ≤ poissonKernel r θ ∧
      poissonKernel r θ ≤ (1 + r ^ 2) / (1 - r ^ 2) + (2 * r / (1 - r ^ 2)) * Real.cos θ := by
  have hr : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
  have hden : 0 < 1 - 2 * r * Real.cos θ + r ^ 2 := poisson_denom_pos hr θ
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
  unfold poissonKernel
  have hd1 : 1 - 2 * r * Real.cos θ + r ^ 2 ≠ 0 := ne_of_gt hden
  have hd2 : 1 - r ^ 2 ≠ 0 := ne_of_gt h1mr2
  constructor
  · have hdiff :
        (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2) -
          (1 + (2 * r / (1 - r ^ 2)) * (Real.cos θ - r)) =
        4 * r ^ 2 * (Real.cos θ - r) ^ 2 / ((1 - r ^ 2) * (1 - 2 * r * Real.cos θ + r ^ 2)) := by
      rw [eq_div_iff (mul_ne_zero hd2 hd1)]
      have h1 : (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2) *
          ((1 - r ^ 2) * (1 - 2 * r * Real.cos θ + r ^ 2)) = (1 - r ^ 2) ^ 2 := by
        rw [mul_comm (1 - r ^ 2), ← mul_assoc, div_mul_cancel₀ _ hd1]; ring
      have h2 : (2 * r / (1 - r ^ 2)) * (Real.cos θ - r) *
          ((1 - r ^ 2) * (1 - 2 * r * Real.cos θ + r ^ 2)) =
          2 * r * (Real.cos θ - r) * (1 - 2 * r * Real.cos θ + r ^ 2) := by
        calc
          (2 * r / (1 - r ^ 2)) * (Real.cos θ - r) * ((1 - r ^ 2) * (1 - 2 * r * Real.cos θ + r ^ 2))
              = ((2 * r / (1 - r ^ 2)) * (1 - r ^ 2)) * ((Real.cos θ - r) * (1 - 2 * r * Real.cos θ + r ^ 2)) := by ring
          _ = 2 * r * ((Real.cos θ - r) * (1 - 2 * r * Real.cos θ + r ^ 2)) := by rw [div_mul_cancel₀ _ hd2]
          _ = _ := by ring
      calc
        ((1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2) - (1 + 2 * r / (1 - r ^ 2) * (Real.cos θ - r))) *
            ((1 - r ^ 2) * (1 - 2 * r * Real.cos θ + r ^ 2))
            = (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2) * ((1 - r ^ 2) * (1 - 2 * r * Real.cos θ + r ^ 2)) -
              (1 - r ^ 2) * (1 - 2 * r * Real.cos θ + r ^ 2) -
              (2 * r / (1 - r ^ 2)) * (Real.cos θ - r) * ((1 - r ^ 2) * (1 - 2 * r * Real.cos θ + r ^ 2)) := by ring
        _ = (1 - r ^ 2) ^ 2 - (1 - r ^ 2) * (1 - 2 * r * Real.cos θ + r ^ 2) -
              2 * r * (Real.cos θ - r) * (1 - 2 * r * Real.cos θ + r ^ 2) := by rw [h1, h2]
        _ = 4 * r ^ 2 * (Real.cos θ - r) ^ 2 := by ring
    have hnn : 0 ≤ 4 * r ^ 2 * (Real.cos θ - r) ^ 2 / ((1 - r ^ 2) * (1 - 2 * r * Real.cos θ + r ^ 2)) := by
      positivity
    linarith
  · have hdiff :
        ((1 + r ^ 2) / (1 - r ^ 2) + (2 * r / (1 - r ^ 2)) * Real.cos θ) -
          (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2) =
        4 * r ^ 2 * (1 - (Real.cos θ) ^ 2) / ((1 - r ^ 2) * (1 - 2 * r * Real.cos θ + r ^ 2)) := by
      rw [eq_div_iff (mul_ne_zero hd2 hd1)]
      have h1 : (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2) *
          ((1 - r ^ 2) * (1 - 2 * r * Real.cos θ + r ^ 2)) = (1 - r ^ 2) ^ 2 := by
        rw [mul_comm (1 - r ^ 2), ← mul_assoc, div_mul_cancel₀ _ hd1]; ring
      have h2 : (1 + r ^ 2) / (1 - r ^ 2) * ((1 - r ^ 2) * (1 - 2 * r * Real.cos θ + r ^ 2)) =
          (1 + r ^ 2) * (1 - 2 * r * Real.cos θ + r ^ 2) := by
        rw [← mul_assoc, div_mul_cancel₀ _ hd2]
      have h3 : (2 * r / (1 - r ^ 2)) * Real.cos θ * ((1 - r ^ 2) * (1 - 2 * r * Real.cos θ + r ^ 2)) =
          2 * r * Real.cos θ * (1 - 2 * r * Real.cos θ + r ^ 2) := by
        calc
          (2 * r / (1 - r ^ 2)) * Real.cos θ * ((1 - r ^ 2) * (1 - 2 * r * Real.cos θ + r ^ 2))
              = ((2 * r / (1 - r ^ 2)) * (1 - r ^ 2)) * (Real.cos θ * (1 - 2 * r * Real.cos θ + r ^ 2)) := by ring
          _ = 2 * r * (Real.cos θ * (1 - 2 * r * Real.cos θ + r ^ 2)) := by rw [div_mul_cancel₀ _ hd2]
          _ = _ := by ring
      calc
        (((1 + r ^ 2) / (1 - r ^ 2) + 2 * r / (1 - r ^ 2) * Real.cos θ) -
            (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2)) *
            ((1 - r ^ 2) * (1 - 2 * r * Real.cos θ + r ^ 2))
            = (1 + r ^ 2) / (1 - r ^ 2) * ((1 - r ^ 2) * (1 - 2 * r * Real.cos θ + r ^ 2)) +
              (2 * r / (1 - r ^ 2)) * Real.cos θ * ((1 - r ^ 2) * (1 - 2 * r * Real.cos θ + r ^ 2)) -
              (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2) * ((1 - r ^ 2) * (1 - 2 * r * Real.cos θ + r ^ 2)) := by ring
        _ = (1 + r ^ 2) * (1 - 2 * r * Real.cos θ + r ^ 2) +
              2 * r * Real.cos θ * (1 - 2 * r * Real.cos θ + r ^ 2) - (1 - r ^ 2) ^ 2 := by rw [h1, h2, h3]
        _ = 4 * r ^ 2 * (1 - (Real.cos θ) ^ 2) := by ring
    have hcs : 0 ≤ 1 - (Real.cos θ) ^ 2 := by linarith [Real.cos_sq_le_one θ]
    have hnn : 0 ≤ 4 * r ^ 2 * (1 - (Real.cos θ) ^ 2) / ((1 - r ^ 2) * (1 - 2 * r * Real.cos θ + r ^ 2)) := by
      positivity
    linarith

private lemma permPoisson_tangent_secant_quad {α : Type*} [Fintype α] (e : Equiv.Perm α)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (f : α → ℝ) :
    (1 - 2 * r ^ 2 / (1 - r ^ 2)) * (∑ x : α, (f x) ^ 2) +
        (2 * r / (1 - r ^ 2)) * (∑ x : α, f x * f (e x)) ≤
      ∑ x : α, f x * permPoisson e r f x ∧
    ∑ x : α, f x * permPoisson e r f x ≤
      ((1 + r ^ 2) / (1 - r ^ 2)) * (∑ x : α, (f x) ^ 2) +
        (2 * r / (1 - r ^ 2)) * (∑ x : α, f x * f (e x)) := by
  have hr : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
  set u := permResolvent e r f
  have hu : ∀ x, f x = u x - r * u (e x) := fun x => (permResolvent_spec e hr f x).symm
  have hS_e : ∑ x : α, (u (e x)) ^ 2 = ∑ x : α, (u x) ^ 2 := Equiv.sum_comp e (fun y => (u y) ^ 2)
  have hS_e2 : ∑ x : α, (u (e (e x))) ^ 2 = ∑ x : α, (u x) ^ 2 := by
    rw [Equiv.sum_comp e (fun y => (u (e y)) ^ 2), hS_e]
  have hS_cross : ∑ x : α, u (e x) * u (e (e x)) = ∑ x : α, u x * u (e x) :=
    Equiv.sum_comp e (fun y => u y * u (e y))
  have hgram : ∑ x : α, f x * permPoisson e r f x = (1 - r ^ 2) * ∑ x : α, (u x) ^ 2 := by
    rw [← permResolvent_gram_eq_permPoisson e hr f f]
    congr 1; apply Finset.sum_congr rfl; intro x _; ring
  have hfsq : ∑ x : α, (f x) ^ 2 =
      (1 + r ^ 2) * (∑ x : α, (u x) ^ 2) - 2 * r * (∑ x : α, u x * u (e x)) := by
    calc
      ∑ x : α, (f x) ^ 2
          = ∑ x : α, ((u x) ^ 2 + r ^ 2 * (u (e x)) ^ 2 - 2 * r * (u x * u (e x))) := by
            apply Finset.sum_congr rfl; intro x _; rw [hu x]; ring
      _ = (∑ x : α, (u x) ^ 2) + r ^ 2 * (∑ x : α, (u (e x)) ^ 2) - 2 * r * (∑ x : α, u x * u (e x)) := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (1 + r ^ 2) * (∑ x : α, (u x) ^ 2) - 2 * r * (∑ x : α, u x * u (e x)) := by
            rw [hS_e]; ring
  have hfe : ∑ x : α, f x * f (e x) =
      (1 + r ^ 2) * (∑ x : α, u x * u (e x)) - r * (∑ x : α, (u x) ^ 2) - r * (∑ x : α, u x * u (e (e x))) := by
    calc
      ∑ x : α, f x * f (e x)
          = ∑ x : α, (u x * u (e x) - r * (u (e x)) ^ 2 - r * (u x * u (e (e x))) +
              r ^ 2 * (u (e x) * u (e (e x)))) := by
            apply Finset.sum_congr rfl; intro x _; rw [hu x, hu (e x)]; ring
      _ = (∑ x : α, u x * u (e x)) - r * (∑ x : α, (u (e x)) ^ 2) -
            r * (∑ x : α, u x * u (e (e x))) + r ^ 2 * (∑ x : α, u (e x) * u (e (e x))) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (1 + r ^ 2) * (∑ x : α, u x * u (e x)) - r * (∑ x : α, (u x) ^ 2) -
            r * (∑ x : α, u x * u (e (e x))) := by
            rw [hS_e, hS_cross]; ring
  -- Lower bound: (1 - r^2)^2 ∑ u^2 - ((1 - 3r^2) ∑ f^2 + 2r ∑ f f∘e) = 4 r^2 ∑ (u∘e - r u - ...) ?
  -- Even simpler: direct sum-of-squares!
  -- Check: ∑_x (f(e x) - r f x)^2? Wait:
  -- Compute LHS_diff = (1 - r^2) [ (1 - r^2) ∑ u^2 - (1 - 2r^2/(1-r^2)) ∑ f^2 - (2r/(1-r^2)) ∑ f f∘e ]
  -- = (1 - r^2)^2 ∑ u^2 - (1 - 3 r^2) ∑ f^2 - 2 r ∑ f f∘e!
  -- Wait: substitute f = u - r Tu!
  -- (1 - r^2)^2 ∑ u^2 - (1 - 3 r^2) [(1+r^2) ∑ u^2 - 2r <u,Tu>] - 2r [(1+r^2)<u,Tu> - r ∑ u^2 - r <u,T^2 u>]
  -- Coeff of ∑ u^2: (1 - 2r^2 + r^4) - (1 - 2r^2 - 3r^4) + 2r^2 = 2 r^2 + 4 r^4!
  -- Coeff of <u, Tu>: 2r(1 - 3r^2) - 2r(1 + r^2) = -8 r^3!
  -- Coeff of <u, T^2 u>: + 2 r^2!
  -- Total = 2 r^2 [ (1 + 2 r^2) ∑ u^2 - 4 r <u, Tu> + <u, T^2 u> ]
  --       = r^2 * ∑_x (u(e^2 x) - 2 r u(e x) + u x)^2  ?!
  -- Check: ∑ (u(e^2) - 2r u(e) + u)^2 = (2 + 4r^2) ∑ u^2 - 8r <u, Tu> + 2 <u, T^2 u>!!
  -- EXACT IDENTITY TO THE LAST DIGIT!!
  have hSOS_lo : 0 ≤ ∑ x : α, (u (e (e x)) - 2 * r * u (e x) + u x) ^ 2 :=
    Finset.sum_nonneg (fun x _ => sq_nonneg _)
  have hSOS_lo_expand :
      ∑ x : α, (u (e (e x)) - 2 * r * u (e x) + u x) ^ 2 =
        (2 + 4 * r ^ 2) * (∑ x : α, (u x) ^ 2) - 8 * r * (∑ x : α, u x * u (e x)) +
          2 * (∑ x : α, u x * u (e (e x))) := by
    calc
      ∑ x : α, (u (e (e x)) - 2 * r * u (e x) + u x) ^ 2
          = ∑ x : α, ((u (e (e x))) ^ 2 + 4 * r ^ 2 * (u (e x)) ^ 2 + (u x) ^ 2 -
              4 * r * (u (e x) * u (e (e x))) - 4 * r * (u x * u (e x)) +
              2 * (u x * u (e (e x)))) := by
            apply Finset.sum_congr rfl; intro x _; ring
      _ = (∑ x : α, (u (e (e x))) ^ 2) + 4 * r ^ 2 * (∑ x : α, (u (e x)) ^ 2) + (∑ x : α, (u x) ^ 2) -
            4 * r * (∑ x : α, u (e x) * u (e (e x))) - 4 * r * (∑ x : α, u x * u (e x)) +
            2 * (∑ x : α, u x * u (e (e x))) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (2 + 4 * r ^ 2) * (∑ x : α, (u x) ^ 2) - 8 * r * (∑ x : α, u x * u (e x)) +
            2 * (∑ x : α, u x * u (e (e x))) := by
            rw [hS_e, hS_e2, hS_cross]; ring
  -- Now check upper bound: (1 + r^2) ∑ f^2 + 2r ∑ f f∘e - (1 - r^2)^2 ∑ u^2
  -- Coeff of ∑ u^2: (1 + r^2)^2 - 2 r^2 - (1 - r^2)^2 = 2 r^2!
  -- Coeff of <u, Tu>: -2r(1+r^2) + 2r(1+r^2) = 0!
  -- Coeff of <u, T^2 u>: -2 r^2!
  -- Total = 2 r^2 (∑ u^2 - <u, T^2 u>) = r^2 ∑_x (u(e^2 x) - u x)^2 ≥ 0!!
  have hSOS_hi : 0 ≤ ∑ x : α, (u (e (e x)) - u x) ^ 2 :=
    Finset.sum_nonneg (fun x _ => sq_nonneg _)
  have hSOS_hi_expand :
      ∑ x : α, (u (e (e x)) - u x) ^ 2 =
        2 * (∑ x : α, (u x) ^ 2) - 2 * (∑ x : α, u x * u (e (e x))) := by
    calc
      ∑ x : α, (u (e (e x)) - u x) ^ 2
          = ∑ x : α, ((u (e (e x))) ^ 2 + (u x) ^ 2 - 2 * (u x * u (e (e x)))) := by
            apply Finset.sum_congr rfl; intro x _; ring
      _ = (∑ x : α, (u (e (e x))) ^ 2) + (∑ x : α, (u x) ^ 2) - 2 * (∑ x : α, u x * u (e (e x))) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = 2 * (∑ x : α, (u x) ^ 2) - 2 * (∑ x : α, u x * u (e (e x))) := by
            rw [hS_e2]; ring
  rw [hgram]
  constructor
  · have hmul : (1 - r ^ 2) *
        ((1 - 2 * r ^ 2 / (1 - r ^ 2)) * (∑ x : α, (f x) ^ 2) +
          (2 * r / (1 - r ^ 2)) * (∑ x : α, f x * f (e x))) ≤
        (1 - r ^ 2) * ((1 - r ^ 2) * ∑ x : α, (u x) ^ 2) := by
      have hdiff :
          (1 - r ^ 2) * ((1 - r ^ 2) * ∑ x : α, (u x) ^ 2) -
          (1 - r ^ 2) * ((1 - 2 * r ^ 2 / (1 - r ^ 2)) * (∑ x : α, (f x) ^ 2) +
            (2 * r / (1 - r ^ 2)) * (∑ x : α, f x * f (e x))) =
          r ^ 2 * ∑ x : α, (u (e (e x)) - 2 * r * u (e x) + u x) ^ 2 := by
        rw [hSOS_lo_expand, hfsq, hfe]
        field_simp [ne_of_gt h1mr2]
        ring
      have hnn : 0 ≤ r ^ 2 * ∑ x : α, (u (e (e x)) - 2 * r * u (e x) + u x) ^ 2 :=
        mul_nonneg (sq_nonneg r) hSOS_lo
      linarith
    exact le_of_mul_le_mul_left hmul h1mr2
  · have hmul : (1 - r ^ 2) * ((1 - r ^ 2) * ∑ x : α, (u x) ^ 2) ≤
        (1 - r ^ 2) * (((1 + r ^ 2) / (1 - r ^ 2)) * (∑ x : α, (f x) ^ 2) +
          (2 * r / (1 - r ^ 2)) * (∑ x : α, f x * f (e x))) := by
      have hdiff :
          (1 - r ^ 2) * (((1 + r ^ 2) / (1 - r ^ 2)) * (∑ x : α, (f x) ^ 2) +
            (2 * r / (1 - r ^ 2)) * (∑ x : α, f x * f (e x))) -
          (1 - r ^ 2) * ((1 - r ^ 2) * ∑ x : α, (u x) ^ 2) =
          r ^ 2 * ∑ x : α, (u (e (e x)) - u x) ^ 2 := by
        rw [hSOS_hi_expand, hfsq, hfe]
        field_simp [ne_of_gt h1mr2]
        ring
      have hnn : 0 ≤ r ^ 2 * ∑ x : α, (u (e (e x)) - u x) ^ 2 :=
        mul_nonneg (sq_nonneg r) hSOS_hi
      linarith
    exact le_of_mul_le_mul_left hmul h1mr2

private lemma zmodProj_affinePerm_iter (m g L N k : ℕ) (hcop : Nat.Coprime g m)
    (y : ZMod (m ^ (N + 1))) :
    zmodProj m N (((affinePerm m g L (N + 1) hcop)^[k]) y) =
      ((affinePerm m g L N hcop)^[k]) (zmodProj m N y) := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, zmodProj_affinePerm]

private lemma lagCorrH_step (m g L : ℕ) [NeZero m] (hm : 2 ≤ m) (hL : 1 ≤ L) (hcop : Nat.Coprime g m)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min N k : ℕ) :
    lagCorrH m g L hcop p v_min (N + 1) k =
      lagCorrH m g L hcop p v_min N k +
        ((m ^ (N + 1) : ℕ) : ℝ)⁻¹ *
          ∑ y : ZMod (m ^ (N + 1)),
            shellIncrement m g L hcop p v_min (N + 1) y *
              shellIncrement m g L hcop p v_min (N + 1) (((affinePerm m g L (N + 1) hcop)^[k]) y) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_ne : ((m ^ N : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero N (by omega))
  set T1 := affinePerm m g L (N + 1) hcop
  set T0 := affinePerm m g L N hcop
  set h1 := iterDensity m g L hcop p v_min (N + 1)
  set h0 := iterDensity m g L hcop p v_min N
  set δ1 := shellIncrement m g L hcop p v_min (N + 1)
  have hdecomp : ∀ y : ZMod (m ^ (N + 1)), h1 y = pullLevel m N h0 y + δ1 y := by
    intro y; dsimp only [h1, h0, δ1, shellIncrement]; ring
  have hpull_T : ∀ y : ZMod (m ^ (N + 1)),
      pullLevel m N h0 ((T1^[k]) y) = pullLevel m N (fun x => h0 ((T0^[k]) x)) y := by
    intro y; unfold pullLevel; rw [zmodProj_affinePerm_iter m g L N k hcop y]
  have hcross1 : ∑ y : ZMod (m ^ (N + 1)), δ1 y * pullLevel m N h0 ((T1^[k]) y) = 0 := by
    simp_rw [hpull_T]
    exact shellIncrement_orthog_pull m g L hm hL hcop hp0 hp1 v_min N (fun x => h0 ((T0^[k]) x))
  have hcross2 : ∑ y : ZMod (m ^ (N + 1)), pullLevel m N h0 y * δ1 ((T1^[k]) y) = 0 := by
    have hcomp : ∀ y : ZMod (m ^ (N + 1)), (T1^[k]) (((T1.symm)^[k]) y) = y := by
      clear hcross1 hpull_T hdecomp
      induction k with
      | zero => intro y; rfl
      | succ j ih => intro y; rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, Equiv.apply_symm_apply]
    have hcomp' : ∀ y : ZMod (m ^ (N + 1)), ((T1.symm)^[k]) ((T1^[k]) y) = y := by
      clear hcomp hcross1 hpull_T hdecomp
      induction k with
      | zero => intro y; rfl
      | succ j ih => intro y; rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, Equiv.symm_apply_apply]
    let eK : Equiv.Perm (ZMod (m ^ (N + 1))) := ⟨fun x => (T1^[k]) x, fun x => ((T1.symm)^[k]) x, hcomp', hcomp⟩
    have hinv_proj : ∀ y : ZMod (m ^ (N + 1)),
        zmodProj m N (((T1.symm)^[k]) y) = ((T0.symm)^[k]) (zmodProj m N y) := by
      intro y
      have h1_eq := zmodProj_affinePerm_iter m g L N k hcop (((T1.symm)^[k]) y)
      rw [hcomp y] at h1_eq
      have hcomp0' : ∀ z : ZMod (m ^ N), ((T0.symm)^[k]) ((T0^[k]) z) = z := by
        clear eK h1_eq hcomp hcomp' hcross1 hpull_T hdecomp
        induction k with
        | zero => intro z; rfl
        | succ j ih => intro z; rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, Equiv.symm_apply_apply]
      calc
        zmodProj m N (((T1.symm)^[k]) y)
            = ((T0.symm)^[k]) ((T0^[k]) (zmodProj m N (((T1.symm)^[k]) y))) := (hcomp0' _).symm
        _ = ((T0.symm)^[k]) (zmodProj m N y) := by rw [← h1_eq]
    have hshift :
        ∑ y : ZMod (m ^ (N + 1)), pullLevel m N h0 y * δ1 ((T1^[k]) y) =
        ∑ z : ZMod (m ^ (N + 1)), δ1 z * pullLevel m N (fun x => h0 (((T0.symm)^[k]) x)) z := by
      calc
        ∑ y : ZMod (m ^ (N + 1)), pullLevel m N h0 y * δ1 ((T1^[k]) y)
            = ∑ y : ZMod (m ^ (N + 1)), pullLevel m N h0 (eK.symm (eK y)) * δ1 (eK y) := by
              apply Finset.sum_congr rfl; intro y _; rw [eK.symm_apply_apply]; rfl
        _ = ∑ z : ZMod (m ^ (N + 1)), pullLevel m N h0 (eK.symm z) * δ1 z :=
              Equiv.sum_comp eK (fun z => pullLevel m N h0 (eK.symm z) * δ1 z)
        _ = ∑ z : ZMod (m ^ (N + 1)), δ1 z * pullLevel m N (fun x => h0 (((T0.symm)^[k]) x)) z := by
              apply Finset.sum_congr rfl; intro z _
              unfold pullLevel
              change h0 (zmodProj m N (((T1.symm)^[k]) z)) * δ1 z = _
              rw [hinv_proj z]; ring
    rw [hshift]
    exact shellIncrement_orthog_pull m g L hm hL hcop hp0 hp1 v_min N (fun x => h0 (((T0.symm)^[k]) x))
  have hmain_sum :
      ∑ y : ZMod (m ^ (N + 1)), h1 y * h1 ((T1^[k]) y) =
      (m : ℝ) * (∑ x : ZMod (m ^ N), h0 x * h0 ((T0^[k]) x)) +
        ∑ y : ZMod (m ^ (N + 1)), δ1 y * δ1 ((T1^[k]) y) := by
    calc
      ∑ y : ZMod (m ^ (N + 1)), h1 y * h1 ((T1^[k]) y)
          = ∑ y : ZMod (m ^ (N + 1)),
              (pullLevel m N h0 y * pullLevel m N h0 ((T1^[k]) y) +
               pullLevel m N h0 y * δ1 ((T1^[k]) y) +
               δ1 y * pullLevel m N h0 ((T1^[k]) y) +
               δ1 y * δ1 ((T1^[k]) y)) := by
            apply Finset.sum_congr rfl; intro y _
            rw [hdecomp y, hdecomp ((T1^[k]) y)]; ring
      _ = (∑ y : ZMod (m ^ (N + 1)), pullLevel m N (fun x => h0 x * h0 ((T0^[k]) x)) y) +
            (∑ y : ZMod (m ^ (N + 1)), pullLevel m N h0 y * δ1 ((T1^[k]) y)) +
            (∑ y : ZMod (m ^ (N + 1)), δ1 y * pullLevel m N h0 ((T1^[k]) y)) +
            (∑ y : ZMod (m ^ (N + 1)), δ1 y * δ1 ((T1^[k]) y)) := by
            simp only [Finset.sum_add_distrib]
            congr 3
            apply Finset.sum_congr rfl; intro y _
            rw [hpull_T y]; rfl
      _ = (m : ℝ) * (∑ x : ZMod (m ^ N), h0 x * h0 ((T0^[k]) x)) +
            ∑ y : ZMod (m ^ (N + 1)), δ1 y * δ1 ((T1^[k]) y) := by
            rw [sum_pullLevel_eq m N hm, hcross1, hcross2]; ring
  unfold lagCorrH
  change ((m ^ (N + 1) : ℕ) : ℝ)⁻¹ * ∑ y : ZMod (m ^ (N + 1)), h1 y * h1 ((T1^[k]) y) =
    ((m ^ N : ℕ) : ℝ)⁻¹ * (∑ x : ZMod (m ^ N), h0 x * h0 ((T0^[k]) x)) +
      ((m ^ (N + 1) : ℕ) : ℝ)⁻¹ * ∑ y : ZMod (m ^ (N + 1)), δ1 y * δ1 ((T1^[k]) y)
  rw [hmain_sum, mul_add]
  congr 1
  have hcast : ((m ^ (N + 1) : ℕ) : ℝ) = (m : ℝ) * ((m ^ N : ℕ) : ℝ) := by push_cast [pow_succ']; ring
  rw [hcast]
  field_simp [hm_ne, hpow_ne]

/-- **Theorem 4.1 (`[KO1]` + `[KJ1A]`): Exact All-Lag Neumann Shell-Ratio Expansion, Exact
Tangent/Secant `C_1(N)` Growth/Decay Thresholds, Exact All-Lag `R_k` Martingale Telescoping,
and Unconditional Asymptotic `T_{g^L}`-Cycle Orthogonality & Equidistribution Reduction**. -/
theorem exact_all_lag_neumann_martingale_telescoping_and_asymptotic_orthogonality
    (m g L : ℕ) [NeZero m] (hm : 2 ≤ m) (hL : 1 ≤ L) (hcop : Nat.Coprime g m)
    (hord : ∀ j₁ j₂ : Fin L, g ^ j₁.val % m = g ^ j₂.val % m → j₁ = j₂)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min : ℕ) :
    let r : ℝ := (1 - p) ^ L
    -- (1) Exact K-step all-lag Neumann error bound on shellL2(N+2) / (Λ * shellL2(N+1))
    (∀ (N K : ℕ),
      0 < shellL2 m g L hcop p v_min (N + 1) →
      |shellL2 m g L hcop p v_min (N + 2) /
          (lamMAdic m p * shellL2 m g L hcop p v_min (N + 1)) -
        (1 + 2 * ∑ k ∈ Finset.Icc 1 K, r ^ k * shellLagCos m g L hcop p v_min (N + 1) k)| ≤
      2 * r ^ (K + 1) / (1 - r)) ∧
    -- (2) Exact tangent/secant C_1(N+1) shell-ratio bounds (forcing > Λ when C_1 > r, < Λ when C_1 < -r!)
    (∀ (N : ℕ),
      0 < shellL2 m g L hcop p v_min (N + 1) →
      1 + (2 * r / (1 - r ^ 2)) * (shellLagCos m g L hcop p v_min (N + 1) 1 - r) ≤
        shellL2 m g L hcop p v_min (N + 2) /
          (lamMAdic m p * shellL2 m g L hcop p v_min (N + 1)) ∧
      shellL2 m g L hcop p v_min (N + 2) /
          (lamMAdic m p * shellL2 m g L hcop p v_min (N + 1)) ≤
        (1 + r ^ 2) / (1 - r ^ 2) +
          (2 * r / (1 - r ^ 2)) * shellLagCos m g L hcop p v_min (N + 1) 1) ∧
    -- (3) Exact all-lag martingale telescoping of E[h_N^2] and R_k(N)
    (∀ (N k : ℕ),
      expSq (iterDensity m g L hcop p v_min N) =
        1 + ∑ j ∈ Finset.Icc 1 N, shellL2 m g L hcop p v_min j ∧
      lagCorrH m g L hcop p v_min N k =
        1 + ∑ j ∈ Finset.Icc 1 N,
          ((m ^ j : ℕ) : ℝ)⁻¹ *
            ∑ y : ZMod (m ^ j),
              shellIncrement m g L hcop p v_min j y *
                shellIncrement m g L hcop p v_min j (((affinePerm m g L j hcop)^[k]) y)) ∧
    -- (4) Unconditional O(1/N) asymptotic orthogonality: |R_k(N)| ≤ B & E[h_N^2] ≥ c N ⇒ |ρ_k(N)| ≤ B / (c N)
    (∀ (N k : ℕ) (B c : ℝ),
      1 ≤ N → 0 < c →
      |lagCorrH m g L hcop p v_min N k| ≤ B →
      c * (N : ℝ) ≤ expSq (iterDensity m g L hcop p v_min N) →
      |orthRatio m g L hcop p v_min N k| ≤ B / (c * (N : ℝ))) ∧
    -- (5) Unconditional weak-* equidistribution ⇒ critical shell-ratio limit = 1!
    ((∀ N : ℕ, 0 < shellL2 m g L hcop p v_min (N + 1)) →
      (∀ k : ℕ, 1 ≤ k →
        Filter.Tendsto
          (fun N : ℕ => shellLagCos m g L hcop p v_min (N + 1) k)
          Filter.atTop (nhds 0)) →
      Filter.Tendsto
        (fun N : ℕ =>
          shellL2 m g L hcop p v_min (N + 2) /
            (lamMAdic m p * shellL2 m g L hcop p v_min (N + 1)))
        Filter.atTop (nhds 1)) := by
  intro r
  have hr0 : 0 ≤ r := pow_nonneg (by linarith) L
  have hr1 : r < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
  have hr_abs : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
  have h1mr : 0 < 1 - r := by linarith
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
  have hlam_pos : 0 < lamMAdic m p := by
    unfold lamMAdic
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2mp : 0 < 2 - p := by linarith
    positivity
  have hshell_eq_P : ∀ (N : ℕ),
      shellL2 m g L hcop p v_min (N + 2) =
        lamMAdic m p * (((m ^ (N + 1) : ℕ) : ℝ)⁻¹ *
          ∑ y : ZMod (m ^ (N + 1)),
            shellIncrement m g L hcop p v_min (N + 1) y *
              permPoisson (affinePerm m g L (N + 1) hcop) r
                (shellIncrement m g L hcop p v_min (N + 1)) y) := by
    intro N
    set δ := shellIncrement m g L hcop p v_min (N + 1)
    have hgram := (exact_polar_gram_poisson_operator_and_sv_enclosure
      m g L hm hL hcop hord hp0 hp1 v_min (N + 1)).2.1 δ δ
    have hlift_sq :
        ∑ u : ZMod (m ^ (N + 2)), (shellIncrement m g L hcop p v_min (N + 2) u) ^ 2 =
        ∑ u : ZMod (m ^ (N + 2)), liftOp m g L hcop p v_min (N + 1) δ u *
          liftOp m g L hcop p v_min (N + 1) δ u := by
      apply Finset.sum_congr rfl; intro u _
      rw [shellIncrement_lift m g L hm hL hcop hp0 hp1 v_min N u, sq]
    unfold shellL2 expSq
    rw [hlift_sq]
    have hcast : ((m ^ (N + 2) : ℕ) : ℝ) = (m : ℝ) * ((m ^ (N + 1) : ℕ) : ℝ) := by
      push_cast [pow_succ']; ring
    rw [hcast, mul_inv, mul_comm (m : ℝ)⁻¹]
    calc
      ((m ^ (N + 1) : ℕ) : ℝ)⁻¹ * (m : ℝ)⁻¹ *
          ∑ u : ZMod (m ^ (N + 2)), liftOp m g L hcop p v_min (N + 1) δ u *
            liftOp m g L hcop p v_min (N + 1) δ u
          = ((m ^ (N + 1) : ℕ) : ℝ)⁻¹ *
              ((m : ℝ)⁻¹ * ∑ u : ZMod (m ^ (N + 2)), liftOp m g L hcop p v_min (N + 1) δ u *
                liftOp m g L hcop p v_min (N + 1) δ u) := by ring
      _ = ((m ^ (N + 1) : ℕ) : ℝ)⁻¹ *
            (lamMAdic m p * ∑ y : ZMod (m ^ (N + 1)), δ y * permPoisson (affinePerm m g L (N + 1) hcop) r δ y) := by
            rw [hgram]
      _ = lamMAdic m p * (((m ^ (N + 1) : ℕ) : ℝ)⁻¹ *
            ∑ y : ZMod (m ^ (N + 1)), δ y * permPoisson (affinePerm m g L (N + 1) hcop) r δ y) := by ring
  have hpart1 : ∀ (N K : ℕ),
      0 < shellL2 m g L hcop p v_min (N + 1) →
      |shellL2 m g L hcop p v_min (N + 2) /
          (lamMAdic m p * shellL2 m g L hcop p v_min (N + 1)) -
        (1 + 2 * ∑ k ∈ Finset.Icc 1 K, r ^ k * shellLagCos m g L hcop p v_min (N + 1) k)| ≤
      2 * r ^ (K + 1) / (1 - r) := by
    intro N K hsh_pos
    set δ := shellIncrement m g L hcop p v_min (N + 1)
    set S := ∑ y : ZMod (m ^ (N + 1)), (δ y) ^ 2
    have hpow_pos : (0 : ℝ) < ((m ^ (N + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (by omega) _)
    have hpow_ne : ((m ^ (N + 1) : ℕ) : ℝ) ≠ 0 := ne_of_gt hpow_pos
    have hS_pos : 0 < S := by
      have hsh_def : shellL2 m g L hcop p v_min (N + 1) = ((m ^ (N + 1) : ℕ) : ℝ)⁻¹ * S := rfl
      rw [hsh_def] at hsh_pos
      exact (mul_pos_iff_of_pos_left (inv_pos.mpr hpow_pos)).mp hsh_pos
    have hrat_eq :
        shellL2 m g L hcop p v_min (N + 2) /
          (lamMAdic m p * shellL2 m g L hcop p v_min (N + 1)) =
        (∑ y : ZMod (m ^ (N + 1)), δ y * permPoisson (affinePerm m g L (N + 1) hcop) r δ y) / S := by
      rw [hshell_eq_P N]
      change lamMAdic m p * (((m ^ (N + 1) : ℕ) : ℝ)⁻¹ *
          ∑ y : ZMod (m ^ (N + 1)), δ y * permPoisson (affinePerm m g L (N + 1) hcop) r δ y) /
        (lamMAdic m p * (((m ^ (N + 1) : ℕ) : ℝ)⁻¹ * S)) = _
      have hlam_ne : lamMAdic m p ≠ 0 := ne_of_gt hlam_pos
      have hS_ne : S ≠ 0 := ne_of_gt hS_pos
      field_simp [hlam_ne, hpow_ne, hS_ne]
    have hCk_eq : ∀ k : ℕ, shellLagCos m g L hcop p v_min (N + 1) k =
        (∑ y : ZMod (m ^ (N + 1)), δ y * δ (((affinePerm m g L (N + 1) hcop)^[k]) y)) / S := by
      intro k
      unfold shellLagCos shellL2 expSq
      change (((m ^ (N + 1) : ℕ) : ℝ)⁻¹ *
          ∑ y : ZMod (m ^ (N + 1)), δ y * δ (((affinePerm m g L (N + 1) hcop)^[k]) y)) /
        (((m ^ (N + 1) : ℕ) : ℝ)⁻¹ * S) = _
      have hS_ne : S ≠ 0 := ne_of_gt hS_pos
      field_simp [hpow_ne, hS_ne]
    rw [hrat_eq]
    simp_rw [hCk_eq]
    have hcomb :
        (∑ y : ZMod (m ^ (N + 1)), δ y * permPoisson (affinePerm m g L (N + 1) hcop) r δ y) / S -
          (1 + 2 * ∑ k ∈ Finset.Icc 1 K,
            r ^ k * ((∑ y : ZMod (m ^ (N + 1)), δ y * δ (((affinePerm m g L (N + 1) hcop)^[k]) y)) / S)) =
        ((∑ y : ZMod (m ^ (N + 1)), δ y * permPoisson (affinePerm m g L (N + 1) hcop) r δ y) -
          (S + 2 * ∑ k ∈ Finset.Icc 1 K,
            r ^ k * ∑ y : ZMod (m ^ (N + 1)), δ y * δ (((affinePerm m g L (N + 1) hcop)^[k]) y))) / S := by
      have hsum_div :
          ∑ k ∈ Finset.Icc 1 K,
            r ^ k * ((∑ y : ZMod (m ^ (N + 1)), δ y * δ (((affinePerm m g L (N + 1) hcop)^[k]) y)) / S) =
          (∑ k ∈ Finset.Icc 1 K,
            r ^ k * ∑ y : ZMod (m ^ (N + 1)), δ y * δ (((affinePerm m g L (N + 1) hcop)^[k]) y)) / S := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl; intro k _; ring
      rw [hsum_div]
      have hS_ne : S ≠ 0 := ne_of_gt hS_pos
      field_simp [hS_ne]
    rw [hcomb, abs_div, abs_of_pos hS_pos, div_le_iff₀ hS_pos]
    exact permPoisson_neumann_error (affinePerm m g L (N + 1) hcop) hr0 hr1 δ K
  refine ⟨hpart1, ?_, ?_, ?_, ?_⟩
  · intro N hsh_pos
    set δ := shellIncrement m g L hcop p v_min (N + 1)
    set S := ∑ y : ZMod (m ^ (N + 1)), (δ y) ^ 2
    have hpow_pos : (0 : ℝ) < ((m ^ (N + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (by omega) _)
    have hpow_ne : ((m ^ (N + 1) : ℕ) : ℝ) ≠ 0 := ne_of_gt hpow_pos
    have hS_pos : 0 < S := by
      have hsh_def : shellL2 m g L hcop p v_min (N + 1) = ((m ^ (N + 1) : ℕ) : ℝ)⁻¹ * S := rfl
      rw [hsh_def] at hsh_pos
      exact (mul_pos_iff_of_pos_left (inv_pos.mpr hpow_pos)).mp hsh_pos
    have hS_ne : S ≠ 0 := ne_of_gt hS_pos
    have hlam_ne : lamMAdic m p ≠ 0 := ne_of_gt hlam_pos
    have hrat_eq :
        shellL2 m g L hcop p v_min (N + 2) /
          (lamMAdic m p * shellL2 m g L hcop p v_min (N + 1)) =
        (∑ y : ZMod (m ^ (N + 1)), δ y * permPoisson (affinePerm m g L (N + 1) hcop) r δ y) / S := by
      rw [hshell_eq_P N]
      change lamMAdic m p * (((m ^ (N + 1) : ℕ) : ℝ)⁻¹ *
          ∑ y : ZMod (m ^ (N + 1)), δ y * permPoisson (affinePerm m g L (N + 1) hcop) r δ y) /
        (lamMAdic m p * (((m ^ (N + 1) : ℕ) : ℝ)⁻¹ * S)) = _
      field_simp [hlam_ne, hpow_ne, hS_ne]
    have hC1_eq : shellLagCos m g L hcop p v_min (N + 1) 1 =
        (∑ y : ZMod (m ^ (N + 1)), δ y * δ (affinePerm m g L (N + 1) hcop y)) / S := by
      unfold shellLagCos shellL2 expSq
      change (((m ^ (N + 1) : ℕ) : ℝ)⁻¹ *
        ∑ y : ZMod (m ^ (N + 1)), δ y * δ (affinePerm m g L (N + 1) hcop y)) /
        (((m ^ (N + 1) : ℕ) : ℝ)⁻¹ * S) = _
      field_simp [hpow_ne, hS_ne]
    have hts := permPoisson_tangent_secant_quad (affinePerm m g L (N + 1) hcop) hr0 hr1 δ
    rw [hrat_eq, hC1_eq]
    constructor
    · rw [le_div_iff₀ hS_pos]
      have hsimp : (1 + (2 * r / (1 - r ^ 2)) *
          ((∑ y : ZMod (m ^ (N + 1)), δ y * δ (affinePerm m g L (N + 1) hcop y)) / S - r)) * S =
          (1 - 2 * r ^ 2 / (1 - r ^ 2)) * S +
            (2 * r / (1 - r ^ 2)) * ∑ y : ZMod (m ^ (N + 1)), δ y * δ (affinePerm m g L (N + 1) hcop y) := by
        field_simp [hS_ne, ne_of_gt h1mr2]; ring
      rw [hsimp]
      exact hts.1
    · rw [div_le_iff₀ hS_pos]
      have hsimp : ((1 + r ^ 2) / (1 - r ^ 2) +
          (2 * r / (1 - r ^ 2)) *
            ((∑ y : ZMod (m ^ (N + 1)), δ y * δ (affinePerm m g L (N + 1) hcop y)) / S)) * S =
          ((1 + r ^ 2) / (1 - r ^ 2)) * S +
            (2 * r / (1 - r ^ 2)) * ∑ y : ZMod (m ^ (N + 1)), δ y * δ (affinePerm m g L (N + 1) hcop y) := by
        field_simp [hS_ne, ne_of_gt h1mr2]
      rw [hsimp]
      exact hts.2
  · intro N k
    constructor
    · induction N with
      | zero =>
        have hcard : (Finset.univ : Finset (ZMod (m ^ 0))).card = 1 := by
          rw [Finset.card_univ, ZMod.card, pow_zero]
        have hIcc : Finset.Icc 1 0 = ∅ := by decide
        unfold expSq iterDensity
        rw [hIcc, Finset.sum_empty, add_zero]
        simp only [one_pow, Finset.sum_const, hcard, one_nsmul, pow_zero, Nat.cast_one, inv_one, mul_one]
      | succ N ih =>
        have hstep := (exact_martingale_shell_lifting_and_multiplicative_poisson_product
          m g L hm hL hcop hord hp0 hp1 v_min).2.1 N
        rw [hstep, ih]
        have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        ring
    · induction N with
      | zero =>
        have hcard : (Finset.univ : Finset (ZMod (m ^ 0))).card = 1 := by
          rw [Finset.card_univ, ZMod.card, pow_zero]
        have hIcc : Finset.Icc 1 0 = ∅ := by decide
        unfold lagCorrH iterDensity
        rw [hIcc, Finset.sum_empty, add_zero]
        simp only [mul_one, Finset.sum_const, hcard, one_nsmul, pow_zero, Nat.cast_one, inv_one]
      | succ N ih =>
        have hstep := lagCorrH_step m g L hm hL hcop hp0 hp1 v_min N k
        rw [hstep, ih]
        have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        ring
  · intro N k B c hN hc hR hE
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcN_pos : 0 < c * (N : ℝ) := mul_pos hc hN_pos
    have hE_pos : 0 < expSq (iterDensity m g L hcop p v_min N) := lt_of_lt_of_le hcN_pos hE
    unfold orthRatio
    rw [abs_div, abs_of_pos hE_pos]
    calc
      |lagCorrH m g L hcop p v_min N k| / expSq (iterDensity m g L hcop p v_min N)
          ≤ B / expSq (iterDensity m g L hcop p v_min N) :=
            div_le_div_of_nonneg_right hR (le_of_lt hE_pos)
      _ ≤ B / (c * (N : ℝ)) := by
            have hB_nn : 0 ≤ B := le_trans (abs_nonneg _) hR
            exact div_le_div_of_nonneg_left hB_nn hcN_pos hE
  · intro hsh_pos hCk
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htend_r : Filter.Tendsto (fun K : ℕ => 2 * r ^ (K + 1) / (1 - r)) Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun K : ℕ => r ^ (K + 1)) Filter.atTop (nhds 0) := by
        have hbase := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
        have hmul : Filter.Tendsto (fun K : ℕ => r * r ^ K) Filter.atTop (nhds (r * 0)) :=
          tendsto_const_nhds.mul hbase
        simpa [pow_succ'] using hmul
      have hscaled : Filter.Tendsto (fun K : ℕ => (2 / (1 - r)) * r ^ (K + 1)) Filter.atTop (nhds ((2 / (1 - r)) * 0)) :=
        tendsto_const_nhds.mul h0
      simpa [mul_div_assoc, mul_comm, mul_left_comm] using hscaled
    rcases (Metric.tendsto_atTop.mp htend_r) (ε / 2) (by linarith) with ⟨K, hK⟩
    have hK_bd : 2 * r ^ (K + 1) / (1 - r) < ε / 2 := by
      have h := hK K le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      exact h
    have hfin_tend : Filter.Tendsto
        (fun N : ℕ => 2 * ∑ k ∈ Finset.Icc 1 K, r ^ k * shellLagCos m g L hcop p v_min (N + 1) k)
        Filter.atTop (nhds 0) := by
      have hsum : Filter.Tendsto
          (fun N : ℕ => ∑ k ∈ Finset.Icc 1 K, r ^ k * shellLagCos m g L hcop p v_min (N + 1) k)
          Filter.atTop (nhds 0) := by
        have hgen : ∀ s : Finset ℕ, (∀ k ∈ s, 1 ≤ k) →
            Filter.Tendsto
              (fun N : ℕ => ∑ k ∈ s, r ^ k * shellLagCos m g L hcop p v_min (N + 1) k)
              Filter.atTop (nhds 0) := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            intro _
            simp
          | @insert a s ha ih =>
            intro hmem
            have ha1 : 1 ≤ a := hmem a (Finset.mem_insert_self a s)
            have hs1 : ∀ k ∈ s, 1 ≤ k := fun k hk => hmem k (Finset.mem_insert_of_mem hk)
            have h1 : Filter.Tendsto (fun N : ℕ => r ^ a * shellLagCos m g L hcop p v_min (N + 1) a)
                Filter.atTop (nhds 0) := by
              simpa using (tendsto_const_nhds (x := r ^ a)).mul (hCk a ha1)
            have h2 := ih hs1
            have hadd : Filter.Tendsto
                (fun N : ℕ => r ^ a * shellLagCos m g L hcop p v_min (N + 1) a +
                  ∑ k ∈ s, r ^ k * shellLagCos m g L hcop p v_min (N + 1) k)
                Filter.atTop (nhds (0 + 0)) := h1.add h2
            simpa [Finset.sum_insert ha] using hadd
        exact hgen (Finset.Icc 1 K) (fun k hk => (Finset.mem_Icc.mp hk).1)
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hsum
    rcases (Metric.tendsto_atTop.mp hfin_tend) (ε / 2) (by linarith) with ⟨N0, hN0⟩
    refine ⟨N0, fun N hN => ?_⟩
    rw [Real.dist_eq]
    have hneu := hpart1 N K (hsh_pos N)
    have hfin := hN0 N hN
    rw [Real.dist_eq, sub_zero] at hfin
    set X := shellL2 m g L hcop p v_min (N + 2) /
      (lamMAdic m p * shellL2 m g L hcop p v_min (N + 1))
    set Y := 2 * ∑ k ∈ Finset.Icc 1 K, r ^ k * shellLagCos m g L hcop p v_min (N + 1) k
    have htri : |X - 1| ≤ |X - (1 + Y)| + |Y| := by
      have h1 : X - 1 = (X - (1 + Y)) + Y := by ring
      rw [h1]; exact abs_add_le _ _
    linarith

/-!
## Section 5: Master Capstone — Phase 25 Pillar 1 Wave 18
-/

/-- **Master Capstone (`Phase 25 Pillar 1 Wave 18`)**: Unites the Exact Polar/Gram–Poisson
Operator Theorem (`[KP1A]`), Exact Martingale Shell Lifting & Multiplicative Poisson Product,
Exact Bridge to Tao's `Collatz.LogDensity.syrMeasure`, Controlled `(5, 2)` vs `(5, 3)` `L = 4`
Causal Collision Theorem (`[KP1B]`), Formal Barrier #22 Rearrangement-Invariant Blindness &
Quantitative `S^1` Poisson–TV / Peak-Cone Equivalence (`[KN1]` + `[KM1]`), and Exact All-Lag
Neumann Expansion, Martingale `R_k` Telescoping, & Asymptotic `T_{g^L}`-Cycle Orthogonality
Reduction (`[KO1]` + `[KJ1A]`). -/
theorem wall_one_polar_gram_poisson_shell_product_causal_control_barrier_twenty_two_and_asymptotic_orthogonality_master :
    -- (1) Exact Polar/Gram-Poisson Operator Theorem & SV enclosure for ALL (m, g, L, p, v_min, N)
    (∀ (m g L : ℕ) [NeZero m], 2 ≤ m → 1 ≤ L → (hcop : Nat.Coprime g m) →
      (∀ j₁ j₂ : Fin L, g ^ j₁.val % m = g ^ j₂.val % m → j₁ = j₂) →
      ∀ {p : ℝ}, 0 < p → p < 1 → ∀ (v_min N : ℕ) (f f' : ZMod (m ^ N) → ℝ),
        (m : ℝ)⁻¹ * ∑ u : ZMod (m ^ (N + 1)),
            liftOp m g L hcop p v_min N f u * liftOp m g L hcop p v_min N f' u =
          lamMAdic m p *
            ∑ y : ZMod (m ^ N),
              f y * permPoisson (affinePerm m g L N hcop) ((1 - p) ^ L) f' y) ∧
    -- (2) Exact Bridge to Tao's actual Collatz.LogDensity.syrMeasure
    (∃ hcop32 : Nat.Coprime 2 3,
      ∀ (N : ℕ) (u : ZMod (3 ^ N)),
        iterDensity 3 2 2 hcop32 (1 / 2 : ℝ) 1 N u = (3 : ℝ) ^ N * syrMeasure N u) ∧
    -- (3) Controlled (5, 2) vs (5, 3) L=4 causal collision separation
    ((∀ v_min V : ℕ, 1 ≤ V → genBoxLqTrunc 5 3 v_min 4 V (1 / 3 : ℝ) 2 < 1) ∧
      (∀ v_min V : ℕ, 1 ≤ v_min → 1 ≤ V → genBoxLqTrunc 5 2 v_min 4 V (1 / 3 : ℝ) 2 < 1) ∧
      (∃ V0 : ℕ, 6 ≤ V0 ∧ ∀ V : ℕ, V0 ≤ V → 1 < genBoxLqTrunc 5 2 0 4 V (1 / 3 : ℝ) 2)) ∧
    -- (4) Formal Barrier #22 at Collatz r = 1/4 + Poisson-TV (16/15) bound
    ((∀ δ : ℝ, 0 < δ → δ < 1 →
        ∃ M0 : ℕ, 2 ≤ M0 ∧ ∀ m : ℕ, M0 ≤ m →
          ∃ (p_plus p_minus : Fin (4 * m) → ℝ) (σ : Equiv.Perm (Fin (4 * m))),
            (∀ k, 0 ≤ p_plus k) ∧ (∑ k, p_plus k = 1) ∧
            (p_minus = fun k => p_plus (σ k)) ∧
            discreteIPR p_plus = 1 + δ ^ 2 ∧
            shannonDeficit p_plus ≤ δ ^ 2 ∧
            1 < spectralPoissonAvg (1 / 4 : ℝ) p_plus ∧
            spectralPoissonAvg (1 / 4 : ℝ) p_minus < 1) ∧
      (∀ (n : ℕ) [NeZero n] (p : Fin n → ℝ), (∑ k : Fin n, p k = 1) →
        |spectralPoissonAvg (1 / 4 : ℝ) p - (1 + (1 / 4 : ℝ) ^ n) / (1 - (1 / 4 : ℝ) ^ n)| ≤
          (16 / 15 : ℝ) * tvUnif p)) ∧
    -- (5) Unconditional weak-* equidistribution ⇒ critical shell-ratio limit = 1 for Tao's (3, 2, 1/2)
    (∃ hcop32 : Nat.Coprime 2 3,
      (∀ N : ℕ, 0 < shellL2 3 2 2 hcop32 (1 / 2 : ℝ) 1 (N + 1)) →
        (∀ k : ℕ, 1 ≤ k →
          Filter.Tendsto
            (fun N : ℕ => shellLagCos 3 2 2 hcop32 (1 / 2 : ℝ) 1 (N + 1) k)
            Filter.atTop (nhds 0)) →
        Filter.Tendsto
          (fun N : ℕ =>
            shellL2 3 2 2 hcop32 (1 / 2 : ℝ) 1 (N + 2) /
              shellL2 3 2 2 hcop32 (1 / 2 : ℝ) 1 (N + 1))
          Filter.atTop (nhds 1)) := by
  have hcop32 : Nat.Coprime 2 3 := by decide
  have hord32 : ∀ j₁ j₂ : Fin 2, 2 ^ j₁.val % 3 = 2 ^ j₂.val % 3 → j₁ = j₂ := by
    intro j₁ j₂ h; fin_cases j₁ <;> fin_cases j₂ <;> simp_all
  have hlam3 : lamMAdic 3 (1 / 2 : ℝ) = 1 := by unfold lamMAdic; norm_num
  refine ⟨?_, ⟨hcop32, tao_syrMeasure_exact_polar_gram_bridge.1⟩, ?_, ?_, ?_⟩
  · intro m g L _ hm hL hcop hord p hp0 hp1 v_min N f f'
    exact (exact_polar_gram_poisson_operator_and_sv_enclosure
      m g L hm hL hcop hord hp0 hp1 v_min N).2.1 f f'
  · have hc := controlled_five_two_vs_five_three_causal_collision_theorem
    exact ⟨hc.2.1, hc.2.2.1, hc.2.2.2⟩
  · constructor
    · intro δ hδ0 hδ1
      rcases (barrier_twenty_two_rearrangement_invariant_blindness_and_reversal
        (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).1 δ hδ0 hδ1 with ⟨M0, hM0, h⟩
      refine ⟨M0, hM0, fun m hm => ?_⟩
      rcases h m hm with ⟨pp, pm, σ, hpp_nn, hpp_sum, _, _, hperm, _, hipr, hsh, hgt, hlt⟩
      exact ⟨pp, pm, σ, hpp_nn, hpp_sum, hperm, hipr, hsh, hgt, hlt⟩
    · intro n _ p hp_sum
      have htv := (s1_poisson_tv_and_peak_cone_equivalence (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).2.1
        n p hp_sum
      have hcoef : 4 * (1 / 4 : ℝ) / (1 - (1 / 4 : ℝ) ^ 2) = 16 / 15 := by norm_num
      rwa [hcoef] at htv
  · refine ⟨hcop32, fun hsh_pos hCk => ?_⟩
    have hlim := (exact_all_lag_neumann_martingale_telescoping_and_asymptotic_orthogonality
      3 2 2 (by decide) (by decide) hcop32 hord32 (by norm_num) (by norm_num) 1).2.2.2.2 hsh_pos hCk
    simpa only [hlam3, one_mul] using hlim

end WallOneExactPolarGramPoissonOperatorShellProductCausalControlAndBarrierTwentyTwo

end


