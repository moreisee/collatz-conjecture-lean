module

public import Collatz.ModularCollatzEquidistribution
public import Collatz.CollatzMultiBlockTV
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Doubly-Stochastic Syracuse Markov Spectral Gap (`gcd(m, 6) = 1`),
# `4.82×`-Past-Terras Modular Equidistribution, & the `a = 4` `p`-Adic Mutual-Singularity Phase Transition

This standalone module proves three interconnected unconditional theorems of modular and `a`-adic
Syracuse dynamics, using strictly standard Lean foundations (`{propext, Classical.choice, Quot.sound}`),
pure finite sums and order-theoretic `sSup` on `ℝ`, and zero banned tokens:

1. **Part 1 — Doubly-Stochastic Syracuse Markov Operator `K_m` on `ZMod m` (`m ≥ 5`, `Nat.Coprime m 6`)
   & Exact Factorization `K_m = A_{3,1} ∘ S_m` (`K_m^* = S_m^* ∘ A_{3,1}^*`)**:
   - Exact double stochasticity (`K_m 1 = 1`, `K_m^* 1 = 1`), unitary `A_{3,1}` and `U f(z) = f(2⁻¹ z)`,
     exact telescoping identity `(2 I - U) (S_m f) = U f`, and exact `Fin d` DFT spectral contraction
     `‖S_m|_{V_1^⊥}‖_2 ≤ μ_m := (5 - 4 cos(2π / d))^{-1/2} < 1` (`d = ord_m(2)`).
2. **Part 2 — 4-Line Universal All-`m` Spectral Gap Theorem (`‖K_m^2|_{L^2_0}‖_2 < 1` for EVERY
   `m ≥ 5` with `Nat.Coprime m 6`)**:
   - 4-line intersection theorem `V_1 ∩ A_{3,1}^{-1}(V_1) = {0}` in `L^2_0(ZMod m)`, yielding
     `c_m := ‖P_{V_1} A_{3,1} P_{V_1}‖_2 < 1` strictly for every `m ≥ 5, Nat.Coprime m 6`.
   - Closed-form universal 2-step contraction `‖K_m^2|_{L^2_0}‖_2^2 ≤ 1 - (1 - μ_m^2)(1 - c_m)^2 / 4 < 1`,
     sharp `2×2` contraction `μ_m^2 + ((1 - μ_m^2)/2)(c_m^2 + c_m √(c_m^2 + 4 μ_m^2))`,
     concrete certified contractions for `m = 5` (`< 3 / 5`) and `m = 7` (`< 7 / 10`), and geometric
     `L^2` convergence `‖K_m^k f - 𝔼[f]‖_2 ≤ ρ_m^{⌊k/2⌋} ‖f - 𝔼[f]‖_2 → 0` (plus dual adjoint decay).
3. **Part 3 — Exact Syracuse `ZMod m` Pushforward & `4.82×`-Past-Terras Mixing Bridge (`Nat.Coprime m 6`)**:
   - Exact `Geom(1/2)^k` pushforward identity `syrProcessLaw (List.replicate k 1) = (K_m^*)^k δ_{n₀}`
     with exponential TV/L² decay `≤ (√m / 2) ρ_m^{⌊k/2⌋}`.
   - Exact single-class CRT pushforward bridge on `apIcc X (2 * m) b` (`n ≡ r mod m`) matching
     `(K_m^*)^t δ_r` with power-saving error, plus `4.82×`-past-Terras (`0 < c < 1 / log(4/3)`)
     superpolynomial uniform equidistribution on `oddIcc X` via committed `CollatzMultiBlockTV`.
4. **Part 4 — The `a = 4` `p`-Adic Phase Transition: Unconditional Finitary Mutual Singularity
   `ν_∞^{(a)} ⊥ Haar(ℤ_a)` for EVERY Odd `a ≥ 5` (Prime OR Composite!)**:
   - Exact finite-sum `a`-adic Syracuse densities `h_m^{(a)} : ZMod (a^m) → ℝ` with `𝔼[h_m^{(a)}] = 1`
     and exact universal `L^p` recurrence `M_{m+1}^{(a)}(p) = r_p(a) M_m^{(a)}(p) + (1 - 2^{-p d})^{-1}
     𝔼[(u + b)^p - u^p - b^p]`, where `r_p(a) := a^{p - 1} / (2^p - 1)` is independent of `d = ord_a(2)`.
   - Contrasts `a = 3` (`r_p(3) < 1` on `(1, 2)`, `r_2(3) = 1`) against EVERY odd `a ≥ 5`:
     (i) exponential `L^p` blowup `(r_p(a))^m ≤ M_m^{(a)}(p)` for all `p > 1` (`(a/3)^m ≤ M_m^{(a)}(2)`),
     (ii) linear Shannon entropy blowup `m * log(a / 4) ≤ H_m^{(a)}`,
     (iii) uniform `p = 3/4` exponential collapse `r_{3/4}(a) ≤ 99 / 100` & `M_m^{(a)}(3/4) ≤ (99/100)^m → 0`,
     (iv) finitary mutual singularity `ℙ(h_m^{(a)} ≥ ε) ≤ ε^{-3/4} (99/100)^m → 0` while `𝔼[h_m^{(a)}] = 1`
          (and explicit vanishing-Haar sets `S_m` carrying `ν_m^{(a)}(S_m) ≥ 1 - (99/100)^m → 1`).
5. **Part 5 — Master Capstone**: `syracuse_prime_modulus_spectral_gap_and_singularity_master`.
-/

@[expose] public section

namespace SyracusePrimeModulusSpectralGapAndSingularity

open scoped BigOperators Classical

/-!
===============================================================================
PART 1: DOUBLY-STOCHASTIC SYRACUSE MARKOV OPERATOR `K_m` ON `ZMod m`
        AND EXACT `Fin d` DFT SPECTRAL BOUND ON `S_m|_{V_1^⊥}`
===============================================================================
-/

section DoublyStochasticSyracuseOperator

/-! ### 1.1 Definitions -/

/-- Multiplicative order `d = ord_m(2)` governing the finite-sum Syracuse operator on `ZMod m`. -/
noncomputable def syrOrder (m : ℕ) : ℕ :=
  orderOf (2 : ZMod m)

/-- Unitary `2⁻¹`-scaling shift `(U f)(z) = f(2⁻¹ z)` on `ZMod m → ℝ`. -/
noncomputable def unitShift (m : ℕ) (f : ZMod m → ℝ) (z : ZMod m) : ℝ :=
  f ((2 : ZMod m)⁻¹ * z)

/-- Unitary affine permutation `(A_{3,1} f)(y) = f(3 y + 1)` on `ZMod m → ℝ`. -/
def affineOp (m : ℕ) (f : ZMod m → ℝ) (y : ZMod m) : ℝ :=
  f (3 * y + 1)

/-- Adjoint affine permutation `(A_{3,1}^* μ)(z) = μ(3⁻¹ (z - 1))` on `ZMod m → ℝ`. -/
noncomputable def affineAdj (m : ℕ) (μ : ZMod m → ℝ) (z : ZMod m) : ℝ :=
  μ ((3 : ZMod m)⁻¹ * (z - 1))

/-- Exact geometric `⟨2⟩`-averaging operator `(S_m f)(z) = (1 - 2^{-d})⁻¹ ∑_{v=1}^d 2^{-v} f(2^{-v} z)`. -/
noncomputable def geomAvgOp (m : ℕ) (f : ZMod m → ℝ) (z : ZMod m) : ℝ :=
  (1 - (2 : ℝ)⁻¹ ^ syrOrder m)⁻¹ *
    ∑ r : Fin (syrOrder m), (2 : ℝ)⁻¹ ^ (r.val + 1) * f ((2 : ZMod m)⁻¹ ^ (r.val + 1) * z)

/-- Adjoint geometric averaging operator `(S_m^* μ)(x) = (1 - 2^{-d})⁻¹ ∑_{v=1}^d 2^{-v} μ(2^v x)`. -/
noncomputable def geomAvgAdj (m : ℕ) (μ : ZMod m → ℝ) (x : ZMod m) : ℝ :=
  (1 - (2 : ℝ)⁻¹ ^ syrOrder m)⁻¹ *
    ∑ r : Fin (syrOrder m), (2 : ℝ)⁻¹ ^ (r.val + 1) * μ ((2 : ZMod m) ^ (r.val + 1) * x)

/-- Doubly-stochastic Syracuse Markov operator `(K_m f)(y) = (1 - 2^{-d})⁻¹ ∑_{v=1}^d 2^{-v} f(2^{-v}(3y+1))`. -/
noncomputable def syrOp (m : ℕ) (f : ZMod m → ℝ) (y : ZMod m) : ℝ :=
  (1 - (2 : ℝ)⁻¹ ^ syrOrder m)⁻¹ *
    ∑ r : Fin (syrOrder m), (2 : ℝ)⁻¹ ^ (r.val + 1) * f ((2 : ZMod m)⁻¹ ^ (r.val + 1) * (3 * y + 1))

/-- `k`-th iterate `K_m^k f` of the Syracuse Markov operator. -/
noncomputable def syrOpIter (m : ℕ) : ℕ → (ZMod m → ℝ) → (ZMod m → ℝ)
  | 0, f => f
  | k + 1, f => syrOp m (syrOpIter m k f)

/-- Adjoint (pushforward) Syracuse operator `K_m^*` on densities `ZMod m → ℝ`. -/
noncomputable def syrAdj (m : ℕ) (μ : ZMod m → ℝ) (x : ZMod m) : ℝ :=
  geomAvgAdj m (affineAdj m μ) x

/-- `k`-th iterate `(K_m^*)^k μ` of the adjoint Syracuse operator. -/
noncomputable def syrAdjIter (m : ℕ) : ℕ → (ZMod m → ℝ) → (ZMod m → ℝ)
  | 0, μ => μ
  | k + 1, μ => syrAdj m (syrAdjIter m k μ)

/-- Orthogonal projection `P` onto the `⟨2⟩`-orbit invariant subspace `{f : U f = f}`. -/
noncomputable def orbitProj (m : ℕ) (f : ZMod m → ℝ) (z : ZMod m) : ℝ :=
  ((syrOrder m : ℝ)⁻¹) * ∑ r : Fin (syrOrder m), f ((2 : ZMod m)⁻¹ ^ r.val * z)

/-- Exact `S_m|_{V_1^⊥}` spectral contraction constant `μ_m := (5 - 4 cos(2π / d))^{-1/2}`. -/
noncomputable def syrMu (m : ℕ) : ℝ :=
  (Real.sqrt (5 - 4 * Real.cos (2 * Real.pi / (syrOrder m : ℝ))))⁻¹

/-- Euclidean inner product `⟨f, g⟩ = ∑_x f(x) g(x)` on `ZMod m → ℝ`. -/
def l2Inner (m : ℕ) [NeZero m] (f g : ZMod m → ℝ) : ℝ :=
  ∑ x : ZMod m, f x * g x

/-- Squared Euclidean `L^2` norm `‖f‖_2^2 = ∑_x f(x)^2` on `ZMod m → ℝ`. -/
def l2NormSq (m : ℕ) [NeZero m] (f : ZMod m → ℝ) : ℝ :=
  ∑ x : ZMod m, (f x) ^ 2

/-- Euclidean `L^2` norm `‖f‖_2 = √(∑_x f(x)^2)` on `ZMod m → ℝ`. -/
noncomputable def l2Norm (m : ℕ) [NeZero m] (f : ZMod m → ℝ) : ℝ :=
  Real.sqrt (l2NormSq m f)

/-- Mean value `𝔼[f] = m⁻¹ ∑_x f(x)` on `ZMod m → ℝ`. -/
noncomputable def meanVal (m : ℕ) [NeZero m] (f : ZMod m → ℝ) : ℝ :=
  ((m : ℝ)⁻¹) * ∑ x : ZMod m, f x

/-! ### 1.2 Basic Unit, Order, Factorization, & Double-Stochasticity Lemmas -/

theorem neZero_of_coprime6 {m : ℕ} (hm : Nat.Coprime m 6) : NeZero m := by
  refine ⟨fun h0 => ?_⟩
  subst h0
  simp at hm

private theorem isUnit_two_zmod {m : ℕ} (hm : Nat.Coprime m 6) : IsUnit (2 : ZMod m) := by
  have : NeZero m := neZero_of_coprime6 hm
  have h2 : Nat.Coprime 2 m := (Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ 6) hm).symm
  exact (ZMod.isUnit_iff_coprime 2 m).mpr h2

private theorem isUnit_three_zmod {m : ℕ} (hm : Nat.Coprime m 6) : IsUnit (3 : ZMod m) := by
  have : NeZero m := neZero_of_coprime6 hm
  have h3 : Nat.Coprime 3 m := (Nat.Coprime.coprime_dvd_right (by decide : 3 ∣ 6) hm).symm
  exact (ZMod.isUnit_iff_coprime 3 m).mpr h3

private theorem two_mul_inv_zmod' {m : ℕ} (hm : Nat.Coprime m 6) :
    (2 : ZMod m) * (2 : ZMod m)⁻¹ = 1 :=
  ZMod.mul_inv_of_unit _ (isUnit_two_zmod hm)

private theorem inv_mul_two_zmod' {m : ℕ} (hm : Nat.Coprime m 6) :
    (2 : ZMod m)⁻¹ * (2 : ZMod m) = 1 := by
  rw [mul_comm]; exact two_mul_inv_zmod' hm

private theorem three_mul_inv_zmod' {m : ℕ} (hm : Nat.Coprime m 6) :
    (3 : ZMod m) * (3 : ZMod m)⁻¹ = 1 :=
  ZMod.mul_inv_of_unit _ (isUnit_three_zmod hm)

private theorem inv_mul_three_zmod' {m : ℕ} (hm : Nat.Coprime m 6) :
    (3 : ZMod m)⁻¹ * (3 : ZMod m) = 1 := by
  rw [mul_comm]; exact three_mul_inv_zmod' hm

theorem syrOrder_eq_modSyrPeriod (m : ℕ) : syrOrder m = modSyrPeriod m := rfl

theorem syrOrder_pos {m : ℕ} (hm : Nat.Coprime m 6) : 0 < syrOrder m :=
  modSyrPeriod_pos hm

theorem syrOrder_ge_three {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6) : 3 ≤ syrOrder m :=
  modSyrPeriod_ge_three hm5 hm6

theorem syrOrder_eq_orderOf_units {m : ℕ} (hm : Nat.Coprime m 6) :
    syrOrder m =
      orderOf (ZMod.unitOfCoprime 2 (Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ 6) hm).symm) := by
  have : NeZero m := neZero_of_coprime6 hm
  unfold syrOrder
  rw [← orderOf_units]
  simp [ZMod.coe_unitOfCoprime]

private theorem invTwo_pow_syrOrder {m : ℕ} (hm : Nat.Coprime m 6) :
    (2 : ZMod m)⁻¹ ^ syrOrder m = 1 := by
  have h2 := two_mul_inv_zmod' hm
  have hpow : (2 : ZMod m) ^ syrOrder m = 1 := pow_orderOf_eq_one (2 : ZMod m)
  calc (2 : ZMod m)⁻¹ ^ syrOrder m
      = (2 : ZMod m) ^ syrOrder m * (2 : ZMod m)⁻¹ ^ syrOrder m := by rw [hpow, one_mul]
    _ = ((2 : ZMod m) * (2 : ZMod m)⁻¹) ^ syrOrder m := (mul_pow _ _ _).symm
    _ = 1 := by rw [h2, one_pow]

private theorem geom_coeff_eq_geomWeight {d : ℕ} (hd : 0 < d) (r : Fin d) :
    (1 - (2 : ℝ)⁻¹ ^ d)⁻¹ * (2 : ℝ)⁻¹ ^ (r.val + 1) = geomWeight d r := by
  unfold geomWeight
  have h2d : (1 : ℝ) < (2 : ℝ) ^ d := by
    have : 1 < 2 ^ d := Nat.one_lt_two_pow (Nat.ne_of_gt hd)
    exact_mod_cast this
  have hsub_pos : (0 : ℝ) < (2 : ℝ) ^ d - 1 := sub_pos.mpr h2d
  have hsub_cast : (((2 ^ d - 1 : ℕ) : ℝ)) = (2 : ℝ) ^ d - 1 := by
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have h1m : 1 - (2 : ℝ)⁻¹ ^ d = ((2 : ℝ) ^ d - 1) / (2 : ℝ) ^ d := by
    rw [inv_pow]
    field_simp [ne_of_gt (show (0 : ℝ) < (2 : ℝ) ^ d by positivity)]
  rw [hsub_cast, h1m, inv_div, inv_pow]
  have hpow_split : (2 : ℝ) ^ d = (2 : ℝ) ^ (d - 1 - r.val) * (2 : ℝ) ^ (r.val + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [Nat.cast_pow, Nat.cast_ofNat, hpow_split]
  have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (r.val + 1) := by positivity
  field_simp [ne_of_gt hsub_pos, ne_of_gt hpos1]

private theorem geom_weights_sum_one {d : ℕ} (hd : 0 < d) :
    (1 - (2 : ℝ)⁻¹ ^ d)⁻¹ * ∑ r : Fin d, (2 : ℝ)⁻¹ ^ (r.val + 1) = 1 := by
  have h1 : ∑ r : Fin d, (2 : ℝ)⁻¹ ^ (r.val + 1) = 1 - (2 : ℝ)⁻¹ ^ d := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (2 : ℝ)⁻¹ ^ (k + 1)) d]
    have hpull : ∑ k ∈ Finset.range d, (2 : ℝ)⁻¹ ^ (k + 1) =
        (2 : ℝ)⁻¹ * ∑ k ∈ Finset.range d, (2 : ℝ)⁻¹ ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ']
    rw [hpull]
    have hg := geom_sum_mul ((2 : ℝ)⁻¹) d
    have hsum : ∑ k ∈ Finset.range d, (2 : ℝ)⁻¹ ^ k = 2 * (1 - (2 : ℝ)⁻¹ ^ d) := by
      linarith
    rw [hsum]
    ring
  rw [h1]
  have hpos : (0 : ℝ) < 1 - (2 : ℝ)⁻¹ ^ d := by
    have hlt : (2 : ℝ)⁻¹ ^ d < 1 := pow_lt_one₀ (by positivity) (by norm_num) (Nat.ne_of_gt hd)
    linarith
  exact inv_mul_cancel₀ (ne_of_gt hpos)

/-- `syrOp` agrees identically with `ModularCollatzEquidistribution.modSyrMarkov`. -/
theorem syrOp_eq_modSyrMarkov {m : ℕ} (hm : Nat.Coprime m 6) (f : ZMod m → ℝ) (y : ZMod m) :
    syrOp m f y = modSyrMarkov m f y := by
  unfold syrOp modSyrMarkov modSyrBranch
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← mul_assoc, geom_coeff_eq_geomWeight (syrOrder_pos hm) r]
  rfl

/-- Exact factorization `K_m = A_{3,1} ∘ S_m` on functions `ZMod m → ℝ`. -/
theorem syrOp_eq_affine_comp_geomAvg (m : ℕ) (f : ZMod m → ℝ) :
    syrOp m f = affineOp m (geomAvgOp m f) := by
  funext y
  rfl

/-- Exact factorization `K_m^* = S_m^* ∘ A_{3,1}^*` on densities `ZMod m → ℝ`. -/
theorem syrAdj_eq_geomAvgAdj_comp_affineAdj (m : ℕ) (μ : ZMod m → ℝ) :
    syrAdj m μ = geomAvgAdj m (affineAdj m μ) := rfl

/-- Equiv `z ↦ (2 : ZMod m)⁻¹ * z` on `ZMod m`. -/
private noncomputable def mulInvTwoEquiv {m : ℕ} (hm : Nat.Coprime m 6) : ZMod m ≃ ZMod m where
  toFun z := (2 : ZMod m)⁻¹ * z
  invFun z := (2 : ZMod m) * z
  left_inv z := by dsimp only; rw [← mul_assoc, two_mul_inv_zmod' hm, one_mul]
  right_inv z := by dsimp only; rw [← mul_assoc, inv_mul_two_zmod' hm, one_mul]

/-- Equiv `z ↦ (2 : ZMod m)⁻¹ ^ k * z` on `ZMod m`. -/
private noncomputable def mulInvTwoPowEquiv {m : ℕ} (hm : Nat.Coprime m 6) (k : ℕ) :
    ZMod m ≃ ZMod m where
  toFun z := (2 : ZMod m)⁻¹ ^ k * z
  invFun z := (2 : ZMod m) ^ k * z
  left_inv z := by dsimp only; rw [← mul_assoc, ← mul_pow, two_mul_inv_zmod' hm, one_pow, one_mul]
  right_inv z := by dsimp only; rw [← mul_assoc, ← mul_pow, inv_mul_two_zmod' hm, one_pow, one_mul]

/-- Equiv `y ↦ 3 * y + 1` on `ZMod m`. -/
private noncomputable def affineEquiv {m : ℕ} (hm : Nat.Coprime m 6) : ZMod m ≃ ZMod m where
  toFun y := 3 * y + 1
  invFun z := (3 : ZMod m)⁻¹ * (z - 1)
  left_inv y := by
    dsimp only; rw [add_sub_cancel_right, ← mul_assoc, inv_mul_three_zmod' hm, one_mul]
  right_inv z := by
    dsimp only; rw [← mul_assoc, three_mul_inv_zmod' hm, one_mul, sub_add_cancel]

/-- Exact adjoint identity `⟨A_{3,1} f, g⟩ = ⟨f, A_{3,1}^* g⟩`. -/
theorem affineOp_adj_inner {m : ℕ} (hm : Nat.Coprime m 6) [NeZero m] (f g : ZMod m → ℝ) :
    l2Inner m (affineOp m f) g = l2Inner m f (affineAdj m g) := by
  unfold l2Inner affineOp affineAdj
  rw [← Equiv.sum_comp (affineEquiv hm).symm]
  refine Finset.sum_congr rfl fun z _ => ?_
  change f (affineEquiv hm ((affineEquiv hm).symm z)) * g ((affineEquiv hm).symm z) = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- Exact adjoint identity `⟨S_m f, g⟩ = ⟨f, S_m^* g⟩`. -/
theorem geomAvgOp_adj_inner {m : ℕ} (hm : Nat.Coprime m 6) [NeZero m] (f g : ZMod m → ℝ) :
    l2Inner m (geomAvgOp m f) g = l2Inner m f (geomAvgAdj m g) := by
  unfold l2Inner geomAvgOp geomAvgAdj
  have hlhs :
      ∑ x : ZMod m,
          ((1 - (2 : ℝ)⁻¹ ^ syrOrder m)⁻¹ *
            ∑ r : Fin (syrOrder m), (2 : ℝ)⁻¹ ^ (r.val + 1) * f ((2 : ZMod m)⁻¹ ^ (r.val + 1) * x)) * g x =
        (1 - (2 : ℝ)⁻¹ ^ syrOrder m)⁻¹ *
          ∑ r : Fin (syrOrder m), ∑ x : ZMod m,
            (2 : ℝ)⁻¹ ^ (r.val + 1) * (f ((2 : ZMod m)⁻¹ ^ (r.val + 1) * x) * g x) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun r _ => by ring
  have hrhs :
      ∑ x : ZMod m,
          f x * ((1 - (2 : ℝ)⁻¹ ^ syrOrder m)⁻¹ *
            ∑ r : Fin (syrOrder m), (2 : ℝ)⁻¹ ^ (r.val + 1) * g ((2 : ZMod m) ^ (r.val + 1) * x)) =
        (1 - (2 : ℝ)⁻¹ ^ syrOrder m)⁻¹ *
          ∑ r : Fin (syrOrder m), ∑ x : ZMod m,
            (2 : ℝ)⁻¹ ^ (r.val + 1) * (f x * g ((2 : ZMod m) ^ (r.val + 1) * x)) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hlhs, hrhs]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Equiv.sum_comp (mulInvTwoPowEquiv hm (r.val + 1)).symm]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (2 : ℝ)⁻¹ ^ (r.val + 1) *
      (f (mulInvTwoPowEquiv hm (r.val + 1) ((mulInvTwoPowEquiv hm (r.val + 1)).symm x)) *
        g ((mulInvTwoPowEquiv hm (r.val + 1)).symm x)) = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- Exact adjoint identity `⟨K_m f, g⟩ = ⟨f, K_m^* g⟩`. -/
theorem syrOp_adj_inner {m : ℕ} (hm : Nat.Coprime m 6) [NeZero m] (f g : ZMod m → ℝ) :
    l2Inner m (syrOp m f) g = l2Inner m f (syrAdj m g) := by
  rw [syrOp_eq_affine_comp_geomAvg, syrAdj_eq_geomAvgAdj_comp_affineAdj,
    affineOp_adj_inner hm, geomAvgOp_adj_inner hm]

/-- Exact linearity of `syrOp`. -/
theorem syrOp_add (m : ℕ) (f g : ZMod m → ℝ) (y : ZMod m) :
    syrOp m (fun x => f x + g x) y = syrOp m f y + syrOp m g y := by
  unfold syrOp
  simp_rw [mul_add, Finset.sum_add_distrib]
  ring

theorem syrOp_sub (m : ℕ) (f g : ZMod m → ℝ) (y : ZMod m) :
    syrOp m (fun x => f x - g x) y = syrOp m f y - syrOp m g y := by
  unfold syrOp
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  ring

theorem syrOp_smul (m : ℕ) (c : ℝ) (f : ZMod m → ℝ) (y : ZMod m) :
    syrOp m (fun x => c * f x) y = c * syrOp m f y := by
  unfold syrOp
  have h : ∑ r : Fin (syrOrder m), (2 : ℝ)⁻¹ ^ (r.val + 1) * (c * f ((2 : ZMod m)⁻¹ ^ (r.val + 1) * (3 * y + 1))) =
      c * ∑ r : Fin (syrOrder m), (2 : ℝ)⁻¹ ^ (r.val + 1) * f ((2 : ZMod m)⁻¹ ^ (r.val + 1) * (3 * y + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [h]; ring

theorem syrAdj_sub (m : ℕ) (μ ν : ZMod m → ℝ) (x : ZMod m) :
    syrAdj m (fun y => μ y - ν y) x = syrAdj m μ x - syrAdj m ν x := by
  unfold syrAdj geomAvgAdj affineAdj
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  ring

/-- Double stochasticity (Part 1): `K_m (const c) = const c` (`K_m 1 = 1`). -/
theorem syrOp_const {m : ℕ} (hm : Nat.Coprime m 6) (c : ℝ) (y : ZMod m) :
    syrOp m (fun _ => c) y = c := by
  unfold syrOp
  rw [← Finset.sum_mul, ← mul_assoc, geom_weights_sum_one (syrOrder_pos hm), one_mul]

/-- Double stochasticity (Part 2): `K_m^* (const c) = const c` (`K_m^* 1 = 1`). -/
theorem syrAdj_const {m : ℕ} (hm : Nat.Coprime m 6) (c : ℝ) (x : ZMod m) :
    syrAdj m (fun _ => c) x = c := by
  unfold syrAdj geomAvgAdj affineAdj
  rw [← Finset.sum_mul, ← mul_assoc, geom_weights_sum_one (syrOrder_pos hm), one_mul]

/-- Uniform distribution `1 / m` is exact stationary for `K_m^*`. -/
theorem syrAdj_unif {m : ℕ} (hm : Nat.Coprime m 6) :
    syrAdj m (modUnif m) = modUnif m := by
  funext x
  exact syrAdj_const hm (1 / (m : ℝ)) x

theorem syrAdjIter_unif {m : ℕ} (hm : Nat.Coprime m 6) (k : ℕ) :
    syrAdjIter m k (modUnif m) = modUnif m := by
  induction k with
  | zero => rfl
  | succ k ih => rw [syrAdjIter, ih, syrAdj_unif hm]

/-- `K_m` preserves total sum `∑_y (K_m f)(y) = ∑_x f(x)` (hence preserves `L^2_0`). -/
theorem syrOp_sum_preserve {m : ℕ} (hm : Nat.Coprime m 6) [NeZero m] (f : ZMod m → ℝ) :
    ∑ y : ZMod m, syrOp m f y = ∑ x : ZMod m, f x := by
  have h := syrOp_adj_inner hm f (fun _ => 1)
  unfold l2Inner at h
  simp only [mul_one, syrAdj_const hm 1] at h
  exact h

/-- `K_m^*` preserves total sum `∑_x (K_m^* μ)(x) = ∑_y μ(y)` (hence preserves `L^2_0`). -/
theorem syrAdj_sum_preserve {m : ℕ} (hm : Nat.Coprime m 6) [NeZero m] (μ : ZMod m → ℝ) :
    ∑ x : ZMod m, syrAdj m μ x = ∑ y : ZMod m, μ y := by
  have h := syrOp_adj_inner hm (fun _ => 1) μ
  unfold l2Inner at h
  simp only [one_mul, syrOp_const hm 1] at h
  exact h.symm

/-- `syrAdj` agrees identically with `ModularCollatzEquidistribution.modSyrPush`. -/
theorem syrAdj_eq_modSyrPush {m : ℕ} (hm : Nat.Coprime m 6) [NeZero m]
    (μ : ZMod m → ℝ) (x : ZMod m) :
    syrAdj m μ x = modSyrPush m μ x := by
  unfold syrAdj geomAvgAdj affineAdj modSyrPush modSyrBranch
  have hrhs :
      ∑ y : ZMod m, μ y *
          ∑ r : Fin (modSyrPeriod m),
            (if (2 : ZMod m)⁻¹ ^ (r.val + 1) * (3 * y + 1) = x then geomWeight (modSyrPeriod m) r else 0) =
        ∑ r : Fin (modSyrPeriod m), ∑ y : ZMod m,
          μ y * (if (2 : ZMod m)⁻¹ ^ (r.val + 1) * (3 * y + 1) = x then geomWeight (modSyrPeriod m) r else 0) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [Finset.mul_sum, hrhs]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← mul_assoc, geom_coeff_eq_geomWeight (syrOrder_pos hm) r]
  have huniq : ∀ y : ZMod m,
      ((2 : ZMod m)⁻¹ ^ (r.val + 1) * (3 * y + 1) = x) ↔
        y = (3 : ZMod m)⁻¹ * ((2 : ZMod m) ^ (r.val + 1) * x - 1) := by
    intro y
    constructor
    · intro h
      have h1 := congrArg (fun w => (2 : ZMod m) ^ (r.val + 1) * w) h
      rw [← mul_assoc, ← mul_pow, two_mul_inv_zmod' hm, one_pow, one_mul] at h1
      have h2 : 3 * y = (2 : ZMod m) ^ (r.val + 1) * x - 1 := eq_sub_of_add_eq h1
      have h3 := congrArg (fun w => (3 : ZMod m)⁻¹ * w) h2
      rwa [← mul_assoc, inv_mul_three_zmod' hm, one_mul] at h3
    · intro h
      rw [h, ← mul_assoc, three_mul_inv_zmod' hm, one_mul, sub_add_cancel,
        ← mul_assoc, ← mul_pow, inv_mul_two_zmod' hm, one_pow, one_mul]
  let y₀ : ZMod m := (3 : ZMod m)⁻¹ * ((2 : ZMod m) ^ (r.val + 1) * x - 1)
  rw [Finset.sum_eq_single y₀]
  · simp only [y₀, (huniq y₀).mpr rfl, ↓reduceIte]
    change geomWeight (syrOrder m) r * _ = _ * geomWeight (syrOrder m) r
    ring
  · intro y _ hy
    have hne : ¬ ((2 : ZMod m)⁻¹ ^ (r.val + 1) * (3 * y + 1) = x) := fun h =>
      hy ((huniq y).mp h)
    simp [hne]
  · intro hnot; exact absurd (Finset.mem_univ y₀) hnot

/-- `A_{3,1}` is unitary on `L^2(ZMod m)`. -/
theorem affineOp_l2NormSq {m : ℕ} (hm : Nat.Coprime m 6) [NeZero m] (f : ZMod m → ℝ) :
    l2NormSq m (affineOp m f) = l2NormSq m f := by
  unfold l2NormSq affineOp
  exact Equiv.sum_comp (affineEquiv hm) (fun z => (f z) ^ 2)

/-- `U f(z) = f(2⁻¹ z)` is unitary on `L^2(ZMod m)`. -/
theorem unitShift_l2NormSq {m : ℕ} (hm : Nat.Coprime m 6) [NeZero m] (f : ZMod m → ℝ) :
    l2NormSq m (unitShift m f) = l2NormSq m f := by
  unfold l2NormSq unitShift
  exact Equiv.sum_comp (mulInvTwoEquiv hm) (fun z => (f z) ^ 2)

/-! ### 1.3 Exact Telescoping Identity `(2 I - U) (S_m f) = U f` & Orthogonal Projection `orbitProj` -/

/-- **Exact Telescoping Operator Identity**: `(2 I - U) (S_m f) = U f` for EVERY `f : ZMod m → ℝ`! -/
theorem two_sub_unitShift_geomAvgOp {m : ℕ} (hm : Nat.Coprime m 6)
    (f : ZMod m → ℝ) (z : ZMod m) :
    2 * geomAvgOp m f z - unitShift m (geomAvgOp m f) z = unitShift m f z := by
  set d := syrOrder m
  have hd : 0 < d := syrOrder_pos hm
  have h1m_pos : (0 : ℝ) < 1 - (2 : ℝ)⁻¹ ^ d := by
    have : (2 : ℝ)⁻¹ ^ d < 1 := pow_lt_one₀ (by positivity) (by norm_num) (Nat.ne_of_gt hd)
    linarith
  unfold geomAvgOp unitShift
  have hpow_z : ∀ r : Fin d,
      (2 : ZMod m)⁻¹ ^ (r.val + 1) * ((2 : ZMod m)⁻¹ * z) =
        (2 : ZMod m)⁻¹ ^ (r.val + 2) * z := by
    intro r
    rw [← mul_assoc, ← pow_succ]
  simp_rw [hpow_z]
  have h2mul :
      2 * ((1 - (2 : ℝ)⁻¹ ^ d)⁻¹ *
          ∑ r : Fin d, (2 : ℝ)⁻¹ ^ (r.val + 1) * f ((2 : ZMod m)⁻¹ ^ (r.val + 1) * z)) -
        (1 - (2 : ℝ)⁻¹ ^ d)⁻¹ *
          ∑ r : Fin d, (2 : ℝ)⁻¹ ^ (r.val + 1) * f ((2 : ZMod m)⁻¹ ^ (r.val + 2) * z) =
      (1 - (2 : ℝ)⁻¹ ^ d)⁻¹ *
        (∑ r : Fin d, (2 : ℝ)⁻¹ ^ r.val * f ((2 : ZMod m)⁻¹ ^ (r.val + 1) * z) -
         ∑ r : Fin d, (2 : ℝ)⁻¹ ^ (r.val + 1) * f ((2 : ZMod m)⁻¹ ^ (r.val + 2) * z)) := by
    have hmul2 :
        2 * ∑ r : Fin d, (2 : ℝ)⁻¹ ^ (r.val + 1) * f ((2 : ZMod m)⁻¹ ^ (r.val + 1) * z) =
          ∑ r : Fin d, (2 : ℝ)⁻¹ ^ r.val * f ((2 : ZMod m)⁻¹ ^ (r.val + 1) * z) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [pow_succ']
      ring
    rw [mul_left_comm, hmul2, ← mul_sub]
  rw [h2mul]
  let g : ℕ → ℝ := fun k => (2 : ℝ)⁻¹ ^ k * f ((2 : ZMod m)⁻¹ ^ (k + 1) * z)
  have htel :
      (∑ r : Fin d, g r.val) - (∑ r : Fin d, g (r.val + 1)) = g 0 - g d := by
    rw [Fin.sum_univ_eq_sum_range g d, Fin.sum_univ_eq_sum_range (fun k => g (k + 1)) d]
    have h := Finset.sum_range_sub' g d
    rw [Finset.sum_sub_distrib] at h
    exact h
  have hg0 : g 0 = f ((2 : ZMod m)⁻¹ * z) := by
    simp [g]
  have hgd : g d = (2 : ℝ)⁻¹ ^ d * f ((2 : ZMod m)⁻¹ * z) := by
    dsimp only [g]
    rw [pow_succ, invTwo_pow_syrOrder hm, one_mul]
  change (1 - (2 : ℝ)⁻¹ ^ d)⁻¹ * ((∑ r : Fin d, g r.val) - ∑ r : Fin d, g (r.val + 1)) =
    f ((2 : ZMod m)⁻¹ * z)
  rw [htel, hg0, hgd]
  have hfac : f ((2 : ZMod m)⁻¹ * z) - (2 : ℝ)⁻¹ ^ d * f ((2 : ZMod m)⁻¹ * z) =
      (1 - (2 : ℝ)⁻¹ ^ d) * f ((2 : ZMod m)⁻¹ * z) := by ring
  rw [hfac, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt h1m_pos), one_mul]

/-- `orbitProj m f` is invariant under `unitShift m`. -/
theorem orbitProj_unitShift {m : ℕ} (hm : Nat.Coprime m 6) (f : ZMod m → ℝ) (z : ZMod m) :
    unitShift m (orbitProj m f) z = orbitProj m f z := by
  set d := syrOrder m
  have hd : 0 < d := syrOrder_pos hm
  unfold unitShift orbitProj
  congr 1
  let e : Fin d ≃ Fin d :=
    { toFun := fun r => ⟨(r.val + 1) % d, Nat.mod_lt _ hd⟩
      invFun := fun r => ⟨(r.val + d - 1) % d, Nat.mod_lt _ hd⟩
      left_inv := fun r => by
        ext
        dsimp only
        have hr := r.isLt
        by_cases h : r.val + 1 < d
        · rw [Nat.mod_eq_of_lt h, show r.val + 1 + d - 1 = r.val + d by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hr]
        · have heq : r.val + 1 = d := by omega
          rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : d - 1 < d)]
          omega
      right_inv := fun r => by
        ext
        dsimp only
        have hr := r.isLt
        by_cases h0 : r.val = 0
        · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : d - 1 < d),
            show d - 1 + 1 = d by omega, Nat.mod_self]
        · rw [show r.val + d - 1 = (r.val - 1) + d by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : r.val - 1 < d), show r.val - 1 + 1 = r.val by omega,
            Nat.mod_eq_of_lt hr] }
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun r _ => ?_
  change f ((2 : ZMod m)⁻¹ ^ ((r.val + d - 1) % d) * ((2 : ZMod m)⁻¹ * z)) = f ((2 : ZMod m)⁻¹ ^ r.val * z)
  have hr := r.isLt
  by_cases h0 : r.val = 0
  · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : d - 1 < d), ← mul_assoc, ← pow_succ,
      show d - 1 + 1 = d by omega, invTwo_pow_syrOrder hm, pow_zero]
  · rw [show r.val + d - 1 = (r.val - 1) + d by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : r.val - 1 < d), ← mul_assoc, ← pow_succ,
      show r.val - 1 + 1 = r.val by omega]

/-- Any `U`-invariant function satisfies `orbitProj m f = f`. -/
theorem orbitProj_eq_self_of_unitShift {m : ℕ} (hm : Nat.Coprime m 6) {f : ZMod m → ℝ}
    (hf : ∀ z, unitShift m f z = f z) :
    orbitProj m f = f := by
  have hpow : ∀ k : ℕ, ∀ z : ZMod m, f ((2 : ZMod m)⁻¹ ^ k * z) = f z := by
    intro k
    induction k with
    | zero => intro z; simp
    | succ k ih =>
      intro z
      rw [pow_succ', mul_assoc]
      have h1 := hf ((2 : ZMod m)⁻¹ ^ k * z)
      unfold unitShift at h1
      rw [h1, ih z]
  funext z
  unfold orbitProj
  simp_rw [hpow]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (syrOrder_pos hm))), one_mul]

theorem orbitProj_idem {m : ℕ} (hm : Nat.Coprime m 6) (f : ZMod m → ℝ) :
    orbitProj m (orbitProj m f) = orbitProj m f :=
  orbitProj_eq_self_of_unitShift hm (orbitProj_unitShift hm f)

theorem orbitProj_sub_self_zero {m : ℕ} (hm : Nat.Coprime m 6) (f : ZMod m → ℝ) :
    orbitProj m (fun z => f z - orbitProj m f z) = fun _ => 0 := by
  funext z
  unfold orbitProj
  simp_rw [Finset.sum_sub_distrib, mul_sub]
  have h := congrFun (orbitProj_idem hm f) z
  unfold orbitProj at h
  linarith

/-- `orbitProj` is self-adjoint on `L^2(ZMod m)`. -/
theorem orbitProj_adj {m : ℕ} (hm : Nat.Coprime m 6) [NeZero m] (f g : ZMod m → ℝ) :
    l2Inner m (orbitProj m f) g = l2Inner m f (orbitProj m g) := by
  set d := syrOrder m
  have hd : 0 < d := syrOrder_pos hm
  unfold l2Inner orbitProj
  have hlhs :
      ∑ x : ZMod m, ((d : ℝ)⁻¹ * ∑ r : Fin d, f ((2 : ZMod m)⁻¹ ^ r.val * x)) * g x =
        (d : ℝ)⁻¹ * ∑ r : Fin d, ∑ x : ZMod m, f ((2 : ZMod m)⁻¹ ^ r.val * x) * g x := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_assoc, Finset.sum_mul]
  have hrhs :
      ∑ x : ZMod m, f x * ((d : ℝ)⁻¹ * ∑ r : Fin d, g ((2 : ZMod m)⁻¹ ^ r.val * x)) =
        (d : ℝ)⁻¹ * ∑ r : Fin d, ∑ x : ZMod m, f x * g ((2 : ZMod m)⁻¹ ^ r.val * x) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_left_comm, Finset.mul_sum]
  rw [hlhs, hrhs]
  congr 1
  let rev : Fin d ≃ Fin d :=
    { toFun := fun r => ⟨(d - r.val) % d, Nat.mod_lt _ hd⟩
      invFun := fun r => ⟨(d - r.val) % d, Nat.mod_lt _ hd⟩
      left_inv := fun r => by
        ext; dsimp only
        have hr := r.isLt
        by_cases h0 : r.val = 0
        · simp [h0]
        · rw [Nat.mod_eq_of_lt (by omega : d - r.val < d),
            show d - (d - r.val) = r.val by omega, Nat.mod_eq_of_lt hr]
      right_inv := fun r => by
        ext; dsimp only
        have hr := r.isLt
        by_cases h0 : r.val = 0
        · simp [h0]
        · rw [Nat.mod_eq_of_lt (by omega : d - r.val < d),
            show d - (d - r.val) = r.val by omega, Nat.mod_eq_of_lt hr] }
  rw [← Equiv.sum_comp rev]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hpow_rev : (2 : ZMod m)⁻¹ ^ ((d - r.val) % d) = (2 : ZMod m) ^ r.val := by
    have hr := r.isLt
    by_cases h0 : r.val = 0
    · simp [h0]
    · rw [Nat.mod_eq_of_lt (by omega : d - r.val < d)]
      calc (2 : ZMod m)⁻¹ ^ (d - r.val)
          = (2 : ZMod m)⁻¹ ^ (d - r.val) * ((2 : ZMod m)⁻¹ ^ r.val * (2 : ZMod m) ^ r.val) := by
            rw [← mul_pow, inv_mul_two_zmod' hm, one_pow, mul_one]
        _ = (2 : ZMod m)⁻¹ ^ ((d - r.val) + r.val) * (2 : ZMod m) ^ r.val := by
            rw [← mul_assoc, ← pow_add]
        _ = (2 : ZMod m) ^ r.val := by
            rw [Nat.sub_add_cancel (le_of_lt hr), invTwo_pow_syrOrder hm, one_mul]
  change ∑ x : ZMod m, f ((2 : ZMod m)⁻¹ ^ ((d - r.val) % d) * x) * g x =
    ∑ x : ZMod m, f x * g ((2 : ZMod m)⁻¹ ^ r.val * x)
  rw [← Equiv.sum_comp (mulInvTwoPowEquiv hm r.val)]
  refine Finset.sum_congr rfl fun z _ => ?_
  change f ((2 : ZMod m)⁻¹ ^ ((d - r.val) % d) * ((2 : ZMod m)⁻¹ ^ r.val * z)) *
      g ((2 : ZMod m)⁻¹ ^ r.val * z) =
    f z * g ((2 : ZMod m)⁻¹ ^ r.val * z)
  rw [hpow_rev, ← mul_assoc, ← mul_pow, two_mul_inv_zmod' hm, one_pow, one_mul]

/-- Exact Pythagorean decomposition `‖f‖_2^2 = ‖P f‖_2^2 + ‖f - P f‖_2^2`. -/
theorem orbitProj_pythagorean {m : ℕ} (hm : Nat.Coprime m 6) [NeZero m] (f : ZMod m → ℝ) :
    l2NormSq m f = l2NormSq m (orbitProj m f) + l2NormSq m (fun z => f z - orbitProj m f z) := by
  have horth : l2Inner m (orbitProj m f) (fun z => f z - orbitProj m f z) = 0 := by
    have h1 := orbitProj_adj hm f (fun z => f z - orbitProj m f z)
    rw [orbitProj_sub_self_zero hm f] at h1
    simpa [l2Inner] using h1
  have hexp :
      l2NormSq m f = l2NormSq m (orbitProj m f) +
        2 * l2Inner m (orbitProj m f) (fun z => f z - orbitProj m f z) +
        l2NormSq m (fun z => f z - orbitProj m f z) := by
    unfold l2NormSq l2Inner
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => by ring
  linarith

/-- `orbitProj` preserves total sum (hence maps `L^2_0` into `V_1 ⊆ L^2_0`). -/
theorem orbitProj_sum_preserve {m : ℕ} (hm : Nat.Coprime m 6) [NeZero m] (f : ZMod m → ℝ) :
    ∑ z : ZMod m, orbitProj m f z = ∑ z : ZMod m, f z := by
  have h := orbitProj_adj hm f (fun _ => 1)
  have h1 : orbitProj m (fun _ => (1 : ℝ)) = fun _ => 1 :=
    orbitProj_eq_self_of_unitShift hm (fun _ => rfl)
  rw [h1] at h
  simpa [l2Inner] using h

/-- `S_m` fixes every `U`-invariant function pointwise (`S_m (P f) = P f`). -/
theorem geomAvgOp_eq_self_of_unitShift {m : ℕ} (hm : Nat.Coprime m 6) {f : ZMod m → ℝ}
    (hf : ∀ z, unitShift m f z = f z) :
    geomAvgOp m f = f := by
  have hpow : ∀ k : ℕ, ∀ z : ZMod m, f ((2 : ZMod m)⁻¹ ^ k * z) = f z := by
    intro k
    induction k with
    | zero => intro z; simp
    | succ k ih =>
      intro z
      rw [pow_succ', mul_assoc]
      have h1 := hf ((2 : ZMod m)⁻¹ ^ k * z)
      unfold unitShift at h1
      rw [h1, ih z]
  funext z
  unfold geomAvgOp
  simp_rw [hpow]
  rw [← Finset.sum_mul, ← mul_assoc, geom_weights_sum_one (syrOrder_pos hm), one_mul]

/-- `S_m` commutes with `orbitProj m`. -/
theorem orbitProj_geomAvgOp {m : ℕ} (_hm : Nat.Coprime m 6) (f : ZMod m → ℝ) :
    orbitProj m (geomAvgOp m f) = geomAvgOp m (orbitProj m f) := by
  funext z
  unfold orbitProj geomAvgOp
  have hlhs :
      ((syrOrder m : ℝ)⁻¹) *
          ∑ j : Fin (syrOrder m), (1 - (2 : ℝ)⁻¹ ^ syrOrder m)⁻¹ *
            ∑ r : Fin (syrOrder m), (2 : ℝ)⁻¹ ^ (r.val + 1) * f ((2 : ZMod m)⁻¹ ^ (r.val + 1) * ((2 : ZMod m)⁻¹ ^ j.val * z)) =
        ((syrOrder m : ℝ)⁻¹) * (1 - (2 : ℝ)⁻¹ ^ syrOrder m)⁻¹ *
          ∑ r : Fin (syrOrder m), ∑ j : Fin (syrOrder m),
            (2 : ℝ)⁻¹ ^ (r.val + 1) * f ((2 : ZMod m)⁻¹ ^ (r.val + 1) * ((2 : ZMod m)⁻¹ ^ j.val * z)) := by
    rw [← Finset.mul_sum, ← mul_assoc, Finset.sum_comm]
  have hrhs :
      (1 - (2 : ℝ)⁻¹ ^ syrOrder m)⁻¹ *
          ∑ r : Fin (syrOrder m), (2 : ℝ)⁻¹ ^ (r.val + 1) *
            (((syrOrder m : ℝ)⁻¹) * ∑ j : Fin (syrOrder m), f ((2 : ZMod m)⁻¹ ^ j.val * ((2 : ZMod m)⁻¹ ^ (r.val + 1) * z))) =
        ((syrOrder m : ℝ)⁻¹) * (1 - (2 : ℝ)⁻¹ ^ syrOrder m)⁻¹ *
          ∑ r : Fin (syrOrder m), ∑ j : Fin (syrOrder m),
            (2 : ℝ)⁻¹ ^ (r.val + 1) * f ((2 : ZMod m)⁻¹ ^ j.val * ((2 : ZMod m)⁻¹ ^ (r.val + 1) * z)) := by
    have hinner : ∀ r : Fin (syrOrder m),
        (2 : ℝ)⁻¹ ^ (r.val + 1) *
            (((syrOrder m : ℝ)⁻¹) * ∑ j : Fin (syrOrder m), f ((2 : ZMod m)⁻¹ ^ j.val * ((2 : ZMod m)⁻¹ ^ (r.val + 1) * z))) =
          ((syrOrder m : ℝ)⁻¹) *
            ∑ j : Fin (syrOrder m), (2 : ℝ)⁻¹ ^ (r.val + 1) * f ((2 : ZMod m)⁻¹ ^ j.val * ((2 : ZMod m)⁻¹ ^ (r.val + 1) * z)) := by
      intro r
      rw [mul_left_comm, Finset.mul_sum]
    simp_rw [hinner]
    rw [← Finset.mul_sum]
    ring
  rw [hlhs, hrhs]
  congr 1
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => ?_
  have hmul : (2 : ZMod m)⁻¹ ^ (r.val + 1) * ((2 : ZMod m)⁻¹ ^ j.val * z) =
      (2 : ZMod m)⁻¹ ^ j.val * ((2 : ZMod m)⁻¹ ^ (r.val + 1) * z) := by ring
  rw [hmul]

/-! ### 1.4 Exact `Fin d` Discrete Fourier Transform & Spectral Contraction `‖S_m|_{V_1^⊥}‖_2 ≤ μ_m` -/

/-- Exact roots-of-unity orthogonality on `Fin d`. -/
private theorem fin_roots_orthog {d : ℕ} (hd : 0 < d) (r s : Fin d) :
    ∑ k : Fin d,
      Complex.exp (2 * Real.pi * Complex.I * (((r.val : ℤ) - (s.val : ℤ)) : ℂ) * (k.val : ℂ) / (d : ℂ)) =
      if r = s then (d : ℂ) else 0 := by
  by_cases hrs : r = s
  · subst hrs
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  · simp only [hrs, ↓reduceIte]
    set w : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((r.val : ℤ) - (s.val : ℤ)) : ℂ) / (d : ℂ))
    have hterm : ∀ k : Fin d,
        Complex.exp (2 * Real.pi * Complex.I * (((r.val : ℤ) - (s.val : ℤ)) : ℂ) * (k.val : ℂ) / (d : ℂ)) =
          w ^ k.val := by
      intro k
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun k => w ^ k) d]
    have hwd : w ^ d = 1 := by
      dsimp only [w]
      rw [← Complex.exp_nat_mul]
      have hdne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
      have harg :
          (d : ℂ) * (2 * Real.pi * Complex.I * (((r.val : ℤ) - (s.val : ℤ)) : ℂ) / (d : ℂ)) =
            (((r.val : ℤ) - (s.val : ℤ)) : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hdne]
      rw [harg]
      exact Complex.exp_eq_one_iff.mpr ⟨(r.val : ℤ) - (s.val : ℤ), by push_cast; rfl⟩
    have hw_ne : w ≠ 1 := by
      intro hw1
      rcases Complex.exp_eq_one_iff.mp hw1 with ⟨n, hn⟩
      have hdne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
      have h1 : (((r.val : ℤ) - (s.val : ℤ)) : ℂ) = (n : ℂ) * (d : ℂ) := by
        have hmul := congrArg (· * (d : ℂ)) hn
        field_simp [hdne] at hmul
        linear_combination hmul
      have hint : ((r.val : ℤ) - (s.val : ℤ)) = n * (d : ℤ) := by
        exact_mod_cast h1
      have hlt1 : -((d : ℤ)) < (r.val : ℤ) - (s.val : ℤ) := by omega
      have hlt2 : (r.val : ℤ) - (s.val : ℤ) < (d : ℤ) := by omega
      have hn0 : n = 0 := by
        by_contra hn_ne
        rcases lt_or_gt_of_ne hn_ne with hneg | hpos
        · have : n ≤ -1 := by omega
          have : n * (d : ℤ) ≤ -(d : ℤ) := by nlinarith
          omega
        · have : 1 ≤ n := by omega
          have : (d : ℤ) ≤ n * (d : ℤ) := by nlinarith
          omega
      rw [hn0, zero_mul] at hint
      exact hrs (Fin.ext (by omega))
    have hg := geom_sum_mul w d
    rw [hwd, sub_self] at hg
    exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hw_ne)

/-- Exact Parseval identity on `Fin d` for any real sequence `a : Fin d → ℝ`. -/
private theorem fin_dft_parseval {d : ℕ} (hd : 0 < d) (a : Fin d → ℝ) :
    ∑ k : Fin d,
      ‖∑ r : Fin d, (a r : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (r.val : ℂ) * (k.val : ℂ) / (d : ℂ)))‖ ^ 2 =
      (d : ℝ) * ∑ r : Fin d, (a r) ^ 2 := by
  let S : Fin d → ℂ := fun k =>
    ∑ r : Fin d, (a r : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (r.val : ℂ) * (k.val : ℂ) / (d : ℂ)))
  have hnormSq : ∀ k : Fin d,
      ‖S k‖ ^ 2 = (S k * starRingEnd ℂ (S k)).re := by
    intro k
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  change ∑ k : Fin d, ‖S k‖ ^ 2 = _
  simp_rw [hnormSq]
  rw [← Complex.re_sum]
  have hexp_sum :
      ∑ k : Fin d, S k * starRingEnd ℂ (S k) =
        ∑ r : Fin d, ∑ s : Fin d, ((a r * a s : ℝ) : ℂ) *
          ∑ k : Fin d, Complex.exp (2 * Real.pi * Complex.I * (((s.val : ℤ) - (r.val : ℤ)) : ℂ) * (k.val : ℂ) / (d : ℂ)) := by
    have hconj : ∀ k : Fin d,
        starRingEnd ℂ (S k) =
          ∑ s : Fin d, (a s : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s.val : ℂ) * (k.val : ℂ) / (d : ℂ)) := by
      intro k
      dsimp only [S]
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      congr 2
      simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    simp_rw [hconj]
    dsimp only [S]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    have hadd :
        Complex.exp (-(2 * Real.pi * Complex.I * (r.val : ℂ) * (k.val : ℂ) / (d : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I * (s.val : ℂ) * (k.val : ℂ) / (d : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (((s.val : ℤ) - (r.val : ℤ)) : ℂ) * (k.val : ℂ) / (d : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc (a r : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (r.val : ℂ) * (k.val : ℂ) / (d : ℂ))) *
            ((a s : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s.val : ℂ) * (k.val : ℂ) / (d : ℂ)))
        = ((a r * a s : ℝ) : ℂ) *
            (Complex.exp (-(2 * Real.pi * Complex.I * (r.val : ℂ) * (k.val : ℂ) / (d : ℂ))) *
              Complex.exp (2 * Real.pi * Complex.I * (s.val : ℂ) * (k.val : ℂ) / (d : ℂ))) := by
          push_cast; ring
      _ = _ := by rw [hadd]
  rw [hexp_sum]
  simp_rw [fin_roots_orthog hd]
  have hdiag :
      (∑ r : Fin d, ∑ s : Fin d, ((a r * a s : ℝ) : ℂ) * (if s = r then (d : ℂ) else 0)) =
        (((d : ℝ) * ∑ r : Fin d, (a r) ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single r]
    · simp; ring
    · intro s _ hsr; simp [hsr]
    · intro hnot; exact absurd (Finset.mem_univ r) hnot
  rw [hdiag, Complex.ofReal_re]

/-- Exact norm squared `‖2 - exp(i θ)‖^2 = 5 - 4 cos θ`. -/
private theorem norm_two_sub_exp_mul_I_sq (θ : ℝ) :
    ‖(2 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 = 5 - 4 * Real.cos θ := by
  rw [Complex.exp_mul_I, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re,
    Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero,
    Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.sub_im,
    Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, zero_add,
    zero_sub, Complex.re_ofNat, Complex.im_ofNat]
  have hsc := Real.sin_sq_add_cos_sq θ
  nlinarith

/-- Cosine maximum for nonzero `k : Fin d` (`d ≥ 3`): `cos(2π k / d) ≤ cos(2π / d)`. -/
private theorem cos_two_pi_mul_div_le {d : ℕ} (hd : 3 ≤ d) {k : Fin d} (hk : k.val ≠ 0) :
    Real.cos (2 * Real.pi * (k.val : ℝ) / (d : ℝ)) ≤ Real.cos (2 * Real.pi / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1_le_k : (1 : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hk_lt_d : (k.val : ℝ) < (d : ℝ) := by exact_mod_cast k.isLt
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hθ1_mem : 2 * Real.pi / (d : ℝ) ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hd_pos]
    nlinarith
  by_cases hhalf : 2 * k.val ≤ d
  · have hθk_mem : 2 * Real.pi * (k.val : ℝ) / (d : ℝ) ∈ Set.Icc 0 Real.pi := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hd_pos]
      have h2k : 2 * (k.val : ℝ) ≤ (d : ℝ) := by exact_mod_cast hhalf
      nlinarith
    have hle : 2 * Real.pi / (d : ℝ) ≤ 2 * Real.pi * (k.val : ℝ) / (d : ℝ) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hd_pos)
      nlinarith
    exact Real.strictAntiOn_cos.antitoneOn hθ1_mem hθk_mem hle
  · have hsym : 2 * Real.pi * (k.val : ℝ) / (d : ℝ) =
        2 * Real.pi - 2 * Real.pi * ((d - k.val : ℕ) : ℝ) / (d : ℝ) := by
      rw [Nat.cast_sub (le_of_lt k.isLt)]
      field_simp [ne_of_gt hd_pos]
      ring
    rw [hsym, Real.cos_two_pi_sub]
    have hdk1 : (1 : ℝ) ≤ ((d - k.val : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ d - k.val by omega)
    have h2dk : 2 * ((d - k.val : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 * (d - k.val) ≤ d by omega)
    have hθk_mem : 2 * Real.pi * ((d - k.val : ℕ) : ℝ) / (d : ℝ) ∈ Set.Icc 0 Real.pi := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hd_pos]
      nlinarith
    have hle : 2 * Real.pi / (d : ℝ) ≤ 2 * Real.pi * ((d - k.val : ℕ) : ℝ) / (d : ℝ) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hd_pos)
      nlinarith
    exact Real.strictAntiOn_cos.antitoneOn hθ1_mem hθk_mem hle

/-- **Exact `Fin d` Shift-Difference Spectral Lower Bound**:
For `d ≥ 3` and ANY mean-zero `a : Fin d → ℝ` (`∑ r, a r = 0`),
`(5 - 4 cos(2π / d)) * ∑ r, a(r)^2 ≤ ∑ r, (2 a(r) - a(r + 1 mod d))^2`. -/
private theorem fin_dft_shift_lower_bound {d : ℕ} (hd : 3 ≤ d) (a : Fin d → ℝ)
    (hmean : ∑ r : Fin d, a r = 0) :
    (5 - 4 * Real.cos (2 * Real.pi / (d : ℝ))) * ∑ r : Fin d, (a r) ^ 2 ≤
      ∑ r : Fin d, (2 * a r - a ⟨(r.val + 1) % d, Nat.mod_lt _ (by omega)⟩) ^ 2 := by
  have hd_pos : 0 < d := by omega
  have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  let b : Fin d → ℝ := fun r => 2 * a r - a ⟨(r.val + 1) % d, Nat.mod_lt _ hd_pos⟩
  let ahat : Fin d → ℂ := fun k =>
    ∑ r : Fin d, (a r : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (r.val : ℂ) * (k.val : ℂ) / (d : ℂ)))
  let bhat : Fin d → ℂ := fun k =>
    ∑ r : Fin d, (b r : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (r.val : ℂ) * (k.val : ℂ) / (d : ℂ)))
  have hshift_hat : ∀ k : Fin d,
      bhat k = ((2 : ℂ) - Complex.exp (((2 * Real.pi * (k.val : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I)) * ahat k := by
    intro k
    dsimp only [bhat, b, ahat]
    have hsplit :
        ∑ r : Fin d, ((2 * a r - a ⟨(r.val + 1) % d, Nat.mod_lt _ hd_pos⟩ : ℝ) : ℂ) *
            Complex.exp (-(2 * Real.pi * Complex.I * (r.val : ℂ) * (k.val : ℂ) / (d : ℂ))) =
        2 * (∑ r : Fin d, (a r : ℂ) *
            Complex.exp (-(2 * Real.pi * Complex.I * (r.val : ℂ) * (k.val : ℂ) / (d : ℂ)))) -
        ∑ r : Fin d, (a ⟨(r.val + 1) % d, Nat.mod_lt _ hd_pos⟩ : ℂ) *
            Complex.exp (-(2 * Real.pi * Complex.I * (r.val : ℂ) * (k.val : ℂ) / (d : ℂ))) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      push_cast; ring
    rw [hsplit]
    let e : Fin d ≃ Fin d :=
      { toFun := fun r => ⟨(r.val + 1) % d, Nat.mod_lt _ hd_pos⟩
        invFun := fun r => ⟨(r.val + d - 1) % d, Nat.mod_lt _ hd_pos⟩
        left_inv := fun r => by
          ext; dsimp only
          have hr := r.isLt
          by_cases h : r.val + 1 < d
          · rw [Nat.mod_eq_of_lt h, show r.val + 1 + d - 1 = r.val + d by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hr]
          · have heq : r.val + 1 = d := by omega
            rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : d - 1 < d)]
            omega
        right_inv := fun r => by
          ext; dsimp only
          have hr := r.isLt
          by_cases h0 : r.val = 0
          · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : d - 1 < d),
              show d - 1 + 1 = d by omega, Nat.mod_self]
          · rw [show r.val + d - 1 = (r.val - 1) + d by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : r.val - 1 < d), show r.val - 1 + 1 = r.val by omega,
              Nat.mod_eq_of_lt hr] }
    have hsecond :
        ∑ r : Fin d, (a ⟨(r.val + 1) % d, Nat.mod_lt _ hd_pos⟩ : ℂ) *
            Complex.exp (-(2 * Real.pi * Complex.I * (r.val : ℂ) * (k.val : ℂ) / (d : ℂ))) =
        Complex.exp (((2 * Real.pi * (k.val : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I) *
          ∑ r : Fin d, (a r : ℂ) *
            Complex.exp (-(2 * Real.pi * Complex.I * (r.val : ℂ) * (k.val : ℂ) / (d : ℂ))) := by
      conv_rhs =>
        rw [← Equiv.sum_comp e, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      change (a ⟨(r.val + 1) % d, Nat.mod_lt _ hd_pos⟩ : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I * (r.val : ℂ) * (k.val : ℂ) / (d : ℂ))) =
        Complex.exp (((2 * Real.pi * (k.val : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I) *
          ((a ⟨(r.val + 1) % d, Nat.mod_lt _ hd_pos⟩ : ℂ) *
            Complex.exp (-(2 * Real.pi * Complex.I * (((r.val + 1) % d : ℕ) : ℂ) * (k.val : ℂ) / (d : ℂ))))
      rw [← mul_left_comm]
      congr 1
      rw [← Complex.exp_add]
      have hdne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
      have hr := r.isLt
      by_cases h : r.val + 1 < d
      · rw [Nat.mod_eq_of_lt h]
        congr 1
        push_cast
        field_simp [hdne]
        ring
      · have heq : r.val + 1 = d := by omega
        rw [heq, Nat.mod_self]
        have hdiff :
            -(2 * Real.pi * Complex.I * (r.val : ℂ) * (k.val : ℂ) / (d : ℂ)) =
              (((2 * Real.pi * (k.val : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I +
                -(2 * Real.pi * Complex.I * ((0 : ℕ) : ℂ) * (k.val : ℂ) / (d : ℂ))) +
              ((- (k.val : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
          have hr_eq : (r.val : ℂ) = (d : ℂ) - 1 := by
            have : (r.val : ℂ) + 1 = (d : ℂ) := by exact_mod_cast heq
            linear_combination this
          rw [hr_eq]
          push_cast
          field_simp [hdne]
          ring
        rw [hdiff, Complex.exp_add]
        have hone : Complex.exp (((-(k.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
          Complex.exp_eq_one_iff.mpr ⟨-(k.val : ℤ), rfl⟩
        push_cast at hone ⊢
        rw [hone, mul_one]
    rw [hsecond]
    ring
  have hahat0 : ahat ⟨0, hd_pos⟩ = 0 := by
    dsimp only [ahat]
    simp only [Nat.cast_zero, mul_zero, zero_div, neg_zero, Complex.exp_zero, mul_one]
    rw [← Complex.ofReal_sum, hmean, Complex.ofReal_zero]
  have hPa := fin_dft_parseval hd_pos a
  have hPb := fin_dft_parseval hd_pos b
  have hstep :
      (5 - 4 * Real.cos (2 * Real.pi / (d : ℝ))) * ∑ k : Fin d, ‖ahat k‖ ^ 2 ≤
        ∑ k : Fin d, ‖bhat k‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [hshift_hat k, norm_mul, mul_pow, norm_two_sub_exp_mul_I_sq]
    by_cases hk0 : k.val = 0
    · have hk_eq : k = ⟨0, hd_pos⟩ := Fin.ext hk0
      rw [hk_eq, hahat0, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, mul_zero]
    · have hcos := cos_two_pi_mul_div_le hd hk0
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hmul : (d : ℝ) * ((5 - 4 * Real.cos (2 * Real.pi / (d : ℝ))) * ∑ r : Fin d, (a r) ^ 2) ≤
      (d : ℝ) * ∑ r : Fin d, (b r) ^ 2 := by
    have h1 : (d : ℝ) * ((5 - 4 * Real.cos (2 * Real.pi / (d : ℝ))) * ∑ r : Fin d, (a r) ^ 2) =
        (5 - 4 * Real.cos (2 * Real.pi / (d : ℝ))) * ((d : ℝ) * ∑ r : Fin d, (a r) ^ 2) := by ring
    rw [h1, ← hPa, ← hPb]
    exact hstep
  exact le_of_mul_le_mul_left hmul hd_posR

/-- `1 < 5 - 4 cos(2π / d)` for every `m ≥ 5` with `Nat.Coprime m 6`. -/
theorem one_lt_five_sub_four_cos_syrOrder {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6) :
    1 < 5 - 4 * Real.cos (2 * Real.pi / (syrOrder m : ℝ)) := by
  have hd3 : 3 ≤ syrOrder m := syrOrder_ge_three hm5 hm6
  have hd_pos : (0 : ℝ) < (syrOrder m : ℝ) := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hd3R : (3 : ℝ) ≤ (syrOrder m : ℝ) := by exact_mod_cast hd3
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, le_of_lt hpi⟩
  have hθ_mem : 2 * Real.pi / (syrOrder m : ℝ) ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hd_pos]
    nlinarith
  have hlt : Real.cos (2 * Real.pi / (syrOrder m : ℝ)) < Real.cos 0 :=
    Real.strictAntiOn_cos h0_mem hθ_mem (by positivity)
  rw [Real.cos_zero] at hlt
  linarith

theorem syrMu_pos {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6) : 0 < syrMu m := by
  unfold syrMu
  have h := one_lt_five_sub_four_cos_syrOrder hm5 hm6
  positivity

theorem syrMu_lt_one {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6) : syrMu m < 1 := by
  unfold syrMu
  have h := one_lt_five_sub_four_cos_syrOrder hm5 hm6
  have hsq : 1 < Real.sqrt (5 - 4 * Real.cos (2 * Real.pi / (syrOrder m : ℝ))) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) h
  exact inv_lt_one_of_one_lt₀ hsq

theorem syrMu_sq {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6) :
    (syrMu m) ^ 2 = (5 - 4 * Real.cos (2 * Real.pi / (syrOrder m : ℝ)))⁻¹ := by
  unfold syrMu
  have h := one_lt_five_sub_four_cos_syrOrder hm5 hm6
  rw [inv_pow, Real.sq_sqrt (by linarith)]

/-- **Exact Spectral Contraction on `V_1^⊥`**:
For EVERY `m ≥ 5` with `Nat.Coprime m 6` and EVERY `g : ZMod m → ℝ` with `orbitProj m g = 0`,
`‖S_m g‖_2^2 ≤ μ_m^2 * ‖g‖_2^2`. -/
theorem geomAvgOp_l2NormSq_le_on_perp {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6) [NeZero m]
    {g : ZMod m → ℝ} (hg : orbitProj m g = fun _ => 0) :
    l2NormSq m (geomAvgOp m g) ≤ (syrMu m) ^ 2 * l2NormSq m g := by
  set d := syrOrder m
  have hd3 : 3 ≤ d := syrOrder_ge_three hm5 hm6
  have hd_pos : 0 < d := by omega
  have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  set h : ZMod m → ℝ := geomAvgOp m g
  have hh_perp : orbitProj m h = fun _ => 0 := by
    dsimp only [h]
    rw [orbitProj_geomAvgOp hm6 g, hg]
    funext z
    unfold geomAvgOp
    simp
  have hsum_zero : ∀ z : ZMod m, ∑ r : Fin d, h ((2 : ZMod m)⁻¹ ^ r.val * z) = 0 := by
    intro z
    have hz := congrFun hh_perp z
    unfold orbitProj at hz
    have hinv_ne : ((d : ℝ)⁻¹) ≠ 0 := inv_ne_zero (ne_of_gt hd_posR)
    exact (mul_eq_zero.mp hz).resolve_left hinv_ne
  have hpt : ∀ z : ZMod m,
      (5 - 4 * Real.cos (2 * Real.pi / (d : ℝ))) *
          ∑ r : Fin d, (h ((2 : ZMod m)⁻¹ ^ r.val * z)) ^ 2 ≤
        ∑ r : Fin d, (2 * h ((2 : ZMod m)⁻¹ ^ r.val * z) -
          h ((2 : ZMod m)⁻¹ ^ ((r.val + 1) % d) * z)) ^ 2 := fun z =>
    fin_dft_shift_lower_bound hd3 (fun r => h ((2 : ZMod m)⁻¹ ^ r.val * z)) (hsum_zero z)
  have hsummed := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod m))) (fun z _ => hpt z)
  rw [← Finset.mul_sum] at hsummed
  have hlhs : ∑ z : ZMod m, ∑ r : Fin d, (h ((2 : ZMod m)⁻¹ ^ r.val * z)) ^ 2 =
      (d : ℝ) * l2NormSq m h := by
    rw [Finset.sum_comm]
    have hinner : ∀ r : Fin d,
        ∑ z : ZMod m, (h ((2 : ZMod m)⁻¹ ^ r.val * z)) ^ 2 = l2NormSq m h := fun r =>
      Equiv.sum_comp (mulInvTwoPowEquiv hm6 r.val) (fun w => (h w) ^ 2)
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hrhs :
      ∑ z : ZMod m, ∑ r : Fin d,
          (2 * h ((2 : ZMod m)⁻¹ ^ r.val * z) -
            h ((2 : ZMod m)⁻¹ ^ ((r.val + 1) % d) * z)) ^ 2 =
        (d : ℝ) * l2NormSq m g := by
    rw [Finset.sum_comm]
    have hinner : ∀ r : Fin d,
        ∑ z : ZMod m,
          (2 * h ((2 : ZMod m)⁻¹ ^ r.val * z) -
            h ((2 : ZMod m)⁻¹ ^ ((r.val + 1) % d) * z)) ^ 2 = l2NormSq m g := by
      intro r
      have hmod_pow : (2 : ZMod m)⁻¹ ^ ((r.val + 1) % d) = (2 : ZMod m)⁻¹ * (2 : ZMod m)⁻¹ ^ r.val := by
        have hr := r.isLt
        by_cases hlt : r.val + 1 < d
        · rw [Nat.mod_eq_of_lt hlt, pow_succ']
        · have heq : r.val + 1 = d := by omega
          rw [heq, Nat.mod_self, pow_zero, ← pow_succ', heq, invTwo_pow_syrOrder hm6]
      have hterm : ∀ z : ZMod m,
          2 * h ((2 : ZMod m)⁻¹ ^ r.val * z) - h ((2 : ZMod m)⁻¹ ^ ((r.val + 1) % d) * z) =
            unitShift m g ((2 : ZMod m)⁻¹ ^ r.val * z) := by
        intro z
        rw [hmod_pow, mul_assoc]
        exact two_sub_unitShift_geomAvgOp hm6 g ((2 : ZMod m)⁻¹ ^ r.val * z)
      simp_rw [hterm]
      exact (Equiv.sum_comp (mulInvTwoPowEquiv hm6 r.val) (fun w => (unitShift m g w) ^ 2)).trans
        (unitShift_l2NormSq hm6 g)
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hlhs, hrhs] at hsummed
  have h54_pos : 0 < 5 - 4 * Real.cos (2 * Real.pi / (d : ℝ)) := by
    linarith [one_lt_five_sub_four_cos_syrOrder hm5 hm6]
  have hdiv : (5 - 4 * Real.cos (2 * Real.pi / (d : ℝ))) * l2NormSq m h ≤ l2NormSq m g := by
    apply le_of_mul_le_mul_left _ hd_posR
    linarith
  rw [syrMu_sq hm5 hm6, inv_mul_eq_div, le_div_iff₀' h54_pos]
  exact hdiv

/-- **Exact Orthogonal-Decomposition Bound on `S_m`**:
For EVERY `m ≥ 5, Nat.Coprime m 6` and EVERY `f : ZMod m → ℝ`,
`‖S_m f‖_2^2 ≤ μ_m^2 * ‖f‖_2^2 + (1 - μ_m^2) * ‖P f‖_2^2`. -/
theorem geomAvgOp_l2NormSq_decomp {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6) [NeZero m]
    (f : ZMod m → ℝ) :
    l2NormSq m (geomAvgOp m f) ≤
      (syrMu m) ^ 2 * l2NormSq m f + (1 - (syrMu m) ^ 2) * l2NormSq m (orbitProj m f) := by
  have hPf_fixed : geomAvgOp m (orbitProj m f) = orbitProj m f :=
    geomAvgOp_eq_self_of_unitShift hm6 (orbitProj_unitShift hm6 f)
  have hP_Sf : orbitProj m (geomAvgOp m f) = orbitProj m f := by
    rw [orbitProj_geomAvgOp hm6 f, hPf_fixed]
  have hdiff : (fun z => geomAvgOp m f z - orbitProj m f z) =
      geomAvgOp m (fun z => f z - orbitProj m f z) := by
    funext z
    conv_lhs => rw [← hPf_fixed]
    unfold geomAvgOp
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub]
  have hpyth_Sf := orbitProj_pythagorean hm6 (geomAvgOp m f)
  rw [hP_Sf, hdiff] at hpyth_Sf
  have hperp := geomAvgOp_l2NormSq_le_on_perp hm5 hm6 (orbitProj_sub_self_zero hm6 f)
  have hpyth_f := orbitProj_pythagorean hm6 f
  nlinarith

/-- `K_m` is an `L^2`-contraction (`‖K_m f‖_2^2 ≤ ‖f‖_2^2`) on `ZMod m → ℝ`. -/
theorem syrOp_l2NormSq_le {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6) [NeZero m]
    (f : ZMod m → ℝ) :
    l2NormSq m (syrOp m f) ≤ l2NormSq m f := by
  rw [syrOp_eq_affine_comp_geomAvg, affineOp_l2NormSq hm6]
  have hdec := geomAvgOp_l2NormSq_decomp hm5 hm6 f
  have hpyth := orbitProj_pythagorean hm6 f
  have hnn : 0 ≤ l2NormSq m (fun z => f z - orbitProj m f z) :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmu_le : (syrMu m) ^ 2 ≤ 1 := by
    have h1 := syrMu_lt_one hm5 hm6
    have h0 := syrMu_pos hm5 hm6
    nlinarith
  nlinarith

end DoublyStochasticSyracuseOperator

/-!
===============================================================================
PART 2: 4-LINE UNIVERSAL ALL-`m` SPECTRAL GAP THEOREM (`‖K_m^2|_{L^2_0}‖_2 < 1`)
        CLOSED-FORM UNIVERSAL & SHARP `2×2` BOUNDS, `m = 5, 7`, & GEOMETRIC DECAY
===============================================================================
-/

section UniversalSpectralGap

/-! ### 2.1 4-Line Intersection Theorem `V_1 ∩ A_{3,1}^{-1}(V_1) = {0}` -/

/-- **4-Line Universal Intersection Theorem (`orbitInv_inter_affine_eq_zero`)**:
For EVERY `m ≥ 1` with `Nat.Coprime m 6`, if `f ∈ L^2_0(ZMod m)` satisfies BOTH
`U f = f` (`f(2⁻¹ z) = f(z)`) AND `U (A_{3,1} f) = A_{3,1} f` (`f(3(2⁻¹ x) + 1) = f(3 x + 1)`),
then `f = 0` identically! -/
theorem orbitInv_inter_affine_eq_zero {m : ℕ} (hm : Nat.Coprime m 6) [NeZero m]
    {f : ZMod m → ℝ}
    (hmean : ∑ z : ZMod m, f z = 0)
    (hfU : ∀ z : ZMod m, unitShift m f z = f z)
    (hAfU : ∀ x : ZMod m, unitShift m (affineOp m f) x = affineOp m f x) :
    f = fun _ => 0 := by
  have h2 := two_mul_inv_zmod' hm
  have h2' := inv_mul_two_zmod' hm
  have h3 := three_mul_inv_zmod' hm
  have hf2 : ∀ z : ZMod m, f (2 * z) = f z := by
    intro z
    have h := hfU (2 * z)
    unfold unitShift at h
    rw [← mul_assoc, h2', one_mul] at h
    exact h.symm
  have hAf2 : ∀ x : ZMod m, f (3 * (2 * x) + 1) = f (3 * x + 1) := by
    intro x
    have h := hAfU (2 * x)
    unfold unitShift affineOp at h
    rw [← mul_assoc (2 : ZMod m)⁻¹, h2', one_mul] at h
    exact h.symm
  have hstep : ∀ w : ZMod m, f (w - 1) = f w := by
    intro w
    set z : ZMod m := (2 : ZMod m)⁻¹ * w
    set x : ZMod m := (3 : ZMod m)⁻¹ * (z - 1)
    have h2z : 2 * z = w := by dsimp only [z]; rw [← mul_assoc, h2, one_mul]
    have h3x1 : 3 * x + 1 = z := by
      dsimp only [x]; rw [← mul_assoc, h3, one_mul, sub_add_cancel]
    have h32x1 : 3 * (2 * x) + 1 = w - 1 := by
      have : 3 * (2 * x) + 1 = 2 * (3 * x + 1) - 1 := by ring
      rw [this, h3x1, h2z]
    calc f (w - 1) = f (3 * (2 * x) + 1) := by rw [h32x1]
      _ = f (3 * x + 1) := hAf2 x
      _ = f z := by rw [h3x1]
      _ = f (2 * z) := (hf2 z).symm
      _ = f w := by rw [h2z]
  have hconst_nat : ∀ k : ℕ, f (k : ZMod m) = f 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hstep ((k + 1 : ℕ) : ZMod m)
      push_cast at h
      rw [add_sub_cancel_right] at h
      rw [Nat.cast_succ, ← h, ih]
  have hconst : ∀ w : ZMod m, f w = f 0 := by
    intro w
    rw [← ZMod.natCast_zmod_val w]
    exact hconst_nat w.val
  have hf0 : f 0 = 0 := by
    simp_rw [hconst] at hmean
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hmean
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    exact (mul_eq_zero.mp hmean).resolve_left hm_ne
  funext w
  rw [hconst w, hf0]

/-! ### 2.2 Strict Contraction Constant `c_m := ‖P_{V_1} A_{3,1} P_{V_1}‖_2 < 1` via Compactness -/

/-- The unit sphere `S_{V_1}` inside the `⟨2⟩`-invariant mean-zero subspace `V_1 ⊆ L^2_0(ZMod m)`. -/
def orbitInvSphere (m : ℕ) [NeZero m] : Set (ZMod m → ℝ) :=
  {u | (∑ z : ZMod m, u z = 0) ∧ (∀ z : ZMod m, unitShift m u z = u z) ∧ l2NormSq m u = 1}

/-- The overlap constant `c_m := ‖P_{V_1} A_{3,1} P_{V_1}‖_2`, defined via supremum on `S_{V_1}`. -/
noncomputable def syrOverlap (m : ℕ) [NeZero m] : ℝ :=
  Real.sqrt (sSup ((fun u => l2NormSq m (orbitProj m (affineOp m u))) '' orbitInvSphere m))

private theorem orbitInvSphere_nonempty {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6) [NeZero m] :
    (orbitInvSphere m).Nonempty := by
  let v : ZMod m → ℝ := fun z => (if z = 0 then (1 : ℝ) else 0) - 1 / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hv_mean : ∑ z : ZMod m, v z = 0 := by
    simp only [v, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    field_simp [ne_of_gt hm_pos]
    ring
  have hv_inv : ∀ z : ZMod m, unitShift m v z = v z := by
    intro z
    unfold unitShift
    dsimp only [v]
    have hiff : (2 : ZMod m)⁻¹ * z = 0 ↔ z = 0 := by
      constructor
      · intro h
        have h1 := congrArg (fun w => (2 : ZMod m) * w) h
        rwa [← mul_assoc, two_mul_inv_zmod' hm6, one_mul, mul_zero] at h1
      · intro h; rw [h, mul_zero]
    simp [hiff]
  have hv_norm_pos : 0 < l2NormSq m v := by
    have h0 : (v 0) ^ 2 ≤ l2NormSq m v :=
      Finset.single_le_sum (f := fun z => (v z) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
    have hv0 : v 0 = 1 - 1 / (m : ℝ) := by simp [v]
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
    have hv0_pos : 0 < v 0 := by
      rw [hv0, sub_pos, div_lt_one hm_pos]
      linarith
    exact lt_of_lt_of_le (sq_pos_of_pos hv0_pos) h0
  let s : ℝ := Real.sqrt (l2NormSq m v)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hv_norm_pos
  refine ⟨fun z => s⁻¹ * v z, ?_, ?_, ?_⟩
  · rw [← Finset.mul_sum, hv_mean, mul_zero]
  · intro z
    have h := hv_inv z
    unfold unitShift at h ⊢
    dsimp only
    rw [h]
  · unfold l2NormSq
    simp_rw [mul_pow, ← Finset.mul_sum]
    change (s⁻¹) ^ 2 * l2NormSq m v = 1
    rw [inv_pow, Real.sq_sqrt (le_of_lt hv_norm_pos), inv_mul_cancel₀ (ne_of_gt hv_norm_pos)]

private theorem continuous_finset_sum' {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Continuous (fun x => ∑ i ∈ s, f i x) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact hfa.add hfs

private theorem orbitInvSphere_isCompact {m : ℕ} [NeZero m] :
    IsCompact (orbitInvSphere m) := by
  have hcube : IsCompact (Set.univ.pi (fun _ : ZMod m => Set.Icc (-1 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have hsub : orbitInvSphere m ⊆ Set.univ.pi (fun _ : ZMod m => Set.Icc (-1 : ℝ) 1) := by
    intro u hu z _
    have hsq : (u z) ^ 2 ≤ 1 := by
      have hle := Finset.single_le_sum (f := fun w => (u w) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ z)
      have hnorm : ∑ w : ZMod m, (u w) ^ 2 = 1 := hu.2.2
      linarith
    exact ⟨by nlinarith, by nlinarith⟩
  have hclosed1 : IsClosed {u : ZMod m → ℝ | ∑ z : ZMod m, u z = 0} :=
    isClosed_eq (continuous_finset_sum' _ _ fun z _ => continuous_apply z) continuous_const
  have hclosed2 : IsClosed {u : ZMod m → ℝ | ∀ z : ZMod m, unitShift m u z = u z} := by
    have : {u : ZMod m → ℝ | ∀ z : ZMod m, unitShift m u z = u z} =
        ⋂ z : ZMod m, {u : ZMod m → ℝ | u ((2 : ZMod m)⁻¹ * z) = u z} := by
      ext u; simp [unitShift]
    rw [this]
    exact isClosed_iInter fun z =>
      isClosed_eq (continuous_apply ((2 : ZMod m)⁻¹ * z)) (continuous_apply z)
  have hclosed3 : IsClosed {u : ZMod m → ℝ | l2NormSq m u = 1} :=
    isClosed_eq (continuous_finset_sum' _ _ fun z _ => (continuous_apply z).pow 2) continuous_const
  have hclosed : IsClosed (orbitInvSphere m) := by
    have : orbitInvSphere m =
        {u : ZMod m → ℝ | ∑ z : ZMod m, u z = 0} ∩
          ({u : ZMod m → ℝ | ∀ z : ZMod m, unitShift m u z = u z} ∩
            {u : ZMod m → ℝ | l2NormSq m u = 1}) := by
      ext u; rfl
    rw [this]
    exact hclosed1.inter (hclosed2.inter hclosed3)
  exact hcube.of_isClosed_subset hclosed hsub

private theorem continuous_overlap_obj (m : ℕ) [NeZero m] :
    Continuous (fun u : ZMod m → ℝ => l2NormSq m (orbitProj m (affineOp m u))) := by
  unfold l2NormSq orbitProj affineOp
  refine continuous_finset_sum' _ _ fun z _ => ?_
  refine Continuous.pow ?_ 2
  refine continuous_const.mul ?_
  exact continuous_finset_sum' _ _ fun r _ => continuous_apply _

private theorem overlap_le_one_on_sphere {m : ℕ} (hm6 : Nat.Coprime m 6) [NeZero m]
    {u : ZMod m → ℝ} (hu : u ∈ orbitInvSphere m) :
    l2NormSq m (orbitProj m (affineOp m u)) ≤ 1 := by
  have hpyth := orbitProj_pythagorean hm6 (affineOp m u)
  rw [affineOp_l2NormSq hm6, hu.2.2] at hpyth
  have hnn : 0 ≤ l2NormSq m (fun z => affineOp m u z - orbitProj m (affineOp m u) z) :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

theorem syrOverlap_nonneg {m : ℕ} [NeZero m] : 0 ≤ syrOverlap m :=
  Real.sqrt_nonneg _

/-- Exact attainment of `c_m^2` on `orbitInvSphere m`. -/
private theorem exists_maximizer_syrOverlap {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6) [NeZero m] :
    ∃ u₀ ∈ orbitInvSphere m,
      l2NormSq m (orbitProj m (affineOp m u₀)) = (syrOverlap m) ^ 2 ∧
      ∀ u ∈ orbitInvSphere m, l2NormSq m (orbitProj m (affineOp m u)) ≤ (syrOverlap m) ^ 2 := by
  let F : (ZMod m → ℝ) → ℝ := fun u => l2NormSq m (orbitProj m (affineOp m u))
  obtain ⟨u₀, hu₀, hmax⟩ := orbitInvSphere_isCompact.exists_isMaxOn
    (orbitInvSphere_nonempty hm5 hm6) (continuous_overlap_obj m).continuousOn
  have hsup_eq : sSup (F '' orbitInvSphere m) = F u₀ := by
    apply le_antisymm
    · refine csSup_le ((orbitInvSphere_nonempty hm5 hm6).image F) ?_
      rintro _ ⟨u, hu, rfl⟩
      exact hmax hu
    · refine le_csSup ?_ ⟨u₀, hu₀, rfl⟩
      exact ⟨1, by rintro _ ⟨u, hu, rfl⟩; exact overlap_le_one_on_sphere hm6 hu⟩
  have hF_nn : 0 ≤ F u₀ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : (syrOverlap m) ^ 2 = F u₀ := by
    unfold syrOverlap
    rw [hsup_eq, Real.sq_sqrt hF_nn]
  refine ⟨u₀, hu₀, hsq.symm, fun u hu => ?_⟩
  rw [hsq]
  exact hmax hu

/-- **Strict Overlap Contraction (`syrOverlap_lt_one`)**:
For EVERY `m ≥ 5` with `Nat.Coprime m 6`, `0 ≤ c_m < 1` strictly! -/
theorem syrOverlap_lt_one {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6) [NeZero m] :
    syrOverlap m < 1 := by
  obtain ⟨u₀, hu₀, heq, _⟩ := exists_maximizer_syrOverlap hm5 hm6
  have hle1 : (syrOverlap m) ^ 2 ≤ 1 := by
    rw [← heq]
    exact overlap_le_one_on_sphere hm6 hu₀
  have hlt1 : (syrOverlap m) ^ 2 < 1 := by
    by_contra hge
    have hc1 : (syrOverlap m) ^ 2 = 1 := le_antisymm hle1 (not_lt.mp hge)
    have hpyth := orbitProj_pythagorean hm6 (affineOp m u₀)
    rw [affineOp_l2NormSq hm6, hu₀.2.2, heq, hc1] at hpyth
    have hdiff0 : l2NormSq m (fun z => affineOp m u₀ z - orbitProj m (affineOp m u₀) z) = 0 := by
      linarith
    have hAu_eq : ∀ z : ZMod m, affineOp m u₀ z = orbitProj m (affineOp m u₀) z := by
      intro z
      have hterm0 : (affineOp m u₀ z - orbitProj m (affineOp m u₀) z) ^ 2 = 0 := by
        have hle := Finset.single_le_sum
          (f := fun w => (affineOp m u₀ w - orbitProj m (affineOp m u₀) w) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ z)
        have hsum0 : ∑ w : ZMod m, (affineOp m u₀ w - orbitProj m (affineOp m u₀) w) ^ 2 = 0 := hdiff0
        have hnn := sq_nonneg (affineOp m u₀ z - orbitProj m (affineOp m u₀) z)
        linarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hterm0)
    have hAfU : ∀ x : ZMod m, unitShift m (affineOp m u₀) x = affineOp m u₀ x := by
      intro x
      have h1 : affineOp m u₀ = orbitProj m (affineOp m u₀) := funext hAu_eq
      rw [h1]
      exact orbitProj_unitShift hm6 _ x
    have hu0_zero : u₀ = fun _ => 0 :=
      orbitInv_inter_affine_eq_zero hm6 hu₀.1 hu₀.2.1 hAfU
    have hnorm0 : l2NormSq m u₀ = 0 := by simp [hu0_zero, l2NormSq]
    linarith [hu₀.2.2]
  have hnn := syrOverlap_nonneg (m := m)
  nlinarith

/-- Homogeneous overlap bound on `V_1`: `‖P (A_{3,1} u)‖_2^2 ≤ c_m^2 * ‖u‖_2^2` for every `u ∈ V_1`. -/
theorem orbitProj_affineOp_l2NormSq_le {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6) [NeZero m]
    {u : ZMod m → ℝ}
    (hmean : ∑ z : ZMod m, u z = 0)
    (huU : ∀ z : ZMod m, unitShift m u z = u z) :
    l2NormSq m (orbitProj m (affineOp m u)) ≤ (syrOverlap m) ^ 2 * l2NormSq m u := by
  by_cases hnorm : l2NormSq m u = 0
  · have hu0 : u = fun _ => 0 := by
      funext z
      have hle := Finset.single_le_sum (f := fun w => (u w) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ z)
      have hsum0 : ∑ w : ZMod m, (u w) ^ 2 = 0 := hnorm
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    simp [hu0, l2NormSq, orbitProj, affineOp]
  · have hpos : 0 < l2NormSq m u :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hnorm)
    set s : ℝ := Real.sqrt (l2NormSq m u)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
    let v : ZMod m → ℝ := fun z => s⁻¹ * u z
    have hv_mem : v ∈ orbitInvSphere m := by
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [v]; rw [← Finset.mul_sum, hmean, mul_zero]
      · intro z
        have h := huU z
        unfold unitShift at h ⊢
        dsimp only [v]
        rw [h]
      · unfold l2NormSq; dsimp only [v]
        simp_rw [mul_pow, ← Finset.mul_sum]
        change (s⁻¹) ^ 2 * l2NormSq m u = 1
        rw [inv_pow, Real.sq_sqrt (le_of_lt hpos), inv_mul_cancel₀ (ne_of_gt hpos)]
    obtain ⟨_, _, _, hmax⟩ := exists_maximizer_syrOverlap hm5 hm6
    have hv_bound := hmax v hv_mem
    have hscale : l2NormSq m (orbitProj m (affineOp m v)) =
        (s⁻¹) ^ 2 * l2NormSq m (orbitProj m (affineOp m u)) := by
      unfold l2NormSq orbitProj affineOp
      dsimp only [v]
      have hlin : ∀ z : ZMod m,
          ((syrOrder m : ℝ)⁻¹ * ∑ r : Fin (syrOrder m), s⁻¹ * u (3 * ((2 : ZMod m)⁻¹ ^ r.val * z) + 1)) ^ 2 =
          (s⁻¹) ^ 2 * (((syrOrder m : ℝ)⁻¹ * ∑ r : Fin (syrOrder m), u (3 * ((2 : ZMod m)⁻¹ ^ r.val * z) + 1)) ^ 2) := by
        intro z
        rw [← Finset.mul_sum]
        ring
      simp_rw [hlin, ← Finset.mul_sum]
    rw [hscale, inv_pow, Real.sq_sqrt (le_of_lt hpos)] at hv_bound
    have hmul := mul_le_mul_of_nonneg_right hv_bound (le_of_lt hpos)
    rwa [mul_right_comm, inv_mul_cancel₀ (ne_of_gt hpos), one_mul] at hmul

/-! ### 2.3 Universal & Sharp `2×2` Closed-Form 2-Step Spectral Gap Theorems -/

/-- Universal closed-form 2-step contraction rate `ρ_m := √(1 - (1 - μ_m^2)(1 - c_m)^2 / 4)`. -/
noncomputable def syrTwoStepRate (m : ℕ) [NeZero m] : ℝ :=
  Real.sqrt (1 - (1 - (syrMu m) ^ 2) * (1 - syrOverlap m) ^ 2 / 4)

/-- Sharp `2×2` closed-form 2-step contraction rate squared:
`μ_m^2 + ((1 - μ_m^2)/2)(c_m^2 + c_m √(c_m^2 + 4 μ_m^2))`. -/
noncomputable def syrTwoStepSharpSq (m : ℕ) [NeZero m] : ℝ :=
  (syrMu m) ^ 2 +
    ((1 - (syrMu m) ^ 2) / 2) *
      ((syrOverlap m) ^ 2 + syrOverlap m * Real.sqrt ((syrOverlap m) ^ 2 + 4 * (syrMu m) ^ 2))

theorem syrTwoStepRate_pos {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6) [NeZero m] :
    0 < syrTwoStepRate m := by
  unfold syrTwoStepRate
  have hmu0 := syrMu_pos hm5 hm6
  have hmu1 := syrMu_lt_one hm5 hm6
  have hc0 := syrOverlap_nonneg (m := m)
  have hc1 := syrOverlap_lt_one hm5 hm6
  have hprod : (1 - (syrMu m) ^ 2) * (1 - syrOverlap m) ^ 2 / 4 < 1 := by
    have h1 : 1 - (syrMu m) ^ 2 ≤ 1 := by nlinarith
    have h2 : (1 - syrOverlap m) ^ 2 ≤ 1 := by nlinarith
    have h3 : (1 - (syrMu m) ^ 2) * (1 - syrOverlap m) ^ 2 ≤ 1 := by nlinarith
    linarith
  exact Real.sqrt_pos.mpr (by linarith)

theorem syrTwoStepRate_lt_one {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6) [NeZero m] :
    syrTwoStepRate m < 1 := by
  unfold syrTwoStepRate
  have hmu0 := syrMu_pos hm5 hm6
  have hmu1 := syrMu_lt_one hm5 hm6
  have hc1 := syrOverlap_lt_one hm5 hm6
  have hpos : 0 < (1 - (syrMu m) ^ 2) * (1 - syrOverlap m) ^ 2 / 4 := by
    have h1 : 0 < 1 - (syrMu m) ^ 2 := by nlinarith
    have h2 : 0 < (1 - syrOverlap m) ^ 2 := sq_pos_of_pos (by linarith)
    positivity
  have hnn : 0 ≤ 1 - (1 - (syrMu m) ^ 2) * (1 - syrOverlap m) ^ 2 / 4 := by
    have h0 := syrOverlap_nonneg (m := m)
    have h1 : 1 - (syrMu m) ^ 2 ≤ 1 := by nlinarith
    have h2 : (1 - syrOverlap m) ^ 2 ≤ 1 := by nlinarith
    have h3 : (1 - (syrMu m) ^ 2) * (1 - syrOverlap m) ^ 2 ≤ 1 := by nlinarith
    linarith
  conv_rhs => rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt hnn (by linarith)

/-- Triangle inequality for `l2Norm`: `‖f + g‖_2 ≤ ‖f‖_2 + ‖g‖_2`. -/
private theorem l2Norm_add_le {m : ℕ} [NeZero m] (f g : ZMod m → ℝ) :
    l2Norm m (fun z => f z + g z) ≤ l2Norm m f + l2Norm m g := by
  have hcs : l2Inner m f g ≤ l2Norm m f * l2Norm m g := by
    have hcs_sq : (l2Inner m f g) ^ 2 ≤ l2NormSq m f * l2NormSq m g := by
      unfold l2Inner l2NormSq
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
    have hnn_f : 0 ≤ l2NormSq m f := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn_g : 0 ≤ l2NormSq m g := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq_eq : (l2Norm m f * l2Norm m g) ^ 2 = l2NormSq m f * l2NormSq m g := by
      unfold l2Norm
      rw [mul_pow, Real.sq_sqrt hnn_f, Real.sq_sqrt hnn_g]
    have hnn_prod : 0 ≤ l2Norm m f * l2Norm m g := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  have hexp : l2NormSq m (fun z => f z + g z) =
      l2NormSq m f + 2 * l2Inner m f g + l2NormSq m g := by
    unfold l2NormSq l2Inner
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => by ring
  have hnn_f : 0 ≤ l2NormSq m f := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnn_g : 0 ≤ l2NormSq m g := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : l2NormSq m (fun z => f z + g z) ≤ (l2Norm m f + l2Norm m g) ^ 2 := by
    have h1 : (l2Norm m f + l2Norm m g) ^ 2 =
        l2NormSq m f + 2 * (l2Norm m f * l2Norm m g) + l2NormSq m g := by
      unfold l2Norm
      rw [add_sq, Real.sq_sqrt hnn_f, Real.sq_sqrt hnn_g]
      ring
    linarith
  have hnn_sum : 0 ≤ l2Norm m f + l2Norm m g := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  unfold l2Norm
  calc Real.sqrt (l2NormSq m (fun z => f z + g z))
      ≤ Real.sqrt ((l2Norm m f + l2Norm m g) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = l2Norm m f + l2Norm m g := Real.sqrt_sq hnn_sum

/-- Core two-step quadratic form bound in terms of `x = ‖P f‖_2` and `y = ‖f - P f‖_2`. -/
private theorem syrOp_twoStep_two_bounds {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6) [NeZero m]
    {f : ZMod m → ℝ} (hf : ∑ z : ZMod m, f z = 0) :
    let x := l2Norm m (orbitProj m f)
    let y := l2Norm m (fun z => f z - orbitProj m f z)
    let μ := syrMu m
    let c := syrOverlap m
    x ^ 2 + y ^ 2 = l2NormSq m f ∧
    l2NormSq m (syrOp m (syrOp m f)) ≤ x ^ 2 + μ ^ 2 * y ^ 2 ∧
    l2NormSq m (syrOp m (syrOp m f)) ≤ μ ^ 2 * (x ^ 2 + μ ^ 2 * y ^ 2) + (1 - μ ^ 2) * (c * x + μ * y) ^ 2 := by
  set u : ZMod m → ℝ := orbitProj m f
  set v : ZMod m → ℝ := fun z => f z - orbitProj m f z
  set w : ZMod m → ℝ := geomAvgOp m v
  set g : ZMod m → ℝ := geomAvgOp m f
  set x : ℝ := l2Norm m u
  set y : ℝ := l2Norm m v
  set μ : ℝ := syrMu m
  set c : ℝ := syrOverlap m
  have hx2 : x ^ 2 = l2NormSq m u := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hy2 : y ^ 2 = l2NormSq m v := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hpyth : x ^ 2 + y ^ 2 = l2NormSq m f := by
    rw [hx2, hy2]
    exact (orbitProj_pythagorean hm6 f).symm
  have hu_mean : ∑ z : ZMod m, u z = 0 := by
    dsimp only [u]; rw [orbitProj_sum_preserve hm6 f, hf]
  have hu_inv : ∀ z : ZMod m, unitShift m u z = u z := orbitProj_unitShift hm6 f
  have hSu : geomAvgOp m u = u := geomAvgOp_eq_self_of_unitShift hm6 hu_inv
  have hg_eq : g = fun z => u z + w z := by
    funext z
    have hf_eq : f = fun t => u t + v t := by funext t; dsimp only [u, v]; ring
    dsimp only [g, w]
    conv_lhs => rw [hf_eq]
    conv_rhs => rw [← hSu]
    unfold geomAvgOp
    simp_rw [mul_add, Finset.sum_add_distrib, mul_add]
  have hw_perp : orbitProj m w = fun _ => 0 := by
    dsimp only [w]
    rw [orbitProj_geomAvgOp hm6 v, orbitProj_sub_self_zero hm6 f]
    funext z; unfold geomAvgOp; simp
  have hw_le : l2NormSq m w ≤ μ ^ 2 * y ^ 2 := by
    rw [hy2]
    exact geomAvgOp_l2NormSq_le_on_perp hm5 hm6 (orbitProj_sub_self_zero hm6 f)
  have hw_norm_le : l2Norm m w ≤ μ * y := by
    unfold l2Norm
    calc Real.sqrt (l2NormSq m w)
        ≤ Real.sqrt (μ ^ 2 * y ^ 2) := Real.sqrt_le_sqrt hw_le
      _ = Real.sqrt ((μ * y) ^ 2) := by rw [mul_pow]
      _ = μ * y := Real.sqrt_sq (mul_nonneg (le_of_lt (syrMu_pos hm5 hm6)) (Real.sqrt_nonneg _))
  have hg_normSq : l2NormSq m g = x ^ 2 + l2NormSq m w := by
    have hg_P : orbitProj m g = u := by
      dsimp only [g, u]
      rw [orbitProj_geomAvgOp hm6 f, geomAvgOp_eq_self_of_unitShift hm6 (orbitProj_unitShift hm6 f)]
    have hg_diff : (fun z => g z - u z) = w := by
      funext z; rw [hg_eq]; ring
    have hpg := orbitProj_pythagorean hm6 g
    rw [hg_P, hg_diff, ← hx2] at hpg
    exact hpg
  have hg_le : l2NormSq m g ≤ x ^ 2 + μ ^ 2 * y ^ 2 := by linarith
  have hK2_eq : l2NormSq m (syrOp m (syrOp m f)) = l2NormSq m (geomAvgOp m (affineOp m g)) := by
    rw [syrOp_eq_affine_comp_geomAvg, affineOp_l2NormSq hm6]
    rfl
  -- Bound (A)
  have hA : l2NormSq m (syrOp m (syrOp m f)) ≤ x ^ 2 + μ ^ 2 * y ^ 2 := by
    have h1 := syrOp_l2NormSq_le hm5 hm6 (syrOp m f)
    have h2 : l2NormSq m (syrOp m f) = l2NormSq m g := by
      rw [syrOp_eq_affine_comp_geomAvg, affineOp_l2NormSq hm6]
    rw [h2] at h1
    exact le_trans h1 hg_le
  -- Bound (B)
  have hPAg_split : orbitProj m (affineOp m g) =
      fun z => orbitProj m (affineOp m u) z + orbitProj m (affineOp m w) z := by
    funext z; rw [hg_eq]
    unfold orbitProj affineOp
    simp_rw [Finset.sum_add_distrib, mul_add]
  have hPAu_le : l2Norm m (orbitProj m (affineOp m u)) ≤ c * x := by
    have hsq := orbitProj_affineOp_l2NormSq_le hm5 hm6 hu_mean hu_inv
    rw [← hx2] at hsq
    unfold l2Norm
    calc Real.sqrt (l2NormSq m (orbitProj m (affineOp m u)))
        ≤ Real.sqrt (c ^ 2 * x ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt ((c * x) ^ 2) := by rw [mul_pow]
      _ = c * x := Real.sqrt_sq (mul_nonneg (syrOverlap_nonneg (m := m)) (Real.sqrt_nonneg _))
  have hPAw_le : l2Norm m (orbitProj m (affineOp m w)) ≤ μ * y := by
    have hpyth_w := orbitProj_pythagorean hm6 (affineOp m w)
    rw [affineOp_l2NormSq hm6] at hpyth_w
    have hnn : 0 ≤ l2NormSq m (fun z => affineOp m w z - orbitProj m (affineOp m w) z) :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hle : l2NormSq m (orbitProj m (affineOp m w)) ≤ l2NormSq m w := by linarith
    exact le_trans (Real.sqrt_le_sqrt hle) hw_norm_le
  have hPAg_norm : l2Norm m (orbitProj m (affineOp m g)) ≤ c * x + μ * y := by
    rw [hPAg_split]
    exact le_trans (l2Norm_add_le _ _) (add_le_add hPAu_le hPAw_le)
  have hPAg_sq : l2NormSq m (orbitProj m (affineOp m g)) ≤ (c * x + μ * y) ^ 2 := by
    have hnn1 : 0 ≤ l2Norm m (orbitProj m (affineOp m g)) := Real.sqrt_nonneg _
    have hsq1 : (l2Norm m (orbitProj m (affineOp m g))) ^ 2 =
        l2NormSq m (orbitProj m (affineOp m g)) :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    nlinarith
  have hB : l2NormSq m (syrOp m (syrOp m f)) ≤
      μ ^ 2 * (x ^ 2 + μ ^ 2 * y ^ 2) + (1 - μ ^ 2) * (c * x + μ * y) ^ 2 := by
    rw [hK2_eq]
    have hdec := geomAvgOp_l2NormSq_decomp hm5 hm6 (affineOp m g)
    rw [affineOp_l2NormSq hm6] at hdec
    have hmu1 : 0 ≤ 1 - μ ^ 2 := by
      have h1 := syrMu_lt_one hm5 hm6
      have h0 := syrMu_pos hm5 hm6
      nlinarith
    have h1 := mul_le_mul_of_nonneg_left hg_le (sq_nonneg μ)
    have h2 := mul_le_mul_of_nonneg_left hPAg_sq hmu1
    linarith
  exact ⟨hpyth, hA, hB⟩

/-- **Universal Closed-Form 2-Step Spectral Gap Theorem (`syrOp_twoStep_l2NormSq_universal`)**:
For EVERY `m ≥ 5` with `Nat.Coprime m 6` and EVERY mean-zero `f : ZMod m → ℝ` (`∑ f = 0`),
`‖K_m^2 f‖_2^2 ≤ (1 - (1 - μ_m^2)(1 - c_m)^2 / 4) * ‖f‖_2^2`, with strict contraction `< 1`! -/
theorem syrOp_twoStep_l2NormSq_universal {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6) [NeZero m]
    {f : ZMod m → ℝ} (hf : ∑ z : ZMod m, f z = 0) :
    l2NormSq m (syrOp m (syrOp m f)) ≤ (syrTwoStepRate m) ^ 2 * l2NormSq m f := by
  obtain ⟨hpyth, hA, hB⟩ := syrOp_twoStep_two_bounds hm5 hm6 hf
  set x := l2Norm m (orbitProj m f)
  set y := l2Norm m (fun z => f z - orbitProj m f z)
  set μ := syrMu m
  set c := syrOverlap m
  set R := l2Norm m f
  have hR2 : R ^ 2 = l2NormSq m f := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hx_nn : 0 ≤ x := Real.sqrt_nonneg _
  have hy_nn : 0 ≤ y := Real.sqrt_nonneg _
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hmu0 : 0 < μ := syrMu_pos hm5 hm6
  have hmu1 : μ < 1 := syrMu_lt_one hm5 hm6
  have hc0 : 0 ≤ c := syrOverlap_nonneg (m := m)
  have hc1 : c < 1 := syrOverlap_lt_one hm5 hm6
  have hrate_sq : (syrTwoStepRate m) ^ 2 = 1 - (1 - μ ^ 2) * (1 - c) ^ 2 / 4 := by
    unfold syrTwoStepRate
    have hnn : 0 ≤ 1 - (1 - μ ^ 2) * (1 - c) ^ 2 / 4 := by
      have h1 : 1 - μ ^ 2 ≤ 1 := by nlinarith
      have h2 : (1 - c) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    exact Real.sq_sqrt hnn
  rw [hrate_sq, ← hR2]
  have hmu2_le1 : μ ^ 2 ≤ 1 := by nlinarith
  have h1m_nn : 0 ≤ 1 - μ ^ 2 := by linarith
  have hR2_eq : x ^ 2 + y ^ 2 = R ^ 2 := by linarith
  by_cases hy_big : ((1 - c) / 2) * R ≤ y
  · have h1c_nn : 0 ≤ ((1 - c) / 2) * R := mul_nonneg (by linarith) hR_nn
    have hy2_ge : ((1 - c) ^ 2 / 4) * R ^ 2 ≤ y ^ 2 := by
      have hsq : (((1 - c) / 2) * R) ^ 2 ≤ y ^ 2 := by
        rw [sq, sq]; exact mul_self_le_mul_self h1c_nn hy_big
      linarith [show (((1 - c) / 2) * R) ^ 2 = ((1 - c) ^ 2 / 4) * R ^ 2 by ring]
    have h1 : x ^ 2 + μ ^ 2 * y ^ 2 = R ^ 2 - (1 - μ ^ 2) * y ^ 2 := by
      linarith [show R ^ 2 - (1 - μ ^ 2) * y ^ 2 = (x ^ 2 + y ^ 2) - (1 - μ ^ 2) * y ^ 2 by rw [hR2_eq]]
    have h2 : (1 - μ ^ 2) * (((1 - c) ^ 2 / 4) * R ^ 2) ≤ (1 - μ ^ 2) * y ^ 2 :=
      mul_le_mul_of_nonneg_left hy2_ge h1m_nn
    have h3 : (1 - (1 - μ ^ 2) * (1 - c) ^ 2 / 4) * R ^ 2 =
        R ^ 2 - (1 - μ ^ 2) * (((1 - c) ^ 2 / 4) * R ^ 2) := by ring
    linarith
  · have hy_lt : y ≤ ((1 - c) / 2) * R := le_of_not_ge hy_big
    have hx_le_R : x ≤ R := by
      have hx2_le : x ^ 2 ≤ R ^ 2 := by linarith [sq_nonneg y]
      nlinarith
    have hlin : c * x + μ * y ≤ ((1 + c) / 2) * R := by
      have h1 : c * x ≤ c * R := mul_le_mul_of_nonneg_left hx_le_R hc0
      have h2 : μ * y ≤ 1 * y := mul_le_mul_of_nonneg_right (le_of_lt hmu1) hy_nn
      linarith
    have hlin_nn : 0 ≤ c * x + μ * y := by positivity
    have hlin_sq : (c * x + μ * y) ^ 2 ≤ ((1 + c) / 2) ^ 2 * R ^ 2 := by
      have hsq : (c * x + μ * y) ^ 2 ≤ (((1 + c) / 2) * R) ^ 2 := by
        rw [sq, sq]; exact mul_self_le_mul_self hlin_nn hlin
      linarith [show (((1 + c) / 2) * R) ^ 2 = ((1 + c) / 2) ^ 2 * R ^ 2 by ring]
    have hg_le_R2 : x ^ 2 + μ ^ 2 * y ^ 2 ≤ R ^ 2 := by
      have hmy : μ ^ 2 * y ^ 2 ≤ 1 * y ^ 2 := mul_le_mul_of_nonneg_right hmu2_le1 (sq_nonneg y)
      linarith
    have hstep1 : l2NormSq m (syrOp m (syrOp m f)) ≤
        (μ ^ 2 + (1 - μ ^ 2) * ((1 + c) / 2) ^ 2) * R ^ 2 := by
      have hB1 : μ ^ 2 * (x ^ 2 + μ ^ 2 * y ^ 2) ≤ μ ^ 2 * R ^ 2 :=
        mul_le_mul_of_nonneg_left hg_le_R2 (sq_nonneg μ)
      have hB2 : (1 - μ ^ 2) * (c * x + μ * y) ^ 2 ≤ (1 - μ ^ 2) * (((1 + c) / 2) ^ 2 * R ^ 2) :=
        mul_le_mul_of_nonneg_left hlin_sq h1m_nn
      have hfac : μ ^ 2 * R ^ 2 + (1 - μ ^ 2) * (((1 + c) / 2) ^ 2 * R ^ 2) =
          (μ ^ 2 + (1 - μ ^ 2) * ((1 + c) / 2) ^ 2) * R ^ 2 := by ring
      linarith
    have hcomp : μ ^ 2 + (1 - μ ^ 2) * ((1 + c) / 2) ^ 2 ≤
        1 - (1 - μ ^ 2) * (1 - c) ^ 2 / 4 := by
      have hdiff : (1 - (1 - μ ^ 2) * (1 - c) ^ 2 / 4) -
          (μ ^ 2 + (1 - μ ^ 2) * ((1 + c) / 2) ^ 2) =
          (1 - μ ^ 2) * (1 - c) * (1 + c) / 2 := by ring
      have hpos : 0 ≤ (1 - μ ^ 2) * (1 - c) * (1 + c) / 2 := by
        have : 0 ≤ 1 - c := by linarith
        have : 0 ≤ 1 + c := by linarith
        positivity
      linarith
    exact le_trans hstep1 (mul_le_mul_of_nonneg_right hcomp (sq_nonneg R))

/-- **Sharp `2×2` Matrix 2-Step Spectral Bound (`syrOp_twoStep_l2NormSq_sharp`)**:
For EVERY `m ≥ 5` with `Nat.Coprime m 6` and EVERY mean-zero `f : ZMod m → ℝ`,
`‖K_m^2 f‖_2^2 ≤ (μ_m^2 + ((1 - μ_m^2)/2)(c_m^2 + c_m √(c_m^2 + 4 μ_m^2))) * ‖f‖_2^2`. -/
theorem syrOp_twoStep_l2NormSq_sharp {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6) [NeZero m]
    {f : ZMod m → ℝ} (hf : ∑ z : ZMod m, f z = 0) :
    l2NormSq m (syrOp m (syrOp m f)) ≤ syrTwoStepSharpSq m * l2NormSq m f := by
  obtain ⟨hpyth, _, hB⟩ := syrOp_twoStep_two_bounds hm5 hm6 hf
  set x := l2Norm m (orbitProj m f)
  set y := l2Norm m (fun z => f z - orbitProj m f z)
  set μ := syrMu m
  set c := syrOverlap m
  have hmu0 : 0 < μ := syrMu_pos hm5 hm6
  have hmu1 : μ < 1 := syrMu_lt_one hm5 hm6
  have hc0 : 0 ≤ c := syrOverlap_nonneg (m := m)
  have hquad :
      c ^ 2 * x ^ 2 + 2 * c * μ * x * y ≤
        ((c ^ 2 + c * Real.sqrt (c ^ 2 + 4 * μ ^ 2)) / 2) * (x ^ 2 + y ^ 2) := by
    by_cases hc_zero : c = 0
    · simp [hc_zero]
    · have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc_zero)
      set t : ℝ := (c + Real.sqrt (c ^ 2 + 4 * μ ^ 2)) / 2
      have ht_pos : 0 < t := by
        have : 0 ≤ Real.sqrt (c ^ 2 + 4 * μ ^ 2) := Real.sqrt_nonneg _
        dsimp only [t]; linarith
      have ht_quad : t ^ 2 - c * t = μ ^ 2 := by
        dsimp only [t]
        have hsq : Real.sqrt (c ^ 2 + 4 * μ ^ 2) ^ 2 = c ^ 2 + 4 * μ ^ 2 :=
          Real.sq_sqrt (by positivity)
        nlinarith
      have hct_eq : c * t = (c ^ 2 + c * Real.sqrt (c ^ 2 + 4 * μ ^ 2)) / 2 := by
        dsimp only [t]; ring
      rw [← hct_eq]
      have hct_pos : 0 < c * t := mul_pos hc_pos ht_pos
      have hperf : (c * t) * (c * t * (x ^ 2 + y ^ 2) - (c ^ 2 * x ^ 2 + 2 * c * μ * x * y)) =
          (c * μ * x - c * t * y) ^ 2 := by
        have h1 : c * t * (c * t - c ^ 2) = c ^ 2 * μ ^ 2 := by nlinarith [ht_quad]
        nlinarith
      have hdiff_nn : 0 ≤ c * t * (x ^ 2 + y ^ 2) - (c ^ 2 * x ^ 2 + 2 * c * μ * x * y) := by
        have hsq_nn : 0 ≤ (c * μ * x - c * t * y) ^ 2 := sq_nonneg _
        nlinarith
      linarith
  have hexp :
      μ ^ 2 * (x ^ 2 + μ ^ 2 * y ^ 2) + (1 - μ ^ 2) * (c * x + μ * y) ^ 2 =
        μ ^ 2 * (x ^ 2 + y ^ 2) + (1 - μ ^ 2) * (c ^ 2 * x ^ 2 + 2 * c * μ * x * y) := by ring
  have h1m_nn : 0 ≤ 1 - μ ^ 2 := by nlinarith
  unfold syrTwoStepSharpSq
  have hfin :
      μ ^ 2 * (x ^ 2 + y ^ 2) + (1 - μ ^ 2) * (c ^ 2 * x ^ 2 + 2 * c * μ * x * y) ≤
        (μ ^ 2 + ((1 - μ ^ 2) / 2) * (c ^ 2 + c * Real.sqrt (c ^ 2 + 4 * μ ^ 2))) * (x ^ 2 + y ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hquad h1m_nn
    linarith
  rw [← hpyth]
  linarith

/-! ### 2.4 Concrete Certified Spectral Gaps for `m = 5` (`< 3 / 5`) and `m = 7` (`< 7 / 10`) -/

private theorem syrOrder_five : syrOrder 5 = 4 := by
  unfold syrOrder
  rw [orderOf_eq_iff (by decide : 0 < 4)]
  refine ⟨by decide, fun k hk hpos => ?_⟩
  interval_cases k <;> decide

private theorem syrOrder_seven : syrOrder 7 = 3 := by
  unfold syrOrder
  rw [orderOf_eq_iff (by decide : 0 < 3)]
  refine ⟨by decide, fun k hk hpos => ?_⟩
  interval_cases k <;> decide

private theorem invTwo_zmod_five : (2 : ZMod 5)⁻¹ = 3 := by
  have h2 := two_mul_inv_zmod' (by decide : Nat.Coprime 5 6)
  have h32 : (3 : ZMod 5) * 2 = 1 := by decide
  calc (2 : ZMod 5)⁻¹ = 1 * (2 : ZMod 5)⁻¹ := (one_mul _).symm
    _ = ((3 : ZMod 5) * 2) * (2 : ZMod 5)⁻¹ := by rw [h32]
    _ = 3 * (2 * (2 : ZMod 5)⁻¹) := by ring
    _ = 3 := by rw [h2, mul_one]

private theorem invTwo_zmod_seven : (2 : ZMod 7)⁻¹ = 4 := by
  have h2 := two_mul_inv_zmod' (by decide : Nat.Coprime 7 6)
  have h42 : (4 : ZMod 7) * 2 = 1 := by decide
  calc (2 : ZMod 7)⁻¹ = 1 * (2 : ZMod 7)⁻¹ := (one_mul _).symm
    _ = ((4 : ZMod 7) * 2) * (2 : ZMod 7)⁻¹ := by rw [h42]
    _ = 4 * (2 * (2 : ZMod 7)⁻¹) := by ring
    _ = 4 := by rw [h2, mul_one]

private theorem sum_zmod_five (g : ZMod 5 → ℝ) :
    ∑ z : ZMod 5, g z = g 0 + g 1 + g 2 + g 3 + g 4 := by
  have hu : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
  rw [hu]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private theorem sum_zmod_seven (g : ZMod 7 → ℝ) :
    ∑ z : ZMod 7, g z = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 := by
  have hu : (Finset.univ : Finset (ZMod 7)) = {0, 1, 2, 3, 4, 5, 6} := by decide
  rw [hu]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- Exact `μ_5^2 = 1 / 5` (`d = 4`, `cos(π/2) = 0`). -/
theorem syrMu_five_sq : (syrMu 5) ^ 2 = 1 / 5 := by
  rw [syrMu_sq (by decide) (by decide), syrOrder_five]
  have harg : 2 * Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 2 := by push_cast; ring
  rw [harg, Real.cos_pi_div_two]
  norm_num

/-- Exact `μ_7^2 = 1 / 7` (`d = 3`, `cos(2π/3) = -1/2`). -/
theorem syrMu_seven_sq : (syrMu 7) ^ 2 = 1 / 7 := by
  rw [syrMu_sq (by decide) (by decide), syrOrder_seven]
  have harg : 2 * Real.pi / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 := by push_cast; ring
  rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

/-- Exact `c_5^2 = 1 / 16` (`c_5 = 1 / 4`). -/
theorem syrOverlap_five_sq : (syrOverlap 5) ^ 2 = 1 / 16 := by
  have hm6 : Nat.Coprime 5 6 := by decide
  have hident : ∀ u ∈ orbitInvSphere 5,
      l2NormSq 5 (orbitProj 5 (affineOp 5 u)) = (1 / 16 : ℝ) := by
    intro u hu
    have hinv := hu.2.1
    have hmean := hu.1
    have hnorm := hu.2.2
    have h2 : u 2 = u 1 := by
      have h := hinv 2; unfold unitShift at h
      rw [invTwo_zmod_five, show (3 : ZMod 5) * 2 = 1 by decide] at h
      exact h.symm
    have h4 : u 4 = u 2 := by
      have h := hinv 4; unfold unitShift at h
      rw [invTwo_zmod_five, show (3 : ZMod 5) * 4 = 2 by decide] at h
      exact h.symm
    have h3 : u 3 = u 4 := by
      have h := hinv 3; unfold unitShift at h
      rw [invTwo_zmod_five, show (3 : ZMod 5) * 3 = 4 by decide] at h
      exact h.symm
    have hsum5 : u 0 + u 1 + u 2 + u 3 + u 4 = 0 := by
      rw [← sum_zmod_five]; exact hmean
    have hnorm5 : (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2 + (u 4) ^ 2 = 1 := by
      rw [← sum_zmod_five (fun z => (u z) ^ 2)]; exact hnorm
    have hu0 : u 0 = -4 * u 1 := by linarith
    have hu1_sq : (u 1) ^ 2 = 1 / 20 := by
      have h1 : (u 0) ^ 2 = 16 * (u 1) ^ 2 := by rw [hu0]; ring
      have h2' : (u 2) ^ 2 = (u 1) ^ 2 := by rw [h2]
      have h4' : (u 4) ^ 2 = (u 1) ^ 2 := by rw [h4, h2]
      have h3' : (u 3) ^ 2 = (u 1) ^ 2 := by rw [h3, h4, h2]
      linarith
    have hP : ∀ z : ZMod 5,
        orbitProj 5 (affineOp 5 u) z =
          (1 / 4 : ℝ) * (u (3 * z + 1) + u (3 * (3 * z) + 1) + u (3 * (4 * z) + 1) + u (3 * (2 * z) + 1)) := by
      intro z
      unfold orbitProj affineOp
      rw [syrOrder_five, invTwo_zmod_five, Fin.sum_univ_four]
      have hp0 : (3 : ZMod 5) ^ (0 : Fin 4).val = 1 := by decide
      have hp1 : (3 : ZMod 5) ^ (1 : Fin 4).val = 3 := by decide
      have hp2 : (3 : ZMod 5) ^ (2 : Fin 4).val = 4 := by decide
      have hp3 : (3 : ZMod 5) ^ (3 : Fin 4).val = 2 := by decide
      rw [hp0, hp1, hp2, hp3, one_mul]
      push_cast; ring
    have hP0 : orbitProj 5 (affineOp 5 u) 0 = u 1 := by
      rw [hP 0]
      have h0a : (3 * (0 : ZMod 5) + 1 : ZMod 5) = 1 := by decide
      have h0b : (3 * (3 * (0 : ZMod 5)) + 1 : ZMod 5) = 1 := by decide
      have h0c : (3 * (4 * (0 : ZMod 5)) + 1 : ZMod 5) = 1 := by decide
      have h0d : (3 * (2 * (0 : ZMod 5)) + 1 : ZMod 5) = 1 := by decide
      rw [h0a, h0b, h0c, h0d]; ring
    have hP1 : orbitProj 5 (affineOp 5 u) 1 = -(1 / 4 : ℝ) * u 1 := by
      rw [hP 1]
      have ha : (3 * (1 : ZMod 5) + 1 : ZMod 5) = 4 := by decide
      have hb : (3 * (3 * (1 : ZMod 5)) + 1 : ZMod 5) = 0 := by decide
      have hc : (3 * (4 * (1 : ZMod 5)) + 1 : ZMod 5) = 3 := by decide
      have hd : (3 * (2 * (1 : ZMod 5)) + 1 : ZMod 5) = 2 := by decide
      rw [ha, hb, hc, hd]; linarith
    have hP2 : orbitProj 5 (affineOp 5 u) 2 = -(1 / 4 : ℝ) * u 1 := by
      rw [hP 2]
      have ha : (3 * (2 : ZMod 5) + 1 : ZMod 5) = 2 := by decide
      have hb : (3 * (3 * (2 : ZMod 5)) + 1 : ZMod 5) = 4 := by decide
      have hc : (3 * (4 * (2 : ZMod 5)) + 1 : ZMod 5) = 0 := by decide
      have hd : (3 * (2 * (2 : ZMod 5)) + 1 : ZMod 5) = 3 := by decide
      rw [ha, hb, hc, hd]; linarith
    have hP3 : orbitProj 5 (affineOp 5 u) 3 = -(1 / 4 : ℝ) * u 1 := by
      rw [hP 3]
      have ha : (3 * (3 : ZMod 5) + 1 : ZMod 5) = 0 := by decide
      have hb : (3 * (3 * (3 : ZMod 5)) + 1 : ZMod 5) = 3 := by decide
      have hc : (3 * (4 * (3 : ZMod 5)) + 1 : ZMod 5) = 2 := by decide
      have hd : (3 * (2 * (3 : ZMod 5)) + 1 : ZMod 5) = 4 := by decide
      rw [ha, hb, hc, hd]; linarith
    have hP4 : orbitProj 5 (affineOp 5 u) 4 = -(1 / 4 : ℝ) * u 1 := by
      rw [hP 4]
      have ha : (3 * (4 : ZMod 5) + 1 : ZMod 5) = 3 := by decide
      have hb : (3 * (3 * (4 : ZMod 5)) + 1 : ZMod 5) = 2 := by decide
      have hc : (3 * (4 * (4 : ZMod 5)) + 1 : ZMod 5) = 4 := by decide
      have hd : (3 * (2 * (4 : ZMod 5)) + 1 : ZMod 5) = 0 := by decide
      rw [ha, hb, hc, hd]; linarith
    unfold l2NormSq
    rw [sum_zmod_five, hP0, hP1, hP2, hP3, hP4]
    nlinarith
  obtain ⟨u₀, hu₀, heq, _⟩ := exists_maximizer_syrOverlap (by decide : 5 ≤ 5) hm6
  rw [← heq, hident u₀ hu₀]

/-- Exact `c_7^2 = 2 / 9` (`c_7 = √2 / 3`). -/
theorem syrOverlap_seven_sq : (syrOverlap 7) ^ 2 = 2 / 9 := by
  have hm6 : Nat.Coprime 7 6 := by decide
  have hident : ∀ u ∈ orbitInvSphere 7,
      l2NormSq 7 (orbitProj 7 (affineOp 7 u)) = (2 / 9 : ℝ) := by
    intro u hu
    have hinv := hu.2.1
    have hmean := hu.1
    have hnorm := hu.2.2
    have h2 : u 2 = u 1 := by
      have h := hinv 2; unfold unitShift at h
      rw [invTwo_zmod_seven, show (4 : ZMod 7) * 2 = 1 by decide] at h
      exact h.symm
    have h4 : u 4 = u 2 := by
      have h := hinv 4; unfold unitShift at h
      rw [invTwo_zmod_seven, show (4 : ZMod 7) * 4 = 2 by decide] at h
      exact h.symm
    have h6 : u 6 = u 3 := by
      have h := hinv 6; unfold unitShift at h
      rw [invTwo_zmod_seven, show (4 : ZMod 7) * 6 = 3 by decide] at h
      exact h.symm
    have h5 : u 5 = u 6 := by
      have h := hinv 5; unfold unitShift at h
      rw [invTwo_zmod_seven, show (4 : ZMod 7) * 5 = 6 by decide] at h
      exact h.symm
    have hsum7 : u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + u 6 = 0 := by
      rw [← sum_zmod_seven]; exact hmean
    have hnorm7 : (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2 + (u 4) ^ 2 + (u 5) ^ 2 + (u 6) ^ 2 = 1 := by
      rw [← sum_zmod_seven (fun z => (u z) ^ 2)]; exact hnorm
    have hu0 : u 0 = -3 * (u 1 + u 3) := by linarith
    have hquad7 : 12 * (u 1) ^ 2 + 18 * (u 1 * u 3) + 12 * (u 3) ^ 2 = 1 := by
      have h0sq : (u 0) ^ 2 = 9 * (u 1) ^ 2 + 18 * (u 1 * u 3) + 9 * (u 3) ^ 2 := by rw [hu0]; ring
      have h2sq : (u 2) ^ 2 = (u 1) ^ 2 := by rw [h2]
      have h4sq : (u 4) ^ 2 = (u 1) ^ 2 := by rw [h4, h2]
      have h6sq : (u 6) ^ 2 = (u 3) ^ 2 := by rw [h6]
      have h5sq : (u 5) ^ 2 = (u 3) ^ 2 := by rw [h5, h6]
      linarith
    have hP : ∀ z : ZMod 7,
        orbitProj 7 (affineOp 7 u) z =
          (1 / 3 : ℝ) * (u (3 * z + 1) + u (3 * (4 * z) + 1) + u (3 * (2 * z) + 1)) := by
      intro z
      unfold orbitProj affineOp
      rw [syrOrder_seven, invTwo_zmod_seven, Fin.sum_univ_three]
      have hp0 : (4 : ZMod 7) ^ (0 : Fin 3).val = 1 := by decide
      have hp1 : (4 : ZMod 7) ^ (1 : Fin 3).val = 4 := by decide
      have hp2 : (4 : ZMod 7) ^ (2 : Fin 3).val = 2 := by decide
      rw [hp0, hp1, hp2, one_mul]
      push_cast; ring
    have hP0 : orbitProj 7 (affineOp 7 u) 0 = u 1 := by
      rw [hP 0]
      have ha : (3 * (0 : ZMod 7) + 1 : ZMod 7) = 1 := by decide
      have hb : (3 * (4 * (0 : ZMod 7)) + 1 : ZMod 7) = 1 := by decide
      have hc : (3 * (2 * (0 : ZMod 7)) + 1 : ZMod 7) = 1 := by decide
      rw [ha, hb, hc]; ring
    have hP1 : orbitProj 7 (affineOp 7 u) 1 = (-(2 : ℝ) * u 1 - 2 * u 3) / 3 := by
      rw [hP 1]
      have ha : (3 * (1 : ZMod 7) + 1 : ZMod 7) = 4 := by decide
      have hb : (3 * (4 * (1 : ZMod 7)) + 1 : ZMod 7) = 6 := by decide
      have hc : (3 * (2 * (1 : ZMod 7)) + 1 : ZMod 7) = 0 := by decide
      rw [ha, hb, hc]; linarith
    have hP2 : orbitProj 7 (affineOp 7 u) 2 = (-(2 : ℝ) * u 1 - 2 * u 3) / 3 := by
      rw [hP 2]
      have ha : (3 * (2 : ZMod 7) + 1 : ZMod 7) = 0 := by decide
      have hb : (3 * (4 * (2 : ZMod 7)) + 1 : ZMod 7) = 4 := by decide
      have hc : (3 * (2 * (2 : ZMod 7)) + 1 : ZMod 7) = 6 := by decide
      rw [ha, hb, hc]; linarith
    have hP4 : orbitProj 7 (affineOp 7 u) 4 = (-(2 : ℝ) * u 1 - 2 * u 3) / 3 := by
      rw [hP 4]
      have ha : (3 * (4 : ZMod 7) + 1 : ZMod 7) = 6 := by decide
      have hb : (3 * (4 * (4 : ZMod 7)) + 1 : ZMod 7) = 0 := by decide
      have hc : (3 * (2 * (4 : ZMod 7)) + 1 : ZMod 7) = 4 := by decide
      rw [ha, hb, hc]; linarith
    have hP3 : orbitProj 7 (affineOp 7 u) 3 = (u 1 + 2 * u 3) / 3 := by
      rw [hP 3]
      have ha : (3 * (3 : ZMod 7) + 1 : ZMod 7) = 3 := by decide
      have hb : (3 * (4 * (3 : ZMod 7)) + 1 : ZMod 7) = 2 := by decide
      have hc : (3 * (2 * (3 : ZMod 7)) + 1 : ZMod 7) = 5 := by decide
      rw [ha, hb, hc]; linarith
    have hP5 : orbitProj 7 (affineOp 7 u) 5 = (u 1 + 2 * u 3) / 3 := by
      rw [hP 5]
      have ha : (3 * (5 : ZMod 7) + 1 : ZMod 7) = 2 := by decide
      have hb : (3 * (4 * (5 : ZMod 7)) + 1 : ZMod 7) = 5 := by decide
      have hc : (3 * (2 * (5 : ZMod 7)) + 1 : ZMod 7) = 3 := by decide
      rw [ha, hb, hc]; linarith
    have hP6 : orbitProj 7 (affineOp 7 u) 6 = (u 1 + 2 * u 3) / 3 := by
      rw [hP 6]
      have ha : (3 * (6 : ZMod 7) + 1 : ZMod 7) = 5 := by decide
      have hb : (3 * (4 * (6 : ZMod 7)) + 1 : ZMod 7) = 3 := by decide
      have hc : (3 * (2 * (6 : ZMod 7)) + 1 : ZMod 7) = 2 := by decide
      rw [ha, hb, hc]; linarith
    unfold l2NormSq
    rw [sum_zmod_seven, hP0, hP1, hP2, hP3, hP4, hP5, hP6]
    linarith [show (u 1) ^ 2 + ((-(2 : ℝ) * u 1 - 2 * u 3) / 3) ^ 2 +
        ((-(2 : ℝ) * u 1 - 2 * u 3) / 3) ^ 2 + ((u 1 + 2 * u 3) / 3) ^ 2 +
        ((-(2 : ℝ) * u 1 - 2 * u 3) / 3) ^ 2 + ((u 1 + 2 * u 3) / 3) ^ 2 +
        ((u 1 + 2 * u 3) / 3) ^ 2 =
      (2 / 9 : ℝ) * (12 * (u 1) ^ 2 + 18 * (u 1 * u 3) + 12 * (u 3) ^ 2) by ring]
  obtain ⟨u₀, hu₀, heq, _⟩ := exists_maximizer_syrOverlap (by decide : 5 ≤ 7) hm6
  rw [← heq, hident u₀ hu₀]

/-- Certified `m = 5` sharp spectral gap: `syrTwoStepSharpSq 5 < (3 / 5)^2` (`‖K_5^2|_{L^2_0}‖_2 < 3 / 5`). -/
theorem syrTwoStepSharpSq_five_lt : syrTwoStepSharpSq 5 < (3 / 5 : ℝ) ^ 2 := by
  unfold syrTwoStepSharpSq
  have hc5 : syrOverlap 5 = 1 / 4 := by
    have hsq := syrOverlap_five_sq
    have hnn := syrOverlap_nonneg (m := 5)
    nlinarith
  rw [syrMu_five_sq, syrOverlap_five_sq, hc5]
  have hrt : Real.sqrt (1 / 16 + 4 * (1 / 5 : ℝ)) < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  nlinarith

/-- Certified `m = 5` contraction: `‖K_5^2 f‖_2 ≤ (3 / 5) * ‖f‖_2` for every mean-zero `f : ZMod 5 → ℝ`. -/
theorem syrOp_twoStep_five_lt_three_fifths {f : ZMod 5 → ℝ} (hf : ∑ z : ZMod 5, f z = 0) :
    l2Norm 5 (syrOp 5 (syrOp 5 f)) ≤ (3 / 5 : ℝ) * l2Norm 5 f := by
  have hsharp := syrOp_twoStep_l2NormSq_sharp (by decide : 5 ≤ 5) (by decide : Nat.Coprime 5 6) hf
  have hlt := syrTwoStepSharpSq_five_lt
  have hnn : 0 ≤ l2NormSq 5 f := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hle : l2NormSq 5 (syrOp 5 (syrOp 5 f)) ≤ ((3 / 5 : ℝ) * l2Norm 5 f) ^ 2 := by
    rw [mul_pow, show (l2Norm 5 f) ^ 2 = l2NormSq 5 f from Real.sq_sqrt hnn]
    nlinarith
  unfold l2Norm
  calc Real.sqrt (l2NormSq 5 (syrOp 5 (syrOp 5 f)))
      ≤ Real.sqrt (((3 / 5 : ℝ) * l2Norm 5 f) ^ 2) := Real.sqrt_le_sqrt hle
    _ = (3 / 5 : ℝ) * l2Norm 5 f := Real.sqrt_sq (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

/-- Certified `m = 7` sharp spectral gap: `syrTwoStepSharpSq 7 < (7 / 10)^2` (`‖K_7^2|_{L^2_0}‖_2 < 7 / 10`). -/
theorem syrTwoStepSharpSq_seven_lt : syrTwoStepSharpSq 7 < (7 / 10 : ℝ) ^ 2 := by
  unfold syrTwoStepSharpSq
  rw [syrMu_seven_sq, syrOverlap_seven_sq]
  have hprod_sq : (syrOverlap 7 * Real.sqrt (2 / 9 + 4 * (1 / 7 : ℝ))) ^ 2 = 100 / 567 := by
    rw [mul_pow, syrOverlap_seven_sq, Real.sq_sqrt (by norm_num)]
    norm_num
  have hprod_nn : 0 ≤ syrOverlap 7 * Real.sqrt (2 / 9 + 4 * (1 / 7 : ℝ)) :=
    mul_nonneg (syrOverlap_nonneg (m := 7)) (Real.sqrt_nonneg _)
  have hprod_lt : syrOverlap 7 * Real.sqrt (2 / 9 + 4 * (1 / 7 : ℝ)) < 1 / 2 := by
    nlinarith
  nlinarith

/-- Certified `m = 7` contraction: `‖K_7^2 f‖_2 ≤ (7 / 10) * ‖f‖_2` for every mean-zero `f : ZMod 7 → ℝ`. -/
theorem syrOp_twoStep_seven_lt_seven_tenths {f : ZMod 7 → ℝ} (hf : ∑ z : ZMod 7, f z = 0) :
    l2Norm 7 (syrOp 7 (syrOp 7 f)) ≤ (7 / 10 : ℝ) * l2Norm 7 f := by
  have hsharp := syrOp_twoStep_l2NormSq_sharp (by decide : 5 ≤ 7) (by decide : Nat.Coprime 7 6) hf
  have hlt := syrTwoStepSharpSq_seven_lt
  have hnn : 0 ≤ l2NormSq 7 f := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hle : l2NormSq 7 (syrOp 7 (syrOp 7 f)) ≤ ((7 / 10 : ℝ) * l2Norm 7 f) ^ 2 := by
    rw [mul_pow, show (l2Norm 7 f) ^ 2 = l2NormSq 7 f from Real.sq_sqrt hnn]
    nlinarith
  unfold l2Norm
  calc Real.sqrt (l2NormSq 7 (syrOp 7 (syrOp 7 f)))
      ≤ Real.sqrt (((7 / 10 : ℝ) * l2Norm 7 f) ^ 2) := Real.sqrt_le_sqrt hle
    _ = (7 / 10 : ℝ) * l2Norm 7 f := Real.sqrt_sq (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

/-! ### 2.5 Geometric `L^2` Convergence of `K_m^k` and Dual Adjoint `(K_m^*)^k` -/

/-- `L^2` norm 2-step contraction on `L^2_0(ZMod m)`: `‖K_m^2 f‖_2 ≤ ρ_m * ‖f‖_2`. -/
theorem syrOp_twoStep_l2Norm_le {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6) [NeZero m]
    {f : ZMod m → ℝ} (hf : ∑ z : ZMod m, f z = 0) :
    l2Norm m (syrOp m (syrOp m f)) ≤ syrTwoStepRate m * l2Norm m f := by
  have hsq := syrOp_twoStep_l2NormSq_universal hm5 hm6 hf
  have hnn : 0 ≤ l2NormSq m f := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hle : l2NormSq m (syrOp m (syrOp m f)) ≤ (syrTwoStepRate m * l2Norm m f) ^ 2 := by
    rw [mul_pow, show (l2Norm m f) ^ 2 = l2NormSq m f from Real.sq_sqrt hnn]
    exact hsq
  unfold l2Norm
  calc Real.sqrt (l2NormSq m (syrOp m (syrOp m f)))
      ≤ Real.sqrt ((syrTwoStepRate m * l2Norm m f) ^ 2) := Real.sqrt_le_sqrt hle
    _ = syrTwoStepRate m * l2Norm m f :=
      Real.sqrt_sq (mul_nonneg (le_of_lt (syrTwoStepRate_pos hm5 hm6)) (Real.sqrt_nonneg _))

/-- `L^2` norm 1-step contraction: `‖K_m f‖_2 ≤ ‖f‖_2`. -/
theorem syrOp_l2Norm_le {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6) [NeZero m]
    (f : ZMod m → ℝ) :
    l2Norm m (syrOp m f) ≤ l2Norm m f :=
  Real.sqrt_le_sqrt (syrOp_l2NormSq_le hm5 hm6 f)

/-- `syrOpIter` preserves mean zero (`∑_y (K_m^k f)(y) = ∑_x f(x)`). -/
theorem syrOpIter_sum_preserve {m : ℕ} (hm : Nat.Coprime m 6) [NeZero m]
    (k : ℕ) (f : ZMod m → ℝ) :
    ∑ y : ZMod m, syrOpIter m k f y = ∑ x : ZMod m, f x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [syrOpIter, syrOp_sum_preserve hm, ih]

theorem syrOpIter_const {m : ℕ} (hm : Nat.Coprime m 6) (k : ℕ) (c : ℝ) (y : ZMod m) :
    syrOpIter m k (fun _ => c) y = c := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [syrOpIter]
    have hfun : syrOpIter m k (fun _ => c) = fun _ => c := funext ih
    rw [hfun, syrOp_const hm]

theorem syrOpIter_sub (m k : ℕ) (f g : ZMod m → ℝ) (y : ZMod m) :
    syrOpIter m k (fun x => f x - g x) y = syrOpIter m k f y - syrOpIter m k g y := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [syrOpIter]
    have hfun : syrOpIter m k (fun x => f x - g x) =
        fun x => syrOpIter m k f x - syrOpIter m k g x := funext ih
    rw [hfun, syrOp_sub]
    rfl

/-- Geometric `L^2_0` decay for any 2-step contraction rate `ρ ≥ 0` on `K_m`. -/
theorem syrOpIter_l2Norm_le_of_twoStep {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6) [NeZero m]
    {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (h2 : ∀ g : ZMod m → ℝ, (∑ z : ZMod m, g z = 0) → l2Norm m (syrOp m (syrOp m g)) ≤ ρ * l2Norm m g)
    (k : ℕ) {f : ZMod m → ℝ} (hf : ∑ z : ZMod m, f z = 0) :
    l2Norm m (syrOpIter m k f) ≤ ρ ^ (k / 2) * l2Norm m f := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp [syrOpIter]
    | 1 =>
      simp only [Nat.reduceDiv, pow_zero, one_mul, syrOpIter]
      exact syrOp_l2Norm_le hm5 hm6 f
    | k + 2 =>
      have hk_mean : ∑ z : ZMod m, syrOpIter m k f z = 0 := by
        rw [syrOpIter_sum_preserve hm6 k f, hf]
      have hstep := h2 (syrOpIter m k f) hk_mean
      have hih := ih k (by omega)
      have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
      rw [hdiv, pow_succ']
      calc l2Norm m (syrOpIter m (k + 2) f)
          = l2Norm m (syrOp m (syrOp m (syrOpIter m k f))) := rfl
        _ ≤ ρ * l2Norm m (syrOpIter m k f) := hstep
        _ ≤ ρ * (ρ ^ (k / 2) * l2Norm m f) := mul_le_mul_of_nonneg_left hih hρ0
        _ = ρ * ρ ^ (k / 2) * l2Norm m f := by ring

/-- **Geometric `L^2` Convergence of `K_m^k f` to `𝔼[f]` for EVERY `m ≥ 5` (`Nat.Coprime m 6`)**:
`‖K_m^k f - 𝔼[f]‖_2 ≤ ρ_m^{⌊k/2⌋} ‖f - 𝔼[f]‖_2`. -/
theorem syrOpIter_l2_geom_decay {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6) [NeZero m]
    (k : ℕ) (f : ZMod m → ℝ) :
    l2Norm m (fun z => syrOpIter m k f z - meanVal m f) ≤
      (syrTwoStepRate m) ^ (k / 2) * l2Norm m (fun z => f z - meanVal m f) := by
  set f₀ : ZMod m → ℝ := fun z => f z - meanVal m f
  have hf₀_mean : ∑ z : ZMod m, f₀ z = 0 := by
    dsimp only [f₀, meanVal]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne m)), one_mul, sub_self]
  have hfun : (fun z => syrOpIter m k f z - meanVal m f) = syrOpIter m k f₀ := by
    funext z
    dsimp only [f₀]
    rw [syrOpIter_sub, syrOpIter_const hm6]
  rw [hfun]
  exact syrOpIter_l2Norm_le_of_twoStep hm5 hm6 (le_of_lt (syrTwoStepRate_pos hm5 hm6))
    (fun g hg => syrOp_twoStep_l2Norm_le hm5 hm6 hg) k hf₀_mean

/-- Asymptotic convergence `‖K_m^k f - 𝔼[f]‖_2 → 0` as `k → ∞`. -/
theorem syrOpIter_l2_tendsto_zero {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6) [NeZero m]
    (f : ZMod m → ℝ) :
    Filter.Tendsto (fun k : ℕ => l2Norm m (fun z => syrOpIter m k f z - meanVal m f))
      Filter.atTop (nhds 0) := by
  have hρ0 : 0 ≤ syrTwoStepRate m := le_of_lt (syrTwoStepRate_pos hm5 hm6)
  have hρ1 : syrTwoStepRate m < 1 := syrTwoStepRate_lt_one hm5 hm6
  have hpow_zero : Filter.Tendsto (fun k : ℕ => (syrTwoStepRate m) ^ (k / 2)) Filter.atTop (nhds 0) := by
    have ht : Filter.Tendsto (fun n : ℕ => (syrTwoStepRate m) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
    have hdiv : Filter.Tendsto (fun k : ℕ => k / 2) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      exact ⟨2 * b, fun k hk => by omega⟩
    exact ht.comp hdiv
  have hupper : Filter.Tendsto
      (fun k : ℕ => (syrTwoStepRate m) ^ (k / 2) * l2Norm m (fun z => f z - meanVal m f))
      Filter.atTop (nhds 0) := by
    simpa [zero_mul] using hpow_zero.mul_const (l2Norm m (fun z => f z - meanVal m f))
  exact squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun k => syrOpIter_l2_geom_decay hm5 hm6 k f) hupper

/-- Dual 1-step contraction for `K_m^*`: `‖K_m^* μ‖_2 ≤ ‖μ‖_2`. -/
theorem syrAdj_l2Norm_le {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6) [NeZero m]
    (μ : ZMod m → ℝ) :
    l2Norm m (syrAdj m μ) ≤ l2Norm m μ := by
  by_cases h0 : l2Norm m (syrAdj m μ) = 0
  · rw [h0]; exact Real.sqrt_nonneg _
  · have hpos : 0 < l2Norm m (syrAdj m μ) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
    have hsq_eq : (l2Norm m (syrAdj m μ)) ^ 2 = l2Inner m (syrOp m (syrAdj m μ)) μ := by
      have h1 := syrOp_adj_inner hm6 (syrAdj m μ) μ
      have h2 : l2Inner m (syrAdj m μ) (syrAdj m μ) = (l2Norm m (syrAdj m μ)) ^ 2 := by
        rw [show (l2Norm m (syrAdj m μ)) ^ 2 = l2NormSq m (syrAdj m μ) from
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        unfold l2Inner l2NormSq
        refine Finset.sum_congr rfl fun _ _ => by ring
      linarith
    have hcs : l2Inner m (syrOp m (syrAdj m μ)) μ ≤ l2Norm m (syrOp m (syrAdj m μ)) * l2Norm m μ := by
      have hcs_sq : (l2Inner m (syrOp m (syrAdj m μ)) μ) ^ 2 ≤
          l2NormSq m (syrOp m (syrAdj m μ)) * l2NormSq m μ :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      have hnn1 : 0 ≤ l2NormSq m (syrOp m (syrAdj m μ)) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hnn2 : 0 ≤ l2NormSq m μ := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsqp : (l2Norm m (syrOp m (syrAdj m μ)) * l2Norm m μ) ^ 2 =
          l2NormSq m (syrOp m (syrAdj m μ)) * l2NormSq m μ := by
        unfold l2Norm; rw [mul_pow, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
      have hnn_p : 0 ≤ l2Norm m (syrOp m (syrAdj m μ)) * l2Norm m μ :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith
    have hstep := syrOp_l2Norm_le hm5 hm6 (syrAdj m μ)
    have hle : (l2Norm m (syrAdj m μ)) ^ 2 ≤ l2Norm m (syrAdj m μ) * l2Norm m μ :=
      le_trans (le_of_eq hsq_eq) (le_trans hcs (mul_le_mul_of_nonneg_right hstep (Real.sqrt_nonneg _)))
    nlinarith

/-- Dual 2-step contraction for `K_m^*` inheriting ANY 2-step `L^2_0` rate `ρ ≥ 0` of `K_m`. -/
theorem syrAdj_twoStep_l2Norm_le_of_primal {m : ℕ} (hm6 : Nat.Coprime m 6) [NeZero m]
    {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (h2 : ∀ g : ZMod m → ℝ, (∑ z : ZMod m, g z = 0) → l2Norm m (syrOp m (syrOp m g)) ≤ ρ * l2Norm m g)
    {μ : ZMod m → ℝ} (hμ : ∑ z : ZMod m, μ z = 0) :
    l2Norm m (syrAdj m (syrAdj m μ)) ≤ ρ * l2Norm m μ := by
  set ν := syrAdj m (syrAdj m μ)
  have hν_mean : ∑ z : ZMod m, ν z = 0 := by
    dsimp only [ν]; rw [syrAdj_sum_preserve hm6, syrAdj_sum_preserve hm6, hμ]
  by_cases h0 : l2Norm m ν = 0
  · rw [h0]
    exact mul_nonneg hρ0 (Real.sqrt_nonneg _)
  · have hpos : 0 < l2Norm m ν := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
    have hsq_eq : (l2Norm m ν) ^ 2 = l2Inner m (syrOp m (syrOp m ν)) μ := by
      have h1 := syrOp_adj_inner hm6 ν (syrAdj m μ)
      have h2' := syrOp_adj_inner hm6 (syrOp m ν) μ
      have hsq : l2Inner m ν ν = (l2Norm m ν) ^ 2 := by
        rw [show (l2Norm m ν) ^ 2 = l2NormSq m ν from
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        unfold l2Inner l2NormSq
        refine Finset.sum_congr rfl fun _ _ => by ring
      dsimp only [ν] at h1 h2' hsq ⊢
      linarith
    have hcs : l2Inner m (syrOp m (syrOp m ν)) μ ≤ l2Norm m (syrOp m (syrOp m ν)) * l2Norm m μ := by
      have hcs_sq : (l2Inner m (syrOp m (syrOp m ν)) μ) ^ 2 ≤
          l2NormSq m (syrOp m (syrOp m ν)) * l2NormSq m μ :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      have hnn1 : 0 ≤ l2NormSq m (syrOp m (syrOp m ν)) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hnn2 : 0 ≤ l2NormSq m μ := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsqp : (l2Norm m (syrOp m (syrOp m ν)) * l2Norm m μ) ^ 2 =
          l2NormSq m (syrOp m (syrOp m ν)) * l2NormSq m μ := by
        unfold l2Norm; rw [mul_pow, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
      have hnn_p : 0 ≤ l2Norm m (syrOp m (syrOp m ν)) * l2Norm m μ :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith
    have hstep := h2 ν hν_mean
    have hle : (l2Norm m ν) ^ 2 ≤ (ρ * l2Norm m ν) * l2Norm m μ :=
      le_trans (le_of_eq hsq_eq) (le_trans hcs (mul_le_mul_of_nonneg_right hstep (Real.sqrt_nonneg _)))
    nlinarith

theorem syrAdjIter_sum_preserve {m : ℕ} (hm : Nat.Coprime m 6) [NeZero m]
    (k : ℕ) (μ : ZMod m → ℝ) :
    ∑ x : ZMod m, syrAdjIter m k μ x = ∑ y : ZMod m, μ y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [syrAdjIter, syrAdj_sum_preserve hm, ih]

theorem syrAdjIter_sub (m k : ℕ) (μ ν : ZMod m → ℝ) (x : ZMod m) :
    syrAdjIter m k (fun y => μ y - ν y) x = syrAdjIter m k μ x - syrAdjIter m k ν x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [syrAdjIter]
    have hfun : syrAdjIter m k (fun y => μ y - ν y) =
        fun y => syrAdjIter m k μ y - syrAdjIter m k ν y := funext ih
    rw [hfun, syrAdj_sub]
    rfl

/-- Geometric `L^2` decay for the adjoint `(K_m^*)^k` on probability distributions `∑ μ = 1`,
for ANY primal 2-step contraction rate `ρ ≥ 0`. -/
theorem syrAdjIter_l2_geom_decay_of_rate {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6) [NeZero m]
    {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (h2 : ∀ g : ZMod m → ℝ, (∑ z : ZMod m, g z = 0) → l2Norm m (syrOp m (syrOp m g)) ≤ ρ * l2Norm m g)
    (k : ℕ) {μ : ZMod m → ℝ} (hsum : ∑ x : ZMod m, μ x = 1) :
    l2Norm m (fun x => syrAdjIter m k μ x - modUnif m x) ≤
      ρ ^ (k / 2) * l2Norm m (fun x => μ x - modUnif m x) := by
  set d₀ : ZMod m → ℝ := fun x => μ x - modUnif m x
  have hd₀_mean : ∑ x : ZMod m, d₀ x = 0 := by
    dsimp only [d₀, modUnif]
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    field_simp [hm_ne]
    ring
  have hfun : (fun x => syrAdjIter m k μ x - modUnif m x) = syrAdjIter m k d₀ := by
    funext x
    dsimp only [d₀]
    rw [syrAdjIter_sub, syrAdjIter_unif hm6]
  rw [hfun]
  have hdec : ∀ n : ℕ, l2Norm m (syrAdjIter m n d₀) ≤ ρ ^ (n / 2) * l2Norm m d₀ := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      match n with
      | 0 => simp [syrAdjIter]
      | 1 =>
        simp only [Nat.reduceDiv, pow_zero, one_mul, syrAdjIter]
        exact syrAdj_l2Norm_le hm5 hm6 d₀
      | n + 2 =>
        have hk_mean : ∑ x : ZMod m, syrAdjIter m n d₀ x = 0 := by
          rw [syrAdjIter_sum_preserve hm6 n d₀, hd₀_mean]
        have hstep := syrAdj_twoStep_l2Norm_le_of_primal hm6 hρ0 h2 hk_mean
        have hih := ih n (by omega)
        have hdiv : (n + 2) / 2 = n / 2 + 1 := by omega
        rw [hdiv, pow_succ']
        calc l2Norm m (syrAdjIter m (n + 2) d₀)
            = l2Norm m (syrAdj m (syrAdj m (syrAdjIter m n d₀))) := rfl
          _ ≤ ρ * l2Norm m (syrAdjIter m n d₀) := hstep
          _ ≤ ρ * (ρ ^ (n / 2) * l2Norm m d₀) := mul_le_mul_of_nonneg_left hih hρ0
          _ = ρ * ρ ^ (n / 2) * l2Norm m d₀ := by ring
  exact hdec k

/-- Universal geometric `L^2` decay of `(K_m^*)^k μ` to `Unif(ZMod m)` at rate `ρ_m^{⌊k/2⌋}`. -/
theorem syrAdjIter_l2_geom_decay {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6) [NeZero m]
    (k : ℕ) {μ : ZMod m → ℝ} (hsum : ∑ x : ZMod m, μ x = 1) :
    l2Norm m (fun x => syrAdjIter m k μ x - modUnif m x) ≤
      (syrTwoStepRate m) ^ (k / 2) * l2Norm m (fun x => μ x - modUnif m x) :=
  syrAdjIter_l2_geom_decay_of_rate hm5 hm6 (le_of_lt (syrTwoStepRate_pos hm5 hm6))
    (fun _ hg => syrOp_twoStep_l2Norm_le hm5 hm6 hg) k hsum

end UniversalSpectralGap

/-!
===============================================================================
PART 3: EXACT SYRACUSE `ZMod m` PUSHFORWARD & `4.82×`-PAST-TERRAS MIXING BRIDGE
===============================================================================
-/

section ModularPushforwardAndMixingBridge

/-! ### 3.1 Exact Modular Syracuse Orbit & `Geom(1/2)^k` Pushforward = `(K_m^*)^k δ_{n₀}` -/

/-- Point-mass (Dirac delta) distribution `δ_{n₀}` on `ZMod m`. -/
def modDelta (m : ℕ) (n₀ y : ZMod m) : ℝ :=
  if n₀ = y then 1 else 0

/-- Deterministic `k`-step modular Syracuse orbit driven by a valuation list `vs : List ℕ`. -/
noncomputable def syrModOrbit (m : ℕ) : List ℕ → ZMod m → ZMod m
  | [], x => x
  | v :: vs, x => syrModOrbit m vs (modSyrBranch m v x)

/-- One Syracuse step modulo `m` (`Nat.Coprime m 6`) equals `modSyrBranch m (syracuseVal n) (n : ZMod m)`. -/
theorem syracuseStep_mod_eq_branch {m : ℕ} (hm : Nat.Coprime m 6) (n : ℕ) :
    (syracuseStep n : ZMod m) = modSyrBranch m (syracuseVal n) (n : ZMod m) := by
  have hmul : 2 ^ syracuseVal n * syracuseStep n = 3 * n + 1 := syracuseVal_mul_syracuseStep n
  have hcast : ((2 : ZMod m) ^ syracuseVal n) * (syracuseStep n : ZMod m) =
      3 * (n : ZMod m) + 1 := by
    have h := congrArg (fun t : ℕ => (t : ZMod m)) hmul
    simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_add] using h
  unfold modSyrBranch
  have h2' := inv_mul_two_zmod' hm
  calc (syracuseStep n : ZMod m)
      = 1 * (syracuseStep n : ZMod m) := (one_mul _).symm
    _ = ((2 : ZMod m)⁻¹ * 2) ^ syracuseVal n * (syracuseStep n : ZMod m) := by rw [h2', one_pow]
    _ = (2 : ZMod m)⁻¹ ^ syracuseVal n * ((2 : ZMod m) ^ syracuseVal n * (syracuseStep n : ZMod m)) := by
        rw [mul_pow, mul_assoc]
    _ = (2 : ZMod m)⁻¹ ^ syracuseVal n * (3 * (n : ZMod m) + 1) := by rw [hcast]

/-- Exact modular orbit formula: `(syracuseIter k n : ZMod m) = syrModOrbit m (syracuseVals k n) (n : ZMod m)`. -/
theorem syracuseIter_mod_eq_syrModOrbit {m : ℕ} (hm : Nat.Coprime m 6) (k n : ℕ) :
    (syracuseIter k n : ZMod m) = syrModOrbit m (syracuseVals k n) (n : ZMod m) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [syracuseIter_succ, syracuseVals, syrModOrbit, ih (syracuseStep n),
      syracuseStep_mod_eq_branch hm n]

/-- `(K_m^*)^k δ_{n₀}` agrees identically with `ModularCollatzEquidistribution.modSyrDist m k n₀`. -/
theorem syrAdjIter_delta_eq_modSyrDist {m : ℕ} (hm : Nat.Coprime m 6) [NeZero m]
    (k : ℕ) (n₀ : ZMod m) :
    syrAdjIter m k (modDelta m n₀) = modSyrDist m k n₀ := by
  induction k with
  | zero =>
    funext y
    rfl
  | succ k ih =>
    funext y
    rw [syrAdjIter, ih, modSyrDist]
    exact syrAdj_eq_modSyrPush hm (modSyrDist m k n₀) y

/-- Basic properties of `modSyrDist`: nonnegativity, sum `= 1`, and backward Chapman–Kolmogorov identity. -/
theorem modSyrDist_nonneg {m : ℕ} (hm : Nat.Coprime m 6) [NeZero m]
    (k : ℕ) (n₀ y : ZMod m) :
    0 ≤ modSyrDist m k n₀ y := by
  induction k generalizing y with
  | zero =>
    unfold modSyrDist
    split_ifs <;> norm_num
  | succ k ih =>
    rw [modSyrDist, ← syrAdj_eq_modSyrPush hm]
    unfold syrAdj geomAvgAdj affineAdj
    have hd := syrOrder_pos hm
    have h1m : 0 < 1 - (2 : ℝ)⁻¹ ^ syrOrder m := by
      have : (2 : ℝ)⁻¹ ^ syrOrder m < 1 := pow_lt_one₀ (by positivity) (by norm_num) (Nat.ne_of_gt hd)
      linarith
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt h1m))
      (Finset.sum_nonneg fun r _ => mul_nonneg (by positivity) (ih _))

theorem modSyrDist_sum_one {m : ℕ} (hm : Nat.Coprime m 6) [NeZero m]
    (k : ℕ) (n₀ : ZMod m) :
    ∑ y : ZMod m, modSyrDist m k n₀ y = 1 := by
  rw [← syrAdjIter_delta_eq_modSyrDist hm k n₀, syrAdjIter_sum_preserve hm]
  unfold modDelta
  simp

theorem modSyrDist_le_one {m : ℕ} (hm : Nat.Coprime m 6) [NeZero m]
    (k : ℕ) (n₀ y : ZMod m) :
    modSyrDist m k n₀ y ≤ 1 := by
  have hle := Finset.single_le_sum (f := fun z => modSyrDist m k n₀ z)
    (fun z _ => modSyrDist_nonneg hm k n₀ z) (Finset.mem_univ y)
  linarith [modSyrDist_sum_one hm k n₀]

/-- Exact backward Chapman–Kolmogorov recursion:
`modSyrDist m (k + 1) n₀ y = ∑ r : Fin d, geomWeight d r * modSyrDist m k (modSyrBranch m (r.val + 1) n₀) y`. -/
theorem modSyrDist_succ_left {m : ℕ} (_hm : Nat.Coprime m 6) [NeZero m]
    (k : ℕ) (n₀ y : ZMod m) :
    modSyrDist m (k + 1) n₀ y =
      ∑ r : Fin (syrOrder m),
        geomWeight (syrOrder m) r * modSyrDist m k (modSyrBranch m (r.val + 1) n₀) y := by
  induction k generalizing y with
  | zero =>
    change ∑ x : ZMod m, (if n₀ = x then (1 : ℝ) else 0) *
        ∑ r : Fin (modSyrPeriod m),
          (if modSyrBranch m (r.val + 1) x = y then geomWeight (modSyrPeriod m) r else 0) =
      ∑ r : Fin (syrOrder m),
        geomWeight (syrOrder m) r * (if modSyrBranch m (r.val + 1) n₀ = y then (1 : ℝ) else 0)
    rw [Finset.sum_eq_single n₀]
    · simp only [↓reduceIte, one_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      change (if modSyrBranch m (r.val + 1) n₀ = y then geomWeight (syrOrder m) r else 0) = _
      split_ifs <;> ring
    · intro x _ hx
      simp [Ne.symm hx]
    · intro hnot; exact absurd (Finset.mem_univ n₀) hnot
  | succ k ih =>
    rw [modSyrDist]
    unfold modSyrPush
    simp_rw [ih]
    have hswap :
        ∑ x : ZMod m,
            (∑ r : Fin (syrOrder m), geomWeight (syrOrder m) r * modSyrDist m k (modSyrBranch m (r.val + 1) n₀) x) *
              ∑ s : Fin (modSyrPeriod m),
                (if modSyrBranch m (s.val + 1) x = y then geomWeight (modSyrPeriod m) s else 0) =
          ∑ r : Fin (syrOrder m), geomWeight (syrOrder m) r *
            ∑ x : ZMod m, modSyrDist m k (modSyrBranch m (r.val + 1) n₀) x *
              ∑ s : Fin (modSyrPeriod m),
                (if modSyrBranch m (s.val + 1) x = y then geomWeight (modSyrPeriod m) s else 0) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    exact hswap

private theorem modSyrBranch_add_mul_order {m : ℕ} (hm : Nat.Coprime m 6) (a q : ℕ) (x : ZMod m) :
    modSyrBranch m (a + q * syrOrder m) x = modSyrBranch m a x := by
  unfold modSyrBranch
  rw [pow_add, mul_comm q, pow_mul, invTwo_pow_syrOrder hm, one_pow, mul_one]

/-- Exact 1-step `Geom(1/2)` expectation over `modSyrBranch`:
`syrSumExp 1 (fun v => g (modSyrBranch m v n₀)) = ∑ r : Fin d, geomWeight d r * g (modSyrBranch m (r.val + 1) n₀)`. -/
theorem syrSumExp_one_modSyrBranch {m : ℕ} (hm : Nat.Coprime m 6) (n₀ : ZMod m)
    {g : ZMod m → ℝ} (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) :
    syrSumExp 1 (fun v => g (modSyrBranch m v n₀)) =
      ∑ r : Fin (syrOrder m), geomWeight (syrOrder m) r * g (modSyrBranch m (r.val + 1) n₀) := by
  set d := syrOrder m
  have hd : 0 < d := syrOrder_pos hm
  set R : ℝ := ∑ r : Fin d, geomWeight d r * g (modSyrBranch m (r.val + 1) n₀)
  have hprob1 : ∀ v : ℕ, syrSumProb 1 v = if 1 ≤ v then (2 : ℝ)⁻¹ ^ v else 0 := by
    intro v
    unfold syrSumProb
    by_cases hv : 1 ≤ v
    · have hnot : ¬ v < 1 := by omega
      simp [hv, hnot, one_div]
    · have hlt : v < 1 := by omega
      simp [hv, hlt]
  have hblock : ∀ Q : ℕ,
      syrSumExpTrunc 1 (fun v => g (modSyrBranch m v n₀)) (Q * d + 1) =
        (1 - (2 : ℝ)⁻¹ ^ (Q * d)) * R := by
    intro Q
    unfold syrSumExpTrunc
    have hsplit_zero :
        ∑ S ∈ Finset.range (Q * d + 1), syrSumProb 1 S * g (modSyrBranch m S n₀) =
          ∑ k ∈ Finset.range (Q * d), (2 : ℝ)⁻¹ ^ (k + 1) * g (modSyrBranch m (k + 1) n₀) := by
      rw [Finset.sum_range_succ', hprob1 0]
      simp only [show ¬ (1 ≤ 0) by decide, ↓reduceIte, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hprob1 (k + 1)]
      simp
    rw [hsplit_zero]
    let e : Fin Q × Fin d ≃ Fin (Q * d) :=
      { toFun := fun p => ⟨p.1.val * d + p.2.val, by
          have h1 := p.1.isLt
          have h2 := p.2.isLt
          have hmul : (p.1.val + 1) * d ≤ Q * d := Nat.mul_le_mul_right d h1
          linarith⟩
        invFun := fun k => (⟨k.val / d, Nat.div_lt_of_lt_mul (by
          have hk := k.isLt; linarith [Nat.mul_comm Q d])⟩,
          ⟨k.val % d, Nat.mod_lt _ hd⟩)
        left_inv := fun p => by
          ext
          · dsimp only
            rw [mul_comm p.1.val d, Nat.mul_add_div hd, Nat.div_eq_of_lt p.2.isLt, add_zero]
          · dsimp only
            rw [mul_comm p.1.val d, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
        right_inv := fun k => by
          ext; dsimp only
          have := Nat.div_add_mod k.val d
          linarith [Nat.mul_comm d (k.val / d)] }
    rw [← Fin.sum_univ_eq_sum_range (fun k => (2 : ℝ)⁻¹ ^ (k + 1) * g (modSyrBranch m (k + 1) n₀)) (Q * d),
      ← Equiv.sum_comp e, Fintype.sum_prod_type_right]
    dsimp only [R]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hterm : ∀ q : Fin Q,
        (2 : ℝ)⁻¹ ^ ((e (q, r)).val + 1) * g (modSyrBranch m ((e (q, r)).val + 1) n₀) =
          ((2 : ℝ)⁻¹ ^ d) ^ q.val * ((2 : ℝ)⁻¹ ^ (r.val + 1) * g (modSyrBranch m (r.val + 1) n₀)) := by
      intro q
      have hev : (e (q, r)).val + 1 = (r.val + 1) + q.val * d := by
        change q.val * d + r.val + 1 = r.val + 1 + q.val * d; omega
      rw [hev, modSyrBranch_add_mul_order hm (r.val + 1) q.val n₀, pow_add, mul_comm q.val d, pow_mul]
      ring
    simp_rw [hterm, ← Finset.sum_mul]
    rw [Fin.sum_univ_eq_sum_range (fun q => ((2 : ℝ)⁻¹ ^ d) ^ q) Q]
    have hg := geom_sum_mul ((2 : ℝ)⁻¹ ^ d) Q
    have h1m_pos : (0 : ℝ) < 1 - (2 : ℝ)⁻¹ ^ d := by
      have : (2 : ℝ)⁻¹ ^ d < 1 := pow_lt_one₀ (by positivity) (by norm_num) (Nat.ne_of_gt hd)
      linarith
    have hgs : ∑ q ∈ Finset.range Q, ((2 : ℝ)⁻¹ ^ d) ^ q =
        (1 - (2 : ℝ)⁻¹ ^ (Q * d)) * (1 - (2 : ℝ)⁻¹ ^ d)⁻¹ := by
      have hpow : ((2 : ℝ)⁻¹ ^ d) ^ Q = (2 : ℝ)⁻¹ ^ (Q * d) := by rw [← pow_mul, mul_comm]
      rw [hpow] at hg
      have hmul : (∑ q ∈ Finset.range Q, ((2 : ℝ)⁻¹ ^ d) ^ q) * (1 - (2 : ℝ)⁻¹ ^ d) =
          1 - (2 : ℝ)⁻¹ ^ (Q * d) := by linarith
      rw [← mul_inv_cancel_right₀ (ne_of_gt h1m_pos) (∑ q ∈ Finset.range Q, ((2 : ℝ)⁻¹ ^ d) ^ q), hmul]
    rw [hgs, mul_assoc, ← mul_assoc ((1 - (2 : ℝ)⁻¹ ^ d)⁻¹), geom_coeff_eq_geomWeight hd r]
  have hR_nn : 0 ≤ R := Finset.sum_nonneg fun r _ => by
    have hw : 0 ≤ geomWeight d r := by
      rw [← geom_coeff_eq_geomWeight hd r]
      have : (2 : ℝ)⁻¹ ^ d < 1 := pow_lt_one₀ (by positivity) (by norm_num) (Nat.ne_of_gt hd)
      have : 0 < 1 - (2 : ℝ)⁻¹ ^ d := by linarith
      positivity
    exact mul_nonneg hw (hg0 _)
  apply le_antisymm
  · unfold syrSumExp
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨L, rfl⟩
    have hle : L ≤ L * d + 1 := by
      have : L * 1 ≤ L * d := Nat.mul_le_mul_left L hd
      omega
    have hmono := syrSumExpTrunc_mono_L 1 (fun v => hg0 (modSyrBranch m v n₀)) hle
    rw [hblock L] at hmono
    have hfac : 1 - (2 : ℝ)⁻¹ ^ (L * d) ≤ 1 := by
      have : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (L * d) := by positivity
      linarith
    exact le_trans hmono (by nlinarith)
  · by_contra hlt
    push Not at hlt
    set ε : ℝ := R - syrSumExp 1 (fun v => g (modSyrBranch m v n₀))
    have hε : 0 < ε := by linarith
    have htend : Filter.Tendsto (fun Q : ℕ => ((2 : ℝ)⁻¹ ^ d) ^ Q * R) Filter.atTop (nhds 0) := by
      have h1 : (2 : ℝ)⁻¹ ^ d < 1 := pow_lt_one₀ (by positivity) (by norm_num) (Nat.ne_of_gt hd)
      simpa [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h1).mul_const R
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨Q, hQ⟩ := htend ε hε
    have hQ0 := hQ Q le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hQ0
    have hpow : ((2 : ℝ)⁻¹ ^ d) ^ Q = (2 : ℝ)⁻¹ ^ (Q * d) := by rw [← pow_mul, mul_comm]
    rw [hpow] at hQ0
    have hle := syrSumExpTrunc_le_syrSumExp 1 (fun v => hg1 (modSyrBranch m v n₀)) (Q * d + 1)
    rw [hblock Q] at hle
    linarith

/-- **Exact `Geom(1/2)^k` Pushforward Identity (`syrProcessLaw_replicate_eq_modSyrDist`)**:
Under `k` independent `Geom(1/2)` valuations, the exact probability that `Syr^k(n₀) ≡ y (mod m)`
equals `((K_m^*)^k δ_{n₀})(y) = modSyrDist m k n₀ y`! -/
theorem syrProcessLaw_replicate_eq_modSyrDist {m : ℕ} (hm : Nat.Coprime m 6) [NeZero m]
    (k : ℕ) (n₀ y : ZMod m) :
    syrProcessLaw (List.replicate k 1) (fun vs => syrModOrbit m vs n₀ = y) =
      modSyrDist m k n₀ y := by
  induction k generalizing n₀ with
  | zero =>
    unfold syrProcessLaw syrProcessExp syrModOrbit modSyrDist
    by_cases h : n₀ = y <;> simp [h]
  | succ k ih =>
    rw [List.replicate_succ]
    unfold syrProcessLaw
    rw [syrProcessExp]
    trans syrSumExp 1 (fun v => modSyrDist m k (modSyrBranch m v n₀) y)
    · congr 1
      funext v
      have h1 := ih (modSyrBranch m v n₀)
      unfold syrProcessLaw at h1
      exact h1
    · rw [syrSumExp_one_modSyrBranch hm n₀
        (fun x => modSyrDist_nonneg hm k x y) (fun x => modSyrDist_le_one hm k x y)]
      exact (modSyrDist_succ_left hm k n₀ y).symm

/-! ### 3.2 Exponential TV & `L^2` Mixing of `(K_m^*)^k δ_{n₀}` to `Unif(ZMod m)` -/

/-- Cauchy–Schwarz bridge: `modTV m μ ν ≤ (√m / 2) * ‖μ - ν‖_2`. -/
theorem modTV_le_sqrt_div_two_mul_l2Norm {m : ℕ} [NeZero m] (μ ν : ZMod m → ℝ) :
    modTV m μ ν ≤ (Real.sqrt (m : ℝ) / 2) * l2Norm m (fun x => μ x - ν x) := by
  unfold modTV l2Norm l2NormSq
  have hcs : (∑ x : ZMod m, |μ x - ν x|) ^ 2 ≤ (m : ℝ) * ∑ x : ZMod m, (μ x - ν x) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod m))
      (fun _ => (1 : ℝ)) (fun x => |μ x - ν x|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      mul_one, sq_abs] at h
    exact h
  have hsum_nn : 0 ≤ ∑ x : ZMod m, |μ x - ν x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsq_nn : 0 ≤ ∑ x : ZMod m, (μ x - ν x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hle : ∑ x : ZMod m, |μ x - ν x| ≤ Real.sqrt (m : ℝ) * Real.sqrt (∑ x : ZMod m, (μ x - ν x) ^ 2) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg m)]
    calc ∑ x : ZMod m, |μ x - ν x|
        = Real.sqrt ((∑ x : ZMod m, |μ x - ν x|) ^ 2) := (Real.sqrt_sq hsum_nn).symm
      _ ≤ Real.sqrt ((m : ℝ) * ∑ x : ZMod m, (μ x - ν x) ^ 2) := Real.sqrt_le_sqrt hcs
  linarith

/-- `‖δ_{n₀} - Unif‖_2 ≤ 1` for every `n₀ : ZMod m`. -/
private theorem l2Norm_delta_sub_unif_le_one {m : ℕ} [NeZero m] (n₀ : ZMod m) :
    l2Norm m (fun x => modDelta m n₀ x - modUnif m x) ≤ 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hsq : l2NormSq m (fun x => modDelta m n₀ x - modUnif m x) = 1 - 1 / (m : ℝ) := by
    unfold l2NormSq modDelta modUnif
    have hexp : ∀ x : ZMod m,
        ((if n₀ = x then (1 : ℝ) else 0) - 1 / (m : ℝ)) ^ 2 =
          (if n₀ = x then (1 : ℝ) else 0) - (2 / (m : ℝ)) * (if n₀ = x then (1 : ℝ) else 0) +
            (1 / (m : ℝ)) ^ 2 := by
      intro x; split_ifs <;> ring
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    simp only [Finset.mem_univ, ↓reduceIte]
    field_simp [ne_of_gt hm_pos]
    ring
  unfold l2Norm
  rw [hsq]
  have hle1 : 1 - 1 / (m : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (m : ℝ) := by positivity
    linarith
  calc Real.sqrt (1 - 1 / (m : ℝ)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hle1
    _ = 1 := Real.sqrt_one

/-- **Exponential Spectral TV Decay from ANY Starting Residue `n₀ : ZMod m` (`modSyrDist_tv_spectral_decay`)**:
For EVERY `m ≥ 5` with `Nat.Coprime m 6`, EVERY `n₀ : ZMod m`, and EVERY `k : ℕ`:
`modTV m (modSyrDist m k n₀) (modUnif m) ≤ (√m / 2) * ρ_m^{⌊k/2⌋}` (hence `≤ √m * ρ_m^{⌊k/2⌋}` and `→ 0`). -/
theorem modSyrDist_tv_spectral_decay {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6) [NeZero m]
    (k : ℕ) (n₀ : ZMod m) :
    modTV m (modSyrDist m k n₀) (modUnif m) ≤
      (Real.sqrt (m : ℝ) / 2) * (syrTwoStepRate m) ^ (k / 2) := by
  rw [← syrAdjIter_delta_eq_modSyrDist hm6 k n₀]
  have hsum_delta : ∑ x : ZMod m, modDelta m n₀ x = 1 := by unfold modDelta; simp
  have hl2 := syrAdjIter_l2_geom_decay hm5 hm6 k hsum_delta
  have htv := modTV_le_sqrt_div_two_mul_l2Norm (syrAdjIter m k (modDelta m n₀)) (modUnif m)
  have hd1 := l2Norm_delta_sub_unif_le_one n₀
  have hρ_nn : 0 ≤ (syrTwoStepRate m) ^ (k / 2) :=
    pow_nonneg (le_of_lt (syrTwoStepRate_pos hm5 hm6)) _
  have hrt_nn : 0 ≤ Real.sqrt (m : ℝ) / 2 := by positivity
  calc modTV m (syrAdjIter m k (modDelta m n₀)) (modUnif m)
      ≤ (Real.sqrt (m : ℝ) / 2) * l2Norm m (fun x => syrAdjIter m k (modDelta m n₀) x - modUnif m x) := htv
    _ ≤ (Real.sqrt (m : ℝ) / 2) * ((syrTwoStepRate m) ^ (k / 2) * l2Norm m (fun x => modDelta m n₀ x - modUnif m x)) :=
        mul_le_mul_of_nonneg_left hl2 hrt_nn
    _ ≤ (Real.sqrt (m : ℝ) / 2) * ((syrTwoStepRate m) ^ (k / 2) * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd1 hρ_nn) hrt_nn
    _ = (Real.sqrt (m : ℝ) / 2) * (syrTwoStepRate m) ^ (k / 2) := by ring

/-- Certified `m = 5` TV mixing rate: `modTV 5 (modSyrDist 5 k n₀) (modUnif 5) ≤ (√5 / 2) * (3 / 5)^{⌊k/2⌋}`. -/
theorem modSyrDist_tv_five_decay (k : ℕ) (n₀ : ZMod 5) :
    modTV 5 (modSyrDist 5 k n₀) (modUnif 5) ≤ (Real.sqrt 5 / 2) * (3 / 5 : ℝ) ^ (k / 2) := by
  have hm6 : Nat.Coprime 5 6 := by decide
  rw [← syrAdjIter_delta_eq_modSyrDist hm6 k n₀]
  have hsum_delta : ∑ x : ZMod 5, modDelta 5 n₀ x = 1 := by unfold modDelta; simp
  have hl2 := syrAdjIter_l2_geom_decay_of_rate (by decide : 5 ≤ 5) hm6 (by norm_num : (0 : ℝ) ≤ 3 / 5)
    (fun _ hg => syrOp_twoStep_five_lt_three_fifths hg) k hsum_delta
  have htv := modTV_le_sqrt_div_two_mul_l2Norm (syrAdjIter 5 k (modDelta 5 n₀)) (modUnif 5)
  have hd1 := l2Norm_delta_sub_unif_le_one n₀
  have hρ_nn : (0 : ℝ) ≤ (3 / 5 : ℝ) ^ (k / 2) := by positivity
  calc modTV 5 (syrAdjIter 5 k (modDelta 5 n₀)) (modUnif 5)
      ≤ (Real.sqrt (5 : ℝ) / 2) * l2Norm 5 (fun x => syrAdjIter 5 k (modDelta 5 n₀) x - modUnif 5 x) := by
        simpa using htv
    _ ≤ (Real.sqrt 5 / 2) * ((3 / 5 : ℝ) ^ (k / 2) * l2Norm 5 (fun x => modDelta 5 n₀ x - modUnif 5 x)) :=
        mul_le_mul_of_nonneg_left hl2 (by positivity)
    _ ≤ (Real.sqrt 5 / 2) * ((3 / 5 : ℝ) ^ (k / 2) * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd1 hρ_nn) (by positivity)
    _ = (Real.sqrt 5 / 2) * (3 / 5 : ℝ) ^ (k / 2) := by ring

/-- Certified `m = 7` TV mixing rate: `modTV 7 (modSyrDist 7 k n₀) (modUnif 7) ≤ (√7 / 2) * (7 / 10)^{⌊k/2⌋}`. -/
theorem modSyrDist_tv_seven_decay (k : ℕ) (n₀ : ZMod 7) :
    modTV 7 (modSyrDist 7 k n₀) (modUnif 7) ≤ (Real.sqrt 7 / 2) * (7 / 10 : ℝ) ^ (k / 2) := by
  have hm6 : Nat.Coprime 7 6 := by decide
  rw [← syrAdjIter_delta_eq_modSyrDist hm6 k n₀]
  have hsum_delta : ∑ x : ZMod 7, modDelta 7 n₀ x = 1 := by unfold modDelta; simp
  have hl2 := syrAdjIter_l2_geom_decay_of_rate (by decide : 5 ≤ 7) hm6 (by norm_num : (0 : ℝ) ≤ 7 / 10)
    (fun _ hg => syrOp_twoStep_seven_lt_seven_tenths hg) k hsum_delta
  have htv := modTV_le_sqrt_div_two_mul_l2Norm (syrAdjIter 7 k (modDelta 7 n₀)) (modUnif 7)
  have hd1 := l2Norm_delta_sub_unif_le_one n₀
  have hρ_nn : (0 : ℝ) ≤ (7 / 10 : ℝ) ^ (k / 2) := by positivity
  calc modTV 7 (syrAdjIter 7 k (modDelta 7 n₀)) (modUnif 7)
      ≤ (Real.sqrt (7 : ℝ) / 2) * l2Norm 7 (fun x => syrAdjIter 7 k (modDelta 7 n₀) x - modUnif 7 x) := by
        simpa using htv
    _ ≤ (Real.sqrt 7 / 2) * ((7 / 10 : ℝ) ^ (k / 2) * l2Norm 7 (fun x => modDelta 7 n₀ x - modUnif 7 x)) :=
        mul_le_mul_of_nonneg_left hl2 (by positivity)
    _ ≤ (Real.sqrt 7 / 2) * ((7 / 10 : ℝ) ^ (k / 2) * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd1 hρ_nn) (by positivity)
    _ = (Real.sqrt 7 / 2) * (7 / 10 : ℝ) ^ (k / 2) := by ring

/-- Asymptotic exponential TV convergence of the modular Syracuse chain to `Unif(ZMod m)`
from EVERY starting residue `n₀ : ZMod m`, for EVERY `m ≥ 5` with `Nat.Coprime m 6`. -/
theorem modSyrDist_tv_tendsto_zero {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6) [NeZero m]
    (n₀ : ZMod m) :
    Filter.Tendsto (fun k : ℕ => modTV m (modSyrDist m k n₀) (modUnif m))
      Filter.atTop (nhds 0) := by
  have hρ0 : 0 ≤ syrTwoStepRate m := le_of_lt (syrTwoStepRate_pos hm5 hm6)
  have hρ1 : syrTwoStepRate m < 1 := syrTwoStepRate_lt_one hm5 hm6
  have hpow_zero : Filter.Tendsto (fun k : ℕ => (syrTwoStepRate m) ^ (k / 2)) Filter.atTop (nhds 0) := by
    have ht : Filter.Tendsto (fun n : ℕ => (syrTwoStepRate m) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
    have hdiv : Filter.Tendsto (fun k : ℕ => k / 2) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      exact ⟨2 * b, fun k hk => by omega⟩
    exact ht.comp hdiv
  have hupper : Filter.Tendsto
      (fun k : ℕ => (Real.sqrt (m : ℝ) / 2) * (syrTwoStepRate m) ^ (k / 2))
      Filter.atTop (nhds 0) := by
    simpa [mul_zero] using hpow_zero.const_mul (Real.sqrt (m : ℝ) / 2)
  exact squeeze_zero (fun k => by
      unfold modTV
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    (fun k => modSyrDist_tv_spectral_decay hm5 hm6 k n₀) hupper

/-- Pointwise bound from `modTV`: `|μ y - ν y| ≤ 2 * modTV m μ ν`. -/
private theorem abs_sub_le_two_mul_modTV {m : ℕ} [NeZero m] (μ ν : ZMod m → ℝ) (y : ZMod m) :
    |μ y - ν y| ≤ 2 * modTV m μ ν := by
  unfold modTV
  have hle := Finset.single_le_sum (f := fun z => |μ z - ν z|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ y)
  linarith

/-! ### 3.3 Single-Class Exact CRT Pushforward Bridge (`n ≡ r mod m`) & `4.82×`-Past-Terras Bridge -/

/-- Exact `2`-adic valuation cylinder lemma:
for every list `vs : List ℕ` of positive integers, there exists a unique odd residue
`c < 2 ^ (vs.sum + 1)` such that `(Odd N ∧ syracuseVals vs.length N = vs) ↔ N % 2 ^ (vs.sum + 1) = c`. -/
theorem exists_unique_mod_of_syracuseVals (vs : List ℕ) (hpos : ∀ v ∈ vs, 1 ≤ v) :
    ∃ c : ℕ, c < 2 ^ (vs.sum + 1) ∧ Odd c ∧
      ∀ N : ℕ, (Odd N ∧ syracuseVals vs.length N = vs) ↔ N % 2 ^ (vs.sum + 1) = c := by
  induction vs with
  | nil =>
    refine ⟨1, by decide, ⟨0, by decide⟩, fun N => ?_⟩
    simp [syracuseVals, Nat.odd_iff]
  | cons v rest ih =>
    have hv : 1 ≤ v := hpos v List.mem_cons_self
    have hrest : ∀ w ∈ rest, 1 ≤ w := fun w hw => hpos w (List.mem_cons_of_mem v hw)
    obtain ⟨c₀, hc₀_lt, hc₀_odd, hc₀_iff⟩ := ih hrest
    set M₀ : ℕ := rest.sum + 1
    have hM₀ : 1 ≤ M₀ := by omega
    have hsum_eq : (v :: rest).sum + 1 = v + M₀ := by simp [M₀]; omega
    have h2vM_pos : 0 < 2 ^ (v + M₀) := Nat.two_pow_pos _
    have hNeZero : NeZero (2 ^ (v + M₀)) := ⟨Nat.ne_of_gt h2vM_pos⟩
    have hcop3 : Nat.Coprime 3 (2 ^ (v + M₀)) := (by decide : Nat.Coprime 3 2).pow_right (v + M₀)
    have h3u : IsUnit (3 : ZMod (2 ^ (v + M₀))) := (ZMod.isUnit_iff_coprime 3 _).mpr hcop3
    have h3inv : (3 : ZMod (2 ^ (v + M₀))) * (3 : ZMod (2 ^ (v + M₀)))⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ h3u
    let cZ : ZMod (2 ^ (v + M₀)) := (3 : ZMod (2 ^ (v + M₀)))⁻¹ * ((2 ^ v * c₀ : ℕ) - 1)
    let c : ℕ := cZ.val
    have hc_lt : c < 2 ^ (v + M₀) := ZMod.val_lt cZ
    have h3c1_zmod : ((3 * c + 1 : ℕ) : ZMod (2 ^ (v + M₀))) = ((2 ^ v * c₀ : ℕ) : ZMod (2 ^ (v + M₀))) := by
      push_cast
      have hc_cast : (c : ZMod (2 ^ (v + M₀))) = cZ := ZMod.natCast_zmod_val cZ
      rw [hc_cast]
      dsimp only [cZ]
      rw [← mul_assoc, h3inv, one_mul, sub_add_cancel]
      push_cast; rfl
    have h2vc0_lt : 2 ^ v * c₀ < 2 ^ (v + M₀) := by
      rw [pow_add]
      exact Nat.mul_lt_mul_of_pos_left hc₀_lt (Nat.two_pow_pos v)
    have h3c1_mod : (3 * c + 1) % 2 ^ (v + M₀) = 2 ^ v * c₀ := by
      have h1 := congrArg ZMod.val h3c1_zmod
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h2vc0_lt] at h1
      exact h1
    have h2dvd_pow : 2 ∣ 2 ^ (v + M₀) := dvd_pow_self 2 (by omega)
    have h2dvd_2v : 2 ∣ 2 ^ v := dvd_pow_self 2 (by omega)
    have hc_odd : Odd c := by
      rw [Nat.odd_iff]
      have hmod2 : (3 * c + 1) % 2 = (2 ^ v * c₀) % 2 := by
        rw [← Nat.mod_mod_of_dvd (3 * c + 1) h2dvd_pow, h3c1_mod]
      have hzero : (2 ^ v * c₀) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h2dvd_2v c₀)
      omega
    refine ⟨c, by rwa [hsum_eq], hc_odd, fun N => ?_⟩
    rw [hsum_eq]
    constructor
    · rintro ⟨_, hvals⟩
      simp only [List.length_cons, syracuseVals, List.cons.injEq] at hvals
      rcases hvals with ⟨hvN, hrestN⟩
      have hstep_odd : Odd (syracuseStep N) := Nat.odd_iff.mpr (syracuseStep_mod_two N)
      have hstep_mod : syracuseStep N % 2 ^ M₀ = c₀ :=
        (hc₀_iff (syracuseStep N)).mp ⟨hstep_odd, hrestN⟩
      have hstep_eq : syracuseStep N = c₀ + 2 ^ M₀ * (syracuseStep N / 2 ^ M₀) := by
        have hdm := Nat.mod_add_div (syracuseStep N) (2 ^ M₀)
        linarith
      have hmulN : 3 * N + 1 = 2 ^ v * c₀ + 2 ^ (v + M₀) * (syracuseStep N / 2 ^ M₀) := by
        have h1 := syracuseVal_mul_syracuseStep N
        rw [hvN, hstep_eq] at h1
        rw [pow_add]
        linarith
      have h3N_zmod : ((3 * N + 1 : ℕ) : ZMod (2 ^ (v + M₀))) =
          ((3 * c + 1 : ℕ) : ZMod (2 ^ (v + M₀))) := by
        rw [h3c1_zmod, hmulN]
        push_cast
        have hzero : ((2 : ZMod (2 ^ (v + M₀))) ^ (v + M₀)) = 0 := by
          change (((2 : ℕ) : ZMod (2 ^ (v + M₀))) ^ (v + M₀)) = 0
          rw [← Nat.cast_pow]
          exact ZMod.natCast_self _
        rw [hzero, zero_mul, add_zero]
      have hN_zmod : (N : ZMod (2 ^ (v + M₀))) = (c : ZMod (2 ^ (v + M₀))) := by
        push_cast at h3N_zmod
        have h3eq : (3 : ZMod (2 ^ (v + M₀))) * (N : ZMod (2 ^ (v + M₀))) =
            3 * (c : ZMod (2 ^ (v + M₀))) := add_right_cancel h3N_zmod
        have hmul := congrArg (fun w => (3 : ZMod (2 ^ (v + M₀)))⁻¹ * w) h3eq
        rwa [← mul_assoc, mul_comm (3 : ZMod (2 ^ (v + M₀)))⁻¹, h3inv, one_mul,
          ← mul_assoc, mul_comm (3 : ZMod (2 ^ (v + M₀)))⁻¹, h3inv, one_mul] at hmul
      have hval := congrArg ZMod.val hN_zmod
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hc_lt] at hval
      exact hval
    · intro hNmod
      have h3N_mod : (3 * N + 1) % 2 ^ (v + M₀) = 2 ^ v * c₀ := by
        have hmodeq : N ≡ c [MOD 2 ^ (v + M₀)] := by
          unfold Nat.ModEq; rw [hNmod, Nat.mod_eq_of_lt hc_lt]
        have h3modeq : (3 * N + 1) % 2 ^ (v + M₀) = (3 * c + 1) % 2 ^ (v + M₀) :=
          (hmodeq.mul_left 3).add_right 1
        exact h3modeq.trans h3c1_mod
      set q : ℕ := (3 * N + 1) / 2 ^ (v + M₀)
      set M : ℕ := c₀ + 2 ^ M₀ * q
      have h3N_eq : 3 * N + 1 = 2 ^ v * M := by
        have hdm := Nat.mod_add_div (3 * N + 1) (2 ^ (v + M₀))
        rw [h3N_mod] at hdm
        dsimp only [M]
        rw [mul_add, ← mul_assoc, ← pow_add]
        dsimp only [q]
        linarith
      have hM_odd : Odd M := by
        rw [Nat.odd_iff]
        have h2M0 : 2 ∣ 2 ^ M₀ := dvd_pow_self 2 (by omega)
        have hmod2 : (2 ^ M₀ * q) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h2M0 q)
        have hc0_mod : c₀ % 2 = 1 := Nat.odd_iff.mp hc₀_odd
        dsimp only [M]; omega
      have hN_odd : Odd N := by
        rw [Nat.odd_iff]
        have hzero : (2 ^ v * M) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h2dvd_2v M)
        omega
      have hvN : syracuseVal N = v := by
        rw [syracuseVal_eq_factorization, h3N_eq]
        have hM_ne : M ≠ 0 := by rcases hM_odd with ⟨k, hk⟩; omega
        rw [Nat.factorization_mul (Nat.ne_of_gt (Nat.two_pow_pos v)) hM_ne, Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
        have hndvd : ¬ (2 ∣ M) := by have := Nat.odd_iff.mp hM_odd; omega
        rw [Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
      have hstepN : syracuseStep N = M := by
        rw [syracuseStep_eq_div, hvN, h3N_eq, Nat.mul_div_cancel_left M (Nat.two_pow_pos v)]
      have hM_mod : M % 2 ^ M₀ = c₀ := by
        dsimp only [M]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc₀_lt]
      have hrestN : syracuseVals rest.length (syracuseStep N) = rest := by
        rw [hstepN]
        exact ((hc₀_iff M).mpr hM_mod).2
      refine ⟨hN_odd, ?_⟩
      simp only [List.length_cons, syracuseVals, hvN, hrestN]

/-- Finite set of all length-`t` positive valuation lists with total sum `≤ L`. -/
def validValLists : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | t + 1, L =>
      (Finset.Icc 1 L).biUnion fun v =>
        (validValLists t (L - v)).image (v :: ·)

theorem mem_validValLists_iff (t L : ℕ) (vs : List ℕ) :
    vs ∈ validValLists t L ↔ vs.length = t ∧ (∀ v ∈ vs, 1 ≤ v) ∧ vs.sum ≤ L := by
  induction t generalizing L vs with
  | zero =>
    simp only [validValLists, Finset.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨hlen, _, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ t ih =>
    simp only [validValLists, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨v, ⟨hv1, hvL⟩, rest, hrest, rfl⟩
      rcases (ih (L - v) rest).mp hrest with ⟨hlen, hpos, hsum⟩
      refine ⟨by simp [hlen], fun w hw => ?_, by simp; omega⟩
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact hv1
      · exact hpos w hw'
    · rintro ⟨hlen, hpos, hsum⟩
      match vs with
      | [] => simp at hlen
      | v :: rest =>
        simp only [List.length_cons, List.sum_cons, Nat.add_right_cancel_iff] at hlen hsum
        have hv1 : 1 ≤ v := hpos v List.mem_cons_self
        refine ⟨v, ⟨hv1, by omega⟩, rest, (ih (L - v) rest).mpr ⟨hlen, fun w hw => hpos w (List.mem_cons_of_mem v hw), by omega⟩, rfl⟩

/-- Exponential cardinality bound: `(validValLists t L).card ≤ 2 ^ L`. -/
theorem validValLists_card_le_two_pow (t L : ℕ) :
    (validValLists t L).card ≤ 2 ^ L := by
  induction t generalizing L with
  | zero =>
    simp only [validValLists, Finset.card_singleton]
    exact Nat.one_le_pow L 2 (by decide)
  | succ t ih =>
    calc (validValLists (t + 1) L).card
        ≤ ∑ v ∈ Finset.Icc 1 L, ((validValLists t (L - v)).image (v :: ·)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ v ∈ Finset.Icc 1 L, 2 ^ (L - v) := by
          refine Finset.sum_le_sum fun v _ => le_trans Finset.card_image_le (ih (L - v))
      _ ≤ 2 ^ L := by
          clear ih
          induction L with
          | zero => simp
          | succ L ihL =>
            have hsplit : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsplit, Finset.sum_insert (by simp)]
            have hshift : ∑ v ∈ Finset.Icc 1 L, 2 ^ (L + 1 - v) =
                2 * ∑ v ∈ Finset.Icc 1 L, 2 ^ (L - v) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun v hv => ?_
              have hvL : v ≤ L := (Finset.mem_Icc.mp hv).2
              rw [show L + 1 - v = (L - v) + 1 by omega, pow_succ']
            rw [Nat.sub_self, pow_zero, hshift, pow_succ']
            have hlt : ∑ v ∈ Finset.Icc 1 L, 2 ^ (L - v) ≤ 2 ^ L - 1 ∨ L = 0 := by
              by_cases hL0 : L = 0
              · exact Or.inr hL0
              · left
                clear hshift hsplit ihL
                induction L with
                | zero => omega
                | succ k ihk =>
                  by_cases hk0 : k = 0
                  · subst hk0; simp
                  · have hsp : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
                      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                    rw [hsp, Finset.sum_insert (by simp), Nat.sub_self, pow_zero]
                    have hsh : ∑ v ∈ Finset.Icc 1 k, 2 ^ (k + 1 - v) =
                        2 * ∑ v ∈ Finset.Icc 1 k, 2 ^ (k - v) := by
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun v hv => ?_
                      have hvk : v ≤ k := (Finset.mem_Icc.mp hv).2
                      rw [show k + 1 - v = (k - v) + 1 by omega, pow_succ']
                    rw [hsh, pow_succ']
                    have hk1 := ihk hk0
                    have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
                    omega
            rcases hlt with h1 | rfl
            · have h2L : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
              omega
            · simp

/-- Exact total weight of `validValLists t L` equals `∑ S < L + 1, syrSumProb t S`. -/
private theorem validValLists_weight_sum_eq (t L : ℕ) :
    ∑ vs ∈ validValLists t L, (2 : ℝ)⁻¹ ^ vs.sum = ∑ S ∈ Finset.range (L + 1), syrSumProb t S := by
  have hfiber : ∀ t L S : ℕ, S ≤ L →
      ∑ vs ∈ (validValLists t L).filter (fun vs => vs.sum = S), (2 : ℝ)⁻¹ ^ vs.sum = syrSumProb t S := by
    intro t
    induction t with
    | zero =>
      intro L S _
      unfold validValLists syrSumProb
      rw [Finset.sum_filter, Finset.sum_singleton]
      by_cases hS : S = 0
      · subst hS; simp
      · have hne : (0 : ℕ) ≠ S := Ne.symm hS
        simp [hS, hne]
    | succ t ih =>
      intro L S hSL
      have hconv := syrSumProb_add 1 t S
      rw [show 1 + t = t + 1 by omega] at hconv
      rw [hconv]
      have hpart :
          (validValLists (t + 1) L).filter (fun vs => vs.sum = S) =
            (Finset.Icc 1 S).biUnion fun v =>
              ((validValLists t (L - v)).filter (fun rest => rest.sum = S - v)).image (v :: ·) := by
        ext vs
        simp only [Finset.mem_filter, mem_validValLists_iff, Finset.mem_biUnion, Finset.mem_Icc,
          Finset.mem_image]
        constructor
        · rintro ⟨⟨hlen, hpos, _⟩, hsum⟩
          match vs with
          | [] => simp at hlen
          | v :: rest =>
            simp only [List.length_cons, List.sum_cons, Nat.add_right_cancel_iff] at hlen hsum
            have hv1 : 1 ≤ v := hpos v List.mem_cons_self
            refine ⟨v, ⟨hv1, by omega⟩, rest, ⟨⟨hlen, fun w hw => hpos w (List.mem_cons_of_mem v hw), by omega⟩, by omega⟩, rfl⟩
        · rintro ⟨v, ⟨hv1, hvS⟩, rest, ⟨⟨hlen, hpos, _⟩, hsum⟩, rfl⟩
          refine ⟨⟨by simp [hlen], fun w hw => ?_, by simp; omega⟩, by simp; omega⟩
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact hv1
          · exact hpos w hw'
      rw [hpart, Finset.sum_biUnion]
      · have hterm : ∀ v ∈ Finset.Icc 1 S,
            ∑ vs ∈ ((validValLists t (L - v)).filter (fun rest => rest.sum = S - v)).image (v :: ·),
                (2 : ℝ)⁻¹ ^ vs.sum =
              syrSumProb 1 v * syrSumProb t (S - v) := by
          intro v hv
          have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv).1
          have hvS : v ≤ S := (Finset.mem_Icc.mp hv).2
          rw [Finset.sum_image (fun a _ b _ h => (List.cons.inj h).2)]
          have hpow : ∀ rest : List ℕ, (2 : ℝ)⁻¹ ^ (v :: rest).sum = (2 : ℝ)⁻¹ ^ v * (2 : ℝ)⁻¹ ^ rest.sum := by
            intro rest; simp [pow_add]
          simp_rw [hpow, ← Finset.mul_sum]
          rw [ih (L - v) (S - v) (by omega)]
          have hp1 : syrSumProb 1 v = (2 : ℝ)⁻¹ ^ v := by
            unfold syrSumProb
            have hnot : ¬ v < 1 := by omega
            simp [hnot, one_div]
          rw [hp1]
        rw [Finset.sum_congr rfl hterm]
        have hrange : Finset.range (S + 1) = insert 0 (Finset.Icc 1 S) := by
          ext v; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hrange, Finset.sum_insert (by simp)]
        have hp0 : syrSumProb 1 0 = 0 := by unfold syrSumProb; simp
        rw [hp0, zero_mul, zero_add]
      · intro v₁ _ v₂ _ hne
        show Disjoint _ _
        rw [Finset.disjoint_left]
        intro vs h1 h2
        rcases Finset.mem_image.mp h1 with ⟨r₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨r₂, _, heq⟩
        exact hne (List.cons.inj heq).1.symm
  have hfib_sum := Finset.sum_fiberwise_of_maps_to (s := validValLists t L) (t := Finset.range (L + 1))
    (g := List.sum) (f := fun vs => (2 : ℝ)⁻¹ ^ vs.sum)
    (fun vs hvs => Finset.mem_range.mpr (Nat.lt_succ_of_le ((mem_validValLists_iff t L vs).mp hvs).2.2))
  rw [← hfib_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  exact hfiber t L S (Nat.le_of_lt_succ (Finset.mem_range.mp hS))

/-- Pointwise truncation lower bound: finite-`L` list weights lie below `modSyrDist m t n₀ y`. -/
private theorem validValLists_weight_le_modSyrDist {m : ℕ} (hm : Nat.Coprime m 6) [NeZero m]
    (t L : ℕ) (n₀ y : ZMod m) :
    ∑ vs ∈ (validValLists t L).filter (fun vs => syrModOrbit m vs n₀ = y), (2 : ℝ)⁻¹ ^ vs.sum ≤
      modSyrDist m t n₀ y := by
  induction t generalizing L n₀ with
  | zero =>
    unfold validValLists modSyrDist
    rw [Finset.sum_filter, Finset.sum_singleton]
    by_cases h : n₀ = y <;> simp [h, syrModOrbit]
  | succ t ih =>
    rw [modSyrDist_succ_left hm t n₀ y]
    set d := syrOrder m
    have hd : 0 < d := syrOrder_pos hm
    have hsplit :
        (validValLists (t + 1) L).filter (fun vs => syrModOrbit m vs n₀ = y) =
          (Finset.Icc 1 L).biUnion fun v =>
            ((validValLists t (L - v)).filter (fun rest => syrModOrbit m rest (modSyrBranch m v n₀) = y)).image (v :: ·) := by
      ext vs
      simp only [Finset.mem_filter, mem_validValLists_iff, Finset.mem_biUnion, Finset.mem_Icc,
        Finset.mem_image]
      constructor
      · rintro ⟨⟨hlen, hpos, hsum⟩, horb⟩
        match vs with
        | [] => simp at hlen
        | v :: rest =>
          simp only [List.length_cons, List.sum_cons, Nat.add_right_cancel_iff] at hlen hsum
          have hv1 : 1 ≤ v := hpos v List.mem_cons_self
          refine ⟨v, ⟨hv1, by omega⟩, rest,
            ⟨⟨hlen, fun w hw => hpos w (List.mem_cons_of_mem v hw), by omega⟩, horb⟩, rfl⟩
      · rintro ⟨v, ⟨hv1, hvL⟩, rest, ⟨⟨hlen, hpos, hsum⟩, horb⟩, rfl⟩
        refine ⟨⟨by simp [hlen], fun w hw => ?_, by simp; omega⟩, horb⟩
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact hv1
        · exact hpos w hw'
    rw [hsplit, Finset.sum_biUnion]
    · have hstep1 :
          ∑ v ∈ Finset.Icc 1 L,
              ∑ vs ∈ ((validValLists t (L - v)).filter
                  (fun rest => syrModOrbit m rest (modSyrBranch m v n₀) = y)).image (v :: ·),
                (2 : ℝ)⁻¹ ^ vs.sum ≤
            ∑ v ∈ Finset.Icc 1 L, (2 : ℝ)⁻¹ ^ v * modSyrDist m t (modSyrBranch m v n₀) y := by
        refine Finset.sum_le_sum fun v _ => ?_
        rw [Finset.sum_image (fun a _ b _ h => (List.cons.inj h).2)]
        have hpow : ∀ rest : List ℕ, (2 : ℝ)⁻¹ ^ (v :: rest).sum = (2 : ℝ)⁻¹ ^ v * (2 : ℝ)⁻¹ ^ rest.sum := by
          intro rest; simp [pow_add]
        simp_rw [hpow, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (ih (L - v) (modSyrBranch m v n₀)) (by positivity)
      have hstep2 :
          ∑ v ∈ Finset.Icc 1 L, (2 : ℝ)⁻¹ ^ v * modSyrDist m t (modSyrBranch m v n₀) y ≤
            ∑ r : Fin d, geomWeight d r * modSyrDist m t (modSyrBranch m (r.val + 1) n₀) y := by
        have htrunc :
            ∑ v ∈ Finset.Icc 1 L, (2 : ℝ)⁻¹ ^ v * modSyrDist m t (modSyrBranch m v n₀) y =
              syrSumExpTrunc 1 (fun v => modSyrDist m t (modSyrBranch m v n₀) y) (L + 1) := by
          unfold syrSumExpTrunc
          rw [Finset.sum_range_succ']
          have hp0 : syrSumProb 1 0 = 0 := by unfold syrSumProb; simp
          rw [hp0, zero_mul, add_zero]
          have hIcc : Finset.Icc 1 L = (Finset.range L).image (· + 1) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
            constructor
            · intro ⟨h1, hL⟩; exact ⟨x - 1, by omega, by omega⟩
            · rintro ⟨k, hk, rfl⟩; omega
          rw [hIcc, Finset.sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hp1 : syrSumProb 1 (k + 1) = (2 : ℝ)⁻¹ ^ (k + 1) := by
            unfold syrSumProb; simp [one_div]
          rw [hp1]
        rw [htrunc]
        have hle := syrSumExpTrunc_le_syrSumExp 1
          (fun v => modSyrDist_le_one hm t (modSyrBranch m v n₀) y) (L + 1)
        rwa [syrSumExp_one_modSyrBranch hm n₀
          (fun x => modSyrDist_nonneg hm t x y) (fun x => modSyrDist_le_one hm t x y)] at hle
      exact le_trans hstep1 hstep2
    · intro v₁ _ v₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro vs h1 h2
      rcases Finset.mem_image.mp h1 with ⟨r₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨r₂, _, heq⟩
      exact hne (List.cons.inj heq).1.symm

/-- Tail bound for the `validValLists` truncation of `modSyrDist`. -/
private theorem modSyrDist_sub_validValLists_le {m : ℕ} (hm : Nat.Coprime m 6) [NeZero m]
    (t L : ℕ) (n₀ y : ZMod m) :
    0 ≤ modSyrDist m t n₀ y -
        ∑ vs ∈ (validValLists t L).filter (fun vs => syrModOrbit m vs n₀ = y), (2 : ℝ)⁻¹ ^ vs.sum ∧
    modSyrDist m t n₀ y -
        ∑ vs ∈ (validValLists t L).filter (fun vs => syrModOrbit m vs n₀ = y), (2 : ℝ)⁻¹ ^ vs.sum ≤
      (2 : ℝ) ^ t * (3 / 4 : ℝ) ^ L := by
  have hnn : ∀ z : ZMod m,
      0 ≤ modSyrDist m t n₀ z -
        ∑ vs ∈ (validValLists t L).filter (fun vs => syrModOrbit m vs n₀ = z), (2 : ℝ)⁻¹ ^ vs.sum :=
    fun z => sub_nonneg.mpr (validValLists_weight_le_modSyrDist hm t L n₀ z)
  refine ⟨hnn y, ?_⟩
  have hsingle := Finset.single_le_sum (f := fun z =>
      modSyrDist m t n₀ z -
        ∑ vs ∈ (validValLists t L).filter (fun vs => syrModOrbit m vs n₀ = z), (2 : ℝ)⁻¹ ^ vs.sum)
    (fun z _ => hnn z) (Finset.mem_univ y)
  rw [Finset.sum_sub_distrib, modSyrDist_sum_one hm t n₀] at hsingle
  have hfib := Finset.sum_fiberwise_of_maps_to (s := validValLists t L) (t := (Finset.univ : Finset (ZMod m)))
    (g := fun vs => syrModOrbit m vs n₀) (f := fun vs => (2 : ℝ)⁻¹ ^ vs.sum)
    (fun _ _ => Finset.mem_univ _)
  rw [hfib, validValLists_weight_sum_eq t L] at hsingle
  have htail : 1 - ∑ S ∈ Finset.range (L + 1), syrSumProb t S ≤ (2 : ℝ) ^ t * (3 / 4 : ℝ) ^ L := by
    rw [← syrSumLaw_tail_eq_one_sub t (L + 1)]
    by_cases ht : t = 0
    · subst ht
      rw [syrSumLaw_zero]
      have hnot : ¬ (L + 1 ≤ 0) := by omega
      simp only [hnot, ↓reduceIte]
      positivity
    · have hcongr : syrSumLaw t (fun S => L + 1 ≤ S) = syrSumLaw t (fun S => L < S) :=
        syrSumLaw_congr t (fun S => by omega)
      rw [hcongr]
      have h43 := syrSumLaw_tail_four_thirds (Nat.pos_of_ne_zero ht) L
      have hpow_le : (3 / 4 : ℝ) ^ (L + 1) ≤ (3 / 4 : ℝ) ^ L := by
        rw [pow_succ]
        have hnn34 : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ L := by positivity
        linarith
      exact le_trans h43 (mul_le_mul_of_nonneg_left hpow_le (by positivity))
  linarith

private theorem probApIcc_eq_card_div (X a b : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    probApIcc X a b P = (((apIcc X a b).filter P).card : ℝ) / ((apIcc X a b).card : ℝ) := by
  unfold probApIcc
  congr 2
  exact congrArg Finset.card (by ext N; simp)

/-- **Single-Class Exact CRT Syracuse Pushforward Bound (`probApIcc_syrIter_mod_sub_modSyrDist_le`)**:
For EVERY `m ≥ 5` with `Nat.Coprime m 6`, EVERY odd `b : ℕ` (with `r := (b : ZMod m)`),
EVERY `t, L : ℕ`, EVERY target `y : ZMod m`, and `X ≥ 4 * m`:
`|probApIcc X (2 * m) b (fun N => (syracuseIter t N : ZMod m) = y) - modSyrDist m t r y|
  ≤ 2 * ((2 : ℝ)^t * (3 / 4)^L + (2 : ℝ)^L * (8 * m / X))`. -/
theorem probApIcc_syrIter_mod_sub_modSyrDist_le {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6) [NeZero m]
    {b : ℕ} (hb : Odd b) (t L : ℕ) (y : ZMod m) {X : ℕ} (hX : 4 * m ≤ X) :
    |probApIcc X (2 * m) b (fun N => (syracuseIter t N : ZMod m) = y) - modSyrDist m t (b : ZMod m) y| ≤
      2 * ((2 : ℝ) ^ t * (3 / 4 : ℝ) ^ L + (2 : ℝ) ^ L * (8 * (m : ℝ) / (X : ℝ))) := by
  have hm1 : 1 ≤ m := by omega
  have h2m1 : 1 ≤ 2 * m := by omega
  have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hX_posR : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  set D : ℝ := ((apIcc X (2 * m) b).card : ℝ)
  have hD_bounds := card_apIcc_bounds h2m1 X b
  have hD_lo : (X : ℝ) / (4 * (m : ℝ)) ≤ D := by
    have h4mX : 4 * (m : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have h1 : (1 : ℝ) ≤ (X : ℝ) / (4 * (m : ℝ)) := by rw [one_le_div (by positivity)]; exact h4mX
    have h2 : (X : ℝ) / ((2 * m : ℕ) : ℝ) = 2 * ((X : ℝ) / (4 * (m : ℝ))) := by push_cast; ring
    dsimp only [D]; linarith [hD_bounds.1]
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_lo
  -- For each `vs ∈ validValLists t L`, compute `|probApIcc X (2*m) b (syracuseVals t N = vs) - 2^{-vs.sum}| ≤ 8 * m / X`!
  have hcell : ∀ vs ∈ validValLists t L,
      |probApIcc X (2 * m) b (fun N => syracuseVals t N = vs) - (2 : ℝ)⁻¹ ^ vs.sum| ≤
        8 * (m : ℝ) / (X : ℝ) := by
    intro vs hvs
    rcases (mem_validValLists_iff t L vs).mp hvs with ⟨hlen, hpos, _⟩
    obtain ⟨c, hc_lt, hc_odd, hc_iff⟩ := exists_unique_mod_of_syracuseVals vs hpos
    set S := vs.sum
    have h2cop_m : Nat.Coprime (2 ^ (S + 1)) m :=
      ((Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ 6) hm6).symm).pow_left (S + 1)
    let crt := Nat.chineseRemainder h2cop_m c (b % m)
    let r₁ : ℕ := crt.val % (2 ^ (S + 1) * m)
    have hmod_pos : 0 < 2 ^ (S + 1) * m := Nat.mul_pos (Nat.two_pow_pos _) hm1
    have hr₁_lt : r₁ < 2 ^ (S + 1) * m := Nat.mod_lt _ hmod_pos
    have hr₁_2 : r₁ % 2 ^ (S + 1) = c := by
      have h1 : r₁ ≡ crt.val [MOD 2 ^ (S + 1)] := Nat.ModEq.of_mul_right m (Nat.mod_modEq crt.val _)
      have htr := h1.trans crt.property.1
      unfold Nat.ModEq at htr; rwa [Nat.mod_eq_of_lt hc_lt] at htr
    have hr₁_m : r₁ % m = b % m := by
      have h1 : r₁ ≡ crt.val [MOD m] := Nat.ModEq.of_mul_left (2 ^ (S + 1)) (Nat.mod_modEq crt.val _)
      have htr := h1.trans crt.property.2
      unfold Nat.ModEq at htr; rwa [Nat.mod_eq_of_lt (Nat.mod_lt b hm1)] at htr
    have hset_eq : (apIcc X (2 * m) b).filter (fun N => syracuseVals t N = vs) =
        apIcc X (2 ^ (S + 1) * m) r₁ := by
      ext N
      simp only [Finset.mem_filter, apIcc, Nat.mod_eq_of_lt hr₁_lt]
      have h2m_cop : Nat.Coprime 2 m := (Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ 6) hm6).symm
      have hb_mod2 : b % 2 = 1 := Nat.odd_iff.mp hb
      have h2dvd : 2 ∣ 2 ^ (S + 1) := dvd_pow_self 2 (Nat.succ_ne_zero S)
      constructor
      · rintro ⟨⟨hIcc, hN2m⟩, hvals⟩
        have hN_mod2m : N ≡ b [MOD 2 * m] := hN2m
        have hN_pair := (Nat.modEq_and_modEq_iff_modEq_mul h2m_cop).mpr hN_mod2m
        have hN_odd : Odd N := by
          rw [Nat.odd_iff]; have h := hN_pair.1; unfold Nat.ModEq at h; omega
        have hN_2S : N % 2 ^ (S + 1) = c := (hc_iff N).mp ⟨hN_odd, by rwa [hlen]⟩
        have hN_m : N % m = b % m := hN_pair.2
        have h1 : N ≡ r₁ [MOD 2 ^ (S + 1)] := by unfold Nat.ModEq; rw [hN_2S, hr₁_2]
        have h2 : N ≡ r₁ [MOD m] := by unfold Nat.ModEq; rw [hN_m, hr₁_m]
        have h3 := (Nat.modEq_and_modEq_iff_modEq_mul h2cop_m).mp ⟨h1, h2⟩
        unfold Nat.ModEq at h3
        rw [Nat.mod_eq_of_lt hr₁_lt] at h3
        exact ⟨hIcc, h3⟩
      · rintro ⟨hIcc, hNmod⟩
        have h1 : N ≡ r₁ [MOD 2 ^ (S + 1) * m] := by
          unfold Nat.ModEq; rw [hNmod, Nat.mod_eq_of_lt hr₁_lt]
        have hpair := (Nat.modEq_and_modEq_iff_modEq_mul h2cop_m).mpr h1
        have hN_2S : N % 2 ^ (S + 1) = c := by
          have h := hpair.1; unfold Nat.ModEq at h; rwa [hr₁_2] at h
        have hN_m : N % m = b % m := by
          have h := hpair.2; unfold Nat.ModEq at h; rwa [hr₁_m] at h
        have hN_odd_vals := (hc_iff N).mpr hN_2S
        have hN_mod2 : N % 2 = b % 2 := by rw [Nat.odd_iff.mp hN_odd_vals.1, hb_mod2]
        have hN_2m : N % (2 * m) = b % (2 * m) :=
          (Nat.modEq_and_modEq_iff_modEq_mul h2m_cop).mp ⟨hN_mod2, hN_m⟩
        exact ⟨⟨hIcc, hN_2m⟩, by rw [← hlen]; exact hN_odd_vals.2⟩
    rw [probApIcc_eq_card_div, hset_eq]
    set C : ℝ := ((apIcc X (2 ^ (S + 1) * m) r₁).card : ℝ)
    have hC_bounds := card_apIcc_bounds (Nat.succ_le_of_lt hmod_pos) X r₁
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
    have hinv_eq : (2 : ℝ)⁻¹ ^ S = ((2 * m : ℕ) : ℝ) / ((2 ^ (S + 1) * m : ℕ) : ℝ) := by
      push_cast; rw [pow_succ, inv_pow]; field_simp [ne_of_gt hm_posR, ne_of_gt hpow_pos]
    have hdiff_num : |C - D * (2 : ℝ)⁻¹ ^ S| ≤ 2 := by
      have hident : C - D * (2 : ℝ)⁻¹ ^ S =
          (C - (X : ℝ) / ((2 ^ (S + 1) * m : ℕ) : ℝ)) -
          (D - (X : ℝ) / ((2 * m : ℕ) : ℝ)) * (2 : ℝ)⁻¹ ^ S := by
        rw [hinv_eq]
        have hq1 : ((2 * m : ℕ) : ℝ) ≠ 0 := by positivity
        have hq2 : ((2 ^ (S + 1) * m : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hq1, hq2]; ring
      have h1 : |C - (X : ℝ) / ((2 ^ (S + 1) * m : ℕ) : ℝ)| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hC_bounds.1], by linarith [hC_bounds.2]⟩
      have h2 : |D - (X : ℝ) / ((2 * m : ℕ) : ℝ)| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hD_bounds.1], by linarith [hD_bounds.2]⟩
      have hpow_nn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ S := by positivity
      have hpow_le1 : (2 : ℝ)⁻¹ ^ S ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hprod : |D - (X : ℝ) / ((2 * m : ℕ) : ℝ)| * (2 : ℝ)⁻¹ ^ S ≤ 1 := by
        have := mul_le_mul h2 hpow_le1 hpow_nn (by norm_num)
        linarith
      calc |C - D * (2 : ℝ)⁻¹ ^ S|
          = |(C - (X : ℝ) / ((2 ^ (S + 1) * m : ℕ) : ℝ)) -
              (D - (X : ℝ) / ((2 * m : ℕ) : ℝ)) * (2 : ℝ)⁻¹ ^ S| := by rw [hident]
        _ ≤ |C - (X : ℝ) / ((2 ^ (S + 1) * m : ℕ) : ℝ)| +
              |(D - (X : ℝ) / ((2 * m : ℕ) : ℝ)) * (2 : ℝ)⁻¹ ^ S| := abs_sub _ _
        _ = |C - (X : ℝ) / ((2 ^ (S + 1) * m : ℕ) : ℝ)| +
              |D - (X : ℝ) / ((2 * m : ℕ) : ℝ)| * (2 : ℝ)⁻¹ ^ S := by
            rw [abs_mul, abs_of_nonneg hpow_nn]
        _ ≤ 2 := by linarith
    change |C / D - (2 : ℝ)⁻¹ ^ S| ≤ 8 * (m : ℝ) / (X : ℝ)
    rw [show C / D - (2 : ℝ)⁻¹ ^ S = (C - D * (2 : ℝ)⁻¹ ^ S) / D by field_simp [ne_of_gt hD_pos],
      abs_div, abs_of_pos hD_pos]
    calc |C - D * (2 : ℝ)⁻¹ ^ S| / D
        ≤ 2 / D := div_le_div_of_nonneg_right hdiff_num (le_of_lt hD_pos)
      _ ≤ 2 / ((X : ℝ) / (4 * (m : ℝ))) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hD_lo
      _ = 8 * (m : ℝ) / (X : ℝ) := by field_simp [ne_of_gt hX_posR, ne_of_gt hm_posR]; ring
  -- Helper: finite disjoint union of `probApIcc` over any subset `F ⊆ validValLists t L`.
  have hsum_prob : ∀ (F : Finset (List ℕ)),
      probApIcc X (2 * m) b (fun N => syracuseVals t N ∈ F) =
        ∑ vs ∈ F, probApIcc X (2 * m) b (fun N => syracuseVals t N = vs) := by
    intro F
    rw [probApIcc_eq_card_div]
    simp_rw [probApIcc_eq_card_div]
    rw [← Finset.sum_div]
    congr 1
    have hcard_bi : ((apIcc X (2 * m) b).filter (fun N => syracuseVals t N ∈ F)).card =
        ∑ vs ∈ F, ((apIcc X (2 * m) b).filter (fun N => syracuseVals t N = vs)).card := by
      have hbi : (apIcc X (2 * m) b).filter (fun N => syracuseVals t N ∈ F) =
          F.biUnion (fun vs => (apIcc X (2 * m) b).filter (fun N => syracuseVals t N = vs)) := by
        ext N; simp only [Finset.mem_filter, Finset.mem_biUnion]
        exact ⟨fun ⟨hN, hmem⟩ => ⟨syracuseVals t N, hmem, hN, rfl⟩,
          fun ⟨vs, hvs, hN, heq⟩ => ⟨hN, heq ▸ hvs⟩⟩
      rw [hbi, Finset.card_biUnion]
      intro v₁ _ v₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro N h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      exact hne (e1.symm.trans e2)
    exact_mod_cast hcard_bi
  -- For any `N ∈ apIcc X (2 * m) b`, `Odd N`, `(N : ZMod m) = (b : ZMod m)`, and all vals in `syracuseVals t N` are `≥ 1`.
  have hmem_props : ∀ N ∈ apIcc X (2 * m) b,
      Odd N ∧ (N : ZMod m) = (b : ZMod m) ∧
        (syracuseVals t N).length = t ∧ (∀ v ∈ syracuseVals t N, 1 ≤ v) := by
    intro N hN
    have hN2m : N % (2 * m) = b % (2 * m) := (Finset.mem_filter.mp hN).2
    have h2m_cop : Nat.Coprime 2 m := (Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ 6) hm6).symm
    have hpair := (Nat.modEq_and_modEq_iff_modEq_mul h2m_cop).mpr (show N ≡ b [MOD 2 * m] from hN2m)
    have hN_odd : Odd N := by
      rw [Nat.odd_iff]; have h := hpair.1; unfold Nat.ModEq at h; rw [Nat.odd_iff.mp hb] at h; exact h
    have hN_zmod : (N : ZMod m) = (b : ZMod m) := by
      have hm_eq : N % m = b % m := hpair.2
      have hcast : ((N % m : ℕ) : ZMod m) = ((b % m : ℕ) : ZMod m) := by rw [hm_eq]
      simpa [ZMod.natCast_mod] using hcast
    have hlen_pos : ∀ k M : ℕ, Odd M →
        (syracuseVals k M).length = k ∧ (∀ v ∈ syracuseVals k M, 1 ≤ v) := by
      intro k
      induction k with
      | zero => intro M _; simp [syracuseVals]
      | succ k ih =>
        intro M hM
        have hstep_odd : Odd (syracuseStep M) := Nat.odd_iff.mpr (syracuseStep_mod_two M)
        rcases ih (syracuseStep M) hstep_odd with ⟨hl, hp⟩
        refine ⟨by simp [syracuseVals, hl], fun v hv => ?_⟩
        simp only [syracuseVals, List.mem_cons] at hv
        rcases hv with rfl | hv'
        · exact syracuseVal_pos (Nat.odd_iff.mp hM)
        · exact hp v hv'
    rcases hlen_pos t N hN_odd with ⟨hl, hp⟩
    exact ⟨hN_odd, hN_zmod, hl, hp⟩
  -- Split event `E(N) := (syracuseIter t N : ZMod m) = y` into `sum ≤ L` (good) and `sum > L` (tail).
  set F_y : Finset (List ℕ) := (validValLists t L).filter (fun vs => syrModOrbit m vs (b : ZMod m) = y)
  have hgood_le : probApIcc X (2 * m) b (fun N => syracuseVals t N ∈ F_y) ≤
      probApIcc X (2 * m) b (fun N => (syracuseIter t N : ZMod m) = y) := by
    apply probApIcc_mono
    intro N hN hmem
    rcases hmem_props N hN with ⟨_, hNz, _, _⟩
    rw [syracuseIter_mod_eq_syrModOrbit hm6 t N, hNz]
    exact (Finset.mem_filter.mp hmem).2
  have hupper_le : probApIcc X (2 * m) b (fun N => (syracuseIter t N : ZMod m) = y) ≤
      probApIcc X (2 * m) b (fun N => syracuseVals t N ∈ F_y) +
        (1 - probApIcc X (2 * m) b (fun N => syracuseVals t N ∈ validValLists t L)) := by
    have hcompl :
        probApIcc X (2 * m) b (fun N => syracuseVals t N ∉ validValLists t L) =
          1 - probApIcc X (2 * m) b (fun N => syracuseVals t N ∈ validValLists t L) := by
      rw [probApIcc_eq_card_div, probApIcc_eq_card_div]
      have hunion : (apIcc X (2 * m) b).filter (fun N => syracuseVals t N ∈ validValLists t L) ∪
          (apIcc X (2 * m) b).filter (fun N => syracuseVals t N ∉ validValLists t L) =
          apIcc X (2 * m) b := by
        ext N; simp only [Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => h.elim And.left And.left, fun h => by
          by_cases hm : syracuseVals t N ∈ validValLists t L
          · exact Or.inl ⟨h, hm⟩
          · exact Or.inr ⟨h, hm⟩⟩
      have hdisj : Disjoint
          ((apIcc X (2 * m) b).filter (fun N => syracuseVals t N ∈ validValLists t L))
          ((apIcc X (2 * m) b).filter (fun N => syracuseVals t N ∉ validValLists t L)) := by
        rw [Finset.disjoint_left]; intro N h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hadd : ((apIcc X (2 * m) b).filter (fun N => syracuseVals t N ∈ validValLists t L)).card +
          ((apIcc X (2 * m) b).filter (fun N => syracuseVals t N ∉ validValLists t L)).card =
          (apIcc X (2 * m) b).card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have haddR : (((apIcc X (2 * m) b).filter (fun N => syracuseVals t N ∈ validValLists t L)).card : ℝ) +
          (((apIcc X (2 * m) b).filter (fun N => syracuseVals t N ∉ validValLists t L)).card : ℝ) =
            ((apIcc X (2 * m) b).card : ℝ) := by
        exact_mod_cast hadd
      have hc1 : (((apIcc X (2 * m) b).filter (fun N => syracuseVals t N ∉ validValLists t L)).card : ℝ) =
          D - (((apIcc X (2 * m) b).filter (fun N => syracuseVals t N ∈ validValLists t L)).card : ℝ) := by
        linarith
      change (((apIcc X (2 * m) b).filter (fun N => syracuseVals t N ∉ validValLists t L)).card : ℝ) / D =
        1 - (((apIcc X (2 * m) b).filter (fun N => syracuseVals t N ∈ validValLists t L)).card : ℝ) / D
      rw [hc1, sub_div, div_self (ne_of_gt hD_pos)]
    rw [← hcompl, probApIcc_eq_card_div, probApIcc_eq_card_div, probApIcc_eq_card_div, ← add_div]
    apply div_le_div_of_nonneg_right _ (le_of_lt hD_pos)
    have hsub : (apIcc X (2 * m) b).filter (fun N => (syracuseIter t N : ZMod m) = y) ⊆
        (apIcc X (2 * m) b).filter (fun N => syracuseVals t N ∈ F_y) ∪
          (apIcc X (2 * m) b).filter (fun N => syracuseVals t N ∉ validValLists t L) := by
      intro N hN
      simp only [Finset.mem_filter, Finset.mem_union] at hN ⊢
      by_cases hval : syracuseVals t N ∈ validValLists t L
      · left
        refine ⟨hN.1, Finset.mem_filter.mpr ⟨hval, ?_⟩⟩
        rcases hmem_props N hN.1 with ⟨_, hNz, _, _⟩
        rw [← hNz, ← syracuseIter_mod_eq_syrModOrbit hm6 t N]
        exact hN.2
      · right; exact ⟨hN.1, hval⟩
    have hcard : ((apIcc X (2 * m) b).filter (fun N => (syracuseIter t N : ZMod m) = y)).card ≤
        ((apIcc X (2 * m) b).filter (fun N => syracuseVals t N ∈ F_y)).card +
          ((apIcc X (2 * m) b).filter (fun N => syracuseVals t N ∉ validValLists t L)).card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    exact_mod_cast hcard
  -- Bound the empirical sum-vs-weight error on ANY subset `F ⊆ validValLists t L`.
  have hF_err : ∀ F : Finset (List ℕ), F ⊆ validValLists t L →
      |probApIcc X (2 * m) b (fun N => syracuseVals t N ∈ F) - ∑ vs ∈ F, (2 : ℝ)⁻¹ ^ vs.sum| ≤
        (2 : ℝ) ^ L * (8 * (m : ℝ) / (X : ℝ)) := by
    intro F hF
    rw [hsum_prob F, ← Finset.sum_sub_distrib]
    calc |∑ vs ∈ F, (probApIcc X (2 * m) b (fun N => syracuseVals t N = vs) - (2 : ℝ)⁻¹ ^ vs.sum)|
        ≤ ∑ vs ∈ F, |probApIcc X (2 * m) b (fun N => syracuseVals t N = vs) - (2 : ℝ)⁻¹ ^ vs.sum| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _vs ∈ F, (8 * (m : ℝ) / (X : ℝ)) := Finset.sum_le_sum fun vs hvs => hcell vs (hF hvs)
      _ = (F.card : ℝ) * (8 * (m : ℝ) / (X : ℝ)) := by simp
      _ ≤ (2 : ℝ) ^ L * (8 * (m : ℝ) / (X : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hcard : F.card ≤ 2 ^ L :=
            le_trans (Finset.card_le_card hF) (validValLists_card_le_two_pow t L)
          exact_mod_cast hcard
  have herr_Fy := hF_err F_y (Finset.filter_subset _ _)
  have herr_all := hF_err (validValLists t L) (Finset.Subset.refl _)
  -- Tail bound on `1 - ∑_{vs ∈ validValLists t L} 2^{-vs.sum}`.
  have htail_ideal : 1 - ∑ vs ∈ validValLists t L, (2 : ℝ)⁻¹ ^ vs.sum ≤ (2 : ℝ) ^ t * (3 / 4 : ℝ) ^ L := by
    rw [validValLists_weight_sum_eq t L, ← syrSumLaw_tail_eq_one_sub t (L + 1)]
    by_cases ht : t = 0
    · subst ht; rw [syrSumLaw_zero]; simp; positivity
    · rw [syrSumLaw_congr t (fun S => by omega : ∀ S, L + 1 ≤ S ↔ L < S)]
      have h43 := syrSumLaw_tail_four_thirds (Nat.pos_of_ne_zero ht) L
      have hpow_le : (3 / 4 : ℝ) ^ (L + 1) ≤ (3 / 4 : ℝ) ^ L := by
        rw [pow_succ]
        have hnn34 : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ L := by positivity
        linarith
      exact le_trans h43 (mul_le_mul_of_nonneg_left hpow_le (by positivity))
  have htail_emp : 1 - probApIcc X (2 * m) b (fun N => syracuseVals t N ∈ validValLists t L) ≤
      (2 : ℝ) ^ t * (3 / 4 : ℝ) ^ L + (2 : ℝ) ^ L * (8 * (m : ℝ) / (X : ℝ)) := by
    have h1 := (abs_le.mp herr_all).1
    linarith
  have hmod_err := modSyrDist_sub_validValLists_le hm6 t L (b : ZMod m) y
  have hFy1 := (abs_le.mp herr_Fy).1
  have hFy2 := (abs_le.mp herr_Fy).2
  rw [abs_le]
  constructor <;> linarith

/-- **Exact Single-Class Asymptotic Syracuse Pushforward (`probApIcc_syrIter_mod_tendsto_modSyrDist`)**:
For EVERY `m ≥ 5` with `Nat.Coprime m 6`, EVERY odd `b : ℕ`, EVERY fixed step `t : ℕ`, and EVERY `y : ZMod m`,
`probApIcc X (2 * m) b (fun N => (syracuseIter t N : ZMod m) = y) → ((K_m^*)^t δ_b)(y)` as `X → ∞`! -/
theorem probApIcc_syrIter_mod_tendsto_modSyrDist {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6) [NeZero m]
    {b : ℕ} (hb : Odd b) (t : ℕ) (y : ZMod m) :
    Filter.Tendsto
      (fun X : ℕ => probApIcc X (2 * m) b (fun N => (syracuseIter t N : ZMod m) = y))
      Filter.atTop (nhds (modSyrDist m t (b : ZMod m) y)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail_lim : Filter.Tendsto (fun L : ℕ => (2 : ℝ) ^ t * (3 / 4 : ℝ) ^ L) Filter.atTop (nhds 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (3 / 4 : ℝ) < 1)).const_mul ((2 : ℝ) ^ t)
  rw [Metric.tendsto_atTop] at htail_lim
  obtain ⟨L, hL⟩ := htail_lim (ε / 4) (by linarith)
  have hL0 := hL L le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hL0
  obtain ⟨X₀, hX₀⟩ := exists_nat_gt ((2 : ℝ) ^ L * (8 * (m : ℝ)) / (ε / 4))
  refine ⟨max X₀ (4 * m + 1), fun X hX => ?_⟩
  have hX4m : 4 * m ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_gt : (2 : ℝ) ^ L * (8 * (m : ℝ)) / (ε / 4) < (X : ℝ) := by
    have : (X₀ : ℝ) ≤ (X : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hX
    linarith
  have hterm2 : (2 : ℝ) ^ L * (8 * (m : ℝ) / (X : ℝ)) < ε / 4 := by
    rw [← mul_div_assoc, div_lt_iff₀ hX_pos]
    have := (div_lt_iff₀ (show 0 < ε / 4 by linarith)).mp hX_gt
    linarith
  have hbd := probApIcc_syrIter_mod_sub_modSyrDist_le hm5 hm6 hb t L y hX4m
  rw [Real.dist_eq]
  linarith

/-- **Single-Class Quantitative Spectral Mixing (`probApIcc_syrIter_mod_spectral_mixing`)**:
Combining the single-class CRT bridge with the Part 2 universal spectral gap gives
`|probApIcc X (2 * m) b (Syr^t(N) ≡ y mod m) - 1 / m| ≤ √m * ρ_m^{⌊t/2⌋} + 2 * (2^t (3/4)^L + 2^L * 8 m / X)`! -/
theorem probApIcc_syrIter_mod_spectral_mixing {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6) [NeZero m]
    {b : ℕ} (hb : Odd b) (t L : ℕ) (y : ZMod m) {X : ℕ} (hX : 4 * m ≤ X) :
    |probApIcc X (2 * m) b (fun N => (syracuseIter t N : ZMod m) = y) - 1 / (m : ℝ)| ≤
      Real.sqrt (m : ℝ) * (syrTwoStepRate m) ^ (t / 2) +
        2 * ((2 : ℝ) ^ t * (3 / 4 : ℝ) ^ L + (2 : ℝ) ^ L * (8 * (m : ℝ) / (X : ℝ))) := by
  have h1 := probApIcc_syrIter_mod_sub_modSyrDist_le hm5 hm6 hb t L y hX
  have h2 : |modSyrDist m t (b : ZMod m) y - 1 / (m : ℝ)| ≤
      2 * modTV m (modSyrDist m t (b : ZMod m)) (modUnif m) :=
    abs_sub_le_two_mul_modTV (modSyrDist m t (b : ZMod m)) (modUnif m) y
  have h3 := modSyrDist_tv_spectral_decay hm5 hm6 t (b : ZMod m)
  have htri := abs_sub_le
    (probApIcc X (2 * m) b (fun N => (syracuseIter t N : ZMod m) = y))
    (modSyrDist m t (b : ZMod m) y)
    (1 / (m : ℝ))
  linarith

/-- **Full `4.82×`-Past-Terras Superpolynomial Syracuse Equidistribution Matching `(K_m^*)^t Unif = Unif`
(`probOddIcc_syrIter_mod_matches_markov_superpoly`)**:
For EVERY `A ≥ 1`, EVERY `m ≥ 5` with `Nat.Coprime m 6`, EVERY target `y : ZMod m`, and EVERY
window `0 < c₁ ≤ c₂ < 1 / log(4/3)` (`4.82×` past Terras!), `probOddIcc X (Syr^t(N) ≡ y mod m)`
matches `((K_m^*)^t Unif)(y) = 1 / m` with superpolynomial error `≤ K * (log X)^(-A)`! -/
theorem probOddIcc_syrIter_mod_matches_markov_superpoly (A : ℕ) (hA : 1 ≤ A)
    {m : ℕ} (hm6 : Nat.Coprime m 6) (y : ZMod m)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₂ : c₂ < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X t : ℕ}, 2 ≤ X →
        c₁ * Real.log (X : ℝ) ≤ (t : ℝ) → (t : ℝ) ≤ c₂ * Real.log (X : ℝ) →
        |probOddIcc X (fun N => (syracuseIter t N : ZMod m) = y) - syrAdjIter m t (modUnif m) y| ≤
          K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  obtain ⟨K, hK_pos, hbd⟩ := syrIter_mod_equidist_odd_Icc_superpoly A hA hm6 y hc₁ hc₁₂ hc₂
  refine ⟨K, hK_pos, fun {X t} hX2 ht1 ht2 => ?_⟩
  rw [syrAdjIter_unif hm6]
  exact hbd hX2 ht1 ht2

/-- **Full `4.82×`-Past-Terras Total-Variation Equidistribution on `ZMod m`
(`probOddIcc_syrIter_mod_tv_superpoly`)**:
For EVERY `A ≥ 1`, EVERY `m ≥ 5` with `Nat.Coprime m 6`, and EVERY `0 < c₁ ≤ c₂ < 1 / log(4/3)`,
the total-variation distance between the empirical `t`-step Syracuse law on `oddIcc X` and `Unif(ZMod m)`
is `≤ K * (log X)^(-A)` uniformly for `c₁ log X ≤ t ≤ c₂ log X`! -/
theorem probOddIcc_syrIter_mod_tv_superpoly (A : ℕ) (hA : 1 ≤ A)
    {m : ℕ} (hm6 : Nat.Coprime m 6) [NeZero m]
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₂ : c₂ < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X t : ℕ}, 2 ≤ X →
        c₁ * Real.log (X : ℝ) ≤ (t : ℝ) → (t : ℝ) ≤ c₂ * Real.log (X : ℝ) →
        modTV m (fun y => probOddIcc X (fun N => (syracuseIter t N : ZMod m) = y)) (modUnif m) ≤
          K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  have hpoint : ∀ y : ZMod m, ∃ K_y : ℝ, 0 < K_y ∧
      ∀ {X t : ℕ}, 2 ≤ X →
        c₁ * Real.log (X : ℝ) ≤ (t : ℝ) → (t : ℝ) ≤ c₂ * Real.log (X : ℝ) →
        |probOddIcc X (fun N => (syracuseIter t N : ZMod m) = y) - modUnif m y| ≤
          K_y * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := fun y =>
    syrIter_mod_equidist_odd_Icc_superpoly A hA hm6 y hc₁ hc₁₂ hc₂
  choose K_fn hK_pos hK_bd using hpoint
  set K : ℝ := (1 / 2 : ℝ) * ∑ y : ZMod m, K_fn y
  have hK_tot_pos : 0 < K := by
    dsimp only [K]
    have hsum_pos : 0 < ∑ y : ZMod m, K_fn y :=
      Finset.sum_pos (fun y _ => hK_pos y) Finset.univ_nonempty
    linarith
  refine ⟨K, hK_tot_pos, fun {X t} hX2 ht1 ht2 => ?_⟩
  unfold modTV
  calc (1 / 2 : ℝ) * ∑ y : ZMod m, |probOddIcc X (fun N => (syracuseIter t N : ZMod m) = y) - modUnif m y|
      ≤ (1 / 2 : ℝ) * ∑ y : ZMod m, K_fn y * (Real.log (X : ℝ)) ^ (-(A : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hK_bd y hX2 ht1 ht2) (by norm_num)
    _ = K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by rw [← Finset.sum_mul, mul_assoc]

private theorem tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => ∑ i ∈ s, f i n) Filter.atTop (nhds 0) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun n => ∑ i ∈ insert a s, f i n) = fun n => f a n + ∑ i ∈ s, f i n := by
      funext n; exact Finset.sum_insert ha
    rw [hfun, ← zero_add (0 : ℝ)]
    exact hfa.add hfs

/-- Asymptotic `4.82×`-past-Terras TV equidistribution: `modTV m (empirical_t) (Unif) → 0`
for `t = ⌊c * log X⌋₊` (`0 < c < 1 / log(4/3)`). -/
theorem probOddIcc_syrIter_mod_tv_tendsto_zero {m : ℕ} (hm6 : Nat.Coprime m 6) [NeZero m]
    {c : ℝ} (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    Filter.Tendsto
      (fun X : ℕ =>
        modTV m (fun y => probOddIcc X (fun N => (syracuseIter ⌊c * Real.log (X : ℝ)⌋₊ N : ZMod m) = y))
          (modUnif m))
      Filter.atTop (nhds 0) := by
  have hzero : (0 : ℝ) = (1 / 2 : ℝ) * (0 : ℝ) := by ring
  rw [hzero]
  unfold modTV
  refine Filter.Tendsto.const_mul (1 / 2 : ℝ) ?_
  refine tendsto_finset_sum_zero Finset.univ _ fun y _ => ?_
  have hy := syrIter_mod_equidist_odd_Icc hm6 y hc0 hclt
  have hsub := hy.sub_const (1 / (m : ℝ))
  rw [sub_self] at hsub
  simpa [modUnif] using hsub.abs

end ModularPushforwardAndMixingBridge

/-!
===============================================================================
PART 4: THE `a = 4` `p`-ADIC PHASE TRANSITION — 6-LINE UNCONDITIONAL
        MUTUAL-SINGULARITY THEOREM `ν_∞^{(a)} ⊥ Haar(ℤ_a)` FOR ALL ODD `a ≥ 5`
===============================================================================
-/

section PAdicPhaseTransitionAndSingularity

/-! ### 4.1 Exact Finite-Sum `a`-Adic Syracuse Density `h_m^{(a)}` on `ZMod (a ^ m)` -/

/-- Multiplicative order `d = ord_a(2)` governing the `a`-adic Syracuse density on `ZMod (a^m)`. -/
noncomputable def aOrder (a : ℕ) : ℕ :=
  orderOf (2 : ZMod a)

/-- The `r`-th active residue class `c_r = (2^{-(r+1)} mod a) ∈ {0, ..., a - 1}`. -/
noncomputable def aResClass (a : ℕ) (r : Fin (aOrder a)) : ℕ :=
  ((2 : ZMod a)⁻¹ ^ (r.val + 1)).val

/-- Exact `a`-adic preimage branch map on the `r`-th fiber `{y ∈ ZMod (a^{m+1}) | y % a = c_r}`
sending `y = q * a + c_r` to `(2^{r+1} * y - 1) / a = 2^{r+1} * q + (2^{r+1} * c_r - 1) / a mod a^m`. -/
noncomputable def aPreBranch (a m : ℕ) (r : Fin (aOrder a)) (y : ZMod (a ^ (m + 1))) : ZMod (a ^ m) :=
  (((2 ^ (r.val + 1) * (y.val / a) + (2 ^ (r.val + 1) * aResClass a r - 1) / a) : ℕ) : ZMod (a ^ m))

/-- Exact `a`-adic Syracuse branch forcing term `b_m^{(a)} : ZMod (a^{m+1}) → ℝ` from `h : ZMod (a^m) → ℝ`. -/
noncomputable def aBranch (a m : ℕ) (h : ZMod (a ^ m) → ℝ) (y : ZMod (a ^ (m + 1))) : ℝ :=
  ∑ r : Fin (aOrder a),
    if y.val % a = aResClass a r then
      (a : ℝ) * (2 : ℝ)⁻¹ ^ (r.val + 1) * h (aPreBranch a m r y)
    else 0

/-- Finite multiplicative order `L = ord_{a^{m+1}}(2^d)` of the renewal shift `y ↦ 2^d * y` on `ZMod (a^{m+1})`. -/
noncomputable def aShiftOrder (a m : ℕ) : ℕ :=
  orderOf ((2 : ZMod (a ^ (m + 1))) ^ aOrder a)

/-- Exact finite-sum solution `h_{m+1} = K_a h_m` of the renewal equation
`h_{m+1}(y) = 2^{-d} h_{m+1}(2^d y) + b_m^{(a)}(y)` on `ZMod (a^{m+1})`. -/
noncomputable def aSyrStep (a m : ℕ) (h : ZMod (a ^ m) → ℝ) (y : ZMod (a ^ (m + 1))) : ℝ :=
  (1 - (2 : ℝ)⁻¹ ^ (aOrder a * aShiftOrder a m))⁻¹ *
    ∑ j : Fin (aShiftOrder a m),
      (2 : ℝ)⁻¹ ^ (aOrder a * j.val) *
        aBranch a m h (((2 : ZMod (a ^ (m + 1))) ^ aOrder a) ^ j.val * y)

/-- Recursive `a`-adic Syracuse density `h_m^{(a)} : ZMod (a^m) → ℝ` (`h_0 ≡ 1`, `h_{m+1} = K_a h_m`). -/
noncomputable def aSyrDensity (a : ℕ) : (m : ℕ) → ZMod (a ^ m) → ℝ
  | 0, _ => 1
  | m + 1, y => aSyrStep a m (aSyrDensity a m) y

/-- Uniform Haar average `𝔼_{ZMod (a^m)}[f] = a^{-m} ∑_y f(y)` on `ZMod (a^m)`. -/
noncomputable def aHaarAvg (a m : ℕ) [NeZero (a ^ m)] (f : ZMod (a ^ m) → ℝ) : ℝ :=
  (((a ^ m : ℕ) : ℝ)⁻¹) * ∑ y : ZMod (a ^ m), f y

/-- Uniform Haar probability `ℙ_{ZMod (a^m)}(P) = #{y : P y} / a^m` on `ZMod (a^m)`. -/
noncomputable def aHaarProb (a m : ℕ) [NeZero (a ^ m)] (P : ZMod (a ^ m) → Prop) : ℝ :=
  (((Finset.univ.filter P).card : ℝ)) / ((a ^ m : ℕ) : ℝ)

/-- Exact `p`-th moment `M_m^{(a)}(p) := 𝔼[(h_m^{(a)})^p]` on `ZMod (a^m)`. -/
noncomputable def aMoment (a m : ℕ) [NeZero (a ^ m)] (p : ℝ) : ℝ :=
  aHaarAvg a m (fun y => (aSyrDensity a m y) ^ p)

/-- Universal `a`-adic `L^p` growth multiplier `r_p(a) := a^{p - 1} / (2^p - 1)` (independent of `d = ord_a(2)`!). -/
noncomputable def aGrowthRate (a : ℕ) (p : ℝ) : ℝ :=
  (a : ℝ) ^ (p - 1) / ((2 : ℝ) ^ p - 1)

/-- Exact Shannon entropy `H_m^{(a)} := 𝔼[h_m^{(a)} * log(h_m^{(a)})]` on `ZMod (a^m)`
(using Lean's convention `0 * Real.log 0 = 0`). -/
noncomputable def aEntropy (a m : ℕ) [NeZero (a ^ m)] : ℝ :=
  aHaarAvg a m (fun y => aSyrDensity a m y * Real.log (aSyrDensity a m y))

/-! ### 4.2 Core Structural Properties for EVERY Odd `a ≥ 3` (Prime OR Composite!) -/

private theorem neZero_of_ge_three {a : ℕ} (ha3 : 3 ≤ a) : NeZero a :=
  ⟨by omega⟩

theorem neZero_pow_of_ge_three {a : ℕ} (ha3 : 3 ≤ a) (m : ℕ) : NeZero (a ^ m) :=
  ⟨Nat.ne_of_gt (Nat.pow_pos (by omega))⟩

private theorem coprime_two_of_odd {a : ℕ} (haOdd : Odd a) : Nat.Coprime 2 a :=
  Nat.prime_two.coprime_iff_not_dvd.mpr (by
    rcases haOdd with ⟨k, rfl⟩
    omega)

private theorem isUnit_two_zmod_pow {a : ℕ} (ha3 : 3 ≤ a) (haOdd : Odd a) (m : ℕ) :
    IsUnit (2 : ZMod (a ^ m)) := by
  have : NeZero (a ^ m) := neZero_pow_of_ge_three ha3 m
  exact (ZMod.isUnit_iff_coprime 2 (a ^ m)).mpr ((coprime_two_of_odd haOdd).pow_right m)

private theorem two_mul_inv_zmod_a {a : ℕ} (ha3 : 3 ≤ a) (haOdd : Odd a) :
    (2 : ZMod a) * (2 : ZMod a)⁻¹ = 1 := by
  have : NeZero a := neZero_of_ge_three ha3
  exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime 2 a).mpr (coprime_two_of_odd haOdd))

theorem aOrder_pos {a : ℕ} (ha3 : 3 ≤ a) (haOdd : Odd a) : 0 < aOrder a := by
  have : NeZero a := neZero_of_ge_three ha3
  have hu : IsUnit (2 : ZMod a) := (ZMod.isUnit_iff_coprime 2 a).mpr (coprime_two_of_odd haOdd)
  rcases hu with ⟨u, hu_eq⟩
  unfold aOrder
  rw [← hu_eq, orderOf_units]
  exact orderOf_pos u

theorem aOrder_ge_two {a : ℕ} (ha3 : 3 ≤ a) (haOdd : Odd a) : 2 ≤ aOrder a := by
  have : NeZero a := neZero_of_ge_three ha3
  have hpos := aOrder_pos ha3 haOdd
  by_contra hlt
  have h1 : aOrder a = 1 := by omega
  have hpow : (2 : ZMod a) ^ aOrder a = 1 := pow_orderOf_eq_one (2 : ZMod a)
  rw [h1, pow_one] at hpow
  have hzero : ((1 : ℕ) : ZMod a) = 0 := by
    have : (2 : ZMod a) - 1 = 0 := sub_eq_zero.mpr hpow
    norm_num at this
    simpa using this
  have hdvd : a ∣ 1 := (ZMod.natCast_eq_zero_iff 1 a).mp hzero
  have := Nat.le_of_dvd (by decide) hdvd
  omega

theorem aShiftOrder_pos {a : ℕ} (ha3 : 3 ≤ a) (haOdd : Odd a) (m : ℕ) : 0 < aShiftOrder a m := by
  have : NeZero (a ^ (m + 1)) := neZero_pow_of_ge_three ha3 (m + 1)
  have hu : IsUnit ((2 : ZMod (a ^ (m + 1))) ^ aOrder a) :=
    (isUnit_two_zmod_pow ha3 haOdd (m + 1)).pow (aOrder a)
  rcases hu with ⟨u, hu_eq⟩
  unfold aShiftOrder
  rw [← hu_eq, orderOf_units]
  exact orderOf_pos u

theorem aResClass_lt {a : ℕ} (ha3 : 3 ≤ a) (r : Fin (aOrder a)) : aResClass a r < a := by
  have : NeZero a := neZero_of_ge_three ha3
  exact ZMod.val_lt _

/-- Pairwise distinctness of the `d = ord_a(2)` active residue classes `c_r = 2^{-(r+1)} mod a`. -/
theorem aResClass_injective {a : ℕ} (ha3 : 3 ≤ a) (haOdd : Odd a) :
    Function.Injective (aResClass a) := by
  have : NeZero a := neZero_of_ge_three ha3
  have h2 := two_mul_inv_zmod_a ha3 haOdd
  intro r₁ r₂ h
  have hzeq : (2 : ZMod a)⁻¹ ^ (r₁.val + 1) = (2 : ZMod a)⁻¹ ^ (r₂.val + 1) :=
    ZMod.val_injective a h
  suffices hle : ∀ u v : Fin (aOrder a), u.val ≤ v.val →
      (2 : ZMod a)⁻¹ ^ (u.val + 1) = (2 : ZMod a)⁻¹ ^ (v.val + 1) → u = v by
    rcases le_total r₁.val r₂.val with h12 | h21
    · exact hle r₁ r₂ h12 hzeq
    · exact (hle r₂ r₁ h21 hzeq.symm).symm
  intro u v huv heq
  have hmul := congrArg (fun z => (2 : ZMod a) ^ (v.val + 1) * z) heq
  have hright : (2 : ZMod a) ^ (v.val + 1) * (2 : ZMod a)⁻¹ ^ (v.val + 1) = 1 := by
    rw [← mul_pow, h2, one_pow]
  have hleft : (2 : ZMod a) ^ (v.val + 1) * (2 : ZMod a)⁻¹ ^ (u.val + 1) =
      (2 : ZMod a) ^ (v.val - u.val) := by
    have hsplit : v.val + 1 = (v.val - u.val) + (u.val + 1) := by omega
    rw [hsplit, pow_add, mul_assoc, ← mul_pow, h2, one_pow, mul_one]
  rw [hleft, hright] at hmul
  have hdvd : aOrder a ∣ (v.val - u.val) := orderOf_dvd_of_pow_eq_one hmul
  have hlt : v.val - u.val < aOrder a := by have := v.isLt; omega
  have h0 : v.val - u.val = 0 := by
    by_contra hne
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd
    omega
  exact Fin.ext (by omega)

/-- Exact fiber-bijection summation lemma: for EVERY `r : Fin (aOrder a)` and ANY `F : ZMod (a^m) → ℝ`,
`∑_{y ∈ ZMod (a^{m+1}), y % a = c_r} F (aPreBranch a m r y) = ∑_{x ∈ ZMod (a^m)} F x`. -/
private theorem sum_fiber_aPreBranch {a : ℕ} (ha3 : 3 ≤ a) (haOdd : Odd a) (m : ℕ)
    (r : Fin (aOrder a)) (F : ZMod (a ^ m) → ℝ) :
    letI : NeZero (a ^ (m + 1)) := neZero_pow_of_ge_three ha3 (m + 1)
    letI : NeZero (a ^ m) := neZero_pow_of_ge_three ha3 m
    ∑ y ∈ Finset.univ.filter (fun y : ZMod (a ^ (m + 1)) => y.val % a = aResClass a r),
        F (aPreBranch a m r y) =
      ∑ x : ZMod (a ^ m), F x := by
  have : NeZero (a ^ (m + 1)) := neZero_pow_of_ge_three ha3 (m + 1)
  have : NeZero (a ^ m) := neZero_pow_of_ge_three ha3 m
  set c : ℕ := aResClass a r
  have hc_lt : c < a := aResClass_lt ha3 r
  have ha_pos : 0 < a := by omega
  have hpow_eq : a ^ m * a = a ^ (m + 1) := by rw [pow_succ]
  -- Bijection `ZMod (a^m) ≃ fiber {y : ZMod (a^{m+1}) | y.val % a = c}` via `q ↦ q.val * a + c`.
  let embed : ZMod (a ^ m) → ZMod (a ^ (m + 1)) := fun q => ((q.val * a + c : ℕ) : ZMod (a ^ (m + 1)))
  have hembed_lt : ∀ q : ZMod (a ^ m), q.val * a + c < a ^ (m + 1) := by
    intro q
    have hq := ZMod.val_lt q
    have h1 : (q.val + 1) * a ≤ a ^ m * a := Nat.mul_le_mul_right a hq
    linarith
  have hembed_val : ∀ q : ZMod (a ^ m), (embed q).val = q.val * a + c := by
    intro q
    dsimp only [embed]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hembed_lt q)]
  have hembed_mod : ∀ q : ZMod (a ^ m), (embed q).val % a = c := by
    intro q
    rw [hembed_val q, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc_lt]
  have hembed_div : ∀ q : ZMod (a ^ m), (embed q).val / a = q.val := by
    intro q
    rw [hembed_val q, mul_comm q.val a, Nat.mul_add_div ha_pos, Nat.div_eq_of_lt hc_lt, add_zero]
  have hfib_eq : Finset.univ.filter (fun y : ZMod (a ^ (m + 1)) => y.val % a = c) =
      Finset.univ.image embed := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hymod
      have hdiv_lt : y.val / a < a ^ m := by
        have hy : y.val < a * a ^ m := by
          have h1 := ZMod.val_lt y
          linarith [hpow_eq, Nat.mul_comm a (a ^ m)]
        exact Nat.div_lt_of_lt_mul hy
      let q : ZMod (a ^ m) := ((y.val / a : ℕ) : ZMod (a ^ m))
      refine ⟨q, ?_⟩
      apply ZMod.val_injective (a ^ (m + 1))
      rw [hembed_val q]
      have hqval : q.val = y.val / a := by
        dsimp only [q]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
      rw [hqval, ← hymod]
      have := Nat.div_add_mod y.val a
      linarith [Nat.mul_comm (y.val / a) a]
    · rintro ⟨q, rfl⟩
      exact hembed_mod q
  have hembed_inj : Function.Injective embed := by
    intro q₁ q₂ heq
    have hv := congrArg ZMod.val heq
    rw [hembed_val q₁, hembed_val q₂] at hv
    have hqeq : q₁.val = q₂.val := by
      have : q₁.val * a = q₂.val * a := Nat.add_right_cancel hv
      exact Nat.eq_of_mul_eq_mul_right ha_pos this
    exact ZMod.val_injective (a ^ m) hqeq
  rw [hfib_eq, Finset.sum_image (fun _ _ _ _ h => hembed_inj h)]
  -- On `embed q`, `aPreBranch a m r (embed q) = 2^{r+1} * q + shift`, which is a bijection on `ZMod (a^m)`.
  set shift : ZMod (a ^ m) := (((2 ^ (r.val + 1) * c - 1) / a : ℕ) : ZMod (a ^ m))
  have hpre_eq : ∀ q : ZMod (a ^ m),
      aPreBranch a m r (embed q) = (2 : ZMod (a ^ m)) ^ (r.val + 1) * q + shift := by
    intro q
    unfold aPreBranch
    rw [hembed_div q]
    dsimp only [shift, c]
    push_cast
    rw [ZMod.natCast_zmod_val]
  simp_rw [hpre_eq]
  have h2u : IsUnit (2 : ZMod (a ^ m)) := isUnit_two_zmod_pow ha3 haOdd m
  have h2inv : (2 : ZMod (a ^ m)) * (2 : ZMod (a ^ m))⁻¹ = 1 := ZMod.mul_inv_of_unit _ h2u
  have h2inv' : (2 : ZMod (a ^ m))⁻¹ * (2 : ZMod (a ^ m)) = 1 := by rw [mul_comm]; exact h2inv
  let aff : ZMod (a ^ m) ≃ ZMod (a ^ m) :=
    { toFun := fun q => (2 : ZMod (a ^ m)) ^ (r.val + 1) * q + shift
      invFun := fun x => (2 : ZMod (a ^ m))⁻¹ ^ (r.val + 1) * (x - shift)
      left_inv := fun q => by
        dsimp only; rw [add_sub_cancel_right, ← mul_assoc, ← mul_pow, h2inv', one_pow, one_mul]
      right_inv := fun x => by
        dsimp only; rw [← mul_assoc, ← mul_pow, h2inv, one_pow, one_mul, sub_add_cancel] }
  exact Equiv.sum_comp aff F

/-- **Master Disjoint-Branch Composition Lemma (`sum_comp_aBranch`)**:
For EVERY odd `a ≥ 3`, EVERY `m : ℕ`, EVERY `h : ZMod (a^m) → ℝ`, and ANY `F : ℝ → ℝ` with `F 0 = 0`:
`∑_{y ∈ ZMod (a^{m+1})} F (aBranch a m h y) = ∑_{r : Fin d} ∑_{x ∈ ZMod (a^m)} F (a * 2^{-(r+1)} * h x)`. -/
private theorem sum_comp_aBranch {a : ℕ} (ha3 : 3 ≤ a) (haOdd : Odd a) (m : ℕ)
    (h : ZMod (a ^ m) → ℝ) {F : ℝ → ℝ} (hF0 : F 0 = 0) :
    letI : NeZero (a ^ (m + 1)) := neZero_pow_of_ge_three ha3 (m + 1)
    letI : NeZero (a ^ m) := neZero_pow_of_ge_three ha3 m
    ∑ y : ZMod (a ^ (m + 1)), F (aBranch a m h y) =
      ∑ r : Fin (aOrder a), ∑ x : ZMod (a ^ m),
        F ((a : ℝ) * (2 : ℝ)⁻¹ ^ (r.val + 1) * h x) := by
  have : NeZero (a ^ (m + 1)) := neZero_pow_of_ge_three ha3 (m + 1)
  have : NeZero (a ^ m) := neZero_pow_of_ge_three ha3 m
  have hinj := aResClass_injective ha3 haOdd
  have hpt : ∀ y : ZMod (a ^ (m + 1)),
      F (aBranch a m h y) =
        ∑ r : Fin (aOrder a),
          if y.val % a = aResClass a r then
            F ((a : ℝ) * (2 : ℝ)⁻¹ ^ (r.val + 1) * h (aPreBranch a m r y))
          else 0 := by
    intro y
    by_cases hex : ∃ r₀ : Fin (aOrder a), y.val % a = aResClass a r₀
    · rcases hex with ⟨r₀, hr₀⟩
      have hb_eq : aBranch a m h y = (a : ℝ) * (2 : ℝ)⁻¹ ^ (r₀.val + 1) * h (aPreBranch a m r₀ y) := by
        unfold aBranch
        rw [Finset.sum_eq_single r₀]
        · simp [hr₀]
        · intro r _ hne
          have hne_c : y.val % a ≠ aResClass a r := fun heq => hne (hinj (hr₀.symm.trans heq)).symm
          simp [hne_c]
        · intro hnot; exact absurd (Finset.mem_univ r₀) hnot
      rw [hb_eq, Finset.sum_eq_single r₀]
      · simp [hr₀]
      · intro r _ hne
        have hne_c : y.val % a ≠ aResClass a r := fun heq => hne (hinj (hr₀.symm.trans heq)).symm
        simp [hne_c]
      · intro hnot; exact absurd (Finset.mem_univ r₀) hnot
    · push Not at hex
      have hb0 : aBranch a m h y = 0 := by
        unfold aBranch
        exact Finset.sum_eq_zero fun r _ => by simp [hex r]
      rw [hb0, hF0]
      exact (Finset.sum_eq_zero fun r _ => by simp [hex r]).symm
  simp_rw [hpt]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_filter]
  exact sum_fiber_aPreBranch ha3 haOdd m r (fun x => F ((a : ℝ) * (2 : ℝ)⁻¹ ^ (r.val + 1) * h x))

/-- **Exact Renewal Functional Equation (`aSyrStep_functional_eq`)**:
For EVERY odd `a ≥ 3`, `h_{m+1}(y) = 2^{-d} h_{m+1}(2^d y) + b_m^{(a)}(y)` identically on `ZMod (a^{m+1})`! -/
theorem aSyrStep_functional_eq {a : ℕ} (ha3 : 3 ≤ a) (haOdd : Odd a) (m : ℕ)
    (h : ZMod (a ^ m) → ℝ) (y : ZMod (a ^ (m + 1))) :
    aSyrStep a m h y =
      (2 : ℝ)⁻¹ ^ aOrder a * aSyrStep a m h ((2 : ZMod (a ^ (m + 1))) ^ aOrder a * y) +
        aBranch a m h y := by
  set d := aOrder a
  set L := aShiftOrder a m
  have hd : 0 < d := aOrder_pos ha3 haOdd
  have hL : 0 < L := aShiftOrder_pos ha3 haOdd m
  have hdL : 0 < d * L := Nat.mul_pos hd hL
  have h1m_pos : (0 : ℝ) < 1 - (2 : ℝ)⁻¹ ^ (d * L) := by
    have : (2 : ℝ)⁻¹ ^ (d * L) < 1 := pow_lt_one₀ (by positivity) (by norm_num) (Nat.ne_of_gt hdL)
    linarith
  set u : ZMod (a ^ (m + 1)) := (2 : ZMod (a ^ (m + 1))) ^ d
  have huL : u ^ L = 1 := pow_orderOf_eq_one u
  let g : ℕ → ℝ := fun j => (2 : ℝ)⁻¹ ^ (d * j) * aBranch a m h (u ^ j * y)
  have hshift :
      (2 : ℝ)⁻¹ ^ d * aSyrStep a m h (u * y) =
        (1 - (2 : ℝ)⁻¹ ^ (d * L))⁻¹ * ∑ j : Fin L, g (j.val + 1) := by
    unfold aSyrStep
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [g, u]
    rw [← mul_assoc, ← pow_add, show d + d * j.val = d * (j.val + 1) by ring,
      ← mul_assoc, ← pow_succ]
  have hmain : aSyrStep a m h y = (1 - (2 : ℝ)⁻¹ ^ (d * L))⁻¹ * ∑ j : Fin L, g j.val := rfl
  have hdiff : aSyrStep a m h y - (2 : ℝ)⁻¹ ^ d * aSyrStep a m h (u * y) = aBranch a m h y := by
    rw [hmain, hshift, ← mul_sub]
    have htel : (∑ j : Fin L, g j.val) - (∑ j : Fin L, g (j.val + 1)) = g 0 - g L := by
      rw [Fin.sum_univ_eq_sum_range g L, Fin.sum_univ_eq_sum_range (fun k => g (k + 1)) L]
      have ht := Finset.sum_range_sub' g L
      rw [Finset.sum_sub_distrib] at ht
      exact ht
    rw [htel]
    have hg0 : g 0 = aBranch a m h y := by simp [g]
    have hgL : g L = (2 : ℝ)⁻¹ ^ (d * L) * aBranch a m h y := by
      dsimp only [g]; rw [huL, one_mul]
    rw [hg0, hgL]
    have hfac : aBranch a m h y - (2 : ℝ)⁻¹ ^ (d * L) * aBranch a m h y =
        (1 - (2 : ℝ)⁻¹ ^ (d * L)) * aBranch a m h y := by ring
    rw [hfac, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt h1m_pos), one_mul]
  linarith

/-- Nonnegativity of `aBranch` and `aSyrDensity`. -/
theorem aBranch_nonneg {a : ℕ} (m : ℕ) {h : ZMod (a ^ m) → ℝ} (hh : ∀ x, 0 ≤ h x)
    (y : ZMod (a ^ (m + 1))) :
    0 ≤ aBranch a m h y := by
  unfold aBranch
  refine Finset.sum_nonneg fun r _ => ?_
  split_ifs
  · exact mul_nonneg (by positivity) (hh _)
  · exact le_rfl

theorem aSyrDensity_nonneg {a : ℕ} (ha3 : 3 ≤ a) (haOdd : Odd a) (m : ℕ) (y : ZMod (a ^ m)) :
    0 ≤ aSyrDensity a m y := by
  induction m with
  | zero => simp [aSyrDensity]
  | succ m ih =>
    rw [aSyrDensity]
    unfold aSyrStep
    have hdL : 0 < aOrder a * aShiftOrder a m :=
      Nat.mul_pos (aOrder_pos ha3 haOdd) (aShiftOrder_pos ha3 haOdd m)
    have h1m_pos : (0 : ℝ) < 1 - (2 : ℝ)⁻¹ ^ (aOrder a * aShiftOrder a m) := by
      have : (2 : ℝ)⁻¹ ^ (aOrder a * aShiftOrder a m) < 1 :=
        pow_lt_one₀ (by positivity) (by norm_num) (Nat.ne_of_gt hdL)
      linarith
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt h1m_pos))
      (Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (aBranch_nonneg m ih _))

/-- Bijection `y ↦ (2 : ZMod (a^{m+1}))^d * y` on `ZMod (a^{m+1})`. -/
private noncomputable def aShiftEquiv {a : ℕ} (ha3 : 3 ≤ a) (haOdd : Odd a) (m : ℕ) :
    ZMod (a ^ (m + 1)) ≃ ZMod (a ^ (m + 1)) := by
  haveI : NeZero (a ^ (m + 1)) := neZero_pow_of_ge_three ha3 (m + 1)
  have hu : IsUnit ((2 : ZMod (a ^ (m + 1))) ^ aOrder a) :=
    (isUnit_two_zmod_pow ha3 haOdd (m + 1)).pow (aOrder a)
  have h1 : ((2 : ZMod (a ^ (m + 1))) ^ aOrder a) * ((2 : ZMod (a ^ (m + 1))) ^ aOrder a)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ hu
  have h2 : ((2 : ZMod (a ^ (m + 1))) ^ aOrder a)⁻¹ * ((2 : ZMod (a ^ (m + 1))) ^ aOrder a) = 1 := by
    rw [mul_comm]; exact h1
  exact
    { toFun := fun y => (2 : ZMod (a ^ (m + 1))) ^ aOrder a * y
      invFun := fun y => ((2 : ZMod (a ^ (m + 1))) ^ aOrder a)⁻¹ * y
      left_inv := fun y => by dsimp only; rw [← mul_assoc, h2, one_mul]
      right_inv := fun y => by dsimp only; rw [← mul_assoc, h1, one_mul] }

/-- **Exact Mass Conservation (`aHaarAvg_aSyrDensity_eq_one`)**:
For EVERY odd `a ≥ 3` (prime OR composite!) and EVERY `m : ℕ`, `𝔼_{ZMod (a^m)}[h_m^{(a)}] = 1`! -/
theorem aHaarAvg_aSyrDensity_eq_one {a : ℕ} (ha3 : 3 ≤ a) (haOdd : Odd a) (m : ℕ) :
    letI : NeZero (a ^ m) := neZero_pow_of_ge_three ha3 m
    aHaarAvg a m (aSyrDensity a m) = 1 := by
  induction m with
  | zero =>
    have : NeZero (a ^ 0) := neZero_pow_of_ge_three ha3 0
    unfold aHaarAvg aSyrDensity
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    simp
  | succ m ih =>
    have : NeZero (a ^ (m + 1)) := neZero_pow_of_ge_three ha3 (m + 1)
    have : NeZero (a ^ m) := neZero_pow_of_ge_three ha3 m
    set d := aOrder a
    have hd : 0 < d := aOrder_pos ha3 haOdd
    have h1m_pos : (0 : ℝ) < 1 - (2 : ℝ)⁻¹ ^ d := by
      have : (2 : ℝ)⁻¹ ^ d < 1 := pow_lt_one₀ (by positivity) (by norm_num) (Nat.ne_of_gt hd)
      linarith
    have hfun : ∀ y : ZMod (a ^ (m + 1)),
        aSyrDensity a (m + 1) y =
          (2 : ℝ)⁻¹ ^ d * aSyrDensity a (m + 1) ((2 : ZMod (a ^ (m + 1))) ^ d * y) +
            aBranch a m (aSyrDensity a m) y :=
      fun y => aSyrStep_functional_eq ha3 haOdd m (aSyrDensity a m) y
    have havg_split :
        aHaarAvg a (m + 1) (aSyrDensity a (m + 1)) =
          (2 : ℝ)⁻¹ ^ d * aHaarAvg a (m + 1) (aSyrDensity a (m + 1)) +
            aHaarAvg a (m + 1) (aBranch a m (aSyrDensity a m)) := by
      unfold aHaarAvg
      conv_lhs =>
        arg 2; arg 2; ext y
        rw [hfun y]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
      have hshift :
          ∑ y : ZMod (a ^ (m + 1)), aSyrDensity a (m + 1) ((2 : ZMod (a ^ (m + 1))) ^ d * y) =
            ∑ y : ZMod (a ^ (m + 1)), aSyrDensity a (m + 1) y :=
        Equiv.sum_comp (aShiftEquiv ha3 haOdd m) (aSyrDensity a (m + 1))
      rw [hshift]
      ring
    have hb_avg :
        aHaarAvg a (m + 1) (aBranch a m (aSyrDensity a m)) =
          (1 - (2 : ℝ)⁻¹ ^ d) * aHaarAvg a m (aSyrDensity a m) := by
      unfold aHaarAvg
      have hsum_b : ∑ y : ZMod (a ^ (m + 1)), aBranch a m (aSyrDensity a m) y =
          ∑ r : Fin d, ∑ x : ZMod (a ^ m), (a : ℝ) * (2 : ℝ)⁻¹ ^ (r.val + 1) * aSyrDensity a m x :=
        sum_comp_aBranch ha3 haOdd m (aSyrDensity a m) (F := id) rfl
      rw [hsum_b]
      have hpull :
          ∑ r : Fin d, ∑ x : ZMod (a ^ m), (a : ℝ) * (2 : ℝ)⁻¹ ^ (r.val + 1) * aSyrDensity a m x =
            (a : ℝ) * (∑ r : Fin d, (2 : ℝ)⁻¹ ^ (r.val + 1)) * ∑ x : ZMod (a ^ m), aSyrDensity a m x := by
        have h1 : ∀ r : Fin d,
            ∑ x : ZMod (a ^ m), (a : ℝ) * (2 : ℝ)⁻¹ ^ (r.val + 1) * aSyrDensity a m x =
              ((a : ℝ) * (2 : ℝ)⁻¹ ^ (r.val + 1)) * ∑ x : ZMod (a ^ m), aSyrDensity a m x := by
          intro r; rw [Finset.mul_sum]
        simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hpull]
      have hgeom : ∑ r : Fin d, (2 : ℝ)⁻¹ ^ (r.val + 1) = 1 - (2 : ℝ)⁻¹ ^ d := by
        have h1 := geom_weights_sum_one hd
        have h2 := congrArg (fun t => (1 - (2 : ℝ)⁻¹ ^ d) * t) h1
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt h1m_pos), one_mul, mul_one] at h2
        exact h2
      rw [hgeom]
      have ha_ne : (a : ℝ) ≠ 0 := by positivity
      have hpow_cast : (((a ^ (m + 1) : ℕ) : ℝ)) = ((a ^ m : ℕ) : ℝ) * (a : ℝ) := by
        push_cast; rw [pow_succ]
      rw [hpow_cast, mul_inv]
      field_simp [ha_ne]
    rw [hb_avg, ih, mul_one] at havg_split
    have hmul : (1 - (2 : ℝ)⁻¹ ^ d) * aHaarAvg a (m + 1) (aSyrDensity a (m + 1)) =
        (1 - (2 : ℝ)⁻¹ ^ d) * 1 := by linarith
    exact mul_left_cancel₀ (ne_of_gt h1m_pos) hmul

/-! ### 4.3 Exact Universal `L^p` Moment Recurrence (Exact `(1 - 2^{-p d})` Cancellation!) -/

/-- Geometric sum identity `∑_{r=0}^{d-1} (2^{-p})^{r+1} = (1 - 2^{-p d}) / (2^p - 1)` for `p > 0`. -/
private theorem sum_rpow_two_neg_eq {d : ℕ} (_hd : 0 < d) {p : ℝ} (hp : 0 < p) :
    ∑ r : Fin d, ((2 : ℝ)⁻¹ ^ (r.val + 1)) ^ p =
      (1 - (2 : ℝ) ^ (-(p * (d : ℝ)))) / ((2 : ℝ) ^ p - 1) := by
  set q : ℝ := (2 : ℝ) ^ (-p)
  have h2p_gt1 : (1 : ℝ) < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) hp
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq_lt1 : q < 1 := by
    dsimp only [q]
    rw [Real.rpow_neg (by norm_num)]
    exact inv_lt_one_of_one_lt₀ h2p_gt1
  have hterm : ∀ r : Fin d, ((2 : ℝ)⁻¹ ^ (r.val + 1)) ^ p = q * q ^ r.val := by
    intro r
    dsimp only [q]
    rw [inv_pow, ← Real.rpow_natCast, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (-p)), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_add (by norm_num)]
    congr 1
    push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun k => q ^ k) d]
  have hg := geom_sum_mul q d
  have h1q : 1 - q ≠ 0 := ne_of_gt (by linarith)
  have hsum : ∑ k ∈ Finset.range d, q ^ k = (1 - q ^ d) / (1 - q) := by
    rw [eq_div_iff h1q]; linarith
  have hqd : q ^ d = (2 : ℝ) ^ (-(p * (d : ℝ))) := by
    dsimp only [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have hq_div : q / (1 - q) = 1 / ((2 : ℝ) ^ p - 1) := by
    dsimp only [q]
    rw [Real.rpow_neg (by norm_num)]
    have h2p_ne : (2 : ℝ) ^ p ≠ 0 := ne_of_gt (lt_trans zero_lt_one h2p_gt1)
    have h2p1_ne : (2 : ℝ) ^ p - 1 ≠ 0 := ne_of_gt (by linarith)
    field_simp [h2p_ne, h2p1_ne]
  rw [hsum, hqd]
  calc q * ((1 - (2 : ℝ) ^ (-(p * (d : ℝ)))) / (1 - q))
      = (q / (1 - q)) * (1 - (2 : ℝ) ^ (-(p * (d : ℝ)))) := by ring
    _ = (1 / ((2 : ℝ) ^ p - 1)) * (1 - (2 : ℝ) ^ (-(p * (d : ℝ)))) := by rw [hq_div]
    _ = (1 - (2 : ℝ) ^ (-(p * (d : ℝ)))) / ((2 : ℝ) ^ p - 1) := by ring

/-- **Exact Universal `a`-Adic `L^p` Moment Recurrence (`aMoment_recurrence_exact`)**:
For EVERY odd `a ≥ 3` (prime OR composite!), EVERY `m : ℕ`, and EVERY `p > 0`:
`M_{m+1}^{(a)}(p) = r_p(a) * M_m^{(a)}(p) + (1 - 2^{-p d})^{-1} * 𝔼[(u + b)^p - u^p - b^p]`,
where `r_p(a) := a^{p - 1} / (2^p - 1)` is IDENTICALLY INDEPENDENT of `d = ord_a(2)`! -/
theorem aMoment_recurrence_exact {a : ℕ} (ha3 : 3 ≤ a) (haOdd : Odd a) (m : ℕ) {p : ℝ} (hp : 0 < p) :
    letI : NeZero (a ^ (m + 1)) := neZero_pow_of_ge_three ha3 (m + 1)
    letI : NeZero (a ^ m) := neZero_pow_of_ge_three ha3 m
    let u : ZMod (a ^ (m + 1)) → ℝ :=
      fun y => (2 : ℝ)⁻¹ ^ aOrder a * aSyrDensity a (m + 1) ((2 : ZMod (a ^ (m + 1))) ^ aOrder a * y)
    let b : ZMod (a ^ (m + 1)) → ℝ := aBranch a m (aSyrDensity a m)
    aMoment a (m + 1) p =
      aGrowthRate a p * aMoment a m p +
        (1 - (2 : ℝ) ^ (-(p * (aOrder a : ℝ))))⁻¹ *
          aHaarAvg a (m + 1) (fun y => (u y + b y) ^ p - (u y) ^ p - (b y) ^ p) := by
  have : NeZero (a ^ (m + 1)) := neZero_pow_of_ge_three ha3 (m + 1)
  have : NeZero (a ^ m) := neZero_pow_of_ge_three ha3 m
  set d := aOrder a
  have hd : 0 < d := aOrder_pos ha3 haOdd
  set u : ZMod (a ^ (m + 1)) → ℝ :=
    fun y => (2 : ℝ)⁻¹ ^ d * aSyrDensity a (m + 1) ((2 : ZMod (a ^ (m + 1))) ^ d * y)
  set b : ZMod (a ^ (m + 1)) → ℝ := aBranch a m (aSyrDensity a m)
  have hpd_pos : 0 < p * (d : ℝ) := mul_pos hp (Nat.cast_pos.mpr hd)
  have h2pd_lt1 : (2 : ℝ) ^ (-(p * (d : ℝ))) < 1 := by
    rw [Real.rpow_neg (by norm_num)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hpd_pos)
  have h1m_pos : (0 : ℝ) < 1 - (2 : ℝ) ^ (-(p * (d : ℝ))) := by linarith
  -- 1. Pointwise identity `h' = u + b`.
  have hpt : ∀ y : ZMod (a ^ (m + 1)), aSyrDensity a (m + 1) y = u y + b y :=
    fun y => aSyrStep_functional_eq ha3 haOdd m (aSyrDensity a m) y
  -- 2. `𝔼[u^p] = 2^{-p d} * M_{m+1}(p)`.
  have hu_avg : aHaarAvg a (m + 1) (fun y => (u y) ^ p) =
      (2 : ℝ) ^ (-(p * (d : ℝ))) * aMoment a (m + 1) p := by
    have hcoeff : ((2 : ℝ)⁻¹ ^ d) ^ p = (2 : ℝ) ^ (-(p * (d : ℝ))) := by
      rw [inv_pow, ← Real.rpow_natCast, Real.inv_rpow (by positivity),
        ← Real.rpow_neg (by positivity), ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have hterm : ∀ y : ZMod (a ^ (m + 1)),
        (u y) ^ p = (2 : ℝ) ^ (-(p * (d : ℝ))) *
          (aSyrDensity a (m + 1) ((2 : ZMod (a ^ (m + 1))) ^ d * y)) ^ p := by
      intro y
      dsimp only [u]
      rw [Real.mul_rpow (by positivity) (aSyrDensity_nonneg ha3 haOdd (m + 1) _), hcoeff]
    unfold aMoment aHaarAvg
    simp_rw [hterm, ← Finset.mul_sum]
    have hshift :
        ∑ y : ZMod (a ^ (m + 1)), (aSyrDensity a (m + 1) ((2 : ZMod (a ^ (m + 1))) ^ d * y)) ^ p =
          ∑ y : ZMod (a ^ (m + 1)), (aSyrDensity a (m + 1) y) ^ p :=
      Equiv.sum_comp (aShiftEquiv ha3 haOdd m) (fun z => (aSyrDensity a (m + 1) z) ^ p)
    rw [hshift]; ring
  -- 3. `𝔼[b^p] = (1 - 2^{-p d}) * r_p(a) * M_m(p)`.
  have hb_avg : aHaarAvg a (m + 1) (fun y => (b y) ^ p) =
      (1 - (2 : ℝ) ^ (-(p * (d : ℝ)))) * aGrowthRate a p * aMoment a m p := by
    unfold aMoment aHaarAvg
    rw [sum_comp_aBranch ha3 haOdd m (aSyrDensity a m) (F := fun t => t ^ p) (Real.zero_rpow (ne_of_gt hp))]
    have hfactor : ∀ (r : Fin d) (x : ZMod (a ^ m)),
        ((a : ℝ) * (2 : ℝ)⁻¹ ^ (r.val + 1) * aSyrDensity a m x) ^ p =
          (a : ℝ) ^ p * ((2 : ℝ)⁻¹ ^ (r.val + 1)) ^ p * (aSyrDensity a m x) ^ p := by
      intro r x
      rw [Real.mul_rpow (by positivity) (aSyrDensity_nonneg ha3 haOdd m x),
        Real.mul_rpow (by positivity) (by positivity)]
    simp_rw [hfactor]
    have hpull :
        ∑ r : Fin d, ∑ x : ZMod (a ^ m),
            (a : ℝ) ^ p * ((2 : ℝ)⁻¹ ^ (r.val + 1)) ^ p * (aSyrDensity a m x) ^ p =
          (a : ℝ) ^ p * (∑ r : Fin d, ((2 : ℝ)⁻¹ ^ (r.val + 1)) ^ p) *
            ∑ x : ZMod (a ^ m), (aSyrDensity a m x) ^ p := by
      have h1 : ∀ r : Fin d,
          ∑ x : ZMod (a ^ m), (a : ℝ) ^ p * ((2 : ℝ)⁻¹ ^ (r.val + 1)) ^ p * (aSyrDensity a m x) ^ p =
            ((a : ℝ) ^ p * ((2 : ℝ)⁻¹ ^ (r.val + 1)) ^ p) * ∑ x : ZMod (a ^ m), (aSyrDensity a m x) ^ p := by
        intro r; rw [Finset.mul_sum]
      simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hpull, sum_rpow_two_neg_eq hd hp]
    have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
    have hap1 : (a : ℝ) ^ (p - 1) = (a : ℝ) ^ p * (a : ℝ)⁻¹ := by
      rw [Real.rpow_sub ha_pos, Real.rpow_one, div_eq_mul_inv]
    have hpow_cast : (((a ^ (m + 1) : ℕ) : ℝ)) = ((a ^ m : ℕ) : ℝ) * (a : ℝ) := by
      push_cast; rw [pow_succ]
    unfold aGrowthRate
    rw [hpow_cast, mul_inv, hap1]
    ring
  -- 4. Combine `M_{m+1}(p) = 𝔼[u^p] + 𝔼[b^p] + 𝔼[(u + b)^p - u^p - b^p]`.
  have hsum_id :
      aMoment a (m + 1) p =
        aHaarAvg a (m + 1) (fun y => (u y) ^ p) +
        aHaarAvg a (m + 1) (fun y => (b y) ^ p) +
        aHaarAvg a (m + 1) (fun y => (u y + b y) ^ p - (u y) ^ p - (b y) ^ p) := by
    unfold aMoment aHaarAvg
    simp_rw [hpt]
    rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hu_avg, hb_avg] at hsum_id
  have hmul :
      (1 - (2 : ℝ) ^ (-(p * (d : ℝ)))) * aMoment a (m + 1) p =
        (1 - (2 : ℝ) ^ (-(p * (d : ℝ)))) *
          (aGrowthRate a p * aMoment a m p +
            (1 - (2 : ℝ) ^ (-(p * (d : ℝ))))⁻¹ *
              aHaarAvg a (m + 1) (fun y => (u y + b y) ^ p - (u y) ^ p - (b y) ^ p)) := by
    rw [mul_add, ← mul_assoc _ ((1 - (2 : ℝ) ^ (-(p * (d : ℝ))))⁻¹),
      mul_inv_cancel₀ (ne_of_gt h1m_pos), one_mul]
    linarith
  exact mul_left_cancel₀ (ne_of_gt h1m_pos) hmul

/-! ### 4.4 The `a = 4` Phase Transition: `a = 3` (`r_p(3) < 1` on `(1, 2)`) vs EVERY Odd `a ≥ 5` -/

/-- Exact critical value at `a = 3, p = 2`: `r_2(3) = 1`. -/
theorem aGrowthRate_three_at_two : aGrowthRate 3 2 = 1 := by
  unfold aGrowthRate
  norm_num

/-- **Subcritical `a = 3` Contrast (`aGrowthRate_three_lt_one`)**:
For EVERY `p ∈ (1, 2)`, `r_p(3) = 3^{p - 1} / (2^p - 1) < 1` strictly! -/
theorem aGrowthRate_three_lt_one {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    aGrowthRate 3 p < 1 := by
  have h2p_gt1 : (1 : ℝ) < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) (by linarith)
  unfold aGrowthRate
  rw [div_lt_one (by linarith)]
  let f : ℝ → ℝ := fun s => Real.exp (s * Real.log 3) - 2 * Real.exp (s * Real.log 2) + 1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog_ineq : 2 * (Real.log 2) ^ 2 < (Real.log 3) ^ 2 := by
    have h89 : (2 : ℝ) ^ (3 : ℕ) < (3 : ℝ) ^ (2 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) h89
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    nlinarith
  have hd1 : ∀ s : ℝ, HasDerivAt f
      (Real.log 3 * Real.exp (s * Real.log 3) - 2 * Real.log 2 * Real.exp (s * Real.log 2)) s := by
    intro s
    have h1 : HasDerivAt (fun t => Real.exp (t * Real.log 3)) (Real.exp (s * Real.log 3) * Real.log 3) s := by
      have hlin : HasDerivAt (fun t => t * Real.log 3) (1 * Real.log 3) s :=
        (hasDerivAt_id s).mul_const (Real.log 3)
      simpa using hlin.exp
    have h2 : HasDerivAt (fun t => Real.exp (t * Real.log 2)) (Real.exp (s * Real.log 2) * Real.log 2) s := by
      have hlin : HasDerivAt (fun t => t * Real.log 2) (1 * Real.log 2) s :=
        (hasDerivAt_id s).mul_const (Real.log 2)
      simpa using hlin.exp
    have hsub := (h1.sub (h2.const_mul 2)).add_const 1
    convert hsub using 1
    ring
  have hderiv1 : deriv f = fun s =>
      Real.log 3 * Real.exp (s * Real.log 3) - 2 * Real.log 2 * Real.exp (s * Real.log 2) := by
    funext s; exact (hd1 s).deriv
  have hd2 : ∀ s : ℝ, HasDerivAt (deriv f)
      ((Real.log 3) ^ 2 * Real.exp (s * Real.log 3) - 2 * (Real.log 2) ^ 2 * Real.exp (s * Real.log 2)) s := by
    intro s
    rw [hderiv1]
    have h1 : HasDerivAt (fun t => Real.exp (t * Real.log 3)) (Real.exp (s * Real.log 3) * Real.log 3) s := by
      have hlin : HasDerivAt (fun t => t * Real.log 3) (1 * Real.log 3) s :=
        (hasDerivAt_id s).mul_const (Real.log 3)
      simpa using hlin.exp
    have h2 : HasDerivAt (fun t => Real.exp (t * Real.log 2)) (Real.exp (s * Real.log 2) * Real.log 2) s := by
      have hlin : HasDerivAt (fun t => t * Real.log 2) (1 * Real.log 2) s :=
        (hasDerivAt_id s).mul_const (Real.log 2)
      simpa using hlin.exp
    have hsub := (h1.const_mul (Real.log 3)).sub (h2.const_mul (2 * Real.log 2))
    convert hsub using 1
    ring
  have hconv : StrictConvexOn ℝ (Set.Icc 0 1) f := by
    apply strictConvexOn_of_deriv2_pos (convex_Icc 0 1)
    · exact ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).sub
        (continuous_const.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const)))).add
        continuous_const |>.continuousOn
    · intro s hs
      rw [interior_Icc] at hs
      have hdd : (deriv^[2] f) s =
          (Real.log 3) ^ 2 * Real.exp (s * Real.log 3) -
            2 * (Real.log 2) ^ 2 * Real.exp (s * Real.log 2) := (hd2 s).deriv
      rw [hdd]
      have hlog23 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
      have hexp_le : Real.exp (s * Real.log 2) ≤ Real.exp (s * Real.log 3) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hlog23) (le_of_lt hs.1))
      have hexp_pos : 0 < Real.exp (s * Real.log 2) := Real.exp_pos _
      nlinarith
  set s : ℝ := p - 1
  have hs0 : 0 < s := by linarith
  have hs1 : s < 1 := by linarith
  have hf_lt := hconv.2 (Set.left_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
    (Set.right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) (by norm_num : (0 : ℝ) ≠ 1)
    (by linarith : 0 < 1 - s) hs0 (by ring : (1 - s) + s = 1)
  have hf0 : f 0 = 0 := by simp [f]; norm_num
  have hf1 : f 1 = 0 := by
    simp only [f, one_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3),
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hcomb : (1 - s) • (0 : ℝ) + s • (1 : ℝ) = s := by simp
  rw [hcomb, hf0, hf1] at hf_lt
  simp only [smul_eq_mul, mul_zero, add_zero] at hf_lt
  have hfs_eq : f s = ((3 : ℕ) : ℝ) ^ (p - 1) - (2 : ℝ) ^ p + 1 := by
    dsimp only [f, s]
    have h3 : Real.exp ((p - 1) * Real.log 3) = ((3 : ℕ) : ℝ) ^ (p - 1) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < ((3 : ℕ) : ℝ)), Nat.cast_ofNat, mul_comm]
    have h2 : 2 * Real.exp ((p - 1) * Real.log 2) = (2 : ℝ) ^ p := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * Real.exp ((p - 1) * Real.log 2)
          = Real.exp (Real.log 2) * Real.exp ((p - 1) * Real.log 2) := by
            rw [Real.exp_log (by norm_num)]
        _ = Real.exp (Real.log 2 * p) := by rw [← Real.exp_add]; congr 1; ring
    rw [h3, h2]
  linarith

/-! ### 4.5 Headline 1 — Exponential `L^p` Blowup for ALL `p > 1` & ALL Odd `a ≥ 5` -/

/-- Superadditivity `(u + b)^p ≥ u^p + b^p` for `u, b ≥ 0` and `p ≥ 1`. -/
private theorem rpow_add_ge_of_one_le {u b p : ℝ} (hu : 0 ≤ u) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    u ^ p + b ^ p ≤ (u + b) ^ p := by
  by_cases hu0 : u = 0
  · subst hu0; simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · by_cases hb0 : b = 0
    · subst hb0; simp [Real.zero_rpow (by linarith : p ≠ 0)]
    · have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have hpos : 0 < u + b := add_pos hup hbp
      have h1 : (u / (u + b)) ^ p ≤ u / (u + b) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (div_pos hup hpos)
          ((div_le_one hpos).mpr (by linarith)) hp
      have h2 : (b / (u + b)) ^ p ≤ b / (u + b) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (div_pos hbp hpos)
          ((div_le_one hpos).mpr (by linarith)) hp
      have hsum : (u / (u + b)) ^ p + (b / (u + b)) ^ p ≤ 1 := by
        have : u / (u + b) + b / (u + b) = 1 := by field_simp [ne_of_gt hpos]
        linarith
      rw [Real.div_rpow hu (le_of_lt hpos), Real.div_rpow hb (le_of_lt hpos), ← add_div,
        div_le_one (Real.rpow_pos_of_pos hpos p)] at hsum
      exact hsum

/-- **Strict Supercriticality (`one_lt_aGrowthRate_of_ge_five`)**:
For EVERY `a ≥ 5` and EVERY `p > 1`, `1 < r_p(a)` (via the 1-line identity `4^{p-1} - (2^p - 1) = (2^{p-1} - 1)^2 > 0`)! -/
theorem one_lt_aGrowthRate_of_ge_five {a : ℕ} (ha5 : 5 ≤ a) {p : ℝ} (hp1 : 1 < p) :
    1 < aGrowthRate a p := by
  have h2p_gt1 : (1 : ℝ) < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) (by linarith)
  unfold aGrowthRate
  rw [one_lt_div (by linarith)]
  have h4a : (4 : ℝ) ^ (p - 1) ≤ (a : ℝ) ^ (p - 1) :=
    Real.rpow_le_rpow (by norm_num) (by exact_mod_cast (show 4 ≤ a by omega)) (by linarith)
  set t : ℝ := (2 : ℝ) ^ (p - 1)
  have ht_gt1 : 1 < t := Real.one_lt_rpow (by norm_num) (by linarith)
  have h4eq : (4 : ℝ) ^ (p - 1) = t ^ 2 := by
    dsimp only [t]
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      mul_comm (2 : ℝ), Real.rpow_mul (by norm_num), Real.rpow_two]
  have h2eq : (2 : ℝ) ^ p = 2 * t := by
    dsimp only [t]
    conv_lhs => rw [show p = 1 + (p - 1) by ring]
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
  nlinarith [sq_pos_of_pos (show 0 < t - 1 by linarith)]

/-- **Exponential `L^p` Blowup for ALL `p ≥ 1` & ALL Odd `a ≥ 3` (`aMoment_ge_aGrowthRate_pow`)**:
`(r_p(a))^m ≤ M_m^{(a)}(p)`. In particular, for EVERY odd `a ≥ 5` and EVERY `p > 1`,
`M_m^{(a)}(p)` diverges exponentially (`1 < r_p(a)`), and at `p = 2`: `(a / 3)^m ≤ M_m^{(a)}(2)`! -/
theorem aMoment_ge_aGrowthRate_pow {a : ℕ} (ha3 : 3 ≤ a) (haOdd : Odd a) (m : ℕ) {p : ℝ} (hp1 : 1 ≤ p) :
    letI : NeZero (a ^ m) := neZero_pow_of_ge_three ha3 m
    (aGrowthRate a p) ^ m ≤ aMoment a m p := by
  have hp0 : 0 < p := by linarith
  have hr_nn : 0 ≤ aGrowthRate a p := by
    unfold aGrowthRate
    have h2p : (1 : ℝ) < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) hp0
    exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg a) _) (by linarith)
  induction m with
  | zero =>
    have : NeZero (a ^ 0) := neZero_pow_of_ge_three ha3 0
    unfold aMoment aHaarAvg aSyrDensity
    simp
    exact ⟨0, Finset.mem_univ _⟩
  | succ m ih =>
    have : NeZero (a ^ (m + 1)) := neZero_pow_of_ge_three ha3 (m + 1)
    have : NeZero (a ^ m) := neZero_pow_of_ge_three ha3 m
    have hrec := aMoment_recurrence_exact ha3 haOdd m hp0
    have hpd_pos : 0 < p * (aOrder a : ℝ) := mul_pos hp0 (Nat.cast_pos.mpr (aOrder_pos ha3 haOdd))
    have h1m_pos : (0 : ℝ) < 1 - (2 : ℝ) ^ (-(p * (aOrder a : ℝ))) := by
      have : (2 : ℝ) ^ (-(p * (aOrder a : ℝ))) < 1 := by
        rw [Real.rpow_neg (by norm_num)]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hpd_pos)
      linarith
    have hcross_nn : 0 ≤ aHaarAvg a (m + 1)
        (fun y => ((2 : ℝ)⁻¹ ^ aOrder a * aSyrDensity a (m + 1) ((2 : ZMod (a ^ (m + 1))) ^ aOrder a * y) +
            aBranch a m (aSyrDensity a m) y) ^ p -
          ((2 : ℝ)⁻¹ ^ aOrder a * aSyrDensity a (m + 1) ((2 : ZMod (a ^ (m + 1))) ^ aOrder a * y)) ^ p -
          (aBranch a m (aSyrDensity a m) y) ^ p) := by
      unfold aHaarAvg
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => ?_)
      have hu : 0 ≤ (2 : ℝ)⁻¹ ^ aOrder a * aSyrDensity a (m + 1) ((2 : ZMod (a ^ (m + 1))) ^ aOrder a * y) :=
        mul_nonneg (by positivity) (aSyrDensity_nonneg ha3 haOdd (m + 1) _)
      have hb : 0 ≤ aBranch a m (aSyrDensity a m) y :=
        aBranch_nonneg m (aSyrDensity_nonneg ha3 haOdd m) y
      linarith [rpow_add_ge_of_one_le hu hb hp1]
    have hstep : aGrowthRate a p * aMoment a m p ≤ aMoment a (m + 1) p := by
      have : 0 ≤ (1 - (2 : ℝ) ^ (-(p * (aOrder a : ℝ))))⁻¹ *
          aHaarAvg a (m + 1)
            (fun y => ((2 : ℝ)⁻¹ ^ aOrder a * aSyrDensity a (m + 1) ((2 : ZMod (a ^ (m + 1))) ^ aOrder a * y) +
                aBranch a m (aSyrDensity a m) y) ^ p -
              ((2 : ℝ)⁻¹ ^ aOrder a * aSyrDensity a (m + 1) ((2 : ZMod (a ^ (m + 1))) ^ aOrder a * y)) ^ p -
              (aBranch a m (aSyrDensity a m) y) ^ p) :=
        mul_nonneg (inv_nonneg.mpr (le_of_lt h1m_pos)) hcross_nn
      linarith
    rw [pow_succ']
    exact le_trans (mul_le_mul_of_nonneg_left ih hr_nn) hstep

/-- Exact `p = 2` exponential blowup: `((a : ℝ) / 3)^m ≤ M_m^{(a)}(2)` for EVERY odd `a ≥ 3`. -/
theorem aMoment_two_ge_div_three_pow {a : ℕ} (ha3 : 3 ≤ a) (haOdd : Odd a) (m : ℕ) :
    letI : NeZero (a ^ m) := neZero_pow_of_ge_three ha3 m
    ((a : ℝ) / 3) ^ m ≤ aMoment a m 2 := by
  have : NeZero (a ^ m) := neZero_pow_of_ge_three ha3 m
  have hr2 : aGrowthRate a 2 = (a : ℝ) / 3 := by
    unfold aGrowthRate
    norm_num
  rw [← hr2]
  exact aMoment_ge_aGrowthRate_pow ha3 haOdd m (by norm_num)

/-! ### 4.6 Headline 2 — Linear Shannon Entropy Blowup `m * log(a / 4) ≤ H_m^{(a)}` -/

/-- Superadditivity of `x ↦ x * log x` on `[0, ∞)` (using Lean's `Real.log 0 = 0`). -/
private theorem mul_log_add_ge {u b : ℝ} (hu : 0 ≤ u) (hb : 0 ≤ b) :
    u * Real.log u + b * Real.log b ≤ (u + b) * Real.log (u + b) := by
  by_cases hu0 : u = 0
  · subst hu0; simp
  · by_cases hb0 : b = 0
    · subst hb0; simp
    · have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have h1 : Real.log u ≤ Real.log (u + b) := Real.log_le_log hup (by linarith)
      have h2 : Real.log b ≤ Real.log (u + b) := Real.log_le_log hbp (by linarith)
      nlinarith

/-- Exact finite weighted sum `∑_{r=0}^{d-1} (r + 1) * 2^{-(r+1)} = 2 * (1 - 2^{-d}) - d * 2^{-d}`. -/
private theorem sum_succ_mul_inv_two_pow (d : ℕ) :
    ∑ r : Fin d, ((r.val + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (r.val + 1) =
      2 * (1 - (2 : ℝ)⁻¹ ^ d) - (d : ℝ) * (2 : ℝ)⁻¹ ^ d := by
  rw [Fin.sum_univ_eq_sum_range (fun k => ((k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1)) d]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    push_cast
    ring

/-- **1-Step Entropy Increment (`aEntropy_step_ge`)**:
For EVERY odd `a ≥ 3` and EVERY `m : ℕ`, `H_m^{(a)} + Real.log (a / 4) ≤ H_{m+1}^{(a)}`. -/
theorem aEntropy_step_ge {a : ℕ} (ha3 : 3 ≤ a) (haOdd : Odd a) (m : ℕ) :
    letI : NeZero (a ^ (m + 1)) := neZero_pow_of_ge_three ha3 (m + 1)
    letI : NeZero (a ^ m) := neZero_pow_of_ge_three ha3 m
    aEntropy a m + Real.log ((a : ℝ) / 4) ≤ aEntropy a (m + 1) := by
  have : NeZero (a ^ (m + 1)) := neZero_pow_of_ge_three ha3 (m + 1)
  have : NeZero (a ^ m) := neZero_pow_of_ge_three ha3 m
  set d := aOrder a
  have hd : 0 < d := aOrder_pos ha3 haOdd
  have h1m_pos : (0 : ℝ) < 1 - (2 : ℝ)⁻¹ ^ d := by
    have : (2 : ℝ)⁻¹ ^ d < 1 := pow_lt_one₀ (by positivity) (by norm_num) (Nat.ne_of_gt hd)
    linarith
  set u : ZMod (a ^ (m + 1)) → ℝ :=
    fun y => (2 : ℝ)⁻¹ ^ d * aSyrDensity a (m + 1) ((2 : ZMod (a ^ (m + 1))) ^ d * y)
  set b : ZMod (a ^ (m + 1)) → ℝ := aBranch a m (aSyrDensity a m)
  have hpt : ∀ y : ZMod (a ^ (m + 1)), aSyrDensity a (m + 1) y = u y + b y :=
    fun y => aSyrStep_functional_eq ha3 haOdd m (aSyrDensity a m) y
  -- Helper: `(c * t) * log (c * t) = c * (t * log t) + (c * log c) * t` for `c > 0`, `t ≥ 0`.
  have hscale_ent : ∀ {c t : ℝ}, 0 < c → 0 ≤ t →
      (c * t) * Real.log (c * t) = c * (t * Real.log t) + (c * Real.log c) * t := by
    intro c t hc ht
    by_cases ht0 : t = 0
    · subst ht0; simp
    · rw [Real.log_mul (ne_of_gt hc) ht0]; ring
  -- 1. `𝔼[u log u] = 2^{-d} H_{m+1} - d * 2^{-d} * log 2`.
  have hu_ent : aHaarAvg a (m + 1) (fun y => u y * Real.log (u y)) =
      (2 : ℝ)⁻¹ ^ d * aEntropy a (m + 1) - (d : ℝ) * (2 : ℝ)⁻¹ ^ d * Real.log 2 := by
    have hterm : ∀ y : ZMod (a ^ (m + 1)),
        u y * Real.log (u y) =
          (2 : ℝ)⁻¹ ^ d * (aSyrDensity a (m + 1) ((2 : ZMod (a ^ (m + 1))) ^ d * y) *
              Real.log (aSyrDensity a (m + 1) ((2 : ZMod (a ^ (m + 1))) ^ d * y))) +
            ((2 : ℝ)⁻¹ ^ d * (-((d : ℝ) * Real.log 2))) *
              aSyrDensity a (m + 1) ((2 : ZMod (a ^ (m + 1))) ^ d * y) := by
      intro y
      dsimp only [u]
      rw [hscale_ent (by positivity) (aSyrDensity_nonneg ha3 haOdd (m + 1) _)]
      rw [Real.log_pow, Real.log_inv]
      ring
    unfold aEntropy aHaarAvg
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add]
    have hs1 :
        ∑ y : ZMod (a ^ (m + 1)),
            aSyrDensity a (m + 1) ((2 : ZMod (a ^ (m + 1))) ^ d * y) *
              Real.log (aSyrDensity a (m + 1) ((2 : ZMod (a ^ (m + 1))) ^ d * y)) =
          ∑ z : ZMod (a ^ (m + 1)), aSyrDensity a (m + 1) z * Real.log (aSyrDensity a (m + 1) z) :=
      Equiv.sum_comp (aShiftEquiv ha3 haOdd m)
        (fun z => aSyrDensity a (m + 1) z * Real.log (aSyrDensity a (m + 1) z))
    have hs2 :
        ∑ y : ZMod (a ^ (m + 1)), aSyrDensity a (m + 1) ((2 : ZMod (a ^ (m + 1))) ^ d * y) =
          ∑ z : ZMod (a ^ (m + 1)), aSyrDensity a (m + 1) z :=
      Equiv.sum_comp (aShiftEquiv ha3 haOdd m) (aSyrDensity a (m + 1))
    rw [hs1, hs2]
    have hmass := aHaarAvg_aSyrDensity_eq_one ha3 haOdd (m + 1)
    unfold aHaarAvg at hmass
    have h2 : (((a ^ (m + 1) : ℕ) : ℝ)⁻¹) *
        ((2 : ℝ)⁻¹ ^ d * (-((d : ℝ) * Real.log 2)) * ∑ z : ZMod (a ^ (m + 1)), aSyrDensity a (m + 1) z) =
        -((d : ℝ) * (2 : ℝ)⁻¹ ^ d * Real.log 2) := by
      calc (((a ^ (m + 1) : ℕ) : ℝ)⁻¹) *
            ((2 : ℝ)⁻¹ ^ d * (-((d : ℝ) * Real.log 2)) * ∑ z : ZMod (a ^ (m + 1)), aSyrDensity a (m + 1) z)
          = (2 : ℝ)⁻¹ ^ d * (-((d : ℝ) * Real.log 2)) *
              ((((a ^ (m + 1) : ℕ) : ℝ)⁻¹) * ∑ z : ZMod (a ^ (m + 1)), aSyrDensity a (m + 1) z) := by ring
        _ = (2 : ℝ)⁻¹ ^ d * (-((d : ℝ) * Real.log 2)) * 1 := by rw [hmass]
        _ = -((d : ℝ) * (2 : ℝ)⁻¹ ^ d * Real.log 2) := by ring
    rw [h2]; ring
  -- 2. `𝔼[b log b] = (1 - 2^{-d}) H_m + (1 - 2^{-d}) log a - (2(1 - 2^{-d}) - d 2^{-d}) log 2`.
  have hb_ent : aHaarAvg a (m + 1) (fun y => b y * Real.log (b y)) =
      (1 - (2 : ℝ)⁻¹ ^ d) * aEntropy a m + (1 - (2 : ℝ)⁻¹ ^ d) * Real.log (a : ℝ) -
        (2 * (1 - (2 : ℝ)⁻¹ ^ d) - (d : ℝ) * (2 : ℝ)⁻¹ ^ d) * Real.log 2 := by
    unfold aHaarAvg
    rw [sum_comp_aBranch ha3 haOdd m (aSyrDensity a m) (F := fun t => t * Real.log t) (by simp)]
    have hinner : ∀ r : Fin d,
        ∑ x : ZMod (a ^ m),
            ((a : ℝ) * (2 : ℝ)⁻¹ ^ (r.val + 1) * aSyrDensity a m x) *
              Real.log ((a : ℝ) * (2 : ℝ)⁻¹ ^ (r.val + 1) * aSyrDensity a m x) =
          (a : ℝ) * ((2 : ℝ)⁻¹ ^ (r.val + 1) *
              (∑ x : ZMod (a ^ m), aSyrDensity a m x * Real.log (aSyrDensity a m x)) +
            ((2 : ℝ)⁻¹ ^ (r.val + 1) * Real.log (a : ℝ) -
              ((r.val + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (r.val + 1) * Real.log 2) *
              (∑ x : ZMod (a ^ m), aSyrDensity a m x)) := by
      intro r
      have hterm : ∀ x : ZMod (a ^ m),
          ((a : ℝ) * (2 : ℝ)⁻¹ ^ (r.val + 1) * aSyrDensity a m x) *
              Real.log ((a : ℝ) * (2 : ℝ)⁻¹ ^ (r.val + 1) * aSyrDensity a m x) =
            ((a : ℝ) * (2 : ℝ)⁻¹ ^ (r.val + 1)) * (aSyrDensity a m x * Real.log (aSyrDensity a m x)) +
              ((a : ℝ) * ((2 : ℝ)⁻¹ ^ (r.val + 1) * Real.log (a : ℝ) -
                ((r.val + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (r.val + 1) * Real.log 2)) *
                aSyrDensity a m x := by
        intro x
        rw [hscale_ent (by positivity) (aSyrDensity_nonneg ha3 haOdd m x),
          Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_inv]
        ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    simp_rw [hinner]
    rw [← Finset.mul_sum]
    have hpow_cast : (((a ^ (m + 1) : ℕ) : ℝ)) = ((a ^ m : ℕ) : ℝ) * (a : ℝ) := by
      push_cast; rw [pow_succ]
    rw [hpow_cast, mul_inv]
    have ha_ne : (a : ℝ) ≠ 0 := by positivity
    have hcancel : (((a ^ m : ℕ) : ℝ)⁻¹) * (a : ℝ)⁻¹ * ((a : ℝ) *
        ∑ r : Fin d, ((2 : ℝ)⁻¹ ^ (r.val + 1) *
            (∑ x : ZMod (a ^ m), aSyrDensity a m x * Real.log (aSyrDensity a m x)) +
          ((2 : ℝ)⁻¹ ^ (r.val + 1) * Real.log (a : ℝ) -
            ((r.val + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (r.val + 1) * Real.log 2) *
            (∑ x : ZMod (a ^ m), aSyrDensity a m x))) =
        (∑ r : Fin d, (2 : ℝ)⁻¹ ^ (r.val + 1)) * aEntropy a m +
        ((∑ r : Fin d, (2 : ℝ)⁻¹ ^ (r.val + 1)) * Real.log (a : ℝ) -
          (∑ r : Fin d, ((r.val + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (r.val + 1)) * Real.log 2) *
          aHaarAvg a m (aSyrDensity a m) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      unfold aEntropy aHaarAvg
      have hmul_cancel : (((a ^ m : ℕ) : ℝ)⁻¹) * (a : ℝ)⁻¹ * ((a : ℝ) *
          ((∑ r : Fin d, (2 : ℝ)⁻¹ ^ (r.val + 1)) *
            (∑ x : ZMod (a ^ m), aSyrDensity a m x * Real.log (aSyrDensity a m x)) +
          ((∑ r : Fin d, (2 : ℝ)⁻¹ ^ (r.val + 1)) * Real.log (a : ℝ) -
            (∑ r : Fin d, ((r.val + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (r.val + 1)) * Real.log 2) *
            (∑ x : ZMod (a ^ m), aSyrDensity a m x))) =
          (((a ^ m : ℕ) : ℝ)⁻¹) *
          ((∑ r : Fin d, (2 : ℝ)⁻¹ ^ (r.val + 1)) *
            (∑ x : ZMod (a ^ m), aSyrDensity a m x * Real.log (aSyrDensity a m x)) +
          ((∑ r : Fin d, (2 : ℝ)⁻¹ ^ (r.val + 1)) * Real.log (a : ℝ) -
            (∑ r : Fin d, ((r.val + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (r.val + 1)) * Real.log 2) *
            (∑ x : ZMod (a ^ m), aSyrDensity a m x)) := by
        rw [← mul_assoc (((a ^ m : ℕ) : ℝ)⁻¹ * (a : ℝ)⁻¹) (a : ℝ),
          mul_assoc (((a ^ m : ℕ) : ℝ)⁻¹) ((a : ℝ)⁻¹) (a : ℝ),
          inv_mul_cancel₀ ha_ne, mul_one]
      rw [hmul_cancel]
      ring
    rw [hcancel, aHaarAvg_aSyrDensity_eq_one ha3 haOdd m, mul_one, sum_succ_mul_inv_two_pow d]
    have hgeom : ∑ r : Fin d, (2 : ℝ)⁻¹ ^ (r.val + 1) = 1 - (2 : ℝ)⁻¹ ^ d := by
      have h1 := geom_weights_sum_one hd
      have h2 := congrArg (fun t => (1 - (2 : ℝ)⁻¹ ^ d) * t) h1
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt h1m_pos), one_mul, mul_one] at h2
      exact h2
    rw [hgeom]
    ring
  -- 3. Superadditivity `H_{m+1} ≥ 𝔼[u log u] + 𝔼[b log b]` ⇒ cancel `d * 2^{-d} * log 2` and divide by `1 - 2^{-d}`!
  have hsuper : aHaarAvg a (m + 1) (fun y => u y * Real.log (u y)) +
      aHaarAvg a (m + 1) (fun y => b y * Real.log (b y)) ≤ aEntropy a (m + 1) := by
    unfold aEntropy aHaarAvg
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by positivity)
    rw [hpt y]
    exact mul_log_add_ge
      (mul_nonneg (by positivity) (aSyrDensity_nonneg ha3 haOdd (m + 1) _))
      (aBranch_nonneg m (aSyrDensity_nonneg ha3 haOdd m) y)
  have hlog_div : Real.log ((a : ℝ) / 4) = Real.log (a : ℝ) - 2 * Real.log 2 := by
    rw [Real.log_div (by positivity) (by norm_num),
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  rw [hu_ent, hb_ent] at hsuper
  have hmul : (1 - (2 : ℝ)⁻¹ ^ d) * (aEntropy a m + Real.log ((a : ℝ) / 4)) ≤
      (1 - (2 : ℝ)⁻¹ ^ d) * aEntropy a (m + 1) := by
    rw [hlog_div]; linarith
  exact le_of_mul_le_mul_left hmul h1m_pos

/-- **Linear Shannon Entropy Blowup (`aEntropy_ge_mul_log_div_four`)**:
For EVERY odd `a ≥ 3` and EVERY `m : ℕ`, `(m : ℝ) * Real.log ((a : ℝ) / 4) ≤ H_m^{(a)}`
(linear divergence `→ +∞` for EVERY odd `a ≥ 5`, showing `h_∞^{(a)} ∉ L log L`)! -/
theorem aEntropy_ge_mul_log_div_four {a : ℕ} (ha3 : 3 ≤ a) (haOdd : Odd a) (m : ℕ) :
    letI : NeZero (a ^ m) := neZero_pow_of_ge_three ha3 m
    (m : ℝ) * Real.log ((a : ℝ) / 4) ≤ aEntropy a m := by
  induction m with
  | zero =>
    have : NeZero (a ^ 0) := neZero_pow_of_ge_three ha3 0
    unfold aEntropy aHaarAvg aSyrDensity
    simp
  | succ m ih =>
    have : NeZero (a ^ (m + 1)) := neZero_pow_of_ge_three ha3 (m + 1)
    have : NeZero (a ^ m) := neZero_pow_of_ge_three ha3 m
    have hstep := aEntropy_step_ge ha3 haOdd m
    push_cast
    linarith

/-! ### 4.7 Headline 3 & 4 — Uniform `p = 3 / 4` Exponential Collapse & Finitary Mutual Singularity `ν_∞^{(a)} ⊥ Haar(ℤ_a)` -/

/-- Subadditivity `(u + b)^p ≤ u^p + b^p` for `u, b ≥ 0` and `0 < p ≤ 1`. -/
private theorem rpow_add_le_of_le_one {u b p : ℝ} (hu : 0 ≤ u) (hb : 0 ≤ b) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (u + b) ^ p ≤ u ^ p + b ^ p := by
  by_cases hu0 : u = 0
  · subst hu0; simp [Real.zero_rpow (ne_of_gt hp0)]
  · by_cases hb0 : b = 0
    · subst hb0; simp [Real.zero_rpow (ne_of_gt hp0)]
    · have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have hpos : 0 < u + b := add_pos hup hbp
      have h1 : u / (u + b) ≤ (u / (u + b)) ^ p := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (div_pos hup hpos)
          ((div_le_one hpos).mpr (by linarith)) hp1
      have h2 : b / (u + b) ≤ (b / (u + b)) ^ p := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (div_pos hbp hpos)
          ((div_le_one hpos).mpr (by linarith)) hp1
      have hsum : 1 ≤ (u / (u + b)) ^ p + (b / (u + b)) ^ p := by
        have : u / (u + b) + b / (u + b) = 1 := by field_simp [ne_of_gt hpos]
        linarith
      rw [Real.div_rpow hu (le_of_lt hpos), Real.div_rpow hb (le_of_lt hpos), ← add_div,
        one_le_div (Real.rpow_pos_of_pos hpos p)] at hsum
      exact hsum

/-- **Subadditive `L^p` Contraction for `0 < p ≤ 1` (`aMoment_le_aGrowthRate_pow_of_le_one`)**:
For EVERY odd `a ≥ 3`, EVERY `m : ℕ`, and EVERY `p ∈ (0, 1]`, `M_m^{(a)}(p) ≤ (r_p(a))^m`! -/
theorem aMoment_le_aGrowthRate_pow_of_le_one {a : ℕ} (ha3 : 3 ≤ a) (haOdd : Odd a) (m : ℕ)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    letI : NeZero (a ^ m) := neZero_pow_of_ge_three ha3 m
    aMoment a m p ≤ (aGrowthRate a p) ^ m := by
  have hr_nn : 0 ≤ aGrowthRate a p := by
    unfold aGrowthRate
    have h2p : (1 : ℝ) < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) hp0
    exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg a) _) (by linarith)
  induction m with
  | zero =>
    have : NeZero (a ^ 0) := neZero_pow_of_ge_three ha3 0
    unfold aMoment aHaarAvg aSyrDensity
    simp_rw [Real.one_rpow]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    simp
  | succ m ih =>
    have : NeZero (a ^ (m + 1)) := neZero_pow_of_ge_three ha3 (m + 1)
    have : NeZero (a ^ m) := neZero_pow_of_ge_three ha3 m
    have hrec := aMoment_recurrence_exact ha3 haOdd m hp0
    have hpd_pos : 0 < p * (aOrder a : ℝ) := mul_pos hp0 (Nat.cast_pos.mpr (aOrder_pos ha3 haOdd))
    have h1m_pos : (0 : ℝ) < 1 - (2 : ℝ) ^ (-(p * (aOrder a : ℝ))) := by
      have : (2 : ℝ) ^ (-(p * (aOrder a : ℝ))) < 1 := by
        rw [Real.rpow_neg (by norm_num)]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hpd_pos)
      linarith
    have hcross_np : aHaarAvg a (m + 1)
        (fun y => ((2 : ℝ)⁻¹ ^ aOrder a * aSyrDensity a (m + 1) ((2 : ZMod (a ^ (m + 1))) ^ aOrder a * y) +
            aBranch a m (aSyrDensity a m) y) ^ p -
          ((2 : ℝ)⁻¹ ^ aOrder a * aSyrDensity a (m + 1) ((2 : ZMod (a ^ (m + 1))) ^ aOrder a * y)) ^ p -
          (aBranch a m (aSyrDensity a m) y) ^ p) ≤ 0 := by
      unfold aHaarAvg
      have hsum_np : ∑ y : ZMod (a ^ (m + 1)),
          (((2 : ℝ)⁻¹ ^ aOrder a * aSyrDensity a (m + 1) ((2 : ZMod (a ^ (m + 1))) ^ aOrder a * y) +
              aBranch a m (aSyrDensity a m) y) ^ p -
            ((2 : ℝ)⁻¹ ^ aOrder a * aSyrDensity a (m + 1) ((2 : ZMod (a ^ (m + 1))) ^ aOrder a * y)) ^ p -
            (aBranch a m (aSyrDensity a m) y) ^ p) ≤ 0 := by
        refine Finset.sum_nonpos fun y _ => ?_
        have hu : 0 ≤ (2 : ℝ)⁻¹ ^ aOrder a * aSyrDensity a (m + 1) ((2 : ZMod (a ^ (m + 1))) ^ aOrder a * y) :=
          mul_nonneg (by positivity) (aSyrDensity_nonneg ha3 haOdd (m + 1) _)
        have hb : 0 ≤ aBranch a m (aSyrDensity a m) y :=
          aBranch_nonneg m (aSyrDensity_nonneg ha3 haOdd m) y
        linarith [rpow_add_le_of_le_one hu hb hp0 hp1]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hsum_np
    have hstep : aMoment a (m + 1) p ≤ aGrowthRate a p * aMoment a m p := by
      have : (1 - (2 : ℝ) ^ (-(p * (aOrder a : ℝ))))⁻¹ *
          aHaarAvg a (m + 1)
            (fun y => ((2 : ℝ)⁻¹ ^ aOrder a * aSyrDensity a (m + 1) ((2 : ZMod (a ^ (m + 1))) ^ aOrder a * y) +
                aBranch a m (aSyrDensity a m) y) ^ p -
              ((2 : ℝ)⁻¹ ^ aOrder a * aSyrDensity a (m + 1) ((2 : ZMod (a ^ (m + 1))) ^ aOrder a * y)) ^ p -
              (aBranch a m (aSyrDensity a m) y) ^ p) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt h1m_pos)) hcross_np
      linarith
    rw [pow_succ']
    exact le_trans hstep (mul_le_mul_of_nonneg_left ih hr_nn)

/-- **Uniform Pure-`ℕ` `p = 3 / 4` Contraction Constant (`aGrowthRate_three_fourths_le`)**:
From `168 ^ 4 < 8 * 100 ^ 4` and `100 ^ 8 < 5 * 68 ^ 4 * 99 ^ 4`,
`r_{3/4}(a) ≤ 99 / 100 < 1` uniformly for EVERY `a ≥ 5`! -/
theorem aGrowthRate_three_fourths_le {a : ℕ} (ha5 : 5 ≤ a) :
    aGrowthRate a (3 / 4 : ℝ) ≤ 99 / 100 := by
  have h168 : (168 / 100 : ℝ) < (2 : ℝ) ^ (3 / 4 : ℝ) := by
    have h4 : ((168 / 100 : ℝ)) ^ (4 : ℕ) < ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]
      norm_num
    by_contra hle
    push Not at hle
    have := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hle 4
    linarith
  have hden : (68 / 100 : ℝ) < (2 : ℝ) ^ (3 / 4 : ℝ) - 1 := by linarith
  have h5_quarter : (100 / 99 : ℝ) < (5 : ℝ) ^ (1 / 4 : ℝ) * (68 / 100 : ℝ) := by
    have h4 : ((100 / 99 : ℝ)) ^ (4 : ℕ) < ((5 : ℝ) ^ (1 / 4 : ℝ) * (68 / 100 : ℝ)) ^ (4 : ℕ) := by
      rw [mul_pow, ← Real.rpow_natCast ((5 : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]
      norm_num
    by_contra hle
    push Not at hle
    have := pow_le_pow_left₀ (by positivity) hle 4
    linarith
  have hnum : (a : ℝ) ^ ((3 / 4 : ℝ) - 1) ≤ (5 : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [show (3 / 4 : ℝ) - 1 = -(1 / 4 : ℝ) by norm_num]
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast ha5) (by norm_num)
  have h5_bound : (5 : ℝ) ^ (-(1 / 4 : ℝ)) / (68 / 100 : ℝ) < 99 / 100 := by
    rw [Real.rpow_neg (by norm_num), div_lt_iff₀ (by norm_num : (0 : ℝ) < 68 / 100),
      inv_eq_one_div, div_lt_iff₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 5) _)]
    have h1 := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 99)).mp h5_quarter
    linarith
  unfold aGrowthRate
  calc (a : ℝ) ^ ((3 / 4 : ℝ) - 1) / ((2 : ℝ) ^ (3 / 4 : ℝ) - 1)
      ≤ (5 : ℝ) ^ (-(1 / 4 : ℝ)) / (68 / 100 : ℝ) :=
        div_le_div₀ (Real.rpow_nonneg (by norm_num) _) hnum (by norm_num) (le_of_lt hden)
    _ ≤ 99 / 100 := le_of_lt h5_bound

/-- **Uniform `p = 3 / 4` Exponential Collapse (`aMoment_three_fourths_le_pow`)**:
For EVERY odd `a ≥ 5` (prime OR composite!) and EVERY `m : ℕ`,
`M_m^{(a)}(3 / 4) ≤ (99 / 100)^m → 0` exponentially! -/
theorem aMoment_three_fourths_le_pow {a : ℕ} (ha5 : 5 ≤ a) (haOdd : Odd a) (m : ℕ) :
    letI : NeZero (a ^ m) := neZero_pow_of_ge_three (by omega) m
    aMoment a m (3 / 4 : ℝ) ≤ (99 / 100 : ℝ) ^ m := by
  have : NeZero (a ^ m) := neZero_pow_of_ge_three (by omega) m
  have hle := aMoment_le_aGrowthRate_pow_of_le_one (by omega : 3 ≤ a) haOdd m (p := (3 / 4 : ℝ))
    (by norm_num) (by norm_num)
  have hr_nn : 0 ≤ aGrowthRate a (3 / 4 : ℝ) := by
    unfold aGrowthRate
    have h2 : (1 : ℝ) < (2 : ℝ) ^ (3 / 4 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
    exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg a) _) (by linarith)
  exact le_trans hle (pow_le_pow_left₀ hr_nn (aGrowthRate_three_fourths_le ha5) m)

/-- **Finitary Markov Collapse (`aHaarProb_density_ge_le`)**:
For EVERY odd `a ≥ 5`, EVERY `ε > 0`, and EVERY `m : ℕ`,
`ℙ_{ZMod (a^m)}(h_m^{(a)}(y) ≥ ε) ≤ ε^{-(3/4)} * (99 / 100)^m` while `𝔼[h_m^{(a)}] = 1`! -/
theorem aHaarProb_density_ge_le {a : ℕ} (ha5 : 5 ≤ a) (haOdd : Odd a) (m : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    letI : NeZero (a ^ m) := neZero_pow_of_ge_three (by omega) m
    aHaarProb a m (fun y => ε ≤ aSyrDensity a m y) ≤
      ε ^ (-(3 / 4 : ℝ)) * (99 / 100 : ℝ) ^ m := by
  have : NeZero (a ^ m) := neZero_pow_of_ge_three (by omega) m
  have hM := aMoment_three_fourths_le_pow ha5 haOdd m
  have hεp : 0 < ε ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hε _
  have hmarkov : ε ^ (3 / 4 : ℝ) * aHaarProb a m (fun y => ε ≤ aSyrDensity a m y) ≤
      aMoment a m (3 / 4 : ℝ) := by
    unfold aHaarProb aMoment aHaarAvg
    have hdiv : (((Finset.univ.filter (fun y : ZMod (a ^ m) => ε ≤ aSyrDensity a m y)).card : ℝ) /
        ((a ^ m : ℕ) : ℝ)) =
        ((a ^ m : ℕ) : ℝ)⁻¹ *
          ((Finset.univ.filter (fun y : ZMod (a ^ m) => ε ≤ aSyrDensity a m y)).card : ℝ) :=
      div_eq_inv_mul _ _
    rw [hdiv, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hcard : ε ^ (3 / 4 : ℝ) * (((Finset.univ.filter (fun y : ZMod (a ^ m) => ε ≤ aSyrDensity a m y)).card : ℝ)) =
        ∑ _y ∈ Finset.univ.filter (fun y : ZMod (a ^ m) => ε ≤ aSyrDensity a m y), ε ^ (3 / 4 : ℝ) := by
      simp [mul_comm]
    rw [hcard]
    calc ∑ _y ∈ Finset.univ.filter (fun y : ZMod (a ^ m) => ε ≤ aSyrDensity a m y), ε ^ (3 / 4 : ℝ)
        ≤ ∑ y ∈ Finset.univ.filter (fun y : ZMod (a ^ m) => ε ≤ aSyrDensity a m y), (aSyrDensity a m y) ^ (3 / 4 : ℝ) := by
          refine Finset.sum_le_sum fun y hy => ?_
          exact Real.rpow_le_rpow (le_of_lt hε) (Finset.mem_filter.mp hy).2 (by norm_num)
      _ ≤ ∑ y : ZMod (a ^ m), (aSyrDensity a m y) ^ (3 / 4 : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun y => Real.rpow_nonneg (aSyrDensity_nonneg (by omega) haOdd m y) _
  have h1 : aHaarProb a m (fun y => ε ≤ aSyrDensity a m y) ≤
      (ε ^ (3 / 4 : ℝ))⁻¹ * (99 / 100 : ℝ) ^ m := by
    rw [inv_mul_eq_div, le_div_iff₀' hεp]
    exact le_trans hmarkov hM
  rwa [← Real.rpow_neg (le_of_lt hε)] at h1

/-- **6-Line Unconditional Finitary Mutual Singularity (`ν_∞^{(a)} ⊥ Haar(ℤ_a)`) for EVERY Odd `a ≥ 5`**:
For EVERY odd `a ≥ 5` (prime OR composite!) and EVERY `m : ℕ`, the explicit cylinder event
`S_m := {y ∈ ZMod (a^m) | (99 / 100)^m ≤ h_m^{(a)}(y)}` simultaneously satisfies:
1. Total mass `𝔼[h_m^{(a)}] = 1`,
2. Exponentially vanishing Haar measure `ℙ(S_m) ≤ (99 / 100)^{m / 4}`,
3. Exponentially full `ν_m^{(a)}`-mass `1 - (99 / 100)^m ≤ a^{-m} ∑_{y ∈ S_m} h_m^{(a)}(y)`! -/
theorem aSyrDensity_finitary_mutual_singularity {a : ℕ} (ha5 : 5 ≤ a) (haOdd : Odd a) (m : ℕ) :
    letI : NeZero (a ^ m) := neZero_pow_of_ge_three (by omega) m
    let S : ZMod (a ^ m) → Prop := fun y => (99 / 100 : ℝ) ^ m ≤ aSyrDensity a m y
    aHaarAvg a m (aSyrDensity a m) = 1 ∧
    aHaarProb a m S ≤ (99 / 100 : ℝ) ^ ((m : ℝ) / 4) ∧
    1 - (99 / 100 : ℝ) ^ m ≤ aHaarAvg a m (fun y => if S y then aSyrDensity a m y else 0) := by
  have : NeZero (a ^ m) := neZero_pow_of_ge_three (by omega) m
  set ε : ℝ := (99 / 100 : ℝ) ^ m
  have hε_pos : 0 < ε := by positivity
  have hmass := aHaarAvg_aSyrDensity_eq_one (by omega : 3 ≤ a) haOdd m
  have hhaar : aHaarProb a m (fun y => ε ≤ aSyrDensity a m y) ≤ (99 / 100 : ℝ) ^ ((m : ℝ) / 4) := by
    have h := aHaarProb_density_ge_le ha5 haOdd m hε_pos
    have hpow : ε ^ (-(3 / 4 : ℝ)) * (99 / 100 : ℝ) ^ m = (99 / 100 : ℝ) ^ ((m : ℝ) / 4) := by
      dsimp only [ε]
      rw [← Real.rpow_natCast (99 / 100 : ℝ) m, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num)]
      congr 1; ring
    rwa [hpow] at h
  have hnu : 1 - ε ≤ aHaarAvg a m (fun y => if ε ≤ aSyrDensity a m y then aSyrDensity a m y else 0) := by
    have hsplit :
        aHaarAvg a m (fun y => if ε ≤ aSyrDensity a m y then aSyrDensity a m y else 0) +
          aHaarAvg a m (fun y => if ε ≤ aSyrDensity a m y then 0 else aSyrDensity a m y) = 1 := by
      rw [← hmass]
      unfold aHaarAvg
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
    have htail : aHaarAvg a m (fun y => if ε ≤ aSyrDensity a m y then 0 else aSyrDensity a m y) ≤ ε := by
      unfold aHaarAvg
      calc (((a ^ m : ℕ) : ℝ)⁻¹) * ∑ y : ZMod (a ^ m), (if ε ≤ aSyrDensity a m y then 0 else aSyrDensity a m y)
          ≤ (((a ^ m : ℕ) : ℝ)⁻¹) * ∑ _y : ZMod (a ^ m), ε := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by positivity)
            split_ifs with hge
            · exact le_of_lt hε_pos
            · exact le_of_not_ge hge
        _ = ε := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ (by positivity), one_mul]
    linarith
  exact ⟨hmass, hhaar, hnu⟩

/-- Asymptotic `L^p` blowup (`p > 1`): `M_m^{(a)}(p) → +∞` as `m → ∞` for EVERY odd `a ≥ 5`. -/
theorem aMoment_tendsto_atTop_of_gt_one {a : ℕ} (ha5 : 5 ≤ a) (haOdd : Odd a)
    {p : ℝ} (hp1 : 1 < p) :
    Filter.Tendsto
      (fun m : ℕ => letI : NeZero (a ^ m) := neZero_pow_of_ge_three (by omega) m; aMoment a m p)
      Filter.atTop Filter.atTop := by
  have hr : 1 < aGrowthRate a p := one_lt_aGrowthRate_of_ge_five ha5 hp1
  exact Filter.tendsto_atTop_mono
    (fun m => aMoment_ge_aGrowthRate_pow (by omega : 3 ≤ a) haOdd m (le_of_lt hp1))
    (tendsto_pow_atTop_atTop_of_one_lt hr)

/-- Asymptotic Shannon entropy blowup: `H_m^{(a)} → +∞` as `m → ∞` for EVERY odd `a ≥ 5`. -/
theorem aEntropy_tendsto_atTop_of_ge_five {a : ℕ} (ha5 : 5 ≤ a) (haOdd : Odd a) :
    Filter.Tendsto
      (fun m : ℕ => letI : NeZero (a ^ m) := neZero_pow_of_ge_three (by omega) m; aEntropy a m)
      Filter.atTop Filter.atTop := by
  have hlog : 0 < Real.log ((a : ℝ) / 4) := by
    apply Real.log_pos
    have : (5 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha5
    linarith
  have hlin : Filter.Tendsto (fun m : ℕ => (m : ℝ) * Real.log ((a : ℝ) / 4)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_mul_const hlog tendsto_natCast_atTop_atTop
  exact Filter.tendsto_atTop_mono (fun m => aEntropy_ge_mul_log_div_four (by omega : 3 ≤ a) haOdd m) hlin

/-- Asymptotic `p = 3 / 4` collapse: `M_m^{(a)}(3 / 4) → 0` as `m → ∞` for EVERY odd `a ≥ 5`. -/
theorem aMoment_three_fourths_tendsto_zero {a : ℕ} (ha5 : 5 ≤ a) (haOdd : Odd a) :
    Filter.Tendsto
      (fun m : ℕ => letI : NeZero (a ^ m) := neZero_pow_of_ge_three (by omega) m;
        aMoment a m (3 / 4 : ℝ))
      Filter.atTop (nhds 0) := by
  have hnn : ∀ m : ℕ,
      0 ≤ (letI : NeZero (a ^ m) := neZero_pow_of_ge_three (by omega) m; aMoment a m (3 / 4 : ℝ)) := by
    intro m
    have : NeZero (a ^ m) := neZero_pow_of_ge_three (by omega) m
    unfold aMoment aHaarAvg
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun y _ => Real.rpow_nonneg (aSyrDensity_nonneg (by omega) haOdd m y) _)
  exact squeeze_zero hnn (fun m => aMoment_three_fourths_le_pow ha5 haOdd m)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

/-- Asymptotic finitary mutual singularity: for EVERY odd `a ≥ 5` and EVERY `ε > 0`,
`ℙ_{ZMod (a^m)}(h_m^{(a)}(y) ≥ ε) → 0` as `m → ∞` while `𝔼[h_m^{(a)}] = 1`! -/
theorem aHaarProb_density_ge_tendsto_zero {a : ℕ} (ha5 : 5 ≤ a) (haOdd : Odd a)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun m : ℕ => letI : NeZero (a ^ m) := neZero_pow_of_ge_three (by omega) m;
        aHaarProb a m (fun y => ε ≤ aSyrDensity a m y))
      Filter.atTop (nhds 0) := by
  have hnn : ∀ m : ℕ,
      0 ≤ (letI : NeZero (a ^ m) := neZero_pow_of_ge_three (by omega) m;
        aHaarProb a m (fun y => ε ≤ aSyrDensity a m y)) := by
    intro m
    have : NeZero (a ^ m) := neZero_pow_of_ge_three (by omega) m
    unfold aHaarProb
    positivity
  have hupper : Filter.Tendsto
      (fun m : ℕ => ε ^ (-(3 / 4 : ℝ)) * (99 / 100 : ℝ) ^ m) Filter.atTop (nhds 0) := by
    simpa [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 99 / 100)
        (by norm_num : (99 / 100 : ℝ) < 1)).const_mul (ε ^ (-(3 / 4 : ℝ)))
  exact squeeze_zero hnn (fun m => aHaarProb_density_ge_le ha5 haOdd m hε) hupper

/-- Asymptotic mutual-singularity witness convergence: along the explicit cylinder sequence
`S_m := {h_m^{(a)} ≥ (99 / 100)^m}`, `Haar(S_m) → 0` and `ν_m^{(a)}(S_m) → 1` simultaneously
for EVERY odd `a ≥ 5`! -/
theorem aSyrDensity_mutual_singularity_tendsto {a : ℕ} (ha5 : 5 ≤ a) (haOdd : Odd a) :
    Filter.Tendsto
      (fun m : ℕ => letI : NeZero (a ^ m) := neZero_pow_of_ge_three (by omega) m;
        aHaarProb a m (fun y => (99 / 100 : ℝ) ^ m ≤ aSyrDensity a m y))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun m : ℕ => letI : NeZero (a ^ m) := neZero_pow_of_ge_three (by omega) m;
        aHaarAvg a m (fun y => if (99 / 100 : ℝ) ^ m ≤ aSyrDensity a m y then aSyrDensity a m y else 0))
      Filter.atTop (nhds 1) := by
  constructor
  · have hnn : ∀ m : ℕ,
        0 ≤ (letI : NeZero (a ^ m) := neZero_pow_of_ge_three (by omega) m;
          aHaarProb a m (fun y => (99 / 100 : ℝ) ^ m ≤ aSyrDensity a m y)) := by
      intro m
      have : NeZero (a ^ m) := neZero_pow_of_ge_three (by omega) m
      unfold aHaarProb; positivity
    have hupper : Filter.Tendsto (fun m : ℕ => (99 / 100 : ℝ) ^ ((m : ℝ) / 4)) Filter.atTop (nhds 0) := by
      have hr : (99 / 100 : ℝ) ^ (1 / 4 : ℝ) < 1 :=
        Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
      have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 99 / 100) (1 / 4 : ℝ)) hr
      refine hpow.congr fun m => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    exact squeeze_zero hnn
      (fun m => (aSyrDensity_finitary_mutual_singularity ha5 haOdd m).2.1) hupper
  · have hlow : Filter.Tendsto (fun m : ℕ => (1 : ℝ) - (99 / 100 : ℝ) ^ m) Filter.atTop (nhds 1) := by
      simpa [sub_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 99 / 100)
            (by norm_num : (99 / 100 : ℝ) < 1))
    have hle1 : ∀ m : ℕ,
        (letI : NeZero (a ^ m) := neZero_pow_of_ge_three (by omega) m;
          aHaarAvg a m (fun y => if (99 / 100 : ℝ) ^ m ≤ aSyrDensity a m y then aSyrDensity a m y else 0)) ≤ 1 := by
      intro m
      have : NeZero (a ^ m) := neZero_pow_of_ge_three (by omega) m
      rw [← aHaarAvg_aSyrDensity_eq_one (by omega : 3 ≤ a) haOdd m]
      unfold aHaarAvg
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by positivity)
      split_ifs
      · exact le_rfl
      · exact aSyrDensity_nonneg (by omega) haOdd m y
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun m => (aSyrDensity_finitary_mutual_singularity ha5 haOdd m).2.2) hle1

end PAdicPhaseTransitionAndSingularity

/-!
===============================================================================
PART 5: MASTER CAPSTONE THEOREM
===============================================================================
-/

section MasterCapstone

/-- **Master Capstone (`syracuse_prime_modulus_spectral_gap_and_singularity_master`)**:
Unconditionally unifies all four pillars of modular and `a`-adic Syracuse dynamics:
1. **Universal All-`m` Doubly-Stochastic Syracuse Spectral Gap (`m ≥ 5`, `Nat.Coprime m 6`)**:
   `K_m 1 = 1`, `K_m^* 1 = 1`, strict 2-step contraction `0 < ρ_m < 1` (`‖K_m^2 f‖_2^2 ≤ (1 - (1 - μ_m^2)(1 - c_m)^2/4) ‖f‖_2^2`),
   geometric `L^2` convergence `‖K_m^k f - 𝔼[f]‖_2 ≤ ρ_m^{⌊k/2⌋} ‖f - 𝔼[f]‖_2`, plus certified sharp rates
   `‖K_5^2|_{L^2_0}‖_2 ≤ 3 / 5` and `‖K_7^2|_{L^2_0}‖_2 ≤ 7 / 10`.
2. **Exact `Geom(1/2)^k` Pushforward & `4.82×`-Past-Terras Mixing (`Nat.Coprime m 6`)**:
   `syrProcessLaw (List.replicate k 1) (syrModOrbit = y) = ((K_m^*)^k δ_{n₀})(y)` with exponential TV decay
   `≤ (√m / 2) ρ_m^{⌊k/2⌋}`, single-class CRT pushforward `probApIcc X (2*m) b → ((K_m^*)^t δ_b)(y)`,
   and `4.82×`-past-Terras (`0 < c₁ ≤ c₂ < 1 / log(4/3)`) superpolynomial TV equidistribution on `oddIcc X`.
3. **Exact `a = 4` `p`-Adic Phase Transition (`a = 3` vs EVERY Odd `a ≥ 5`, Prime OR Composite!)**:
   `r_p(3) < 1` on `(1, 2)` and `r_2(3) = 1`, whereas for EVERY odd `a ≥ 5`:
   (a) exponential `L^p` blowup `1 < r_p(a)` & `(r_p(a))^m ≤ M_m^{(a)}(p)` for all `p > 1` (`(a/3)^m ≤ M_m^{(a)}(2)`),
   (b) linear Shannon entropy blowup `m * log(a / 4) ≤ H_m^{(a)}`,
   (c) uniform `p = 3 / 4` exponential collapse `M_m^{(a)}(3 / 4) ≤ (99 / 100)^m → 0`,
   (d) finitary mutual singularity `ν_∞^{(a)} ⊥ Haar(ℤ_a)`: `𝔼[h_m^{(a)}] = 1` and
       `ℙ(h_m^{(a)} ≥ ε) ≤ ε^{-(3/4)} (99 / 100)^m` for all `ε > 0`, with explicit vanishing-Haar sets `S_m`
       carrying `ν_m^{(a)}(S_m) ≥ 1 - (99 / 100)^m → 1`! -/
theorem syracuse_prime_modulus_spectral_gap_and_singularity_master :
    -- (1) Universal all-m doubly-stochastic spectral gap & geometric convergence
    (∀ (m : ℕ), 5 ≤ m → ∀ (hm6 : Nat.Coprime m 6),
      letI : NeZero m := neZero_of_coprime6 hm6
      (∀ y : ZMod m, syrOp m (fun _ => 1) y = 1) ∧
      (∀ x : ZMod m, syrAdj m (fun _ => 1) x = 1) ∧
      0 < syrTwoStepRate m ∧ syrTwoStepRate m < 1 ∧
      (∀ f : ZMod m → ℝ, ∑ z : ZMod m, f z = 0 →
        l2NormSq m (syrOp m (syrOp m f)) ≤ (syrTwoStepRate m) ^ 2 * l2NormSq m f) ∧
      (∀ (k : ℕ) (f : ZMod m → ℝ),
        l2Norm m (fun z => syrOpIter m k f z - meanVal m f) ≤
          (syrTwoStepRate m) ^ (k / 2) * l2Norm m (fun z => f z - meanVal m f))) ∧
    -- (2) Certified sharp spectral gaps at m = 5 (< 3/5) and m = 7 (< 7/10)
    ((∀ f : ZMod 5 → ℝ, ∑ z : ZMod 5, f z = 0 →
        l2Norm 5 (syrOp 5 (syrOp 5 f)) ≤ (3 / 5 : ℝ) * l2Norm 5 f) ∧
     (∀ f : ZMod 7 → ℝ, ∑ z : ZMod 7, f z = 0 →
        l2Norm 7 (syrOp 7 (syrOp 7 f)) ≤ (7 / 10 : ℝ) * l2Norm 7 f)) ∧
    -- (3) Exact Geom(1/2)^k pushforward, exponential TV mixing, & 4.82x-past-Terras equidistribution
    ((∀ (m : ℕ), 5 ≤ m → ∀ (hm6 : Nat.Coprime m 6),
        letI : NeZero m := neZero_of_coprime6 hm6
        (∀ (k : ℕ) (n₀ y : ZMod m),
          syrProcessLaw (List.replicate k 1) (fun vs => syrModOrbit m vs n₀ = y) =
            modSyrDist m k n₀ y) ∧
        (∀ (k : ℕ) (n₀ : ZMod m),
          modTV m (modSyrDist m k n₀) (modUnif m) ≤
            (Real.sqrt (m : ℝ) / 2) * (syrTwoStepRate m) ^ (k / 2)) ∧
        (∀ {A : ℕ}, 1 ≤ A → ∀ {c₁ c₂ : ℝ}, 0 < c₁ → c₁ ≤ c₂ → c₂ < 1 / Real.log (4 / 3 : ℝ) →
          ∃ K : ℝ, 0 < K ∧ ∀ {X t : ℕ}, 2 ≤ X →
            c₁ * Real.log (X : ℝ) ≤ (t : ℝ) → (t : ℝ) ≤ c₂ * Real.log (X : ℝ) →
            modTV m (fun y => probOddIcc X (fun N => (syracuseIter t N : ZMod m) = y)) (modUnif m) ≤
              K * (Real.log (X : ℝ)) ^ (-(A : ℝ))))) ∧
    -- (4) Exact a = 4 phase transition: a = 3 subcriticality vs ALL odd a ≥ 5 mutual singularity
    ((aGrowthRate 3 2 = 1 ∧ ∀ p : ℝ, 1 < p → p < 2 → aGrowthRate 3 p < 1) ∧
     (∀ (a : ℕ) (ha5 : 5 ≤ a), Odd a → ∀ (m : ℕ),
        letI : NeZero (a ^ m) := neZero_pow_of_ge_three (by omega) m
        aHaarAvg a m (aSyrDensity a m) = 1 ∧
        (∀ p : ℝ, 1 < p → 1 < aGrowthRate a p ∧ (aGrowthRate a p) ^ m ≤ aMoment a m p) ∧
        ((a : ℝ) / 3) ^ m ≤ aMoment a m 2 ∧
        (m : ℝ) * Real.log ((a : ℝ) / 4) ≤ aEntropy a m ∧
        aMoment a m (3 / 4 : ℝ) ≤ (99 / 100 : ℝ) ^ m ∧
        (∀ ε : ℝ, 0 < ε →
          aHaarProb a m (fun y => ε ≤ aSyrDensity a m y) ≤
            ε ^ (-(3 / 4 : ℝ)) * (99 / 100 : ℝ) ^ m) ∧
        aHaarProb a m (fun y => (99 / 100 : ℝ) ^ m ≤ aSyrDensity a m y) ≤
          (99 / 100 : ℝ) ^ ((m : ℝ) / 4) ∧
        1 - (99 / 100 : ℝ) ^ m ≤
          aHaarAvg a m (fun y => if (99 / 100 : ℝ) ^ m ≤ aSyrDensity a m y then aSyrDensity a m y else 0))) := by
  refine ⟨?_, ⟨fun _ hf => syrOp_twoStep_five_lt_three_fifths hf,
      fun _ hf => syrOp_twoStep_seven_lt_seven_tenths hf⟩, ?_, ?_⟩
  · intro m hm5 hm6
    have : NeZero m := neZero_of_coprime6 hm6
    exact ⟨fun y => syrOp_const hm6 1 y, fun x => syrAdj_const hm6 1 x,
      syrTwoStepRate_pos hm5 hm6, syrTwoStepRate_lt_one hm5 hm6,
      fun _ hf => syrOp_twoStep_l2NormSq_universal hm5 hm6 hf,
      fun k f => syrOpIter_l2_geom_decay hm5 hm6 k f⟩
  · intro m hm5 hm6
    have : NeZero m := neZero_of_coprime6 hm6
    exact ⟨fun k n₀ y => syrProcessLaw_replicate_eq_modSyrDist hm6 k n₀ y,
      fun k n₀ => modSyrDist_tv_spectral_decay hm5 hm6 k n₀,
      fun {A} hA {c₁ c₂} hc₁ hc₁₂ hc₂ =>
        probOddIcc_syrIter_mod_tv_superpoly A hA hm6 hc₁ hc₁₂ hc₂⟩
  · refine ⟨⟨aGrowthRate_three_at_two, fun _ hp1 hp2 => aGrowthRate_three_lt_one hp1 hp2⟩, ?_⟩
    intro a ha5 haOdd m
    have : NeZero (a ^ m) := neZero_pow_of_ge_three (by omega) m
    obtain ⟨hmass, hhaar, hnu⟩ := aSyrDensity_finitary_mutual_singularity ha5 haOdd m
    exact ⟨hmass,
      fun p hp1 => ⟨one_lt_aGrowthRate_of_ge_five ha5 hp1,
        aMoment_ge_aGrowthRate_pow (by omega) haOdd m (le_of_lt hp1)⟩,
      aMoment_two_ge_div_three_pow (by omega) haOdd m,
      aEntropy_ge_mul_log_div_four (by omega) haOdd m,
      aMoment_three_fourths_le_pow ha5 haOdd m,
      fun _ hε => aHaarProb_density_ge_le ha5 haOdd m hε,
      hhaar, hnu⟩

end MasterCapstone

end SyracusePrimeModulusSpectralGapAndSingularity
