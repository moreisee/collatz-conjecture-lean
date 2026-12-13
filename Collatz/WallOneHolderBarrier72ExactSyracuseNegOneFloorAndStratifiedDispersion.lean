module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
# Wall 1 — Universal Hölder Barrier `#72`, Exact Constructive Syracuse `x = -1` `L^∞` Floor,
# `s > 2` Exponential Blowup (`Λ_s = 3^{s-1}/(2^s - 1)`), & `h`-Stratified Martingale Decomposition (`[OB1]`)

100% pure real-valued Wall-1 theory (no `Collatz/` dependencies, no finite lookup tables):
- **Section 0**: Projective `3`-adic density trees, child ratios `r_d`, local dispersions `g_α, g_2`,
  and the completely self-contained constructive Tao `TRUE` Syracuse density operator
  `syrDensity : ∀ L, ZMod (3^L) → ℝ` via the closed-form `U_L(y) = 4y + 1` geometric series.
- **Section 1**: Constructive verification that `syrDensity` is an exact projective `3`-adic
  martingale (`IsProjectiveDensity3 syrDensity`), exact support characterization
  `∀ L ≥ 1, syrDensity L u > 0 ↔ u.val % 3 ≠ 0` (proving NO `(3, 0, 0)` splits ever occur for
  `L ≥ 1`), and exact fixed-point growth `syrDensity L (-1) ≥ (3/2)^L` with strict child ratio
  `childRatio3 syrDensity L (-1) 2 > 3/2` for all `L ≥ 1` (and exact `L = 1, 2` values
  `syrDensity 1 (-1) = 2`, `syrDensity 2 (-1) = 22/7`, `r_2(-1) = 11/7 > 3/2`).
- **Section 2 (Universal Two-Sided Hölder Barrier `#72`)**:
  - *Left pinch (`1 ≤ q < 4`, i.e., `s = 3p/2 > 2`)*: exact `L^s` super-multiplicativity
    `E_λ[syrDensity_{L+1}^s] ≥ (3^{s-1} / (2^s - 1)) · E_λ[syrDensity_L^s]` (`∀ s ≥ 1`), exact
    `L^2`-criticality `3^{2-1}/(2^2 - 1) = 1`, and strict exponential blowup `3^{s-1}/(2^s - 1) > 1`
    for EVERY `s > 2` (blowing up `‖h_L^{3/2}‖_p → ∞` exponentially for all `1 < q < 4`, plus
    `q = 1`: `h_L(-1)^{3/2} ≥ (3/2)^{3L/2}`);
  - *Right endpoint (`q = ∞`, `p = 1`)*: universal `3`-child Jensen lower bound for `r_{d_0} ≥ t_0 ∈ [1, 3]`
    yielding the unconditional `x = -1` floor `g_{3/2}(r_L(-1)) > (√6 + √3)/4 - 1 > 9/200` and
    `g_2(r_L(-1)) > 1/8` for EVERY `L ≥ 1`, so `H_L(1, ∞) > 9/200` NEVER decays;
  - *Escape comparison*: formal critical bulk exponent `β_c(α) = 2 / (2 - α)` (`β_c(1) = 2` vs
    `β_c(3/2) = 4`), proving Wave 44's `shellL2`-linked KL reduction escapes both the `q = ∞`
    spike floor and the `s > 2` exponential blowup.
- **Section 3**: Exact 4-band `h`-stratified martingale decomposition (`0 | (0, a] | (a, b] | > b`)
  for `1`, `E_λ[g_α]`, `E_λ[g_2]`, and `Δ_L^{(α)}`, with zero-band vanishing, Markov tail cap
  `prob(> b) ≤ 1/b`, and exact band-amplification inequalities.
- **Section 4**: Mandatory sharp calibrations: 4-band spike-dominance witness (`12.5%` of states
  carrying `250/261 > 94%` of `Δ_L^{(3/2)}` alongside `O(L^{-2})` bulk decay across all positive
  bands) and explicit `s = 2, 3` & `L = 1, 2` exact Syracuse numerical calibrations (`h_2(-1) = 22/7`).
- **Section 5**: Unified Wave 45 Grand Master Capstone.
-/

@[expose] public section

namespace WallOneHolderBarrier72ExactSyracuseNegOneFloorAndStratifiedDispersion

open Finset BigOperators

-- =================================================================================================
-- SECTION 0: `3`-Adic Martingale Primitives & Exact Constructive Tao Syracuse Density Operator
-- =================================================================================================

/-- Canonical `3`-adic child lift `(y, d) ↦ y + d · 3^L` in `ZMod (3^(L+1))`. -/
def child3 (L : ℕ) (y : ZMod (3 ^ L)) (d : Fin 3) : ZMod (3 ^ (L + 1)) :=
  ((y.val + d.val * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))

/-- A projective `3`-adic density martingale `h_L : ZMod (3^L) → ℝ`. -/
def IsProjectiveDensity3 (h : ∀ L : ℕ, ZMod (3 ^ L) → ℝ) : Prop :=
  (∀ L x, 0 ≤ h L x) ∧
  h 0 0 = 1 ∧
  (∀ L y, (1 / (3 : ℝ)) * ∑ d : Fin 3, h (L + 1) (child3 L y d) = h L y)

/-- Uniform average `E_λ[f] = (1/|α|) ∑_x f(x)` on a finite space. -/
noncomputable def uniformMean {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (1 / (Fintype.card α : ℝ)) * ∑ x, f x

/-- Normalized child split `r_d = h_{L+1}(y + d · 3^L) / h_L(y)` (`1` when `h_L(y) = 0`). -/
noncomputable def childRatio3 (h : ∀ L : ℕ, ZMod (3 ^ L) → ℝ)
    (L : ℕ) (y : ZMod (3 ^ L)) (d : Fin 3) : ℝ :=
  if h L y = 0 then 1 else h (L + 1) (child3 L y d) / h L y

/-- Local `a`-th power `3`-child dispersion `g_a(r) = (1/3) ∑_d r_d^a - 1`. -/
noncomputable def childDisp3 (a : ℝ) (r : Fin 3 → ℝ) : ℝ :=
  (1 / (3 : ℝ)) * (∑ d : Fin 3, (r d) ^ a) - 1

/-- Local `L^2` `3`-child dispersion `g_2(r) = (1/3) ∑_d r_d^2 - 1`. -/
noncomputable def childDisp3Two (r : Fin 3 → ℝ) : ℝ :=
  (1 / (3 : ℝ)) * (∑ d : Fin 3, (r d) ^ 2) - 1

/-- Density `a`-th moment `E_λ[h_L^a]`. -/
noncomputable def densityMoment3 (a : ℝ) (h : ∀ L : ℕ, ZMod (3 ^ L) → ℝ) (L : ℕ) : ℝ :=
  uniformMean (fun x : ZMod (3 ^ L) => (h L x) ^ a)

/-- Martingale `a`-th moment increment `Δ_L^{(a)} = E_λ[h_{L+1}^a] - E_λ[h_L^a]`. -/
noncomputable def martingaleIncr3 (a : ℝ) (h : ∀ L : ℕ, ZMod (3 ^ L) → ℝ) (L : ℕ) : ℝ :=
  densityMoment3 a h (L + 1) - densityMoment3 a h L

/-- The `3`-adic affine map `U_L(y) = 4y + 1` on `ZMod (3^L)`. -/
def syrAffineU (L : ℕ) (y : ZMod (3 ^ L)) : ZMod (3 ^ L) :=
  4 * y + 1

/-- Closed-form `4^{-j}` geometric-series resolvent `F_L(h)(y)` satisfying
`F_L(h)(y) = h(y) + (1/4) F_L(h)(4y + 1)` on `ZMod (3^L)`. -/
noncomputable def syrF (L : ℕ) (h : ZMod (3 ^ L) → ℝ) (y : ZMod (3 ^ L)) : ℝ :=
  (1 - (1 / 4 : ℝ) ^ (3 ^ L))⁻¹ *
    ∑ j ∈ Finset.range (3 ^ L), (1 / 4 : ℝ) ^ j * h ((syrAffineU L)^[j] y)

/-- One exact Tao `TRUE` (`p = 1/2, v_min = 1`) Syracuse density transfer step
`ZMod (3^L) → ZMod (3^(L+1))`. -/
noncomputable def syrStep (L : ℕ) (h : ZMod (3 ^ L) → ℝ) (u : ZMod (3 ^ (L + 1))) : ℝ :=
  let k : ZMod (3 ^ L) := ((u.val / 3 : ℕ) : ZMod (3 ^ L))
  if u.val % 3 = 0 then 0
  else if u.val % 3 = 1 then (3 / 4 : ℝ) * syrF L h (4 * k + 1)
  else (3 / 2 : ℝ) * syrF L h (2 * k + 1)

/-- Exact constructive Tao `TRUE` Syracuse density tower `syrDensity L : ZMod (3^L) → ℝ`. -/
noncomputable def syrDensity : ∀ L : ℕ, ZMod (3 ^ L) → ℝ
  | 0 => fun _ => 1
  | L + 1 => syrStep L (syrDensity L)

/-- The exact `L = 1` Tao/Krasikov–Lagarias `L^s` growth factor `Λ_s = 3^{s-1} / (2^s - 1)`. -/
noncomputable def syrLambdaFactor (s : ℝ) : ℝ :=
  (3 : ℝ) ^ (s - 1) / ((2 : ℝ) ^ s - 1)

/-- Critical bulk decay exponent `β_c(a) = 2 / (2 - a)` for Wave 44's `shellL2`-bulk reduction. -/
noncomputable def criticalBulkExp (a : ℝ) : ℝ :=
  2 / (2 - a)

/-- `4`-band stratification index (`0`, `(0, a]`, `(a, b]`, `> b`) of a nonnegative density value `v`. -/
noncomputable def hBand (a b v : ℝ) : Fin 4 :=
  if v ≤ 0 then 0 else if v ≤ a then 1 else if v ≤ b then 2 else 3

/-- Band indicator average `E_λ[1_{band = i} · f]` on any finite probability space. -/
noncomputable def bandAvg {α : Type*} [Fintype α] (h : α → ℝ) (a b : ℝ) (i : Fin 4)
    (f : α → ℝ) : ℝ :=
  uniformMean (fun y : α => if hBand a b (h y) = i then f y else 0)

-- Basic elementary helpers

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)

private lemma zmod_three_pow_zero_eq_zero (x : ZMod (3 ^ 0)) : x = 0 := by
  have h : x.val < 1 := by simpa [pow_zero] using ZMod.val_lt x
  have hv : x.val = 0 := by omega
  rw [← ZMod.natCast_zmod_val x, hv]
  exact Nat.cast_zero

private lemma child3_val (L : ℕ) (y : ZMod (3 ^ L)) (d : Fin 3) :
    (child3 L y d).val = y.val + d.val * 3 ^ L := by
  have hy : y.val < 3 ^ L := ZMod.val_lt y
  have hd : d.val + 1 ≤ 3 := d.isLt
  have hlt : y.val + d.val * 3 ^ L < 3 ^ (L + 1) := by
    calc
      y.val + d.val * 3 ^ L < 3 ^ L + d.val * 3 ^ L := Nat.add_lt_add_right hy _
      _ = (d.val + 1) * 3 ^ L := by ring
      _ ≤ 3 * 3 ^ L := Nat.mul_le_mul_right _ hd
      _ = 3 ^ (L + 1) := by rw [← pow_succ']
  unfold child3
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

private lemma child3_bijective (L : ℕ) :
    Function.Bijective (fun p : ZMod (3 ^ L) × Fin 3 => child3 L p.1 p.2) := by
  have hpow : 0 < 3 ^ L := pow_pos (by norm_num) L
  have hinj : Function.Injective (fun p : ZMod (3 ^ L) × Fin 3 => child3 L p.1 p.2) := by
    intro ⟨y1, d1⟩ ⟨y2, d2⟩ heq
    have hnat : y1.val + d1.val * 3 ^ L = y2.val + d2.val * 3 ^ L := by
      rw [← child3_val L y1 d1, ← child3_val L y2 d2]
      exact congrArg ZMod.val heq
    have hmod : y1.val = y2.val := by
      have h1 : (y1.val + d1.val * 3 ^ L) % 3 ^ L = y1.val := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (ZMod.val_lt y1)]
      have h2 : (y2.val + d2.val * 3 ^ L) % 3 ^ L = y2.val := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (ZMod.val_lt y2)]
      rw [← h1, ← h2, hnat]
    have hd_eq : d1.val = d2.val := Nat.eq_of_mul_eq_mul_right hpow (by omega)
    have hy_eq : y1 = y2 := by
      rw [← ZMod.natCast_zmod_val y1, ← ZMod.natCast_zmod_val y2, hmod]
    exact Prod.ext hy_eq (Fin.ext hd_eq)
  have hcard : Fintype.card (ZMod (3 ^ L) × Fin 3) = Fintype.card (ZMod (3 ^ (L + 1))) := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Fintype.card_fin, pow_succ]
  exact ⟨hinj, ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩).2⟩

/-- Bijection `(k, r) ↦ 3 k + r` from `ZMod (3^L) × Fin 3` to `ZMod (3^(L+1))`. -/
private def splitMod3 (L : ℕ) (p : ZMod (3 ^ L) × Fin 3) : ZMod (3 ^ (L + 1)) :=
  ((3 * p.1.val + p.2.val : ℕ) : ZMod (3 ^ (L + 1)))

private lemma splitMod3_val (L : ℕ) (k : ZMod (3 ^ L)) (r : Fin 3) :
    (splitMod3 L (k, r)).val = 3 * k.val + r.val := by
  have hk : k.val < 3 ^ L := ZMod.val_lt k
  have hr : r.val < 3 := r.isLt
  have hlt : 3 * k.val + r.val < 3 ^ (L + 1) := by
    have : 3 ^ (L + 1) = 3 * 3 ^ L := by rw [pow_succ']
    omega
  unfold splitMod3
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

private lemma splitMod3_bijective (L : ℕ) : Function.Bijective (splitMod3 L) := by
  have hinj : Function.Injective (splitMod3 L) := by
    intro ⟨k1, r1⟩ ⟨k2, r2⟩ heq
    have hnat : 3 * k1.val + r1.val = 3 * k2.val + r2.val := by
      rw [← splitMod3_val L k1 r1, ← splitMod3_val L k2 r2]
      exact congrArg ZMod.val heq
    have hr1 : r1.val < 3 := r1.isLt
    have hr2 : r2.val < 3 := r2.isLt
    have hk_eq : k1.val = k2.val := by omega
    have hr_eq : r1.val = r2.val := by omega
    exact Prod.ext (by rw [← ZMod.natCast_zmod_val k1, ← ZMod.natCast_zmod_val k2, hk_eq])
      (Fin.ext hr_eq)
  have hcard : Fintype.card (ZMod (3 ^ L) × Fin 3) = Fintype.card (ZMod (3 ^ (L + 1))) := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Fintype.card_fin, pow_succ]
  exact ⟨hinj, ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩).2⟩

/-- Universal `3`-adic affine fiber-sum identity: for `a` coprime to `3`, summing over the
`3`-element fiber `child3 L z d` after `x ↦ a x + c` permutes the fiber over `a z + c`. -/
private lemma sum_child3_affine_fiber (L a c : ℕ) (ha : a % 3 = 1 ∨ a % 3 = 2)
    (z : ZMod (3 ^ L)) (f : ZMod (3 ^ (L + 1)) → ℝ) :
    ∑ d : Fin 3, f ((a : ZMod (3 ^ (L + 1))) * child3 L z d + (c : ZMod (3 ^ (L + 1)))) =
      ∑ d' : Fin 3, f (child3 L ((a : ZMod (3 ^ L)) * z + (c : ZMod (3 ^ L))) d') := by
  set Q : ℕ := (a * z.val + c) / 3 ^ L
  set R : ℕ := (a * z.val + c) % 3 ^ L
  have hR_eq : ((a : ZMod (3 ^ L)) * z + (c : ZMod (3 ^ L))).val = R := by
    have hcast : ((a * z.val + c : ℕ) : ZMod (3 ^ L)) =
        (a : ZMod (3 ^ L)) * z + (c : ZMod (3 ^ L)) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [← hcast, ZMod.val_natCast]
  let φ : Fin 3 → Fin 3 := fun d => ⟨(Q + a * d.val) % 3, Nat.mod_lt _ (by norm_num)⟩
  have hφ_inj : Function.Injective φ := by
    intro d1 d2 h
    have hval : (Q + a * d1.val) % 3 = (Q + a * d2.val) % 3 := congrArg Fin.val h
    rcases fin3_cases d1 with rfl | rfl | rfl <;>
      rcases fin3_cases d2 with rfl | rfl | rfl <;>
      rcases ha with ha1 | ha2 <;> first | rfl | omega
  have hφ_bij : Function.Bijective φ := Finite.injective_iff_bijective.mp hφ_inj
  have hmatch : ∀ d : Fin 3,
      (a : ZMod (3 ^ (L + 1))) * child3 L z d + (c : ZMod (3 ^ (L + 1))) =
        child3 L ((a : ZMod (3 ^ L)) * z + (c : ZMod (3 ^ L))) (φ d) := by
    intro d
    unfold child3
    rw [hR_eq]
    have hdiv : a * z.val + c = R + Q * 3 ^ L := by
      dsimp only [Q, R]
      have := Nat.div_add_mod (a * z.val + c) (3 ^ L)
      linarith
    set m : ℕ := Q + a * d.val
    have hmod3 : m = m % 3 + 3 * (m / 3) := by omega
    have hnat : a * (z.val + d.val * 3 ^ L) + c =
        (R + (m % 3) * 3 ^ L) + 3 ^ (L + 1) * (m / 3) := by
      have h3p : 3 ^ (L + 1) = 3 * 3 ^ L := by rw [pow_succ']
      calc
        a * (z.val + d.val * 3 ^ L) + c
            = (a * z.val + c) + a * d.val * 3 ^ L := by ring
        _ = R + m * 3 ^ L := by rw [hdiv]; dsimp only [m]; ring
        _ = R + (m % 3 + 3 * (m / 3)) * 3 ^ L := by rw [← hmod3]
        _ = (R + (m % 3) * 3 ^ L) + (3 * 3 ^ L) * (m / 3) := by ring
        _ = _ := by rw [← h3p]
    have hlhs : (a : ZMod (3 ^ (L + 1))) * ((z.val + d.val * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1))) +
        (c : ZMod (3 ^ (L + 1))) =
        ((a * (z.val + d.val * 3 ^ L) + c : ℕ) : ZMod (3 ^ (L + 1))) := by
      push_cast; rfl
    rw [hlhs, hnat]
    push_cast
    have hzero : (3 : ZMod (3 ^ (L + 1))) ^ (L + 1) = 0 := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (3 ^ (L + 1))
    rw [hzero, zero_mul, add_zero]
  simp_rw [hmatch]
  exact Fintype.sum_bijective φ hφ_bij _ _ (fun _ => rfl)

/-- Lifting-the-exponent lemma: `3^(L+1) ∣ (4^(3^L) - 1)` for all `L : ℕ`. -/
private lemma three_pow_succ_dvd_four_pow_three_pow_sub_one (L : ℕ) :
    3 ^ (L + 1) ∣ 4 ^ (3 ^ L) - 1 := by
  induction L with
  | zero => norm_num
  | succ L ih =>
    rcases ih with ⟨m, hm⟩
    have h1 : 1 ≤ 4 ^ (3 ^ L) := Nat.one_le_pow _ _ (by norm_num)
    have heq : 4 ^ (3 ^ L) = 1 + 3 ^ (L + 1) * m := by omega
    have hcube : 4 ^ (3 ^ (L + 1)) = (4 ^ (3 ^ L)) ^ 3 := by
      rw [← pow_mul, mul_comm, pow_succ']
    rw [hcube, heq]
    refine ⟨m + 3 ^ (L + 1) * m ^ 2 + 3 ^ (2 * L + 1) * m ^ 3, ?_⟩
    have hpow1 : 3 ^ (L + 2) = 3 * 3 ^ (L + 1) := by rw [pow_succ']
    have hpow2 : 3 ^ (L + 2) * 3 ^ (L + 1) = 3 * (3 ^ (L + 1)) ^ 2 := by
      rw [hpow1]; ring
    have hpow3 : 3 ^ (L + 2) * 3 ^ (2 * L + 1) = (3 ^ (L + 1)) ^ 3 := by
      rw [← pow_add, ← pow_mul]; congr 1; omega
    have hexp : (1 + 3 ^ (L + 1) * m) ^ 3 - 1 =
        3 * 3 ^ (L + 1) * m + 3 * (3 ^ (L + 1)) ^ 2 * m ^ 2 + (3 ^ (L + 1)) ^ 3 * m ^ 3 := by
      have : (1 + 3 ^ (L + 1) * m) ^ 3 =
          1 + (3 * 3 ^ (L + 1) * m + 3 * (3 ^ (L + 1)) ^ 2 * m ^ 2 + (3 ^ (L + 1)) ^ 3 * m ^ 3) := by
        ring
      omega
    rw [hexp, ← hpow1, mul_add, mul_add]
    have t2 : 3 ^ (L + 2) * (3 ^ (L + 1) * m ^ 2) = 3 * (3 ^ (L + 1)) ^ 2 * m ^ 2 := by
      rw [← mul_assoc, hpow2]
    have t3 : 3 ^ (L + 2) * (3 ^ (2 * L + 1) * m ^ 3) = (3 ^ (L + 1)) ^ 3 * m ^ 3 := by
      rw [← mul_assoc, hpow3]
    rw [t2, t3]

private lemma syrAffineU_iter_nat (n y : ℕ) :
    3 * ((fun z => 4 * z + 1)^[n] y) + 1 = 4 ^ n * (3 * y + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    linarith

private lemma syrAffineU_iter_cast (L n : ℕ) (y : ZMod (3 ^ L)) :
    (syrAffineU L)^[n] y = (((fun z => 4 * z + 1)^[n] y.val : ℕ) : ZMod (3 ^ L)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    unfold syrAffineU; push_cast; rfl

private lemma syrAffineU_period (L : ℕ) (y : ZMod (3 ^ L)) :
    (syrAffineU L)^[3 ^ L] y = y := by
  rw [syrAffineU_iter_cast]
  have hiter := syrAffineU_iter_nat (3 ^ L) y.val
  rcases three_pow_succ_dvd_four_pow_three_pow_sub_one L with ⟨m, hm⟩
  have h1 : 1 ≤ 4 ^ (3 ^ L) := Nat.one_le_pow _ _ (by norm_num)
  have h4 : 4 ^ (3 ^ L) = 1 + 3 ^ (L + 1) * m := by omega
  rw [h4] at hiter
  have h3pow : 3 ^ (L + 1) = 3 * 3 ^ L := by rw [pow_succ']
  rw [h3pow] at hiter
  have hnat : (fun z => 4 * z + 1)^[3 ^ L] y.val = y.val + 3 ^ L * (m * (3 * y.val + 1)) := by
    have hmul : 3 * ((fun z => 4 * z + 1)^[3 ^ L] y.val) =
        3 * (y.val + 3 ^ L * (m * (3 * y.val + 1))) := by linarith
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) hmul
  rw [hnat]; push_cast
  have hzero : (3 : ZMod (3 ^ L)) ^ L = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (3 ^ L)
  rw [hzero, zero_mul, add_zero, ZMod.natCast_zmod_val]

private lemma affine_zmod_bijective (L a : ℕ) (hcop : Nat.Coprime a (3 ^ L)) (c : ZMod (3 ^ L)) :
    Function.Bijective (fun y : ZMod (3 ^ L) => (a : ZMod (3 ^ L)) * y + c) := by
  let u : (ZMod (3 ^ L))ˣ := ZMod.unitOfCoprime a hcop
  have hu : (u : ZMod (3 ^ L)) = (a : ZMod (3 ^ L)) := ZMod.coe_unitOfCoprime a hcop
  have hinj : Function.Injective (fun y : ZMod (3 ^ L) => (a : ZMod (3 ^ L)) * y + c) := by
    intro y1 y2 heq
    have h1 : (a : ZMod (3 ^ L)) * y1 = (a : ZMod (3 ^ L)) * y2 := add_right_cancel heq
    rw [← hu] at h1
    have h2 := congrArg (fun z => ((u⁻¹ : (ZMod (3 ^ L))ˣ) : ZMod (3 ^ L)) * z) h1
    rw [← mul_assoc, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_mul, one_mul] at h2
    exact h2
  exact Finite.injective_iff_bijective.mp hinj

-- =================================================================================================
-- SECTION 1: Constructive Verification of `syrDensity` — Martingale, Support, & `x = -1` Growth
-- =================================================================================================

private lemma syrF_functional_eq (L : ℕ) (h : ZMod (3 ^ L) → ℝ) (y : ZMod (3 ^ L)) :
    syrF L h y = h y + (1 / 4 : ℝ) * syrF L h (syrAffineU L y) := by
  let M : ℕ := 3 ^ L
  have hM_pos : 0 < M := pow_pos (by norm_num) L
  have hqM_lt : (1 / 4 : ℝ) ^ M < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hM_pos.ne'
  have hden_ne : (1 - (1 / 4 : ℝ) ^ M) ≠ 0 := by linarith
  have hshift :
      (1 / 4 : ℝ) * ∑ j ∈ Finset.range M, (1 / 4 : ℝ) ^ j * h ((syrAffineU L)^[j] (syrAffineU L y)) =
        (∑ j ∈ Finset.range M, (1 / 4 : ℝ) ^ j * h ((syrAffineU L)^[j] y)) -
          (1 - (1 / 4 : ℝ) ^ M) * h y := by
    have h1 : ∀ j : ℕ, (syrAffineU L)^[j] (syrAffineU L y) = (syrAffineU L)^[j + 1] y := fun j =>
      (Function.iterate_succ_apply (syrAffineU L) j y).symm
    simp_rw [h1, Finset.mul_sum]
    have h2 : ∑ j ∈ Finset.range M, (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ j * h ((syrAffineU L)^[j + 1] y)) =
        ∑ j ∈ Finset.range M, (1 / 4 : ℝ) ^ (j + 1) * h ((syrAffineU L)^[j + 1] y) := by
      refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']; ring
    rw [h2]
    have hsplit_top := Finset.sum_range_succ (fun j => (1 / 4 : ℝ) ^ j * h ((syrAffineU L)^[j] y)) M
    have hsplit_bot := Finset.sum_range_succ' (fun j => (1 / 4 : ℝ) ^ j * h ((syrAffineU L)^[j] y)) M
    rw [syrAffineU_period L y] at hsplit_top
    simp only [pow_zero, one_mul, Function.iterate_zero_apply] at hsplit_bot
    linarith
  unfold syrF
  have hrew : (1 / 4 : ℝ) * ((1 - (1 / 4 : ℝ) ^ M)⁻¹ *
      ∑ j ∈ Finset.range M, (1 / 4 : ℝ) ^ j * h ((syrAffineU L)^[j] (syrAffineU L y))) =
      (1 - (1 / 4 : ℝ) ^ M)⁻¹ * ((1 / 4 : ℝ) *
      ∑ j ∈ Finset.range M, (1 / 4 : ℝ) ^ j * h ((syrAffineU L)^[j] (syrAffineU L y))) := by
    ring
  change (1 - (1 / 4 : ℝ) ^ M)⁻¹ *
      ∑ j ∈ Finset.range M, (1 / 4 : ℝ) ^ j * h ((syrAffineU L)^[j] y) =
    h y + (1 / 4 : ℝ) * ((1 - (1 / 4 : ℝ) ^ M)⁻¹ *
      ∑ j ∈ Finset.range M, (1 / 4 : ℝ) ^ j * h ((syrAffineU L)^[j] (syrAffineU L y)))
  rw [hrew, hshift]
  field_simp [hden_ne]
  ring

private lemma syrF_unique_zero (L : ℕ) (G : ZMod (3 ^ L) → ℝ)
    (hG : ∀ y, G y = (1 / 4 : ℝ) * G (syrAffineU L y)) : ∀ y, G y = 0 := by
  have hiter : ∀ n y, G y = (1 / 4 : ℝ) ^ n * G ((syrAffineU L)^[n] y) := by
    intro n
    induction n with
    | zero => intro y; simp
    | succ n ih =>
      intro y
      rw [ih y, hG ((syrAffineU L)^[n] y), ← Function.iterate_succ_apply' (syrAffineU L) n y,
        pow_succ']
      ring
  intro y
  have hper := hiter (3 ^ L) y
  rw [syrAffineU_period L y] at hper
  have hlt : (1 / 4 : ℝ) ^ (3 ^ L) < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (pow_pos (by norm_num) L).ne'
  nlinarith

private lemma syrF_nonneg (L : ℕ) (h : ZMod (3 ^ L) → ℝ) (hh : ∀ y, 0 ≤ h y) (y : ZMod (3 ^ L)) :
    0 ≤ syrF L h y := by
  unfold syrF
  have hlt : (1 / 4 : ℝ) ^ (3 ^ L) < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (pow_pos (by norm_num) L).ne'
  refine mul_nonneg (inv_nonneg.mpr (by linarith)) ?_
  exact Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hh _)

private lemma sum_syrF_child3 (L : ℕ) (h : ZMod (3 ^ (L + 1)) → ℝ) (h0 : ZMod (3 ^ L) → ℝ)
    (havg : ∀ y : ZMod (3 ^ L), ∑ d : Fin 3, h (child3 L y d) = 3 * h0 y) (y : ZMod (3 ^ L)) :
    ∑ d : Fin 3, syrF (L + 1) h (child3 L y d) = 3 * syrF L h0 y := by
  let G : ZMod (3 ^ L) → ℝ := fun z =>
    (∑ d : Fin 3, syrF (L + 1) h (child3 L z d)) - 3 * syrF L h0 z
  suffices G y = 0 by dsimp only [G] at this; linarith
  refine syrF_unique_zero L G (fun z => ?_) y
  dsimp only [G]
  have hfe1 : ∑ d : Fin 3, syrF (L + 1) h (child3 L z d) =
      (∑ d : Fin 3, h (child3 L z d)) +
      (1 / 4 : ℝ) * ∑ d : Fin 3, syrF (L + 1) h (syrAffineU (L + 1) (child3 L z d)) := by
    have hpt : ∀ d : Fin 3,
        syrF (L + 1) h (child3 L z d) =
          h (child3 L z d) + (1 / 4 : ℝ) * syrF (L + 1) h (syrAffineU (L + 1) (child3 L z d)) :=
      fun d => syrF_functional_eq (L + 1) h (child3 L z d)
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hfib : ∑ d : Fin 3, syrF (L + 1) h (syrAffineU (L + 1) (child3 L z d)) =
      ∑ d : Fin 3, syrF (L + 1) h (child3 L (syrAffineU L z) d) := by
    have h4 : (4 : ℕ) % 3 = 1 := by decide
    have h := sum_child3_affine_fiber L 4 1 (Or.inl h4) z (syrF (L + 1) h)
    simpa only [syrAffineU, Nat.cast_ofNat, Nat.cast_one] using h
  have hfe0 := syrF_functional_eq L h0 z
  rw [hfe1, havg z, hfib, hfe0]
  ring

private lemma syrDensity_nonneg : ∀ L : ℕ, ∀ x : ZMod (3 ^ L), 0 ≤ syrDensity L x := by
  intro L
  induction L with
  | zero => intro _; simp [syrDensity]
  | succ L ih =>
    intro u
    change 0 ≤ syrStep L (syrDensity L) u
    unfold syrStep
    dsimp only
    split_ifs
    · exact le_refl 0
    · exact mul_nonneg (by norm_num) (syrF_nonneg L (syrDensity L) ih _)
    · exact mul_nonneg (by norm_num) (syrF_nonneg L (syrDensity L) ih _)

private lemma syrDensity_projective :
    ∀ L : ℕ, ∀ y : ZMod (3 ^ L),
      (1 / (3 : ℝ)) * ∑ d : Fin 3, syrDensity (L + 1) (child3 L y d) = syrDensity L y := by
  intro L
  induction L with
  | zero =>
    intro y
    have hy : y = 0 := zmod_three_pow_zero_eq_zero y
    subst hy
    have hF0 : syrF 0 (syrDensity 0) 0 = 4 / 3 := by
      unfold syrF syrDensity
      simp only [pow_zero, Finset.range_one, Finset.sum_singleton]
      norm_num
    have h0 : syrDensity 1 (child3 0 0 0) = 0 := by
      change syrStep 0 (syrDensity 0) (child3 0 0 0) = 0
      unfold syrStep; rw [child3_val]; simp
    have h1 : syrDensity 1 (child3 0 0 1) = 1 := by
      change syrStep 0 (syrDensity 0) (child3 0 0 1) = 1
      unfold syrStep; dsimp only; rw [child3_val]
      simp only [ZMod.val_zero, Fin.val_one, pow_zero, mul_one, zero_add, Nat.one_mod, ↓reduceIte]
      have harg2 : (4 * ((1 / 3 : ℕ) : ZMod (3 ^ 0)) + 1 : ZMod (3 ^ 0)) = 0 :=
        zmod_three_pow_zero_eq_zero _
      rw [harg2, hF0]; norm_num
    have h2 : syrDensity 1 (child3 0 0 2) = 2 := by
      change syrStep 0 (syrDensity 0) (child3 0 0 2) = 2
      unfold syrStep; dsimp only; rw [child3_val]
      simp only [ZMod.val_zero, Fin.val_two, pow_zero, mul_one, zero_add, Nat.reduceMod,
        OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
      have harg2 : (2 * ((2 / 3 : ℕ) : ZMod (3 ^ 0)) + 1 : ZMod (3 ^ 0)) = 0 :=
        zmod_three_pow_zero_eq_zero _
      rw [harg2, hF0]; norm_num
    rw [Fin.sum_univ_three, h0, h1, h2]
    simp only [syrDensity]
    norm_num
  | succ L ih =>
    intro y
    have havgL : ∀ z : ZMod (3 ^ L),
        ∑ d : Fin 3, syrDensity (L + 1) (child3 L z d) = 3 * syrDensity L z := fun z => by
      have := ih z; linarith
    -- For every d : Fin 3, (child3 (L + 1) y d).val = y.val + d * 3^(L+1)
    -- has the same mod 3 as y.val, and div 3 = child3 L (y.val / 3) d!
    let k0 : ZMod (3 ^ L) := ((y.val / 3 : ℕ) : ZMod (3 ^ L))
    have hk0_val : k0.val = y.val / 3 := by
      dsimp only [k0]
      have hylt : y.val < 3 ^ (L + 1) := ZMod.val_lt y
      have hdiv_lt : y.val / 3 < 3 ^ L := by
        have h3p : 3 ^ (L + 1) = 3 * 3 ^ L := by rw [pow_succ']
        omega
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
    have hchild_mod : ∀ d : Fin 3, (child3 (L + 1) y d).val % 3 = y.val % 3 := by
      intro d
      rw [child3_val]
      have hmul : y.val + d.val * 3 ^ (L + 1) = y.val + 3 * (d.val * 3 ^ L) := by
        congr 1; rw [pow_succ']; ring
      rw [hmul, Nat.add_mul_mod_self_left]
    have hchild_div : ∀ d : Fin 3,
        (((child3 (L + 1) y d).val / 3 : ℕ) : ZMod (3 ^ (L + 1))) = child3 L k0 d := by
      intro d
      rw [child3_val]
      unfold child3
      rw [hk0_val]
      have hmul : y.val + d.val * 3 ^ (L + 1) = y.val + 3 * (d.val * 3 ^ L) := by
        congr 1; rw [pow_succ']; ring
      rw [hmul, Nat.add_mul_div_left _ _ (by norm_num)]
    change (1 / (3 : ℝ)) * ∑ d : Fin 3, syrStep (L + 1) (syrDensity (L + 1)) (child3 (L + 1) y d) =
      syrStep L (syrDensity L) y
    unfold syrStep
    dsimp only
    simp_rw [hchild_mod, hchild_div]
    by_cases hr0 : y.val % 3 = 0
    · simp [hr0]
    · by_cases hr1 : y.val % 3 = 1
      · simp only [hr1, one_ne_zero, ↓reduceIte, ← Finset.mul_sum]
        have hfib := sum_child3_affine_fiber L 4 1 (Or.inl (by decide)) k0
          (syrF (L + 1) (syrDensity (L + 1)))
        simp only [Nat.cast_ofNat, Nat.cast_one] at hfib
        rw [hfib, sum_syrF_child3 L (syrDensity (L + 1)) (syrDensity L) havgL (4 * k0 + 1)]
        ring
      · simp only [hr0, hr1, ↓reduceIte, ← Finset.mul_sum]
        have hfib := sum_child3_affine_fiber L 2 1 (Or.inr (by decide)) k0
          (syrF (L + 1) (syrDensity (L + 1)))
        simp only [Nat.cast_ofNat, Nat.cast_one] at hfib
        rw [hfib, sum_syrF_child3 L (syrDensity (L + 1)) (syrDensity L) havgL (2 * k0 + 1)]
        ring

/-- Exact support characterization: for every `L ≥ 1`, `syrDensity L u > 0 ↔ u.val % 3 ≠ 0`. -/
private lemma syrDensity_pos_iff :
    ∀ L : ℕ, 1 ≤ L → ∀ u : ZMod (3 ^ L), 0 < syrDensity L u ↔ u.val % 3 ≠ 0 := by
  intro L hL
  induction L with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      intro u
      have hF0 : syrF 0 (syrDensity 0) 0 = 4 / 3 := by
        unfold syrF syrDensity
        simp only [pow_zero, Finset.range_one, Finset.sum_singleton]
        norm_num
      change 0 < syrStep 0 (syrDensity 0) u ↔ u.val % 3 ≠ 0
      unfold syrStep; dsimp only
      by_cases hr0 : u.val % 3 = 0
      · simp [hr0]
      · by_cases hr1 : u.val % 3 = 1
        · simp only [hr1, one_ne_zero, ↓reduceIte, ne_eq, not_false_eq_true, iff_true]
          have hz : (4 * ((u.val / 3 : ℕ) : ZMod (3 ^ 0)) + 1 : ZMod (3 ^ 0)) = 0 :=
            zmod_three_pow_zero_eq_zero _
          rw [hz, hF0]; norm_num
        · simp only [hr0, hr1, ↓reduceIte, ne_eq, not_false_eq_true, iff_true]
          have hz : (2 * ((u.val / 3 : ℕ) : ZMod (3 ^ 0)) + 1 : ZMod (3 ^ 0)) = 0 :=
            zmod_three_pow_zero_eq_zero _
          rw [hz, hF0]; norm_num
    | succ m =>
      have ih' := ih (by omega)
      have hF_pos : ∀ z : ZMod (3 ^ (m + 1)), 0 < syrF (m + 1) (syrDensity (m + 1)) z := by
        intro z
        rw [syrF_functional_eq (m + 1) (syrDensity (m + 1)) z]
        by_cases hz0 : z.val % 3 = 0
        · have hU_mod : (syrAffineU (m + 1) z).val % 3 = 1 := by
            unfold syrAffineU
            have hcast : ((4 * z.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) = 4 * z + 1 := by
              push_cast; rw [ZMod.natCast_zmod_val]
            rw [← hcast, ZMod.val_natCast]
            have h3dvd : 3 ∣ 3 ^ (m + 1) := dvd_pow_self 3 (by omega)
            rw [Nat.mod_mod_of_dvd _ h3dvd]; omega
          have hU_pos : 0 < syrDensity (m + 1) (syrAffineU (m + 1) z) :=
            (ih' (syrAffineU (m + 1) z)).mpr (by omega)
          have hFU_pos : 0 < syrF (m + 1) (syrDensity (m + 1)) (syrAffineU (m + 1) z) := by
            rw [syrF_functional_eq]
            linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)
              (syrF_nonneg (m + 1) (syrDensity (m + 1)) (syrDensity_nonneg (m + 1))
                (syrAffineU (m + 1) (syrAffineU (m + 1) z)))]
          linarith [syrDensity_nonneg (m + 1) z]
        · have hz_pos : 0 < syrDensity (m + 1) z := (ih' z).mpr hz0
          linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)
            (syrF_nonneg (m + 1) (syrDensity (m + 1)) (syrDensity_nonneg (m + 1)) (syrAffineU (m + 1) z))]
      intro u
      change 0 < syrStep (m + 1) (syrDensity (m + 1)) u ↔ u.val % 3 ≠ 0
      unfold syrStep; dsimp only
      by_cases hr0 : u.val % 3 = 0
      · simp [hr0]
      · by_cases hr1 : u.val % 3 = 1
        · simp only [hr1, one_ne_zero, ↓reduceIte, ne_eq, not_false_eq_true, iff_true]
          exact mul_pos (by norm_num) (hF_pos _)
        · simp only [hr0, hr1, ↓reduceIte, ne_eq, not_false_eq_true, iff_true]
          exact mul_pos (by norm_num) (hF_pos _)

/-- Exact `ZMod` arithmetic for `-1` under `child3` and `syrStep`. -/
private lemma neg_one_val_three_pow (L : ℕ) :
    ((-1 : ZMod (3 ^ (L + 1))).val) = 3 ^ (L + 1) - 1 := by
  have h1 : 1 ≤ 3 ^ (L + 1) := Nat.one_le_pow _ _ (by norm_num)
  have hlt : 3 ^ (L + 1) - 1 < 3 ^ (L + 1) := by omega
  have hcast : ((3 ^ (L + 1) - 1 : ℕ) : ZMod (3 ^ (L + 1))) = -1 := by
    have hadd : ((3 ^ (L + 1) - 1 : ℕ) : ZMod (3 ^ (L + 1))) + ((1 : ℕ) : ZMod (3 ^ (L + 1))) = 0 := by
      rw [← Nat.cast_add, Nat.sub_add_cancel h1, ZMod.natCast_self]
    rw [Nat.cast_one] at hadd
    exact eq_neg_of_add_eq_zero_left hadd
  rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

private lemma child3_neg_one_two (L : ℕ) :
    child3 L (-1 : ZMod (3 ^ L)) 2 = (-1 : ZMod (3 ^ (L + 1))) := by
  unfold child3
  cases L with
  | zero =>
    have h0 : (-1 : ZMod (3 ^ 0)) = 0 := zmod_three_pow_zero_eq_zero _
    rw [h0]; decide
  | succ m =>
    rw [neg_one_val_three_pow m]
    have h1 : 1 ≤ 3 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := by rw [pow_succ']
    have hnat : 3 ^ (m + 1) - 1 + (2 : Fin 3).val * 3 ^ (m + 1) = 3 ^ (m + 2) - 1 := by
      simp only [Fin.val_two]; omega
    rw [hnat]
    have hadd : ((3 ^ (m + 2) - 1 : ℕ) : ZMod (3 ^ (m + 2))) + ((1 : ℕ) : ZMod (3 ^ (m + 2))) = 0 := by
      rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), ZMod.natCast_self]
    rw [Nat.cast_one] at hadd
    exact eq_neg_of_add_eq_zero_left hadd

/-- **Theorem 1 (Constructive Tao Syracuse Density Martingale, Exact Support, & `x = -1` Floor)**:
On the completely self-contained constructive Syracuse density `syrDensity`:
1. `IsProjectiveDensity3 syrDensity` (nonnegative, unit root, exact `3`-adic martingale!);
2. Exact support characterization: `∀ L ≥ 1, ∀ u : ZMod (3^L), 0 < syrDensity L u ↔ u.val % 3 ≠ 0`,
   hence NO `(3, 0, 0)` child splits ever occur for `L ≥ 1` (`h_L(y) > 0 → ∀ d, r_d(y) > 0`);
3. Exact `x = -1` fixed-point growth & strict child-ratio floor:
   - `∀ L ≥ 1, (3 / 2) * syrDensity L (-1) < syrDensity (L + 1) (-1)` and
     `3 / 2 < childRatio3 syrDensity L (-1) 2`;
   - `∀ L : ℕ, (3 / 2 : ℝ) ^ L ≤ syrDensity L (-1)`;
   - Exact `L = 1, 2` values: `syrDensity 1 0 = 0`, `syrDensity 1 1 = 1`, `syrDensity 1 (-1) = 2`,
     `syrDensity 2 (-1) = 22 / 7`, and `childRatio3 syrDensity 1 (-1) 2 = 11 / 7`. -/
theorem wall_one_syracuse_density_exact_martingale_support_and_neg_one_growth :
    IsProjectiveDensity3 syrDensity ∧
    (∀ L : ℕ, 1 ≤ L → ∀ u : ZMod (3 ^ L), 0 < syrDensity L u ↔ u.val % 3 ≠ 0) ∧
    (∀ L : ℕ, 1 ≤ L → ∀ y : ZMod (3 ^ L), 0 < syrDensity L y →
      ∀ d : Fin 3, 0 < childRatio3 syrDensity L y d) ∧
    (∀ L : ℕ, 1 ≤ L →
      (3 / 2 : ℝ) * syrDensity L (-1) < syrDensity (L + 1) (-1) ∧
      (3 / 2 : ℝ) < childRatio3 syrDensity L (-1) 2) ∧
    (∀ L : ℕ, (3 / 2 : ℝ) ^ L ≤ syrDensity L (-1)) ∧
    (syrDensity 1 0 = 0 ∧ syrDensity 1 1 = 1 ∧ syrDensity 1 (-1) = 2 ∧
      syrDensity 2 (-1) = 22 / 7 ∧ childRatio3 syrDensity 1 (-1) 2 = 11 / 7) := by
  have hproj : IsProjectiveDensity3 syrDensity :=
    ⟨syrDensity_nonneg, rfl, syrDensity_projective⟩
  have hno300 : ∀ L : ℕ, 1 ≤ L → ∀ y : ZMod (3 ^ L), 0 < syrDensity L y →
      ∀ d : Fin 3, 0 < childRatio3 syrDensity L y d := by
    intro L hL y hy d
    unfold childRatio3
    simp only [hy.ne', ↓reduceIte]
    refine div_pos ?_ hy
    rw [syrDensity_pos_iff (L + 1) (by omega)]
    have hy_mod : y.val % 3 ≠ 0 := (syrDensity_pos_iff L hL y).mp hy
    rw [child3_val]
    rcases (dvd_pow_self 3 (by omega : L ≠ 0)) with ⟨t, ht⟩
    have hmul : y.val + d.val * 3 ^ L = y.val + 3 * (d.val * t) := by
      congr 1; rw [ht]; ring
    rw [hmul, Nat.add_mul_mod_self_left]
    exact hy_mod
  have hstep_neg1 : ∀ L : ℕ,
      syrDensity (L + 1) (-1) = (3 / 2 : ℝ) * syrF L (syrDensity L) (-1) := by
    intro L
    change syrStep L (syrDensity L) (-1) = _
    unfold syrStep; dsimp only
    rw [neg_one_val_three_pow L]
    have h3p : 3 ^ (L + 1) = 3 * 3 ^ L := by rw [pow_succ']
    have h1 : 1 ≤ 3 ^ L := Nat.one_le_pow _ _ (by norm_num)
    have hmod2 : (3 ^ (L + 1) - 1) % 3 = 2 := by rw [h3p]; omega
    have hdiv : (3 ^ (L + 1) - 1) / 3 = 3 ^ L - 1 := by rw [h3p]; omega
    simp only [hmod2, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, hdiv]
    have hk : ((3 ^ L - 1 : ℕ) : ZMod (3 ^ L)) = -1 := by
      have hadd : ((3 ^ L - 1 : ℕ) : ZMod (3 ^ L)) + ((1 : ℕ) : ZMod (3 ^ L)) = 0 := by
        rw [← Nat.cast_add, Nat.sub_add_cancel h1, ZMod.natCast_self]
      rw [Nat.cast_one] at hadd
      exact eq_neg_of_add_eq_zero_left hadd
    rw [hk]
    have h2m1 : (2 : ZMod (3 ^ L)) * (-1) + 1 = -1 := by ring
    rw [h2m1]
  have hneg1_strict : ∀ L : ℕ, 1 ≤ L →
      (3 / 2 : ℝ) * syrDensity L (-1) < syrDensity (L + 1) (-1) ∧
      (3 / 2 : ℝ) < childRatio3 syrDensity L (-1) 2 := by
    intro L hL
    rw [hstep_neg1 L, syrF_functional_eq L (syrDensity L) (-1)]
    -- Show syrF L (syrDensity L) (syrAffineU L (-1)) > 0 via 1 more step!
    have hF_u_pos : 0 < syrF L (syrDensity L) (syrAffineU L (-1)) := by
      rw [syrF_functional_eq]
      -- syrAffineU L (-1) = -3 ≡ 0 (mod 3), so syrAffineU L (syrAffineU L (-1)) = -11 ≡ 1 (mod 3)!
      have hUU_mod : (syrAffineU L (syrAffineU L (-1))).val % 3 = 1 := by
        have h3dvd : 3 ∣ 3 ^ L := dvd_pow_self 3 (by omega)
        unfold syrAffineU
        have h1 : 1 ≤ 3 ^ L := Nat.one_le_pow _ _ (by norm_num)
        have hval1 : (-1 : ZMod (3 ^ L)).val = 3 ^ L - 1 := by
          cases L with
          | zero => omega
          | succ m => exact neg_one_val_three_pow m
        have hcast : ((16 * (-1 : ZMod (3 ^ L)).val + 5 : ℕ) : ZMod (3 ^ L)) =
            4 * (4 * (-1 : ZMod (3 ^ L)) + 1) + 1 := by
          push_cast; rw [ZMod.natCast_zmod_val]; ring
        rw [← hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd, hval1]
        rcases h3dvd with ⟨t, ht⟩
        rw [ht]; omega
      have hUU_pos : 0 < syrDensity L (syrAffineU L (syrAffineU L (-1))) :=
        (syrDensity_pos_iff L hL _).mpr (by omega)
      have hFUU_pos : 0 < syrF L (syrDensity L) (syrAffineU L (syrAffineU L (-1))) := by
        rw [syrF_functional_eq]
        linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (syrF_nonneg L (syrDensity L) (syrDensity_nonneg L)
            (syrAffineU L (syrAffineU L (syrAffineU L (-1)))))]
      linarith [syrDensity_nonneg L (syrAffineU L (-1))]
    have hgt : (3 / 2 : ℝ) * syrDensity L (-1) <
        (3 / 2 : ℝ) * (syrDensity L (-1) + (1 / 4 : ℝ) * syrF L (syrDensity L) (syrAffineU L (-1))) := by
      nlinarith
    have hneg1_pos : 0 < syrDensity L (-1) := by
      rw [syrDensity_pos_iff L hL]
      cases L with
      | zero => omega
      | succ m =>
        rw [neg_one_val_three_pow m]
        have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ']
        have h1 : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by norm_num)
        rw [h3p]; omega
    refine ⟨hgt, ?_⟩
    unfold childRatio3
    simp only [hneg1_pos.ne', ↓reduceIte, child3_neg_one_two]
    rw [lt_div_iff₀ hneg1_pos, hstep_neg1 L, syrF_functional_eq L (syrDensity L) (-1)]
    exact hgt
  have hneg1_pow : ∀ L : ℕ, (3 / 2 : ℝ) ^ L ≤ syrDensity L (-1) := by
    intro L
    induction L with
    | zero => simp [syrDensity]
    | succ k ih =>
      rw [pow_succ', hstep_neg1 k, syrF_functional_eq]
      have hnn := syrF_nonneg k (syrDensity k) (syrDensity_nonneg k) (syrAffineU k (-1))
      nlinarith
  -- Exact L = 1 and L = 2 calibrations
  have hF0 : syrF 0 (syrDensity 0) 0 = 4 / 3 := by
    unfold syrF syrDensity
    simp only [pow_zero, Finset.range_one, Finset.sum_singleton]
    norm_num
  have h1_0 : syrDensity 1 0 = 0 := by
    change syrStep 0 (syrDensity 0) 0 = 0; unfold syrStep; simp
  have h1_1 : syrDensity 1 1 = 1 := by
    change syrStep 0 (syrDensity 0) 1 = 1
    unfold syrStep; dsimp only
    have h1val : (1 : ZMod (3 ^ 1)).val = 1 := by decide
    rw [h1val]
    have hz : (4 * ((1 / 3 : ℕ) : ZMod (3 ^ 0)) + 1 : ZMod (3 ^ 0)) = 0 :=
      zmod_three_pow_zero_eq_zero _
    simp only [Nat.one_mod, ↓reduceIte, hz, hF0]; norm_num
  have h1_m1 : syrDensity 1 (-1) = 2 := by
    rw [hstep_neg1 0]
    have hz : (-1 : ZMod (3 ^ 0)) = 0 := zmod_three_pow_zero_eq_zero _
    rw [hz, hF0]; norm_num
  have h2_m1 : syrDensity 2 (-1) = 22 / 7 := by
    rw [hstep_neg1 1]
    unfold syrF
    have hr3 : Finset.range (3 ^ 1) = {0, 1, 2} := by decide
    rw [hr3]
    have h01 : (0 : ℕ) ∉ ({1, 2} : Finset ℕ) := by decide
    have h12 : (1 : ℕ) ∉ ({2} : Finset ℕ) := by decide
    rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton]
    have hu0 : (syrAffineU 1)^[0] (-1 : ZMod (3 ^ 1)) = -1 := rfl
    have hu1 : (syrAffineU 1)^[1] (-1 : ZMod (3 ^ 1)) = 0 := by
      simp only [Function.iterate_one, syrAffineU]; decide
    have hu2 : (syrAffineU 1)^[2] (-1 : ZMod (3 ^ 1)) = 1 := by
      simp only [Function.iterate_succ_apply', syrAffineU]; decide
    rw [hu0, hu1, hu2, h1_m1, h1_0, h1_1]
    norm_num
  have hr1_m1 : childRatio3 syrDensity 1 (-1) 2 = 11 / 7 := by
    unfold childRatio3
    rw [child3_neg_one_two, h1_m1, h2_m1]
    norm_num
  exact ⟨hproj, syrDensity_pos_iff, hno300, hneg1_strict, hneg1_pow, h1_0, h1_1, h1_m1, h2_m1, hr1_m1⟩

-- =================================================================================================
-- SECTION 2: Universal Two-Sided Hölder Barrier `#72` & `shellL2`-Bulk Escape Comparison (`[OB1]`)
-- =================================================================================================

/-- Superadditivity `(a + b)^s ≥ a^s + b^s` for `s ≥ 1` and `a, b ≥ 0`. -/
private lemma rpow_add_ge_add_rpow {s a b : ℝ} (hs : 1 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ s + b ^ s ≤ (a + b) ^ s := by
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    rw [ha0, hb0, add_zero, Real.zero_rpow (by linarith : s ≠ 0), add_zero]
  · have hab_pos : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm hab)
    have hta : a / (a + b) ≤ 1 := (div_le_one hab_pos).mpr (by linarith)
    have htb : b / (a + b) ≤ 1 := (div_le_one hab_pos).mpr (by linarith)
    have hpa : (a / (a + b)) ^ s ≤ a / (a + b) := by
      by_cases ha0 : a = 0
      · rw [ha0, zero_div, Real.zero_rpow (by linarith : s ≠ 0)]
      · have hpos : 0 < a / (a + b) := div_pos (lt_of_le_of_ne ha (Ne.symm ha0)) hab_pos
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hta hs
    have hpb : (b / (a + b)) ^ s ≤ b / (a + b) := by
      by_cases hb0 : b = 0
      · rw [hb0, zero_div, Real.zero_rpow (by linarith : s ≠ 0)]
      · have hpos : 0 < b / (a + b) := div_pos (lt_of_le_of_ne hb (Ne.symm hb0)) hab_pos
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos htb hs
    have hsum : (a / (a + b)) ^ s + (b / (a + b)) ^ s ≤ 1 := by
      have : a / (a + b) + b / (a + b) = 1 := by field_simp [hab_pos.ne']
      linarith
    rw [Real.div_rpow ha hab_pos.le, Real.div_rpow hb hab_pos.le, ← add_div] at hsum
    exact (div_le_one (Real.rpow_pos_of_pos hab_pos s)).mp hsum

/-- Exact `L = 1` eigenvalue strict growth: `1 < 3^{s-1} / (2^s - 1)` for EVERY `s > 2`,
and `3^{2-1} / (2^2 - 1) = 1` at `s = 2`. -/
private lemma syrLambdaFactor_gt_one {s : ℝ} (hs : 2 < s) : 1 < syrLambdaFactor s := by
  set δ : ℝ := s - 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have h2s_gt1 : (1 : ℝ) < (2 : ℝ) ^ s := by
    have : (1 : ℝ) < (2 : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]; norm_num
    have hle : (2 : ℝ) ^ (2 : ℝ) ≤ (2 : ℝ) ^ s :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hs.le
    linarith
  unfold syrLambdaFactor
  rw [one_lt_div (by linarith : 0 < (2 : ℝ) ^ s - 1)]
  -- Show 3 * (3/2)^δ + (1/2)^δ > 4 using exp(x) > 1 + x
  have hlog32_ne : δ * Real.log (3 / 2) ≠ 0 :=
    mul_ne_zero hδ.ne' (Real.log_pos (by norm_num)).ne'
  have hlog12_ne : δ * Real.log (1 / 2) ≠ 0 :=
    mul_ne_zero hδ.ne' (Real.log_neg (by norm_num) (by norm_num)).ne
  have hexp1 : 1 + δ * Real.log (3 / 2) < (3 / 2 : ℝ) ^ δ := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 2), mul_comm (Real.log (3 / 2)) δ]
    linarith [Real.add_one_lt_exp hlog32_ne]
  have hexp2 : 1 + δ * Real.log (1 / 2) < (1 / 2 : ℝ) ^ δ := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_comm (Real.log (1 / 2)) δ]
    linarith [Real.add_one_lt_exp hlog12_ne]
  have hlog2716 : 0 < 3 * Real.log (3 / 2) + Real.log (1 / 2) := by
    have h1 : 3 * Real.log (3 / 2) = Real.log ((3 / 2 : ℝ) ^ (3 : ℕ)) := by
      rw [Real.log_pow]; norm_num
    rw [h1, ← Real.log_mul (by norm_num) (by norm_num)]
    exact Real.log_pos (by norm_num)
  have hcomb : 4 < 3 * (3 / 2 : ℝ) ^ δ + (1 / 2 : ℝ) ^ δ := by nlinarith
  have h2δ_pos : 0 < (2 : ℝ) ^ δ := Real.rpow_pos_of_pos (by norm_num) δ
  have hmul := mul_lt_mul_of_pos_right hcomb h2δ_pos
  have hlhs : 4 * (2 : ℝ) ^ δ = (2 : ℝ) ^ s := by
    have hs_eq : s = 2 + δ := by dsimp only [δ]; ring
    rw [hs_eq, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_two]; norm_num
  have hrhs1 : (3 / 2 : ℝ) ^ δ * (2 : ℝ) ^ δ = (3 : ℝ) ^ δ := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have hrhs2 : (1 / 2 : ℝ) ^ δ * (2 : ℝ) ^ δ = 1 := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have h3s : 3 * (3 : ℝ) ^ δ = (3 : ℝ) ^ (s - 1) := by
    have hs_eq : s - 1 = 1 + δ := by dsimp only [δ]; ring
    rw [hs_eq, Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one]
  have hrhs : (3 * (3 / 2 : ℝ) ^ δ + (1 / 2 : ℝ) ^ δ) * (2 : ℝ) ^ δ = (3 : ℝ) ^ (s - 1) + 1 := by
    rw [add_mul, mul_assoc, hrhs1, hrhs2, h3s]
  rw [hlhs, hrhs] at hmul
  linarith

/-- Exact 1-step `L^s` super-multiplicativity on `syrDensity`:
`E_λ[syrDensity_{L+1}^s] ≥ syrLambdaFactor s · E_λ[syrDensity_L^s]` for all `s ≥ 1`. -/
private lemma syrDensity_moment_supermult {s : ℝ} (hs : 1 ≤ s) (L : ℕ) :
    syrLambdaFactor s * densityMoment3 s syrDensity L ≤ densityMoment3 s syrDensity (L + 1) := by
  have hs_pos : 0 < s := by linarith
  -- Step 1: ∑_y F_L(y)^s ≥ (1 - 4^{-s})⁻¹ ∑_y h_L(y)^s
  have hF_sum_ge : (1 - (1 / 4 : ℝ) ^ s) *
      (∑ y : ZMod (3 ^ L), (syrF L (syrDensity L) y) ^ s) ≥
      ∑ y : ZMod (3 ^ L), (syrDensity L y) ^ s := by
    have hpt : ∀ y : ZMod (3 ^ L),
        (syrDensity L y) ^ s + (1 / 4 : ℝ) ^ s * (syrF L (syrDensity L) (syrAffineU L y)) ^ s ≤
          (syrF L (syrDensity L) y) ^ s := by
      intro y
      rw [syrF_functional_eq L (syrDensity L) y,
        ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (syrF_nonneg L (syrDensity L) (syrDensity_nonneg L) _)]
      exact rpow_add_ge_add_rpow hs (syrDensity_nonneg L y)
        (mul_nonneg (by norm_num) (syrF_nonneg L (syrDensity L) (syrDensity_nonneg L) _))
    have hsum := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hpt y
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hbijU : Function.Bijective (syrAffineU L) :=
      affine_zmod_bijective L 4 (Nat.Coprime.pow_right L (by decide : Nat.Coprime 4 3)) 1
    have hUeq : ∑ y : ZMod (3 ^ L), (syrF L (syrDensity L) (syrAffineU L y)) ^ s =
        ∑ y : ZMod (3 ^ L), (syrF L (syrDensity L) y) ^ s :=
      Fintype.sum_bijective (syrAffineU L) hbijU _ _ (fun _ => rfl)
    rw [hUeq] at hsum
    linarith
  -- Step 2: ∑_u h_{L+1}(u)^s = ((3/4)^s + (3/2)^s) * ∑_y F_L(y)^s
  have hnext_sum :
      ∑ u : ZMod (3 ^ (L + 1)), (syrDensity (L + 1) u) ^ s =
        ((3 / 4 : ℝ) ^ s + (3 / 2 : ℝ) ^ s) *
          ∑ y : ZMod (3 ^ L), (syrF L (syrDensity L) y) ^ s := by
    have hsplit := Fintype.sum_bijective (splitMod3 L) (splitMod3_bijective L)
      (fun p => (syrDensity (L + 1) (splitMod3 L p)) ^ s)
      (fun u => (syrDensity (L + 1) u) ^ s) (fun _ => rfl)
    rw [← hsplit, Fintype.sum_prod_type]
    have hperK : ∀ k : ZMod (3 ^ L),
        ∑ r : Fin 3, (syrDensity (L + 1) (splitMod3 L (k, r))) ^ s =
          (3 / 4 : ℝ) ^ s * (syrF L (syrDensity L) (4 * k + 1)) ^ s +
          (3 / 2 : ℝ) ^ s * (syrF L (syrDensity L) (2 * k + 1)) ^ s := by
      intro k
      rw [Fin.sum_univ_three]
      have hk_lt : k.val < 3 ^ L := ZMod.val_lt k
      have h0 : syrDensity (L + 1) (splitMod3 L (k, 0)) = 0 := by
        change syrStep L (syrDensity L) (splitMod3 L (k, 0)) = 0
        unfold syrStep; rw [splitMod3_val]; simp
      have h1 : syrDensity (L + 1) (splitMod3 L (k, 1)) =
          (3 / 4 : ℝ) * syrF L (syrDensity L) (4 * k + 1) := by
        change syrStep L (syrDensity L) (splitMod3 L (k, 1)) = _
        unfold syrStep; dsimp only; rw [splitMod3_val]
        simp only [Fin.val_one]
        have hm : (3 * k.val + 1) % 3 = 1 := by omega
        have hd : (3 * k.val + 1) / 3 = k.val := by omega
        simp only [hm, one_ne_zero, ↓reduceIte, hd, ZMod.natCast_zmod_val]
      have h2 : syrDensity (L + 1) (splitMod3 L (k, 2)) =
          (3 / 2 : ℝ) * syrF L (syrDensity L) (2 * k + 1) := by
        change syrStep L (syrDensity L) (splitMod3 L (k, 2)) = _
        unfold syrStep; dsimp only; rw [splitMod3_val]
        simp only [Fin.val_two]
        have hm : (3 * k.val + 2) % 3 = 2 := by omega
        have hd : (3 * k.val + 2) / 3 = k.val := by omega
        simp only [hm, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, hd,
          ZMod.natCast_zmod_val]
      rw [h0, h1, h2, Real.zero_rpow hs_pos.ne', zero_add,
        Real.mul_rpow (by norm_num) (syrF_nonneg L (syrDensity L) (syrDensity_nonneg L) _),
        Real.mul_rpow (by norm_num) (syrF_nonneg L (syrDensity L) (syrDensity_nonneg L) _)]
    simp_rw [hperK, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hbij4 : Function.Bijective (fun k : ZMod (3 ^ L) => (4 : ZMod (3 ^ L)) * k + 1) :=
      affine_zmod_bijective L 4 (Nat.Coprime.pow_right L (by decide : Nat.Coprime 4 3)) 1
    have hbij2 : Function.Bijective (fun k : ZMod (3 ^ L) => (2 : ZMod (3 ^ L)) * k + 1) :=
      affine_zmod_bijective L 2 (Nat.Coprime.pow_right L (by decide : Nat.Coprime 2 3)) 1
    have hs4 := Fintype.sum_bijective _ hbij4
      (fun k : ZMod (3 ^ L) => (syrF L (syrDensity L) ((4 : ZMod (3 ^ L)) * k + 1)) ^ s)
      (fun y : ZMod (3 ^ L) => (syrF L (syrDensity L) y) ^ s) (fun _ => rfl)
    have hs2 := Fintype.sum_bijective _ hbij2
      (fun k : ZMod (3 ^ L) => (syrF L (syrDensity L) ((2 : ZMod (3 ^ L)) * k + 1)) ^ s)
      (fun y : ZMod (3 ^ L) => (syrF L (syrDensity L) y) ^ s) (fun _ => rfl)
    rw [hs4, hs2]
    ring
  -- Step 3: Combine and simplify ((3/4)^s + (3/2)^s) / (3 * (1 - 4^{-s})) = 3^{s-1} / (2^s - 1)
  have h1m4s_pos : 0 < 1 - (1 / 4 : ℝ) ^ s := by
    have hlt : (1 / 4 : ℝ) ^ s < 1 := by
      have : (1 / 4 : ℝ) ^ s ≤ (1 / 4 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hs
      rw [Real.rpow_one] at this; linarith
    linarith
  have h2s_gt1 : 1 < (2 : ℝ) ^ s := by
    have : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ s :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hs
    rw [Real.rpow_one] at this; linarith
  have hratio : ((3 / 4 : ℝ) ^ s + (3 / 2 : ℝ) ^ s) / (3 * (1 - (1 / 4 : ℝ) ^ s)) =
      syrLambdaFactor s := by
    unfold syrLambdaFactor
    have h4s : (4 : ℝ) ^ s = (2 : ℝ) ^ s * (2 : ℝ) ^ s := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have h34 : (3 / 4 : ℝ) ^ s = (3 : ℝ) ^ s / ((2 : ℝ) ^ s * (2 : ℝ) ^ s) := by
      rw [Real.div_rpow (by norm_num) (by norm_num), h4s]
    have h32 : (3 / 2 : ℝ) ^ s = (3 : ℝ) ^ s / (2 : ℝ) ^ s :=
      Real.div_rpow (by norm_num) (by norm_num) s
    have h14 : (1 / 4 : ℝ) ^ s = 1 / ((2 : ℝ) ^ s * (2 : ℝ) ^ s) := by
      rw [Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow, h4s]
    have h3s : (3 : ℝ) ^ (s - 1) = (3 : ℝ) ^ s / 3 := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 3), Real.rpow_one]
    rw [h34, h32, h14, h3s]
    have h2s_ne : (2 : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) s).ne'
    have h2s1_ne : (2 : ℝ) ^ s - 1 ≠ 0 := by linarith
    have hden_ne : 1 - 1 / ((2 : ℝ) ^ s * (2 : ℝ) ^ s) ≠ 0 := by
      rw [← h14]; exact h1m4s_pos.ne'
    have h3den_ne : (3 : ℝ) * (1 - 1 / ((2 : ℝ) ^ s * (2 : ℝ) ^ s)) ≠ 0 :=
      mul_ne_zero (by norm_num) hden_ne
    rw [div_eq_div_iff h3den_ne h2s1_ne]
    field_simp [h2s_ne]
    ring
  unfold densityMoment3 uniformMean
  rw [hnext_sum]
  simp only [ZMod.card, pow_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h3L_pos : (0 : ℝ) < (3 : ℝ) ^ L := by positivity
  have hF_ge : (∑ y : ZMod (3 ^ L), (syrDensity L y) ^ s) / (1 - (1 / 4 : ℝ) ^ s) ≤
      ∑ y : ZMod (3 ^ L), (syrF L (syrDensity L) y) ^ s :=
    (div_le_iff₀ h1m4s_pos).mpr (by linarith)
  have hc_nn : 0 ≤ ((3 / 4 : ℝ) ^ s + (3 / 2 : ℝ) ^ s) := by positivity
  calc
    syrLambdaFactor s * (1 / (3 : ℝ) ^ L * ∑ y : ZMod (3 ^ L), (syrDensity L y) ^ s)
        = (1 / ((3 : ℝ) ^ L * 3)) * (((3 / 4 : ℝ) ^ s + (3 / 2 : ℝ) ^ s) *
            ((∑ y : ZMod (3 ^ L), (syrDensity L y) ^ s) / (1 - (1 / 4 : ℝ) ^ s))) := by
          rw [← hratio]; field_simp [h3L_pos.ne', h1m4s_pos.ne']
    _ ≤ (1 / ((3 : ℝ) ^ L * 3)) * (((3 / 4 : ℝ) ^ s + (3 / 2 : ℝ) ^ s) *
            ∑ y : ZMod (3 ^ L), (syrF L (syrDensity L) y) ^ s) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF_ge hc_nn) (by positivity)

/-- Two-point convexity of `x ↦ x^a` (`a > 1`, `x, y ≥ 0`): `2 ((x+y)/2)^a ≤ x^a + y^a`. -/
private lemma rpow_midpoint_le {a x y : ℝ} (ha : 1 < a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * ((x + y) / 2) ^ a ≤ x ^ a + y ^ a := by
  wlog hxy : x ≤ y generalizing x y
  · have h := this hy hx (le_of_not_ge hxy)
    rw [add_comm x y, add_comm (x ^ a) (y ^ a)]
    exact h
  by_cases heq : x = y
  · rw [heq]; ring_nf; exact le_refl _
  · have hlt : x < y := lt_of_le_of_ne hxy heq
    set m : ℝ := (x + y) / 2
    have hxm : x < m := by dsimp only [m]; linarith
    have hmy : m < y := by dsimp only [m]; linarith
    have hcont : Continuous (fun t : ℝ => t ^ a) := Real.continuous_rpow_const (by linarith)
    have hder : ∀ t : ℝ, HasDerivAt (fun z : ℝ => z ^ a) (a * t ^ (a - 1)) t := fun t =>
      Real.hasDerivAt_rpow_const (Or.inr ha.le)
    rcases exists_hasDerivAt_eq_slope (fun t => t ^ a) (fun t => a * t ^ (a - 1)) hxm
      hcont.continuousOn (fun t _ => hder t) with ⟨c1, ⟨hxc1, hc1m⟩, hc1⟩
    rcases exists_hasDerivAt_eq_slope (fun t => t ^ a) (fun t => a * t ^ (a - 1)) hmy
      hcont.continuousOn (fun t _ => hder t) with ⟨c2, ⟨hmc2, hc2y⟩, hc2⟩
    have hc1_nn : 0 ≤ c1 := le_trans hx hxc1.le
    have hc12 : c1 ^ (a - 1) ≤ c2 ^ (a - 1) :=
      Real.rpow_le_rpow hc1_nn (lt_trans hc1m hmc2).le (by linarith)
    have hstep : m - x = y - m := by dsimp only [m]; ring
    have hpos : 0 < m - x := by linarith
    have h1 : m ^ a - x ^ a = (m - x) * (a * c1 ^ (a - 1)) := by
      rw [hc1, mul_div_cancel₀ _ hpos.ne']
    have h2 : y ^ a - m ^ a = (y - m) * (a * c2 ^ (a - 1)) := by
      rw [hc2, mul_div_cancel₀ _ (by linarith : y - m ≠ 0)]
    rw [← hstep] at h2
    have hcmp : m ^ a - x ^ a ≤ y ^ a - m ^ a := by
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc12 (by linarith)) hpos.le
    linarith

/-- Universal `3`-child single-coordinate Jensen lower bound (`∀ a > 1`, `1 ≤ t0 ≤ 3`):
if `r : Fin 3 → ℝ` has `r ≥ 0`, `∑ r = 3`, and `r d0 ≥ t0`, then
`childDisp3 a r ≥ (t0^a + 2 * ((3 - t0)/2)^a) / 3 - 1` (strict when `t0 < r d0` and `1 < t0`). -/
private lemma childDisp3_ge_of_coord_ge {a t0 : ℝ} (ha : 1 < a) (ht1 : 1 ≤ t0)
    (r : Fin 3 → ℝ) (hr : ∀ d, 0 ≤ r d) (hsum : ∑ d : Fin 3, r d = 3)
    (d0 : Fin 3) (hd0 : t0 ≤ r d0) :
    (t0 ^ a + 2 * ((3 - t0) / 2) ^ a) / 3 - 1 ≤ childDisp3 a r ∧
    (1 < t0 → t0 < r d0 → (t0 ^ a + 2 * ((3 - t0) / 2) ^ a) / 3 - 1 < childDisp3 a r) := by
  -- Extract the two remaining coordinates
  have hjensen : (r d0) ^ a + 2 * ((3 - r d0) / 2) ^ a ≤ ∑ d : Fin 3, (r d) ^ a := by
    rw [Fin.sum_univ_three] at hsum ⊢
    rcases fin3_cases d0 with rfl | rfl | rfl
    · have h2 := rpow_midpoint_le ha (hr 1) (hr 2)
      have heq : (r 1 + r 2) / 2 = (3 - r 0) / 2 := by linarith
      rw [heq] at h2; linarith
    · have h2 := rpow_midpoint_le ha (hr 0) (hr 2)
      have heq : (r 0 + r 2) / 2 = (3 - r 1) / 2 := by linarith
      rw [heq] at h2; linarith
    · have h2 := rpow_midpoint_le ha (hr 0) (hr 1)
      have heq : (r 0 + r 1) / 2 = (3 - r 2) / 2 := by linarith
      rw [heq] at h2; linarith
  have hrd_le3 : r d0 ≤ 3 := by
    have hle := Finset.single_le_sum (f := r) (fun d _ => hr d) (Finset.mem_univ d0)
    linarith
  let φ : ℝ → ℝ := fun t => t ^ a + 2 * ((3 - t) / 2) ^ a
  let φ' : ℝ → ℝ := fun t => a * (t ^ (a - 1) - ((3 - t) / 2) ^ (a - 1))
  have hφ_cont : Continuous φ :=
    (Real.continuous_rpow_const (by linarith)).add
      (continuous_const.mul ((Real.continuous_rpow_const (by linarith)).comp
        ((continuous_const.sub continuous_id).div_const 2)))
  have hφ_der : ∀ t : ℝ, HasDerivAt φ (φ' t) t := by
    intro t
    have h1 : HasDerivAt (fun z : ℝ => z ^ a) (a * t ^ (a - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inr ha.le)
    have hlin : HasDerivAt (fun z : ℝ => (3 - z) / 2) (-(1 / 2)) t := by
      have := ((hasDerivAt_const t (3 : ℝ)).sub (hasDerivAt_id t)).div_const 2
      have heq : ((0 : ℝ) - 1) / 2 = -(1 / 2) := by ring
      rwa [heq] at this
    have h2 : HasDerivAt (fun z : ℝ => 2 * ((3 - z) / 2) ^ a)
        (2 * (-(1 / 2) * a * ((3 - t) / 2) ^ (a - 1))) t :=
      (hlin.rpow_const (Or.inr ha.le)).const_mul 2
    have hsum_d := h1.add h2
    have heq : a * t ^ (a - 1) + 2 * (-(1 / 2) * a * ((3 - t) / 2) ^ (a - 1)) = φ' t := by
      dsimp only [φ']; ring
    rwa [heq] at hsum_d
  have hmono : φ t0 ≤ φ (r d0) ∧ (t0 < r d0 → φ t0 < φ (r d0)) := by
    by_cases heq : t0 = r d0
    · rw [heq]; exact ⟨le_refl _, fun h => absurd rfl h.ne⟩
    · have hlt : t0 < r d0 := lt_of_le_of_ne hd0 heq
      rcases exists_hasDerivAt_eq_slope φ φ' hlt hφ_cont.continuousOn (fun x _ => hφ_der x) with
        ⟨c, ⟨ht0c, hcr⟩, hc⟩
      have hc_gt1 : 1 < c := lt_of_le_of_lt ht1 ht0c
      have h3mc_nn : 0 ≤ (3 - c) / 2 := by linarith
      have hcmp : (3 - c) / 2 < c := by linarith
      have hpow_lt : ((3 - c) / 2) ^ (a - 1) < c ^ (a - 1) :=
        Real.rpow_lt_rpow h3mc_nn hcmp (by linarith)
      have hφ'_pos : 0 < φ' c := by
        dsimp only [φ']; exact mul_pos (by linarith) (by linarith)
      have hdiff_pos : 0 < φ (r d0) - φ t0 := by
        have hmul : φ' c * (r d0 - t0) = φ (r d0) - φ t0 := by
          rw [hc, div_mul_cancel₀ _ (by linarith : r d0 - t0 ≠ 0)]
        nlinarith
      exact ⟨by linarith, fun _ => by linarith⟩
  unfold childDisp3
  refine ⟨by linarith [hjensen, hmono.1], fun _ hlt => by linarith [hjensen, hmono.2 hlt]⟩

/-- **Theorem 2 (Universal Two-Sided Hölder Barrier `#72` & `shellL2`-Bulk Escape Comparison `[OB1]`)**:
Completely self-contained formal proof on Tao's constructive `syrDensity`:
1. **Left Pinch (`1 ≤ q < 4`, i.e., `s = 3p/2 > 2`)**:
   - Exact 1-step super-multiplicativity `E_λ[h_{L+1}^s] ≥ Λ_s E_λ[h_L^s]` (`∀ s ≥ 1`),
     exact `L^2`-criticality `Λ_2 = 1`, and strict exponential growth `Λ_s > 1` for ALL `s > 2`;
   - Unconditional exponential blowup `E_λ[h_L^s] ≥ (Λ_s)^L` (`∀ s > 2, ∀ L`) and
     `‖h_L^{3/2}‖_p = (E_λ[h_L^{3p/2}])^{1/p} ≥ (Λ_{3p/2}^{1/p})^L` (`∀ p > 4/3`, i.e. EVERY
     `1 < q < 4`!) exceeding ANY `M > 0` for large `L`, plus `q = 1` (`p = ∞`):
     `h_L(-1)^{3/2} ≥ ((3/2)^{3/2})^L`;
2. **Right Endpoint (`q = ∞`, `p = 1`)**:
   - Unconditional `x = -1` floor for EVERY `L ≥ 1`:
     `9 / 200 < (√6 + √3) / 4 - 1 < childDisp3 (3/2) (r_L(-1))` and `1 / 8 < childDisp3Two (r_L(-1))`;
   - Since `E_λ[h_L^{3/2}] ≥ 1`, the `q = ∞` Hölder majorant satisfies
     `E_λ[h_L^{3/2}] · childDisp3 (3/2) (r_L(-1)) > 9 / 200` for EVERY `L ≥ 1` (never decays!);
3. **Escape Comparison vs Wave 44's `shellL2`-Linked Reduction**:
   - Exact critical bulk decay exponent `β_c(a) = 2 / (2 - a)`: for all `a ∈ [1, 2)` and `β > 0`,
     `1 < (1 - a / 2) * β ↔ criticalBulkExp a < β`, with `criticalBulkExp 1 = 2` (KL `δ_L`!) vs
     `criticalBulkExp (3 / 2) = 4` (`Δ_L^{(3/2)}`), escaping BOTH the `q = ∞` spike pin and the
     `s > 2` exponential blowup (since `Λ_2 = 1`). -/
theorem wall_one_universal_holder_barrier_72_two_sided_pinch :
    -- (1) Left pinch: exact Λ_s super-multiplicativity, Λ_2 = 1, & exponential blowup ∀ s > 2 (∀ 1 ≤ q < 4)
    (syrLambdaFactor 2 = 1 ∧
      (∀ s : ℝ, 2 < s → 1 < syrLambdaFactor s) ∧
      (∀ s : ℝ, 1 ≤ s → ∀ L : ℕ, (syrLambdaFactor s) ^ L ≤ densityMoment3 s syrDensity L) ∧
      (∀ p : ℝ, 4 / 3 < p →
        1 < (syrLambdaFactor ((3 / 2 : ℝ) * p)) ^ (1 / p) ∧
        (∀ L : ℕ, ((syrLambdaFactor ((3 / 2 : ℝ) * p)) ^ (1 / p)) ^ L ≤
          (densityMoment3 ((3 / 2 : ℝ) * p) syrDensity L) ^ (1 / p)) ∧
        (∀ M : ℝ, ∃ L : ℕ, M < (densityMoment3 ((3 / 2 : ℝ) * p) syrDensity L) ^ (1 / p))) ∧
      (∀ L : ℕ, ((3 / 2 : ℝ) ^ (3 / 2 : ℝ)) ^ L ≤ (syrDensity L (-1)) ^ (3 / 2 : ℝ))) ∧
    -- (2) Right endpoint q = ∞: exact x = -1 Jensen floor > (√6 + √3)/4 - 1 > 9/200 ∀ L ≥ 1
    ((9 / 200 : ℝ) < (Real.sqrt 6 + Real.sqrt 3) / 4 - 1 ∧
      (∀ L : ℕ, 1 ≤ L →
        (Real.sqrt 6 + Real.sqrt 3) / 4 - 1 < childDisp3 (3 / 2) (childRatio3 syrDensity L (-1)) ∧
        (1 / 8 : ℝ) < childDisp3Two (childRatio3 syrDensity L (-1)) ∧
        (9 / 200 : ℝ) < densityMoment3 (3 / 2) syrDensity L *
          childDisp3 (3 / 2) (childRatio3 syrDensity L (-1)))) ∧
    -- (3) Critical bulk exponent β_c(a) = 2 / (2 - a): KL β_c(1) = 2 vs L^{3/2} β_c(3/2) = 4
    (criticalBulkExp 1 = 2 ∧ criticalBulkExp (3 / 2) = 4 ∧
      (∀ a β : ℝ, 1 ≤ a → a < 2 → (1 < (1 - a / 2) * β ↔ criticalBulkExp a < β))) := by
  have hlam2 : syrLambdaFactor 2 = 1 := by
    unfold syrLambdaFactor
    have h1 : (2 : ℝ) - 1 = 1 := by norm_num
    rw [h1, Real.rpow_one, Real.rpow_two]; norm_num
  have hpow_mom : ∀ s : ℝ, 1 ≤ s → ∀ L : ℕ, (syrLambdaFactor s) ^ L ≤ densityMoment3 s syrDensity L := by
    intro s hs L
    induction L with
    | zero =>
      simp only [pow_zero]
      unfold densityMoment3 uniformMean
      have hcard : Fintype.card (ZMod (3 ^ 0)) = 1 := by simp
      have hsum : ∑ x : ZMod (3 ^ 0), (syrDensity 0 x) ^ s = 1 := by
        have huniv : (Finset.univ : Finset (ZMod (3 ^ 0))) = {0} := by
          ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact zmod_three_pow_zero_eq_zero x
        rw [huniv, Finset.sum_singleton, syrDensity, Real.one_rpow]
      rw [hcard, hsum]; norm_num
    | succ k ih =>
      rw [pow_succ']
      have hlam_nn : 0 ≤ syrLambdaFactor s := by
        unfold syrLambdaFactor
        have h2s : (1 : ℝ) < (2 : ℝ) ^ s := by
          have : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ s :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hs
          rw [Real.rpow_one] at this; linarith
        exact div_nonneg (Real.rpow_nonneg (by norm_num) _) (by linarith)
      exact le_trans (mul_le_mul_of_nonneg_left ih hlam_nn) (syrDensity_moment_supermult hs k)
  -- Helper: (1 + ε)^L grows above any M when ε > 0 (Bernoulli's inequality!)
  have hbern : ∀ r : ℝ, 1 < r → ∀ M : ℝ, ∃ L : ℕ, M < r ^ L := by
    intro r hr M
    have hε : 0 < r - 1 := by linarith
    obtain ⟨L, hL⟩ := exists_nat_gt (max 0 M / (r - 1))
    refine ⟨L, ?_⟩
    have hge : 1 + (L : ℝ) * (r - 1) ≤ r ^ L := by
      have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ r - 1) L
      simpa only [add_sub_cancel] using this
    have hmul : max 0 M < (L : ℝ) * (r - 1) := (div_lt_iff₀ hε).mp hL
    linarith [le_max_right (0 : ℝ) M]
  -- Exact arithmetic: ((3/2)^{3/2} + 2*(3/4)^{3/2})/3 - 1 = (√6 + √3)/4 - 1 > 9/200
  have hfloor_eq : ((3 / 2 : ℝ) ^ (3 / 2 : ℝ) + 2 * ((3 - 3 / 2 : ℝ) / 2) ^ (3 / 2 : ℝ)) / 3 - 1 =
      (Real.sqrt 6 + Real.sqrt 3) / 4 - 1 := by
    have hsp : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    have h32 : (3 / 2 : ℝ) ^ (3 / 2 : ℝ) = 3 * Real.sqrt 6 / 4 := by
      conv_lhs => arg 2; rw [hsp]
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 3 / 2), Real.rpow_one,
        ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3)]
      have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsq6 : Real.sqrt 6 = Real.sqrt 3 * Real.sqrt 2 := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      rw [hsq6]
      field_simp [hsq2_pos.ne']
      nlinarith [hsq2_sq]
    have h34 : ((3 - 3 / 2 : ℝ) / 2) ^ (3 / 2 : ℝ) = 3 * Real.sqrt 3 / 8 := by
      have hrew : (3 - 3 / 2 : ℝ) / 2 = 3 / 4 := by norm_num
      rw [hrew, hsp, Real.rpow_add (by norm_num : (0 : ℝ) < 3 / 4), Real.rpow_one,
        ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3)]
      have hsq4 : Real.sqrt 4 = 2 := by
        rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
      rw [hsq4]; ring
    rw [h32, h34]; ring
  have hfloor_gt : (9 / 200 : ℝ) < (Real.sqrt 6 + Real.sqrt 3) / 4 - 1 := by
    have h6_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have h6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
    have h3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have h6_gt : (2449 / 1000 : ℝ) < Real.sqrt 6 := by nlinarith
    have h3_gt : (1732 / 1000 : ℝ) < Real.sqrt 3 := by nlinarith
    linarith
  -- Helper: E_λ[h_L^{3/2}] ≥ 1 for all L (by convexity of x ↦ x^{3/2} and E_λ[h_L] = 1)
  have hmom32_ge1 : ∀ L : ℕ, 1 ≤ densityMoment3 (3 / 2) syrDensity L := by
    intro L
    have hmean1 : uniformMean (syrDensity L) = 1 := by
      induction L with
      | zero =>
        unfold uniformMean
        have hcard : Fintype.card (ZMod (3 ^ 0)) = 1 := by simp
        have hsum : ∑ x : ZMod (3 ^ 0), syrDensity 0 x = 1 := by
          have huniv : (Finset.univ : Finset (ZMod (3 ^ 0))) = {0} := by
            ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
            exact zmod_three_pow_zero_eq_zero x
          rw [huniv, Finset.sum_singleton, syrDensity]
        rw [hcard, hsum]; norm_num
      | succ k ih =>
        unfold uniformMean at ih ⊢
        have hbij := child3_bijective k
        have hsum := Fintype.sum_bijective _ hbij
          (fun p : ZMod (3 ^ k) × Fin 3 => syrDensity (k + 1) (child3 k p.1 p.2))
          (fun u : ZMod (3 ^ (k + 1)) => syrDensity (k + 1) u)
          (fun _ => rfl)
        rw [← hsum, Fintype.sum_prod_type]
        have hfib : ∀ y : ZMod (3 ^ k), ∑ d : Fin 3, syrDensity (k + 1) (child3 k y d) =
            3 * syrDensity k y := fun y => by linarith [syrDensity_projective k y]
        simp_rw [hfib, ← Finset.mul_sum]
        simp only [ZMod.card, pow_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at ih ⊢
        have h3k : (3 : ℝ) ^ k ≠ 0 := by positivity
        field_simp [h3k] at ih ⊢
        linarith
    -- Pointwise: u^{3/2} ≥ (3/2) u - 1/2 for all u ≥ 0 (since (√u - 1)^2 (2 √u + 1) ≥ 0!)
    have hpt : ∀ u : ℝ, 0 ≤ u → (3 / 2 : ℝ) * u - 1 / 2 ≤ u ^ (3 / 2 : ℝ) := by
      intro u hu
      have hu32 : u ^ (3 / 2 : ℝ) = u * Real.sqrt u := by
        by_cases hu0 : u = 0
        · rw [hu0, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), zero_mul]
        · have hpos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
          have hsp : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
          rw [hsp, Real.rpow_add hpos, Real.rpow_one, ← Real.sqrt_eq_rpow]
      rw [hu32]
      have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
      have hnn : 0 ≤ (Real.sqrt u - 1) ^ 2 * (2 * Real.sqrt u + 1) :=
        mul_nonneg (sq_nonneg _) (by linarith [Real.sqrt_nonneg u])
      have hexp : (Real.sqrt u - 1) ^ 2 * (2 * Real.sqrt u + 1) =
          2 * (Real.sqrt u ^ 2 * Real.sqrt u) - 3 * Real.sqrt u ^ 2 + 1 := by ring
      rw [hexp, hsq] at hnn
      linarith
    unfold densityMoment3 uniformMean
    have hle := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) =>
      hpt (syrDensity L y) (syrDensity_nonneg L y)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hle
    have hN_pos : (0 : ℝ) < (Fintype.card (ZMod (3 ^ L)) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hsum_h : ∑ y : ZMod (3 ^ L), syrDensity L y = (Fintype.card (ZMod (3 ^ L)) : ℝ) := by
      unfold uniformMean at hmean1
      field_simp [hN_pos.ne'] at hmean1
      linarith
    rw [hsum_h] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (one_div_pos.mpr hN_pos).le
    have hlhs : 1 / (Fintype.card (ZMod (3 ^ L)) : ℝ) *
        (3 / 2 * (Fintype.card (ZMod (3 ^ L)) : ℝ) -
          (Fintype.card (ZMod (3 ^ L)) : ℝ) * (1 / 2)) = 1 := by
      field_simp [hN_pos.ne']; ring
    linarith
  refine ⟨⟨hlam2, fun s hs => syrLambdaFactor_gt_one hs, hpow_mom, ?_, ?_⟩,
    ⟨hfloor_gt, ?_⟩, ?_, ?_, ?_⟩
  -- Left pinch for all p > 4/3 (all 1 < q < 4)
  · intro p hp
    have hs : 2 < (3 / 2 : ℝ) * p := by linarith
    have hp_pos : 0 < p := by linarith
    have hlam_gt1 : 1 < syrLambdaFactor ((3 / 2 : ℝ) * p) := syrLambdaFactor_gt_one hs
    have hbase_gt1 : 1 < (syrLambdaFactor ((3 / 2 : ℝ) * p)) ^ (1 / p) := by
      have := Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1) hlam_gt1 (one_div_pos.mpr hp_pos)
      rwa [Real.one_rpow] at this
    have hbound : ∀ L : ℕ, ((syrLambdaFactor ((3 / 2 : ℝ) * p)) ^ (1 / p)) ^ L ≤
        (densityMoment3 ((3 / 2 : ℝ) * p) syrDensity L) ^ (1 / p) := by
      intro L
      have h1 := hpow_mom ((3 / 2 : ℝ) * p) (by linarith) L
      have h2 := Real.rpow_le_rpow (by positivity) h1 (one_div_pos.mpr hp_pos).le
      have hlhs : ((syrLambdaFactor ((3 / 2 : ℝ) * p)) ^ L) ^ (1 / p) =
          ((syrLambdaFactor ((3 / 2 : ℝ) * p)) ^ (1 / p)) ^ L := by
        rw [← Real.rpow_natCast (syrLambdaFactor ((3 / 2 : ℝ) * p)) L,
          ← Real.rpow_mul (by linarith), mul_comm (L : ℝ),
          Real.rpow_mul (by linarith), Real.rpow_natCast]
      rwa [hlhs] at h2
    refine ⟨hbase_gt1, hbound, fun M => ?_⟩
    rcases hbern _ hbase_gt1 M with ⟨L, hL⟩
    exact ⟨L, lt_of_lt_of_le hL (hbound L)⟩
  -- Endpoint q = 1 (p = ∞): h_L(-1)^{3/2} ≥ ((3/2)^{3/2})^L
  · intro L
    have h1 := wall_one_syracuse_density_exact_martingale_support_and_neg_one_growth.2.2.2.2.1 L
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 3 / 2)
    have hlhs : ((3 / 2 : ℝ) ^ L) ^ (3 / 2 : ℝ) = ((3 / 2 : ℝ) ^ (3 / 2 : ℝ)) ^ L := by
      rw [← Real.rpow_natCast (3 / 2 : ℝ) L, ← Real.rpow_mul (by norm_num),
        mul_comm (L : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rwa [hlhs] at h2
  -- Right endpoint q = ∞: exact x = -1 Jensen floor for all L ≥ 1
  · intro L hL
    have hr_gt := (wall_one_syracuse_density_exact_martingale_support_and_neg_one_growth.2.2.2.1 L hL).2
    have hneg1_pos : 0 < syrDensity L (-1) := by
      rw [syrDensity_pos_iff L hL]
      cases L with
      | zero => omega
      | succ m =>
        rw [neg_one_val_three_pow m]
        have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ']
        have h1 : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by norm_num)
        rw [h3p]; omega
    have hr_nn : ∀ d : Fin 3, 0 ≤ childRatio3 syrDensity L (-1) d := fun d => by
      unfold childRatio3; simp only [hneg1_pos.ne', ↓reduceIte]
      exact div_nonneg (syrDensity_nonneg (L + 1) _) hneg1_pos.le
    have hr_sum : ∑ d : Fin 3, childRatio3 syrDensity L (-1) d = 3 := by
      unfold childRatio3; simp only [hneg1_pos.ne', ↓reduceIte]
      rw [← Finset.sum_div]
      have havg := syrDensity_projective L (-1)
      have h3 : ∑ d : Fin 3, syrDensity (L + 1) (child3 L (-1) d) = 3 * syrDensity L (-1) := by
        linarith
      rw [h3, mul_div_cancel_right₀ _ hneg1_pos.ne']
    have hj32 := (childDisp3_ge_of_coord_ge (a := 3 / 2) (t0 := 3 / 2)
      (by norm_num) (by norm_num) _ hr_nn hr_sum 2 hr_gt.le).2 (by norm_num) hr_gt
    rw [hfloor_eq] at hj32
    have hj2 := (childDisp3_ge_of_coord_ge (a := 2) (t0 := 3 / 2)
      (by norm_num) (by norm_num) _ hr_nn hr_sum 2 hr_gt.le).2 (by norm_num) hr_gt
    have hg2_eq : childDisp3 2 (childRatio3 syrDensity L (-1)) =
        childDisp3Two (childRatio3 syrDensity L (-1)) := by
      unfold childDisp3 childDisp3Two; simp_rw [Real.rpow_two]
    have h18 : ((3 / 2 : ℝ) ^ (2 : ℝ) + 2 * ((3 - 3 / 2 : ℝ) / 2) ^ (2 : ℝ)) / 3 - 1 = 1 / 8 := by
      rw [Real.rpow_two, Real.rpow_two]; norm_num
    rw [hg2_eq, h18] at hj2
    have hm_ge1 := hmom32_ge1 L
    refine ⟨hj32, hj2, ?_⟩
    have hpos : (9 / 200 : ℝ) < childDisp3 (3 / 2) (childRatio3 syrDensity L (-1)) :=
      lt_trans hfloor_gt hj32
    nlinarith
  -- Critical bulk exponent β_c(a) = 2 / (2 - a)
  · unfold criticalBulkExp; norm_num
  · unfold criticalBulkExp; norm_num
  · intro a β _ ha2
    unfold criticalBulkExp
    have hden : 0 < 2 - a := by linarith
    have hcoef : 1 - a / 2 = (2 - a) / 2 := by ring
    rw [hcoef]
    have hpos : 0 < (2 - a) / 2 := by linarith
    constructor
    · intro h
      rw [div_lt_iff₀ hden]; linarith
    · intro h
      rw [div_lt_iff₀ hden] at h; linarith

-- =================================================================================================
-- SECTION 3: Exact `4`-Band `h`-Stratified Martingale Decomposition (`0 | (0, a] | (a, b] | > b`)
-- =================================================================================================

/-- **Theorem 3 (Exact `4`-Band `h`-Stratified Martingale Decomposition `[OB1]`)**:
For ANY finite probability space `α`, nonnegative density `h : α → ℝ` (`E_λ[h] = 1`), band
thresholds `0 < a < b`, and any nonnegative dispersion `g : α → ℝ` with `h y = 0 → g y = 0`:
1. Exact 4-band partition of unity `1 = ∑_{i : Fin 4} prob_i`, with `0 ≤ prob_i`;
2. Exact zero-band vanishing (`bandAvg h a b 0 g = 0` and `bandAvg h a b 0 (h^α · g) = 0`);
3. Exact 3-positive-band additive splits for `E_λ[g]` and `Δ = E_λ[h^α · g]`;
4. Exact Markov tail cap `prob(> b) ≤ 1 / b` (at `b = 2`: `prob(> 2) ≤ 1 / 2`);
5. Exact band-amplification inequalities for all `α > 0`:
   - low band `(0, a]`: `Δ_1 ≤ a^α · E_1[g]`,
   - middle band `(a, b]`: `a^α · E_2[g] ≤ Δ_2 ≤ b^α · E_2[g]`,
   - spike band `> b`: `b^α · E_3[g] ≤ Δ_3`. -/
theorem wall_one_h_stratified_martingale_decomposition
    {α : Type*} [Fintype α] [Nonempty α]
    (h g : α → ℝ) (hh_nn : ∀ y, 0 ≤ h y) (hmean1 : uniformMean h = 1)
    (hg_nn : ∀ y, 0 ≤ g y) (hg0 : ∀ y, h y = 0 → g y = 0)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    -- (1) Exact 4-band partition of unity
    ((∑ i : Fin 4, bandAvg h a b i (fun _ => 1)) = 1 ∧
      ∀ i : Fin 4, 0 ≤ bandAvg h a b i (fun _ => 1)) ∧
    -- (2) Zero-band vanishing
    (bandAvg h a b 0 g = 0 ∧
      ∀ s : ℝ, 0 < s → bandAvg h a b 0 (fun y => (h y) ^ s * g y) = 0) ∧
    -- (3) Exact 3-positive-band additive splits
    (uniformMean g = bandAvg h a b 1 g + bandAvg h a b 2 g + bandAvg h a b 3 g ∧
      ∀ s : ℝ, 0 < s →
        uniformMean (fun y => (h y) ^ s * g y) =
          bandAvg h a b 1 (fun y => (h y) ^ s * g y) +
          bandAvg h a b 2 (fun y => (h y) ^ s * g y) +
          bandAvg h a b 3 (fun y => (h y) ^ s * g y)) ∧
    -- (4) Exact Markov tail cap on the spike band > b
    (bandAvg h a b 3 (fun _ => 1) ≤ 1 / b) ∧
    -- (5) Exact band-amplification inequalities for all s > 0
    (∀ s : ℝ, 0 < s →
      bandAvg h a b 1 (fun y => (h y) ^ s * g y) ≤ a ^ s * bandAvg h a b 1 g ∧
      a ^ s * bandAvg h a b 2 g ≤ bandAvg h a b 2 (fun y => (h y) ^ s * g y) ∧
      bandAvg h a b 2 (fun y => (h y) ^ s * g y) ≤ b ^ s * bandAvg h a b 2 g ∧
      b ^ s * bandAvg h a b 3 g ≤ bandAvg h a b 3 (fun y => (h y) ^ s * g y)) := by
  have hb_pos : 0 < b := lt_trans ha hab
  have hpart : ∀ f : α → ℝ, uniformMean f = ∑ i : Fin 4, bandAvg h a b i f := by
    intro f
    unfold bandAvg uniformMean
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_ite_eq Finset.univ (hBand a b (h y)) (fun _ => f y)]
    simp
  have hband0_zero : ∀ y : α, hBand a b (h y) = 0 → h y = 0 := by
    intro y hy
    unfold hBand at hy
    by_cases hle0 : h y ≤ 0
    · exact le_antisymm hle0 (hh_nn y)
    · exfalso
      simp only [hle0, ↓reduceIte] at hy
      split_ifs at hy <;> exact absurd hy (by decide)
  have hband1_le : ∀ y : α, hBand a b (h y) = 1 → h y ≤ a := by
    intro y hy
    unfold hBand at hy
    by_cases hle0 : h y ≤ 0
    · simp only [hle0, ↓reduceIte] at hy; exact absurd hy (by decide)
    · simp only [hle0, ↓reduceIte] at hy
      by_cases hlea : h y ≤ a
      · exact hlea
      · simp only [hlea, ↓reduceIte] at hy
        split_ifs at hy <;> exact absurd hy (by decide)
  have hband2_bounds : ∀ y : α, hBand a b (h y) = 2 → a ≤ h y ∧ h y ≤ b := by
    intro y hy
    unfold hBand at hy
    by_cases hle0 : h y ≤ 0
    · simp only [hle0, ↓reduceIte] at hy; exact absurd hy (by decide)
    · simp only [hle0, ↓reduceIte] at hy
      by_cases hlea : h y ≤ a
      · simp only [hlea, ↓reduceIte] at hy; exact absurd hy (by decide)
      · simp only [hlea, ↓reduceIte] at hy
        by_cases hleb : h y ≤ b
        · exact ⟨le_of_not_ge hlea, hleb⟩
        · simp only [hleb, ↓reduceIte] at hy; exact absurd hy (by decide)
  have hband3_ge : ∀ y : α, hBand a b (h y) = 3 → b ≤ h y := by
    intro y hy
    unfold hBand at hy
    by_cases hle0 : h y ≤ 0
    · simp only [hle0, ↓reduceIte] at hy; exact absurd hy (by decide)
    · simp only [hle0, ↓reduceIte] at hy
      by_cases hlea : h y ≤ a
      · simp only [hlea, ↓reduceIte] at hy; exact absurd hy (by decide)
      · simp only [hlea, ↓reduceIte] at hy
        by_cases hleb : h y ≤ b
        · simp only [hleb, ↓reduceIte] at hy; exact absurd hy (by decide)
        · exact le_of_not_ge hleb
  have h0g : bandAvg h a b 0 g = 0 := by
    unfold bandAvg uniformMean
    suffices ∑ y : α, (if hBand a b (h y) = 0 then g y else 0) = 0 by simp [this]
    refine Finset.sum_eq_zero fun y _ => ?_
    split_ifs with hb0
    · exact hg0 y (hband0_zero y hb0)
    · rfl
  have h0hs : ∀ s : ℝ, 0 < s → bandAvg h a b 0 (fun y => (h y) ^ s * g y) = 0 := by
    intro s hs
    unfold bandAvg uniformMean
    suffices ∑ y : α, (if hBand a b (h y) = 0 then (h y) ^ s * g y else 0) = 0 by simp [this]
    refine Finset.sum_eq_zero fun y _ => ?_
    split_ifs with hb0
    · rw [hband0_zero y hb0, Real.zero_rpow hs.ne', zero_mul]
    · rfl
  refine ⟨⟨?_, ?_⟩, ⟨h0g, h0hs⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← hpart (fun _ => 1)]
    unfold uniformMean
    have hN : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    field_simp [hN]
  · intro i
    unfold bandAvg uniformMean
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => ?_)
    split_ifs <;> norm_num
  · rw [hpart g, Fin.sum_univ_four, h0g, zero_add]
  · intro s hs
    rw [hpart (fun y => (h y) ^ s * g y), Fin.sum_univ_four, h0hs s hs, zero_add]
  · -- Markov tail cap: b * bandAvg 3 1 ≤ E_λ[h] = 1
    have hmul : b * bandAvg h a b 3 (fun _ => 1) ≤ uniformMean h := by
      unfold bandAvg uniformMean
      rw [← mul_assoc, mul_comm b, mul_assoc, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by positivity)
      split_ifs with hb3
      · rw [mul_one]; exact hband3_ge y hb3
      · rw [mul_zero]; exact hh_nn y
    rw [hmean1] at hmul
    exact (le_div_iff₀' hb_pos).mpr hmul
  · intro s hs
    have hscale : ∀ (c : ℝ) (i : Fin 4),
        c * bandAvg h a b i g = uniformMean (fun y => if hBand a b (h y) = i then c * g y else 0) := by
      intro c i
      unfold bandAvg uniformMean
      rw [← mul_assoc, mul_comm c, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by
        by_cases hb : hBand a b (h y) = i <;> simp [hb]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hscale (a ^ s) 1]
      unfold bandAvg uniformMean
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by positivity)
      split_ifs with hb1
      · exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (hh_nn y) (hband1_le y hb1) hs.le) (hg_nn y)
      · exact le_refl 0
    · rw [hscale (a ^ s) 2]
      unfold bandAvg uniformMean
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by positivity)
      split_ifs with hb2
      · exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow ha.le (hband2_bounds y hb2).1 hs.le) (hg_nn y)
      · exact le_refl 0
    · rw [hscale (b ^ s) 2]
      unfold bandAvg uniformMean
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by positivity)
      split_ifs with hb2
      · exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (hh_nn y) (hband2_bounds y hb2).2 hs.le) (hg_nn y)
      · exact le_refl 0
    · rw [hscale (b ^ s) 3]
      unfold bandAvg uniformMean
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by positivity)
      split_ifs with hb3
      · exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hb_pos.le (hband3_ge y hb3) hs.le) (hg_nn y)
      · exact le_refl 0

-- =================================================================================================
-- SECTION 4: Mandatory Sharp Calibrations & Concrete Syracuse Numerical Controls (`[OB1]`)
-- =================================================================================================

/-- **Theorem 4 (Sharp `4`-Band Spike-Dominance & Barrier `#72` Numerical Calibration `[OB1]`)**:
1. Explicit `Fin 8` exact-rational `4`-band model (`0 | (0, 1/2] | (1/2, 2] | > 2`) with
   `h = (0, 0, 0, 1/4, 1/4, 1/4, 1, 25/4)` (`E_λ[h] = 1`):
   - Band `3` (`> 2`) occupies only `1/8 = 12.5%` of states,
   - Band `3` carries **`250/261 > 94/100`** (`95.8%`) of `Δ_L^{(3/2)}`,
   - Yet ALL three positive bands decay simultaneously as `O(1 / (L + 1)^2)` (`E_λ[g] = 3 / (4 (L+1)^2)`,
     `Δ_L^{(3/2)} = 261 / (64 (L+1)^2)`);
2. Explicit `s = 2, 3` eigenvalue checks (`syrLambdaFactor 2 = 1`, `syrLambdaFactor 3 = 9 / 7 > 1`)
   and exact `L = 1` Syracuse `L^2` moment (`densityMoment3 2 syrDensity 1 = 5 / 3`,
   `syrDensity 2 (-1) = 22 / 7`). -/
theorem wall_one_stratified_spike_dominance_and_barrier72_calibrations :
    let h8 : Fin 8 → ℝ := fun i =>
      if i.val < 3 then 0 else if i.val < 6 then 1 / 4 else if i.val = 6 then 1 else 25 / 4
    let g8 : ℕ → Fin 8 → ℝ := fun L i =>
      if i.val < 3 then 0
      else if i.val < 7 then 1 / ((L + 1 : ℕ) : ℝ) ^ 2
      else 2 / ((L + 1 : ℕ) : ℝ) ^ 2
    uniformMean h8 = 1 ∧
    bandAvg h8 (1 / 2) 2 3 (fun _ => 1) = 1 / 8 ∧
    (∀ L : ℕ,
      let Δ := uniformMean (fun i => (h8 i) ^ (3 / 2 : ℝ) * g8 L i)
      let Δ3 := bandAvg h8 (1 / 2) 2 3 (fun i => (h8 i) ^ (3 / 2 : ℝ) * g8 L i)
      uniformMean (g8 L) = 3 / (4 * ((L + 1 : ℕ) : ℝ) ^ 2) ∧
      Δ = 261 / (64 * ((L + 1 : ℕ) : ℝ) ^ 2) ∧
      Δ3 = 250 / (64 * ((L + 1 : ℕ) : ℝ) ^ 2) ∧
      Δ3 / Δ = 250 / 261 ∧
      (94 / 100 : ℝ) < Δ3 / Δ) ∧
    (syrLambdaFactor 2 = 1 ∧ syrLambdaFactor 3 = 9 / 7 ∧
      densityMoment3 2 syrDensity 1 = 5 / 3 ∧ syrDensity 2 (-1) = 22 / 7) := by
  intro h8 g8
  have hp0 : (0 : ℝ) ^ (3 / 2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
  have hp14 : (1 / 4 : ℝ) ^ (3 / 2 : ℝ) = 1 / 8 := by
    have hsq : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]; norm_num
    rw [hsq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have : (2 : ℝ) * (3 / 2) = (3 : ℕ) := by norm_num
    rw [this, Real.rpow_natCast]; norm_num
  have hp1 : (1 : ℝ) ^ (3 / 2 : ℝ) = 1 := Real.one_rpow _
  have hp254 : (25 / 4 : ℝ) ^ (3 / 2 : ℝ) = 125 / 8 := by
    have hsq : (25 / 4 : ℝ) = (5 / 2 : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]; norm_num
    rw [hsq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5 / 2)]
    have : (2 : ℝ) * (3 / 2) = (3 : ℕ) := by norm_num
    rw [this, Real.rpow_natCast]; norm_num
  have hsum8 : ∀ f : Fin 8 → ℝ,
      ∑ i : Fin 8, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
    intro f
    rw [Fin.sum_univ_eight]
  have hband_vals :
      hBand (1 / 2) 2 (h8 0) = 0 ∧ hBand (1 / 2) 2 (h8 1) = 0 ∧ hBand (1 / 2) 2 (h8 2) = 0 ∧
      hBand (1 / 2) 2 (h8 3) = 1 ∧ hBand (1 / 2) 2 (h8 4) = 1 ∧ hBand (1 / 2) 2 (h8 5) = 1 ∧
      hBand (1 / 2) 2 (h8 6) = 2 ∧ hBand (1 / 2) 2 (h8 7) = 3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · unfold hBand; dsimp only [h8]; norm_num
  have hmean : uniformMean h8 = 1 := by
    unfold uniformMean; rw [hsum8, Fintype.card_fin]; dsimp only [h8]; norm_num
  have hp3 : bandAvg h8 (1 / 2) 2 3 (fun _ => 1) = 1 / 8 := by
    unfold bandAvg uniformMean
    rw [hsum8, Fintype.card_fin]
    rcases hband_vals with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
    rw [b0, b1, b2, b3, b4, b5, b6, b7]
    norm_num
  have hlam3 : syrLambdaFactor 3 = 9 / 7 := by
    unfold syrLambdaFactor
    have h32 : (3 : ℝ) ^ ((3 : ℝ) - 1) = 9 := by
      have : (3 : ℝ) - 1 = 2 := by norm_num
      rw [this, Real.rpow_two]; norm_num
    have h23 : (2 : ℝ) ^ (3 : ℝ) = 8 := by
      have : (3 : ℝ) = (3 : ℕ) := by norm_num
      rw [this, Real.rpow_natCast]; norm_num
    rw [h32, h23]; norm_num
  have hmom2_1 : densityMoment3 2 syrDensity 1 = 5 / 3 := by
    unfold densityMoment3 uniformMean
    have hcard : Fintype.card (ZMod (3 ^ 1)) = 3 := by simp
    rw [hcard]
    have huniv : (Finset.univ : Finset (ZMod (3 ^ 1))) = {0, 1, -1} := by decide
    have h01 : (0 : ZMod (3 ^ 1)) ∉ ({1, -1} : Finset (ZMod (3 ^ 1))) := by decide
    have h12 : (1 : ZMod (3 ^ 1)) ∉ ({-1} : Finset (ZMod (3 ^ 1))) := by decide
    rw [huniv, Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton]
    rcases wall_one_syracuse_density_exact_martingale_support_and_neg_one_growth.2.2.2.2.2 with
      ⟨h10, h11, h1m1, _, _⟩
    rw [h10, h11, h1m1, Real.rpow_two, Real.rpow_two, Real.rpow_two]
    norm_num
  refine ⟨hmean, hp3, ?_,
    wall_one_universal_holder_barrier_72_two_sided_pinch.1.1, hlam3, hmom2_1,
    wall_one_syracuse_density_exact_martingale_support_and_neg_one_growth.2.2.2.2.2.2.2.2.1⟩
  intro L Δ Δ3
  set n : ℝ := ((L + 1 : ℕ) : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr (Nat.succ_pos L)
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hn_cast : n = (L : ℝ) + 1 := by dsimp only [n]; push_cast; ring
  have hg_avg : uniformMean (g8 L) = 3 / (4 * n ^ 2) := by
    unfold uniformMean; rw [hsum8, Fintype.card_fin]; dsimp only [g8]
    norm_num; field_simp [hn_ne]; rw [hn_cast]; ring
  have hΔ_eq : Δ = 261 / (64 * n ^ 2) := by
    dsimp only [Δ]; unfold uniformMean; rw [hsum8, Fintype.card_fin]; dsimp only [h8, g8]
    norm_num [hp0, hp14, hp1, hp254]
    field_simp [hn_ne]; rw [hn_cast]; ring
  have hΔ3_eq : Δ3 = 250 / (64 * n ^ 2) := by
    dsimp only [Δ3]; unfold bandAvg uniformMean; rw [hsum8, Fintype.card_fin]
    rcases hband_vals with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
    rw [b0, b1, b2, b3, b4, b5, b6, b7]
    dsimp only [h8, g8]
    norm_num [hp254]
    field_simp [hn_ne]; rw [hn_cast]; ring
  have hrat : Δ3 / Δ = 250 / 261 := by
    rw [hΔ3_eq, hΔ_eq]; field_simp [hn_ne]
  exact ⟨hg_avg, hΔ_eq, hΔ3_eq, hrat, by rw [hrat]; norm_num⟩

-- =================================================================================================
-- SECTION 5: Unified Wave 45 Grand Master Capstone
-- =================================================================================================

/-- **Wave 45 Grand Master Capstone (`[OB1]` — Pure Wall-1 Universal Hölder Barrier `#72`,
Exact Constructive Syracuse `x = -1` Floor, `s > 2` Exponential Blowup, & `h`-Stratification)**:
Unifies all four pillars with zero `Collatz/` dependencies and zero finite lookup tables:
1. Constructive Tao Syracuse density `syrDensity`: exact `3`-adic projective martingale, exact
   support `h_L(u) > 0 ↔ u.val % 3 ≠ 0` (no `(3, 0, 0)` splits for `L ≥ 1`), and strict `x = -1`
   growth `r_2(-1) > 3/2`, `h_L(-1) ≥ (3/2)^L` (`h_2(-1) = 22/7`);
2. Universal Two-Sided Hölder Barrier `#72`:
   - Left pinch (`1 ≤ q < 4`, `s = 3p/2 > 2`): exact `Λ_s = 3^{s-1}/(2^s - 1)` super-multiplicativity,
     `Λ_2 = 1`, `Λ_s > 1 ∀ s > 2`, exponential blowup `‖h_L^{3/2}‖_p → ∞` for EVERY `p > 4/3`;
   - Right endpoint (`q = ∞`): unconditional `x = -1` Jensen floor
     `g_{3/2}(r_L(-1)) > (√6 + √3)/4 - 1 > 9/200` and `H_L(1, ∞) > 9/200` for EVERY `L ≥ 1`;
   - Escape comparison: `β_c(1) = 2` vs `β_c(3/2) = 4`;
3. Exact `4`-band `h`-stratified martingale decomposition (`0 | (0, a] | (a, b] | > b`) with
   zero-band vanishing, Markov cap `prob(> b) ≤ 1/b`, and spike amplification `b^s E_3[g] ≤ Δ_3`;
4. Sharp `4`-band spike-dominance witness (`12.5%` states carrying `250/261 > 94%` of `Δ_L^{(3/2)}`)
   and exact `L = 1, 2` Syracuse controls. -/
theorem wall_one_wave45_holder_barrier_72_syracuse_floor_and_stratification_master :
    -- (1) Constructive Syracuse martingale, support (no (3,0,0) splits), & x = -1 growth
    (IsProjectiveDensity3 syrDensity ∧
      (∀ L : ℕ, 1 ≤ L → ∀ u : ZMod (3 ^ L), 0 < syrDensity L u ↔ u.val % 3 ≠ 0) ∧
      (∀ L : ℕ, 1 ≤ L → (3 / 2 : ℝ) < childRatio3 syrDensity L (-1) 2) ∧
      (∀ L : ℕ, (3 / 2 : ℝ) ^ L ≤ syrDensity L (-1))) ∧
    -- (2) Universal Two-Sided Hölder Barrier #72 (all 1 ≤ q < 4 AND q = ∞) & β_c escape
    (syrLambdaFactor 2 = 1 ∧
      (∀ p : ℝ, 4 / 3 < p → ∀ M : ℝ, ∃ L : ℕ,
        M < (densityMoment3 ((3 / 2 : ℝ) * p) syrDensity L) ^ (1 / p)) ∧
      (∀ L : ℕ, 1 ≤ L →
        (Real.sqrt 6 + Real.sqrt 3) / 4 - 1 < childDisp3 (3 / 2) (childRatio3 syrDensity L (-1)) ∧
        (9 / 200 : ℝ) < densityMoment3 (3 / 2) syrDensity L *
          childDisp3 (3 / 2) (childRatio3 syrDensity L (-1))) ∧
      criticalBulkExp 1 = 2 ∧ criticalBulkExp (3 / 2) = 4) ∧
    -- (3) Exact 4-band h-stratification
    (∀ (α : Type) [Fintype α] [Nonempty α] (h g : α → ℝ),
      (∀ y, 0 ≤ h y) → uniformMean h = 1 → (∀ y, 0 ≤ g y) → (∀ y, h y = 0 → g y = 0) →
      ∀ a b : ℝ, 0 < a → a < b →
        bandAvg h a b 3 (fun _ => 1) ≤ 1 / b ∧
        uniformMean g = bandAvg h a b 1 g + bandAvg h a b 2 g + bandAvg h a b 3 g ∧
        ∀ s : ℝ, 0 < s → b ^ s * bandAvg h a b 3 g ≤ bandAvg h a b 3 (fun y => (h y) ^ s * g y)) ∧
    -- (4) Sharp spike-dominance & exact Syracuse numerical calibrations
    ((94 / 100 : ℝ) < 250 / 261 ∧ syrLambdaFactor 3 = 9 / 7 ∧
      densityMoment3 2 syrDensity 1 = 5 / 3 ∧ syrDensity 2 (-1) = 22 / 7) := by
  rcases wall_one_syracuse_density_exact_martingale_support_and_neg_one_growth with
    ⟨hproj, hsupp, _, hneg1, hpow, _, _, _, h2m1, _⟩
  rcases wall_one_universal_holder_barrier_72_two_sided_pinch with
    ⟨⟨hlam2, _, _, hleft, _⟩, ⟨_, hright⟩, hbc1, hbc32, _⟩
  rcases wall_one_stratified_spike_dominance_and_barrier72_calibrations with
    ⟨_, _, _, _, hlam3, hmom21, _⟩
  refine ⟨⟨hproj, hsupp, fun L hL => (hneg1 L hL).2, hpow⟩,
    ⟨hlam2, fun p hp => (hleft p hp).2.2,
      fun L hL => ⟨(hright L hL).1, (hright L hL).2.2⟩, hbc1, hbc32⟩,
    ?_, ⟨by norm_num, hlam3, hmom21, h2m1⟩⟩
  intro α _ _ h g hh hm hg hg0 a b ha hab
  rcases wall_one_h_stratified_martingale_decomposition h g hh hm hg hg0 ha hab with
    ⟨_, _, ⟨hsp, _⟩, hmark, hamp⟩
  exact ⟨hmark, hsp, fun s hs => (hamp s hs).2.2.2⟩

end WallOneHolderBarrier72ExactSyracuseNegOneFloorAndStratifiedDispersion

end
