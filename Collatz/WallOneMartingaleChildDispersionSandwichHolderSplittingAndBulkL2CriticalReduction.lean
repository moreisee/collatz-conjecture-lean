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
# Wall 1 — Exact All-`α` Martingale Child-Dispersion Dissection, Zero-Log Pointwise Sandwich,
# Universal Hölder Splitting, & `shellL2`-Bulk Criticality Reduction (`[OA1]`)

100% pure real-valued Wall-1 theory (no `Collatz/` dependencies, no finite lookup tables):
- **Section 0**: `q`-adic projective density trees `h_L : ZMod (q^L) → ℝ`, child ratio vectors
  `r_d = h_{L+1}(y + d q^L) / h_L(y)`, local dispersions `g_α(r), g_1(r), g_2(r)`, and martingale
  increments `Δ_L^{(α)}, δ_L, shellL2_L`.
- **Section 1**: Exact all-`α` martingale child-dispersion identity `Δ_L^{(α)} = E_λ[h_L^α · g_α(r)]`,
  exact covariance split `Δ_L^{(α)} = E_λ[h_L^α] · E_λ[g_α(r)] + Cov_λ(h_L^α, g_α(r))`, exact
  `α = 1, 3/2, 2` specializations (`δ_L`, `Δ_L^{(3/2)}`, `shellL2_L`), and telescoping conservation.
- **Section 2**: Exact pointwise all-`α ∈ (1, 2]` child-dispersion sandwich:
  - 1-line algebraic identity `(1/2) g_2(r) - g_{3/2}(r) = (1/2) mean_d[r_d (√r_d - 1)^2] ≥ 0`
    with exact equality iff `∀ d, r_d = 1`;
  - Zero-logarithm refined Taylor floor `(α(α-1)/2) mean_d[max(r_d, 1)^{α-2} (r_d - 1)^2] ≤ g_α(r)`
    and exact Hölder/linearized ceiling `g_α(r) ≤ (1 + g_2(r))^{α-1} - 1 ≤ (α - 1) g_2(r)`;
  - Exact KL bridge `(α - 1) g_1(r) ≤ log(1 + g_α(r)) ≤ g_α(r)` and aggregated martingale bounds.
- **Section 3**: Zero-logarithm finite Young/Hölder inequalities, universal unweighted Hölder
  splitting `Δ_L^{(α)} ≤ (E_λ[h_L^{α p}])^{1/p} (E_λ[g_α^{p'}])^{1/p'}` (including `p = 4/3, p' = 4`
  at `α = 3/2`), AND the new `shellL2`-linked bulk-dispersion reductions
  `Δ_L^{(α)} ≤ (α - 1) (shellL2_L)^{α/2} (E_λ[g_2(r_L)])^{1 - α/2}` (`α ∈ (1, 2)`) and
  `δ_L ≤ √(shellL2_L) · √(E_λ[g_2(r_L)])`, giving conditional uniform `L^α` / finite-KL bounds
  under `L^2`-criticality + bulk summability (`β > 2` critical threshold).
- **Section 4**: Three mandatory sharp calibrations & falsifications:
  - (4A) Exact rational positive-covariance yet faster-decay calibration (`h = (1/25, 49/25)`)
    documenting `[OA1]`'s refutation of the spike–split decorrelation hypothesis;
  - (4B) Exact `q = 3` child split `r = (1/9, 1/9, 25/9)` proving strict separation
    `0 < 176/405 = LB_{3/2} < 46/81 = g_{3/2} < √209/9 - 1 < 64/81 = g_2/2`;
  - (4C) Exact `β_c = 2` criticality boundary calibration (uniformly bounded `∑ 1/(j+1)^2 < 2`
    versus unbounded harmonic `∑_{j < 2^k} 1/(j+1) ≥ 1 + k/2`).
- **Section 5**: Unified Wave 44 Grand Master Capstone.
-/

@[expose] public section

namespace WallOneMartingaleChildDispersionSandwichHolderSplittingAndBulkL2CriticalReduction

open Finset BigOperators

-- =================================================================================================
-- SECTION 0: `q`-Adic Projective Density Trees, Child Ratios, Local Dispersions, & Martingale Sums
-- =================================================================================================

/-- Canonical `q`-adic child lift `(y, d) ↦ y + d · q^L` in `ZMod (q^(L+1))`. -/
def qAdicChild (q L : ℕ) (y : ZMod (q ^ L)) (d : Fin q) : ZMod (q ^ (L + 1)) :=
  ((y.val + d.val * q ^ L : ℕ) : ZMod (q ^ (L + 1)))

/-- A projective density martingale `h_L : ZMod (q^L) → ℝ` with unit root and exact child average. -/
def IsProjectiveDensity (q : ℕ) [NeZero q] (h : ∀ L : ℕ, ZMod (q ^ L) → ℝ) : Prop :=
  (∀ L x, 0 ≤ h L x) ∧
  h 0 0 = 1 ∧
  (∀ L y, (1 / (q : ℝ)) * ∑ d : Fin q, h (L + 1) (qAdicChild q L y d) = h L y)

/-- Uniform average `E_λ[f] = (1/|α|) ∑_x f(x)` on a finite space. -/
noncomputable def uniformMean {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (1 / (Fintype.card α : ℝ)) * ∑ x, f x

/-- Uniform covariance `Cov_λ(f, g) = E_λ[(f - E_λ[f])(g - E_λ[g])]`. -/
noncomputable def uniformCov {α : Type*} [Fintype α] (f g : α → ℝ) : ℝ :=
  uniformMean (fun x => (f x - uniformMean f) * (g x - uniformMean g))

/-- Normalized child split `r_d = h_{L+1}(y + d q^L) / h_L(y)` (with `1` convention when `h_L(y) = 0`). -/
noncomputable def childRatio (q : ℕ) [NeZero q] (h : ∀ L : ℕ, ZMod (q ^ L) → ℝ)
    (L : ℕ) (y : ZMod (q ^ L)) (d : Fin q) : ℝ :=
  if h L y = 0 then 1 else h (L + 1) (qAdicChild q L y d) / h L y

/-- Local `a`-th power child dispersion `g_a(r) = (1/q) ∑_d r_d^a - 1`. -/
noncomputable def childDisp (q : ℕ) (a : ℝ) (r : Fin q → ℝ) : ℝ :=
  (1 / (q : ℝ)) * (∑ d : Fin q, (r d) ^ a) - 1

/-- Local KL (`α = 1`) child dispersion `g_1(r) = (1/q) ∑_d r_d log r_d`. -/
noncomputable def childDispOne (q : ℕ) (r : Fin q → ℝ) : ℝ :=
  (1 / (q : ℝ)) * ∑ d : Fin q, r d * Real.log (r d)

/-- Local `L^2` (`α = 2`) child dispersion `g_2(r) = (1/q) ∑_d r_d^2 - 1`. -/
noncomputable def childDispTwo (q : ℕ) (r : Fin q → ℝ) : ℝ :=
  (1 / (q : ℝ)) * (∑ d : Fin q, (r d) ^ 2) - 1

/-- Zero-logarithm refined Taylor floor `(a(a-1)/2) · (1/q) ∑_d max(r_d, 1)^{a-2} (r_d - 1)^2`. -/
noncomputable def childTaylorFloor (q : ℕ) (a : ℝ) (r : Fin q → ℝ) : ℝ :=
  (a * (a - 1) / 2) * ((1 / (q : ℝ)) * ∑ d : Fin q, (max (r d) 1) ^ (a - 2) * (r d - 1) ^ 2)

/-- Density `a`-th moment `E_λ[h_L^a]`. -/
noncomputable def densityMoment (q : ℕ) [NeZero q] (a : ℝ)
    (h : ∀ L : ℕ, ZMod (q ^ L) → ℝ) (L : ℕ) : ℝ :=
  uniformMean (fun x : ZMod (q ^ L) => (h L x) ^ a)

/-- Density KL divergence `F_L = E_λ[h_L log h_L]`. -/
noncomputable def densityKL (q : ℕ) [NeZero q]
    (h : ∀ L : ℕ, ZMod (q ^ L) → ℝ) (L : ℕ) : ℝ :=
  uniformMean (fun x : ZMod (q ^ L) => h L x * Real.log (h L x))

/-- Martingale `a`-th moment increment `Δ_L^{(a)} = E_λ[h_{L+1}^a] - E_λ[h_L^a]`. -/
noncomputable def martingaleIncr (q : ℕ) [NeZero q] (a : ℝ)
    (h : ∀ L : ℕ, ZMod (q ^ L) → ℝ) (L : ℕ) : ℝ :=
  densityMoment q a h (L + 1) - densityMoment q a h L

/-- Martingale KL increment `δ_L = F_{L+1} - F_L`. -/
noncomputable def klIncr (q : ℕ) [NeZero q]
    (h : ∀ L : ℕ, ZMod (q ^ L) → ℝ) (L : ℕ) : ℝ :=
  densityKL q h (L + 1) - densityKL q h L

/-- Martingale `L^2` shell increment `shellL2_L = E_λ[h_{L+1}^2] - E_λ[h_L^2]`. -/
noncomputable def shellL2Incr (q : ℕ) [NeZero q]
    (h : ∀ L : ℕ, ZMod (q ^ L) → ℝ) (L : ℕ) : ℝ :=
  martingaleIncr q 2 h L

/-- Scalar `a`-Bregman divergence at base `1`: `u^a - 1 - a(u - 1)`. -/
noncomputable def bregmanAtOne (a u : ℝ) : ℝ :=
  u ^ a - 1 - a * (u - 1)

-- Basic elementary lemmas

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)

private lemma zmod_pow_zero_eq_zero (q : ℕ) [NeZero q] (x : ZMod (q ^ 0)) : x = 0 := by
  have h : x.val < 1 := by simpa [pow_zero] using ZMod.val_lt x
  have hv : x.val = 0 := by omega
  rw [← ZMod.natCast_zmod_val x, hv]
  exact Nat.cast_zero

private lemma qAdicChild_bijective (q : ℕ) [NeZero q] (L : ℕ) :
    Function.Bijective (fun p : ZMod (q ^ L) × Fin q => qAdicChild q L p.1 p.2) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hpow : 0 < q ^ L := pow_pos hq L
  have hpow1 : 0 < q ^ (L + 1) := pow_pos hq (L + 1)
  have hlt : ∀ p : ZMod (q ^ L) × Fin q, p.1.val + p.2.val * q ^ L < q ^ (L + 1) := by
    intro ⟨y, d⟩
    have hy : y.val < q ^ L := ZMod.val_lt y
    have hd : d.val + 1 ≤ q := d.isLt
    calc
      y.val + d.val * q ^ L < q ^ L + d.val * q ^ L := Nat.add_lt_add_right hy _
      _ = (d.val + 1) * q ^ L := by ring
      _ ≤ q * q ^ L := Nat.mul_le_mul_right _ hd
      _ = q ^ (L + 1) := by rw [← pow_succ']
  have hinj : Function.Injective (fun p : ZMod (q ^ L) × Fin q => qAdicChild q L p.1 p.2) := by
    intro ⟨y1, d1⟩ ⟨y2, d2⟩ heq
    have hv1 : (qAdicChild q L y1 d1).val = y1.val + d1.val * q ^ L := by
      unfold qAdicChild
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt ⟨y1, d1⟩)]
    have hv2 : (qAdicChild q L y2 d2).val = y2.val + d2.val * q ^ L := by
      unfold qAdicChild
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt ⟨y2, d2⟩)]
    have hnat : y1.val + d1.val * q ^ L = y2.val + d2.val * q ^ L := by
      rw [← hv1, ← hv2]
      exact congrArg ZMod.val heq
    have hmod : y1.val = y2.val := by
      have h1 : (y1.val + d1.val * q ^ L) % q ^ L = y1.val := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (ZMod.val_lt y1)]
      have h2 : (y2.val + d2.val * q ^ L) % q ^ L = y2.val := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (ZMod.val_lt y2)]
      rw [← h1, ← h2, hnat]
    have hd_eq : d1.val = d2.val := by
      have hmul : d1.val * q ^ L = d2.val * q ^ L := by omega
      exact Nat.eq_of_mul_eq_mul_right hpow hmul
    have hy_eq : y1 = y2 := by
      have h1 : (y1.val : ZMod (q ^ L)) = y1 := ZMod.natCast_zmod_val y1
      have h2 : (y2.val : ZMod (q ^ L)) = y2 := ZMod.natCast_zmod_val y2
      rw [← h1, ← h2, hmod]
    exact Prod.ext hy_eq (Fin.ext hd_eq)
  have hcard : Fintype.card (ZMod (q ^ L) × Fin q) = Fintype.card (ZMod (q ^ (L + 1))) := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Fintype.card_fin, pow_succ]
  exact ⟨hinj, (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩ |>.2⟩

private lemma sum_zmod_succ_eq_child_sum (q : ℕ) [NeZero q] (L : ℕ)
    (F : ZMod (q ^ (L + 1)) → ℝ) :
    ∑ x : ZMod (q ^ (L + 1)), F x =
      ∑ y : ZMod (q ^ L), ∑ d : Fin q, F (qAdicChild q L y d) := by
  have hbij := qAdicChild_bijective q L
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)).symm

private lemma uniformMean_eq_prod_childMean (q : ℕ) [NeZero q] (L : ℕ)
    (F : ZMod (q ^ (L + 1)) → ℝ) :
    uniformMean F =
      uniformMean (fun y : ZMod (q ^ L) => (1 / (q : ℝ)) * ∑ d : Fin q, F (qAdicChild q L y d)) := by
  unfold uniformMean
  rw [sum_zmod_succ_eq_child_sum q L F, ← Finset.mul_sum]
  simp only [ZMod.card, Nat.cast_pow, pow_succ]
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hqL : ((q : ℝ) ^ L) ≠ 0 := pow_ne_zero L hq
  field_simp [hq, hqL]
  push_cast
  ring

private lemma uniformCov_eq_mean_mul_sub {α : Type*} [Fintype α] [Nonempty α] (f g : α → ℝ) :
    uniformCov f g = uniformMean (fun x => f x * g x) - uniformMean f * uniformMean g := by
  have hN : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold uniformCov uniformMean
  set mf := (1 / (Fintype.card α : ℝ)) * ∑ x, f x
  set mg := (1 / (Fintype.card α : ℝ)) * ∑ x, g x
  have hexp : ∀ x : α, (f x - mf) * (g x - mg) = f x * g x - mf * g x - mg * f x + mf * mg := by
    intro x; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsf : ∑ x, f x = (Fintype.card α : ℝ) * mf := by
    dsimp only [mf]; field_simp [hN]
  have hsg : ∑ x, g x = (Fintype.card α : ℝ) * mg := by
    dsimp only [mg]; field_simp [hN]
  rw [hsf, hsg]
  field_simp [hN]
  ring

private lemma uniformMean_nonneg {α : Type*} [Fintype α] (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ uniformMean f := by
  unfold uniformMean
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => hf x)

private lemma uniformMean_le {α : Type*} [Fintype α] (f g : α → ℝ) (hfg : ∀ x, f x ≤ g x) :
    uniformMean f ≤ uniformMean g := by
  unfold uniformMean
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hfg x) (by positivity)

private lemma uniformMean_const_mul {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    uniformMean (fun x => c * f x) = c * uniformMean f := by
  unfold uniformMean
  rw [← Finset.mul_sum]
  ring

private lemma uniformMean_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    uniformMean (fun x => f x + g x) = uniformMean f + uniformMean g := by
  unfold uniformMean
  rw [Finset.sum_add_distrib, mul_add]

private lemma uniformMean_sub {α : Type*} [Fintype α] (f g : α → ℝ) :
    uniformMean (fun x => f x - g x) = uniformMean f - uniformMean g := by
  unfold uniformMean
  rw [Finset.sum_sub_distrib, mul_sub]

private lemma uniformMean_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    uniformMean (fun _ : α => c) = c := by
  have hN : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold uniformMean
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hN]

-- =================================================================================================
-- SECTION 1: Exact All-`α` Martingale Child-Dispersion Identity, Covariance Split, & Telescoping
-- =================================================================================================

/-- Core child ratio properties on any projective density tree. -/
private lemma childRatio_props {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    (h : ∀ L : ℕ, ZMod (q ^ L) → ℝ) (hh : IsProjectiveDensity q h) (L : ℕ) (y : ZMod (q ^ L)) :
    (∀ d : Fin q, 0 ≤ childRatio q h L y d) ∧
    (1 / (q : ℝ)) * (∑ d : Fin q, childRatio q h L y d) = 1 ∧
    (∀ d : Fin q, h (L + 1) (qAdicChild q L y d) = h L y * childRatio q h L y d) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  by_cases hy0 : h L y = 0
  · refine ⟨fun d => by unfold childRatio; simp [hy0], ?_, fun d => ?_⟩
    · unfold childRatio
      simp only [hy0, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
      field_simp [hq_ne]
    · have hsum0 : ∑ c : Fin q, h (L + 1) (qAdicChild q L y c) = 0 := by
        have havg := hh.2.2 L y
        rw [hy0] at havg
        have : (1 / (q : ℝ)) ≠ 0 := one_div_ne_zero hq_ne
        exact (mul_eq_zero.mp havg).resolve_left this
      have hc0 : h (L + 1) (qAdicChild q L y d) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun c _ => hh.1 (L + 1) _).mp hsum0 d (Finset.mem_univ d)
      rw [hc0, hy0, zero_mul]
  · refine ⟨fun d => ?_, ?_, fun d => ?_⟩
    · unfold childRatio
      simp only [hy0, ↓reduceIte]
      exact div_nonneg (hh.1 (L + 1) _) (hh.1 L y)
    · unfold childRatio
      simp only [hy0, ↓reduceIte]
      rw [← Finset.sum_div, mul_div_assoc', hh.2.2 L y, div_self hy0]
    · unfold childRatio
      simp only [hy0, ↓reduceIte]
      exact (mul_div_cancel₀ _ hy0).symm

/-- **Theorem 1 (Exact All-`α` Martingale Child-Dispersion Identity, Covariance Split, & Telescoping `[OA1]`)**:
For EVERY `q ≥ 2` and EVERY projective density tree `h`:
1. Unit density conservation `E_λ[h_L] = 1` and unconditional child-ratio factorization;
2. Exact all-`a > 0` martingale increment identity `Δ_L^{(a)} = E_λ[h_L^a · g_a(r_L)]` and
   exact covariance split `Δ_L^{(a)} = E_λ[h_L^a] · E_λ[g_a(r_L)] + Cov_λ(h_L^a, g_a(r_L))`;
3. Exact `α = 1` (KL) and `α = 2` (`shellL2`) specializations:
   - `δ_L = E_λ[h_L · g_1(r_L)] = E_λ[g_1(r_L)] + Cov_λ(h_L, g_1(r_L))`,
   - `shellL2_L = E_λ[h_L^2 · g_2(r_L)] = E_λ[h_L^2] · E_λ[g_2(r_L)] + Cov_λ(h_L^2, g_2(r_L))`;
4. Exact telescoping conservation:
   `E_λ[h_L^a] = 1 + ∑_{j < L} Δ_j^{(a)}` (`∀ a > 0`) and `F_L = ∑_{j < L} δ_j`. -/
theorem wall_one_martingale_child_dispersion_identity_and_covariance_split
    (q : ℕ) [NeZero q] (hq : 2 ≤ q) (h : ∀ L : ℕ, ZMod (q ^ L) → ℝ)
    (hh : IsProjectiveDensity q h) :
    -- (1) Unit density conservation and child-ratio factorization
    (∀ L : ℕ, uniformMean (h L) = 1 ∧
      ∀ y : ZMod (q ^ L),
        (∀ d : Fin q, 0 ≤ childRatio q h L y d) ∧
        (1 / (q : ℝ)) * (∑ d : Fin q, childRatio q h L y d) = 1 ∧
        (∀ d : Fin q, h (L + 1) (qAdicChild q L y d) = h L y * childRatio q h L y d)) ∧
    -- (2) Exact all-a > 0 martingale identity and covariance split
    (∀ a : ℝ, 0 < a → ∀ L : ℕ,
      martingaleIncr q a h L =
        uniformMean (fun y : ZMod (q ^ L) => (h L y) ^ a * childDisp q a (childRatio q h L y)) ∧
      martingaleIncr q a h L =
        densityMoment q a h L * uniformMean (fun y : ZMod (q ^ L) => childDisp q a (childRatio q h L y)) +
        uniformCov (fun y : ZMod (q ^ L) => (h L y) ^ a)
          (fun y : ZMod (q ^ L) => childDisp q a (childRatio q h L y))) ∧
    -- (3) Exact α = 1 (KL) and α = 2 (shellL2) specializations
    (∀ L : ℕ,
      klIncr q h L =
        uniformMean (fun y : ZMod (q ^ L) => h L y * childDispOne q (childRatio q h L y)) ∧
      klIncr q h L =
        uniformMean (fun y : ZMod (q ^ L) => childDispOne q (childRatio q h L y)) +
        uniformCov (h L) (fun y : ZMod (q ^ L) => childDispOne q (childRatio q h L y)) ∧
      shellL2Incr q h L =
        uniformMean (fun y : ZMod (q ^ L) => (h L y) ^ 2 * childDispTwo q (childRatio q h L y)) ∧
      shellL2Incr q h L =
        densityMoment q 2 h L * uniformMean (fun y : ZMod (q ^ L) => childDispTwo q (childRatio q h L y)) +
        uniformCov (fun y : ZMod (q ^ L) => (h L y) ^ 2)
          (fun y : ZMod (q ^ L) => childDispTwo q (childRatio q h L y))) ∧
    -- (4) Exact telescoping conservation
    ((∀ a : ℝ, 0 < a → ∀ L : ℕ,
        densityMoment q a h L = 1 + ∑ j ∈ Finset.range L, martingaleIncr q a h j) ∧
      (∀ L : ℕ, densityKL q h L = ∑ j ∈ Finset.range L, klIncr q h j)) := by
  have hmean1 : ∀ L : ℕ, uniformMean (h L) = 1 := by
    intro L
    induction L with
    | zero =>
      unfold uniformMean
      have hcard : Fintype.card (ZMod (q ^ 0)) = 1 := by simp
      have hsum : ∑ x : ZMod (q ^ 0), h 0 x = h 0 0 := by
        have huniv : (Finset.univ : Finset (ZMod (q ^ 0))) = {0} := by
          ext x
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact zmod_pow_zero_eq_zero q x
        rw [huniv, Finset.sum_singleton]
      rw [hcard, hsum, hh.2.1]
      norm_num
    | succ L ih =>
      rw [uniformMean_eq_prod_childMean q L (h (L + 1))]
      have hfun : (fun y : ZMod (q ^ L) =>
          (1 / (q : ℝ)) * ∑ d : Fin q, h (L + 1) (qAdicChild q L y d)) = h L :=
        funext fun y => hh.2.2 L y
      rw [hfun, ih]
  have hmart : ∀ a : ℝ, 0 < a → ∀ L : ℕ,
      martingaleIncr q a h L =
        uniformMean (fun y : ZMod (q ^ L) => (h L y) ^ a * childDisp q a (childRatio q h L y)) := by
    intro a _ L
    unfold martingaleIncr densityMoment
    rw [uniformMean_eq_prod_childMean q L (fun x => (h (L + 1) x) ^ a), ← uniformMean_sub]
    congr 1
    ext y
    rcases childRatio_props hq h hh L y with ⟨hr_nn, _, hfact⟩
    have hpow : ∀ d : Fin q, (h (L + 1) (qAdicChild q L y d)) ^ a =
        (h L y) ^ a * (childRatio q h L y d) ^ a := by
      intro d
      rw [hfact d, Real.mul_rpow (hh.1 L y) (hr_nn d)]
    simp_rw [hpow, ← Finset.mul_sum]
    unfold childDisp
    ring
  have hkl : ∀ L : ℕ,
      klIncr q h L =
        uniformMean (fun y : ZMod (q ^ L) => h L y * childDispOne q (childRatio q h L y)) := by
    intro L
    unfold klIncr densityKL
    rw [uniformMean_eq_prod_childMean q L (fun x => h (L + 1) x * Real.log (h (L + 1) x)),
      ← uniformMean_sub]
    congr 1
    ext y
    rcases childRatio_props hq h hh L y with ⟨hr_nn, hr_avg, hfact⟩
    by_cases hy0 : h L y = 0
    · have hc0 : ∀ d : Fin q, h (L + 1) (qAdicChild q L y d) = 0 := fun d => by
        rw [hfact d, hy0, zero_mul]
      simp [hy0, hc0]
    · have hterm : ∀ d : Fin q,
          h (L + 1) (qAdicChild q L y d) * Real.log (h (L + 1) (qAdicChild q L y d)) =
            (h L y * Real.log (h L y)) * childRatio q h L y d +
            h L y * (childRatio q h L y d * Real.log (childRatio q h L y d)) := by
        intro d
        rw [hfact d]
        by_cases hr0 : childRatio q h L y d = 0
        · simp [hr0]
        · rw [Real.log_mul hy0 hr0]
          ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      unfold childDispOne
      have h1 : (1 / (q : ℝ)) * (h L y * Real.log (h L y) * ∑ d : Fin q, childRatio q h L y d) =
          h L y * Real.log (h L y) := by
        calc
          (1 / (q : ℝ)) * (h L y * Real.log (h L y) * ∑ d : Fin q, childRatio q h L y d)
              = (h L y * Real.log (h L y)) *
                  ((1 / (q : ℝ)) * ∑ d : Fin q, childRatio q h L y d) := by ring
          _ = h L y * Real.log (h L y) := by rw [hr_avg, mul_one]
      rw [mul_add, h1]
      ring
  refine ⟨fun L => ⟨hmean1 L, fun y => childRatio_props hq h hh L y⟩, ?_, ?_, ?_⟩
  · intro a ha L
    have hm := hmart a ha L
    refine ⟨hm, ?_⟩
    have hcov := uniformCov_eq_mean_mul_sub
      (fun y : ZMod (q ^ L) => (h L y) ^ a)
      (fun y : ZMod (q ^ L) => childDisp q a (childRatio q h L y))
    unfold densityMoment
    linarith
  · intro L
    have hk := hkl L
    have hcov1 := uniformCov_eq_mean_mul_sub (h L)
      (fun y : ZMod (q ^ L) => childDispOne q (childRatio q h L y))
    rw [hmean1 L, one_mul] at hcov1
    have h2 : shellL2Incr q h L =
        uniformMean (fun y : ZMod (q ^ L) => (h L y) ^ 2 * childDispTwo q (childRatio q h L y)) := by
      unfold shellL2Incr
      rw [hmart 2 (by norm_num) L]
      congr 1; ext y
      rw [Real.rpow_two]
      unfold childDisp childDispTwo
      simp_rw [Real.rpow_two]
    have hcov2 := uniformCov_eq_mean_mul_sub
      (fun y : ZMod (q ^ L) => (h L y) ^ 2)
      (fun y : ZMod (q ^ L) => childDispTwo q (childRatio q h L y))
    have hdm2 : densityMoment q 2 h L = uniformMean (fun y : ZMod (q ^ L) => (h L y) ^ 2) := by
      unfold densityMoment
      congr 1; ext y; exact Real.rpow_two (h L y)
    refine ⟨hk, by linarith, h2, by rw [hdm2]; linarith⟩
  · refine ⟨?_, ?_⟩
    · intro a ha L
      induction L with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, add_zero]
        unfold densityMoment uniformMean
        have hcard : Fintype.card (ZMod (q ^ 0)) = 1 := by simp
        have hsum : ∑ x : ZMod (q ^ 0), (h 0 x) ^ a = (h 0 0) ^ a := by
          have huniv : (Finset.univ : Finset (ZMod (q ^ 0))) = {0} := by
            ext x
            simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
            exact zmod_pow_zero_eq_zero q x
          rw [huniv, Finset.sum_singleton]
        rw [hcard, hsum, hh.2.1, Real.one_rpow]
        norm_num
      | succ L ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ← ih]
        unfold martingaleIncr
        ring
    · intro L
      induction L with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        unfold densityKL uniformMean
        have hcard : Fintype.card (ZMod (q ^ 0)) = 1 := by simp
        have hsum : ∑ x : ZMod (q ^ 0), h 0 x * Real.log (h 0 x) = h 0 0 * Real.log (h 0 0) := by
          have huniv : (Finset.univ : Finset (ZMod (q ^ 0))) = {0} := by
            ext x
            simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
            exact zmod_pow_zero_eq_zero q x
          rw [huniv, Finset.sum_singleton]
        rw [hcard, hsum, hh.2.1, Real.log_one]
        norm_num
      | succ L ih =>
        rw [Finset.sum_range_succ, ← ih]
        unfold klIncr
        ring

-- =================================================================================================
-- SECTION 2: Exact Pointwise All-`α ∈ (1, 2]` Child-Dispersion Sandwich & KL Bridge (`[OA1]`)
-- =================================================================================================

/-- Zero-logarithm Cauchy–Lagrange mean-value representation of `bregmanAtOne a u`. -/
private lemma bregmanAtOne_exists_midpt {a u : ℝ} (ha : 1 < a) (hu : 0 ≤ u) (hu1 : u ≠ 1) :
    ∃ d : ℝ, min u 1 < d ∧ d < max u 1 ∧
      bregmanAtOne a u = (a * (a - 1) / 2) * d ^ (a - 2) * (u - 1) ^ 2 := by
  let F : ℝ → ℝ := fun t => t ^ a - 1 - a * (t - 1)
  let F' : ℝ → ℝ := fun t => a * t ^ (a - 1) - a
  let G : ℝ → ℝ := fun t => (t - 1) ^ 2 / 2
  let G' : ℝ → ℝ := fun t => t - 1
  have hF_cont : Continuous F :=
    ((Real.continuous_rpow_const (by linarith)).sub continuous_const).sub
      (continuous_const.mul (continuous_id.sub continuous_const))
  have hG_cont : Continuous G := ((continuous_id.sub continuous_const).pow 2).div_const 2
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (F' t) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => x ^ a) (a * t ^ (a - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inr (le_of_lt ha))
    have h2 : HasDerivAt (fun x : ℝ => a * (x - 1)) (a * 1) t :=
      ((hasDerivAt_id t).sub_const 1).const_mul a
    have h3 : HasDerivAt F (a * t ^ (a - 1) - a * 1) t := (h1.sub_const 1).sub h2
    simpa only [mul_one] using h3
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (G' t) t := by
    intro t
    have hsub : HasDerivAt (fun x : ℝ => x - 1) 1 t := (hasDerivAt_id t).sub_const 1
    have hmul : HasDerivAt (fun x : ℝ => (x - 1) * (x - 1)) (1 * (t - 1) + (t - 1) * 1) t :=
      hsub.mul hsub
    have hsq : (fun x : ℝ => (x - 1) ^ 2 / 2) = (fun x : ℝ => (x - 1) * (x - 1) / 2) := by
      ext x; rw [sq]
    have h2 : HasDerivAt G ((1 * (t - 1) + (t - 1) * 1) / 2) t := by
      change HasDerivAt (fun x : ℝ => (x - 1) ^ 2 / 2) _ t
      rw [hsq]; exact hmul.div_const 2
    have heq : (1 * (t - 1) + (t - 1) * 1) / 2 = t - 1 := by ring
    rwa [heq] at h2
  have hF1 : F 1 = 0 := by simp only [F, Real.one_rpow, sub_self, mul_zero]
  have hG1 : G 1 = 0 := by simp only [G, sub_self, sq, zero_mul, zero_div]
  have hCauchy : ∃ c : ℝ, min u 1 < c ∧ c < max u 1 ∧
      ((u - 1) ^ 2 / 2) * (a * (c ^ (a - 1) - 1)) = F u * (c - 1) := by
    rcases lt_or_gt_of_ne hu1 with hlt | hgt
    · rcases exists_ratio_hasDerivAt_eq_ratio_slope F F' hlt hF_cont.continuousOn
        (fun x _ => hF_deriv x) G G' hG_cont.continuousOn (fun x _ => hG_deriv x) with
        ⟨c, ⟨huc, hc1⟩, hc⟩
      refine ⟨c, by rwa [min_eq_left hlt.le], by rwa [max_eq_right hlt.le], ?_⟩
      rw [hF1, hG1] at hc
      dsimp only [F', G', G] at hc
      linarith
    · rcases exists_ratio_hasDerivAt_eq_ratio_slope F F' hgt hF_cont.continuousOn
        (fun x _ => hF_deriv x) G G' hG_cont.continuousOn (fun x _ => hG_deriv x) with
        ⟨c, ⟨h1c, hcu⟩, hc⟩
      refine ⟨c, by rwa [min_eq_right hgt.le], by rwa [max_eq_left hgt.le], ?_⟩
      rw [hF1, hG1] at hc
      dsimp only [F', G', G] at hc
      linarith
  rcases hCauchy with ⟨c, hmin_c, hc_max, hceq⟩
  have hc1_ne : c - 1 ≠ 0 := by
    intro h0
    have hc1 : c = 1 := sub_eq_zero.mp h0
    subst hc1
    rcases lt_or_gt_of_ne hu1 with hlt | hgt
    · rw [max_eq_right hlt.le] at hc_max; exact lt_irrefl _ hc_max
    · rw [min_eq_right hgt.le] at hmin_c; exact lt_irrefl _ hmin_c
  let hh : ℝ → ℝ := fun t => t ^ (a - 1)
  let hh' : ℝ → ℝ := fun t => (a - 1) * t ^ (a - 2)
  have hh_cont : Continuous hh := Real.continuous_rpow_const (by linarith)
  have hh_deriv : ∀ t : ℝ, 0 < t → HasDerivAt hh (hh' t) t := by
    intro t ht
    have h1 := Real.hasDerivAt_rpow_const (x := t) (p := a - 1) (Or.inl ht.ne')
    have hexp : a - 1 - 1 = a - 2 := by ring
    rwa [hexp] at h1
  have hLagrange : ∃ d : ℝ, min u 1 < d ∧ d < max u 1 ∧
      c ^ (a - 1) - 1 = (c - 1) * ((a - 1) * d ^ (a - 2)) := by
    rcases lt_or_gt_of_ne hc1_ne with hlt0 | hgt0
    · have hc1 : c < 1 := sub_lt_zero.mp hlt0
      have hc0 : 0 ≤ c := le_trans (le_min hu (by norm_num)) hmin_c.le
      rcases exists_hasDerivAt_eq_slope hh hh' hc1 hh_cont.continuousOn
        (fun x hx => hh_deriv x (lt_of_le_of_lt hc0 hx.1)) with ⟨d, ⟨hcd, hd1⟩, hd⟩
      refine ⟨d, lt_trans hmin_c hcd, lt_of_lt_of_le hd1 (le_max_right u 1), ?_⟩
      dsimp only [hh, hh'] at hd
      rw [Real.one_rpow] at hd
      have h1c_ne : 1 - c ≠ 0 := sub_ne_zero.mpr hc1.ne'
      have hmul : (a - 1) * d ^ (a - 2) * (1 - c) = 1 - c ^ (a - 1) := by
        rw [hd, div_mul_cancel₀ _ h1c_ne]
      linarith
    · have h1c : 1 < c := sub_pos.mp hgt0
      rcases exists_hasDerivAt_eq_slope hh hh' h1c hh_cont.continuousOn
        (fun x hx => hh_deriv x (lt_trans zero_lt_one hx.1)) with ⟨d, ⟨h1d, hdc⟩, hd⟩
      refine ⟨d, lt_of_le_of_lt (min_le_right u 1) h1d, lt_trans hdc hc_max, ?_⟩
      dsimp only [hh, hh'] at hd
      rw [Real.one_rpow] at hd
      have hmul : (a - 1) * d ^ (a - 2) * (c - 1) = c ^ (a - 1) - 1 := by
        rw [hd, div_mul_cancel₀ _ hc1_ne]
      linarith
  rcases hLagrange with ⟨d, hmin_d, hd_max, hdeq⟩
  refine ⟨d, hmin_d, hd_max, ?_⟩
  rw [hdeq] at hceq
  have hprod : F u * (c - 1) = ((a * (a - 1) / 2) * d ^ (a - 2) * (u - 1) ^ 2) * (c - 1) := by
    linarith
  exact mul_right_cancel₀ hc1_ne hprod

/-- Zero-logarithm Young's inequality: for `θ ∈ (0, 1)` and `x, y ≥ 0`, `x^θ y^{1-θ} ≤ θ x + (1-θ) y`. -/
private lemma zero_log_young_ineq {θ x y : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ θ * y ^ (1 - θ) ≤ θ * x + (1 - θ) * y := by
  by_cases hy0 : y = 0
  · subst hy0
    rw [Real.zero_rpow (by linarith : 1 - θ ≠ 0), mul_zero, mul_zero, add_zero]
    exact mul_nonneg hθ0.le hx
  · have hy_pos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
    have ha1 : 1 < 1 / θ := (one_lt_div hθ0).mpr hθ1
    set t : ℝ := (x / y) ^ θ
    have ht_nn : 0 ≤ t := Real.rpow_nonneg (div_nonneg hx hy_pos.le) θ
    have hb_nn : 0 ≤ bregmanAtOne (1 / θ) t := by
      by_cases ht1 : t = 1
      · rw [ht1]; unfold bregmanAtOne; rw [Real.one_rpow]; ring_nf; exact le_refl 0
      · rcases bregmanAtOne_exists_midpt ha1 ht_nn ht1 with ⟨d, hmin_d, _, hrepr⟩
        rw [hrepr]
        have hd_nn : 0 ≤ d := le_trans (le_min ht_nn (by norm_num)) hmin_d.le
        exact mul_nonneg (mul_nonneg (by nlinarith) (Real.rpow_nonneg hd_nn _)) (sq_nonneg _)
    have htpow : t ^ (1 / θ) = x / y := by
      dsimp only [t]
      rw [← Real.rpow_mul (div_nonneg hx hy_pos.le), mul_one_div_cancel hθ0.ne', Real.rpow_one]
    unfold bregmanAtOne at hb_nn
    rw [htpow] at hb_nn
    have ht_le : t ≤ θ * (x / y) + (1 - θ) := by
      have hmul := mul_nonneg hθ0.le hb_nn
      have hrew : θ * (x / y - 1 - 1 / θ * (t - 1)) = θ * (x / y) + (1 - θ) - t := by
        field_simp [hθ0.ne']
        ring
      linarith
    have hlhs : t * y = x ^ θ * y ^ (1 - θ) := by
      dsimp only [t]
      rw [Real.div_rpow hx hy_pos.le]
      have h1 : y ^ (1 - θ) = y / y ^ θ := by
        rw [Real.rpow_sub hy_pos, Real.rpow_one]
      rw [h1]
      have hyp_ne : y ^ θ ≠ 0 := (Real.rpow_pos_of_pos hy_pos θ).ne'
      field_simp [hyp_ne]
    have hmul_y := mul_le_mul_of_nonneg_right ht_le hy_pos.le
    rw [hlhs] at hmul_y
    have hrhs : (θ * (x / y) + (1 - θ)) * y = θ * x + (1 - θ) * y := by
      field_simp [hy_pos.ne']
    linarith

/-- Zero-logarithm finite Hölder inequality on uniform means for `p > 1, r > 1, 1/p + 1/r = 1`. -/
private lemma uniformMean_mul_le_holder {α : Type*} [Fintype α] [Nonempty α]
    {p r : ℝ} (hp : 1 < p) (hr : 1 < r) (hconj : 1 / p + 1 / r = 1)
    (f g : α → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    uniformMean (fun x => f x * g x) ≤
      (uniformMean (fun x => (f x) ^ p)) ^ (1 / p) *
      (uniformMean (fun x => (g x) ^ r)) ^ (1 / r) := by
  have hp_pos : 0 < p := by linarith
  have hr_pos : 0 < r := by linarith
  set A := uniformMean (fun x => (f x) ^ p)
  set B := uniformMean (fun x => (g x) ^ r)
  have hA_nn : 0 ≤ A := uniformMean_nonneg _ fun x => Real.rpow_nonneg (hf x) p
  have hB_nn : 0 ≤ B := uniformMean_nonneg _ fun x => Real.rpow_nonneg (hg x) r
  by_cases hA0 : A = 0
  · have hf0 : ∀ x : α, f x = 0 := by
      intro x
      have hsum0 : ∑ y : α, (f y) ^ p = 0 := by
        have hN : (1 / (Fintype.card α : ℝ)) ≠ 0 :=
          one_div_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        exact (mul_eq_zero.mp hA0).resolve_left hN
      have hxp : (f x) ^ p = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun y _ => Real.rpow_nonneg (hf y) p).mp
          hsum0 x (Finset.mem_univ x)
      by_contra hne
      have hpos : 0 < f x := lt_of_le_of_ne (hf x) (Ne.symm hne)
      exact (Real.rpow_pos_of_pos hpos p).ne' hxp
    have hlhs0 : uniformMean (fun x => f x * g x) = 0 := by
      unfold uniformMean
      simp [hf0]
    rw [hlhs0, hA0, Real.zero_rpow (one_div_ne_zero hp_pos.ne'), zero_mul]
  · by_cases hB0 : B = 0
    · have hg0 : ∀ x : α, g x = 0 := by
        intro x
        have hsum0 : ∑ y : α, (g y) ^ r = 0 := by
          have hN : (1 / (Fintype.card α : ℝ)) ≠ 0 :=
            one_div_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          exact (mul_eq_zero.mp hB0).resolve_left hN
        have hxr : (g x) ^ r = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun y _ => Real.rpow_nonneg (hg y) r).mp
            hsum0 x (Finset.mem_univ x)
        by_contra hne
        have hpos : 0 < g x := lt_of_le_of_ne (hg x) (Ne.symm hne)
        exact (Real.rpow_pos_of_pos hpos r).ne' hxr
      have hlhs0 : uniformMean (fun x => f x * g x) = 0 := by
        unfold uniformMean
        simp [hg0]
      rw [hlhs0, hB0, Real.zero_rpow (one_div_ne_zero hr_pos.ne'), mul_zero]
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
      have hθ0 : 0 < 1 / p := one_div_pos.mpr hp_pos
      have hθ1 : 1 / p < 1 := (div_lt_one hp_pos).mpr hp
      have h1mθ : 1 - 1 / p = 1 / r := by linarith
      have hpt : ∀ x : α,
          (f x / A ^ (1 / p)) * (g x / B ^ (1 / r)) ≤
            (1 / p) * ((f x) ^ p / A) + (1 / r) * ((g x) ^ r / B) := by
        intro x
        have hY := zero_log_young_ineq hθ0 hθ1
          (div_nonneg (Real.rpow_nonneg (hf x) p) hA_pos.le)
          (div_nonneg (Real.rpow_nonneg (hg x) r) hB_pos.le)
        rw [h1mθ] at hY
        have hfx : ((f x) ^ p / A) ^ (1 / p) = f x / A ^ (1 / p) := by
          rw [Real.div_rpow (Real.rpow_nonneg (hf x) p) hA_pos.le,
            ← Real.rpow_mul (hf x), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
        have hgx : ((g x) ^ r / B) ^ (1 / r) = g x / B ^ (1 / r) := by
          rw [Real.div_rpow (Real.rpow_nonneg (hg x) r) hB_pos.le,
            ← Real.rpow_mul (hg x), mul_one_div_cancel hr_pos.ne', Real.rpow_one]
        rwa [hfx, hgx] at hY
      have havg := uniformMean_le _ _ hpt
      rw [uniformMean_add, uniformMean_const_mul, uniformMean_const_mul] at havg
      have hmeanA : uniformMean (fun x => (f x) ^ p / A) = 1 := by
        have : (fun x => (f x) ^ p / A) = (fun x => A⁻¹ * (f x) ^ p) := by
          ext x; rw [div_eq_inv_mul]
        rw [this, uniformMean_const_mul]
        exact inv_mul_cancel₀ hA_pos.ne'
      have hmeanB : uniformMean (fun x => (g x) ^ r / B) = 1 := by
        have : (fun x => (g x) ^ r / B) = (fun x => B⁻¹ * (g x) ^ r) := by
          ext x; rw [div_eq_inv_mul]
        rw [this, uniformMean_const_mul]
        exact inv_mul_cancel₀ hB_pos.ne'
      rw [hmeanA, hmeanB, mul_one, mul_one, hconj] at havg
      have hlhs : uniformMean (fun x => (f x / A ^ (1 / p)) * (g x / B ^ (1 / r))) =
          uniformMean (fun x => f x * g x) / (A ^ (1 / p) * B ^ (1 / r)) := by
        have : (fun x => (f x / A ^ (1 / p)) * (g x / B ^ (1 / r))) =
            (fun x => (A ^ (1 / p) * B ^ (1 / r))⁻¹ * (f x * g x)) := by
          ext x
          rw [div_eq_inv_mul, div_eq_inv_mul, mul_inv]
          ring
        rw [this, uniformMean_const_mul]
        ring
      rw [hlhs] at havg
      have hden_pos : 0 < A ^ (1 / p) * B ^ (1 / r) :=
        mul_pos (Real.rpow_pos_of_pos hA_pos _) (Real.rpow_pos_of_pos hB_pos _)
      exact (div_le_one hden_pos).mp havg

/-- **Theorem 2 (Pointwise All-`α ∈ (1, 2]` Child-Dispersion Zero-Log Sandwich & KL Bridge `[OA1]`)**:
For EVERY `q ≥ 2` and EVERY nonnegative child split `r : Fin q → ℝ` with `(1/q) ∑_d r_d = 1`:
1. **Exact `α = 3/2` 1-Line Algebraic Identity**:
   `(1/2) g_2(r) - g_{3/2}(r) = (1/2) · (1/q) ∑_d r_d (√r_d - 1)^2 ≥ 0`,
   with equality `(1/2) g_2(r) = g_{3/2}(r) ↔ ∀ d, r_d = 1`;
2. **All-`α ∈ (1, 2]` Zero-Log Sandwich**:
   - `0 ≤ childTaylorFloor q a r ≤ childDisp q a r` (strict `<` when `a < 2` and `∃ d, r_d ≠ 1`;
     exact equality at `a = 2`),
   - `childDisp q a r ≤ (1 + childDispTwo q r) ^ (a - 1) - 1 ≤ (a - 1) * childDispTwo q r`;
3. **Exact `α = 3/2` Concrete Specialization (`[OA1]`)**:
   `(3/8) * (1/q) ∑_d (r_d - 1)^2 / √(max (r_d) 1) ≤ g_{3/2}(r) ≤ √(1 + g_2(r)) - 1 ≤ (1/2) g_2(r)`;
4. **Exact All-`α > 1` KL Bridge**:
   `0 ≤ g_1(r)` and `(a - 1) * g_1(r) ≤ Real.log (1 + g_a(r)) ≤ g_a(r)` (specializing to
   `(1/2) g_1(r) ≤ g_{3/2}(r)` and `g_1(r) ≤ g_2(r)`);
5. **Aggregated Global Martingale Inequalities (`∀ L`, `∀ a ∈ (1, 2]`)**:
   `0 ≤ E_λ[h_L^a · childTaylorFloor] ≤ Δ_L^{(a)} ≤ (a - 1) E_λ[h_L^a · g_2]`,
   `(a - 1) E_λ[h_L^a · g_1] ≤ Δ_L^{(a)}`, and `0 ≤ δ_L ≤ E_λ[h_L · g_2]`. -/
theorem wall_one_pointwise_child_dispersion_zero_log_sandwich_and_kl_bridge
    (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    -- (1) Exact α = 3/2 1-line algebraic identity & equality characterization
    (∀ r : Fin q → ℝ, (∀ d, 0 ≤ r d) → (1 / (q : ℝ)) * (∑ d : Fin q, r d) = 1 →
      (1 / 2) * childDispTwo q r - childDisp q (3 / 2) r =
        (1 / 2) * ((1 / (q : ℝ)) * ∑ d : Fin q, r d * (Real.sqrt (r d) - 1) ^ 2) ∧
      0 ≤ (1 / 2) * childDispTwo q r - childDisp q (3 / 2) r ∧
      ((1 / 2) * childDispTwo q r = childDisp q (3 / 2) r ↔ ∀ d : Fin q, r d = 1)) ∧
    -- (2) Universal all-a ∈ (1, 2] zero-log sandwich (refined Taylor floor & Hölder/linear ceiling)
    (∀ a : ℝ, 1 < a → a ≤ 2 → ∀ r : Fin q → ℝ,
      (∀ d, 0 ≤ r d) → (1 / (q : ℝ)) * (∑ d : Fin q, r d) = 1 →
      0 ≤ childTaylorFloor q a r ∧
      childTaylorFloor q a r ≤ childDisp q a r ∧
      (a < 2 → (∃ d, r d ≠ 1) → childTaylorFloor q a r < childDisp q a r) ∧
      childDisp q a r ≤ (1 + childDispTwo q r) ^ (a - 1) - 1 ∧
      (1 + childDispTwo q r) ^ (a - 1) - 1 ≤ (a - 1) * childDispTwo q r) ∧
    -- (3) Exact α = 3/2 square-root specialization ([OA1])
    (∀ r : Fin q → ℝ, (∀ d, 0 ≤ r d) → (1 / (q : ℝ)) * (∑ d : Fin q, r d) = 1 →
      (3 / 8 : ℝ) * ((1 / (q : ℝ)) * ∑ d : Fin q, (r d - 1) ^ 2 / Real.sqrt (max (r d) 1)) ≤
        childDisp q (3 / 2) r ∧
      childDisp q (3 / 2) r ≤ Real.sqrt (1 + childDispTwo q r) - 1 ∧
      Real.sqrt (1 + childDispTwo q r) - 1 ≤ (1 / 2) * childDispTwo q r) ∧
    -- (4) Exact all-a > 1 KL lower bound (a - 1) g_1 ≤ log(1 + g_a) ≤ g_a
    (∀ a : ℝ, 1 < a → ∀ r : Fin q → ℝ,
      (∀ d, 0 ≤ r d) → (1 / (q : ℝ)) * (∑ d : Fin q, r d) = 1 →
      0 ≤ childDispOne q r ∧
      (a - 1) * childDispOne q r ≤ Real.log (1 + childDisp q a r) ∧
      Real.log (1 + childDisp q a r) ≤ childDisp q a r) ∧
    -- (5) Aggregated global martingale inequalities on any projective density tree
    (∀ (h : ∀ L : ℕ, ZMod (q ^ L) → ℝ), IsProjectiveDensity q h → ∀ L : ℕ,
      (∀ a : ℝ, 1 < a → a ≤ 2 →
        0 ≤ uniformMean (fun y : ZMod (q ^ L) =>
              (h L y) ^ a * childTaylorFloor q a (childRatio q h L y)) ∧
        uniformMean (fun y : ZMod (q ^ L) =>
              (h L y) ^ a * childTaylorFloor q a (childRatio q h L y)) ≤ martingaleIncr q a h L ∧
        martingaleIncr q a h L ≤
          (a - 1) * uniformMean (fun y : ZMod (q ^ L) =>
            (h L y) ^ a * childDispTwo q (childRatio q h L y)) ∧
        (a - 1) * uniformMean (fun y : ZMod (q ^ L) =>
            (h L y) ^ a * childDispOne q (childRatio q h L y)) ≤ martingaleIncr q a h L) ∧
      0 ≤ klIncr q h L ∧
      klIncr q h L ≤ uniformMean (fun y : ZMod (q ^ L) =>
        h L y * childDispTwo q (childRatio q h L y))) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  -- Helper: g_a(r) = (1/q) ∑ bregmanAtOne a (r d)
  have hg_breg : ∀ (a : ℝ) (r : Fin q → ℝ), (1 / (q : ℝ)) * (∑ d : Fin q, r d) = 1 →
      childDisp q a r = (1 / (q : ℝ)) * ∑ d : Fin q, bregmanAtOne a (r d) := by
    intro a r havg
    unfold childDisp bregmanAtOne
    have hsum : ∑ d : Fin q, r d = (q : ℝ) := by
      have := congrArg (fun z => (q : ℝ) * z) havg
      field_simp [hq_ne] at this
      linarith
    have hzero : ∑ d : Fin q, (r d - 1) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, hsum, sub_self]
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, hzero]
    field_simp [hq_ne]
    ring
  -- Helper: g_2(r) = (1/q) ∑ (r d - 1)^2 ≥ 0
  have hg2_sq : ∀ r : Fin q → ℝ, (1 / (q : ℝ)) * (∑ d : Fin q, r d) = 1 →
      childDispTwo q r = (1 / (q : ℝ)) * ∑ d : Fin q, (r d - 1) ^ 2 := by
    intro r havg
    have h1 := hg_breg 2 r havg
    have h2 : childDispTwo q r = childDisp q 2 r := by
      unfold childDispTwo childDisp; simp_rw [Real.rpow_two]
    rw [h2, h1]
    congr 1; refine Finset.sum_congr rfl fun d _ => ?_
    unfold bregmanAtOne; rw [Real.rpow_two]; ring
  -- Part (1)
  have hpart1 : ∀ r : Fin q → ℝ, (∀ d, 0 ≤ r d) → (1 / (q : ℝ)) * (∑ d : Fin q, r d) = 1 →
      (1 / 2) * childDispTwo q r - childDisp q (3 / 2) r =
        (1 / 2) * ((1 / (q : ℝ)) * ∑ d : Fin q, r d * (Real.sqrt (r d) - 1) ^ 2) ∧
      0 ≤ (1 / 2) * childDispTwo q r - childDisp q (3 / 2) r ∧
      ((1 / 2) * childDispTwo q r = childDisp q (3 / 2) r ↔ ∀ d : Fin q, r d = 1) := by
    intro r hr havg
    have hterm : ∀ d : Fin q,
        r d * (Real.sqrt (r d) - 1) ^ 2 = (r d) ^ 2 - 2 * (r d) ^ (3 / 2 : ℝ) + r d := by
      intro d
      have hsq : Real.sqrt (r d) ^ 2 = r d := Real.sq_sqrt (hr d)
      have h32 : (r d) ^ (3 / 2 : ℝ) = r d * Real.sqrt (r d) := by
        by_cases hd0 : r d = 0
        · rw [hd0, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), zero_mul]
        · have hd_pos : 0 < r d := lt_of_le_of_ne (hr d) (Ne.symm hd0)
          have hsp : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
          rw [hsp, Real.rpow_add hd_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
      rw [h32]
      have hexp : r d * (Real.sqrt (r d) - 1) ^ 2 =
          r d * Real.sqrt (r d) ^ 2 - 2 * (r d * Real.sqrt (r d)) + r d := by ring
      rw [hexp, hsq]
      ring
    have hid : (1 / 2) * childDispTwo q r - childDisp q (3 / 2) r =
        (1 / 2) * ((1 / (q : ℝ)) * ∑ d : Fin q, r d * (Real.sqrt (r d) - 1) ^ 2) := by
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      unfold childDispTwo childDisp
      have hsum : ∑ d : Fin q, r d = (q : ℝ) := by
        have := congrArg (fun z => (q : ℝ) * z) havg
        field_simp [hq_ne] at this
        linarith
      rw [hsum]
      field_simp [hq_ne]
      ring
    have hnn : 0 ≤ (1 / 2) * childDispTwo q r - childDisp q (3 / 2) r := by
      rw [hid]
      exact mul_nonneg (by norm_num) (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun d _ => mul_nonneg (hr d) (sq_nonneg _)))
    refine ⟨hid, hnn, ?_⟩
    constructor
    · intro heq
      have hsum0 : ∑ d : Fin q, r d * (Real.sqrt (r d) - 1) ^ 2 = 0 := by
        have h0 : (1 / 2) * ((1 / (q : ℝ)) * ∑ d : Fin q, r d * (Real.sqrt (r d) - 1) ^ 2) = 0 := by
          linarith [hid, heq]
        have hc : (1 / 2 : ℝ) * (1 / (q : ℝ)) ≠ 0 := mul_ne_zero (by norm_num) (one_div_ne_zero hq_ne)
        rw [← mul_assoc] at h0
        exact (mul_eq_zero.mp h0).resolve_left hc
      have h01 : ∀ d : Fin q, r d ≤ 1 := by
        intro d
        have hd0 : r d * (Real.sqrt (r d) - 1) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun c _ => mul_nonneg (hr c) (sq_nonneg _)).mp
            hsum0 d (Finset.mem_univ d)
        rcases mul_eq_zero.mp hd0 with hrz | hsqz
        · linarith
        · have hsr : Real.sqrt (r d) = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsqz)
          have hreq : r d = 1 := by
            have := Real.sq_sqrt (hr d)
            rw [hsr] at this; linarith
          exact hreq.le
      have hsum_diff : ∑ d : Fin q, (1 - r d) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
        have hsum : ∑ d : Fin q, r d = (q : ℝ) := by
          have := congrArg (fun z => (q : ℝ) * z) havg
          field_simp [hq_ne] at this
          linarith
        linarith
      intro d
      have h1d : 1 - r d = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun c _ => by linarith [h01 c]).mp
          hsum_diff d (Finset.mem_univ d)
      linarith
    · intro hall
      have hzero : ∑ d : Fin q, r d * (Real.sqrt (r d) - 1) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun d _ => ?_
        rw [hall d, Real.sqrt_one, sub_self, sq, zero_mul, mul_zero]
      rw [hzero, mul_zero, mul_zero] at hid
      linarith
  -- Part (2): All-a ∈ (1, 2] zero-log sandwich
  have hpart2 : ∀ a : ℝ, 1 < a → a ≤ 2 → ∀ r : Fin q → ℝ,
      (∀ d, 0 ≤ r d) → (1 / (q : ℝ)) * (∑ d : Fin q, r d) = 1 →
      0 ≤ childTaylorFloor q a r ∧
      childTaylorFloor q a r ≤ childDisp q a r ∧
      (a < 2 → (∃ d, r d ≠ 1) → childTaylorFloor q a r < childDisp q a r) ∧
      childDisp q a r ≤ (1 + childDispTwo q r) ^ (a - 1) - 1 ∧
      (1 + childDispTwo q r) ^ (a - 1) - 1 ≤ (a - 1) * childDispTwo q r := by
    intro a ha1 ha2 r hr havg
    have hcoef_pos : 0 < a * (a - 1) / 2 := by nlinarith
    have hpt_le : ∀ d : Fin q,
        (a * (a - 1) / 2) * ((max (r d) 1) ^ (a - 2) * (r d - 1) ^ 2) ≤ bregmanAtOne a (r d) := by
      intro d
      by_cases hd1 : r d = 1
      · rw [hd1]; unfold bregmanAtOne; rw [Real.one_rpow]; ring_nf; exact le_refl 0
      · rcases bregmanAtOne_exists_midpt ha1 (hr d) hd1 with ⟨c, hmin_c, hc_max, hrepr⟩
        rw [hrepr]
        have hc_pos : 0 < c := lt_of_le_of_lt (le_min (hr d) (by norm_num)) hmin_c
        have hrpow : (max (r d) 1) ^ (a - 2) ≤ c ^ (a - 2) :=
          Real.rpow_le_rpow_of_nonpos hc_pos hc_max.le (by linarith)
        have h1 : (a * (a - 1) / 2) * ((max (r d) 1) ^ (a - 2) * (r d - 1) ^ 2) =
            ((a * (a - 1) / 2) * (r d - 1) ^ 2) * (max (r d) 1) ^ (a - 2) := by ring
        have h2 : (a * (a - 1) / 2) * c ^ (a - 2) * (r d - 1) ^ 2 =
            ((a * (a - 1) / 2) * (r d - 1) ^ 2) * c ^ (a - 2) := by ring
        rw [h1, h2]
        exact mul_le_mul_of_nonneg_left hrpow (mul_nonneg hcoef_pos.le (sq_nonneg _))
    have htay_nn : 0 ≤ childTaylorFloor q a r := by
      unfold childTaylorFloor
      exact mul_nonneg hcoef_pos.le (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun d _ => mul_nonneg
          (Real.rpow_nonneg (le_max_of_le_right (by norm_num)) _) (sq_nonneg _)))
    have htay_le : childTaylorFloor q a r ≤ childDisp q a r := by
      rw [hg_breg a r havg]
      unfold childTaylorFloor
      have hlhs : (a * (a - 1) / 2) * ((1 / (q : ℝ)) *
            ∑ d : Fin q, (max (r d) 1) ^ (a - 2) * (r d - 1) ^ 2) =
          (1 / (q : ℝ)) * ∑ d : Fin q,
            (a * (a - 1) / 2) * ((max (r d) 1) ^ (a - 2) * (r d - 1) ^ 2) := by
        rw [← Finset.mul_sum]; ring
      rw [hlhs]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ => hpt_le d) (by positivity)
    have htay_lt : a < 2 → (∃ d, r d ≠ 1) → childTaylorFloor q a r < childDisp q a r := by
      intro ha_lt ⟨d0, hd0⟩
      rw [hg_breg a r havg]
      unfold childTaylorFloor
      have hlhs : (a * (a - 1) / 2) * ((1 / (q : ℝ)) *
            ∑ d : Fin q, (max (r d) 1) ^ (a - 2) * (r d - 1) ^ 2) =
          (1 / (q : ℝ)) * ∑ d : Fin q,
            (a * (a - 1) / 2) * ((max (r d) 1) ^ (a - 2) * (r d - 1) ^ 2) := by
        rw [← Finset.mul_sum]; ring
      rw [hlhs]
      refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum (fun d _ => hpt_le d) ⟨d0, Finset.mem_univ d0, ?_⟩)
        (one_div_pos.mpr hq_pos)
      rcases bregmanAtOne_exists_midpt ha1 (hr d0) hd0 with ⟨c, hmin_c, hc_max, hrepr⟩
      rw [hrepr]
      have hc_pos : 0 < c := lt_of_le_of_lt (le_min (hr d0) (by norm_num)) hmin_c
      have hrpow : (max (r d0) 1) ^ (a - 2) < c ^ (a - 2) :=
        Real.rpow_lt_rpow_of_neg hc_pos hc_max (by linarith)
      have hsq_pos : 0 < (r d0 - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hd0)
      have h1 : (a * (a - 1) / 2) * ((max (r d0) 1) ^ (a - 2) * (r d0 - 1) ^ 2) =
          ((a * (a - 1) / 2) * (r d0 - 1) ^ 2) * (max (r d0) 1) ^ (a - 2) := by ring
      have h2 : (a * (a - 1) / 2) * c ^ (a - 2) * (r d0 - 1) ^ 2 =
          ((a * (a - 1) / 2) * (r d0 - 1) ^ 2) * c ^ (a - 2) := by ring
      rw [h1, h2]
      exact mul_lt_mul_of_pos_left hrpow (mul_pos hcoef_pos hsq_pos)
    have hholder_up : childDisp q a r ≤ (1 + childDispTwo q r) ^ (a - 1) - 1 := by
      by_cases ha_eq2 : a = 2
      · subst ha_eq2
        have h21 : (2 : ℝ) - 1 = 1 := by norm_num
        rw [h21, Real.rpow_one]
        unfold childDisp childDispTwo
        simp_rw [Real.rpow_two]
        linarith
      · have ha_lt2 : a < 2 := lt_of_le_of_ne ha2 ha_eq2
        have hp : 1 < 1 / (a - 1) := (one_lt_div (by linarith)).mpr (by linarith)
        have hpr : 1 < 1 / (2 - a) := (one_lt_div (by linarith)).mpr (by linarith)
        have hconj : 1 / (1 / (a - 1)) + 1 / (1 / (2 - a)) = 1 := by
          rw [one_div_one_div, one_div_one_div]; ring
        have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
        have hH := uniformMean_mul_le_holder hp hpr hconj
          (fun d : Fin q => ((r d) ^ 2) ^ (a - 1))
          (fun d : Fin q => (r d) ^ (2 - a))
          (fun d => Real.rpow_nonneg (sq_nonneg _) _)
          (fun d => Real.rpow_nonneg (hr d) _)
        rw [one_div_one_div, one_div_one_div] at hH
        have hlhs_fn : (fun d : Fin q => ((r d) ^ 2) ^ (a - 1) * (r d) ^ (2 - a)) =
            (fun d : Fin q => (r d) ^ a) := by
          ext d
          by_cases hd0 : r d = 0
          · rw [hd0, sq, zero_mul, Real.zero_rpow (by linarith : a - 1 ≠ 0), zero_mul,
              Real.zero_rpow (by linarith : a ≠ 0)]
          · have hd_pos : 0 < r d := lt_of_le_of_ne (hr d) (Ne.symm hd0)
            rw [← Real.rpow_two (r d), ← Real.rpow_mul (hr d), ← Real.rpow_add hd_pos]
            congr 1; ring
        have h1_fn : (fun d : Fin q => (((r d) ^ 2) ^ (a - 1)) ^ (1 / (a - 1))) =
            (fun d : Fin q => (r d) ^ 2) := by
          ext d
          rw [← Real.rpow_mul (sq_nonneg _), mul_one_div_cancel (by linarith : a - 1 ≠ 0),
            Real.rpow_one]
        have h2_fn : (fun d : Fin q => ((r d) ^ (2 - a)) ^ (1 / (2 - a))) = r := by
          ext d
          rw [← Real.rpow_mul (hr d), mul_one_div_cancel (by linarith : 2 - a ≠ 0),
            Real.rpow_one]
        rw [hlhs_fn, h1_fn, h2_fn] at hH
        have hm1 : uniformMean r = 1 := by
          unfold uniformMean; simp only [Fintype.card_fin]; exact havg
        have hm2 : uniformMean (fun d : Fin q => (r d) ^ 2) = 1 + childDispTwo q r := by
          unfold uniformMean childDispTwo; simp only [Fintype.card_fin]; ring
        have hma : uniformMean (fun d : Fin q => (r d) ^ a) = 1 + childDisp q a r := by
          unfold uniformMean childDisp; simp only [Fintype.card_fin]; ring
        rw [hm1, Real.one_rpow, mul_one, hm2, hma] at hH
        linarith
    have hlin_up : (1 + childDispTwo q r) ^ (a - 1) - 1 ≤ (a - 1) * childDispTwo q r := by
      have hg2_nn : 0 ≤ childDispTwo q r := by
        rw [hg2_sq r havg]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun d _ => sq_nonneg _)
      by_cases ha_eq2 : a = 2
      · subst ha_eq2
        have h21 : (2 : ℝ) - 1 = 1 := by norm_num
        rw [h21, Real.rpow_one]; ring_nf; exact le_refl _
      · have ha_lt2 : a < 2 := lt_of_le_of_ne ha2 ha_eq2
        have hY := zero_log_young_ineq (θ := a - 1) (x := 1 + childDispTwo q r) (y := 1)
          (by linarith) (by linarith) (by linarith) (by norm_num)
        rw [Real.one_rpow, mul_one] at hY
        linarith
    exact ⟨htay_nn, htay_le, htay_lt, hholder_up, hlin_up⟩
  -- Part (4): KL lower bound
  have hpart4 : ∀ a : ℝ, 1 < a → ∀ r : Fin q → ℝ,
      (∀ d, 0 ≤ r d) → (1 / (q : ℝ)) * (∑ d : Fin q, r d) = 1 →
      0 ≤ childDispOne q r ∧
      (a - 1) * childDispOne q r ≤ Real.log (1 + childDisp q a r) ∧
      Real.log (1 + childDisp q a r) ≤ childDisp q a r := by
    intro a ha1 r hr havg
    have hkl_nn : 0 ≤ childDispOne q r := by
      unfold childDispOne
      have hpt : ∀ d : Fin q, r d - 1 ≤ r d * Real.log (r d) := by
        intro d
        by_cases hd0 : r d = 0
        · rw [hd0]; simp
        · have hd_pos : 0 < r d := lt_of_le_of_ne (hr d) (Ne.symm hd0)
          have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hd_pos)
          rw [Real.log_inv] at h1
          have hmul := mul_le_mul_of_nonneg_left h1 hd_pos.le
          have hinv : r d * (r d)⁻¹ = 1 := mul_inv_cancel₀ hd_pos.ne'
          linarith
      have hsum : ∑ d : Fin q, (r d - 1) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
        have hs : ∑ d : Fin q, r d = (q : ℝ) := by
          have := congrArg (fun z => (q : ℝ) * z) havg
          field_simp [hq_ne] at this
          linarith
        linarith
      have hge := Finset.sum_le_sum fun d (_ : d ∈ Finset.univ) => hpt d
      rw [hsum] at hge
      exact mul_nonneg (by positivity) hge
    have h1ga_pos : 0 < 1 + childDisp q a r := by
      have hg_ge0 : 0 ≤ childDisp q a r := by
        rw [hg_breg a r havg]
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun d _ => ?_)
        by_cases hd1 : r d = 1
        · rw [hd1]; unfold bregmanAtOne; rw [Real.one_rpow]; ring_nf; exact le_refl 0
        · rcases bregmanAtOne_exists_midpt ha1 (hr d) hd1 with ⟨c, hmin_c, _, hrepr⟩
          rw [hrepr]
          have hc_nn : 0 ≤ c := le_trans (le_min (hr d) (by norm_num)) hmin_c.le
          exact mul_nonneg (mul_nonneg (by nlinarith) (Real.rpow_nonneg hc_nn _)) (sq_nonneg _)
      linarith
    have hlog_le : Real.log (1 + childDisp q a r) ≤ childDisp q a r := by
      have h1 := Real.log_le_sub_one_of_pos h1ga_pos
      linarith
    have hkl_le_log : (a - 1) * childDispOne q r ≤ Real.log (1 + childDisp q a r) := by
      -- Apply log t ≤ t - 1 to t = r_d^{a-1} / (1 + g_a(r)) weighted by r_d / q!
      set M : ℝ := 1 + childDisp q a r
      have hM_pos : 0 < M := h1ga_pos
      have hM_eq : (1 / (q : ℝ)) * ∑ d : Fin q, (r d) ^ a = M := by
        dsimp only [M]; unfold childDisp; ring
      have hpt : ∀ d : Fin q,
          r d * ((a - 1) * Real.log (r d) - Real.log M) ≤ (r d) ^ a / M - r d := by
        intro d
        by_cases hd0 : r d = 0
        · rw [hd0, Real.zero_rpow (by linarith : a ≠ 0)]
          simp
        · have hd_pos : 0 < r d := lt_of_le_of_ne (hr d) (Ne.symm hd0)
          have ht_pos : 0 < (r d) ^ (a - 1) / M :=
            div_pos (Real.rpow_pos_of_pos hd_pos _) hM_pos
          have hl := Real.log_le_sub_one_of_pos ht_pos
          rw [Real.log_div (Real.rpow_pos_of_pos hd_pos _).ne' hM_pos.ne',
            Real.log_rpow hd_pos] at hl
          have hmul := mul_le_mul_of_nonneg_left hl hd_pos.le
          have hrpow : r d * ((r d) ^ (a - 1) / M) = (r d) ^ a / M := by
            rw [mul_div_assoc']
            congr 1
            conv_lhs => arg 1; rw [← Real.rpow_one (r d)]
            rw [← Real.rpow_add hd_pos]
            ring_nf
          linarith
      have hsum_le := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun d (_ : d ∈ Finset.univ) => hpt d) (by positivity : 0 ≤ 1 / (q : ℝ))
      have hlhs_rw : (1 / (q : ℝ)) * ∑ d : Fin q, r d * ((a - 1) * Real.log (r d) - Real.log M) =
          (a - 1) * childDispOne q r - Real.log M := by
        have h1 : ∀ d : Fin q, r d * ((a - 1) * Real.log (r d) - Real.log M) =
            (a - 1) * (r d * Real.log (r d)) - Real.log M * r d := fun d => by ring
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
        unfold childDispOne
        have h2 : (1 / (q : ℝ)) * (Real.log M * ∑ d : Fin q, r d) = Real.log M := by
          calc
            (1 / (q : ℝ)) * (Real.log M * ∑ d : Fin q, r d)
                = Real.log M * ((1 / (q : ℝ)) * ∑ d : Fin q, r d) := by ring
            _ = Real.log M := by rw [havg, mul_one]
        rw [mul_sub, h2]
        ring
      have hrhs_rw : (1 / (q : ℝ)) * ∑ d : Fin q, ((r d) ^ a / M - r d) = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, mul_sub, mul_div_assoc', hM_eq,
          div_self hM_pos.ne', havg, sub_self]
      rw [hlhs_rw, hrhs_rw] at hsum_le
      linarith
    exact ⟨hkl_nn, hkl_le_log, hlog_le⟩
  refine ⟨hpart1, hpart2, ?_, hpart4, ?_⟩
  -- Part (3): Concrete α = 3/2 square-root specialization
  · intro r hr havg
    rcases hpart2 (3 / 2) (by norm_num) (by norm_num) r hr havg with ⟨_, htay, _, hhold, hlin⟩
    have htay_eq : childTaylorFloor q (3 / 2) r =
        (3 / 8 : ℝ) * ((1 / (q : ℝ)) * ∑ d : Fin q, (r d - 1) ^ 2 / Real.sqrt (max (r d) 1)) := by
      unfold childTaylorFloor
      have hc : (3 / 2 : ℝ) * (3 / 2 - 1) / 2 = 3 / 8 := by norm_num
      rw [hc]
      congr 2
      refine Finset.sum_congr rfl fun d _ => ?_
      have hmax_nn : 0 ≤ max (r d) 1 := le_max_of_le_right (by norm_num)
      have hexp : (3 / 2 : ℝ) - 2 = -(1 / 2 : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg hmax_nn, ← Real.sqrt_eq_rpow, div_eq_inv_mul]
    have hsqrt_eq : (1 + childDispTwo q r) ^ ((3 / 2 : ℝ) - 1) =
        Real.sqrt (1 + childDispTwo q r) := by
      have hexp : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
      rw [hexp, ← Real.sqrt_eq_rpow]
    have hhalf : ((3 / 2 : ℝ) - 1) = 1 / 2 := by norm_num
    rw [htay_eq] at htay
    rw [hsqrt_eq] at hhold hlin
    rw [hhalf] at hlin
    exact ⟨htay, hhold, hlin⟩
  -- Part (5): Global aggregated martingale inequalities
  · intro h hh L
    rcases wall_one_martingale_child_dispersion_identity_and_covariance_split q hq h hh with
      ⟨h1, h2, h3, _⟩
    refine ⟨?_, ?_, ?_⟩
    · intro a ha1 ha2
      have ha0 : 0 < a := by linarith
      rw [(h2 a ha0 L).1]
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact uniformMean_nonneg _ fun y =>
          mul_nonneg (Real.rpow_nonneg (hh.1 L y) a)
            (hpart2 a ha1 ha2 (childRatio q h L y) ((h1 L).2 y).1 ((h1 L).2 y).2.1).1
      · exact uniformMean_le _ _ fun y =>
          mul_le_mul_of_nonneg_left
            (hpart2 a ha1 ha2 (childRatio q h L y) ((h1 L).2 y).1 ((h1 L).2 y).2.1).2.1
            (Real.rpow_nonneg (hh.1 L y) a)
      · rw [← uniformMean_const_mul]
        refine uniformMean_le _ _ fun y => ?_
        have hup := le_trans
          (hpart2 a ha1 ha2 (childRatio q h L y) ((h1 L).2 y).1 ((h1 L).2 y).2.1).2.2.2.1
          (hpart2 a ha1 ha2 (childRatio q h L y) ((h1 L).2 y).1 ((h1 L).2 y).2.1).2.2.2.2
        have hmul := mul_le_mul_of_nonneg_left hup (Real.rpow_nonneg (hh.1 L y) a)
        linarith
      · rw [← uniformMean_const_mul]
        refine uniformMean_le _ _ fun y => ?_
        have hkl := le_trans
          (hpart4 a ha1 (childRatio q h L y) ((h1 L).2 y).1 ((h1 L).2 y).2.1).2.1
          (hpart4 a ha1 (childRatio q h L y) ((h1 L).2 y).1 ((h1 L).2 y).2.1).2.2
        have hmul := mul_le_mul_of_nonneg_left hkl (Real.rpow_nonneg (hh.1 L y) a)
        linarith
    · rw [(h3 L).1]
      exact uniformMean_nonneg _ fun y =>
        mul_nonneg (hh.1 L y)
          (hpart4 2 (by norm_num) (childRatio q h L y) ((h1 L).2 y).1 ((h1 L).2 y).2.1).1
    · rw [(h3 L).1]
      refine uniformMean_le _ _ fun y => mul_le_mul_of_nonneg_left ?_ (hh.1 L y)
      have hkl2 := le_trans
        (hpart4 2 (by norm_num) (childRatio q h L y) ((h1 L).2 y).1 ((h1 L).2 y).2.1).2.1
        (hpart4 2 (by norm_num) (childRatio q h L y) ((h1 L).2 y).1 ((h1 L).2 y).2.1).2.2
      have hg2 : childDisp q 2 (childRatio q h L y) = childDispTwo q (childRatio q h L y) := by
        unfold childDisp childDispTwo; simp_rw [Real.rpow_two]
      rw [hg2] at hkl2
      linarith

-- =================================================================================================
-- SECTION 3: Universal Hölder Splitting & the `shellL2`-Bulk Criticality Reduction Theorem
-- =================================================================================================

/-- **Theorem 3 (Universal Hölder Splitting & `shellL2`-Linked Bulk-Dispersion Reduction)**:
For EVERY `q ≥ 2`, EVERY projective density tree `h`, and EVERY level `L : ℕ`:
1. **Unweighted Hölder Splitting (`[OA1]` + `[OB1]`)**:
   for ALL `a ∈ (1, 2]` and ALL conjugate `p > 1, p' > 1` (`1/p + 1/p' = 1`),
   `Δ_L^{(a)} ≤ (E_λ[h_L^{a p}])^{1/p} · (E_λ[g_a(r_L)^{p'}])^{1/p'}`,
   specializing at `a = 3/2, p = 4/3, p' = 4` to
   `Δ_L^{(3/2)} ≤ (E_λ[h_L^2])^{3/4} · (E_λ[g_{3/2}(r_L)^4])^{1/4}`;
2. **`shellL2`-Linked Bulk-Dispersion Hölder Reduction (`∀ a ∈ (1, 2)`, `L^1` bulk only!)**:
   `Δ_L^{(a)} ≤ (a - 1) · (shellL2_L)^{a/2} · (E_λ[g_2(r_L)])^{1 - a/2}`,
   specializing at `a = 3/2` to
   `Δ_L^{(3/2)} ≤ (1/2) · (shellL2_L)^{3/4} · (E_λ[g_2(r_L)])^{1/4}`;
3. **Cauchy–Schwarz `shellL2`-Bulk Reduction for KL (`a = 1`)**:
   `δ_L ≤ √(shellL2_L) · √(E_λ[g_2(r_L)])`;
4. **Conditional Uniform `L^a` & Finite-KL Integration Criteria**:
   under `L^2`-criticality (`∀ L, shellL2_L ≤ C`), bulk summability
   `∑_{j < N} (E_λ[g_2(r_j)])^{1 - a/2} ≤ B` implies uniform `L^a` integrability
   `∀ L, E_λ[h_L^a] ≤ 1 + (a - 1) C^{a/2} B`, and `∑_{j < N} √(E_λ[g_2(r_j)]) ≤ B` implies
   uniformly bounded KL divergence `∀ L, F_L ≤ √C · B`. -/
theorem wall_one_martingale_holder_splitting_and_shellL2_bulk_reduction
    (q : ℕ) [NeZero q] (hq : 2 ≤ q) (h : ∀ L : ℕ, ZMod (q ^ L) → ℝ)
    (hh : IsProjectiveDensity q h) :
    -- (1) Unweighted Hölder splitting + (a = 3/2, p = 4/3, p' = 4) specialization
    ((∀ a p p' : ℝ, 1 < a → a ≤ 2 → 1 < p → 1 < p' → 1 / p + 1 / p' = 1 → ∀ L : ℕ,
        martingaleIncr q a h L ≤
          (densityMoment q (a * p) h L) ^ (1 / p) *
          (uniformMean (fun y : ZMod (q ^ L) => (childDisp q a (childRatio q h L y)) ^ p')) ^
            (1 / p')) ∧
      (∀ L : ℕ,
        martingaleIncr q (3 / 2) h L ≤
          (densityMoment q 2 h L) ^ (3 / 4 : ℝ) *
          (uniformMean (fun y : ZMod (q ^ L) =>
            (childDisp q (3 / 2) (childRatio q h L y)) ^ (4 : ℝ))) ^ (1 / 4 : ℝ))) ∧
    -- (2) shellL2-linked bulk-dispersion Hölder reduction for all a ∈ (1, 2)
    ((∀ a : ℝ, 1 < a → a < 2 → ∀ L : ℕ,
        martingaleIncr q a h L ≤
          (a - 1) * (shellL2Incr q h L) ^ (a / 2) *
          (uniformMean (fun y : ZMod (q ^ L) => childDispTwo q (childRatio q h L y))) ^
            (1 - a / 2)) ∧
      (∀ L : ℕ,
        martingaleIncr q (3 / 2) h L ≤
          (1 / 2) * (shellL2Incr q h L) ^ (3 / 4 : ℝ) *
          (uniformMean (fun y : ZMod (q ^ L) => childDispTwo q (childRatio q h L y))) ^
            (1 / 4 : ℝ))) ∧
    -- (3) Cauchy–Schwarz shellL2-bulk reduction for KL increment δ_L
    (∀ L : ℕ,
      klIncr q h L ≤
        Real.sqrt (shellL2Incr q h L) *
        Real.sqrt (uniformMean (fun y : ZMod (q ^ L) => childDispTwo q (childRatio q h L y)))) ∧
    -- (4) Conditional uniform L^a integrability & finite-KL criteria under L^2-criticality
    ((∀ a C B : ℝ, 1 < a → a < 2 → 0 ≤ C →
        (∀ L : ℕ, shellL2Incr q h L ≤ C) →
        (∀ N : ℕ, ∑ j ∈ Finset.range N,
          (uniformMean (fun y : ZMod (q ^ j) => childDispTwo q (childRatio q h j y))) ^
            (1 - a / 2) ≤ B) →
        ∀ L : ℕ, densityMoment q a h L ≤ 1 + (a - 1) * C ^ (a / 2) * B) ∧
      (∀ C B : ℝ, 0 ≤ C →
        (∀ L : ℕ, shellL2Incr q h L ≤ C) →
        (∀ N : ℕ, ∑ j ∈ Finset.range N,
          Real.sqrt (uniformMean (fun y : ZMod (q ^ j) => childDispTwo q (childRatio q h j y))) ≤
            B) →
        ∀ L : ℕ, densityKL q h L ≤ Real.sqrt C * B)) := by
  rcases wall_one_martingale_child_dispersion_identity_and_covariance_split q hq h hh with
    ⟨h1, h2, h3, h4⟩
  rcases wall_one_pointwise_child_dispersion_zero_log_sandwich_and_kl_bridge q hq with
    ⟨_, hpt2, _, _, hglob⟩
  have hga_nn : ∀ a : ℝ, 1 < a → a ≤ 2 → ∀ L y,
      0 ≤ childDisp q a (childRatio q h L y) := fun a ha1 ha2 L y =>
    le_trans (hpt2 a ha1 ha2 _ ((h1 L).2 y).1 ((h1 L).2 y).2.1).1
      (hpt2 a ha1 ha2 _ ((h1 L).2 y).1 ((h1 L).2 y).2.1).2.1
  have hg2_nn : ∀ L y, 0 ≤ childDispTwo q (childRatio q h L y) := by
    intro L y
    have h := hga_nn 2 (by norm_num) (by norm_num) L y
    unfold childDisp childDispTwo at *
    simpa only [Real.rpow_two] using h
  -- Part (1a): General unweighted Hölder
  have hholder_gen : ∀ a p p' : ℝ, 1 < a → a ≤ 2 → 1 < p → 1 < p' → 1 / p + 1 / p' = 1 →
      ∀ L : ℕ, martingaleIncr q a h L ≤
        (densityMoment q (a * p) h L) ^ (1 / p) *
        (uniformMean (fun y : ZMod (q ^ L) => (childDisp q a (childRatio q h L y)) ^ p')) ^
          (1 / p') := by
    intro a p p' ha1 ha2 hp hp' hconj L
    rw [(h2 a (by linarith) L).1]
    have hH := uniformMean_mul_le_holder hp hp' hconj
      (fun y : ZMod (q ^ L) => (h L y) ^ a)
      (fun y : ZMod (q ^ L) => childDisp q a (childRatio q h L y))
      (fun y => Real.rpow_nonneg (hh.1 L y) a)
      (fun y => hga_nn a ha1 ha2 L y)
    have hfn : (fun y : ZMod (q ^ L) => ((h L y) ^ a) ^ p) =
        (fun y : ZMod (q ^ L) => (h L y) ^ (a * p)) := by
      ext y; rw [← Real.rpow_mul (hh.1 L y)]
    rw [hfn] at hH
    exact hH
  -- Part (2a): shellL2-linked bulk Hölder reduction
  have hshell_red : ∀ a : ℝ, 1 < a → a < 2 → ∀ L : ℕ,
      martingaleIncr q a h L ≤
        (a - 1) * (shellL2Incr q h L) ^ (a / 2) *
        (uniformMean (fun y : ZMod (q ^ L) => childDispTwo q (childRatio q h L y))) ^
          (1 - a / 2) := by
    intro a ha1 ha2 L
    have hup := ((hglob h hh L).1 a ha1 ha2.le).2.2.1
    refine le_trans hup ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have hp : 1 < 2 / a := (one_lt_div (by linarith)).mpr ha2
    have hp' : 1 < 2 / (2 - a) := (one_lt_div (by linarith)).mpr (by linarith)
    have hconj : 1 / (2 / a) + 1 / (2 / (2 - a)) = 1 := by
      rw [one_div_div, one_div_div]; ring
    have hH := uniformMean_mul_le_holder hp hp' hconj
      (fun y : ZMod (q ^ L) => ((h L y) ^ 2 * childDispTwo q (childRatio q h L y)) ^ (a / 2))
      (fun y : ZMod (q ^ L) => (childDispTwo q (childRatio q h L y)) ^ (1 - a / 2))
      (fun y => Real.rpow_nonneg (mul_nonneg (sq_nonneg _) (hg2_nn L y)) _)
      (fun y => Real.rpow_nonneg (hg2_nn L y) _)
    rw [one_div_div, one_div_div] at hH
    have h1m : (2 - a) / 2 = 1 - a / 2 := by ring
    rw [h1m] at hH
    have hlhs_fn : (fun y : ZMod (q ^ L) =>
        ((h L y) ^ 2 * childDispTwo q (childRatio q h L y)) ^ (a / 2) *
        (childDispTwo q (childRatio q h L y)) ^ (1 - a / 2)) =
        (fun y : ZMod (q ^ L) => (h L y) ^ a * childDispTwo q (childRatio q h L y)) := by
      ext y
      rw [Real.mul_rpow (sq_nonneg _) (hg2_nn L y), mul_assoc]
      have hha : ((h L y) ^ 2) ^ (a / 2) = (h L y) ^ a := by
        rw [← Real.rpow_two (h L y), ← Real.rpow_mul (hh.1 L y)]
        congr 1; ring
      have hga : (childDispTwo q (childRatio q h L y)) ^ (a / 2) *
          (childDispTwo q (childRatio q h L y)) ^ (1 - a / 2) =
          childDispTwo q (childRatio q h L y) := by
        by_cases hg0 : childDispTwo q (childRatio q h L y) = 0
        · rw [hg0, Real.zero_rpow (by linarith : a / 2 ≠ 0), zero_mul]
        · have hg_pos : 0 < childDispTwo q (childRatio q h L y) :=
            lt_of_le_of_ne (hg2_nn L y) (Ne.symm hg0)
          rw [← Real.rpow_add hg_pos]
          have : a / 2 + (1 - a / 2) = 1 := by ring
          rw [this, Real.rpow_one]
      rw [hha, hga]
    have hfn1 : (fun y : ZMod (q ^ L) =>
        (((h L y) ^ 2 * childDispTwo q (childRatio q h L y)) ^ (a / 2)) ^ (2 / a)) =
        (fun y : ZMod (q ^ L) => (h L y) ^ 2 * childDispTwo q (childRatio q h L y)) := by
      ext y
      rw [← Real.rpow_mul (mul_nonneg (sq_nonneg _) (hg2_nn L y))]
      have : a / 2 * (2 / a) = 1 := by field_simp [(by linarith : a ≠ 0)]
      rw [this, Real.rpow_one]
    have hfn2 : (fun y : ZMod (q ^ L) =>
        ((childDispTwo q (childRatio q h L y)) ^ (1 - a / 2)) ^ (2 / (2 - a))) =
        (fun y : ZMod (q ^ L) => childDispTwo q (childRatio q h L y)) := by
      ext y
      rw [← Real.rpow_mul (hg2_nn L y)]
      have : (1 - a / 2) * (2 / (2 - a)) = 1 := by field_simp [(by linarith : 2 - a ≠ 0)]
      rw [this, Real.rpow_one]
    rw [hlhs_fn, hfn1, hfn2, ← (h3 L).2.2.1] at hH
    exact hH
  -- Part (3): Cauchy–Schwarz shellL2-bulk reduction for KL
  have hkl_cs : ∀ L : ℕ,
      klIncr q h L ≤
        Real.sqrt (shellL2Incr q h L) *
        Real.sqrt (uniformMean (fun y : ZMod (q ^ L) => childDispTwo q (childRatio q h L y))) := by
    intro L
    refine le_trans (hglob h hh L).2.2 ?_
    have hH := uniformMean_mul_le_holder (p := 2) (r := 2) (by norm_num) (by norm_num) (by norm_num)
      (fun y : ZMod (q ^ L) => h L y * Real.sqrt (childDispTwo q (childRatio q h L y)))
      (fun y : ZMod (q ^ L) => Real.sqrt (childDispTwo q (childRatio q h L y)))
      (fun y => mul_nonneg (hh.1 L y) (Real.sqrt_nonneg _))
      (fun y => Real.sqrt_nonneg _)
    have hlhs : (fun y : ZMod (q ^ L) =>
        h L y * Real.sqrt (childDispTwo q (childRatio q h L y)) *
        Real.sqrt (childDispTwo q (childRatio q h L y))) =
        (fun y : ZMod (q ^ L) => h L y * childDispTwo q (childRatio q h L y)) := by
      ext y; rw [mul_assoc, Real.mul_self_sqrt (hg2_nn L y)]
    have hfn1 : (fun y : ZMod (q ^ L) =>
        (h L y * Real.sqrt (childDispTwo q (childRatio q h L y))) ^ (2 : ℝ)) =
        (fun y : ZMod (q ^ L) => (h L y) ^ 2 * childDispTwo q (childRatio q h L y)) := by
      ext y; rw [Real.rpow_two, mul_pow, Real.sq_sqrt (hg2_nn L y)]
    have hfn2 : (fun y : ZMod (q ^ L) =>
        (Real.sqrt (childDispTwo q (childRatio q h L y))) ^ (2 : ℝ)) =
        (fun y : ZMod (q ^ L) => childDispTwo q (childRatio q h L y)) := by
      ext y; rw [Real.rpow_two, Real.sq_sqrt (hg2_nn L y)]
    rw [hlhs, hfn1, hfn2, ← (h3 L).2.2.1, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hH
    exact hH
  refine ⟨⟨hholder_gen, ?_⟩, ⟨hshell_red, ?_⟩, hkl_cs, ?_, ?_⟩
  · intro L
    have hsp := hholder_gen (3 / 2) (4 / 3) 4 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) L
    have h1 : (3 / 2 : ℝ) * (4 / 3) = 2 := by norm_num
    have h2 : (1 : ℝ) / (4 / 3) = 3 / 4 := by norm_num
    rwa [h1, h2] at hsp
  · intro L
    have hsp := hshell_red (3 / 2) (by norm_num) (by norm_num) L
    have h1 : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
    have h2 : (3 / 2 : ℝ) / 2 = 3 / 4 := by norm_num
    have h3' : 1 - (3 / 4 : ℝ) = 1 / 4 := by norm_num
    rwa [h1, h2, h3'] at hsp
  · intro a C B ha1 ha2 hC hcrit hsum L
    rw [h4.1 a (by linarith) L]
    have hstep : ∀ j ∈ Finset.range L,
        martingaleIncr q a h j ≤
          ((a - 1) * C ^ (a / 2)) *
          (uniformMean (fun y : ZMod (q ^ j) => childDispTwo q (childRatio q h j y))) ^
            (1 - a / 2) := by
      intro j _
      have hsh_nn : 0 ≤ shellL2Incr q h j := by
        rw [(h3 j).2.2.1]
        exact uniformMean_nonneg _ fun y => mul_nonneg (sq_nonneg _) (hg2_nn j y)
      have hsh_le : (shellL2Incr q h j) ^ (a / 2) ≤ C ^ (a / 2) :=
        Real.rpow_le_rpow hsh_nn (hcrit j) (by linarith)
      have hbulk_nn : 0 ≤ (uniformMean (fun y : ZMod (q ^ j) =>
          childDispTwo q (childRatio q h j y))) ^ (1 - a / 2) :=
        Real.rpow_nonneg (uniformMean_nonneg _ fun y => hg2_nn j y) _
      calc
        martingaleIncr q a h j
            ≤ (a - 1) * (shellL2Incr q h j) ^ (a / 2) *
                (uniformMean (fun y : ZMod (q ^ j) => childDispTwo q (childRatio q h j y))) ^
                  (1 - a / 2) := hshell_red a ha1 ha2 j
        _ ≤ (a - 1) * C ^ (a / 2) *
                (uniformMean (fun y : ZMod (q ^ j) => childDispTwo q (childRatio q h j y))) ^
                  (1 - a / 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsh_le (by linarith)) hbulk_nn
    have htot := Finset.sum_le_sum hstep
    rw [← Finset.mul_sum] at htot
    have hcoef_nn : 0 ≤ (a - 1) * C ^ (a / 2) :=
      mul_nonneg (by linarith) (Real.rpow_nonneg hC _)
    have hfin := mul_le_mul_of_nonneg_left (hsum L) hcoef_nn
    linarith
  · intro C B hC hcrit hsum L
    rw [h4.2 L]
    have hstep : ∀ j ∈ Finset.range L,
        klIncr q h j ≤
          Real.sqrt C *
          Real.sqrt (uniformMean (fun y : ZMod (q ^ j) => childDispTwo q (childRatio q h j y))) := by
      intro j _
      calc
        klIncr q h j
            ≤ Real.sqrt (shellL2Incr q h j) *
                Real.sqrt (uniformMean (fun y : ZMod (q ^ j) =>
                  childDispTwo q (childRatio q h j y))) := hkl_cs j
        _ ≤ Real.sqrt C *
                Real.sqrt (uniformMean (fun y : ZMod (q ^ j) =>
                  childDispTwo q (childRatio q h j y))) :=
              mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hcrit j)) (Real.sqrt_nonneg _)
    have htot := Finset.sum_le_sum hstep
    rw [← Finset.mul_sum] at htot
    exact le_trans htot (mul_le_mul_of_nonneg_left (hsum L) (Real.sqrt_nonneg C))

-- =================================================================================================
-- SECTION 4: Mandatory Sharp Calibrations & Epistemic Falsifications (`[OA1]`)
-- =================================================================================================

/-- **Theorem 4A (Exact Rational Positive-Covariance Yet Faster-Decay Witness `[OA1]`)**:
Using the exact-square density `h = (1/25, 49/25)` on `Fin 2` (`E_λ[h] = 1`, `h^{3/2} = (1/125, 343/125)`):
- Model A (`gA(L) = (0, 1/(L+1)^2)`) has STRICTLY LARGER positive spike–split covariance share
  `Cov_A / Δ_A = 171 / 343` than Model B (`gB(L) = (1/(2(L+1)), 1/(L+1))`, `Cov_B / Δ_B = 171 / 687`),
- YET Model A's increments `Δ_A(L) = 343 / (250 (L+1)^2)` are strictly smaller for every `L ≥ 1`
  and uniformly summable (`∑_{j < N} Δ_A(j) < 343 / 125`), while Model B's increments satisfy
  `Δ_B(L) = 687 / (500 (L+1)) > 1 / (L+1)` (harmonic divergence).
Documents `[OA1]`'s refutation of the spike–split decorrelation hypothesis. -/
theorem wall_one_positive_covariance_bulk_decay_calibration :
    let h0 : Fin 2 → ℝ := fun i => if i = 0 then 1 / 25 else 49 / 25
    let gA : ℕ → Fin 2 → ℝ := fun L i => if i = 0 then 0 else 1 / ((L + 1 : ℕ) : ℝ) ^ 2
    let gB : ℕ → Fin 2 → ℝ := fun L i =>
      if i = 0 then 1 / (2 * ((L + 1 : ℕ) : ℝ)) else 1 / ((L + 1 : ℕ) : ℝ)
    let ΔA : ℕ → ℝ := fun L => uniformMean (fun i => (h0 i) ^ (3 / 2 : ℝ) * gA L i)
    let ΔB : ℕ → ℝ := fun L => uniformMean (fun i => (h0 i) ^ (3 / 2 : ℝ) * gB L i)
    let covA : ℕ → ℝ := fun L => uniformCov (fun i => (h0 i) ^ (3 / 2 : ℝ)) (gA L)
    let covB : ℕ → ℝ := fun L => uniformCov (fun i => (h0 i) ^ (3 / 2 : ℝ)) (gB L)
    uniformMean h0 = 1 ∧
    (∀ L : ℕ,
      ΔA L = 343 / (250 * ((L + 1 : ℕ) : ℝ) ^ 2) ∧
      ΔB L = 687 / (500 * ((L + 1 : ℕ) : ℝ)) ∧
      covA L / ΔA L = 171 / 343 ∧
      covB L / ΔB L = 171 / 687 ∧
      covB L / ΔB L < covA L / ΔA L ∧
      0 < covA L ∧ 0 < covB L) ∧
    (∀ L : ℕ, 1 ≤ L → ΔA L < ΔB L) ∧
    (∀ N : ℕ, ∑ L ∈ Finset.range N, ΔA L < 343 / 125) := by
  intro h0 gA gB ΔA ΔB covA covB
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hh0_mean : uniformMean h0 = 1 := by
    unfold uniformMean
    rw [Fin.sum_univ_two, Fintype.card_fin]
    simp only [h0, ↓reduceIte, h10]
    norm_num
  have hpow0 : (1 / 25 : ℝ) ^ (3 / 2 : ℝ) = 1 / 125 := by
    have hsq : (1 / 25 : ℝ) = (1 / 5 : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]; norm_num
    rw [hsq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 5)]
    have : (2 : ℝ) * (3 / 2) = (3 : ℕ) := by norm_num
    rw [this, Real.rpow_natCast]; norm_num
  have hpow1 : (49 / 25 : ℝ) ^ (3 / 2 : ℝ) = 343 / 125 := by
    have hsq : (49 / 25 : ℝ) = (7 / 5 : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]; norm_num
    rw [hsq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 7 / 5)]
    have : (2 : ℝ) * (3 / 2) = (3 : ℕ) := by norm_num
    rw [this, Real.rpow_natCast]; norm_num
  have hmean32 : uniformMean (fun i => (h0 i) ^ (3 / 2 : ℝ)) = 172 / 125 := by
    unfold uniformMean
    rw [Fin.sum_univ_two, Fintype.card_fin]
    simp only [h0, ↓reduceIte, h10, hpow0, hpow1]
    norm_num
  have hperL : ∀ L : ℕ,
      ΔA L = 343 / (250 * ((L + 1 : ℕ) : ℝ) ^ 2) ∧
      ΔB L = 687 / (500 * ((L + 1 : ℕ) : ℝ)) ∧
      covA L / ΔA L = 171 / 343 ∧
      covB L / ΔB L = 171 / 687 ∧
      covB L / ΔB L < covA L / ΔA L ∧
      0 < covA L ∧ 0 < covB L := by
    intro L
    set n : ℝ := ((L + 1 : ℕ) : ℝ)
    have hn_pos : 0 < n := Nat.cast_pos.mpr (Nat.succ_pos L)
    have hn_ne : n ≠ 0 := hn_pos.ne'
    have hΔA : ΔA L = 343 / (250 * n ^ 2) := by
      dsimp only [ΔA]; unfold uniformMean
      rw [Fin.sum_univ_two, Fintype.card_fin]
      simp only [h0, gA, ↓reduceIte, h10, hpow0, hpow1]
      field_simp [hn_ne]; ring
    have hΔB : ΔB L = 687 / (500 * n) := by
      dsimp only [ΔB]; unfold uniformMean
      rw [Fin.sum_univ_two, Fintype.card_fin]
      simp only [h0, gB, ↓reduceIte, h10, hpow0, hpow1]
      field_simp [hn_ne]; ring
    have hmgA : uniformMean (gA L) = 1 / (2 * n ^ 2) := by
      unfold uniformMean
      rw [Fin.sum_univ_two, Fintype.card_fin]
      simp only [gA, ↓reduceIte, h10]
      field_simp [hn_ne]; ring
    have hmgB : uniformMean (gB L) = 3 / (4 * n) := by
      unfold uniformMean
      rw [Fin.sum_univ_two, Fintype.card_fin]
      simp only [gB, ↓reduceIte, h10]
      field_simp [hn_ne]; ring
    have hcovA : covA L = 171 / (250 * n ^ 2) := by
      dsimp only [covA]
      rw [uniformCov_eq_mean_mul_sub, hmean32, hmgA]
      change ΔA L - 172 / 125 * (1 / (2 * n ^ 2)) = 171 / (250 * n ^ 2)
      rw [hΔA]; field_simp [hn_ne]; ring
    have hcovB : covB L = 171 / (500 * n) := by
      dsimp only [covB]
      rw [uniformCov_eq_mean_mul_sub, hmean32, hmgB]
      change ΔB L - 172 / 125 * (3 / (4 * n)) = 171 / (500 * n)
      rw [hΔB]; field_simp [hn_ne]; ring
    have hshA : covA L / ΔA L = 171 / 343 := by
      rw [hcovA, hΔA]; field_simp [hn_ne]
    have hshB : covB L / ΔB L = 171 / 687 := by
      rw [hcovB, hΔB]; field_simp [hn_ne]
    refine ⟨hΔA, hΔB, hshA, hshB, ?_, ?_, ?_⟩
    · rw [hshA, hshB]; norm_num
    · rw [hcovA]; positivity
    · rw [hcovB]; positivity
  have hsum_inv_sq : ∀ N : ℕ, ∑ L ∈ Finset.range N, (1 : ℝ) / ((L + 1 : ℕ) : ℝ) ^ 2 < 2 := by
    have haux : ∀ N : ℕ, 1 ≤ N →
        ∑ L ∈ Finset.range N, (1 : ℝ) / ((L + 1 : ℕ) : ℝ) ^ 2 ≤ 2 - 1 / (N : ℝ) := by
      intro N hN
      induction N with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => simp; norm_num
        | succ m =>
          rw [Finset.sum_range_succ]
          have hm : 1 ≤ m + 1 := by omega
          have hih := ih hm
          have h1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have h2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hdiff : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ^ 2 ≤
              1 / ((m + 1 : ℕ) : ℝ) - 1 / ((m + 2 : ℕ) : ℝ) := by
            have hcast : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
            rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (sq_pos_of_pos h2) (mul_pos h1 h2)]
            nlinarith
          linarith
    intro N
    cases N with
    | zero => simp
    | succ k =>
      have hpos : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) :=
        one_div_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k))
      linarith [haux (k + 1) (by omega)]
  refine ⟨hh0_mean, hperL, ?_, ?_⟩
  · intro L hL
    rw [(hperL L).1, (hperL L).2.1]
    have hn : (2 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ L + 1)
    have hn_pos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by linarith
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · intro N
    have hrew : ∑ L ∈ Finset.range N, ΔA L =
        (343 / 250 : ℝ) * ∑ L ∈ Finset.range N, (1 : ℝ) / ((L + 1 : ℕ) : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun L _ => ?_
      rw [(hperL L).1]
      ring
    rw [hrew]
    linarith [hsum_inv_sq N]

/-- **Theorem 4B (Exact `q = 3` Child-Split Sandwich Strict Separation Witness `[OA1]`)**:
On the exact-square `q = 3` child split `r = (1/9, 1/9, 25/9)` (`mean r = 1`):
- `childTaylorFloor 3 (3/2) r = 176 / 405`,
- `childDisp 3 (3/2) r = 46 / 81`,
- `√(1 + childDispTwo 3 r) - 1 = √209 / 9 - 1`,
- `(1/2) * childDispTwo 3 r = 64 / 81`,
satisfying the strict chain `0 < 176/405 < 46/81 < √209/9 - 1 < 64/81` and
`(1/2) g_2(r) - g_{3/2}(r) = 2/9`. -/
theorem wall_one_q3_child_dispersion_sandwich_strict_separation_witness :
    let r : Fin 3 → ℝ := fun d => if d = 0 then 1 / 9 else if d = 1 then 1 / 9 else 25 / 9
    (∀ d, 0 ≤ r d) ∧
    (1 / (3 : ℝ)) * (∑ d : Fin 3, r d) = 1 ∧
    childTaylorFloor 3 (3 / 2) r = 176 / 405 ∧
    childDisp 3 (3 / 2) r = 46 / 81 ∧
    Real.sqrt (1 + childDispTwo 3 r) - 1 = Real.sqrt 209 / 9 - 1 ∧
    (1 / 2) * childDispTwo 3 r = 64 / 81 ∧
    (1 / 2) * childDispTwo 3 r - childDisp 3 (3 / 2) r = 2 / 9 ∧
    0 < childTaylorFloor 3 (3 / 2) r ∧
    childTaylorFloor 3 (3 / 2) r < childDisp 3 (3 / 2) r ∧
    childDisp 3 (3 / 2) r < Real.sqrt (1 + childDispTwo 3 r) - 1 ∧
    Real.sqrt (1 + childDispTwo 3 r) - 1 < (1 / 2) * childDispTwo 3 r := by
  intro r
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have hr_nn : ∀ d : Fin 3, 0 ≤ r d := fun d => by
    rcases fin3_cases d with rfl | rfl | rfl <;>
      simp only [r, ↓reduceIte, h10, h20, h21] <;> norm_num
  have hr_avg : (1 / (3 : ℝ)) * (∑ d : Fin 3, r d) = 1 := by
    rw [Fin.sum_univ_three]
    simp only [r, ↓reduceIte, h10, h20, h21]
    norm_num
  have hp19 : (1 / 9 : ℝ) ^ (3 / 2 : ℝ) = 1 / 27 := by
    have hsq : (1 / 9 : ℝ) = (1 / 3 : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]; norm_num
    rw [hsq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    have : (2 : ℝ) * (3 / 2) = (3 : ℕ) := by norm_num
    rw [this, Real.rpow_natCast]; norm_num
  have hp259 : (25 / 9 : ℝ) ^ (3 / 2 : ℝ) = 125 / 27 := by
    have hsq : (25 / 9 : ℝ) = (5 / 3 : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]; norm_num
    rw [hsq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5 / 3)]
    have : (2 : ℝ) * (3 / 2) = (3 : ℕ) := by norm_num
    rw [this, Real.rpow_natCast]; norm_num
  have h259_m12 : (25 / 9 : ℝ) ^ (-(1 / 2 : ℝ)) = 3 / 5 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 25 / 9), ← Real.sqrt_eq_rpow]
    have hsq : Real.sqrt (25 / 9 : ℝ) = 5 / 3 := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
    rw [hsq]; norm_num
  have htay : childTaylorFloor 3 (3 / 2) r = 176 / 405 := by
    unfold childTaylorFloor
    rw [Fin.sum_univ_three]
    simp only [r, ↓reduceIte, h10, h20, h21]
    have hmax1 : max (1 / 9 : ℝ) 1 = 1 := by norm_num
    have hmax2 : max (25 / 9 : ℝ) 1 = 25 / 9 := by norm_num
    have hexp : (3 / 2 : ℝ) - 2 = -(1 / 2 : ℝ) := by norm_num
    rw [hmax1, hmax2, hexp, Real.one_rpow, h259_m12]
    norm_num
  have hg32 : childDisp 3 (3 / 2) r = 46 / 81 := by
    unfold childDisp
    rw [Fin.sum_univ_three]
    simp only [r, ↓reduceIte, h10, h20, h21, hp19, hp259]
    norm_num
  have hg2 : childDispTwo 3 r = 128 / 81 := by
    unfold childDispTwo
    rw [Fin.sum_univ_three]
    simp only [r, ↓reduceIte, h10, h20, h21]
    norm_num
  have hsqrt_eq : Real.sqrt (1 + childDispTwo 3 r) - 1 = Real.sqrt 209 / 9 - 1 := by
    rw [hg2]
    have h1 : (1 : ℝ) + 128 / 81 = 209 / 81 := by norm_num
    rw [h1, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 209)]
    have h81 : Real.sqrt 81 = 9 := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
    rw [h81]
  have hhalf_g2 : (1 / 2) * childDispTwo 3 r = 64 / 81 := by rw [hg2]; norm_num
  have hdiff : (1 / 2) * childDispTwo 3 r - childDisp 3 (3 / 2) r = 2 / 9 := by
    rw [hhalf_g2, hg32]; norm_num
  have hsq209 : Real.sqrt 209 ^ 2 = 209 := Real.sq_sqrt (by norm_num)
  have hpos209 : 0 < Real.sqrt 209 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨hr_nn, hr_avg, htay, hg32, hsqrt_eq, hhalf_g2, hdiff, ?_, ?_, ?_, ?_⟩
  · rw [htay]; norm_num
  · rw [htay, hg32]; norm_num
  · rw [hg32, hsqrt_eq]
    have : (127 / 9 : ℝ) < Real.sqrt 209 := by nlinarith [hsq209, hpos209]
    linarith
  · rw [hsqrt_eq, hhalf_g2]
    have : Real.sqrt 209 < 145 / 9 := by nlinarith [hsq209, hpos209]
    linarith

/-- **Theorem 4C (Exact `β_c = 2` Criticality Boundary Calibration for `shellL2`-Bulk KL Reduction)**:
Under flat `shellL2_L = 1`, `√(1/(j+1)^4) = 1/(j+1)^2` has uniformly bounded finite prefix sums `< 2`,
while at the critical exponent `β = 2`, `√(1/(j+1)^2) = 1/(j+1)` diverges harmonically
(`∑_{j < 2^k} 1/(j+1) ≥ 1 + k / 2`), proving `β > 2` is the sharp threshold of the Cauchy–Schwarz
`shellL2`-bulk KL reduction. -/
theorem wall_one_beta_two_criticality_boundary_calibration :
    (∀ N : ℕ, ∑ j ∈ Finset.range N, Real.sqrt (1 / ((j + 1 : ℕ) : ℝ) ^ 4) < 2) ∧
    (∀ k : ℕ, 1 + (k : ℝ) / 2 ≤
      ∑ j ∈ Finset.range (2 ^ k), Real.sqrt (1 / ((j + 1 : ℕ) : ℝ) ^ 2)) := by
  have hsq4 : ∀ j : ℕ, Real.sqrt (1 / ((j + 1 : ℕ) : ℝ) ^ 4) = 1 / ((j + 1 : ℕ) : ℝ) ^ 2 := by
    intro j
    have h1 : (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 4 = (1 / ((j + 1 : ℕ) : ℝ) ^ 2) ^ 2 := by ring
    rw [h1, Real.sqrt_sq (by positivity)]
  have hsq2 : ∀ j : ℕ, Real.sqrt (1 / ((j + 1 : ℕ) : ℝ) ^ 2) = 1 / ((j + 1 : ℕ) : ℝ) := by
    intro j
    have h1 : (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 = (1 / ((j + 1 : ℕ) : ℝ)) ^ 2 := by ring
    rw [h1, Real.sqrt_sq (by positivity)]
  refine ⟨?_, ?_⟩
  · intro N
    simp_rw [hsq4]
    have haux : ∀ M : ℕ, 1 ≤ M →
        ∑ j ∈ Finset.range M, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 ≤ 2 - 1 / (M : ℝ) := by
      intro M hM
      induction M with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => simp; norm_num
        | succ k =>
          rw [Finset.sum_range_succ]
          have hih := ih (by omega)
          have h1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have h2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hdiff : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2 ≤
              1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) := by
            have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
            rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (sq_pos_of_pos h2) (mul_pos h1 h2)]
            nlinarith
          linarith
    cases N with
    | zero => simp
    | succ m =>
      have hpos : (0 : ℝ) < 1 / ((m + 1 : ℕ) : ℝ) :=
        one_div_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos m))
      linarith [haux (m + 1) (by omega)]
  · intro k
    simp_rw [hsq2]
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      rw [hsplit, Finset.sum_range_add]
      have hblock : (1 / 2 : ℝ) ≤
          ∑ x ∈ Finset.range (2 ^ k), (1 : ℝ) / ((2 ^ k + x + 1 : ℕ) : ℝ) := by
        have hpt : ∀ x ∈ Finset.range (2 ^ k),
            (1 : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ) ≤ (1 : ℝ) / ((2 ^ k + x + 1 : ℕ) : ℝ) := by
          intro x hx
          have hxlt : x < 2 ^ k := Finset.mem_range.mp hx
          have hle : ((2 ^ k + x + 1 : ℕ) : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by
            exact_mod_cast (show 2 ^ k + x + 1 ≤ 2 ^ (k + 1) by omega)
          exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega)) hle
        have hsum_ge := Finset.sum_le_sum hpt
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_ge
        have heq : (2 ^ k : ℝ) * (1 / ((2 ^ (k + 1) : ℕ) : ℝ)) = 1 / 2 := by
          have h2k : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
          have hcast : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by
            push_cast [pow_succ]; ring
          rw [hcast]
          field_simp [h2k]
          norm_cast
        have hcast2 : ((2 ^ k : ℕ) : ℝ) * (1 / ((2 ^ (k + 1) : ℕ) : ℝ)) = 1 / 2 := by
          simpa using heq
        linarith
      push_cast at ih hblock ⊢
      linarith

-- =================================================================================================
-- SECTION 5: Unified Wave 44 Grand Master Capstone
-- =================================================================================================

/-- **Wave 44 Grand Master Capstone (`[OA1]` — Pure Wall-1 All-`α` Martingale Child-Dispersion
Dissection, Zero-Log Sandwich, Universal Hölder Splitting, `shellL2`-Bulk Reduction, & Calibrations)**:
Unifies all four pillars with zero `Collatz/` dependencies and zero finite lookup tables:
1. Exact all-`α` martingale child-dispersion identity `Δ_L^{(α)} = E_λ[h_L^α · g_α(r)]` and
   exact covariance split `Δ_L^{(α)} = E_λ[h_L^α] E_λ[g_α(r)] + Cov_λ(h_L^α, g_α(r))`;
2. Exact pointwise zero-log sandwich `childTaylorFloor ≤ g_α ≤ (1 + g_2)^{α-1} - 1 ≤ (α-1) g_2`,
   1-line exact identity `(1/2) g_2 - g_{3/2} = (1/2) mean_d[r_d(√r_d - 1)^2] ≥ 0`, and KL bridge
   `(α-1) g_1 ≤ log(1 + g_α) ≤ g_α`;
3. Unweighted Hölder splitting (`p = 4/3, p' = 4` at `α = 3/2`) AND new `shellL2`-bulk reductions
   `Δ_L^{(α)} ≤ (α-1)(shellL2_L)^{α/2}(E_λ[g_2])^{1-α/2}` (`α ∈ (1, 2)`) and
   `δ_L ≤ √(shellL2_L) √(E_λ[g_2])` with conditional uniform `L^α` / finite-KL criteria;
4. All three sharp calibrations: positive-covariance faster-decay witness (`171/343 > 171/687`),
   strict `q = 3` sandwich chain (`0 < 176/405 < 46/81 < √209/9 - 1 < 64/81`), and sharp
   `β_c = 2` criticality boundary. -/
theorem wall_one_wave44_martingale_child_dispersion_holder_and_bulk_reduction_master :
    -- (1) Exact martingale child-dispersion identity & covariance split
    (∀ (q : ℕ) [NeZero q], 2 ≤ q → ∀ (h : ∀ L : ℕ, ZMod (q ^ L) → ℝ),
      IsProjectiveDensity q h → ∀ a : ℝ, 0 < a → ∀ L : ℕ,
      martingaleIncr q a h L =
        uniformMean (fun y : ZMod (q ^ L) => (h L y) ^ a * childDisp q a (childRatio q h L y)) ∧
      martingaleIncr q a h L =
        densityMoment q a h L *
          uniformMean (fun y : ZMod (q ^ L) => childDisp q a (childRatio q h L y)) +
        uniformCov (fun y : ZMod (q ^ L) => (h L y) ^ a)
          (fun y : ZMod (q ^ L) => childDisp q a (childRatio q h L y))) ∧
    -- (2) Exact pointwise sandwich & 1-line α = 3/2 algebraic identity
    (∀ (q : ℕ) [NeZero q], 2 ≤ q → ∀ (r : Fin q → ℝ),
      (∀ d, 0 ≤ r d) → (1 / (q : ℝ)) * (∑ d : Fin q, r d) = 1 →
      (1 / 2) * childDispTwo q r - childDisp q (3 / 2) r =
        (1 / 2) * ((1 / (q : ℝ)) * ∑ d : Fin q, r d * (Real.sqrt (r d) - 1) ^ 2) ∧
      (∀ a : ℝ, 1 < a → a ≤ 2 →
        childTaylorFloor q a r ≤ childDisp q a r ∧
        childDisp q a r ≤ (a - 1) * childDispTwo q r ∧
        (a - 1) * childDispOne q r ≤ childDisp q a r)) ∧
    -- (3) Universal Hölder splitting & shellL2-bulk reductions
    (∀ (q : ℕ) [NeZero q], 2 ≤ q → ∀ (h : ∀ L : ℕ, ZMod (q ^ L) → ℝ),
      IsProjectiveDensity q h → ∀ L : ℕ,
      martingaleIncr q (3 / 2) h L ≤
        (densityMoment q 2 h L) ^ (3 / 4 : ℝ) *
        (uniformMean (fun y : ZMod (q ^ L) =>
          (childDisp q (3 / 2) (childRatio q h L y)) ^ (4 : ℝ))) ^ (1 / 4 : ℝ) ∧
      (∀ a : ℝ, 1 < a → a < 2 →
        martingaleIncr q a h L ≤
          (a - 1) * (shellL2Incr q h L) ^ (a / 2) *
          (uniformMean (fun y : ZMod (q ^ L) => childDispTwo q (childRatio q h L y))) ^
            (1 - a / 2)) ∧
      klIncr q h L ≤
        Real.sqrt (shellL2Incr q h L) *
        Real.sqrt (uniformMean (fun y : ZMod (q ^ L) => childDispTwo q (childRatio q h L y)))) ∧
    -- (4) Three sharp calibrations
    (((171 / 687 : ℝ) < 171 / 343) ∧
      (0 < (176 / 405 : ℝ) ∧ (176 / 405 : ℝ) < 46 / 81 ∧
        (46 / 81 : ℝ) < Real.sqrt 209 / 9 - 1 ∧ Real.sqrt 209 / 9 - 1 < 64 / 81) ∧
      (∀ N : ℕ, ∑ j ∈ Finset.range N, Real.sqrt (1 / ((j + 1 : ℕ) : ℝ) ^ 4) < 2) ∧
      (∀ k : ℕ, 1 + (k : ℝ) / 2 ≤
        ∑ j ∈ Finset.range (2 ^ k), Real.sqrt (1 / ((j + 1 : ℕ) : ℝ) ^ 2))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q _ hq h hh a ha L
    exact (wall_one_martingale_child_dispersion_identity_and_covariance_split q hq h hh).2.1 a ha L
  · intro q _ hq r hr havg
    rcases wall_one_pointwise_child_dispersion_zero_log_sandwich_and_kl_bridge q hq with
      ⟨h1, h2, _, h4, _⟩
    refine ⟨(h1 r hr havg).1, fun a ha1 ha2 => ?_⟩
    rcases h2 a ha1 ha2 r hr havg with ⟨_, htay, _, hhold, hlin⟩
    rcases h4 a ha1 r hr havg with ⟨_, hkl1, hkl2⟩
    exact ⟨htay, le_trans hhold hlin, le_trans hkl1 hkl2⟩
  · intro q _ hq h hh L
    rcases wall_one_martingale_holder_splitting_and_shellL2_bulk_reduction q hq h hh with
      ⟨⟨_, h1b⟩, ⟨h2a, _⟩, h3, _⟩
    exact ⟨h1b L, fun a ha1 ha2 => h2a a ha1 ha2 L, h3 L⟩
  · refine ⟨by norm_num, ?_, wall_one_beta_two_criticality_boundary_calibration.1,
      wall_one_beta_two_criticality_boundary_calibration.2⟩
    rcases wall_one_q3_child_dispersion_sandwich_strict_separation_witness with
      ⟨_, _, htay, hg32, hsq, hg2, _, hlt1, hlt2, hlt3, hlt4⟩
    rw [htay] at hlt1 hlt2
    rw [hg32] at hlt2 hlt3
    rw [hsq] at hlt3 hlt4
    rw [hg2] at hlt4
    exact ⟨hlt1, hlt2, hlt3, hlt4⟩

end WallOneMartingaleChildDispersionSandwichHolderSplittingAndBulkL2CriticalReduction

end
