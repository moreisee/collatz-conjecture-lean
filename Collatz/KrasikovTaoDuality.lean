module

public import Collatz.LogDensity
public import Collatz.TaoFourier
public import Collatz.TaoProp114
public import Collatz.TaoProp117
public import Collatz.KrasikovLagarias

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Krasikov–Tao Duality, Generating Function `G_{K,θ}`, Superpolynomial Defect, and Odometer Barrier

This module formalizes all five theorems of `research/kl_conjecture11_attack.md` directly on top of
the already-verified modules `Collatz.LogDensity`, `Collatz.TaoFourier`, `Collatz.TaoProp114`,
`Collatz.TaoProp117`, and `Collatz.KrasikovLagarias`, using purely finite sums (zero `MeasureTheory`)
and strictly standard Lean foundations:

1. **Exact Krasikov–Tao Duality & Finite-Level Adjointness (Theorem 1.1)**:
   - `taoDensity k i := (3 / 2) * 3^(k - 1) * syrMeasure k (3 * i + 2)` on `Fin (3^(k - 1))`.
   - `taoDensity_one`, `taoDensity_pos`, `taoDensity_avg_eq_one`.
   - Exact real-space two-term recurrence for `syrMeasure`, yielding `taoDensity_recurrence`
     (`h_k = (1/4) U_0 h_k + B h_{k-1}`) and `taoDensity_eq_mean_op`
     (`taoLinearOp hk (taoDensity k) = taoDensity k`) for every `k ≥ 2`.
   - Exact finite-level adjoint `taoP` satisfying `∑ j, taoP hk g j * f j = ∑ i, g i * taoLinearOp hk f i`.

2. **Explicit Generating Function `G_{K,θ}`, `λ`-Deformed Density, & Asymptotic Bridges (Theorem 2.1)**:
   - `taoGenFun K θ` and the 4-line exact pointwise identity `taoGenFun_exact_identity`.
   - Finite-level sub-eigenvector bounds `taoGenFun_minOp_subeig` and
     `taoGenFun_minOp_subeig_of_min_density` (`min taoDensity K ≥ 3 * θ^K / (1 - θ) →`
     strictly positive `taoMinOp (K + 1)` sub-eigenvector at `θ`).
   - Asymptotic `λ = 2` spectral-radius-`1` reductions `rho_two_eq_one_of_taoDensity_subexp` and
     `rho_two_eq_one_of_taoDensity_neg_moments`.
   - Exact `λ`-deformed Syracuse density `taoDensityLam lam k` (matching `taoDensityLam 2 k = taoDensity k`
     and having strict Haar growth `taoHaarFactor lam = lam^(log_2 3) / (3 * (lam - 1)) > 1` for
     `lam ∈ (1, 2)`), its 4-line sub-eigenvector bridge `taoDensityLam_minOpLam_subeig` directly into
     `KrasikovLagarias.krasikov_lagarias_thm21`, and full gap-free almost-linear `reachesOneCount`
     bridges `reachesOneCount_almost_linear_of_taoDensity_subexp` and
     `reachesOneCount_almost_linear_of_taoDensity_neg_moments`.

3. **Unconditional Superpolynomial `L¹` Eigenfunction Defect & Subcritical Decay (Theorem 1.3)**:
   - `taoDensity_l1_cauchy_superpoly` and `taoDensity_minOp_l1_superpoly` unconditionally from
     `tao_prop_114_of_prop117` + `tao_prop_117`: for every `A : ℕ`, `∃ C > 0, ∀ k ≥ 2`,
     `taoHaarAvg |taoDensity k - taoMinOp hk (taoDensity k)| ≤ C * (k : ℝ)^(-(A : ℤ))`.
   - `subcritical_eigenmeasure_taoDensity_decay`: exact exponential decay
     `≤ (3 / (4 * (1 - ρ))) * ρ^(k - 1)` for any finite-level probability weight satisfying the
     subcritical adjoint inequality `taoP hK μ ≤ ρ * μ` (`0 < ρ < 1`).

4. **Exact Odometer Counterexample Barrier (Theorem 1.2)**:
   - `odomMinOp hk f` on `Fin (3^k)` and unconditional barrier `odometer_counterexample_barrier`:
     `∀ k ≥ 1, ∀ f : Fin (3^k) → ℝ, (∀ i, 0 < f i) → ∃ i, odomMinOp hk f i ≤ (9 / 10) * f i`
     using the explicit geometric weights `w 0 = 1`, `w (n + 1) = (1/2) * (2/5)^n` along
     `(u_k + n) % 3^k` (`u_k = (3^k - 1) / 2`).

5. **Concave-Power Sub-Eigenfunction Lemma (Theorem 2.2)**:
   - `concave_power_subeigenfunction`: for `0 < p < 1` and `f > 0`,
     `taoLinearOp hk f ≥ f → taoLinearOp hk (fun j => (f j)^p) ≥ (4 : ℝ)^(p - 1) * (f i)^p`.

> **Epistemic Note**: At `λ = 2`, sub-exponential decay or uniform negative moments of `taoDensity`
> unconditionally yield `ρ_∞(T_2) = 1` (`∀ θ < 1, ∃ K ≥ 2, ∃ c > 0, θ * c ≤ taoMinOp K c`). Passing
> from `λ = 2` to `∀ λ < 2, ρ_∞(T_λ) ≥ 1` (needed by `krasikov_lagarias_thm21` for
> `reachesOneCount X ≥ c * X^(1 - ε)`) would require ruling out a flat plateau `ρ_∞(T_λ) ≡ 1` near
> `λ = 2`. Formulating the `reachesOneCount` bridges on the exact `λ`-deformed density
> `taoNormDensityLam lam k` (which equals `taoDensity k` at `λ = 2` and has strict Haar growth
> `taoHaarFactor lam > 1` for `λ ∈ (1, 2)`) eliminates that subtlety completely.
-/

@[expose] public section

open scoped Classical

/-!
## 1. Exact Krasikov–Tao Duality and Finite-Level Adjointness (Theorem 1.1)
-/

/-- Normalized Haar expectation on `Fin (3 ^ n)`. -/
noncomputable def taoHaarAvg {n : ℕ} (f : Fin (3 ^ n) → ℝ) : ℝ :=
  (1 / ((3 ^ n : ℕ) : ℝ)) * ∑ i : Fin (3 ^ n), f i

/-- Natural `3`-adic lift of a function from `Fin (3 ^ m)` to `Fin (3 ^ n)` (`m ≤ n`). -/
def taoLift {m n : ℕ} (_hmn : m ≤ n) (f : Fin (3 ^ m) → ℝ) (i : Fin (3 ^ n)) : ℝ :=
  f ⟨i.val % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

/-- Compressed `U_0` transition `i ↦ (4 * i + 2) % 3 ^ (k - 1)` on `Fin (3 ^ (k - 1))`. -/
def taoNext4 (k : ℕ) (i : Fin (3 ^ (k - 1))) : Fin (3 ^ (k - 1)) :=
  ⟨next4 k i.val, next4_lt k i.val⟩

/-- Fiber mean of `f : Fin (3 ^ (k - 1)) → ℝ` over the 3 lifts `r, r + 3^(k-2), r + 2 * 3^(k-2)`. -/
noncomputable def taoLiftMean3 {k : ℕ} (hk : 2 ≤ k) (f : Fin (3 ^ (k - 1)) → ℝ)
    (r : Fin (3 ^ (k - 2))) : ℝ :=
  have hpow : 3 * 3 ^ (k - 2) = 3 ^ (k - 1) := three_mul_pow_sub_two hk
  (1 / 3 : ℝ) *
    (f ⟨r.val, by have := r.isLt; omega⟩ +
     f ⟨r.val + 3 ^ (k - 2), by have := r.isLt; omega⟩ +
     f ⟨r.val + 2 * 3 ^ (k - 2), by have := r.isLt; omega⟩)

/-- Branch operator `B` mapping `Fin (3 ^ (k - 2)) → ℝ` to `Fin (3 ^ (k - 1)) → ℝ` at `λ = 2`. -/
noncomputable def taoBranchOp {k : ℕ} (_hk : 2 ≤ k) (f : Fin (3 ^ (k - 2)) → ℝ)
    (i : Fin (3 ^ (k - 1))) : ℝ :=
  (if i.val % 3 = 0 then (3 / 4 : ℝ) * f ⟨r1 k i.val, r1_lt k i.val⟩ else 0) +
  (if i.val % 3 = 2 then (3 / 2 : ℝ) * f ⟨r3 k i.val, r3_lt k i.val⟩ else 0)

/-- Finite-level mean Krasikov–Lagarias operator `T_2^{(k, mean)}` on `Fin (3 ^ (k - 1)) → ℝ`. -/
noncomputable def taoLinearOp {k : ℕ} (hk : 2 ≤ k) (f : Fin (3 ^ (k - 1)) → ℝ)
    (i : Fin (3 ^ (k - 1))) : ℝ :=
  (1 / 4 : ℝ) * f (taoNext4 k i) +
  (if i.val % 3 = 0 then (3 / 4 : ℝ) * taoLiftMean3 hk f ⟨r1 k i.val, r1_lt k i.val⟩ else 0) +
  (if i.val % 3 = 2 then (3 / 2 : ℝ) * taoLiftMean3 hk f ⟨r3 k i.val, r3_lt k i.val⟩ else 0)

/-- Finite-level min Krasikov–Lagarias operator `T_2^{(k)}` on `Fin (3 ^ (k - 1)) → ℝ`
(definitionally identical to `KrasikovLagarias.klOpTwo`). -/
noncomputable def taoMinOp {k : ℕ} (hk : 2 ≤ k) (c : Fin (3 ^ (k - 1)) → ℝ)
    (i : Fin (3 ^ (k - 1))) : ℝ :=
  (1 / 4 : ℝ) * c (taoNext4 k i) +
  (if i.val % 3 = 0 then (3 / 4 : ℝ) * liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩ else 0) +
  (if i.val % 3 = 2 then (3 / 2 : ℝ) * liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩ else 0)

/-- General-`λ` finite-level min Krasikov–Lagarias operator `T_λ^{(k)}` on `Fin (3 ^ (k - 1)) → ℝ`,
matching the exact RHS of `KrasikovLagarias.krasikov_lagarias_thm21`. -/
noncomputable def taoMinOpLam {k : ℕ} (hk : 2 ≤ k) (lam : ℝ) (c : Fin (3 ^ (k - 1)) → ℝ)
    (i : Fin (3 ^ (k - 1))) : ℝ :=
  lam ^ (-2 : ℝ) * c (taoNext4 k i) +
  (if i.val % 3 = 0 then
    lam ^ (Real.log 3 / Real.log 2 - 2) * liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩
  else 0) +
  (if i.val % 3 = 2 then
    lam ^ (Real.log 3 / Real.log 2 - 1) * liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩
  else 0)

/-- Bijection `taoNext4 k` as an `Equiv` on `Fin (3 ^ (k - 1))` (`k ≥ 1`). -/
noncomputable def taoNext4Equiv {k : ℕ} (hk : 1 ≤ k) : Fin (3 ^ (k - 1)) ≃ Fin (3 ^ (k - 1)) :=
  Equiv.ofBijective (taoNext4 k) (next4_bijective hk)

/-- Bijection `q ↦ r1 k (3 * q)` as an `Equiv` on `Fin (3 ^ (k - 2))`. -/
noncomputable def taoR1Equiv (k : ℕ) : Fin (3 ^ (k - 2)) ≃ Fin (3 ^ (k - 2)) :=
  Equiv.ofBijective (fun q => ⟨r1 k (3 * q.val), r1_lt k (3 * q.val)⟩) (r1_three_mul_bijective k)

/-- Bijection `q ↦ r3 k (3 * q + 2)` as an `Equiv` on `Fin (3 ^ (k - 2))`. -/
noncomputable def taoR3Equiv (k : ℕ) : Fin (3 ^ (k - 2)) ≃ Fin (3 ^ (k - 2)) :=
  Equiv.ofBijective (fun q => ⟨r3 k (3 * q.val + 2), r3_lt k (3 * q.val + 2)⟩)
    (r3_three_mul_add_two_bijective k)

/-- Exact finite-level adjoint operator `P` of `taoLinearOp` on `Fin (3 ^ (k - 1)) → ℝ`:
`∑ j, taoP hk g j * f j = ∑ i, g i * taoLinearOp hk f i`. -/
noncomputable def taoP {k : ℕ} (hk : 2 ≤ k) (g : Fin (3 ^ (k - 1)) → ℝ)
    (j : Fin (3 ^ (k - 1))) : ℝ :=
  have hpow : 3 * 3 ^ (k - 2) = 3 ^ (k - 1) := three_mul_pow_sub_two hk
  let r : Fin (3 ^ (k - 2)) := ⟨j.val % 3 ^ (k - 2), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  let q1 : Fin (3 ^ (k - 2)) := (taoR1Equiv k).symm r
  let q3 : Fin (3 ^ (k - 2)) := (taoR3Equiv k).symm r
  (1 / 4 : ℝ) * g ((taoNext4Equiv (by omega : 1 ≤ k)).symm j) +
  (1 / 4 : ℝ) * g ⟨3 * q1.val, by have := q1.isLt; omega⟩ +
  (1 / 2 : ℝ) * g ⟨3 * q3.val + 2, by have := q3.isLt; omega⟩

/-- Tao's normalized Syracuse density `h_k` on `Ω / 3^k ℤ_3 ≃ Fin (3^(k-1))`
(`i ↦ 3 * i + 2 (mod 3^k)`):
`taoDensity k i := (3 / 2) * 3^(k - 1) * syrMeasure k (3 * i + 2)`. -/
noncomputable def taoDensity (k : ℕ) (i : Fin (3 ^ (k - 1))) : ℝ :=
  (3 / 2 : ℝ) * ((3 ^ (k - 1) : ℕ) : ℝ) * syrMeasure k ((3 * i.val + 2 : ℕ) : ZMod (3 ^ k))

section KrasikovTaoDualityCore

private theorem three_pow_pos_kt (n : ℕ) : 0 < 3 ^ n :=
  Nat.pow_pos (by decide)

private theorem three_pow_odd_kt (n : ℕ) : 3 ^ n % 2 = 1 := by
  induction n with
  | zero => decide
  | succ m ih => rw [pow_succ, Nat.mul_mod, ih]

private theorem taoDensity_congr {a b : ℕ} (h : a = b)
    (i : Fin (3 ^ (a - 1))) (j : Fin (3 ^ (b - 1))) (hij : i.val = j.val) :
    taoDensity a i = taoDensity b j := by
  subst h; exact congrArg (taoDensity a) (Fin.ext hij)

private theorem taoLinearOp_eq_next4_add_branch {k : ℕ} (hk : 2 ≤ k)
    (f : Fin (3 ^ (k - 1)) → ℝ) (i : Fin (3 ^ (k - 1))) :
    taoLinearOp hk f i =
      (1 / 4 : ℝ) * f (taoNext4 k i) + taoBranchOp hk (taoLiftMean3 hk f) i := by
  unfold taoLinearOp taoBranchOp
  ring

theorem taoMinOp_eq_klOpTwo {k : ℕ} (hk : 2 ≤ k) (c : Fin (3 ^ (k - 1)) → ℝ) :
    taoMinOp hk c = klOpTwo hk c := by
  funext i; rfl

theorem taoMinOp_le_taoLinearOp {k : ℕ} (hk : 2 ≤ k) (f : Fin (3 ^ (k - 1)) → ℝ)
    (i : Fin (3 ^ (k - 1))) :
    taoMinOp hk f i ≤ taoLinearOp hk f i := by
  have hmin_le_mean : ∀ r : Fin (3 ^ (k - 2)), liftMin3 hk f r ≤ taoLiftMean3 hk f r := by
    intro r
    have h0 := liftMin3_le hk f r 0
    have h1 := liftMin3_le hk f r 1
    have h2 := liftMin3_le hk f r 2
    unfold taoLiftMean3
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, add_zero, one_mul] at h0 h1 h2
    linarith
  unfold taoMinOp taoLinearOp
  have h1 :
      (if i.val % 3 = 0 then (3 / 4 : ℝ) * liftMin3 hk f ⟨r1 k i.val, r1_lt k i.val⟩ else 0) ≤
      (if i.val % 3 = 0 then (3 / 4 : ℝ) * taoLiftMean3 hk f ⟨r1 k i.val, r1_lt k i.val⟩ else 0) := by
    split_ifs
    · linarith [hmin_le_mean ⟨r1 k i.val, r1_lt k i.val⟩]
    · exact le_rfl
  have h3 :
      (if i.val % 3 = 2 then (3 / 2 : ℝ) * liftMin3 hk f ⟨r3 k i.val, r3_lt k i.val⟩ else 0) ≤
      (if i.val % 3 = 2 then (3 / 2 : ℝ) * taoLiftMean3 hk f ⟨r3 k i.val, r3_lt k i.val⟩ else 0) := by
    split_ifs
    · linarith [hmin_le_mean ⟨r3 k i.val, r3_lt k i.val⟩]
    · exact le_rfl
  linarith

/-- Exact `3`-lift fiber decomposition of `Fin (3 ^ (k - 1))` as `Fin (3 ^ (k - 2)) × Fin 3`. -/
private def liftEquiv {k : ℕ} (hk : 2 ≤ k) :
    Fin (3 ^ (k - 2)) × Fin 3 ≃ Fin (3 ^ (k - 1)) :=
  have hpow : 3 * 3 ^ (k - 2) = 3 ^ (k - 1) := three_mul_pow_sub_two hk
  { toFun := fun p => ⟨p.1.val + p.2.val * 3 ^ (k - 2), by
      have hj2 : p.2.val * 3 ^ (k - 2) ≤ 2 * 3 ^ (k - 2) :=
        Nat.mul_le_mul_right _ (by have := p.2.isLt; omega)
      have := p.1.isLt; omega⟩
    invFun := fun i => (⟨i.val % 3 ^ (k - 2), Nat.mod_lt _ (three_pow_pos_kt _)⟩,
      ⟨i.val / 3 ^ (k - 2), Nat.div_lt_of_lt_mul (by have := i.isLt; omega)⟩)
    left_inv := fun ⟨r, s⟩ => by
      ext
      · dsimp only; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
      · dsimp only
        rw [Nat.add_mul_div_right _ _ (three_pow_pos_kt _), Nat.div_eq_of_lt r.isLt, zero_add]
    right_inv := fun i => by ext; dsimp only; rw [mul_comm, Nat.mod_add_div] }

/-- Exact mod-3 residue decomposition `Fin (3 ^ (k - 2)) × Fin 3 ≃ Fin (3 ^ (k - 1))`. -/
private def mod3Equiv {k : ℕ} (hk : 2 ≤ k) :
    Fin (3 ^ (k - 2)) × Fin 3 ≃ Fin (3 ^ (k - 1)) :=
  have hpow : 3 * 3 ^ (k - 2) = 3 ^ (k - 1) := three_mul_pow_sub_two hk
  { toFun := fun p => ⟨3 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
    invFun := fun i => (⟨i.val / 3, by have := i.isLt; omega⟩,
      ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩)
    left_inv := fun ⟨q, r⟩ => by ext <;> dsimp only <;> have := r.isLt <;> omega
    right_inv := fun i => by ext; dsimp only; omega }

theorem taoP_nonneg {k : ℕ} (hk : 2 ≤ k) {g : Fin (3 ^ (k - 1)) → ℝ}
    (hg : ∀ i, 0 ≤ g i) (j : Fin (3 ^ (k - 1))) :
    0 ≤ taoP hk g j := by
  unfold taoP
  have h1 := hg ((taoNext4Equiv (by omega : 1 ≤ k)).symm j)
  have h2 := hg ⟨3 * ((taoR1Equiv k).symm ⟨j.val % 3 ^ (k - 2), Nat.mod_lt _ (three_pow_pos_kt _)⟩).val,
    by have := ((taoR1Equiv k).symm ⟨j.val % 3 ^ (k - 2), Nat.mod_lt _ (three_pow_pos_kt _)⟩).isLt
       have := three_mul_pow_sub_two hk; omega⟩
  have h3 := hg ⟨3 * ((taoR3Equiv k).symm ⟨j.val % 3 ^ (k - 2), Nat.mod_lt _ (three_pow_pos_kt _)⟩).val + 2,
    by have := ((taoR3Equiv k).symm ⟨j.val % 3 ^ (k - 2), Nat.mod_lt _ (three_pow_pos_kt _)⟩).isLt
       have := three_mul_pow_sub_two hk; omega⟩
  linarith

theorem taoP_const_one {k : ℕ} (hk : 2 ≤ k) (j : Fin (3 ^ (k - 1))) :
    taoP hk (fun _ => 1) j = 1 := by
  unfold taoP; norm_num

/-- **Theorem 1.1(1) — Exact Finite-Level Adjointness**:
for every `k ≥ 2` and all `g f : Fin (3 ^ (k - 1)) → ℝ`,
`∑ j, taoP hk g j * f j = ∑ i, g i * taoLinearOp hk f i`. -/
theorem taoP_adjoint {k : ℕ} (hk : 2 ≤ k) (g f : Fin (3 ^ (k - 1)) → ℝ) :
    ∑ j : Fin (3 ^ (k - 1)), taoP hk g j * f j =
      ∑ i : Fin (3 ^ (k - 1)), g i * taoLinearOp hk f i := by
  have hk1 : 1 ≤ k := by omega
  have hpow : 3 * 3 ^ (k - 2) = 3 ^ (k - 1) := three_mul_pow_sub_two hk
  -- Expand LHS into 3 terms
  have hlhs :
      ∑ j : Fin (3 ^ (k - 1)), taoP hk g j * f j =
        (1 / 4 : ℝ) * (∑ j : Fin (3 ^ (k - 1)), g ((taoNext4Equiv hk1).symm j) * f j) +
        (1 / 4 : ℝ) * (∑ j : Fin (3 ^ (k - 1)),
          g ⟨3 * ((taoR1Equiv k).symm ⟨j.val % 3 ^ (k - 2), Nat.mod_lt _ (three_pow_pos_kt _)⟩).val,
            by have := ((taoR1Equiv k).symm ⟨j.val % 3 ^ (k - 2), Nat.mod_lt _ (three_pow_pos_kt _)⟩).isLt; omega⟩ * f j) +
        (1 / 2 : ℝ) * (∑ j : Fin (3 ^ (k - 1)),
          g ⟨3 * ((taoR3Equiv k).symm ⟨j.val % 3 ^ (k - 2), Nat.mod_lt _ (three_pow_pos_kt _)⟩).val + 2,
            by have := ((taoR3Equiv k).symm ⟨j.val % 3 ^ (k - 2), Nat.mod_lt _ (three_pow_pos_kt _)⟩).isLt; omega⟩ * f j) := by
    unfold taoP
    simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  -- Expand RHS into 3 terms
  have hrhs :
      ∑ i : Fin (3 ^ (k - 1)), g i * taoLinearOp hk f i =
        (1 / 4 : ℝ) * (∑ i : Fin (3 ^ (k - 1)), g i * f (taoNext4 k i)) +
        (3 / 4 : ℝ) * (∑ i : Fin (3 ^ (k - 1)),
          if i.val % 3 = 0 then g i * taoLiftMean3 hk f ⟨r1 k i.val, r1_lt k i.val⟩ else 0) +
        (3 / 2 : ℝ) * (∑ i : Fin (3 ^ (k - 1)),
          if i.val % 3 = 2 then g i * taoLiftMean3 hk f ⟨r3 k i.val, r3_lt k i.val⟩ else 0) := by
    unfold taoLinearOp
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; split_ifs <;> ring
    · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; split_ifs <;> ring
  -- Term 1: bijection `taoNext4Equiv hk1`
  have hT1 :
      ∑ j : Fin (3 ^ (k - 1)), g ((taoNext4Equiv hk1).symm j) * f j =
        ∑ i : Fin (3 ^ (k - 1)), g i * f (taoNext4 k i) := by
    rw [← Equiv.sum_comp (taoNext4Equiv hk1)]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Equiv.symm_apply_apply]
    rfl
  -- Helper for `liftEquiv` sum of `(fun r => h r) (j % M) * f j`
  have hfib_sum : ∀ h : Fin (3 ^ (k - 2)) → ℝ,
      ∑ j : Fin (3 ^ (k - 1)), h ⟨j.val % 3 ^ (k - 2), Nat.mod_lt _ (three_pow_pos_kt _)⟩ * f j =
        3 * ∑ r : Fin (3 ^ (k - 2)), h r * taoLiftMean3 hk f r := by
    intro h
    rw [← Equiv.sum_comp (liftEquiv hk), Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [Fin.sum_univ_three]
    have hmod : ∀ s : Fin 3,
        (⟨((liftEquiv hk (r, s)).val) % 3 ^ (k - 2), Nat.mod_lt _ (three_pow_pos_kt _)⟩ :
          Fin (3 ^ (k - 2))) = r := by
      intro s
      ext; dsimp only [liftEquiv, Equiv.coe_fn_mk]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
    simp only [hmod]
    unfold taoLiftMean3 liftEquiv
    dsimp only [Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, Fin.val_two]
    simp only [zero_mul, add_zero, one_mul]
    ring
  -- Term 2: `D1` (`i % 3 = 0`)
  have hT2 :
      (1 / 4 : ℝ) * (∑ j : Fin (3 ^ (k - 1)),
          g ⟨3 * ((taoR1Equiv k).symm ⟨j.val % 3 ^ (k - 2), Nat.mod_lt _ (three_pow_pos_kt _)⟩).val,
            by have := ((taoR1Equiv k).symm ⟨j.val % 3 ^ (k - 2), Nat.mod_lt _ (three_pow_pos_kt _)⟩).isLt; omega⟩ * f j) =
      (3 / 4 : ℝ) * (∑ i : Fin (3 ^ (k - 1)),
          if i.val % 3 = 0 then g i * taoLiftMean3 hk f ⟨r1 k i.val, r1_lt k i.val⟩ else 0) := by
    rw [hfib_sum (fun r => g ⟨3 * ((taoR1Equiv k).symm r).val,
      by have := ((taoR1Equiv k).symm r).isLt; omega⟩)]
    have hsum_r1 :
        ∑ i : Fin (3 ^ (k - 1)),
            (if i.val % 3 = 0 then g i * taoLiftMean3 hk f ⟨r1 k i.val, r1_lt k i.val⟩ else 0) =
          ∑ r : Fin (3 ^ (k - 2)),
            g ⟨3 * ((taoR1Equiv k).symm r).val, by have := ((taoR1Equiv k).symm r).isLt; omega⟩ *
              taoLiftMean3 hk f r := by
      rw [← Equiv.sum_comp (mod3Equiv hk), Fintype.sum_prod_type]
      have hstrip :
          ∑ q : Fin (3 ^ (k - 2)), ∑ s : Fin 3,
              (if (mod3Equiv hk (q, s)).val % 3 = 0 then
                g (mod3Equiv hk (q, s)) * taoLiftMean3 hk f ⟨r1 k (mod3Equiv hk (q, s)).val, r1_lt k _⟩
              else 0) =
            ∑ q : Fin (3 ^ (k - 2)),
              g ⟨3 * q.val, by have := q.isLt; omega⟩ *
                taoLiftMean3 hk f (taoR1Equiv k q) := by
        apply Finset.sum_congr rfl
        intro q _
        rw [Fin.sum_univ_three]
        dsimp only [mod3Equiv, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, Fin.val_two]
        have h0 : (3 * q.val) % 3 = 0 := by omega
        have h1 : ¬ ((3 * q.val + 1) % 3 = 0) := by omega
        have h2 : ¬ ((3 * q.val + 2) % 3 = 0) := by omega
        simp only [add_zero, h0, h1, h2, ↓reduceIte]
        rfl
      rw [hstrip]
      symm
      rw [← Equiv.sum_comp (taoR1Equiv k)]
      apply Finset.sum_congr rfl
      intro q _
      congr 1; congr 1
      exact Fin.ext (by dsimp only; rw [(taoR1Equiv k).symm_apply_apply q])
    rw [hsum_r1]; ring
  -- Term 3: `D3` (`i % 3 = 2`)
  have hT3 :
      (1 / 2 : ℝ) * (∑ j : Fin (3 ^ (k - 1)),
          g ⟨3 * ((taoR3Equiv k).symm ⟨j.val % 3 ^ (k - 2), Nat.mod_lt _ (three_pow_pos_kt _)⟩).val + 2,
            by have := ((taoR3Equiv k).symm ⟨j.val % 3 ^ (k - 2), Nat.mod_lt _ (three_pow_pos_kt _)⟩).isLt; omega⟩ * f j) =
      (3 / 2 : ℝ) * (∑ i : Fin (3 ^ (k - 1)),
          if i.val % 3 = 2 then g i * taoLiftMean3 hk f ⟨r3 k i.val, r3_lt k i.val⟩ else 0) := by
    rw [hfib_sum (fun r => g ⟨3 * ((taoR3Equiv k).symm r).val + 2,
      by have := ((taoR3Equiv k).symm r).isLt; omega⟩)]
    have hsum_r3 :
        ∑ i : Fin (3 ^ (k - 1)),
            (if i.val % 3 = 2 then g i * taoLiftMean3 hk f ⟨r3 k i.val, r3_lt k i.val⟩ else 0) =
          ∑ r : Fin (3 ^ (k - 2)),
            g ⟨3 * ((taoR3Equiv k).symm r).val + 2, by have := ((taoR3Equiv k).symm r).isLt; omega⟩ *
              taoLiftMean3 hk f r := by
      rw [← Equiv.sum_comp (mod3Equiv hk), Fintype.sum_prod_type]
      have hstrip :
          ∑ q : Fin (3 ^ (k - 2)), ∑ s : Fin 3,
              (if (mod3Equiv hk (q, s)).val % 3 = 2 then
                g (mod3Equiv hk (q, s)) * taoLiftMean3 hk f ⟨r3 k (mod3Equiv hk (q, s)).val, r3_lt k _⟩
              else 0) =
            ∑ q : Fin (3 ^ (k - 2)),
              g ⟨3 * q.val + 2, by have := q.isLt; omega⟩ *
                taoLiftMean3 hk f (taoR3Equiv k q) := by
        apply Finset.sum_congr rfl
        intro q _
        rw [Fin.sum_univ_three]
        dsimp only [mod3Equiv, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, Fin.val_two]
        have h0 : ¬ ((3 * q.val) % 3 = 2) := by omega
        have h1 : ¬ ((3 * q.val + 1) % 3 = 2) := by omega
        have h2 : (3 * q.val + 2) % 3 = 2 := by omega
        simp only [add_zero, h0, h1, h2, ↓reduceIte, zero_add]
        rfl
      rw [hstrip]
      symm
      rw [← Equiv.sum_comp (taoR3Equiv k)]
      apply Finset.sum_congr rfl
      intro q _
      congr 1; congr 1
      exact Fin.ext (by dsimp only; rw [(taoR3Equiv k).symm_apply_apply q])
    rw [hsum_r3]; ring
  rw [hlhs, hrhs, hT1, hT2, hT3]

theorem taoHaarAvg_taoLinearOp {k : ℕ} (hk : 2 ≤ k) (f : Fin (3 ^ (k - 1)) → ℝ) :
    taoHaarAvg (taoLinearOp hk f) = taoHaarAvg f := by
  unfold taoHaarAvg
  congr 1
  have hadj := taoP_adjoint hk (fun _ => (1 : ℝ)) f
  simp only [taoP_const_one hk, one_mul] at hadj
  exact hadj.symm

/-!
### Real-Space Two-Term Recurrence for `syrMeasure` and Exact `taoDensity` Identities
-/

/-- Exact real-space two-term recurrence for Tao's Syracuse measure `syrMeasure m` on `ZMod (3^m)`:
`μ_m(y) - (1/2) μ_m(2y) = (1/2) ∑_{x : ZMod (3^m)} [3x + 1 = 2y] μ_m(x)`. -/
theorem syrMeasure_two_term_recurrence {m : ℕ} (hm : 1 ≤ m) (y : ZMod (3 ^ m)) :
    syrMeasure m y - (1 / 2 : ℝ) * syrMeasure m (2 * y) =
      (1 / 2 : ℝ) * ∑ x : ZMod (3 ^ m), if 3 * x + 1 = 2 * y then syrMeasure m x else 0 := by
  let P := syrPeriod m
  have hP_pos : 0 < P := by unfold P syrPeriod; positivity
  have hP_ge2 : 2 ≤ P := by
    unfold P syrPeriod
    have : 1 ≤ 3 ^ (m - 1) := Nat.one_le_pow _ _ (by decide)
    omega
  let T : ℕ → ZMod (3 ^ m) → ℝ := fun r z =>
    ∑ x : ZMod (3 ^ m), if inv2ModThreePow m ^ r * (3 * x + 1) = z then syrMeasure m x else 0
  have hT_per : ∀ r z, T (r + P) z = T r z := by
    intro r z
    dsimp only [T]
    apply Finset.sum_congr rfl; intro x _
    rw [pow_add, inv2ModThreePow_pow_syrPeriod hm, mul_one]
  have hT_two : ∀ r z, T r (2 * z) = T (r + 1) z := by
    intro r z
    dsimp only [T]
    apply Finset.sum_congr rfl; intro x _
    have hiff : inv2ModThreePow m ^ r * (3 * x + 1) = 2 * z ↔
        inv2ModThreePow m ^ (r + 1) * (3 * x + 1) = z := by
      constructor
      · intro h
        calc
          inv2ModThreePow m ^ (r + 1) * (3 * x + 1)
              = inv2ModThreePow m * (inv2ModThreePow m ^ r * (3 * x + 1)) := by rw [pow_succ']; ring
          _ = inv2ModThreePow m * (2 * z) := by rw [h]
          _ = (2 * inv2ModThreePow m) * z := by ring
          _ = z := by rw [two_mul_inv2ModThreePow, one_mul]
      · intro h
        calc
          inv2ModThreePow m ^ r * (3 * x + 1)
              = (2 * inv2ModThreePow m) * (inv2ModThreePow m ^ r * (3 * x + 1)) := by
                rw [two_mul_inv2ModThreePow, one_mul]
          _ = 2 * (inv2ModThreePow m ^ (r + 1) * (3 * x + 1)) := by rw [pow_succ']; ring
          _ = 2 * z := by rw [h]
    simp only [hiff]
  have hstat_sum : ∀ z : ZMod (3 ^ m),
      syrMeasure m z = ∑ r : Fin P, geomWeight P r * T (r.val + 1) z := by
    intro z
    have hstat := (congrFun (syrMeasure_stationary m) z).symm
    rw [hstat]
    unfold syrMarkov
    have hker : ∀ x : ZMod (3 ^ m),
        syrKernel m 1 x z = ∑ r : Fin P, geomWeight P r * (if syrMod m (r.val + 1) x = z then 1 else 0) := by
      intro x
      unfold syrKernel
      apply Finset.sum_congr rfl; intro r _
      unfold syrKernel
      split_ifs <;> ring
    simp_rw [hker, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    dsimp only [T]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    unfold syrMod
    split_ifs <;> ring
  have hgw_step : ∀ j : Fin (P - 1),
      geomWeight P ⟨j.val + 1, by omega⟩ = (1 / 2 : ℝ) * geomWeight P ⟨j.val, by omega⟩ := by
    intro j
    unfold geomWeight
    have hexp : P - 1 - j.val = (P - 1 - (j.val + 1)) + 1 := by omega
    rw [hexp, pow_succ]
    push_cast
    ring
  have hgw_wrap :
      geomWeight P ⟨0, hP_pos⟩ - (1 / 2 : ℝ) * geomWeight P ⟨P - 1, by omega⟩ = 1 / 2 := by
    unfold geomWeight
    have hne : ((2 ^ P - 1 : ℕ) : ℝ) ≠ 0 := by
      have h2 : 2 ≤ 2 ^ P := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ P := Nat.pow_le_pow_right (by decide) hP_pos
      exact Nat.cast_ne_zero.mpr (by omega)
    have hsub0 : P - 1 - 0 = P - 1 := by omega
    have hsub1 : P - 1 - (P - 1) = 0 := by omega
    rw [hsub0, hsub1, pow_zero]
    have h2P : ((2 ^ P - 1 : ℕ) : ℝ) = 2 * (2 : ℝ) ^ (P - 1) - 1 := by
      have h1 : 1 ≤ 2 ^ P := Nat.one_le_two_pow
      have h2 : 2 ^ P = 2 * 2 ^ (P - 1) := by
        conv_lhs => rw [show P = (P - 1) + 1 by omega]
        rw [pow_succ']
      rw [Nat.cast_sub h1, h2]
      push_cast; ring
    push_cast
    rw [h2P] at hne ⊢
    have hcalc :
        (2 : ℝ) ^ (P - 1) / (2 * 2 ^ (P - 1) - 1) - (1 / 2 : ℝ) * (1 / (2 * 2 ^ (P - 1) - 1)) =
          (1 / 2 : ℝ) * ((2 * 2 ^ (P - 1) - 1) / (2 * 2 ^ (P - 1) - 1)) := by ring
    rw [hcalc, div_self hne, mul_one]
  have hsplit_lhs :
      syrMeasure m y =
        geomWeight P ⟨0, hP_pos⟩ * T 1 y +
          ∑ j : Fin (P - 1), geomWeight P ⟨j.val + 1, by omega⟩ * T (j.val + 2) y := by
    rw [hstat_sum y]
    have hrew_l : ∑ r : Fin P, geomWeight P r * T (r.val + 1) y =
        ∑ r : Fin P, if h : r.val < P then geomWeight P ⟨r.val, h⟩ * T (r.val + 1) y else 0 :=
      Finset.sum_congr rfl (fun r _ => by simp only [r.isLt, ↓reduceDIte])
    rw [hrew_l, Fin.sum_univ_eq_sum_range (fun r =>
      if h : r < P then geomWeight P ⟨r, h⟩ * T (r + 1) y else 0)]
    have hP_eq : P = (P - 1) + 1 := by omega
    conv_lhs => arg 1; rw [hP_eq]
    rw [Finset.sum_range_succ']
    simp only [hP_pos, ↓reduceDIte, zero_add]
    rw [add_comm]
    congr 1
    have hrew_r : ∑ j : Fin (P - 1), geomWeight P ⟨j.val + 1, by omega⟩ * T (j.val + 2) y =
        ∑ j : Fin (P - 1),
          if h : j.val < P - 1 then geomWeight P ⟨j.val + 1, by omega⟩ * T (j.val + 2) y else 0 :=
      Finset.sum_congr rfl (fun j _ => by simp only [j.isLt, ↓reduceDIte])
    rw [hrew_r, Fin.sum_univ_eq_sum_range (fun j =>
      if h : j < P - 1 then geomWeight P ⟨j + 1, by omega⟩ * T (j + 2) y else 0)]
    apply Finset.sum_congr rfl
    intro j hj
    have hj_lt : j < P - 1 := Finset.mem_range.mp hj
    have hj1_lt : j + 1 < P := by omega
    simp only [hj_lt, hj1_lt, ↓reduceDIte]
  have hsplit_rhs :
      syrMeasure m (2 * y) =
        (∑ j : Fin (P - 1), geomWeight P ⟨j.val, by omega⟩ * T (j.val + 2) y) +
          geomWeight P ⟨P - 1, by omega⟩ * T 1 y := by
    rw [hstat_sum (2 * y)]
    have hrew_l : ∑ r : Fin P, geomWeight P r * T (r.val + 1) (2 * y) =
        ∑ r : Fin P, if h : r.val < P then geomWeight P ⟨r.val, h⟩ * T (r.val + 1) (2 * y) else 0 :=
      Finset.sum_congr rfl (fun r _ => by simp only [r.isLt, ↓reduceDIte])
    rw [hrew_l, Fin.sum_univ_eq_sum_range (fun r =>
      if h : r < P then geomWeight P ⟨r, h⟩ * T (r + 1) (2 * y) else 0)]
    have hP_eq : P = (P - 1) + 1 := by omega
    conv_lhs => arg 1; rw [hP_eq]
    rw [Finset.sum_range_succ]
    have hlast_lt : P - 1 < P := by omega
    simp only [hlast_lt, ↓reduceDIte]
    congr 1
    · have hrew_r : ∑ j : Fin (P - 1), geomWeight P ⟨j.val, by omega⟩ * T (j.val + 2) y =
          ∑ j : Fin (P - 1),
            if h : j.val < P - 1 then geomWeight P ⟨j.val, by omega⟩ * T (j.val + 2) y else 0 :=
        Finset.sum_congr rfl (fun j _ => by simp only [j.isLt, ↓reduceDIte])
      rw [hrew_r, Fin.sum_univ_eq_sum_range (fun j =>
        if h : j < P - 1 then geomWeight P ⟨j, by omega⟩ * T (j + 2) y else 0)]
      apply Finset.sum_congr rfl
      intro j hj
      have hj_lt : j < P - 1 := Finset.mem_range.mp hj
      have hjP : j < P := by omega
      simp only [hj_lt, hjP, ↓reduceDIte, hT_two]
    · rw [hT_two, show P - 1 + 1 + 1 = 1 + P by omega, hT_per 1 y]
  have hmid_eq :
      ∑ j : Fin (P - 1), geomWeight P ⟨j.val + 1, by omega⟩ * T (j.val + 2) y =
        (1 / 2 : ℝ) * ∑ j : Fin (P - 1), geomWeight P ⟨j.val, by omega⟩ * T (j.val + 2) y := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hgw_step j]; ring
  have hT1_eq : T 1 y = ∑ x : ZMod (3 ^ m), if 3 * x + 1 = 2 * y then syrMeasure m x else 0 := by
    dsimp only [T]
    apply Finset.sum_congr rfl; intro x _
    have hiff : inv2ModThreePow m ^ 1 * (3 * x + 1) = y ↔ 3 * x + 1 = 2 * y := by
      rw [pow_one]
      constructor
      · intro h
        calc
          3 * x + 1 = (2 * inv2ModThreePow m) * (3 * x + 1) := by
            rw [two_mul_inv2ModThreePow, one_mul]
          _ = 2 * (inv2ModThreePow m * (3 * x + 1)) := by ring
          _ = 2 * y := by rw [h]
      · intro h
        calc
          inv2ModThreePow m * (3 * x + 1) = inv2ModThreePow m * (2 * y) := by rw [h]
          _ = (2 * inv2ModThreePow m) * y := by ring
          _ = y := by rw [two_mul_inv2ModThreePow, one_mul]
    simp only [hiff]
  rw [hsplit_lhs, hsplit_rhs, hmid_eq, ← hT1_eq]
  have hcomb :
      geomWeight P ⟨0, hP_pos⟩ * T 1 y +
          (1 / 2 : ℝ) * ∑ j : Fin (P - 1), geomWeight P ⟨j.val, by omega⟩ * T (j.val + 2) y -
        (1 / 2 : ℝ) *
          ((∑ j : Fin (P - 1), geomWeight P ⟨j.val, by omega⟩ * T (j.val + 2) y) +
            geomWeight P ⟨P - 1, by omega⟩ * T 1 y) =
      (geomWeight P ⟨0, hP_pos⟩ - (1 / 2 : ℝ) * geomWeight P ⟨P - 1, by omega⟩) * T 1 y := by
    ring
  rw [hcomb, hgw_wrap]

/-- For `m ≥ 1` and `z : ZMod (3^m)` with `z.val % 3 = 1`, `μ_m(z) = (1/2) * μ_m(2 * z)`. -/
theorem syrMeasure_of_mod_three_eq_one {m : ℕ} (hm : 1 ≤ m) {z : ZMod (3 ^ m)}
    (hz : z.val % 3 = 1) :
    syrMeasure m z = (1 / 2 : ℝ) * syrMeasure m (2 * z) := by
  have hrec := syrMeasure_two_term_recurrence hm z
  have hzero : (∑ x : ZMod (3 ^ m), if 3 * x + 1 = 2 * z then syrMeasure m x else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    have hne : 3 * x + 1 ≠ 2 * z := by
      intro heq
      have h3dvd : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
      have hv := congrArg (fun u : ZMod (3 ^ m) => u.val % 3) heq
      have hlhs : (3 * x + 1 : ZMod (3 ^ m)).val % 3 = 1 := by
        have hcast : (3 * x + 1 : ZMod (3 ^ m)) = ((3 * x.val + 1 : ℕ) : ZMod (3 ^ m)) := by
          push_cast; rw [ZMod.natCast_zmod_val]
        rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
        omega
      have hrhs : (2 * z : ZMod (3 ^ m)).val % 3 = 2 := by
        have hcast : (2 * z : ZMod (3 ^ m)) = ((2 * z.val : ℕ) : ZMod (3 ^ m)) := by
          push_cast; rw [ZMod.natCast_zmod_val]
        rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
        omega
      omega
    simp [hne]
  rw [hzero, mul_zero] at hrec
  linarith

theorem taoDensity_one (i : Fin (3 ^ (1 - 1))) : taoDensity 1 i = 1 := by
  have hi0 : i.val = 0 := by have := i.isLt; simp at this; omega
  unfold taoDensity
  rw [hi0]
  have h2 : ((3 * 0 + 2 : ℕ) : ZMod (3 ^ 1)) = (2 : ZMod 3) := by decide
  change (3 / 2 : ℝ) * ((3 ^ 0 : ℕ) : ℝ) * syrMeasure 1 ((3 * 0 + 2 : ℕ) : ZMod (3 ^ 1)) = 1
  rw [h2, syrMeasure_one_eval.2.2]
  norm_num

/-- Exact fiber-averaging consistency of `taoDensity`: `taoLiftMean3 hk (taoDensity k) = taoDensity (k - 1)`. -/
theorem taoLiftMean3_taoDensity {k : ℕ} (hk : 2 ≤ k) (r : Fin (3 ^ (k - 2))) :
    taoLiftMean3 hk (taoDensity k) r = taoDensity (k - 1) r := by
  have hpow2 : 3 * 3 ^ (k - 2) = 3 ^ (k - 1) := three_mul_pow_sub_two hk
  have hpow1 : 3 * 3 ^ (k - 1) = 3 ^ k := three_mul_pow_sub_one (by omega)
  have hsub : k - 1 + 1 = k := by omega
  have hproj := syrMeasure_proj_eq (k - 1) ((3 * r.val + 2 : ℕ) : ZMod (3 ^ (k - 1)))
  have hfib_eq :
      ∑ z ∈ Finset.univ.filter (fun z : ZMod (3 ^ (k - 1 + 1)) =>
          projThree (k - 1) z = ((3 * r.val + 2 : ℕ) : ZMod (3 ^ (k - 1)))),
        syrMeasure (k - 1 + 1) z =
      syrMeasure (k - 1 + 1) ((3 * r.val + 2 : ℕ) : ZMod (3 ^ (k - 1 + 1))) +
      syrMeasure (k - 1 + 1) ((3 * (r.val + 3 ^ (k - 2)) + 2 : ℕ) : ZMod (3 ^ (k - 1 + 1))) +
      syrMeasure (k - 1 + 1) ((3 * (r.val + 2 * 3 ^ (k - 2)) + 2 : ℕ) : ZMod (3 ^ (k - 1 + 1))) := by
    have hZ_lt : 3 * r.val + 2 < 3 ^ (k - 1) := by have := r.isLt; omega
    have hZ_val : (((3 * r.val + 2 : ℕ) : ZMod (3 ^ (k - 1)))).val = 3 * r.val + 2 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hZ_lt]
    have hsum_f := sum_projThreePow_fiber (Nat.le_succ (k - 1))
      ((3 * r.val + 2 : ℕ) : ZMod (3 ^ (k - 1))) (syrMeasure (k - 1 + 1))
    simp only [projThreePow_succ] at hsum_f
    rw [hZ_val] at hsum_f
    have hsum_f' :
        ∑ z ∈ Finset.univ.filter (fun z : ZMod (3 ^ (k - 1 + 1)) =>
            projThree (k - 1) z = ((3 * r.val + 2 : ℕ) : ZMod (3 ^ (k - 1)))),
          syrMeasure (k - 1 + 1) z =
        ∑ u : ZMod (3 ^ (k - 1 + 1 - (k - 1))),
          syrMeasure (k - 1 + 1) (((3 * r.val + 2 + 3 ^ (k - 1) * u.val : ℕ) : ZMod (3 ^ (k - 1 + 1)))) := by
      have hfilt :
          Finset.univ.filter (fun z : ZMod (3 ^ (k - 1 + 1)) =>
            projThree (k - 1) z = ((3 * r.val + 2 : ℕ) : ZMod (3 ^ (k - 1)))) =
          Finset.univ.filter (fun Y : ZMod (3 ^ (k - 1 + 1)) =>
            projThree (k - 1) Y = ((3 * r.val + 2 : ℕ) : ZMod (3 ^ (k - 1)))) :=
        Finset.filter_congr (fun _ _ => Iff.rfl)
      rw [hfilt]; exact hsum_f
    rw [hsum_f']
    have hcard : k - 1 + 1 - (k - 1) = 1 := by omega
    have h3card : 3 ^ (k - 1 + 1 - (k - 1)) = 3 := by rw [hcard]; decide
    let e : Fin 3 ≃ ZMod (3 ^ (k - 1 + 1 - (k - 1))) :=
      { toFun := fun u => (u.val : ZMod (3 ^ (k - 1 + 1 - (k - 1))))
        invFun := fun z => ⟨z.val, by have := z.val_lt; omega⟩
        left_inv := fun u => by
          ext; dsimp only
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by rw [h3card]; exact u.isLt)]
        right_inv := fun z => by dsimp only; exact ZMod.natCast_zmod_val z }
    have hsum_e :
        ∑ u : ZMod (3 ^ (k - 1 + 1 - (k - 1))),
          syrMeasure (k - 1 + 1) (((3 * r.val + 2 + 3 ^ (k - 1) * u.val : ℕ) : ZMod (3 ^ (k - 1 + 1)))) =
        ∑ u : Fin 3,
          syrMeasure (k - 1 + 1) (((3 * r.val + 2 + 3 ^ (k - 1) * u.val : ℕ) : ZMod (3 ^ (k - 1 + 1)))) := by
      symm
      refine Fintype.sum_equiv e _ _ (fun u => ?_)
      congr 2
      have hv : (e u).val = u.val := by
        dsimp only [e, Equiv.coe_fn_mk]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by rw [h3card]; exact u.isLt)]
      rw [hv]
    rw [hsum_e]
    rw [Fin.sum_univ_three]
    dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    have ha0 : 3 * r.val + 2 + 3 ^ (k - 1) * 0 = 3 * r.val + 2 := by ring
    have ha1 : 3 * r.val + 2 + 3 ^ (k - 1) * 1 = 3 * (r.val + 3 ^ (k - 2)) + 2 := by
      rw [← hpow2]; ring
    have ha2 : 3 * r.val + 2 + 3 ^ (k - 1) * 2 = 3 * (r.val + 2 * 3 ^ (k - 2)) + 2 := by
      rw [← hpow2]; ring
    rw [ha0, ha1, ha2]
  rw [hfib_eq] at hproj
  have hcast_proj : ∀ m : ℕ, (hm : m = k) →
      syrMeasure m ((3 * r.val + 2 : ℕ) : ZMod (3 ^ m)) +
      syrMeasure m ((3 * (r.val + 3 ^ (k - 2)) + 2 : ℕ) : ZMod (3 ^ m)) +
      syrMeasure m ((3 * (r.val + 2 * 3 ^ (k - 2)) + 2 : ℕ) : ZMod (3 ^ m)) =
        syrMeasure (k - 1) ((3 * r.val + 2 : ℕ) : ZMod (3 ^ (k - 1))) →
      syrMeasure k ((3 * r.val + 2 : ℕ) : ZMod (3 ^ k)) +
      syrMeasure k ((3 * (r.val + 3 ^ (k - 2)) + 2 : ℕ) : ZMod (3 ^ k)) +
      syrMeasure k ((3 * (r.val + 2 * 3 ^ (k - 2)) + 2 : ℕ) : ZMod (3 ^ k)) =
        syrMeasure (k - 1) ((3 * r.val + 2 : ℕ) : ZMod (3 ^ (k - 1))) := by
    rintro _ rfl h; exact h
  have hsum3 := hcast_proj (k - 1 + 1) hsub hproj
  unfold taoLiftMean3 taoDensity
  have hpowR : ((3 ^ (k - 1) : ℕ) : ℝ) = 3 * ((3 ^ (k - 2) : ℕ) : ℝ) := by
    have : 3 ^ (k - 1) = 3 * 3 ^ (k - 2) := hpow2.symm
    exact_mod_cast this
  have hsub2 : k - 1 - 1 = k - 2 := by omega
  have hr_eq : ((3 ^ (k - 1 - 1) : ℕ) : ℝ) = ((3 ^ (k - 2) : ℕ) : ℝ) := by rw [hsub2]
  have hr_val : (⟨r.val, by have := r.isLt; omega⟩ : Fin (3 ^ (k - 1 - 1))).val = r.val := rfl
  have hcast_dens :
      syrMeasure (k - 1) ((3 * (⟨r.val, by have := r.isLt; omega⟩ : Fin (3 ^ (k - 1 - 1))).val + 2 : ℕ) :
        ZMod (3 ^ (k - 1))) =
      syrMeasure (k - 1) ((3 * r.val + 2 : ℕ) : ZMod (3 ^ (k - 1))) := rfl
  change (1 / 3 : ℝ) *
      ((3 / 2 : ℝ) * ((3 ^ (k - 1) : ℕ) : ℝ) * syrMeasure k ((3 * r.val + 2 : ℕ) : ZMod (3 ^ k)) +
       (3 / 2 : ℝ) * ((3 ^ (k - 1) : ℕ) : ℝ) * syrMeasure k ((3 * (r.val + 3 ^ (k - 2)) + 2 : ℕ) : ZMod (3 ^ k)) +
       (3 / 2 : ℝ) * ((3 ^ (k - 1) : ℕ) : ℝ) * syrMeasure k ((3 * (r.val + 2 * 3 ^ (k - 2)) + 2 : ℕ) : ZMod (3 ^ k))) =
    (3 / 2 : ℝ) * ((3 ^ (k - 1 - 1) : ℕ) : ℝ) * syrMeasure (k - 1) ((3 * r.val + 2 : ℕ) : ZMod (3 ^ (k - 1)))
  rw [hpowR, hr_eq]
  have hfact :
      (1 / 3 : ℝ) *
        ((3 / 2 : ℝ) * (3 * ((3 ^ (k - 2) : ℕ) : ℝ)) * syrMeasure k ((3 * r.val + 2 : ℕ) : ZMod (3 ^ k)) +
         (3 / 2 : ℝ) * (3 * ((3 ^ (k - 2) : ℕ) : ℝ)) * syrMeasure k ((3 * (r.val + 3 ^ (k - 2)) + 2 : ℕ) : ZMod (3 ^ k)) +
         (3 / 2 : ℝ) * (3 * ((3 ^ (k - 2) : ℕ) : ℝ)) * syrMeasure k ((3 * (r.val + 2 * 3 ^ (k - 2)) + 2 : ℕ) : ZMod (3 ^ k))) =
      (3 / 2 : ℝ) * ((3 ^ (k - 2) : ℕ) : ℝ) *
        (syrMeasure k ((3 * r.val + 2 : ℕ) : ZMod (3 ^ k)) +
         syrMeasure k ((3 * (r.val + 3 ^ (k - 2)) + 2 : ℕ) : ZMod (3 ^ k)) +
         syrMeasure k ((3 * (r.val + 2 * 3 ^ (k - 2)) + 2 : ℕ) : ZMod (3 ^ k))) := by
    ring
  rw [hfact, hsum3]

/-- **Theorem 1.1(2a) — Exact Resolvent Recurrence for `taoDensity`**:
for every `k ≥ 2` and `i : Fin (3 ^ (k - 1))`,
`taoDensity k i = (1 / 4) * taoDensity k (taoNext4 k i) + taoBranchOp hk (taoDensity (k - 1)) i`. -/
theorem taoDensity_recurrence {k : ℕ} (hk : 2 ≤ k) (i : Fin (3 ^ (k - 1))) :
    taoDensity k i =
      (1 / 4 : ℝ) * taoDensity k (taoNext4 k i) +
        taoBranchOp hk (fun r => taoDensity (k - 1) ⟨r.val, by
          have := r.isLt; rw [show k - 1 - 1 = k - 2 by omega]; exact this⟩) i := by
  have hk1 : 1 ≤ k := by omega
  have hpow1 : 3 * 3 ^ (k - 1) = 3 ^ k := three_mul_pow_sub_one hk1
  have hpow2 : 3 * 3 ^ (k - 2) = 3 ^ (k - 1) := three_mul_pow_sub_two hk
  set y : ZMod (3 ^ k) := ((3 * i.val + 2 : ℕ) : ZMod (3 ^ k))
  have hy_lt : 3 * i.val + 2 < 3 ^ k := by have := i.isLt; omega
  have hrec1 := syrMeasure_two_term_recurrence hk1 y
  -- Step 1: `2 * y` has residue `1 mod 3`, so `syrMeasure k (2 * y) = (1/2) * syrMeasure k (4 * y)`.
  have h2y_mod3 : (2 * y).val % 3 = 1 := by
    have hcast : (2 * y : ZMod (3 ^ k)) = ((2 * (3 * i.val + 2) : ℕ) : ZMod (3 ^ k)) := by
      dsimp only [y]; push_cast; ring
    have h3dvd : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
    rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
    omega
  have hrec2 := syrMeasure_of_mod_three_eq_one hk1 h2y_mod3
  have h4y_eq : 2 * (2 * y) = ((3 * next4 k i.val + 2 : ℕ) : ZMod (3 ^ k)) := by
    have hcast : 2 * (2 * y) = ((4 * (3 * i.val + 2) : ℕ) : ZMod (3 ^ k)) := by
      dsimp only [y]; push_cast; ring
    rw [hcast]
    have hmod : 3 * next4 k i.val + 2 = (4 * (3 * i.val + 2)) % 3 ^ k :=
      three_mul_next4_add_two hk1
    apply ZMod.val_injective
    rw [ZMod.val_natCast, ZMod.val_natCast, hmod, Nat.mod_mod]
  rw [h4y_eq] at hrec2
  -- Step 2: Identify `∑ x, [3x + 1 = 2y] μ_k(x) = μ_{k-1}(2*i + 1)`.
  have hsum_pre :
      (∑ x : ZMod (3 ^ k), if 3 * x + 1 = 2 * y then syrMeasure k x else 0) =
        syrMeasure (k - 1) ((2 * i.val + 1 : ℕ) : ZMod (3 ^ (k - 1))) := by
    have hiff : ∀ x : ZMod (3 ^ k),
        (3 * x + 1 = 2 * y) ↔
          projThreePow (k - 1) k (by omega) x = ((2 * i.val + 1 : ℕ) : ZMod (3 ^ (k - 1))) := by
      intro x
      have h2y_eq : 2 * y = 3 * ((2 * i.val + 1 : ℕ) : ZMod (3 ^ k)) + 1 := by
        dsimp only [y]; push_cast; ring
      rw [h2y_eq]
      constructor
      · intro h
        have h3eq : (3 : ZMod (3 ^ k)) * x = 3 * ((2 * i.val + 1 : ℕ) : ZMod (3 ^ k)) := by
          linear_combination h
        have hv : (3 * x.val) % 3 ^ k = (3 * (2 * i.val + 1)) % 3 ^ k := by
          have h1 : (3 * x : ZMod (3 ^ k)) = ((3 * x.val : ℕ) : ZMod (3 ^ k)) := by
            push_cast; rw [ZMod.natCast_zmod_val]
          have h2 : (3 * ((2 * i.val + 1 : ℕ) : ZMod (3 ^ k))) =
              ((3 * (2 * i.val + 1) : ℕ) : ZMod (3 ^ k)) := by push_cast; rfl
          rw [h1, h2] at h3eq
          have := congrArg ZMod.val h3eq
          simpa only [ZMod.val_natCast] using this
        have hdvd : 3 ^ (k - 1) ∣ (if x.val ≤ 2 * i.val + 1 then (2 * i.val + 1) - x.val else x.val - (2 * i.val + 1)) := by
          split_ifs with hle
          · have hd3 : 3 ^ k ∣ 3 * ((2 * i.val + 1) - x.val) := by
              rw [Nat.mul_sub_left_distrib]
              exact (Nat.modEq_iff_dvd' (by omega)).mp hv
            have hd3' : 3 * 3 ^ (k - 1) ∣ 3 * ((2 * i.val + 1) - x.val) := hpow1.symm ▸ hd3
            exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp hd3'
          · have hd3 : 3 ^ k ∣ 3 * (x.val - (2 * i.val + 1)) := by
              rw [Nat.mul_sub_left_distrib]
              exact (Nat.modEq_iff_dvd' (by omega)).mp hv.symm
            have hd3' : 3 * 3 ^ (k - 1) ∣ 3 * (x.val - (2 * i.val + 1)) := hpow1.symm ▸ hd3
            exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp hd3'
        apply ZMod.val_injective
        rw [projThreePow_val, ZMod.val_natCast]
        split_ifs at hdvd with hle
        · exact (Nat.modEq_iff_dvd' hle).mpr hdvd
        · exact ((Nat.modEq_iff_dvd' (by omega)).mpr hdvd).symm
      · intro hp
        have hv : x.val % 3 ^ (k - 1) = (2 * i.val + 1) % 3 ^ (k - 1) := by
          have := congrArg ZMod.val hp
          rwa [projThreePow_val, ZMod.val_natCast] at this
        have h3mod : (3 * x.val) % 3 ^ k = (3 * (2 * i.val + 1)) % 3 ^ k := by
          calc (3 * x.val) % 3 ^ k = (3 * x.val) % (3 * 3 ^ (k - 1)) := congrArg ((3 * x.val) % ·) hpow1.symm
            _ = 3 * (x.val % 3 ^ (k - 1)) := Nat.mul_mod_mul_left 3 x.val (3 ^ (k - 1))
            _ = 3 * ((2 * i.val + 1) % 3 ^ (k - 1)) := congrArg (3 * ·) hv
            _ = (3 * (2 * i.val + 1)) % (3 * 3 ^ (k - 1)) := (Nat.mul_mod_mul_left 3 (2 * i.val + 1) (3 ^ (k - 1))).symm
            _ = (3 * (2 * i.val + 1)) % 3 ^ k := congrArg ((3 * (2 * i.val + 1)) % ·) hpow1
        have h3eq : (3 : ZMod (3 ^ k)) * x = 3 * ((2 * i.val + 1 : ℕ) : ZMod (3 ^ k)) := by
          apply ZMod.val_injective
          have h1 : (3 * x : ZMod (3 ^ k)) = ((3 * x.val : ℕ) : ZMod (3 ^ k)) := by
            push_cast; rw [ZMod.natCast_zmod_val]
          have h2 : (3 * ((2 * i.val + 1 : ℕ) : ZMod (3 ^ k))) =
              ((3 * (2 * i.val + 1) : ℕ) : ZMod (3 ^ k)) := by push_cast; rfl
          rw [h1, h2, ZMod.val_natCast, ZMod.val_natCast, h3mod]
        linear_combination h3eq
    simp_rw [hiff, ← Finset.sum_filter]
    exact syrMeasure_projThreePow_eq (by omega : k - 1 ≤ k) _
  -- Combine Steps 1 & 2 for `μ_k(y)`
  have hmu_eq :
      syrMeasure k y =
        (1 / 4 : ℝ) * syrMeasure k ((3 * next4 k i.val + 2 : ℕ) : ZMod (3 ^ k)) +
          (1 / 2 : ℝ) * syrMeasure (k - 1) ((2 * i.val + 1 : ℕ) : ZMod (3 ^ (k - 1))) := by
    rw [hrec2, hsum_pre] at hrec1
    linarith
  -- Step 3: Split `i.val % 3 ∈ {0, 1, 2}`
  have hpowR : ((3 ^ (k - 1) : ℕ) : ℝ) = 3 * ((3 ^ (k - 2) : ℕ) : ℝ) := by
    have : 3 ^ (k - 1) = 3 * 3 ^ (k - 2) := hpow2.symm
    exact_mod_cast this
  have hsub2 : k - 1 - 1 = k - 2 := by omega
  have hcases : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
  unfold taoDensity taoBranchOp taoNext4
  rcases hcases with h0 | h1 | h2
  · -- `D1`: `i % 3 = 0` → `2 * i + 1 ≡ 1 (mod 3)`, so `μ_{k-1}(2i+1) = (1/2) μ_{k-1}(4i+2) = (1/2) μ_{k-1}(3*r1 + 2)`.
    have h2i_mod3 : (((2 * i.val + 1 : ℕ) : ZMod (3 ^ (k - 1)))).val % 3 = 1 := by
      have h3dvd : 3 ∣ 3 ^ (k - 1) := dvd_pow_self 3 (by omega)
      rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
      omega
    have hstep := syrMeasure_of_mod_three_eq_one (by omega : 1 ≤ k - 1) h2i_mod3
    have h2mul : (2 : ZMod (3 ^ (k - 1))) * ((2 * i.val + 1 : ℕ) : ZMod (3 ^ (k - 1))) =
        ((3 * r1 k i.val + 2 : ℕ) : ZMod (3 ^ (k - 1))) := by
      have hcast : (2 : ZMod (3 ^ (k - 1))) * ((2 * i.val + 1 : ℕ) : ZMod (3 ^ (k - 1))) =
          ((3 * (4 * (i.val / 3)) + 2 : ℕ) : ZMod (3 ^ (k - 1))) := by
        have hnat : 2 * (2 * i.val + 1) = 3 * (4 * (i.val / 3)) + 2 := by omega
        have hc := congrArg (fun n : ℕ => (n : ZMod (3 ^ (k - 1)))) hnat
        simpa [Nat.cast_mul, Nat.cast_add] using hc
      rw [hcast]
      apply ZMod.val_injective
      rw [ZMod.val_natCast, ZMod.val_natCast]
      have hlt : 3 * r1 k i.val + 2 < 3 ^ (k - 1) := by have := r1_lt k i.val; omega
      rw [Nat.mod_eq_of_lt hlt]
      unfold r1
      have hdm := (Nat.div_add_mod (4 * (i.val / 3)) (3 ^ (k - 2))).symm
      have hrew : 3 * (4 * (i.val / 3)) + 2 =
          3 ^ (k - 1) * ((4 * (i.val / 3)) / 3 ^ (k - 2)) +
            (3 * ((4 * (i.val / 3)) % 3 ^ (k - 2)) + 2) := by
        calc 3 * (4 * (i.val / 3)) + 2
            = 3 * (3 ^ (k - 2) * ((4 * (i.val / 3)) / 3 ^ (k - 2)) +
                (4 * (i.val / 3)) % 3 ^ (k - 2)) + 2 := by rw [← hdm]
          _ = (3 * 3 ^ (k - 2)) * ((4 * (i.val / 3)) / 3 ^ (k - 2)) +
                (3 * ((4 * (i.val / 3)) % 3 ^ (k - 2)) + 2) := by ring
          _ = 3 ^ (k - 1) * ((4 * (i.val / 3)) / 3 ^ (k - 2)) +
                (3 * ((4 * (i.val / 3)) % 3 ^ (k - 2)) + 2) := by rw [hpow2]
      rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := r1_lt k i.val; unfold r1 at this; omega)]
    rw [h2mul] at hstep
    rw [hstep] at hmu_eq
    simp only [h0, ↓reduceIte, show ¬ ((0 : ℕ) = 2) by decide, add_zero]
    change (3 / 2 : ℝ) * ((3 ^ (k - 1) : ℕ) : ℝ) * syrMeasure k y =
      (1 / 4 : ℝ) * ((3 / 2 : ℝ) * ((3 ^ (k - 1) : ℕ) : ℝ) *
        syrMeasure k ((3 * next4 k i.val + 2 : ℕ) : ZMod (3 ^ k))) +
      (3 / 4 : ℝ) * ((3 / 2 : ℝ) * ((3 ^ (k - 1 - 1) : ℕ) : ℝ) *
        syrMeasure (k - 1) ((3 * r1 k i.val + 2 : ℕ) : ZMod (3 ^ (k - 1))))
    rw [hmu_eq, hsub2, hpowR]
    ring
  · -- `D2`: `i % 3 = 1` → `3 ∣ (2 * i + 1)`, so `μ_{k-1}(2i+1) = 0`.
    have h3dvd : (3 : ZMod (3 ^ (k - 1))) ∣ ((2 * i.val + 1 : ℕ) : ZMod (3 ^ (k - 1))) := by
      refine ⟨((2 * (i.val / 3) + 1 : ℕ) : ZMod (3 ^ (k - 1))), ?_⟩
      have hnat : 2 * i.val + 1 = 3 * (2 * (i.val / 3) + 1) := by omega
      have hc := congrArg (fun n : ℕ => (n : ZMod (3 ^ (k - 1)))) hnat
      simpa [Nat.cast_mul, Nat.cast_add] using hc
    have hzero := syrMeasure_zero_of_three_dvd (by omega : 1 ≤ k - 1) h3dvd
    rw [hzero] at hmu_eq
    simp only [h1, show ¬ ((1 : ℕ) = 0) by decide, show ¬ ((1 : ℕ) = 2) by decide, ↓reduceIte, add_zero]
    change (3 / 2 : ℝ) * ((3 ^ (k - 1) : ℕ) : ℝ) * syrMeasure k y =
      (1 / 4 : ℝ) * ((3 / 2 : ℝ) * ((3 ^ (k - 1) : ℕ) : ℝ) *
        syrMeasure k ((3 * next4 k i.val + 2 : ℕ) : ZMod (3 ^ k)))
    rw [hmu_eq]; ring
  · -- `D3`: `i % 3 = 2` → `2 * i + 1 = 3 * r3 + 2 (mod 3^(k-1))`.
    have h3eq : ((2 * i.val + 1 : ℕ) : ZMod (3 ^ (k - 1))) =
        ((3 * r3 k i.val + 2 : ℕ) : ZMod (3 ^ (k - 1))) := by
      have hcast : 2 * i.val + 1 = 3 * (2 * (i.val / 3) + 1) + 2 := by omega
      rw [hcast]
      apply ZMod.val_injective
      rw [ZMod.val_natCast, ZMod.val_natCast]
      have hlt : 3 * r3 k i.val + 2 < 3 ^ (k - 1) := by have := r3_lt k i.val; omega
      rw [Nat.mod_eq_of_lt hlt]
      unfold r3
      have hdm := (Nat.div_add_mod (2 * (i.val / 3) + 1) (3 ^ (k - 2))).symm
      have hrew : 3 * (2 * (i.val / 3) + 1) + 2 =
          3 ^ (k - 1) * ((2 * (i.val / 3) + 1) / 3 ^ (k - 2)) +
            (3 * ((2 * (i.val / 3) + 1) % 3 ^ (k - 2)) + 2) := by
        calc 3 * (2 * (i.val / 3) + 1) + 2
            = 3 * (3 ^ (k - 2) * ((2 * (i.val / 3) + 1) / 3 ^ (k - 2)) +
                (2 * (i.val / 3) + 1) % 3 ^ (k - 2)) + 2 := by rw [← hdm]
          _ = (3 * 3 ^ (k - 2)) * ((2 * (i.val / 3) + 1) / 3 ^ (k - 2)) +
                (3 * ((2 * (i.val / 3) + 1) % 3 ^ (k - 2)) + 2) := by ring
          _ = 3 ^ (k - 1) * ((2 * (i.val / 3) + 1) / 3 ^ (k - 2)) +
                (3 * ((2 * (i.val / 3) + 1) % 3 ^ (k - 2)) + 2) := by rw [hpow2]
      rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := r3_lt k i.val; unfold r3 at this; omega)]
    rw [h3eq] at hmu_eq
    simp only [h2, show ¬ ((2 : ℕ) = 0) by decide, ↓reduceIte, zero_add]
    change (3 / 2 : ℝ) * ((3 ^ (k - 1) : ℕ) : ℝ) * syrMeasure k y =
      (1 / 4 : ℝ) * ((3 / 2 : ℝ) * ((3 ^ (k - 1) : ℕ) : ℝ) *
        syrMeasure k ((3 * next4 k i.val + 2 : ℕ) : ZMod (3 ^ k))) +
      (3 / 2 : ℝ) * ((3 / 2 : ℝ) * ((3 ^ (k - 1 - 1) : ℕ) : ℝ) *
        syrMeasure (k - 1) ((3 * r3 k i.val + 2 : ℕ) : ZMod (3 ^ (k - 1))))
    rw [hmu_eq, hsub2, hpowR]
    ring

/-- **Theorem 1.1(2b) — Exact Mean-Operator Eigenfunction Identity**:
for every `k ≥ 2`, `taoDensity k` is an exact fixed point of `taoLinearOp hk`. -/
theorem taoDensity_eq_mean_op {k : ℕ} (hk : 2 ≤ k) (i : Fin (3 ^ (k - 1))) :
    taoLinearOp hk (taoDensity k) i = taoDensity k i := by
  rw [taoLinearOp_eq_next4_add_branch, taoDensity_recurrence hk i]
  congr 1
  unfold taoBranchOp
  congr 1
  · split_ifs
    · congr 1
      have h := taoLiftMean3_taoDensity hk ⟨r1 k i.val, r1_lt k i.val⟩
      simpa [show k - 1 - 1 = k - 2 by omega] using h
    · rfl
  · split_ifs
    · congr 1
      have h := taoLiftMean3_taoDensity hk ⟨r3 k i.val, r3_lt k i.val⟩
      simpa [show k - 1 - 1 = k - 2 by omega] using h
    · rfl

theorem taoDensity_nonneg (k : ℕ) (i : Fin (3 ^ (k - 1))) : 0 ≤ taoDensity k i := by
  unfold taoDensity
  exact mul_nonneg (by positivity) (syrMeasure_nonneg k _)

/-- **Strict Positivity of `taoDensity`**: for every `k ≥ 1` and every `i : Fin (3 ^ (k - 1))`,
`0 < taoDensity k i`. -/
theorem taoDensity_pos {k : ℕ} (hk : 1 ≤ k) (i : Fin (3 ^ (k - 1))) : 0 < taoDensity k i := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      rw [taoDensity_one]; norm_num
    · have hk2 : 2 ≤ m + 1 := by omega
      have hih : ∀ r : Fin (3 ^ (m - 1)), 0 < taoDensity m r := ih (by omega)
      have hbranch_pos : ∀ j : Fin (3 ^ (m + 1 - 1)),
          j.val % 3 = 0 ∨ j.val % 3 = 2 → 0 < taoDensity (m + 1) j := by
        intro j hj
        have hrec := taoDensity_recurrence hk2 j
        have hnn : 0 ≤ (1 / 4 : ℝ) * taoDensity (m + 1) (taoNext4 (m + 1) j) :=
          mul_nonneg (by norm_num) (taoDensity_nonneg _ _)
        unfold taoBranchOp at hrec
        rcases hj with h0 | h2
        · simp only [h0, ↓reduceIte, show ¬ ((0 : ℕ) = 2) by decide, add_zero] at hrec
          let r1' : Fin (3 ^ (m - 1)) := ⟨r1 (m + 1) j.val, by
            have := r1_lt (m + 1) j.val; rw [show m - 1 = m + 1 - 2 by omega]; exact this⟩
          have hp := hih r1'
          rw [taoDensity_congr (Nat.add_sub_cancel m 1) _ r1' rfl] at hrec
          linarith
        · simp only [h2, show ¬ ((2 : ℕ) = 0) by decide, ↓reduceIte, zero_add] at hrec
          let r3' : Fin (3 ^ (m - 1)) := ⟨r3 (m + 1) j.val, by
            have := r3_lt (m + 1) j.val; rw [show m - 1 = m + 1 - 2 by omega]; exact this⟩
          have hp := hih r3'
          rw [taoDensity_congr (Nat.add_sub_cancel m 1) _ r3' rfl] at hrec
          linarith
      have hcases : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · exact hbranch_pos i (Or.inl h0)
      · have hrec := taoDensity_recurrence hk2 i
        unfold taoBranchOp at hrec
        simp only [h1, show ¬ ((1 : ℕ) = 0) by decide, show ¬ ((1 : ℕ) = 2) by decide,
          ↓reduceIte, add_zero] at hrec
        have hnext0 : (taoNext4 (m + 1) i).val % 3 = 0 :=
          next4_mod_three_of_mod_three_eq_one hk2 h1
        have hp := hbranch_pos (taoNext4 (m + 1) i) (Or.inl hnext0)
        linarith
      · exact hbranch_pos i (Or.inr h2)

/-- **Exact Unit Haar Mean of `taoDensity`**: for every `k ≥ 1`, `taoHaarAvg (taoDensity k) = 1`. -/
theorem taoDensity_avg_eq_one {k : ℕ} (hk : 1 ≤ k) : taoHaarAvg (taoDensity k) = 1 := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      unfold taoHaarAvg
      simp [taoDensity_one]
    · have hk2 : 2 ≤ m + 1 := by omega
      have hpow2 : 3 * 3 ^ (m + 1 - 2) = 3 ^ (m + 1 - 1) := three_mul_pow_sub_two hk2
      have hsum : ∑ i : Fin (3 ^ (m + 1 - 1)), taoDensity (m + 1) i =
          3 * ∑ r : Fin (3 ^ (m + 1 - 2)), taoDensity m ⟨r.val, by
            have := r.isLt; rw [show m - 1 = m + 1 - 2 by omega]; exact this⟩ := by
        rw [← Equiv.sum_comp (liftEquiv hk2), Fintype.sum_prod_type, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        rw [Fin.sum_univ_three]
        have hlm := taoLiftMean3_taoDensity hk2 r
        unfold taoLiftMean3 at hlm
        rw [taoDensity_congr (Nat.add_sub_cancel m 1) r ⟨r.val, by
          have := r.isLt; rw [show m - 1 = m + 1 - 2 by omega]; exact this⟩ rfl] at hlm
        dsimp only [liftEquiv, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, Fin.val_two]
        simp only [zero_mul, add_zero, one_mul]
        linarith
      unfold taoHaarAvg
      rw [hsum]
      have hpowR : ((3 ^ (m + 1 - 1) : ℕ) : ℝ) = 3 * ((3 ^ (m - 1) : ℕ) : ℝ) := by
        have : 3 ^ (m + 1 - 1) = 3 * 3 ^ (m - 1) := by
          rw [show m + 1 - 2 = m - 1 by omega] at hpow2; exact hpow2.symm
        exact_mod_cast this
      have hih := ih (by omega)
      unfold taoHaarAvg at hih
      have hsum_cast :
          ∑ r : Fin (3 ^ (m + 1 - 2)), taoDensity m ⟨r.val, by
            have := r.isLt; rw [show m - 1 = m + 1 - 2 by omega]; exact this⟩ =
          ∑ r : Fin (3 ^ (m - 1)), taoDensity m r := by
        refine Fintype.sum_equiv (finCongr (by rw [show m + 1 - 2 = m - 1 by omega])) _ _ (fun _ => rfl)
      rw [hsum_cast, hpowR]
      have hne : ((3 ^ (m - 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (three_pow_pos_kt _))
      have hrew : (1 / (3 * ((3 ^ (m - 1) : ℕ) : ℝ))) * (3 * ∑ r : Fin (3 ^ (m - 1)), taoDensity m r) =
          (1 / ((3 ^ (m - 1) : ℕ) : ℝ)) * ∑ r : Fin (3 ^ (m - 1)), taoDensity m r := by
        field_simp [hne]
      rw [hrew, hih]

end KrasikovTaoDualityCore

/-!
## 2. Explicit Generating Function `G_{K,θ}`, `λ`-Deformed Density, & Asymptotic Bridges (Theorem 2.1)
-/

/-- Explicit Tao-density generating function `G_{K,θ}(i) = ∑_{k=1}^K θ^(-k) * h_k(i mod 3^(k-1))`
on `Fin (3 ^ (K - 1))`. -/
noncomputable def taoGenFun (K : ℕ) (θ : ℝ) (i : Fin (3 ^ (K - 1))) : ℝ :=
  ∑ j ∈ Finset.range K,
    θ ^ (-((j + 1 : ℕ) : ℤ)) *
      taoDensity (j + 1) ⟨i.val % 3 ^ j, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

/-- General-`λ` branch operator `B_λ` mapping `Fin (3 ^ (k - 2)) → ℝ` to `Fin (3 ^ (k - 1)) → ℝ`. -/
noncomputable def taoBranchOpLam {k : ℕ} (_hk : 2 ≤ k) (lam : ℝ) (f : Fin (3 ^ (k - 2)) → ℝ)
    (i : Fin (3 ^ (k - 1))) : ℝ :=
  (if i.val % 3 = 0 then
    lam ^ (Real.log 3 / Real.log 2 - 2) * f ⟨r1 k i.val, r1_lt k i.val⟩
  else 0) +
  (if i.val % 3 = 2 then
    lam ^ (Real.log 3 / Real.log 2 - 1) * f ⟨r3 k i.val, r3_lt k i.val⟩
  else 0)

/-- Explicit finite-sum resolvent `(I - λ^(-2) U_0)^(-1)` on `Fin (3 ^ (k - 1))` using the exact
period `3 ^ (k - 1)` of `taoNext4 k`. -/
noncomputable def taoResolventLam (lam : ℝ) (k : ℕ) (f : Fin (3 ^ (k - 1)) → ℝ)
    (i : Fin (3 ^ (k - 1))) : ℝ :=
  (1 / (1 - (lam ^ (-2 : ℝ)) ^ (3 ^ (k - 1)))) *
    ∑ r : Fin (3 ^ (k - 1)), (lam ^ (-2 : ℝ)) ^ r.val * f (((taoNext4 k)^[r.val]) i)

/-- Exact `λ`-deformed Syracuse density `h_k^{(λ)} = K_λ^(k-1) 1` on `Fin (3 ^ (k - 1))`, where
`K_λ = (I - λ^(-2) U_0)^(-1) B_λ` (satisfying `taoDensityLam 2 k = taoDensity k` identically!). -/
noncomputable def taoDensityLam (lam : ℝ) : (k : ℕ) → Fin (3 ^ (k - 1)) → ℝ
  | 0 => fun _ => 1
  | 1 => fun _ => 1
  | m + 2 =>
      taoResolventLam lam (m + 2)
        (taoBranchOpLam (by omega : 2 ≤ m + 2) lam (taoDensityLam lam (m + 1)))

/-- Exact Haar eigenvalue factor `μ(λ) = λ^(log_2 3) / (3 * (λ - 1))` of `K_λ`:
`taoHaarFactor 2 = 1` and `1 < taoHaarFactor lam` strictly for all `lam ∈ (1, 2)`. -/
noncomputable def taoHaarFactor (lam : ℝ) : ℝ :=
  lam ^ (Real.log 3 / Real.log 2) / (3 * (lam - 1))

/-- Mean-`1` normalized `λ`-deformed Syracuse density `h̃_k^{(λ)} = h_k^{(λ)} / μ(λ)^(k - 1)`. -/
noncomputable def taoNormDensityLam (lam : ℝ) (k : ℕ) (i : Fin (3 ^ (k - 1))) : ℝ :=
  taoDensityLam lam k i / (taoHaarFactor lam) ^ (k - 1)

section GeneratingFunctionAndBridges

private theorem taoDensityLam_congr {lam : ℝ} {a b : ℕ} (h : a = b)
    (i : Fin (3 ^ (a - 1))) (j : Fin (3 ^ (b - 1))) (hij : i.val = j.val) :
    taoDensityLam lam a i = taoDensityLam lam b j := by
  subst h; exact congrArg (taoDensityLam lam a) (Fin.ext hij)

/-- Helper: lifting a function from `Fin (3 ^ (k - 2))` to `Fin (3 ^ (k - 1))` makes `taoLiftMean3`
and `liftMin3` collapse identically to the underlying function. -/
theorem taoLiftMean3_taoLift {k : ℕ} (hk : 2 ≤ k) (f : Fin (3 ^ (k - 2)) → ℝ)
    (r : Fin (3 ^ (k - 2))) :
    taoLiftMean3 hk (taoLift (by omega : k - 2 ≤ k - 1) f) r = f r := by
  unfold taoLiftMean3 taoLift
  have h0 : (⟨r.val % 3 ^ (k - 2), Nat.mod_lt _ (three_pow_pos_kt _)⟩ : Fin (3 ^ (k - 2))) = r :=
    Fin.ext (Nat.mod_eq_of_lt r.isLt)
  have h1 : (⟨(r.val + 3 ^ (k - 2)) % 3 ^ (k - 2), Nat.mod_lt _ (three_pow_pos_kt _)⟩ :
      Fin (3 ^ (k - 2))) = r := by
    ext; dsimp only; rw [Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
  have h2 : (⟨(r.val + 2 * 3 ^ (k - 2)) % 3 ^ (k - 2), Nat.mod_lt _ (three_pow_pos_kt _)⟩ :
      Fin (3 ^ (k - 2))) = r := by
    ext; dsimp only; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
  simp only [h0, h1, h2]
  ring

theorem liftMin3_taoLift {k : ℕ} (hk : 2 ≤ k) (f : Fin (3 ^ (k - 2)) → ℝ)
    (r : Fin (3 ^ (k - 2))) :
    liftMin3 hk (taoLift (by omega : k - 2 ≤ k - 1) f) r = f r := by
  unfold liftMin3 taoLift
  have h0 : (⟨r.val % 3 ^ (k - 2), Nat.mod_lt _ (three_pow_pos_kt _)⟩ : Fin (3 ^ (k - 2))) = r :=
    Fin.ext (Nat.mod_eq_of_lt r.isLt)
  have h1 : (⟨(r.val + 3 ^ (k - 2)) % 3 ^ (k - 2), Nat.mod_lt _ (three_pow_pos_kt _)⟩ :
      Fin (3 ^ (k - 2))) = r := by
    ext; dsimp only; rw [Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
  have h2 : (⟨(r.val + 2 * 3 ^ (k - 2)) % 3 ^ (k - 2), Nat.mod_lt _ (three_pow_pos_kt _)⟩ :
      Fin (3 ^ (k - 2))) = r := by
    ext; dsimp only; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
  simp only [h0, h1, h2, min_self]

theorem taoMinOp_taoLift_eq_taoLinearOp {k : ℕ} (hk : 2 ≤ k) (f : Fin (3 ^ (k - 2)) → ℝ)
    (i : Fin (3 ^ (k - 1))) :
    taoMinOp hk (taoLift (by omega : k - 2 ≤ k - 1) f) i =
      taoLinearOp hk (taoLift (by omega : k - 2 ≤ k - 1) f) i := by
  unfold taoMinOp taoLinearOp
  simp only [liftMin3_taoLift hk f, taoLiftMean3_taoLift hk f]

/-- Modular compatibility of `taoNext4` under projection `Fin (3 ^ (K - 1)) → Fin (3 ^ (j - 1))`. -/
private theorem taoNext4_mod_compat {j K : ℕ} (hj : 1 ≤ j) (hjK : j ≤ K)
    (i : Fin (3 ^ (K - 1))) :
    (taoNext4 K i).val % 3 ^ (j - 1) =
      (taoNext4 j ⟨i.val % 3 ^ (j - 1), Nat.mod_lt _ (three_pow_pos_kt _)⟩).val := by
  dsimp only [taoNext4, next4]
  have hdvd : 3 ^ (j - 1) ∣ 3 ^ (K - 1) := Nat.pow_dvd_pow 3 (by omega)
  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, Nat.mul_mod,
    Nat.add_mod (4 * (i.val % 3 ^ (j - 1))), Nat.mul_mod 4, Nat.mod_mod]

/-- Modular compatibility of `r1` under projection `Fin (3 ^ (K - 1)) → Fin (3 ^ (j - 1))`. -/
private theorem r1_mod_compat {j K : ℕ} (hj : 2 ≤ j) (hjK : j ≤ K)
    (i : Fin (3 ^ (K - 1))) :
    r1 K i.val % 3 ^ (j - 2) = r1 j (i.val % 3 ^ (j - 1)) := by
  unfold r1
  have hdvd : 3 ^ (j - 2) ∣ 3 ^ (K - 2) := Nat.pow_dvd_pow 3 (by omega)
  have hpow : 3 * 3 ^ (j - 2) = 3 ^ (j - 1) := three_mul_pow_sub_two hj
  have hdiv : (i.val % 3 ^ (j - 1)) / 3 = (i.val / 3) % 3 ^ (j - 2) := by
    rw [← hpow]
    have hdm := Nat.div_add_mod i.val (3 * 3 ^ (j - 2))
    have hsplit : i.val = 3 * (i.val / (3 * 3 ^ (j - 2)) * 3 ^ (j - 2)) + i.val % (3 * 3 ^ (j - 2)) := by
      nlinarith
    have hdiv_i : i.val / 3 = i.val / (3 * 3 ^ (j - 2)) * 3 ^ (j - 2) + (i.val % (3 * 3 ^ (j - 2))) / 3 := by
      conv_lhs => rw [hsplit]
      rw [Nat.mul_add_div (by decide : 0 < 3)]
    rw [hdiv_i, Nat.mul_add_mod_self_right]
    symm
    apply Nat.mod_eq_of_lt
    have hlt : i.val % (3 * 3 ^ (j - 2)) < 3 * 3 ^ (j - 2) :=
      Nat.mod_lt _ (by have := three_pow_pos_kt (j - 2); omega)
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr (by omega)
  rw [Nat.mod_mod_of_dvd _ hdvd, hdiv, Nat.mul_mod, Nat.mul_mod 4 ((i.val / 3) % 3 ^ (j - 2)),
    Nat.mod_mod]

/-- Modular compatibility of `r3` under projection `Fin (3 ^ (K - 1)) → Fin (3 ^ (j - 1))`. -/
private theorem r3_mod_compat {j K : ℕ} (hj : 2 ≤ j) (hjK : j ≤ K)
    (i : Fin (3 ^ (K - 1))) :
    r3 K i.val % 3 ^ (j - 2) = r3 j (i.val % 3 ^ (j - 1)) := by
  unfold r3
  have hdvd : 3 ^ (j - 2) ∣ 3 ^ (K - 2) := Nat.pow_dvd_pow 3 (by omega)
  have hpow : 3 * 3 ^ (j - 2) = 3 ^ (j - 1) := three_mul_pow_sub_two hj
  have hdiv : (i.val % 3 ^ (j - 1)) / 3 = (i.val / 3) % 3 ^ (j - 2) := by
    rw [← hpow]
    have hdm := Nat.div_add_mod i.val (3 * 3 ^ (j - 2))
    have hsplit : i.val = 3 * (i.val / (3 * 3 ^ (j - 2)) * 3 ^ (j - 2)) + i.val % (3 * 3 ^ (j - 2)) := by
      nlinarith
    have hdiv_i : i.val / 3 = i.val / (3 * 3 ^ (j - 2)) * 3 ^ (j - 2) + (i.val % (3 * 3 ^ (j - 2))) / 3 := by
      conv_lhs => rw [hsplit]
      rw [Nat.mul_add_div (by decide : 0 < 3)]
    rw [hdiv_i, Nat.mul_add_mod_self_right]
    symm
    apply Nat.mod_eq_of_lt
    have hlt : i.val % (3 * 3 ^ (j - 2)) < 3 * 3 ^ (j - 2) :=
      Nat.mod_lt _ (by have := three_pow_pos_kt (j - 2); omega)
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr (by omega)
  rw [Nat.mod_mod_of_dvd _ hdvd, hdiv, Nat.add_mod, Nat.mul_mod,
    Nat.add_mod (2 * ((i.val / 3) % 3 ^ (j - 2))), Nat.mul_mod 2, Nat.mod_mod]

/-- **Theorem 2.1(1) — Exact 4-Line Pointwise Identity for `taoGenFun`**:
for every `K ≥ 1`, `θ ≠ 0`, and `i : Fin (3 ^ K)` (at level `K + 1`),
`L_2(lift G_{K,θ})(i) - θ * (lift G_{K,θ})(i) = ((1 - θ)/4) * (lift G_{K,θ})(next4 i) + θ^(-K) * (B h_K)(i) - 3/4`. -/
theorem taoGenFun_exact_identity {K : ℕ} (hK : 1 ≤ K) {θ : ℝ} (hθ : θ ≠ 0)
    (i : Fin (3 ^ (K + 1 - 1))) :
    taoLinearOp (by omega : 2 ≤ K + 1) (taoLift (by omega : K - 1 ≤ K + 1 - 1) (taoGenFun K θ)) i -
        θ * taoLift (by omega : K - 1 ≤ K + 1 - 1) (taoGenFun K θ) i =
      ((1 - θ) / 4 : ℝ) *
          taoLift (by omega : K - 1 ≤ K + 1 - 1) (taoGenFun K θ) (taoNext4 (K + 1) i) +
        θ ^ (-(K : ℤ)) * taoBranchOp (by omega : 2 ≤ K + 1)
          (fun r => taoDensity K ⟨r.val, by
            have := r.isLt; rw [show K - 1 = K + 1 - 2 by omega]; exact this⟩) i -
        (3 / 4 : ℝ) := by
  have hk2 : 2 ≤ K + 1 := by omega
  -- Helper: evaluate `lift G_{K,θ}` at any `x : Fin (3 ^ K)` cleanly as `∑ j ∈ range K, ...`.
  have hlift_eval : ∀ x : Fin (3 ^ (K + 1 - 1)),
      taoLift (by omega : K - 1 ≤ K + 1 - 1) (taoGenFun K θ) x =
        ∑ j ∈ Finset.range K,
          θ ^ (-((j + 1 : ℕ) : ℤ)) *
            taoDensity (j + 1) ⟨x.val % 3 ^ j, Nat.mod_lt _ (three_pow_pos_kt j)⟩ := by
    intro x
    unfold taoLift taoGenFun
    apply Finset.sum_congr rfl
    intro j hj
    have hj_le : j ≤ K - 1 := by have := Finset.mem_range.mp hj; omega
    congr 2; ext
    exact Nat.mod_mod_of_dvd x.val (Nat.pow_dvd_pow 3 hj_le)
  -- Express `taoBranchOp` of `taoGenFun K θ` as a sum over `j ∈ range K`.
  have hbranch_G :
      taoBranchOp hk2 (fun r => taoGenFun K θ ⟨r.val, by
          have := r.isLt; rw [show K - 1 = K + 1 - 2 by omega]; exact this⟩) i =
        ∑ j ∈ Finset.range K,
          θ ^ (-((j + 1 : ℕ) : ℤ)) *
            taoBranchOp hk2 (fun r => taoDensity (j + 1)
              ⟨r.val % 3 ^ j, Nat.mod_lt _ (three_pow_pos_kt j)⟩) i := by
    unfold taoBranchOp taoGenFun
    have hcases : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · simp only [h0, ↓reduceIte, show ¬ ((0 : ℕ) = 2) by decide, add_zero, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    · simp only [h1, show ¬ ((1 : ℕ) = 0) by decide, show ¬ ((1 : ℕ) = 2) by decide,
        ↓reduceIte, add_zero, mul_zero, Finset.sum_const_zero]
    · simp only [h2, show ¬ ((2 : ℕ) = 0) by decide, ↓reduceIte, zero_add, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
  -- For each `j ∈ range (K - 1)`, `h_{j+2}(i) - (1/4) h_{j+2}(next4 i) = B h_{j+1}(i)`.
  have hterm_rec : ∀ j ∈ Finset.range (K - 1),
      taoDensity (j + 2) ⟨i.val % 3 ^ (j + 1), Nat.mod_lt _ (three_pow_pos_kt _)⟩ -
        (1 / 4 : ℝ) * taoDensity (j + 2)
          ⟨(taoNext4 (K + 1) i).val % 3 ^ (j + 1), Nat.mod_lt _ (three_pow_pos_kt _)⟩ =
      taoBranchOp hk2 (fun r => taoDensity (j + 1)
        ⟨r.val % 3 ^ j, Nat.mod_lt _ (three_pow_pos_kt j)⟩) i := by
    intro j hj
    have hj_lt : j < K - 1 := Finset.mem_range.mp hj
    let x : Fin (3 ^ (j + 2 - 1)) := ⟨i.val % 3 ^ (j + 1), Nat.mod_lt _ (three_pow_pos_kt _)⟩
    have hrec := taoDensity_recurrence (by omega : 2 ≤ j + 2) x
    have hnext_eq :
        (⟨(taoNext4 (K + 1) i).val % 3 ^ (j + 1), Nat.mod_lt _ (three_pow_pos_kt _)⟩ :
          Fin (3 ^ (j + 2 - 1))) = taoNext4 (j + 2) x := by
      ext
      exact taoNext4_mod_compat (j := j + 2) (K := K + 1) (by omega) (by omega) i
    have h3dvd : 3 ∣ 3 ^ (j + 1) := dvd_pow_self 3 (by omega)
    have hmod3 : x.val % 3 = i.val % 3 := Nat.mod_mod_of_dvd i.val h3dvd
    have hr1_eq : r1 (K + 1) i.val % 3 ^ j = r1 (j + 2) x.val :=
      r1_mod_compat (j := j + 2) (K := K + 1) (by omega) (by omega) i
    have hr3_eq : r3 (K + 1) i.val % 3 ^ j = r3 (j + 2) x.val :=
      r3_mod_compat (j := j + 2) (K := K + 1) (by omega) (by omega) i
    have hbr_eq :
        taoBranchOp (by omega : 2 ≤ j + 2) (fun r => taoDensity (j + 1)
          ⟨r.val, by have := r.isLt; rw [show j + 1 - 1 = j + 2 - 2 by omega]; exact this⟩) x =
        taoBranchOp hk2 (fun r => taoDensity (j + 1)
          ⟨r.val % 3 ^ j, Nat.mod_lt _ (three_pow_pos_kt j)⟩) i := by
      unfold taoBranchOp
      simp only [hmod3]
      congr 1
      · split_ifs
        · congr 2; ext; exact hr1_eq.symm
        · rfl
      · split_ifs
        · congr 2; ext; exact hr3_eq.symm
        · rfl
    have hfn :
        (fun r : Fin (3 ^ (j + 2 - 2)) => taoDensity (j + 2 - 1) ⟨r.val, by
          have := r.isLt; rw [show j + 2 - 1 - 1 = j + 2 - 2 by omega]; exact this⟩) =
        (fun r : Fin (3 ^ (j + 2 - 2)) => taoDensity (j + 1) ⟨r.val, by
          have := r.isLt; rw [show j + 1 - 1 = j + 2 - 2 by omega]; exact this⟩) := by
      funext r; exact taoDensity_congr rfl _ _ rfl
    rw [hfn] at hrec
    rw [hnext_eq, ← hbr_eq]
    linarith
  -- Compute `θ * (lift G - (1/4) U_0 lift G)` by splitting the `j = 0` term (`h_1 = 1`).
  have htheta_eq :
      θ * (taoLift (by omega : K - 1 ≤ K + 1 - 1) (taoGenFun K θ) i -
          (1 / 4 : ℝ) * taoLift (by omega : K - 1 ≤ K + 1 - 1) (taoGenFun K θ) (taoNext4 (K + 1) i)) =
        (3 / 4 : ℝ) +
          ∑ j ∈ Finset.range (K - 1),
            θ ^ (-((j + 1 : ℕ) : ℤ)) *
              taoBranchOp hk2 (fun r => taoDensity (j + 1)
                ⟨r.val % 3 ^ j, Nat.mod_lt _ (three_pow_pos_kt j)⟩) i := by
    rw [hlift_eval i, hlift_eval (taoNext4 (K + 1) i), Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    have hK_eq : K = (K - 1) + 1 := by omega
    conv_lhs => arg 1; rw [hK_eq]
    rw [Finset.sum_range_succ']
    have hbase :
        θ * (θ ^ (-((0 + 1 : ℕ) : ℤ)) * taoDensity 1 ⟨i.val % 3 ^ 0, Nat.mod_lt _ (by decide)⟩ -
          (1 / 4 : ℝ) * (θ ^ (-((0 + 1 : ℕ) : ℤ)) *
            taoDensity 1 ⟨(taoNext4 (K + 1) i).val % 3 ^ 0, Nat.mod_lt _ (by decide)⟩)) = 3 / 4 := by
      rw [taoDensity_one, taoDensity_one]
      have hz : θ * θ ^ (-(1 : ℤ)) = 1 := by rw [zpow_neg_one, mul_inv_cancel₀ hθ]
      calc
        θ * (θ ^ (-((0 + 1 : ℕ) : ℤ)) * 1 - (1 / 4 : ℝ) * (θ ^ (-((0 + 1 : ℕ) : ℤ)) * 1))
            = (3 / 4 : ℝ) * (θ * θ ^ (-(1 : ℤ))) := by norm_num; ring
        _ = 3 / 4 := by rw [hz, mul_one]
    rw [hbase, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hz : θ * θ ^ (-((j + 1 + 1 : ℕ) : ℤ)) = θ ^ (-((j + 1 : ℕ) : ℤ)) := by
      rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ hθ, zpow_neg_one]
      have : θ * (θ ^ (-((j + 1 : ℕ) : ℤ)) * θ⁻¹) = (θ * θ⁻¹) * θ ^ (-((j + 1 : ℕ) : ℤ)) := by ring
      rw [this, mul_inv_cancel₀ hθ, one_mul]
    have hrec := hterm_rec j hj
    calc
      θ * (θ ^ (-((j + 1 + 1 : ℕ) : ℤ)) *
            taoDensity (j + 1 + 1) ⟨i.val % 3 ^ (j + 1), Nat.mod_lt _ (three_pow_pos_kt _)⟩ -
          (1 / 4 : ℝ) * (θ ^ (-((j + 1 + 1 : ℕ) : ℤ)) *
            taoDensity (j + 1 + 1) ⟨(taoNext4 (K + 1) i).val % 3 ^ (j + 1), Nat.mod_lt _ (three_pow_pos_kt _)⟩))
          = (θ * θ ^ (-((j + 1 + 1 : ℕ) : ℤ))) *
              (taoDensity (j + 2) ⟨i.val % 3 ^ (j + 1), Nat.mod_lt _ (three_pow_pos_kt _)⟩ -
                (1 / 4 : ℝ) * taoDensity (j + 2)
                  ⟨(taoNext4 (K + 1) i).val % 3 ^ (j + 1), Nat.mod_lt _ (three_pow_pos_kt _)⟩) := by ring
      _ = θ ^ (-((j + 1 : ℕ) : ℤ)) *
            taoBranchOp hk2 (fun r => taoDensity (j + 1)
              ⟨r.val % 3 ^ j, Nat.mod_lt _ (three_pow_pos_kt j)⟩) i := by rw [hz, hrec]
  -- Now expand `taoLinearOp` of `lift G_{K,θ}` and split the top term `j = K - 1` of `B(G_{K,θ})`.
  rw [taoLinearOp_eq_next4_add_branch]
  have hmean_G :
      taoLiftMean3 hk2 (taoLift (by omega : K - 1 ≤ K + 1 - 1) (taoGenFun K θ)) =
        fun r => taoGenFun K θ ⟨r.val, by
          have := r.isLt; rw [show K - 1 = K + 1 - 2 by omega]; exact this⟩ := by
    funext r
    exact taoLiftMean3_taoLift hk2 (taoGenFun K θ) r
  rw [hmean_G, hbranch_G]
  have hK_eq : K = (K - 1) + 1 := by omega
  have hbranch_split :
      ∑ j ∈ Finset.range K,
          θ ^ (-((j + 1 : ℕ) : ℤ)) *
            taoBranchOp hk2 (fun r => taoDensity (j + 1)
              ⟨r.val % 3 ^ j, Nat.mod_lt _ (three_pow_pos_kt j)⟩) i =
        (∑ j ∈ Finset.range (K - 1),
            θ ^ (-((j + 1 : ℕ) : ℤ)) *
              taoBranchOp hk2 (fun r => taoDensity (j + 1)
                ⟨r.val % 3 ^ j, Nat.mod_lt _ (three_pow_pos_kt j)⟩) i) +
          θ ^ (-(K : ℤ)) * taoBranchOp hk2 (fun r => taoDensity K
            ⟨r.val, by have := r.isLt; rw [show K - 1 = K + 1 - 2 by omega]; exact this⟩) i := by
    conv_lhs => arg 1; rw [hK_eq]
    rw [Finset.sum_range_succ]
    congr 1
    have hKsub : K - 1 + 1 = K := by omega
    have hzK : θ ^ (-((K - 1 + 1 : ℕ) : ℤ)) = θ ^ (-(K : ℤ)) := by rw [hKsub]
    rw [hzK]
    congr 1
    unfold taoBranchOp
    have hmod_r1 : r1 (K + 1) i.val % 3 ^ (K - 1) = r1 (K + 1) i.val :=
      Nat.mod_eq_of_lt (by have := r1_lt (K + 1) i.val; rwa [show K + 1 - 2 = K - 1 by omega] at this)
    have hmod_r3 : r3 (K + 1) i.val % 3 ^ (K - 1) = r3 (K + 1) i.val :=
      Nat.mod_eq_of_lt (by have := r3_lt (K + 1) i.val; rwa [show K + 1 - 2 = K - 1 by omega] at this)
    congr 1
    · split_ifs
      · congr 1; exact taoDensity_congr hKsub _ _ hmod_r1
      · rfl
    · split_ifs
      · congr 1; exact taoDensity_congr hKsub _ _ hmod_r3
      · rfl
  rw [hbranch_split]
  linarith

theorem taoGenFun_pos {K : ℕ} (hK : 1 ≤ K) {θ : ℝ} (hθ : 0 < θ) (i : Fin (3 ^ (K - 1))) :
    0 < taoGenFun K θ i := by
  unfold taoGenFun
  apply Finset.sum_pos
  · intro j _
    exact mul_pos (zpow_pos hθ _) (taoDensity_pos (by omega) _)
  · exact ⟨0, Finset.mem_range.mpr (by omega)⟩

/-- **Theorem 2.1(2a) — Finite-Level `taoMinOp` Sub-Eigenvector from `taoGenFun`**:
if `min taoGenFun K θ ≥ 3 / (1 - θ)`, then lifting `taoGenFun K θ` to level `K + 1` gives a
strictly positive sub-eigenvector of `taoMinOp (K + 1)` at eigenvalue `θ`. -/
theorem taoGenFun_minOp_subeig {K : ℕ} (hK : 1 ≤ K) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hmin : ∀ r : Fin (3 ^ (K - 1)), 3 / (1 - θ) ≤ taoGenFun K θ r) :
    (∀ i : Fin (3 ^ (K + 1 - 1)),
      0 < taoLift (by omega : K - 1 ≤ K + 1 - 1) (taoGenFun K θ) i) ∧
    (∀ i : Fin (3 ^ (K + 1 - 1)),
      θ * taoLift (by omega : K - 1 ≤ K + 1 - 1) (taoGenFun K θ) i ≤
        taoMinOp (by omega : 2 ≤ K + 1)
          (taoLift (by omega : K - 1 ≤ K + 1 - 1) (taoGenFun K θ)) i) := by
  refine ⟨fun i => taoGenFun_pos hK hθ0 _, fun i => ?_⟩
  have hk2 : 2 ≤ K + 1 := by omega
  have hmin_eq :
      taoMinOp hk2 (taoLift (by omega : K - 1 ≤ K + 1 - 1) (taoGenFun K θ)) i =
        taoLinearOp hk2 (taoLift (by omega : K - 1 ≤ K + 1 - 1) (taoGenFun K θ)) i :=
    taoMinOp_taoLift_eq_taoLinearOp hk2 (taoGenFun K θ) i
  rw [hmin_eq]
  have hid := taoGenFun_exact_identity hK (ne_of_gt hθ0) i
  have h1mθ : 0 < 1 - θ := by linarith
  have hge34 : (3 / 4 : ℝ) ≤
      ((1 - θ) / 4 : ℝ) *
        taoLift (by omega : K - 1 ≤ K + 1 - 1) (taoGenFun K θ) (taoNext4 (K + 1) i) := by
    unfold taoLift
    have hm := hmin ⟨(taoNext4 (K + 1) i).val % 3 ^ (K - 1), Nat.mod_lt _ (three_pow_pos_kt _)⟩
    have hmul := mul_le_mul_of_nonneg_left hm (by linarith : (0 : ℝ) ≤ (1 - θ) / 4)
    have hsimp : ((1 - θ) / 4 : ℝ) * (3 / (1 - θ)) = 3 / 4 := by
      field_simp [ne_of_gt h1mθ]
    linarith
  have hbr_nn : 0 ≤ θ ^ (-(K : ℤ)) * taoBranchOp hk2 (fun r => taoDensity K
      ⟨r.val, by have := r.isLt; rw [show K - 1 = K + 1 - 2 by omega]; exact this⟩) i := by
    apply mul_nonneg (zpow_nonneg (le_of_lt hθ0) _)
    unfold taoBranchOp
    have h1 : 0 ≤ (if i.val % 3 = 0 then (3 / 4 : ℝ) * taoDensity K ⟨r1 (K + 1) i.val, by
        have := r1_lt (K + 1) i.val; rw [show K - 1 = K + 1 - 2 by omega]; exact this⟩ else 0) := by
      split_ifs
      · exact mul_nonneg (by norm_num) (taoDensity_nonneg _ _)
      · exact le_rfl
    have h3 : 0 ≤ (if i.val % 3 = 2 then (3 / 2 : ℝ) * taoDensity K ⟨r3 (K + 1) i.val, by
        have := r3_lt (K + 1) i.val; rw [show K - 1 = K + 1 - 2 by omega]; exact this⟩ else 0) := by
      split_ifs
      · exact mul_nonneg (by norm_num) (taoDensity_nonneg _ _)
      · exact le_rfl
    linarith
  linarith

/-- **Theorem 2.1(2b) — Finite-Level `taoMinOp` Sub-Eigenvector from `min taoDensity K`**:
if `∀ r, 3 * θ ^ K / (1 - θ) ≤ taoDensity K r`, then `taoGenFun K θ` lifted to level `K + 1` is a
strictly positive sub-eigenvector of `taoMinOp (K + 1)` at eigenvalue `θ`. -/
theorem taoGenFun_minOp_subeig_of_min_density {K : ℕ} (hK : 1 ≤ K) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hmin : ∀ r : Fin (3 ^ (K - 1)), 3 * θ ^ K / (1 - θ) ≤ taoDensity K r) :
    (∀ i : Fin (3 ^ (K + 1 - 1)),
      0 < taoLift (by omega : K - 1 ≤ K + 1 - 1) (taoGenFun K θ) i) ∧
    (∀ i : Fin (3 ^ (K + 1 - 1)),
      θ * taoLift (by omega : K - 1 ≤ K + 1 - 1) (taoGenFun K θ) i ≤
        taoMinOp (by omega : 2 ≤ K + 1)
          (taoLift (by omega : K - 1 ≤ K + 1 - 1) (taoGenFun K θ)) i) := by
  apply taoGenFun_minOp_subeig hK hθ0 hθ1
  intro r
  unfold taoGenFun
  have hmem : K - 1 ∈ Finset.range K := Finset.mem_range.mpr (by omega)
  have hsingle := Finset.single_le_sum (s := Finset.range K)
    (f := fun j => θ ^ (-((j + 1 : ℕ) : ℤ)) *
      taoDensity (j + 1) ⟨r.val % 3 ^ j, Nat.mod_lt _ (three_pow_pos_kt j)⟩)
    (fun j _ => mul_nonneg (zpow_nonneg (le_of_lt hθ0) _) (taoDensity_nonneg _ _)) hmem
  have hKsub : K - 1 + 1 = K := by omega
  have hterm :
      θ ^ (-((K - 1 + 1 : ℕ) : ℤ)) *
        taoDensity (K - 1 + 1) ⟨r.val % 3 ^ (K - 1), Nat.mod_lt _ (three_pow_pos_kt _)⟩ =
      θ ^ (-(K : ℤ)) * taoDensity K r := by
    have hzK : θ ^ (-((K - 1 + 1 : ℕ) : ℤ)) = θ ^ (-(K : ℤ)) := by rw [hKsub]
    rw [hzK]
    congr 1
    have hcast : ∀ (n : ℕ) (hn : n = K) (a : ℕ) (ha : a < 3 ^ (n - 1)),
        a = r.val → taoDensity n ⟨a, ha⟩ = taoDensity K r := by
      intro n hn a ha hab
      subst hn; exact congrArg (taoDensity n) (Fin.ext hab)
    exact hcast (K - 1 + 1) hKsub (r.val % 3 ^ (K - 1)) _ (Nat.mod_eq_of_lt r.isLt)
  rw [hterm] at hsingle
  have hmul := mul_le_mul_of_nonneg_left (hmin r) (zpow_nonneg (le_of_lt hθ0) (-(K : ℤ)))
  have hcancel : θ ^ (-(K : ℤ)) * (3 * θ ^ K / (1 - θ)) = 3 / (1 - θ) := by
    rw [zpow_neg, zpow_natCast]
    have hne : θ ^ K ≠ 0 := pow_ne_zero K (ne_of_gt hθ0)
    field_simp [hne]
  rw [hcancel] at hmul
  exact le_trans hmul hsingle

/-- **Theorem 2.1(3a) — Sub-Exponential Lower Bound on `taoDensity` Implies `ρ_∞(T_2) = 1`**:
if `limsup_K (min taoDensity K)^(1/K) = 1` (i.e. for every `r ∈ (0, 1)` there exist arbitrarily
large `K ≥ 1` with `∀ i, r ^ K ≤ taoDensity K i`), then for every `θ < 1` there exist a finite
level `K ≥ 2` and a strictly positive `c` with `θ * c ≤ taoMinOp K c`. -/
theorem rho_two_eq_one_of_taoDensity_subexp
    (hsub : ∀ r : ℝ, 0 < r → r < 1 → ∀ K₀ : ℕ,
      ∃ K : ℕ, K₀ ≤ K ∧ 1 ≤ K ∧ ∀ i : Fin (3 ^ (K - 1)), r ^ K ≤ taoDensity K i) :
    ∀ θ : ℝ, θ < 1 →
      ∃ (K : ℕ) (hK : 2 ≤ K) (c : Fin (3 ^ (K - 1)) → ℝ),
        (∀ i, 0 < c i) ∧ ∀ i, θ * c i ≤ taoMinOp hK c i := by
  have hpos_case : ∀ θ : ℝ, 0 < θ → θ < 1 →
      ∃ (K : ℕ) (hK : 2 ≤ K) (c : Fin (3 ^ (K - 1)) → ℝ),
        (∀ i, 0 < c i) ∧ ∀ i, θ * c i ≤ taoMinOp hK c i := by
    intro θ hθ0 hθ1
    set r : ℝ := (θ + 1) / 2
    have hr0 : 0 < r := by dsimp only [r]; linarith
    have hr1 : r < 1 := by dsimp only [r]; linarith
    have hθ_lt_r : θ < r := by dsimp only [r]; linarith
    have hrat_gt1 : 1 < r / θ := (one_lt_div hθ0).mpr hθ_lt_r
    obtain ⟨K₀, hK₀⟩ := (Filter.tendsto_atTop_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hrat_gt1))
      (3 / (1 - θ))
    obtain ⟨K, hKK₀, hK1, hge⟩ := hsub r hr0 hr1 (max K₀ 1)
    have hK_ge0 : K₀ ≤ K := le_trans (le_max_left _ _) hKK₀
    have hbound : ∀ i : Fin (3 ^ (K - 1)), 3 * θ ^ K / (1 - θ) ≤ taoDensity K i := by
      intro i
      have h1 : 3 / (1 - θ) ≤ (r / θ) ^ K := hK₀ K hK_ge0
      rw [div_pow, le_div_iff₀ (pow_pos hθ0 K)] at h1
      have h2 : 3 * θ ^ K / (1 - θ) ≤ r ^ K := by
        have : 3 / (1 - θ) * θ ^ K = 3 * θ ^ K / (1 - θ) := by ring
        linarith
      exact le_trans h2 (hge i)
    obtain ⟨hpos, hsub_eig⟩ := taoGenFun_minOp_subeig_of_min_density hK1 hθ0 hθ1 hbound
    exact ⟨K + 1, by omega, taoLift (by omega : K - 1 ≤ K + 1 - 1) (taoGenFun K θ), hpos, hsub_eig⟩
  intro θ hθ
  by_cases hθ0 : 0 < θ
  · exact hpos_case θ hθ0 hθ
  · obtain ⟨K, hK, c, hc, hle⟩ := hpos_case (1 / 2) (by norm_num) (by norm_num)
    refine ⟨K, hK, c, hc, fun i => le_trans ?_ (hle i)⟩
    exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (hc i))

/-- Elementary finite-sum minimum bound from a negative `L^s` moment:
for any `f > 0` on `Fin (3 ^ n)` and `s > 0`,
`((3 ^ n) * taoHaarAvg (f ^ (-s))) ^ (-(1 / s)) ≤ f i`. -/
theorem min_ge_of_neg_moment {n : ℕ} {f : Fin (3 ^ n) → ℝ} (hf : ∀ i, 0 < f i)
    {s : ℝ} (hs : 0 < s) (i : Fin (3 ^ n)) :
    (((3 ^ n : ℕ) : ℝ) * taoHaarAvg (fun j => (f j) ^ (-s))) ^ (-(1 / s)) ≤ f i := by
  have hsum_eq : (((3 ^ n : ℕ) : ℝ) * taoHaarAvg (fun j => (f j) ^ (-s))) =
      ∑ j : Fin (3 ^ n), (f j) ^ (-s) := by
    unfold taoHaarAvg
    have hne : ((3 ^ n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (three_pow_pos_kt n))
    field_simp [hne]
  rw [hsum_eq]
  have hsingle : (f i) ^ (-s) ≤ ∑ j : Fin (3 ^ n), (f j) ^ (-s) :=
    Finset.single_le_sum (fun j _ => le_of_lt (Real.rpow_pos_of_pos (hf j) _)) (Finset.mem_univ i)
  have hpos_i : 0 < (f i) ^ (-s) := Real.rpow_pos_of_pos (hf i) _
  have hpow := Real.rpow_le_rpow_of_nonpos hpos_i hsingle
    (by have : 0 < 1 / s := one_div_pos.mpr hs; linarith : -(1 / s) ≤ 0)
  have hcancel : ((f i) ^ (-s)) ^ (-(1 / s)) = f i := by
    rw [← Real.rpow_mul (le_of_lt (hf i))]
    have : (-s) * (-(1 / s)) = 1 := by field_simp [ne_of_gt hs]
    rw [this, Real.rpow_one]
  rwa [hcancel] at hpow

/-- **Theorem 2.1(3b) — Uniform Negative Moments of `taoDensity` Imply `ρ_∞(T_2) = 1`**:
if `∀ s > 0, ∃ M > 0, ∀ k ≥ 1, taoHaarAvg ((taoDensity k)^(-s)) ≤ M`, then `ρ_∞(T_2) = 1`. -/
theorem rho_two_eq_one_of_taoDensity_neg_moments
    (hmom : ∀ s : ℝ, 0 < s → ∃ M : ℝ, 0 < M ∧
      ∀ k : ℕ, 1 ≤ k → taoHaarAvg (fun i => (taoDensity k i) ^ (-s)) ≤ M) :
    ∀ θ : ℝ, θ < 1 →
      ∃ (K : ℕ) (hK : 2 ≤ K) (c : Fin (3 ^ (K - 1)) → ℝ),
        (∀ i, 0 < c i) ∧ ∀ i, θ * c i ≤ taoMinOp hK c i := by
  apply rho_two_eq_one_of_taoDensity_subexp
  intro r hr0 hr1 K₀
  set r' : ℝ := (r + 1) / 2
  have hr'0 : 0 < r' := by dsimp only [r']; linarith
  have hr'1 : r' < 1 := by dsimp only [r']; linarith
  have hr_lt : r < r' := by dsimp only [r']; linarith
  have hneglog : 0 < -Real.log r' := by linarith [Real.log_neg hr'0 hr'1]
  set s : ℝ := Real.log 3 / (-Real.log r') + 1
  have hs_pos : 0 < s := by
    have : 0 < Real.log 3 := Real.log_pos (by norm_num)
    dsimp only [s]; positivity
  have h3s_gt : r' < (3 : ℝ) ^ (-(1 / s)) := by
    have hlog : Real.log r' < -(1 / s) * Real.log 3 := by
      have h1 : Real.log 3 / s < -Real.log r' := by
        rw [div_lt_iff₀ hs_pos]
        have h2 : Real.log 3 / (-Real.log r') * (-Real.log r') = Real.log 3 :=
          div_mul_cancel₀ _ (ne_of_gt hneglog)
        dsimp only [s]; nlinarith
      have h2 : -(1 / s) * Real.log 3 = -(Real.log 3 / s) := by ring
      linarith
    rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 3)] at hlog
    exact (Real.log_lt_log_iff hr'0 (Real.rpow_pos_of_pos (by norm_num) _)).mp hlog
  obtain ⟨M, hM_pos, hM⟩ := hmom s hs_pos
  have hrat : 1 < (3 : ℝ) ^ (-(1 / s)) / r := (one_lt_div hr0).mpr (lt_trans hr_lt h3s_gt)
  obtain ⟨K₁, hK₁⟩ := (Filter.tendsto_atTop_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hrat))
    (M ^ (1 / s))
  set K : ℕ := max (max K₀ K₁) 1
  refine ⟨K, le_trans (le_max_left _ _) (le_max_left _ _), le_max_right _ _, fun i => ?_⟩
  have hK1 : 1 ≤ K := le_max_right _ _
  have hmin := min_ge_of_neg_moment (taoDensity_pos hK1) hs_pos i
  have h3le : ((3 ^ (K - 1) : ℕ) : ℝ) ≤ (3 : ℝ) ^ K := by
    have : 3 ^ (K - 1) ≤ 3 ^ K := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast this
  have hmom_le : ((3 ^ (K - 1) : ℕ) : ℝ) * taoHaarAvg (fun j => (taoDensity K j) ^ (-s)) ≤
      (3 : ℝ) ^ K * M := by
    calc ((3 ^ (K - 1) : ℕ) : ℝ) * taoHaarAvg (fun j => (taoDensity K j) ^ (-s))
        ≤ ((3 ^ (K - 1) : ℕ) : ℝ) * M := mul_le_mul_of_nonneg_left (hM K hK1) (by positivity)
      _ ≤ (3 : ℝ) ^ K * M := mul_le_mul_of_nonneg_right h3le (le_of_lt hM_pos)
  have hmom_pos : 0 < ((3 ^ (K - 1) : ℕ) : ℝ) * taoHaarAvg (fun j => (taoDensity K j) ^ (-s)) := by
    have hmean_pos : 0 < taoHaarAvg (fun j => (taoDensity K j) ^ (-s)) := by
      unfold taoHaarAvg
      apply mul_pos (by positivity)
      exact lt_of_lt_of_le (Real.rpow_pos_of_pos (taoDensity_pos hK1 i) _)
        (Finset.single_le_sum (fun j _ => le_of_lt (Real.rpow_pos_of_pos (taoDensity_pos hK1 j) _))
          (Finset.mem_univ i))
    positivity
  have hlb := Real.rpow_le_rpow_of_nonpos hmom_pos hmom_le
    (by have : 0 < 1 / s := one_div_pos.mpr hs_pos; linarith : -(1 / s) ≤ 0)
  have h3pow : ((3 : ℝ) ^ K * M) ^ (-(1 / s)) = ((3 : ℝ) ^ (-(1 / s))) ^ K * (M ^ (1 / s))⁻¹ := by
    rw [Real.mul_rpow (by positivity) (le_of_lt hM_pos), ← Real.rpow_natCast (3 : ℝ) K,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), mul_comm (K : ℝ),
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_natCast,
      Real.rpow_neg (le_of_lt hM_pos)]
  rw [h3pow] at hlb
  have hK_ge1 : K₁ ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hn_le : M ^ (1 / s) ≤ ((3 : ℝ) ^ (-(1 / s)) / r) ^ K := hK₁ K hK_ge1
  rw [div_pow, le_div_iff₀ (pow_pos hr0 K)] at hn_le
  have hMpow_pos : 0 < M ^ (1 / s) := Real.rpow_pos_of_pos hM_pos _
  have hr_le : r ^ K ≤ ((3 : ℝ) ^ (-(1 / s))) ^ K * (M ^ (1 / s))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hMpow_pos]
    linarith
  exact le_trans hr_le (le_trans hlb hmin)

/-!
### Exact `λ`-Deformed Syracuse Density `taoDensityLam` and Gap-Free `reachesOneCount` Bridges
-/

/-- Exact `3 ^ (k - 1)` periodicity of `taoNext4 k` on `Fin (3 ^ (k - 1))`. -/
theorem taoNext4_iterate_period {k : ℕ} (hk : 1 ≤ k) (i : Fin (3 ^ (k - 1))) :
    ((taoNext4 k)^[3 ^ (k - 1)]) i = i := by
  have hpow1 : 3 * 3 ^ (k - 1) = 3 ^ k := three_mul_pow_sub_one hk
  have hiter_zmod : ∀ t : ℕ,
      ((3 * (((taoNext4 k)^[t]) i).val + 2 : ℕ) : ZMod (3 ^ k)) =
        (4 : ZMod (3 ^ k)) ^ t * ((3 * i.val + 2 : ℕ) : ZMod (3 ^ k)) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      set j := ((taoNext4 k)^[t]) i
      have hmod : 3 * next4 k j.val + 2 = (4 * (3 * j.val + 2)) % 3 ^ k :=
        three_mul_next4_add_two hk
      have hstep : ((3 * (taoNext4 k j).val + 2 : ℕ) : ZMod (3 ^ k)) =
          (4 : ZMod (3 ^ k)) * ((3 * j.val + 2 : ℕ) : ZMod (3 ^ k)) := by
        apply ZMod.val_injective
        have hlt : 3 * next4 k j.val + 2 < 3 ^ k := by have := next4_lt k j.val; omega
        have hcast : (4 : ZMod (3 ^ k)) * ((3 * j.val + 2 : ℕ) : ZMod (3 ^ k)) =
            ((4 * (3 * j.val + 2) : ℕ) : ZMod (3 ^ k)) := by push_cast; rfl
        dsimp only [taoNext4]
        rw [hcast, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ← hmod]
      rw [hstep, ih, pow_succ']
      ring
  have h4pow : (4 : ZMod (3 ^ k)) ^ (3 ^ (k - 1)) = 1 := by
    have h2 : (4 : ZMod (3 ^ k)) ^ (3 ^ (k - 1)) = (2 : ZMod (3 ^ k)) ^ (syrPeriod k) := by
      unfold syrPeriod
      rw [show (4 : ZMod (3 ^ k)) = (2 : ZMod (3 ^ k)) ^ 2 by norm_num, ← pow_mul]
    rw [h2]
    calc (2 : ZMod (3 ^ k)) ^ syrPeriod k
        = (2 : ZMod (3 ^ k)) ^ syrPeriod k * (inv2ModThreePow k) ^ syrPeriod k := by
          rw [inv2ModThreePow_pow_syrPeriod hk, mul_one]
      _ = ((2 : ZMod (3 ^ k)) * inv2ModThreePow k) ^ syrPeriod k := by rw [← mul_pow]
      _ = 1 := by rw [two_mul_inv2ModThreePow, one_pow]
  have hz := hiter_zmod (3 ^ (k - 1))
  rw [h4pow, one_mul] at hz
  have hv := congrArg ZMod.val hz
  rw [ZMod.val_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt (by have := (((taoNext4 k)^[3 ^ (k - 1)]) i).isLt; omega),
    Nat.mod_eq_of_lt (by have := i.isLt; omega)] at hv
  exact Fin.ext (by omega)

/-- Exact resolvent identity: for `1 < lam`, `k ≥ 1`, and any `f : Fin (3 ^ (k - 1)) → ℝ`,
`g := taoResolventLam lam k f` satisfies `g i - lam ^ (-2) * g (taoNext4 k i) = f i`. -/
theorem taoResolventLam_spec {lam : ℝ} (hlam : 1 < lam) {k : ℕ} (hk : 1 ≤ k)
    (f : Fin (3 ^ (k - 1)) → ℝ) (i : Fin (3 ^ (k - 1))) :
    taoResolventLam lam k f i - lam ^ (-2 : ℝ) * taoResolventLam lam k f (taoNext4 k i) = f i := by
  let P := 3 ^ (k - 1)
  have hP_pos : 0 < P := three_pow_pos_kt (k - 1)
  set q : ℝ := lam ^ (-2 : ℝ)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (lt_trans zero_lt_one hlam) _
  have hq_lt1 : q < 1 := by
    dsimp only [q]
    calc lam ^ (-2 : ℝ) < lam ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hlam (by norm_num)
      _ = 1 := Real.rpow_zero lam
  have hqP_lt1 : q ^ P < 1 := pow_lt_one₀ (le_of_lt hq_pos) hq_lt1 (ne_of_gt hP_pos)
  have hden_ne : 1 - q ^ P ≠ 0 := by linarith
  have hshift :
      q * ∑ r : Fin (3 ^ (k - 1)), q ^ r.val * f (((taoNext4 k)^[r.val]) (taoNext4 k i)) =
        (∑ r : Fin (3 ^ (k - 1)), q ^ r.val * f (((taoNext4 k)^[r.val]) i)) - (1 - q ^ P) * f i := by
    rw [Finset.mul_sum]
    have hrew1 :
        ∑ r : Fin (3 ^ (k - 1)), q * (q ^ r.val * f (((taoNext4 k)^[r.val]) (taoNext4 k i))) =
          ∑ r ∈ Finset.range P, q ^ (r + 1) * f (((taoNext4 k)^[r + 1]) i) := by
      rw [Fin.sum_univ_eq_sum_range (fun r => q * (q ^ r * f (((taoNext4 k)^[r]) (taoNext4 k i)))) P]
      apply Finset.sum_congr rfl; intro r _
      rw [pow_succ', ← Function.iterate_succ_apply (taoNext4 k) r i]; ring
    have hrew2 :
        ∑ r : Fin (3 ^ (k - 1)), q ^ r.val * f (((taoNext4 k)^[r.val]) i) =
          ∑ r ∈ Finset.range P, q ^ r * f (((taoNext4 k)^[r]) i) :=
      Fin.sum_univ_eq_sum_range (fun r => q ^ r * f (((taoNext4 k)^[r]) i)) P
    rw [hrew1, hrew2]
    have hP_eq : P = (P - 1) + 1 := by omega
    have hL : ∑ r ∈ Finset.range P, q ^ (r + 1) * f (((taoNext4 k)^[r + 1]) i) =
        (∑ r ∈ Finset.range (P - 1), q ^ (r + 1) * f (((taoNext4 k)^[r + 1]) i)) +
          q ^ P * f i := by
      conv_lhs => arg 1; rw [hP_eq]
      rw [Finset.sum_range_succ, ← hP_eq, taoNext4_iterate_period hk i]
    have hR : ∑ r ∈ Finset.range P, q ^ r * f (((taoNext4 k)^[r]) i) =
        f i + ∑ r ∈ Finset.range (P - 1), q ^ (r + 1) * f (((taoNext4 k)^[r + 1]) i) := by
      conv_lhs => arg 1; rw [hP_eq]
      rw [Finset.sum_range_succ', pow_zero, one_mul, Function.iterate_zero_apply, add_comm]
    rw [hL, hR]
    ring
  unfold taoResolventLam
  change (1 / (1 - q ^ P)) * (∑ r : Fin (3 ^ (k - 1)), q ^ r.val * f (((taoNext4 k)^[r.val]) i)) -
      q * ((1 / (1 - q ^ P)) * (∑ r : Fin (3 ^ (k - 1)), q ^ r.val * f (((taoNext4 k)^[r.val]) (taoNext4 k i)))) = f i
  have hfact :
      (1 / (1 - q ^ P)) * (∑ r : Fin (3 ^ (k - 1)), q ^ r.val * f (((taoNext4 k)^[r.val]) i)) -
        q * ((1 / (1 - q ^ P)) * (∑ r : Fin (3 ^ (k - 1)), q ^ r.val * f (((taoNext4 k)^[r.val]) (taoNext4 k i)))) =
      (1 / (1 - q ^ P)) *
        ((∑ r : Fin (3 ^ (k - 1)), q ^ r.val * f (((taoNext4 k)^[r.val]) i)) -
          q * (∑ r : Fin (3 ^ (k - 1)), q ^ r.val * f (((taoNext4 k)^[r.val]) (taoNext4 k i)))) := by ring
  rw [hfact, hshift]
  field_simp [hden_ne]
  ring

/-- Uniqueness of solutions to `g i - q * g (taoNext4 k i) = f i` for `0 < q < 1`. -/
private theorem taoResolventLam_unique {lam : ℝ} (hlam : 1 < lam) {k : ℕ} (hk : 1 ≤ k)
    {g₁ g₂ : Fin (3 ^ (k - 1)) → ℝ}
    (h : ∀ i, g₁ i - lam ^ (-2 : ℝ) * g₁ (taoNext4 k i) =
              g₂ i - lam ^ (-2 : ℝ) * g₂ (taoNext4 k i)) :
    g₁ = g₂ := by
  set q : ℝ := lam ^ (-2 : ℝ)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (lt_trans zero_lt_one hlam) _
  have hq_lt1 : q < 1 := by
    dsimp only [q]
    calc lam ^ (-2 : ℝ) < lam ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hlam (by norm_num)
      _ = 1 := Real.rpow_zero lam
  have hstep : ∀ i, g₁ i - g₂ i = q * (g₁ (taoNext4 k i) - g₂ (taoNext4 k i)) := by
    intro i; linarith [h i]
  have hiter : ∀ (t : ℕ) (i : Fin (3 ^ (k - 1))),
      g₁ i - g₂ i = q ^ t * (g₁ (((taoNext4 k)^[t]) i) - g₂ (((taoNext4 k)^[t]) i)) := by
    intro t
    induction t with
    | zero => intro i; simp
    | succ t ih =>
      intro i
      rw [hstep i, ih (taoNext4 k i), ← Function.iterate_succ_apply (taoNext4 k) t i, pow_succ']
      ring
  funext i
  have hp := hiter (3 ^ (k - 1)) i
  rw [taoNext4_iterate_period hk i] at hp
  have hqP_lt1 : q ^ (3 ^ (k - 1)) < 1 :=
    pow_lt_one₀ (le_of_lt hq_pos) hq_lt1 (ne_of_gt (three_pow_pos_kt (k - 1)))
  have hzero : (1 - q ^ (3 ^ (k - 1))) * (g₁ i - g₂ i) = 0 := by linarith
  have hne : 1 - q ^ (3 ^ (k - 1)) ≠ 0 := by linarith
  rcases mul_eq_zero.mp hzero with h1 | h2
  · exact absurd h1 hne
  · linarith

/-- Exact `λ`-deformed recurrence: for `1 < lam` and `2 ≤ k`,
`taoDensityLam lam k i = lam^(-2) * taoDensityLam lam k (taoNext4 k i) + taoBranchOpLam hk lam (taoDensityLam lam (k - 1)) i`. -/
theorem taoDensityLam_recurrence {lam : ℝ} (hlam : 1 < lam) {k : ℕ} (hk : 2 ≤ k)
    (i : Fin (3 ^ (k - 1))) :
    taoDensityLam lam k i =
      lam ^ (-2 : ℝ) * taoDensityLam lam k (taoNext4 k i) +
        taoBranchOpLam hk lam (fun r => taoDensityLam lam (k - 1) ⟨r.val, by
          have := r.isLt; rw [show k - 1 - 1 = k - 2 by omega]; exact this⟩) i := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hspec := taoResolventLam_spec hlam (by omega : 1 ≤ m + 2)
    (taoBranchOpLam (by omega : 2 ≤ m + 2) lam (taoDensityLam lam (m + 1))) i
  have hdef : taoDensityLam lam (m + 2) =
      taoResolventLam lam (m + 2)
        (taoBranchOpLam (by omega : 2 ≤ m + 2) lam (taoDensityLam lam (m + 1))) := rfl
  rw [← hdef] at hspec
  have hbr :
      taoBranchOpLam (by omega : 2 ≤ m + 2) lam (taoDensityLam lam (m + 1)) i =
      taoBranchOpLam hk lam (fun r => taoDensityLam lam (m + 2 - 1) ⟨r.val, by
        have := r.isLt; rw [show m + 2 - 1 - 1 = m + 2 - 2 by omega]; exact this⟩) i := rfl
  linarith

private theorem two_rpow_alpha_kt : (2 : ℝ) ^ (Real.log 3 / Real.log 2) = 3 := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [mul_div_cancel₀ _ hlog2, Real.exp_log (by norm_num)]

private theorem two_rpow_neg2_kt : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

private theorem two_rpow_alpha_sub2_kt : (2 : ℝ) ^ (Real.log 3 / Real.log 2 - 2) = 3 / 4 := by
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), two_rpow_alpha_kt]; norm_num

private theorem two_rpow_alpha_sub1_kt : (2 : ℝ) ^ (Real.log 3 / Real.log 2 - 1) = 3 / 2 := by
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), two_rpow_alpha_kt, Real.rpow_one]

/-- **Exact Specialization at `λ = 2`**: `taoDensityLam 2 k = taoDensity k` for every `k ≥ 1`. -/
theorem taoDensityLam_two_eq_taoDensity {k : ℕ} (hk : 1 ≤ k) :
    taoDensityLam 2 k = taoDensity k := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      funext i; rw [taoDensity_one]; rfl
    · have hk2 : 2 ≤ m + 1 := by omega
      have hih : taoDensityLam 2 m = taoDensity m := ih (by omega)
      apply taoResolventLam_unique (by norm_num : (1 : ℝ) < 2) (by omega : 1 ≤ m + 1)
      intro i
      have h1 := taoDensityLam_recurrence (by norm_num : (1 : ℝ) < 2) hk2 i
      have h2 := taoDensity_recurrence hk2 i
      have hbr :
          taoBranchOpLam hk2 2 (fun r => taoDensityLam 2 (m + 1 - 1) ⟨r.val, by
            have := r.isLt; rw [show m + 1 - 1 - 1 = m + 1 - 2 by omega]; exact this⟩) i =
          taoBranchOp hk2 (fun r => taoDensity (m + 1 - 1) ⟨r.val, by
            have := r.isLt; rw [show m + 1 - 1 - 1 = m + 1 - 2 by omega]; exact this⟩) i := by
        unfold taoBranchOpLam taoBranchOp
        rw [two_rpow_alpha_sub2_kt, two_rpow_alpha_sub1_kt]
        have hpt : ∀ (a : Fin (3 ^ (m + 1 - 1 - 1))),
            taoDensityLam 2 (m + 1 - 1) a = taoDensity (m + 1 - 1) a := by
          intro a
          have hm1 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
          have hpow_eq : 3 ^ (m + 1 - 1 - 1) = 3 ^ (m - 1) := by rw [hm1]
          let a' : Fin (3 ^ (m - 1)) := ⟨a.val, by have := a.isLt; omega⟩
          rw [taoDensityLam_congr hm1 a a' rfl, hih, ← taoDensity_congr hm1 a a' rfl]
        simp only [hpt]
      rw [two_rpow_neg2_kt] at h1 ⊢
      rw [hbr] at h1
      linarith

theorem taoDensityLam_pos {lam : ℝ} (hlam : 1 < lam) {k : ℕ} (hk : 1 ≤ k)
    (i : Fin (3 ^ (k - 1))) : 0 < taoDensityLam lam k i := by
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam
  have hw4 : 0 < lam ^ (-2 : ℝ) := Real.rpow_pos_of_pos hlam_pos _
  have hw1 : 0 < lam ^ (Real.log 3 / Real.log 2 - 2) := Real.rpow_pos_of_pos hlam_pos _
  have hw3 : 0 < lam ^ (Real.log 3 / Real.log 2 - 1) := Real.rpow_pos_of_pos hlam_pos _
  have hq_lt1 : lam ^ (-2 : ℝ) < 1 := by
    calc lam ^ (-2 : ℝ) < lam ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hlam (by norm_num)
      _ = 1 := Real.rpow_zero lam
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => change (0 : ℝ) < 1; norm_num
    | succ t =>
      have hk2 : 2 ≤ t + 2 := by omega
      have hih : ∀ r : Fin (3 ^ t), 0 < taoDensityLam lam (t + 1) r := ih (by omega)
      have hnn : ∀ j : Fin (3 ^ (t + 1)), 0 ≤ taoDensityLam lam (t + 2) j := by
        intro j
        have hpos_den : 0 < 1 - (lam ^ (-2 : ℝ)) ^ (3 ^ (t + 1)) := by
          have : (lam ^ (-2 : ℝ)) ^ (3 ^ (t + 1)) < 1 :=
            pow_lt_one₀ (le_of_lt hw4) hq_lt1 (ne_of_gt (three_pow_pos_kt _))
          linarith
        have hbr_nn : ∀ x : Fin (3 ^ (t + 1)),
            0 ≤ taoBranchOpLam hk2 lam (taoDensityLam lam (t + 1)) x := by
          intro x; unfold taoBranchOpLam
          have ha : 0 ≤ (if x.val % 3 = 0 then lam ^ (Real.log 3 / Real.log 2 - 2) *
              taoDensityLam lam (t + 1) ⟨r1 (t + 2) x.val, r1_lt (t + 2) x.val⟩ else 0) := by
            split_ifs
            · exact le_of_lt (mul_pos hw1 (hih ⟨r1 (t + 2) x.val, r1_lt (t + 2) x.val⟩))
            · exact le_rfl
          have hb : 0 ≤ (if x.val % 3 = 2 then lam ^ (Real.log 3 / Real.log 2 - 1) *
              taoDensityLam lam (t + 1) ⟨r3 (t + 2) x.val, r3_lt (t + 2) x.val⟩ else 0) := by
            split_ifs
            · exact le_of_lt (mul_pos hw3 (hih ⟨r3 (t + 2) x.val, r3_lt (t + 2) x.val⟩))
            · exact le_rfl
          linarith
        change 0 ≤ taoResolventLam lam (t + 2) (taoBranchOpLam hk2 lam (taoDensityLam lam (t + 1))) j
        unfold taoResolventLam
        apply mul_nonneg (one_div_nonneg.mpr (le_of_lt hpos_den))
        apply Finset.sum_nonneg; intro r _
        exact mul_nonneg (pow_nonneg (le_of_lt hw4) _) (hbr_nn _)
      have hbranch_pos : ∀ j : Fin (3 ^ (t + 1)),
          j.val % 3 = 0 ∨ j.val % 3 = 2 → 0 < taoDensityLam lam (t + 2) j := by
        intro j hj
        have hrec := taoDensityLam_recurrence hlam hk2 j
        have h1_nn : 0 ≤ lam ^ (-2 : ℝ) * taoDensityLam lam (t + 2) (taoNext4 (t + 2) j) :=
          mul_nonneg (le_of_lt hw4) (hnn _)
        unfold taoBranchOpLam at hrec
        rcases hj with h0 | h2
        · simp only [h0, ↓reduceIte, show ¬ ((0 : ℕ) = 2) by decide, add_zero] at hrec
          have hp := mul_pos hw1 (hih ⟨r1 (t + 2) j.val, r1_lt (t + 2) j.val⟩)
          have hrec' : taoDensityLam lam (t + 2) j =
              lam ^ (-2 : ℝ) * taoDensityLam lam (t + 2) (taoNext4 (t + 2) j) +
                lam ^ (Real.log 3 / Real.log 2 - 2) *
                  taoDensityLam lam (t + 1) ⟨r1 (t + 2) j.val, r1_lt (t + 2) j.val⟩ := hrec
          linarith
        · simp only [h2, show ¬ ((2 : ℕ) = 0) by decide, ↓reduceIte, zero_add] at hrec
          have hp := mul_pos hw3 (hih ⟨r3 (t + 2) j.val, r3_lt (t + 2) j.val⟩)
          have hrec' : taoDensityLam lam (t + 2) j =
              lam ^ (-2 : ℝ) * taoDensityLam lam (t + 2) (taoNext4 (t + 2) j) +
                lam ^ (Real.log 3 / Real.log 2 - 1) *
                  taoDensityLam lam (t + 1) ⟨r3 (t + 2) j.val, r3_lt (t + 2) j.val⟩ := hrec
          linarith
      have hcases : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · exact hbranch_pos i (Or.inl h0)
      · have hrec := taoDensityLam_recurrence hlam hk2 i
        unfold taoBranchOpLam at hrec
        simp only [h1, show ¬ ((1 : ℕ) = 0) by decide, show ¬ ((1 : ℕ) = 2) by decide,
          ↓reduceIte, add_zero] at hrec
        have hnext0 : (taoNext4 (t + 2) i).val % 3 = 0 :=
          next4_mod_three_of_mod_three_eq_one hk2 h1
        have hp := mul_pos hw4 (hbranch_pos (taoNext4 (t + 2) i) (Or.inl hnext0))
        linarith
      · exact hbranch_pos i (Or.inr h2)

theorem taoHaarFactor_two : taoHaarFactor 2 = 1 := by
  unfold taoHaarFactor
  rw [two_rpow_alpha_kt]
  norm_num

theorem taoHaarFactor_gt_one {lam : ℝ} (h1 : 1 < lam) (h2 : lam < 2) :
    1 < taoHaarFactor lam := by
  unfold taoHaarFactor
  have hden : 0 < 3 * (lam - 1) := by linarith
  rw [one_lt_div hden]
  set u : ℝ := lam / 2
  have hu0 : 0 < u := by dsimp only [u]; linarith
  have hu1 : u < 1 := by dsimp only [u]; linarith
  have hlam_eq : lam = 2 * u := by dsimp only [u]; ring
  have halpha_lt2 : Real.log 3 / Real.log 2 < 2 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [div_lt_iff₀ hlog2]
    have hpow : (3 : ℝ) < (2 : ℝ) ^ 2 := by norm_num
    have hlog := Real.log_lt_log (by norm_num) hpow
    rw [Real.log_pow] at hlog; push_cast at hlog; linarith
  have hu_gt : u ^ (2 : ℝ) < u ^ (Real.log 3 / Real.log 2) :=
    Real.rpow_lt_rpow_of_exponent_gt hu0 hu1 halpha_lt2
  have hu2_gt : 2 * u - 1 < u ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    nlinarith [sq_pos_of_ne_zero (show u - 1 ≠ 0 by linarith)]
  have hlam_rpow : lam ^ (Real.log 3 / Real.log 2) = 3 * u ^ (Real.log 3 / Real.log 2) := by
    rw [hlam_eq, Real.mul_rpow (by norm_num) (le_of_lt hu0), two_rpow_alpha_kt]
  rw [hlam_rpow]
  have : 3 * (lam - 1) = 3 * (2 * u - 1) := by rw [hlam_eq]
  linarith

/-- Exact Haar growth identity: `taoHaarAvg (taoDensityLam lam k) = (taoHaarFactor lam) ^ (k - 1)`. -/
theorem taoHaarAvg_taoDensityLam {lam : ℝ} (hlam : 1 < lam) {k : ℕ} (hk : 1 ≤ k) :
    taoHaarAvg (taoDensityLam lam k) = (taoHaarFactor lam) ^ (k - 1) := by
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      unfold taoHaarAvg taoDensityLam; simp
    · have hk2 : 2 ≤ m + 1 := by omega
      have hpow2 : 3 * 3 ^ (m + 1 - 2) = 3 ^ (m + 1 - 1) := three_mul_pow_sub_two hk2
      have hsum_rec := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin (3 ^ (m + 1 - 1))))) rfl
        (fun i _ => taoDensityLam_recurrence hlam hk2 i)
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_rec
      have hs1 : ∑ i : Fin (3 ^ (m + 1 - 1)), taoDensityLam lam (m + 1) (taoNext4 (m + 1) i) =
          ∑ i : Fin (3 ^ (m + 1 - 1)), taoDensityLam lam (m + 1) i :=
        Fintype.sum_bijective (taoNext4 (m + 1)) (next4_bijective (by omega : 1 ≤ m + 1)) _ _ (fun _ => rfl)
      have hs_br :
          ∑ i : Fin (3 ^ (m + 1 - 1)),
              taoBranchOpLam hk2 lam (fun r => taoDensityLam lam m ⟨r.val, by
                have := r.isLt; rw [show m - 1 = m + 1 - 2 by omega]; exact this⟩) i =
            (lam ^ (Real.log 3 / Real.log 2 - 2) + lam ^ (Real.log 3 / Real.log 2 - 1)) *
              ∑ r : Fin (3 ^ (m - 1)), taoDensityLam lam m r := by
        unfold taoBranchOpLam
        rw [Finset.sum_add_distrib]
        have hsum_r1 :
            ∑ i : Fin (3 ^ (m + 1 - 1)),
                (if i.val % 3 = 0 then
                  lam ^ (Real.log 3 / Real.log 2 - 2) *
                    taoDensityLam lam m ⟨r1 (m + 1) i.val, by
                      have := r1_lt (m + 1) i.val; rw [show m - 1 = m + 1 - 2 by omega]; exact this⟩
                else 0) =
              lam ^ (Real.log 3 / Real.log 2 - 2) * ∑ r : Fin (3 ^ (m - 1)), taoDensityLam lam m r := by
          rw [← Equiv.sum_comp (mod3Equiv hk2), Fintype.sum_prod_type]
          have hstrip :
              ∑ q : Fin (3 ^ (m + 1 - 2)), ∑ s : Fin 3,
                  (if (mod3Equiv hk2 (q, s)).val % 3 = 0 then
                    lam ^ (Real.log 3 / Real.log 2 - 2) *
                      taoDensityLam lam m ⟨r1 (m + 1) (mod3Equiv hk2 (q, s)).val, by
                        have := r1_lt (m + 1) (mod3Equiv hk2 (q, s)).val
                        rw [show m - 1 = m + 1 - 2 by omega]; exact this⟩
                  else 0) =
                lam ^ (Real.log 3 / Real.log 2 - 2) *
                  ∑ q : Fin (3 ^ (m + 1 - 2)),
                    taoDensityLam lam m ⟨(taoR1Equiv (m + 1) q).val, by
                      have := (taoR1Equiv (m + 1) q).isLt
                      rw [show m - 1 = m + 1 - 2 by omega]; exact this⟩ := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro q _
            rw [Fin.sum_univ_three]
            dsimp only [mod3Equiv, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, Fin.val_two]
            have h0 : (3 * q.val) % 3 = 0 := by omega
            have h1 : ¬ ((3 * q.val + 1) % 3 = 0) := by omega
            have h2 : ¬ ((3 * q.val + 2) % 3 = 0) := by omega
            simp only [add_zero, h0, h1, h2, ↓reduceIte]
            rfl
          rw [hstrip]
          congr 1
          rw [← Equiv.sum_comp (taoR1Equiv (m + 1)).symm]
          simp only [Equiv.apply_symm_apply]
          exact Fintype.sum_equiv (finCongr (by rw [show m + 1 - 2 = m - 1 by omega])) _ _ (fun _ => rfl)
        have hsum_r3 :
            ∑ i : Fin (3 ^ (m + 1 - 1)),
                (if i.val % 3 = 2 then
                  lam ^ (Real.log 3 / Real.log 2 - 1) *
                    taoDensityLam lam m ⟨r3 (m + 1) i.val, by
                      have := r3_lt (m + 1) i.val; rw [show m - 1 = m + 1 - 2 by omega]; exact this⟩
                else 0) =
              lam ^ (Real.log 3 / Real.log 2 - 1) * ∑ r : Fin (3 ^ (m - 1)), taoDensityLam lam m r := by
          rw [← Equiv.sum_comp (mod3Equiv hk2), Fintype.sum_prod_type]
          have hstrip :
              ∑ q : Fin (3 ^ (m + 1 - 2)), ∑ s : Fin 3,
                  (if (mod3Equiv hk2 (q, s)).val % 3 = 2 then
                    lam ^ (Real.log 3 / Real.log 2 - 1) *
                      taoDensityLam lam m ⟨r3 (m + 1) (mod3Equiv hk2 (q, s)).val, by
                        have := r3_lt (m + 1) (mod3Equiv hk2 (q, s)).val
                        rw [show m - 1 = m + 1 - 2 by omega]; exact this⟩
                  else 0) =
                lam ^ (Real.log 3 / Real.log 2 - 1) *
                  ∑ q : Fin (3 ^ (m + 1 - 2)),
                    taoDensityLam lam m ⟨(taoR3Equiv (m + 1) q).val, by
                      have := (taoR3Equiv (m + 1) q).isLt
                      rw [show m - 1 = m + 1 - 2 by omega]; exact this⟩ := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro q _
            rw [Fin.sum_univ_three]
            dsimp only [mod3Equiv, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, Fin.val_two]
            have h0 : ¬ ((3 * q.val) % 3 = 2) := by omega
            have h1 : ¬ ((3 * q.val + 1) % 3 = 2) := by omega
            have h2 : (3 * q.val + 2) % 3 = 2 := by omega
            simp only [add_zero, h0, h1, h2, ↓reduceIte, zero_add]
            rfl
          rw [hstrip]
          congr 1
          rw [← Equiv.sum_comp (taoR3Equiv (m + 1)).symm]
          simp only [Equiv.apply_symm_apply]
          exact Fintype.sum_equiv (finCongr (by rw [show m + 1 - 2 = m - 1 by omega])) _ _ (fun _ => rfl)
        rw [hsum_r1, hsum_r3]; ring
      have hfn_m :
          (fun r : Fin (3 ^ (m + 1 - 2)) => taoDensityLam lam (m + 1 - 1) ⟨r.val, by
            have := r.isLt; rw [show m + 1 - 1 - 1 = m + 1 - 2 by omega]; exact this⟩) =
          (fun r : Fin (3 ^ (m + 1 - 2)) => taoDensityLam lam m ⟨r.val, by
            have := r.isLt; rw [show m - 1 = m + 1 - 2 by omega]; exact this⟩) := by
        funext r; exact taoDensityLam_congr (Nat.add_sub_cancel m 1) _ _ rfl
      rw [hfn_m, hs1, hs_br] at hsum_rec
      have hfactor_eq :
          (lam ^ (Real.log 3 / Real.log 2 - 2) + lam ^ (Real.log 3 / Real.log 2 - 1)) /
            (3 * (1 - lam ^ (-2 : ℝ))) = taoHaarFactor lam := by
        unfold taoHaarFactor
        rw [Real.rpow_sub hlam_pos, Real.rpow_sub hlam_pos, Real.rpow_one, Real.rpow_two,
          Real.rpow_neg (le_of_lt hlam_pos), Real.rpow_two]
        have hne1 : lam ≠ 0 := ne_of_gt hlam_pos
        have hne2 : lam - 1 ≠ 0 := by linarith
        have hne3 : lam + 1 ≠ 0 := by linarith
        have h1 : 1 - (lam ^ 2)⁻¹ = (lam ^ 2 - 1) / lam ^ 2 := by
          field_simp [hne1]
        have h2 : lam ^ (Real.log 3 / Real.log 2) / lam ^ 2 + lam ^ (Real.log 3 / Real.log 2) / lam =
            lam ^ (Real.log 3 / Real.log 2) * (lam + 1) / lam ^ 2 := by
          field_simp [hne1]; ring
        have hfac : lam ^ 2 - 1 = (lam - 1) * (lam + 1) := by ring
        rw [h1, h2, hfac]
        field_simp [hne1, hne2, hne3]
      have hden_pos : 0 < 1 - lam ^ (-2 : ℝ) := by
        have : lam ^ (-2 : ℝ) < 1 := by
          calc lam ^ (-2 : ℝ) < lam ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hlam (by norm_num)
            _ = 1 := Real.rpow_zero lam
        linarith
      have hpowR : ((3 ^ (m + 1 - 1) : ℕ) : ℝ) = 3 * ((3 ^ (m - 1) : ℕ) : ℝ) := by
        have : 3 ^ (m + 1 - 1) = 3 * 3 ^ (m - 1) := by
          rw [show m + 1 - 2 = m - 1 by omega] at hpow2; exact hpow2.symm
        exact_mod_cast this
      have hih := ih (by omega)
      unfold taoHaarAvg at hih ⊢
      have h3ne : ((3 ^ (m - 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (three_pow_pos_kt _))
      have hsum_m : ∑ r : Fin (3 ^ (m - 1)), taoDensityLam lam m r =
          ((3 ^ (m - 1) : ℕ) : ℝ) * (taoHaarFactor lam) ^ (m - 1) := by
        have := congrArg (((3 ^ (m - 1) : ℕ) : ℝ) * ·) hih
        field_simp [h3ne] at this ⊢
        linarith
      have hsum_m1 :
          (1 - lam ^ (-2 : ℝ)) * ∑ i : Fin (3 ^ (m + 1 - 1)), taoDensityLam lam (m + 1) i =
            (lam ^ (Real.log 3 / Real.log 2 - 2) + lam ^ (Real.log 3 / Real.log 2 - 1)) *
              (((3 ^ (m - 1) : ℕ) : ℝ) * (taoHaarFactor lam) ^ (m - 1)) := by
        rw [← hsum_m]; linarith
      have hsub_eq : m + 1 - 1 = (m - 1) + 1 := by omega
      rw [hpowR]
      conv_rhs => rw [hsub_eq, pow_succ']
      have hden_ne : 1 - lam ^ (-2 : ℝ) ≠ 0 := ne_of_gt hden_pos
      have hsum_sol :
          ∑ i : Fin (3 ^ (m + 1 - 1)), taoDensityLam lam (m + 1) i =
            ((lam ^ (Real.log 3 / Real.log 2 - 2) + lam ^ (Real.log 3 / Real.log 2 - 1)) /
              (1 - lam ^ (-2 : ℝ))) * (((3 ^ (m - 1) : ℕ) : ℝ) * (taoHaarFactor lam) ^ (m - 1)) := by
        rw [div_mul_eq_mul_div, eq_div_iff hden_ne]; linarith
      rw [hsum_sol, ← hfactor_eq]
      field_simp [h3ne, hden_ne]

theorem taoNormDensityLam_two_eq_taoDensity {k : ℕ} (hk : 1 ≤ k) :
    taoNormDensityLam 2 k = taoDensity k := by
  funext i
  unfold taoNormDensityLam
  rw [taoDensityLam_two_eq_taoDensity hk, taoHaarFactor_two, one_pow, div_one]

theorem taoNormDensityLam_pos {lam : ℝ} (hlam : 1 < lam) {k : ℕ} (hk : 1 ≤ k)
    (i : Fin (3 ^ (k - 1))) : 0 < taoNormDensityLam lam k i := by
  unfold taoNormDensityLam
  have hfac_pos : 0 < taoHaarFactor lam := by
    unfold taoHaarFactor
    have h1 : 0 < lam ^ (Real.log 3 / Real.log 2) := Real.rpow_pos_of_pos (lt_trans zero_lt_one hlam) _
    have h2 : 0 < 3 * (lam - 1) := by linarith
    positivity
  exact div_pos (taoDensityLam_pos hlam hk i) (pow_pos hfac_pos _)

/-- **4-Line `taoDensityLam` Sub-Eigenvector Bridge to `taoMinOpLam` (Zero Flat-Plateau Gap!)**:
for ANY `1 < lam` and ANY `K ≥ 2`, if `∀ i, 1 ≤ taoDensityLam lam K i`, then
`c i := ∑_{j=0}^{K-2} taoDensityLam lam (j + 2) (i % 3^(j+1))` is a strictly positive
sub-eigenvector of `taoMinOpLam hK lam` at exact eigenvalue `1` (`c ≤ taoMinOpLam hK lam c`)! -/
theorem taoDensityLam_minOpLam_subeig {lam : ℝ} (hlam : 1 < lam) {K : ℕ} (hK : 2 ≤ K)
    (hge : ∀ i : Fin (3 ^ (K - 1)), 1 ≤ taoDensityLam lam K i) :
    ∃ c : Fin (3 ^ (K - 1)) → ℝ,
      (∀ i, 0 < c i) ∧ ∀ i, c i ≤ taoMinOpLam hK lam c i := by
  let F : Fin (3 ^ (K - 2)) → ℝ := fun r =>
    ∑ j ∈ Finset.range (K - 1),
      taoDensityLam lam (j + 1) ⟨r.val % 3 ^ j, Nat.mod_lt _ (three_pow_pos_kt j)⟩
  let c : Fin (3 ^ (K - 1)) → ℝ := fun i =>
    ∑ j ∈ Finset.range (K - 1),
      taoDensityLam lam (j + 2) ⟨i.val % 3 ^ (j + 1), Nat.mod_lt _ (three_pow_pos_kt _)⟩
  have hc_pos : ∀ i, 0 < c i := by
    intro i; dsimp only [c]
    apply Finset.sum_pos
    · intro j _; exact taoDensityLam_pos hlam (by omega) _
    · exact ⟨0, Finset.mem_range.mpr (by omega)⟩
  -- Step 1: `c i = lam^(-2) * c (taoNext4 K i) + taoBranchOpLam hK lam F i`.
  have hc_rec : ∀ i : Fin (3 ^ (K - 1)),
      c i = lam ^ (-2 : ℝ) * c (taoNext4 K i) + taoBranchOpLam hK lam F i := by
    intro i
    have hbr_F :
        taoBranchOpLam hK lam F i =
          ∑ j ∈ Finset.range (K - 1),
            taoBranchOpLam hK lam (fun r => taoDensityLam lam (j + 1)
              ⟨r.val % 3 ^ j, Nat.mod_lt _ (three_pow_pos_kt j)⟩) i := by
      unfold taoBranchOpLam; dsimp only [F]
      have hcases : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · simp only [h0, ↓reduceIte, show ¬ ((0 : ℕ) = 2) by decide, add_zero, Finset.mul_sum]
      · simp only [h1, show ¬ ((1 : ℕ) = 0) by decide, show ¬ ((1 : ℕ) = 2) by decide,
          ↓reduceIte, add_zero, Finset.sum_const_zero]
      · simp only [h2, show ¬ ((2 : ℕ) = 0) by decide, ↓reduceIte, zero_add, Finset.mul_sum]
    rw [hbr_F]
    dsimp only [c]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hj_lt : j < K - 1 := Finset.mem_range.mp hj
    let x : Fin (3 ^ (j + 2 - 1)) := ⟨i.val % 3 ^ (j + 1), Nat.mod_lt _ (three_pow_pos_kt _)⟩
    have hrec := taoDensityLam_recurrence hlam (by omega : 2 ≤ j + 2) x
    have hnext_eq :
        (⟨(taoNext4 K i).val % 3 ^ (j + 1), Nat.mod_lt _ (three_pow_pos_kt _)⟩ :
          Fin (3 ^ (j + 2 - 1))) = taoNext4 (j + 2) x := by
      ext; exact taoNext4_mod_compat (j := j + 2) (K := K) (by omega) (by omega) i
    have h3dvd : 3 ∣ 3 ^ (j + 1) := dvd_pow_self 3 (by omega)
    have hmod3 : x.val % 3 = i.val % 3 := Nat.mod_mod_of_dvd i.val h3dvd
    have hr1_eq : r1 K i.val % 3 ^ j = r1 (j + 2) x.val :=
      r1_mod_compat (j := j + 2) (K := K) (by omega) (by omega) i
    have hr3_eq : r3 K i.val % 3 ^ j = r3 (j + 2) x.val :=
      r3_mod_compat (j := j + 2) (K := K) (by omega) (by omega) i
    have hbr_eq :
        taoBranchOpLam (by omega : 2 ≤ j + 2) lam (fun r => taoDensityLam lam (j + 1)
          ⟨r.val, by have := r.isLt; rw [show j + 1 - 1 = j + 2 - 2 by omega]; exact this⟩) x =
        taoBranchOpLam hK lam (fun r => taoDensityLam lam (j + 1)
          ⟨r.val % 3 ^ j, Nat.mod_lt _ (three_pow_pos_kt j)⟩) i := by
      unfold taoBranchOpLam
      simp only [hmod3]
      congr 1
      · split_ifs
        · congr 2; ext; exact hr1_eq.symm
        · rfl
      · split_ifs
        · congr 2; ext; exact hr3_eq.symm
        · rfl
    rw [hnext_eq, ← hbr_eq]
    exact hrec
  -- Step 2: `F (i % 3^(K-2)) ≤ c i` for every `i : Fin (3^(K-1))`.
  have hF_le_c : ∀ i : Fin (3 ^ (K - 1)),
      F ⟨i.val % 3 ^ (K - 2), Nat.mod_lt _ (three_pow_pos_kt _)⟩ ≤ c i := by
    intro i
    dsimp only [F, c]
    have hK1 : K - 1 = (K - 2) + 1 := by omega
    conv_lhs => arg 1; rw [hK1]
    rw [Finset.sum_range_succ']
    conv_rhs => arg 1; rw [hK1]
    rw [Finset.sum_range_succ]
    have h1_eq : taoDensityLam lam 1 ⟨i.val % 3 ^ (K - 2) % 3 ^ 0, Nat.mod_lt _ (by decide)⟩ = 1 := rfl
    have hK_eq :
        taoDensityLam lam (K - 2 + 2)
          ⟨i.val % 3 ^ (K - 2 + 1), Nat.mod_lt _ (three_pow_pos_kt _)⟩ =
        taoDensityLam lam K i := by
      have hsub : K - 2 + 2 = K := by omega
      have hcast : ∀ (n : ℕ) (hn : n = K) (a : ℕ) (ha : a < 3 ^ (n - 1)),
          a = i.val → taoDensityLam lam n ⟨a, ha⟩ = taoDensityLam lam K i := by
        intro n hn a ha hab; subst hn; exact congrArg (taoDensityLam lam n) (Fin.ext hab)
      exact hcast (K - 2 + 2) hsub (i.val % 3 ^ (K - 2 + 1)) _
        (by rw [show K - 2 + 1 = K - 1 by omega]; exact Nat.mod_eq_of_lt i.isLt)
    have hmid_eq :
        ∑ x ∈ Finset.range (K - 2),
            taoDensityLam lam (x + 1 + 1)
              ⟨i.val % 3 ^ (K - 2) % 3 ^ (x + 1), Nat.mod_lt _ (three_pow_pos_kt _)⟩ =
          ∑ x ∈ Finset.range (K - 2),
            taoDensityLam lam (x + 2)
              ⟨i.val % 3 ^ (x + 1), Nat.mod_lt _ (three_pow_pos_kt _)⟩ := by
      apply Finset.sum_congr rfl; intro x hx
      have hx_le : x + 1 ≤ K - 2 := by have := Finset.mem_range.mp hx; omega
      congr 1; ext
      exact Nat.mod_mod_of_dvd i.val (Nat.pow_dvd_pow 3 hx_le)
    rw [h1_eq, hK_eq, hmid_eq]
    linarith [hge i]
  -- Step 3: `F r ≤ liftMin3 hK c r` for every `r : Fin (3 ^ (K - 2))`.
  have hF_le_min : ∀ r : Fin (3 ^ (K - 2)), F r ≤ liftMin3 hK c r := by
    intro r
    have hpow : 3 * 3 ^ (K - 2) = 3 ^ (K - 1) := three_mul_pow_sub_two hK
    have h0 : F r ≤ c ⟨r.val, by have := r.isLt; omega⟩ := by
      have h := hF_le_c ⟨r.val, by have := r.isLt; omega⟩
      have heq : (⟨r.val % 3 ^ (K - 2), Nat.mod_lt _ (three_pow_pos_kt _)⟩ : Fin (3 ^ (K - 2))) = r :=
        Fin.ext (Nat.mod_eq_of_lt r.isLt)
      rwa [heq] at h
    have h1 : F r ≤ c ⟨r.val + 3 ^ (K - 2), by have := r.isLt; omega⟩ := by
      have h := hF_le_c ⟨r.val + 3 ^ (K - 2), by have := r.isLt; omega⟩
      have heq : (⟨(r.val + 3 ^ (K - 2)) % 3 ^ (K - 2), Nat.mod_lt _ (three_pow_pos_kt _)⟩ :
          Fin (3 ^ (K - 2))) = r := by
        ext; dsimp only; rw [Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
      rwa [heq] at h
    have h2 : F r ≤ c ⟨r.val + 2 * 3 ^ (K - 2), by have := r.isLt; omega⟩ := by
      have h := hF_le_c ⟨r.val + 2 * 3 ^ (K - 2), by have := r.isLt; omega⟩
      have heq : (⟨(r.val + 2 * 3 ^ (K - 2)) % 3 ^ (K - 2), Nat.mod_lt _ (three_pow_pos_kt _)⟩ :
          Fin (3 ^ (K - 2))) = r := by
        ext; dsimp only; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
      rwa [heq] at h
    unfold liftMin3
    exact le_min h0 (le_min h1 h2)
  refine ⟨c, hc_pos, fun i => ?_⟩
  rw [hc_rec i]
  unfold taoBranchOpLam taoMinOpLam
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam
  have hw1 : 0 ≤ lam ^ (Real.log 3 / Real.log 2 - 2) := le_of_lt (Real.rpow_pos_of_pos hlam_pos _)
  have hw3 : 0 ≤ lam ^ (Real.log 3 / Real.log 2 - 1) := le_of_lt (Real.rpow_pos_of_pos hlam_pos _)
  have h1 :
      (if i.val % 3 = 0 then lam ^ (Real.log 3 / Real.log 2 - 2) * F ⟨r1 K i.val, r1_lt K i.val⟩ else 0) ≤
      (if i.val % 3 = 0 then lam ^ (Real.log 3 / Real.log 2 - 2) * liftMin3 hK c ⟨r1 K i.val, r1_lt K i.val⟩ else 0) := by
    split_ifs
    · exact mul_le_mul_of_nonneg_left (hF_le_min _) hw1
    · exact le_rfl
  have h3 :
      (if i.val % 3 = 2 then lam ^ (Real.log 3 / Real.log 2 - 1) * F ⟨r3 K i.val, r3_lt K i.val⟩ else 0) ≤
      (if i.val % 3 = 2 then lam ^ (Real.log 3 / Real.log 2 - 1) * liftMin3 hK c ⟨r3 K i.val, r3_lt K i.val⟩ else 0) := by
    split_ifs
    · exact mul_le_mul_of_nonneg_left (hF_le_min _) hw3
    · exact le_rfl
  linarith

/-- Direct Engine-B bridge from any positive `taoMinOpLam` sub-eigenvector to `reachesOneCount`. -/
theorem reachesOneCount_lower_bound_of_taoMinOpLam_subeig {K : ℕ} (hK : 2 ≤ K) {lam : ℝ}
    (hlam1 : 1 ≤ lam) (hlam2 : lam ≤ 2)
    (c : Fin (3 ^ (K - 1)) → ℝ) (hc_pos : ∀ i, 0 < c i)
    (hsub : ∀ i, c i ≤ taoMinOpLam hK lam c i) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      C * (X : ℝ) ^ (Real.log lam / Real.log 2) ≤ (reachesOneCount X : ℝ) := by
  have h3k1_ge3 : 3 ≤ 3 ^ (K - 1) := by
    calc 3 = 3 ^ 1 := by decide
      _ ≤ 3 ^ (K - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h3k_ge9 : 9 ≤ 3 ^ K := by
    calc 9 = 3 ^ 2 := by decide
      _ ≤ 3 ^ K := Nat.pow_le_pow_right (by decide) hK
  have hne : (Finset.univ : Finset (Fin (3 ^ (K - 1)))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let C_max : ℝ := Finset.univ.sup' hne c
  have hc_le : ∀ i, c i ≤ C_max := fun i => Finset.le_sup' c (Finset.mem_univ i)
  have hC_max_pos : 0 < C_max := lt_of_lt_of_le (hc_pos ⟨0, by omega⟩) (hc_le ⟨0, by omega⟩)
  have hthm21 := krasikov_lagarias_thm21 hK hlam1 hlam2 hC_max_pos c hc_le hsub
  set γ : ℝ := Real.log lam / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hγ_le1 : γ ≤ 1 := (div_le_one hlog2).mpr
    (Real.log_le_log (lt_of_lt_of_le zero_lt_one hlam1) hlam2)
  let i2 : Fin (3 ^ (K - 1)) := ⟨2, by omega⟩
  have hci2_pos : 0 < c i2 := hc_pos i2
  set C : ℝ := min (1 / 8) ((1 / (4 * C_max)) * c i2 / 8)
  have hC_pos : 0 < C := lt_min (by norm_num) (by positivity)
  refine ⟨C, hC_pos, fun X hX => ?_⟩
  by_cases hX8 : 8 ≤ X
  · have h8_reach : ReachesOne 8 := by simpa using reachesOne_pow_two 3
    have hX_ge8 : (8 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX8
    set y : ℝ := Real.log ((X : ℝ) / 8) / Real.log 2
    have hy_nn : 0 ≤ y := by
      have hge1 : (1 : ℝ) ≤ (X : ℝ) / 8 := (one_le_div (by norm_num)).mpr hX_ge8
      exact div_nonneg (Real.log_nonneg hge1) (le_of_lt hlog2)
    have hphi := hthm21 i2 y hy_nn
    have h8_mem : 8 ∈ convergentClass K 2 := ⟨by decide, Nat.mod_eq_of_lt (by omega), h8_reach⟩
    have hphi_le : (phiK K 2 y : ℝ) ≤ (piStar 8 ((2 : ℝ) ^ y * (8 : ℝ)) : ℝ) :=
      Nat.cast_le.mpr (phiK_le_piStar h8_mem y)
    have h2y_eq : (2 : ℝ) ^ y = (X : ℝ) / 8 := by
      dsimp only [y]
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        mul_div_cancel₀ _ (ne_of_gt hlog2), Real.exp_log (by linarith)]
    have h82y : (2 : ℝ) ^ y * (8 : ℝ) = (X : ℝ) := by rw [h2y_eq]; ring
    rw [h82y] at hphi_le
    have hpi_le : (piStar 8 (X : ℝ) : ℝ) ≤ (reachesOneCount X : ℝ) :=
      Nat.cast_le.mpr (piStar_le_reachesOneCount h8_reach)
    have hlamy : lam ^ y = ((X : ℝ) / 8) ^ γ := by
      have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
      dsimp only [y, γ]
      rw [Real.rpow_def_of_pos hlam_pos, Real.rpow_def_of_pos (by linarith : 0 < (X : ℝ) / 8)]
      congr 1; ring
    rw [hlamy] at hphi
    have h8γ : (8 : ℝ) ^ γ ≤ 8 := by
      calc (8 : ℝ) ^ γ ≤ (8 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ_le1
        _ = 8 := Real.rpow_one 8
    have hdiv_rpow : (X : ℝ) ^ γ / 8 ≤ ((X : ℝ) / 8) ^ γ := by
      rw [Real.div_rpow (Nat.cast_nonneg X) (by norm_num : (0 : ℝ) ≤ 8)]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg X) _)
        (Real.rpow_pos_of_pos (by norm_num) _) h8γ
    have hstep1 : C * (X : ℝ) ^ γ ≤ (1 / (4 * C_max)) * c i2 * ((X : ℝ) ^ γ / 8) := by
      have hmul := mul_le_mul_of_nonneg_right (min_le_right _ _ : C ≤ _)
        (Real.rpow_nonneg (Nat.cast_nonneg X) γ)
      linarith
    have hstep2 : (1 / (4 * C_max)) * c i2 * ((X : ℝ) ^ γ / 8) ≤
        (1 / (4 * C_max)) * c i2 * ((X : ℝ) / 8) ^ γ :=
      mul_le_mul_of_nonneg_left hdiv_rpow (by positivity)
    exact le_trans hstep1 (le_trans hstep2 (le_trans hphi (le_trans hphi_le hpi_le)))
  · have hcnt1 : (1 : ℝ) ≤ (reachesOneCount X : ℝ) := by exact_mod_cast reachesOneCount_pos hX
    have hXrpow : (X : ℝ) ^ γ ≤ 7 := by
      calc (X : ℝ) ^ γ ≤ (X : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) hγ_le1
        _ = (X : ℝ) := Real.rpow_one _
        _ ≤ 7 := by exact_mod_cast (by omega : X ≤ 7)
    have hprod : C * (X : ℝ) ^ γ ≤ 7 / 8 := by
      calc C * (X : ℝ) ^ γ ≤ (1 / 8) * (X : ℝ) ^ γ :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg X) _)
        _ ≤ (1 / 8) * 7 := by linarith
        _ = 7 / 8 := by ring
    linarith

/-- Direct `reachesOneCount` lower bound whenever `1 ≤ taoDensityLam lam K` everywhere (`1 < lam ≤ 2`). -/
theorem reachesOneCount_lower_bound_of_taoDensityLam_ge_one {lam : ℝ}
    (hlam1 : 1 < lam) (hlam2 : lam ≤ 2) {K : ℕ} (hK : 2 ≤ K)
    (hge : ∀ i : Fin (3 ^ (K - 1)), 1 ≤ taoDensityLam lam K i) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      C * (X : ℝ) ^ (Real.log lam / Real.log 2) ≤ (reachesOneCount X : ℝ) := by
  obtain ⟨c, hc_pos, hsub⟩ := taoDensityLam_minOpLam_subeig hlam1 hK hge
  exact reachesOneCount_lower_bound_of_taoMinOpLam_subeig hK (le_of_lt hlam1) hlam2 c hc_pos hsub

private theorem reachesOneCount_all_eps_of_taoDensityLam_ge_one
    (h : ∃ lam₀ : ℝ, 1 ≤ lam₀ ∧ lam₀ < 2 ∧ ∀ lam : ℝ, lam₀ < lam → lam < 2 →
      ∃ K : ℕ, 2 ≤ K ∧ ∀ i : Fin (3 ^ (K - 1)), 1 ≤ taoDensityLam lam K i) :
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X →
      c * (X : ℝ) ^ (1 - ε) ≤ (reachesOneCount X : ℝ) := by
  rcases h with ⟨lam₀, hlam₀1, hlam₀2, hlam⟩
  intro ε hε
  by_cases hε1 : 1 ≤ ε
  · refine ⟨1, by norm_num, fun X hX => ?_⟩
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have hpow : (X : ℝ) ^ (1 - ε) ≤ 1 := by
      calc (X : ℝ) ^ (1 - ε) ≤ (X : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
        _ = 1 := Real.rpow_zero _
    have hcnt : (1 : ℝ) ≤ (reachesOneCount X : ℝ) := by exact_mod_cast reachesOneCount_pos hX
    linarith
  · push Not at hε1
    have h2eps_lt2 : (2 : ℝ) ^ (1 - ε) < 2 := by
      calc (2 : ℝ) ^ (1 - ε) < (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith)
        _ = 2 := Real.rpow_one 2
    set lo : ℝ := max lam₀ ((2 : ℝ) ^ (1 - ε))
    have hlo_lt2 : lo < 2 := max_lt hlam₀2 h2eps_lt2
    set lam : ℝ := (lo + 2) / 2
    have hlam_gt_lo : lo < lam := by dsimp only [lam]; linarith
    have hlam_lt2 : lam < 2 := by dsimp only [lam]; linarith
    have hlam_gt0 : lam₀ < lam := lt_of_le_of_lt (le_max_left _ _) hlam_gt_lo
    have hlam1 : 1 < lam := lt_of_le_of_lt hlam₀1 hlam_gt0
    have hlam_ge_2eps : (2 : ℝ) ^ (1 - ε) ≤ lam :=
      le_of_lt (lt_of_le_of_lt (le_max_right _ _) hlam_gt_lo)
    obtain ⟨K, hK2, hge⟩ := hlam lam hlam_gt0 hlam_lt2
    obtain ⟨C, hC_pos, hbound⟩ :=
      reachesOneCount_lower_bound_of_taoDensityLam_ge_one hlam1 (le_of_lt hlam_lt2) hK2 hge
    have hexp_le : 1 - ε ≤ Real.log lam / Real.log 2 := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [le_div_iff₀ hlog2]
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hlam_ge_2eps
      rwa [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
    refine ⟨C, hC_pos, fun X hX => ?_⟩
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have hpow := Real.rpow_le_rpow_of_exponent_le hX1 hexp_le
    exact le_trans (mul_le_mul_of_nonneg_left hpow (le_of_lt hC_pos)) (hbound X hX)

/-- **Theorem 2.1(4a) — Unconditional Almost-Linear `reachesOneCount` Bridge from Sub-Exponential
Lower Bound on Normalized `λ`-Deformed Tao Density** (`taoNormDensityLam lam`, matching
`taoDensity` at `λ = 2`): zero flat-plateau gap! -/
theorem reachesOneCount_almost_linear_of_taoDensity_subexp
    (hsub : ∃ lam₀ : ℝ, 1 ≤ lam₀ ∧ lam₀ < 2 ∧
      ∀ lam : ℝ, lam₀ < lam → lam < 2 →
        ∀ r : ℝ, 0 < r → r < 1 → ∀ K₀ : ℕ,
          ∃ K : ℕ, K₀ ≤ K ∧ 2 ≤ K ∧ ∀ i : Fin (3 ^ (K - 1)), r ^ K ≤ taoNormDensityLam lam K i) :
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X →
      c * (X : ℝ) ^ (1 - ε) ≤ (reachesOneCount X : ℝ) := by
  rcases hsub with ⟨lam₀, hlam₀1, hlam₀2, hall⟩
  apply reachesOneCount_all_eps_of_taoDensityLam_ge_one
  refine ⟨lam₀, hlam₀1, hlam₀2, fun lam hgt hlt => ?_⟩
  have hlam1 : 1 < lam := lt_of_le_of_lt hlam₀1 hgt
  set μ : ℝ := taoHaarFactor lam
  have hμ_gt1 : 1 < μ := taoHaarFactor_gt_one hlam1 hlt
  have hμ_pos : 0 < μ := lt_trans zero_lt_one hμ_gt1
  set r : ℝ := (1 / μ + 1) / 2
  have hr0 : 0 < r := by
    have : 0 < 1 / μ := one_div_pos.mpr hμ_pos
    dsimp only [r]; linarith
  have hr1 : r < 1 := by
    have : 1 / μ < 1 := (div_lt_one hμ_pos).mpr hμ_gt1
    dsimp only [r]; linarith
  have hμr_gt1 : 1 < μ * r := by
    have h1 : 1 / μ < r := by
      have : 1 / μ < 1 := (div_lt_one hμ_pos).mpr hμ_gt1
      dsimp only [r]; linarith
    have := mul_lt_mul_of_pos_left h1 hμ_pos
    rwa [mul_one_div_cancel (ne_of_gt hμ_pos)] at this
  obtain ⟨K₀, hK₀⟩ := (Filter.tendsto_atTop_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hμr_gt1)) μ
  obtain ⟨K, hKK₀, hK2, hge⟩ := hall lam hgt hlt r hr0 hr1 (max K₀ 2)
  refine ⟨K, hK2, fun i => ?_⟩
  have hK_ge0 : K₀ ≤ K := le_trans (le_max_left _ _) hKK₀
  have hdens_eq : taoDensityLam lam K i = μ ^ (K - 1) * taoNormDensityLam lam K i := by
    unfold taoNormDensityLam
    exact (mul_div_cancel₀ _ (ne_of_gt (pow_pos hμ_pos _))).symm
  rw [hdens_eq]
  have h1 : μ ≤ (μ * r) ^ K := hK₀ K hK_ge0
  have h2 : μ ^ (K - 1) * r ^ K = (μ * r) ^ K / μ := by
    have hμK : μ ^ K = μ ^ (K - 1) * μ := by
      conv_lhs => rw [show K = (K - 1) + 1 by omega]
      exact pow_succ μ (K - 1)
    rw [mul_pow, hμK]
    field_simp [ne_of_gt hμ_pos]
  have h3 : 1 ≤ μ ^ (K - 1) * r ^ K := by
    rw [h2, one_le_div hμ_pos]; exact h1
  exact le_trans h3 (mul_le_mul_of_nonneg_left (hge i) (pow_nonneg (le_of_lt hμ_pos) _))

/-- **Theorem 2.1(4b) — Unconditional Almost-Linear `reachesOneCount` Bridge from Negative Moments
of Normalized `λ`-Deformed Tao Density** (`taoNormDensityLam lam`, matching `taoDensity` at `λ = 2`):
zero flat-plateau gap! -/
theorem reachesOneCount_almost_linear_of_taoDensity_neg_moments
    (hmom : ∃ lam₀ : ℝ, 1 ≤ lam₀ ∧ lam₀ < 2 ∧
      ∀ lam : ℝ, lam₀ < lam → lam < 2 →
        ∀ s : ℝ, 0 < s → ∃ M : ℝ, 0 < M ∧
          ∀ k : ℕ, 1 ≤ k → taoHaarAvg (fun i => (taoNormDensityLam lam k i) ^ (-s)) ≤ M) :
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X →
      c * (X : ℝ) ^ (1 - ε) ≤ (reachesOneCount X : ℝ) := by
  rcases hmom with ⟨lam₀, hlam₀1, hlam₀2, hall⟩
  apply reachesOneCount_almost_linear_of_taoDensity_subexp
  refine ⟨lam₀, hlam₀1, hlam₀2, fun lam hgt hlt r hr0 hr1 K₀ => ?_⟩
  have hlam1 : 1 < lam := lt_of_le_of_lt hlam₀1 hgt
  set r' : ℝ := (r + 1) / 2
  have hr'0 : 0 < r' := by dsimp only [r']; linarith
  have hr'1 : r' < 1 := by dsimp only [r']; linarith
  have hr_lt : r < r' := by dsimp only [r']; linarith
  have hneglog : 0 < -Real.log r' := by linarith [Real.log_neg hr'0 hr'1]
  set s : ℝ := Real.log 3 / (-Real.log r') + 1
  have hs_pos : 0 < s := by
    have : 0 < Real.log 3 := Real.log_pos (by norm_num)
    dsimp only [s]; positivity
  have h3s_gt : r' < (3 : ℝ) ^ (-(1 / s)) := by
    have hlog : Real.log r' < -(1 / s) * Real.log 3 := by
      have h1 : Real.log 3 / s < -Real.log r' := by
        rw [div_lt_iff₀ hs_pos]
        have h2 : Real.log 3 / (-Real.log r') * (-Real.log r') = Real.log 3 :=
          div_mul_cancel₀ _ (ne_of_gt hneglog)
        dsimp only [s]; nlinarith
      have h2 : -(1 / s) * Real.log 3 = -(Real.log 3 / s) := by ring
      linarith
    rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 3)] at hlog
    exact (Real.log_lt_log_iff hr'0 (Real.rpow_pos_of_pos (by norm_num) _)).mp hlog
  obtain ⟨M, hM_pos, hM⟩ := hall lam hgt hlt s hs_pos
  have hrat : 1 < (3 : ℝ) ^ (-(1 / s)) / r := (one_lt_div hr0).mpr (lt_trans hr_lt h3s_gt)
  obtain ⟨K₁, hK₁⟩ := (Filter.tendsto_atTop_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hrat))
    (M ^ (1 / s))
  set K : ℕ := max (max K₀ K₁) 2
  refine ⟨K, le_trans (le_max_left _ _) (le_max_left _ _), le_max_right _ _, fun i => ?_⟩
  have hK1 : 1 ≤ K := by omega
  have hmin := min_ge_of_neg_moment (taoNormDensityLam_pos hlam1 hK1) hs_pos i
  have h3le : ((3 ^ (K - 1) : ℕ) : ℝ) ≤ (3 : ℝ) ^ K := by
    have : 3 ^ (K - 1) ≤ 3 ^ K := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast this
  have hmom_le : ((3 ^ (K - 1) : ℕ) : ℝ) * taoHaarAvg (fun j => (taoNormDensityLam lam K j) ^ (-s)) ≤
      (3 : ℝ) ^ K * M := by
    calc ((3 ^ (K - 1) : ℕ) : ℝ) * taoHaarAvg (fun j => (taoNormDensityLam lam K j) ^ (-s))
        ≤ ((3 ^ (K - 1) : ℕ) : ℝ) * M := mul_le_mul_of_nonneg_left (hM K hK1) (by positivity)
      _ ≤ (3 : ℝ) ^ K * M := mul_le_mul_of_nonneg_right h3le (le_of_lt hM_pos)
  have hmom_pos :
      0 < ((3 ^ (K - 1) : ℕ) : ℝ) * taoHaarAvg (fun j => (taoNormDensityLam lam K j) ^ (-s)) := by
    have hmean_pos : 0 < taoHaarAvg (fun j => (taoNormDensityLam lam K j) ^ (-s)) := by
      unfold taoHaarAvg
      apply mul_pos (by positivity)
      exact lt_of_lt_of_le (Real.rpow_pos_of_pos (taoNormDensityLam_pos hlam1 hK1 i) _)
        (Finset.single_le_sum
          (fun j _ => le_of_lt (Real.rpow_pos_of_pos (taoNormDensityLam_pos hlam1 hK1 j) _))
          (Finset.mem_univ i))
    positivity
  have hlb := Real.rpow_le_rpow_of_nonpos hmom_pos hmom_le
    (by have : 0 < 1 / s := one_div_pos.mpr hs_pos; linarith : -(1 / s) ≤ 0)
  have h3pow : ((3 : ℝ) ^ K * M) ^ (-(1 / s)) = ((3 : ℝ) ^ (-(1 / s))) ^ K * (M ^ (1 / s))⁻¹ := by
    rw [Real.mul_rpow (by positivity) (le_of_lt hM_pos), ← Real.rpow_natCast (3 : ℝ) K,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), mul_comm (K : ℝ),
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_natCast,
      Real.rpow_neg (le_of_lt hM_pos)]
  rw [h3pow] at hlb
  have hK_ge1 : K₁ ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hn_le : M ^ (1 / s) ≤ ((3 : ℝ) ^ (-(1 / s)) / r) ^ K := hK₁ K hK_ge1
  rw [div_pow, le_div_iff₀ (pow_pos hr0 K)] at hn_le
  have hMpow_pos : 0 < M ^ (1 / s) := Real.rpow_pos_of_pos hM_pos _
  have hr_le : r ^ K ≤ ((3 : ℝ) ^ (-(1 / s))) ^ K * (M ^ (1 / s))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hMpow_pos]
    linarith
  exact le_trans hr_le (le_trans hlb hmin)

end GeneratingFunctionAndBridges

/-!
## 3. Unconditional Superpolynomial `L¹` Eigenfunction Defect and Subcritical Decay (Theorem 1.3)
-/

section SuperpolyDefectAndSubcriticalDecay

/-- Elementary 3-point mean-minus-min identity: for any `a b c : ℝ`,
`(a + b + c)/3 - min a (min b c) ≤ (1/2) * (|a - m| + |b - m| + |c - m|)`. -/
private theorem three_point_mean_sub_min_le (a b c : ℝ) :
    (a + b + c) / 3 - min a (min b c) ≤
      (1 / 2 : ℝ) * (|a - (a + b + c) / 3| + |b - (a + b + c) / 3| + |c - (a + b + c) / 3|) := by
  set m : ℝ := (a + b + c) / 3
  have hsum : (a - m) + (b - m) + (c - m) = 0 := by dsimp only [m]; ring
  rcases min_choice a (min b c) with h | h
  · rw [h]
    have ha : m - a ≤ |a - m| := by
      have := neg_le_abs (a - m); linarith
    have hbc : m - a ≤ |b - m| + |c - m| := by
      have hb := le_abs_self (b - m)
      have hc := le_abs_self (c - m)
      linarith
    linarith
  · rw [h]
    rcases min_choice b c with h1 | h2
    · rw [h1]
      have hb : m - b ≤ |b - m| := by have := neg_le_abs (b - m); linarith
      have hac : m - b ≤ |a - m| + |c - m| := by
        have ha := le_abs_self (a - m)
        have hc := le_abs_self (c - m)
        linarith
      linarith
    · rw [h2]
      have hc : m - c ≤ |c - m| := by have := neg_le_abs (c - m); linarith
      have hab : m - c ≤ |a - m| + |b - m| := by
        have ha := le_abs_self (a - m)
        have hb := le_abs_self (b - m)
        linarith
      linarith

/-- **Unconditional Superpolynomial `L¹` Cauchy Bound for `taoDensity`** from
`tao_prop_114_of_prop117` + `tao_prop_117`: for every `A : ℕ`, there exists `C > 0` such that
for all `1 ≤ m ≤ n`, `taoHaarAvg |taoDensity n - lift (taoDensity m)| ≤ C * m^(-A)`. -/
theorem taoDensity_l1_cauchy_superpoly :
    ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ m n : ℕ, 1 ≤ m → m ≤ n →
        taoHaarAvg (fun i : Fin (3 ^ (n - 1)) =>
          |taoDensity n i -
            taoDensity m ⟨i.val % 3 ^ (m - 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩|) ≤
          C * (m : ℝ) ^ (-(A : ℝ)) := by
  have h114 : Prop114Decay := tao_prop_114_of_prop117 tao_prop_117
  intro A
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := h114 A
  refine ⟨(3 / 2 : ℝ) * C₀, by positivity, fun m n hm hmn => ?_⟩
  have hn1 : 1 ≤ n := le_trans hm hmn
  have hpow_n : 3 * 3 ^ (n - 1) = 3 ^ n := three_mul_pow_sub_one hn1
  have hpow_m : 3 * 3 ^ (m - 1) = 3 ^ m := three_mul_pow_sub_one hm
  let emb : Fin (3 ^ (n - 1)) → ZMod (3 ^ n) := fun i => ((3 * i.val + 2 : ℕ) : ZMod (3 ^ n))
  have hemb_inj : Function.Injective emb := by
    intro i₁ i₂ heq
    have hv := congrArg ZMod.val heq
    dsimp only [emb] at hv
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by have := i₁.isLt; omega),
      Nat.mod_eq_of_lt (by have := i₂.isLt; omega)] at hv
    exact Fin.ext (by omega)
  have hproj_emb : ∀ i : Fin (3 ^ (n - 1)),
      projThreePow m n hmn (emb i) =
        ((3 * (i.val % 3 ^ (m - 1)) + 2 : ℕ) : ZMod (3 ^ m)) := by
    intro i
    apply ZMod.val_injective
    dsimp only [emb]
    have h1 : (((3 * i.val + 2 : ℕ) : ZMod (3 ^ n))).val = 3 * i.val + 2 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
    have h2 : (((3 * (i.val % 3 ^ (m - 1)) + 2 : ℕ) : ZMod (3 ^ m))).val =
        3 * (i.val % 3 ^ (m - 1)) + 2 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := Nat.mod_lt i.val (three_pow_pos_kt (m - 1)); omega)]
    rw [projThreePow_val, h1, h2]
    have hdm := (Nat.div_add_mod i.val (3 ^ (m - 1))).symm
    have hrew : 3 * i.val + 2 =
        3 ^ m * (i.val / 3 ^ (m - 1)) + (3 * (i.val % 3 ^ (m - 1)) + 2) := by
      calc 3 * i.val + 2
          = 3 * (3 ^ (m - 1) * (i.val / 3 ^ (m - 1)) + i.val % 3 ^ (m - 1)) + 2 := by rw [← hdm]
        _ = (3 * 3 ^ (m - 1)) * (i.val / 3 ^ (m - 1)) + (3 * (i.val % 3 ^ (m - 1)) + 2) := by ring
        _ = 3 ^ m * (i.val / 3 ^ (m - 1)) + (3 * (i.val % 3 ^ (m - 1)) + 2) := by rw [hpow_m]
    rw [hrew, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by have := Nat.mod_lt i.val (three_pow_pos_kt (m - 1)); omega)]
  have hterm_eq : ∀ i : Fin (3 ^ (n - 1)),
      |taoDensity n i -
          taoDensity m ⟨i.val % 3 ^ (m - 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩| =
        (3 / 2 : ℝ) * ((3 ^ (n - 1) : ℕ) : ℝ) *
          |syrMeasure n (emb i) - avg3 m n hmn (syrMeasure n) (emb i)| := by
    intro i
    rw [avg3_syrMeasure hmn (emb i), hproj_emb i]
    unfold taoDensity
    have h3pow : ((3 ^ (n - 1) : ℕ) : ℝ) * (((3 ^ (n - m) : ℕ) : ℝ))⁻¹ = ((3 ^ (m - 1) : ℕ) : ℝ) := by
      have hnat : 3 ^ (n - 1) = 3 ^ (m - 1) * 3 ^ (n - m) := by
        rw [← pow_add]; congr 1; omega
      have hcast : ((3 ^ (n - 1) : ℕ) : ℝ) = ((3 ^ (m - 1) : ℕ) : ℝ) * ((3 ^ (n - m) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      have hne : ((3 ^ (n - m) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (three_pow_pos_kt _))
      rw [hcast]; field_simp [hne]
    have hfact :
        (3 / 2 : ℝ) * ((3 ^ (n - 1) : ℕ) : ℝ) * syrMeasure n (emb i) -
          (3 / 2 : ℝ) * ((3 ^ (m - 1) : ℕ) : ℝ) *
            syrMeasure m ((3 * (i.val % 3 ^ (m - 1)) + 2 : ℕ) : ZMod (3 ^ m)) =
        ((3 / 2 : ℝ) * ((3 ^ (n - 1) : ℕ) : ℝ)) *
          (syrMeasure n (emb i) -
            (((3 ^ (n - m) : ℕ) : ℝ))⁻¹ *
              syrMeasure m ((3 * (i.val % 3 ^ (m - 1)) + 2 : ℕ) : ZMod (3 ^ m))) := by
      have hmul : (3 / 2 : ℝ) * ((3 ^ (n - 1) : ℕ) : ℝ) * (((3 ^ (n - m) : ℕ) : ℝ))⁻¹ =
          (3 / 2 : ℝ) * ((3 ^ (m - 1) : ℕ) : ℝ) := by
        rw [mul_assoc, h3pow]
      linear_combination syrMeasure m ((3 * (i.val % 3 ^ (m - 1)) + 2 : ℕ) : ZMod (3 ^ m)) * hmul
    change |(3 / 2 : ℝ) * ((3 ^ (n - 1) : ℕ) : ℝ) * syrMeasure n (emb i) -
        (3 / 2 : ℝ) * ((3 ^ (m - 1) : ℕ) : ℝ) *
          syrMeasure m ((3 * (i.val % 3 ^ (m - 1)) + 2 : ℕ) : ZMod (3 ^ m))| = _
    rw [hfact, abs_mul, abs_of_pos (by positivity)]
  have hsum_le_osc :
      ∑ i : Fin (3 ^ (n - 1)), |syrMeasure n (emb i) - avg3 m n hmn (syrMeasure n) (emb i)| ≤
        osc3 m n hmn (syrMeasure n) := by
    unfold osc3
    rw [← Finset.sum_image (f := fun Y : ZMod (3 ^ n) => |syrMeasure n Y - avg3 m n hmn (syrMeasure n) Y|)
      (g := emb) (fun a _ b _ h => hemb_inj h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)
  unfold taoHaarAvg
  simp_rw [hterm_eq, ← Finset.mul_sum]
  have hne : ((3 ^ (n - 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (three_pow_pos_kt _))
  have hcancel :
      (1 / ((3 ^ (n - 1) : ℕ) : ℝ)) *
        ((3 / 2 : ℝ) * ((3 ^ (n - 1) : ℕ) : ℝ) *
          ∑ i : Fin (3 ^ (n - 1)), |syrMeasure n (emb i) - avg3 m n hmn (syrMeasure n) (emb i)|) =
      (3 / 2 : ℝ) *
        ∑ i : Fin (3 ^ (n - 1)), |syrMeasure n (emb i) - avg3 m n hmn (syrMeasure n) (emb i)| := by
    field_simp [hne]
  rw [hcancel]
  calc (3 / 2 : ℝ) * ∑ i : Fin (3 ^ (n - 1)), |syrMeasure n (emb i) - avg3 m n hmn (syrMeasure n) (emb i)|
      ≤ (3 / 2 : ℝ) * osc3 m n hmn (syrMeasure n) := mul_le_mul_of_nonneg_left hsum_le_osc (by norm_num)
    _ ≤ (3 / 2 : ℝ) * (C₀ * (m : ℝ) ^ (-(A : ℝ))) := mul_le_mul_of_nonneg_left (hC₀ m n hm hmn) (by norm_num)
    _ = (3 / 2 : ℝ) * C₀ * (m : ℝ) ^ (-(A : ℝ)) := by ring

/-- **Theorem 1.3(1) — Unconditional Superpolynomial `L¹` Eigenfunction Defect of `taoDensity`**:
unconditionally from `tao_prop_114_of_prop117` + `tao_prop_117`, for EVERY `A : ℕ` there exists
`C > 0` such that for ALL `k ≥ 2`,
`taoHaarAvg (fun i => |taoDensity k i - taoMinOp hk (taoDensity k) i|) ≤ C * (k : ℝ) ^ (-(A : ℤ))`. -/
theorem taoDensity_minOp_l1_superpoly :
    ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (k : ℕ) (hk : 2 ≤ k),
        taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => |taoDensity k i - taoMinOp hk (taoDensity k) i|) ≤
          C * (k : ℝ) ^ (-(A : ℤ)) := by
  intro A
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := taoDensity_l1_cauchy_superpoly A
  refine ⟨(9 / 8 : ℝ) * (2 : ℝ) ^ A * C₁, by positivity, fun k hk => ?_⟩
  have hpow2 : 3 * 3 ^ (k - 2) = 3 ^ (k - 1) := three_mul_pow_sub_two hk
  -- Step 1: `taoMinOp hk h_k ≤ taoLinearOp hk h_k = h_k`, so `|h_k - T_2 h_k| = h_k - T_2 h_k`.
  have hdiff_eq : ∀ i : Fin (3 ^ (k - 1)),
      |taoDensity k i - taoMinOp hk (taoDensity k) i| =
        (if i.val % 3 = 0 then
          (3 / 4 : ℝ) * (taoLiftMean3 hk (taoDensity k) ⟨r1 k i.val, r1_lt k i.val⟩ -
            liftMin3 hk (taoDensity k) ⟨r1 k i.val, r1_lt k i.val⟩)
        else 0) +
        (if i.val % 3 = 2 then
          (3 / 2 : ℝ) * (taoLiftMean3 hk (taoDensity k) ⟨r3 k i.val, r3_lt k i.val⟩ -
            liftMin3 hk (taoDensity k) ⟨r3 k i.val, r3_lt k i.val⟩)
        else 0) := by
    intro i
    have hle : taoMinOp hk (taoDensity k) i ≤ taoDensity k i := by
      rw [← taoDensity_eq_mean_op hk i]
      exact taoMinOp_le_taoLinearOp hk (taoDensity k) i
    rw [abs_of_nonneg (by linarith), ← taoDensity_eq_mean_op hk i]
    unfold taoLinearOp taoMinOp
    split_ifs <;> ring
  -- Step 2: Sum over `i : Fin (3^(k-1))` via `mod3Equiv` + `taoR1Equiv` / `taoR3Equiv`.
  have hsum_diff :
      ∑ i : Fin (3 ^ (k - 1)), |taoDensity k i - taoMinOp hk (taoDensity k) i| =
        (9 / 4 : ℝ) * ∑ r : Fin (3 ^ (k - 2)),
          (taoLiftMean3 hk (taoDensity k) r - liftMin3 hk (taoDensity k) r) := by
    simp_rw [hdiff_eq, Finset.sum_add_distrib]
    have hsum1 :
        ∑ i : Fin (3 ^ (k - 1)),
            (if i.val % 3 = 0 then
              (3 / 4 : ℝ) * (taoLiftMean3 hk (taoDensity k) ⟨r1 k i.val, r1_lt k i.val⟩ -
                liftMin3 hk (taoDensity k) ⟨r1 k i.val, r1_lt k i.val⟩)
            else 0) =
          (3 / 4 : ℝ) * ∑ r : Fin (3 ^ (k - 2)),
            (taoLiftMean3 hk (taoDensity k) r - liftMin3 hk (taoDensity k) r) := by
      rw [← Equiv.sum_comp (mod3Equiv hk), Fintype.sum_prod_type]
      have hstrip :
          ∑ q : Fin (3 ^ (k - 2)), ∑ s : Fin 3,
              (if (mod3Equiv hk (q, s)).val % 3 = 0 then
                (3 / 4 : ℝ) * (taoLiftMean3 hk (taoDensity k) ⟨r1 k (mod3Equiv hk (q, s)).val, r1_lt k _⟩ -
                  liftMin3 hk (taoDensity k) ⟨r1 k (mod3Equiv hk (q, s)).val, r1_lt k _⟩)
              else 0) =
            (3 / 4 : ℝ) * ∑ q : Fin (3 ^ (k - 2)),
              (taoLiftMean3 hk (taoDensity k) (taoR1Equiv k q) -
                liftMin3 hk (taoDensity k) (taoR1Equiv k q)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro q _
        rw [Fin.sum_univ_three]
        dsimp only [mod3Equiv, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, Fin.val_two]
        have h0 : (3 * q.val) % 3 = 0 := by omega
        have h1 : ¬ ((3 * q.val + 1) % 3 = 0) := by omega
        have h2 : ¬ ((3 * q.val + 2) % 3 = 0) := by omega
        simp only [add_zero, h0, h1, h2, ↓reduceIte]; rfl
      rw [hstrip]
      congr 1
      exact Equiv.sum_comp (taoR1Equiv k)
        (fun r => taoLiftMean3 hk (taoDensity k) r - liftMin3 hk (taoDensity k) r)
    have hsum3 :
        ∑ i : Fin (3 ^ (k - 1)),
            (if i.val % 3 = 2 then
              (3 / 2 : ℝ) * (taoLiftMean3 hk (taoDensity k) ⟨r3 k i.val, r3_lt k i.val⟩ -
                liftMin3 hk (taoDensity k) ⟨r3 k i.val, r3_lt k i.val⟩)
            else 0) =
          (3 / 2 : ℝ) * ∑ r : Fin (3 ^ (k - 2)),
            (taoLiftMean3 hk (taoDensity k) r - liftMin3 hk (taoDensity k) r) := by
      rw [← Equiv.sum_comp (mod3Equiv hk), Fintype.sum_prod_type]
      have hstrip :
          ∑ q : Fin (3 ^ (k - 2)), ∑ s : Fin 3,
              (if (mod3Equiv hk (q, s)).val % 3 = 2 then
                (3 / 2 : ℝ) * (taoLiftMean3 hk (taoDensity k) ⟨r3 k (mod3Equiv hk (q, s)).val, r3_lt k _⟩ -
                  liftMin3 hk (taoDensity k) ⟨r3 k (mod3Equiv hk (q, s)).val, r3_lt k _⟩)
              else 0) =
            (3 / 2 : ℝ) * ∑ q : Fin (3 ^ (k - 2)),
              (taoLiftMean3 hk (taoDensity k) (taoR3Equiv k q) -
                liftMin3 hk (taoDensity k) (taoR3Equiv k q)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro q _
        rw [Fin.sum_univ_three]
        dsimp only [mod3Equiv, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, Fin.val_two]
        have h0 : ¬ ((3 * q.val + 0) % 3 = 2) := by omega
        have h1 : ¬ ((3 * q.val + 1) % 3 = 2) := by omega
        have h2 : (3 * q.val + 2) % 3 = 2 := by omega
        simp only [h0, h1, h2, ↓reduceIte, zero_add]; rfl
      rw [hstrip]
      congr 1
      exact Equiv.sum_comp (taoR3Equiv k)
        (fun r => taoLiftMean3 hk (taoDensity k) r - liftMin3 hk (taoDensity k) r)
    rw [hsum1, hsum3]; ring
  -- Step 3: Apply the 3-point identity on every fiber `r : Fin (3^(k-2))` and reassemble via `liftEquiv`.
  have hfib_bd :
      ∑ r : Fin (3 ^ (k - 2)), (taoLiftMean3 hk (taoDensity k) r - liftMin3 hk (taoDensity k) r) ≤
        (1 / 2 : ℝ) * ∑ i : Fin (3 ^ (k - 1)),
          |taoDensity k i -
            taoDensity (k - 1) ⟨i.val % 3 ^ (k - 1 - 1), Nat.mod_lt _ (three_pow_pos_kt _)⟩| := by
    rw [← Equiv.sum_comp (liftEquiv hk), Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    have hmean := taoLiftMean3_taoDensity hk r
    have h3pt := three_point_mean_sub_min_le
      (taoDensity k ⟨r.val, by have := r.isLt; omega⟩)
      (taoDensity k ⟨r.val + 3 ^ (k - 2), by have := r.isLt; omega⟩)
      (taoDensity k ⟨r.val + 2 * 3 ^ (k - 2), by have := r.isLt; omega⟩)
    have hmean_eq :
        (taoDensity k ⟨r.val, by have := r.isLt; omega⟩ +
         taoDensity k ⟨r.val + 3 ^ (k - 2), by have := r.isLt; omega⟩ +
         taoDensity k ⟨r.val + 2 * 3 ^ (k - 2), by have := r.isLt; omega⟩) / 3 =
        taoDensity (k - 1) ⟨r.val, by have := r.isLt; rw [show k - 1 - 1 = k - 2 by omega]; exact this⟩ := by
      have : (taoDensity k ⟨r.val, by have := r.isLt; omega⟩ +
         taoDensity k ⟨r.val + 3 ^ (k - 2), by have := r.isLt; omega⟩ +
         taoDensity k ⟨r.val + 2 * 3 ^ (k - 2), by have := r.isLt; omega⟩) / 3 =
        taoLiftMean3 hk (taoDensity k) r := by unfold taoLiftMean3; ring
      rw [this, hmean]
      congr 1
    rw [hmean_eq] at h3pt
    rw [Fin.sum_univ_three]
    have hmod : ∀ s : Fin 3,
        (⟨(liftEquiv hk (r, s)).val % 3 ^ (k - 1 - 1), Nat.mod_lt _ (three_pow_pos_kt _)⟩ :
          Fin (3 ^ (k - 1 - 1))) =
        ⟨r.val, by have := r.isLt; rw [show k - 1 - 1 = k - 2 by omega]; exact this⟩ := by
      intro s; ext; dsimp only [liftEquiv, Equiv.coe_fn_mk]
      rw [show k - 1 - 1 = k - 2 by omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
    simp only [hmod]
    dsimp only [liftEquiv, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, Fin.val_two]
    simp only [zero_mul, add_zero, one_mul]
    rw [hmean]
    have hmin_def : liftMin3 hk (taoDensity k) r =
        min (taoDensity k ⟨r.val, by have := r.isLt; omega⟩)
          (min (taoDensity k ⟨r.val + 3 ^ (k - 2), by have := r.isLt; omega⟩)
               (taoDensity k ⟨r.val + 2 * 3 ^ (k - 2), by have := r.isLt; omega⟩)) := rfl
    rw [hmin_def]
    simpa [show k - 1 - 1 = k - 2 by omega] using h3pt
  -- Step 4: Divide by `3^(k-1)` and convert `(k - 1)^(-A)` to `2^A * k^(-A)`.
  have havg_bd :
      taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => |taoDensity k i - taoMinOp hk (taoDensity k) i|) ≤
        (9 / 8 : ℝ) * taoHaarAvg (fun i : Fin (3 ^ (k - 1)) =>
          |taoDensity k i -
            taoDensity (k - 1) ⟨i.val % 3 ^ (k - 1 - 1), Nat.mod_lt _ (three_pow_pos_kt _)⟩|) := by
    unfold taoHaarAvg
    rw [hsum_diff]
    have hmul := mul_le_mul_of_nonneg_left hfib_bd (by positivity : (0 : ℝ) ≤ (1 / ((3 ^ (k - 1) : ℕ) : ℝ)) * (9 / 4))
    linarith
  have hcauchy := hC₁ (k - 1) k (by omega) (by omega)
  have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_le_2 : (k : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by
    have : k ≤ 2 * (k - 1) := by omega
    exact_mod_cast this
  have hpow_cmp : ((k - 1 : ℕ) : ℝ) ^ (-(A : ℝ)) ≤ (2 : ℝ) ^ A * (k : ℝ) ^ (-(A : ℤ)) := by
    rw [Real.rpow_neg (le_of_lt hkm1_pos), Real.rpow_natCast, zpow_neg, zpow_natCast]
    have hpow := pow_le_pow_left₀ (le_of_lt hk_pos) hk_le_2 A
    rw [mul_pow] at hpow
    have hne1 : ((k - 1 : ℕ) : ℝ) ^ A ≠ 0 := pow_ne_zero A (ne_of_gt hkm1_pos)
    have hne2 : (k : ℝ) ^ A ≠ 0 := pow_ne_zero A (ne_of_gt hk_pos)
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (pow_pos hkm1_pos A) (pow_pos hk_pos A)]
    linarith
  calc taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => |taoDensity k i - taoMinOp hk (taoDensity k) i|)
      ≤ (9 / 8 : ℝ) * (C₁ * ((k - 1 : ℕ) : ℝ) ^ (-(A : ℝ))) :=
        le_trans havg_bd (mul_le_mul_of_nonneg_left hcauchy (by norm_num))
    _ ≤ (9 / 8 : ℝ) * (C₁ * ((2 : ℝ) ^ A * (k : ℝ) ^ (-(A : ℤ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_cmp (le_of_lt hC₁_pos)) (by norm_num)
    _ = (9 / 8 : ℝ) * (2 : ℝ) ^ A * C₁ * (k : ℝ) ^ (-(A : ℤ)) := by ring

/-- **Theorem 1.3(2) — Exact 5-Line Exponential Decay for Any Subcritical Eigenmeasure**:
for EVERY finite level `K ≥ 2`, EVERY `0 < ρ < 1`, EVERY probability weight
`μ : Fin (3 ^ (K - 1)) → ℝ` (`0 ≤ μ`, `∑ μ = 1`) satisfying the subcritical adjoint inequality
`∀ j, taoP hK μ j ≤ ρ * μ j`, and EVERY `1 ≤ k ≤ K`:
`∑ i, μ i * taoDensity k (i % 3^(k - 1)) ≤ (3 / (4 * (1 - ρ))) * ρ ^ (k - 1)`. -/
theorem subcritical_eigenmeasure_taoDensity_decay {K : ℕ} (hK : 2 ≤ K) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (μ : Fin (3 ^ (K - 1)) → ℝ) (hμ_nn : ∀ i, 0 ≤ μ i) (hμ_sum : ∑ i, μ i = 1)
    (hsub : ∀ j : Fin (3 ^ (K - 1)), taoP hK μ j ≤ ρ * μ j) :
    ∀ k : ℕ, 1 ≤ k → k ≤ K →
      ∑ i : Fin (3 ^ (K - 1)),
        μ i * taoDensity k ⟨i.val % 3 ^ (k - 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ ≤
      (3 / (4 * (1 - ρ))) * ρ ^ (k - 1) := by
  let I : ℕ → ℝ := fun k =>
    ∑ i : Fin (3 ^ (K - 1)),
      μ i * taoDensity k ⟨i.val % 3 ^ (k - 1), Nat.mod_lt _ (three_pow_pos_kt _)⟩
  let J : ℕ → ℝ := fun k =>
    ∑ i : Fin (3 ^ (K - 1)),
      μ i * taoDensity k ⟨(taoNext4 K i).val % 3 ^ (k - 1), Nat.mod_lt _ (three_pow_pos_kt _)⟩
  let A : ℕ → ℝ := fun k => I k - (1 / 4 : ℝ) * J k
  -- Step 1: For EVERY `1 ≤ k ≤ K`, `(1/4) * J k ≤ ρ * I k` (hence `(1 - ρ) * I k ≤ A k`).
  have hJ_le : ∀ k : ℕ, 1 ≤ k → k ≤ K → (1 / 4 : ℝ) * J k ≤ ρ * I k := by
    intro k hk1 hkK
    let f : Fin (3 ^ (K - 1)) → ℝ := fun i =>
      taoDensity k ⟨i.val % 3 ^ (k - 1), Nat.mod_lt _ (three_pow_pos_kt _)⟩
    have hf_nn : ∀ i, 0 ≤ f i := fun i => taoDensity_nonneg k _
    have h1 : (1 / 4 : ℝ) * J k ≤ ∑ i : Fin (3 ^ (K - 1)), μ i * taoLinearOp hK f i := by
      dsimp only [J]; rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro i _
      have hlin_ge : (1 / 4 : ℝ) * f (taoNext4 K i) ≤ taoLinearOp hK f i := by
        unfold taoLinearOp
        have hm_nn : ∀ r : Fin (3 ^ (K - 2)), 0 ≤ taoLiftMean3 hK f r := by
          intro r; unfold taoLiftMean3; linarith [hf_nn ⟨r.val, by have := r.isLt; have := three_mul_pow_sub_two hK; omega⟩,
            hf_nn ⟨r.val + 3 ^ (K - 2), by have := r.isLt; have := three_mul_pow_sub_two hK; omega⟩,
            hf_nn ⟨r.val + 2 * 3 ^ (K - 2), by have := r.isLt; have := three_mul_pow_sub_two hK; omega⟩]
        have ha : 0 ≤ (if i.val % 3 = 0 then (3 / 4 : ℝ) * taoLiftMean3 hK f ⟨r1 K i.val, r1_lt K i.val⟩ else 0) := by
          split_ifs; exact mul_nonneg (by norm_num) (hm_nn _); exact le_rfl
        have hb : 0 ≤ (if i.val % 3 = 2 then (3 / 2 : ℝ) * taoLiftMean3 hK f ⟨r3 K i.val, r3_lt K i.val⟩ else 0) := by
          split_ifs; exact mul_nonneg (by norm_num) (hm_nn _); exact le_rfl
        linarith
      have hmul := mul_le_mul_of_nonneg_left hlin_ge (hμ_nn i)
      dsimp only [f] at hmul; linarith
    have h2 : ∑ i : Fin (3 ^ (K - 1)), μ i * taoLinearOp hK f i ≤ ρ * I k := by
      rw [← taoP_adjoint hK μ f]
      dsimp only [I]; rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro j _
      have := mul_le_mul_of_nonneg_right (hsub j) (hf_nn j)
      dsimp only [f] at this; linarith
    exact le_trans h1 h2
  -- Step 2: For EVERY `1 ≤ k` with `k + 1 ≤ K`, `A (k + 1) ≤ ρ * A k`.
  have hA_step : ∀ k : ℕ, 1 ≤ k → k + 1 ≤ K → A (k + 1) ≤ ρ * A k := by
    intro k hk1 hkK
    let f : Fin (3 ^ (K - 1)) → ℝ := fun i =>
      taoDensity k ⟨i.val % 3 ^ (k - 1), Nat.mod_lt _ (three_pow_pos_kt _)⟩
    have hf_nn : ∀ i, 0 ≤ f i := fun i => taoDensity_nonneg k _
    -- Pointwise identity: `taoLinearOp hK f i = (1/4) * f (next4 i) + h_{k+1}(i) - (1/4) * h_{k+1}(next4 i)`.
    have hpt : ∀ i : Fin (3 ^ (K - 1)),
        taoLinearOp hK f i =
          (1 / 4 : ℝ) * f (taoNext4 K i) +
            (taoDensity (k + 1) ⟨i.val % 3 ^ k, Nat.mod_lt _ (three_pow_pos_kt _)⟩ -
              (1 / 4 : ℝ) * taoDensity (k + 1)
                ⟨(taoNext4 K i).val % 3 ^ k, Nat.mod_lt _ (three_pow_pos_kt _)⟩) := by
      intro i
      have hmean_f : ∀ r : Fin (3 ^ (K - 2)),
          taoLiftMean3 hK f r = taoDensity k ⟨r.val % 3 ^ (k - 1), Nat.mod_lt _ (three_pow_pos_kt _)⟩ := by
        intro r
        have hdvd : 3 ^ (k - 1) ∣ 3 ^ (K - 2) := Nat.pow_dvd_pow 3 (by omega)
        unfold taoLiftMean3; dsimp only [f]
        have h1 : (r.val + 3 ^ (K - 2)) % 3 ^ (k - 1) = r.val % 3 ^ (k - 1) := by
          rcases hdvd with ⟨q, hq⟩
          exact (congrArg (fun t => (r.val + t) % 3 ^ (k - 1)) hq).trans (Nat.add_mul_mod_self_left _ _ _)
        have h2 : (r.val + 2 * 3 ^ (K - 2)) % 3 ^ (k - 1) = r.val % 3 ^ (k - 1) := by
          rcases hdvd with ⟨q, hq⟩
          have h2q : 2 * 3 ^ (K - 2) = 3 ^ (k - 1) * (2 * q) := by
            calc 2 * 3 ^ (K - 2) = 2 * (3 ^ (k - 1) * q) := congrArg (2 * ·) hq
              _ = 3 ^ (k - 1) * (2 * q) := by ring
          exact (congrArg (fun t => (r.val + t) % 3 ^ (k - 1)) h2q).trans (Nat.add_mul_mod_self_left _ _ _)
        have hf1 : (⟨(r.val + 3 ^ (K - 2)) % 3 ^ (k - 1), Nat.mod_lt _ (three_pow_pos_kt _)⟩ :
            Fin (3 ^ (k - 1))) = ⟨r.val % 3 ^ (k - 1), Nat.mod_lt _ (three_pow_pos_kt _)⟩ := Fin.ext h1
        have hf2 : (⟨(r.val + 2 * 3 ^ (K - 2)) % 3 ^ (k - 1), Nat.mod_lt _ (three_pow_pos_kt _)⟩ :
            Fin (3 ^ (k - 1))) = ⟨r.val % 3 ^ (k - 1), Nat.mod_lt _ (three_pow_pos_kt _)⟩ := Fin.ext h2
        rw [hf1, hf2]; ring
      let x : Fin (3 ^ (k + 1 - 1)) := ⟨i.val % 3 ^ k, Nat.mod_lt _ (three_pow_pos_kt _)⟩
      have hrec := taoDensity_recurrence (by omega : 2 ≤ k + 1) x
      have hnext_eq :
          (⟨(taoNext4 K i).val % 3 ^ k, Nat.mod_lt _ (three_pow_pos_kt _)⟩ :
            Fin (3 ^ (k + 1 - 1))) = taoNext4 (k + 1) x := by
        ext; exact taoNext4_mod_compat (j := k + 1) (K := K) (by omega) hkK i
      have h3dvd : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
      have hmod3 : x.val % 3 = i.val % 3 := Nat.mod_mod_of_dvd i.val h3dvd
      have hr1_eq : r1 K i.val % 3 ^ (k - 1) = r1 (k + 1) x.val :=
        r1_mod_compat (j := k + 1) (K := K) (by omega) hkK i
      have hr3_eq : r3 K i.val % 3 ^ (k - 1) = r3 (k + 1) x.val :=
        r3_mod_compat (j := k + 1) (K := K) (by omega) hkK i
      have hbr_eq :
          taoBranchOp hK (taoLiftMean3 hK f) i =
            taoBranchOp (by omega : 2 ≤ k + 1) (fun r => taoDensity k ⟨r.val, by
              have := r.isLt; rw [show k - 1 = k + 1 - 2 by omega]; exact this⟩) x := by
        unfold taoBranchOp
        simp only [hmean_f, hmod3]
        congr 1
        · split_ifs
          · congr 2; ext; exact hr1_eq
          · rfl
        · split_ifs
          · congr 2; ext; exact hr3_eq
          · rfl
      have hfn_k :
          (fun r : Fin (3 ^ (k + 1 - 2)) => taoDensity (k + 1 - 1) ⟨r.val, by
            have := r.isLt; rw [show k + 1 - 1 - 1 = k + 1 - 2 by omega]; exact this⟩) =
          (fun r : Fin (3 ^ (k + 1 - 2)) => taoDensity k ⟨r.val, by
            have := r.isLt; rw [show k - 1 = k + 1 - 2 by omega]; exact this⟩) := by
        funext r; exact taoDensity_congr (Nat.add_sub_cancel k 1) _ _ rfl
      rw [hfn_k] at hrec
      rw [taoLinearOp_eq_next4_add_branch, hbr_eq, hnext_eq]
      linarith
    have hsum_le :
        (1 / 4 : ℝ) * J k + A (k + 1) ≤ ρ * I k := by
      have hlhs : (1 / 4 : ℝ) * J k + A (k + 1) =
          ∑ i : Fin (3 ^ (K - 1)), μ i * taoLinearOp hK f i := by
        simp_rw [hpt]
        dsimp only [A, I, J, f]
        simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have hr1 : ∑ i : Fin (3 ^ (K - 1)),
              μ i * ((1 / 4 : ℝ) * taoDensity k ⟨(taoNext4 K i).val % 3 ^ (k - 1), Nat.mod_lt _ (three_pow_pos_kt _)⟩) =
            (1 / 4 : ℝ) * ∑ i : Fin (3 ^ (K - 1)),
              μ i * taoDensity k ⟨(taoNext4 K i).val % 3 ^ (k - 1), Nat.mod_lt _ (three_pow_pos_kt _)⟩ := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
        have hr2 : ∑ i : Fin (3 ^ (K - 1)),
              μ i * ((1 / 4 : ℝ) * taoDensity (k + 1) ⟨(taoNext4 K i).val % 3 ^ k, Nat.mod_lt _ (three_pow_pos_kt _)⟩) =
            (1 / 4 : ℝ) * ∑ i : Fin (3 ^ (K - 1)),
              μ i * taoDensity (k + 1) ⟨(taoNext4 K i).val % 3 ^ k, Nat.mod_lt _ (three_pow_pos_kt _)⟩ := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
        have hs_i :
            ∑ i : Fin (3 ^ (K - 1)), μ i * taoDensity (k + 1) ⟨i.val % 3 ^ (k + 1 - 1), Nat.mod_lt _ (three_pow_pos_kt _)⟩ =
            ∑ i : Fin (3 ^ (K - 1)), μ i * taoDensity (k + 1) ⟨i.val % 3 ^ k, Nat.mod_lt _ (three_pow_pos_kt _)⟩ :=
          Finset.sum_congr rfl (fun i _ => congrArg (μ i * ·) (taoDensity_congr rfl _ _ (by simp)))
        have hs_n :
            ∑ i : Fin (3 ^ (K - 1)), μ i * taoDensity (k + 1) ⟨(taoNext4 K i).val % 3 ^ (k + 1 - 1), Nat.mod_lt _ (three_pow_pos_kt _)⟩ =
            ∑ i : Fin (3 ^ (K - 1)), μ i * taoDensity (k + 1) ⟨(taoNext4 K i).val % 3 ^ k, Nat.mod_lt _ (three_pow_pos_kt _)⟩ :=
          Finset.sum_congr rfl (fun i _ => congrArg (μ i * ·) (taoDensity_congr rfl _ _ (by simp)))
        rw [hr1, hr2, hs_i, hs_n]
      rw [hlhs, ← taoP_adjoint hK μ f]
      dsimp only [I]; rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro j _
      have := mul_le_mul_of_nonneg_right (hsub j) (hf_nn j)
      dsimp only [f] at this; linarith
    have hJk_nn : 0 ≤ J k := Finset.sum_nonneg (fun i _ => mul_nonneg (hμ_nn i) (taoDensity_nonneg k _))
    have hA_le_I : A k ≤ I k := by dsimp only [A]; linarith
    have h1mρ : 0 < 1 - ρ := by linarith
    have hstep1 : A (k + 1) ≤ A k - (1 - ρ) * I k := by dsimp only [A] at *; linarith
    have hstep2 : A k - (1 - ρ) * I k ≤ A k - (1 - ρ) * A k := by nlinarith
    linarith
  -- Step 3: Base `A 1 = 3 / 4` and induction `A k ≤ (3 / 4) * ρ ^ (k - 1)`.
  have hA1 : A 1 = 3 / 4 := by
    have hI1 : I 1 = 1 := by
      dsimp only [I]
      have : ∀ i : Fin (3 ^ (K - 1)),
          μ i * taoDensity 1 ⟨i.val % 3 ^ (1 - 1), Nat.mod_lt _ (three_pow_pos_kt _)⟩ = μ i := by
        intro i; rw [taoDensity_one, mul_one]
      simp_rw [this]; exact hμ_sum
    have hJ1 : J 1 = 1 := by
      dsimp only [J]
      have : ∀ i : Fin (3 ^ (K - 1)),
          μ i * taoDensity 1 ⟨(taoNext4 K i).val % 3 ^ (1 - 1), Nat.mod_lt _ (three_pow_pos_kt _)⟩ = μ i := by
        intro i; rw [taoDensity_one, mul_one]
      simp_rw [this]; exact hμ_sum
    dsimp only [A]; rw [hI1, hJ1]; ring
  have hA_bd : ∀ k : ℕ, 1 ≤ k → k ≤ K → A k ≤ (3 / 4 : ℝ) * ρ ^ (k - 1) := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ m ih =>
      intro _ hmK
      by_cases hm0 : m = 0
      · subst hm0; simp [hA1]
      · have hprev := ih (by omega) (by omega)
        have hst := hA_step m (by omega) hmK
        have hsub_eq : m + 1 - 1 = (m - 1) + 1 := by omega
        rw [hsub_eq, pow_succ']
        calc A (m + 1) ≤ ρ * A m := hst
          _ ≤ ρ * ((3 / 4 : ℝ) * ρ ^ (m - 1)) := mul_le_mul_of_nonneg_left hprev (le_of_lt hρ0)
          _ = (3 / 4 : ℝ) * (ρ * ρ ^ (m - 1)) := by ring
  intro k hk1 hkK
  change I k ≤ (3 / (4 * (1 - ρ))) * ρ ^ (k - 1)
  have h1mρ : 0 < 1 - ρ := by linarith
  have hIA : (1 - ρ) * I k ≤ A k := by dsimp only [A]; linarith [hJ_le k hk1 hkK]
  have hAb := hA_bd k hk1 hkK
  have hle : (1 - ρ) * I k ≤ (3 / 4 : ℝ) * ρ ^ (k - 1) := le_trans hIA hAb
  have hrew : (3 / (4 * (1 - ρ))) * ρ ^ (k - 1) = ((3 / 4 : ℝ) * ρ ^ (k - 1)) / (1 - ρ) := by
    field_simp [ne_of_gt h1mρ]
  rw [hrew, le_div_iff₀ h1mρ]
  linarith

end SuperpolyDefectAndSubcriticalDecay

/-!
## 4. Exact 5-Line Odometer Counterexample Barrier (Theorem 1.2)
-/

/-- 3-lift fiber minimum on `Fin (3 ^ k)` (`k ≥ 1`) for the odometer operator. -/
noncomputable def odomLiftMin3 {k : ℕ} (hk : 1 ≤ k) (f : Fin (3 ^ k) → ℝ)
    (r : Fin (3 ^ (k - 1))) : ℝ :=
  have hpow : 3 * 3 ^ (k - 1) = 3 ^ k := three_mul_pow_sub_one hk
  min (f ⟨r.val, by have := r.isLt; omega⟩)
    (min (f ⟨r.val + 3 ^ (k - 1), by have := r.isLt; omega⟩)
         (f ⟨r.val + 2 * 3 ^ (k - 1), by have := r.isLt; omega⟩))

/-- Finite-level odometer toy operator `L̂_2^{(k)}` on `Fin (3 ^ k)` (`k ≥ 1`), sharing every
abstract ergodic, Haar-invariance, and `L²`/`L^{3/2}` property of `T_2^{(k)}` yet bounded by `9/10`. -/
noncomputable def odomMinOp {k : ℕ} (hk : 1 ≤ k) (f : Fin (3 ^ k) → ℝ) (i : Fin (3 ^ k)) : ℝ :=
  have hpow : 3 * 3 ^ (k - 1) = 3 ^ k := three_mul_pow_sub_one hk
  (1 / 4 : ℝ) * f ⟨(i.val + 1) % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ +
  (if i.val % 3 = 0 then (3 / 4 : ℝ) * odomLiftMin3 hk f ⟨i.val / 3, by have := i.isLt; omega⟩ else 0) +
  (if i.val % 3 = 2 then (3 / 2 : ℝ) * odomLiftMin3 hk f ⟨i.val / 3, by have := i.isLt; omega⟩ else 0)

section OdometerBarrier

/-- Explicit geometric weights `w 0 = 1`, `w (n + 1) = (1 / 2) * (2 / 5) ^ n` (`∑ w = 11 / 6`). -/
private noncomputable def odomWeight : ℕ → ℝ
  | 0 => 1
  | n + 1 => (1 / 2 : ℝ) * (2 / 5 : ℝ) ^ n

private theorem odomWeight_pos (n : ℕ) : 0 < odomWeight n := by
  cases n with
  | zero => simp [odomWeight]
  | succ n => unfold odomWeight; positivity

private theorem odomLiftMin3_le_of_mod {k : ℕ} (hk : 1 ≤ k) (f : Fin (3 ^ k) → ℝ)
    (r : Fin (3 ^ (k - 1))) (j : Fin (3 ^ k)) (hmod : j.val % 3 ^ (k - 1) = r.val) :
    odomLiftMin3 hk f r ≤ f j := by
  have hpow : 3 * 3 ^ (k - 1) = 3 ^ k := three_mul_pow_sub_one hk
  set q : ℕ := j.val / 3 ^ (k - 1)
  have hq_lt : q < 3 :=
    Nat.div_lt_of_lt_mul (by have := j.isLt; rw [mul_comm, hpow]; exact this)
  have hdm : j.val = r.val + q * 3 ^ (k - 1) := by
    have := Nat.div_add_mod j.val (3 ^ (k - 1))
    rw [hmod, Nat.mul_comm, add_comm] at this
    exact this.symm
  have hcases : q = 0 ∨ q = 1 ∨ q = 2 := by
    match q, hq_lt with
    | 0, _ => left; rfl
    | 1, _ => right; left; rfl
    | 2, _ => right; right; rfl
  unfold odomLiftMin3
  rcases hcases with h | h | h
  · have hj : j = ⟨r.val, by have := r.isLt; omega⟩ := Fin.ext (by rw [hdm, h]; ring)
    rw [hj]; exact min_le_left _ _
  · have hj : j = ⟨r.val + 3 ^ (k - 1), by have := r.isLt; omega⟩ := Fin.ext (by rw [hdm, h]; ring)
    rw [hj]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  · have hj : j = ⟨r.val + 2 * 3 ^ (k - 1), by have := r.isLt; omega⟩ := Fin.ext (by rw [hdm, h])
    rw [hj]; exact le_trans (min_le_right _ _) (min_le_right _ _)

/-- **Theorem 1.2 — Exact Odometer Counterexample Barrier (Unconditional, Pure Rational Arithmetic)**:
for EVERY `k ≥ 1` and EVERY strictly positive `f : Fin (3 ^ k) → ℝ`, there exists `i : Fin (3 ^ k)`
with `odomMinOp hk f i ≤ (9 / 10) * f i`. -/
theorem odometer_counterexample_barrier {k : ℕ} (hk : 1 ≤ k) (f : Fin (3 ^ k) → ℝ)
    (hf : ∀ i, 0 < f i) :
    ∃ i : Fin (3 ^ k), odomMinOp hk f i ≤ (9 / 10 : ℝ) * f i := by
  have hpow : 3 * 3 ^ (k - 1) = 3 ^ k := three_mul_pow_sub_one hk
  have h3odd : 3 ^ k % 2 = 1 := three_pow_odd_kt k
  set u : ℕ := (3 ^ k - 1) / 2
  have hu2 : 2 * u + 1 = 3 ^ k := by dsimp only [u]; omega
  have h3dvd : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
  have hu_mod3 : u % 3 = 1 := by
    have : 3 ^ k % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h3dvd
    omega
  let y : ℕ → Fin (3 ^ k) := fun n => ⟨(u + n) % 3 ^ k, Nat.mod_lt _ (three_pow_pos_kt k)⟩
  have hy_succ : ∀ n : ℕ, (⟨((y n).val + 1) % 3 ^ k, Nat.mod_lt _ (three_pow_pos_kt k)⟩ : Fin (3 ^ k)) =
      y (n + 1) := by
    intro n; ext; dsimp only [y]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  have hy_mod3 : ∀ n : ℕ, (y n).val % 3 = (1 + n) % 3 := by
    intro n; dsimp only [y]
    rw [Nat.mod_mod_of_dvd _ h3dvd, Nat.add_mod, hu_mod3,
      show (1 : ℕ) = 1 % 3 by decide, ← Nat.add_mod]
  -- Exact D1 (`n = 3q + 2`) and D3 (`n = 3q + 1`) modular identifications with `y (q + 1)` and `y q`.
  have hy_d1 : ∀ q : ℕ, (y (3 * q + 2)).val / 3 = (y (q + 1)).val % 3 ^ (k - 1) := by
    intro q
    have hdiv_lt : (y (3 * q + 2)).val / 3 < 3 ^ (k - 1) := by
      have := (y (3 * q + 2)).isLt; omega
    have hmod0 : (y (3 * q + 2)).val % 3 = 0 := by rw [hy_mod3]; omega
    have h3eq : (3 * ((y (3 * q + 2)).val / 3)) % 3 ^ k = (3 * ((y (q + 1)).val % 3 ^ (k - 1))) % 3 ^ k := by
      have hL : 3 * ((y (3 * q + 2)).val / 3) = (y (3 * q + 2)).val := by omega
      rw [hL, Nat.mod_eq_of_lt (y (3 * q + 2)).isLt]
      have hR : (3 * ((y (q + 1)).val % 3 ^ (k - 1))) % 3 ^ k = (3 * (y (q + 1)).val) % 3 ^ k := by
        calc (3 * ((y (q + 1)).val % 3 ^ (k - 1))) % 3 ^ k
            = (3 * ((y (q + 1)).val % 3 ^ (k - 1))) % (3 * 3 ^ (k - 1)) :=
              congrArg ((3 * ((y (q + 1)).val % 3 ^ (k - 1))) % ·) hpow.symm
          _ = 3 * (((y (q + 1)).val % 3 ^ (k - 1)) % 3 ^ (k - 1)) := Nat.mul_mod_mul_left _ _ _
          _ = 3 * ((y (q + 1)).val % 3 ^ (k - 1)) := by rw [Nat.mod_mod]
          _ = (3 * (y (q + 1)).val) % (3 * 3 ^ (k - 1)) := (Nat.mul_mod_mul_left _ _ _).symm
          _ = (3 * (y (q + 1)).val) % 3 ^ k := congrArg ((3 * (y (q + 1)).val) % ·) hpow
      rw [hR]
      dsimp only [y]
      rw [Nat.mul_mod 3, Nat.mod_mod, ← Nat.mul_mod 3]
      have hadd : 3 * (u + (q + 1)) = (u + (3 * q + 2)) + 3 ^ k := by omega
      rw [hadd, Nat.add_mod_right]
    have h3eq' : (3 * ((y (3 * q + 2)).val / 3)) % (3 * 3 ^ (k - 1)) =
        (3 * ((y (q + 1)).val % 3 ^ (k - 1))) % (3 * 3 ^ (k - 1)) := by
      calc (3 * ((y (3 * q + 2)).val / 3)) % (3 * 3 ^ (k - 1))
          = (3 * ((y (3 * q + 2)).val / 3)) % 3 ^ k := congrArg _ hpow
        _ = (3 * ((y (q + 1)).val % 3 ^ (k - 1))) % 3 ^ k := h3eq
        _ = (3 * ((y (q + 1)).val % 3 ^ (k - 1))) % (3 * 3 ^ (k - 1)) := congrArg _ hpow.symm
    rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h3eq'
    have h4 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h3eq'
    rwa [Nat.mod_eq_of_lt hdiv_lt, Nat.mod_mod] at h4
  have hy_d3 : ∀ q : ℕ, (y (3 * q + 1)).val / 3 = (y q).val % 3 ^ (k - 1) := by
    intro q
    have hdiv_lt : (y (3 * q + 1)).val / 3 < 3 ^ (k - 1) := by
      have := (y (3 * q + 1)).isLt; omega
    have hmod2 : (y (3 * q + 1)).val % 3 = 2 := by rw [hy_mod3]; omega
    have h3eq : (3 * ((y (3 * q + 1)).val / 3) + 2) % 3 ^ k =
        (3 * ((y q).val % 3 ^ (k - 1)) + 2) % 3 ^ k := by
      have hL : 3 * ((y (3 * q + 1)).val / 3) + 2 = (y (3 * q + 1)).val := by omega
      rw [hL, Nat.mod_eq_of_lt (y (3 * q + 1)).isLt]
      have hR : (3 * ((y q).val % 3 ^ (k - 1)) + 2) % 3 ^ k = (3 * (y q).val + 2) % 3 ^ k := by
        rw [Nat.add_mod, Nat.add_mod (3 * (y q).val)]
        congr 1; congr 1
        calc (3 * ((y q).val % 3 ^ (k - 1))) % 3 ^ k
            = (3 * ((y q).val % 3 ^ (k - 1))) % (3 * 3 ^ (k - 1)) :=
              congrArg ((3 * ((y q).val % 3 ^ (k - 1))) % ·) hpow.symm
          _ = 3 * (((y q).val % 3 ^ (k - 1)) % 3 ^ (k - 1)) := Nat.mul_mod_mul_left _ _ _
          _ = 3 * ((y q).val % 3 ^ (k - 1)) := by rw [Nat.mod_mod]
          _ = (3 * (y q).val) % (3 * 3 ^ (k - 1)) := (Nat.mul_mod_mul_left _ _ _).symm
          _ = (3 * (y q).val) % 3 ^ k := congrArg ((3 * (y q).val) % ·) hpow
      rw [hR]
      dsimp only [y]
      have hmod_rhs : (3 * ((u + q) % 3 ^ k) + 2) % 3 ^ k = (3 * (u + q) + 2) % 3 ^ k := by
        rw [Nat.add_mod, Nat.mul_mod 3, Nat.mod_mod, ← Nat.mul_mod 3, ← Nat.add_mod]
      rw [hmod_rhs]
      have hadd : 3 * (u + q) + 2 = (u + (3 * q + 1)) + 3 ^ k := by omega
      rw [hadd, Nat.add_mod_right]
    have hlt1 : 3 * ((y (3 * q + 1)).val / 3) + 2 < 3 ^ k := by omega
    have hlt2 : 3 * ((y q).val % 3 ^ (k - 1)) + 2 < 3 ^ k := by
      have := Nat.mod_lt (y q).val (three_pow_pos_kt (k - 1)); omega
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h3eq
    omega
  -- Pointwise bounds on `odomMinOp hk f (y n)` for `n = 3q, 3q+1, 3q+2`.
  have hop_0 : ∀ q : ℕ, odomMinOp hk f (y (3 * q)) = (1 / 4 : ℝ) * f (y (3 * q + 1)) := by
    intro q; unfold odomMinOp
    have hm : (y (3 * q)).val % 3 = 1 := by rw [hy_mod3]; omega
    simp only [hm, show ¬ ((1 : ℕ) = 0) by decide, show ¬ ((1 : ℕ) = 2) by decide,
      ↓reduceIte, add_zero, hy_succ]
  have hop_1 : ∀ q : ℕ,
      odomMinOp hk f (y (3 * q + 1)) ≤ (1 / 4 : ℝ) * f (y (3 * q + 2)) + (3 / 2 : ℝ) * f (y q) := by
    intro q; unfold odomMinOp
    have hm : (y (3 * q + 1)).val % 3 = 2 := by rw [hy_mod3]; omega
    simp only [hm, show ¬ ((2 : ℕ) = 0) by decide, ↓reduceIte, add_zero, hy_succ]
    have hmin := odomLiftMin3_le_of_mod hk f ⟨(y (3 * q + 1)).val / 3, by have := (y (3 * q + 1)).isLt; omega⟩
      (y q) (hy_d3 q).symm
    linarith
  have hop_2 : ∀ q : ℕ,
      odomMinOp hk f (y (3 * q + 2)) ≤ (1 / 4 : ℝ) * f (y (3 * q + 3)) + (3 / 4 : ℝ) * f (y (q + 1)) := by
    intro q; unfold odomMinOp
    have hm : (y (3 * q + 2)).val % 3 = 0 := by rw [hy_mod3]; omega
    simp only [hm, show ¬ ((0 : ℕ) = 2) by decide, ↓reduceIte, add_zero, hy_succ]
    have hmin := odomLiftMin3_le_of_mod hk f ⟨(y (3 * q + 2)).val / 3, by have := (y (3 * q + 2)).isLt; omega⟩
      (y (q + 1)) (hy_d1 q).symm
    linarith
  -- Choose `N ≥ 2` large enough so the single tail term `(1/4) * odomWeight (3*N) * f_max ≤ (3/20) * f (y 0)`.
  have hne : (Finset.univ : Finset (Fin (3 ^ k))).Nonempty := ⟨⟨0, three_pow_pos_kt k⟩, Finset.mem_univ _⟩
  let f_max : ℝ := Finset.univ.sup' hne f
  have hf_le : ∀ i, f i ≤ f_max := fun i => Finset.le_sup' f (Finset.mem_univ i)
  have hf_max_pos : 0 < f_max := lt_of_lt_of_le (hf (y 0)) (hf_le (y 0))
  have htend : Filter.Tendsto (fun N : ℕ => (5 / 2 : ℝ) ^ N) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨N₀, hN₀⟩ := (Filter.tendsto_atTop_atTop.mp htend) (f_max / ((3 / 20 : ℝ) * f (y 0)))
  set N : ℕ := max N₀ 2
  have hN2 : 2 ≤ N := le_max_right _ _
  have htail : (1 / 4 : ℝ) * odomWeight (3 * N) * f (y (3 * N + 1)) ≤ (3 / 20 : ℝ) * f (y 0) := by
    have h52_le : f_max / ((3 / 20 : ℝ) * f (y 0)) ≤ (5 / 2 : ℝ) ^ N := hN₀ N (le_max_left _ _)
    have h25_le : (2 / 5 : ℝ) ^ (3 * N - 1) ≤ (2 / 5 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hinv : (2 / 5 : ℝ) ^ N = ((5 / 2 : ℝ) ^ N)⁻¹ := by rw [← inv_pow]; norm_num
    have hfy0 : 0 < (3 / 20 : ℝ) * f (y 0) := mul_pos (by norm_num) (hf (y 0))
    have h25_bd : (2 / 5 : ℝ) ^ N * f_max ≤ (3 / 20 : ℝ) * f (y 0) := by
      rw [hinv, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (5 / 2 : ℝ) ^ N)]
      have := (div_le_iff₀ hfy0).mp h52_le
      linarith
    have hw_eq : odomWeight (3 * N) = (1 / 2 : ℝ) * (2 / 5 : ℝ) ^ (3 * N - 1) := by
      rw [show 3 * N = (3 * N - 1) + 1 by omega]; rfl
    rw [hw_eq]
    calc (1 / 4 : ℝ) * ((1 / 2 : ℝ) * (2 / 5 : ℝ) ^ (3 * N - 1)) * f (y (3 * N + 1))
        ≤ (1 / 8 : ℝ) * (2 / 5 : ℝ) ^ N * f_max := by
          have h1 : (2 / 5 : ℝ) ^ (3 * N - 1) * f (y (3 * N + 1)) ≤ (2 / 5 : ℝ) ^ N * f_max :=
            mul_le_mul h25_le (hf_le _) (le_of_lt (hf _)) (by positivity)
          linarith
      _ ≤ (2 / 5 : ℝ) ^ N * f_max := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2 / 5) N, hf_max_pos]
      _ ≤ (3 / 20 : ℝ) * f (y 0) := h25_bd
  -- Exact weighted sum inequality over `n ∈ Finset.range (3 * N + 1)`.
  have hsum_le :
      ∑ n ∈ Finset.range (3 * N + 1), odomWeight n * odomMinOp hk f (y n) ≤
        (9 / 10 : ℝ) * ∑ n ∈ Finset.range (3 * N + 1), odomWeight n * f (y n) := by
    -- Split `range (3 * N + 1)` into `3 * N` blocks of 3 (`q ∈ range N`) plus `n = 3 * N`.
    have hsplit3 : ∀ (M : ℕ) (g : ℕ → ℝ),
        ∑ n ∈ Finset.range (3 * M), g n =
          ∑ q ∈ Finset.range M, (g (3 * q) + g (3 * q + 1) + g (3 * q + 2)) := by
      intro M g
      induction M with
      | zero => simp
      | succ M ih =>
        rw [show 3 * (M + 1) = 3 * M + 3 by ring,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, ih]
        ring
    have hlhs_ub :
        ∑ n ∈ Finset.range (3 * N + 1), odomWeight n * odomMinOp hk f (y n) ≤
          (1 / 4 : ℝ) * (∑ n ∈ Finset.range (3 * N + 1), odomWeight n * f (y (n + 1))) +
          (3 / 2 : ℝ) * (∑ q ∈ Finset.range N, odomWeight (3 * q + 1) * f (y q)) +
          (3 / 4 : ℝ) * (∑ q ∈ Finset.range N, odomWeight (3 * q + 2) * f (y (q + 1))) := by
      rw [Finset.sum_range_succ, hsplit3 N]
      have hlast : odomWeight (3 * N) * odomMinOp hk f (y (3 * N)) =
          (1 / 4 : ℝ) * (odomWeight (3 * N) * f (y (3 * N + 1))) := by
        rw [hop_0 N]; ring
      have hblocks :
          ∑ q ∈ Finset.range N,
              (odomWeight (3 * q) * odomMinOp hk f (y (3 * q)) +
               odomWeight (3 * q + 1) * odomMinOp hk f (y (3 * q + 1)) +
               odomWeight (3 * q + 2) * odomMinOp hk f (y (3 * q + 2))) ≤
            ∑ q ∈ Finset.range N,
              ((1 / 4 : ℝ) * (odomWeight (3 * q) * f (y (3 * q + 1)) +
                 odomWeight (3 * q + 1) * f (y (3 * q + 2)) +
                 odomWeight (3 * q + 2) * f (y (3 * q + 3))) +
               (3 / 2 : ℝ) * (odomWeight (3 * q + 1) * f (y q)) +
               (3 / 4 : ℝ) * (odomWeight (3 * q + 2) * f (y (q + 1)))) := by
        apply Finset.sum_le_sum; intro q _
        have h0 := congrArg (odomWeight (3 * q) * ·) (hop_0 q)
        have h1 := mul_le_mul_of_nonneg_left (hop_1 q) (le_of_lt (odomWeight_pos (3 * q + 1)))
        have h2 := mul_le_mul_of_nonneg_left (hop_2 q) (le_of_lt (odomWeight_pos (3 * q + 2)))
        linarith
      have hsum_u :
          ∑ n ∈ Finset.range (3 * N + 1), odomWeight n * f (y (n + 1)) =
            (∑ q ∈ Finset.range N,
              (odomWeight (3 * q) * f (y (3 * q + 1)) +
               odomWeight (3 * q + 1) * f (y (3 * q + 2)) +
               odomWeight (3 * q + 2) * f (y (3 * q + 3)))) +
            odomWeight (3 * N) * f (y (3 * N + 1)) := by
        rw [Finset.sum_range_succ, hsplit3 N]
      rw [hsum_u, hlast, mul_add]
      conv_rhs at hblocks =>
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith
    -- Extend the `q ∈ range N` sums to `range (3 * N + 1)` via nonnegativity (`N ≤ 3 * N`).
    have hshift_u :
        ∑ n ∈ Finset.range (3 * N + 1), odomWeight n * f (y (n + 1)) =
          (∑ m ∈ Finset.range (3 * N), odomWeight m * f (y (m + 1))) +
            odomWeight (3 * N) * f (y (3 * N + 1)) := Finset.sum_range_succ _ _
    have hsum_d3_ext :
        ∑ q ∈ Finset.range N, odomWeight (3 * q + 1) * f (y q) ≤
          odomWeight 1 * f (y 0) +
            ∑ m ∈ Finset.range (3 * N), odomWeight (3 * (m + 1) + 1) * f (y (m + 1)) := by
      have hsub_r : Finset.range N ⊆ Finset.range (3 * N + 1) := Finset.range_mono (by omega)
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun q => odomWeight (3 * q + 1) * f (y q))
        hsub_r (fun q _ _ => mul_nonneg (le_of_lt (odomWeight_pos _)) (le_of_lt (hf _)))
      rw [Finset.sum_range_succ'] at hle
      simp only [mul_zero, zero_add] at hle
      linarith
    have hsum_d1_ext :
        ∑ q ∈ Finset.range N, odomWeight (3 * q + 2) * f (y (q + 1)) ≤
          ∑ m ∈ Finset.range (3 * N), odomWeight (3 * m + 2) * f (y (m + 1)) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun q _ _ => mul_nonneg (le_of_lt (odomWeight_pos _)) (le_of_lt (hf _)))
    -- Coefficient bound for every `m : ℕ` (representing `y (m + 1)`):
    -- `(1/4) w m + (3/4) w (3m + 2) + (3/2) w (3m + 4) ≤ (9/10) w (m + 1)`.
    have hcoeff : ∀ m : ℕ,
        (1 / 4 : ℝ) * odomWeight m + (3 / 4 : ℝ) * odomWeight (3 * m + 2) +
          (3 / 2 : ℝ) * odomWeight (3 * m + 4) ≤ (9 / 10 : ℝ) * odomWeight (m + 1) := by
      intro m
      cases m with
      | zero =>
        simp only [odomWeight]
        norm_num
      | succ t =>
        have hw_m : odomWeight (t + 1) = (5 / 2 : ℝ) * odomWeight (t + 2) := by
          dsimp only [odomWeight]; rw [pow_succ]; ring
        have hw_d1 : odomWeight (3 * (t + 1) + 2) ≤ (8 / 125 : ℝ) * odomWeight (t + 2) := by
          have h1 : odomWeight (3 * (t + 1) + 2) = (2 / 5 : ℝ) ^ (2 * t + 3) * odomWeight (t + 2) := by
            unfold odomWeight
            rw [show 3 * (t + 1) + 2 = (3 * t + 4) + 1 by omega]
            dsimp only [odomWeight]
            rw [show 3 * t + 4 = (2 * t + 3) + (t + 1) by omega, pow_add]; ring
          rw [h1]
          have hpow_le : (2 / 5 : ℝ) ^ (2 * t + 3) ≤ (2 / 5 : ℝ) ^ 3 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          have : (2 / 5 : ℝ) ^ 3 = 8 / 125 := by norm_num
          rw [this] at hpow_le
          exact mul_le_mul_of_nonneg_right hpow_le (le_of_lt (odomWeight_pos _))
        have hw_d3 : odomWeight (3 * (t + 1) + 4) ≤ (32 / 3125 : ℝ) * odomWeight (t + 2) := by
          have h1 : odomWeight (3 * (t + 1) + 4) = (2 / 5 : ℝ) ^ (2 * t + 5) * odomWeight (t + 2) := by
            unfold odomWeight
            rw [show 3 * (t + 1) + 4 = (3 * t + 6) + 1 by omega]
            dsimp only [odomWeight]
            rw [show 3 * t + 6 = (2 * t + 5) + (t + 1) by omega, pow_add]; ring
          rw [h1]
          have hpow_le : (2 / 5 : ℝ) ^ (2 * t + 5) ≤ (2 / 5 : ℝ) ^ 5 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          have : (2 / 5 : ℝ) ^ 5 = 32 / 3125 := by norm_num
          rw [this] at hpow_le
          exact mul_le_mul_of_nonneg_right hpow_le (le_of_lt (odomWeight_pos _))
        have hw_pos := odomWeight_pos (t + 2)
        linarith
    have hmid_le :
        (1 / 4 : ℝ) * (∑ m ∈ Finset.range (3 * N), odomWeight m * f (y (m + 1))) +
        (3 / 2 : ℝ) * (∑ m ∈ Finset.range (3 * N), odomWeight (3 * (m + 1) + 1) * f (y (m + 1))) +
        (3 / 4 : ℝ) * (∑ m ∈ Finset.range (3 * N), odomWeight (3 * m + 2) * f (y (m + 1))) ≤
        (9 / 10 : ℝ) * ∑ m ∈ Finset.range (3 * N), odomWeight (m + 1) * f (y (m + 1)) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro m _
      have hc := mul_le_mul_of_nonneg_right (hcoeff m) (le_of_lt (hf (y (m + 1))))
      have heq : 3 * (m + 1) + 1 = 3 * m + 4 := by omega
      rw [heq]; linarith
    have h0_eq : (3 / 2 : ℝ) * (odomWeight 1 * f (y 0)) + (3 / 20 : ℝ) * f (y 0) =
        (9 / 10 : ℝ) * (odomWeight 0 * f (y 0)) := by
      simp only [odomWeight]; norm_num; ring
    have hrhs_split :
        (9 / 10 : ℝ) * ∑ n ∈ Finset.range (3 * N + 1), odomWeight n * f (y n) =
          (9 / 10 : ℝ) * (odomWeight 0 * f (y 0)) +
            (9 / 10 : ℝ) * ∑ m ∈ Finset.range (3 * N), odomWeight (m + 1) * f (y (m + 1)) := by
      rw [Finset.sum_range_succ']; ring
    rw [hrhs_split]
    linarith
  -- By contradiction: if every `i` had `(9/10) * f i < odomMinOp hk f i`, the weighted sum would be strictly larger!
  by_contra hnone
  push Not at hnone
  have hstrict :
      (9 / 10 : ℝ) * ∑ n ∈ Finset.range (3 * N + 1), odomWeight n * f (y n) <
        ∑ n ∈ Finset.range (3 * N + 1), odomWeight n * odomMinOp hk f (y n) := by
    rw [Finset.mul_sum]
    apply Finset.sum_lt_sum
    · intro n _
      have h1 := mul_le_mul_of_nonneg_left (le_of_lt (hnone (y n))) (le_of_lt (odomWeight_pos n))
      linarith
    · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
      have h1 := mul_lt_mul_of_pos_left (hnone (y 0)) (odomWeight_pos 0)
      linarith
  linarith

end OdometerBarrier

/-!
## 5. Concave-Power Sub-Eigenfunction Lemma (Theorem 2.2)
-/

section ConcavePower

/-- Subadditivity of `x ↦ x ^ p` for `0 < p ≤ 1` and `a, b ≥ 0`. -/
private theorem rpow_add_le_add_rpow {p a b : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ a ^ p + b ^ p := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [Real.zero_rpow (ne_of_gt hp0)]
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp [Real.zero_rpow (ne_of_gt hp0)]
    · have hab_pos : 0 < a + b := by linarith
      have ha_le : a / (a + b) ≤ 1 := (div_le_one hab_pos).mpr (by linarith)
      have hb_le : b / (a + b) ≤ 1 := (div_le_one hab_pos).mpr (by linarith)
      have h1 : a / (a + b) ≤ (a / (a + b)) ^ p := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (div_pos ha_pos hab_pos) ha_le hp1
      have h2 : b / (a + b) ≤ (b / (a + b)) ^ p := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (div_pos hb_pos hab_pos) hb_le hp1
      rw [Real.div_rpow (le_of_lt ha_pos) (le_of_lt hab_pos)] at h1
      rw [Real.div_rpow (le_of_lt hb_pos) (le_of_lt hab_pos)] at h2
      have hsum : 1 ≤ (a ^ p + b ^ p) / (a + b) ^ p := by
        have h1eq : a / (a + b) + b / (a + b) = 1 := by field_simp [ne_of_gt hab_pos]
        have hadd : (a ^ p) / (a + b) ^ p + (b ^ p) / (a + b) ^ p = (a ^ p + b ^ p) / (a + b) ^ p := by ring
        linarith
      exact (one_le_div (Real.rpow_pos_of_pos hab_pos p)).mp hsum

/-- Per-term concave weight bound: for `1 / 4 ≤ w`, `0 < u`, and `0 < p < 1`,
`(4 : ℝ) ^ (p - 1) * (w * u) ^ p ≤ w * u ^ p`. -/
private theorem quarter_rpow_term_le {p w u : ℝ} (_hp0 : 0 < p) (hp1 : p < 1)
    (hw : (1 / 4 : ℝ) ≤ w) (hu : 0 < u) :
    (4 : ℝ) ^ (p - 1) * (w * u) ^ p ≤ w * u ^ p := by
  have hw_pos : 0 < w := lt_of_lt_of_le (by norm_num) hw
  rw [Real.mul_rpow (le_of_lt hw_pos) (le_of_lt hu), ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (le_of_lt (Real.rpow_pos_of_pos hu p))
  have h4eq : (4 : ℝ) ^ (p - 1) = (1 / 4 : ℝ) ^ (1 - p) := by
    rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num), show -(1 - p) = p - 1 by ring]
  rw [h4eq]
  have hmono : (1 / 4 : ℝ) ^ (1 - p) ≤ w ^ (1 - p) :=
    Real.rpow_le_rpow (by norm_num) hw (by linarith)
  calc (1 / 4 : ℝ) ^ (1 - p) * w ^ p
      ≤ w ^ (1 - p) * w ^ p := mul_le_mul_of_nonneg_right hmono (le_of_lt (Real.rpow_pos_of_pos hw_pos p))
    _ = w ^ ((1 - p) + p) := (Real.rpow_add hw_pos (1 - p) p).symm
    _ = w := by simp

/-- **Theorem 2.2 — Concave-Power Sub-Eigenfunction Lemma (6 Lines)**:
for every `k ≥ 2`, every `p ∈ (0, 1)`, and every strictly positive `f : Fin (3 ^ (k - 1)) → ℝ`
satisfying `∀ i, f i ≤ taoLinearOp hk f i`, we have:
`∀ i, (4 : ℝ) ^ (p - 1) * (f i) ^ p ≤ taoLinearOp hk (fun j => (f j) ^ p) i`. -/
theorem concave_power_subeigenfunction {k : ℕ} (hk : 2 ≤ k) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : Fin (3 ^ (k - 1)) → ℝ) (hf_pos : ∀ i, 0 < f i)
    (hsub : ∀ i, f i ≤ taoLinearOp hk f i) (i : Fin (3 ^ (k - 1))) :
    (4 : ℝ) ^ (p - 1) * (f i) ^ p ≤ taoLinearOp hk (fun j => (f j) ^ p) i := by
  have hpow : 3 * 3 ^ (k - 2) = 3 ^ (k - 1) := three_mul_pow_sub_two hk
  have hp1_le : p ≤ 1 := le_of_lt hp1
  have h4pos : 0 < (4 : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos (by norm_num) _
  have hfp_le : (f i) ^ p ≤ (taoLinearOp hk f i) ^ p :=
    Real.rpow_le_rpow (le_of_lt (hf_pos i)) (hsub i) (le_of_lt hp0)
  -- Helper for 4-term weighted sum: all weights `≥ 1 / 4`.
  have hfour : ∀ (w0 w1 w2 w3 u0 u1 u2 u3 : ℝ),
      (1 / 4 : ℝ) ≤ w0 → (1 / 4 : ℝ) ≤ w1 → (1 / 4 : ℝ) ≤ w2 → (1 / 4 : ℝ) ≤ w3 →
      0 < u0 → 0 < u1 → 0 < u2 → 0 < u3 →
      (4 : ℝ) ^ (p - 1) * (w0 * u0 + w1 * u1 + w2 * u2 + w3 * u3) ^ p ≤
        w0 * u0 ^ p + w1 * u1 ^ p + w2 * u2 ^ p + w3 * u3 ^ p := by
    intro w0 w1 w2 w3 u0 u1 u2 u3 hw0 hw1 hw2 hw3 hu0 hu1 hu2 hu3
    have ha0 : 0 ≤ w0 * u0 := mul_nonneg (by linarith) (le_of_lt hu0)
    have ha1 : 0 ≤ w1 * u1 := mul_nonneg (by linarith) (le_of_lt hu1)
    have ha2 : 0 ≤ w2 * u2 := mul_nonneg (by linarith) (le_of_lt hu2)
    have ha3 : 0 ≤ w3 * u3 := mul_nonneg (by linarith) (le_of_lt hu3)
    have hs1 := rpow_add_le_add_rpow hp0 hp1_le (by linarith : 0 ≤ w0 * u0 + w1 * u1 + w2 * u2) ha3
    have hs2 := rpow_add_le_add_rpow hp0 hp1_le (by linarith : 0 ≤ w0 * u0 + w1 * u1) ha2
    have hs3 := rpow_add_le_add_rpow hp0 hp1_le ha0 ha1
    have hsum : (w0 * u0 + w1 * u1 + w2 * u2 + w3 * u3) ^ p ≤
        (w0 * u0) ^ p + (w1 * u1) ^ p + (w2 * u2) ^ p + (w3 * u3) ^ p := by linarith
    have hm := mul_le_mul_of_nonneg_left hsum (le_of_lt h4pos)
    have t0 := quarter_rpow_term_le hp0 hp1 hw0 hu0
    have t1 := quarter_rpow_term_le hp0 hp1 hw1 hu1
    have t2 := quarter_rpow_term_le hp0 hp1 hw2 hu2
    have t3 := quarter_rpow_term_le hp0 hp1 hw3 hu3
    linarith
  have hcases : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
  calc (4 : ℝ) ^ (p - 1) * (f i) ^ p
      ≤ (4 : ℝ) ^ (p - 1) * (taoLinearOp hk f i) ^ p :=
        mul_le_mul_of_nonneg_left hfp_le (le_of_lt h4pos)
    _ ≤ taoLinearOp hk (fun j => (f j) ^ p) i := by
        unfold taoLinearOp taoLiftMean3
        rcases hcases with h0 | h1 | h2
        · simp only [h0, ↓reduceIte, show ¬ ((0 : ℕ) = 2) by decide, add_zero]
          set r := r1 k i.val
          have hr_lt : r < 3 ^ (k - 2) := r1_lt k i.val
          have hl :
              (1 / 4 : ℝ) * f (taoNext4 k i) +
                (3 / 4 : ℝ) * ((1 / 3 : ℝ) * (f ⟨r, by omega⟩ + f ⟨r + 3 ^ (k - 2), by omega⟩ +
                  f ⟨r + 2 * 3 ^ (k - 2), by omega⟩)) =
              (1 / 4 : ℝ) * f (taoNext4 k i) + (1 / 4 : ℝ) * f ⟨r, by omega⟩ +
                (1 / 4 : ℝ) * f ⟨r + 3 ^ (k - 2), by omega⟩ +
                (1 / 4 : ℝ) * f ⟨r + 2 * 3 ^ (k - 2), by omega⟩ := by ring
          have hr :
              (1 / 4 : ℝ) * (f (taoNext4 k i)) ^ p +
                (3 / 4 : ℝ) * ((1 / 3 : ℝ) * ((f ⟨r, by omega⟩) ^ p + (f ⟨r + 3 ^ (k - 2), by omega⟩) ^ p +
                  (f ⟨r + 2 * 3 ^ (k - 2), by omega⟩) ^ p)) =
              (1 / 4 : ℝ) * (f (taoNext4 k i)) ^ p + (1 / 4 : ℝ) * (f ⟨r, by omega⟩) ^ p +
                (1 / 4 : ℝ) * (f ⟨r + 3 ^ (k - 2), by omega⟩) ^ p +
                (1 / 4 : ℝ) * (f ⟨r + 2 * 3 ^ (k - 2), by omega⟩) ^ p := by ring
          rw [hl, hr]
          exact hfour (1 / 4) (1 / 4) (1 / 4) (1 / 4) _ _ _ _
            le_rfl le_rfl le_rfl le_rfl (hf_pos _) (hf_pos _) (hf_pos _) (hf_pos _)
        · simp only [h1, show ¬ ((1 : ℕ) = 0) by decide, show ¬ ((1 : ℕ) = 2) by decide,
            ↓reduceIte, add_zero]
          exact quarter_rpow_term_le hp0 hp1 le_rfl (hf_pos _)
        · simp only [h2, show ¬ ((2 : ℕ) = 0) by decide, ↓reduceIte, add_zero]
          set r := r3 k i.val
          have hr_lt : r < 3 ^ (k - 2) := r3_lt k i.val
          have hl :
              (1 / 4 : ℝ) * f (taoNext4 k i) +
                (3 / 2 : ℝ) * ((1 / 3 : ℝ) * (f ⟨r, by omega⟩ + f ⟨r + 3 ^ (k - 2), by omega⟩ +
                  f ⟨r + 2 * 3 ^ (k - 2), by omega⟩)) =
              (1 / 4 : ℝ) * f (taoNext4 k i) + (1 / 2 : ℝ) * f ⟨r, by omega⟩ +
                (1 / 2 : ℝ) * f ⟨r + 3 ^ (k - 2), by omega⟩ +
                (1 / 2 : ℝ) * f ⟨r + 2 * 3 ^ (k - 2), by omega⟩ := by ring
          have hr :
              (1 / 4 : ℝ) * (f (taoNext4 k i)) ^ p +
                (3 / 2 : ℝ) * ((1 / 3 : ℝ) * ((f ⟨r, by omega⟩) ^ p + (f ⟨r + 3 ^ (k - 2), by omega⟩) ^ p +
                  (f ⟨r + 2 * 3 ^ (k - 2), by omega⟩) ^ p)) =
              (1 / 4 : ℝ) * (f (taoNext4 k i)) ^ p + (1 / 2 : ℝ) * (f ⟨r, by omega⟩) ^ p +
                (1 / 2 : ℝ) * (f ⟨r + 3 ^ (k - 2), by omega⟩) ^ p +
                (1 / 2 : ℝ) * (f ⟨r + 2 * 3 ^ (k - 2), by omega⟩) ^ p := by ring
          rw [hl, hr]
          exact hfour (1 / 4) (1 / 2) (1 / 2) (1 / 2) _ _ _ _
            le_rfl (by norm_num) (by norm_num) (by norm_num)
            (hf_pos _) (hf_pos _) (hf_pos _) (hf_pos _)

end ConcavePower

end
