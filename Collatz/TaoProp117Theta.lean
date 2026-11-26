module

public import Collatz.TaoProp117
public import Collatz.TaoProp114

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform-in-`θ` Superpolynomial Fourier Decay (`TaoProp117Theta`)

This module formalizes Section 1 of `research/tao_natural_density_blueprint.md`: the exact
finite-sum `θ`-tilted `3`-adic Syracuse characteristic function `syrCharTheta d θ ξ` on
`ZMod (3 ^ d)` (zero `MeasureTheory`, zero integrals, zero `tsum`), its exact phase-factored
two-step cosine contraction inequality, and the resulting **uniform-in-`θ`** superpolynomial
Fourier decay theorem `tao_prop_117_theta`.

## Main Results

1. **Pure Finite-Sum `θ`-Tilted Characteristic Function**:
   - `tiltZ θ := exp(2πi θ)`, `tiltPhi θ := tiltZ θ / (2 - tiltZ θ)` (`‖tiltPhi θ‖ ≤ 1`).
   - `syrCharTheta d θ ξ`: exact finite geometric wrap over `Fin d → Fin (syrPeriod d)`.
   - `syrCharTheta_zero_theta`: specialization `syrCharTheta d 0 ξ = syrCharFun d ξ` (`1 ≤ d`).
   - `norm_syrCharTheta_le_one`: uniform unit bound `‖syrCharTheta d θ ξ‖ ≤ 1` for all `d, θ, ξ`.
   - `syrCharTheta_period_scale`: exact period-multiple scaling identity for `M = Q * syrPeriod d`.
2. **Exact Functional Equations & `θ`-Invariant `4ξ` Contraction**:
   - `syrCharTheta_three_mul` & `syrCharTheta_three_pow_mul`:
     `syrCharTheta d θ (3^v * ξ) = (tiltPhi θ)^v * syrCharTheta (d - v) θ (proj^v ξ)`.
   - `syrCharTheta_two_mul`:
     `syrCharTheta d θ (2 * ξ) = (z / 2) * syrCharTheta d θ ξ + (z / 2) * e3 d ξ * syrCharTheta (d - 1) θ (proj ξ)`.
   - `norm_syrCharTheta_four_mul_le`: exact `z^2`-factored cosine inequality with **zero `θ`-dependence**
     on the right-hand side.
3. **Uniform Abstract Proposition 1.17 & `tao_prop_117_theta`**:
   - `tao_prop_117_uniform_abstract`: for every `A : ℕ`, there exists a universal `C > 0` such that
     **every** family `G : (m : ℕ) → ZMod (3^m) → ℝ` satisfying `0 ≤ G ≤ 1` and the two-step cosine
     recurrence obeys `G m ξ ≤ C * m^(-A)` for all `m ≥ 1` and `3 ∤ ξ`.
   - `tao_prop_117_theta`:
     `∀ A : ℕ, ∃ C > 0, ∀ θ : ℝ, ∀ m ≥ 1, ∀ ξ, ¬ (3 ∣ ξ) → ‖syrCharTheta m θ ξ‖ ≤ C * m^(-A)`.
-/

@[expose] public section

open scoped Classical

/-!
## 1. Exact Finite-Sum `θ`-Tilted Characteristic Function `syrCharTheta`
-/

/-- Unit-circle phase tilt `z(θ) = exp(2πi θ)`. -/
noncomputable def tiltZ (θ : ℝ) : ℂ :=
  Complex.exp (↑(2 * Real.pi * θ) * Complex.I)

/-- Geometric generating factor `φ(θ) = z(θ) / (2 - z(θ))`, satisfying `‖φ(θ)‖ ≤ 1`. -/
noncomputable def tiltPhi (θ : ℝ) : ℂ :=
  tiltZ θ / (2 - tiltZ θ)

/-- Exact finite-sum `θ`-tilted `3`-adic Syracuse characteristic function `F_{d, θ}(ξ)` on
`ZMod (3 ^ d)`, using the exact multiplicative period `syrPeriod d = 2 * 3 ^ (d - 1)`. -/
noncomputable def syrCharTheta (d : ℕ) (θ : ℝ) (ξ : ZMod (3 ^ d)) : ℂ :=
  if d = 0 then 1
  else
    ((1 - (tiltZ θ / 2) ^ syrPeriod d) ^ d)⁻¹ *
      ∑ t : Fin d → Fin (syrPeriod d),
        (tiltZ θ / 2) ^ (∑ j : Fin d, ((t j).val + 1)) * e3 d (ξ * syrPrefixMod d t)

section TiltCharIdentities

private theorem syrPeriod_ge_two {d : ℕ} (_hd : 1 ≤ d) : 2 ≤ syrPeriod d := by
  unfold syrPeriod
  have h1 : 1 ≤ 3 ^ (d - 1) := Nat.one_le_pow _ _ (by decide)
  omega

private theorem syrPeriod_pos {d : ℕ} (hd : 1 ≤ d) : 0 < syrPeriod d := by
  have := syrPeriod_ge_two hd; omega

private theorem syrPeriod_succ_eq {d : ℕ} (hd : 2 ≤ d) :
    syrPeriod d = 3 * syrPeriod (d - 1) := by
  unfold syrPeriod
  have hpow : 3 ^ (d - 1) = 3 * 3 ^ (d - 1 - 1) := by
    conv_lhs => rw [show d - 1 = (d - 1 - 1) + 1 by omega]
    rw [pow_succ']
  rw [hpow]; ring

theorem tiltZ_zero : tiltZ 0 = 1 := by
  unfold tiltZ; simp

theorem norm_tiltZ (θ : ℝ) : ‖tiltZ θ‖ = 1 := by
  unfold tiltZ
  exact Complex.norm_exp_ofReal_mul_I _

theorem norm_tiltZ_div_two (θ : ℝ) : ‖tiltZ θ / 2‖ = (1 / 2 : ℝ) := by
  rw [norm_div, norm_tiltZ]
  norm_num

theorem two_sub_tiltZ_ne_zero (θ : ℝ) : (2 : ℂ) - tiltZ θ ≠ 0 := by
  intro h
  have h1 : tiltZ θ = 2 := by linear_combination -h
  have h2 := congrArg norm h1
  rw [norm_tiltZ] at h2
  norm_num at h2

theorem norm_tiltPhi_le_one (θ : ℝ) : ‖tiltPhi θ‖ ≤ 1 := by
  unfold tiltPhi
  rw [norm_div, norm_tiltZ]
  have hge : (1 : ℝ) ≤ ‖(2 : ℂ) - tiltZ θ‖ := by
    have htri := norm_sub_norm_le (2 : ℂ) (tiltZ θ)
    rw [norm_tiltZ] at htri
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    linarith
  exact (div_le_one (by linarith)).mpr hge

theorem one_sub_tiltZ_div_two_pow_ne_zero {P : ℕ} (hP : 1 ≤ P) (θ : ℝ) :
    (1 : ℂ) - (tiltZ θ / 2) ^ P ≠ 0 := by
  intro h
  have h1 : (tiltZ θ / 2) ^ P = 1 := by linear_combination -h
  have h2 := congrArg norm h1
  rw [norm_pow, norm_tiltZ_div_two, norm_one] at h2
  have hlt : (1 / 2 : ℝ) ^ P < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  linarith

private theorem norm_one_sub_tiltZ_div_two_pow_ge {P : ℕ} (θ : ℝ) :
    1 - (1 / 2 : ℝ) ^ P ≤ ‖(1 : ℂ) - (tiltZ θ / 2) ^ P‖ := by
  have htri := norm_sub_norm_le (1 : ℂ) ((tiltZ θ / 2) ^ P)
  rw [norm_one, norm_pow, norm_tiltZ_div_two] at htri
  exact htri

theorem syrCharTheta_zero_dim (θ : ℝ) (ξ : ZMod (3 ^ 0)) :
    syrCharTheta 0 θ ξ = 1 := by
  simp [syrCharTheta]

theorem syrCharTheta_zero_theta {d : ℕ} (hd : 1 ≤ d) (ξ : ZMod (3 ^ d)) :
    syrCharTheta d 0 ξ = syrCharFun d ξ := by
  unfold syrCharTheta
  simp only [show d ≠ 0 by omega, ↓reduceIte, tiltZ_zero]
  have hsum := sum_geomTupleWeight_e3_eq_syrCharFun hd le_rfl ξ
  have hrew :
      ∑ t : Fin d → Fin (syrPeriod d),
          ((1 : ℂ) / 2) ^ (∑ j : Fin d, ((t j).val + 1)) * e3 d (ξ * syrPrefixMod d t) =
        ∑ t : Fin d → Fin (syrPeriod d),
          (geomTupleWeight t : ℂ) * e3 d (ξ * syrPrefixMod d t) := by
    apply Finset.sum_congr rfl; intro t _
    congr 1
    unfold geomTupleWeight
    push_cast; rfl
  rw [hrew, hsum]
  have hne : (1 : ℂ) - ((1 : ℂ) / 2) ^ syrPeriod d ≠ 0 := by
    simpa [tiltZ_zero] using one_sub_tiltZ_div_two_pow_ne_zero (syrPeriod_pos hd) 0
  have hcast :
      (((1 - (1 : ℝ) / ((2 : ℝ) ^ syrPeriod d)) ^ d : ℝ) : ℂ) =
        ((1 : ℂ) - ((1 : ℂ) / 2) ^ syrPeriod d) ^ d := by
    push_cast; rw [one_div_pow]
  rw [hcast, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero d hne), one_mul]

/-- **Lemma 1.2 (Uniform Unit Bound)**: `‖syrCharTheta d θ ξ‖ ≤ 1` for ALL `d, θ, ξ`. -/
theorem norm_syrCharTheta_le_one (d : ℕ) (θ : ℝ) (ξ : ZMod (3 ^ d)) :
    ‖syrCharTheta d θ ξ‖ ≤ 1 := by
  by_cases hd0 : d = 0
  · subst hd0; simp [syrCharTheta]
  · have hd : 1 ≤ d := by omega
    unfold syrCharTheta
    simp only [hd0, ↓reduceIte, norm_mul, norm_inv, norm_pow]
    have hsum_le :
        ‖∑ t : Fin d → Fin (syrPeriod d),
            (tiltZ θ / 2) ^ (∑ j : Fin d, ((t j).val + 1)) * e3 d (ξ * syrPrefixMod d t)‖ ≤
          (1 - (1 / 2 : ℝ) ^ syrPeriod d) ^ d := by
      calc
        ‖∑ t : Fin d → Fin (syrPeriod d),
            (tiltZ θ / 2) ^ (∑ j : Fin d, ((t j).val + 1)) * e3 d (ξ * syrPrefixMod d t)‖
            ≤ ∑ t : Fin d → Fin (syrPeriod d),
                ‖(tiltZ θ / 2) ^ (∑ j : Fin d, ((t j).val + 1)) * e3 d (ξ * syrPrefixMod d t)‖ :=
              norm_sum_le _ _
        _ = ∑ t : Fin d → Fin (syrPeriod d), geomTupleWeight t := by
              apply Finset.sum_congr rfl; intro t _
              rw [norm_mul, norm_pow, norm_tiltZ_div_two, e3_norm, mul_one]
              rfl
        _ = (1 - (1 / 2 : ℝ) ^ syrPeriod d) ^ d := sum_geomTupleWeight d (syrPeriod d)
    have hbase_pos : 0 < 1 - (1 / 2 : ℝ) ^ syrPeriod d := by
      have : (1 / 2 : ℝ) ^ syrPeriod d < 1 :=
        pow_lt_one₀ (by norm_num) (by norm_num) (ne_of_gt (syrPeriod_pos hd))
      linarith
    have hden_ge : (1 - (1 / 2 : ℝ) ^ syrPeriod d) ^ d ≤
        ‖(1 : ℂ) - (tiltZ θ / 2) ^ syrPeriod d‖ ^ d :=
      pow_le_pow_left₀ (le_of_lt hbase_pos) (norm_one_sub_tiltZ_div_two_pow_ge θ) d
    have hden_pos : 0 < ‖(1 : ℂ) - (tiltZ θ / 2) ^ syrPeriod d‖ ^ d :=
      lt_of_lt_of_le (pow_pos hbase_pos d) hden_ge
    rw [inv_mul_le_iff₀ hden_pos, mul_one]
    exact le_trans hsum_le hden_ge

private theorem geom_sum_fin_complex (N : ℕ) {w : ℂ} (hw : w ≠ 1) :
    ∑ a : Fin N, w ^ a.val = (1 - w ^ N) / (1 - w) := by
  have h1 : (1 - w) * ∑ a : Fin N, w ^ a.val = 1 - w ^ N := by
    rw [Fin.sum_univ_eq_sum_range (fun a => w ^ a) N]
    have h := geom_sum_mul w N
    have hneg : (1 - w) * ∑ i ∈ Finset.range N, w ^ i =
        -((∑ i ∈ Finset.range N, w ^ i) * (w - 1)) := by ring
    rw [hneg, h]; ring
  have hne : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
  exact eq_div_of_mul_eq hne (by rw [mul_comm]; exact h1)

private theorem inv2_pow_add_mul_syrPeriod {d : ℕ} (hd : 1 ≤ d) (a c : ℕ) :
    inv2ModThreePow d ^ (a + c * syrPeriod d) = inv2ModThreePow d ^ a := by
  rw [pow_add, mul_comm c, pow_mul, inv2ModThreePow_pow_syrPeriod hd, one_pow, mul_one]

/-- **Lemma 1.3 (Exact Period-Multiple Scaling)**: for any `d ≥ 1`, `Q ≥ 1`, and `M = Q * syrPeriod d`,
summing over `Fin d → Fin M` reproduces `(1 - (z / 2)^M)^d * syrCharTheta d θ ξ` identically. -/
theorem syrCharTheta_period_scale {d Q : ℕ} (hd : 1 ≤ d) (hQ : 1 ≤ Q) (θ : ℝ)
    (ξ : ZMod (3 ^ d)) :
    ∑ t : Fin d → Fin (Q * syrPeriod d),
        (tiltZ θ / 2) ^ (∑ j : Fin d, ((t j).val + 1)) * e3 d (ξ * syrPrefixMod d t) =
      (1 - (tiltZ θ / 2) ^ (Q * syrPeriod d)) ^ d * syrCharTheta d θ ξ := by
  set P := syrPeriod d
  have hP_pos : 0 < P := syrPeriod_pos hd
  have hQ_pos : 0 < Q := by omega
  -- Coordinate-wise bijection `Fin (Q * P) ≃ Fin Q × Fin P`.
  let eCoord : Fin (Q * P) ≃ Fin Q × Fin P :=
    { toFun := fun x =>
        (⟨x.val / P, Nat.div_lt_of_lt_mul (by have := x.isLt; nlinarith)⟩,
         ⟨x.val % P, Nat.mod_lt _ hP_pos⟩)
      invFun := fun qr =>
        ⟨qr.1.val * P + qr.2.val, by
          have h1 : (qr.1.val + 1) * P ≤ Q * P := Nat.mul_le_mul_right P qr.1.isLt
          have h2 : qr.2.val < P := qr.2.isLt
          nlinarith⟩
      left_inv := fun x => by
        ext; dsimp only; rw [mul_comm, Nat.div_add_mod]
      right_inv := fun ⟨q, r⟩ => by
        ext
        · dsimp only
          rw [mul_comm, Nat.mul_add_div hP_pos, Nat.div_eq_of_lt r.isLt, add_zero]
        · dsimp only
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.isLt] }
  let eTuple : (Fin d → Fin (Q * P)) ≃ (Fin d → Fin Q) × (Fin d → Fin P) :=
    { toFun := fun t => (fun j => (eCoord (t j)).1, fun j => (eCoord (t j)).2)
      invFun := fun qr j => eCoord.symm (qr.1 j, qr.2 j)
      left_inv := fun t => by funext j; simp
      right_inv := fun ⟨q, r⟩ => by ext j <;> simp }
  have hsyr_eq : ∀ (q : Fin d → Fin Q) (r : Fin d → Fin P),
      syrPrefixMod d (eTuple.symm (q, r)) = syrPrefixMod d r := by
    intro q r
    unfold syrPrefixMod
    apply Finset.sum_congr rfl; intro i _
    congr 1
    have hslice :
        tupleSliceSum (eTuple.symm (q, r)) 0 (i.val + 1) =
          tupleSliceSum r 0 (i.val + 1) +
            (∑ j ∈ Finset.univ.filter (fun j : Fin d => 0 ≤ j.val ∧ j.val < i.val + 1),
              (q j).val) * P := by
      unfold tupleSliceSum
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      dsimp only [eTuple, eCoord, Equiv.coe_fn_symm_mk]
      ring
    rw [hslice]
    exact inv2_pow_add_mul_syrPeriod hd _ _
  have hsum_exp : ∀ (q : Fin d → Fin Q) (r : Fin d → Fin P),
      ∑ j : Fin d, ((eTuple.symm (q, r) j).val + 1) =
        (∑ j : Fin d, (q j).val * P) + ∑ j : Fin d, ((r j).val + 1) := by
    intro q r
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    dsimp only [eTuple, eCoord, Equiv.coe_fn_symm_mk]
    ring
  rw [← Equiv.sum_comp eTuple.symm, Fintype.sum_prod_type]
  have hfactor :
      ∑ q : Fin d → Fin Q, ∑ r : Fin d → Fin P,
          (tiltZ θ / 2) ^ (∑ j : Fin d, ((eTuple.symm (q, r) j).val + 1)) *
            e3 d (ξ * syrPrefixMod d (eTuple.symm (q, r))) =
        (∑ q : Fin d → Fin Q, ∏ j : Fin d, ((tiltZ θ / 2) ^ P) ^ (q j).val) *
          ∑ r : Fin d → Fin P,
            (tiltZ θ / 2) ^ (∑ j : Fin d, ((r j).val + 1)) * e3 d (ξ * syrPrefixMod d r) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro q _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r _
    rw [hsyr_eq q r, hsum_exp q r, pow_add, ← mul_assoc]
    congr 1
    rw [← Finset.prod_pow_eq_pow_sum]
    congr 1
    apply Finset.prod_congr rfl; intro j _
    rw [← pow_mul, mul_comm]
  rw [hfactor]
  have hq_prod :
      ∑ q : Fin d → Fin Q, ∏ j : Fin d, ((tiltZ θ / 2) ^ P) ^ (q j).val =
        ((1 - (tiltZ θ / 2) ^ (Q * P)) / (1 - (tiltZ θ / 2) ^ P)) ^ d := by
    have hfp := (Fintype.prod_sum (fun (_ : Fin d) (a : Fin Q) => ((tiltZ θ / 2) ^ P) ^ a.val)).symm
    rw [hfp, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    have hw_ne : (tiltZ θ / 2) ^ P ≠ 1 := by
      intro h
      have := one_sub_tiltZ_div_two_pow_ne_zero hP_pos θ
      exact this (by linear_combination -h)
    rw [geom_sum_fin_complex Q hw_ne, ← pow_mul, mul_comm P Q]
  rw [hq_prod, div_pow]
  unfold syrCharTheta
  simp only [show d ≠ 0 by omega, ↓reduceIte]
  have hden_ne : (1 - (tiltZ θ / 2) ^ P) ^ d ≠ 0 :=
    pow_ne_zero d (one_sub_tiltZ_div_two_pow_ne_zero hP_pos θ)
  dsimp only [P]
  ring_nf

/-- **Lemma 1.4 (Exact `3`-Multiplication Law)**:
`syrCharTheta d θ (3 * ξ) = tiltPhi θ * syrCharTheta (d - 1) θ (projThreePow (d - 1) d _ ξ)`. -/
theorem syrCharTheta_three_mul {d : ℕ} (hd : 1 ≤ d) (θ : ℝ) (ξ : ZMod (3 ^ d)) :
    syrCharTheta d θ (3 * ξ) =
      tiltPhi θ * syrCharTheta (d - 1) θ (projThreePow (d - 1) d (Nat.sub_le d 1) ξ) := by
  by_cases hd1 : d = 1
  · subst hd1
    rw [syrCharTheta_zero_dim, mul_one]
    unfold syrCharTheta
    simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, pow_one]
    have h30 : (3 : ZMod (3 ^ 1)) * ξ = 0 := by
      have : (3 : ZMod (3 ^ 1)) = 0 := by decide
      rw [this, zero_mul]
    rw [h30]
    have hsum :
        ∑ t : Fin 1 → Fin (syrPeriod 1),
            (tiltZ θ / 2) ^ (∑ j : Fin 1, ((t j).val + 1)) * e3 1 (0 * syrPrefixMod 1 t) =
          (tiltZ θ / 2) + (tiltZ θ / 2) ^ 2 := by
      have hP1 : syrPeriod 1 = 2 := by unfold syrPeriod; norm_num
      have hfun :
          ∑ t : Fin 1 → Fin (syrPeriod 1),
              (tiltZ θ / 2) ^ (∑ j : Fin 1, ((t j).val + 1)) * e3 1 (0 * syrPrefixMod 1 t) =
            ∑ a : Fin (syrPeriod 1), (tiltZ θ / 2) ^ (a.val + 1) := by
        refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin (syrPeriod 1))) _ _ (fun t => ?_)
        simp [zero_mul, e3_zero]
      rw [hfun]
      have hfin : ∑ a : Fin (syrPeriod 1), (tiltZ θ / 2) ^ (a.val + 1) =
          ∑ a : Fin 2, (tiltZ θ / 2) ^ (a.val + 1) :=
        Fintype.sum_equiv (finCongr hP1) _ _ (fun _ => rfl)
      rw [hfin, Fin.sum_univ_two]
      simp [pow_one]
    rw [hsum]
    have hP1 : syrPeriod 1 = 2 := by unfold syrPeriod; norm_num
    rw [hP1]
    unfold tiltPhi
    have hne1 : (1 : ℂ) - (tiltZ θ / 2) ^ 2 ≠ 0 :=
      one_sub_tiltZ_div_two_pow_ne_zero (by decide : 1 ≤ 2) θ
    have hne2 : (2 : ℂ) - tiltZ θ ≠ 0 := two_sub_tiltZ_ne_zero θ
    have hne3 : (2 : ℂ) ^ 2 - tiltZ θ ^ 2 ≠ 0 := by
      intro h; apply hne1; linear_combination h / 4
    field_simp [hne1, hne2, hne3]
    ring
  · have hd2 : 2 ≤ d := by omega
    have hP_eq : syrPeriod d = 3 * syrPeriod (d - 1) := syrPeriod_succ_eq hd2
    set P := syrPeriod d
    have hP_pos : 0 < P := syrPeriod_pos hd
    -- Split `Fin d → Fin P` into `(Fin (d - 1) → Fin P) × Fin P` (initial `d - 1` entries + last entry).
    let eSplit : (Fin d → Fin P) ≃ (Fin (d - 1) → Fin P) × Fin P :=
      { toFun := fun t => (fun j => t ⟨j.val, by omega⟩, t ⟨d - 1, by omega⟩)
        invFun := fun p i =>
          if h : i.val < d - 1 then p.1 ⟨i.val, h⟩ else p.2
        left_inv := fun t => by
          funext i
          dsimp only
          split_ifs with h
          · rfl
          · congr 1; ext; dsimp only; have := i.isLt; omega
        right_inv := fun ⟨u, a⟩ => by
          ext i
          · dsimp only; simp [i.isLt]
          · dsimp only; simp }
    have he3_eq : ∀ (u : Fin (d - 1) → Fin P) (a : Fin P),
        e3 d ((3 * ξ) * syrPrefixMod d (eSplit.symm (u, a))) =
          e3 (d - 1) (projThreePow (d - 1) d (Nat.sub_le d 1) ξ * syrPrefixMod (d - 1) u) := by
      intro u a
      have hmul3 : (3 * ξ) * syrPrefixMod d (eSplit.symm (u, a)) =
          (3 : ZMod (3 ^ d)) ^ 1 * (ξ * syrPrefixMod d (eSplit.symm (u, a))) := by ring
      rw [hmul3, e3_three_pow_mul hd]
      congr 1
      rw [map_mul, projThreePow_syrPrefixMod]
      congr 1
      unfold syrPrefixMod
      have hfin_split :
          ∑ r : Fin d, (3 : ZMod (3 ^ (d - 1))) ^ r.val *
              inv2ModThreePow (d - 1) ^ tupleSliceSum (eSplit.symm (u, a)) 0 (r.val + 1) =
            ∑ r : Fin (d - 1), (3 : ZMod (3 ^ (d - 1))) ^ r.val *
              inv2ModThreePow (d - 1) ^ tupleSliceSum u 0 (r.val + 1) := by
        have hd_eq : d = (d - 1) + 1 := by omega
        have hsum_cast :
            ∑ r : Fin d, (3 : ZMod (3 ^ (d - 1))) ^ r.val *
                inv2ModThreePow (d - 1) ^ tupleSliceSum (eSplit.symm (u, a)) 0 (r.val + 1) =
              ∑ r : Fin ((d - 1) + 1), (3 : ZMod (3 ^ (d - 1))) ^ r.val *
                inv2ModThreePow (d - 1) ^ tupleSliceSum (eSplit.symm (u, a)) 0 (r.val + 1) :=
          Fintype.sum_equiv (finCongr hd_eq) _ _ (fun _ => rfl)
        rw [hsum_cast, Fin.sum_univ_castSucc]
        have hlast0 : (3 : ZMod (3 ^ (d - 1))) ^ (Fin.last (d - 1)).val = 0 := by
          simp only [Fin.val_last]
          rw [show (3 : ZMod (3 ^ (d - 1))) ^ (d - 1) = ((3 ^ (d - 1) : ℕ) : ZMod (3 ^ (d - 1))) by
            push_cast; rfl, ZMod.natCast_self]
        rw [hlast0, zero_mul, add_zero]
        apply Finset.sum_congr rfl; intro r _
        congr 2
        unfold tupleSliceSum
        refine Finset.sum_bij (fun (i : Fin d) hi => (⟨i.val, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hi
          have := r.isLt; omega⟩ : Fin (d - 1))) ?_ ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hi ⊢
          exact hi
        · intro i₁ _ i₂ _ h
          have hv : i₁.val = i₂.val := congrArg (Fin.val (n := d - 1)) h
          exact Fin.ext hv
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨⟨j.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [Fin.val_castSucc]; omega,
              by dsimp only [Fin.val_castSucc]; omega⟩,
            by ext; rfl⟩
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hi
          have hlt : i.val < d - 1 := lt_of_lt_of_le hi.2 (Nat.succ_le_of_lt r.isLt)
          dsimp only [eSplit]
          simp [hlt]
      exact hfin_split
    have hexp_eq : ∀ (u : Fin (d - 1) → Fin P) (a : Fin P),
        ∑ j : Fin d, ((eSplit.symm (u, a) j).val + 1) =
          (∑ j : Fin (d - 1), ((u j).val + 1)) + (a.val + 1) := by
      intro u a
      have hd_eq : d = (d - 1) + 1 := by omega
      have hcast :
          ∑ j : Fin d, ((eSplit.symm (u, a) j).val + 1) =
            ∑ j : Fin ((d - 1) + 1), ((eSplit.symm (u, a) ⟨j.val, by omega⟩).val + 1) :=
        Fintype.sum_equiv (finCongr hd_eq) _ _ (fun _ => rfl)
      rw [hcast, Fin.sum_univ_castSucc]
      congr 1
      · apply Finset.sum_congr rfl; intro j _
        dsimp only [eSplit, Fin.val_castSucc]
        simp [j.isLt]
      · dsimp only [eSplit, Fin.val_last]
        simp
    unfold syrCharTheta
    simp only [show d ≠ 0 by omega, ↓reduceIte]
    rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
    have hfact :
        ∑ u : Fin (d - 1) → Fin P, ∑ a : Fin P,
            (tiltZ θ / 2) ^ (∑ j : Fin d, ((eSplit.symm (u, a) j).val + 1)) *
              e3 d ((3 * ξ) * syrPrefixMod d (eSplit.symm (u, a))) =
          (∑ a : Fin P, (tiltZ θ / 2) ^ (a.val + 1)) *
            ∑ u : Fin (d - 1) → Fin P,
              (tiltZ θ / 2) ^ (∑ j : Fin (d - 1), ((u j).val + 1)) *
                e3 (d - 1) (projThreePow (d - 1) d (Nat.sub_le d 1) ξ * syrPrefixMod (d - 1) u) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro a _
      rw [hexp_eq u a, he3_eq u a, pow_add]; ring
    rw [hfact]
    have ha_sum :
        ∑ a : Fin P, (tiltZ θ / 2) ^ (a.val + 1) =
          tiltPhi θ * (1 - (tiltZ θ / 2) ^ P) := by
      have h1 : ∑ a : Fin P, (tiltZ θ / 2) ^ (a.val + 1) =
          (tiltZ θ / 2) * ∑ a : Fin P, (tiltZ θ / 2) ^ a.val := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; rw [pow_succ']
      rw [h1]
      have hw_ne : tiltZ θ / 2 ≠ 1 := by
        intro h
        have := congrArg norm h
        rw [norm_tiltZ_div_two, norm_one] at this; norm_num at this
      rw [geom_sum_fin_complex P hw_ne]
      unfold tiltPhi
      have hne1 : (1 : ℂ) - tiltZ θ / 2 ≠ 0 := sub_ne_zero.mpr hw_ne.symm
      have hne2 : (2 : ℂ) - tiltZ θ ≠ 0 := two_sub_tiltZ_ne_zero θ
      field_simp [hne1, hne2]
    have hu_sum :
        ∑ u : Fin (d - 1) → Fin P,
            (tiltZ θ / 2) ^ (∑ j : Fin (d - 1), ((u j).val + 1)) *
              e3 (d - 1) (projThreePow (d - 1) d (Nat.sub_le d 1) ξ * syrPrefixMod (d - 1) u) =
          (1 - (tiltZ θ / 2) ^ P) ^ (d - 1) *
            syrCharTheta (d - 1) θ (projThreePow (d - 1) d (Nat.sub_le d 1) ξ) := by
      let eP : (Fin (d - 1) → Fin P) ≃ (Fin (d - 1) → Fin (3 * syrPeriod (d - 1))) :=
        Equiv.piCongrRight (fun _ => finCongr hP_eq)
      have hreidx :
          ∑ u : Fin (d - 1) → Fin P,
              (tiltZ θ / 2) ^ (∑ j : Fin (d - 1), ((u j).val + 1)) *
                e3 (d - 1) (projThreePow (d - 1) d (Nat.sub_le d 1) ξ * syrPrefixMod (d - 1) u) =
            ∑ u : Fin (d - 1) → Fin (3 * syrPeriod (d - 1)),
              (tiltZ θ / 2) ^ (∑ j : Fin (d - 1), ((u j).val + 1)) *
                e3 (d - 1) (projThreePow (d - 1) d (Nat.sub_le d 1) ξ * syrPrefixMod (d - 1) u) := by
        refine Fintype.sum_equiv eP _ _ (fun u => ?_)
        rfl
      rw [hreidx, syrCharTheta_period_scale (by omega : 1 ≤ d - 1) (by decide : 1 ≤ 3) θ _]
      rw [← hP_eq]
    rw [ha_sum, hu_sum]
    have hden_ne : (1 : ℂ) - (tiltZ θ / 2) ^ P ≠ 0 :=
      one_sub_tiltZ_div_two_pow_ne_zero hP_pos θ
    have hpow_d : (1 - (tiltZ θ / 2) ^ P) ^ d =
        (1 - (tiltZ θ / 2) ^ P) * (1 - (tiltZ θ / 2) ^ P) ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega]
      rw [pow_succ']
    have hpow_ne : (1 - (tiltZ θ / 2) ^ P) ^ (d - 1) ≠ 0 := pow_ne_zero _ hden_ne
    dsimp only [P] at hpow_d hden_ne hpow_ne ⊢
    rw [hpow_d]
    have hcancel :
        (((1 - (tiltZ θ / 2) ^ syrPeriod d) * (1 - (tiltZ θ / 2) ^ syrPeriod d) ^ (d - 1))⁻¹) *
          (tiltPhi θ * (1 - (tiltZ θ / 2) ^ syrPeriod d) *
            ((1 - (tiltZ θ / 2) ^ syrPeriod d) ^ (d - 1) *
              syrCharTheta (d - 1) θ (projThreePow (d - 1) d (Nat.sub_le d 1) ξ))) =
        tiltPhi θ * syrCharTheta (d - 1) θ (projThreePow (d - 1) d (Nat.sub_le d 1) ξ) := by
      field_simp [hden_ne, hpow_ne]
    exact hcancel

theorem syrCharTheta_three_pow_mul {v d : ℕ} (hvd : v ≤ d) (θ : ℝ) (ξ : ZMod (3 ^ d)) :
    syrCharTheta d θ ((3 : ZMod (3 ^ d)) ^ v * ξ) =
      (tiltPhi θ) ^ v * syrCharTheta (d - v) θ (projThreePow (d - v) d (Nat.sub_le d v) ξ) := by
  induction v generalizing d with
  | zero =>
    simp [projThreePow_refl]
  | succ v ih =>
    have hd1 : 1 ≤ d := by omega
    have hsplit : (3 : ZMod (3 ^ d)) ^ (v + 1) * ξ = 3 * ((3 : ZMod (3 ^ d)) ^ v * ξ) := by
      rw [pow_succ']; ring
    rw [hsplit, syrCharTheta_three_mul hd1 θ, map_mul, map_pow, map_ofNat]
    have hih := ih (by omega : v ≤ d - 1) (projThreePow (d - 1) d (Nat.sub_le d 1) ξ)
    rw [hih, projThreePow_trans]
    have hsub : d - 1 - v = d - (v + 1) := by omega
    have hcast : ∀ (a b : ℕ) (hab : a = b) (ha : a ≤ d) (hb : b ≤ d),
        syrCharTheta a θ (projThreePow a d ha ξ) = syrCharTheta b θ (projThreePow b d hb ξ) := by
      rintro a _ rfl _ _; rfl
    rw [hcast (d - 1 - v) (d - (v + 1)) hsub (le_trans (Nat.sub_le (d - 1) v) (Nat.sub_le d 1)) (Nat.sub_le d (v + 1))]
    rw [pow_succ']; ring

theorem norm_syrCharTheta_three_pow_mul_le {v d : ℕ} (hvd : v ≤ d) (θ : ℝ) (ξ : ZMod (3 ^ d)) :
    ‖syrCharTheta d θ ((3 : ZMod (3 ^ d)) ^ v * ξ)‖ ≤
      ‖syrCharTheta (d - v) θ (projThreePow (d - v) d (Nat.sub_le d v) ξ)‖ := by
  rw [syrCharTheta_three_pow_mul hvd θ ξ, norm_mul, norm_pow]
  have h1 : ‖tiltPhi θ‖ ^ v ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_tiltPhi_le_one θ)
  calc
    ‖tiltPhi θ‖ ^ v * ‖syrCharTheta (d - v) θ (projThreePow (d - v) d (Nat.sub_le d v) ξ)‖
        ≤ 1 * ‖syrCharTheta (d - v) θ (projThreePow (d - v) d (Nat.sub_le d v) ξ)‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = _ := one_mul _

/-- **Lemma 1.5 (Exact Two-Term Functional Equation)**:
`F_{d, θ}(2ξ) = (z / 2) * F_{d, θ}(ξ) + (z / 2) * e3 d ξ * F_{d - 1, θ}(proj ξ)`. -/
theorem syrCharTheta_two_mul {d : ℕ} (hd : 1 ≤ d) (θ : ℝ) (ξ : ZMod (3 ^ d)) :
    syrCharTheta d θ (2 * ξ) =
      (tiltZ θ / 2) * syrCharTheta d θ ξ +
        (tiltZ θ / 2) * e3 d ξ *
          syrCharTheta (d - 1) θ (projThreePow (d - 1) d (Nat.sub_le d 1) ξ) := by
  set P := syrPeriod d
  have hP_pos : 0 < P := syrPeriod_pos hd
  have hP_ge2 : 2 ≤ P := syrPeriod_ge_two hd
  let eHead : (Fin d → Fin P) ≃ Fin P × (Fin (d - 1) → Fin P) :=
    { toFun := fun t => (t ⟨0, by omega⟩, fun j => t ⟨j.val + 1, by omega⟩)
      invFun := fun p i =>
        if h : i.val = 0 then p.1 else p.2 ⟨i.val - 1, by have := i.isLt; omega⟩
      left_inv := fun t => by
        funext i; dsimp only; split_ifs with h
        · congr 1; exact Fin.ext h.symm
        · congr 1; ext; dsimp only; omega
      right_inv := fun ⟨a, u⟩ => by
        ext
        · dsimp only; simp
        · dsimp only; simp }
  have hsyr_head : ∀ (a : Fin P) (u : Fin (d - 1) → Fin P),
      syrPrefixMod d (eHead.symm (a, u)) =
        inv2ModThreePow d ^ (a.val + 1) * (1 + 3 * syrPrefixMod d u) := by
    intro a u
    unfold syrPrefixMod
    have hd_eq : d = (d - 1) + 1 := by omega
    have hsum_cast :
        ∑ r : Fin d, (3 : ZMod (3 ^ d)) ^ r.val *
            inv2ModThreePow d ^ tupleSliceSum (eHead.symm (a, u)) 0 (r.val + 1) =
          ∑ r : Fin ((d - 1) + 1), (3 : ZMod (3 ^ d)) ^ r.val *
            inv2ModThreePow d ^ tupleSliceSum (eHead.symm (a, u)) 0 (r.val + 1) :=
      Fintype.sum_equiv (finCongr hd_eq) _ _ (fun _ => rfl)
    rw [hsum_cast, Fin.sum_univ_succ]
    have hslice0 : tupleSliceSum (eHead.symm (a, u)) 0 1 = a.val + 1 := by
      unfold tupleSliceSum
      have hf : Finset.univ.filter (fun i : Fin d => 0 ≤ i.val ∧ i.val < 1) = {⟨0, by omega⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hf, Finset.sum_singleton]
      dsimp only [eHead]; simp
    have hslice_succ : ∀ s : Fin (d - 1),
        tupleSliceSum (eHead.symm (a, u)) 0 (s.val + 1 + 1) =
          (a.val + 1) + tupleSliceSum u 0 (s.val + 1) := by
      intro s
      unfold tupleSliceSum
      have hf : Finset.univ.filter (fun i : Fin d => 0 ≤ i.val ∧ i.val < s.val + 1 + 1) =
          insert ⟨0, by omega⟩
            (Finset.univ.filter (fun i : Fin d => 1 ≤ i.val ∧ i.val < s.val + 1 + 1)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hf, Finset.sum_insert (by simp)]
      congr 1
      refine Finset.sum_bij (fun (i : Fin d) _ => (⟨i.val - 1, by have := i.isLt; have := s.isLt; omega⟩ : Fin (d - 1)))
        ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j.val + 1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
          by ext; dsimp only; omega⟩
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        dsimp only [eHead]
        simp [show i.val ≠ 0 by omega]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, hslice0, mul_add, mul_one, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro s _
    rw [hslice_succ s, pow_add, pow_succ']; ring
  have hexp_head : ∀ (a : Fin P) (u : Fin (d - 1) → Fin P),
      ∑ j : Fin d, ((eHead.symm (a, u) j).val + 1) =
        (a.val + 1) + ∑ j : Fin (d - 1), ((u j).val + 1) := by
    intro a u
    have hd_eq : d = (d - 1) + 1 := by omega
    have hcast :
        ∑ j : Fin d, ((eHead.symm (a, u) j).val + 1) =
          ∑ j : Fin ((d - 1) + 1), ((eHead.symm (a, u) ⟨j.val, by omega⟩).val + 1) :=
      Fintype.sum_equiv (finCongr hd_eq) _ _ (fun _ => rfl)
    rw [hcast, Fin.sum_univ_succ]
    rfl
  let R : ZMod (3 ^ d) → ℂ := fun η =>
    ∑ u : Fin (d - 1) → Fin P,
      (tiltZ θ / 2) ^ (∑ j : Fin (d - 1), ((u j).val + 1)) * e3 d (3 * η * syrPrefixMod d u)
  let G : ZMod (3 ^ d) → ℂ := fun η => e3 d η * R η
  let S : ZMod (3 ^ d) → ℂ := fun η =>
    ∑ t : Fin d → Fin P, (tiltZ θ / 2) ^ (∑ j : Fin d, ((t j).val + 1)) * e3 d (η * syrPrefixMod d t)
  have hS_eq : ∀ η : ZMod (3 ^ d),
      S η = ∑ a : Fin P, (tiltZ θ / 2) ^ (a.val + 1) * G (η * inv2ModThreePow d ^ (a.val + 1)) := by
    intro η
    dsimp only [S]
    rw [← Equiv.sum_comp eHead.symm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a _
    dsimp only [G, R]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u _
    rw [hsyr_head a u, hexp_head a u, pow_add]
    have harg : η * (inv2ModThreePow d ^ (a.val + 1) * (1 + 3 * syrPrefixMod d u)) =
        η * inv2ModThreePow d ^ (a.val + 1) + 3 * (η * inv2ModThreePow d ^ (a.val + 1)) * syrPrefixMod d u := by
      ring
    rw [harg, e3_add]; ring
  -- Shift-cancel `S (2 * ξ) - (z / 2) * S ξ` along `a ∈ Fin P`.
  have hdiff : S (2 * ξ) - (tiltZ θ / 2) * S ξ =
      (tiltZ θ / 2) * (1 - (tiltZ θ / 2) ^ P) * G ξ := by
    rw [hS_eq (2 * ξ), hS_eq ξ, Finset.mul_sum]
    have hP_eq : P = (P - 1) + 1 := by omega
    have hL :
        ∑ a : Fin P, (tiltZ θ / 2) ^ (a.val + 1) * G (2 * ξ * inv2ModThreePow d ^ (a.val + 1)) =
          (tiltZ θ / 2) * G ξ +
            ∑ r : Fin (P - 1),
              (tiltZ θ / 2) ^ (r.val + 2) * G (ξ * inv2ModThreePow d ^ (r.val + 1)) := by
      have hcast :
          ∑ a : Fin P, (tiltZ θ / 2) ^ (a.val + 1) * G (2 * ξ * inv2ModThreePow d ^ (a.val + 1)) =
            ∑ a : Fin ((P - 1) + 1),
              (tiltZ θ / 2) ^ (a.val + 1) * G (2 * ξ * inv2ModThreePow d ^ (a.val + 1)) :=
        Fintype.sum_equiv (finCongr hP_eq) _ _ (fun _ => rfl)
      rw [hcast, Fin.sum_univ_succ]
      congr 1
      · simp only [Fin.val_zero, zero_add, pow_one]
        have h2i : (2 : ZMod (3 ^ d)) * ξ * inv2ModThreePow d = ξ := by
          calc (2 : ZMod (3 ^ d)) * ξ * inv2ModThreePow d
              = (2 * inv2ModThreePow d) * ξ := by ring
            _ = ξ := by rw [two_mul_inv2ModThreePow, one_mul]
        rw [h2i]
      · apply Finset.sum_congr rfl; intro r _
        simp only [Fin.val_succ]
        have h2i : (2 : ZMod (3 ^ d)) * ξ * inv2ModThreePow d ^ (r.val + 1 + 1) =
            ξ * inv2ModThreePow d ^ (r.val + 1) := by
          rw [pow_succ']
          calc (2 : ZMod (3 ^ d)) * ξ * (inv2ModThreePow d * inv2ModThreePow d ^ (r.val + 1))
              = (2 * inv2ModThreePow d) * (ξ * inv2ModThreePow d ^ (r.val + 1)) := by ring
            _ = ξ * inv2ModThreePow d ^ (r.val + 1) := by rw [two_mul_inv2ModThreePow, one_mul]
        rw [h2i]
    have hR :
        ∑ a : Fin P, (tiltZ θ / 2) * ((tiltZ θ / 2) ^ (a.val + 1) * G (ξ * inv2ModThreePow d ^ (a.val + 1))) =
          (∑ r : Fin (P - 1),
              (tiltZ θ / 2) ^ (r.val + 2) * G (ξ * inv2ModThreePow d ^ (r.val + 1))) +
            (tiltZ θ / 2) * (tiltZ θ / 2) ^ P * G ξ := by
      have hcast :
          ∑ a : Fin P, (tiltZ θ / 2) * ((tiltZ θ / 2) ^ (a.val + 1) * G (ξ * inv2ModThreePow d ^ (a.val + 1))) =
            ∑ a : Fin ((P - 1) + 1),
              (tiltZ θ / 2) * ((tiltZ θ / 2) ^ (a.val + 1) * G (ξ * inv2ModThreePow d ^ (a.val + 1))) :=
        Fintype.sum_equiv (finCongr hP_eq) _ _ (fun _ => rfl)
      rw [hcast, Fin.sum_univ_castSucc]
      congr 1
      · apply Finset.sum_congr rfl; intro r _
        simp only [Fin.val_castSucc]; rw [← mul_assoc, ← pow_succ']
      · simp only [Fin.val_last, show P - 1 + 1 = P by omega]
        rw [inv2ModThreePow_pow_syrPeriod hd, mul_one, mul_assoc]
    rw [hL, hR]; ring
  have hR_eval : R ξ = (1 - (tiltZ θ / 2) ^ P) ^ (d - 1) *
      syrCharTheta (d - 1) θ (projThreePow (d - 1) d (Nat.sub_le d 1) ξ) := by
    by_cases hd1 : d = 1
    · subst hd1
      simp only [Nat.sub_self, pow_zero, one_mul]
      rw [syrCharTheta_zero_dim]
      dsimp only [R]
      have : (Finset.univ : Finset (Fin 0 → Fin P)) = {Fin.elim0} := by
        ext u; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext i; exact Fin.elim0 i
      rw [this, Finset.sum_singleton]
      simp [syrPrefixMod, e3_zero]
    · have hd2 : 2 ≤ d := by omega
      have hP_eq : P = 3 * syrPeriod (d - 1) := syrPeriod_succ_eq hd2
      dsimp only [R]
      have hrew :
          ∑ u : Fin (d - 1) → Fin P,
              (tiltZ θ / 2) ^ (∑ j : Fin (d - 1), ((u j).val + 1)) * e3 d (3 * ξ * syrPrefixMod d u) =
            ∑ u : Fin (d - 1) → Fin (3 * syrPeriod (d - 1)),
              (tiltZ θ / 2) ^ (∑ j : Fin (d - 1), ((u j).val + 1)) *
                e3 (d - 1) (projThreePow (d - 1) d (Nat.sub_le d 1) ξ * syrPrefixMod (d - 1) u) := by
        let eP : (Fin (d - 1) → Fin P) ≃ (Fin (d - 1) → Fin (3 * syrPeriod (d - 1))) :=
          Equiv.piCongrRight (fun _ => finCongr hP_eq)
        refine Fintype.sum_equiv eP _ _ (fun u => ?_)
        congr 1
        have h31 : 3 * ξ * syrPrefixMod d u = (3 : ZMod (3 ^ d)) ^ 1 * (ξ * syrPrefixMod d u) := by ring
        rw [h31, e3_three_pow_mul hd, map_mul, projThreePow_syrPrefixMod]
        rfl
      rw [hrew, syrCharTheta_period_scale (by omega : 1 ≤ d - 1) (by decide : 1 ≤ 3) θ _]
      rw [hP_eq]
  -- Divide `hdiff` by `(1 - (z / 2)^P)^d`.
  have hF_eq : ∀ η : ZMod (3 ^ d),
      syrCharTheta d θ η = ((1 - (tiltZ θ / 2) ^ P) ^ d)⁻¹ * S η := by
    intro η; unfold syrCharTheta; simp only [show d ≠ 0 by omega, ↓reduceIte]; rfl
  rw [hF_eq (2 * ξ), hF_eq ξ]
  have hden_ne : (1 : ℂ) - (tiltZ θ / 2) ^ P ≠ 0 :=
    one_sub_tiltZ_div_two_pow_ne_zero hP_pos θ
  have hpow_d : (1 - (tiltZ θ / 2) ^ P) ^ d =
      (1 - (tiltZ θ / 2) ^ P) * (1 - (tiltZ θ / 2) ^ P) ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega]
    rw [pow_succ']
  have hpow_ne : (1 - (tiltZ θ / 2) ^ P) ^ (d - 1) ≠ 0 := pow_ne_zero _ hden_ne
  have hS2 : S (2 * ξ) = (tiltZ θ / 2) * S ξ +
      (tiltZ θ / 2) * (1 - (tiltZ θ / 2) ^ P) * (e3 d ξ * R ξ) := by
    dsimp only [G] at hdiff; linear_combination hdiff
  rw [hS2, hR_eval, hpow_d]
  field_simp [hden_ne, hpow_ne]

/-- **Exact `z^2`-Factored Two-Step Functional Equation**:
`F_{d,θ}(4ξ) = (z/2)^2 [ F_{d,θ}(ξ) + (e_3(d,ξ) + e_3(d,2ξ)) F_{d-1,θ}(proj ξ) + e_3(d,2ξ) e_3(d-1,proj ξ) F_{d-2,θ}(proj^2 ξ) ]`. -/
theorem syrCharTheta_four_mul {d : ℕ} (hd : 2 ≤ d) (θ : ℝ) (ξ : ZMod (3 ^ d)) :
    syrCharTheta d θ (4 * ξ) =
      (tiltZ θ / 2) ^ 2 *
        (syrCharTheta d θ ξ +
          (e3 d ξ + e3 d (2 * ξ)) *
            syrCharTheta (d - 1) θ (projThreePow (d - 1) d (Nat.sub_le d 1) ξ) +
          e3 d (2 * ξ) * e3 (d - 1) (projThreePow (d - 1) d (Nat.sub_le d 1) ξ) *
            syrCharTheta (d - 2) θ (projThreePow (d - 2) d (Nat.sub_le d 2) ξ)) := by
  have hd1 : 1 ≤ d := by omega
  have hd_sub1 : 1 ≤ d - 1 := by omega
  have h4 : (4 : ZMod (3 ^ d)) * ξ = 2 * (2 * ξ) := by ring
  rw [h4, syrCharTheta_two_mul hd1 θ (2 * ξ), syrCharTheta_two_mul hd1 θ ξ, map_mul, map_ofNat]
  rw [syrCharTheta_two_mul hd_sub1 θ (projThreePow (d - 1) d (Nat.sub_le d 1) ξ)]
  rw [projThreePow_trans]
  have hcast : ∀ (a b : ℕ) (hab : a = b) (ha : a ≤ d) (hb : b ≤ d),
      syrCharTheta a θ (projThreePow a d ha ξ) = syrCharTheta b θ (projThreePow b d hb ξ) := by
    rintro a _ rfl _ _; rfl
  rw [hcast (d - 1 - 1) (d - 2) (by omega)
    (le_trans (Nat.sub_le (d - 1) 1) (Nat.sub_le d 1)) (Nat.sub_le d 2)]
  ring

/-- **Lemma 1.6 (`θ`-Invariant Two-Step Cosine Contraction)**:
`‖F_{d,θ}(4ξ)‖ ≤ (1/4)‖F_{d,θ}(ξ)‖ + (1/2)|cos(π ξ.val / 3^d)|‖F_{d-1,θ}(proj ξ)‖ + (1/4)‖F_{d-2,θ}(proj^2 ξ)‖`,
with **zero `θ`-dependence** on the right-hand side! -/
theorem norm_syrCharTheta_four_mul_le {d : ℕ} (hd : 2 ≤ d) (θ : ℝ) (ξ : ZMod (3 ^ d)) :
    ‖syrCharTheta d θ (4 * ξ)‖ ≤
      (1 / 4 : ℝ) * ‖syrCharTheta d θ ξ‖ +
        (1 / 2 : ℝ) * |Real.cos (Real.pi * (ξ.val : ℝ) / ((3 ^ d : ℕ) : ℝ))| *
          ‖syrCharTheta (d - 1) θ (projThreePow (d - 1) d (Nat.sub_le d 1) ξ)‖ +
        (1 / 4 : ℝ) * ‖syrCharTheta (d - 2) θ (projThreePow (d - 2) d (Nat.sub_le d 2) ξ)‖ := by
  rw [syrCharTheta_four_mul hd θ ξ, norm_mul, norm_pow, norm_tiltZ_div_two]
  have hq : ((1 / 2 : ℝ) ^ 2) = (1 / 4 : ℝ) := by norm_num
  rw [hq]
  have htri1 := norm_add_le
    (syrCharTheta d θ ξ +
      (e3 d ξ + e3 d (2 * ξ)) *
        syrCharTheta (d - 1) θ (projThreePow (d - 1) d (Nat.sub_le d 1) ξ))
    (e3 d (2 * ξ) * e3 (d - 1) (projThreePow (d - 1) d (Nat.sub_le d 1) ξ) *
      syrCharTheta (d - 2) θ (projThreePow (d - 2) d (Nat.sub_le d 2) ξ))
  have htri2 := norm_add_le
    (syrCharTheta d θ ξ)
    ((e3 d ξ + e3 d (2 * ξ)) *
      syrCharTheta (d - 1) θ (projThreePow (d - 1) d (Nat.sub_le d 1) ξ))
  have ht2 :
      ‖(e3 d ξ + e3 d (2 * ξ)) *
          syrCharTheta (d - 1) θ (projThreePow (d - 1) d (Nat.sub_le d 1) ξ)‖ =
        2 * |Real.cos (Real.pi * (ξ.val : ℝ) / ((3 ^ d : ℕ) : ℝ))| *
          ‖syrCharTheta (d - 1) θ (projThreePow (d - 1) d (Nat.sub_le d 1) ξ)‖ := by
    rw [norm_mul, norm_add_e3_two_mul]
  have ht3 :
      ‖e3 d (2 * ξ) * e3 (d - 1) (projThreePow (d - 1) d (Nat.sub_le d 1) ξ) *
          syrCharTheta (d - 2) θ (projThreePow (d - 2) d (Nat.sub_le d 2) ξ)‖ =
        ‖syrCharTheta (d - 2) θ (projThreePow (d - 2) d (Nat.sub_le d 2) ξ)‖ := by
    rw [norm_mul, norm_mul, e3_norm, e3_norm, one_mul, one_mul]
  linarith

end TiltCharIdentities

/-!
## 2. Uniform Abstract Proposition 1.17 & `tao_prop_117_theta`

Reusing all public binomial, martingale, and integer-geometry theorems of `Collatz.TaoProp117`,
we prove that any family `G : (m : ℕ) → ZMod (3 ^ m) → ℝ` satisfying `0 ≤ G ≤ 1` and the
two-step cosine recurrence decays superpolynomially with a **universal** constant `C_A`
independent of `G`. Instantiating at `G m ξ := ‖syrCharTheta m θ ξ‖` gives `tao_prop_117_theta`.
-/

section UniformProp117

private noncomputable def valDropAbs (G : (m : ℕ) → ZMod (3 ^ m) → ℝ)
    (m : ℕ) (ξ₀ : ZMod (3 ^ m)) (t k : ℕ) : ℝ :=
  if m - k ≤ 1 then 1 else G (m - k) (freqDrop m ξ₀ t k)

private noncomputable def maxPrimAbs (G : (m : ℕ) → ZMod (3 ^ m) → ℝ) (m : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun ξ : ZMod (3 ^ m) => if ¬ ((3 : ZMod (3 ^ m)) ∣ ξ) then G m ξ else 0)

private noncomputable def weightedMaxAbs (G : (m : ℕ) → ZMod (3 ^ m) → ℝ) (A : ℕ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => max (weightedMaxAbs G A m) ((((m + 1 : ℕ) : ℝ) ^ A) * maxPrimAbs G (m + 1))

private theorem cos_pi_div_20_pos_th : 0 < Real.cos (Real.pi / 20) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private theorem maxPrimAbs_le_iff {G : (m : ℕ) → ZMod (3 ^ m) → ℝ} {m : ℕ} {B : ℝ}
    (hB : 0 ≤ B) :
    maxPrimAbs G m ≤ B ↔ ∀ ξ : ZMod (3 ^ m), ¬ ((3 : ZMod (3 ^ m)) ∣ ξ) → G m ξ ≤ B := by
  unfold maxPrimAbs
  rw [Finset.sup'_le_iff]
  constructor
  · intro h ξ hξ
    have := h ξ (Finset.mem_univ ξ)
    simpa [hξ] using this
  · intro h ξ _
    by_cases hξ : (3 : ZMod (3 ^ m)) ∣ ξ
    · simp only [hξ, not_true_eq_false, ↓reduceIte]; exact hB
    · simp only [hξ, not_false_eq_true, ↓reduceIte]; exact h ξ hξ

private theorem le_maxPrimAbs {G : (m : ℕ) → ZMod (3 ^ m) → ℝ} {m : ℕ} {ξ : ZMod (3 ^ m)}
    (hξ : ¬ ((3 : ZMod (3 ^ m)) ∣ ξ)) :
    G m ξ ≤ maxPrimAbs G m := by
  unfold maxPrimAbs
  have h := Finset.le_sup'
    (f := fun η : ZMod (3 ^ m) => if ¬ ((3 : ZMod (3 ^ m)) ∣ η) then G m η else 0)
    (Finset.mem_univ ξ)
  simp only [hξ, not_false_eq_true, ↓reduceIte] at h
  exact h

private theorem maxPrimAbs_le_one {G : (m : ℕ) → ZMod (3 ^ m) → ℝ}
    (hG_le1 : ∀ m ξ, G m ξ ≤ 1) (m : ℕ) : maxPrimAbs G m ≤ 1 :=
  (maxPrimAbs_le_iff zero_le_one).mpr (fun ξ _ => hG_le1 m ξ)

private theorem weightedMaxAbs_ge_one (G : (m : ℕ) → ZMod (3 ^ m) → ℝ) (A m : ℕ) :
    1 ≤ weightedMaxAbs G A m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact le_trans ih (le_max_left _ _)

private theorem weightedMaxAbs_pos (G : (m : ℕ) → ZMod (3 ^ m) → ℝ) (A m : ℕ) :
    0 < weightedMaxAbs G A m :=
  lt_of_lt_of_le zero_lt_one (weightedMaxAbs_ge_one G A m)

private theorem weightedMaxAbs_mono (G : (m : ℕ) → ZMod (3 ^ m) → ℝ) (A : ℕ) {r m : ℕ}
    (h : r ≤ m) : weightedMaxAbs G A r ≤ weightedMaxAbs G A m := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih => exact le_trans ih (le_max_left _ _)

private theorem pow_mul_maxPrimAbs_le_weightedMaxAbs (G : (m : ℕ) → ZMod (3 ^ m) → ℝ)
    (A : ℕ) {r m : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) :
    (r : ℝ) ^ A * maxPrimAbs G r ≤ weightedMaxAbs G A m := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  exact le_trans (le_max_right (weightedMaxAbs G A r') _) (weightedMaxAbs_mono G A hrm)

private theorem weightedMaxAbs_le_pow {G : (m : ℕ) → ZMod (3 ^ m) → ℝ}
    (hG_le1 : ∀ m ξ, G m ξ ≤ 1) (A m : ℕ) :
    weightedMaxAbs G A m ≤ max 1 ((m : ℝ) ^ A) := by
  induction m with
  | zero => simp [weightedMaxAbs]
  | succ m ih =>
    change max (weightedMaxAbs G A m) ((((m + 1 : ℕ) : ℝ) ^ A) * maxPrimAbs G (m + 1)) ≤
      max 1 (((m + 1 : ℕ) : ℝ) ^ A)
    apply max_le
    · refine le_trans ih (max_le (le_max_left _ _) ?_)
      exact le_trans (pow_le_pow_left₀ (Nat.cast_nonneg m) (by exact_mod_cast Nat.le_succ m) A)
        (le_max_right _ _)
    · refine le_trans ?_ (le_max_right _ _)
      calc (((m + 1 : ℕ) : ℝ) ^ A) * maxPrimAbs G (m + 1)
          ≤ (((m + 1 : ℕ) : ℝ) ^ A) * 1 :=
            mul_le_mul_of_nonneg_left (maxPrimAbs_le_one hG_le1 _) (by positivity)
        _ = ((m + 1 : ℕ) : ℝ) ^ A := mul_one _

private theorem weightedMaxAbs_le_of_step_lt {G : (m : ℕ) → ZMod (3 ^ m) → ℝ} {A m₀ : ℕ}
    (hstep : ∀ m : ℕ, m₀ < m → (m : ℝ) ^ A * maxPrimAbs G m < weightedMaxAbs G A m) (m : ℕ) :
    weightedMaxAbs G A m ≤ weightedMaxAbs G A m₀ := by
  induction m with
  | zero => exact weightedMaxAbs_mono G A (Nat.zero_le m₀)
  | succ m ih =>
    by_cases hle : m + 1 ≤ m₀
    · exact weightedMaxAbs_mono G A hle
    · have hgt : m₀ < m + 1 := by omega
      have hlt := hstep (m + 1) hgt
      change max (weightedMaxAbs G A m) ((((m + 1 : ℕ) : ℝ) ^ A) * maxPrimAbs G (m + 1)) ≤ _
      have heq : max (weightedMaxAbs G A m) ((((m + 1 : ℕ) : ℝ) ^ A) * maxPrimAbs G (m + 1)) =
          weightedMaxAbs G A m := by
        apply max_eq_left
        by_contra hnot
        push Not at hnot
        have hmax : max (weightedMaxAbs G A m) ((((m + 1 : ℕ) : ℝ) ^ A) * maxPrimAbs G (m + 1)) =
            (((m + 1 : ℕ) : ℝ) ^ A) * maxPrimAbs G (m + 1) := max_eq_right (le_of_lt hnot)
        change (((m + 1 : ℕ) : ℝ) ^ A) * maxPrimAbs G (m + 1) <
          max (weightedMaxAbs G A m) ((((m + 1 : ℕ) : ℝ) ^ A) * maxPrimAbs G (m + 1)) at hlt
        rw [hmax] at hlt
        exact lt_irrefl _ hlt
      rw [heq]
      exact ih

private theorem valDropAbs_nonneg {G : (m : ℕ) → ZMod (3 ^ m) → ℝ}
    (hG_nn : ∀ m ξ, 0 ≤ G m ξ) (m : ℕ) (ξ₀ : ZMod (3 ^ m)) (t k : ℕ) :
    0 ≤ valDropAbs G m ξ₀ t k := by
  unfold valDropAbs; split_ifs
  · norm_num
  · exact hG_nn _ _

private theorem valDropAbs_le_one {G : (m : ℕ) → ZMod (3 ^ m) → ℝ}
    (hG_le1 : ∀ m ξ, G m ξ ≤ 1) (m : ℕ) (ξ₀ : ZMod (3 ^ m)) (t k : ℕ) :
    valDropAbs G m ξ₀ t k ≤ 1 := by
  unfold valDropAbs; split_ifs
  · exact le_rfl
  · exact hG_le1 _ _

private theorem valDropAbs_step_le {G : (m : ℕ) → ZMod (3 ^ m) → ℝ}
    (hG_nn : ∀ m ξ, 0 ≤ G m ξ) (hG_le1 : ∀ m ξ, G m ξ ≤ 1)
    (hG_step : ∀ m, 2 ≤ m → ∀ η : ZMod (3 ^ m),
      G m (4 * η) ≤
        (1 / 4 : ℝ) * G m η +
        (1 / 2 : ℝ) * |Real.cos (Real.pi * (η.val : ℝ) / ((3 ^ m : ℕ) : ℝ))| *
          G (m - 1) (projThreePow (m - 1) m (Nat.sub_le m 1) η) +
        (1 / 4 : ℝ) * G (m - 2) (projThreePow (m - 2) m (Nat.sub_le m 2) η))
    (m : ℕ) (ξ₀ : ZMod (3 ^ m)) (t k : ℕ) :
    valDropAbs G m ξ₀ t k ≤
      (1 / 4 : ℝ) * valDropAbs G m ξ₀ (t + 1) k +
        (1 / 2 : ℝ) * (if isWhiteDrop m ξ₀ t k then Real.cos (Real.pi / 20) else 1) *
          valDropAbs G m ξ₀ (t + 1) (k + 1) +
        (1 / 4 : ℝ) * valDropAbs G m ξ₀ (t + 1) (k + 2) := by
  by_cases hbd : m - k ≤ 1
  · have hbd1 : m - (k + 1) ≤ 1 := by omega
    have hbd2 : m - (k + 2) ≤ 1 := by omega
    have hnotw : ¬ isWhiteDrop m ξ₀ t k := by unfold isWhiteDrop; omega
    simp only [valDropAbs, hbd, hbd1, hbd2, hnotw, ↓reduceIte]
    ring_nf; exact le_rfl
  · have hge2 : 2 ≤ m - k := by omega
    have hval0 : valDropAbs G m ξ₀ t k = G (m - k) (freqDrop m ξ₀ t k) := by
      unfold valDropAbs; simp [hbd]
    rw [hval0]
    let η : ZMod (3 ^ (m - k)) := freqDrop m ξ₀ (t + 1) k
    have h4η : 4 * η = freqDrop m ξ₀ t k := freqDrop_four_mul m ξ₀ t k
    have hexp := hG_step (m - k) hge2 η
    rw [h4η] at hexp
    have h0 : G (m - k) η ≤ valDropAbs G m ξ₀ (t + 1) k := by
      unfold valDropAbs; simp [hbd, η]
    have hG_congr : ∀ {a b : ℕ} (hab : a = b) (x : ZMod (3 ^ a)) (y : ZMod (3 ^ b)),
        (ZMod.castHom (Nat.pow_dvd_pow 3 (le_of_eq hab.symm)) (ZMod (3 ^ b)) x = y) →
        G a x = G b y := by
      rintro a _ rfl x y hxy; simp at hxy; rw [hxy]
    have h1 : G (m - k - 1) (projThreePow (m - k - 1) (m - k) (Nat.sub_le (m - k) 1) η) ≤
        valDropAbs G m ξ₀ (t + 1) (k + 1) := by
      have heq1 : G (m - k - 1) (projThreePow (m - k - 1) (m - k) (Nat.sub_le (m - k) 1) η) =
          G (m - (k + 1)) (freqDrop m ξ₀ (t + 1) (k + 1)) := by
        apply hG_congr (by omega : m - k - 1 = m - (k + 1))
        unfold projThreePow η
        rw [← RingHom.comp_apply, ZMod.castHom_comp]
        exact freqDrop_castHom ξ₀ (Nat.le_succ k)
      rw [heq1]
      unfold valDropAbs; split_ifs
      · exact hG_le1 _ _
      · exact le_rfl
    have h2 : G (m - k - 2) (projThreePow (m - k - 2) (m - k) (Nat.sub_le (m - k) 2) η) ≤
        valDropAbs G m ξ₀ (t + 1) (k + 2) := by
      have heq2 : G (m - k - 2) (projThreePow (m - k - 2) (m - k) (Nat.sub_le (m - k) 2) η) =
          G (m - (k + 2)) (freqDrop m ξ₀ (t + 1) (k + 2)) := by
        apply hG_congr (by omega : m - k - 2 = m - (k + 2))
        unfold projThreePow η
        rw [← RingHom.comp_apply, ZMod.castHom_comp]
        exact freqDrop_castHom ξ₀ (by omega : k ≤ k + 2)
      rw [heq2]
      unfold valDropAbs; split_ifs
      · exact hG_le1 _ _
      · exact le_rfl
    have hcos : |Real.cos (Real.pi * (η.val : ℝ) / ((3 ^ (m - k) : ℕ) : ℝ))| ≤
        if isWhiteDrop m ξ₀ t k then Real.cos (Real.pi / 20) else 1 := by
      split_ifs with hw
      · exact abs_cos_le_of_not_isSmallAngle (by omega) hw.2
      · exact Real.abs_cos_le_one _
    have hcos_nn : 0 ≤ if isWhiteDrop m ξ₀ t k then Real.cos (Real.pi / 20) else 1 := by
      split_ifs
      · exact le_of_lt cos_pi_div_20_pos_th
      · norm_num
    have hmid :
        |Real.cos (Real.pi * (η.val : ℝ) / ((3 ^ (m - k) : ℕ) : ℝ))| *
          G (m - k - 1) (projThreePow (m - k - 1) (m - k) (Nat.sub_le (m - k) 1) η) ≤
        (if isWhiteDrop m ξ₀ t k then Real.cos (Real.pi / 20) else 1) *
          valDropAbs G m ξ₀ (t + 1) (k + 1) :=
      mul_le_mul hcos h1 (hG_nn _ _) hcos_nn
    linarith

private theorem valDropAbs_le_binom_sum {G : (m : ℕ) → ZMod (3 ^ m) → ℝ}
    (hG_nn : ∀ m ξ, 0 ≤ G m ξ) (hG_le1 : ∀ m ξ, G m ξ ≤ 1)
    (hG_step : ∀ m, 2 ≤ m → ∀ η : ZMod (3 ^ m),
      G m (4 * η) ≤
        (1 / 4 : ℝ) * G m η +
        (1 / 2 : ℝ) * |Real.cos (Real.pi * (η.val : ℝ) / ((3 ^ m : ℕ) : ℝ))| *
          G (m - 1) (projThreePow (m - 1) m (Nat.sub_le m 1) η) +
        (1 / 4 : ℝ) * G (m - 2) (projThreePow (m - 2) m (Nat.sub_le m 2) η))
    (m : ℕ) (ξ₀ : ZMod (3 ^ m)) (t₀ k₀ T : ℕ) :
    valDropAbs G m ξ₀ t₀ k₀ ≤
      ∑ k ∈ Finset.range (2 * T + 1), binomProb T k * valDropAbs G m ξ₀ (t₀ + T) (k₀ + k) := by
  induction T with
  | zero =>
    simp [binomProb]
  | succ T ih =>
    have hplain : ∀ t k,
        valDropAbs G m ξ₀ t k ≤
          (1 / 4 : ℝ) * valDropAbs G m ξ₀ (t + 1) k +
          (1 / 2 : ℝ) * valDropAbs G m ξ₀ (t + 1) (k + 1) +
          (1 / 4 : ℝ) * valDropAbs G m ξ₀ (t + 1) (k + 2) := by
      intro t k
      have hst := valDropAbs_step_le hG_nn hG_le1 hG_step m ξ₀ t k
      have hif : (if isWhiteDrop m ξ₀ t k then Real.cos (Real.pi / 20) else 1) ≤ 1 := by
        split_ifs
        · exact Real.cos_le_one _
        · exact le_rfl
      have hmid := mul_le_mul_of_nonneg_right hif (valDropAbs_nonneg hG_nn m ξ₀ (t + 1) (k + 1))
      linarith
    refine le_trans ih ?_
    have hstep_sum :
        ∑ k ∈ Finset.range (2 * T + 1), binomProb T k * valDropAbs G m ξ₀ (t₀ + T) (k₀ + k) ≤
          ∑ k ∈ Finset.range (2 * T + 1), binomProb T k *
            ((1 / 4 : ℝ) * valDropAbs G m ξ₀ (t₀ + (T + 1)) (k₀ + k) +
             (1 / 2 : ℝ) * valDropAbs G m ξ₀ (t₀ + (T + 1)) (k₀ + (k + 1)) +
             (1 / 4 : ℝ) * valDropAbs G m ξ₀ (t₀ + (T + 1)) (k₀ + (k + 2))) := by
      apply Finset.sum_le_sum; intro k _
      apply mul_le_mul_of_nonneg_left _ (binomProb_nonneg T k)
      have h := hplain (t₀ + T) (k₀ + k)
      simpa [Nat.add_assoc] using h
    refine le_trans hstep_sum ?_
    rw [sum_binomProb_succ T (fun k => valDropAbs G m ξ₀ (t₀ + (T + 1)) (k₀ + k))]

private theorem valDropAbs_le_walk_sum {G : (m : ℕ) → ZMod (3 ^ m) → ℝ}
    (hG_nn : ∀ m ξ, 0 ≤ G m ξ) (hG_le1 : ∀ m ξ, G m ξ ≤ 1)
    (hG_step : ∀ m, 2 ≤ m → ∀ η : ZMod (3 ^ m),
      G m (4 * η) ≤
        (1 / 4 : ℝ) * G m η +
        (1 / 2 : ℝ) * |Real.cos (Real.pi * (η.val : ℝ) / ((3 ^ m : ℕ) : ℝ))| *
          G (m - 1) (projThreePow (m - 1) m (Nat.sub_le m 1) η) +
        (1 / 4 : ℝ) * G (m - 2) (projThreePow (m - 2) m (Nat.sub_le m 2) η))
    (m : ℕ) (ξ₀ : ZMod (3 ^ m)) (P : ℕ) :
    ∀ t₀ k₀ : ℕ,
      valDropAbs G m ξ₀ t₀ k₀ ≤
        ∑ s : Fin P → Fin 3,
          pathWeight s * pathCost m ξ₀ t₀ k₀ s *
            valDropAbs G m ξ₀ (t₀ + P) (k₀ + prefixDrop s P) := by
  induction P with
  | zero =>
    intro t₀ k₀
    have hcard : (Finset.univ : Finset (Fin 0 → Fin 3)) = {Fin.elim0} := by
      ext s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext i; exact Fin.elim0 i
    rw [hcard, Finset.sum_singleton]
    simp [pathWeight, pathCost, prefixDrop]
  | succ P ih =>
    intro t₀ k₀
    have hstep := valDropAbs_step_le hG_nn hG_le1 hG_step m ξ₀ t₀ k₀
    have h0 := ih (t₀ + 1) k₀
    have h1 := ih (t₀ + 1) (k₀ + 1)
    have h2 := ih (t₀ + 1) (k₀ + 2)
    have hcos_nn : 0 ≤ if isWhiteDrop m ξ₀ t₀ k₀ then Real.cos (Real.pi / 20) else 1 := by
      split_ifs
      · exact le_of_lt cos_pi_div_20_pos_th
      · norm_num
    have hcomb :
        valDropAbs G m ξ₀ t₀ k₀ ≤
          (1 / 4 : ℝ) * (∑ s : Fin P → Fin 3,
              pathWeight s * pathCost m ξ₀ (t₀ + 1) k₀ s *
                valDropAbs G m ξ₀ (t₀ + 1 + P) (k₀ + prefixDrop s P)) +
          (1 / 2 : ℝ) * (if isWhiteDrop m ξ₀ t₀ k₀ then Real.cos (Real.pi / 20) else 1) *
            (∑ s : Fin P → Fin 3,
              pathWeight s * pathCost m ξ₀ (t₀ + 1) (k₀ + 1) s *
                valDropAbs G m ξ₀ (t₀ + 1 + P) (k₀ + 1 + prefixDrop s P)) +
          (1 / 4 : ℝ) * (∑ s : Fin P → Fin 3,
              pathWeight s * pathCost m ξ₀ (t₀ + 1) (k₀ + 2) s *
                valDropAbs G m ξ₀ (t₀ + 1 + P) (k₀ + 2 + prefixDrop s P)) := by
      have hm1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hcos_nn)
      linarith
    refine le_trans hcomb (le_of_eq ?_)
    conv_rhs => rw [sum_walk_succ]
    have hbranch : ∀ a : Fin 3,
        ∑ s : Fin P → Fin 3,
            pathWeight (Fin.cons a s) * pathCost m ξ₀ t₀ k₀ (Fin.cons a s) *
              valDropAbs G m ξ₀ (t₀ + (P + 1)) (k₀ + prefixDrop (Fin.cons a s) (P + 1)) =
          stepWeight a *
            (if isWhiteDrop m ξ₀ t₀ k₀ ∧ a.val = 1 then Real.cos (Real.pi / 20) else 1) *
            ∑ s : Fin P → Fin 3,
              pathWeight s * pathCost m ξ₀ (t₀ + 1) (k₀ + a.val) s *
                valDropAbs G m ξ₀ (t₀ + 1 + P) (k₀ + a.val + prefixDrop s P) := by
      intro a
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro s _
      rw [pathWeight_cons, pathCost_cons, prefixDrop_cons_succ]
      have ht : t₀ + (P + 1) = t₀ + 1 + P := by omega
      have hk : k₀ + (a.val + prefixDrop s P) = k₀ + a.val + prefixDrop s P := by omega
      rw [ht, hk]; ring
    rw [hbranch 0, hbranch 1, hbranch 2]
    simp only [stepWeight, Fin.val_zero, Fin.val_one, Fin.val_two, show ¬ ((0 : ℕ) = 1) by decide,
      show ¬ ((2 : ℕ) = 1) by decide, and_false, and_true, ↓reduceIte, add_zero, mul_one]

private theorem valDropAbs_le_weightedMax {G : (m : ℕ) → ZMod (3 ^ m) → ℝ} {A m : ℕ}
    {ξ₀ : ZMod (3 ^ m)} (hξ : ¬ ((3 : ZMod (3 ^ m)) ∣ ξ₀)) (t k : ℕ) :
    ((max (m - k) 1 : ℕ) : ℝ) ^ A * valDropAbs G m ξ₀ t k ≤ weightedMaxAbs G A m := by
  by_cases hbd : m - k ≤ 1
  · have hmax : max (m - k) 1 = 1 := max_eq_right hbd
    unfold valDropAbs
    simp only [hbd, ↓reduceIte, hmax, Nat.cast_one, one_pow, mul_one]
    exact weightedMaxAbs_ge_one G A m
  · have hmax : max (m - k) 1 = m - k := max_eq_left (by omega)
    unfold valDropAbs
    simp only [hbd, ↓reduceIte, hmax]
    have hprim : ¬ ((3 : ZMod (3 ^ (m - k))) ∣ freqDrop m ξ₀ t k) :=
      not_three_dvd_freqDrop hξ (by omega)
    have hle1 : G (m - k) (freqDrop m ξ₀ t k) ≤ maxPrimAbs G (m - k) := le_maxPrimAbs hprim
    have hle2 : ((m - k : ℕ) : ℝ) ^ A * G (m - k) (freqDrop m ξ₀ t k) ≤
        ((m - k : ℕ) : ℝ) ^ A * maxPrimAbs G (m - k) :=
      mul_le_mul_of_nonneg_left hle1 (by positivity)
    exact le_trans hle2 (pow_mul_maxPrimAbs_le_weightedMaxAbs G A (by omega) (Nat.sub_le m k))

private theorem bernoulli_height_ratio_th {A K m s : ℕ} (hK : 1 ≤ K) (hm : 1 ≤ m)
    (hbound : K * A * s ≤ m) :
    1 - 1 / (K : ℝ) ≤ (((m - s : ℕ) : ℝ) / (m : ℝ)) ^ A := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  by_cases hA : A = 0
  · subst hA; simp only [pow_zero]; linarith [div_nonneg zero_le_one (le_of_lt hK_pos)]
  · have hKA : 1 ≤ K * A := Nat.mul_pos hK (Nat.pos_of_ne_zero hA)
    have hs_le : s ≤ m := by nlinarith
    have hratio : ((m - s : ℕ) : ℝ) / (m : ℝ) = 1 - (s : ℝ) / (m : ℝ) := by
      rw [Nat.cast_sub hs_le, sub_div, div_self (ne_of_gt hm_pos)]
    rw [hratio]
    have hbern : 1 - (A : ℝ) * ((s : ℝ) / (m : ℝ)) ≤ (1 - (s : ℝ) / (m : ℝ)) ^ A := by
      have hsm : -((s : ℝ) / (m : ℝ)) ≥ -1 := by
        have : (s : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast hs_le)
        linarith
      have hb := one_add_mul_le_pow (a := -((s : ℝ) / (m : ℝ))) (by linarith) A
      simpa [sub_eq_add_neg, mul_neg] using hb
    have hAs : (A : ℝ) * ((s : ℝ) / (m : ℝ)) ≤ 1 / (K : ℝ) := by
      rw [mul_div_assoc', div_le_div_iff₀ hm_pos hK_pos, one_mul]
      have hcast : (K : ℝ) * (A : ℝ) * (s : ℝ) ≤ (m : ℝ) := by exact_mod_cast hbound
      linarith
    linarith

private theorem pow_mul_valDropAbs_le_of_drop_le {G : (m : ℕ) → ZMod (3 ^ m) → ℝ}
    (hG_nn : ∀ m ξ, 0 ≤ G m ξ) {A K m s : ℕ} {ξ₀ : ZMod (3 ^ m)}
    (hξ : ¬ ((3 : ZMod (3 ^ m)) ∣ ξ₀)) (hK : 2 ≤ K) (hA : 1 ≤ A) (hm : 1 ≤ m)
    (hbound : K * A * s ≤ m) {t k : ℕ} (hk : k ≤ s) :
    (1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDropAbs G m ξ₀ t k) ≤ weightedMaxAbs G A m := by
  have hKA : 2 ≤ K * A := by nlinarith
  have hs_lt : s < m := by nlinarith
  have hbern := bernoulli_height_ratio_th (by omega : 1 ≤ K) hm hbound
  have hratio_le : (((m - s : ℕ) : ℝ) / (m : ℝ)) ^ A ≤
      (((max (m - k) 1 : ℕ) : ℝ) / (m : ℝ)) ^ A := by
    apply pow_le_pow_left₀ (by positivity)
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hnat : m - s ≤ max (m - k) 1 := le_trans (by omega : m - s ≤ m - k) (le_max_left _ _)
    exact_mod_cast hnat
  have h1 : 1 - 1 / (K : ℝ) ≤ (((max (m - k) 1 : ℕ) : ℝ) / (m : ℝ)) ^ A :=
    le_trans hbern hratio_le
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hval_nn : 0 ≤ (m : ℝ) ^ A * valDropAbs G m ξ₀ t k :=
    mul_nonneg (by positivity) (valDropAbs_nonneg hG_nn m ξ₀ t k)
  calc
    (1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDropAbs G m ξ₀ t k)
        ≤ ((((max (m - k) 1 : ℕ) : ℝ) / (m : ℝ)) ^ A) * ((m : ℝ) ^ A * valDropAbs G m ξ₀ t k) :=
          mul_le_mul_of_nonneg_right h1 hval_nn
    _ = ((max (m - k) 1 : ℕ) : ℝ) ^ A * valDropAbs G m ξ₀ t k := by
          rw [div_pow]
          have hmA : (m : ℝ) ^ A ≠ 0 := by positivity
          field_simp
    _ ≤ weightedMaxAbs G A m := valDropAbs_le_weightedMax hξ t k

private theorem case1_white_contraction_abs {G : (m : ℕ) → ZMod (3 ^ m) → ℝ}
    (hG_nn : ∀ m ξ, 0 ≤ G m ξ) (hG_le1 : ∀ m ξ, G m ξ ≤ 1)
    (hG_step : ∀ m, 2 ≤ m → ∀ η : ZMod (3 ^ m),
      G m (4 * η) ≤
        (1 / 4 : ℝ) * G m η +
        (1 / 2 : ℝ) * |Real.cos (Real.pi * (η.val : ℝ) / ((3 ^ m : ℕ) : ℝ))| *
          G (m - 1) (projThreePow (m - 1) m (Nat.sub_le m 1) η) +
        (1 / 4 : ℝ) * G (m - 2) (projThreePow (m - 2) m (Nat.sub_le m 2) η))
    {A K m : ℕ} {ξ₀ : ZMod (3 ^ m)}
    (hξ : ¬ ((3 : ZMod (3 ^ m)) ∣ ξ₀)) (hA : 1 ≤ A) (hK : 4 ≤ K)
    (hK_delta : 1 / (K : ℝ) < (1 - gamma20) / 4)
    (hm : K * A * 2 ≤ m) (hwhite : isWhiteDrop m ξ₀ 0 0) :
    (m : ℝ) ^ A * valDropAbs G m ξ₀ 0 0 ≤ (1 - (1 - gamma20) / 8) * weightedMaxAbs G A m := by
  have hKA : 4 ≤ K * A := by nlinarith
  have hm1 : 1 ≤ m := by nlinarith
  have hstep := valDropAbs_step_le hG_nn hG_le1 hG_step m ξ₀ 0 0
  simp only [hwhite, ↓reduceIte, zero_add] at hstep
  have hKpos : (0 : ℝ) < 1 - 1 / (K : ℝ) := by
    have : (1 : ℝ) / (K : ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith
    linarith
  have hb0 := pow_mul_valDropAbs_le_of_drop_le hG_nn hξ (by omega) hA hm1 hm (t := 1) (k := 0) (by omega)
  have hb1 := pow_mul_valDropAbs_le_of_drop_le hG_nn hξ (by omega) hA hm1 hm (t := 1) (k := 1) (by omega)
  have hb2 := pow_mul_valDropAbs_le_of_drop_le hG_nn hξ (by omega) hA hm1 hm (t := 1) (k := 2) (by omega)
  have hmul : (1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDropAbs G m ξ₀ 0 0) ≤
      gamma20 * weightedMaxAbs G A m := by
    have hcos_nn : 0 ≤ Real.cos (Real.pi / 20) := le_of_lt cos_pi_div_20_pos_th
    have hscale :
        (1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDropAbs G m ξ₀ 0 0) ≤
          (1 / 4 : ℝ) * ((1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDropAbs G m ξ₀ 1 0)) +
            (1 / 2 : ℝ) * Real.cos (Real.pi / 20) *
              ((1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDropAbs G m ξ₀ 1 1)) +
            (1 / 4 : ℝ) * ((1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDropAbs G m ξ₀ 1 2)) := by
      have hmA_nn : 0 ≤ (1 - 1 / (K : ℝ)) * (m : ℝ) ^ A := mul_nonneg (le_of_lt hKpos) (by positivity)
      have := mul_le_mul_of_nonneg_left hstep hmA_nn
      linarith
    have hmid := mul_le_mul_of_nonneg_left hb1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hcos_nn)
    unfold gamma20; linarith
  have hδ0 : 0 < 1 - gamma20 := sub_pos.mpr gamma20_lt_one
  have hδ1 : 1 - gamma20 < 1 := by linarith [gamma20_pos]
  have hcomp : gamma20 ≤ (1 - 1 / (K : ℝ)) * (1 - (1 - gamma20) / 8) := by nlinarith
  have hM_nn : 0 ≤ weightedMaxAbs G A m := le_of_lt (weightedMaxAbs_pos G A m)
  have hfinal : (1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDropAbs G m ξ₀ 0 0) ≤
      (1 - 1 / (K : ℝ)) * ((1 - (1 - gamma20) / 8) * weightedMaxAbs G A m) := by
    calc (1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDropAbs G m ξ₀ 0 0)
        ≤ gamma20 * weightedMaxAbs G A m := hmul
      _ ≤ ((1 - 1 / (K : ℝ)) * (1 - (1 - gamma20) / 8)) * weightedMaxAbs G A m :=
          mul_le_mul_of_nonneg_right hcomp hM_nn
      _ = (1 - 1 / (K : ℝ)) * ((1 - (1 - gamma20) / 8) * weightedMaxAbs G A m) := by ring
  exact le_of_mul_le_mul_left hfinal hKpos

private theorem case2_small_black_contraction_abs {G : (m : ℕ) → ZMod (3 ^ m) → ℝ}
    (hG_nn : ∀ m ξ, 0 ≤ G m ξ) (hG_le1 : ∀ m ξ, G m ξ ≤ 1)
    (hG_step : ∀ m, 2 ≤ m → ∀ η : ZMod (3 ^ m),
      G m (4 * η) ≤
        (1 / 4 : ℝ) * G m η +
        (1 / 2 : ℝ) * |Real.cos (Real.pi * (η.val : ℝ) / ((3 ^ m : ℕ) : ℝ))| *
          G (m - 1) (projThreePow (m - 1) m (Nat.sub_le m 1) η) +
        (1 / 4 : ℝ) * G (m - 2) (projThreePow (m - 2) m (Nat.sub_le m 2) η))
    {A K m d : ℕ} {ξ₀ : ZMod (3 ^ m)} {w₀ : ℤ}
    (hξ : ¬ ((3 : ZMod (3 ^ m)) ∣ ξ₀)) (hA : 1 ≤ A) (hK : 4 ≤ K)
    (hK_delta : 1 / (K : ℝ) < (1 - gamma20) / 4)
    (hu0 : ((4 : ℤ) ^ d * w₀ : ZMod (3 ^ m)) = freqDrop m ξ₀ 1 0)
    (hsmall0 : 20 * |(4 : ℤ) ^ d * w₀| < ((3 ^ m : ℕ) : ℤ))
    (hnd : ¬ ((4 : ℤ) ∣ w₀)) (hshort : K * A * (2 * d + 4) ≤ m) :
    (m : ℝ) ^ A * valDropAbs G m ξ₀ 0 0 ≤ (1 - (1 - gamma20) / 8) * weightedMaxAbs G A m := by
  have hKA : 4 ≤ K * A := by nlinarith
  have h4s : 4 * (2 * d + 4) ≤ m := by nlinarith
  have hm1 : 1 ≤ m := by omega
  have hKpos : (0 : ℝ) < 1 - 1 / (K : ℝ) := by
    have : (1 : ℝ) / (K : ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith
    linarith
  have hunroll := valDropAbs_le_binom_sum hG_nn hG_le1 hG_step m ξ₀ 0 0 (d + 1)
  simp only [zero_add] at hunroll
  have hpt : ∀ k ∈ Finset.range (2 * (d + 1) + 1),
      (1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDropAbs G m ξ₀ (d + 1) k) ≤
        (if k ≤ d + 1 then gamma20 else 1) * weightedMaxAbs G A m := by
    intro k hk
    rw [Finset.mem_range] at hk
    by_cases hkle : k ≤ d + 1
    · simp only [hkle, ↓reduceIte]
      have hw : isWhiteDrop m ξ₀ (d + 1) k :=
        exit_white_of_drop_le hu0 hsmall0 hnd hkle (by omega)
      have hstep := valDropAbs_step_le hG_nn hG_le1 hG_step m ξ₀ (d + 1) k
      simp only [hw, ↓reduceIte] at hstep
      have hb0 := pow_mul_valDropAbs_le_of_drop_le hG_nn hξ (by omega) hA hm1 hshort (t := d + 2) (k := k) (by omega)
      have hb1 := pow_mul_valDropAbs_le_of_drop_le hG_nn hξ (by omega) hA hm1 hshort (t := d + 2) (k := k + 1) (by omega)
      have hb2 := pow_mul_valDropAbs_le_of_drop_le hG_nn hξ (by omega) hA hm1 hshort (t := d + 2) (k := k + 2) (by omega)
      have hcos_nn : 0 ≤ Real.cos (Real.pi / 20) := le_of_lt cos_pi_div_20_pos_th
      have hmA_nn : 0 ≤ (1 - 1 / (K : ℝ)) * (m : ℝ) ^ A := mul_nonneg (le_of_lt hKpos) (by positivity)
      have hscale :
          (1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDropAbs G m ξ₀ (d + 1) k) ≤
            (1 / 4 : ℝ) * ((1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDropAbs G m ξ₀ (d + 2) k)) +
              (1 / 2 : ℝ) * Real.cos (Real.pi / 20) *
                ((1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDropAbs G m ξ₀ (d + 2) (k + 1))) +
              (1 / 4 : ℝ) * ((1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDropAbs G m ξ₀ (d + 2) (k + 2))) := by
        have := mul_le_mul_of_nonneg_left hstep hmA_nn
        linarith
      have hmid := mul_le_mul_of_nonneg_left hb1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hcos_nn)
      unfold gamma20; linarith
    · simp only [hkle, ↓reduceIte, one_mul]
      exact pow_mul_valDropAbs_le_of_drop_le hG_nn hξ (by omega) hA hm1 hshort (t := d + 1) (k := k) (by omega)
  have hsum_le :
      (1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDropAbs G m ξ₀ 0 0) ≤
        (∑ k ∈ Finset.range (2 * (d + 1) + 1),
            binomProb (d + 1) k * (if k ≤ d + 1 then gamma20 else 1)) * weightedMaxAbs G A m := by
    have hmA_nn : 0 ≤ (1 - 1 / (K : ℝ)) * (m : ℝ) ^ A := mul_nonneg (le_of_lt hKpos) (by positivity)
    calc
      (1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDropAbs G m ξ₀ 0 0)
          ≤ ((1 - 1 / (K : ℝ)) * (m : ℝ) ^ A) *
              ∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k * valDropAbs G m ξ₀ (d + 1) k := by
            have := mul_le_mul_of_nonneg_left hunroll hmA_nn; linarith
      _ = ∑ k ∈ Finset.range (2 * (d + 1) + 1),
            binomProb (d + 1) k * ((1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDropAbs G m ξ₀ (d + 1) k)) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
      _ ≤ ∑ k ∈ Finset.range (2 * (d + 1) + 1),
            binomProb (d + 1) k * ((if k ≤ d + 1 then gamma20 else 1) * weightedMaxAbs G A m) :=
            Finset.sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left (hpt k hk) (binomProb_nonneg _ _))
      _ = (∑ k ∈ Finset.range (2 * (d + 1) + 1),
            binomProb (d + 1) k * (if k ≤ d + 1 then gamma20 else 1)) * weightedMaxAbs G A m := by
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _; ring
  have havg :
      ∑ k ∈ Finset.range (2 * (d + 1) + 1),
          binomProb (d + 1) k * (if k ≤ d + 1 then gamma20 else 1) ≤
        1 - (1 - gamma20) / 2 := by
    have hrewrite :
        ∑ k ∈ Finset.range (2 * (d + 1) + 1),
            binomProb (d + 1) k * (if k ≤ d + 1 then gamma20 else 1) =
          (∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k) -
            (1 - gamma20) * (∑ k ∈ Finset.range (d + 1 + 1), binomProb (d + 1) k) := by
      have hsplit := Finset.sum_range_add_sum_Ico
        (fun k => binomProb (d + 1) k * (if k ≤ d + 1 then gamma20 else 1))
        (by omega : d + 1 + 1 ≤ 2 * (d + 1) + 1)
      have hsplit1 := Finset.sum_range_add_sum_Ico
        (fun k => binomProb (d + 1) k) (by omega : d + 1 + 1 ≤ 2 * (d + 1) + 1)
      have hL :
          ∑ k ∈ Finset.range (d + 1 + 1),
              binomProb (d + 1) k * (if k ≤ d + 1 then gamma20 else 1) =
            gamma20 * ∑ k ∈ Finset.range (d + 1 + 1), binomProb (d + 1) k := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k hk
        rw [Finset.mem_range] at hk; simp only [show k ≤ d + 1 by omega, ↓reduceIte]; ring
      have hR :
          ∑ k ∈ Finset.Ico (d + 1 + 1) (2 * (d + 1) + 1),
              binomProb (d + 1) k * (if k ≤ d + 1 then gamma20 else 1) =
            ∑ k ∈ Finset.Ico (d + 1 + 1) (2 * (d + 1) + 1), binomProb (d + 1) k := by
        apply Finset.sum_congr rfl; intro k hk
        rw [Finset.mem_Ico] at hk; simp only [show ¬ k ≤ d + 1 by omega, ↓reduceIte, mul_one]
      rw [← hsplit, hL, hR, ← hsplit1]; ring
    rw [hrewrite, sum_binomProb_eq_one]
    have hhalf := binomProb_half_ge (d + 1)
    have hδ0 : 0 ≤ 1 - gamma20 := le_of_lt (sub_pos.mpr gamma20_lt_one)
    nlinarith
  have hδ0 : 0 < 1 - gamma20 := sub_pos.mpr gamma20_lt_one
  have hδ1 : 1 - gamma20 < 1 := by linarith [gamma20_pos]
  have hcomp : 1 - (1 - gamma20) / 2 ≤ (1 - 1 / (K : ℝ)) * (1 - (1 - gamma20) / 8) := by nlinarith
  have hM_nn : 0 ≤ weightedMaxAbs G A m := le_of_lt (weightedMaxAbs_pos G A m)
  have hfinal :
      (1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDropAbs G m ξ₀ 0 0) ≤
        (1 - 1 / (K : ℝ)) * ((1 - (1 - gamma20) / 8) * weightedMaxAbs G A m) := by
    calc (1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDropAbs G m ξ₀ 0 0)
        ≤ (1 - (1 - gamma20) / 2) * weightedMaxAbs G A m :=
          le_trans hsum_le (mul_le_mul_of_nonneg_right havg hM_nn)
      _ ≤ ((1 - 1 / (K : ℝ)) * (1 - (1 - gamma20) / 8)) * weightedMaxAbs G A m :=
          mul_le_mul_of_nonneg_right hcomp hM_nn
      _ = (1 - 1 / (K : ℝ)) * ((1 - (1 - gamma20) / 8) * weightedMaxAbs G A m) := by ring
  exact le_of_mul_le_mul_left hfinal hKpos

private theorem case3Start_mono_th (A L : ℕ) {i j : ℕ} (h : i ≤ j) :
    case3Start A L i ≤ case3Start A L j := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih =>
    change case3Start A L i ≤ case3Start A L k + (128 * L * 20 ^ A * (case3Start A L k + 1) + 1)
    omega

private theorem exists_deepBlack_of_whiteCount_lt_th {A L m t₀ k₀ : ℕ} {ξ₀ : ZMod (3 ^ m)}
    (s : Fin (case3Start A L L) → Fin 3)
    (hbound : k₀ + prefixDrop s (case3Start A L L) + 2 ≤ m)
    (hlt : whiteCount m ξ₀ t₀ k₀ s < L) :
    ∃ i < L,
      isDeepBlack m ξ₀ (t₀ + case3Start A L i) (case3Width A L i - 1)
        (k₀ + prefixDrop s (case3Start A L i)) := by
  by_contra hnone; push Not at hnone
  have hex : ∀ i : Fin L, ∃ p : Fin (case3Start A L L),
      case3Start A L i.val ≤ p.val ∧ p.val < case3Start A L (i.val + 1) ∧
        isWhiteDrop m ξ₀ (t₀ + p.val) (k₀ + prefixDrop s p.val) := by
    intro i; by_contra hno; push Not at hno
    have haW : case3Start A L i.val + case3Width A L i.val ≤ case3Start A L L := by
      change case3Start A L (i.val + 1) ≤ case3Start A L L
      exact case3Start_mono_th A L (by omega)
    have hW1 : 1 ≤ case3Width A L i.val := by unfold case3Width; omega
    have hdb := black_run_rigidity t₀ k₀ s hbound hW1 haW (fun j hj => by
      have hp_lt : case3Start A L i.val + j < case3Start A L L := by omega
      have h := hno ⟨case3Start A L i.val + j, hp_lt⟩
      dsimp only at h
      exact h (by omega) (by change case3Start A L i.val + j < case3Start A L i.val + case3Width A L i.val; omega))
    exact hnone i.val i.isLt hdb
  choose f hf_lo hf_hi hf_w using hex
  have hinj : Function.Injective f := by
    intro i₁ i₂ heq; by_contra hne
    have hval : (f i₁).val = (f i₂).val := congrArg Fin.val heq
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hgt'
    · have := hf_hi i₁; have := hf_lo i₂
      have := case3Start_mono_th A L (by omega : i₁.val + 1 ≤ i₂.val); omega
    · have := hf_hi i₂; have := hf_lo i₁
      have := case3Start_mono_th A L (by omega : i₂.val + 1 ≤ i₁.val); omega
  have hcard : L ≤ whiteCount m ξ₀ t₀ k₀ s := by
    unfold whiteCount
    have hsub : Finset.univ.image f ⊆
        Finset.univ.filter (fun p : Fin (case3Start A L L) =>
          isWhiteDrop m ξ₀ (t₀ + p.val) (k₀ + prefixDrop s p.val)) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_w i⟩
    calc L = (Finset.univ : Finset (Fin L)).card := by simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ _ := Finset.card_le_card hsub
  omega

private theorem case3_martingale_split_abs {G : (m : ℕ) → ZMod (3 ^ m) → ℝ}
    (hG_nn : ∀ m ξ, 0 ≤ G m ξ) (hG_le1 : ∀ m ξ, G m ξ ≤ 1)
    (hG_step : ∀ m, 2 ≤ m → ∀ η : ZMod (3 ^ m),
      G m (4 * η) ≤
        (1 / 4 : ℝ) * G m η +
        (1 / 2 : ℝ) * |Real.cos (Real.pi * (η.val : ℝ) / ((3 ^ m : ℕ) : ℝ))| *
          G (m - 1) (projThreePow (m - 1) m (Nat.sub_le m 1) η) +
        (1 / 4 : ℝ) * G (m - 2) (projThreePow (m - 2) m (Nat.sub_le m 2) η))
    {A L m d P : ℕ} {ξ₀ : ZMod (3 ^ m)} (hξ : ¬ ((3 : ZMod (3 ^ m)) ∣ ξ₀)) :
    (m : ℝ) ^ A * valDropAbs G m ξ₀ 0 0 ≤
      ((m : ℝ) ^ A * badProb (d + 1 + P) (19 * m / 20) +
        (20 : ℝ) ^ A * gamma20 ^ L +
        (20 : ℝ) ^ A *
          ∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k *
            ∑ s ∈ Finset.univ.filter (fun s : Fin P → Fin 3 =>
              k + prefixDrop s P < 19 * m / 20 ∧ whiteCount m ξ₀ (d + 1) k s < L),
              pathWeight s) * weightedMaxAbs G A m := by
  let g_tail : ℕ := 19 * m / 20
  have hM_nn : 0 ≤ weightedMaxAbs G A m := le_of_lt (weightedMaxAbs_pos G A m)
  have hunroll1 := valDropAbs_le_binom_sum hG_nn hG_le1 hG_step m ξ₀ 0 0 (d + 1)
  simp only [zero_add] at hunroll1
  have hunroll2 :
      valDropAbs G m ξ₀ 0 0 ≤
        ∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k *
          (∑ s : Fin P → Fin 3,
            pathWeight s * pathCost m ξ₀ (d + 1) k s *
              valDropAbs G m ξ₀ (d + 1 + P) (k + prefixDrop s P)) := by
    refine le_trans hunroll1 ?_
    apply Finset.sum_le_sum; intro k _
    exact mul_le_mul_of_nonneg_left
      (valDropAbs_le_walk_sum hG_nn hG_le1 hG_step m ξ₀ P (d + 1) k) (binomProb_nonneg _ _)
  have hsplit_inner : ∀ k ∈ Finset.range (2 * (d + 1) + 1),
      (m : ℝ) ^ A *
          (∑ s : Fin P → Fin 3,
            pathWeight s * pathCost m ξ₀ (d + 1) k s *
              valDropAbs G m ξ₀ (d + 1 + P) (k + prefixDrop s P)) ≤
        ((m : ℝ) ^ A * ∑ s : Fin P → Fin 3,
            pathWeight s * (if g_tail ≤ k + prefixDrop s P then (1 : ℝ) else 0) +
          (20 : ℝ) ^ A *
            (gamma20 ^ L +
              ∑ s ∈ Finset.univ.filter (fun s : Fin P → Fin 3 =>
                k + prefixDrop s P < g_tail ∧ whiteCount m ξ₀ (d + 1) k s < L),
                pathWeight s)) * weightedMaxAbs G A m := by
    intro k _
    have hsp := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun s : Fin P → Fin 3 => g_tail ≤ k + prefixDrop s P)
      (fun s => pathWeight s * pathCost m ξ₀ (d + 1) k s *
        valDropAbs G m ξ₀ (d + 1 + P) (k + prefixDrop s P))).symm
    rw [hsp, mul_add]
    have htail_k :
        (m : ℝ) ^ A *
            ∑ s ∈ Finset.univ.filter (fun s : Fin P → Fin 3 => g_tail ≤ k + prefixDrop s P),
              pathWeight s * pathCost m ξ₀ (d + 1) k s *
                valDropAbs G m ξ₀ (d + 1 + P) (k + prefixDrop s P) ≤
          (m : ℝ) ^ A *
            (∑ s : Fin P → Fin 3,
              pathWeight s * (if g_tail ≤ k + prefixDrop s P then (1 : ℝ) else 0)) *
            weightedMaxAbs G A m := by
      have h1 :
          ∑ s ∈ Finset.univ.filter (fun s : Fin P → Fin 3 => g_tail ≤ k + prefixDrop s P),
              pathWeight s * pathCost m ξ₀ (d + 1) k s *
                valDropAbs G m ξ₀ (d + 1 + P) (k + prefixDrop s P) ≤
            (∑ s ∈ Finset.univ.filter (fun s : Fin P → Fin 3 => g_tail ≤ k + prefixDrop s P),
              pathWeight s) * weightedMaxAbs G A m := by
        rw [Finset.sum_mul]; apply Finset.sum_le_sum; intro s _
        have hpc := pathCost_le_one m ξ₀ (d + 1) k s
        have hvd := le_trans (valDropAbs_le_one hG_le1 m ξ₀ (d + 1 + P) (k + prefixDrop s P))
          (weightedMaxAbs_ge_one G A m)
        have hpw := pathWeight_nonneg s
        have hvd_nn := valDropAbs_nonneg hG_nn m ξ₀ (d + 1 + P) (k + prefixDrop s P)
        calc pathWeight s * pathCost m ξ₀ (d + 1) k s *
                valDropAbs G m ξ₀ (d + 1 + P) (k + prefixDrop s P)
            ≤ pathWeight s * 1 * weightedMaxAbs G A m :=
              mul_le_mul (mul_le_mul_of_nonneg_left hpc hpw) hvd hvd_nn (mul_nonneg hpw zero_le_one)
          _ = pathWeight s * weightedMaxAbs G A m := by ring
      have hf :
          ∑ s ∈ Finset.univ.filter (fun s : Fin P → Fin 3 => g_tail ≤ k + prefixDrop s P),
              pathWeight s =
            ∑ s : Fin P → Fin 3,
              pathWeight s * (if g_tail ≤ k + prefixDrop s P then (1 : ℝ) else 0) := by
        rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro s _; split_ifs <;> ring
      rw [hf] at h1
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ A); linarith
    have hmain_k :
        (m : ℝ) ^ A *
            ∑ s ∈ Finset.univ.filter (fun s : Fin P → Fin 3 => ¬ g_tail ≤ k + prefixDrop s P),
              pathWeight s * pathCost m ξ₀ (d + 1) k s *
                valDropAbs G m ξ₀ (d + 1 + P) (k + prefixDrop s P) ≤
          (20 : ℝ) ^ A *
            (gamma20 ^ L +
              ∑ s ∈ Finset.univ.filter (fun s : Fin P → Fin 3 =>
                k + prefixDrop s P < g_tail ∧ whiteCount m ξ₀ (d + 1) k s < L),
                pathWeight s) *
            weightedMaxAbs G A m := by
      have hfilt :
          Finset.univ.filter (fun s : Fin P → Fin 3 => ¬ g_tail ≤ k + prefixDrop s P) =
            Finset.univ.filter (fun s : Fin P → Fin 3 => k + prefixDrop s P < g_tail) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      have hle_cost :
          (m : ℝ) ^ A *
              ∑ s ∈ Finset.univ.filter (fun s : Fin P → Fin 3 => k + prefixDrop s P < g_tail),
                pathWeight s * pathCost m ξ₀ (d + 1) k s *
                  valDropAbs G m ξ₀ (d + 1 + P) (k + prefixDrop s P) ≤
            (20 : ℝ) ^ A *
              (∑ s ∈ Finset.univ.filter (fun s : Fin P → Fin 3 => k + prefixDrop s P < g_tail),
                pathWeight s * pathCost m ξ₀ (d + 1) k s) *
              weightedMaxAbs G A m := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_le_sum; intro s hs
        rw [Finset.mem_filter] at hs
        have hrem : m ≤ 20 * (m - (k + prefixDrop s P)) := by dsimp only [g_tail] at hs; omega
        have hrem_max : (m : ℝ) ≤ 20 * ((max (m - (k + prefixDrop s P)) 1 : ℕ) : ℝ) := by
          exact_mod_cast le_trans hrem (Nat.mul_le_mul_left 20 (le_max_left _ _))
        have hpow_le : (m : ℝ) ^ A ≤
            (20 : ℝ) ^ A * ((max (m - (k + prefixDrop s P)) 1 : ℕ) : ℝ) ^ A := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg m) hrem_max A
        have hvd_le : (m : ℝ) ^ A * valDropAbs G m ξ₀ (d + 1 + P) (k + prefixDrop s P) ≤
            (20 : ℝ) ^ A * weightedMaxAbs G A m := by
          calc (m : ℝ) ^ A * valDropAbs G m ξ₀ (d + 1 + P) (k + prefixDrop s P)
              ≤ ((20 : ℝ) ^ A * ((max (m - (k + prefixDrop s P)) 1 : ℕ) : ℝ) ^ A) *
                  valDropAbs G m ξ₀ (d + 1 + P) (k + prefixDrop s P) :=
                mul_le_mul_of_nonneg_right hpow_le (valDropAbs_nonneg hG_nn _ _ _ _)
            _ = (20 : ℝ) ^ A *
                  (((max (m - (k + prefixDrop s P)) 1 : ℕ) : ℝ) ^ A *
                    valDropAbs G m ξ₀ (d + 1 + P) (k + prefixDrop s P)) := by ring
            _ ≤ (20 : ℝ) ^ A * weightedMaxAbs G A m :=
                mul_le_mul_of_nonneg_left (valDropAbs_le_weightedMax hξ _ _) (by positivity)
        have hwc_nn := mul_nonneg (pathWeight_nonneg s) (pathCost_nonneg m ξ₀ (d + 1) k s)
        have := mul_le_mul_of_nonneg_left hvd_le hwc_nn; linarith
      rw [hfilt]
      refine le_trans hle_cost ?_
      apply mul_le_mul_of_nonneg_right _ hM_nn
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hmc := sum_pathCost_le_gamma_pow_add m ξ₀ (d + 1) k L
        (fun s : Fin P → Fin 3 => k + prefixDrop s P < g_tail)
      have heq1 :
          ∑ s ∈ Finset.univ.filter (fun s : Fin P → Fin 3 => k + prefixDrop s P < g_tail),
              pathWeight s * pathCost m ξ₀ (d + 1) k s =
            ∑ s ∈ @Finset.filter (Fin P → Fin 3) (fun s => k + prefixDrop s P < g_tail)
                (Classical.decPred _) Finset.univ,
              pathWeight s * pathCost m ξ₀ (d + 1) k s :=
        Finset.sum_congr (by ext s; simp) (fun _ _ => rfl)
      have heq2 :
          ∑ s ∈ Finset.univ.filter (fun s : Fin P → Fin 3 =>
              k + prefixDrop s P < g_tail ∧ whiteCount m ξ₀ (d + 1) k s < L), pathWeight s =
            ∑ s ∈ @Finset.filter (Fin P → Fin 3) (fun s =>
                k + prefixDrop s P < g_tail ∧ whiteCount m ξ₀ (d + 1) k s < L)
                (fun s => @instDecidableAnd _ _ (Classical.propDecidable _) (Nat.decLt _ _))
                Finset.univ,
              pathWeight s :=
        Finset.sum_congr (by ext s; simp) (fun _ _ => rfl)
      rw [heq1, heq2]; exact hmc
    linarith
  have htail_id :
      ∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k *
          (∑ s : Fin P → Fin 3,
            pathWeight s * (if g_tail ≤ k + prefixDrop s P then (1 : ℝ) else 0)) =
        badProb (d + 1 + P) g_tail := by
    rw [sum_binom_pathWeight_totalDrop (d + 1) P P le_rfl (fun r => if g_tail ≤ r then (1 : ℝ) else 0)]
    rw [← sum_binomProb_tail_eq_badProb, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro r _; split_ifs <;> ring
  let T_k : ℕ → ℝ := fun k =>
    ∑ s : Fin P → Fin 3, pathWeight s * (if g_tail ≤ k + prefixDrop s P then (1 : ℝ) else 0)
  let W_k : ℕ → ℝ := fun k =>
    ∑ s ∈ Finset.univ.filter (fun s : Fin P → Fin 3 =>
      k + prefixDrop s P < g_tail ∧ whiteCount m ξ₀ (d + 1) k s < L), pathWeight s
  have hsum_step :
      (m : ℝ) ^ A * valDropAbs G m ξ₀ 0 0 ≤
        ∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k *
          (((m : ℝ) ^ A * T_k k + (20 : ℝ) ^ A * (gamma20 ^ L + W_k k)) * weightedMaxAbs G A m) := by
    calc (m : ℝ) ^ A * valDropAbs G m ξ₀ 0 0
        ≤ (m : ℝ) ^ A *
            ∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k *
              (∑ s : Fin P → Fin 3,
                pathWeight s * pathCost m ξ₀ (d + 1) k s *
                  valDropAbs G m ξ₀ (d + 1 + P) (k + prefixDrop s P)) :=
          mul_le_mul_of_nonneg_left hunroll2 (by positivity)
      _ = ∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k *
            ((m : ℝ) ^ A * ∑ s : Fin P → Fin 3,
              pathWeight s * pathCost m ξ₀ (d + 1) k s *
                valDropAbs G m ξ₀ (d + 1 + P) (k + prefixDrop s P)) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
      _ ≤ _ := Finset.sum_le_sum (fun k hk =>
          mul_le_mul_of_nonneg_left (hsplit_inner k hk) (binomProb_nonneg _ _))
  have hsum_eq :
      ∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k *
          (((m : ℝ) ^ A * T_k k + (20 : ℝ) ^ A * (gamma20 ^ L + W_k k)) * weightedMaxAbs G A m) =
        ((m : ℝ) ^ A * (∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k * T_k k) +
          (20 : ℝ) ^ A * gamma20 ^ L *
            (∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k) +
          (20 : ℝ) ^ A *
            (∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k * W_k k)) *
          weightedMaxAbs G A m := by
    have hrew : ∀ k, binomProb (d + 1) k *
        (((m : ℝ) ^ A * T_k k + (20 : ℝ) ^ A * (gamma20 ^ L + W_k k)) * weightedMaxAbs G A m) =
        ((m : ℝ) ^ A * weightedMaxAbs G A m) * (binomProb (d + 1) k * T_k k) +
          ((20 : ℝ) ^ A * gamma20 ^ L * weightedMaxAbs G A m) * binomProb (d + 1) k +
          ((20 : ℝ) ^ A * weightedMaxAbs G A m) * (binomProb (d + 1) k * W_k k) := by
      intro k; ring
    simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  rw [hsum_eq, htail_id, sum_binomProb_eq_one, mul_one] at hsum_step
  exact hsum_step

private theorem case3_union_bound_th {A L m d : ℕ} {ξ₀ : ZMod (3 ^ m)} :
    ∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k *
        ∑ s ∈ Finset.univ.filter (fun s : Fin (case3Start A L L) → Fin 3 =>
          k + prefixDrop s (case3Start A L L) < 19 * m / 20 ∧ whiteCount m ξ₀ (d + 1) k s < L),
          pathWeight s ≤
      ∑ i ∈ Finset.range L,
        ∑ r ∈ Finset.range (2 * (d + 1 + case3Start A L i) + 1),
          binomProb (d + 1 + case3Start A L i) r *
            (if isDeepBlack m ξ₀ (d + 1 + case3Start A L i) (case3Width A L i - 1) r then
              (1 : ℝ) else 0) := by
  let g_tail : ℕ := 19 * m / 20
  let Gf : ℕ → ℕ → ℝ := fun k i =>
    ∑ s : Fin (case3Start A L L) → Fin 3,
      pathWeight s *
        (if isDeepBlack m ξ₀ (d + 1 + case3Start A L i) (case3Width A L i - 1)
            (k + prefixDrop s (case3Start A L i)) then (1 : ℝ) else 0)
  have hinner_ub : ∀ k ∈ Finset.range (2 * (d + 1) + 1),
      ∑ s ∈ Finset.univ.filter (fun s : Fin (case3Start A L L) → Fin 3 =>
          k + prefixDrop s (case3Start A L L) < g_tail ∧ whiteCount m ξ₀ (d + 1) k s < L),
          pathWeight s ≤
        ∑ i ∈ Finset.range L, Gf k i := by
    intro k _; dsimp only [Gf]
    rw [Finset.sum_comm, Finset.sum_filter]
    apply Finset.sum_le_sum; intro s _
    by_cases hcond : k + prefixDrop s (case3Start A L L) < g_tail ∧ whiteCount m ξ₀ (d + 1) k s < L
    · simp only [hcond, and_self, ↓reduceIte]
      have hbd_s : k + prefixDrop s (case3Start A L L) + 2 ≤ m := by dsimp only [g_tail] at hcond; omega
      rcases exists_deepBlack_of_whiteCount_lt_th s hbd_s hcond.2 with ⟨i, hiL, hdb⟩
      refine le_trans ?_ (Finset.single_le_sum (f := fun j =>
          pathWeight s *
            (if isDeepBlack m ξ₀ (d + 1 + case3Start A L j) (case3Width A L j - 1)
                (k + prefixDrop s (case3Start A L j)) then (1 : ℝ) else 0))
        (fun j _ => mul_nonneg (pathWeight_nonneg s) (by split_ifs <;> norm_num))
        (Finset.mem_range.mpr hiL))
      simp [hdb]
    · simp only [hcond, ↓reduceIte]
      exact Finset.sum_nonneg (fun j _ => mul_nonneg (pathWeight_nonneg s) (by split_ifs <;> norm_num))
  have hstep1 := Finset.sum_le_sum (fun k hk =>
    mul_le_mul_of_nonneg_left (hinner_ub k hk) (binomProb_nonneg (d + 1) k))
  have hstep2 :
      ∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k * ∑ i ∈ Finset.range L, Gf k i =
        ∑ i ∈ Finset.range L,
          ∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k * Gf k i := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  have hstep3 :
      ∑ i ∈ Finset.range L,
          ∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k * Gf k i =
        ∑ i ∈ Finset.range L,
          ∑ r ∈ Finset.range (2 * (d + 1 + case3Start A L i) + 1),
            binomProb (d + 1 + case3Start A L i) r *
              (if isDeepBlack m ξ₀ (d + 1 + case3Start A L i) (case3Width A L i - 1) r then
                (1 : ℝ) else 0) := by
    apply Finset.sum_congr rfl; intro i hi
    rw [Finset.mem_range] at hi; dsimp only [Gf]
    exact sum_binom_pathWeight_totalDrop (d + 1) (case3Start A L L) (case3Start A L i)
      (case3Start_mono_th A L (le_of_lt hi))
      (fun r => if isDeepBlack m ξ₀ (d + 1 + case3Start A L i) (case3Width A L i - 1) r then (1 : ℝ) else 0)
  exact le_trans hstep1 (le_of_eq (hstep2.trans hstep3))

private theorem case3_per_interval_bound_th {A L m d i : ℕ} {ξ₀ : ZMod (3 ^ m)} {w₀ : ℤ}
    (hL1 : 1 ≤ L) (hi : i < L)
    (hu0 : ((4 : ℤ) ^ d * w₀ : ZMod (3 ^ m)) = freqDrop m ξ₀ 1 0)
    (hsmall0 : 20 * |(4 : ℤ) ^ d * w₀| < ((3 ^ m : ℕ) : ℤ))
    (hnd : ¬ ((4 : ℤ) ∣ w₀))
    (hd_9P : 9 * case3Start A L L + 16 ≤ d)
    (h93_bd : (93 / 100 : ℝ) ^ d ≤ (1 / (10 * (L : ℝ) * (20 : ℝ) ^ A)) ^ 9)
    (hd_sqrt : (40 * 20 ^ A * L * (case3Start A L L + 1)) ^ 2 ≤ d) :
    (20 : ℝ) ^ A *
        ∑ r ∈ Finset.range (2 * (d + 1 + case3Start A L i) + 1),
          binomProb (d + 1 + case3Start A L i) r *
            (if isDeepBlack m ξ₀ (d + 1 + case3Start A L i) (case3Width A L i - 1) r then
              (1 : ℝ) else 0) ≤
      (1 / 10 + 1 / 32 + 1 / 10 : ℝ) / (L : ℝ) := by
  let P : ℕ := case3Start A L L
  let ai : ℕ := case3Start A L i
  let Wi : ℕ := case3Width A L i
  let ti : ℕ := d + 1 + ai
  have hai_le_P : ai ≤ P := case3Start_mono_th A L (le_of_lt hi)
  have hWi_ge : 1 ≤ Wi := by dsimp only [Wi, case3Width]; omega
  let S_lo := (Finset.range (2 * ti + 1)).filter (fun r =>
    r ≤ (5 * d) / 4 ∧ isDeepBlack m ξ₀ ti (Wi - 1) r)
  have hsplit_r :
      ∑ r ∈ Finset.range (2 * ti + 1),
          binomProb ti r * (if isDeepBlack m ξ₀ ti (Wi - 1) r then (1 : ℝ) else 0) ≤
        badProb ti ((5 * d) / 4) + ∑ r ∈ S_lo, binomProb ti r := by
    rw [← sum_binomProb_tail_eq_badProb]
    have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.range (2 * ti + 1))
      (fun r => (5 * d) / 4 ≤ r)
      (fun r => binomProb ti r * (if isDeepBlack m ξ₀ ti (Wi - 1) r then (1 : ℝ) else 0))).symm
    rw [h1]
    have hhi :
        ∑ r ∈ (Finset.range (2 * ti + 1)).filter ((5 * d) / 4 ≤ ·),
            binomProb ti r * (if isDeepBlack m ξ₀ ti (Wi - 1) r then (1 : ℝ) else 0) ≤
          ∑ r ∈ (Finset.range (2 * ti + 1)).filter ((5 * d) / 4 ≤ ·), binomProb ti r := by
      apply Finset.sum_le_sum; intro r _
      split_ifs
      · linarith
      · linarith [binomProb_nonneg ti r]
    have hlo :
        ∑ r ∈ (Finset.range (2 * ti + 1)).filter (fun r => ¬ (5 * d) / 4 ≤ r),
            binomProb ti r * (if isDeepBlack m ξ₀ ti (Wi - 1) r then (1 : ℝ) else 0) ≤
          ∑ r ∈ S_lo, binomProb ti r := by
      rw [Finset.sum_filter]
      have hrew :
          ∑ r ∈ Finset.range (2 * ti + 1),
              (if ¬ (5 * d) / 4 ≤ r then
                binomProb ti r * (if isDeepBlack m ξ₀ ti (Wi - 1) r then (1 : ℝ) else 0)
              else 0) =
            ∑ r ∈ (Finset.range (2 * ti + 1)).filter (fun r =>
                ¬ (5 * d) / 4 ≤ r ∧ isDeepBlack m ξ₀ ti (Wi - 1) r),
              binomProb ti r := by
        rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro r _
        by_cases h1 : ¬ (5 * d) / 4 ≤ r <;> by_cases h2 : isDeepBlack m ξ₀ ti (Wi - 1) r <;>
          simp [h1, h2]
      rw [hrew]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun r hr => by rw [Finset.mem_filter] at hr ⊢; exact ⟨hr.1, by omega, hr.2.2⟩)
        (fun r _ _ => binomProb_nonneg ti r)
    linarith
  have hB1 : (20 : ℝ) ^ A * badProb ti ((5 * d) / 4) ≤ (1 / 10 : ℝ) / (L : ℝ) := by
    have h9le8 : 9 * ti ≤ 8 * ((5 * d) / 4) := by dsimp only [ti, ai, P] at hai_le_P ⊢; omega
    have hbp9 := badProb_pow_nine_le h9le8
    have h93_le : (93 / 100 : ℝ) ^ ((5 * d) / 4) ≤ (93 / 100 : ℝ) ^ d :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hbp_le : badProb ti ((5 * d) / 4) ≤ 1 / (10 * (L : ℝ) * (20 : ℝ) ^ A) := by
      by_contra hgt; push Not at hgt
      have hlt9 := pow_lt_pow_left₀ hgt
        (by positivity : (0 : ℝ) ≤ 1 / (10 * (L : ℝ) * (20 : ℝ) ^ A)) (by decide : 9 ≠ 0)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hbp_le (by positivity : (0 : ℝ) ≤ (20 : ℝ) ^ A)
    have h20 : (20 : ℝ) ^ A ≠ 0 := by positivity
    have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have heq : (20 : ℝ) ^ A * (1 / (10 * (L : ℝ) * (20 : ℝ) ^ A)) = (1 / 10 : ℝ) / (L : ℝ) := by
      field_simp
    linarith
  have hspaced :
      ∑ r ∈ S_lo, binomProb ti r ≤
        2 * ((2 * (ai + 1) : ℕ) : ℝ) / Real.sqrt ((ti : ℝ) + 1) +
          2 * ((2 * (ai + 1) : ℕ) : ℝ) / (Wi : ℝ) := by
    apply sum_binomProb_spaced_le hWi_ge
    · intro r hr; have hr' := (Finset.mem_filter.mp hr).1; rw [Finset.mem_range] at hr'; omega
    · intro a
      have hWi_eq : Wi = (Wi - 1) + 1 := by omega
      have hcard := deepBlack_interval_card_le (p := ai) (q := Wi - 1) hu0 hsmall0 hnd S_lo
        (fun k hk => (Finset.mem_filter.mp hk).2) a
      rwa [← hWi_eq] at hcard
  have hB2a : (20 : ℝ) ^ A * (2 * ((2 * (ai + 1) : ℕ) : ℝ) / (Wi : ℝ)) ≤
      (1 / 32 : ℝ) / (L : ℝ) := by
    have hWi_geR : (128 : ℝ) * (L : ℝ) * (20 : ℝ) ^ A * ((ai : ℝ) + 1) ≤ (Wi : ℝ) := by
      exact_mod_cast (show 128 * L * 20 ^ A * (ai + 1) ≤ Wi by dsimp only [Wi, ai, case3Width]; omega)
    have hWi_pos : (0 : ℝ) < (Wi : ℝ) := Nat.cast_pos.mpr (by omega)
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcast : ((2 * (ai + 1) : ℕ) : ℝ) = 2 * ((ai : ℝ) + 1) := by push_cast; ring
    rw [hcast, mul_div_assoc', div_le_div_iff₀ hWi_pos hL_pos]; nlinarith
  have hB2b : (20 : ℝ) ^ A * (2 * ((2 * (ai + 1) : ℕ) : ℝ) / Real.sqrt ((ti : ℝ) + 1)) ≤
      (1 / 10 : ℝ) / (L : ℝ) := by
    have hsq_pos : (0 : ℝ) < Real.sqrt ((ti : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqrt_ge : (40 : ℝ) * (20 : ℝ) ^ A * (L : ℝ) * ((P : ℝ) + 1) ≤
        Real.sqrt ((ti : ℝ) + 1) := by
      have hsq : ((40 : ℝ) * (20 : ℝ) ^ A * (L : ℝ) * ((P : ℝ) + 1)) ^ 2 ≤ (ti : ℝ) + 1 := by
        have hnat : (40 * 20 ^ A * L * (P + 1)) ^ 2 ≤ ti + 1 := by dsimp only [ti, P]; omega
        have hcast : (((40 * 20 ^ A * L * (P + 1)) ^ 2 : ℕ) : ℝ) ≤ ((ti + 1 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        have hD : (((40 * 20 ^ A * L * (P + 1)) ^ 2 : ℕ) : ℝ) =
            ((40 : ℝ) * (20 : ℝ) ^ A * (L : ℝ) * ((P : ℝ) + 1)) ^ 2 := by push_cast; ring
        rw [← hD]; simpa using hcast
      have h1 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity)] at h1
    have hai_leR : (ai : ℝ) + 1 ≤ (P : ℝ) + 1 := by exact_mod_cast (show ai + 1 ≤ P + 1 by omega)
    have hcast : ((2 * (ai + 1) : ℕ) : ℝ) = 2 * ((ai : ℝ) + 1) := by push_cast; ring
    rw [hcast, mul_div_assoc', div_le_div_iff₀ hsq_pos hL_pos]
    nlinarith [show (0 : ℝ) ≤ (20 : ℝ) ^ A * (L : ℝ) by positivity]
  have hcomb := mul_le_mul_of_nonneg_left (le_trans hsplit_r (add_le_add le_rfl hspaced))
    (by positivity : (0 : ℝ) ≤ (20 : ℝ) ^ A)
  have hdiv_add :
      (1 / 10 : ℝ) / (L : ℝ) + (1 / 10 : ℝ) / (L : ℝ) + (1 / 32 : ℝ) / (L : ℝ) =
        (1 / 10 + 1 / 32 + 1 / 10 : ℝ) / (L : ℝ) := by ring
  linarith

private theorem exists_case3_large_black_threshold_abs (A K : ℕ) (hA : 1 ≤ A) (hK : 4 ≤ K) :
    ∃ M₃ : ℕ,
      ∀ (G : (m : ℕ) → ZMod (3 ^ m) → ℝ),
        (∀ m ξ, 0 ≤ G m ξ) → (∀ m ξ, G m ξ ≤ 1) →
        (∀ m, 2 ≤ m → ∀ η : ZMod (3 ^ m),
          G m (4 * η) ≤
            (1 / 4 : ℝ) * G m η +
            (1 / 2 : ℝ) * |Real.cos (Real.pi * (η.val : ℝ) / ((3 ^ m : ℕ) : ℝ))| *
              G (m - 1) (projThreePow (m - 1) m (Nat.sub_le m 1) η) +
            (1 / 4 : ℝ) * G (m - 2) (projThreePow (m - 2) m (Nat.sub_le m 2) η)) →
        ∀ m : ℕ, M₃ ≤ m →
          ∀ (ξ₀ : ZMod (3 ^ m)), ¬ ((3 : ZMod (3 ^ m)) ∣ ξ₀) →
            ∀ (d : ℕ) (w₀ : ℤ),
              ((4 : ℤ) ^ d * w₀ : ZMod (3 ^ m)) = freqDrop m ξ₀ 1 0 →
              20 * |(4 : ℤ) ^ d * w₀| < ((3 ^ m : ℕ) : ℤ) →
              ¬ ((4 : ℤ) ∣ w₀) →
              m < K * A * (2 * d + 4) →
              (m : ℝ) ^ A * valDropAbs G m ξ₀ 0 0 ≤ (1 / 2 : ℝ) * weightedMaxAbs G A m := by
  have hlim_g : Filter.Tendsto (fun n : ℕ => gamma20 ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt gamma20_pos) gamma20_lt_one
  rcases (Metric.tendsto_atTop.mp hlim_g) (1 / (8 * (20 : ℝ) ^ A)) (by positivity) with ⟨L₀, hL₀⟩
  let L : ℕ := max L₀ 1
  have hL1 : 1 ≤ L := le_max_right _ _
  have hgammaL : gamma20 ^ L ≤ 1 / (8 * (20 : ℝ) ^ A) := by
    have hd := hL₀ L (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (le_of_lt gamma20_pos) L)] at hd
    exact le_of_lt hd
  let P : ℕ := case3Start A L L
  have h93_0 : (0 : ℝ) ≤ 93 / 100 := by norm_num
  have h93_1 : (93 / 100 : ℝ) < 1 := by norm_num
  rcases exists_pow_mul_const_pow_le (9 * A) h93_0 h93_1
      (by positivity : (0 : ℝ) < (1 / 10 : ℝ) ^ 9 / (4 : ℝ) ^ (9 * A)) with ⟨Q_tail, hQ_tail⟩
  have hlim_93 : Filter.Tendsto (fun n : ℕ => (93 / 100 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h93_0 h93_1
  rcases (Metric.tendsto_atTop.mp hlim_93) ((1 / (10 * (L : ℝ) * (20 : ℝ) ^ A)) ^ 9)
      (by positivity) with ⟨D_ceil, hD_ceil⟩
  let D_sqrt : ℕ := (40 * 20 ^ A * L * (P + 1)) ^ 2
  let D_req : ℕ := max (max D_ceil D_sqrt) (9 * P + 16)
  let M₃ : ℕ := max (max (max 100 (8 * K * A)) (max (25 * (P + 2)) (2 * Q_tail + 4)))
    (4 * K * A * D_req + 4 * K * A)
  refine ⟨M₃, fun G hG_nn hG_le1 hG_step m hm ξ₀ hξ d w₀ hu0 hsmall0 hnd hlarge => ?_⟩
  have hm_100 : 100 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) hm)
  have hm_25P : 25 * (P + 2) ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) hm)
  have hm_Qt : 2 * Q_tail + 4 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) hm)
  have hw0_ne : w₀ ≠ 0 := by
    have hu0_cast : (((4 : ℤ) ^ d * w₀ : ℤ) : ZMod (3 ^ m)) = freqDrop m ξ₀ 1 0 := by
      simpa using hu0
    have hu0_ne := black_witness_ne_zero (by omega : 1 ≤ m) hξ hu0_cast
    intro h; subst h; simp at hu0_ne
  have h5d : 5 * d < 4 * m := black_width_bound hw0_ne hsmall0
  have hd_lo : D_req ≤ d := by
    have hm_ge2 : 4 * K * A * D_req + 4 * K * A ≤ m := le_trans (le_max_right _ _) hm
    have hKA_pos : 0 < K * A := by nlinarith
    nlinarith
  have hd_ceil : D_ceil ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hd_lo
  have hd_sqrt : D_sqrt ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hd_lo
  have hd_9P : 9 * P + 16 ≤ d := le_trans (le_max_right _ _) hd_lo
  have h93_bd : (93 / 100 : ℝ) ^ d ≤ (1 / (10 * (L : ℝ) * (20 : ℝ) ^ A)) ^ 9 := by
    have hd := hD_ceil d hd_ceil
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg h93_0 d)] at hd
    exact le_of_lt hd
  have hP1 : (m : ℝ) ^ A * badProb (d + 1 + P) (19 * m / 20) ≤ 1 / 10 := by
    have h9le8 : 9 * (d + 1 + P) ≤ 8 * (19 * m / 20) := by omega
    have hbp9 := badProb_pow_nine_le h9le8
    have h93_le : (93 / 100 : ℝ) ^ (19 * m / 20) ≤ (93 / 100 : ℝ) ^ (m / 2) :=
      pow_le_pow_of_le_one h93_0 (le_of_lt h93_1) (by omega)
    have hm_le : (m : ℝ) ≤ 4 * ((m / 2 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ 4 * (m / 2) by omega)
    have hpow_le : ((m : ℝ) ^ A) ^ 9 ≤ (4 : ℝ) ^ (9 * A) * ((m / 2 : ℕ) : ℝ) ^ (9 * A) := by
      rw [← pow_mul, mul_comm A 9, ← mul_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le (9 * A)
    have hq_bd := hQ_tail (m / 2) (by omega)
    have hbp_nn : 0 ≤ badProb (d + 1 + P) (19 * m / 20) := by
      rw [← sum_binomProb_tail_eq_badProb]
      exact Finset.sum_nonneg (fun k _ => binomProb_nonneg _ _)
    have h9 : ((m : ℝ) ^ A * badProb (d + 1 + P) (19 * m / 20)) ^ 9 ≤ (1 / 10 : ℝ) ^ 9 := by
      rw [mul_pow]
      calc ((m : ℝ) ^ A) ^ 9 * (badProb (d + 1 + P) (19 * m / 20)) ^ 9
          ≤ ((4 : ℝ) ^ (9 * A) * ((m / 2 : ℕ) : ℝ) ^ (9 * A)) * (93 / 100 : ℝ) ^ (m / 2) :=
            mul_le_mul hpow_le (le_trans hbp9 h93_le) (pow_nonneg hbp_nn 9) (by positivity)
        _ = (4 : ℝ) ^ (9 * A) * (((m / 2 : ℕ) : ℝ) ^ (9 * A) * (93 / 100 : ℝ) ^ (m / 2)) := by ring
        _ ≤ (4 : ℝ) ^ (9 * A) * ((1 / 10 : ℝ) ^ 9 / (4 : ℝ) ^ (9 * A)) :=
            mul_le_mul_of_nonneg_left hq_bd (by positivity)
        _ = (1 / 10 : ℝ) ^ 9 := by field_simp
    by_contra hgt; push Not at hgt
    have := pow_lt_pow_left₀ hgt (by norm_num : (0 : ℝ) ≤ 1 / 10) (by decide : 9 ≠ 0)
    linarith
  have hP2 : (20 : ℝ) ^ A * gamma20 ^ L ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_left hgammaL (by positivity : (0 : ℝ) ≤ (20 : ℝ) ^ A)
    have h20 : (20 : ℝ) ^ A ≠ 0 := by positivity
    have heq : (20 : ℝ) ^ A * (1 / (8 * (20 : ℝ) ^ A)) = 1 / 8 := by field_simp
    linarith
  have hP3 :
      (20 : ℝ) ^ A *
          ∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k *
            ∑ s ∈ Finset.univ.filter (fun s : Fin P → Fin 3 =>
              k + prefixDrop s P < 19 * m / 20 ∧ whiteCount m ξ₀ (d + 1) k s < L),
              pathWeight s ≤
        1 / 10 + 1 / 32 + 1 / 10 := by
    calc (20 : ℝ) ^ A *
            ∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k *
              ∑ s ∈ Finset.univ.filter (fun s : Fin P → Fin 3 =>
                k + prefixDrop s P < 19 * m / 20 ∧ whiteCount m ξ₀ (d + 1) k s < L),
                pathWeight s
        ≤ (20 : ℝ) ^ A *
            ∑ i ∈ Finset.range L,
              ∑ r ∈ Finset.range (2 * (d + 1 + case3Start A L i) + 1),
                binomProb (d + 1 + case3Start A L i) r *
                  (if isDeepBlack m ξ₀ (d + 1 + case3Start A L i) (case3Width A L i - 1) r then
                    (1 : ℝ) else 0) :=
          mul_le_mul_of_nonneg_left case3_union_bound_th (by positivity)
      _ = ∑ i ∈ Finset.range L,
            (20 : ℝ) ^ A *
              ∑ r ∈ Finset.range (2 * (d + 1 + case3Start A L i) + 1),
                binomProb (d + 1 + case3Start A L i) r *
                  (if isDeepBlack m ξ₀ (d + 1 + case3Start A L i) (case3Width A L i - 1) r then
                    (1 : ℝ) else 0) := by rw [Finset.mul_sum]
      _ ≤ ∑ _i ∈ Finset.range L, ((1 / 10 + 1 / 32 + 1 / 10 : ℝ) / (L : ℝ)) :=
          Finset.sum_le_sum (fun i hi =>
            case3_per_interval_bound_th hL1 (Finset.mem_range.mp hi) hu0 hsmall0 hnd
              hd_9P h93_bd hd_sqrt)
      _ = (L : ℝ) * ((1 / 10 + 1 / 32 + 1 / 10 : ℝ) / (L : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = 1 / 10 + 1 / 32 + 1 / 10 := by
          have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp
  have hmart := case3_martingale_split_abs hG_nn hG_le1 hG_step (A := A) (L := L) (d := d) (P := P) hξ
  have htot :
      (m : ℝ) ^ A * badProb (d + 1 + P) (19 * m / 20) +
        (20 : ℝ) ^ A * gamma20 ^ L +
        (20 : ℝ) ^ A *
          ∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k *
            ∑ s ∈ Finset.univ.filter (fun s : Fin P → Fin 3 =>
              k + prefixDrop s P < 19 * m / 20 ∧ whiteCount m ξ₀ (d + 1) k s < L),
              pathWeight s ≤ 1 / 2 := by linarith
  exact le_trans hmart (mul_le_mul_of_nonneg_right htot (le_of_lt (weightedMaxAbs_pos G A m)))

/-- **Uniform Abstract Proposition 1.17**: for every `A : ℕ`, there exists a universal constant
`C > 0` such that **every** family `G : (m : ℕ) → ZMod (3 ^ m) → ℝ` satisfying `0 ≤ G ≤ 1`
and the two-step cosine recurrence obeys `G m ξ ≤ C * m^(-A)` for all `m ≥ 1` and `3 ∤ ξ`. -/
theorem tao_prop_117_uniform_abstract (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (G : (m : ℕ) → ZMod (3 ^ m) → ℝ),
        (∀ m ξ, 0 ≤ G m ξ) → (∀ m ξ, G m ξ ≤ 1) →
        (∀ m, 2 ≤ m → ∀ η : ZMod (3 ^ m),
          G m (4 * η) ≤
            (1 / 4 : ℝ) * G m η +
            (1 / 2 : ℝ) * |Real.cos (Real.pi * (η.val : ℝ) / ((3 ^ m : ℕ) : ℝ))| *
              G (m - 1) (projThreePow (m - 1) m (Nat.sub_le m 1) η) +
            (1 / 4 : ℝ) * G (m - 2) (projThreePow (m - 2) m (Nat.sub_le m 2) η)) →
        ∀ m : ℕ, 1 ≤ m → ∀ ξ : ZMod (3 ^ m), ¬ ((3 : ZMod (3 ^ m)) ∣ ξ) →
          G m ξ ≤ C * (m : ℝ) ^ (-(A : ℝ)) := by
  by_cases hA0 : A = 0
  · subst hA0
    refine ⟨1, zero_lt_one, fun G _ hG_le1 _ m _ ξ _ => ?_⟩
    simpa using hG_le1 m ξ
  · have hA : 1 ≤ A := by omega
    have hδ0 : 0 < 1 - gamma20 := sub_pos.mpr gamma20_lt_one
    rcases exists_nat_gt (4 / (1 - gamma20)) with ⟨K₀, hK₀⟩
    let K : ℕ := max K₀ 4
    have hK4 : 4 ≤ K := le_max_right _ _
    have hK_delta : 1 / (K : ℝ) < (1 - gamma20) / 4 := by
      have hK_gt : 4 / (1 - gamma20) < (K : ℝ) :=
        lt_of_lt_of_le hK₀ (by exact_mod_cast le_max_left K₀ 4)
      have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_lt_div_iff₀ hK_pos (by norm_num)]
      have hmul := (div_lt_iff₀ hδ0).mp hK_gt
      linarith
    rcases exists_case3_large_black_threshold_abs A K hA hK4 with ⟨M₃, hM₃⟩
    let m₀ : ℕ := max (max 2 (K * A * 2)) M₃
    refine ⟨max 1 ((m₀ : ℝ) ^ A), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
      fun G hG_nn hG_le1 hG_step => ?_⟩
    have hstep_lt : ∀ m : ℕ, m₀ < m → (m : ℝ) ^ A * maxPrimAbs G m < weightedMaxAbs G A m := by
      intro m hm
      have hm_c1 : K * A * 2 ≤ m := by omega
      have hm_c3 : M₃ ≤ m := by omega
      have hm_pos : (0 : ℝ) < (m : ℝ) ^ A := pow_pos (Nat.cast_pos.mpr (by omega)) A
      have hbound_all : ∀ ξ : ZMod (3 ^ m), ¬ ((3 : ZMod (3 ^ m)) ∣ ξ) →
          G m ξ ≤ ((1 - (1 - gamma20) / 8) * weightedMaxAbs G A m) / (m : ℝ) ^ A := by
        intro ξ hξ
        rw [le_div_iff₀ hm_pos, mul_comm]
        have hval_eq : valDropAbs G m ξ 0 0 = G m ξ := by
          unfold valDropAbs
          simp only [Nat.sub_zero, show ¬ m ≤ 1 by omega, ↓reduceIte, freqDrop_zero_zero]
        rw [← hval_eq]
        by_cases hwhite : isWhiteDrop m ξ 0 0
        · exact case1_white_contraction_abs hG_nn hG_le1 hG_step hξ hA hK4 hK_delta hm_c1 hwhite
        · have hsm : isSmallAngle m (freqDrop m ξ 1 0) := by
            by_contra hnsm; exact hwhite ⟨by omega, hnsm⟩
          rcases hsm with ⟨u₀, hu₀_eq, hu₀_small⟩
          have hu₀_ne : u₀ ≠ 0 := black_witness_ne_zero (by omega) hξ hu₀_eq
          rcases exists_pow_four_mul_not_dvd hu₀_ne with ⟨d, w₀, rfl, hnd⟩
          have hu₀_cast : ((4 : ℤ) ^ d * w₀ : ZMod (3 ^ m)) = freqDrop m ξ 1 0 := by
            simpa using hu₀_eq
          by_cases hshort : K * A * (2 * d + 4) ≤ m
          · exact case2_small_black_contraction_abs hG_nn hG_le1 hG_step hξ hA hK4 hK_delta
              hu₀_cast hu₀_small hnd hshort
          · have h3 := hM₃ G hG_nn hG_le1 hG_step m hm_c3 ξ hξ d w₀ hu₀_cast hu₀_small hnd (by omega)
            have hhalf : (1 / 2 : ℝ) ≤ 1 - (1 - gamma20) / 8 := by linarith [gamma20_pos]
            exact le_trans h3 (mul_le_mul_of_nonneg_right hhalf (le_of_lt (weightedMaxAbs_pos G A m)))
      have hmax_le : maxPrimAbs G m ≤
          ((1 - (1 - gamma20) / 8) * weightedMaxAbs G A m) / (m : ℝ) ^ A :=
        (maxPrimAbs_le_iff (by
          have h1 : 0 ≤ 1 - (1 - gamma20) / 8 := by linarith [gamma20_pos]
          have h2 : 0 ≤ weightedMaxAbs G A m := le_of_lt (weightedMaxAbs_pos G A m)
          positivity)).mpr hbound_all
      have hmul_le : (m : ℝ) ^ A * maxPrimAbs G m ≤
          (1 - (1 - gamma20) / 8) * weightedMaxAbs G A m := by
        have := (le_div_iff₀ hm_pos).mp hmax_le; linarith
      have hM_pos : 0 < weightedMaxAbs G A m := weightedMaxAbs_pos G A m
      nlinarith
    have hglobal := weightedMaxAbs_le_of_step_lt hstep_lt
    intro m hm ξ hξ
    have hnorm_le : (m : ℝ) ^ A * G m ξ ≤ max 1 ((m₀ : ℝ) ^ A) := by
      calc (m : ℝ) ^ A * G m ξ
          ≤ (m : ℝ) ^ A * maxPrimAbs G m := mul_le_mul_of_nonneg_left (le_maxPrimAbs hξ) (by positivity)
        _ ≤ weightedMaxAbs G A m := pow_mul_maxPrimAbs_le_weightedMaxAbs G A hm le_rfl
        _ ≤ weightedMaxAbs G A m₀ := hglobal m
        _ ≤ max 1 ((m₀ : ℝ) ^ A) := weightedMaxAbs_le_pow hG_le1 A m₀
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hrpow : (m : ℝ) ^ (-(A : ℝ)) = ((m : ℝ) ^ A)⁻¹ := by
      rw [Real.rpow_neg (le_of_lt hm_pos), Real.rpow_natCast]
    rw [hrpow, ← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) ^ A)]
    linarith

/-- **Theorem 1 (`tao_prop_117_theta` — Uniform-in-`θ` Superpolynomial Fourier Decay)**:
for every `A : ℕ`, there exists `C > 0` **independent of `θ`** such that for ALL `θ : ℝ`,
ALL `m ≥ 1`, and ALL primitive frequencies `ξ : ZMod (3 ^ m)` (`¬ (3 ∣ ξ)`):
`‖syrCharTheta m θ ξ‖ ≤ C * (m : ℝ) ^ (-(A : ℝ))`. -/
theorem tao_prop_117_theta (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ θ : ℝ, ∀ m : ℕ, 1 ≤ m → ∀ ξ : ZMod (3 ^ m), ¬ ((3 : ZMod (3 ^ m)) ∣ ξ) →
        ‖syrCharTheta m θ ξ‖ ≤ C * (m : ℝ) ^ (-(A : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ := tao_prop_117_uniform_abstract A
  refine ⟨C, hC_pos, fun θ => hC (fun m ξ => ‖syrCharTheta m θ ξ‖)
    (fun _ _ => norm_nonneg _)
    (fun m ξ => norm_syrCharTheta_le_one m θ ξ)
    (fun m hm η => norm_syrCharTheta_four_mul_le hm θ η)⟩

end UniformProp117

end
