module

public import Collatz.TaoReduction
public import Collatz.TaoFourier

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tao (2019), Section 5: Fine-Scale 3-Adic Mixing (`Prop 1.17 → Prop 1.14`)

This module formalizes the reduction from superpolynomial decay of the 1-variable
characteristic function `syrCharFun` (Tao 2019, Proposition 1.17) to superpolynomial decay
of the fine-scale `3`-adic oscillation `Osc_{m,n}(syrMeasure n)` (Tao 2019, Proposition 1.14),
together with the elementary finite-truncation Chernoff toolkit used across Sections 2–5.

Everything is formalized on finite discrete spaces (`Fin d → Fin P` and `ZMod (3^n)`) with
zero measure theory and zero complex contour integrals:

1. **Canonical Interfaces & `3`-Adic Oscillation API**:
   - `Prop117Decay`, `projThreePow`, `avg3`, `osc3`, `Prop114Decay`.
   - Exact fiber cardinality `card_projThreePow_fiber`, iterated projection compatibility
     `syrMeasure_projThreePow_eq`, subadditive telescoping `osc3_syrMeasure_telescope`,
     and exact high-frequency Plancherel bound `osc3_sq_le_high_freq_dft3`.
2. **Elementary Finite-Truncation Chernoff Bounds**:
   - `geomTupleWeight`, `tupleSliceSum`, `sum_geom_fin_le`, `geomTrunc_mgf_le`.
   - Pure-rational tail `geomTrunc_upper_three_halves` (`≤ (2/3)^L * 3^d`, giving `(8/9)^d` at `3d`).
   - Two-sided Gaussian-exponential Chernoff bound `geomTrunc_two_sided_chernoff` and
     marginal slice bound `geomTrunc_slice_chernoff` (`≤ 2 (exp(-λ²/(12d)) + exp(-λ/6))`).
3. **Exact Finite-Truncation Bridge to `syrMeasure` & `syrCharFun`**:
   - `syrPrefixMod`, `syrPrefixMod_eq_syrWalkMod_rev`,
     `sum_geomTupleWeight_eq_syrMeasure`, `sum_geomTupleWeight_e3_eq_syrCharFun`.
4. **`3`-Adic Separation of Syracuse Offsets (Tao Lemma 5.2 & Corollary 5.3)**:
   - Pure-`ℕ` integer offset `syrIntOffset`, parity `syrIntOffset_odd`, exact injectivity
     `syrIntOffset_injective`, and quantitative separation `syrIntOffset_lt_three_pow`.
5. **Master Theorem `tao_prop_114_of_prop117 : Prop117Decay → Prop114Decay`**:
   - Regime `9 * n ≤ 10 * m` via stopping-time splitting, high-frequency Plancherel,
     `Prop117Decay` factorization, and `3`-adic separation; followed by geometric
     telescoping to all `1 ≤ m ≤ n`.
-/

@[expose] public section

/-!
## 1. Canonical Interfaces, `3`-Adic Projections, and Fine-Scale Oscillation `osc3`
-/

/-- Tao (2019), Proposition 1.17: superpolynomial decay of the 1-variable characteristic
function `syrCharFun m ξ` uniformly over all primitive frequencies `3 ∤ ξ` in `ZMod (3^m)`. -/
def Prop117Decay : Prop :=
  ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ m : ℕ, 1 ≤ m → ∀ ξ : ZMod (3 ^ m), ¬ ((3 : ZMod (3 ^ m)) ∣ ξ) →
      ‖syrCharFun m ξ‖ ≤ C * (m : ℝ) ^ (-(A : ℝ))

/-- Canonical ring projection `ZMod (3^n) →+* ZMod (3^m)` for `m ≤ n`. -/
def projThreePow (m n : ℕ) (h : m ≤ n) : ZMod (3 ^ n) →+* ZMod (3 ^ m) :=
  ZMod.castHom (Nat.pow_dvd_pow 3 h) (ZMod (3 ^ m))

/-- Scale-`3^(-m)` fiber average of `f : ZMod (3^n) → ℝ`. -/
noncomputable def avg3 (m n : ℕ) (h : m ≤ n) (f : ZMod (3 ^ n) → ℝ) (Y : ZMod (3 ^ n)) : ℝ :=
  (((3 ^ (n - m) : ℕ) : ℝ))⁻¹ *
    ∑ Y' ∈ Finset.univ.filter
      (fun Y' : ZMod (3 ^ n) => projThreePow m n h Y' = projThreePow m n h Y), f Y'

/-- Tao's fine-scale `L¹` oscillation `Osc_{m,n}(f)` at scale `3^(-m)`. -/
noncomputable def osc3 (m n : ℕ) (h : m ≤ n) (f : ZMod (3 ^ n) → ℝ) : ℝ :=
  ∑ Y : ZMod (3 ^ n), |f Y - avg3 m n h f Y|

/-- Tao (2019), Proposition 1.14: superpolynomial decay of fine-scale oscillation
`osc3 m n h (syrMeasure n)` for all `1 ≤ m ≤ n`. -/
def Prop114Decay : Prop :=
  ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ m n : ℕ, 1 ≤ m → (h : m ≤ n) →
      osc3 m n h (syrMeasure n) ≤ C * (m : ℝ) ^ (-(A : ℝ))

section ProjAndOsc

open scoped Classical

private theorem three_pow_pos' (m : ℕ) : 0 < 3 ^ m := Nat.pow_pos (by decide)

theorem projThreePow_refl (m : ℕ) (x : ZMod (3 ^ m)) :
    projThreePow m m le_rfl x = x := by
  unfold projThreePow
  simp

theorem projThreePow_succ (m : ℕ) (x : ZMod (3 ^ (m + 1))) :
    projThreePow m (m + 1) (Nat.le_succ m) x = projThree m x := rfl

theorem projThreePow_trans {m k n : ℕ} (hmk : m ≤ k) (hkn : k ≤ n) (x : ZMod (3 ^ n)) :
    projThreePow m k hmk (projThreePow k n hkn x) = projThreePow m n (le_trans hmk hkn) x := by
  unfold projThreePow
  rw [← RingHom.comp_apply, ZMod.castHom_comp]

theorem projThreePow_val {m n : ℕ} (h : m ≤ n) (x : ZMod (3 ^ n)) :
    (projThreePow m n h x).val = x.val % 3 ^ m := by
  have hx : projThreePow m n h x = ((x.val : ℕ) : ZMod (3 ^ m)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast]
  rw [hx, ZMod.val_natCast]

theorem projThreePow_inv2 {m n : ℕ} (h : m ≤ n) :
    projThreePow m n h (inv2ModThreePow n) = inv2ModThreePow m := by
  induction h with
  | refl => exact projThreePow_refl m _
  | @step k hk ih =>
    rw [← projThreePow_trans hk (Nat.le_succ k), projThreePow_succ, projThree_inv2, ih]

theorem projThreePow_syrMod {m n : ℕ} (h : m ≤ n) (a : ℕ) (x : ZMod (3 ^ n)) :
    projThreePow m n h (syrMod n a x) = syrMod m a (projThreePow m n h x) := by
  unfold syrMod
  simp [map_mul, map_pow, map_add, map_one, map_ofNat, projThreePow_inv2 h]

theorem e3_three_pow_mul {k n : ℕ} (hk : k ≤ n) (x : ZMod (3 ^ n)) :
    e3 n ((3 : ZMod (3 ^ n)) ^ k * x) =
      e3 (n - k) (projThreePow (n - k) n (Nat.sub_le n k) x) := by
  have hx : ((x.val : ℕ) : ZMod (3 ^ n)) = x := ZMod.natCast_zmod_val x
  have h3x : (((3 ^ k * x.val : ℕ) : ZMod (3 ^ n))) = (3 : ZMod (3 ^ n)) ^ k * x := by
    push_cast; rw [hx]
  have hproj : projThreePow (n - k) n (Nat.sub_le n k) x = ((x.val : ℕ) : ZMod (3 ^ (n - k))) := by
    conv_lhs => rw [← hx]
    rw [map_natCast]
  rw [← h3x, e3_natCast, hproj, e3_natCast]
  congr 1
  have hpow : ((3 ^ n : ℕ) : ℂ) = ((3 ^ k : ℕ) : ℂ) * ((3 ^ (n - k) : ℕ) : ℂ) := by
    have : 3 ^ n = 3 ^ k * 3 ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le hk]
    exact_mod_cast this
  have hne1 : ((3 ^ k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (three_pow_pos' k))
  have hne2 : ((3 ^ (n - k) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (three_pow_pos' (n - k)))
  rw [hpow]
  push_cast
  field_simp [hne1, hne2]

private theorem syrCharFun_three_pow_mul_add (m k : ℕ) (ξ : ZMod (3 ^ (m + k))) :
    syrCharFun (m + k) ((3 : ZMod (3 ^ (m + k))) ^ k * ξ) =
      syrCharFun m (projThreePow m (m + k) (Nat.le_add_right m k) ξ) := by
  induction k with
  | zero =>
    simp [projThreePow_refl]
  | succ k ih =>
    have hsplit : (3 : ZMod (3 ^ (m + k + 1))) ^ (k + 1) * ξ =
        3 * ((3 : ZMod (3 ^ (m + k + 1))) ^ k * ξ) := by ring
    change syrCharFun (m + k + 1) ((3 : ZMod (3 ^ (m + k + 1))) ^ (k + 1) * ξ) =
      syrCharFun m (projThreePow m (m + k + 1) (Nat.le_add_right m (k + 1)) ξ)
    rw [hsplit, syrCharFun_three_mul, map_mul, map_pow, map_ofNat, ih]
    congr 1
    rw [← projThreePow_succ, projThreePow_trans]

theorem syrCharFun_three_pow_mul {k n : ℕ} (hk : k ≤ n) (ξ : ZMod (3 ^ n)) :
    syrCharFun n ((3 : ZMod (3 ^ n)) ^ k * ξ) =
      syrCharFun (n - k) (projThreePow (n - k) n (Nat.sub_le n k) ξ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, (Nat.sub_add_cancel hk).symm⟩
  have h1 := syrCharFun_three_pow_mul_add m k ξ
  have hcast : ∀ (m' : ℕ) (hm' : m' = m) (h' : m' ≤ m + k),
      syrCharFun m' (projThreePow m' (m + k) h' ξ) =
        syrCharFun m (projThreePow m (m + k) (Nat.le_add_right m k) ξ) := by
    rintro _ rfl _; rfl
  rw [hcast (m + k - k) (Nat.add_sub_cancel m k) _]
  exact h1

theorem three_pow_dvd_iff_projThreePow_eq_zero {k n : ℕ} (hk : k ≤ n) (ξ : ZMod (3 ^ n)) :
    (3 : ZMod (3 ^ n)) ^ k ∣ ξ ↔ projThreePow k n hk ξ = 0 := by
  have hk_dvd : 3 ^ k ∣ 3 ^ n := Nat.pow_dvd_pow 3 hk
  constructor
  · rintro ⟨w, rfl⟩
    rw [map_mul, map_pow, map_ofNat]
    have h0 : ((3 ^ k : ℕ) : ZMod (3 ^ k)) = 0 := ZMod.natCast_self (3 ^ k)
    push_cast at h0
    rw [h0, zero_mul]
  · intro h0
    have hv : ξ.val % 3 ^ k = 0 := by
      rw [← projThreePow_val hk, h0, ZMod.val_zero]
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hv
    refine ⟨(q : ZMod (3 ^ n)), ?_⟩
    have hcast : ((3 ^ k * q : ℕ) : ZMod (3 ^ n)) = ξ := by
      rw [← hq, ZMod.natCast_zmod_val]
    simpa [Nat.cast_mul, Nat.cast_pow] using hcast.symm

/-- Explicit bijection between `ZMod (3^(n-m))` and the fiber of `projThreePow m n h` over `Z`. -/
theorem sum_projThreePow_fiber {α : Type*} [AddCommMonoid α] {m n : ℕ} (h : m ≤ n)
    (Z : ZMod (3 ^ m)) (g : ZMod (3 ^ n) → α) :
    ∑ Y ∈ Finset.univ.filter (fun Y : ZMod (3 ^ n) => projThreePow m n h Y = Z), g Y =
      ∑ u : ZMod (3 ^ (n - m)), g (((Z.val + 3 ^ m * u.val : ℕ) : ZMod (3 ^ n))) := by
  have hpow : 3 ^ m * 3 ^ (n - m) = 3 ^ n := by rw [← pow_add, Nat.add_sub_of_le h]
  have hlt : ∀ u : ZMod (3 ^ (n - m)), Z.val + 3 ^ m * u.val < 3 ^ n := by
    intro u
    have hZ := ZMod.val_lt Z
    have hu := ZMod.val_lt u
    have hle : 3 ^ m * (u.val + 1) ≤ 3 ^ m * 3 ^ (n - m) :=
      Nat.mul_le_mul_left _ hu
    nlinarith
  symm
  refine Finset.sum_bij
    (fun (u : ZMod (3 ^ (n - m))) _ => ((Z.val + 3 ^ m * u.val : ℕ) : ZMod (3 ^ n)))
    ?_ ?_ ?_ (fun _ _ => rfl)
  · intro u _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    apply ZMod.val_injective
    rw [projThreePow_val, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt u),
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt Z)]
  · intro u₁ _ u₂ _ heq
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt u₁),
      Nat.mod_eq_of_lt (hlt u₂)] at hv
    have h3pos : 0 < 3 ^ m := three_pow_pos' m
    have hmul : 3 ^ m * u₁.val = 3 ^ m * u₂.val := by omega
    exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left h3pos hmul)
  · intro Y hY
    have hYZ : projThreePow m n h Y = Z := (Finset.mem_filter.mp hY).2
    have hmod : Y.val % 3 ^ m = Z.val := by rw [← projThreePow_val h, hYZ]
    have hdiv_lt : Y.val / 3 ^ m < 3 ^ (n - m) := by
      rw [Nat.div_lt_iff_lt_mul (three_pow_pos' m)]
      rw [mul_comm, hpow]
      exact ZMod.val_lt Y
    refine ⟨((Y.val / 3 ^ m : ℕ) : ZMod (3 ^ (n - m))), Finset.mem_univ _, ?_⟩
    have hu_val : (((Y.val / 3 ^ m : ℕ) : ZMod (3 ^ (n - m)))).val = Y.val / 3 ^ m := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
    rw [hu_val]
    have hdm : Z.val + 3 ^ m * (Y.val / 3 ^ m) = Y.val := by
      have := Nat.div_add_mod Y.val (3 ^ m)
      omega
    rw [hdm, ZMod.natCast_zmod_val]

theorem card_projThreePow_fiber {m n : ℕ} (h : m ≤ n) (Z : ZMod (3 ^ m)) :
    (Finset.univ.filter (fun Y : ZMod (3 ^ n) => projThreePow m n h Y = Z)).card = 3 ^ (n - m) := by
  have h1 := sum_projThreePow_fiber h Z (fun _ => (1 : ℕ))
  simpa [ZMod.card] using h1

theorem syrMeasure_projThreePow_eq {m n : ℕ} (h : m ≤ n) (Z : ZMod (3 ^ m)) :
    ∑ Y ∈ Finset.univ.filter (fun Y : ZMod (3 ^ n) => projThreePow m n h Y = Z),
      syrMeasure n Y = syrMeasure m Z := by
  induction h with
  | refl =>
    have hflt : Finset.univ.filter (fun Y : ZMod (3 ^ m) => projThreePow m m le_rfl Y = Z) = {Z} := by
      ext Y; simp [projThreePow_refl]
    rw [hflt, Finset.sum_singleton]
  | @step k hk ih =>
    have hstep :
        ∑ Y ∈ Finset.univ.filter (fun Y : ZMod (3 ^ (k + 1)) => projThreePow m (k + 1) (Nat.le_succ_of_le hk) Y = Z),
          syrMeasure (k + 1) Y =
        ∑ W ∈ Finset.univ.filter (fun W : ZMod (3 ^ k) => projThreePow m k hk W = Z),
          ∑ Y ∈ Finset.univ.filter (fun Y : ZMod (3 ^ (k + 1)) => projThree k Y = W),
            syrMeasure (k + 1) Y := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (t := Finset.univ.filter (fun W : ZMod (3 ^ k) => projThreePow m k hk W = Z))
        (g := projThree k)]
      · apply Finset.sum_congr rfl
        intro W hW
        have hWZ : projThreePow m k hk W = Z := (Finset.mem_filter.mp hW).2
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext Y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, hYW⟩; exact hYW
        · intro hYW
          refine ⟨?_, hYW⟩
          rw [← projThreePow_trans hk (Nat.le_succ k), projThreePow_succ, hYW, hWZ]
      · intro Y hY
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hY ⊢
        rw [← projThreePow_succ, projThreePow_trans]
        exact hY
    rw [hstep]
    have hinner :
        ∑ W ∈ Finset.univ.filter (fun W : ZMod (3 ^ k) => projThreePow m k hk W = Z),
          ∑ Y ∈ Finset.univ.filter (fun Y : ZMod (3 ^ (k + 1)) => projThree k Y = W),
            syrMeasure (k + 1) Y =
        ∑ W ∈ Finset.univ.filter (fun W : ZMod (3 ^ k) => projThreePow m k hk W = Z),
          syrMeasure k W := by
      apply Finset.sum_congr rfl; intro W _
      exact syrMeasure_proj_eq k W
    rw [hinner, ih]

theorem avg3_syrMeasure {m n : ℕ} (h : m ≤ n) (Y : ZMod (3 ^ n)) :
    avg3 m n h (syrMeasure n) Y =
      (((3 ^ (n - m) : ℕ) : ℝ))⁻¹ * syrMeasure m (projThreePow m n h Y) := by
  unfold avg3
  rw [syrMeasure_projThreePow_eq h]

theorem osc3_nonneg {m n : ℕ} (h : m ≤ n) (f : ZMod (3 ^ n) → ℝ) :
    0 ≤ osc3 m n h f :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem osc3_add_le {m n : ℕ} (h : m ≤ n) (f g : ZMod (3 ^ n) → ℝ) :
    osc3 m n h (fun Y => f Y + g Y) ≤ osc3 m n h f + osc3 m n h g := by
  unfold osc3
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro Y _
  have havg : avg3 m n h (fun Y => f Y + g Y) Y = avg3 m n h f Y + avg3 m n h g Y := by
    unfold avg3; rw [Finset.sum_add_distrib, mul_add]
  rw [havg]
  have heq : f Y + g Y - (avg3 m n h f Y + avg3 m n h g Y) =
      (f Y - avg3 m n h f Y) + (g Y - avg3 m n h g Y) := by ring
  rw [heq]
  exact abs_add_le _ _

theorem osc3_sub_le {m n : ℕ} (h : m ≤ n) (f g : ZMod (3 ^ n) → ℝ) :
    osc3 m n h (fun Y => f Y - g Y) ≤ osc3 m n h f + osc3 m n h g := by
  unfold osc3
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro Y _
  have havg : avg3 m n h (fun Y => f Y - g Y) Y = avg3 m n h f Y - avg3 m n h g Y := by
    unfold avg3; rw [Finset.sum_sub_distrib, mul_sub]
  rw [havg]
  have heq : f Y - g Y - (avg3 m n h f Y - avg3 m n h g Y) =
      (f Y - avg3 m n h f Y) - (g Y - avg3 m n h g Y) := by ring
  rw [heq]
  exact abs_sub _ _

theorem osc3_smul {m n : ℕ} (h : m ≤ n) (c : ℝ) (f : ZMod (3 ^ n) → ℝ) :
    osc3 m n h (fun Y => c * f Y) = |c| * osc3 m n h f := by
  unfold osc3
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro Y _
  have havg : avg3 m n h (fun Y => c * f Y) Y = c * avg3 m n h f Y := by
    unfold avg3; rw [← Finset.mul_sum]; ring
  rw [havg, ← mul_sub, abs_mul]

theorem osc3_sum_le {ι : Type*} (s : Finset ι) {m n : ℕ} (h : m ≤ n)
    (F : ι → ZMod (3 ^ n) → ℝ) :
    osc3 m n h (fun Y => ∑ i ∈ s, F i Y) ≤ ∑ i ∈ s, osc3 m n h (F i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [osc3, avg3]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact le_trans (osc3_add_le h _ _) (add_le_add le_rfl ih)

theorem osc3_le_two_mul_l1 {m n : ℕ} (h : m ≤ n) (f : ZMod (3 ^ n) → ℝ) :
    osc3 m n h f ≤ 2 * ∑ Y : ZMod (3 ^ n), |f Y| := by
  have havg_sum : ∑ Y : ZMod (3 ^ n), |avg3 m n h f Y| ≤ ∑ Y : ZMod (3 ^ n), |f Y| := by
    calc
      ∑ Y : ZMod (3 ^ n), |avg3 m n h f Y|
          = ∑ Z : ZMod (3 ^ m),
              ∑ Y ∈ Finset.univ.filter (fun Y : ZMod (3 ^ n) => projThreePow m n h Y = Z),
                |avg3 m n h f Y| := by
            rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
      _ ≤ ∑ Z : ZMod (3 ^ m),
            ∑ Y ∈ Finset.univ.filter (fun Y : ZMod (3 ^ n) => projThreePow m n h Y = Z),
              (((3 ^ (n - m) : ℕ) : ℝ))⁻¹ *
                ∑ Y' ∈ Finset.univ.filter (fun Y' : ZMod (3 ^ n) => projThreePow m n h Y' = Z), |f Y'| := by
            apply Finset.sum_le_sum; intro Z _
            apply Finset.sum_le_sum; intro Y hY
            have hYZ : projThreePow m n h Y = Z := (Finset.mem_filter.mp hY).2
            unfold avg3
            rw [hYZ, abs_mul, abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ = ∑ Z : ZMod (3 ^ m),
            ∑ Y' ∈ Finset.univ.filter (fun Y' : ZMod (3 ^ n) => projThreePow m n h Y' = Z), |f Y'| := by
            apply Finset.sum_congr rfl; intro Z _
            rw [Finset.sum_const, card_projThreePow_fiber h Z, nsmul_eq_mul, ← mul_assoc]
            have hne : ((3 ^ (n - m) : ℕ) : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (ne_of_gt (three_pow_pos' (n - m)))
            rw [mul_inv_cancel₀ hne, one_mul]
      _ = ∑ Y : ZMod (3 ^ n), |f Y| :=
            Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  have htri : osc3 m n h f ≤ ∑ Y : ZMod (3 ^ n), |f Y| + ∑ Y : ZMod (3 ^ n), |avg3 m n h f Y| := by
    unfold osc3
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun Y _ => abs_sub _ _)
  linarith

theorem osc3_syrMeasure_le_two {m n : ℕ} (h : m ≤ n) :
    osc3 m n h (syrMeasure n) ≤ 2 := by
  refine le_trans (osc3_le_two_mul_l1 h (syrMeasure n)) ?_
  have h1 : ∑ Y : ZMod (3 ^ n), |syrMeasure n Y| = 1 := by
    have heq : ∑ Y : ZMod (3 ^ n), |syrMeasure n Y| = ∑ Y : ZMod (3 ^ n), syrMeasure n Y :=
      Finset.sum_congr rfl (fun Y _ => abs_of_nonneg (syrMeasure_nonneg n Y))
    rw [heq, syrMeasure_sum_eq_one]
  linarith

/-- **Subadditive Telescoping of `osc3` on `syrMeasure`**:
for `m ≤ k ≤ n`, `osc3 m n (syrMeasure n) ≤ osc3 k n (syrMeasure n) + osc3 m k (syrMeasure k)`. -/
theorem osc3_syrMeasure_telescope {m k n : ℕ} (hmk : m ≤ k) (hkn : k ≤ n) :
    osc3 m n (le_trans hmk hkn) (syrMeasure n) ≤
      osc3 k n hkn (syrMeasure n) + osc3 m k hmk (syrMeasure k) := by
  have hmid :
      ∑ Y : ZMod (3 ^ n),
        |avg3 k n hkn (syrMeasure n) Y - avg3 m n (le_trans hmk hkn) (syrMeasure n) Y| =
      osc3 m k hmk (syrMeasure k) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod (3 ^ k))))
      (g := projThreePow k n hkn) (fun _ _ => Finset.mem_univ _)]
    unfold osc3
    apply Finset.sum_congr rfl
    intro W _
    have hconst : ∀ Y ∈ Finset.univ.filter (fun Y : ZMod (3 ^ n) => projThreePow k n hkn Y = W),
        |avg3 k n hkn (syrMeasure n) Y - avg3 m n (le_trans hmk hkn) (syrMeasure n) Y| =
          (((3 ^ (n - k) : ℕ) : ℝ))⁻¹ * |syrMeasure k W - avg3 m k hmk (syrMeasure k) W| := by
      intro Y hY
      have hYW : projThreePow k n hkn Y = W := (Finset.mem_filter.mp hY).2
      rw [avg3_syrMeasure hkn, avg3_syrMeasure (le_trans hmk hkn), avg3_syrMeasure hmk, hYW,
        ← projThreePow_trans hmk hkn Y, hYW]
      have hpow : ((3 ^ (n - m) : ℕ) : ℝ) = ((3 ^ (n - k) : ℕ) : ℝ) * ((3 ^ (k - m) : ℕ) : ℝ) := by
        have : 3 ^ (n - m) = 3 ^ (n - k) * 3 ^ (k - m) := by
          rw [← pow_add]; congr 1; omega
        exact_mod_cast this
      rw [hpow, mul_inv, mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_projThreePow_fiber hkn W,
      nsmul_eq_mul, ← mul_assoc]
    have hne : ((3 ^ (n - k) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_of_gt (three_pow_pos' (n - k)))
    rw [mul_inv_cancel₀ hne, one_mul]
  rw [← hmid]
  unfold osc3
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro Y _
  exact abs_sub_le _ _ _

/-- **Exact DFT of the Scale-`3^(-m)` Fiber Average `avg3`**:
keeps frequencies divisible by `3^(n-m)` and annihilates all higher frequencies. -/
theorem dft3_avg3 {m n : ℕ} (h : m ≤ n) (f : ZMod (3 ^ n) → ℝ) (ξ : ZMod (3 ^ n)) :
    dft3 n (fun Y => (avg3 m n h f Y : ℂ)) ξ =
      if (3 : ZMod (3 ^ n)) ^ (n - m) ∣ ξ then dft3 n (fun Y => (f Y : ℂ)) ξ else 0 := by
  have hfib :
      dft3 n (fun Y => (avg3 m n h f Y : ℂ)) ξ =
        ∑ Z : ZMod (3 ^ m),
          ((((3 ^ (n - m) : ℕ) : ℂ))⁻¹ *
            ∑ Y' ∈ Finset.univ.filter (fun Y' : ZMod (3 ^ n) => projThreePow m n h Y' = Z), (f Y' : ℂ)) *
          ∑ Y ∈ Finset.univ.filter (fun Y : ZMod (3 ^ n) => projThreePow m n h Y = Z), e3 n (ξ * Y) := by
    unfold dft3
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod (3 ^ m))))
      (g := projThreePow m n h) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro Z _
    have hterm :
        ∀ Y ∈ Finset.univ.filter (fun Y : ZMod (3 ^ n) => projThreePow m n h Y = Z),
          (avg3 m n h f Y : ℂ) * e3 n (ξ * Y) =
            ((((3 ^ (n - m) : ℕ) : ℂ))⁻¹ *
              ∑ Y' ∈ Finset.univ.filter (fun Y' : ZMod (3 ^ n) => projThreePow m n h Y' = Z), (f Y' : ℂ)) *
            e3 n (ξ * Y) := by
      intro Y hY
      have hYZ : projThreePow m n h Y = Z := (Finset.mem_filter.mp hY).2
      unfold avg3
      rw [hYZ]
      push_cast
      rfl
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  rw [hfib]
  have hchar : ∀ Z : ZMod (3 ^ m),
      ∑ Y ∈ Finset.univ.filter (fun Y : ZMod (3 ^ n) => projThreePow m n h Y = Z), e3 n (ξ * Y) =
        e3 n (ξ * (Z.val : ZMod (3 ^ n))) *
          if (3 : ZMod (3 ^ n)) ^ (n - m) ∣ ξ then ((3 ^ (n - m) : ℕ) : ℂ) else 0 := by
    intro Z
    rw [sum_projThreePow_fiber h Z (fun Y => e3 n (ξ * Y))]
    have hsplit : ∀ u : ZMod (3 ^ (n - m)),
        e3 n (ξ * ((Z.val + 3 ^ m * u.val : ℕ) : ZMod (3 ^ n))) =
          e3 n (ξ * (Z.val : ZMod (3 ^ n))) *
            e3 (n - m) (projThreePow (n - m) n (Nat.sub_le n m) ξ * u) := by
      intro u
      push_cast
      rw [mul_add, e3_add]
      congr 1
      have hre : ξ * ((3 : ZMod (3 ^ n)) ^ m * (u.val : ZMod (3 ^ n))) =
          (3 : ZMod (3 ^ n)) ^ m * (ξ * (u.val : ZMod (3 ^ n))) := by ring
      rw [hre, e3_three_pow_mul h, map_mul, map_natCast, ZMod.natCast_zmod_val]
    simp_rw [hsplit, ← Finset.mul_sum, sum_e3_eq,
      ← three_pow_dvd_iff_projThreePow_eq_zero (Nat.sub_le n m) ξ]
  simp_rw [hchar]
  split_ifs with hdvd
  · rcases hdvd with ⟨η, rfl⟩
    unfold dft3
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod (3 ^ m))))
      (g := projThreePow m n h) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro Z _
    have hne : ((3 ^ (n - m) : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_of_gt (three_pow_pos' (n - m)))
    have hcancel :
        ((((3 ^ (n - m) : ℕ) : ℂ))⁻¹ *
          ∑ Y' ∈ Finset.univ.filter (fun Y' : ZMod (3 ^ n) => projThreePow m n h Y' = Z), (f Y' : ℂ)) *
        (e3 n ((3 : ZMod (3 ^ n)) ^ (n - m) * η * (Z.val : ZMod (3 ^ n))) * ((3 ^ (n - m) : ℕ) : ℂ)) =
        (∑ Y' ∈ Finset.univ.filter (fun Y' : ZMod (3 ^ n) => projThreePow m n h Y' = Z), (f Y' : ℂ)) *
          e3 n ((3 : ZMod (3 ^ n)) ^ (n - m) * η * (Z.val : ZMod (3 ^ n))) := by
      field_simp [hne]
    rw [hcancel, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro Y' hY'
    congr 1
    have hYZ : projThreePow m n h Y' = Z := (Finset.mem_filter.mp hY').2
    have hmod : Y'.val % 3 ^ m = Z.val := by rw [← projThreePow_val h, hYZ]
    have hdm : Y'.val = 3 ^ m * (Y'.val / 3 ^ m) + Z.val := by
      have := Nat.div_add_mod Y'.val (3 ^ m); omega
    have hYeq : Y' = (3 : ZMod (3 ^ n)) ^ m * ((Y'.val / 3 ^ m : ℕ) : ZMod (3 ^ n)) + (Z.val : ZMod (3 ^ n)) := by
      have hcast : ((Y'.val : ℕ) : ZMod (3 ^ n)) =
          ((3 ^ m * (Y'.val / 3 ^ m) + Z.val : ℕ) : ZMod (3 ^ n)) := congrArg Nat.cast hdm
      simpa [ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using hcast
    have h3n0 : (3 : ZMod (3 ^ n)) ^ n = 0 := by
      have h0 : ((3 ^ n : ℕ) : ZMod (3 ^ n)) = 0 := ZMod.natCast_self (3 ^ n)
      rw [Nat.cast_pow, Nat.cast_ofNat] at h0
      exact h0
    have hkill : (3 : ZMod (3 ^ n)) ^ (n - m) * η * Y' =
        (3 : ZMod (3 ^ n)) ^ (n - m) * η * (Z.val : ZMod (3 ^ n)) := by
      conv_lhs => rw [hYeq]
      have hpow : (3 : ZMod (3 ^ n)) ^ (n - m) * (3 : ZMod (3 ^ n)) ^ m = 0 := by
        rw [← pow_add, Nat.sub_add_cancel h, h3n0]
      calc
        (3 : ZMod (3 ^ n)) ^ (n - m) * η *
            ((3 : ZMod (3 ^ n)) ^ m * ((Y'.val / 3 ^ m : ℕ) : ZMod (3 ^ n)) + (Z.val : ZMod (3 ^ n)))
            = ((3 : ZMod (3 ^ n)) ^ (n - m) * (3 : ZMod (3 ^ n)) ^ m) * (η * ((Y'.val / 3 ^ m : ℕ) : ZMod (3 ^ n))) +
                (3 : ZMod (3 ^ n)) ^ (n - m) * η * (Z.val : ZMod (3 ^ n)) := by ring
        _ = (3 : ZMod (3 ^ n)) ^ (n - m) * η * (Z.val : ZMod (3 ^ n)) := by
              rw [hpow, zero_mul, zero_add]
    rw [hkill]
  · simp

/-- **Exact High-Frequency Plancherel Bound for `osc3`**:
`(osc3 m n h f)^2 ≤ ∑_{3^(n-m) ∤ ξ} ‖dft3 n f ξ‖^2`. -/
theorem osc3_sq_le_high_freq_dft3 {m n : ℕ} (h : m ≤ n) (f : ZMod (3 ^ n) → ℝ) :
    (osc3 m n h f) ^ 2 ≤
      ∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod (3 ^ n) => ¬ ((3 : ZMod (3 ^ n)) ^ (n - m) ∣ ξ)),
        ‖dft3 n (fun Y => (f Y : ℂ)) ξ‖ ^ 2 := by
  have hcs : (osc3 m n h f) ^ 2 ≤
      ((3 ^ n : ℕ) : ℝ) * ∑ Y : ZMod (3 ^ n), |f Y - avg3 m n h f Y| ^ 2 := by
    unfold osc3
    let a : ZMod (3 ^ n) → ℝ := fun Y => |f Y - avg3 m n h f Y|
    have hnn : 0 ≤ ∑ X : ZMod (3 ^ n), ∑ Y : ZMod (3 ^ n), (a X - a Y) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp :
        ∑ X : ZMod (3 ^ n), ∑ Y : ZMod (3 ^ n), (a X - a Y) ^ 2 =
          2 * (((3 ^ n : ℕ) : ℝ) * ∑ Y : ZMod (3 ^ n), a Y ^ 2 - (∑ Y : ZMod (3 ^ n), a Y) ^ 2) := by
      have h1 : ∀ X : ZMod (3 ^ n),
          ∑ Y : ZMod (3 ^ n), (a X - a Y) ^ 2 =
            ((3 ^ n : ℕ) : ℝ) * a X ^ 2 - 2 * a X * ∑ Y : ZMod (3 ^ n), a Y +
              ∑ Y : ZMod (3 ^ n), a Y ^ 2 := by
        intro X
        have hterm : ∀ Y : ZMod (3 ^ n), (a X - a Y) ^ 2 = a X ^ 2 - 2 * a X * a Y + a Y ^ 2 :=
          fun Y => by ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum]
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      rw [← Finset.mul_sum]
      ring
    linarith
  let d : ZMod (3 ^ n) → ℂ := fun Y => ((f Y - avg3 m n h f Y : ℝ) : ℂ)
  have hpl := dft3_plancherel n d
  have hl2 : ∑ Y : ZMod (3 ^ n), ‖d Y‖ ^ 2 = ∑ Y : ZMod (3 ^ n), |f Y - avg3 m n h f Y| ^ 2 := by
    apply Finset.sum_congr rfl; intro Y _
    dsimp only [d]
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hl2] at hpl
  have hdft : ∀ ξ : ZMod (3 ^ n),
      dft3 n d ξ =
        if (3 : ZMod (3 ^ n)) ^ (n - m) ∣ ξ then 0 else dft3 n (fun Y => (f Y : ℂ)) ξ := by
    intro ξ
    have hlin : dft3 n d ξ = dft3 n (fun Y => (f Y : ℂ)) ξ - dft3 n (fun Y => (avg3 m n h f Y : ℂ)) ξ := by
      unfold dft3 d
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro Y _
      push_cast; ring
    rw [hlin, dft3_avg3 h f ξ]
    split_ifs <;> simp
  have hsum_eq :
      ∑ ξ : ZMod (3 ^ n), ‖dft3 n d ξ‖ ^ 2 =
        ∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod (3 ^ n) => ¬ ((3 : ZMod (3 ^ n)) ^ (n - m) ∣ ξ)),
          ‖dft3 n (fun Y => (f Y : ℂ)) ξ‖ ^ 2 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro ξ _
    rw [hdft ξ]
    split_ifs <;> simp
  rw [← hsum_eq, hpl]
  exact hcs

end ProjAndOsc

/-!
## 2. Elementary Finite-Truncation Geometric Weights & Chernoff Bounds
-/

/-- Exact `Geom(2)^d` weight `2^(-∑ (t i + 1))` on the finite truncated cube `Fin d → Fin P`. -/
noncomputable def geomTupleWeight {d P : ℕ} (t : Fin d → Fin P) : ℝ :=
  (1 / 2 : ℝ) ^ (∑ i : Fin d, ((t i).val + 1))

/-- Half-open slice sum `∑_{r ∈ [i, j)} ((t r).val + 1)` on `Fin d → Fin P`. -/
def tupleSliceSum {d P : ℕ} (t : Fin d → Fin P) (i j : ℕ) : ℕ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin d => i ≤ r.val ∧ r.val < j), ((t r).val + 1)

section FiniteChernoff

open scoped Classical

theorem geomTupleWeight_nonneg {d P : ℕ} (t : Fin d → Fin P) :
    0 ≤ geomTupleWeight t := by
  unfold geomTupleWeight; positivity

theorem sum_geom_fin_eq (P : ℕ) {q : ℝ} (hq : q ≠ 1) :
    ∑ a : Fin P, q ^ (a.val + 1) = q * (1 - q ^ P) / (1 - q) := by
  have h1 : ∑ a : Fin P, q ^ (a.val + 1) = q * ∑ k ∈ Finset.range P, q ^ k := by
    rw [Finset.mul_sum]
    have hfin := Fin.sum_univ_eq_sum_range (fun k : ℕ => q ^ (k + 1)) P
    rw [hfin]
    apply Finset.sum_congr rfl; intro k _
    rw [pow_succ]; ring
  rw [h1, geom_sum_eq hq]
  have hne : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  have hne' : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  field_simp [hne, hne']
  ring

theorem sum_geom_fin_le (P : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑ a : Fin P, q ^ (a.val + 1) ≤ q / (1 - q) := by
  rw [sum_geom_fin_eq P (ne_of_lt hq1)]
  have h1 : 0 < 1 - q := sub_pos.mpr hq1
  have h2 : 0 ≤ q ^ P := pow_nonneg hq0 P
  rw [div_le_div_iff_of_pos_right h1]
  nlinarith

theorem sum_geomTupleWeight (d P : ℕ) :
    ∑ t : Fin d → Fin P, geomTupleWeight t = (1 - (1 / 2 : ℝ) ^ P) ^ d := by
  have hprod : ∀ t : Fin d → Fin P,
      geomTupleWeight t = ∏ i : Fin d, (1 / 2 : ℝ) ^ ((t i).val + 1) := by
    intro t
    unfold geomTupleWeight
    rw [Finset.prod_pow_eq_pow_sum]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (_ : Fin d) (a : Fin P) => (1 / 2 : ℝ) ^ (a.val + 1))]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [sum_geom_fin_eq P (by norm_num)]
  ring

/-- Finite-truncation MGF bound: for all `0 < r < 2`,
`∑ t : Fin d → Fin P, geomTupleWeight t * r^(∑ (t i + 1)) ≤ (r / (2 - r))^d`. -/
theorem geomTrunc_mgf_le (d P : ℕ) {r : ℝ} (hr0 : 0 < r) (hr2 : r < 2) :
    ∑ t : Fin d → Fin P, geomTupleWeight t * r ^ (∑ i : Fin d, ((t i).val + 1)) ≤
      (r / (2 - r)) ^ d := by
  have hprod : ∀ t : Fin d → Fin P,
      geomTupleWeight t * r ^ (∑ i : Fin d, ((t i).val + 1)) =
        ∏ i : Fin d, (r / 2) ^ ((t i).val + 1) := by
    intro t
    unfold geomTupleWeight
    rw [← mul_pow, Finset.prod_pow_eq_pow_sum]
    ring_nf
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (_ : Fin d) (a : Fin P) => (r / 2) ^ (a.val + 1))]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 : ∑ a : Fin P, (r / 2) ^ (a.val + 1) ≤ r / (2 - r) := by
    have hle := sum_geom_fin_le P (q := r / 2) (by linarith) (by linarith)
    have heq : (r / 2) / (1 - r / 2) = r / (2 - r) := by
      have hne : 2 - r ≠ 0 := by linarith
      field_simp [hne]
    rwa [heq] at hle
  have hnn : 0 ≤ ∑ a : Fin P, (r / 2) ^ (a.val + 1) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  exact pow_le_pow_left₀ hnn h1 d

/-- **Pure-Rational Upper Tail** (tilted at `r = 3 / 2`, where `r / (2 - r) = 3`):
`P(|Geom_P(2)^d| ≥ L) ≤ (2 / 3)^L * 3^d`. -/
theorem geomTrunc_upper_three_halves (d P L : ℕ) :
    ∑ t ∈ Finset.univ.filter (fun t : Fin d → Fin P => L ≤ ∑ i : Fin d, ((t i).val + 1)),
      geomTupleWeight t ≤ (2 / 3 : ℝ) ^ L * (3 : ℝ) ^ d := by
  have hmgf := geomTrunc_mgf_le d P (r := 3 / 2) (by norm_num) (by norm_num)
  have hval : ((3 / 2 : ℝ) / (2 - 3 / 2)) ^ d = (3 : ℝ) ^ d := by norm_num
  rw [hval] at hmgf
  have hmarkov :
      ((3 / 2 : ℝ) ^ L) *
        ∑ t ∈ Finset.univ.filter (fun t : Fin d → Fin P => L ≤ ∑ i : Fin d, ((t i).val + 1)),
          geomTupleWeight t ≤
      ∑ t : Fin d → Fin P, geomTupleWeight t * (3 / 2 : ℝ) ^ (∑ i : Fin d, ((t i).val + 1)) := by
    rw [Finset.mul_sum]
    calc
      ∑ t ∈ Finset.univ.filter (fun t : Fin d → Fin P => L ≤ ∑ i : Fin d, ((t i).val + 1)),
          (3 / 2 : ℝ) ^ L * geomTupleWeight t
          ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin d → Fin P => L ≤ ∑ i : Fin d, ((t i).val + 1)),
              geomTupleWeight t * (3 / 2 : ℝ) ^ (∑ i : Fin d, ((t i).val + 1)) := by
            apply Finset.sum_le_sum; intro t ht
            have hL : L ≤ ∑ i : Fin d, ((t i).val + 1) := (Finset.mem_filter.mp ht).2
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (by norm_num) hL) (geomTupleWeight_nonneg t)
      _ ≤ ∑ t : Fin d → Fin P, geomTupleWeight t * (3 / 2 : ℝ) ^ (∑ i : Fin d, ((t i).val + 1)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun t _ _ => mul_nonneg (geomTupleWeight_nonneg t) (by positivity))
  have hcomb : ((3 / 2 : ℝ) ^ L) *
      ∑ t ∈ Finset.univ.filter (fun t : Fin d → Fin P => L ≤ ∑ i : Fin d, ((t i).val + 1)),
        geomTupleWeight t ≤ (3 : ℝ) ^ d := le_trans hmarkov hmgf
  have hinv : (2 / 3 : ℝ) ^ L * (3 / 2 : ℝ) ^ L = 1 := by rw [← mul_pow]; norm_num
  have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ L)
  rw [← mul_assoc, hinv, one_mul] at hmul
  exact hmul

/-- Corollary of `geomTrunc_upper_three_halves` at `L = 3 * d`: `P(|Geom_P(2)^d| ≥ 3d) ≤ (8/9)^d`. -/
theorem geomTrunc_upper_three_mul (d P : ℕ) :
    ∑ t ∈ Finset.univ.filter (fun t : Fin d → Fin P => 3 * d ≤ ∑ i : Fin d, ((t i).val + 1)),
      geomTupleWeight t ≤ (8 / 9 : ℝ) ^ d := by
  have h := geomTrunc_upper_three_halves d P (3 * d)
  have heq : (2 / 3 : ℝ) ^ (3 * d) * (3 : ℝ) ^ d = (8 / 9 : ℝ) ^ d := by
    rw [pow_mul, ← mul_pow]; norm_num
  rwa [heq] at h

private theorem one_div_one_add_le_exp {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    (1 + t)⁻¹ ≤ Real.exp (-(2 / 3 : ℝ) * t) := by
  have hpos : 0 < 1 + t := by linarith
  have h1 : (1 + t)⁻¹ ≤ 1 - (2 / 3 : ℝ) * t := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    nlinarith
  have h2 : 1 - (2 / 3 : ℝ) * t ≤ Real.exp (-(2 / 3 : ℝ) * t) := by
    have := Real.add_one_le_exp (-(2 / 3 : ℝ) * t)
    linarith
  exact le_trans h1 h2

private theorem one_div_one_sub_sq_le_exp {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    (1 - t ^ 2)⁻¹ ≤ Real.exp ((4 / 3 : ℝ) * t ^ 2) := by
  have hpos : 0 < 1 - t ^ 2 := by nlinarith
  have h1 : (1 - t ^ 2)⁻¹ ≤ 1 + (4 / 3 : ℝ) * t ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith
  have h2 : 1 + (4 / 3 : ℝ) * t ^ 2 ≤ Real.exp ((4 / 3 : ℝ) * t ^ 2) := by
    have := Real.add_one_le_exp ((4 / 3 : ℝ) * t ^ 2)
    linarith
  exact le_trans h1 h2

private theorem geomTrunc_upper_chernoff_param (d P : ℕ) {lam t : ℝ}
    (hlam : 0 ≤ lam) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    ∑ x ∈ Finset.univ.filter
        (fun x : Fin d → Fin P => 2 * (d : ℝ) + lam ≤ ((∑ i : Fin d, ((x i).val + 1) : ℕ) : ℝ)),
      geomTupleWeight x ≤ Real.exp (-(2 / 3 : ℝ) * t * lam + (4 / 3 : ℝ) * t ^ 2 * (d : ℝ)) := by
  have hr0 : 0 < 1 + t := by linarith
  have hr2 : 1 + t < 2 := by linarith
  have hmgf := geomTrunc_mgf_le d P (r := 1 + t) hr0 hr2
  have hmarkov :
      (1 + t) ^ (2 * (d : ℝ) + lam) *
        ∑ x ∈ Finset.univ.filter
            (fun x : Fin d → Fin P => 2 * (d : ℝ) + lam ≤ ((∑ i : Fin d, ((x i).val + 1) : ℕ) : ℝ)),
          geomTupleWeight x ≤
      ∑ x : Fin d → Fin P, geomTupleWeight x * (1 + t) ^ (∑ i : Fin d, ((x i).val + 1)) := by
    rw [Finset.mul_sum]
    calc
      ∑ x ∈ Finset.univ.filter
          (fun x : Fin d → Fin P => 2 * (d : ℝ) + lam ≤ ((∑ i : Fin d, ((x i).val + 1) : ℕ) : ℝ)),
          (1 + t) ^ (2 * (d : ℝ) + lam) * geomTupleWeight x
          ≤ ∑ x ∈ Finset.univ.filter
              (fun x : Fin d → Fin P => 2 * (d : ℝ) + lam ≤ ((∑ i : Fin d, ((x i).val + 1) : ℕ) : ℝ)),
              geomTupleWeight x * (1 + t) ^ (∑ i : Fin d, ((x i).val + 1)) := by
            apply Finset.sum_le_sum; intro x hx
            have hle : 2 * (d : ℝ) + lam ≤ ((∑ i : Fin d, ((x i).val + 1) : ℕ) : ℝ) :=
              (Finset.mem_filter.mp hx).2
            rw [mul_comm, ← Real.rpow_natCast (1 + t)]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by linarith) hle) (geomTupleWeight_nonneg x)
      _ ≤ ∑ x : Fin d → Fin P, geomTupleWeight x * (1 + t) ^ (∑ i : Fin d, ((x i).val + 1)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun x _ _ => mul_nonneg (geomTupleWeight_nonneg x) (by positivity))
  have hcomb := le_trans hmarkov hmgf
  have hpos_rpow : 0 < (1 + t) ^ (2 * (d : ℝ) + lam) := Real.rpow_pos_of_pos hr0 _
  have hdiv :
      ∑ x ∈ Finset.univ.filter
          (fun x : Fin d → Fin P => 2 * (d : ℝ) + lam ≤ ((∑ i : Fin d, ((x i).val + 1) : ℕ) : ℝ)),
        geomTupleWeight x ≤
      ((1 + t)⁻¹) ^ lam * ((1 - t ^ 2)⁻¹) ^ d := by
    have h1 := (le_div_iff₀' hpos_rpow).mpr hcomb
    refine le_trans h1 ?_
    have hsplit : (1 + t) ^ (2 * (d : ℝ) + lam) = (1 + t) ^ (2 * d) * (1 + t) ^ lam := by
      rw [Real.rpow_add hr0]
      congr 1
      have hcast : (2 * (d : ℝ)) = ((2 * d : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, Real.rpow_natCast]
    rw [hsplit, Real.inv_rpow (le_of_lt hr0), inv_pow]
    have hsub : 2 - (1 + t) = 1 - t := by ring
    rw [hsub]
    have hne1 : 1 + t ≠ 0 := by linarith
    have hne2 : 1 - t ≠ 0 := by linarith
    have hne3 : (1 + t) ^ lam ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hr0 lam)
    have hfac : ((1 + t) / (1 - t)) ^ d / ((1 + t) ^ (2 * d) * (1 + t) ^ lam) =
        ((1 + t) ^ lam)⁻¹ * ((1 - t ^ 2) ^ d)⁻¹ := by
      have h2d : (1 + t) ^ (2 * d) = (1 + t) ^ d * (1 + t) ^ d := by
        rw [← pow_add]; congr 1; ring
      have hsq : (1 - t ^ 2) ^ d = (1 - t) ^ d * (1 + t) ^ d := by
        rw [← mul_pow]; congr 1; ring
      rw [div_pow, h2d, hsq]
      field_simp [hne1, hne2, hne3]
    exact le_of_eq hfac
  refine le_trans hdiv ?_
  have hb1 : ((1 + t)⁻¹) ^ lam ≤ Real.exp (-(2 / 3 : ℝ) * t * lam) := by
    have hbase := one_div_one_add_le_exp ht0 ht1
    calc
      ((1 + t)⁻¹) ^ lam ≤ (Real.exp (-(2 / 3 : ℝ) * t)) ^ lam :=
        Real.rpow_le_rpow (by positivity) hbase hlam
      _ = Real.exp (-(2 / 3 : ℝ) * t * lam) := by rw [← Real.exp_mul]
  have hb2 : ((1 - t ^ 2)⁻¹) ^ d ≤ Real.exp ((4 / 3 : ℝ) * t ^ 2 * (d : ℝ)) := by
    have hbase := one_div_one_sub_sq_le_exp ht0 ht1
    have hnn : 0 ≤ (1 - t ^ 2)⁻¹ := by
      have : 0 < 1 - t ^ 2 := by nlinarith
      positivity
    calc
      ((1 - t ^ 2)⁻¹) ^ d ≤ (Real.exp ((4 / 3 : ℝ) * t ^ 2)) ^ d :=
        pow_le_pow_left₀ hnn hbase d
      _ = Real.exp ((4 / 3 : ℝ) * t ^ 2 * (d : ℝ)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
  rw [Real.exp_add]
  have hsq_pos : 0 < 1 - t ^ 2 := by nlinarith
  exact mul_le_mul hb1 hb2 (by positivity) (by positivity)

private theorem geomTrunc_lower_chernoff_param (d P : ℕ) {lam t : ℝ}
    (hlam : 0 ≤ lam) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    ∑ x ∈ Finset.univ.filter
        (fun x : Fin d → Fin P => ((∑ i : Fin d, ((x i).val + 1) : ℕ) : ℝ) ≤ 2 * (d : ℝ) - lam),
      geomTupleWeight x ≤ Real.exp (-(2 / 3 : ℝ) * t * lam + (4 / 3 : ℝ) * t ^ 2 * (d : ℝ)) := by
  have hr0 : 0 < 1 - t := by linarith
  have hr2 : 1 - t < 2 := by linarith
  have hmgf := geomTrunc_mgf_le d P (r := 1 - t) hr0 hr2
  have hmarkov :
      (1 - t) ^ (2 * (d : ℝ) - lam) *
        ∑ x ∈ Finset.univ.filter
            (fun x : Fin d → Fin P => ((∑ i : Fin d, ((x i).val + 1) : ℕ) : ℝ) ≤ 2 * (d : ℝ) - lam),
          geomTupleWeight x ≤
      ∑ x : Fin d → Fin P, geomTupleWeight x * (1 - t) ^ (∑ i : Fin d, ((x i).val + 1)) := by
    rw [Finset.mul_sum]
    calc
      ∑ x ∈ Finset.univ.filter
          (fun x : Fin d → Fin P => ((∑ i : Fin d, ((x i).val + 1) : ℕ) : ℝ) ≤ 2 * (d : ℝ) - lam),
          (1 - t) ^ (2 * (d : ℝ) - lam) * geomTupleWeight x
          ≤ ∑ x ∈ Finset.univ.filter
              (fun x : Fin d → Fin P => ((∑ i : Fin d, ((x i).val + 1) : ℕ) : ℝ) ≤ 2 * (d : ℝ) - lam),
              geomTupleWeight x * (1 - t) ^ (∑ i : Fin d, ((x i).val + 1)) := by
            apply Finset.sum_le_sum; intro x hx
            have hle : ((∑ i : Fin d, ((x i).val + 1) : ℕ) : ℝ) ≤ 2 * (d : ℝ) - lam :=
              (Finset.mem_filter.mp hx).2
            rw [mul_comm, ← Real.rpow_natCast (1 - t)]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_ge hr0 (by linarith) hle) (geomTupleWeight_nonneg x)
      _ ≤ ∑ x : Fin d → Fin P, geomTupleWeight x * (1 - t) ^ (∑ i : Fin d, ((x i).val + 1)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun x _ _ => mul_nonneg (geomTupleWeight_nonneg x) (by positivity))
  have hcomb := le_trans hmarkov hmgf
  have hpos_rpow : 0 < (1 - t) ^ (2 * (d : ℝ) - lam) := Real.rpow_pos_of_pos hr0 _
  have hdiv :
      ∑ x ∈ Finset.univ.filter
          (fun x : Fin d → Fin P => ((∑ i : Fin d, ((x i).val + 1) : ℕ) : ℝ) ≤ 2 * (d : ℝ) - lam),
        geomTupleWeight x ≤
      (1 - t) ^ lam * ((1 - t ^ 2)⁻¹) ^ d := by
    have h1 := (le_div_iff₀' hpos_rpow).mpr hcomb
    refine le_trans h1 ?_
    have hsplit : (1 - t) ^ (2 * (d : ℝ) - lam) = (1 - t) ^ (2 * d) / (1 - t) ^ lam := by
      rw [Real.rpow_sub hr0]
      congr 1
      have hcast : (2 * (d : ℝ)) = ((2 * d : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, Real.rpow_natCast]
    rw [hsplit, inv_pow]
    have hsub : 2 - (1 - t) = 1 + t := by ring
    rw [hsub]
    have hne1 : 1 - t ≠ 0 := by linarith
    have hne2 : 1 + t ≠ 0 := by linarith
    have hne3 : (1 - t) ^ lam ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hr0 lam)
    have hfac : ((1 - t) / (1 + t)) ^ d / ((1 - t) ^ (2 * d) / (1 - t) ^ lam) =
        (1 - t) ^ lam * ((1 - t ^ 2) ^ d)⁻¹ := by
      have h2d : (1 - t) ^ (2 * d) = (1 - t) ^ d * (1 - t) ^ d := by
        rw [← pow_add]; congr 1; ring
      have hsq : (1 - t ^ 2) ^ d = (1 - t) ^ d * (1 + t) ^ d := by
        rw [← mul_pow]; congr 1; ring
      rw [div_pow, h2d, hsq]
      field_simp [hne1, hne2, hne3]
    exact le_of_eq hfac
  refine le_trans hdiv ?_
  have hb1 : (1 - t) ^ lam ≤ Real.exp (-(2 / 3 : ℝ) * t * lam) := by
    have hbase : 1 - t ≤ Real.exp (-(2 / 3 : ℝ) * t) := by
      have h1 : 1 - t ≤ Real.exp (-t) := by
        have := Real.add_one_le_exp (-t); linarith
      exact le_trans h1 (Real.exp_le_exp.mpr (by linarith))
    calc
      (1 - t) ^ lam ≤ (Real.exp (-(2 / 3 : ℝ) * t)) ^ lam :=
        Real.rpow_le_rpow (le_of_lt hr0) hbase hlam
      _ = Real.exp (-(2 / 3 : ℝ) * t * lam) := by rw [← Real.exp_mul]
  have hb2 : ((1 - t ^ 2)⁻¹) ^ d ≤ Real.exp ((4 / 3 : ℝ) * t ^ 2 * (d : ℝ)) := by
    have hbase := one_div_one_sub_sq_le_exp ht0 ht1
    have hnn : 0 ≤ (1 - t ^ 2)⁻¹ := by
      have : 0 < 1 - t ^ 2 := by nlinarith
      positivity
    calc
      ((1 - t ^ 2)⁻¹) ^ d ≤ (Real.exp ((4 / 3 : ℝ) * t ^ 2)) ^ d :=
        pow_le_pow_left₀ hnn hbase d
      _ = Real.exp ((4 / 3 : ℝ) * t ^ 2 * (d : ℝ)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
  rw [Real.exp_add]
  have hsq_pos : 0 < 1 - t ^ 2 := by nlinarith
  exact mul_le_mul hb1 hb2 (by positivity) (by positivity)

/-- **Two-Sided Finite-Truncation Chernoff Bound** (replaces Tao's complex-contour Lemma 2.2 (ii)):
for every `d ≥ 1`, every truncation `P`, and every `lam ≥ 0`,
`P(|∑_{i < d} a_i - 2 d| ≥ lam) ≤ 2 * (exp(-lam^2 / (12 d)) + exp(-lam / 6))`. -/
theorem geomTrunc_two_sided_chernoff {d : ℕ} (hd : 1 ≤ d) (P : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∑ x ∈ Finset.univ.filter
        (fun x : Fin d → Fin P =>
          lam ≤ |((∑ i : Fin d, ((x i).val + 1) : ℕ) : ℝ) - 2 * (d : ℝ)|),
      geomTupleWeight x ≤
    2 * (Real.exp (-(lam ^ 2 / (12 * (d : ℝ)))) + Real.exp (-(lam / 6))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let t : ℝ := min (1 / 2 : ℝ) (lam / (4 * (d : ℝ)))
  have ht0 : 0 ≤ t := le_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1 / 2 := min_le_left _ _
  have hexp_le :
      Real.exp (-(2 / 3 : ℝ) * t * lam + (4 / 3 : ℝ) * t ^ 2 * (d : ℝ)) ≤
        Real.exp (-(lam ^ 2 / (12 * (d : ℝ)))) + Real.exp (-(lam / 6)) := by
    by_cases hcase : lam ≤ 2 * (d : ℝ)
    · have ht_eq : t = lam / (4 * (d : ℝ)) := by
        dsimp only [t]
        apply min_eq_right
        rw [div_le_iff₀ (by positivity)]
        linarith
      have harg : -(2 / 3 : ℝ) * t * lam + (4 / 3 : ℝ) * t ^ 2 * (d : ℝ) =
          -(lam ^ 2 / (12 * (d : ℝ))) := by
        rw [ht_eq]
        field_simp [ne_of_gt hd_pos]
        ring
      rw [harg]
      linarith [Real.exp_pos (-(lam / 6))]
    · have ht_eq : t = 1 / 2 := by
        dsimp only [t]
        apply min_eq_left
        rw [le_div_iff₀ (by positivity)]
        linarith
      have harg : -(2 / 3 : ℝ) * t * lam + (4 / 3 : ℝ) * t ^ 2 * (d : ℝ) ≤ -(lam / 6) := by
        rw [ht_eq]
        linarith
      have h1 : Real.exp (-(2 / 3 : ℝ) * t * lam + (4 / 3 : ℝ) * t ^ 2 * (d : ℝ)) ≤
          Real.exp (-(lam / 6)) := Real.exp_le_exp.mpr harg
      linarith [Real.exp_pos (-(lam ^ 2 / (12 * (d : ℝ))))]
  have hsub :
      Finset.univ.filter
        (fun x : Fin d → Fin P =>
          lam ≤ |((∑ i : Fin d, ((x i).val + 1) : ℕ) : ℝ) - 2 * (d : ℝ)|) ⊆
      Finset.univ.filter
        (fun x : Fin d → Fin P => 2 * (d : ℝ) + lam ≤ ((∑ i : Fin d, ((x i).val + 1) : ℕ) : ℝ)) ∪
      Finset.univ.filter
        (fun x : Fin d → Fin P => ((∑ i : Fin d, ((x i).val + 1) : ℕ) : ℝ) ≤ 2 * (d : ℝ) - lam) := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rcases le_abs.mp hx with hpos | hneg
    · left; linarith
    · right; linarith
  have h1 :
      ∑ x ∈ Finset.univ.filter
          (fun x : Fin d → Fin P =>
            lam ≤ |((∑ i : Fin d, ((x i).val + 1) : ℕ) : ℝ) - 2 * (d : ℝ)|),
        geomTupleWeight x ≤
      ∑ x ∈ Finset.univ.filter
          (fun x : Fin d → Fin P => 2 * (d : ℝ) + lam ≤ ((∑ i : Fin d, ((x i).val + 1) : ℕ) : ℝ)),
        geomTupleWeight x +
      ∑ x ∈ Finset.univ.filter
          (fun x : Fin d → Fin P => ((∑ i : Fin d, ((x i).val + 1) : ℕ) : ℝ) ≤ 2 * (d : ℝ) - lam),
        geomTupleWeight x := by
    calc
      _ ≤ ∑ x ∈ Finset.univ.filter
              (fun x : Fin d → Fin P => 2 * (d : ℝ) + lam ≤ ((∑ i : Fin d, ((x i).val + 1) : ℕ) : ℝ)) ∪
            Finset.univ.filter
              (fun x : Fin d → Fin P => ((∑ i : Fin d, ((x i).val + 1) : ℕ) : ℝ) ≤ 2 * (d : ℝ) - lam),
            geomTupleWeight x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => geomTupleWeight_nonneg x)
      _ ≤ _ := by
        have hui := Finset.sum_union_inter
          (s₁ := Finset.univ.filter
            (fun x : Fin d → Fin P => 2 * (d : ℝ) + lam ≤ ((∑ i : Fin d, ((x i).val + 1) : ℕ) : ℝ)))
          (s₂ := Finset.univ.filter
            (fun x : Fin d → Fin P => ((∑ i : Fin d, ((x i).val + 1) : ℕ) : ℝ) ≤ 2 * (d : ℝ) - lam))
          (f := geomTupleWeight)
        have hinter : 0 ≤ ∑ x ∈
            Finset.univ.filter
              (fun x : Fin d → Fin P => 2 * (d : ℝ) + lam ≤ ((∑ i : Fin d, ((x i).val + 1) : ℕ) : ℝ)) ∩
            Finset.univ.filter
              (fun x : Fin d → Fin P => ((∑ i : Fin d, ((x i).val + 1) : ℕ) : ℝ) ≤ 2 * (d : ℝ) - lam),
            geomTupleWeight x :=
          Finset.sum_nonneg (fun x _ => geomTupleWeight_nonneg x)
        linarith
  have hu := geomTrunc_upper_chernoff_param d P hlam ht0 ht1
  have hl := geomTrunc_lower_chernoff_param d P hlam ht0 ht1
  linarith

/-- **Marginal Slice Chernoff Bound**: for any slice `0 ≤ i < j ≤ n`,
`P(|tupleSliceSum t i j - 2(j - i)| ≥ lam) ≤ 2 * (exp(-lam^2 / (12 (j - i))) + exp(-lam / 6))`. -/
theorem geomTrunc_slice_chernoff {n P i j : ℕ} (hij : i < j) (hjn : j ≤ n)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ∑ t ∈ Finset.univ.filter
        (fun t : Fin n → Fin P =>
          lam ≤ |((tupleSliceSum t i j : ℕ) : ℝ) - 2 * ((j - i : ℕ) : ℝ)|),
      geomTupleWeight t ≤
    2 * (Real.exp (-(lam ^ 2 / (12 * ((j - i : ℕ) : ℝ)))) + Real.exp (-(lam / 6))) := by
  let S : Finset (Fin n) := Finset.univ.filter (fun r : Fin n => i ≤ r.val ∧ r.val < j)
  let e_in : Fin (j - i) ≃ {r : Fin n // r ∈ S} :=
    { toFun := fun k =>
        ⟨⟨i + k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩⟩
      invFun := fun r =>
        ⟨r.val.val - i, by
          have hr := (Finset.mem_filter.mp r.2).2
          omega⟩
      left_inv := fun k => by apply Fin.ext; dsimp only; omega
      right_inv := fun r => by
        apply Subtype.ext; apply Fin.ext; dsimp only
        have hr := (Finset.mem_filter.mp r.2).2
        omega }
  let e_split : (Fin n → Fin P) ≃ (Fin (j - i) → Fin P) × ({r : Fin n // r ∉ S} → Fin P) :=
    { toFun := fun t => (fun k => t (e_in k).1, fun r => t r.1)
      invFun := fun p r =>
        if hr : r ∈ S then p.1 (e_in.symm ⟨r, hr⟩) else p.2 ⟨r, hr⟩
      left_inv := fun t => by
        funext r
        by_cases hr : r ∈ S
        · simp only [hr, ↓reduceDIte]
          have h1 : (e_in (e_in.symm ⟨r, hr⟩)).1 = r := congrArg Subtype.val (e_in.apply_symm_apply ⟨r, hr⟩)
          rw [h1]
        · simp only [hr, ↓reduceDIte]
      right_inv := fun p => by
        apply Prod.ext
        · funext k
          have hk : (e_in k).1 ∈ S := (e_in k).2
          simp only [hk, ↓reduceDIte]
          have h1 : e_in.symm ⟨(e_in k).1, hk⟩ = k := e_in.symm_apply_apply k
          rw [h1]
        · funext r
          simp only [r.2, ↓reduceDIte] }
  have hslice_eq : ∀ t : Fin n → Fin P,
      tupleSliceSum t i j = ∑ k : Fin (j - i), (((e_split t).1 k).val + 1) := by
    intro t
    unfold tupleSliceSum
    change ∑ r ∈ S, ((t r).val + 1) = ∑ k : Fin (j - i), ((t (e_in k).1).val + 1)
    rw [← Finset.sum_attach S]
    exact (Fintype.sum_equiv e_in (fun k => ((t (e_in k).1).val + 1))
      (fun r => ((t r.1).val + 1)) (fun _ => rfl)).symm
  have hwt_split : ∀ t : Fin n → Fin P,
      geomTupleWeight t =
        geomTupleWeight (e_split t).1 *
          ∏ r : {r : Fin n // r ∉ S}, (1 / 2 : ℝ) ^ (((e_split t).2 r).val + 1) := by
    intro t
    unfold geomTupleWeight
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
    congr 1
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun r => r ∈ S) (fun r => ((t r).val + 1))).symm
    rw [hpart]
    congr 1
    · have h1 : (Finset.univ.filter (fun r : Fin n => r ∈ S)) = S := by ext r; simp
      rw [h1, ← Finset.sum_attach S]
      exact (Fintype.sum_equiv e_in (fun k => ((t (e_in k).1).val + 1))
        (fun r => ((t r.1).val + 1)) (fun _ => rfl)).symm
    · have h1 : (Finset.univ.filter (fun r : Fin n => r ∉ S)) = Sᶜ := by ext r; simp
      rw [h1, ← Finset.sum_attach Sᶜ]
      refine Fintype.sum_equiv
        { toFun := fun r => ⟨r.1, Finset.mem_compl.mp r.2⟩
          invFun := fun r => ⟨r.1, Finset.mem_compl.mpr r.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } _ _ (fun _ => rfl)
  rw [Finset.sum_filter]
  have hreidx :=
    Fintype.sum_equiv e_split
      (fun t => if lam ≤ |((tupleSliceSum t i j : ℕ) : ℝ) - 2 * ((j - i : ℕ) : ℝ)| then geomTupleWeight t else 0)
      (fun p =>
        (if lam ≤ |((∑ k : Fin (j - i), ((p.1 k).val + 1) : ℕ) : ℝ) - 2 * ((j - i : ℕ) : ℝ)| then
          geomTupleWeight p.1
        else 0) * ∏ r : {r : Fin n // r ∉ S}, (1 / 2 : ℝ) ^ ((p.2 r).val + 1))
      (fun t => by
        rw [hslice_eq t, hwt_split t]
        split_ifs <;> ring)
  rw [hreidx, Fintype.sum_prod_type]
  have hfactor :
      ∑ x : Fin (j - i) → Fin P,
        ∑ y : {r : Fin n // r ∉ S} → Fin P,
          (if lam ≤ |((∑ k : Fin (j - i), ((x k).val + 1) : ℕ) : ℝ) - 2 * ((j - i : ℕ) : ℝ)| then
            geomTupleWeight x
          else 0) * ∏ r : {r : Fin n // r ∉ S}, (1 / 2 : ℝ) ^ ((y r).val + 1) =
      (∑ x ∈ Finset.univ.filter
          (fun x : Fin (j - i) → Fin P =>
            lam ≤ |((∑ k : Fin (j - i), ((x k).val + 1) : ℕ) : ℝ) - 2 * ((j - i : ℕ) : ℝ)|),
        geomTupleWeight x) *
      (∑ y : {r : Fin n // r ∉ S} → Fin P,
        ∏ r : {r : Fin n // r ∉ S}, (1 / 2 : ℝ) ^ ((y r).val + 1)) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_filter]
  rw [hfactor]
  have hout_le1 :
      ∑ y : {r : Fin n // r ∉ S} → Fin P,
        ∏ r : {r : Fin n // r ∉ S}, (1 / 2 : ℝ) ^ ((y r).val + 1) ≤ 1 := by
    rw [← Fintype.prod_sum (fun (_ : {r : Fin n // r ∉ S}) (a : Fin P) => (1 / 2 : ℝ) ^ (a.val + 1))]
    rw [Finset.prod_const, Finset.card_univ]
    have hbase : ∑ a : Fin P, (1 / 2 : ℝ) ^ (a.val + 1) ≤ 1 := by
      have h := sum_geom_fin_le P (q := 1 / 2) (by norm_num) (by norm_num)
      linarith
    exact pow_le_one₀ (Finset.sum_nonneg (fun _ _ => by positivity)) hbase
  have hin_nn :
      0 ≤ ∑ x ∈ Finset.univ.filter
          (fun x : Fin (j - i) → Fin P =>
            lam ≤ |((∑ k : Fin (j - i), ((x k).val + 1) : ℕ) : ℝ) - 2 * ((j - i : ℕ) : ℝ)|),
        geomTupleWeight x :=
    Finset.sum_nonneg (fun x _ => geomTupleWeight_nonneg x)
  calc
    _ ≤ (∑ x ∈ Finset.univ.filter
            (fun x : Fin (j - i) → Fin P =>
              lam ≤ |((∑ k : Fin (j - i), ((x k).val + 1) : ℕ) : ℝ) - 2 * ((j - i : ℕ) : ℝ)|),
          geomTupleWeight x) * 1 :=
        mul_le_mul_of_nonneg_left hout_le1 hin_nn
    _ = _ := mul_one _
    _ ≤ 2 * (Real.exp (-(lam ^ 2 / (12 * ((j - i : ℕ) : ℝ)))) + Real.exp (-(lam / 6))) :=
        geomTrunc_two_sided_chernoff (by omega : 1 ≤ j - i) P hlam

end FiniteChernoff

/-!
## 3. Exact Finite-Truncation Bridge to `syrMeasure` and `syrCharFun`
-/

/-- Reversed Syracuse offset in `ZMod (3^n)`:
`∑_{r < d} 3^r * inv2^(sliceSum t 0 (r + 1))`. -/
def syrPrefixMod (n : ℕ) {d P : ℕ} (t : Fin d → Fin P) : ZMod (3 ^ n) :=
  ∑ r : Fin d, (3 : ZMod (3 ^ n)) ^ r.val * inv2ModThreePow n ^ tupleSliceSum t 0 (r.val + 1)

section TruncBridge

open scoped Classical

theorem tupleSliceSum_zero_self {d P : ℕ} (t : Fin d → Fin P) :
    tupleSliceSum t 0 d = ∑ i : Fin d, ((t i).val + 1) := by
  unfold tupleSliceSum
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext r
  simp

theorem tupleSliceSum_zero_zero {d P : ℕ} (t : Fin d → Fin P) :
    tupleSliceSum t 0 0 = 0 := by
  unfold tupleSliceSum
  have h : Finset.univ.filter (fun r : Fin d => 0 ≤ r.val ∧ r.val < 0) = ∅ := by
    ext r; simp
  rw [h, Finset.sum_empty]

theorem tupleSliceSum_succ_right {d P : ℕ} (t : Fin d → Fin P) {k : ℕ} (hk : k < d) :
    tupleSliceSum t 0 (k + 1) = tupleSliceSum t 0 k + ((t ⟨k, hk⟩).val + 1) := by
  unfold tupleSliceSum
  have hdisj : Finset.univ.filter (fun r : Fin d => 0 ≤ r.val ∧ r.val < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun r : Fin d => 0 ≤ r.val ∧ r.val < k)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hdisj, Finset.sum_insert]
  · ring
  · simp

theorem tupleSliceSum_add {d P : ℕ} (t : Fin d → Fin P) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    tupleSliceSum t i j + tupleSliceSum t j k = tupleSliceSum t i k := by
  unfold tupleSliceSum
  rw [← Finset.sum_union]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext r
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Finset.mem_filter] at hr1 hr2
    omega

theorem tupleSliceSum_castSucc {d P : ℕ} (t : Fin (d + 1) → Fin P) {k : ℕ} (hk : k ≤ d) :
    tupleSliceSum (fun j : Fin d => t j.castSucc) 0 k = tupleSliceSum t 0 k := by
  unfold tupleSliceSum
  refine Finset.sum_bij (fun (r : Fin d) _ => r.castSucc) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hr ⊢
    exact hr
  · intro a _ b _ hab
    exact Fin.castSucc_injective d hab
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    refine ⟨⟨r.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
    apply Fin.ext; rfl

theorem syrPrefixMod_eq_syrWalkMod_rev (n : ℕ) :
    ∀ {d P : ℕ} (t : Fin d → Fin P),
      syrPrefixMod n t = syrWalkMod n (List.ofFn (fun i : Fin d => (t i.rev).val + 1)) 0 := by
  intro d
  induction d with
  | zero =>
    intro P t
    simp [syrPrefixMod, syrWalkMod]
  | succ d ih =>
    intro P t
    have hlist :
        List.ofFn (fun i : Fin (d + 1) => (t i.rev).val + 1) =
          ((t (Fin.last d)).val + 1) ::
            List.ofFn (fun j : Fin d => (t j.rev.castSucc).val + 1) := by
      rw [List.ofFn_succ]
      refine congrArg₂ List.cons (by simp) (congrArg List.ofFn ?_)
      funext j
      simp only [Fin.rev_succ]
    rw [hlist, syrWalkMod]
    let rest := List.ofFn (fun j : Fin d => (t j.rev.castSucc).val + 1)
    have hsub := syrWalkMod_sub n rest (syrMod n ((t (Fin.last d)).val + 1) 0) 0
    have hstep : syrWalkMod n rest (syrMod n ((t (Fin.last d)).val + 1) 0) =
        syrWalkMod n rest 0 +
          inv2ModThreePow n ^ rest.sum * (3 : ZMod (3 ^ n)) ^ rest.length *
            syrMod n ((t (Fin.last d)).val + 1) 0 := by
      linear_combination hsub
    rw [hstep]
    have hlen : rest.length = d := List.length_ofFn
    have hsum : rest.sum = tupleSliceSum (fun j : Fin d => t j.castSucc) 0 d := by
      dsimp only [rest]
      rw [List.sum_ofFn, tupleSliceSum_zero_self]
      exact Fintype.sum_equiv (Fin.revPerm (n := d)) _ _ (fun _ => rfl)
    have hsum_all :
        tupleSliceSum (fun j : Fin d => t j.castSucc) 0 d + ((t (Fin.last d)).val + 1) =
          tupleSliceSum t 0 (d + 1) := by
      rw [tupleSliceSum_succ_right t (Nat.lt_succ_self d), tupleSliceSum_castSucc t le_rfl]
      rfl
    have hih := ih (fun j : Fin d => t j.castSucc)
    rw [← hih, hlen, hsum]
    unfold syrPrefixMod
    rw [Fin.sum_univ_castSucc]
    congr 1
    · apply Finset.sum_congr rfl; intro j _
      rw [Fin.val_castSucc, tupleSliceSum_castSucc t (Nat.succ_le_of_lt j.isLt)]
    · simp only [Fin.val_last, syrMod, mul_zero, zero_add, mul_one]
      rw [← hsum_all, pow_add]
      ring

theorem projThreePow_syrPrefixMod {m n d P : ℕ} (h : m ≤ n) (t : Fin d → Fin P) :
    projThreePow m n h (syrPrefixMod n t) = syrPrefixMod m t := by
  unfold syrPrefixMod
  simp [map_sum, map_mul, map_pow, map_ofNat, projThreePow_inv2 h]

/-- **Exact Finite-Truncation Representation of `syrMeasure`**:
for `1 ≤ d ≤ n` and `P = syrPeriod n`, the truncated `Geom(2)^d` weight of
`{t : Fin d → Fin P | syrPrefixMod d t = Y}` equals `(1 - 2^(-P))^d * syrMeasure d Y`. -/
theorem sum_geomTupleWeight_eq_syrMeasure {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) (Y : ZMod (3 ^ d)) :
    ∑ t ∈ Finset.univ.filter (fun t : Fin d → Fin (syrPeriod n) => syrPrefixMod d t = Y),
      geomTupleWeight t =
    (1 - (1 : ℝ) / ((2 : ℝ) ^ syrPeriod n)) ^ d * syrMeasure d Y := by
  have hP_eq : syrPeriod n = 3 ^ (n - d) * syrPeriod d := by
    unfold syrPeriod
    have hsub : n - 1 = (n - d) + (d - 1) := by omega
    rw [hsub, pow_add]; ring
  let Q := 3 ^ (n - d)
  let eP : Fin (syrPeriod n) ≃ Fin (Q * syrPeriod d) := finCongr hP_eq
  let eT : (Fin d → Fin (syrPeriod n)) ≃ (Fin d → Fin (Q * syrPeriod d)) :=
    { toFun := fun t i => eP (t i.rev)
      invFun := fun s i => eP.symm (s i.rev)
      left_inv := fun t => by funext i; simp
      right_inv := fun s => by funext i; simp }
  rw [Finset.sum_filter]
  have hreidx :=
    Fintype.sum_equiv eT
      (fun t => if syrPrefixMod d t = Y then geomTupleWeight t else 0)
      (fun s =>
        if syrWalkMod d (List.ofFn (fun i : Fin d => (s i).val + 1)) 0 = Y then
          (1 : ℝ) / ((2 : ℝ) ^ (List.ofFn (fun i : Fin d => (s i).val + 1)).sum)
        else 0)
      (fun t => by
        have hlist : List.ofFn (fun i : Fin d => (eT t i).val + 1) =
            List.ofFn (fun i : Fin d => (t i.rev).val + 1) := rfl
        rw [hlist, ← syrPrefixMod_eq_syrWalkMod_rev d t]
        have hsum : (List.ofFn (fun i : Fin d => (t i.rev).val + 1)).sum =
            ∑ i : Fin d, ((t i).val + 1) := by
          rw [List.sum_ofFn]
          exact Fintype.sum_equiv (Fin.revPerm (n := d)) _ _ (fun _ => rfl)
        rw [hsum]
        unfold geomTupleWeight
        rw [one_div_pow])
  rw [hreidx, sum_bounded_tuples_eq_syrKernel hd Q d 0 Y, ← hP_eq]
  rfl

/-- **Exact Finite-Truncation Representation of `syrCharFun`**:
for `1 ≤ d ≤ n`, `P = syrPeriod n`, and `ξ : ZMod (3^d)`,
`∑ t : Fin d → Fin P, geomTupleWeight t * e3 d (ξ * syrPrefixMod d t) = (1 - 2^(-P))^d * syrCharFun d ξ`. -/
theorem sum_geomTupleWeight_e3_eq_syrCharFun {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    (ξ : ZMod (3 ^ d)) :
    ∑ t : Fin d → Fin (syrPeriod n),
      (geomTupleWeight t : ℂ) * e3 d (ξ * syrPrefixMod d t) =
    (((1 - (1 : ℝ) / ((2 : ℝ) ^ syrPeriod n)) ^ d : ℝ) : ℂ) * syrCharFun d ξ := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod (3 ^ d))))
    (g := syrPrefixMod d) (fun _ _ => Finset.mem_univ _)]
  unfold syrCharFun
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro Y _
  have hterm :
      ∀ t ∈ Finset.univ.filter (fun t : Fin d → Fin (syrPeriod n) => syrPrefixMod d t = Y),
        (geomTupleWeight t : ℂ) * e3 d (ξ * syrPrefixMod d t) =
          (geomTupleWeight t : ℂ) * e3 d (ξ * Y) := by
    intro t ht
    rw [(Finset.mem_filter.mp ht).2]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have hwt := sum_geomTupleWeight_eq_syrMeasure hd hdn Y
  have hwtC :
      ∑ t ∈ Finset.univ.filter (fun t : Fin d → Fin (syrPeriod n) => syrPrefixMod d t = Y),
        (geomTupleWeight t : ℂ) =
      (((1 - (1 : ℝ) / ((2 : ℝ) ^ syrPeriod n)) ^ d : ℝ) : ℂ) * (syrMeasure d Y : ℂ) := by
    exact_mod_cast hwt
  rw [hwtC]
  ring

end TruncBridge

/-!
## 4. `3`-Adic Separation of Syracuse Offsets (Tao Lemma 5.2 & Corollary 5.3)
-/

/-- Exact integer numerator `2^l * F_d(rev a) = ∑_{r < d} 3^r * 2^(l - ∑_{i ≤ r} a i)` in `ℕ`. -/
def syrIntOffset {d : ℕ} (a : Fin d → ℕ) : ℕ :=
  let l := ∑ i : Fin d, a i
  ∑ r : Fin d, 3 ^ r.val * 2 ^ (l - ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val ≤ r.val), a i)

section ThreeAdicSeparation

open scoped Classical

private theorem sum_filter_le_succ {d : ℕ} (a : Fin (d + 1) → ℕ) (j : Fin d) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) => i.val ≤ j.castSucc.val), a i =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val ≤ j.val), a i.castSucc := by
  symm
  refine Finset.sum_bij (fun (i : Fin d) _ => i.castSucc) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hi ⊢
    exact hi
  · intro x _ y _ hxy
    exact Fin.castSucc_injective d hxy
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hi
    refine ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
    apply Fin.ext; rfl

theorem syrIntOffset_succ {d : ℕ} (a : Fin (d + 1) → ℕ) :
    syrIntOffset a =
      3 ^ d + 2 ^ (a (Fin.last d)) * syrIntOffset (fun i : Fin d => a i.castSucc) := by
  unfold syrIntOffset
  rw [Fin.sum_univ_castSucc, Finset.mul_sum]
  have hlast :
      ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) => i.val ≤ (Fin.last d).val), a i =
        ∑ i : Fin (d + 1), a i := by
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext i
    simp [Fin.val_last, Nat.le_of_lt_succ i.isLt]
  rw [hlast, Nat.sub_self, pow_zero, mul_one, Fin.val_last, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [sum_filter_le_succ a j, Fin.val_castSucc]
  have hle :
      ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val ≤ j.val), a i.castSucc ≤
        ∑ i : Fin d, a i.castSucc :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hsum_eq : ∑ i : Fin (d + 1), a i = (∑ i : Fin d, a i.castSucc) + a (Fin.last d) :=
    Fin.sum_univ_castSucc a
  have hsub :
      (∑ i : Fin (d + 1), a i) -
          ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val ≤ j.val), a i.castSucc =
        ((∑ i : Fin d, a i.castSucc) -
          ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val ≤ j.val), a i.castSucc) +
        a (Fin.last d) := by
    omega
  rw [hsub, pow_add]
  ring

private theorem three_pow_mod_two (d : ℕ) : 3 ^ d % 2 = 1 := by
  induction d with
  | zero => rfl
  | succ d ih => rw [pow_succ, Nat.mul_mod, ih]

theorem syrIntOffset_odd {d : ℕ} (hd : 1 ≤ d) (a : Fin d → ℕ) (hpos : ∀ i, 1 ≤ a i) :
    syrIntOffset a % 2 = 1 := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  rw [syrIntOffset_succ]
  have h2dvd : 2 ∣ 2 ^ a (Fin.last d') := dvd_pow_self 2 (by have := hpos (Fin.last d'); omega)
  rcases h2dvd with ⟨q, hq⟩
  have h3 := three_pow_mod_two d'
  rw [hq, mul_assoc, Nat.add_mul_mod_self_left, h3]

private theorem pow_two_mul_odd_inj {u v x y : ℕ}
    (heq : 2 ^ u * x = 2 ^ v * y) (hx : x % 2 = 1) (hy : y % 2 = 1) :
    u = v ∧ x = y := by
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · exfalso
    have hsplit : 2 ^ v = 2 ^ u * 2 ^ (v - u) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
    rw [hsplit, mul_assoc] at heq
    have hcancel : x = 2 ^ (v - u) * y := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos u) heq
    have h2 : 2 ∣ 2 ^ (v - u) := dvd_pow_self 2 (by omega)
    rcases h2 with ⟨q, hq⟩
    have hx0 : x % 2 = 0 := by rw [hcancel, hq, mul_assoc]; exact Nat.mul_mod_right 2 _
    omega
  · exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos u) heq⟩
  · exfalso
    have hsplit : 2 ^ u = 2 ^ v * 2 ^ (u - v) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
    rw [hsplit, mul_assoc] at heq
    have hcancel : 2 ^ (u - v) * x = y := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos v) heq
    have h2 : 2 ∣ 2 ^ (u - v) := dvd_pow_self 2 (by omega)
    rcases h2 with ⟨q, hq⟩
    have hy0 : y % 2 = 0 := by rw [← hcancel, hq, mul_assoc]; exact Nat.mul_mod_right 2 _
    omega

/-- **Tao (2019), Lemma 5.2 (Pure-`ℕ` Injectivity of Syracuse Offsets)**:
positive valuation tuples with equal total sum and equal integer offset `syrIntOffset`
are identical. -/
theorem syrIntOffset_injective :
    ∀ {d : ℕ} {a b : Fin d → ℕ},
      (∀ i, 1 ≤ a i) → (∀ i, 1 ≤ b i) →
      (∑ i : Fin d, a i = ∑ i : Fin d, b i) →
      syrIntOffset a = syrIntOffset b →
      a = b := by
  intro d
  induction d with
  | zero =>
    intro a b _ _ _ _
    funext i; exact Fin.elim0 i
  | succ d ih =>
    intro a b ha hb hsum heq
    cases d with
    | zero =>
      funext i
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      simpa using hsum
    | succ d' =>
      conv_lhs at heq => rw [syrIntOffset_succ]
      conv_rhs at heq => rw [syrIntOffset_succ]
      have hmul :
          2 ^ a (Fin.last (d' + 1)) * syrIntOffset (fun i : Fin (d' + 1) => a i.castSucc) =
            2 ^ b (Fin.last (d' + 1)) * syrIntOffset (fun i : Fin (d' + 1) => b i.castSucc) :=
        Nat.add_left_cancel heq
      have ha_odd : syrIntOffset (fun i : Fin (d' + 1) => a i.castSucc) % 2 = 1 :=
        syrIntOffset_odd (by omega) _ (fun i => ha i.castSucc)
      have hb_odd : syrIntOffset (fun i : Fin (d' + 1) => b i.castSucc) % 2 = 1 :=
        syrIntOffset_odd (by omega) _ (fun i => hb i.castSucc)
      obtain ⟨hlast, hinit_off⟩ := pow_two_mul_odd_inj hmul ha_odd hb_odd
      conv_lhs at hsum => rw [Fin.sum_univ_castSucc]
      conv_rhs at hsum => rw [Fin.sum_univ_castSucc]
      rw [hlast] at hsum
      have hinit_sum : ∑ i : Fin (d' + 1), a i.castSucc = ∑ i : Fin (d' + 1), b i.castSucc :=
        Nat.add_right_cancel hsum
      have hinit : (fun i : Fin (d' + 1) => a i.castSucc) = (fun i : Fin (d' + 1) => b i.castSucc) :=
        ih (fun i => ha i.castSucc) (fun i => hb i.castSucc) hinit_sum hinit_off
      funext i
      refine Fin.lastCases ?_ (fun j => congrFun hinit j) i
      exact hlast

/-- Exact congruence in `ZMod (3^n)` linking `syrIntOffset` and `syrPrefixMod`:
`(syrIntOffset (t + 1) : ZMod (3^n)) = 2^(tupleSliceSum t 0 d) * syrPrefixMod n t`. -/
theorem syrIntOffset_cast_eq (n : ℕ) {d P : ℕ} (t : Fin d → Fin P) :
    ((syrIntOffset (fun i => (t i).val + 1) : ℕ) : ZMod (3 ^ n)) =
      (2 : ZMod (3 ^ n)) ^ (tupleSliceSum t 0 d) * syrPrefixMod n t := by
  unfold syrIntOffset syrPrefixMod
  rw [Finset.mul_sum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro r _
  have hs_eq :
      ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val ≤ r.val), ((t i).val + 1) =
        tupleSliceSum t 0 (r.val + 1) := by
    unfold tupleSliceSum
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [hs_eq, ← tupleSliceSum_zero_self t]
  have hle : tupleSliceSum t 0 (r.val + 1) ≤ tupleSliceSum t 0 d := by
    unfold tupleSliceSum
    apply Finset.sum_le_sum_of_subset
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨hi.1, lt_of_lt_of_le hi.2 (Nat.succ_le_of_lt r.isLt)⟩
  push_cast
  have hpow :
      (2 : ZMod (3 ^ n)) ^ (tupleSliceSum t 0 d - tupleSliceSum t 0 (r.val + 1)) =
        (2 : ZMod (3 ^ n)) ^ (tupleSliceSum t 0 d) *
          inv2ModThreePow n ^ (tupleSliceSum t 0 (r.val + 1)) := by
    calc
      (2 : ZMod (3 ^ n)) ^ (tupleSliceSum t 0 d - tupleSliceSum t 0 (r.val + 1))
          = (2 : ZMod (3 ^ n)) ^ (tupleSliceSum t 0 d - tupleSliceSum t 0 (r.val + 1)) *
              ((2 : ZMod (3 ^ n)) * inv2ModThreePow n) ^ (tupleSliceSum t 0 (r.val + 1)) := by
            rw [two_mul_inv2ModThreePow, one_pow, mul_one]
      _ = ((2 : ZMod (3 ^ n)) ^ (tupleSliceSum t 0 d - tupleSliceSum t 0 (r.val + 1)) *
              (2 : ZMod (3 ^ n)) ^ (tupleSliceSum t 0 (r.val + 1))) *
            inv2ModThreePow n ^ (tupleSliceSum t 0 (r.val + 1)) := by
            rw [mul_pow]; ring
      _ = (2 : ZMod (3 ^ n)) ^ (tupleSliceSum t 0 d) *
            inv2ModThreePow n ^ (tupleSliceSum t 0 (r.val + 1)) := by
            rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hpow]
  ring

/-! ### Coarse Elementary Logarithm Constants -/

theorem log_two_gt_069 : (69 / 100 : ℝ) < Real.log 2 := by
  have := Real.log_two_gt_d9
  linarith

theorem log_two_lt_070 : Real.log 2 < (7 / 10 : ℝ) := by
  have := Real.log_two_lt_d9
  linarith

theorem log_three_div_log_two_lt : Real.log 3 / Real.log 2 < (8 / 5 : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ hlog2]
  have h1 : Real.log ((3 : ℝ) ^ (5 : ℕ)) < Real.log ((2 : ℝ) ^ (8 : ℕ)) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h1
  push_cast at h1
  linarith

theorem log_three_div_log_two_gt : (3 / 2 : ℝ) < Real.log 3 / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [lt_div_iff₀ hlog2]
  have h1 : Real.log ((2 : ℝ) ^ (3 : ℕ)) < Real.log ((3 : ℝ) ^ (2 : ℕ)) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h1
  push_cast at h1
  linarith

theorem log_four_thirds_gt_quarter : (1 / 4 : ℝ) < Real.log (4 / 3) := by
  have he : Real.exp 1 < (4 / 3 : ℝ) ^ (4 : ℕ) := by
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  have hlog : Real.log (Real.exp 1) < Real.log ((4 / 3 : ℝ) ^ (4 : ℕ)) :=
    Real.log_lt_log (Real.exp_pos 1) he
  rw [Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  linarith

theorem log_nat_ge_four {n : ℕ} (hn : 100 ≤ n) : (4 : ℝ) ≤ Real.log (n : ℝ) := by
  have he1 : Real.exp 1 < (272 / 100 : ℝ) := by
    have := Real.exp_one_lt_d9; linarith
  have he4 : Real.exp 4 < (100 : ℝ) := by
    have h4 : Real.exp 4 = (Real.exp 1) ^ (4 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h4]
    calc
      (Real.exp 1) ^ (4 : ℕ) < (272 / 100 : ℝ) ^ (4 : ℕ) :=
        pow_lt_pow_left₀ he1 (le_of_lt (Real.exp_pos 1)) (by decide)
      _ < 100 := by norm_num
  have hle : Real.exp 4 ≤ (n : ℝ) := by
    have hnR : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlog := Real.log_le_log (Real.exp_pos 4) hle
  rwa [Real.log_exp] at hlog

/-- **Tao (2019), Corollary 5.3 (Quantitative `3`-Adic Separation Bound)**:
for `C_A ≥ 4`, `n ≥ 100`, `d ≤ n`, and any good prefix tuple `t : Fin d → Fin P` with
total sum `l ≤ n * (log 3 / log 2) - 2.9 * C_A^2 * log n`, the exact integer numerator
satisfies `syrIntOffset (t + 1) < 3 ^ n`. -/
theorem syrIntOffset_lt_three_pow {C_A n d P l : ℕ} (hCA : 4 ≤ C_A) (hn : 100 ≤ n)
    (t : Fin d → Fin P)
    (hsum : tupleSliceSum t 0 d = l)
    (hl : (l : ℝ) ≤ (n : ℝ) * (Real.log 3 / Real.log 2) -
        (29 / 10 : ℝ) * ((C_A : ℝ) ^ 2) * Real.log (n : ℝ))
    (hgood : ∀ r : Fin d,
        2 * ((r.val + 1 : ℕ) : ℝ) -
          (C_A : ℝ) * (Real.sqrt (((r.val + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) + Real.log (n : ℝ)) ≤
        ((tupleSliceSum t 0 (r.val + 1) : ℕ) : ℝ)) :
    syrIntOffset (fun i => (t i).val + 1) < 3 ^ n := by
  have hlogn_ge4 : (4 : ℝ) ≤ Real.log (n : ℝ) := log_nat_ge_four hn
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lo : (69 / 100 : ℝ) < Real.log 2 := log_two_gt_069
  have hlog2_hi : Real.log 2 < (7 / 10 : ℝ) := log_two_lt_070
  have hlog43 : (1 / 4 : ℝ) < Real.log (4 / 3) := log_four_thirds_gt_quarter
  have hlog43_eq : Real.log (4 / 3) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    push_cast
    ring
  have hCA_R : (4 : ℝ) ≤ (C_A : ℝ) := by exact_mod_cast hCA
  have hterm_le : ∀ r : Fin d,
      ((3 ^ r.val * 2 ^ (l - tupleSliceSum t 0 (r.val + 1)) : ℕ) : ℝ) ≤
        (1 / 3 : ℝ) * ((3 : ℝ) ^ n) * Real.exp (-48) * (8 / 9 : ℝ) ^ (r.val + 1) := by
    intro r
    set j : ℕ := r.val + 1
    set s : ℕ := tupleSliceSum t 0 j
    have hs_le_l : s ≤ l := by
      rw [← hsum]
      unfold s tupleSliceSum
      apply Finset.sum_le_sum_of_subset
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨hi.1, lt_of_lt_of_le hi.2 (Nat.succ_le_of_lt r.isLt)⟩
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by positivity)
    have hlhs_exp :
        ((3 ^ r.val * 2 ^ (l - s) : ℕ) : ℝ) =
          (1 / 3 : ℝ) * Real.exp ((j : ℝ) * Real.log 3 + ((l : ℝ) - (s : ℝ)) * Real.log 2) := by
      have hcast_sub : ((l - s : ℕ) : ℝ) = (l : ℝ) - (s : ℝ) := Nat.cast_sub hs_le_l
      have h3r : (3 : ℝ) ^ r.val = (1 / 3 : ℝ) * (3 : ℝ) ^ j := by
        dsimp only [j]; rw [pow_succ]; ring
      have h3j : (3 : ℝ) ^ j = Real.exp ((j : ℝ) * Real.log 3) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      have h2ls : (2 : ℝ) ^ (l - s) = Real.exp (((l : ℝ) - (s : ℝ)) * Real.log 2) := by
        rw [← hcast_sub, Real.exp_nat_mul, Real.exp_log (by norm_num)]
      push_cast
      rw [h3r, h3j, h2ls, Real.exp_add]
      ring
    rw [hlhs_exp]
    -- Exponent upper bound via Young's inequality
    have hl_mul :
        (l : ℝ) * Real.log 2 ≤
          (n : ℝ) * Real.log 3 - (29 / 10 : ℝ) * ((C_A : ℝ) ^ 2) * Real.log (n : ℝ) * Real.log 2 := by
      have h1 := mul_le_mul_of_nonneg_right hl (le_of_lt hlog2_pos)
      have hdiv : (n : ℝ) * (Real.log 3 / Real.log 2) * Real.log 2 = (n : ℝ) * Real.log 3 := by
        field_simp [ne_of_gt hlog2_pos]
      linarith
    have hs_good := hgood r
    have hs_mul :
        -((s : ℝ) * Real.log 2) ≤
          -2 * (j : ℝ) * Real.log 2 +
            (C_A : ℝ) * Real.log 2 * Real.sqrt ((j : ℝ) * Real.log (n : ℝ)) +
            (C_A : ℝ) * Real.log 2 * Real.log (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hs_good (le_of_lt hlog2_pos)
      linarith
    have hyoung :
        (C_A : ℝ) * Real.log 2 * Real.sqrt ((j : ℝ) * Real.log (n : ℝ)) ≤
          (1 / 8 : ℝ) * (j : ℝ) + 2 * (Real.log 2) ^ 2 * ((C_A : ℝ) ^ 2) * Real.log (n : ℝ) := by
      rw [Real.sqrt_mul (le_of_lt hj_pos)]
      have hsq : 0 ≤ (Real.sqrt (j : ℝ) - 4 * (C_A : ℝ) * Real.log 2 * Real.sqrt (Real.log (n : ℝ))) ^ 2 :=
        sq_nonneg _
      have hexp_sq :
          0 ≤ (Real.sqrt (j : ℝ)) ^ 2 -
            8 * ((C_A : ℝ) * Real.log 2 * (Real.sqrt (j : ℝ) * Real.sqrt (Real.log (n : ℝ)))) +
            16 * (Real.log 2) ^ 2 * ((C_A : ℝ) ^ 2) * (Real.sqrt (Real.log (n : ℝ))) ^ 2 := by
        linear_combination hsq
      rw [Real.sq_sqrt (le_of_lt hj_pos), Real.sq_sqrt (le_of_lt hlogn_pos)] at hexp_sq
      linarith
    have hcoeff_CA :
        -(29 / 10 : ℝ) * Real.log 2 * ((C_A : ℝ) ^ 2) +
          2 * (Real.log 2) ^ 2 * ((C_A : ℝ) ^ 2) +
          Real.log 2 * (C_A : ℝ) ≤ -(3 / 4 : ℝ) * ((C_A : ℝ) ^ 2) := by
      have hlog2_sq : 2 * (Real.log 2) ^ 2 < 1 := by nlinarith
      have hCA_sq : (C_A : ℝ) ≤ (1 / 4 : ℝ) * ((C_A : ℝ) ^ 2) := by nlinarith
      nlinarith
    have h48 :
        -(3 / 4 : ℝ) * ((C_A : ℝ) ^ 2) * Real.log (n : ℝ) ≤ -48 := by
      have hCA2 : (16 : ℝ) ≤ (C_A : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hexp_bound :
        (j : ℝ) * Real.log 3 + ((l : ℝ) - (s : ℝ)) * Real.log 2 ≤
          (n : ℝ) * Real.log 3 - 48 - (1 / 8 : ℝ) * (j : ℝ) := by
      have h43_j : (j : ℝ) * Real.log 3 - 2 * (j : ℝ) * Real.log 2 ≤ -(1 / 4 : ℝ) * (j : ℝ) := by
        nlinarith
      have hCA_logn :
          (-(29 / 10 : ℝ) * Real.log 2 * ((C_A : ℝ) ^ 2) +
            2 * (Real.log 2) ^ 2 * ((C_A : ℝ) ^ 2) +
            Real.log 2 * (C_A : ℝ)) * Real.log (n : ℝ) ≤ -48 :=
        le_trans (mul_le_mul_of_nonneg_right hcoeff_CA (le_of_lt hlogn_pos)) h48
      linarith
    have hexp_18 : Real.exp (-(1 / 8 : ℝ) * (j : ℝ)) ≤ (8 / 9 : ℝ) ^ j := by
      have hbase : Real.exp (-(1 / 8 : ℝ)) ≤ 8 / 9 := by
        rw [Real.exp_neg]
        have hpos : 0 < Real.exp (1 / 8 : ℝ) := Real.exp_pos _
        have hge : (9 / 8 : ℝ) ≤ Real.exp (1 / 8 : ℝ) := by
          have := Real.add_one_le_exp (1 / 8 : ℝ); linarith
        rw [inv_le_comm₀ hpos (by norm_num)]
        linarith
      have hrew : Real.exp (-(1 / 8 : ℝ) * (j : ℝ)) = (Real.exp (-(1 / 8 : ℝ))) ^ j := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hrew]
      exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hbase j
    have h3n : Real.exp ((n : ℝ) * Real.log 3) = (3 : ℝ) ^ n := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    calc
      (1 / 3 : ℝ) * Real.exp ((j : ℝ) * Real.log 3 + ((l : ℝ) - (s : ℝ)) * Real.log 2)
          ≤ (1 / 3 : ℝ) * Real.exp ((n : ℝ) * Real.log 3 - 48 - (1 / 8 : ℝ) * (j : ℝ)) := by
            apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_bound) (by norm_num)
      _ = (1 / 3 : ℝ) * ((3 : ℝ) ^ n) * Real.exp (-48) * Real.exp (-(1 / 8 : ℝ) * (j : ℝ)) := by
            have harg : (n : ℝ) * Real.log 3 - 48 - (1 / 8 : ℝ) * (j : ℝ) =
                ((n : ℝ) * Real.log 3 + (-48 : ℝ)) + (-(1 / 8 : ℝ) * (j : ℝ)) := by ring
            rw [harg, Real.exp_add, Real.exp_add, h3n]; ring
      _ ≤ (1 / 3 : ℝ) * ((3 : ℝ) ^ n) * Real.exp (-48) * (8 / 9 : ℝ) ^ j := by
            apply mul_le_mul_of_nonneg_left hexp_18 (by positivity)
  have hsum_R : ((syrIntOffset (fun i => (t i).val + 1) : ℕ) : ℝ) < ((3 ^ n : ℕ) : ℝ) := by
    have hlhs :
        ((syrIntOffset (fun i => (t i).val + 1) : ℕ) : ℝ) =
          ∑ r : Fin d, ((3 ^ r.val * 2 ^ (l - tupleSliceSum t 0 (r.val + 1)) : ℕ) : ℝ) := by
      unfold syrIntOffset
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl; intro r _
      have hs_eq :
          ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val ≤ r.val), ((t i).val + 1) =
            tupleSliceSum t 0 (r.val + 1) := by
        unfold tupleSliceSum
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hs_eq, ← tupleSliceSum_zero_self t, hsum]
    rw [hlhs]
    calc
      ∑ r : Fin d, ((3 ^ r.val * 2 ^ (l - tupleSliceSum t 0 (r.val + 1)) : ℕ) : ℝ)
          ≤ ∑ r : Fin d, (1 / 3 : ℝ) * ((3 : ℝ) ^ n) * Real.exp (-48) * (8 / 9 : ℝ) ^ (r.val + 1) :=
            Finset.sum_le_sum (fun r _ => hterm_le r)
      _ = (1 / 3 : ℝ) * ((3 : ℝ) ^ n) * Real.exp (-48) * ∑ r : Fin d, (8 / 9 : ℝ) ^ (r.val + 1) := by
            rw [← Finset.mul_sum]
      _ ≤ (1 / 3 : ℝ) * ((3 : ℝ) ^ n) * Real.exp (-48) * 8 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hg := sum_geom_fin_le d (q := 8 / 9) (by norm_num) (by norm_num)
            linarith
      _ < ((3 ^ n : ℕ) : ℝ) := by
            have hexp48 : Real.exp (-48 : ℝ) ≤ 1 / 49 := by
              rw [Real.exp_neg]
              have hge : (49 : ℝ) ≤ Real.exp 48 := by
                have := Real.add_one_le_exp (48 : ℝ); linarith
              rw [inv_le_comm₀ (Real.exp_pos 48) (by norm_num)]
              linarith
            have h3pos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
            push_cast
            nlinarith
  exact_mod_cast hsum_R

/-- **Corollary: Injectivity of `syrPrefixMod n` on Good Fixed-Sum Prefix Tuples**:
under the hypotheses of `syrIntOffset_lt_three_pow`, two good prefix tuples with sum `l`
and the same residue mod `3^n` are identical. -/
theorem syrPrefixMod_inj_of_good {C_A n d P l : ℕ} (hCA : 4 ≤ C_A) (hn : 100 ≤ n)
    {t₁ t₂ : Fin d → Fin P}
    (hsum₁ : tupleSliceSum t₁ 0 d = l) (hsum₂ : tupleSliceSum t₂ 0 d = l)
    (hl : (l : ℝ) ≤ (n : ℝ) * (Real.log 3 / Real.log 2) -
        (29 / 10 : ℝ) * ((C_A : ℝ) ^ 2) * Real.log (n : ℝ))
    (hg₁ : ∀ r : Fin d,
        2 * ((r.val + 1 : ℕ) : ℝ) -
          (C_A : ℝ) * (Real.sqrt (((r.val + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) + Real.log (n : ℝ)) ≤
        ((tupleSliceSum t₁ 0 (r.val + 1) : ℕ) : ℝ))
    (hg₂ : ∀ r : Fin d,
        2 * ((r.val + 1 : ℕ) : ℝ) -
          (C_A : ℝ) * (Real.sqrt (((r.val + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) + Real.log (n : ℝ)) ≤
        ((tupleSliceSum t₂ 0 (r.val + 1) : ℕ) : ℝ))
    (hmod : syrPrefixMod n t₁ = syrPrefixMod n t₂) :
    t₁ = t₂ := by
  have hlt₁ := syrIntOffset_lt_three_pow hCA hn t₁ hsum₁ hl hg₁
  have hlt₂ := syrIntOffset_lt_three_pow hCA hn t₂ hsum₂ hl hg₂
  have hcast :
      ((syrIntOffset (fun i => (t₁ i).val + 1) : ℕ) : ZMod (3 ^ n)) =
        ((syrIntOffset (fun i => (t₂ i).val + 1) : ℕ) : ZMod (3 ^ n)) := by
    rw [syrIntOffset_cast_eq, syrIntOffset_cast_eq, hsum₁, hsum₂, hmod]
  have heq_off : syrIntOffset (fun i => (t₁ i).val + 1) = syrIntOffset (fun i => (t₂ i).val + 1) := by
    have hmod_nat := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    rwa [Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hmod_nat
  have hsum_eq : ∑ i : Fin d, ((t₁ i).val + 1) = ∑ i : Fin d, ((t₂ i).val + 1) := by
    rw [← tupleSliceSum_zero_self t₁, ← tupleSliceSum_zero_self t₂, hsum₁, hsum₂]
  have hfun := syrIntOffset_injective (fun _ => by omega) (fun _ => by omega) hsum_eq heq_off
  funext i
  have hi := congrFun hfun i
  exact Fin.ext (by omega)

end ThreeAdicSeparation

/-!
## 5. Proof of Tao (2019), Proposition 1.14 from Proposition 1.17
-/

section Prop114Proof

open scoped Classical

/-- Exact prefix–suffix factorization of the DFT of a conditioned `Geom(2)^n` distribution
when the prefix predicate fixes `tupleSliceSum t_pre 0 (k + 1) = l`. -/
private theorem prefix_suffix_dft3_factor {n k l : ℕ} (hk : k + 1 < n)
    (P_pre : (Fin (k + 1) → Fin (syrPeriod n)) → Prop)
    (hl_fix : ∀ t_pre, P_pre t_pre → tupleSliceSum t_pre 0 (k + 1) = l)
    (ξ : ZMod (3 ^ n)) :
    dft3 n (fun Y =>
      ((∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin (syrPeriod n) =>
            syrPrefixMod n t = Y ∧ P_pre (fun i => t ⟨i.val, by omega⟩)),
          geomTupleWeight t : ℝ) : ℂ)) ξ =
      dft3 n (fun Y =>
        ((∑ t_pre ∈ Finset.univ.filter (fun t_pre : Fin (k + 1) → Fin (syrPeriod n) =>
              syrPrefixMod n t_pre = Y ∧ P_pre t_pre),
            geomTupleWeight t_pre : ℝ) : ℂ)) ξ *
        (((1 - (1 : ℝ) / ((2 : ℝ) ^ syrPeriod n)) ^ (n - (k + 1)) : ℝ) : ℂ) *
        syrCharFun (n - (k + 1))
          (projThreePow (n - (k + 1)) n (Nat.sub_le n (k + 1)) (ξ * inv2ModThreePow n ^ l)) := by
  let g : ZMod (3 ^ n) → ℝ := fun Y =>
    ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin (syrPeriod n) =>
        syrPrefixMod n t = Y ∧ P_pre (fun i => t ⟨i.val, by omega⟩)),
      geomTupleWeight t
  let g_pre : ZMod (3 ^ n) → ℝ := fun Y =>
    ∑ t_pre ∈ Finset.univ.filter (fun t_pre : Fin (k + 1) → Fin (syrPeriod n) =>
        syrPrefixMod n t_pre = Y ∧ P_pre t_pre),
      geomTupleWeight t_pre
  change dft3 n (fun Y => (g Y : ℂ)) ξ =
    dft3 n (fun Y => (g_pre Y : ℂ)) ξ *
      (((1 - (1 : ℝ) / ((2 : ℝ) ^ syrPeriod n)) ^ (n - (k + 1)) : ℝ) : ℂ) *
      syrCharFun (n - (k + 1))
        (projThreePow (n - (k + 1)) n (Nat.sub_le n (k + 1)) (ξ * inv2ModThreePow n ^ l))
  let P := syrPeriod n
  let d := n - (k + 1)
  have hd_pos : 1 ≤ d := by omega
  have hd_le : d ≤ n := Nat.sub_le n (k + 1)
  let e_split : (Fin n → Fin P) ≃ (Fin (k + 1) → Fin P) × (Fin d → Fin P) :=
    { toFun := fun t => (fun i => t ⟨i.val, by omega⟩, fun j => t ⟨(k + 1) + j.val, by omega⟩)
      invFun := fun p r =>
        if hr : r.val < k + 1 then p.1 ⟨r.val, hr⟩ else p.2 ⟨r.val - (k + 1), by omega⟩
      left_inv := fun t => by
        funext r
        by_cases hr : r.val < k + 1
        · simp only [hr, ↓reduceDIte]
        · simp only [hr, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun p => by
        apply Prod.ext
        · funext i
          have hi : i.val < k + 1 := i.isLt
          simp only [hi, ↓reduceDIte]
        · funext j
          have hj : ¬ ((k + 1) + j.val < k + 1) := by omega
          simp only [hj, ↓reduceDIte]
          have hidx : (⟨(k + 1) + j.val - (k + 1), by omega⟩ : Fin d) = j := Fin.ext (by dsimp only; omega)
          rw [hidx] }
  -- Express `dft3 n g ξ` directly as a sum over `t : Fin n → Fin P`
  have hdft_g :
      dft3 n (fun Y => (g Y : ℂ)) ξ =
        ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin P => P_pre (e_split t).1),
          (geomTupleWeight t : ℂ) * e3 n (ξ * syrPrefixMod n t) := by
    unfold dft3 g
    have hpush : ∀ Y : ZMod (3 ^ n),
        ((∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin (syrPeriod n) =>
              syrPrefixMod n t = Y ∧ P_pre (fun i => t ⟨i.val, by omega⟩)),
            geomTupleWeight t : ℝ) : ℂ) * e3 n (ξ * Y) =
        ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin (syrPeriod n) =>
              syrPrefixMod n t = Y ∧ P_pre (fun i => t ⟨i.val, by omega⟩)),
          (geomTupleWeight t : ℂ) * e3 n (ξ * syrPrefixMod n t) := by
      intro Y
      rw [Complex.ofReal_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro t ht
      rw [(Finset.mem_filter.mp ht).2.1]
    simp_rw [hpush]
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod (3 ^ n))))
      (g := syrPrefixMod n) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl; intro Y _
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, e_split, Equiv.coe_fn_mk]
    tauto
  have hdft_pre :
      dft3 n (fun Y => (g_pre Y : ℂ)) ξ =
        ∑ t_pre ∈ Finset.univ.filter P_pre,
          (geomTupleWeight t_pre : ℂ) * e3 n (ξ * syrPrefixMod n t_pre) := by
    unfold dft3 g_pre
    have hpush : ∀ Y : ZMod (3 ^ n),
        ((∑ t_pre ∈ Finset.univ.filter (fun t_pre : Fin (k + 1) → Fin (syrPeriod n) =>
              syrPrefixMod n t_pre = Y ∧ P_pre t_pre),
            geomTupleWeight t_pre : ℝ) : ℂ) * e3 n (ξ * Y) =
        ∑ t_pre ∈ Finset.univ.filter (fun t_pre : Fin (k + 1) → Fin (syrPeriod n) =>
              syrPrefixMod n t_pre = Y ∧ P_pre t_pre),
          (geomTupleWeight t_pre : ℂ) * e3 n (ξ * syrPrefixMod n t_pre) := by
      intro Y
      rw [Complex.ofReal_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro t_pre ht
      rw [(Finset.mem_filter.mp ht).2.1]
    simp_rw [hpush]
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod (3 ^ n))))
      (g := syrPrefixMod n) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl; intro Y _
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext t_pre
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  -- Weight and `syrPrefixMod` splitting identities under `e_split`
  have hwt_split : ∀ t : Fin n → Fin P,
      geomTupleWeight t = geomTupleWeight (e_split t).1 * geomTupleWeight (e_split t).2 := by
    intro t
    unfold geomTupleWeight
    rw [← pow_add]
    congr 1
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun r => r.val < k + 1) (fun r => ((t r).val + 1))).symm
    rw [hpart]
    congr 1
    · symm
      refine Finset.sum_bij (fun (i : Fin (k + 1)) _ => (⟨i.val, by omega⟩ : Fin n)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
      · intro a _ b _ hab; exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) hab)
      · intro r hr
        have hlt := (Finset.mem_filter.mp hr).2
        exact ⟨⟨r.val, hlt⟩, Finset.mem_univ _, by apply Fin.ext; rfl⟩
    · symm
      refine Finset.sum_bij (fun (j : Fin d) _ => (⟨(k + 1) + j.val, by omega⟩ : Fin n)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
      · intro a _ b _ hab
        have hv := congrArg (Fin.val : Fin n → ℕ) hab
        dsimp only at hv
        exact Fin.ext (by omega)
      · intro r hr
        have hge := (Finset.mem_filter.mp hr).2
        exact ⟨⟨r.val - (k + 1), by omega⟩, Finset.mem_univ _, by apply Fin.ext; dsimp only; omega⟩
  have hpre_slice : ∀ (t : Fin n → Fin P) (j : ℕ), j ≤ k + 1 →
      tupleSliceSum t 0 j = tupleSliceSum (e_split t).1 0 j := by
    intro t j hj
    unfold tupleSliceSum
    symm
    refine Finset.sum_bij (fun (i : Fin (k + 1)) _ => (⟨i.val, by omega⟩ : Fin n)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨by omega, by omega⟩
    · intro a _ b _ hab; exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) hab)
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact ⟨⟨r.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
        by apply Fin.ext; rfl⟩
  have hsuf_slice : ∀ (t : Fin n → Fin P) (s : ℕ), s ≤ d →
      tupleSliceSum t (k + 1) ((k + 1) + s) = tupleSliceSum (e_split t).2 0 s := by
    intro t s hs
    unfold tupleSliceSum
    symm
    refine Finset.sum_bij (fun (j : Fin d) _ => (⟨(k + 1) + j.val, by omega⟩ : Fin n)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact ⟨by omega, by omega⟩
    · intro a _ b _ hab
      have hv := congrArg (Fin.val : Fin n → ℕ) hab
      dsimp only at hv
      exact Fin.ext (by omega)
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact ⟨⟨r.val - (k + 1), by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
        by apply Fin.ext; dsimp only; omega⟩
  have hsyr_split : ∀ t : Fin n → Fin P, P_pre (e_split t).1 →
      syrPrefixMod n t =
        syrPrefixMod n (e_split t).1 +
          (3 : ZMod (3 ^ n)) ^ (k + 1) * inv2ModThreePow n ^ l * syrPrefixMod n (e_split t).2 := by
    intro t hP
    have hl_t : tupleSliceSum t 0 (k + 1) = l := by
      rw [hpre_slice t (k + 1) le_rfl]
      exact hl_fix (e_split t).1 hP
    unfold syrPrefixMod
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun r => r.val < k + 1)
      (fun r => (3 : ZMod (3 ^ n)) ^ r.val * inv2ModThreePow n ^ tupleSliceSum t 0 (r.val + 1))).symm
    rw [hpart]
    congr 1
    · symm
      refine Finset.sum_bij (fun (i : Fin (k + 1)) _ => (⟨i.val, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
      · intro a _ b _ hab; exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) hab)
      · intro r hr
        exact ⟨⟨r.val, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, by apply Fin.ext; rfl⟩
      · intro i _
        dsimp only
        rw [hpre_slice t (i.val + 1) (Nat.succ_le_of_lt i.isLt)]
    · rw [Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun (j : Fin d) _ => (⟨(k + 1) + j.val, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
      · intro a _ b _ hab
        have hv := congrArg (Fin.val : Fin n → ℕ) hab; dsimp only at hv; exact Fin.ext (by omega)
      · intro r hr
        have hge := (Finset.mem_filter.mp hr).2
        exact ⟨⟨r.val - (k + 1), by omega⟩, Finset.mem_univ _, by apply Fin.ext; dsimp only; omega⟩
      · intro j _
        dsimp only
        have hadd :
            tupleSliceSum t 0 ((k + 1) + j.val + 1) =
              l + tupleSliceSum (e_split t).2 0 (j.val + 1) := by
          have h1 := tupleSliceSum_add t (i := 0) (j := k + 1) (k := (k + 1) + (j.val + 1))
            (Nat.zero_le _) (by omega)
          have h2 : (k + 1) + j.val + 1 = (k + 1) + (j.val + 1) := by omega
          rw [h2, ← h1, hl_t, hsuf_slice t (j.val + 1) (Nat.succ_le_of_lt j.isLt)]
        rw [hadd, pow_add, pow_add]
        ring
  -- Factor the sum via `e_split`
  rw [hdft_g, hdft_pre, Finset.sum_filter]
  have hreidx :=
    Fintype.sum_equiv e_split
      (fun t => if P_pre (e_split t).1 then (geomTupleWeight t : ℂ) * e3 n (ξ * syrPrefixMod n t) else 0)
      (fun p =>
        (if P_pre p.1 then (geomTupleWeight p.1 : ℂ) * e3 n (ξ * syrPrefixMod n p.1) else 0) *
        ((geomTupleWeight p.2 : ℂ) *
          e3 d (projThreePow d n hd_le (ξ * inv2ModThreePow n ^ l) * syrPrefixMod d p.2)))
      (fun t => by
        by_cases hP : P_pre (e_split t).1
        · simp only [hP, ↓reduceIte]
          rw [hwt_split t, hsyr_split t hP, mul_add, e3_add]
          push_cast
          have hchar :
              e3 n (ξ * ((3 : ZMod (3 ^ n)) ^ (k + 1) * inv2ModThreePow n ^ l * syrPrefixMod n (e_split t).2)) =
                e3 d (projThreePow d n hd_le (ξ * inv2ModThreePow n ^ l) * syrPrefixMod d (e_split t).2) := by
            have hre :
                ξ * ((3 : ZMod (3 ^ n)) ^ (k + 1) * inv2ModThreePow n ^ l * syrPrefixMod n (e_split t).2) =
                  (3 : ZMod (3 ^ n)) ^ (k + 1) * (ξ * inv2ModThreePow n ^ l * syrPrefixMod n (e_split t).2) := by
              ring
            rw [hre, e3_three_pow_mul (le_of_lt hk), map_mul, projThreePow_syrPrefixMod]
          rw [hchar]
          ring
        · simp only [hP, ↓reduceIte, zero_mul])
  rw [hreidx, Fintype.sum_prod_type]
  have hfac :
      ∑ t_pre : Fin (k + 1) → Fin P,
        ∑ t_suf : Fin d → Fin P,
          (if P_pre t_pre then (geomTupleWeight t_pre : ℂ) * e3 n (ξ * syrPrefixMod n t_pre) else 0) *
          ((geomTupleWeight t_suf : ℂ) *
            e3 d (projThreePow d n hd_le (ξ * inv2ModThreePow n ^ l) * syrPrefixMod d t_suf)) =
      (∑ t_pre ∈ Finset.univ.filter P_pre,
          (geomTupleWeight t_pre : ℂ) * e3 n (ξ * syrPrefixMod n t_pre)) *
      (∑ t_suf : Fin d → Fin P,
          (geomTupleWeight t_suf : ℂ) *
            e3 d (projThreePow d n hd_le (ξ * inv2ModThreePow n ^ l) * syrPrefixMod d t_suf)) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_filter]
    rfl
  rw [hfac, sum_geomTupleWeight_e3_eq_syrCharFun hd_pos hd_le]
  ring

/-- Extracting the `3`-adic valuation `j < n - m` of a high-frequency `ξ` (`3^(n-m) ∤ ξ`)
and bounding `‖syrCharFun (n - (k + 1)) η‖` using `Prop117Decay`. -/
private theorem syrCharFun_high_freq_bound (h117 : Prop117Decay) (A' : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ {m n k l : ℕ}, 1 ≤ m → m ≤ n → n - m + (k + 1) < n →
        ∀ (ξ : ZMod (3 ^ n)),
        ¬ ((3 : ZMod (3 ^ n)) ^ (n - m) ∣ ξ) →
        ‖syrCharFun (n - (k + 1))
            (projThreePow (n - (k + 1)) n (Nat.sub_le n (k + 1))
              (ξ * inv2ModThreePow n ^ l))‖ ≤
          C' * ((n - (k + 1) - (n - m) : ℕ) : ℝ) ^ (-(A' : ℝ)) := by
  obtain ⟨C', hC'_pos, hdec⟩ := h117 A'
  refine ⟨C', hC'_pos, fun {m n k l} _hm hmn hk ξ hndvd => ?_⟩
  set d := n - (k + 1)
  have hd_le : d ≤ n := Nat.sub_le n (k + 1)
  have hnm_lt_d : n - m < d := by omega
  let η : ZMod (3 ^ d) := projThreePow d n hd_le (ξ * inv2ModThreePow n ^ l)
  -- `3^(n - m)` does not divide `η.val`
  have hndvd_η : ¬ (3 ^ (n - m) ∣ η.val) := by
    intro hdvd_val
    apply hndvd
    rw [three_pow_dvd_iff_projThreePow_eq_zero (Nat.sub_le n m)]
    have hη_proj0 : projThreePow (n - m) d (le_of_lt hnm_lt_d) η = 0 := by
      apply ZMod.val_injective
      rw [projThreePow_val, ZMod.val_zero]
      exact Nat.mod_eq_zero_of_dvd hdvd_val
    dsimp only [η] at hη_proj0
    rw [projThreePow_trans, map_mul, map_pow, projThreePow_inv2] at hη_proj0
    have hmul := congrArg (fun z => z * (2 : ZMod (3 ^ (n - m))) ^ l) hη_proj0
    have hcancel : inv2ModThreePow (n - m) ^ l * (2 : ZMod (3 ^ (n - m))) ^ l = 1 := by
      rw [← mul_pow, mul_comm, two_mul_inv2ModThreePow, one_pow]
    rw [mul_assoc, hcancel, mul_one, zero_mul] at hmul
    exact hmul
  -- Choose minimal `j < n - m` such that `¬ (3^(j + 1) ∣ η.val)`
  have hex : ∃ j : ℕ, ¬ (3 ^ (j + 1) ∣ η.val) := by
    by_cases hnm0 : n - m = 0
    · exfalso; apply hndvd_η; simp [hnm0]
    · exact ⟨n - m - 1, by rwa [Nat.sub_add_cancel (by omega)]⟩
  let j := Nat.find hex
  have hj_not : ¬ (3 ^ (j + 1) ∣ η.val) := Nat.find_spec hex
  have hj_lt : j < n - m := by
    by_contra hge
    have hle : n - m ≤ j := by omega
    have hprev : 3 ^ (n - m) ∣ η.val := by
      by_cases hnm0 : n - m = 0
      · simp [hnm0]
      · have hlt : n - m - 1 < j := by omega
        have hspec := Nat.find_min hex hlt
        push Not at hspec
        rwa [Nat.sub_add_cancel (by omega)] at hspec
    exact hndvd_η hprev
  have hj_dvd : 3 ^ j ∣ η.val := by
    cases hj0 : j with
    | zero => simp
    | succ j' =>
      have hspec := Nat.find_min hex (show j' < j by omega)
      push Not at hspec
      exact hspec
  obtain ⟨u, hu⟩ := hj_dvd
  have h3_ndvd_u : ¬ (3 ∣ u) := by
    rintro ⟨v, rfl⟩
    apply hj_not
    refine ⟨v, ?_⟩
    rw [hu, pow_succ]; ring
  have hη_eq : η = (3 : ZMod (3 ^ d)) ^ j * (u : ZMod (3 ^ d)) := by
    have hcast : ((3 ^ j * u : ℕ) : ZMod (3 ^ d)) = η := by
      rw [← hu, ZMod.natCast_zmod_val]
    simpa [Nat.cast_mul, Nat.cast_pow] using hcast.symm
  have hj_le_d : j ≤ d := le_of_lt (lt_trans hj_lt hnm_lt_d)
  have hdj_pos : 1 ≤ d - j := by omega
  have hdj_ge : d - (n - m) ≤ d - j := by omega
  change ‖syrCharFun d η‖ ≤ C' * ((d - (n - m) : ℕ) : ℝ) ^ (-(A' : ℝ))
  rw [hη_eq, syrCharFun_three_pow_mul hj_le_d]
  let ξ' : ZMod (3 ^ (d - j)) := projThreePow (d - j) d (Nat.sub_le d j) (u : ZMod (3 ^ d))
  have hprim : ¬ ((3 : ZMod (3 ^ (d - j))) ∣ ξ') := by
    rw [not_three_dvd_iff hdj_pos]
    have hval : ξ'.val = u % 3 ^ (d - j) := by
      dsimp only [ξ']
      rw [map_natCast, ZMod.val_natCast]
    rw [hval]
    intro h3m
    apply h3_ndvd_u
    have h3p : 3 ∣ 3 ^ (d - j) := dvd_pow_self 3 (by omega)
    have hdm := Nat.div_add_mod u (3 ^ (d - j))
    rcases h3p with ⟨t, ht⟩
    rcases h3m with ⟨w, hw⟩
    refine ⟨t * (u / 3 ^ (d - j)) + w, ?_⟩
    have hmul : 3 ^ (d - j) * (u / 3 ^ (d - j)) = 3 * (t * (u / 3 ^ (d - j))) := by rw [ht]; ring
    omega
  have hb := hdec (d - j) hdj_pos ξ' hprim
  refine le_trans hb ?_
  apply mul_le_mul_of_nonneg_left _ (le_of_lt hC'_pos)
  have hpos_lo : (0 : ℝ) < ((d - (n - m) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle_R : ((d - (n - m) : ℕ) : ℝ) ≤ ((d - j : ℕ) : ℝ) := by exact_mod_cast hdj_ge
  exact Real.rpow_le_rpow_of_nonpos hpos_lo hle_R (by linarith [Nat.cast_nonneg (α := ℝ) A'])

/-! ### Elementary Growth Helpers for Large `n` -/

private theorem log_le_sqrt_div (C : ℝ) (hC : 0 < C) :
    ∃ N₀ : ℕ, 100 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      C * Real.log (n : ℝ) ≤ (n : ℝ) / 100 ∧
      C * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) / 100 := by
  -- Use `log x ≤ 4 * x^(1/4)` (from `u ≤ exp u` at `u = (1/4) log x`!)
  have hlog_rpow : ∀ x : ℝ, 1 ≤ x → Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
    intro x hx
    have hx_pos : 0 < x := by linarith
    have h1 := Real.add_one_le_exp ((1 / 4 : ℝ) * Real.log x)
    have hexp : Real.exp ((1 / 4 : ℝ) * Real.log x) = x ^ (1 / 4 : ℝ) := by
      rw [Real.rpow_def_of_pos hx_pos, mul_comm]
    linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (400 * C + 1)
  refine ⟨max 100 (K ^ 4 + 1), le_max_left _ _, fun n hn => ?_⟩
  have hn100 : 100 ≤ n := le_trans (le_max_left _ _) hn
  have hnK4 : K ^ 4 + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hK_le : (K : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hK4_le : ((K : ℝ)) ^ (4 : ℕ) ≤ (n : ℝ) := by exact_mod_cast (by omega : K ^ 4 ≤ n)
    have h1 := Real.rpow_le_rpow (by positivity) hK4_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hpow : ((K : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = (K : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rwa [hpow] at h1
  have h400C : 400 * C ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by linarith
  have hn14_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
  have hn14_pos : (0 : ℝ) < (n : ℝ) ^ (1 / 4 : ℝ) := by linarith
  have hn_eq4 : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
    norm_num
  have hn_eq2 : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
    norm_num
  have hlogn_le : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := hlog_rpow (n : ℝ) hn_ge1
  constructor
  · have h1 : C * Real.log (n : ℝ) ≤ 4 * C * (n : ℝ) ^ (1 / 4 : ℝ) := by nlinarith
    have h2 : 400 * C * (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) := by
      have hsq : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by
        have h12 : (1 : ℝ) ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by nlinarith
        nlinarith
      nlinarith
    linarith
  · have hsqrt_le : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ 2 * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 3 := by
      have hprod : (n : ℝ) * Real.log (n : ℝ) ≤ (2 * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 3) ^ 2 := by
        have hrhs : (2 * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 3) ^ 2 = 4 * (n : ℝ) * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
          have : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 6 = ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 4 * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by ring
          calc
            (2 * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 3) ^ 2 = 4 * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 6 := by ring
            _ = 4 * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 4 * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by rw [this]; ring
            _ = 4 * (n : ℝ) * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by rw [hn_eq4]
        rw [hrhs]
        have h12 : (n : ℝ) ^ (1 / 4 : ℝ) ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by nlinarith
        nlinarith
      calc
        Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
            ≤ Real.sqrt ((2 * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 3) ^ 2) := Real.sqrt_le_sqrt hprod
        _ = 2 * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 3 := Real.sqrt_sq (by positivity)
    have h2 : 200 * C * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 3 ≤ (n : ℝ) := by
      have h3 : 400 * C * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 3 ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by
        have hpos3 : 0 ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 3 := by positivity
        nlinarith
      linarith
    nlinarith

private theorem one_sub_inv_two_pow_syrPeriod_ge_half {n : ℕ} (hn : 4 ≤ n) :
    (1 / 2 : ℝ) ≤ (1 - (1 : ℝ) / ((2 : ℝ) ^ syrPeriod n)) ^ n := by
  have hP_ge : 2 * n ≤ syrPeriod n := by
    unfold syrPeriod
    have h3 : n ≤ 3 ^ (n - 1) := by
      clear hn
      induction n with
      | zero => simp
      | succ k ih =>
        cases k with
        | zero => simp
        | succ k' =>
          have h1 : 3 ^ (k' + 1) = 3 * 3 ^ k' := by rw [pow_succ]; ring
          have h2 : 1 ≤ 3 ^ k' := Nat.one_le_pow _ _ (by decide)
          simp only [Nat.add_sub_cancel] at ih ⊢
          omega
    omega
  have h2P : 2 * n ≤ 2 ^ syrPeriod n := by
    calc
      2 * n ≤ syrPeriod n := hP_ge
      _ ≤ 2 ^ syrPeriod n := le_of_lt Nat.lt_two_pow_self
  have h2P_R : (2 * (n : ℝ)) ≤ (2 : ℝ) ^ syrPeriod n := by exact_mod_cast h2P
  have hinv_le : (1 : ℝ) / ((2 : ℝ) ^ syrPeriod n) ≤ 1 / (2 * (n : ℝ)) := by
    exact one_div_le_one_div_of_le (by positivity) h2P_R
  have hbern : 1 - (n : ℝ) * ((1 : ℝ) / ((2 : ℝ) ^ syrPeriod n)) ≤
      (1 - (1 : ℝ) / ((2 : ℝ) ^ syrPeriod n)) ^ n := by
    have hge_neg2 : (-2 : ℝ) ≤ -((1 : ℝ) / ((2 : ℝ) ^ syrPeriod n)) := by
      have h1 : (1 : ℝ) / ((2 : ℝ) ^ syrPeriod n) ≤ 1 := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ syrPeriod n := one_le_pow₀ (by norm_num)
        exact (div_le_one (by positivity)).mpr this
      linarith
    have hb := one_add_mul_le_pow hge_neg2 n
    simpa [sub_eq_add_neg, mul_neg] using hb
  have hn_mul : (n : ℝ) * ((1 : ℝ) / ((2 : ℝ) ^ syrPeriod n)) ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hinv_le (Nat.cast_nonneg n)
    have h2 : (n : ℝ) * (1 / (2 * (n : ℝ))) = 1 / 2 := by
      have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hne]
    linarith
  linarith

private theorem sum_biUnion_le_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hui := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hinter : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg (fun b _ => hf b)
    linarith

/-- Single `(k, l)` slice oscillation bound combining high-frequency Plancherel,
prefix–suffix DFT factorization, `Prop117Decay`, and Corollary 5.3 (`syrPrefixMod_inj_of_good`). -/
private theorem single_kl_osc3_le
    {A C_A A' m n k l : ℕ} {C' : ℝ}
    (hC'_pos : 0 < C') (hCA_30 : 30 ≤ C_A) (hA'_eq : A' = 3 * C_A ^ 2 + A + 6)
    (_hm : 1 ≤ m) (hmn : m ≤ n) (hn100 : 100 ≤ n)
    (hk_lt_n : k + 1 < n) (_hnm_k_lt : n - m + (k + 1) < n)
    (hd_ge_n25 : n ≤ 25 * (n - (k + 1) - (n - m)))
    (hhf : ∀ ξ : ZMod (3 ^ n), ¬ ((3 : ZMod (3 ^ n)) ^ (n - m) ∣ ξ) →
        ‖syrCharFun (n - (k + 1))
            (projThreePow (n - (k + 1)) n (Nat.sub_le n (k + 1))
              (ξ * inv2ModThreePow n ^ l))‖ ≤
          C' * ((n - (k + 1) - (n - m) : ℕ) : ℝ) ^ (-(A' : ℝ))) :
    let P := syrPeriod n
    let T : ℝ := (n : ℝ) * (Real.log 3 / Real.log 2) - 3 * ((C_A : ℝ) ^ 2) * Real.log (n : ℝ)
    let goodPre : (Fin (k + 1) → Fin P) → Prop := fun t_pre =>
      (∀ i j : ℕ, i < j → j ≤ k + 1 →
        |((tupleSliceSum t_pre i j : ℕ) : ℝ) - 2 * ((j - i : ℕ) : ℝ)| ≤
          (C_A : ℝ) * (Real.sqrt (((j - i : ℕ) : ℝ) * Real.log (n : ℝ)) + Real.log (n : ℝ))) ∧
      ((tupleSliceSum t_pre 0 k : ℕ) : ℝ) ≤ T ∧
      T < ((tupleSliceSum t_pre 0 (k + 1) : ℕ) : ℝ) ∧
      tupleSliceSum t_pre 0 (k + 1) = l
    let g_kl : ZMod (3 ^ n) → ℝ := fun Y =>
      ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin P =>
          syrPrefixMod n t = Y ∧ goodPre (fun i => t ⟨i.val, by omega⟩)),
        geomTupleWeight t
    osc3 m n hmn g_kl ≤ C' * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by
  intro P T goodPre g_kl
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_ge4 : (4 : ℝ) ≤ Real.log (n : ℝ) := log_nat_ge_four hn100
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  by_cases hne_l : ∃ t_pre : Fin (k + 1) → Fin P, goodPre t_pre
  · rcases hne_l with ⟨t₀, ht₀⟩
    have hl_ub : (l : ℝ) ≤
        (n : ℝ) * (Real.log 3 / Real.log 2) - (29 / 10 : ℝ) * ((C_A : ℝ) ^ 2) * Real.log (n : ℝ) := by
      have hstep_good := ht₀.1 k (k + 1) (Nat.lt_succ_self k) le_rfl
      simp only [Nat.add_sub_cancel_left] at hstep_good
      have hhi := (abs_le.mp hstep_good).2
      have hadd := (tupleSliceSum_add t₀ (Nat.zero_le k) (Nat.le_succ k)).symm
      have hsq : Real.sqrt (1 * Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
        rw [one_mul]
        calc
          Real.sqrt (Real.log (n : ℝ)) ≤ Real.sqrt ((Real.log (n : ℝ)) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith only [hlogn_ge4])
          _ = Real.log (n : ℝ) := Real.sqrt_sq (le_of_lt hlogn_pos)
      have hCA_R : (30 : ℝ) ≤ (C_A : ℝ) := by exact_mod_cast hCA_30
      have hstep_le : ((tupleSliceSum t₀ k (k + 1) : ℕ) : ℝ) ≤ 2 + 2 * (C_A : ℝ) * Real.log (n : ℝ) := by
        push_cast at hhi hsq
        nlinarith only [hhi, hsq, hCA_R]
      have hstep_small : (2 : ℝ) + 2 * (C_A : ℝ) * Real.log (n : ℝ) ≤
          (1 / 10 : ℝ) * ((C_A : ℝ) ^ 2) * Real.log (n : ℝ) := by
        have h1 : (2 : ℝ) ≤ (C_A : ℝ) * Real.log (n : ℝ) := by nlinarith only [hCA_R, hlogn_ge4]
        have h2 : 3 * (C_A : ℝ) ≤ (1 / 10 : ℝ) * ((C_A : ℝ) ^ 2) := by nlinarith only [hCA_R]
        nlinarith only [h1, h2, hlogn_pos]
      have hcast_add : ((l : ℕ) : ℝ) =
          ((tupleSliceSum t₀ 0 k : ℕ) : ℝ) + ((tupleSliceSum t₀ k (k + 1) : ℕ) : ℝ) := by
        rw [← ht₀.2.2.2]; exact_mod_cast hadd
      have hbk1 : ((tupleSliceSum t₀ 0 k : ℕ) : ℝ) ≤
          (n : ℝ) * (Real.log 3 / Real.log 2) - 3 * ((C_A : ℝ) ^ 2) * Real.log (n : ℝ) := ht₀.2.1
      linarith
    have hl_lb : T < (l : ℝ) := by rw [← ht₀.2.2.2]; exact ht₀.2.2.1
    let g_pre : ZMod (3 ^ n) → ℝ := fun Y =>
      ∑ t_pre ∈ Finset.univ.filter (fun t_pre : Fin (k + 1) → Fin P =>
          syrPrefixMod n t_pre = Y ∧ goodPre t_pre),
        geomTupleWeight t_pre
    have hsq_osc :
        (osc3 m n hmn g_kl) ^ 2 ≤
          (C' * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-(A' : ℝ))) ^ 2 *
            (((3 ^ n : ℕ) : ℝ) * ∑ Y : ZMod (3 ^ n), (g_pre Y) ^ 2) := by
      refine le_trans (osc3_sq_le_high_freq_dft3 hmn g_kl) ?_
      have hterm_le :
          ∀ ξ ∈ Finset.univ.filter (fun ξ : ZMod (3 ^ n) => ¬ ((3 : ZMod (3 ^ n)) ^ (n - m) ∣ ξ)),
            ‖dft3 n (fun Y => (g_kl Y : ℂ)) ξ‖ ^ 2 ≤
              (C' * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-(A' : ℝ))) ^ 2 *
                ‖dft3 n (fun Y => (g_pre Y : ℂ)) ξ‖ ^ 2 := by
        intro ξ hξ
        have hndvd : ¬ ((3 : ZMod (3 ^ n)) ^ (n - m) ∣ ξ) := (Finset.mem_filter.mp hξ).2
        have hfac :
            dft3 n (fun Y => (g_kl Y : ℂ)) ξ =
              dft3 n (fun Y => (g_pre Y : ℂ)) ξ *
                (((1 - (1 : ℝ) / ((2 : ℝ) ^ syrPeriod n)) ^ (n - (k + 1)) : ℝ) : ℂ) *
                syrCharFun (n - (k + 1))
                  (projThreePow (n - (k + 1)) n (Nat.sub_le n (k + 1)) (ξ * inv2ModThreePow n ^ l)) := by
          have hg1 :
              g_kl = fun Y =>
                ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin (syrPeriod n) =>
                    syrPrefixMod n t = Y ∧ goodPre (fun i => t ⟨i.val, by omega⟩)),
                  geomTupleWeight t :=
            funext fun Y => Finset.sum_congr (by ext t; simp) (fun _ _ => rfl)
          have hg2 :
              g_pre = fun Y =>
                ∑ t_pre ∈ Finset.univ.filter (fun t_pre : Fin (k + 1) → Fin (syrPeriod n) =>
                    syrPrefixMod n t_pre = Y ∧ goodPre t_pre),
                  geomTupleWeight t_pre :=
            funext fun Y => Finset.sum_congr (by ext t; simp) (fun _ _ => rfl)
          rw [hg1, hg2]
          dsimp only
          convert prefix_suffix_dft3_factor hk_lt_n goodPre (fun _ h => h.2.2.2) ξ using 2
          · funext Y; exact congrArg Complex.ofReal (Finset.sum_congr (by ext t; simp) (fun _ _ => rfl))
          · congr 2; funext Y; exact congrArg Complex.ofReal (Finset.sum_congr (by ext t; simp) (fun _ _ => rfl))
        rw [hfac, norm_mul, norm_mul]
        have htrunc_le1 :
            ‖(((1 - (1 : ℝ) / ((2 : ℝ) ^ syrPeriod n)) ^ (n - (k + 1)) : ℝ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          have h1 : (1 : ℝ) / ((2 : ℝ) ^ syrPeriod n) ≤ 1 :=
            (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
          have h0 : 0 ≤ 1 - (1 : ℝ) / ((2 : ℝ) ^ syrPeriod n) := by linarith
          rw [abs_of_nonneg (pow_nonneg h0 _)]
          exact pow_le_one₀ h0 (by linarith [show (0 : ℝ) ≤ (1 : ℝ) / ((2 : ℝ) ^ syrPeriod n) by positivity])
        have hchar_le :
            ‖syrCharFun (n - (k + 1))
                (projThreePow (n - (k + 1)) n (Nat.sub_le n (k + 1)) (ξ * inv2ModThreePow n ^ l))‖ ≤
              C' * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-(A' : ℝ)) := by
          refine le_trans (hhf ξ hndvd) ?_
          have hpos_div : (0 : ℝ) < (n : ℝ) / 25 := by positivity
          have hge_div : (n : ℝ) / 25 ≤ ((n - (k + 1) - (n - m) : ℕ) : ℝ) := by
            have hR : (n : ℝ) ≤ 25 * ((n - (k + 1) - (n - m) : ℕ) : ℝ) := by exact_mod_cast hd_ge_n25
            linarith
          have hrpow :
              (((n - (k + 1) - (n - m) : ℕ) : ℝ)) ^ (-(A' : ℝ)) ≤
                ((n : ℝ) / 25) ^ (-(A' : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hpos_div hge_div (by linarith [Nat.cast_nonneg (α := ℝ) A'])
          have hdiv_eq : ((n : ℝ) / 25) ^ (-(A' : ℝ)) = ((25 : ℝ) ^ A') * (n : ℝ) ^ (-(A' : ℝ)) := by
            rw [Real.div_rpow (le_of_lt hn_pos) (by norm_num),
              Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 25),
              Real.rpow_natCast (25 : ℝ) A', div_inv_eq_mul, mul_comm]
          rw [hdiv_eq] at hrpow
          calc
            C' * (((n - (k + 1) - (n - m) : ℕ) : ℝ)) ^ (-(A' : ℝ))
                ≤ C' * (((25 : ℝ) ^ A') * (n : ℝ) ^ (-(A' : ℝ))) :=
                  mul_le_mul_of_nonneg_left hrpow (le_of_lt hC'_pos)
            _ = C' * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-(A' : ℝ)) := by ring
        have hnorm_le :
            ‖dft3 n (fun Y => (g_pre Y : ℂ)) ξ‖ *
              ‖(((1 - (1 : ℝ) / ((2 : ℝ) ^ syrPeriod n)) ^ (n - (k + 1)) : ℝ) : ℂ)‖ *
              ‖syrCharFun (n - (k + 1))
                  (projThreePow (n - (k + 1)) n (Nat.sub_le n (k + 1)) (ξ * inv2ModThreePow n ^ l))‖ ≤
            (C' * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-(A' : ℝ))) * ‖dft3 n (fun Y => (g_pre Y : ℂ)) ξ‖ := by
          have hstep1 :
              ‖dft3 n (fun Y => (g_pre Y : ℂ)) ξ‖ *
                ‖(((1 - (1 : ℝ) / ((2 : ℝ) ^ syrPeriod n)) ^ (n - (k + 1)) : ℝ) : ℂ)‖ ≤
              ‖dft3 n (fun Y => (g_pre Y : ℂ)) ξ‖ := by
            simpa using mul_le_mul_of_nonneg_left htrunc_le1 (norm_nonneg _)
          have hstep2 := mul_le_mul hstep1 hchar_le (norm_nonneg _) (norm_nonneg _)
          linarith
        have hsq := pow_le_pow_left₀ (by positivity) hnorm_le 2
        exact le_trans hsq (le_of_eq (mul_pow _ _ 2))
      calc
        ∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod (3 ^ n) => ¬ ((3 : ZMod (3 ^ n)) ^ (n - m) ∣ ξ)),
            ‖dft3 n (fun Y => (g_kl Y : ℂ)) ξ‖ ^ 2
            ≤ ∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod (3 ^ n) => ¬ ((3 : ZMod (3 ^ n)) ^ (n - m) ∣ ξ)),
                (C' * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-(A' : ℝ))) ^ 2 *
                  ‖dft3 n (fun Y => (g_pre Y : ℂ)) ξ‖ ^ 2 := Finset.sum_le_sum hterm_le
        _ ≤ ∑ ξ : ZMod (3 ^ n),
              (C' * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-(A' : ℝ))) ^ 2 *
                ‖dft3 n (fun Y => (g_pre Y : ℂ)) ξ‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => by positivity)
        _ = (C' * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-(A' : ℝ))) ^ 2 *
              ∑ ξ : ZMod (3 ^ n), ‖dft3 n (fun Y => (g_pre Y : ℂ)) ξ‖ ^ 2 := by
              rw [← Finset.mul_sum]
        _ = (C' * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-(A' : ℝ))) ^ 2 *
              (((3 ^ n : ℕ) : ℝ) * ∑ Y : ZMod (3 ^ n), (g_pre Y) ^ 2) := by
              rw [dft3_plancherel]
              congr 2
              apply Finset.sum_congr rfl; intro Y _
              rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hg_pre_le : ∀ Y : ZMod (3 ^ n), g_pre Y ≤ (1 / 2 : ℝ) ^ l := by
      intro Y
      let S_Y := Finset.univ.filter (fun t_pre : Fin (k + 1) → Fin P =>
          syrPrefixMod n t_pre = Y ∧ goodPre t_pre)
      have hcard1 : S_Y.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro t₁ ht₁ t₂ ht₂
        have h1 := (Finset.mem_filter.mp ht₁).2
        have h2 := (Finset.mem_filter.mp ht₂).2
        have hg_of : ∀ t_pre : Fin (k + 1) → Fin P, goodPre t_pre →
            ∀ r : Fin (k + 1),
              2 * ((r.val + 1 : ℕ) : ℝ) -
                (C_A : ℝ) * (Real.sqrt (((r.val + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) + Real.log (n : ℝ)) ≤
              ((tupleSliceSum t_pre 0 (r.val + 1) : ℕ) : ℝ) := by
          intro t_pre hgp r
          have hr := hgp.1 0 (r.val + 1) (by omega) (Nat.succ_le_of_lt r.isLt)
          simp only [Nat.sub_zero] at hr
          linarith [(abs_le.mp hr).1]
        exact syrPrefixMod_inj_of_good (by omega : 4 ≤ C_A) hn100
          h1.2.2.2.2 h2.2.2.2.2 hl_ub (hg_of t₁ h1.2) (hg_of t₂ h2.2) (h1.1.trans h2.1.symm)
      have hwt_eq : ∀ t_pre ∈ S_Y, geomTupleWeight t_pre = (1 / 2 : ℝ) ^ l := by
        intro t_pre ht
        unfold geomTupleWeight
        rw [← tupleSliceSum_zero_self t_pre, (Finset.mem_filter.mp ht).2.2.2.2.2]
      change ∑ t_pre ∈ S_Y, geomTupleWeight t_pre ≤ (1 / 2 : ℝ) ^ l
      rw [Finset.sum_congr rfl hwt_eq, Finset.sum_const, nsmul_eq_mul]
      have hcR : (S_Y.card : ℝ) ≤ 1 := by exact_mod_cast hcard1
      have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ l := by positivity
      nlinarith only [hcR, hpow_nn]
    have hg_pre_sum_le1 : ∑ Y : ZMod (3 ^ n), g_pre Y ≤ 1 := by
      dsimp only [g_pre]
      have hfib :
          ∑ Y : ZMod (3 ^ n),
            ∑ t_pre ∈ Finset.univ.filter (fun t_pre : Fin (k + 1) → Fin P =>
                syrPrefixMod n t_pre = Y ∧ goodPre t_pre),
              geomTupleWeight t_pre =
          ∑ t_pre ∈ Finset.univ.filter goodPre, geomTupleWeight t_pre := by
        rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod (3 ^ n))))
          (g := syrPrefixMod n) (fun _ _ => Finset.mem_univ _)]
        apply Finset.sum_congr rfl; intro Y _
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext t_pre; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [hfib]
      calc
        ∑ t_pre ∈ Finset.univ.filter goodPre, geomTupleWeight t_pre
            ≤ ∑ t_pre : Fin (k + 1) → Fin P, geomTupleWeight t_pre :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun t _ _ => geomTupleWeight_nonneg t)
        _ = (1 - (1 / 2 : ℝ) ^ P) ^ (k + 1) := sum_geomTupleWeight (k + 1) P
        _ ≤ 1 := pow_le_one₀ (by linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := P)])
            (by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ P by positivity])
    have hcoll :
        ((3 ^ n : ℕ) : ℝ) * ∑ Y : ZMod (3 ^ n), (g_pre Y) ^ 2 ≤ (n : ℝ) ^ ((3 * C_A ^ 2 : ℕ) : ℝ) := by
      have hsum_sq : ∑ Y : ZMod (3 ^ n), (g_pre Y) ^ 2 ≤ (1 / 2 : ℝ) ^ l := by
        calc
          ∑ Y : ZMod (3 ^ n), (g_pre Y) ^ 2
              ≤ ∑ Y : ZMod (3 ^ n), (1 / 2 : ℝ) ^ l * g_pre Y := by
                apply Finset.sum_le_sum; intro Y _
                have hnn : 0 ≤ g_pre Y := Finset.sum_nonneg (fun _ _ => geomTupleWeight_nonneg _)
                rw [sq]
                exact mul_le_mul_of_nonneg_right (hg_pre_le Y) hnn
          _ = (1 / 2 : ℝ) ^ l * ∑ Y : ZMod (3 ^ n), g_pre Y := by rw [← Finset.mul_sum]
          _ ≤ (1 / 2 : ℝ) ^ l * 1 := mul_le_mul_of_nonneg_left hg_pre_sum_le1 (by positivity)
          _ = (1 / 2 : ℝ) ^ l := mul_one _
      have h3n_2l : ((3 ^ n : ℕ) : ℝ) * (1 / 2 : ℝ) ^ l ≤ (n : ℝ) ^ ((3 * C_A ^ 2 : ℕ) : ℝ) := by
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hlog2_lt1 : Real.log 2 < 1 := lt_trans log_two_lt_070 (by norm_num)
        have hlhs : ((3 ^ n : ℕ) : ℝ) * (1 / 2 : ℝ) ^ l =
            Real.exp ((n : ℝ) * Real.log 3 - (l : ℝ) * Real.log 2) := by
          push_cast
          rw [one_div_pow, mul_one_div, Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
            Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
        have hrhs : (n : ℝ) ^ ((3 * C_A ^ 2 : ℕ) : ℝ) =
            Real.exp (((3 * C_A ^ 2 : ℕ) : ℝ) * Real.log (n : ℝ)) := by
          rw [Real.rpow_def_of_pos hn_pos, mul_comm]
        rw [hlhs, hrhs]
        apply Real.exp_le_exp.mpr
        have hT_mul :
            (n : ℝ) * Real.log 3 - 3 * ((C_A : ℝ) ^ 2) * Real.log (n : ℝ) * Real.log 2 <
              (l : ℝ) * Real.log 2 := by
          have h1 := mul_lt_mul_of_pos_right hl_lb hlog2_pos
          have hdiv : (n : ℝ) * (Real.log 3 / Real.log 2) * Real.log 2 = (n : ℝ) * Real.log 3 := by
            field_simp [ne_of_gt hlog2_pos]
          dsimp only [T] at h1
          linarith
        have hnn_3CA : 0 ≤ 3 * ((C_A : ℝ) ^ 2) * Real.log (n : ℝ) := by positivity
        push_cast
        nlinarith only [hT_mul, hlog2_lt1, hnn_3CA]
      exact le_trans (mul_le_mul_of_nonneg_left hsum_sq (by positivity)) h3n_2l
    have hsq_final :
        (osc3 m n hmn g_kl) ^ 2 ≤
          (C' * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-((A + 2 : ℕ) : ℝ))) ^ 2 := by
      refine le_trans hsq_osc ?_
      refine le_trans (mul_le_mul_of_nonneg_left hcoll (sq_nonneg _)) ?_
      have hpow_comb :
          ((n : ℝ) ^ (-(A' : ℝ))) ^ 2 * (n : ℝ) ^ ((3 * C_A ^ 2 : ℕ) : ℝ) ≤
            ((n : ℝ) ^ (-((A + 2 : ℕ) : ℝ))) ^ 2 := by
        have h1 : ((n : ℝ) ^ (-(A' : ℝ))) ^ 2 = (n : ℝ) ^ (-2 * (A' : ℝ)) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (-(A' : ℝ))) 2, ← Real.rpow_mul (le_of_lt hn_pos)]
          congr 1; push_cast; ring
        have h2 : ((n : ℝ) ^ (-((A + 2 : ℕ) : ℝ))) ^ 2 = (n : ℝ) ^ (-2 * ((A + 2 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (-((A + 2 : ℕ) : ℝ))) 2, ← Real.rpow_mul (le_of_lt hn_pos)]
          congr 1; push_cast; ring
        rw [h1, h2, ← Real.rpow_add hn_pos]
        apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
        rw [hA'_eq]
        push_cast
        linarith [sq_nonneg (C_A : ℝ)]
      calc
        (C' * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-(A' : ℝ))) ^ 2 * (n : ℝ) ^ ((3 * C_A ^ 2 : ℕ) : ℝ)
            = (C' * ((25 : ℝ) ^ A')) ^ 2 * (((n : ℝ) ^ (-(A' : ℝ))) ^ 2 * (n : ℝ) ^ ((3 * C_A ^ 2 : ℕ) : ℝ)) := by
              ring
        _ ≤ (C' * ((25 : ℝ) ^ A')) ^ 2 * ((n : ℝ) ^ (-((A + 2 : ℕ) : ℝ))) ^ 2 :=
              mul_le_mul_of_nonneg_left hpow_comb (sq_nonneg _)
        _ = (C' * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-((A + 2 : ℕ) : ℝ))) ^ 2 := by ring
    have hnn_l : 0 ≤ osc3 m n hmn g_kl := osc3_nonneg hmn _
    have hnn_r : 0 ≤ C' * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by positivity
    nlinarith only [hsq_final, hnn_l, hnn_r]
  · push Not at hne_l
    have hg0 : g_kl = fun _ => 0 := by
      funext Y
      dsimp only [g_kl]
      apply Finset.sum_eq_zero
      intro t ht
      exact absurd (Finset.mem_filter.mp ht).2.2 (hne_l _)
    rw [hg0]
    have h0 : osc3 m n hmn (fun _ => (0 : ℝ)) = 0 := by simp [osc3, avg3]
    rw [h0]
    positivity

/-- Chernoff union bound on the complement of the good slice event `E` on `Fin n → Fin P`. -/
private theorem goodEvent_compl_weight_le {A C_A n P : ℕ}
    (hCA_12 : 12 * (A + 4) ≤ C_A) (hn100 : 100 ≤ n) :
    ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin P =>
        ¬ ∀ i j : ℕ, i < j → j ≤ n →
            |((tupleSliceSum t i j : ℕ) : ℝ) - 2 * ((j - i : ℕ) : ℝ)| ≤
              (C_A : ℝ) * (Real.sqrt (((j - i : ℕ) : ℝ) * Real.log (n : ℝ)) + Real.log (n : ℝ))),
      geomTupleWeight t ≤ 4 * (n : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_ge4 : (4 : ℝ) ≤ Real.log (n : ℝ) := log_nat_ge_four hn100
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  let pairs := ((Finset.range n) ×ˢ (Finset.range (n + 1))).filter (fun p => p.1 < p.2)
  have hsub :
      Finset.univ.filter (fun t : Fin n → Fin P =>
          ¬ ∀ i j : ℕ, i < j → j ≤ n →
              |((tupleSliceSum t i j : ℕ) : ℝ) - 2 * ((j - i : ℕ) : ℝ)| ≤
                (C_A : ℝ) * (Real.sqrt (((j - i : ℕ) : ℝ) * Real.log (n : ℝ)) + Real.log (n : ℝ))) ⊆
        pairs.biUnion (fun p =>
          Finset.univ.filter (fun t : Fin n → Fin P =>
            (C_A : ℝ) * (Real.sqrt (((p.2 - p.1 : ℕ) : ℝ) * Real.log (n : ℝ)) + Real.log (n : ℝ)) ≤
              |((tupleSliceSum t p.1 p.2 : ℕ) : ℝ) - 2 * ((p.2 - p.1 : ℕ) : ℝ)|)) := by
    intro t ht
    have hne := (Finset.mem_filter.mp ht).2
    simp only [not_forall, not_le] at hne
    rcases hne with ⟨i, j, hij, hjn, hgt⟩
    rw [Finset.mem_biUnion]
    refine ⟨(i, j), ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt hgt⟩⟩
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  have hpair_bound : ∀ p ∈ pairs,
      ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin P =>
          (C_A : ℝ) * (Real.sqrt (((p.2 - p.1 : ℕ) : ℝ) * Real.log (n : ℝ)) + Real.log (n : ℝ)) ≤
            |((tupleSliceSum t p.1 p.2 : ℕ) : ℝ) - 2 * ((p.2 - p.1 : ℕ) : ℝ)|),
        geomTupleWeight t ≤ 4 * (n : ℝ) ^ (-((A + 4 : ℕ) : ℝ)) := by
    intro p hp
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    have hp_lt : p.1 < p.2 := hp.2
    have hp_le : p.2 ≤ n := by omega
    set d : ℕ := p.2 - p.1
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    set lam : ℝ := (C_A : ℝ) * (Real.sqrt ((d : ℝ) * Real.log (n : ℝ)) + Real.log (n : ℝ))
    have hlam_nn : 0 ≤ lam := by positivity
    have hch := geomTrunc_slice_chernoff (n := n) (P := P) hp_lt hp_le hlam_nn
    refine le_trans hch ?_
    have hCA_R : (12 * ((A + 4 : ℕ) : ℝ)) ≤ (C_A : ℝ) := by exact_mod_cast hCA_12
    have hCA_ge1 : (1 : ℝ) ≤ (C_A : ℝ) := by exact_mod_cast (by omega : 1 ≤ C_A)
    have hpow_exp : (n : ℝ) ^ (-((A + 4 : ℕ) : ℝ)) = Real.exp (-((A + 4 : ℕ) : ℝ) * Real.log (n : ℝ)) := by
      rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
    have he1 : Real.exp (-(lam ^ 2 / (12 * (d : ℝ)))) ≤ (n : ℝ) ^ (-((A + 4 : ℕ) : ℝ)) := by
      rw [hpow_exp]
      apply Real.exp_le_exp.mpr
      have hlam_sq : ((C_A : ℝ) ^ 2) * ((d : ℝ) * Real.log (n : ℝ)) ≤ lam ^ 2 := by
        have hge : (C_A : ℝ) * Real.sqrt ((d : ℝ) * Real.log (n : ℝ)) ≤ lam := by
          dsimp only [lam]; nlinarith
        have h1 := pow_le_pow_left₀ (by positivity) hge 2
        have h2 : ((C_A : ℝ) * Real.sqrt ((d : ℝ) * Real.log (n : ℝ))) ^ 2 =
            ((C_A : ℝ) ^ 2) * ((d : ℝ) * Real.log (n : ℝ)) := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
        linarith
      have hdiv_ge : ((A + 4 : ℕ) : ℝ) * Real.log (n : ℝ) ≤ lam ^ 2 / (12 * (d : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : 12 * ((A + 4 : ℕ) : ℝ) ≤ (C_A : ℝ) ^ 2 := by nlinarith
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (d : ℝ) * Real.log (n : ℝ))
        linarith
      linarith
    have he2 : Real.exp (-(lam / 6)) ≤ (n : ℝ) ^ (-((A + 4 : ℕ) : ℝ)) := by
      rw [hpow_exp]
      apply Real.exp_le_exp.mpr
      have hlam_ge : (C_A : ℝ) * Real.log (n : ℝ) ≤ lam := by
        dsimp only [lam]; nlinarith [Real.sqrt_nonneg ((d : ℝ) * Real.log (n : ℝ))]
      have hdiv_ge : ((A + 4 : ℕ) : ℝ) * Real.log (n : ℝ) ≤ lam / 6 := by nlinarith
      linarith
    linarith
  have hcard_le : pairs.card ≤ n * n := by
    have hinj : pairs.card ≤ ((Finset.range n) ×ˢ (Finset.range n)).card := by
      refine Finset.card_le_card_of_injOn (fun p => (p.1, p.2 - 1)) ?_ ?_
      · intro p hp
        simp only [pairs, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
        omega
      · intro p hp q hq heq
        simp only [pairs, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp hq
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        dsimp only at h1 h2
        exact Prod.ext h1 (by omega)
    simpa [Finset.card_product, Finset.card_range] using hinj
  calc
    _ ≤ ∑ t ∈ pairs.biUnion (fun p =>
          Finset.univ.filter (fun t : Fin n → Fin P =>
            (C_A : ℝ) * (Real.sqrt (((p.2 - p.1 : ℕ) : ℝ) * Real.log (n : ℝ)) + Real.log (n : ℝ)) ≤
              |((tupleSliceSum t p.1 p.2 : ℕ) : ℝ) - 2 * ((p.2 - p.1 : ℕ) : ℝ)|)),
          geomTupleWeight t :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => geomTupleWeight_nonneg t)
    _ ≤ ∑ p ∈ pairs,
          ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin P =>
            (C_A : ℝ) * (Real.sqrt (((p.2 - p.1 : ℕ) : ℝ) * Real.log (n : ℝ)) + Real.log (n : ℝ)) ≤
              |((tupleSliceSum t p.1 p.2 : ℕ) : ℝ) - 2 * ((p.2 - p.1 : ℕ) : ℝ)|),
            geomTupleWeight t :=
        sum_biUnion_le_nonneg pairs _ geomTupleWeight geomTupleWeight_nonneg
    _ ≤ ∑ _p ∈ pairs, (4 * (n : ℝ) ^ (-((A + 4 : ℕ) : ℝ))) := Finset.sum_le_sum hpair_bound
    _ = (pairs.card : ℝ) * (4 * (n : ℝ) ^ (-((A + 4 : ℕ) : ℝ))) := by simp
    _ ≤ ((n * n : ℕ) : ℝ) * (4 * (n : ℝ) ^ (-((A + 4 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
    _ = 4 * (n : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by
        have hnn : ((n * n : ℕ) : ℝ) = (n : ℝ) ^ (2 : ℝ) := by
          rw [Nat.cast_mul, ← sq, ← Real.rpow_natCast (n : ℝ) 2]
          norm_num
        rw [hnn]
        have hadd : (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-((A + 4 : ℕ) : ℝ)) =
            (n : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by
          rw [← Real.rpow_add hn_pos]
          congr 1; push_cast; ring
        linarith

/-- **Proposition 1.14 in the Close Regime (`9 * n ≤ 10 * m`)**:
assuming `Prop117Decay`, for every `A : ℕ` there exists `C > 0` such that
`osc3 m n h (syrMeasure n) ≤ C * m^(-A)` whenever `1 ≤ m ≤ n` and `9 * n ≤ 10 * m`. -/
theorem tao_prop_114_close_regime (h117 : Prop117Decay) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ m n : ℕ, 1 ≤ m → (h : m ≤ n) → 9 * n ≤ 10 * m →
        osc3 m n h (syrMeasure n) ≤ C * (m : ℝ) ^ (-(A : ℝ)) := by
  let C_A : ℕ := max 30 (12 * (A + 4))
  have hCA_30 : 30 ≤ C_A := le_max_left _ _
  have hCA_12 : 12 * (A + 4) ≤ C_A := le_max_right _ _
  let A' : ℕ := 3 * C_A ^ 2 + A + 6
  obtain ⟨C', hC'_pos, hhf⟩ := syrCharFun_high_freq_bound h117 A'
  obtain ⟨N₀, hN₀_100, hN₀_bound⟩ := log_le_sqrt_div (3 * ((C_A : ℝ) ^ 2) + (C_A : ℝ) + 4) (by positivity)
  -- Uniform constant covering both `n < N₀` (trivial `osc3 ≤ 2`) and `n ≥ N₀`
  let C_small : ℝ := 2 * ((N₀ : ℝ) ^ A)
  let C_big : ℝ := 2 * (16 + C' * ((25 : ℝ) ^ A'))
  refine ⟨max C_small C_big + 1, by positivity, fun m n hm hmn hclose => ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (le_trans hm hmn)
  by_cases hsmall : n < N₀
  · -- Small `n < N₀`: trivial `osc3 ≤ 2 ≤ C_small * m^(-A)`
    have h2 := osc3_syrMeasure_le_two hmn
    have hm_le : (m : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (le_of_lt (lt_of_le_of_lt hmn hsmall))
    have hpow : (m : ℝ) ^ A ≤ (N₀ : ℝ) ^ A := pow_le_pow_left₀ (le_of_lt hm_pos) hm_le A
    have hmul : (m : ℝ) ^ (-(A : ℝ)) * (m : ℝ) ^ A = 1 := by
      rw [← Real.rpow_natCast (m : ℝ) A, ← Real.rpow_add hm_pos, neg_add_cancel, Real.rpow_zero]
    have h2_le : (2 : ℝ) ≤ C_small * (m : ℝ) ^ (-(A : ℝ)) := by
      dsimp only [C_small]
      have h1 : 2 * (m : ℝ) ^ A ≤ 2 * (N₀ : ℝ) ^ A := by linarith
      have h2' := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.rpow_pos_of_pos hm_pos (-(A : ℝ))))
      calc
        (2 : ℝ) = 2 * ((m : ℝ) ^ (-(A : ℝ)) * (m : ℝ) ^ A) := by rw [hmul, mul_one]
        _ = 2 * (m : ℝ) ^ A * (m : ℝ) ^ (-(A : ℝ)) := by ring
        _ ≤ 2 * (N₀ : ℝ) ^ A * (m : ℝ) ^ (-(A : ℝ)) := h2'
    have hle_max : C_small ≤ max C_small C_big + 1 := by linarith [le_max_left C_small C_big]
    exact le_trans h2 (le_trans h2_le
      (mul_le_mul_of_nonneg_right hle_max (le_of_lt (Real.rpow_pos_of_pos hm_pos _))))
  · -- Large `n ≥ N₀`
    push Not at hsmall
    have hn100 : 100 ≤ n := le_trans hN₀_100 hsmall
    have hlogn_ge4 : (4 : ℝ) ≤ Real.log (n : ℝ) := log_nat_ge_four hn100
    have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
    have hgrowth := hN₀_bound n hsmall
    let P := syrPeriod n
    -- Step 1: Pass from `syrMeasure n` to truncated `μ_trunc Y = (1 - 2^(-P))^n * syrMeasure n Y`
    let α_trunc : ℝ := (1 - (1 : ℝ) / ((2 : ℝ) ^ P)) ^ n
    have hα_ge : (1 / 2 : ℝ) ≤ α_trunc := one_sub_inv_two_pow_syrPeriod_ge_half (by omega)
    let μ_trunc : ZMod (3 ^ n) → ℝ := fun Y =>
      ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin P => syrPrefixMod n t = Y), geomTupleWeight t
    have hμ_eq : ∀ Y : ZMod (3 ^ n), μ_trunc Y = α_trunc * syrMeasure n Y :=
      fun Y => sum_geomTupleWeight_eq_syrMeasure (by omega) le_rfl Y
    have hosc_trunc : osc3 m n hmn (syrMeasure n) ≤ 2 * osc3 m n hmn μ_trunc := by
      have h1 : osc3 m n hmn μ_trunc = α_trunc * osc3 m n hmn (syrMeasure n) := by
        have hfun : μ_trunc = fun Y => α_trunc * syrMeasure n Y := funext hμ_eq
        rw [hfun, osc3_smul, abs_of_nonneg (by linarith)]
      have hnn := osc3_nonneg hmn (syrMeasure n)
      nlinarith
    -- Step 2: Good event `E` on `Fin n → Fin P` and Chernoff union bound on `¬ E`
    let goodSlice (t : Fin n → Fin P) (i j : ℕ) : Prop :=
      |((tupleSliceSum t i j : ℕ) : ℝ) - 2 * ((j - i : ℕ) : ℝ)| ≤
        (C_A : ℝ) * (Real.sqrt (((j - i : ℕ) : ℝ) * Real.log (n : ℝ)) + Real.log (n : ℝ))
    let E (t : Fin n → Fin P) : Prop :=
      ∀ i j : ℕ, i < j → j ≤ n → goodSlice t i j
    have hnotE_bound :
        ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin P => ¬ E t), geomTupleWeight t ≤
          4 * (n : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) :=
      goodEvent_compl_weight_le hCA_12 hn100
    -- Step 3: Stopping time `T` and decomposition into `(k, l)` slices
    let T : ℝ := (n : ℝ) * (Real.log 3 / Real.log 2) - 3 * ((C_A : ℝ) ^ 2) * Real.log (n : ℝ)
    let Kmax : ℕ := 17 * n / 20
    have hT_pos : (0 : ℝ) < T := by
      have h32 := log_three_div_log_two_gt
      have h3CA : 3 * ((C_A : ℝ) ^ 2) * Real.log (n : ℝ) ≤ (n : ℝ) / 100 := by
        have h1 := hgrowth.1
        nlinarith
      dsimp only [T]
      nlinarith
    let B_k (k : ℕ) (t : Fin n → Fin P) : Prop :=
      ((tupleSliceSum t 0 k : ℕ) : ℝ) ≤ T ∧ T < ((tupleSliceSum t 0 (k + 1) : ℕ) : ℝ)
    -- Every `t` satisfying `E t` has a UNIQUE `k ≤ Kmax` with `B_k k t`
    have hBk_disj : ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → ∀ t : Fin n → Fin P, ¬ (B_k k₁ t ∧ B_k k₂ t) := by
      intro k₁ k₂ hne t ⟨h1, h2⟩
      have hmono : ∀ a b : ℕ, a ≤ b → tupleSliceSum t 0 a ≤ tupleSliceSum t 0 b := by
        intro a b hab
        unfold tupleSliceSum
        apply Finset.sum_le_sum_of_subset
        intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ((tupleSliceSum t 0 (k₁ + 1) : ℕ) : ℝ) ≤ ((tupleSliceSum t 0 k₂ : ℕ) : ℝ) := by
          exact_mod_cast hmono (k₁ + 1) k₂ (by omega)
        linarith [h1.2, h2.1]
      · have hle : ((tupleSliceSum t 0 (k₂ + 1) : ℕ) : ℝ) ≤ ((tupleSliceSum t 0 k₁ : ℕ) : ℝ) := by
          exact_mod_cast hmono (k₂ + 1) k₁ (by omega)
        linarith [h2.2, h1.1]
    have hE_has_k : ∀ t : Fin n → Fin P, E t → ∃ k ∈ Finset.range (Kmax + 1), B_k k t := by
      intro t hEt
      have hCA_le : (C_A : ℝ) ≤ 3 * ((C_A : ℝ) ^ 2) + (C_A : ℝ) + 4 := by
        linarith [show (0 : ℝ) ≤ 3 * ((C_A : ℝ) ^ 2) + 4 by positivity]
      have hCA_log : (C_A : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) / 100 :=
        le_trans (mul_le_mul_of_nonneg_right hCA_le (le_of_lt hlogn_pos)) hgrowth.1
      have hCA_sqrt : (C_A : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) / 100 :=
        le_trans (mul_le_mul_of_nonneg_right hCA_le (Real.sqrt_nonneg _)) hgrowth.2
      have hT_lt_85 : T < (8 / 5 : ℝ) * (n : ℝ) := by
        have h85 := mul_lt_mul_of_pos_left log_three_div_log_two_lt hn_pos
        have hnn : 0 ≤ 3 * ((C_A : ℝ) ^ 2) * Real.log (n : ℝ) := by positivity
        dsimp only [T]
        linarith
      have hTn : T < ((tupleSliceSum t 0 n : ℕ) : ℝ) := by
        have hgn := hEt 0 n (by omega) le_rfl
        simp only [goodSlice, Nat.sub_zero] at hgn
        have hlo := (abs_le.mp hgn).1
        linarith
      have hex : ∃ j : ℕ, T < ((tupleSliceSum t 0 j : ℕ) : ℝ) := ⟨n, hTn⟩
      let j₀ := Nat.find hex
      have hj₀_spec : T < ((tupleSliceSum t 0 j₀ : ℕ) : ℝ) := Nat.find_spec hex
      have hj₀_pos : 1 ≤ j₀ := by
        by_contra h0
        have hj0 : j₀ = 0 := by omega
        rw [hj0, tupleSliceSum_zero_zero] at hj₀_spec
        simp only [Nat.cast_zero] at hj₀_spec
        linarith
      let k := j₀ - 1
      have hk_succ : k + 1 = j₀ := Nat.sub_add_cancel hj₀_pos
      have hk_leT : ((tupleSliceSum t 0 k : ℕ) : ℝ) ≤ T := by
        have hnot := Nat.find_min hex (show k < j₀ by omega)
        linarith
      have hk_le_n : k ≤ n := by
        have hle_j0 : j₀ ≤ n := Nat.find_min' hex hTn
        omega
      have hk_le_Kmax : k ≤ Kmax := by
        by_cases hk0 : k = 0
        · omega
        · have hgk := hEt 0 k (by omega) hk_le_n
          simp only [goodSlice, Nat.sub_zero] at hgk
          have hlo := (abs_le.mp hgk).1
          have hsq_k : Real.sqrt ((k : ℝ) * Real.log (n : ℝ)) ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast hk_le_n) (le_of_lt hlogn_pos))
          have hsq_le : (C_A : ℝ) * Real.sqrt ((k : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) / 100 :=
            le_trans (mul_le_mul_of_nonneg_left hsq_k (Nat.cast_nonneg C_A)) hCA_sqrt
          have h2k : 2 * (k : ℝ) ≤ (17 / 10 : ℝ) * (n : ℝ) := by linarith
          have h20k : 20 * k ≤ 17 * n := by
            have hR : (20 * k : ℝ) ≤ (17 * n : ℝ) := by linarith
            exact_mod_cast hR
          dsimp only [Kmax]
          omega
      refine ⟨k, Finset.mem_range.mpr (by omega), hk_leT, ?_⟩
      rwa [hk_succ]
    -- Step 4: Enlarge `E` to prefix-only `E_k` and decompose `osc3 m n hmn μ_trunc`
    let E_k (k : ℕ) (t : Fin n → Fin P) : Prop :=
      ∀ i j : ℕ, i < j → j ≤ k + 1 → goodSlice t i j
    let μ_EkBk (k : ℕ) (Y : ZMod (3 ^ n)) : ℝ :=
      ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin P => syrPrefixMod n t = Y ∧ E_k k t ∧ B_k k t),
        geomTupleWeight t
    have hosc_decomp :
        osc3 m n hmn μ_trunc ≤
          (∑ k ∈ Finset.range (Kmax + 1), osc3 m n hmn (μ_EkBk k)) +
            16 * (n : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by
      let μ_E : ZMod (3 ^ n) → ℝ := fun Y =>
        ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin P => syrPrefixMod n t = Y ∧ E t),
          geomTupleWeight t
      let μ_notE : ZMod (3 ^ n) → ℝ := fun Y =>
        ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin P => syrPrefixMod n t = Y ∧ ¬ E t),
          geomTupleWeight t
      have hsplit_E : μ_trunc = fun Y => μ_E Y + μ_notE Y := by
        funext Y
        dsimp only [μ_trunc, μ_E, μ_notE]
        have h1 := (Finset.sum_filter_add_sum_filter_not
          (Finset.univ.filter (fun t : Fin n → Fin P => syrPrefixMod n t = Y)) E geomTupleWeight).symm
        rw [Finset.filter_filter, Finset.filter_filter] at h1
        exact h1
      have hosc_notE : osc3 m n hmn μ_notE ≤ 8 * (n : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by
        refine le_trans (osc3_le_two_mul_l1 hmn μ_notE) ?_
        have hl1 : ∑ Y : ZMod (3 ^ n), |μ_notE Y| =
            ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin P => ¬ E t), geomTupleWeight t := by
          have habs : ∀ Y : ZMod (3 ^ n), |μ_notE Y| = μ_notE Y :=
            fun Y => abs_of_nonneg (Finset.sum_nonneg (fun t _ => geomTupleWeight_nonneg t))
          simp_rw [habs]
          dsimp only [μ_notE]
          rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod (3 ^ n))))
            (g := syrPrefixMod n) (fun _ _ => Finset.mem_univ _)]
          apply Finset.sum_congr rfl; intro Y _
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        rw [hl1]
        linarith
      -- Express `μ_E` as `∑ k ∈ range (Kmax + 1), μ_EBk k`, and bound `μ_EkBk - μ_EBk`
      let μ_EBk (k : ℕ) (Y : ZMod (3 ^ n)) : ℝ :=
        ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin P => syrPrefixMod n t = Y ∧ E t ∧ B_k k t),
          geomTupleWeight t
      let μ_diff (Y : ZMod (3 ^ n)) : ℝ :=
        ∑ k ∈ Finset.range (Kmax + 1), (μ_EkBk k Y - μ_EBk k Y)
      have hμ_E_sum : ∀ Y : ZMod (3 ^ n), μ_E Y = ∑ k ∈ Finset.range (Kmax + 1), μ_EBk k Y := by
        intro Y
        dsimp only [μ_E, μ_EBk]
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
          constructor
          · rintro ⟨hY, hEt⟩
            obtain ⟨k, hk, hBk⟩ := hE_has_k t hEt
            exact ⟨k, hk, hY, hEt, hBk⟩
          · rintro ⟨_, _, hY, hEt, _⟩
            exact ⟨hY, hEt⟩
        · intro k₁ _ k₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro t ht1 ht2
          exact hBk_disj k₁ k₂ hne t
            ⟨(Finset.mem_filter.mp ht1).2.2.2, (Finset.mem_filter.mp ht2).2.2.2⟩
      have hμ_E_rew : μ_E = fun Y => (∑ k ∈ Finset.range (Kmax + 1), μ_EkBk k Y) - μ_diff Y := by
        funext Y
        dsimp only [μ_diff]
        rw [Finset.sum_sub_distrib, ← hμ_E_sum Y]
        ring
      have hosc_diff : osc3 m n hmn μ_diff ≤ 8 * (n : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by
        refine le_trans (osc3_le_two_mul_l1 hmn μ_diff) ?_
        have hdiff_eq : ∀ k ∈ Finset.range (Kmax + 1), ∀ Y : ZMod (3 ^ n),
            μ_EkBk k Y - μ_EBk k Y =
              ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin P =>
                  syrPrefixMod n t = Y ∧ E_k k t ∧ ¬ E t ∧ B_k k t),
                geomTupleWeight t := by
          intro k hk Y
          have hk_lt : k + 1 ≤ n := by
            have : k ≤ Kmax := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            dsimp only [Kmax] at this; omega
          have himp : ∀ t : Fin n → Fin P, E t → E_k k t :=
            fun t hEt i j hij hjk => hEt i j hij (le_trans hjk hk_lt)
          dsimp only [μ_EkBk, μ_EBk]
          have h1 := (Finset.sum_filter_add_sum_filter_not
            (Finset.univ.filter (fun t : Fin n → Fin P => syrPrefixMod n t = Y ∧ E_k k t ∧ B_k k t))
            E geomTupleWeight).symm
          rw [Finset.filter_filter, Finset.filter_filter] at h1
          have hleft :
              ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin P => (syrPrefixMod n t = Y ∧ E_k k t ∧ B_k k t) ∧ E t),
                geomTupleWeight t =
              ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin P => syrPrefixMod n t = Y ∧ E t ∧ B_k k t),
                geomTupleWeight t := by
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨⟨hY, _, hBk⟩, hEt⟩ => ⟨hY, hEt, hBk⟩, fun ⟨hY, hEt, hBk⟩ => ⟨⟨hY, himp t hEt, hBk⟩, hEt⟩⟩
          have hright :
              ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin P => (syrPrefixMod n t = Y ∧ E_k k t ∧ B_k k t) ∧ ¬ E t),
                geomTupleWeight t =
              ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin P => syrPrefixMod n t = Y ∧ E_k k t ∧ ¬ E t ∧ B_k k t),
                geomTupleWeight t := by
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
          linarith
        have hdiff_nn : ∀ Y : ZMod (3 ^ n), 0 ≤ μ_diff Y := by
          intro Y
          dsimp only [μ_diff]
          apply Finset.sum_nonneg; intro k hk
          rw [hdiff_eq k hk Y]
          exact Finset.sum_nonneg (fun t _ => geomTupleWeight_nonneg t)
        have hl1_le : ∑ Y : ZMod (3 ^ n), |μ_diff Y| ≤
            ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin P => ¬ E t), geomTupleWeight t := by
          have habs : ∑ Y : ZMod (3 ^ n), |μ_diff Y| = ∑ Y : ZMod (3 ^ n), μ_diff Y :=
            Finset.sum_congr rfl (fun Y _ => abs_of_nonneg (hdiff_nn Y))
          rw [habs]
          dsimp only [μ_diff]
          rw [Finset.sum_comm]
          have hsum_k : ∀ k ∈ Finset.range (Kmax + 1),
              ∑ Y : ZMod (3 ^ n), (μ_EkBk k Y - μ_EBk k Y) ≤
                ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin P => ¬ E t ∧ B_k k t), geomTupleWeight t := by
            intro k hk
            simp_rw [hdiff_eq k hk]
            have hfib :
                ∑ Y : ZMod (3 ^ n),
                  ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin P =>
                      syrPrefixMod n t = Y ∧ E_k k t ∧ ¬ E t ∧ B_k k t),
                    geomTupleWeight t =
                ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin P => E_k k t ∧ ¬ E t ∧ B_k k t),
                  geomTupleWeight t := by
              rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod (3 ^ n))))
                (g := syrPrefixMod n) (fun _ _ => Finset.mem_univ _)]
              apply Finset.sum_congr rfl; intro Y _
              refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
            rw [hfib]
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact ht.2
            · intro t _ _; exact geomTupleWeight_nonneg t
          refine le_trans (Finset.sum_le_sum hsum_k) ?_
          rw [← Finset.sum_biUnion]
          · apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro t ht
              rw [Finset.mem_biUnion] at ht
              rcases ht with ⟨_, _, ht'⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht').2.1⟩
            · intro t _ _; exact geomTupleWeight_nonneg t
          · intro k₁ _ k₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro t ht1 ht2
            exact hBk_disj k₁ k₂ hne t
              ⟨(Finset.mem_filter.mp ht1).2.2, (Finset.mem_filter.mp ht2).2.2⟩
        linarith
      have h1 : osc3 m n hmn μ_trunc ≤ osc3 m n hmn μ_E + osc3 m n hmn μ_notE := by
        rw [hsplit_E]; exact osc3_add_le hmn μ_E μ_notE
      have h2 : osc3 m n hmn μ_E ≤
          osc3 m n hmn (fun Y => ∑ k ∈ Finset.range (Kmax + 1), μ_EkBk k Y) + osc3 m n hmn μ_diff := by
        rw [hμ_E_rew]; exact osc3_sub_le hmn _ _
      have h3 := osc3_sum_le (Finset.range (Kmax + 1)) hmn μ_EkBk
      linarith
    -- Step 5: Bound each `osc3 m n hmn (μ_EkBk k)` via `l`-slicing + `single_kl_osc3_le`
    have hEkBk_bound : ∀ k ∈ Finset.range (Kmax + 1),
        osc3 m n hmn (μ_EkBk k) ≤ C' * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-((A + 1 : ℕ) : ℝ)) := by
      intro k hk_mem
      have hk_le : k ≤ Kmax := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
      have hk_lt_n : k + 1 < n := by dsimp only [Kmax] at hk_le; omega
      have hnm_k_lt : n - m + (k + 1) < n := by dsimp only [Kmax] at hk_le; omega
      have hd_ge_n25 : n ≤ 25 * (n - (k + 1) - (n - m)) := by dsimp only [Kmax] at hk_le; omega
      let L0 : ℕ := ⌊T⌋₊
      have hl_range : ∀ t : Fin n → Fin P, E_k k t → B_k k t →
          tupleSliceSum t 0 (k + 1) ∈ Finset.Icc (L0 + 1) (L0 + n) := by
        intro t hEk hBk
        have hstep_good := hEk k (k + 1) (Nat.lt_succ_self k) le_rfl
        simp only [goodSlice, Nat.add_sub_cancel_left] at hstep_good
        have hhi := (abs_le.mp hstep_good).2
        have hadd : tupleSliceSum t 0 (k + 1) = tupleSliceSum t 0 k + tupleSliceSum t k (k + 1) :=
          (tupleSliceSum_add t (Nat.zero_le k) (Nat.le_succ k)).symm
        have hstep_le : ((tupleSliceSum t k (k + 1) : ℕ) : ℝ) ≤
            2 + 2 * (C_A : ℝ) * Real.log (n : ℝ) := by
          have hsq : Real.sqrt (1 * Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
            rw [one_mul]
            calc
              Real.sqrt (Real.log (n : ℝ)) ≤ Real.sqrt ((Real.log (n : ℝ)) ^ 2) :=
                Real.sqrt_le_sqrt (by nlinarith only [hlogn_ge4])
              _ = Real.log (n : ℝ) := Real.sqrt_sq (le_of_lt hlogn_pos)
          have hCA_nn : (0 : ℝ) ≤ (C_A : ℝ) := Nat.cast_nonneg C_A
          push_cast at hhi hsq
          nlinarith only [hhi, hsq, hCA_nn]
        have hl_gt_L0 : L0 + 1 ≤ tupleSliceSum t 0 (k + 1) := by
          have hL0_le : (L0 : ℝ) ≤ T := Nat.floor_le (le_of_lt hT_pos)
          have hlt : (L0 : ℝ) < ((tupleSliceSum t 0 (k + 1) : ℕ) : ℝ) := lt_of_le_of_lt hL0_le hBk.2
          have hlt_nat : L0 < tupleSliceSum t 0 (k + 1) := by exact_mod_cast hlt
          omega
        have hl_le_L0n : tupleSliceSum t 0 (k + 1) ≤ L0 + n := by
          have hL0_gt : T - 1 < (L0 : ℝ) := Nat.sub_one_lt_floor T
          have hsmall_n : (2 : ℝ) + 2 * (C_A : ℝ) * Real.log (n : ℝ) + 1 ≤ (n : ℝ) := by
            have hCA_R : (30 : ℝ) ≤ (C_A : ℝ) := by exact_mod_cast hCA_30
            have hCA_le : 2 * (C_A : ℝ) ≤ 3 * ((C_A : ℝ) ^ 2) + (C_A : ℝ) + 4 := by
              nlinarith only [hCA_R]
            have h2 : 2 * (C_A : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) / 100 :=
              le_trans (mul_le_mul_of_nonneg_right hCA_le (le_of_lt hlogn_pos)) hgrowth.1
            have hnR : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
            linarith
          have hcast_add : ((tupleSliceSum t 0 (k + 1) : ℕ) : ℝ) =
              ((tupleSliceSum t 0 k : ℕ) : ℝ) + ((tupleSliceSum t k (k + 1) : ℕ) : ℝ) := by
            exact_mod_cast hadd
          have hle_R : ((tupleSliceSum t 0 (k + 1) : ℕ) : ℝ) ≤ ((L0 + n : ℕ) : ℝ) := by
            push_cast; linarith [hBk.1]
          exact_mod_cast hle_R
        exact Finset.mem_Icc.mpr ⟨hl_gt_L0, hl_le_L0n⟩
      let goodPre (l : ℕ) (t_pre : Fin (k + 1) → Fin P) : Prop :=
        (∀ i j : ℕ, i < j → j ≤ k + 1 →
          |((tupleSliceSum t_pre i j : ℕ) : ℝ) - 2 * ((j - i : ℕ) : ℝ)| ≤
            (C_A : ℝ) * (Real.sqrt (((j - i : ℕ) : ℝ) * Real.log (n : ℝ)) + Real.log (n : ℝ))) ∧
        ((tupleSliceSum t_pre 0 k : ℕ) : ℝ) ≤ T ∧
        T < ((tupleSliceSum t_pre 0 (k + 1) : ℕ) : ℝ) ∧
        tupleSliceSum t_pre 0 (k + 1) = l
      let g_kl (l : ℕ) (Y : ZMod (3 ^ n)) : ℝ :=
        ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin P =>
            syrPrefixMod n t = Y ∧ goodPre l (fun i => t ⟨i.val, by omega⟩)),
          geomTupleWeight t
      have hslice_pre : ∀ (t : Fin n → Fin P) (i j : ℕ), j ≤ k + 1 →
          tupleSliceSum (fun r : Fin (k + 1) => t ⟨r.val, by omega⟩) i j = tupleSliceSum t i j := by
        intro t i j hj
        unfold tupleSliceSum
        refine Finset.sum_bij (fun (r : Fin (k + 1)) _ => (⟨r.val, by omega⟩ : Fin n)) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          exact ⟨by omega, by omega⟩
        · intro a _ b _ hab; exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) hab)
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact ⟨⟨r.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
            by apply Fin.ext; rfl⟩
      have hμ_l_sum : μ_EkBk k = fun Y => ∑ l ∈ Finset.Icc (L0 + 1) (L0 + n), g_kl l Y := by
        funext Y
        dsimp only [μ_EkBk, g_kl]
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
          constructor
          · rintro ⟨hY, hEk, hBk⟩
            refine ⟨tupleSliceSum t 0 (k + 1), hl_range t hEk hBk, hY, ?_⟩
            refine ⟨fun i j hij hjk => ?_, ?_, ?_, ?_⟩
            · rw [hslice_pre t i j hjk]; exact hEk i j hij hjk
            · rw [hslice_pre t 0 k (Nat.le_succ k)]; exact hBk.1
            · rw [hslice_pre t 0 (k + 1) le_rfl]; exact hBk.2
            · exact hslice_pre t 0 (k + 1) le_rfl
          · rintro ⟨l, _, hY, hgp, hBk1, hBk2, _⟩
            refine ⟨hY, fun i j hij hjk => ?_, ?_, ?_⟩
            · have := hgp i j hij hjk; rwa [hslice_pre t i j hjk] at this
            · rwa [hslice_pre t 0 k (Nat.le_succ k)] at hBk1
            · rwa [hslice_pre t 0 (k + 1) le_rfl] at hBk2
        · intro l₁ _ l₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro t ht1 ht2
          have h1 := (Finset.mem_filter.mp ht1).2.2.2.2.2
          have h2 := (Finset.mem_filter.mp ht2).2.2.2.2.2
          exact hne (h1.symm.trans h2)
      have hg_kl_bound : ∀ l ∈ Finset.Icc (L0 + 1) (L0 + n),
          osc3 m n hmn (g_kl l) ≤ C' * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) :=
        fun l _ => single_kl_osc3_le hC'_pos hCA_30 rfl hm hmn hn100 hk_lt_n hnm_k_lt hd_ge_n25
          (fun ξ hndvd => hhf hm hmn hnm_k_lt ξ hndvd)
      rw [hμ_l_sum]
      refine le_trans (osc3_sum_le (Finset.Icc (L0 + 1) (L0 + n)) hmn g_kl) ?_
      refine le_trans (Finset.sum_le_sum hg_kl_bound) ?_
      rw [Finset.sum_const, Nat.card_Icc]
      have hcard : L0 + n + 1 - (L0 + 1) = n := by omega
      rw [hcard, nsmul_eq_mul]
      have hmul : (n : ℝ) * (n : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) = (n : ℝ) ^ (-((A + 1 : ℕ) : ℝ)) := by
        rw [show (n : ℝ) * (n : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) =
              (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) by rw [Real.rpow_one],
          ← Real.rpow_add hn_pos]
        congr 1; push_cast; ring
      apply le_of_eq
      calc
        (n : ℝ) * (C' * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-((A + 2 : ℕ) : ℝ)))
            = C' * ((25 : ℝ) ^ A') * ((n : ℝ) * (n : ℝ) ^ (-((A + 2 : ℕ) : ℝ))) := by ring
        _ = C' * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-((A + 1 : ℕ) : ℝ)) := by rw [hmul]
    -- Step 6: Sum over `k ∈ Finset.range (Kmax + 1)` (`card ≤ n`) and combine!
    have hsum_k :
        ∑ k ∈ Finset.range (Kmax + 1), osc3 m n hmn (μ_EkBk k) ≤
          C' * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-(A : ℝ)) := by
      refine le_trans (Finset.sum_le_sum hEkBk_bound) ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hK_le_n : ((Kmax + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        have : Kmax + 1 ≤ n := by dsimp only [Kmax]; omega
        exact_mod_cast this
      have hmul : (n : ℝ) * (n : ℝ) ^ (-((A + 1 : ℕ) : ℝ)) = (n : ℝ) ^ (-(A : ℝ)) := by
        rw [show (n : ℝ) * (n : ℝ) ^ (-((A + 1 : ℕ) : ℝ)) =
              (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-((A + 1 : ℕ) : ℝ)) by rw [Real.rpow_one],
          ← Real.rpow_add hn_pos]
        congr 1; push_cast; ring
      calc
        ((Kmax + 1 : ℕ) : ℝ) * (C' * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-((A + 1 : ℕ) : ℝ)))
            ≤ (n : ℝ) * (C' * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-((A + 1 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_right hK_le_n (by positivity)
        _ = C' * ((25 : ℝ) ^ A') * ((n : ℝ) * (n : ℝ) ^ (-((A + 1 : ℕ) : ℝ))) := by ring
        _ = C' * ((25 : ℝ) ^ A') * (n : ℝ) ^ (-(A : ℝ)) := by rw [hmul]
    have hn_le_n : (n : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) ≤ (n : ℝ) ^ (-(A : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by push_cast; linarith)
    have hn_le_m : (n : ℝ) ^ (-(A : ℝ)) ≤ (m : ℝ) ^ (-(A : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hm_pos (by exact_mod_cast hmn) (by linarith [Nat.cast_nonneg (α := ℝ) A])
    have hfin : osc3 m n hmn (syrMeasure n) ≤ C_big * (n : ℝ) ^ (-(A : ℝ)) := by
      dsimp only [C_big]
      linarith
    have hle_max : C_big ≤ max C_small C_big + 1 := by linarith [le_max_right C_small C_big]
    calc
      osc3 m n hmn (syrMeasure n) ≤ C_big * (n : ℝ) ^ (-(A : ℝ)) := hfin
      _ ≤ C_big * (m : ℝ) ^ (-(A : ℝ)) := mul_le_mul_of_nonneg_left hn_le_m (by positivity)
      _ ≤ (max C_small C_big + 1) * (m : ℝ) ^ (-(A : ℝ)) :=
            mul_le_mul_of_nonneg_right hle_max (by positivity)

/-- **Tao (2019), Proposition 1.14 (Master Fine-Scale Mixing Theorem from Proposition 1.17)**:
assuming superpolynomial Fourier decay `Prop117Decay`, the `3`-adic Syracuse measure
`syrMeasure n` satisfies superpolynomial fine-scale mixing `Prop114Decay` for ALL `1 ≤ m ≤ n`. -/
theorem tao_prop_114_of_prop117 (h117 : Prop117Decay) : Prop114Decay := by
  intro A
  cases A with
  | zero =>
    refine ⟨2, by norm_num, fun m n hm hmn => ?_⟩
    simpa using osc3_syrMeasure_le_two hmn
  | succ A' =>
    set A := A' + 1
    have hA_pos : 1 ≤ A := Nat.succ_pos A'
    obtain ⟨C₀, hC₀_pos, hclose⟩ := tao_prop_114_close_regime h117 A
    let r : ℝ := (18 / 19 : ℝ) ^ A
    have hr_lt1 : r < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have hr_pos : 0 < r := pow_pos (by norm_num) A
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt1
    let C₁ : ℝ := C₀ / (1 - r)
    have hC₁_pos : 0 < C₁ := div_pos hC₀_pos h1r_pos
    have hC₀_le_C₁ : C₀ ≤ C₁ := by
      dsimp only [C₁]
      rw [le_div_iff₀ h1r_pos]
      nlinarith
    -- Geometric telescoping by strong induction on `d = n - m` for all `18 ≤ m ≤ n`
    have hge18 : ∀ (d m n : ℕ), n - m = d → 18 ≤ m → (h : m ≤ n) →
        osc3 m n h (syrMeasure n) ≤ C₁ * (m : ℝ) ^ (-(A : ℝ)) := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro m n hd hm18 hmn
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        by_cases hcl : 9 * n ≤ 10 * m
        · exact le_trans (hclose m n (by omega) hmn hcl)
            (mul_le_mul_of_nonneg_right hC₀_le_C₁ (by positivity))
        · let k : ℕ := 10 * m / 9
          have hmk : m ≤ k := by dsimp only [k]; omega
          have hm_lt_k : m < k := by dsimp only [k]; omega
          have hkn : k ≤ n := by dsimp only [k]; omega
          have h9k : 9 * k ≤ 10 * m := by dsimp only [k]; omega
          have h19m : 19 * m ≤ 18 * k := by dsimp only [k]; omega
          have htele := osc3_syrMeasure_telescope hmk hkn
          have hstep1 := hclose m k (by omega) hmk h9k
          have hstep2 := ih (n - k) (by omega) k n rfl (by omega) hkn
          have hk_pow : (k : ℝ) ^ (-(A : ℝ)) ≤ r * (m : ℝ) ^ (-(A : ℝ)) := by
            have hk_ge : (19 / 18 : ℝ) * (m : ℝ) ≤ (k : ℝ) := by
              have hR : (19 * m : ℝ) ≤ (18 * k : ℝ) := by exact_mod_cast h19m
              linarith
            have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hk_ge
              (by linarith [Nat.cast_nonneg (α := ℝ) A] : -(A : ℝ) ≤ 0)
            have hrew : ((19 / 18 : ℝ) * (m : ℝ)) ^ (-(A : ℝ)) = r * (m : ℝ) ^ (-(A : ℝ)) := by
              rw [Real.mul_rpow (by norm_num) (le_of_lt hm_pos), Real.rpow_neg (by norm_num),
                Real.rpow_natCast, ← inv_pow, inv_div]
            rwa [hrew] at h1
          have hcomb : C₀ + C₁ * r = C₁ := by
            dsimp only [C₁]
            field_simp [ne_of_gt h1r_pos]
            ring
          calc
            osc3 m n hmn (syrMeasure n)
                ≤ osc3 k n hkn (syrMeasure n) + osc3 m k hmk (syrMeasure k) := htele
            _ ≤ C₁ * (k : ℝ) ^ (-(A : ℝ)) + C₀ * (m : ℝ) ^ (-(A : ℝ)) := add_le_add hstep2 hstep1
            _ ≤ C₁ * (r * (m : ℝ) ^ (-(A : ℝ))) + C₀ * (m : ℝ) ^ (-(A : ℝ)) :=
                  add_le_add (mul_le_mul_of_nonneg_left hk_pow (le_of_lt hC₁_pos)) le_rfl
            _ = (C₀ + C₁ * r) * (m : ℝ) ^ (-(A : ℝ)) := by ring
            _ = C₁ * (m : ℝ) ^ (-(A : ℝ)) := by rw [hcomb]
    -- Cover the remaining base `1 ≤ m < 18`
    let C_all : ℝ := 2 * ((18 : ℝ) ^ A) + C₁
    refine ⟨C_all, by positivity, fun m n hm hmn => ?_⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    by_cases hm18 : 18 ≤ m
    · exact le_trans (hge18 (n - m) m n rfl hm18 hmn)
        (mul_le_mul_of_nonneg_right (by dsimp only [C_all]; linarith [show (0 : ℝ) ≤ 2 * ((18 : ℝ) ^ A) by positivity])
          (by positivity))
    · have hm_lt18 : m ≤ 18 := by omega
      have h18_pow : (2 : ℝ) ≤ 2 * ((18 : ℝ) ^ A) * (m : ℝ) ^ (-(A : ℝ)) := by
        have hm_le : (m : ℝ) ≤ 18 := by exact_mod_cast hm_lt18
        have hpow : (m : ℝ) ^ A ≤ (18 : ℝ) ^ A := pow_le_pow_left₀ (le_of_lt hm_pos) hm_le A
        have hmul : (m : ℝ) ^ (-(A : ℝ)) * (m : ℝ) ^ A = 1 := by
          rw [← Real.rpow_natCast (m : ℝ) A, ← Real.rpow_add hm_pos, neg_add_cancel, Real.rpow_zero]
        have h1 : 2 * (m : ℝ) ^ A ≤ 2 * (18 : ℝ) ^ A := by linarith
        have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.rpow_pos_of_pos hm_pos (-(A : ℝ))))
        calc
          (2 : ℝ) = 2 * ((m : ℝ) ^ (-(A : ℝ)) * (m : ℝ) ^ A) := by rw [hmul, mul_one]
          _ = 2 * (m : ℝ) ^ A * (m : ℝ) ^ (-(A : ℝ)) := by ring
          _ ≤ 2 * (18 : ℝ) ^ A * (m : ℝ) ^ (-(A : ℝ)) := h2
      by_cases hn18 : n < 18
      · have h2 := osc3_syrMeasure_le_two hmn
        have hle_all : 2 * ((18 : ℝ) ^ A) ≤ C_all := by dsimp only [C_all]; linarith
        exact le_trans h2 (le_trans h18_pow (mul_le_mul_of_nonneg_right hle_all (by positivity)))
      · have h18_le_n : 18 ≤ n := by omega
        have htele := osc3_syrMeasure_telescope hm_lt18 h18_le_n
        have hpart1 := osc3_syrMeasure_le_two hm_lt18
        have hpart2 := hge18 (n - 18) 18 n rfl le_rfl h18_le_n
        have h18_mono : (18 : ℝ) ^ (-(A : ℝ)) ≤ (m : ℝ) ^ (-(A : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hm_pos (by exact_mod_cast hm_lt18)
            (by linarith [Nat.cast_nonneg (α := ℝ) A])
        have hpart2' : osc3 18 n h18_le_n (syrMeasure n) ≤ C₁ * (m : ℝ) ^ (-(A : ℝ)) :=
          le_trans hpart2 (mul_le_mul_of_nonneg_left h18_mono (le_of_lt hC₁_pos))
        dsimp only [C_all]
        linarith

end Prop114Proof

end
