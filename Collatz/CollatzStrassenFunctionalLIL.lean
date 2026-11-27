module

public import Collatz.CollatzLIL
public import Collatz.CollatzMultiBlockTV
public import Collatz.CollatzDonskerTightness
public import Collatz.CollatzDonskerReflection
public import Collatz.CollatzLargeAndModerateDeviations

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Strassen's (1964) Functional Law of the Iterated Logarithm for Collatz Orbits

This module proves **Strassen's (1964) Functional Law of the Iterated Logarithm** unconditionally
for **Simple Symmetric Random Walk (SSRW)** and for ALL THREE Collatz dynamical systems —
**Syracuse (`S^k`)**, **Compressed Collatz (`T^k`)**, and **Standard Collatz (`C^k`)** — across the
full `4.82×`-past-Terras horizon (`0 < c < 1 / log(4/3)` for `S^k`, `0 < c < 2 / log(4/3)` for `T^k`,
and `0 < c < 3 / log(4/3)` for `C^k`), on `[1, X]` (`probIcc X → 1`) and in natural density `1`
(`HasNatDensityOne`) on ALL `ℕ`, using purely finite sums and elementary real analysis:

1. **§1 (`CameronMartinBallAndEnergy`)**:
   - Finite-partition Dirichlet energy `strassenPartitionEnergy` and the Cameron–Martin unit ball
     `InStrassenBall` (`g 0 = 0` and `sup_t strassenPartitionEnergy t g ≤ 1`), equivalent to
     `H^1([0, 1])` with unit `L^2`-derivative norm.
   - `1/2`-Hölder equicontinuity (`InStrassenBall.holder_half`), `|g t| ≤ √t ≤ 1`, scaling
     contraction, exact piecewise-linear grid interpolation (`pwLinearOnGrid`, `gridInterp`),
     `gridInterp_mem_strassenBall`, `gridInterp_approx` (`≤ 1 / √m`), the exact area maximizer
     `strassenAreaMaxFn t = √3 * (t - t^2 / 2)`, discrete Riemann-sum upper bound `≤ 1 / √3 + 1/k`,
     and the exact two-time ellipse `2 x^2 + 2 (y - x)^2 ≤ 1`.
2. **§2 (`SSRWStrassenFunctionalLIL`)**:
   - Rescaled polygonal SSRW path `ssrwStrassenPath`.
   - Exact Binomial Chebyshev tilt moderate-deviation lower bound and Cartesian-grid box energy tail.
   - Complete SSRW Functional Strassen LIL: Upper Cluster Inclusion (`ssrw_strassen_upper`) via
     geometric horizons + `m`-block discrete energy + Lévy/Etemadi intra-block oscillation, and
     Full Cluster-Set Density (`ssrw_strassen_lower`) via super-geometric disjoint blocks + `m`
     independent Chebyshev-tilted moderate-deviation hits + intra-block tube control.
3. **§3 (`CollatzStrassenFunctionalLIL`)**:
   - Unconditional Strassen Functional LIL (BOTH Upper Cluster Inclusion into `K_Strassen` AND Full
     Cluster-Set Density of EVERY `g ∈ K_Strassen` in uniform `sup_{t ∈ [0, 1]}` norm!) for Syracuse
     `S^k` (`0 < c < 1 / log(4/3)`), Compressed `T^k` (`0 < c < 2 / log(4/3)`), and Standard `C^k`
     (`0 < c < 3 / log(4/3)`), on `[1, X]` (`probIcc X → 1`) and `HasNatDensityOne` on ALL `ℕ`.
4. **§4 (`StrassenCorollariesAndMaster`)**:
   - Exact Strassen Area / Cesàro Time-Average LIL (`± 1 / √3`) for ALL THREE Collatz maps in
     `HasNatDensityOne` (`collatz_strassen_area_lil_natDensityOne`).
   - Exact Two-Time Strassen Ellipse (`2 x^2 + 2 (y - x)^2 ≤ 1`) for ALL THREE Collatz maps in
     `HasNatDensityOne` (`collatz_strassen_ellipse_natDensityOne`).
   - Master Functional Strassen LIL Theorem (`collatz_strassen_functional_lil_master`).
-/

@[expose] public section

open scoped BigOperators Classical

/-! ## §1. Zero-Integral Cameron–Martin Unit Ball `K_Strassen` & Polygonal Energy Engine -/

section CameronMartinBallAndEnergy

/-- A strictly increasing finite partition `0 = t 0 < t 1 < ... < t m = 1` of `[0, 1]`. -/
def IsUnitPartition {m : ℕ} (t : Fin (m + 1) → ℝ) : Prop :=
  t 0 = 0 ∧ t (Fin.last m) = 1 ∧ StrictMono t

/-- Finite-partition Dirichlet energy `∑_{i < m} (g(t_{i+1}) - g(t_i))^2 / (t_{i+1} - t_i)`. -/
noncomputable def strassenPartitionEnergy {m : ℕ} (t : Fin (m + 1) → ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ i : Fin m, (g (t i.succ) - g (t i.castSucc)) ^ 2 / (t i.succ - t i.castSucc)

/-- **Strassen's Cameron–Martin Unit Ball `K_Strassen`**: functions `g : ℝ → ℝ` with `g 0 = 0`
whose finite-partition Dirichlet energy never exceeds `1`. -/
def InStrassenBall (g : ℝ → ℝ) : Prop :=
  g 0 = 0 ∧ ∀ (m : ℕ) (t : Fin (m + 1) → ℝ), IsUnitPartition t → strassenPartitionEnergy t g ≤ 1

/-- Unit ramp function `x ↦ max 0 (min 1 (x - j))` on `[j, j + 1]`. -/
noncomputable def strassenRamp (j : ℕ) (x : ℝ) : ℝ :=
  max 0 (min 1 (x - (j : ℝ)))

/-- Exact piecewise-linear interpolation on the uniform `m`-grid `{0, 1/m, ..., 1}`,
clamped to `v 0` for `t ≤ 0` and `v m` for `t ≥ 1`. -/
noncomputable def pwLinearOnGrid (m : ℕ) (v : ℕ → ℝ) (t : ℝ) : ℝ :=
  if m = 0 then 0
  else
    v 0 + ∑ j ∈ Finset.range m, (v (j + 1) - v j) * strassenRamp j (t * (m : ℝ))

/-- Uniform `m`-grid piecewise-linear interpolant of a function `g : ℝ → ℝ`. -/
noncomputable def gridInterp (m : ℕ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  pwLinearOnGrid m (fun j => g ((j : ℝ) / (m : ℝ))) t

/-- Exact discrete Dirichlet energy `m * ∑_{i < m} (v (i + 1) - v i)^2` of grid values `v`. -/
noncomputable def gridEnergy (m : ℕ) (v : ℕ → ℝ) : ℝ :=
  (m : ℝ) * ∑ i ∈ Finset.range m, (v (i + 1) - v i) ^ 2

/-- Exact Strassen Cesàro area maximizer `g_area(t) = √3 * (t - t^2 / 2)`. -/
noncomputable def strassenAreaMaxFn (t : ℝ) : ℝ :=
  Real.sqrt 3 * (t - t ^ 2 / 2)

/-- Continuous piecewise-linear interpolation of a sequence `a : ℕ → ℝ` on `[0, ∞)`. -/
noncomputable def seqLinInterp (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 0 then a 0
  else
    let i : ℕ := ⌊x⌋₊
    let u : ℝ := x - (i : ℝ)
    (1 - u) * a i + u * a (i + 1)

/-- Elementary 2-interval Cauchy–Schwarz / convexity inequality `(a + b)^2 / (u + v) ≤ a^2 / u + b^2 / v`. -/
theorem sq_div_add_le_strassen {a b u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (a + b) ^ 2 / (u + v) ≤ a ^ 2 / u + b ^ 2 / v := by
  have huv : 0 < u + v := by linarith only [hu, hv]
  have hdiff : a ^ 2 / u + b ^ 2 / v - (a + b) ^ 2 / (u + v) =
      (a * v - b * u) ^ 2 / (u * v * (u + v)) := by
    field_simp [hu.ne', hv.ne', huv.ne']
    ring
  have hnn : 0 ≤ (a * v - b * u) ^ 2 / (u * v * (u + v)) := by positivity
  linarith only [hdiff, hnn]

theorem strassenPartitionEnergy_nonneg {m : ℕ} {t : Fin (m + 1) → ℝ} (ht : IsUnitPartition t)
    (g : ℝ → ℝ) : 0 ≤ strassenPartitionEnergy t g := by
  unfold strassenPartitionEnergy
  refine Finset.sum_nonneg fun i _ => ?_
  have hlt : t i.castSucc < t i.succ := ht.2.2 Fin.castSucc_lt_succ
  have hpos : 0 < t i.succ - t i.castSucc := sub_pos.mpr hlt
  exact div_nonneg (sq_nonneg _) hpos.le

theorem strassenPartitionEnergy_smul {m : ℕ} (t : Fin (m + 1) → ℝ) (c : ℝ) (g : ℝ → ℝ) :
    strassenPartitionEnergy t (fun x => c * g x) = c ^ 2 * strassenPartitionEnergy t g := by
  unfold strassenPartitionEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem InStrassenBall.smul_energy_le {g : ℝ → ℝ} (hg : InStrassenBall g) (c : ℝ)
    {m : ℕ} {t : Fin (m + 1) → ℝ} (ht : IsUnitPartition t) :
    strassenPartitionEnergy t (fun x => c * g x) ≤ c ^ 2 := by
  rw [strassenPartitionEnergy_smul]
  have h1 := hg.2 m t ht
  nlinarith only [h1, sq_nonneg c]

theorem InStrassenBall.smul {g : ℝ → ℝ} (hg : InStrassenBall g) {c : ℝ} (hc : |c| ≤ 1) :
    InStrassenBall (fun x => c * g x) := by
  refine ⟨by simp [hg.1], fun m t ht => ?_⟩
  have hsq : c ^ 2 ≤ 1 := by
    have h1 := abs_le.mp hc
    nlinarith only [h1.1, h1.2]
  exact le_trans (hg.smul_energy_le c ht) hsq

theorem InStrassenBall.neg {g : ℝ → ℝ} (hg : InStrassenBall g) :
    InStrassenBall (fun x => -g x) := by
  have h := hg.smul (c := -1) (by norm_num)
  simpa using h

/-- Helper: single-interval energy bound `(g b - g a)^2 / (b - a) ≤ 1` for `0 ≤ a < b ≤ 1`. -/
private theorem single_interval_energy_le_st {g : ℝ → ℝ} (hg : InStrassenBall g)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) :
    (g b - g a) ^ 2 / (b - a) ≤ 1 := by
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 1
    · subst hb
      let t : Fin 2 → ℝ := ![0, 1]
      have ht : IsUnitPartition t := by
        refine ⟨rfl, rfl, fun i j hij => ?_⟩
        fin_cases i <;> fin_cases j <;> simp [t] at hij ⊢
      have h := hg.2 1 t ht
      simpa [strassenPartitionEnergy, t] using h
    · have hb_lt : b < 1 := lt_of_le_of_ne hb1 hb
      let t : Fin 3 → ℝ := ![0, b, 1]
      have ht : IsUnitPartition t := by
        refine ⟨rfl, rfl, fun i j hij => ?_⟩
        fin_cases i <;> fin_cases j <;> simp [t] at hij ⊢ <;> linarith only [hab, hb_lt]
      have h := hg.2 2 t ht
      rw [strassenPartitionEnergy, Fin.sum_univ_two] at h
      have ht0 : t (Fin.castSucc 0) = 0 := rfl
      have ht1 : t (Fin.succ 0) = b := rfl
      have ht1' : t (Fin.castSucc 1) = b := rfl
      have ht2 : t (Fin.succ 1) = 1 := rfl
      rw [ht0, ht1, ht1', ht2] at h
      have hnn : 0 ≤ (g 1 - g b) ^ 2 / (1 - b) := div_nonneg (sq_nonneg _) (by linarith only [hb_lt])
      linarith only [h, hnn]
  · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
    by_cases hb : b = 1
    · subst hb
      let t : Fin 3 → ℝ := ![0, a, 1]
      have ht : IsUnitPartition t := by
        refine ⟨rfl, rfl, fun i j hij => ?_⟩
        fin_cases i <;> fin_cases j <;> simp [t] at hij ⊢ <;> linarith only [ha_pos, hab]
      have h := hg.2 2 t ht
      rw [strassenPartitionEnergy, Fin.sum_univ_two] at h
      have ht0 : t (Fin.castSucc 0) = 0 := rfl
      have ht1 : t (Fin.succ 0) = a := rfl
      have ht1' : t (Fin.castSucc 1) = a := rfl
      have ht2 : t (Fin.succ 1) = 1 := rfl
      rw [ht0, ht1, ht1', ht2] at h
      have hnn : 0 ≤ (g a - g 0) ^ 2 / (a - 0) := div_nonneg (sq_nonneg _) (by linarith only [ha_pos])
      linarith only [h, hnn]
    · have hb_lt : b < 1 := lt_of_le_of_ne hb1 hb
      let t : Fin 4 → ℝ := ![0, a, b, 1]
      have ht : IsUnitPartition t := by
        refine ⟨rfl, rfl, fun i j hij => ?_⟩
        fin_cases i <;> fin_cases j <;> simp [t] at hij ⊢ <;> linarith only [ha_pos, hab, hb_lt]
      have h := hg.2 3 t ht
      rw [strassenPartitionEnergy, Fin.sum_univ_three] at h
      have ht0 : t (Fin.castSucc 0) = 0 := rfl
      have ht1 : t (Fin.succ 0) = a := rfl
      have ht1' : t (Fin.castSucc 1) = a := rfl
      have ht2 : t (Fin.succ 1) = b := rfl
      have ht2' : t (Fin.castSucc 2) = b := rfl
      have ht3 : t (Fin.succ 2) = 1 := rfl
      rw [ht0, ht1, ht1', ht2, ht2', ht3] at h
      have hnn1 : 0 ≤ (g a - g 0) ^ 2 / (a - 0) := div_nonneg (sq_nonneg _) (by linarith only [ha_pos])
      have hnn3 : 0 ≤ (g 1 - g b) ^ 2 / (1 - b) := div_nonneg (sq_nonneg _) (by linarith only [hb_lt])
      linarith only [h, hnn1, hnn3]

/-- **`1/2`-Hölder Equicontinuity of `K_Strassen`**: `|g s - g t| ≤ √|s - t|` on `[0, 1]`. -/
theorem InStrassenBall.holder_half {g : ℝ → ℝ} (hg : InStrassenBall g)
    {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |g s - g t| ≤ Real.sqrt |s - t| := by
  rcases lt_trichotomy s t with hst | rfl | hts
  · have h := single_interval_energy_le_st hg hs0 hst ht1
    have hpos : 0 < t - s := sub_pos.mpr hst
    have hsq : (g s - g t) ^ 2 ≤ |s - t| := by
      have h1 := (div_le_one hpos).mp h
      rw [abs_of_neg (sub_neg.mpr hst), neg_sub]
      linarith only [h1, show (g s - g t) ^ 2 = (g t - g s) ^ 2 by ring]
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  · simp
  · have h := single_interval_energy_le_st hg ht0 hts hs1
    have hpos : 0 < s - t := sub_pos.mpr hts
    have hsq : (g s - g t) ^ 2 ≤ |s - t| := by
      have h1 := (div_le_one hpos).mp h
      rw [abs_of_pos hpos]
      exact h1
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq

/-- Pointwise bound `|g t| ≤ √t` on `[0, 1]` for every `g ∈ K_Strassen`. -/
theorem InStrassenBall.abs_le_sqrt {g : ℝ → ℝ} (hg : InStrassenBall g)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : |g t| ≤ Real.sqrt t := by
  have h := hg.holder_half ht0 ht1 le_rfl zero_le_one
  simpa [hg.1, abs_of_nonneg ht0] using h

/-- Uniform sup-norm bound `|g t| ≤ 1` on `[0, 1]` for every `g ∈ K_Strassen`. -/
theorem InStrassenBall.abs_le_one {g : ℝ → ℝ} (hg : InStrassenBall g)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : |g t| ≤ 1 := by
  calc |g t| ≤ Real.sqrt t := hg.abs_le_sqrt ht0 ht1
    _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt ht1
    _ = 1 := Real.sqrt_one

private theorem unitRamp_mono_st (j : ℕ) {x y : ℝ} (hxy : x ≤ y) :
    strassenRamp j x ≤ strassenRamp j y := by
  unfold strassenRamp
  exact max_le_max_left 0 (min_le_min_left 1 (by linarith only [hxy]))

private theorem unitRamp_eq_zero_of_le_st {j : ℕ} {x : ℝ} (hx : x ≤ (j : ℝ)) :
    strassenRamp j x = 0 := by
  unfold strassenRamp
  have h1 : x - (j : ℝ) ≤ 0 := by linarith only [hx]
  have h2 : min 1 (x - (j : ℝ)) ≤ 0 := le_trans (min_le_right _ _) h1
  exact max_eq_left h2

private theorem unitRamp_eq_one_of_ge_st {j : ℕ} {x : ℝ} (hx : (j : ℝ) + 1 ≤ x) :
    strassenRamp j x = 1 := by
  unfold strassenRamp
  have h1 : (1 : ℝ) ≤ x - (j : ℝ) := by linarith only [hx]
  rw [min_eq_left h1]
  norm_num

private theorem sum_unitRamp_eq_st : ∀ (m : ℕ) {x : ℝ}, 0 ≤ x → x ≤ (m : ℝ) →
    ∑ j ∈ Finset.range m, strassenRamp j x = x := by
  intro m
  induction m with
  | zero =>
      intro x hx0 hxm
      simp at hxm ⊢
      linarith only [hx0, hxm]
  | succ m ih =>
      intro x hx0 hxm
      rw [Finset.sum_range_succ]
      by_cases hx : x ≤ (m : ℝ)
      · rw [ih hx0 hx, unitRamp_eq_zero_of_le_st hx, add_zero]
      · push Not at hx
        have hsum_prev : ∑ j ∈ Finset.range m, strassenRamp j x = (m : ℝ) := by
          have h1 : ∀ j ∈ Finset.range m, strassenRamp j x = 1 := by
            intro j hj
            have hjm : j < m := Finset.mem_range.mp hj
            have hjmR : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hjm
            exact unitRamp_eq_one_of_ge_st (by linarith only [hx, hjmR])
          rw [Finset.sum_congr rfl h1]
          simp
        rw [hsum_prev]
        have hlast : strassenRamp m x = x - (m : ℝ) := by
          unfold strassenRamp
          have hxm' : x - (m : ℝ) ≤ 1 := by push_cast at hxm; linarith only [hxm]
          rw [min_eq_right hxm', max_eq_right (by linarith only [hx])]
        rw [hlast]; ring

private theorem fin_sum_univ_sub_st : ∀ {k : ℕ} (f : Fin (k + 1) → ℝ),
    ∑ i : Fin k, (f i.succ - f i.castSucc) = f (Fin.last k) - f 0
  | 0, f => by simp
  | k + 1, f => by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.succ_castSucc]
      rw [fin_sum_univ_sub_st (fun r : Fin (k + 1) => f r.castSucc)]
      simp only [Fin.castSucc_zero, Fin.succ_last]
      ring

/-- `pwLinearOnGrid m v` agrees with `v j` at every grid point `j / m` (`0 ≤ j ≤ m`). -/
theorem pwLinearOnGrid_at_grid {m : ℕ} (hm : 1 ≤ m) (v : ℕ → ℝ) {j : ℕ} (hj : j ≤ m) :
    pwLinearOnGrid m v ((j : ℝ) / (m : ℝ)) = v j := by
  have hm0 : m ≠ 0 := by omega
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold pwLinearOnGrid
  simp only [hm0, ↓reduceIte]
  rw [div_mul_cancel₀ _ hmpos.ne']
  have hsplit : ∑ i ∈ Finset.range m, (v (i + 1) - v i) * strassenRamp i (j : ℝ) =
      ∑ i ∈ Finset.range j, (v (i + 1) - v i) := by
    have hsub : Finset.range j ⊆ Finset.range m := Finset.range_mono hj
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hij : i < j := Finset.mem_range.mp hi
      have hijR : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
      rw [unitRamp_eq_one_of_ge_st hijR, mul_one]
    · intro i _ hi
      have hij : j ≤ i := by simpa [Finset.mem_range] using hi
      have hijR : (j : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hij
      rw [unitRamp_eq_zero_of_le_st hijR, mul_zero]
  rw [hsplit, Finset.sum_range_sub v j]
  ring

/-- On every grid cell `[j / m, (j + 1) / m]`, `pwLinearOnGrid m v` is the exact linear
convex combination `(1 - u) * v j + u * v (j + 1)` with `u = t * m - j ∈ [0, 1]`. -/
theorem pwLinearOnGrid_on_cell {m : ℕ} (hm : 1 ≤ m) (v : ℕ → ℝ) {j : ℕ} (hj : j < m)
    {t : ℝ} (hlo : (j : ℝ) / (m : ℝ) ≤ t) (hhi : t ≤ ((j : ℝ) + 1) / (m : ℝ)) :
    pwLinearOnGrid m v t =
      (1 - (t * (m : ℝ) - (j : ℝ))) * v j + (t * (m : ℝ) - (j : ℝ)) * v (j + 1) := by
  have hm0 : m ≠ 0 := by omega
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hxlo : (j : ℝ) ≤ t * (m : ℝ) := (div_le_iff₀ hmpos).mp hlo
  have hxhi : t * (m : ℝ) ≤ (j : ℝ) + 1 := (le_div_iff₀ hmpos).mp hhi
  unfold pwLinearOnGrid
  simp only [hm0, ↓reduceIte]
  have hsub : Finset.range (j + 1) ⊆ Finset.range m := Finset.range_mono (by omega)
  have hsum : ∑ i ∈ Finset.range m, (v (i + 1) - v i) * strassenRamp i (t * (m : ℝ)) =
      ∑ i ∈ Finset.range (j + 1), (v (i + 1) - v i) * strassenRamp i (t * (m : ℝ)) := by
    rw [← Finset.sum_subset hsub]
    intro i _ hi
    have hji : j + 1 ≤ i := by simpa [Finset.mem_range] using hi
    have hjiR : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hji
    rw [unitRamp_eq_zero_of_le_st (by linarith only [hxhi, hjiR]), mul_zero]
  rw [hsum, Finset.sum_range_succ]
  have hprev : ∑ i ∈ Finset.range j, (v (i + 1) - v i) * strassenRamp i (t * (m : ℝ)) =
      ∑ i ∈ Finset.range j, (v (i + 1) - v i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij : i < j := Finset.mem_range.mp hi
    have hijR : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
    rw [unitRamp_eq_one_of_ge_st (by linarith only [hxlo, hijR]), mul_one]
  have hrj : strassenRamp j (t * (m : ℝ)) = t * (m : ℝ) - (j : ℝ) := by
    unfold strassenRamp
    rw [min_eq_right (by linarith only [hxhi]), max_eq_right (by linarith only [hxlo])]
  rw [hprev, Finset.sum_range_sub v j, hrj]
  ring

/-- **Exact Polygonal Energy Theorem**: for ANY partition `t` of `[0, 1]`, the partition energy of
`pwLinearOnGrid m v` is bounded above by its discrete grid energy `gridEnergy m v`! -/
theorem strassenPartitionEnergy_pwLinearOnGrid_le {m : ℕ} (hm : 1 ≤ m) (v : ℕ → ℝ)
    {k : ℕ} {t : Fin (k + 1) → ℝ} (ht : IsUnitPartition t) :
    strassenPartitionEnergy t (pwLinearOnGrid m v) ≤ gridEnergy m v := by
  have hm0 : m ≠ 0 := by omega
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let w : Fin k → ℕ → ℝ := fun i j =>
    (strassenRamp j (t i.succ * (m : ℝ)) - strassenRamp j (t i.castSucc * (m : ℝ))) / (m : ℝ)
  have ht_bounds : ∀ r : Fin (k + 1), 0 ≤ t r ∧ t r ≤ 1 := by
    intro r
    refine ⟨?_, ?_⟩
    · rw [← ht.1]; exact ht.2.2.monotone (Fin.zero_le r)
    · rw [← ht.2.1]; exact ht.2.2.monotone (Fin.le_last r)
  have hw_nonneg : ∀ (i : Fin k) (j : ℕ), 0 ≤ w i j := by
    intro i j
    have hlt : t i.castSucc < t i.succ := ht.2.2 Fin.castSucc_lt_succ
    have hmul : t i.castSucc * (m : ℝ) ≤ t i.succ * (m : ℝ) :=
      mul_le_mul_of_nonneg_right hlt.le hmpos.le
    exact div_nonneg (sub_nonneg.mpr (unitRamp_mono_st j hmul)) hmpos.le
  have hw_sum_j : ∀ i : Fin k, ∑ j ∈ Finset.range m, w i j = t i.succ - t i.castSucc := by
    intro i
    have h0a := (ht_bounds i.castSucc).1
    have h1a := (ht_bounds i.castSucc).2
    have h0b := (ht_bounds i.succ).1
    have h1b := (ht_bounds i.succ).2
    dsimp only [w]
    rw [← Finset.sum_div, Finset.sum_sub_distrib,
      sum_unitRamp_eq_st m (by positivity) (by nlinarith only [h1b, hmpos]),
      sum_unitRamp_eq_st m (by positivity) (by nlinarith only [h1a, hmpos])]
    field_simp [hmpos.ne']
  have hterm : ∀ i : Fin k,
      (pwLinearOnGrid m v (t i.succ) - pwLinearOnGrid m v (t i.castSucc)) ^ 2 /
          (t i.succ - t i.castSucc) ≤
        ∑ j ∈ Finset.range m, ((m : ℝ) * (v (j + 1) - v j)) ^ 2 * w i j := by
    intro i
    have hdt : 0 < t i.succ - t i.castSucc := sub_pos.mpr (ht.2.2 Fin.castSucc_lt_succ)
    have hdiff : pwLinearOnGrid m v (t i.succ) - pwLinearOnGrid m v (t i.castSucc) =
        ∑ j ∈ Finset.range m, ((m : ℝ) * (v (j + 1) - v j)) * w i j := by
      unfold pwLinearOnGrid
      simp only [hm0, ↓reduceIte]
      have hsub : v 0 + ∑ j ∈ Finset.range m, (v (j + 1) - v j) * strassenRamp j (t i.succ * (m : ℝ)) -
          (v 0 + ∑ j ∈ Finset.range m, (v (j + 1) - v j) * strassenRamp j (t i.castSucc * (m : ℝ))) =
          ∑ j ∈ Finset.range m, (v (j + 1) - v j) *
            (strassenRamp j (t i.succ * (m : ℝ)) - strassenRamp j (t i.castSucc * (m : ℝ))) := by
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsub]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [w]
      field_simp [hmpos.ne']
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m)
      (fun j => Real.sqrt (w i j))
      (fun j => ((m : ℝ) * (v (j + 1) - v j)) * Real.sqrt (w i j))
    have hL : ∑ j ∈ Finset.range m,
        Real.sqrt (w i j) * (((m : ℝ) * (v (j + 1) - v j)) * Real.sqrt (w i j)) =
        pwLinearOnGrid m v (t i.succ) - pwLinearOnGrid m v (t i.castSucc) := by
      rw [hdiff]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsq : Real.sqrt (w i j) * Real.sqrt (w i j) = w i j := Real.mul_self_sqrt (hw_nonneg i j)
      calc Real.sqrt (w i j) * (((m : ℝ) * (v (j + 1) - v j)) * Real.sqrt (w i j))
          = ((m : ℝ) * (v (j + 1) - v j)) * (Real.sqrt (w i j) * Real.sqrt (w i j)) := by ring
        _ = ((m : ℝ) * (v (j + 1) - v j)) * w i j := by rw [hsq]
    have hR1 : ∑ j ∈ Finset.range m, (Real.sqrt (w i j)) ^ 2 = t i.succ - t i.castSucc := by
      rw [← hw_sum_j i]
      refine Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hw_nonneg i j)
    have hR2 : ∑ j ∈ Finset.range m, (((m : ℝ) * (v (j + 1) - v j)) * Real.sqrt (w i j)) ^ 2 =
        ∑ j ∈ Finset.range m, ((m : ℝ) * (v (j + 1) - v j)) ^ 2 * w i j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, Real.sq_sqrt (hw_nonneg i j)]
    rw [hL, hR1, hR2] at hcs
    exact (div_le_iff₀ hdt).mpr (by linarith only [hcs])
  calc strassenPartitionEnergy t (pwLinearOnGrid m v)
      ≤ ∑ i : Fin k, ∑ j ∈ Finset.range m, ((m : ℝ) * (v (j + 1) - v j)) ^ 2 * w i j :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = ∑ j ∈ Finset.range m, ∑ i : Fin k, ((m : ℝ) * (v (j + 1) - v j)) ^ 2 * w i j :=
        Finset.sum_comm
    _ = ∑ j ∈ Finset.range m, ((m : ℝ) * (v (j + 1) - v j)) ^ 2 * (∑ i : Fin k, w i j) := by
        refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ j ∈ Finset.range m, ((m : ℝ) * (v (j + 1) - v j)) ^ 2 * (1 / (m : ℝ)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        congr 1
        dsimp only [w]
        rw [← Finset.sum_div, fin_sum_univ_sub_st (fun r => strassenRamp j (t r * (m : ℝ))),
          ht.1, ht.2.1, zero_mul, one_mul]
        have hjm : j < m := Finset.mem_range.mp hj
        have hjmR : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hjm
        rw [unitRamp_eq_one_of_ge_st hjmR, unitRamp_eq_zero_of_le_st (Nat.cast_nonneg j), sub_zero]
    _ = gridEnergy m v := by
        unfold gridEnergy
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        field_simp [hmpos.ne']

/-- If `v 0 = 0` and `gridEnergy m v ≤ 1`, then `pwLinearOnGrid m v ∈ K_Strassen`. -/
theorem pwLinearOnGrid_mem_strassenBall {m : ℕ} (hm : 1 ≤ m) {v : ℕ → ℝ}
    (hv0 : v 0 = 0) (hen : gridEnergy m v ≤ 1) :
    InStrassenBall (pwLinearOnGrid m v) := by
  refine ⟨?_, fun k t ht => le_trans (strassenPartitionEnergy_pwLinearOnGrid_le hm v ht) hen⟩
  have h := pwLinearOnGrid_at_grid hm v (j := 0) (by omega)
  simpa [hv0] using h

/-- Uniform `m`-grid partition `i ↦ i / m`. -/
private noncomputable def unifPart_st (m : ℕ) (i : Fin (m + 1)) : ℝ :=
  (i.val : ℝ) / (m : ℝ)

private theorem isUnitPartition_unifPart_st {m : ℕ} (hm : 1 ≤ m) :
    IsUnitPartition (unifPart_st m) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨by simp [unifPart_st], by simp [unifPart_st, div_self hmpos.ne'], fun i j hij => ?_⟩
  unfold unifPart_st
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hmpos

theorem gridEnergy_of_strassenBall {m : ℕ} (hm : 1 ≤ m) {g : ℝ → ℝ} (hg : InStrassenBall g) :
    gridEnergy m (fun j => g ((j : ℝ) / (m : ℝ))) ≤ 1 := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h := hg.2 m (unifPart_st m) (isUnitPartition_unifPart_st hm)
  have heq : gridEnergy m (fun j => g ((j : ℝ) / (m : ℝ))) =
      strassenPartitionEnergy (unifPart_st m) g := by
    unfold gridEnergy strassenPartitionEnergy unifPart_st
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    have hsub : ((i.val : ℝ) + 1) / (m : ℝ) - (i.val : ℝ) / (m : ℝ) = 1 / (m : ℝ) := by ring
    rw [hsub]
    field_simp [hmpos.ne']
  rw [heq]; exact h

/-- The uniform `m`-grid interpolant of any `g ∈ K_Strassen` stays in `K_Strassen`. -/
theorem gridInterp_mem_strassenBall {m : ℕ} (hm : 1 ≤ m) {g : ℝ → ℝ} (hg : InStrassenBall g) :
    InStrassenBall (gridInterp m g) := by
  unfold gridInterp
  refine pwLinearOnGrid_mem_strassenBall hm ?_ (gridEnergy_of_strassenBall hm hg)
  simp [hg.1]

/-- Uniform approximation `|g t - gridInterp m g t| ≤ 1 / √m` on `[0, 1]` for every `g ∈ K_Strassen`. -/
theorem gridInterp_approx {m : ℕ} (hm : 1 ≤ m) {g : ℝ → ℝ} (hg : InStrassenBall g)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |g t - gridInterp m g t| ≤ 1 / Real.sqrt (m : ℝ) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let j : ℕ := min (m - 1) ⌊t * (m : ℝ)⌋₊
  have hj : j < m := by dsimp only [j]; omega
  have hlo : (j : ℝ) / (m : ℝ) ≤ t := by
    rw [div_le_iff₀ hmpos]
    have hle1 : (j : ℝ) ≤ (⌊t * (m : ℝ)⌋₊ : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
    exact le_trans hle1 (Nat.floor_le (mul_nonneg ht0 hmpos.le))
  have hhi : t ≤ ((j : ℝ) + 1) / (m : ℝ) := by
    rw [le_div_iff₀ hmpos]
    by_cases hcase : ⌊t * (m : ℝ)⌋₊ ≤ m - 1
    · have hj_eq : j = ⌊t * (m : ℝ)⌋₊ := min_eq_right hcase
      rw [hj_eq]
      exact (Nat.lt_floor_add_one (t * (m : ℝ))).le
    · have hj_eq : j = m - 1 := min_eq_left (by omega)
      have hj1 : ((j : ℝ) + 1) = (m : ℝ) := by rw [hj_eq]; exact_mod_cast Nat.sub_add_cancel hm
      rw [hj1]
      nlinarith only [ht1, hmpos]
  have hval := pwLinearOnGrid_on_cell hm (fun r => g ((r : ℝ) / (m : ℝ))) hj hlo hhi
  set u : ℝ := t * (m : ℝ) - (j : ℝ)
  have hu0 : 0 ≤ u := by dsimp only [u]; linarith only [(div_le_iff₀ hmpos).mp hlo]
  have hu1 : u ≤ 1 := by dsimp only [u]; linarith only [(le_div_iff₀ hmpos).mp hhi]
  have hdiff : g t - gridInterp m g t =
      (1 - u) * (g t - g ((j : ℝ) / (m : ℝ))) + u * (g t - g (((j : ℝ) + 1) / (m : ℝ))) := by
    unfold gridInterp
    rw [hval]
    push_cast; ring
  have h1 : |g t - g ((j : ℝ) / (m : ℝ))| ≤ 1 / Real.sqrt (m : ℝ) := by
    have hj0 : 0 ≤ (j : ℝ) / (m : ℝ) := by positivity
    have hj1 : (j : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hmpos).mpr (by exact_mod_cast hj.le)
    calc |g t - g ((j : ℝ) / (m : ℝ))|
        ≤ Real.sqrt |t - (j : ℝ) / (m : ℝ)| := hg.holder_half ht0 ht1 hj0 hj1
      _ ≤ Real.sqrt (1 / (m : ℝ)) := by
          refine Real.sqrt_le_sqrt ?_
          rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
          have : ((j : ℝ) + 1) / (m : ℝ) - (j : ℝ) / (m : ℝ) = 1 / (m : ℝ) := by ring
          linarith only [hhi, this]
      _ = 1 / Real.sqrt (m : ℝ) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  have h2 : |g t - g (((j : ℝ) + 1) / (m : ℝ))| ≤ 1 / Real.sqrt (m : ℝ) := by
    have hj0 : 0 ≤ ((j : ℝ) + 1) / (m : ℝ) := by positivity
    have hj1 : ((j : ℝ) + 1) / (m : ℝ) ≤ 1 := by
      rw [div_le_one hmpos]; exact_mod_cast (show j + 1 ≤ m by omega)
    calc |g t - g (((j : ℝ) + 1) / (m : ℝ))|
        ≤ Real.sqrt |t - ((j : ℝ) + 1) / (m : ℝ)| := hg.holder_half ht0 ht1 hj0 hj1
      _ ≤ Real.sqrt (1 / (m : ℝ)) := by
          refine Real.sqrt_le_sqrt ?_
          rw [abs_of_nonpos (sub_nonpos.mpr hhi), neg_sub]
          have : ((j : ℝ) + 1) / (m : ℝ) - (j : ℝ) / (m : ℝ) = 1 / (m : ℝ) := by ring
          linarith only [hlo, this]
      _ = 1 / Real.sqrt (m : ℝ) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  calc |g t - gridInterp m g t|
      = |(1 - u) * (g t - g ((j : ℝ) / (m : ℝ))) +
          u * (g t - g (((j : ℝ) + 1) / (m : ℝ)))| := by rw [hdiff]
    _ ≤ |(1 - u) * (g t - g ((j : ℝ) / (m : ℝ)))| +
          |u * (g t - g (((j : ℝ) + 1) / (m : ℝ)))| := abs_add_le _ _
    _ = (1 - u) * |g t - g ((j : ℝ) / (m : ℝ))| +
          u * |g t - g (((j : ℝ) + 1) / (m : ℝ))| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith only [hu1]), abs_of_nonneg hu0]
    _ ≤ (1 - u) * (1 / Real.sqrt (m : ℝ)) + u * (1 / Real.sqrt (m : ℝ)) := by
        nlinarith only [h1, h2, hu0, hu1]
    _ = 1 / Real.sqrt (m : ℝ) := by ring

/-- **Exact Area Maximizer Membership**: `strassenAreaMaxFn t = √3 * (t - t^2 / 2)` belongs to
`K_Strassen` via the pure polynomial telescoping identity
`(1 - a)^3 - (1 - b)^3 - (g(b) - g(a))^2 / (b - a) = (b - a)^3 / 4 ≥ 0`! -/
theorem strassenAreaMaxFn_mem_strassenBall : InStrassenBall strassenAreaMaxFn := by
  refine ⟨by simp [strassenAreaMaxFn], fun m t ht => ?_⟩
  unfold strassenPartitionEnergy
  have hterm : ∀ i : Fin m,
      (strassenAreaMaxFn (t i.succ) - strassenAreaMaxFn (t i.castSucc)) ^ 2 /
          (t i.succ - t i.castSucc) ≤
        (1 - t i.castSucc) ^ 3 - (1 - t i.succ) ^ 3 := by
    intro i
    set a : ℝ := t i.castSucc
    set b : ℝ := t i.succ
    have hab : 0 < b - a := sub_pos.mpr (ht.2.2 Fin.castSucc_lt_succ)
    have hdiff : strassenAreaMaxFn b - strassenAreaMaxFn a =
        Real.sqrt 3 * ((b - a) * (1 - (a + b) / 2)) := by
      unfold strassenAreaMaxFn; ring
    have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hquot : (strassenAreaMaxFn b - strassenAreaMaxFn a) ^ 2 / (b - a) =
        3 * (b - a) * (1 - (a + b) / 2) ^ 2 := by
      rw [hdiff, mul_pow, hsq3, mul_pow]
      field_simp [hab.ne']
    have hident : (1 - a) ^ 3 - (1 - b) ^ 3 - 3 * (b - a) * (1 - (a + b) / 2) ^ 2 =
        (b - a) ^ 3 / 4 := by ring
    have hnn : 0 ≤ (b - a) ^ 3 / 4 := by positivity
    linarith only [hquot, hident, hnn]
  calc ∑ i : Fin m,
        (strassenAreaMaxFn (t i.succ) - strassenAreaMaxFn (t i.castSucc)) ^ 2 /
          (t i.succ - t i.castSucc)
      ≤ ∑ i : Fin m, ((1 - t i.castSucc) ^ 3 - (1 - t i.succ) ^ 3) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = -∑ i : Fin m, ((1 - t i.succ) ^ 3 - (1 - t i.castSucc) ^ 3) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
    _ = -((1 - t (Fin.last m)) ^ 3 - (1 - t 0) ^ 3) := by
        rw [fin_sum_univ_sub_st (fun r => (1 - t r) ^ 3)]
    _ = 1 := by rw [ht.1, ht.2.1]; ring

/-- Closed-form sum of first `k` natural numbers and squares in `ℝ`. -/
private theorem sum_range_nat_real_st (k : ℕ) :
    ∑ i ∈ Finset.range k, ((i : ℝ) + 1) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast; ring

private theorem sum_range_sq_real_st (k : ℕ) :
    ∑ i ∈ Finset.range k, ((i : ℝ) + 1) ^ 2 =
      (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 6 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast; ring

/-- **Discrete Cauchy–Schwarz Area Bound on `K_Strassen`**: for EVERY `g ∈ K_Strassen` and EVERY
`k ≥ 1`, `|(1 / k) * ∑_{j=1}^k g(j / k)| ≤ 1 / √3 + 1 / k`! -/
theorem strassen_riemannSum_abs_le {g : ℝ → ℝ} (hg : InStrassenBall g) {k : ℕ} (hk : 1 ≤ k) :
    |(1 / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 k, g ((j : ℝ) / (k : ℝ))| ≤
      1 / Real.sqrt 3 + 1 / (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let Δ : ℕ → ℝ := fun i => g (((i : ℝ) + 1) / (k : ℝ)) - g ((i : ℝ) / (k : ℝ))
  have hg_tel : ∀ j : ℕ, g ((j : ℝ) / (k : ℝ)) = ∑ i ∈ Finset.range j, Δ i := by
    intro j
    have h := Finset.sum_range_sub (fun r : ℕ => g ((r : ℝ) / (k : ℝ))) j
    simp only [Nat.cast_zero, zero_div, hg.1, sub_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => by dsimp only [Δ]; push_cast; rfl
  -- Swap the double sum: `∑_{j=1}^k g(j/k) = ∑_{i=0}^{k-1} (k - i) Δ_i`.
  have hswap : ∑ j ∈ Finset.Icc 1 k, g ((j : ℝ) / (k : ℝ)) =
      ∑ i ∈ Finset.range k, ((k : ℝ) - (i : ℝ)) * Δ i := by
    have h1 : ∑ j ∈ Finset.Icc 1 k, g ((j : ℝ) / (k : ℝ)) =
        ∑ j ∈ Finset.Icc 1 k, ∑ i ∈ Finset.range k, if i < j then Δ i else 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hg_tel j]
      have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i; simp only [Finset.mem_range, Finset.mem_filter]; omega
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i < k := Finset.mem_range.mp hi
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hfilt : (Finset.Icc 1 k).filter (fun j => i < j) = Finset.Icc (i + 1) k := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfilt, Nat.card_Icc]
    have hsub : k + 1 - (i + 1) = k - i := by omega
    rw [hsub, Nat.cast_sub hik.le]
  have hsum_sq_wt : ∑ i ∈ Finset.range k, (((k : ℝ) - (i : ℝ)) / (k : ℝ)) ^ 2 =
      ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / (6 * (k : ℝ)) := by
    have hrev : ∑ i ∈ Finset.range k, ((k : ℝ) - (i : ℝ)) ^ 2 =
        ∑ r ∈ Finset.range k, ((r : ℝ) + 1) ^ 2 := by
      rw [← Finset.sum_range_reflect (fun r : ℕ => ((r : ℝ) + 1) ^ 2) k]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i < k := Finset.mem_range.mp hi
      have hsub : k - 1 - i + 1 = k - i := by omega
      have hcast : ((k - 1 - i : ℕ) : ℝ) + 1 = (k : ℝ) - (i : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub hk]
        push_cast; ring
      rw [hcast]
    have h1 : ∑ i ∈ Finset.range k, (((k : ℝ) - (i : ℝ)) / (k : ℝ)) ^ 2 =
        (∑ i ∈ Finset.range k, ((k : ℝ) - (i : ℝ)) ^ 2) / (k : ℝ) ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => div_pow _ _ 2
    rw [h1, hrev, sum_range_sq_real_st k]
    field_simp [hkpos.ne']
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k)
    (fun i => ((k : ℝ) - (i : ℝ)) / (k : ℝ)) Δ
  have hL : (1 / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 k, g ((j : ℝ) / (k : ℝ)) =
      ∑ i ∈ Finset.range k, (((k : ℝ) - (i : ℝ)) / (k : ℝ)) * Δ i := by
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hen : (k : ℝ) * ∑ i ∈ Finset.range k, (Δ i) ^ 2 ≤ 1 := by
    have h := gridEnergy_of_strassenBall hk hg
    unfold gridEnergy at h
    have heq : ∑ i ∈ Finset.range k, (Δ i) ^ 2 =
        ∑ i ∈ Finset.range k, (g (((i + 1 : ℕ) : ℝ) / (k : ℝ)) - g ((i : ℝ) / (k : ℝ))) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => by dsimp only [Δ]; push_cast; rfl
    rw [heq]; exact h
  have hsum_Δ : ∑ i ∈ Finset.range k, (Δ i) ^ 2 ≤ 1 / (k : ℝ) :=
    (le_div_iff₀ hkpos).mpr (by linarith only [hen])
  have hsq_le : ((1 / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 k, g ((j : ℝ) / (k : ℝ))) ^ 2 ≤
      1 / 3 + 1 / (2 * (k : ℝ)) + 1 / (6 * (k : ℝ) ^ 2) := by
    rw [hL]
    have h1 : (∑ i ∈ Finset.range k, (((k : ℝ) - (i : ℝ)) / (k : ℝ)) * Δ i) ^ 2 ≤
        (((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / (6 * (k : ℝ))) * (1 / (k : ℝ)) := by
      rw [hsum_sq_wt] at hcs
      exact le_trans hcs (mul_le_mul_of_nonneg_left hsum_Δ (by positivity))
    have h2 : (((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / (6 * (k : ℝ))) * (1 / (k : ℝ)) =
        1 / 3 + 1 / (2 * (k : ℝ)) + 1 / (6 * (k : ℝ) ^ 2) := by
      field_simp [hkpos.ne']; ring
    linarith only [h1, h2]
  have hbound_sq : 1 / 3 + 1 / (2 * (k : ℝ)) + 1 / (6 * (k : ℝ) ^ 2) ≤
      (1 / Real.sqrt 3 + 1 / (k : ℝ)) ^ 2 := by
    have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hrt3_le2 : Real.sqrt 3 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hinv_ge : 1 / 2 ≤ 1 / Real.sqrt 3 :=
      one_div_le_one_div_of_le hrt3_pos hrt3_le2
    have hsq3 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hexp : (1 / Real.sqrt 3 + 1 / (k : ℝ)) ^ 2 =
        1 / 3 + (2 / Real.sqrt 3) * (1 / (k : ℝ)) + 1 / (k : ℝ) ^ 2 := by
      have : (1 / Real.sqrt 3 + 1 / (k : ℝ)) ^ 2 =
          (1 / Real.sqrt 3) ^ 2 + 2 * (1 / Real.sqrt 3) * (1 / (k : ℝ)) + (1 / (k : ℝ)) ^ 2 := by ring
      rw [this, hsq3, div_pow, one_pow]; ring
    rw [hexp]
    have hmid : 1 / (2 * (k : ℝ)) ≤ (2 / Real.sqrt 3) * (1 / (k : ℝ)) := by
      have h2ge : 1 / 2 ≤ 2 / Real.sqrt 3 := by
        have : 2 / Real.sqrt 3 = 2 * (1 / Real.sqrt 3) := by ring
        linarith only [this, hinv_ge]
      have : 1 / (2 * (k : ℝ)) = (1 / 2) * (1 / (k : ℝ)) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right h2ge (by positivity)
    have hlast : 1 / (6 * (k : ℝ) ^ 2) ≤ 1 / (k : ℝ) ^ 2 := by
      have h1 : 0 < (k : ℝ) ^ 2 := sq_pos_of_pos hkpos
      have : 1 / (6 * (k : ℝ) ^ 2) = (1 / 6) * (1 / (k : ℝ) ^ 2) := by ring
      rw [this]; nlinarith only [show (0 : ℝ) < 1 / (k : ℝ) ^ 2 by positivity]
    linarith only [hmid, hlast]
  have htot := le_trans hsq_le hbound_sq
  have hrhs_nn : 0 ≤ 1 / Real.sqrt 3 + 1 / (k : ℝ) := by positivity
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hrhs_nn]
  exact Real.sqrt_le_sqrt htot

/-- Exact Riemann-sum evaluation of `strassenAreaMaxFn` within `1 / k` of `1 / √3`. -/
theorem strassenAreaMaxFn_riemannSum_approx {k : ℕ} (hk : 1 ≤ k) :
    |(1 / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 k, strassenAreaMaxFn ((j : ℝ) / (k : ℝ)) -
      1 / Real.sqrt 3| ≤ 1 / (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hIcc : ∑ j ∈ Finset.Icc 1 k, strassenAreaMaxFn ((j : ℝ) / (k : ℝ)) =
      ∑ i ∈ Finset.range k, strassenAreaMaxFn (((i : ℝ) + 1) / (k : ℝ)) := by
    refine Finset.sum_nbij' (fun j => j - 1) (fun i => i + 1) ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
    · intro i hi; simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj; omega
    · intro i _; omega
    · intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      congr 1; rw [Nat.cast_sub hj1, Nat.cast_one]; ring
  rw [hIcc]
  have hsum : ∑ i ∈ Finset.range k, strassenAreaMaxFn (((i : ℝ) + 1) / (k : ℝ)) =
      Real.sqrt 3 * (((k : ℝ) + 1) / 2 - ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / (12 * (k : ℝ))) := by
    unfold strassenAreaMaxFn
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    congr 1
    have h1 : ∑ i ∈ Finset.range k, ((i : ℝ) + 1) / (k : ℝ) = ((k : ℝ) + 1) / 2 := by
      rw [← Finset.sum_div, sum_range_nat_real_st k]
      field_simp [hkpos.ne']
    have h2 : ∑ i ∈ Finset.range k, (((i : ℝ) + 1) / (k : ℝ)) ^ 2 / 2 =
        ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / (12 * (k : ℝ)) := by
      have h2' : ∑ i ∈ Finset.range k, (((i : ℝ) + 1) / (k : ℝ)) ^ 2 / 2 =
          (∑ i ∈ Finset.range k, ((i : ℝ) + 1) ^ 2) / (2 * (k : ℝ) ^ 2) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by rw [div_pow, div_div, mul_comm ((k : ℝ) ^ 2) 2]
      rw [h2', sum_range_sq_real_st k]
      field_simp [hkpos.ne']; ring
    rw [h1, h2]
  rw [hsum]
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hrt3_lt2 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hinv3 : 1 / Real.sqrt 3 = Real.sqrt 3 / 3 := by
    field_simp [hrt3_pos.ne']; linarith only [hsq3]
  have hdiff : (1 / (k : ℝ)) *
      (Real.sqrt 3 * (((k : ℝ) + 1) / 2 - ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / (12 * (k : ℝ)))) -
      1 / Real.sqrt 3 =
      Real.sqrt 3 * (3 * (k : ℝ) - 1) / (12 * (k : ℝ) ^ 2) := by
    rw [hinv3]
    field_simp [hkpos.ne']; ring
  rw [hdiff]
  have h1k : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hnum_nn : 0 ≤ Real.sqrt 3 * (3 * (k : ℝ) - 1) / (12 * (k : ℝ) ^ 2) := by
    have : 0 ≤ 3 * (k : ℝ) - 1 := by linarith only [h1k]
    positivity
  rw [abs_of_nonneg hnum_nn]
  have hle : Real.sqrt 3 * (3 * (k : ℝ) - 1) ≤ 12 * (k : ℝ) := by
    nlinarith only [hrt3_lt2, h1k]
  calc Real.sqrt 3 * (3 * (k : ℝ) - 1) / (12 * (k : ℝ) ^ 2)
      ≤ (12 * (k : ℝ)) / (12 * (k : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right hle (by positivity)
    _ = 1 / (k : ℝ) := by field_simp [hkpos.ne']

/-- Necessary two-time Strassen ellipse condition `2 g(1/2)^2 + 2 (g(1) - g(1/2))^2 ≤ 1`. -/
theorem twoTimeEllipse_of_strassenBall {g : ℝ → ℝ} (hg : InStrassenBall g) :
    2 * (g (1 / 2 : ℝ)) ^ 2 + 2 * (g 1 - g (1 / 2 : ℝ)) ^ 2 ≤ 1 := by
  let t : Fin 3 → ℝ := ![0, 1 / 2, 1]
  have ht : IsUnitPartition t := by
    refine ⟨rfl, rfl, fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j <;> simp [t] at hij ⊢; norm_num
  have h := hg.2 2 t ht
  rw [strassenPartitionEnergy, Fin.sum_univ_two] at h
  have ht0 : t (Fin.castSucc 0) = 0 := rfl
  have ht1 : t (Fin.succ 0) = 1 / 2 := rfl
  have ht1' : t (Fin.castSucc 1) = 1 / 2 := rfl
  have ht2 : t (Fin.succ 1) = 1 := rfl
  rw [ht0, ht1, ht1', ht2, hg.1] at h
  have heq : (g (1 / 2 : ℝ) - 0) ^ 2 / ((1 / 2 : ℝ) - 0) +
      (g 1 - g (1 / 2 : ℝ)) ^ 2 / (1 - (1 / 2 : ℝ)) =
      2 * (g (1 / 2 : ℝ)) ^ 2 + 2 * (g 1 - g (1 / 2 : ℝ)) ^ 2 := by ring
  linarith only [h, heq]

/-- Exact achievability of every point `(x, y)` in the Strassen two-time ellipse
`2 x^2 + 2 (y - x)^2 ≤ 1` by a 2-piecewise-linear function in `K_Strassen`. -/
theorem exists_strassenBall_of_twoTimeEllipse {x y : ℝ} (hxy : 2 * x ^ 2 + 2 * (y - x) ^ 2 ≤ 1) :
    ∃ g : ℝ → ℝ, InStrassenBall g ∧ g (1 / 2 : ℝ) = x ∧ g 1 = y := by
  let v : ℕ → ℝ := fun j => if j = 0 then 0 else if j = 1 then x else y
  refine ⟨pwLinearOnGrid 2 v, pwLinearOnGrid_mem_strassenBall (by omega) rfl ?_, ?_, ?_⟩
  · unfold gridEnergy
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [v]
    norm_num
    linarith only [hxy]
  · have h := pwLinearOnGrid_at_grid (m := 2) (by omega) v (j := 1) (by omega)
    simpa [v] using h
  · have h := pwLinearOnGrid_at_grid (m := 2) (by omega) v (j := 2) (by omega)
    simpa [v] using h

/-- Exact evaluation of `seqLinInterp a` at natural numbers. -/
theorem seqLinInterp_nat (a : ℕ → ℝ) (i : ℕ) : seqLinInterp a (i : ℝ) = a i := by
  unfold seqLinInterp
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · have hpos : ¬ ((i : ℝ) ≤ 0) := by push Not; exact Nat.cast_pos.mpr hi
    simp only [hpos, ↓reduceIte, Nat.floor_natCast]
    ring

/-- Convex-combination deviation bound for `seqLinInterp`: for `x ≥ 0` with `i = ⌊x⌋₊`,
`|seqLinInterp a x - y| ≤ max |a i - y| |a (i + 1) - y|`. -/
theorem seqLinInterp_sub_abs_le (a : ℕ → ℝ) {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    |seqLinInterp a x - y| ≤ max |a ⌊x⌋₊ - y| |a (⌊x⌋₊ + 1) - y| := by
  unfold seqLinInterp
  by_cases hx0 : x ≤ 0
  · have hxe : x = 0 := le_antisymm hx0 hx
    subst hxe
    simp
  · simp only [hx0, ↓reduceIte]
    set i : ℕ := ⌊x⌋₊
    set u : ℝ := x - (i : ℝ)
    have hu0 : 0 ≤ u := sub_nonneg.mpr (Nat.floor_le hx)
    have hu1 : u ≤ 1 := by
      dsimp only [u, i]
      linarith only [Nat.lt_floor_add_one x]
    have hdiff : (1 - u) * a i + u * a (i + 1) - y =
        (1 - u) * (a i - y) + u * (a (i + 1) - y) := by ring
    rw [hdiff]
    calc |(1 - u) * (a i - y) + u * (a (i + 1) - y)|
        ≤ |(1 - u) * (a i - y)| + |u * (a (i + 1) - y)| := abs_add_le _ _
      _ = (1 - u) * |a i - y| + u * |a (i + 1) - y| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith only [hu1]), abs_of_nonneg hu0]
      _ ≤ (1 - u) * max |a i - y| |a (i + 1) - y| + u * max |a i - y| |a (i + 1) - y| := by
          have h1 := le_max_left |a i - y| |a (i + 1) - y|
          have h2 := le_max_right |a i - y| |a (i + 1) - y|
          nlinarith only [h1, h2, hu0, hu1]
      _ = max |a i - y| |a (i + 1) - y| := by ring

end CameronMartinBallAndEnergy

/-! ## §2. Unconditional SSRW Functional Strassen LIL -/

section SSRWStrassenFunctionalLIL

/-- Cumulative SSRW trajectory `W_j(w) = ∑_{i < j} (±1)` for an infinite bit sequence `w`. -/
noncomputable def ssrwWalk (w : ℕ → Bool) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range j, (if w i then (1 : ℝ) else -1)

/-- Continuous piecewise-linear interpolation of `ssrwWalk w`. -/
noncomputable def ssrwLinInterp (w : ℕ → Bool) (x : ℝ) : ℝ :=
  seqLinInterp (ssrwWalk w) x

/-- Strassen LIL normalization `√(2 k log(log k))` for SSRW. -/
noncomputable def ssrwStrassenScale (k : ℕ) : ℝ :=
  Real.sqrt (2 * (k : ℝ) * Real.log (Real.log (k : ℝ)))

/-- Rescaled polygonal SSRW Strassen path `t ↦ ssrwLinInterp w (t * k) / √(2 k log log k)`. -/
noncomputable def ssrwStrassenPath (w : ℕ → Bool) (k : ℕ) (t : ℝ) : ℝ :=
  ssrwLinInterp w (t * (k : ℝ)) / ssrwStrassenScale k

/-- Zero-padded extension of a finite bit vector `w : Fin N → Bool` to `ℕ → Bool`. -/
def finBitsExtend {N : ℕ} (w : Fin N → Bool) : ℕ → Bool :=
  fun i => if h : i < N then w ⟨i, h⟩ else false

theorem ssrwWalk_finBitsExtend {N : ℕ} (w : Fin N → Bool) {j : ℕ} (hj : j ≤ N) :
    ssrwWalk (finBitsExtend w) j = (ssrwPos j w : ℝ) := by
  unfold ssrwWalk ssrwPos finBitsExtend
  rw [Int.cast_sum]
  refine Finset.sum_bij (fun i hi => ⟨i, lt_of_lt_of_le (Finset.mem_range.mp hi) hj⟩) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Finset.mem_range.mp hi
  · intro i₁ _ i₂ _ h
    exact congrArg Fin.val h
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact ⟨x.val, Finset.mem_range.mpr hx, rfl⟩
  · intro i hi
    have hij : i < j := Finset.mem_range.mp hi
    have hiN : i < N := lt_of_lt_of_le hij hj
    simp only [hiN, ↓reduceDIte, ssrwStep]
    cases w ⟨i, hiN⟩ <;> norm_num

theorem ssrwWalk_zero (w : ℕ → Bool) : ssrwWalk w 0 = 0 := by
  simp [ssrwWalk]

/-! ### §2.1. Elementary Log-Log Bounds, Geometric Series Tail, and Deterministic Path Transfer -/

private theorem log_log_pos_of_ge_16_st {k : ℕ} (hk : 16 ≤ k) :
    0 < Real.log (Real.log (k : ℝ)) := by
  have he_lt : Real.exp 1 < 272 / 100 := by linarith only [Real.exp_one_lt_d9]
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hpow11 : (Real.exp 1) ^ 11 < 65536 := by
    have h2 : (Real.exp 1) ^ 2 < (272 / 100 : ℝ) ^ 2 := pow_lt_pow_left₀ he_lt he_pos.le (by decide)
    have h4 : (Real.exp 1) ^ 4 < ((272 / 100 : ℝ) ^ 2) ^ 2 := by nlinarith only [h2, sq_nonneg (Real.exp 1)]
    have h8 : (Real.exp 1) ^ 8 < (((272 / 100 : ℝ) ^ 2) ^ 2) ^ 2 := by nlinarith only [h4, pow_nonneg he_pos.le 4]
    have h3 : (Real.exp 1) ^ 3 < (272 / 100 : ℝ) ^ 3 := pow_lt_pow_left₀ he_lt he_pos.le (by decide)
    have h11 : (Real.exp 1) ^ 11 = (Real.exp 1) ^ 8 * (Real.exp 1) ^ 3 := by ring
    have hnum : (((272 / 100 : ℝ) ^ 2) ^ 2) ^ 2 * (272 / 100 : ℝ) ^ 3 < 65536 := by norm_num
    have hmul : (Real.exp 1) ^ 8 * (Real.exp 1) ^ 3 <
        (((272 / 100 : ℝ) ^ 2) ^ 2) ^ 2 * (272 / 100 : ℝ) ^ 3 :=
      mul_lt_mul'' h8 h3 (pow_nonneg he_pos.le 8) (pow_nonneg he_pos.le 3)
    linarith only [h11, hmul, hnum]
  have hlt16 : Real.exp (Real.exp 1) < 16 := by
    have h1 : Real.exp (Real.exp 1) < Real.exp (11 / 4 : ℝ) :=
      Real.exp_lt_exp.mpr (by linarith only [he_lt])
    have h4eq : (Real.exp (11 / 4 : ℝ)) ^ 4 = (Real.exp 1) ^ 11 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
    have hlt4 : (Real.exp (11 / 4 : ℝ)) ^ 4 < (16 : ℝ) ^ 4 := by
      rw [h4eq]; linarith only [hpow11, show (16 : ℝ) ^ 4 = 65536 by norm_num]
    have hlt_114 : Real.exp (11 / 4 : ℝ) < 16 := by
      by_contra hge; push Not at hge
      have : (16 : ℝ) ^ 4 ≤ (Real.exp (11 / 4 : ℝ)) ^ 4 := pow_le_pow_left₀ (by norm_num) hge 4
      linarith only [this, hlt4]
    linarith only [h1, hlt_114]
  have hkR : (16 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hlog_gt1 : 1 < Real.log (k : ℝ) := by
    have h1 := Real.log_lt_log (Real.exp_pos _) (lt_of_lt_of_le hlt16 hkR)
    rw [Real.log_exp] at h1
    linarith only [h1, Real.add_one_le_exp (1 : ℝ)]
  exact Real.log_pos hlog_gt1

private theorem ssrwStrassenScale_pos_st {k : ℕ} (hk : 16 ≤ k) : 0 < ssrwStrassenScale k := by
  unfold ssrwStrassenScale
  exact Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega)))
    (log_log_pos_of_ge_16_st hk))

private theorem ssrwStrassenScale_mono_st {i j : ℕ} (hi : 16 ≤ i) (hij : i ≤ j) :
    ssrwStrassenScale i ≤ ssrwStrassenScale j := by
  unfold ssrwStrassenScale
  refine Real.sqrt_le_sqrt ?_
  have hiR : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_le : Real.log (i : ℝ) ≤ Real.log (j : ℝ) := Real.log_le_log hi_pos hiR
  have hlog_pos : 0 < Real.log (i : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < i by omega))
  have hll_le : Real.log (Real.log (i : ℝ)) ≤ Real.log (Real.log (j : ℝ)) :=
    Real.log_le_log hlog_pos hlog_le
  exact mul_le_mul (by linarith only [hiR]) hll_le (log_log_pos_of_ge_16_st hi).le (by positivity)

/-- Elementary `p`-series tail bound via MVT (zero integrals): for `α > 0` and `2 ≤ n₀ ≤ n₁`,
`∑_{n ∈ [n₀, n₁)} n ^ (-(1 + α)) ≤ ((n₀ - 1) : ℝ) ^ (-α) / α`. -/
private theorem sum_rpow_neg_one_add_le_st {α : ℝ} (hα : 0 < α) {n₀ n₁ : ℕ} (hn₀ : 2 ≤ n₀) :
    ∑ n ∈ Finset.Ico n₀ n₁, (n : ℝ) ^ (-(1 + α)) ≤ ((n₀ : ℝ) - 1) ^ (-α) / α := by
  have hstep : ∀ n : ℕ, 2 ≤ n →
      (n : ℝ) ^ (-(1 + α)) ≤ (((n : ℝ) - 1) ^ (-α) - (n : ℝ) ^ (-α)) / α := by
    intro n hn
    have ha : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith only [this]
    have hab : (n : ℝ) - 1 < (n : ℝ) := by linarith
    let f : ℝ → ℝ := fun x => -(x ^ (-α)) / α
    have hcont : ContinuousOn f (Set.Icc ((n : ℝ) - 1) (n : ℝ)) := by
      refine ContinuousOn.div_const (ContinuousOn.neg ?_) α
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
      exact (Real.continuousAt_rpow_const x (-α) (Or.inl hxpos.ne')).continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ),
        HasDerivAt f (x ^ (-(1 + α))) x := by
      intro x hx
      have hxpos : 0 < x := lt_trans ha hx.1
      have hd := Real.hasDerivAt_rpow_const (p := -α) (Or.inl hxpos.ne')
      have hd2 := (hd.neg).div_const α
      have hsimp : -(-α * x ^ (-α - 1)) / α = x ^ (-(1 + α)) := by
        have h1 : -α - 1 = -(1 + α) := by ring
        rw [h1, neg_mul, neg_neg, mul_div_cancel_left₀ _ hα.ne']
      rw [hsimp] at hd2
      exact hd2
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope f _ hab hcont hderiv
    have hslope : (f (n : ℝ) - f ((n : ℝ) - 1)) / ((n : ℝ) - ((n : ℝ) - 1)) =
        (((n : ℝ) - 1) ^ (-α) - (n : ℝ) ^ (-α)) / α := by
      dsimp only [f]; ring
    rw [hslope] at hmv
    have hc_pos : 0 < c := lt_trans ha hc.1
    have hpow_le : (n : ℝ) ^ (-(1 + α)) ≤ c ^ (-(1 + α)) := by
      have h1 : c ^ (1 + α) ≤ (n : ℝ) ^ (1 + α) :=
        Real.rpow_le_rpow hc_pos.le hc.2.le (by linarith only [hα])
      rw [Real.rpow_neg (by linarith only [ha]), Real.rpow_neg hc_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos _) h1
    linarith only [hpow_le, hmv]
  by_cases hle : n₀ ≤ n₁
  · have hsum_le : ∑ n ∈ Finset.Ico n₀ n₁, (n : ℝ) ^ (-(1 + α)) ≤
        ∑ n ∈ Finset.Ico n₀ n₁, (((n : ℝ) - 1) ^ (-α) - (n : ℝ) ^ (-α)) / α :=
      Finset.sum_le_sum fun n hn => hstep n (le_trans hn₀ (Finset.mem_Ico.mp hn).1)
    have htel : ∑ n ∈ Finset.Ico n₀ n₁, (((n : ℝ) - 1) ^ (-α) - (n : ℝ) ^ (-α)) / α =
        (((n₀ : ℝ) - 1) ^ (-α) - ((n₁ : ℝ) - 1) ^ (-α)) / α := by
      rw [← Finset.sum_div]
      congr 1
      have hshift : ∑ n ∈ Finset.Ico n₀ n₁, (((n : ℝ) - 1) ^ (-α) - (n : ℝ) ^ (-α)) =
          -∑ k ∈ Finset.range (n₁ - n₀),
            ((((n₀ + (k + 1) : ℕ) : ℝ) - 1) ^ (-α) - (((n₀ + k : ℕ) : ℝ) - 1) ^ (-α)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_nbij' (fun n => n - n₀) (fun k => n₀ + k) ?_ ?_ ?_ ?_ ?_
        · intro n hn; simp only [Finset.mem_Ico, Finset.mem_range] at hn ⊢; omega
        · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
        · intro n hn; simp only [Finset.mem_Ico] at hn; omega
        · intro k _; omega
        · intro n hn
          have h1 : n₀ + (n - n₀) = n := by have := (Finset.mem_Ico.mp hn).1; omega
          have h2 : n₀ + (n - n₀ + 1) = n + 1 := by omega
          rw [h1, h2, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]; ring
      rw [hshift, Finset.sum_range_sub (fun k => (((n₀ + k : ℕ) : ℝ) - 1) ^ (-α)) (n₁ - n₀)]
      have h2 : n₀ + (n₁ - n₀) = n₁ := by omega
      rw [h2]; simp only [Nat.add_zero]; ring
    have hnn : 0 ≤ ((n₁ : ℝ) - 1) ^ (-α) / α := by
      have hn1 : (1 : ℝ) ≤ (n₁ : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n₁ : ℝ) := Nat.cast_le.mpr (le_trans hn₀ hle)
        linarith only [this]
      exact div_nonneg (Real.rpow_nonneg (by linarith only [hn1]) _) hα.le
    rw [htel, sub_div] at hsum_le
    linarith only [hsum_le, hnn]
  · have hemp : Finset.Ico n₀ n₁ = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    have ha : (0 : ℝ) < (n₀ : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n₀ : ℝ) := Nat.cast_le.mpr hn₀
      linarith only [this]
    exact div_nonneg (Real.rpow_nonneg ha.le _) hα.le

/-- **Deterministic Upper Path Transfer**: if `a 0 = 0`, the `m`-grid energy of `a(idx j) / sc`
is `≤ 1 + δ`, and the intra-block oscillation of `a / sc` on every block `[idx j, idx (j + 1)]`
is `≤ ε₁`, then `g^* := pwLinearOnGrid m (fun j => a (idx j) / (sc * √(1 + δ)))` lies in
`K_Strassen` and approximates `t ↦ seqLinInterp a (t * k) / sc` within
`2 ε₁ + δ + 2 / √m + 2 / √k` uniformly on `[0, 1]`! -/
private theorem path_approx_of_energy_and_osc_st {a : ℕ → ℝ} (ha0 : a 0 = 0) {sc δ ε₁ : ℝ}
    (hsc : 0 < sc) (hδ : 0 < δ) (hε₁ : 0 ≤ ε₁) {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (idx : ℕ → ℕ) (hidx0 : idx 0 = 0) (hidxm : idx m = k)
    (_hidx_mono : ∀ j < m, idx j ≤ idx (j + 1))
    (hidx_grid : ∀ j ≤ m, |(idx j : ℝ) / (k : ℝ) - (j : ℝ) / (m : ℝ)| ≤ 1 / (k : ℝ))
    (hen : gridEnergy m (fun j => a (idx j) / sc) ≤ 1 + δ)
    (hosc : ∀ j < m, ∀ r, idx j ≤ r → r ≤ idx (j + 1) → |a r - a (idx j)| / sc ≤ ε₁) :
    ∃ g : ℝ → ℝ, InStrassenBall g ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |seqLinInterp a (t * (k : ℝ)) / sc - g t| ≤
          2 * ε₁ + δ + 2 / Real.sqrt (m : ℝ) + 2 / Real.sqrt (k : ℝ) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  set c : ℝ := Real.sqrt (1 + δ)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by linarith only [hδ])
  have hc_sq : c ^ 2 = 1 + δ := Real.sq_sqrt (by linarith only [hδ])
  let v : ℕ → ℝ := fun j => a (idx j) / (sc * c)
  have hv0 : v 0 = 0 := by simp [v, hidx0, ha0]
  have hv_en : gridEnergy m v ≤ 1 := by
    have heq : gridEnergy m v = gridEnergy m (fun j => a (idx j) / sc) / c ^ 2 := by
      unfold gridEnergy
      rw [mul_div_assoc, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [v]
      field_simp [hsc.ne', hc_pos.ne']
    rw [heq, hc_sq]
    exact (div_le_one (by linarith only [hδ])).mpr hen
  let g : ℝ → ℝ := pwLinearOnGrid m v
  have hg : InStrassenBall g := pwLinearOnGrid_mem_strassenBall hm hv0 hv_en
  refine ⟨g, hg, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have htk0 : 0 ≤ t * (k : ℝ) := mul_nonneg ht0 hkpos.le
  set r : ℕ := ⌊t * (k : ℝ)⌋₊
  have hr_le : r ≤ k := Nat.floor_le_of_le (by nlinarith only [ht1, hkpos])
  -- Pointwise bound at any integer `q ≤ k`: `|a q / sc - g (q / k)| ≤ ε₁ + δ + 1/√m + 1/√k`.
  have hpt : ∀ q ≤ k, |a q / sc - g ((q : ℝ) / (k : ℝ))| ≤
      ε₁ + δ + 1 / Real.sqrt (m : ℝ) + 1 / Real.sqrt (k : ℝ) := by
    intro q hqk
    -- Find `j < m` with `idx j ≤ q ≤ idx (j + 1)` via the largest `j < m` with `idx j ≤ q`.
    have hex : ∃ j < m, idx j ≤ q ∧ q ≤ idx (j + 1) := by
      have hmem0 : 0 ∈ (Finset.range m).filter (fun j => idx j ≤ q) := by
        simp only [Finset.mem_filter, Finset.mem_range, hidx0]
        exact ⟨by omega, Nat.zero_le q⟩
      set S := (Finset.range m).filter (fun j => idx j ≤ q)
      set j := S.max' ⟨0, hmem0⟩
      have hj_mem : j ∈ S := Finset.max'_mem S ⟨0, hmem0⟩
      have hj_lt : j < m := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
      have hj_le : idx j ≤ q := (Finset.mem_filter.mp hj_mem).2
      refine ⟨j, hj_lt, hj_le, ?_⟩
      by_cases hlast : j + 1 = m
      · rw [hlast, hidxm]; exact hqk
      · by_contra hgt; push Not at hgt
        have hmem1 : j + 1 ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, hgt.le⟩
        have hle1 := Finset.le_max' S (j + 1) hmem1
        omega
    rcases hex with ⟨j, hjm, hjlo, hjhi⟩
    have hosc_q : |a q / sc - a (idx j) / sc| ≤ ε₁ := by
      have h1 : a q / sc - a (idx j) / sc = (a q - a (idx j)) / sc := by ring
      rw [h1, abs_div, abs_of_pos hsc]
      exact hosc j hjm q hjlo hjhi
    have hg_j : g ((j : ℝ) / (m : ℝ)) = v j := pwLinearOnGrid_at_grid hm v hjm.le
    have hv_le1 : |v j| ≤ 1 := by
      rw [← hg_j]
      exact hg.abs_le_one (by positivity) ((div_le_one hmpos).mpr (Nat.cast_le.mpr hjm.le))
    have hscale_err : |a (idx j) / sc - g ((j : ℝ) / (m : ℝ))| ≤ δ := by
      rw [hg_j]
      have h1 : a (idx j) / sc - v j = (c - 1) * v j := by
        dsimp only [v]; field_simp [hsc.ne', hc_pos.ne']
      have hc_ge1 : 1 ≤ c := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hδ])
      have hc_le : c - 1 ≤ δ := by
        have hsq : c ^ 2 - 1 = δ := by linarith only [hc_sq]
        have hfac : (c - 1) * (c + 1) = δ := by nlinarith only [hsq]
        nlinarith only [hfac, hc_ge1]
      rw [h1, abs_mul, abs_of_nonneg (by linarith only [hc_ge1])]
      nlinarith only [hv_le1, hc_le, hc_ge1, hδ, abs_nonneg (v j)]
    have hdist : |(q : ℝ) / (k : ℝ) - (j : ℝ) / (m : ℝ)| ≤ 1 / (m : ℝ) + 1 / (k : ℝ) := by
      have hqlo : (idx j : ℝ) / (k : ℝ) ≤ (q : ℝ) / (k : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hjlo) hkpos.le
      have hqhi : (q : ℝ) / (k : ℝ) ≤ (idx (j + 1) : ℝ) / (k : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hjhi) hkpos.le
      have hgj0 := abs_le.mp (hidx_grid j hjm.le)
      have hgj1 := abs_le.mp (hidx_grid (j + 1) (by omega))
      have hgap : ((j + 1 : ℕ) : ℝ) / (m : ℝ) - (j : ℝ) / (m : ℝ) = 1 / (m : ℝ) := by
        push_cast; ring
      have h1m_pos : 0 < 1 / (m : ℝ) := by positivity
      exact abs_le.mpr ⟨by linarith only [hqlo, hgj0.1, h1m_pos],
        by linarith only [hqhi, hgj1.2, hgap]⟩
    have hhold : |g ((q : ℝ) / (k : ℝ)) - g ((j : ℝ) / (m : ℝ))| ≤
        1 / Real.sqrt (m : ℝ) + 1 / Real.sqrt (k : ℝ) := by
      have hq0 : 0 ≤ (q : ℝ) / (k : ℝ) := by positivity
      have hq1 : (q : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hkpos).mpr (Nat.cast_le.mpr hqk)
      have hj0 : 0 ≤ (j : ℝ) / (m : ℝ) := by positivity
      have hj1 : (j : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hmpos).mpr (Nat.cast_le.mpr hjm.le)
      calc |g ((q : ℝ) / (k : ℝ)) - g ((j : ℝ) / (m : ℝ))|
          ≤ Real.sqrt |(q : ℝ) / (k : ℝ) - (j : ℝ) / (m : ℝ)| := hg.holder_half hq0 hq1 hj0 hj1
        _ ≤ Real.sqrt (1 / (m : ℝ) + 1 / (k : ℝ)) := Real.sqrt_le_sqrt hdist
        _ ≤ Real.sqrt (1 / (m : ℝ)) + Real.sqrt (1 / (k : ℝ)) := by
            have hsq : Real.sqrt (1 / (m : ℝ) + 1 / (k : ℝ)) ^ 2 ≤
                (Real.sqrt (1 / (m : ℝ)) + Real.sqrt (1 / (k : ℝ))) ^ 2 := by
              rw [Real.sq_sqrt (by positivity)]
              have h1 : Real.sqrt (1 / (m : ℝ)) ^ 2 = 1 / (m : ℝ) := Real.sq_sqrt (by positivity)
              have h2 : Real.sqrt (1 / (k : ℝ)) ^ 2 = 1 / (k : ℝ) := Real.sq_sqrt (by positivity)
              have h3 : 0 ≤ Real.sqrt (1 / (m : ℝ)) * Real.sqrt (1 / (k : ℝ)) := by positivity
              nlinarith only [h1, h2, h3]
            nlinarith only [hsq, Real.sqrt_nonneg (1 / (m : ℝ) + 1 / (k : ℝ)),
              Real.sqrt_nonneg (1 / (m : ℝ)), Real.sqrt_nonneg (1 / (k : ℝ))]
        _ = 1 / Real.sqrt (m : ℝ) + 1 / Real.sqrt (k : ℝ) := by
            rw [Real.sqrt_div zero_le_one, Real.sqrt_div zero_le_one, Real.sqrt_one]
    have htri1 := abs_sub_le (a q / sc) (a (idx j) / sc) (g ((j : ℝ) / (m : ℝ)))
    have htri2 := abs_sub_le (a q / sc) (g ((j : ℝ) / (m : ℝ))) (g ((q : ℝ) / (k : ℝ)))
    rw [abs_sub_comm (g ((j : ℝ) / (m : ℝ))) (g ((q : ℝ) / (k : ℝ)))] at htri2
    linarith only [htri1, htri2, hosc_q, hscale_err, hhold]
  -- Handle `t = 1` vs `t < 1` cleanly (`r = k` vs `r + 1 ≤ k`).
  by_cases ht_eq : t = 1
  · subst ht_eq
    rw [one_mul, seqLinInterp_nat]
    have h1 := hpt k le_rfl
    rw [div_self hkpos.ne'] at h1
    have hrtm : 0 ≤ 1 / Real.sqrt (m : ℝ) := by positivity
    have hrtk : 0 ≤ 1 / Real.sqrt (k : ℝ) := by positivity
    linarith only [h1, hε₁, hrtm, hrtk,
      show 2 / Real.sqrt (m : ℝ) = 2 * (1 / Real.sqrt (m : ℝ)) by ring,
      show 2 / Real.sqrt (k : ℝ) = 2 * (1 / Real.sqrt (k : ℝ)) by ring]
  · have ht_lt : t < 1 := lt_of_le_of_ne ht1 ht_eq
    have hr1_le : r + 1 ≤ k := by
      have hlt : t * (k : ℝ) < (k : ℝ) := by nlinarith only [ht_lt, hkpos]
      have hr_lt : r < k := (Nat.floor_lt htk0).mpr hlt
      omega
    have hlin := seqLinInterp_sub_abs_le (fun q => a q / sc) htk0 (g t)
    have hlin_eq : seqLinInterp a (t * (k : ℝ)) / sc = seqLinInterp (fun q => a q / sc) (t * (k : ℝ)) := by
      unfold seqLinInterp
      by_cases hx0 : t * (k : ℝ) ≤ 0
      · simp only [hx0, ↓reduceIte]
      · simp only [hx0, ↓reduceIte]; ring
    rw [hlin_eq]
    have hstep_b : ∀ q : ℕ, q ≤ k → |(q : ℝ) / (k : ℝ) - t| ≤ 1 / (k : ℝ) →
        |a q / sc - g t| ≤ 2 * ε₁ + δ + 2 / Real.sqrt (m : ℝ) + 2 / Real.sqrt (k : ℝ) := by
      intro q hqk hqt
      have h1 := hpt q hqk
      have h2 : |g ((q : ℝ) / (k : ℝ)) - g t| ≤ 1 / Real.sqrt (k : ℝ) := by
        have hq0 : 0 ≤ (q : ℝ) / (k : ℝ) := by positivity
        have hq1 : (q : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hkpos).mpr (Nat.cast_le.mpr hqk)
        calc |g ((q : ℝ) / (k : ℝ)) - g t|
            ≤ Real.sqrt |(q : ℝ) / (k : ℝ) - t| := hg.holder_half hq0 hq1 ht0 ht1
          _ ≤ Real.sqrt (1 / (k : ℝ)) := Real.sqrt_le_sqrt hqt
          _ = 1 / Real.sqrt (k : ℝ) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      have htri := abs_sub_le (a q / sc) (g ((q : ℝ) / (k : ℝ))) (g t)
      have hrtm : 0 ≤ 1 / Real.sqrt (m : ℝ) := by positivity
      linarith only [htri, h1, h2, hε₁, hrtm,
        show 2 / Real.sqrt (m : ℝ) = 2 * (1 / Real.sqrt (m : ℝ)) by ring,
        show 2 / Real.sqrt (k : ℝ) = 2 * (1 / Real.sqrt (k : ℝ)) by ring]
    have hr_dist : |(r : ℝ) / (k : ℝ) - t| ≤ 1 / (k : ℝ) := by
      have hlo : (r : ℝ) ≤ t * (k : ℝ) := Nat.floor_le htk0
      have hhi : t * (k : ℝ) < (r : ℝ) + 1 := Nat.lt_floor_add_one (t * (k : ℝ))
      rw [abs_le]
      constructor
      · rw [show (r : ℝ) / (k : ℝ) - t = ((r : ℝ) - t * (k : ℝ)) / (k : ℝ) by field_simp [hkpos.ne']]
        rw [show -(1 / (k : ℝ)) = (-1) / (k : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by linarith only [hhi]) hkpos.le
      · rw [show (r : ℝ) / (k : ℝ) - t = ((r : ℝ) - t * (k : ℝ)) / (k : ℝ) by field_simp [hkpos.ne']]
        exact div_le_div_of_nonneg_right (by linarith only [hlo]) hkpos.le
    have hr1_dist : |((r + 1 : ℕ) : ℝ) / (k : ℝ) - t| ≤ 1 / (k : ℝ) := by
      have hlo : (r : ℝ) ≤ t * (k : ℝ) := Nat.floor_le htk0
      have hhi : t * (k : ℝ) < (r : ℝ) + 1 := Nat.lt_floor_add_one (t * (k : ℝ))
      rw [abs_le]
      constructor
      · rw [show ((r + 1 : ℕ) : ℝ) / (k : ℝ) - t = (((r : ℝ) + 1) - t * (k : ℝ)) / (k : ℝ) by
          push_cast; field_simp [hkpos.ne']]
        have : (0 : ℝ) ≤ (((r : ℝ) + 1) - t * (k : ℝ)) / (k : ℝ) :=
          div_nonneg (by linarith only [hhi]) hkpos.le
        linarith only [this, show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity]
      · rw [show ((r + 1 : ℕ) : ℝ) / (k : ℝ) - t = (((r : ℝ) + 1) - t * (k : ℝ)) / (k : ℝ) by
          push_cast; field_simp [hkpos.ne']]
        exact div_le_div_of_nonneg_right (by linarith only [hlo]) hkpos.le
    exact le_trans hlin (max_le (hstep_b r hr_le hr_dist) (hstep_b (r + 1) hr1_le hr1_dist))

/-- **Deterministic Lower Path Transfer**: if `g ∈ K_Strassen`, `h := (1 - η) * gridInterp m g`,
the initial prefix `[0, idx 0]` satisfies `|a r| / sc ≤ ε₁`, each of the `m` block increments
`a (idx (j + 1)) - a (idx j)` hits `h ((j + 1) / m) - h (j / m)` within `ε₂ / m`, and each block
oscillation is `≤ ε₃`, then `seqLinInterp a (t * k) / sc` stays uniformly close to `g t` on `[0, 1]`! -/
private theorem path_close_to_target_of_block_hits_st {g : ℝ → ℝ} (hg : InStrassenBall g)
    {a : ℕ → ℝ} {sc η ε₁ ε₂ ε₃ : ℝ} (hsc : 0 < sc) (hη0 : 0 ≤ η) (_hη1 : η ≤ 1)
    (_hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hε₃ : 0 ≤ ε₃) {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (idx : ℕ → ℕ) (_hidx_le : idx 0 ≤ k) (hidxm : idx m = k)
    (_hidx_mono : ∀ j < m, idx j ≤ idx (j + 1))
    (hidx_grid : ∀ j ≤ m, |(idx j : ℝ) / (k : ℝ) - (j : ℝ) / (m : ℝ)| ≤ 2 / (m : ℝ))
    (hpref : ∀ r ≤ idx 0, |a r| / sc ≤ ε₁)
    (hhit : ∀ j < m,
      |(a (idx (j + 1)) - a (idx j)) / sc -
        (1 - η) * (g (((j + 1 : ℕ) : ℝ) / (m : ℝ)) - g ((j : ℝ) / (m : ℝ)))| ≤ ε₂ / (m : ℝ))
    (hosc : ∀ j < m, ∀ r, idx j ≤ r → r ≤ idx (j + 1) → |a r - a (idx j)| / sc ≤ ε₃) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |seqLinInterp a (t * (k : ℝ)) / sc - g t| ≤
        ε₁ + ε₂ + ε₃ + η + 3 / Real.sqrt (m : ℝ) + 1 / Real.sqrt (k : ℝ) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Telescoping endpoint closeness: for every `j ≤ m`, `|a (idx j) / sc - (1 - η) * g (j / m)| ≤ ε₁ + ε₂`.
  have hend : ∀ j ≤ m, |a (idx j) / sc - (1 - η) * g ((j : ℝ) / (m : ℝ))| ≤ ε₁ + ε₂ := by
    have hstep : ∀ j ≤ m,
        |a (idx j) / sc - (1 - η) * g ((j : ℝ) / (m : ℝ))| ≤ ε₁ + (j : ℝ) * (ε₂ / (m : ℝ)) := by
      intro j
      induction j with
      | zero =>
          intro _
          simp only [Nat.cast_zero, zero_div, hg.1, mul_zero, sub_zero, zero_mul, add_zero]
          rw [abs_div, abs_of_pos hsc]
          exact hpref (idx 0) le_rfl
      | succ j ih =>
          intro hj
          have hjm : j < m := by omega
          have hih := ih hjm.le
          have hinc := hhit j hjm
          have hdiff : a (idx (j + 1)) / sc - (1 - η) * g (((j + 1 : ℕ) : ℝ) / (m : ℝ)) =
              (a (idx j) / sc - (1 - η) * g ((j : ℝ) / (m : ℝ))) +
              ((a (idx (j + 1)) - a (idx j)) / sc -
                (1 - η) * (g (((j + 1 : ℕ) : ℝ) / (m : ℝ)) - g ((j : ℝ) / (m : ℝ)))) := by ring
          rw [hdiff]
          have htri := abs_add_le
            (a (idx j) / sc - (1 - η) * g ((j : ℝ) / (m : ℝ)))
            ((a (idx (j + 1)) - a (idx j)) / sc -
              (1 - η) * (g (((j + 1 : ℕ) : ℝ) / (m : ℝ)) - g ((j : ℝ) / (m : ℝ))))
          have hcast : ((j + 1 : ℕ) : ℝ) * (ε₂ / (m : ℝ)) = (j : ℝ) * (ε₂ / (m : ℝ)) + ε₂ / (m : ℝ) := by
            push_cast; ring
          linarith only [htri, hih, hinc, hcast]
    intro j hj
    have h1 := hstep j hj
    have h2 : (j : ℝ) * (ε₂ / (m : ℝ)) ≤ ε₂ := by
      have hjle : (j : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hmpos).mpr (Nat.cast_le.mpr hj)
      have heq : (j : ℝ) * (ε₂ / (m : ℝ)) = ((j : ℝ) / (m : ℝ)) * ε₂ := by ring
      rw [heq]; nlinarith only [hjle, hε₂]
    linarith only [h1, h2]
  -- Pointwise closeness at any integer `q ≤ k`.
  have hpt : ∀ q ≤ k, |a q / sc - g ((q : ℝ) / (k : ℝ))| ≤
      ε₁ + ε₂ + ε₃ + η + 3 / Real.sqrt (m : ℝ) := by
    intro q hqk
    have hq0 : 0 ≤ (q : ℝ) / (k : ℝ) := by positivity
    have hq1 : (q : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hkpos).mpr (Nat.cast_le.mpr hqk)
    by_cases hq_pref : q ≤ idx 0
    · have haq : |a q / sc| ≤ ε₁ := by rw [abs_div, abs_of_pos hsc]; exact hpref q hq_pref
      have hq_small : (q : ℝ) / (k : ℝ) ≤ 2 / (m : ℝ) := by
        have h1 : (q : ℝ) / (k : ℝ) ≤ (idx 0 : ℝ) / (k : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hq_pref) hkpos.le
        have h2 := abs_le.mp (hidx_grid 0 (Nat.zero_le m))
        simp only [Nat.cast_zero, zero_div, sub_zero] at h2
        linarith only [h1, h2.2]
      have hgq : |g ((q : ℝ) / (k : ℝ))| ≤ 3 / Real.sqrt (m : ℝ) := by
        calc |g ((q : ℝ) / (k : ℝ))| ≤ Real.sqrt ((q : ℝ) / (k : ℝ)) := hg.abs_le_sqrt hq0 hq1
          _ ≤ Real.sqrt (2 / (m : ℝ)) := Real.sqrt_le_sqrt hq_small
          _ ≤ Real.sqrt (9 / (m : ℝ)) := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by norm_num) hmpos.le)
          _ = 3 / Real.sqrt (m : ℝ) := by
              rw [Real.sqrt_div (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have htri := abs_sub_le (a q / sc) 0 (g ((q : ℝ) / (k : ℝ)))
      rw [sub_zero, zero_sub, abs_neg] at htri
      linarith only [htri, haq, hgq, hε₂, hε₃, hη0]
    · push Not at hq_pref
      have hex : ∃ j < m, idx j ≤ q ∧ q ≤ idx (j + 1) := by
        have hmem0 : 0 ∈ (Finset.range m).filter (fun j => idx j ≤ q) := by
          simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hq_pref.le⟩
        set S := (Finset.range m).filter (fun j => idx j ≤ q)
        set j := S.max' ⟨0, hmem0⟩
        have hj_mem : j ∈ S := Finset.max'_mem S ⟨0, hmem0⟩
        have hj_lt : j < m := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
        have hj_le : idx j ≤ q := (Finset.mem_filter.mp hj_mem).2
        refine ⟨j, hj_lt, hj_le, ?_⟩
        by_cases hlast : j + 1 = m
        · rw [hlast, hidxm]; exact hqk
        · by_contra hgt; push Not at hgt
          have hmem1 : j + 1 ∈ S := by
            simp only [S, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hgt.le⟩
          have hle1 := Finset.le_max' S (j + 1) hmem1
          omega
      rcases hex with ⟨j, hjm, hjlo, hjhi⟩
      have hosc_q : |a q / sc - a (idx j) / sc| ≤ ε₃ := by
        rw [show a q / sc - a (idx j) / sc = (a q - a (idx j)) / sc by ring, abs_div, abs_of_pos hsc]
        exact hosc j hjm q hjlo hjhi
      have hend_j := hend j hjm.le
      have hj0 : 0 ≤ (j : ℝ) / (m : ℝ) := by positivity
      have hj1 : (j : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hmpos).mpr (Nat.cast_le.mpr hjm.le)
      have hη_err : |(1 - η) * g ((j : ℝ) / (m : ℝ)) - g ((j : ℝ) / (m : ℝ))| ≤ η := by
        rw [show (1 - η) * g ((j : ℝ) / (m : ℝ)) - g ((j : ℝ) / (m : ℝ)) =
          -(η * g ((j : ℝ) / (m : ℝ))) by ring, abs_neg, abs_mul, abs_of_nonneg hη0]
        have hg1 := hg.abs_le_one hj0 hj1
        nlinarith only [hg1, hη0]
      have hdist : |(q : ℝ) / (k : ℝ) - (j : ℝ) / (m : ℝ)| ≤ 3 / (m : ℝ) := by
        have hqlo : (idx j : ℝ) / (k : ℝ) ≤ (q : ℝ) / (k : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hjlo) hkpos.le
        have hqhi : (q : ℝ) / (k : ℝ) ≤ (idx (j + 1) : ℝ) / (k : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hjhi) hkpos.le
        have hgj0 := abs_le.mp (hidx_grid j hjm.le)
        have hgj1 := abs_le.mp (hidx_grid (j + 1) (by omega))
        have hgap : ((j + 1 : ℕ) : ℝ) / (m : ℝ) - (j : ℝ) / (m : ℝ) = 1 / (m : ℝ) := by
          push_cast; ring
        have h1m_pos : 0 < 1 / (m : ℝ) := by positivity
        have h2m : 2 / (m : ℝ) = 2 * (1 / (m : ℝ)) := by ring
        have h3m : 3 / (m : ℝ) = 3 * (1 / (m : ℝ)) := by ring
        exact abs_le.mpr ⟨by linarith only [hqlo, hgj0.1, h1m_pos, h2m, h3m],
          by linarith only [hqhi, hgj1.2, hgap, h2m, h3m]⟩
      have hhold : |g ((j : ℝ) / (m : ℝ)) - g ((q : ℝ) / (k : ℝ))| ≤ 3 / Real.sqrt (m : ℝ) := by
        rw [abs_sub_comm]
        calc |g ((q : ℝ) / (k : ℝ)) - g ((j : ℝ) / (m : ℝ))|
            ≤ Real.sqrt |(q : ℝ) / (k : ℝ) - (j : ℝ) / (m : ℝ)| := hg.holder_half hq0 hq1 hj0 hj1
          _ ≤ Real.sqrt (3 / (m : ℝ)) := Real.sqrt_le_sqrt hdist
          _ ≤ Real.sqrt (9 / (m : ℝ)) := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by norm_num) hmpos.le)
          _ = 3 / Real.sqrt (m : ℝ) := by
              rw [Real.sqrt_div (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have htri1 := abs_sub_le (a q / sc) (a (idx j) / sc) ((1 - η) * g ((j : ℝ) / (m : ℝ)))
      have htri2 := abs_sub_le (a q / sc) ((1 - η) * g ((j : ℝ) / (m : ℝ))) (g ((j : ℝ) / (m : ℝ)))
      have htri3 := abs_sub_le (a q / sc) (g ((j : ℝ) / (m : ℝ))) (g ((q : ℝ) / (k : ℝ)))
      linarith only [htri1, htri2, htri3, hosc_q, hend_j, hη_err, hhold]
  -- Extend from grid integers `q ≤ k` to all `t ∈ [0, 1]` via `seqLinInterp_sub_abs_le`.
  intro t ht
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have htk0 : 0 ≤ t * (k : ℝ) := mul_nonneg ht0 hkpos.le
  by_cases ht_eq : t = 1
  · subst ht_eq
    rw [one_mul, seqLinInterp_nat]
    have h1 := hpt k le_rfl
    rw [div_self hkpos.ne'] at h1
    linarith only [h1, show (0 : ℝ) ≤ 1 / Real.sqrt (k : ℝ) by positivity]
  · have ht_lt : t < 1 := lt_of_le_of_ne ht1 ht_eq
    set r : ℕ := ⌊t * (k : ℝ)⌋₊
    have hr_le : r ≤ k := Nat.floor_le_of_le (by nlinarith only [ht1, hkpos])
    have hr1_le : r + 1 ≤ k := by
      have hlt : t * (k : ℝ) < (k : ℝ) := by nlinarith only [ht_lt, hkpos]
      have hr_lt : r < k := (Nat.floor_lt htk0).mpr hlt
      omega
    have hlin_eq : seqLinInterp a (t * (k : ℝ)) / sc = seqLinInterp (fun q => a q / sc) (t * (k : ℝ)) := by
      unfold seqLinInterp
      by_cases hx0 : t * (k : ℝ) ≤ 0
      · simp only [hx0, ↓reduceIte]
      · simp only [hx0, ↓reduceIte]; ring
    rw [hlin_eq]
    have hstep_b : ∀ q : ℕ, q ≤ k → |(q : ℝ) / (k : ℝ) - t| ≤ 1 / (k : ℝ) →
        |a q / sc - g t| ≤ ε₁ + ε₂ + ε₃ + η + 3 / Real.sqrt (m : ℝ) + 1 / Real.sqrt (k : ℝ) := by
      intro q hqk hqt
      have h1 := hpt q hqk
      have h2 : |g ((q : ℝ) / (k : ℝ)) - g t| ≤ 1 / Real.sqrt (k : ℝ) := by
        have hq0 : 0 ≤ (q : ℝ) / (k : ℝ) := by positivity
        have hq1 : (q : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hkpos).mpr (Nat.cast_le.mpr hqk)
        calc |g ((q : ℝ) / (k : ℝ)) - g t|
            ≤ Real.sqrt |(q : ℝ) / (k : ℝ) - t| := hg.holder_half hq0 hq1 ht0 ht1
          _ ≤ Real.sqrt (1 / (k : ℝ)) := Real.sqrt_le_sqrt hqt
          _ = 1 / Real.sqrt (k : ℝ) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      have htri := abs_sub_le (a q / sc) (g ((q : ℝ) / (k : ℝ))) (g t)
      linarith only [htri, h1, h2]
    have hr_dist : |(r : ℝ) / (k : ℝ) - t| ≤ 1 / (k : ℝ) := by
      have hlo : (r : ℝ) ≤ t * (k : ℝ) := Nat.floor_le htk0
      have hhi : t * (k : ℝ) < (r : ℝ) + 1 := Nat.lt_floor_add_one (t * (k : ℝ))
      rw [abs_le]
      constructor
      · rw [show (r : ℝ) / (k : ℝ) - t = ((r : ℝ) - t * (k : ℝ)) / (k : ℝ) by field_simp [hkpos.ne'],
          show -(1 / (k : ℝ)) = (-1) / (k : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by linarith only [hhi]) hkpos.le
      · rw [show (r : ℝ) / (k : ℝ) - t = ((r : ℝ) - t * (k : ℝ)) / (k : ℝ) by field_simp [hkpos.ne']]
        exact div_le_div_of_nonneg_right (by linarith only [hlo]) hkpos.le
    have hr1_dist : |((r + 1 : ℕ) : ℝ) / (k : ℝ) - t| ≤ 1 / (k : ℝ) := by
      have hlo : (r : ℝ) ≤ t * (k : ℝ) := Nat.floor_le htk0
      have hhi : t * (k : ℝ) < (r : ℝ) + 1 := Nat.lt_floor_add_one (t * (k : ℝ))
      rw [abs_le]
      constructor
      · rw [show ((r + 1 : ℕ) : ℝ) / (k : ℝ) - t = (((r : ℝ) + 1) - t * (k : ℝ)) / (k : ℝ) by
          push_cast; field_simp [hkpos.ne']]
        have : (0 : ℝ) ≤ (((r : ℝ) + 1) - t * (k : ℝ)) / (k : ℝ) :=
          div_nonneg (by linarith only [hhi]) hkpos.le
        linarith only [this, show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity]
      · rw [show ((r + 1 : ℕ) : ℝ) / (k : ℝ) - t = (((r : ℝ) + 1) - t * (k : ℝ)) / (k : ℝ) by
          push_cast; field_simp [hkpos.ne']]
        exact div_le_div_of_nonneg_right (by linarith only [hlo]) hkpos.le
    exact le_trans (seqLinInterp_sub_abs_le (fun q => a q / sc) htk0 (g t))
      (max_le (hstep_b r hr_le hr_dist) (hstep_b (r + 1) hr1_le hr1_dist))

/-! ### §2.2. Abstract Cartesian-Box Energy Tail & Binomial Chebyshev Moderate-Deviation Tilt -/

/-- **Universal Cartesian-Box Energy Tail Lemma**: for ANY subadditive probability functional `P`
and `m` random variables `Z : Fin m → Ω → ℝ` satisfying independent Gaussian box domination
`P (∀ i, b i ≤ |Z i ω|) ≤ ∏ i, (2 * exp (-c_tail * (b i)^2))` on `[0, 2]^m` and extreme tail
`P (2 < |Z i ω|) ≤ p_ext`, the sum-of-squares upper tail satisfies
`P (1 + δ < ∑ i, (Z i ω)^2) ≤ m * p_ext + (2 M)^m * exp (-c_tail * (1 + δ / 2))`! -/
private theorem abstract_cartesian_box_energy_tail_st {Ω : Type*}
    (P : (Ω → Prop) → ℝ)
    (hP_mono : ∀ {E F : Ω → Prop}, (∀ ω, E ω → F ω) → P E ≤ P F)
    (hP_union : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (E : ι → Ω → Prop),
      P (fun ω => ∃ i ∈ s, E i ω) ≤ ∑ i ∈ s, P (E i))
    {m : ℕ} (hm : 1 ≤ m) {δ c_tail p_ext : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c_tail)
    (Z : Fin m → Ω → ℝ)
    (h_ext : ∀ i : Fin m, P (fun ω => 2 < |Z i ω|) ≤ p_ext)
    (h_box : ∀ b : Fin m → ℝ, (∀ i, 0 ≤ b i ∧ b i ≤ 2) →
      P (fun ω => ∀ i : Fin m, b i ≤ |Z i ω|) ≤
        ∏ i : Fin m, (2 * Real.exp (-(c_tail * (b i) ^ 2)))) :
    let M : ℕ := ⌈24 * (m : ℝ) / δ⌉₊ + 2
    P (fun ω => 1 + δ < ∑ i : Fin m, (Z i ω) ^ 2) ≤
      (m : ℝ) * p_ext + (2 * (M : ℝ)) ^ m * Real.exp (-(c_tail * (1 + δ / 2))) := by
  intro M
  have hM2 : 2 ≤ M := by dsimp only [M]; omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have h12M : 12 * (m : ℝ) / (M : ℝ) ≤ δ / 2 := by
    have hMge : 24 * (m : ℝ) / δ ≤ (M : ℝ) := by
      have hfl := Nat.le_ceil (24 * (m : ℝ) / δ)
      dsimp only [M]; push_cast; linarith only [hfl]
    rw [div_le_iff₀ hMpos]
    have h1 := (div_le_iff₀ hδ).mp hMge
    linarith only [h1]
  -- Split `{1 + δ < ∑ Z_i^2}` into extreme tail `∃ i, 2 < |Z_i|` and bad grid boxes.
  let badBoxes : Finset (Fin m → Fin M) :=
    Finset.univ.filter (fun a => 1 + δ / 2 < ∑ i : Fin m, (2 * ((a i).val : ℝ) / (M : ℝ)) ^ 2)
  have hcover : ∀ ω, 1 + δ < ∑ i : Fin m, (Z i ω) ^ 2 →
      (∃ i ∈ (Finset.univ : Finset (Fin m)), 2 < |Z i ω|) ∨
      (∃ a ∈ badBoxes, ∀ i : Fin m, 2 * ((a i).val : ℝ) / (M : ℝ) ≤ |Z i ω|) := by
    intro ω hsum
    by_cases hext : ∃ i : Fin m, 2 < |Z i ω|
    · left; rcases hext with ⟨i, hi⟩; exact ⟨i, Finset.mem_univ i, hi⟩
    · right
      push Not at hext
      let a : Fin m → Fin M := fun i =>
        ⟨min (M - 1) ⌊|Z i ω| * (M : ℝ) / 2⌋₊, by omega⟩
      have hab : ∀ i : Fin m,
          2 * ((a i).val : ℝ) / (M : ℝ) ≤ |Z i ω| ∧
          |Z i ω| ≤ 2 * ((a i).val : ℝ) / (M : ℝ) + 2 / (M : ℝ) := by
        intro i
        have hnn : 0 ≤ |Z i ω| * (M : ℝ) / 2 := by positivity
        constructor
        · rw [div_le_iff₀ hMpos]
          have h1 : ((a i).val : ℝ) ≤ (⌊|Z i ω| * (M : ℝ) / 2⌋₊ : ℝ) :=
            Nat.cast_le.mpr (min_le_right _ _)
          have h2 := Nat.floor_le hnn
          linarith only [h1, h2]
        · by_cases hcap : ⌊|Z i ω| * (M : ℝ) / 2⌋₊ ≤ M - 1
          · have ha_eq : (a i).val = ⌊|Z i ω| * (M : ℝ) / 2⌋₊ := min_eq_right hcap
            rw [ha_eq]
            have hlt := Nat.lt_floor_add_one (|Z i ω| * (M : ℝ) / 2)
            rw [show 2 * (⌊|Z i ω| * (M : ℝ) / 2⌋₊ : ℝ) / (M : ℝ) + 2 / (M : ℝ) =
              2 * ((⌊|Z i ω| * (M : ℝ) / 2⌋₊ : ℝ) + 1) / (M : ℝ) by ring, le_div_iff₀ hMpos]
            linarith only [hlt]
          · have ha_eq : (a i).val = M - 1 := min_eq_left (by omega)
            rw [ha_eq, Nat.cast_sub (by omega), Nat.cast_one]
            have h2M : 2 * ((M : ℝ) - 1) / (M : ℝ) + 2 / (M : ℝ) = 2 := by field_simp [hMpos.ne']; ring
            rw [h2M]; exact hext i
      refine ⟨a, ?_, fun i => (hab i).1⟩
      simp only [badBoxes, Finset.mem_filter, Finset.mem_univ, true_and]
      have hterm : ∀ i : Fin m,
          (Z i ω) ^ 2 ≤ (2 * ((a i).val : ℝ) / (M : ℝ)) ^ 2 + 12 / (M : ℝ) := by
        intro i
        set b := 2 * ((a i).val : ℝ) / (M : ℝ)
        have hb0 : 0 ≤ b := by positivity
        have hb2 : b ≤ 2 := le_trans (hab i).1 (hext i)
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr (by omega)
        have hsq : (Z i ω) ^ 2 ≤ (b + 2 / (M : ℝ)) ^ 2 := by
          rw [← sq_abs (Z i ω)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hab i).2 2
        have h4M : (2 / (M : ℝ)) ^ 2 ≤ 4 / (M : ℝ) := by
          rw [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
          exact div_le_div_of_nonneg_left (by norm_num) hMpos (by nlinarith only [hM1])
        have h4bM : 4 * b / (M : ℝ) ≤ 8 / (M : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only [hb2]) hMpos.le
        have hexp : (b + 2 / (M : ℝ)) ^ 2 = b ^ 2 + 4 * b / (M : ℝ) + (2 / (M : ℝ)) ^ 2 := by ring
        linarith only [hsq, hexp, h4M, h4bM,
          show 8 / (M : ℝ) + 4 / (M : ℝ) = 12 / (M : ℝ) by ring]
      have hsum_le : ∑ i : Fin m, (Z i ω) ^ 2 ≤
          ∑ i : Fin m, ((2 * ((a i).val : ℝ) / (M : ℝ)) ^ 2 + 12 / (M : ℝ)) :=
        Finset.sum_le_sum fun i _ => hterm i
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
      have hmul : (m : ℝ) * (12 / (M : ℝ)) = 12 * (m : ℝ) / (M : ℝ) := by ring
      linarith only [hsum, hsum_le, hmul, h12M]
  -- Binary union bound via `Fin 2`.
  have hbin : ∀ E₁ E₂ : Ω → Prop, P (fun ω => E₁ ω ∨ E₂ ω) ≤ P E₁ + P E₂ := by
    intro E₁ E₂
    have h1 := hP_mono (E := fun ω => E₁ ω ∨ E₂ ω)
      (F := fun ω => ∃ b ∈ (Finset.univ : Finset Bool), if b then E₁ ω else E₂ ω) fun ω h => by
        rcases h with h1 | h2
        · exact ⟨true, Finset.mem_univ _, h1⟩
        · exact ⟨false, Finset.mem_univ _, h2⟩
    have h2 := hP_union (Finset.univ : Finset Bool) (fun b ω => if b then E₁ ω else E₂ ω)
    have hsum2 : ∑ b ∈ (Finset.univ : Finset Bool), P (fun ω => if b then E₁ ω else E₂ ω) =
        P E₁ + P E₂ := by simp
    linarith only [h1, h2, hsum2]
  have hstep1 := le_trans (hP_mono hcover) (hbin _ _)
  have hpart1 : P (fun ω => ∃ i ∈ (Finset.univ : Finset (Fin m)), 2 < |Z i ω|) ≤ (m : ℝ) * p_ext := by
    calc P (fun ω => ∃ i ∈ (Finset.univ : Finset (Fin m)), 2 < |Z i ω|)
        ≤ ∑ i ∈ (Finset.univ : Finset (Fin m)), P (fun ω => 2 < |Z i ω|) := hP_union _ _
      _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin m)), p_ext := Finset.sum_le_sum fun i _ => h_ext i
      _ = (m : ℝ) * p_ext := by simp
  have hpart2 : P (fun ω => ∃ a ∈ badBoxes, ∀ i : Fin m, 2 * ((a i).val : ℝ) / (M : ℝ) ≤ |Z i ω|) ≤
      (2 * (M : ℝ)) ^ m * Real.exp (-(c_tail * (1 + δ / 2))) := by
    calc P (fun ω => ∃ a ∈ badBoxes, ∀ i : Fin m, 2 * ((a i).val : ℝ) / (M : ℝ) ≤ |Z i ω|)
        ≤ ∑ a ∈ badBoxes, P (fun ω => ∀ i : Fin m, 2 * ((a i).val : ℝ) / (M : ℝ) ≤ |Z i ω|) :=
          hP_union badBoxes _
      _ ≤ ∑ _a ∈ badBoxes, (2 : ℝ) ^ m * Real.exp (-(c_tail * (1 + δ / 2))) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have hbad : 1 + δ / 2 < ∑ i : Fin m, (2 * ((a i).val : ℝ) / (M : ℝ)) ^ 2 :=
            (Finset.mem_filter.mp ha).2
          have hbd : ∀ i : Fin m, 0 ≤ 2 * ((a i).val : ℝ) / (M : ℝ) ∧
              2 * ((a i).val : ℝ) / (M : ℝ) ≤ 2 := fun i => by
            refine ⟨by positivity, ?_⟩
            rw [div_le_iff₀ hMpos]
            have hlt : ((a i).val : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (a i).isLt.le
            linarith only [hlt]
          calc P (fun ω => ∀ i : Fin m, 2 * ((a i).val : ℝ) / (M : ℝ) ≤ |Z i ω|)
              ≤ ∏ i : Fin m, (2 * Real.exp (-(c_tail * (2 * ((a i).val : ℝ) / (M : ℝ)) ^ 2))) :=
                h_box _ hbd
            _ = (2 : ℝ) ^ m * Real.exp (-(c_tail * ∑ i : Fin m, (2 * ((a i).val : ℝ) / (M : ℝ)) ^ 2)) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                  ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
            _ ≤ (2 : ℝ) ^ m * Real.exp (-(c_tail * (1 + δ / 2))) := by
                refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
                nlinarith only [hc, hbad]
      _ = (badBoxes.card : ℝ) * ((2 : ℝ) ^ m * Real.exp (-(c_tail * (1 + δ / 2)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((M : ℝ) ^ m) * ((2 : ℝ) ^ m * Real.exp (-(c_tail * (1 + δ / 2)))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard : badBoxes.card ≤ (Finset.univ : Finset (Fin m → Fin M)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
          have hcardR : (badBoxes.card : ℝ) ≤ ((Finset.univ : Finset (Fin m → Fin M)).card : ℝ) :=
            Nat.cast_le.mpr hcard
          simpa [Fintype.card_pi, Finset.prod_const] using hcardR
      _ = (2 * (M : ℝ)) ^ m * Real.exp (-(c_tail * (1 + δ / 2))) := by rw [mul_pow]; ring
  linarith only [hstep1, hpart1, hpart2]

/-- Quadratic upper bound for the binary rate function near `1/2`:
for `0 < η ≤ 1` and `|u| ≤ η / 4`, `binRate (1 / 2 + u) ≤ 2 * (1 + η) * u ^ 2`. -/
private theorem binRate_quad_upper_st {η u : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hu : |u| ≤ η / 4) :
    binRate (1 / 2 + u) ≤ 2 * (1 + η) * u ^ 2 := by
  have hsym : ∀ v : ℝ, binRate (1 / 2 - v) = binRate (1 / 2 + v) := by
    intro v
    unfold binRate
    have h1 : 1 - (1 / 2 - v) = 1 / 2 + v := by ring
    have h2 : 1 - (1 / 2 + v) = 1 / 2 - v := by ring
    have h3 : (1 / 2 - v ≤ 0) ↔ (1 ≤ 1 / 2 + v) := by constructor <;> intro h <;> linarith only [h]
    have h4 : (1 ≤ 1 / 2 - v) ↔ (1 / 2 + v ≤ 0) := by constructor <;> intro h <;> linarith only [h]
    rw [h1, h2]
    by_cases ha : 1 / 2 - v ≤ 0 <;> by_cases hb : 1 ≤ 1 / 2 - v
    · linarith only [ha, hb]
    · have ha' : 1 ≤ 1 / 2 + v := h3.mp ha
      have hb' : ¬ (1 / 2 + v ≤ 0) := fun h => hb (h4.mpr h)
      simp only [ha, hb, ha', hb', ↓reduceIte]; ring
    · have ha' : ¬ (1 ≤ 1 / 2 + v) := fun h => ha (h3.mpr h)
      have hb' : 1 / 2 + v ≤ 0 := h4.mp hb
      simp only [ha, hb, ha', hb', ↓reduceIte]; ring
    · have ha' : ¬ (1 ≤ 1 / 2 + v) := fun h => ha (h3.mpr h)
      have hb' : ¬ (1 / 2 + v ≤ 0) := fun h => hb (h4.mpr h)
      simp only [ha, hb, ha', hb', ↓reduceIte]; ring
  suffices hnn : ∀ v : ℝ, 0 ≤ v → v ≤ η / 4 → binRate (1 / 2 + v) ≤ 2 * (1 + η) * v ^ 2 by
    rcases le_total 0 u with hu0 | hu0
    · exact hnn u hu0 (by rwa [abs_of_nonneg hu0] at hu)
    · have h1 := hnn (-u) (by linarith only [hu0]) (by rwa [abs_of_nonpos hu0] at hu)
      have h2 := hsym (-u)
      have h3 : 1 / 2 - -u = 1 / 2 + u := by ring
      rw [h3] at h2
      rw [h2]; convert h1 using 1; ring
  intro v hv0 hv_le
  let φ : ℝ → ℝ := fun x => 2 * (1 + η) * x ^ 2 - binRate (1 / 2 + x)
  let ψ : ℝ → ℝ := fun x => 4 * (1 + η) * x - (Real.log (1 + 2 * x) - Real.log (1 - 2 * x))
  have hrange : ∀ x ∈ Set.Icc (0 : ℝ) (η / 4), 0 < 1 + 2 * x ∧ 0 < 1 - 2 * x := by
    intro x hx; constructor <;> linarith only [hx.1, hx.2, hη0, hη1]
  have hψ_deriv : ∀ x ∈ Set.Icc (0 : ℝ) (η / 4),
      HasDerivAt ψ (4 * (1 + η) - 4 / (1 - 4 * x ^ 2)) x := by
    intro x hx
    have h1 := (hrange x hx).1
    have h2 := (hrange x hx).2
    have hd1 : HasDerivAt (fun t : ℝ => 4 * (1 + η) * t) (4 * (1 + η)) x := by
      simpa using (hasDerivAt_id x).const_mul (4 * (1 + η))
    have hd2 : HasDerivAt (fun t : ℝ => Real.log (1 + 2 * t)) (2 / (1 + 2 * x)) x := by
      have hlin : HasDerivAt (fun t : ℝ => 1 + 2 * t) 2 x := by
        simpa using ((hasDerivAt_id x).const_mul 2).const_add 1
      simpa [div_eq_mul_inv] using hlin.log h1.ne'
    have hd3 : HasDerivAt (fun t : ℝ => Real.log (1 - 2 * t)) ((-2) / (1 - 2 * x)) x := by
      have hlin : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) x := by
        simpa using ((hasDerivAt_id x).const_mul 2).const_sub 1
      simpa [div_eq_mul_inv] using hlin.log h2.ne'
    have hcomb := hd1.sub (hd2.sub hd3)
    have heq : 4 * (1 + η) - (2 / (1 + 2 * x) - -2 / (1 - 2 * x)) =
        4 * (1 + η) - 4 / (1 - 4 * x ^ 2) := by
      have hprod : 1 - 4 * x ^ 2 = (1 + 2 * x) * (1 - 2 * x) := by ring
      have hne : 1 - 4 * x ^ 2 ≠ 0 := by rw [hprod]; exact mul_ne_zero h1.ne' h2.ne'
      field_simp [h1.ne', h2.ne', hne]; ring
    rw [heq] at hcomb
    exact hcomb
  have hψ_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) (η / 4), 0 ≤ ψ x := by
    have hmono : MonotoneOn ψ (Set.Icc (0 : ℝ) (η / 4)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (η / 4)) ?_ ?_ ?_
      · exact fun x hx => (hψ_deriv x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hψ_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' := interior_subset hx
        rw [(hψ_deriv x hx').deriv]
        have hden : 0 < 1 - 4 * x ^ 2 := by
          have h1 := (hrange x hx').1; have h2 := (hrange x hx').2
          nlinarith only [h1, h2]
        have h4x : 4 * x ^ 2 ≤ η / (2 * (1 + η)) := by
          have hxsq : x ^ 2 ≤ (η / 4) ^ 2 := by nlinarith only [hx'.1, hx'.2]
          have h1 : 4 * (η / 4) ^ 2 * (2 * (1 + η)) = η * (η * (1 + η) / 2) := by ring
          have h2 : η * (1 + η) / 2 ≤ 1 := by nlinarith only [hη0, hη1]
          rw [le_div_iff₀ (by positivity)]
          nlinarith only [hxsq, h1, h2, hη0]
        have hle : 4 / (1 - 4 * x ^ 2) ≤ 4 * (1 + η) := by
          rw [div_le_iff₀ hden]
          have h1 : 4 * (1 + η) * (4 * x ^ 2) ≤ 4 * (1 + η) * (η / (2 * (1 + η))) :=
            mul_le_mul_of_nonneg_left h4x (by positivity)
          have h2 : 4 * (1 + η) * (η / (2 * (1 + η))) = 2 * η := by
            field_simp [show (1 + η : ℝ) ≠ 0 by linarith only [hη0]]; ring
          linarith only [h1, h2, hη0]
        linarith only [hle]
    intro x hx
    have h0 : ψ 0 = 0 := by simp [ψ]
    rw [← h0]
    exact hmono ⟨le_rfl, by positivity⟩ hx hx.1
  have hφ_deriv : ∀ x ∈ Set.Icc (0 : ℝ) (η / 4), HasDerivAt φ (ψ x) x := by
    intro x hx
    have h1 := (hrange x hx).1
    have h2 := (hrange x hx).2
    have hbin_eq : ∀ t ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2 : ℝ),
        binRate (1 / 2 + t) =
          (1 / 2 + t) * Real.log (1 + 2 * t) + (1 / 2 - t) * Real.log (1 - 2 * t) := by
      intro t ht
      unfold binRate
      have hp_pos : 0 < 1 / 2 + t := by linarith only [ht.1]
      have hq_pos : 0 < 1 / 2 - t := by linarith only [ht.2]
      have hna : ¬ (1 / 2 + t ≤ 0) := by linarith only [hp_pos]
      have hnb : ¬ (1 ≤ 1 / 2 + t) := by linarith only [hq_pos]
      simp only [hna, hnb, ↓reduceIte]
      have h1' : 1 - (1 / 2 + t) = 1 / 2 - t := by ring
      have h2' : 1 + 2 * t = 2 * (1 / 2 + t) := by ring
      have h3' : 1 - 2 * t = 2 * (1 / 2 - t) := by ring
      rw [h1', h2', h3', Real.log_mul (by norm_num) hp_pos.ne', Real.log_mul (by norm_num) hq_pos.ne']
      ring
    have hx_open : x ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2 : ℝ) :=
      ⟨by linarith only [hx.1], by linarith only [hx.2, hη1]⟩
    have hd_rhs : HasDerivAt
        (fun t : ℝ => (1 / 2 + t) * Real.log (1 + 2 * t) + (1 / 2 - t) * Real.log (1 - 2 * t))
        (Real.log (1 + 2 * x) - Real.log (1 - 2 * x)) x := by
      have ha1 : HasDerivAt (fun t : ℝ => 1 / 2 + t) 1 x := by
        simpa using (hasDerivAt_id x).const_add (1 / 2 : ℝ)
      have ha2 : HasDerivAt (fun t : ℝ => Real.log (1 + 2 * t)) (2 / (1 + 2 * x)) x := by
        have hlin : HasDerivAt (fun t : ℝ => 1 + 2 * t) 2 x := by
          simpa using ((hasDerivAt_id x).const_mul 2).const_add 1
        simpa [div_eq_mul_inv] using hlin.log h1.ne'
      have hb1 : HasDerivAt (fun t : ℝ => 1 / 2 - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 / 2 : ℝ)
      have hb2 : HasDerivAt (fun t : ℝ => Real.log (1 - 2 * t)) ((-2) / (1 - 2 * x)) x := by
        have hlin : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) x := by
          simpa using ((hasDerivAt_id x).const_mul 2).const_sub 1
        simpa [div_eq_mul_inv] using hlin.log h2.ne'
      have hcomb := (ha1.mul ha2).add (hb1.mul hb2)
      have hsimp : 1 * Real.log (1 + 2 * x) + (1 / 2 + x) * (2 / (1 + 2 * x)) +
          (-1 * Real.log (1 - 2 * x) + (1 / 2 - x) * (-2 / (1 - 2 * x))) =
          Real.log (1 + 2 * x) - Real.log (1 - 2 * x) := by
        field_simp [h1.ne', h2.ne']; ring
      rw [hsimp] at hcomb
      exact hcomb
    have hd_bin : HasDerivAt (fun t : ℝ => binRate (1 / 2 + t))
        (Real.log (1 + 2 * x) - Real.log (1 - 2 * x)) x := by
      refine hd_rhs.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hx_open] with t ht
      exact hbin_eq t ht
    have hd_sq : HasDerivAt (fun t : ℝ => 2 * (1 + η) * t ^ 2) (4 * (1 + η) * x) x := by
      have h := (hasDerivAt_pow 2 x).const_mul (2 * (1 + η))
      have heq : 2 * (1 + η) * ((2 : ℕ) * x ^ (2 - 1)) = 4 * (1 + η) * x := by push_cast; ring
      rw [heq] at h
      exact h
    exact hd_sq.sub hd_bin
  have hφ_mono : MonotoneOn φ (Set.Icc (0 : ℝ) (η / 4)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (η / 4)) ?_ ?_ ?_
    · exact fun x hx => (hφ_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hφ_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hφ_deriv x hx').deriv]
      exact hψ_nonneg x hx'
  have hφ0 : φ 0 = 0 := by
    dsimp only [φ]
    rw [add_zero, binRate_half]; ring
  have hge := hφ_mono ⟨le_rfl, by positivity⟩ ⟨hv0, hv_le⟩ hv0
  rw [hφ0] at hge
  dsimp only [φ] at hge
  linarith only [hge]

/-- Exact binomial moments: total mass `1`, mean `d * p`, and variance `d * p * (1 - p)`. -/
private theorem binom_moments_st (d : ℕ) (p : ℝ) :
    (∑ i ∈ Finset.range (d + 1), (Nat.choose d i : ℝ) * p ^ i * (1 - p) ^ (d - i) = 1) ∧
    (∑ i ∈ Finset.range (d + 1), (i : ℝ) * ((Nat.choose d i : ℝ) * p ^ i * (1 - p) ^ (d - i)) =
      (d : ℝ) * p) ∧
    (∑ i ∈ Finset.range (d + 1), ((i : ℝ) - (d : ℝ) * p) ^ 2 *
      ((Nat.choose d i : ℝ) * p ^ i * (1 - p) ^ (d - i)) = (d : ℝ) * p * (1 - p)) := by
  have htot : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1),
      (Nat.choose n i : ℝ) * p ^ i * (1 - p) ^ (n - i) = 1 := by
    intro n
    have h := add_pow p (1 - p) n
    rw [add_sub_cancel, one_pow] at h
    calc ∑ i ∈ Finset.range (n + 1), (Nat.choose n i : ℝ) * p ^ i * (1 - p) ^ (n - i)
        = ∑ m ∈ Finset.range (n + 1), p ^ m * (1 - p) ^ (n - m) * (Nat.choose n m : ℝ) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = 1 := h.symm
  have hmean : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1),
      (i : ℝ) * ((Nat.choose n i : ℝ) * p ^ i * (1 - p) ^ (n - i)) = (n : ℝ) * p := by
    intro n
    cases n with
    | zero => simp
    | succ n =>
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, add_zero]
        have hterm : ∀ i ∈ Finset.range (n + 1),
            ((i + 1 : ℕ) : ℝ) * ((Nat.choose (n + 1) (i + 1) : ℝ) * p ^ (i + 1) * (1 - p) ^ (n + 1 - (i + 1))) =
            ((n + 1 : ℕ) : ℝ) * p * ((Nat.choose n i : ℝ) * p ^ i * (1 - p) ^ (n - i)) := by
          intro i _
          have hch : (n + 1) * Nat.choose n i = (i + 1) * Nat.choose (n + 1) (i + 1) := by
            have h := Nat.add_one_mul_choose_eq n i
            linarith only [h]
          have hchR : ((n + 1 : ℕ) : ℝ) * (Nat.choose n i : ℝ) =
              ((i + 1 : ℕ) : ℝ) * (Nat.choose (n + 1) (i + 1) : ℝ) := by exact_mod_cast hch
          have hsub : n + 1 - (i + 1) = n - i := by omega
          rw [hsub, pow_succ]
          calc ((i + 1 : ℕ) : ℝ) * ((Nat.choose (n + 1) (i + 1) : ℝ) * (p ^ i * p) * (1 - p) ^ (n - i))
              = (((i + 1 : ℕ) : ℝ) * (Nat.choose (n + 1) (i + 1) : ℝ)) * p * (p ^ i * (1 - p) ^ (n - i)) := by ring
            _ = (((n + 1 : ℕ) : ℝ) * (Nat.choose n i : ℝ)) * p * (p ^ i * (1 - p) ^ (n - i)) := by rw [hchR]
            _ = ((n + 1 : ℕ) : ℝ) * p * ((Nat.choose n i : ℝ) * p ^ i * (1 - p) ^ (n - i)) := by ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, htot n, mul_one]
  have hfact2 : ∑ i ∈ Finset.range (d + 1),
      (i : ℝ) * ((i : ℝ) - 1) * ((Nat.choose d i : ℝ) * p ^ i * (1 - p) ^ (d - i)) =
      (d : ℝ) * ((d : ℝ) - 1) * p ^ 2 := by
    cases d with
    | zero => simp
    | succ d =>
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, add_zero]
        have hterm : ∀ i ∈ Finset.range (d + 1),
            ((i + 1 : ℕ) : ℝ) * (((i + 1 : ℕ) : ℝ) - 1) *
              ((Nat.choose (d + 1) (i + 1) : ℝ) * p ^ (i + 1) * (1 - p) ^ (d + 1 - (i + 1))) =
            ((d + 1 : ℕ) : ℝ) * p *
              ((i : ℝ) * ((Nat.choose d i : ℝ) * p ^ i * (1 - p) ^ (d - i))) := by
          intro i _
          have hch : (d + 1) * Nat.choose d i = (i + 1) * Nat.choose (d + 1) (i + 1) := by
            have h := Nat.add_one_mul_choose_eq d i
            linarith only [h]
          have hchR : ((d + 1 : ℕ) : ℝ) * (Nat.choose d i : ℝ) =
              ((i + 1 : ℕ) : ℝ) * (Nat.choose (d + 1) (i + 1) : ℝ) := by exact_mod_cast hch
          have hsub : d + 1 - (i + 1) = d - i := by omega
          have hi1 : ((i + 1 : ℕ) : ℝ) - 1 = (i : ℝ) := by push_cast; ring
          rw [hsub, hi1, pow_succ]
          calc ((i + 1 : ℕ) : ℝ) * (i : ℝ) * ((Nat.choose (d + 1) (i + 1) : ℝ) * (p ^ i * p) * (1 - p) ^ (d - i))
              = (((i + 1 : ℕ) : ℝ) * (Nat.choose (d + 1) (i + 1) : ℝ)) * p * ((i : ℝ) * p ^ i * (1 - p) ^ (d - i)) := by ring
            _ = (((d + 1 : ℕ) : ℝ) * (Nat.choose d i : ℝ)) * p * ((i : ℝ) * p ^ i * (1 - p) ^ (d - i)) := by rw [hchR]
            _ = ((d + 1 : ℕ) : ℝ) * p * ((i : ℝ) * ((Nat.choose d i : ℝ) * p ^ i * (1 - p) ^ (d - i))) := by ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hmean d]
        push_cast; ring
  refine ⟨htot d, hmean d, ?_⟩
  have hexp : ∀ i : ℕ, ((i : ℝ) - (d : ℝ) * p) ^ 2 =
      (i : ℝ) * ((i : ℝ) - 1) + (1 - 2 * (d : ℝ) * p) * (i : ℝ) + ((d : ℝ) * p) ^ 2 := by
    intro i; ring
  have hsum : ∑ i ∈ Finset.range (d + 1), ((i : ℝ) - (d : ℝ) * p) ^ 2 *
        ((Nat.choose d i : ℝ) * p ^ i * (1 - p) ^ (d - i)) =
      (∑ i ∈ Finset.range (d + 1), (i : ℝ) * ((i : ℝ) - 1) *
        ((Nat.choose d i : ℝ) * p ^ i * (1 - p) ^ (d - i))) +
      (1 - 2 * (d : ℝ) * p) * (∑ i ∈ Finset.range (d + 1), (i : ℝ) *
        ((Nat.choose d i : ℝ) * p ^ i * (1 - p) ^ (d - i))) +
      ((d : ℝ) * p) ^ 2 * (∑ i ∈ Finset.range (d + 1),
        (Nat.choose d i : ℝ) * p ^ i * (1 - p) ^ (d - i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hexp i]; ring
  rw [hsum, hfact2, hmean d, htot d]
  ring

/-- **Binomial Chebyshev Window Lower Bound**: for `p ∈ [0, 1]` and `r > 0`,
`∑_{|i - d p| ≤ r} Bin(d, p)(i) ≥ 1 - d / (4 r^2)`. -/
private theorem binom_chebyshev_window_ge_st (d : ℕ) {p r : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr : 0 < r) :
    1 - (d : ℝ) / (4 * r ^ 2) ≤
      ∑ i ∈ (Finset.range (d + 1)).filter (fun i : ℕ => |(i : ℝ) - (d : ℝ) * p| ≤ r),
        (Nat.choose d i : ℝ) * p ^ i * (1 - p) ^ (d - i) := by
  let w : ℕ → ℝ := fun i => (Nat.choose d i : ℝ) * p ^ i * (1 - p) ^ (d - i)
  have hw_nn : ∀ i, 0 ≤ w i := fun i => by
    dsimp only [w]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _)) (pow_nonneg (by linarith only [hp1]) _)
  have hmom := binom_moments_st d p
  have hvar_le : (d : ℝ) * p * (1 - p) ≤ (d : ℝ) / 4 := by
    have h1 : p * (1 - p) ≤ 1 / 4 := by nlinarith only [sq_nonneg (p - 1 / 2)]
    have hdn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    nlinarith only [h1, hdn]
  have hbad_le : r ^ 2 * ∑ i ∈ (Finset.range (d + 1)).filter (fun i : ℕ => ¬ |(i : ℝ) - (d : ℝ) * p| ≤ r), w i ≤
      (d : ℝ) / 4 := by
    calc r ^ 2 * ∑ i ∈ (Finset.range (d + 1)).filter (fun i : ℕ => ¬ |(i : ℝ) - (d : ℝ) * p| ≤ r), w i
        = ∑ i ∈ (Finset.range (d + 1)).filter (fun i : ℕ => ¬ |(i : ℝ) - (d : ℝ) * p| ≤ r), r ^ 2 * w i :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ (Finset.range (d + 1)).filter (fun i : ℕ => ¬ |(i : ℝ) - (d : ℝ) * p| ≤ r),
            ((i : ℝ) - (d : ℝ) * p) ^ 2 * w i := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hgt : r < |(i : ℝ) - (d : ℝ) * p| := by
            have := (Finset.mem_filter.mp hi).2; push Not at this; exact this
          have hsq : r ^ 2 ≤ ((i : ℝ) - (d : ℝ) * p) ^ 2 := by
            rw [← sq_abs ((i : ℝ) - (d : ℝ) * p)]
            exact pow_le_pow_left₀ hr.le hgt.le 2
          exact mul_le_mul_of_nonneg_right hsq (hw_nn i)
      _ ≤ ∑ i ∈ Finset.range (d + 1), ((i : ℝ) - (d : ℝ) * p) ^ 2 * w i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun i _ _ => mul_nonneg (sq_nonneg _) (hw_nn i)
      _ = (d : ℝ) * p * (1 - p) := hmom.2.2
      _ ≤ (d : ℝ) / 4 := hvar_le
  have hbad_div : ∑ i ∈ (Finset.range (d + 1)).filter (fun i : ℕ => ¬ |(i : ℝ) - (d : ℝ) * p| ≤ r), w i ≤
      (d : ℝ) / (4 * r ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hbad_le]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (d + 1))
    (fun i : ℕ => |(i : ℝ) - (d : ℝ) * p| ≤ r) w
  have htot := hmom.1
  dsimp only [w] at hsplit hbad_div
  linarith only [hsplit, htot, hbad_div]

/-- Exact SSRW probability of a symmetric-walk predicate as a binomial sum over `Finset.range (d + 1)`. -/
private theorem ssrwProb_of_pos_eq_binom_sum_st (d : ℕ) (Q : ℤ → Prop) :
    ssrwProb d (fun w => Q (ssrwPos d w)) =
      ∑ i ∈ (Finset.range (d + 1)).filter (fun i : ℕ => Q (2 * (i : ℤ) - (d : ℤ))),
        (Nat.choose d i : ℝ) / (2 : ℝ) ^ d := by
  unfold ssrwProb
  rw [← Finset.sum_div]
  congr 1
  have hpart : (Finset.univ.filter (fun w : Fin d → Bool => Q (ssrwPos d w))).card =
      ∑ i ∈ (Finset.range (d + 1)).filter (fun i : ℕ => Q (2 * (i : ℤ) - (d : ℤ))),
        Nat.choose d i := by
    have hbi : Finset.univ.filter (fun w : Fin d → Bool => Q (ssrwPos d w)) =
        ((Finset.range (d + 1)).filter (fun i : ℕ => Q (2 * (i : ℤ) - (d : ℤ)))).biUnion
          (fun i => Finset.univ.filter (fun w : Fin d → Bool =>
            (Finset.univ.filter (fun j : Fin d => w j = true)).card = i)) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · intro hQ
        refine ⟨(Finset.univ.filter (fun j : Fin d => w j = true)).card, ⟨?_, ?_⟩, rfl⟩
        · have hle := Finset.card_le_card (Finset.filter_subset (fun j : Fin d => w j = true) Finset.univ)
          simp only [Finset.card_univ, Fintype.card_fin] at hle; omega
        · rwa [← ssrwPos_eq_two_mul_card_sub w]
      · rintro ⟨i, ⟨_, hQ⟩, hi⟩
        rw [ssrwPos_eq_two_mul_card_sub w, hi]; exact hQ
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ssrw_card_eq_choose d i
    · intro i _ j _ hij
      refine Finset.disjoint_left.mpr fun w hw1 hw2 => hij ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
      omega
  rw [hpart, Nat.cast_sum]

/-- **Sharp Constant-Prefactor SSRW Moderate-Deviation Lower Bound** (via Binomial Chebyshev tilt,
zero Stirling): for `d ≥ 1`, `0 < η ≤ 1`, and `|μ| ≤ (η / 2) * d`,
`ssrwProb d (|S_d - μ| ≤ 2 √d) ≥ (3 / 4) * exp (-(1 + η) * μ^2 / (2 d) - 4 |μ| / √d)`. -/
private theorem ssrwProb_moderate_dev_lower_st {d : ℕ} (hd : 1 ≤ d) {η μ : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hμ : |μ| ≤ (η / 2) * (d : ℝ)) :
    (3 / 4 : ℝ) * Real.exp (-((1 + η) * μ ^ 2 / (2 * (d : ℝ)) + 4 * |μ| / Real.sqrt (d : ℝ))) ≤
      ssrwProb d (fun w => |(ssrwPos d w : ℝ) - μ| ≤ 2 * Real.sqrt (d : ℝ)) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  set u : ℝ := μ / (2 * (d : ℝ))
  have hu : |u| ≤ η / 4 := by
    dsimp only [u]
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 * (d : ℝ) by positivity)]
    exact (div_le_iff₀ (show (0 : ℝ) < 2 * (d : ℝ) by positivity)).mpr (by linarith only [hμ])
  have hu4 : |u| ≤ 1 / 4 := le_trans hu (by linarith only [hη1])
  set p : ℝ := 1 / 2 + u
  have hp0 : 0 < p := by have := (abs_le.mp hu4).1; dsimp only [p]; linarith only [this]
  have hp1 : p < 1 := by have := (abs_le.mp hu4).2; dsimp only [p]; linarith only [this]
  have h1mp : 0 < 1 - p := sub_pos.mpr hp1
  have h2p_ge : 1 / 2 ≤ 2 * p := by have := (abs_le.mp hu4).1; dsimp only [p]; linarith only [this]
  have h2q_ge : 1 / 2 ≤ 2 * (1 - p) := by have := (abs_le.mp hu4).2; dsimp only [p]; linarith only [this]
  -- Bound `|log(p / (1 - p))| ≤ 8 * |u|`.
  have hlog_ratio : |Real.log (p / (1 - p))| ≤ 8 * |u| := by
    have hlog_le : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → Real.log ((1 + x) / (1 - x)) ≤ 4 * x := by
      intro x hx0 hx1
      have h1mx : 1 / 2 ≤ 1 - x := by linarith only [hx1]
      have h1 := Real.log_le_sub_one_of_pos (div_pos (show (0 : ℝ) < 1 + x by linarith only [hx0])
        (show (0 : ℝ) < 1 - x by linarith only [h1mx]))
      have h2 : (1 + x) / (1 - x) - 1 = 2 * x / (1 - x) := by
        field_simp [show (1 - x : ℝ) ≠ 0 by linarith only [h1mx]]; ring
      have h3 : 2 * x / (1 - x) ≤ 4 * x := by
        rw [div_le_iff₀ (by linarith only [h1mx])]
        nlinarith only [hx0, h1mx]
      linarith only [h1, h2, h3]
    have hratio : p / (1 - p) = (1 + 2 * u) / (1 - 2 * u) := by
      have h1mu : 1 - 2 * u ≠ 0 := by linarith only [(abs_le.mp hu4).2]
      dsimp only [p]
      have hden : 1 - (1 / 2 + u) = (1 - 2 * u) / 2 := by ring
      have hnum : 1 / 2 + u = (1 + 2 * u) / 2 := by ring
      rw [hden, hnum]
      field_simp [h1mu]
    rw [hratio]
    rcases le_total 0 u with hu0 | hu0
    · have hge1 : 1 ≤ (1 + 2 * u) / (1 - 2 * u) :=
        (one_le_div (by linarith only [(abs_le.mp hu4).2])).mpr (by linarith only [hu0])
      rw [abs_of_nonneg (Real.log_nonneg hge1), abs_of_nonneg hu0]
      have h := hlog_le (2 * u) (by linarith only [hu0]) (by linarith only [(abs_le.mp hu4).2])
      linarith only [h]
    · have hinv : (1 + 2 * u) / (1 - 2 * u) = ((1 + 2 * (-u)) / (1 - 2 * (-u)))⁻¹ := by
        rw [inv_div]
        congr 1 <;> ring
      rw [hinv, Real.log_inv, abs_neg]
      have hge1 : 1 ≤ (1 + 2 * (-u)) / (1 - 2 * (-u)) :=
        (one_le_div (by linarith only [(abs_le.mp hu4).1])).mpr (by linarith only [hu0])
      rw [abs_of_nonneg (Real.log_nonneg hge1), abs_of_nonpos hu0]
      have h := hlog_le (2 * (-u)) (by linarith only [hu0]) (by linarith only [(abs_le.mp hu4).1])
      linarith only [h]
  -- Change of measure on the Chebyshev window `|i - d * p| ≤ √d`.
  let W : Finset ℕ := (Finset.range (d + 1)).filter (fun i : ℕ => |(i : ℝ) - (d : ℝ) * p| ≤ Real.sqrt (d : ℝ))
  have hcheb : (3 / 4 : ℝ) ≤ ∑ i ∈ W, (Nat.choose d i : ℝ) * p ^ i * (1 - p) ^ (d - i) := by
    have h := binom_chebyshev_window_ge_st d hp0.le hp1.le (Real.sqrt_pos.mpr hdpos)
    rw [Real.sq_sqrt hdpos.le] at h
    have hdiv : (d : ℝ) / (4 * (d : ℝ)) = 1 / 4 := by field_simp [hdpos.ne']
    rw [hdiv] at h
    linarith only [h]
  have hradon : ∀ i ∈ W,
      Real.exp (-((1 + η) * μ ^ 2 / (2 * (d : ℝ)) + 4 * |μ| / Real.sqrt (d : ℝ))) *
          ((Nat.choose d i : ℝ) * p ^ i * (1 - p) ^ (d - i)) ≤
        (Nat.choose d i : ℝ) / (2 : ℝ) ^ d := by
    intro i hi
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
    have hwin : |(i : ℝ) - (d : ℝ) * p| ≤ Real.sqrt (d : ℝ) := (Finset.mem_filter.mp hi).2
    have hpow2 : (2 : ℝ) ^ d = (2 : ℝ) ^ i * (2 : ℝ) ^ (d - i) := by
      rw [← pow_add, Nat.add_sub_of_le hi_le]
    have hrat_eq : (2 : ℝ) ^ d * (p ^ i * (1 - p) ^ (d - i)) =
        Real.exp ((d : ℝ) * binRate p + ((i : ℝ) - (d : ℝ) * p) * Real.log (p / (1 - p))) := by
      rw [hpow2, show (2 : ℝ) ^ i * (2 : ℝ) ^ (d - i) * (p ^ i * (1 - p) ^ (d - i)) =
        (2 * p) ^ i * (2 * (1 - p)) ^ (d - i) by rw [mul_pow, mul_pow]; ring]
      have hposL : 0 < (2 * p) ^ i * (2 * (1 - p)) ^ (d - i) := by positivity
      rw [← Real.exp_log hposL]
      congr 1
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Nat.cast_sub hi_le, Real.log_div hp0.ne' h1mp.ne']
      have hbr : binRate p = p * Real.log (2 * p) + (1 - p) * Real.log (2 * (1 - p)) := by
        unfold binRate
        have hna : ¬ (p ≤ 0) := by linarith only [hp0]
        have hnb : ¬ (1 ≤ p) := by linarith only [hp1]
        simp only [hna, hnb, ↓reduceIte]
        rw [Real.log_mul (by norm_num) hp0.ne', Real.log_mul (by norm_num) h1mp.ne']; ring
      have hlog_diff : Real.log (2 * p) - Real.log (2 * (1 - p)) = Real.log p - Real.log (1 - p) := by
        rw [Real.log_mul (by norm_num) hp0.ne', Real.log_mul (by norm_num) h1mp.ne']; ring
      rw [hbr, ← hlog_diff]; ring
    have hexp_le : (d : ℝ) * binRate p + ((i : ℝ) - (d : ℝ) * p) * Real.log (p / (1 - p)) ≤
        (1 + η) * μ ^ 2 / (2 * (d : ℝ)) + 4 * |μ| / Real.sqrt (d : ℝ) := by
      have h1 : binRate p ≤ 2 * (1 + η) * u ^ 2 := binRate_quad_upper_st hη0 hη1 hu
      have h2 : (d : ℝ) * (2 * (1 + η) * u ^ 2) = (1 + η) * μ ^ 2 / (2 * (d : ℝ)) := by
        dsimp only [u]; field_simp [hdpos.ne']
      have h3 : ((i : ℝ) - (d : ℝ) * p) * Real.log (p / (1 - p)) ≤
          Real.sqrt (d : ℝ) * (8 * |u|) := by
        calc ((i : ℝ) - (d : ℝ) * p) * Real.log (p / (1 - p))
            ≤ |((i : ℝ) - (d : ℝ) * p) * Real.log (p / (1 - p))| := le_abs_self _
          _ = |(i : ℝ) - (d : ℝ) * p| * |Real.log (p / (1 - p))| := abs_mul _ _
          _ ≤ Real.sqrt (d : ℝ) * (8 * |u|) :=
              mul_le_mul hwin hlog_ratio (abs_nonneg _) (Real.sqrt_nonneg _)
      have h4 : Real.sqrt (d : ℝ) * (8 * |u|) = 4 * |μ| / Real.sqrt (d : ℝ) := by
        dsimp only [u]
        rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 * (d : ℝ) by positivity)]
        have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hdpos.le
        have hrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hdpos
        rw [eq_div_iff hrt_pos.ne']
        calc Real.sqrt (d : ℝ) * (8 * (|μ| / (2 * (d : ℝ)))) * Real.sqrt (d : ℝ)
            = (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) * (8 * |μ|) / (2 * (d : ℝ)) := by ring
          _ = (d : ℝ) * (8 * |μ|) / (2 * (d : ℝ)) := by rw [hsq]
          _ = 4 * |μ| := by
              rw [show (d : ℝ) * (8 * |μ|) = (2 * (d : ℝ)) * (4 * |μ|) by ring,
                mul_div_cancel_left₀ _ (show (2 : ℝ) * (d : ℝ) ≠ 0 by positivity)]
      nlinarith only [h1, h2, h3, h4, hdpos]
    have hle1 : Real.exp (-((1 + η) * μ ^ 2 / (2 * (d : ℝ)) + 4 * |μ| / Real.sqrt (d : ℝ))) *
        ((2 : ℝ) ^ d * (p ^ i * (1 - p) ^ (d - i))) ≤ 1 := by
      rw [hrat_eq, ← Real.exp_add]
      calc Real.exp (-((1 + η) * μ ^ 2 / (2 * (d : ℝ)) + 4 * |μ| / Real.sqrt (d : ℝ)) +
            ((d : ℝ) * binRate p + ((i : ℝ) - (d : ℝ) * p) * Real.log (p / (1 - p))))
          ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith only [hexp_le])
        _ = 1 := Real.exp_zero
    have hmul := mul_le_mul_of_nonneg_left hle1 (div_nonneg (Nat.cast_nonneg (Nat.choose d i)) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ d))
    have heqL : (Nat.choose d i : ℝ) / (2 : ℝ) ^ d *
        (Real.exp (-((1 + η) * μ ^ 2 / (2 * (d : ℝ)) + 4 * |μ| / Real.sqrt (d : ℝ))) *
          ((2 : ℝ) ^ d * (p ^ i * (1 - p) ^ (d - i)))) =
        Real.exp (-((1 + η) * μ ^ 2 / (2 * (d : ℝ)) + 4 * |μ| / Real.sqrt (d : ℝ))) *
          ((Nat.choose d i : ℝ) * p ^ i * (1 - p) ^ (d - i)) := by
      field_simp [show (2 : ℝ) ^ d ≠ 0 by positivity]
    linarith only [hmul, heqL]
  have hsub : W ⊆ (Finset.range (d + 1)).filter (fun i : ℕ => |((2 * (i : ℤ) - (d : ℤ) : ℤ) : ℝ) - μ| ≤ 2 * Real.sqrt (d : ℝ)) := by
    intro i hi
    simp only [W, Finset.mem_filter] at hi ⊢
    refine ⟨hi.1, ?_⟩
    have heq : ((2 * (i : ℤ) - (d : ℤ) : ℤ) : ℝ) - μ = 2 * ((i : ℝ) - (d : ℝ) * p) := by
      push_cast; dsimp only [p, u]; field_simp [hdpos.ne']; ring
    rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [hi.2]
  rw [ssrwProb_of_pos_eq_binom_sum_st d (fun s => |(s : ℝ) - μ| ≤ 2 * Real.sqrt (d : ℝ))]
  calc (3 / 4 : ℝ) * Real.exp (-((1 + η) * μ ^ 2 / (2 * (d : ℝ)) + 4 * |μ| / Real.sqrt (d : ℝ)))
      ≤ (∑ i ∈ W, (Nat.choose d i : ℝ) * p ^ i * (1 - p) ^ (d - i)) *
          Real.exp (-((1 + η) * μ ^ 2 / (2 * (d : ℝ)) + 4 * |μ| / Real.sqrt (d : ℝ))) :=
        mul_le_mul_of_nonneg_right hcheb (Real.exp_pos _).le
    _ = ∑ i ∈ W, Real.exp (-((1 + η) * μ ^ 2 / (2 * (d : ℝ)) + 4 * |μ| / Real.sqrt (d : ℝ))) *
          ((Nat.choose d i : ℝ) * p ^ i * (1 - p) ^ (d - i)) := by
        rw [mul_comm, Finset.mul_sum]
    _ ≤ ∑ i ∈ W, (Nat.choose d i : ℝ) / (2 : ℝ) ^ d := Finset.sum_le_sum fun i hi => hradon i hi
    _ ≤ ∑ i ∈ (Finset.range (d + 1)).filter
          (fun i : ℕ => |((2 * (i : ℤ) - (d : ℤ) : ℤ) : ℝ) - μ| ≤ 2 * Real.sqrt (d : ℝ)),
          (Nat.choose d i : ℝ) / (2 : ℝ) ^ d :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => by positivity

/-! ### §2.3. Disjoint-Block Slice Independence & Union Bounds for `ssrwProb` -/

/-- Extract a contiguous length-`d` slice starting at offset `a` from `w : Fin N → Bool`. -/
private def ssrwSlice_st {N : ℕ} (a d : ℕ) (had : a + d ≤ N) (w : Fin N → Bool) : Fin d → Bool :=
  fun i => w ⟨a + i.val, by omega⟩

private theorem ssrwPos_slice_st {N a d k : ℕ} (had : a + d ≤ N) (hk : k ≤ d) (w : Fin N → Bool) :
    ssrwPos (a + k) w - ssrwPos a w = ssrwPos k (ssrwSlice_st a d had w) := by
  unfold ssrwPos ssrwSlice_st
  have hsplit : Finset.univ.filter (fun i : Fin N => i.val < a + k) =
      (Finset.univ.filter (fun i : Fin N => i.val < a)) ∪
      (Finset.univ.filter (fun i : Fin N => a ≤ i.val ∧ i.val < a + k)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin N => i.val < a))
      (Finset.univ.filter (fun i : Fin N => a ≤ i.val ∧ i.val < a + k)) := by
    refine Finset.disjoint_left.mpr fun i h1 h2 => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
  refine Finset.sum_bij (fun i hi => ⟨i.val - a, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩) ?_ ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
  · intro i₁ hi₁ i₂ hi₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    have hv := congrArg Fin.val h; dsimp at hv; ext; omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨⟨a + j.val, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · ext; dsimp; omega
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    congr 1; congr 1; ext; dsimp; omega

private theorem ssrwProb_union_finset_le_st {ι : Type*} [DecidableEq ι] (N : ℕ)
    (s : Finset ι) (E : ι → (Fin N → Bool) → Prop) :
    ssrwProb N (fun w => ∃ i ∈ s, E i w) ≤ ∑ i ∈ s, ssrwProb N (E i) := by
  induction s using Finset.induction_on with
  | empty =>
      have hemp : ssrwProb N (fun _ => False) = 0 := by unfold ssrwProb; simp
      simpa using hemp.le
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have h1 : ssrwProb N (fun w => ∃ i ∈ insert a s, E i w) =
          ssrwProb N (fun w => E a w ∨ ∃ i ∈ s, E i w) :=
        ssrwProb_congr N fun w => by simp
      rw [h1]
      linarith only [ssrwProb_union_le N (E a) (fun w => ∃ i ∈ s, E i w), ih]

private theorem ssrwExp_fin_cast_st {N M : ℕ} (h : N = M) (f : (Fin M → Bool) → ℝ) :
    ssrwExp N (fun w => f (fun i => w ⟨i.val, by omega⟩)) = ssrwExp M f := by
  subst h; rfl

private theorem ssrwExp_prefix_eq_st {a b : ℕ} (f : (Fin a → Bool) → ℝ) :
    ssrwExp (a + b) (fun w => f (fun i => w ⟨i.val, by omega⟩)) = ssrwExp a f := by
  have hsplit := ssrwExp_split_add a b (fun w => f (fun i => w ⟨i.val, by omega⟩))
  have hconst : ∀ w₁ : Fin a → Bool,
      ssrwExp b (fun w₂ => f (fun i => (ssrwSplitEquiv a b).symm (w₁, w₂) ⟨i.val, by omega⟩)) =
      f w₁ := by
    intro w₁
    have hfun : (fun w₂ : Fin b → Bool =>
        f (fun i => (ssrwSplitEquiv a b).symm (w₁, w₂) ⟨i.val, by omega⟩)) = fun _ => f w₁ := by
      funext w₂
      congr 1; funext i
      simp only [ssrwSplitEquiv, Equiv.coe_fn_symm_mk, i.isLt, ↓reduceDIte]
    rw [hfun]
    unfold ssrwExp
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp [show (2 : ℝ) ^ b ≠ 0 by positivity]
  rw [hsplit]
  unfold ssrwExp
  congr 1
  refine Finset.sum_congr rfl fun w₁ _ => hconst w₁

private theorem ssrwExp_suffix_eq_st {a b : ℕ} (f : (Fin b → Bool) → ℝ) :
    ssrwExp (a + b) (fun w => f (fun i => w ⟨a + i.val, by omega⟩)) = ssrwExp b f := by
  have hsplit := ssrwExp_split_add a b (fun w => f (fun i => w ⟨a + i.val, by omega⟩))
  have hconst : ∀ w₁ : Fin a → Bool,
      ssrwExp b (fun w₂ => f (fun i => (ssrwSplitEquiv a b).symm (w₁, w₂) ⟨a + i.val, by omega⟩)) =
      ssrwExp b f := by
    intro w₁
    congr 1; funext w₂; congr 1; funext i
    have hnot : ¬ (a + i.val < a) := by omega
    simp only [ssrwSplitEquiv, Equiv.coe_fn_symm_mk, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
  rw [hsplit]
  have hsum : ssrwExp a (fun _ => ssrwExp b f) = ssrwExp b f := by
    unfold ssrwExp
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp [show (2 : ℝ) ^ a ≠ 0 by positivity]
  convert hsum using 2
  ext w₁; exact hconst w₁

private theorem ssrwProb_slice_eq_st {N a d : ℕ} (had : a + d ≤ N) (E : (Fin d → Bool) → Prop) :
    ssrwProb N (fun w => E (ssrwSlice_st a d had w)) = ssrwProb d E := by
  rw [← ssrwExp_indicator, ← ssrwExp_indicator]
  have hN : N = (a + d) + (N - (a + d)) := by omega
  let f : (Fin (a + d) → Bool) → ℝ := fun u =>
    if E (fun i => u ⟨a + i.val, by omega⟩) then 1 else 0
  have h1 := ssrwExp_fin_cast_st hN (fun u => f (fun i => u ⟨i.val, by omega⟩))
  have h2 := ssrwExp_prefix_eq_st (a := a + d) (b := N - (a + d)) f
  have h3 := ssrwExp_suffix_eq_st (a := a) (b := d) (fun v => if E v then 1 else 0)
  calc ssrwExp N (fun w => if E (ssrwSlice_st a d had w) then 1 else 0)
      = ssrwExp N (fun w => f (fun i => w ⟨i.val, by omega⟩)) := rfl
    _ = ssrwExp ((a + d) + (N - (a + d))) (fun u => f (fun i => u ⟨i.val, by omega⟩)) := h1
    _ = ssrwExp (a + d) f := h2
    _ = ssrwExp d (fun v => if E v then 1 else 0) := h3

private theorem mono_le_of_step_st {t : ℕ → ℕ} : ∀ {K : ℕ},
    (∀ s < K, t s ≤ t (s + 1)) → ∀ {a b : ℕ}, a ≤ b → b ≤ K → t a ≤ t b
  | 0, _, a, b, hab, hb => by
      have ha : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha; subst hb0; exact le_rfl
  | K + 1, h, a, b, hab, hb => by
      by_cases hbK : b ≤ K
      · exact mono_le_of_step_st (fun s hs => h s (Nat.lt_succ_of_lt hs)) hab hbK
      · have hbeq : b = K + 1 := by omega
        subst hbeq
        by_cases haK : a = K + 1
        · rw [haK]
        · exact le_trans (mono_le_of_step_st (fun s hs => h s (Nat.lt_succ_of_lt hs)) (by omega) le_rfl)
            (h K (Nat.lt_succ_self K))

/-- **Exact `K`-Block Slice Independence for `ssrwProb`**: for any nondecreasing checkpoints
`t 0 ≤ t 1 ≤ ... ≤ t K ≤ N` and slice predicates `E s` on the `s`-th contiguous block
`[t s, t (s + 1))`, the joint probability factors as the exact product `∏ s < K, ssrwProb d_s (E s)`! -/
private theorem ssrwProb_blocks_all_st : ∀ (K : ℕ) {N : ℕ} (t : ℕ → ℕ)
    (ht_mono : ∀ s < K, t s ≤ t (s + 1)) (ht_le : t K ≤ N)
    (E : (s : ℕ) → (Fin (t (s + 1) - t s) → Bool) → Prop),
    ssrwProb N (fun w => ∀ (s : ℕ) (hs : s < K),
      E s (ssrwSlice_st (t s) (t (s + 1) - t s) (by
        have h1 : t (s + 1) ≤ t K := mono_le_of_step_st ht_mono (by omega) le_rfl
        have h2 := ht_mono s hs; omega) w)) =
      ∏ s ∈ Finset.range K, ssrwProb (t (s + 1) - t s) (E s)
  | 0, N, _, _, _, _ => by
      simp only [Finset.range_zero, Finset.prod_empty]
      have h1 : ssrwProb N (fun _ => True) = 1 := by
        unfold ssrwProb
        simp only [Finset.filter_true, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
          Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
        exact div_self (by positivity)
      simpa using h1
  | K + 1, N, t, ht_mono, ht_le, E => by
      have htK_le : t K ≤ t (K + 1) := ht_mono K (Nat.lt_succ_self K)
      have hmonoK : ∀ s < K, t s ≤ t (s + 1) := fun s hs => ht_mono s (Nat.lt_succ_of_lt hs)
      have hts_le_K : ∀ s < K, t (s + 1) ≤ t K := fun s hs => mono_le_of_step_st hmonoK (by omega) le_rfl
      set a := t K
      set d := t (K + 1) - t K
      have had : a + d = t (K + 1) := Nat.add_sub_of_le htK_le
      have hN_split : N = (a + d) + (N - (a + d)) := by omega
      rw [← ssrwExp_indicator, Finset.prod_range_succ]
      let P1 : (Fin a → Bool) → Prop := fun w₁ =>
        ∀ (s : ℕ) (hs : s < K), E s (ssrwSlice_st (t s) (t (s + 1) - t s) (by
          have h1 := hts_le_K s hs; have h2 := hmonoK s hs; omega) w₁)
      let P2 : (Fin d → Bool) → Prop := E K
      trans (ssrwExp (a + d) (fun u =>
        (if P1 (fun i => u ⟨i.val, by omega⟩) then (1 : ℝ) else 0) *
        (if P2 (fun i => u ⟨a + i.val, by omega⟩) then (1 : ℝ) else 0)))
      · let g : (Fin (a + d) → Bool) → ℝ := fun u =>
          (if P1 (fun i => u ⟨i.val, by omega⟩) then (1 : ℝ) else 0) *
          (if P2 (fun i => u ⟨a + i.val, by omega⟩) then (1 : ℝ) else 0)
        have h1 := ssrwExp_fin_cast_st hN_split (fun u => g (fun i => u ⟨i.val, by omega⟩))
        have h2 := ssrwExp_prefix_eq_st (a := a + d) (b := N - (a + d)) g
        rw [← h2, ← h1]
        congr 1; funext w
        dsimp only [g, P1, P2]
        have hite : ∀ {A B C : Prop} (iA : Decidable A) (iB : Decidable B) (iC : Decidable C),
            (A ↔ B ∧ C) → (@ite ℝ A iA 1 0) = (@ite ℝ B iB 1 0) * (@ite ℝ C iC 1 0) := by
          intro A B C iA iB iC h
          by_cases hB : B <;> by_cases hC : C
          · have hA : A := h.mpr ⟨hB, hC⟩
            simp only [hA, hB, hC, ↓reduceIte, mul_one]
          · have hA : ¬ A := fun ha => hC (h.mp ha).2
            simp only [hA, hB, hC, ↓reduceIte, mul_zero]
          · have hA : ¬ A := fun ha => hB (h.mp ha).1
            simp only [hA, hB, hC, ↓reduceIte, zero_mul]
          · have hA : ¬ A := fun ha => hB (h.mp ha).1
            simp only [hA, hB, hC, ↓reduceIte, zero_mul]
        refine hite _ _ _ ?_
        constructor
        · intro h
          refine ⟨fun s hs => ?_, ?_⟩
          · exact h s (Nat.lt_succ_of_lt hs)
          · exact h K (Nat.lt_succ_self K)
        · rintro ⟨ha, hb⟩ s hs
          by_cases hsk : s = K
          · subst hsk; exact hb
          · exact ha s (by omega)
      rw [ssrwExp_split_add]
      have hinner : ∀ w₁ : Fin a → Bool,
          ssrwExp d (fun w₂ =>
            (if P1 (fun i => (ssrwSplitEquiv a d).symm (w₁, w₂) ⟨i.val, by omega⟩) then (1 : ℝ) else 0) *
            (if P2 (fun i => (ssrwSplitEquiv a d).symm (w₁, w₂) ⟨a + i.val, by omega⟩) then (1 : ℝ) else 0)) =
          (if P1 w₁ then (1 : ℝ) else 0) * ssrwProb d P2 := by
        intro w₁
        have hfun : (fun w₂ : Fin d → Bool =>
            (if P1 (fun i => (ssrwSplitEquiv a d).symm (w₁, w₂) ⟨i.val, by omega⟩) then (1 : ℝ) else 0) *
            (if P2 (fun i => (ssrwSplitEquiv a d).symm (w₁, w₂) ⟨a + i.val, by omega⟩) then (1 : ℝ) else 0)) =
            (fun w₂ => (if P1 w₁ then (1 : ℝ) else 0) * (if P2 w₂ then (1 : ℝ) else 0)) := by
          funext w₂
          congr 1
          · congr 1; congr 1; funext i
            simp only [ssrwSplitEquiv, Equiv.coe_fn_symm_mk, i.isLt, ↓reduceDIte]
          · congr 1; congr 1; funext i
            have hnot : ¬ (a + i.val < a) := by omega
            simp only [ssrwSplitEquiv, Equiv.coe_fn_symm_mk, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
        rw [hfun, ← ssrwExp_indicator]
        unfold ssrwExp
        rw [← Finset.mul_sum, mul_div_assoc]
      have houter : ssrwExp a (fun w₁ => (if P1 w₁ then (1 : ℝ) else 0) * ssrwProb d P2) =
          ssrwProb a P1 * ssrwProb d P2 := by
        rw [← ssrwExp_indicator a P1]
        unfold ssrwExp
        rw [← Finset.sum_mul, mul_div_right_comm]
        congr 2; refine Finset.sum_congr rfl fun w₁ _ => by dsimp only; split_ifs <;> rfl
      have hconv : ssrwExp a (fun w₁ => ssrwExp d (fun w₂ =>
            (if P1 (fun i => (ssrwSplitEquiv a d).symm (w₁, w₂) ⟨i.val, by omega⟩) then (1 : ℝ) else 0) *
            (if P2 (fun i => (ssrwSplitEquiv a d).symm (w₁, w₂) ⟨a + i.val, by omega⟩) then (1 : ℝ) else 0))) =
          ssrwProb a P1 * ssrwProb d P2 := by
        rw [← houter]; congr 1; funext w₁; exact hinner w₁
      rw [hconv]
      have hih := ssrwProb_blocks_all_st K (N := a) t hmonoK le_rfl E
      rw [hih]

/-- Intra-block maximal oscillation bound for `ssrwProb` (direct from `ssrw_etemadi_maximal`). -/
private theorem ssrwProb_max_osc_le_st {d : ℕ} (hd : 1 ≤ d) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ssrwProb d (fun w => ∃ j ≤ d, Λ ≤ |(ssrwPos j w : ℝ)|) ≤
      6 * Real.exp (-(Λ ^ 2 / (18 * (d : ℝ)))) :=
  ssrw_etemadi_maximal hd hΛ


/-! ### §2.4. SSRW Functional Strassen LIL — Upper Cluster Inclusion (`ssrw_strassen_upper`) -/

/-- Helper: finite-product monotonicity for nonnegative real factors. -/
private theorem finset_prod_le_prod_st {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      refine mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

/-- Helper: `log y ≤ y ^ α / α` for `α > 0` and `y > 0`. -/
private theorem log_le_rpow_div_st {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    Real.log y ≤ y ^ α / α := by
  have h1 : Real.log (y ^ α) ≤ y ^ α := by
    linarith only [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy α)]
  rw [Real.log_rpow hy] at h1
  exact (le_div_iff₀ hα).mpr (by linarith only [h1])

/-- Single-horizon SSRW `m`-grid energy upper tail via `abstract_cartesian_box_energy_tail_st`. -/
private theorem ssrwProb_gridEnergy_tail_st {N k m : ℕ} (hkN : k ≤ N) (hm : 1 ≤ m)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hk_ge : ⌈64 * (m : ℝ) / δ⌉₊ + 16 ≤ k) :
    let idx : ℕ → ℕ := fun j => j * k / m
    let M : ℕ := ⌈24 * (m : ℝ) / δ⌉₊ + 2
    ssrwProb N (fun w => 1 + δ < gridEnergy m (fun j => (ssrwPos (idx j) w : ℝ) / ssrwStrassenScale k)) ≤
      2 * (m : ℝ) * (Real.log (k : ℝ)) ^ (-(2 : ℝ)) +
        (2 * (M : ℝ)) ^ m * (Real.log (k : ℝ)) ^ (-(1 + δ / 4)) := by
  intro idx M
  have hk16 : 16 ≤ k := by omega
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hll_pos : 0 < Real.log (Real.log (k : ℝ)) := log_log_pos_of_ge_16_st hk16
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  have hsc_pos : 0 < ssrwStrassenScale k := ssrwStrassenScale_pos_st hk16
  have hidx_mono : ∀ j < m, idx j ≤ idx (j + 1) := fun j _ =>
    Nat.div_le_div_right (Nat.mul_le_mul_right k (Nat.le_succ j))
  have hidxm : idx m = k := by dsimp only [idx]; exact Nat.mul_div_cancel_left k (by omega)
  have hidx_leN : idx m ≤ N := by rw [hidxm]; exact hkN
  have hd_pos : ∀ j : Fin m, 1 ≤ idx (j.val + 1) - idx j.val := by
    intro j
    have hk_m : 2 * m ≤ k := by
      have hceil : 64 * (m : ℝ) / δ ≤ (k : ℝ) := by
        have h1 := Nat.le_ceil (64 * (m : ℝ) / δ)
        have h2 : (⌈64 * (m : ℝ) / δ⌉₊ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by omega)
        linarith only [h1, h2]
      have h64 : 64 * (m : ℝ) ≤ (k : ℝ) := by
        have h1 : 64 * (m : ℝ) ≤ 64 * (m : ℝ) / δ := by
          rw [le_div_iff₀ hδ0]; nlinarith only [hmpos, hδ1]
        linarith only [h1, hceil]
      exact_mod_cast (show (2 * m : ℝ) ≤ (k : ℝ) by linarith only [h64, hmpos])
    have hmul : (j.val + 1) * k = j.val * k + k := by ring
    have hdiv : j.val * k / m + k / m ≤ (j.val * k + k) / m := Nat.div_add_div_le_add_div
    have hkm1 : 1 ≤ k / m := Nat.div_pos (by omega) (by omega)
    dsimp only [idx]; rw [hmul]; omega
  have hd_le : ∀ j : Fin m, ((idx (j.val + 1) - idx j.val : ℕ) : ℝ) ≤
      (1 + δ / 16) * ((k : ℝ) / (m : ℝ)) := by
    intro j
    have h1 : (idx (j.val + 1) : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) * (k : ℝ) / (m : ℝ) := by
      dsimp only [idx]; rw [le_div_iff₀ hmpos]
      exact_mod_cast Nat.div_mul_le_self ((j.val + 1) * k) m
    have h2 : (j.val : ℝ) * (k : ℝ) / (m : ℝ) - 1 ≤ (idx j.val : ℝ) := by
      dsimp only [idx]
      have hdiv := Nat.div_add_mod (j.val * k) m
      have hmod : j.val * k % m < m := Nat.mod_lt _ (by omega)
      have hlt : j.val * k < m * (j.val * k / m) + m := by omega
      have hltR : (j.val : ℝ) * (k : ℝ) < (m : ℝ) * ((j.val * k / m : ℕ) : ℝ) + (m : ℝ) := by
        exact_mod_cast hlt
      rw [sub_le_iff_le_add, div_le_iff₀ hmpos]; linarith only [hltR]
    have hdiff : ((idx (j.val + 1) - idx j.val : ℕ) : ℝ) ≤ (k : ℝ) / (m : ℝ) + 1 := by
      rw [Nat.cast_sub (hidx_mono j.val j.isLt)]
      have hgap : ((j.val + 1 : ℕ) : ℝ) * (k : ℝ) / (m : ℝ) - (j.val : ℝ) * (k : ℝ) / (m : ℝ) =
          (k : ℝ) / (m : ℝ) := by push_cast; ring
      linarith only [h1, h2, hgap]
    have h1_le : (1 : ℝ) ≤ (δ / 16) * ((k : ℝ) / (m : ℝ)) := by
      have hceil : 64 * (m : ℝ) / δ ≤ (k : ℝ) := by
        have h1' := Nat.le_ceil (64 * (m : ℝ) / δ)
        have h2' : (⌈64 * (m : ℝ) / δ⌉₊ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by omega)
        linarith only [h1', h2']
      have h3 : 64 * (m : ℝ) ≤ (k : ℝ) * δ := (div_le_iff₀ hδ0).mp hceil
      have h4 : 16 * (m : ℝ) ≤ δ * (k : ℝ) := by linarith only [h3, hmpos]
      rw [show (δ / 16) * ((k : ℝ) / (m : ℝ)) = (δ * (k : ℝ)) / (16 * (m : ℝ)) by ring,
        one_le_div (by positivity)]
      exact h4
    linarith only [hdiff, h1_le]
  set c_tail : ℝ := Real.log (Real.log (k : ℝ)) / (1 + δ / 16)
  have hc_nn : 0 ≤ c_tail := div_nonneg hll_pos.le (by linarith only [hδ0])
  let Z : Fin m → (Fin N → Bool) → ℝ := fun j w =>
    Real.sqrt (m : ℝ) * ((ssrwPos (idx (j.val + 1)) w : ℝ) - (ssrwPos (idx j.val) w : ℝ)) /
      ssrwStrassenScale k
  have hsum_eq : ∀ w : Fin N → Bool,
      ∑ j : Fin m, (Z j w) ^ 2 =
        gridEnergy m (fun j => (ssrwPos (idx j) w : ℝ) / ssrwStrassenScale k) := by
    intro w
    unfold gridEnergy
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [Z]
    rw [div_pow, mul_pow, Real.sq_sqrt hmpos.le, ← sub_div, div_pow]
    ring
  have hsingle_tail : ∀ (j : Fin m) {b : ℝ}, 0 ≤ b →
      ssrwProb (idx (j.val + 1) - idx j.val)
          (fun u => b ≤ |Real.sqrt (m : ℝ) * (ssrwPos (idx (j.val + 1) - idx j.val) u : ℝ) /
            ssrwStrassenScale k|) ≤
        2 * Real.exp (-(c_tail * b ^ 2)) := by
    intro j b hb
    set d := idx (j.val + 1) - idx j.val
    have hd1 : 1 ≤ d := hd_pos j
    have hdRpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    set lam : ℝ := b * ssrwStrassenScale k / Real.sqrt (m : ℝ)
    have hlam0 : 0 ≤ lam := by positivity
    have hcongr : ssrwProb d (fun u => b ≤ |Real.sqrt (m : ℝ) * (ssrwPos d u : ℝ) / ssrwStrassenScale k|) =
        ssrwProb d (fun u => lam ≤ |(ssrwPos d u : ℝ)|) := by
      refine ssrwProb_congr d fun u => ?_
      rw [abs_div, abs_mul, abs_of_pos (Real.sqrt_pos.mpr hmpos), abs_of_pos hsc_pos,
        le_div_iff₀ hsc_pos]
      dsimp only [lam]
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hmpos), mul_comm |(ssrwPos d u : ℝ)|]
    rw [hcongr]
    have hhoef := ssrw_hoeffding hd1 hlam0
    have hexp : -(lam ^ 2 / (2 * (d : ℝ))) ≤ -(c_tail * b ^ 2) := by
      refine neg_le_neg ?_
      have hlam_sq : lam ^ 2 = b ^ 2 * (2 * (k : ℝ) * Real.log (Real.log (k : ℝ))) / (m : ℝ) := by
        dsimp only [lam, ssrwStrassenScale]
        rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hmpos.le]
      rw [hlam_sq]
      have hd_bd := hd_le j
      have hstep : c_tail * b ^ 2 * (2 * (d : ℝ)) ≤
          b ^ 2 * (2 * (k : ℝ) * Real.log (Real.log (k : ℝ))) / (m : ℝ) := by
        dsimp only [c_tail]
        have h2 : Real.log (Real.log (k : ℝ)) / (1 + δ / 16) * b ^ 2 * (2 * (d : ℝ)) ≤
            Real.log (Real.log (k : ℝ)) / (1 + δ / 16) * b ^ 2 *
              (2 * ((1 + δ / 16) * ((k : ℝ) / (m : ℝ)))) :=
          mul_le_mul_of_nonneg_left (by linarith only [hd_bd]) (by positivity)
        have h3 : Real.log (Real.log (k : ℝ)) / (1 + δ / 16) * b ^ 2 *
            (2 * ((1 + δ / 16) * ((k : ℝ) / (m : ℝ)))) =
            b ^ 2 * (2 * (k : ℝ) * Real.log (Real.log (k : ℝ))) / (m : ℝ) := by
          have hne : (1 + δ / 16 : ℝ) ≠ 0 := by linarith only [hδ0]
          field_simp [hne, hmpos.ne']
        linarith only [h2, h3]
      exact (le_div_iff₀ (by positivity)).mpr hstep
    exact le_trans hhoef (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num))
  have hZ_slice : ∀ (j : Fin m) (w : Fin N → Bool),
      Z j w = Real.sqrt (m : ℝ) *
        (ssrwPos (idx (j.val + 1) - idx j.val)
          (ssrwSlice_st (idx j.val) (idx (j.val + 1) - idx j.val)
            (by have h1 := mono_le_of_step_st hidx_mono (a := j.val + 1) (b := m) j.isLt le_rfl
                have h2 := hidx_mono j.val j.isLt; omega) w) : ℝ) / ssrwStrassenScale k := by
    intro j w
    dsimp only [Z]
    have hadd : idx j.val + (idx (j.val + 1) - idx j.val) = idx (j.val + 1) :=
      Nat.add_sub_of_le (hidx_mono j.val j.isLt)
    have hle_j : idx j.val + (idx (j.val + 1) - idx j.val) ≤ N := by
      have h1 := mono_le_of_step_st hidx_mono (a := j.val + 1) (b := m) j.isLt le_rfl
      omega
    have hp := ssrwPos_slice_st (N := N) (a := idx j.val) (d := idx (j.val + 1) - idx j.val)
      (k := idx (j.val + 1) - idx j.val) hle_j le_rfl w
    have hp' : ssrwPos (idx (j.val + 1)) w - ssrwPos (idx j.val) w =
        ssrwPos (idx (j.val + 1) - idx j.val)
          (ssrwSlice_st (idx j.val) (idx (j.val + 1) - idx j.val) hle_j w) := by
      simpa only [hadd] using hp
    rw [← hp', Int.cast_sub]
  have h_ext : ∀ j : Fin m,
      ssrwProb N (fun w => 2 < |Z j w|) ≤ 2 * (Real.log (k : ℝ)) ^ (-(2 : ℝ)) := by
    intro j
    have hle1 : ssrwProb N (fun w => 2 < |Z j w|) ≤
        ssrwProb N (fun w => (2 : ℝ) ≤ |Z j w|) :=
      ssrwProb_mono N fun w hw => hw.le
    have hslice : ssrwProb N (fun w => (2 : ℝ) ≤ |Z j w|) =
        ssrwProb (idx (j.val + 1) - idx j.val)
          (fun u => (2 : ℝ) ≤ |Real.sqrt (m : ℝ) * (ssrwPos (idx (j.val + 1) - idx j.val) u : ℝ) /
            ssrwStrassenScale k|) := by
      have h1 := ssrwProb_slice_eq_st (N := N) (a := idx j.val) (d := idx (j.val + 1) - idx j.val)
        (by have h1 := mono_le_of_step_st hidx_mono (a := j.val + 1) (b := m) j.isLt le_rfl
            have h2 := hidx_mono j.val j.isLt; omega)
        (fun u => (2 : ℝ) ≤ |Real.sqrt (m : ℝ) * (ssrwPos (idx (j.val + 1) - idx j.val) u : ℝ) /
          ssrwStrassenScale k|)
      rw [← h1]
      exact ssrwProb_congr N fun w => by rw [hZ_slice j w]
    have htail := hsingle_tail j (b := 2) (by norm_num)
    have h4c : 2 * Real.log (Real.log (k : ℝ)) ≤ c_tail * (2 : ℝ) ^ 2 := by
      dsimp only [c_tail]
      rw [show Real.log (Real.log (k : ℝ)) / (1 + δ / 16) * (2 : ℝ) ^ 2 =
        Real.log (Real.log (k : ℝ)) * (4 / (1 + δ / 16)) by ring]
      have hge2 : (2 : ℝ) ≤ 4 / (1 + δ / 16) := by
        rw [le_div_iff₀ (by linarith only [hδ0])]; linarith only [hδ1]
      nlinarith only [hge2, hll_pos]
    have hexp_rpow : Real.exp (-(c_tail * (2 : ℝ) ^ 2)) ≤ (Real.log (k : ℝ)) ^ (-(2 : ℝ)) := by
      rw [Real.rpow_def_of_pos hlogk_pos]
      exact Real.exp_le_exp.mpr (by linarith only [h4c])
    calc ssrwProb N (fun w => 2 < |Z j w|)
        ≤ ssrwProb N (fun w => (2 : ℝ) ≤ |Z j w|) := hle1
      _ ≤ 2 * Real.exp (-(c_tail * (2 : ℝ) ^ 2)) := by rw [hslice]; exact htail
      _ ≤ 2 * (Real.log (k : ℝ)) ^ (-(2 : ℝ)) := mul_le_mul_of_nonneg_left hexp_rpow (by norm_num)
  have h_box : ∀ b : Fin m → ℝ, (∀ j, 0 ≤ b j ∧ b j ≤ 2) →
      ssrwProb N (fun w => ∀ j : Fin m, b j ≤ |Z j w|) ≤
        ∏ j : Fin m, (2 * Real.exp (-(c_tail * (b j) ^ 2))) := by
    intro b hb
    let E : (s : ℕ) → (Fin (idx (s + 1) - idx s) → Bool) → Prop := fun s u =>
      if hs : s < m then
        b ⟨s, hs⟩ ≤ |Real.sqrt (m : ℝ) * (ssrwPos (idx (s + 1) - idx s) u : ℝ) / ssrwStrassenScale k|
      else True
    have hcongr : ssrwProb N (fun w => ∀ j : Fin m, b j ≤ |Z j w|) =
        ssrwProb N (fun w => ∀ (s : ℕ) (hs : s < m),
          E s (ssrwSlice_st (idx s) (idx (s + 1) - idx s) (by
            have h1 := mono_le_of_step_st hidx_mono (a := s + 1) (b := m) hs le_rfl
            have h2 := hidx_mono s hs; omega) w)) := by
      refine ssrwProb_congr N fun w => ?_
      constructor
      · intro h s hs
        dsimp only [E]; simp only [hs, ↓reduceDIte]
        have h1 := h ⟨s, hs⟩
        rwa [hZ_slice ⟨s, hs⟩ w] at h1
      · intro h j
        have h1 := h j.val j.isLt
        dsimp only [E] at h1; simp only [j.isLt, ↓reduceDIte] at h1
        rwa [hZ_slice j w]
    rw [hcongr, ssrwProb_blocks_all_st m idx hidx_mono hidx_leN E, ← Fin.prod_univ_eq_prod_range]
    refine finset_prod_le_prod_st Finset.univ _ _ (fun j _ => ssrwProb_nonneg _ _) fun j _ => ?_
    have hEj : ssrwProb (idx (j.val + 1) - idx j.val) (E j.val) =
        ssrwProb (idx (j.val + 1) - idx j.val)
          (fun u => b j ≤ |Real.sqrt (m : ℝ) * (ssrwPos (idx (j.val + 1) - idx j.val) u : ℝ) /
            ssrwStrassenScale k|) := by
      refine ssrwProb_congr _ fun u => ?_
      dsimp only [E]; simp only [j.isLt, ↓reduceDIte]
    rw [hEj]
    exact hsingle_tail j (hb j).1
  have habs := abstract_cartesian_box_energy_tail_st (ssrwProb N)
    (fun h => ssrwProb_mono N h)
    (fun s E => ssrwProb_union_finset_le_st N s E)
    hm hδ0 hc_nn Z h_ext h_box
  have hcongr_main : ssrwProb N (fun w => 1 + δ < gridEnergy m (fun j => (ssrwPos (idx j) w : ℝ) / ssrwStrassenScale k)) =
      ssrwProb N (fun w => 1 + δ < ∑ j : Fin m, (Z j w) ^ 2) :=
    ssrwProb_congr N fun w => by rw [hsum_eq w]
  rw [hcongr_main]
  have hexp_main : Real.exp (-(c_tail * (1 + δ / 2))) ≤ (Real.log (k : ℝ)) ^ (-(1 + δ / 4)) := by
    rw [Real.rpow_def_of_pos hlogk_pos]
    refine Real.exp_le_exp.mpr ?_
    have hge : 1 + δ / 4 ≤ (1 + δ / 2) / (1 + δ / 16) := by
      rw [le_div_iff₀ (by linarith only [hδ0])]
      nlinarith only [hδ0, hδ1]
    have hmul : (1 + δ / 4) * Real.log (Real.log (k : ℝ)) ≤ c_tail * (1 + δ / 2) := by
      dsimp only [c_tail]
      have h1 : Real.log (Real.log (k : ℝ)) / (1 + δ / 16) * (1 + δ / 2) =
          ((1 + δ / 2) / (1 + δ / 16)) * Real.log (Real.log (k : ℝ)) := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right hge hll_pos.le
    linarith only [hmul]
  have hmul_rhs : (2 * (M : ℝ)) ^ m * Real.exp (-(c_tail * (1 + δ / 2))) ≤
      (2 * (M : ℝ)) ^ m * (Real.log (k : ℝ)) ^ (-(1 + δ / 4)) :=
    mul_le_mul_of_nonneg_left hexp_main (by positivity)
  have hring : (m : ℝ) * (2 * (Real.log (k : ℝ)) ^ (-(2 : ℝ))) =
      2 * (m : ℝ) * (Real.log (k : ℝ)) ^ (-(2 : ℝ)) := by ring
  linarith only [habs, hmul_rhs, hring]

/-- Single-block intra-block oscillation bound for SSRW Strassen upper inclusion. -/
private theorem ssrw_upper_osc_block_st {N kn m a b : ℕ} {ε₀ : ℝ}
    (hkn16 : 16 ≤ kn) (hm1 : 1 ≤ m) (hε₀_pos : 0 < ε₀)
    (hm_ge : 40000 / ε₀ ^ 2 ≤ (m : ℝ))
    (hab : a ≤ b) (hbN : b ≤ N) (hlen : ((b - a : ℕ) : ℝ) ≤ 2 * (kn : ℝ) / (m : ℝ)) :
    ssrwProb N (fun w => ∃ r, a ≤ r ∧ r ≤ b ∧
      (ε₀ / 32) * ssrwStrassenScale kn ≤ |(ssrwPos r w : ℝ) - (ssrwPos a w : ℝ)|) ≤
      6 * (Real.log (kn : ℝ)) ^ (-(2 : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogkn_pos : 0 < Real.log (kn : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < kn by omega))
  rcases Nat.eq_zero_or_pos (b - a) with h0 | hdpos
  · have heq : a = b := by omega
    subst heq
    have hzero : ssrwProb N (fun w => ∃ r, a ≤ r ∧ r ≤ a ∧
        (ε₀ / 32) * ssrwStrassenScale kn ≤ |(ssrwPos r w : ℝ) - (ssrwPos a w : ℝ)|) = 0 := by
      unfold ssrwProb
      have : (Finset.univ.filter (fun w : Fin N → Bool => ∃ r, a ≤ r ∧ r ≤ a ∧
          (ε₀ / 32) * ssrwStrassenScale kn ≤ |(ssrwPos r w : ℝ) - (ssrwPos a w : ℝ)|)) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨r, h1, h2, h3⟩
        have hra : r = a := by omega
        subst hra; simp only [sub_self, abs_zero] at h3
        have : 0 < (ε₀ / 32) * ssrwStrassenScale kn := mul_pos (by positivity) (ssrwStrassenScale_pos_st hkn16)
        linarith only [h3, this]
      simp [this]
    rw [hzero]; positivity
  · set d := b - a
    have hslice : ssrwProb N (fun w => ∃ r, a ≤ r ∧ r ≤ b ∧
          (ε₀ / 32) * ssrwStrassenScale kn ≤ |(ssrwPos r w : ℝ) - (ssrwPos a w : ℝ)|) =
        ssrwProb d (fun u => ∃ j ≤ d, (ε₀ / 32) * ssrwStrassenScale kn ≤ |(ssrwPos j u : ℝ)|) := by
      have h1 := ssrwProb_slice_eq_st (N := N) (a := a) (d := d) (by omega)
        (fun u => ∃ j ≤ d, (ε₀ / 32) * ssrwStrassenScale kn ≤ |(ssrwPos j u : ℝ)|)
      rw [← h1]
      refine ssrwProb_congr N fun w => ?_
      constructor
      · rintro ⟨r, hra, hrb, hge⟩
        refine ⟨r - a, by omega, ?_⟩
        have hp := ssrwPos_slice_st (N := N) (a := a) (d := d) (k := r - a) (by omega) (by omega) w
        have hp' : ssrwPos r w - ssrwPos a w = ssrwPos (r - a) (ssrwSlice_st a d (by omega) w) := by
          simpa only [Nat.add_sub_of_le hra] using hp
        rw [← hp', Int.cast_sub]; exact hge
      · rintro ⟨j, hjd, hge⟩
        refine ⟨a + j, by omega, by omega, ?_⟩
        have hp := ssrwPos_slice_st (N := N) (a := a) (d := d) (k := j) (by omega) hjd w
        rw [← hp, Int.cast_sub] at hge; exact hge
    rw [hslice]
    have hosc := ssrwProb_max_osc_le_st hdpos (Λ := (ε₀ / 32) * ssrwStrassenScale kn)
      (mul_nonneg (by positivity) (ssrwStrassenScale_pos_st hkn16).le)
    have hexp_le : -(((ε₀ / 32) * ssrwStrassenScale kn) ^ 2 / (18 * (d : ℝ))) ≤
        -(2 * Real.log (Real.log (kn : ℝ))) := by
      refine neg_le_neg ?_
      have hll := log_log_pos_of_ge_16_st hkn16
      have hsc_sq : ssrwStrassenScale kn ^ 2 = 2 * (kn : ℝ) * Real.log (Real.log (kn : ℝ)) := by
        unfold ssrwStrassenScale; exact Real.sq_sqrt (by positivity)
      rw [mul_pow, hsc_sq, le_div_iff₀ (by positivity)]
      have h1 : 2 * Real.log (Real.log (kn : ℝ)) * (18 * (d : ℝ)) ≤
          2 * Real.log (Real.log (kn : ℝ)) * (18 * (2 * (kn : ℝ) / (m : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith only [hlen]) (by positivity)
      have h2 : 72 * (kn : ℝ) / (m : ℝ) ≤ (ε₀ / 32) ^ 2 * (2 * (kn : ℝ)) := by
        have h3 : (72 : ℝ) / (m : ℝ) ≤ (ε₀ / 32) ^ 2 * 2 := by
          rw [div_le_iff₀ hm_pos]
          have h4 : 40000 ≤ (m : ℝ) * ε₀ ^ 2 := (div_le_iff₀ (by positivity)).mp hm_ge
          have h5 : (ε₀ / 32) ^ 2 * 2 * (m : ℝ) = ((m : ℝ) * ε₀ ^ 2) / 512 := by ring
          linarith only [h4, h5]
        have hkn_nn : (0 : ℝ) ≤ (kn : ℝ) := Nat.cast_nonneg _
        nlinarith only [h3, hkn_nn, show 72 * (kn : ℝ) / (m : ℝ) = (72 / (m : ℝ)) * (kn : ℝ) by ring]
      have h3 : 2 * Real.log (Real.log (kn : ℝ)) * (18 * (2 * (kn : ℝ) / (m : ℝ))) =
          Real.log (Real.log (kn : ℝ)) * (72 * (kn : ℝ) / (m : ℝ)) := by ring
      nlinarith only [h1, h2, h3, hll]
    have hrpow : Real.exp (-(2 * Real.log (Real.log (kn : ℝ)))) = (Real.log (kn : ℝ)) ^ (-(2 : ℝ)) := by
      rw [Real.rpow_def_of_pos hlogkn_pos]; congr 1; ring
    exact le_trans hosc (by rw [← hrpow]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num))

/-- Scale-ratio bound between consecutive geometric horizons `kn ≤ k ≤ (1 + 2 θ) * kn`. -/
private theorem ssrw_upper_scale_ratio_st {kn k : ℕ} {θ : ℝ}
    (hkn100 : 100 ≤ kn) (hkn_le_k : kn ≤ k) (hθ0 : 0 < θ)
    (hk_le_rho : (k : ℝ) ≤ (1 + 2 * θ) * (kn : ℝ)) :
    ssrwStrassenScale k ≤ (1 + 2 * θ) * ssrwStrassenScale kn := by
  have hkn_pos : (0 : ℝ) < (kn : ℝ) := Nat.cast_pos.mpr (by omega)
  have hll_ratio : Real.log (Real.log (k : ℝ)) ≤ (1 + 2 * θ) * Real.log (Real.log (kn : ℝ)) := by
    have hlogk_le : Real.log (k : ℝ) ≤ Real.log (kn : ℝ) + 2 * θ := by
      have h1 := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hk_le_rho
      rw [Real.log_mul (by positivity) hkn_pos.ne'] at h1
      have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 2 * θ by positivity)
      linarith only [h1, h2]
    have hlogkn_ge4 : 4 ≤ Real.log (kn : ℝ) := by
      have hknR : (100 : ℝ) ≤ (kn : ℝ) := Nat.cast_le.mpr hkn100
      have h4 : Real.exp 4 < 100 := by
        have he : Real.exp 1 < 272 / 100 := by linarith only [Real.exp_one_lt_d9]
        have h4eq : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h4eq]
        have h2 : (Real.exp 1) ^ 2 < (272 / 100 : ℝ) ^ 2 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by decide)
        have h4lt : (Real.exp 1) ^ 4 < ((272 / 100 : ℝ) ^ 2) ^ 2 := by nlinarith only [h2, sq_nonneg (Real.exp 1)]
        have hnum : ((272 / 100 : ℝ) ^ 2) ^ 2 < 100 := by norm_num
        linarith only [h4lt, hnum]
      have hlog := Real.log_lt_log (Real.exp_pos 4) (lt_of_lt_of_le h4 hknR)
      rw [Real.log_exp] at hlog; exact hlog.le
    have hll_ge1 : 1 ≤ Real.log (Real.log (kn : ℝ)) := by
      have he4 : Real.exp 1 < 4 := by linarith only [Real.exp_one_lt_d9]
      have h := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le he4 hlogkn_ge4)
      rw [Real.log_exp] at h; exact h.le
    have h1 : Real.log (Real.log (k : ℝ)) - Real.log (Real.log (kn : ℝ)) ≤
        2 * θ / Real.log (kn : ℝ) := by
      have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
      rw [← Real.log_div hlogk_pos.ne'
        (by linarith only [hlogkn_ge4] : Real.log (kn : ℝ) ≠ 0)]
      have hsub := Real.log_le_sub_one_of_pos (div_pos hlogk_pos (by linarith only [hlogkn_ge4]))
      have hdiv : Real.log (k : ℝ) / Real.log (kn : ℝ) - 1 ≤ 2 * θ / Real.log (kn : ℝ) := by
        rw [div_sub_one (by linarith only [hlogkn_ge4] : Real.log (kn : ℝ) ≠ 0)]
        exact div_le_div_of_nonneg_right (by linarith only [hlogk_le]) (by linarith only [hlogkn_ge4])
      linarith only [hsub, hdiv]
    have h2 : 2 * θ / Real.log (kn : ℝ) ≤ 2 * θ * Real.log (Real.log (kn : ℝ)) := by
      have hdiv1 : 2 * θ / Real.log (kn : ℝ) ≤ 2 * θ :=
        div_le_self (by positivity) (by linarith only [hlogkn_ge4])
      nlinarith only [hdiv1, hll_ge1, hθ0]
    linarith only [h1, h2]
  unfold ssrwStrassenScale
  rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 1 + 2 * θ by positivity),
    ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  have hll_k_pos := log_log_pos_of_ge_16_st (by omega : 16 ≤ k)
  have hmul := mul_le_mul hk_le_rho hll_ratio hll_k_pos.le (by positivity)
  nlinarith only [hmul]

/-- Deterministic horizon-interpolation transfer for SSRW upper inclusion: if `kn ≤ k ≤ k_hi ≤ N`
with `k ≤ (1 + 2 θ) * kn`, grid energy at `kn` is `≤ 1 + δ`, intra-block oscillations on `[0, kn]`
and `[kn, k_hi]` are `≤ ε₀ / 32`, then `∃ g ∈ K_Strassen` within `ε` of `ssrwStrassenPath w k`! -/
private theorem ssrw_upper_det_step_st {N kn k k_hi m : ℕ} {ε ε₀ δ θ : ℝ}
    (w : Fin N → Bool) (hε₀_pos : 0 < ε₀) (hε₀_le1 : ε₀ ≤ 1) (hε₀_le : ε₀ ≤ ε)
    (hδ0 : 0 < δ) (hδ_eq : δ = ε₀ / 16) (hθ0 : 0 < θ) (hθ_eps : θ ≤ ε₀ / 64)
    (hθ_m : θ ≤ 1 / (4 * (m : ℝ))) (hm1 : 1 ≤ m) (hkn100 : 100 ≤ kn)
    (hkn_le_k : kn ≤ k) (hk_le_khi : k ≤ k_hi) (hkhi_leN : k_hi ≤ N)
    (h2_rtm : 2 / Real.sqrt (m : ℝ) ≤ ε₀ / 32) (h2_rtkn : 2 / Real.sqrt (kn : ℝ) ≤ ε₀ / 32)
    (hk_le_rho : (k : ℝ) ≤ (1 + 2 * θ) * (kn : ℝ))
    (hnot_en : gridEnergy m (fun j => (ssrwPos (j * kn / m) w : ℝ) / ssrwStrassenScale kn) ≤ 1 + δ)
    (hnot_osc : ∀ j < m, ∀ r, j * kn / m ≤ r → r ≤ (j + 1) * kn / m →
      |(ssrwPos r w : ℝ) - (ssrwPos (j * kn / m) w : ℝ)| / ssrwStrassenScale kn ≤ ε₀ / 32)
    (hnot_ext : ∀ r, kn ≤ r → r ≤ k_hi →
      |(ssrwPos r w : ℝ) - (ssrwPos kn w : ℝ)| / ssrwStrassenScale kn ≤ ε₀ / 32) :
    ∃ g : ℝ → ℝ, InStrassenBall g ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, |ssrwStrassenPath (finBitsExtend w) k t - g t| ≤ ε := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkn_pos : (0 : ℝ) < (kn : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkn16 : 16 ≤ kn := by omega
  have hkN : k ≤ N := le_trans hk_le_khi hkhi_leN
  have hθ_le1 : θ ≤ 1 / 64 := le_trans hθ_eps (by linarith only [hε₀_le1])
  have hsc_n_pos : 0 < ssrwStrassenScale kn := ssrwStrassenScale_pos_st hkn16
  have hsc_k_pos : 0 < ssrwStrassenScale k := ssrwStrassenScale_pos_st (by omega)
  have hsc_ratio := ssrw_upper_scale_ratio_st hkn100 hkn_le_k hθ0 hk_le_rho
  obtain ⟨g, hg, hg_kn⟩ := path_approx_of_energy_and_osc_st
    (a := fun q => (ssrwPos q w : ℝ)) (by simp [ssrwPos_zero]) hsc_n_pos hδ0 (by positivity)
    hm1 (by omega : 1 ≤ kn) (fun j => j * kn / m) (by simp) (Nat.mul_div_cancel_left _ (by omega))
    (fun j _ => Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ j)))
    (fun j _ => by
      have h1 : ((j * kn / m : ℕ) : ℝ) ≤ (j : ℝ) * (kn : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ hm_pos]; exact_mod_cast Nat.div_mul_le_self (j * kn) m
      have h2 : (j : ℝ) * (kn : ℝ) / (m : ℝ) - 1 ≤ ((j * kn / m : ℕ) : ℝ) := by
        have hdiv := Nat.div_add_mod (j * kn) m
        have hmod := Nat.mod_lt (j * kn) (show 0 < m by omega)
        have hlt : j * kn < m * (j * kn / m) + m := by omega
        have hltR : (j : ℝ) * (kn : ℝ) < (m : ℝ) * ((j * kn / m : ℕ) : ℝ) + (m : ℝ) := by exact_mod_cast hlt
        rw [sub_le_iff_le_add, div_le_iff₀ hm_pos]; linarith only [hltR]
      rw [abs_le]
      have hquot : (j : ℝ) * (kn : ℝ) / (m : ℝ) / (kn : ℝ) = (j : ℝ) / (m : ℝ) := by
        field_simp [hm_pos.ne', hkn_pos.ne']
      constructor
      · have hdiv2 := div_le_div_of_nonneg_right h2 hkn_pos.le
        rw [sub_div, hquot] at hdiv2; linarith only [hdiv2]
      · have hdiv1 := div_le_div_of_nonneg_right h1 hkn_pos.le
        rw [hquot] at hdiv1; linarith only [hdiv1, show (0 : ℝ) ≤ 1 / (kn : ℝ) by positivity])
    hnot_en hnot_osc
  have hsc_diff_gen : ∀ x : ℝ, |x / ssrwStrassenScale kn| ≤ 2 →
      |x / ssrwStrassenScale k - x / ssrwStrassenScale kn| ≤ 4 * θ := by
    intro x hx
    have hfac : x / ssrwStrassenScale k - x / ssrwStrassenScale kn =
        (x / ssrwStrassenScale kn) * (ssrwStrassenScale kn / ssrwStrassenScale k - 1) := by
      field_simp [hsc_n_pos.ne', hsc_k_pos.ne']
    rw [hfac, abs_mul]
    have hrat_le1 : ssrwStrassenScale kn / ssrwStrassenScale k ≤ 1 :=
      (div_le_one hsc_k_pos).mpr (ssrwStrassenScale_mono_st hkn16 hkn_le_k)
    have hrat_ge : 1 - 2 * θ ≤ ssrwStrassenScale kn / ssrwStrassenScale k := by
      rw [le_div_iff₀ hsc_k_pos]
      have h1 := mul_le_mul_of_nonneg_left hsc_ratio (show (0 : ℝ) ≤ 1 - 2 * θ by linarith only [hθ_le1])
      have h2 : (1 - 2 * θ) * (1 + 2 * θ) ≤ 1 := by nlinarith only [sq_nonneg θ]
      nlinarith only [h1, h2, hsc_n_pos]
    have habs_rat : |ssrwStrassenScale kn / ssrwStrassenScale k - 1| ≤ 2 * θ :=
      abs_le.mpr ⟨by linarith only [hrat_ge], by linarith only [hrat_le1, hθ0]⟩
    nlinarith only [hx, habs_rat, abs_nonneg (x / ssrwStrassenScale kn), hθ0]
  have hrt2θ : Real.sqrt (2 * θ) ≤ ε₀ / 16 := by
    calc Real.sqrt (2 * θ)
        ≤ Real.sqrt (1 / (m : ℝ)) := Real.sqrt_le_sqrt (by
            have : 2 * θ ≤ 2 * (1 / (4 * (m : ℝ))) := by linarith only [hθ_m]
            linarith only [this, show (0 : ℝ) < 1 / (m : ℝ) by positivity,
              show 2 * (1 / (4 * (m : ℝ))) = (1 / 2) * (1 / (m : ℝ)) by ring])
      _ = 1 / Real.sqrt (m : ℝ) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      _ ≤ ε₀ / 16 := by linarith only [h2_rtm, show 2 / Real.sqrt (m : ℝ) = 2 * (1 / Real.sqrt (m : ℝ)) by ring, hε₀_pos]
  have hpt_walk : ∀ q ≤ k, |(ssrwPos q w : ℝ) / ssrwStrassenScale k - g ((q : ℝ) / (k : ℝ))| ≤ ε₀ / 2 := by
    intro q hqk
    have hq0' : 0 ≤ (q : ℝ) / (k : ℝ) := by positivity
    have hq1' : (q : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (Nat.cast_le.mpr hqk)
    by_cases hq_le : q ≤ kn
    · have hq0 : 0 ≤ (q : ℝ) / (kn : ℝ) := by positivity
      have hq1 : (q : ℝ) / (kn : ℝ) ≤ 1 := (div_le_one hkn_pos).mpr (Nat.cast_le.mpr hq_le)
      have hkn_eval := hg_kn ((q : ℝ) / (kn : ℝ)) ⟨hq0, hq1⟩
      rw [div_mul_cancel₀ _ hkn_pos.ne', seqLinInterp_nat] at hkn_eval
      have hkn_bd : |(ssrwPos q w : ℝ) / ssrwStrassenScale kn - g ((q : ℝ) / (kn : ℝ))| ≤ 6 * ε₀ / 32 := by
        linarith only [hkn_eval, hδ_eq, h2_rtm, h2_rtkn]
      have hval_bd : |(ssrwPos q w : ℝ) / ssrwStrassenScale kn| ≤ 2 := by
        have hg1 := hg.abs_le_one hq0 hq1
        have htri := abs_sub_le ((ssrwPos q w : ℝ) / ssrwStrassenScale kn) (g ((q : ℝ) / (kn : ℝ))) 0
        rw [sub_zero, sub_zero] at htri
        linarith only [htri, hg1, hkn_bd, hε₀_le1]
      have hsc_diff := hsc_diff_gen (ssrwPos q w : ℝ) hval_bd
      have harg_dist : |(q : ℝ) / (kn : ℝ) - (q : ℝ) / (k : ℝ)| ≤ 2 * θ := by
        have hge : (q : ℝ) / (k : ℝ) ≤ (q : ℝ) / (kn : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg q) hkn_pos (Nat.cast_le.mpr hkn_le_k)
        rw [abs_of_nonneg (sub_nonneg.mpr hge)]
        have hdiff : (q : ℝ) / (kn : ℝ) - (q : ℝ) / (k : ℝ) =
            ((q : ℝ) / (kn : ℝ)) * (((k : ℝ) - (kn : ℝ)) / (k : ℝ)) := by
          field_simp [hkn_pos.ne', hk_pos.ne']
        rw [hdiff]
        have hfrac : ((k : ℝ) - (kn : ℝ)) / (k : ℝ) ≤ 2 * θ := by
          rw [div_le_iff₀ hk_pos]
          have hk_ge_kn : (kn : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkn_le_k
          nlinarith only [hk_le_rho, hk_ge_kn, hθ0]
        have hfrac_nn : 0 ≤ ((k : ℝ) - (kn : ℝ)) / (k : ℝ) :=
          div_nonneg (by linarith only [Nat.cast_le (α := ℝ).mpr hkn_le_k]) hk_pos.le
        nlinarith only [hq1, hfrac, hfrac_nn, hq0]
      have hg_shift : |g ((q : ℝ) / (kn : ℝ)) - g ((q : ℝ) / (k : ℝ))| ≤ ε₀ / 16 :=
        le_trans (hg.holder_half hq0 hq1 hq0' hq1') (le_trans (Real.sqrt_le_sqrt harg_dist) hrt2θ)
      have htri1 := abs_sub_le ((ssrwPos q w : ℝ) / ssrwStrassenScale k)
        ((ssrwPos q w : ℝ) / ssrwStrassenScale kn) (g ((q : ℝ) / (kn : ℝ)))
      have htri2 := abs_sub_le ((ssrwPos q w : ℝ) / ssrwStrassenScale k)
        (g ((q : ℝ) / (kn : ℝ))) (g ((q : ℝ) / (k : ℝ)))
      linarith only [htri1, htri2, hsc_diff, hkn_bd, hg_shift, hθ_eps, hε₀_pos]
    · push Not at hq_le
      have hext_q := hnot_ext q hq_le.le (le_trans hqk hk_le_khi)
      have hkn_eval := hg_kn 1 ⟨zero_le_one, le_rfl⟩
      rw [one_mul, seqLinInterp_nat] at hkn_eval
      have hkn_bd : |(ssrwPos kn w : ℝ) / ssrwStrassenScale kn - g 1| ≤ 6 * ε₀ / 32 := by
        linarith only [hkn_eval, hδ_eq, h2_rtm, h2_rtkn]
      have hq_diff : |(ssrwPos q w : ℝ) / ssrwStrassenScale k -
          (ssrwPos kn w : ℝ) / ssrwStrassenScale k| ≤ ε₀ / 32 := by
        rw [← sub_div, abs_div, abs_of_pos hsc_k_pos]
        calc |(ssrwPos q w : ℝ) - (ssrwPos kn w : ℝ)| / ssrwStrassenScale k
            ≤ |(ssrwPos q w : ℝ) - (ssrwPos kn w : ℝ)| / ssrwStrassenScale kn :=
              div_le_div_of_nonneg_left (abs_nonneg _) hsc_n_pos (ssrwStrassenScale_mono_st hkn16 hkn_le_k)
          _ ≤ ε₀ / 32 := hext_q
      have hval_bd : |(ssrwPos kn w : ℝ) / ssrwStrassenScale kn| ≤ 2 := by
        have hg1 := hg.abs_le_one zero_le_one le_rfl
        have htri := abs_sub_le ((ssrwPos kn w : ℝ) / ssrwStrassenScale kn) (g 1) 0
        rw [sub_zero, sub_zero] at htri
        linarith only [htri, hg1, hkn_bd, hε₀_le1]
      have hsc_diff := hsc_diff_gen (ssrwPos kn w : ℝ) hval_bd
      have hdist : |1 - (q : ℝ) / (k : ℝ)| ≤ 2 * θ := by
        rw [abs_of_nonneg (sub_nonneg.mpr hq1'), one_sub_div hk_pos.ne', div_le_iff₀ hk_pos]
        have hq_ge : (kn : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq_le.le
        have hk_ge : (kn : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkn_le_k
        nlinarith only [hk_le_rho, hq_ge, hk_ge, hθ0]
      have hg_shift : |g 1 - g ((q : ℝ) / (k : ℝ))| ≤ ε₀ / 16 :=
        le_trans (hg.holder_half zero_le_one le_rfl hq0' hq1') (le_trans (Real.sqrt_le_sqrt hdist) hrt2θ)
      have htri1 := abs_sub_le ((ssrwPos q w : ℝ) / ssrwStrassenScale k)
        ((ssrwPos kn w : ℝ) / ssrwStrassenScale k) ((ssrwPos kn w : ℝ) / ssrwStrassenScale kn)
      have htri2 := abs_sub_le ((ssrwPos q w : ℝ) / ssrwStrassenScale k)
        ((ssrwPos kn w : ℝ) / ssrwStrassenScale kn) (g 1)
      have htri3 := abs_sub_le ((ssrwPos q w : ℝ) / ssrwStrassenScale k)
        (g 1) (g ((q : ℝ) / (k : ℝ)))
      linarith only [htri1, htri2, htri3, hq_diff, hsc_diff, hkn_bd, hg_shift, hθ_eps, hε₀_pos]
  refine ⟨g, hg, fun t ht => ?_⟩
  have htk0 : 0 ≤ t * (k : ℝ) := mul_nonneg ht.1 hk_pos.le
  unfold ssrwStrassenPath ssrwLinInterp
  by_cases ht1 : t = 1
  · subst ht1
    rw [one_mul, seqLinInterp_nat, ssrwWalk_finBitsExtend w hkN]
    have h1 := hpt_walk k le_rfl
    rw [div_self hk_pos.ne'] at h1
    linarith only [h1, hε₀_le, hε₀_pos]
  · have ht_lt : t < 1 := lt_of_le_of_ne ht.2 ht1
    set r := ⌊t * (k : ℝ)⌋₊
    have hr_le : r ≤ k := Nat.floor_le_of_le (by nlinarith only [ht.2, hk_pos])
    have hr1_le : r + 1 ≤ k := by
      have hr_lt : r < k := (Nat.floor_lt htk0).mpr (by nlinarith only [ht_lt, hk_pos])
      omega
    have hlin_eq : seqLinInterp (ssrwWalk (finBitsExtend w)) (t * (k : ℝ)) / ssrwStrassenScale k =
        seqLinInterp (fun q => ssrwWalk (finBitsExtend w) q / ssrwStrassenScale k) (t * (k : ℝ)) := by
      unfold seqLinInterp
      by_cases hx0 : t * (k : ℝ) ≤ 0
      · simp only [hx0, ↓reduceIte]
      · simp only [hx0, ↓reduceIte]; ring
    rw [hlin_eq]
    have h1rtk : 1 / Real.sqrt (k : ℝ) ≤ ε₀ / 32 := by
      have h1 : 1 / Real.sqrt (k : ℝ) ≤ 1 / Real.sqrt (kn : ℝ) :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr hkn_pos) (Real.sqrt_le_sqrt (Nat.cast_le.mpr hkn_le_k))
      linarith only [h1, h2_rtkn, show 2 / Real.sqrt (kn : ℝ) = 2 * (1 / Real.sqrt (kn : ℝ)) by ring,
        show (0 : ℝ) ≤ 1 / Real.sqrt (kn : ℝ) by positivity]
    have hclose_q : ∀ q ≤ k, |(q : ℝ) / (k : ℝ) - t| ≤ 1 / (k : ℝ) →
        |ssrwWalk (finBitsExtend w) q / ssrwStrassenScale k - g t| ≤ ε := by
      intro q hqk hqt
      rw [ssrwWalk_finBitsExtend w (le_trans hqk hkN)]
      have h1 := hpt_walk q hqk
      have h2 : |g ((q : ℝ) / (k : ℝ)) - g t| ≤ 1 / Real.sqrt (k : ℝ) := by
        have hq0 : 0 ≤ (q : ℝ) / (k : ℝ) := by positivity
        have hq1 : (q : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (Nat.cast_le.mpr hqk)
        calc |g ((q : ℝ) / (k : ℝ)) - g t|
            ≤ Real.sqrt |(q : ℝ) / (k : ℝ) - t| := hg.holder_half hq0 hq1 ht.1 ht.2
          _ ≤ Real.sqrt (1 / (k : ℝ)) := Real.sqrt_le_sqrt hqt
          _ = 1 / Real.sqrt (k : ℝ) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      have htri := abs_sub_le ((ssrwPos q w : ℝ) / ssrwStrassenScale k) (g ((q : ℝ) / (k : ℝ))) (g t)
      linarith only [htri, h1, h2, h1rtk, hε₀_le, hε₀_pos]
    have hr_dist : |(r : ℝ) / (k : ℝ) - t| ≤ 1 / (k : ℝ) := by
      have hlo : (r : ℝ) ≤ t * (k : ℝ) := Nat.floor_le htk0
      have hhi : t * (k : ℝ) < (r : ℝ) + 1 := Nat.lt_floor_add_one (t * (k : ℝ))
      rw [abs_le]
      constructor
      · rw [show (r : ℝ) / (k : ℝ) - t = ((r : ℝ) - t * (k : ℝ)) / (k : ℝ) by field_simp [hk_pos.ne'],
          show -(1 / (k : ℝ)) = (-1) / (k : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by linarith only [hhi]) hk_pos.le
      · rw [show (r : ℝ) / (k : ℝ) - t = ((r : ℝ) - t * (k : ℝ)) / (k : ℝ) by field_simp [hk_pos.ne']]
        exact div_le_div_of_nonneg_right (by linarith only [hlo]) hk_pos.le
    have hr1_dist : |((r + 1 : ℕ) : ℝ) / (k : ℝ) - t| ≤ 1 / (k : ℝ) := by
      have hlo : (r : ℝ) ≤ t * (k : ℝ) := Nat.floor_le htk0
      have hhi : t * (k : ℝ) < (r : ℝ) + 1 := Nat.lt_floor_add_one (t * (k : ℝ))
      rw [abs_le]
      constructor
      · rw [show ((r + 1 : ℕ) : ℝ) / (k : ℝ) - t = (((r : ℝ) + 1) - t * (k : ℝ)) / (k : ℝ) by
          push_cast; field_simp [hk_pos.ne']]
        have : (0 : ℝ) ≤ (((r : ℝ) + 1) - t * (k : ℝ)) / (k : ℝ) :=
          div_nonneg (by linarith only [hhi]) hk_pos.le
        linarith only [this, show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity]
      · rw [show ((r + 1 : ℕ) : ℝ) / (k : ℝ) - t = (((r : ℝ) + 1) - t * (k : ℝ)) / (k : ℝ) by
          push_cast; field_simp [hk_pos.ne']]
        exact div_le_div_of_nonneg_right (by linarith only [hlo]) hk_pos.le
    exact le_trans (seqLinInterp_sub_abs_le _ htk0 (g t))
      (max_le (hclose_q r hr_le hr_dist) (hclose_q (r + 1) hr1_le hr1_dist))

/-- **Theorem 2.1 (`ssrw_strassen_upper`) — SSRW Functional Strassen LIL (Upper Cluster Inclusion)**:
for EVERY `ε > 0` and EVERY `γ > 0`, there exists `H₀ ≥ 16` such that for ALL `H ≥ H₀` and ALL
`N ≥ H`, with `ssrwProb N` at least `1 - γ`, EVERY rescaled path `ssrwStrassenPath w k`
(`k ∈ [H, N]`) lies within uniform `sup_{t ∈ [0, 1]}` distance `ε` of `K_Strassen`! -/
theorem ssrw_strassen_upper {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) :
    ∃ H₀ : ℕ, 16 ≤ H₀ ∧ ∀ {H N : ℕ}, H₀ ≤ H → H ≤ N →
      1 - γ ≤ ssrwProb N (fun w =>
        ∀ k ∈ Finset.Icc H N,
          ∃ g : ℝ → ℝ, InStrassenBall g ∧
            ∀ t ∈ Set.Icc (0 : ℝ) 1, |ssrwStrassenPath (finBitsExtend w) k t - g t| ≤ ε) := by
  set ε₀ : ℝ := min ε 1
  have hε₀_pos : 0 < ε₀ := lt_min hε one_pos
  have hε₀_le1 : ε₀ ≤ 1 := min_le_right ε 1
  have hε₀_le : ε₀ ≤ ε := min_le_left ε 1
  set δ : ℝ := ε₀ / 16
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by dsimp only [δ]; linarith only [hε₀_le1]
  set m : ℕ := ⌈40000 / ε₀ ^ 2⌉₊ + 16
  have hm1 : 1 ≤ m := by dsimp only [m]; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ge : 40000 / ε₀ ^ 2 ≤ (m : ℝ) := by
    have h1 := Nat.le_ceil (40000 / ε₀ ^ 2)
    dsimp only [m]; push_cast; linarith only [h1]
  have h2_rtm : 2 / Real.sqrt (m : ℝ) ≤ ε₀ / 32 := by
    have hsq : (64 / ε₀) ^ 2 ≤ (m : ℝ) := by
      have : (64 / ε₀) ^ 2 = 4096 / ε₀ ^ 2 := by ring
      rw [this]
      have h1 : (4096 : ℝ) / ε₀ ^ 2 ≤ 40000 / ε₀ ^ 2 :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith only [h1, hm_ge]
    have hrt : 64 / ε₀ ≤ Real.sqrt (m : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 64 / ε₀)]
      exact Real.sqrt_le_sqrt hsq
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hm_pos)]
    have hmul := mul_le_mul_of_nonneg_left hrt (by positivity : (0 : ℝ) ≤ ε₀ / 32)
    have hsimp : ε₀ / 32 * (64 / ε₀) = 2 := by field_simp [hε₀_pos.ne']; ring
    linarith only [hmul, hsimp]
  set θ : ℝ := min (ε₀ / 64) (1 / (4 * (m : ℝ)))
  have hθ0 : 0 < θ := lt_min (by positivity) (by positivity)
  have hθ_eps : θ ≤ ε₀ / 64 := min_le_left _ _
  have hθ_m : θ ≤ 1 / (4 * (m : ℝ)) := min_le_right _ _
  have hθ_le1 : θ ≤ 1 / 64 := le_trans hθ_eps (by linarith only [hε₀_le1])
  set ρ : ℝ := 1 + θ
  have hρ_gt1 : 1 < ρ := by dsimp only [ρ]; linarith only [hθ0]
  have hlogρ_pos : 0 < Real.log ρ := Real.log_pos hρ_gt1
  set M : ℕ := ⌈24 * (m : ℝ) / δ⌉₊ + 2
  set C_en : ℝ := (2 * (M : ℝ)) ^ m + 2 * (m : ℝ) + 6 * ((m : ℝ) + 1)
  have hCen_pos : 0 < C_en := by dsimp only [C_en]; positivity
  set C_tot : ℝ := C_en * (Real.log ρ / 2) ^ (-(1 + δ / 4))
  have hCtot_pos : 0 < C_tot := mul_pos hCen_pos (Real.rpow_pos_of_pos (by positivity) _)
  set K_req : ℕ := max (⌈64 * (m : ℝ) / δ⌉₊ + 16) (max (⌈16 / θ⌉₊ + 100) (⌈(64 / ε₀) ^ 2⌉₊ + 100))
  have hKreq100 : 100 ≤ K_req := le_trans (by omega : 100 ≤ ⌈16 / θ⌉₊ + 100)
    (le_trans (le_max_left _ _) (le_max_right _ _))
  set n_tail : ℕ := ⌈(4 * C_tot / (δ * γ)) ^ (4 / δ)⌉₊ + 4
  set n_size : ℕ := ⌈Real.log (2 * (K_req : ℝ) + 4) / Real.log ρ⌉₊ + 4
  set n_min : ℕ := max n_tail n_size
  have hnmin_ge4 : 4 ≤ n_min := by dsimp only [n_min, n_tail]; omega
  set H₀ : ℕ := ⌊ρ ^ (n_min + 1)⌋₊ + 16
  refine ⟨H₀, by dsimp only [H₀]; omega, fun {H N} hH hHN => ?_⟩
  let kH : ℕ → ℕ := fun n => ⌊ρ ^ n⌋₊
  have hkH_ge : ∀ n ≥ n_min, K_req ≤ kH n := by
    intro n hn
    have hns : n_size ≤ n := le_trans (le_max_right _ _) hn
    have hlog_ge : Real.log (2 * (K_req : ℝ) + 4) ≤ (n : ℝ) * Real.log ρ := by
      have h1 : Real.log (2 * (K_req : ℝ) + 4) / Real.log ρ ≤ (n : ℝ) := by
        have hfl := Nat.le_ceil (Real.log (2 * (K_req : ℝ) + 4) / Real.log ρ)
        have h2 : (⌈Real.log (2 * (K_req : ℝ) + 4) / Real.log ρ⌉₊ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
        linarith only [hfl, h2]
      exact (div_le_iff₀ hlogρ_pos).mp h1
    have hpow_ge : 2 * (K_req : ℝ) + 4 ≤ ρ ^ n := by
      calc 2 * (K_req : ℝ) + 4 = Real.exp (Real.log (2 * (K_req : ℝ) + 4)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp ((n : ℝ) * Real.log ρ) := Real.exp_le_exp.mpr hlog_ge
        _ = ρ ^ n := by rw [Real.exp_nat_mul, Real.exp_log (by linarith only [hρ_gt1])]
    have hfl : ρ ^ n - 1 < (kH n : ℝ) := by dsimp only [kH]; linarith only [Nat.lt_floor_add_one (ρ ^ n)]
    exact_mod_cast (show (K_req : ℝ) ≤ (kH n : ℝ) by linarith only [hpow_ge, hfl])
  have hkH_log : ∀ n ≥ n_min, (n : ℝ) * (Real.log ρ / 2) ≤ Real.log (kH n : ℝ) := by
    intro n hn
    have hk4 : 4 ≤ kH n := le_trans (by omega : 4 ≤ K_req) (hkH_ge n hn)
    have h2sq : (4 : ℝ) ≤ ρ ^ n := by
      have h1 : (4 : ℝ) ≤ (kH n : ℝ) := Nat.cast_le.mpr hk4
      have h2 : (kH n : ℝ) ≤ ρ ^ n := Nat.floor_le (by positivity)
      linarith only [h1, h2]
    have hhalf : ρ ^ n / 2 ≤ (kH n : ℝ) := by
      have hfl : ρ ^ n - 1 < (kH n : ℝ) := by dsimp only [kH]; linarith only [Nat.lt_floor_add_one (ρ ^ n)]
      linarith only [hfl, h2sq]
    have hlog1 := Real.log_le_log (by positivity) hhalf
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow] at hlog1
    have hlog4 : 2 * Real.log 2 ≤ (n : ℝ) * Real.log ρ := by
      have h := Real.log_le_log (by norm_num) h2sq
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Real.log_pow] at h
      push_cast at h; exact h
    linarith only [hlog1, hlog4]
  set n₁ : ℕ := ⌈Real.log ((N : ℝ) + 2) / Real.log ρ⌉₊ + 2
  have hkH_n1_gt : N < kH n₁ := by
    have hlog_ge : Real.log ((N : ℝ) + 2) ≤ (n₁ : ℝ) * Real.log ρ := by
      have h1 : Real.log ((N : ℝ) + 2) / Real.log ρ ≤ (n₁ : ℝ) := by
        have hfl := Nat.le_ceil (Real.log ((N : ℝ) + 2) / Real.log ρ)
        dsimp only [n₁]; push_cast; linarith only [hfl]
      exact (div_le_iff₀ hlogρ_pos).mp h1
    have hpow : (N : ℝ) + 2 ≤ ρ ^ n₁ := by
      calc (N : ℝ) + 2 = Real.exp (Real.log ((N : ℝ) + 2)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp ((n₁ : ℝ) * Real.log ρ) := Real.exp_le_exp.mpr hlog_ge
        _ = ρ ^ n₁ := by rw [Real.exp_nat_mul, Real.exp_log (by linarith only [hρ_gt1])]
    have hfl : ρ ^ n₁ - 1 < (kH n₁ : ℝ) := by dsimp only [kH]; linarith only [Nat.lt_floor_add_one (ρ ^ n₁)]
    exact_mod_cast (show (N : ℝ) < (kH n₁ : ℝ) by linarith only [hpow, hfl])
  have hkH_nmin_le : kH n_min ≤ H := by
    have h1 : ρ ^ n_min ≤ ρ ^ (n_min + 1) := by
      rw [pow_succ]; nlinarith only [pow_pos (show 0 < ρ by linarith only [hρ_gt1]) n_min, hρ_gt1]
    have h2 : kH n_min ≤ ⌊ρ ^ (n_min + 1)⌋₊ := Nat.floor_mono h1
    have h3 : ⌊ρ ^ (n_min + 1)⌋₊ ≤ H₀ := by dsimp only [H₀]; omega
    omega
  let activeIdx : Finset ℕ := (Finset.Ico n_min n₁).filter (fun n => kH n ≤ N)
  let badAt : ℕ → (Fin N → Bool) → Prop := fun n w =>
    (1 + δ < gridEnergy m (fun j => (ssrwPos (j * kH n / m) w : ℝ) / ssrwStrassenScale (kH n))) ∨
    (∃ j < m, ∃ r, j * kH n / m ≤ r ∧ r ≤ (j + 1) * kH n / m ∧
      (ε₀ / 32) * ssrwStrassenScale (kH n) ≤ |(ssrwPos r w : ℝ) - (ssrwPos (j * kH n / m) w : ℝ)|) ∨
    (∃ r, kH n ≤ r ∧ r ≤ min (kH (n + 1)) N ∧
      (ε₀ / 32) * ssrwStrassenScale (kH n) ≤ |(ssrwPos r w : ℝ) - (ssrwPos (kH n) w : ℝ)|)
  have hbad_prob : ∀ n ∈ activeIdx, ssrwProb N (badAt n) ≤ C_tot * (n : ℝ) ^ (-(1 + δ / 4)) := by
    intro n hn
    have hn_ge : n_min ≤ n := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1
    have hkn_leN : kH n ≤ N := (Finset.mem_filter.mp hn).2
    have hkn_Kreq : K_req ≤ kH n := hkH_ge n hn_ge
    have hkn16 : 16 ≤ kH n := by omega
    have hlogkn_ge : (n : ℝ) * (Real.log ρ / 2) ≤ Real.log (kH n : ℝ) := hkH_log n hn_ge
    have hlogkn_pos : 0 < Real.log (kH n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < kH n by omega))
    have hlogkn_gt1 : 1 < Real.log (kH n : ℝ) := by
      have hll := log_log_pos_of_ge_16_st hkn16
      by_contra hle; push Not at hle; linarith only [hll, Real.log_nonpos hlogkn_pos.le hle]
    have hkn_ge_en : ⌈64 * (m : ℝ) / δ⌉₊ + 16 ≤ kH n := le_trans (le_max_left _ _) hkn_Kreq
    have hen := ssrwProb_gridEnergy_tail_st (N := N) (k := kH n) (m := m) hkn_leN hm1 hδ0 hδ1 hkn_ge_en
    have hkn_ge_m : 2 * m ≤ kH n := by
      have hceil : 64 * (m : ℝ) / δ ≤ (kH n : ℝ) := by
        have h1 := Nat.le_ceil (64 * (m : ℝ) / δ)
        have h2 : (⌈64 * (m : ℝ) / δ⌉₊ : ℝ) ≤ (kH n : ℝ) := Nat.cast_le.mpr (by omega)
        linarith only [h1, h2]
      have h64 : 64 * (m : ℝ) ≤ (kH n : ℝ) := by
        have h1 : 64 * (m : ℝ) ≤ 64 * (m : ℝ) / δ := by rw [le_div_iff₀ hδ0]; nlinarith only [hm_pos, hδ1]
        linarith only [h1, hceil]
      exact_mod_cast (show (2 * m : ℝ) ≤ (kH n : ℝ) by linarith only [h64, hm_pos])
    have hsub_osc : ssrwProb N (fun w => ∃ j < m, ∃ r, j * kH n / m ≤ r ∧ r ≤ (j + 1) * kH n / m ∧
          (ε₀ / 32) * ssrwStrassenScale (kH n) ≤ |(ssrwPos r w : ℝ) - (ssrwPos (j * kH n / m) w : ℝ)|) ≤
        6 * (m : ℝ) * (Real.log (kH n : ℝ)) ^ (-(2 : ℝ)) := by
      have hcongr : ssrwProb N (fun w => ∃ j < m, ∃ r, j * kH n / m ≤ r ∧ r ≤ (j + 1) * kH n / m ∧
            (ε₀ / 32) * ssrwStrassenScale (kH n) ≤ |(ssrwPos r w : ℝ) - (ssrwPos (j * kH n / m) w : ℝ)|) =
          ssrwProb N (fun w => ∃ j ∈ Finset.range m, ∃ r, j * kH n / m ≤ r ∧ r ≤ (j + 1) * kH n / m ∧
            (ε₀ / 32) * ssrwStrassenScale (kH n) ≤ |(ssrwPos r w : ℝ) - (ssrwPos (j * kH n / m) w : ℝ)|) :=
        ssrwProb_congr N fun w => by simp [Finset.mem_range]
      rw [hcongr]
      calc ssrwProb N _ ≤ ∑ j ∈ Finset.range m, ssrwProb N (fun w => ∃ r, j * kH n / m ≤ r ∧
              r ≤ (j + 1) * kH n / m ∧
              (ε₀ / 32) * ssrwStrassenScale (kH n) ≤ |(ssrwPos r w : ℝ) - (ssrwPos (j * kH n / m) w : ℝ)|) :=
            ssrwProb_union_finset_le_st N (Finset.range m) _
        _ ≤ ∑ _j ∈ Finset.range m, 6 * (Real.log (kH n : ℝ)) ^ (-(2 : ℝ)) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjm : j < m := Finset.mem_range.mp hj
            have hle1 : j * kH n / m ≤ (j + 1) * kH n / m :=
              Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ j))
            have hle2 : (j + 1) * kH n / m ≤ N := by
              have : (j + 1) * kH n / m ≤ m * kH n / m := Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))
              rw [Nat.mul_div_cancel_left _ (by omega)] at this; omega
            have hlen : (((j + 1) * kH n / m - j * kH n / m : ℕ) : ℝ) ≤ 2 * (kH n : ℝ) / (m : ℝ) := by
              have h1 : (((j + 1) * kH n / m : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (kH n : ℝ) / (m : ℝ) := by
                rw [le_div_iff₀ hm_pos]; exact_mod_cast Nat.div_mul_le_self ((j + 1) * kH n) m
              have h2 : (j : ℝ) * (kH n : ℝ) / (m : ℝ) - 1 ≤ ((j * kH n / m : ℕ) : ℝ) := by
                have hdiv := Nat.div_add_mod (j * kH n) m
                have hmod := Nat.mod_lt (j * kH n) (show 0 < m by omega)
                have hlt : j * kH n < m * (j * kH n / m) + m := by omega
                have hltR : (j : ℝ) * (kH n : ℝ) < (m : ℝ) * ((j * kH n / m : ℕ) : ℝ) + (m : ℝ) := by exact_mod_cast hlt
                rw [sub_le_iff_le_add, div_le_iff₀ hm_pos]; linarith only [hltR]
              have h3 : (1 : ℝ) ≤ (kH n : ℝ) / (m : ℝ) := by
                rw [one_le_div hm_pos]; exact_mod_cast (show m ≤ kH n by omega)
              rw [Nat.cast_sub hle1]
              have hgap : ((j + 1 : ℕ) : ℝ) * (kH n : ℝ) / (m : ℝ) - (j : ℝ) * (kH n : ℝ) / (m : ℝ) =
                  (kH n : ℝ) / (m : ℝ) := by push_cast; ring
              linarith only [h1, h2, h3, hgap,
                show 2 * (kH n : ℝ) / (m : ℝ) = (kH n : ℝ) / (m : ℝ) + (kH n : ℝ) / (m : ℝ) by ring]
            exact ssrw_upper_osc_block_st hkn16 hm1 hε₀_pos hm_ge hle1 hle2 hlen
        _ = 6 * (m : ℝ) * (Real.log (kH n : ℝ)) ^ (-(2 : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hkn_le_succ : kH n ≤ kH (n + 1) := Nat.floor_mono (by
      rw [pow_succ]; nlinarith only [pow_pos (show 0 < ρ by linarith only [hρ_gt1]) n, hρ_gt1])
    have hextra_len : ((min (kH (n + 1)) N - kH n : ℕ) : ℝ) ≤ 2 * (kH n : ℝ) / (m : ℝ) := by
      have hdiff_le : ((min (kH (n + 1)) N - kH n : ℕ) : ℝ) ≤ (kH (n + 1) : ℝ) - (kH n : ℝ) := by
        rw [Nat.cast_sub (le_min hkn_le_succ hkn_leN)]
        linarith only [Nat.cast_le (α := ℝ).mpr (min_le_left (kH (n + 1)) N)]
      have hkn1_le : (kH (n + 1) : ℝ) ≤ ρ * ((kH n : ℝ) + 1) := by
        have h1 : (kH (n + 1) : ℝ) ≤ ρ ^ (n + 1) := Nat.floor_le (by positivity)
        have h2 : ρ ^ n < (kH n : ℝ) + 1 := Nat.lt_floor_add_one (ρ ^ n)
        rw [pow_succ'] at h1; nlinarith only [h1, h2, hρ_gt1]
      have hdiff_bd : (kH (n + 1) : ℝ) - (kH n : ℝ) ≤ θ * (kH n : ℝ) + 2 := by
        dsimp only [ρ] at hkn1_le; nlinarith only [hkn1_le, hθ_le1]
      have hθk : θ * (kH n : ℝ) ≤ (kH n : ℝ) / (4 * (m : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_right hθ_m (Nat.cast_nonneg (kH n))
        linarith only [h1, show 1 / (4 * (m : ℝ)) * (kH n : ℝ) = (kH n : ℝ) / (4 * (m : ℝ)) by ring]
      have h2_le : (2 : ℝ) ≤ (kH n : ℝ) / (m : ℝ) := by rw [le_div_iff₀ hm_pos]; exact_mod_cast hkn_ge_m
      have h14 : (kH n : ℝ) / (4 * (m : ℝ)) ≤ (kH n : ℝ) / (m : ℝ) := by
        have : (0 : ℝ) ≤ (kH n : ℝ) / (m : ℝ) := by positivity
        linarith only [this, show (kH n : ℝ) / (4 * (m : ℝ)) = (1 / 4) * ((kH n : ℝ) / (m : ℝ)) by ring]
      linarith only [hdiff_le, hdiff_bd, hθk, h2_le, h14,
        show 2 * (kH n : ℝ) / (m : ℝ) = (kH n : ℝ) / (m : ℝ) + (kH n : ℝ) / (m : ℝ) by ring]
    have hextra_osc := ssrw_upper_osc_block_st hkn16 hm1 hε₀_pos hm_ge
      (le_min hkn_le_succ hkn_leN) (min_le_right _ _) hextra_len
    have hpow_cmp : (Real.log (kH n : ℝ)) ^ (-(2 : ℝ)) ≤ (Real.log (kH n : ℝ)) ^ (-(1 + δ / 4)) :=
      Real.rpow_le_rpow_of_exponent_le hlogkn_gt1.le (by linarith only [hδ1])
    have hpow_n : (Real.log (kH n : ℝ)) ^ (-(1 + δ / 4)) ≤
        (Real.log ρ / 2) ^ (-(1 + δ / 4)) * (n : ℝ) ^ (-(1 + δ / 4)) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : ((n : ℝ) * (Real.log ρ / 2)) ^ (1 + δ / 4) ≤ (Real.log (kH n : ℝ)) ^ (1 + δ / 4) :=
        Real.rpow_le_rpow (by positivity) hlogkn_ge (by positivity)
      rw [Real.rpow_neg hlogkn_pos.le, Real.rpow_neg (by positivity), Real.rpow_neg hn_pos.le,
        ← mul_inv, ← Real.mul_rpow (by positivity) hn_pos.le, mul_comm (Real.log ρ / 2) (n : ℝ)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) h1
    have hunion1 := ssrwProb_union_le N
      (fun w => 1 + δ < gridEnergy m (fun j => (ssrwPos (j * kH n / m) w : ℝ) / ssrwStrassenScale (kH n)))
      (fun w => (∃ j < m, ∃ r, j * kH n / m ≤ r ∧ r ≤ (j + 1) * kH n / m ∧
          (ε₀ / 32) * ssrwStrassenScale (kH n) ≤ |(ssrwPos r w : ℝ) - (ssrwPos (j * kH n / m) w : ℝ)|) ∨
        (∃ r, kH n ≤ r ∧ r ≤ min (kH (n + 1)) N ∧
          (ε₀ / 32) * ssrwStrassenScale (kH n) ≤ |(ssrwPos r w : ℝ) - (ssrwPos (kH n) w : ℝ)|))
    have hunion2 := ssrwProb_union_le N
      (fun w => ∃ j < m, ∃ r, j * kH n / m ≤ r ∧ r ≤ (j + 1) * kH n / m ∧
        (ε₀ / 32) * ssrwStrassenScale (kH n) ≤ |(ssrwPos r w : ℝ) - (ssrwPos (j * kH n / m) w : ℝ)|)
      (fun w => ∃ r, kH n ≤ r ∧ r ≤ min (kH (n + 1)) N ∧
        (ε₀ / 32) * ssrwStrassenScale (kH n) ≤ |(ssrwPos r w : ℝ) - (ssrwPos (kH n) w : ℝ)|)
    have hsum_bad : ssrwProb N (badAt n) ≤ C_en * (Real.log (kH n : ℝ)) ^ (-(1 + δ / 4)) := by
      dsimp only [badAt, C_en]
      have h1 := mul_le_mul_of_nonneg_left hpow_cmp (show (0 : ℝ) ≤ 2 * (m : ℝ) by positivity)
      have h2 := mul_le_mul_of_nonneg_left hpow_cmp (show (0 : ℝ) ≤ 6 * (m : ℝ) by positivity)
      have h3 := mul_le_mul_of_nonneg_left hpow_cmp (show (0 : ℝ) ≤ 6 by norm_num)
      linarith only [hunion1, hunion2, hen, hsub_osc, hextra_osc, h1, h2, h3]
    calc ssrwProb N (badAt n)
        ≤ C_en * (Real.log (kH n : ℝ)) ^ (-(1 + δ / 4)) := hsum_bad
      _ ≤ C_en * ((Real.log ρ / 2) ^ (-(1 + δ / 4)) * (n : ℝ) ^ (-(1 + δ / 4))) :=
          mul_le_mul_of_nonneg_left hpow_n hCen_pos.le
      _ = C_tot * (n : ℝ) ^ (-(1 + δ / 4)) := by dsimp only [C_tot]; ring
  have htot_bad : ssrwProb N (fun w => ∃ n ∈ activeIdx, badAt n w) ≤ γ := by
    calc ssrwProb N (fun w => ∃ n ∈ activeIdx, badAt n w)
        ≤ ∑ n ∈ activeIdx, ssrwProb N (badAt n) := ssrwProb_union_finset_le_st N activeIdx badAt
      _ ≤ ∑ n ∈ activeIdx, C_tot * (n : ℝ) ^ (-(1 + δ / 4)) := Finset.sum_le_sum hbad_prob
      _ ≤ ∑ n ∈ Finset.Ico n_min n₁, C_tot * (n : ℝ) ^ (-(1 + δ / 4)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = C_tot * ∑ n ∈ Finset.Ico n_min n₁, (n : ℝ) ^ (-(1 + δ / 4)) := (Finset.mul_sum _ _ _).symm
      _ ≤ C_tot * (((n_min : ℝ) - 1) ^ (-(δ / 4)) / (δ / 4)) :=
          mul_le_mul_of_nonneg_left (sum_rpow_neg_one_add_le_st (by positivity) (by omega)) hCtot_pos.le
      _ ≤ γ := by
          have hnm1 : (4 * C_tot / (δ * γ)) ^ (4 / δ) ≤ (n_min : ℝ) - 1 := by
            have h1 := Nat.le_ceil ((4 * C_tot / (δ * γ)) ^ (4 / δ))
            have h2 : (⌈(4 * C_tot / (δ * γ)) ^ (4 / δ)⌉₊ : ℝ) + 4 ≤ (n_min : ℝ) := by
              have : n_tail ≤ n_min := le_max_left _ _; dsimp only [n_tail] at this; exact_mod_cast this
            linarith only [h1, h2]
          have hpow : 4 * C_tot / (δ * γ) ≤ ((n_min : ℝ) - 1) ^ (δ / 4) := by
            have h1 := Real.rpow_le_rpow (by positivity) hnm1 (show 0 ≤ δ / 4 by positivity)
            rw [← Real.rpow_mul (by positivity), show 4 / δ * (δ / 4) = 1 by field_simp [hδ0.ne'],
              Real.rpow_one] at h1
            exact h1
          have hbase_pos : 0 < (n_min : ℝ) - 1 := by
            have : (4 : ℝ) ≤ (n_min : ℝ) := Nat.cast_le.mpr hnmin_ge4; linarith only [this]
          rw [Real.rpow_neg hbase_pos.le]
          have hinv : (((n_min : ℝ) - 1) ^ (δ / 4))⁻¹ ≤ (δ * γ) / (4 * C_tot) := by
            rw [inv_le_comm₀ (Real.rpow_pos_of_pos hbase_pos _) (by positivity), inv_div]; exact hpow
          calc C_tot * ((((n_min : ℝ) - 1) ^ (δ / 4))⁻¹ / (δ / 4))
              ≤ C_tot * (((δ * γ) / (4 * C_tot)) / (δ / 4)) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hinv (by positivity)) hCtot_pos.le
            _ = γ := by field_simp [hCtot_pos.ne', hδ0.ne']
  have hdet : ∀ w : Fin N → Bool, (¬ ∃ n ∈ activeIdx, badAt n w) →
      ∀ k ∈ Finset.Icc H N,
        ∃ g : ℝ → ℝ, InStrassenBall g ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1, |ssrwStrassenPath (finBitsExtend w) k t - g t| ≤ ε := by
    intro w hgood k hk
    have hkH : H ≤ k := (Finset.mem_Icc.mp hk).1
    have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
    have hmem_nmin : n_min ∈ activeIdx.filter (fun n => kH n ≤ k) := by
      simp only [activeIdx, Finset.mem_filter, Finset.mem_Ico]
      have hnmin_lt : n_min < n₁ := by
        by_contra hge; push Not at hge
        have hle : kH n₁ ≤ kH n_min := Nat.floor_mono (pow_le_pow_right₀ hρ_gt1.le hge)
        omega
      exact ⟨⟨⟨le_rfl, hnmin_lt⟩, by omega⟩, by omega⟩
    set S := activeIdx.filter (fun n => kH n ≤ k)
    set n := S.max' ⟨n_min, hmem_nmin⟩
    have hn_mem : n ∈ S := Finset.max'_mem S ⟨n_min, hmem_nmin⟩
    have hn_act : n ∈ activeIdx := (Finset.mem_filter.mp hn_mem).1
    have hkn_le_k : kH n ≤ k := (Finset.mem_filter.mp hn_mem).2
    have hk_le_succ : k ≤ min (kH (n + 1)) N := by
      refine le_min ?_ hkN
      by_contra hgt; push Not at hgt
      have hn1_lt : n + 1 < n₁ := by
        by_contra hge; push Not at hge
        have hle : kH n₁ ≤ kH (n + 1) := Nat.floor_mono (pow_le_pow_right₀ hρ_gt1.le hge)
        omega
      have hmem1 : n + 1 ∈ S := by
        simp only [S, activeIdx, Finset.mem_filter, Finset.mem_Ico]
        have hn_ge : n_min ≤ n := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn_act).1).1
        exact ⟨⟨⟨by omega, hn1_lt⟩, by omega⟩, by omega⟩
      have hle_max := Finset.le_max' S (n + 1) hmem1; omega
    have hnotbad : ¬ badAt n w := fun hb => hgood ⟨n, hn_act, hb⟩
    have hn_ge : n_min ≤ n := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn_act).1).1
    have hkn_Kreq : K_req ≤ kH n := hkH_ge n hn_ge
    have hkn100 : 100 ≤ kH n := le_trans hKreq100 hkn_Kreq
    have hsc_n_pos : 0 < ssrwStrassenScale (kH n) := ssrwStrassenScale_pos_st (by omega)
    have h2_rtkn : 2 / Real.sqrt (kH n : ℝ) ≤ ε₀ / 32 := by
      have hkn_sq : (64 / ε₀) ^ 2 ≤ (kH n : ℝ) := by
        have h1 : ⌈(64 / ε₀) ^ 2⌉₊ + 100 ≤ kH n :=
          le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hkn_Kreq
        have h2 := Nat.le_ceil ((64 / ε₀) ^ 2)
        have h3 : (⌈(64 / ε₀) ^ 2⌉₊ : ℝ) ≤ (kH n : ℝ) := Nat.cast_le.mpr (by omega)
        linarith only [h2, h3]
      have hrt : 64 / ε₀ ≤ Real.sqrt (kH n : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 64 / ε₀)]
        exact Real.sqrt_le_sqrt hkn_sq
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))]
      have hmul := mul_le_mul_of_nonneg_left hrt (by positivity : (0 : ℝ) ≤ ε₀ / 32)
      have hsimp : ε₀ / 32 * (64 / ε₀) = 2 := by field_simp [hε₀_pos.ne']; ring
      linarith only [hmul, hsimp]
    have hk_le_rho : (k : ℝ) ≤ (1 + 2 * θ) * (kH n : ℝ) := by
      have hkn_16θ : 16 / θ ≤ (kH n : ℝ) := by
        have h1 : ⌈16 / θ⌉₊ + 100 ≤ kH n :=
          le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hkn_Kreq
        have h2 := Nat.le_ceil (16 / θ)
        have h3 : (⌈16 / θ⌉₊ : ℝ) ≤ (kH n : ℝ) := Nat.cast_le.mpr (by omega)
        linarith only [h2, h3]
      have h1 : (k : ℝ) ≤ (kH (n + 1) : ℝ) := Nat.cast_le.mpr (le_trans hk_le_succ (min_le_left _ _))
      have h2 : (kH (n + 1) : ℝ) ≤ ρ * ((kH n : ℝ) + 1) := by
        have ha : (kH (n + 1) : ℝ) ≤ ρ ^ (n + 1) := Nat.floor_le (by positivity)
        have hb : ρ ^ n < (kH n : ℝ) + 1 := Nat.lt_floor_add_one (ρ ^ n)
        rw [pow_succ'] at ha; nlinarith only [ha, hb, hρ_gt1]
      have h3 : 2 ≤ θ * (kH n : ℝ) := by
        have h := (div_le_iff₀ hθ0).mp hkn_16θ; linarith only [h]
      dsimp only [ρ] at h2; nlinarith only [h1, h2, h3, hθ_le1]
    exact ssrw_upper_det_step_st w hε₀_pos hε₀_le1 hε₀_le hδ0 rfl hθ0 hθ_eps hθ_m hm1 hkn100
      hkn_le_k hk_le_succ (min_le_right _ _) h2_rtm h2_rtkn hk_le_rho
      (by by_contra hgt; push Not at hgt; exact hnotbad (Or.inl hgt))
      (fun j hjm r hlo hhi => by
        rw [div_le_iff₀ hsc_n_pos]; by_contra hgt; push Not at hgt
        exact hnotbad (Or.inr (Or.inl ⟨j, hjm, r, hlo, hhi, hgt.le⟩)))
      (fun r hlo hhi => by
        rw [div_le_iff₀ hsc_n_pos]; by_contra hgt; push Not at hgt
        exact hnotbad (Or.inr (Or.inr ⟨r, hlo, hhi, hgt.le⟩)))
  have hcompl := ssrwProb_compl N (fun w => ∃ n ∈ activeIdx, badAt n w)
  have hmono := ssrwProb_mono N hdet
  linarith only [hcompl, htot_bad, hmono]

/-! ### §2.5. SSRW Functional Strassen LIL — Full Cluster-Set Density (`ssrw_strassen_lower`) -/

/-- Single sub-block endpoint hit probability lower bound for SSRW Strassen density. -/
private theorem ssrw_lower_subblock_hit_st {g : ℝ → ℝ} (hg : InStrassenBall g)
    {m R kr d : ℕ} {ε₀ η S_req : ℝ} (hm1 : 1 ≤ m) (hR80 : 80 ≤ R) (hkr16 : 16 ≤ kr)
    (hd1 : 1 ≤ d) (hε₀_pos : 0 < ε₀) (hε₀_le1 : ε₀ ≤ 1) (hη0 : 0 < η) (hη16 : η ≤ 1 / 16)
    (hm_ge : 20000 / ε₀ ^ 2 ≤ (m : ℝ)) (hR64 : 64 / η ≤ (R : ℝ))
    (hS_left : 128 * (m : ℝ) / (ε₀ * η) ≤ S_req) (hS_right : 64 * (m : ℝ) / η ≤ S_req)
    (hS16 : 16 ≤ S_req) (hll_ge : S_req ^ 2 ≤ Real.log (Real.log (kr : ℝ)))
    (hd_lo : (1 - 2 / (R : ℝ)) * ((kr : ℝ) / (m : ℝ)) ≤ (d : ℝ))
    (hd_hi : (d : ℝ) ≤ (kr : ℝ) / (m : ℝ)) (j : Fin m) :
    let Δg : ℝ := g (((j.val + 1 : ℕ) : ℝ) / (m : ℝ)) - g ((j.val : ℝ) / (m : ℝ))
    (3 / 4 : ℝ) * Real.exp (-((1 + η / 4) * (1 - η) ^ 2 * (m : ℝ) * Δg ^ 2 *
        Real.log (Real.log (kr : ℝ)) + (η / (8 * (m : ℝ))) * Real.log (Real.log (kr : ℝ)))) ≤
      ssrwProb d (fun u =>
        |(ssrwPos d u : ℝ) / ssrwStrassenScale kr - (1 - η) * Δg| ≤ (ε₀ / 8) / (m : ℝ)) := by
  intro Δg
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkr_pos : (0 : ℝ) < (kr : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdRpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hSreq_pos : 0 < S_req := by linarith only [hS16]
  have hlogkr_pos : 0 < Real.log (kr : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have hll_pos : 0 < Real.log (Real.log (kr : ℝ)) := log_log_pos_of_ge_16_st hkr16
  have hsc_pos : 0 < ssrwStrassenScale kr := ssrwStrassenScale_pos_st hkr16
  have hsc_sq : ssrwStrassenScale kr ^ 2 = 2 * (kr : ℝ) * Real.log (Real.log (kr : ℝ)) := by
    unfold ssrwStrassenScale; exact Real.sq_sqrt (by positivity)
  have hrt_ll : S_req ≤ Real.sqrt (Real.log (Real.log (kr : ℝ))) := by
    rw [← Real.sqrt_sq hSreq_pos.le]; exact Real.sqrt_le_sqrt hll_ge
  set μ : ℝ := (1 - η) * Δg * ssrwStrassenScale kr
  have hΔg_le : |Δg| ≤ 1 / Real.sqrt (m : ℝ) := by
    have ha0 : 0 ≤ ((j.val + 1 : ℕ) : ℝ) / (m : ℝ) := by positivity
    have ha1 : ((j.val + 1 : ℕ) : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast j.isLt)
    have hb0 : 0 ≤ (j.val : ℝ) / (m : ℝ) := by positivity
    have hb1 : (j.val : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (Nat.cast_le.mpr j.isLt.le)
    calc |Δg| ≤ Real.sqrt |((j.val + 1 : ℕ) : ℝ) / (m : ℝ) - (j.val : ℝ) / (m : ℝ)| :=
          hg.holder_half ha0 ha1 hb0 hb1
      _ = Real.sqrt (1 / (m : ℝ)) := by
          congr 1; rw [show ((j.val + 1 : ℕ) : ℝ) / (m : ℝ) - (j.val : ℝ) / (m : ℝ) = 1 / (m : ℝ) by
            push_cast; ring, abs_of_pos (by positivity)]
      _ = 1 / Real.sqrt (m : ℝ) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hμ_abs : |μ| ≤ Real.sqrt (2 * ((kr : ℝ) / (m : ℝ)) * Real.log (Real.log (kr : ℝ))) := by
    dsimp only [μ, ssrwStrassenScale]
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith only [hη16]), abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : (1 - η) * |Δg| ≤ 1 / Real.sqrt (m : ℝ) := by nlinarith only [hΔg_le, hη0, abs_nonneg Δg]
    have h2 : (1 / Real.sqrt (m : ℝ)) * Real.sqrt (2 * (kr : ℝ) * Real.log (Real.log (kr : ℝ))) =
        Real.sqrt (2 * ((kr : ℝ) / (m : ℝ)) * Real.log (Real.log (kr : ℝ))) := by
      rw [one_div, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]; congr 1; ring
    calc (1 - η) * |Δg| * Real.sqrt (2 * (kr : ℝ) * Real.log (Real.log (kr : ℝ)))
        ≤ (1 / Real.sqrt (m : ℝ)) * Real.sqrt (2 * (kr : ℝ) * Real.log (Real.log (kr : ℝ))) :=
          mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
      _ = Real.sqrt (2 * ((kr : ℝ) / (m : ℝ)) * Real.log (Real.log (kr : ℝ))) := h2
  have hd_half : (kr : ℝ) / (2 * (m : ℝ)) ≤ (d : ℝ) := by
    have hR80R : (80 : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr hR80
    have h12 : (1 / 2 : ℝ) ≤ 1 - 2 / (R : ℝ) := by
      have : 2 / (R : ℝ) ≤ 1 / 2 := (div_le_iff₀ hR_pos).mpr (by linarith only [hR80R])
      linarith only [this]
    have h1 := mul_le_mul_of_nonneg_right h12 (show (0 : ℝ) ≤ (kr : ℝ) / (m : ℝ) by positivity)
    linarith only [h1, hd_lo, show (1 / 2 : ℝ) * ((kr : ℝ) / (m : ℝ)) = (kr : ℝ) / (2 * (m : ℝ)) by ring]
  -- Check `|μ| ≤ ((η / 8) / 2) * d` via `kr ≥ exp(S_req^2) ≥ (S_req^2)^4 / 24`.
  have hμ_le_d : |μ| ≤ ((η / 8) / 2) * (d : ℝ) := by
    have hlog_ge : Real.exp (S_req ^ 2) ≤ Real.log (kr : ℝ) := by
      have h := Real.exp_le_exp.mpr hll_ge; rwa [Real.exp_log hlogkr_pos] at h
    have hkr_ge_exp : Real.exp (S_req ^ 2) ≤ (kr : ℝ) := by
      linarith only [hlog_ge, Real.log_le_sub_one_of_pos hkr_pos]
    have hS4 : (S_req ^ 2) ^ 4 / 24 ≤ Real.exp (S_req ^ 2) := by
      have hsum5 := Real.sum_le_exp_of_nonneg (sq_nonneg S_req) 5
      simp [Finset.sum_range_succ, Nat.factorial] at hsum5
      have hx := sq_nonneg S_req
      have h2 : 0 ≤ (S_req ^ 2) ^ 2 / 2 := by positivity
      have h3 : 0 ≤ (S_req ^ 2) ^ 3 / 6 := by positivity
      linarith only [hsum5, hx, h2, h3]
    have hS_ge_big : 1000000 * (m : ℝ) / η ^ 2 ≤ (S_req ^ 2) ^ 2 / 5 := by
      have hm1R : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
      have h16η : 1 / η ≤ S_req / 64 := by
        have h1 : 64 / η ≤ 64 * (m : ℝ) / η := div_le_div_of_nonneg_right (by nlinarith only [hm1R]) hη0.le
        have h2 : 64 / η = 64 * (1 / η) := by ring
        linarith only [h1, h2, hS_right]
      have hS3 : 64 * (m : ℝ) / η ^ 2 ≤ S_req * (S_req / 64) := by
        have hmul := mul_le_mul hS_right h16η (by positivity) hSreq_pos.le
        have hprod : 64 * (m : ℝ) / η * (1 / η) = 64 * (m : ℝ) / η ^ 2 := by ring
        linarith only [hmul, hprod]
      have hm20k : 20000 ≤ (m : ℝ) := by
        have : (20000 : ℝ) ≤ 20000 / ε₀ ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith only [hε₀_le1, hε₀_pos]
        linarith only [this, hm_ge]
      have h64m : 64 * (m : ℝ) ≤ S_req := by
        have : 64 * (m : ℝ) ≤ 64 * (m : ℝ) / η := by rw [le_div_iff₀ hη0]; nlinarith only [hm_pos, hη16]
        linarith only [this, hS_right]
      have hS_sq_huge : 1000000000 ≤ S_req ^ 2 := by nlinarith only [hm20k, h64m]
      have hS_sq_bd : 4096 * (m : ℝ) / η ^ 2 ≤ S_req ^ 2 := by
        linarith only [hS3, show 4096 * (m : ℝ) / η ^ 2 = 64 * (64 * (m : ℝ) / η ^ 2) by ring,
          show 64 * (S_req * (S_req / 64)) = S_req ^ 2 by ring]
      have hratio : 1000000 * (m : ℝ) / η ^ 2 ≤ (4096 * (m : ℝ) / η ^ 2) * (1000000000 / 5) := by
        have hnn : 0 ≤ (m : ℝ) / η ^ 2 := by positivity
        nlinarith only [hnn, show 1000000 * (m : ℝ) / η ^ 2 = 1000000 * ((m : ℝ) / η ^ 2) by ring,
          show 4096 * (m : ℝ) / η ^ 2 = 4096 * ((m : ℝ) / η ^ 2) by ring]
      have hmul2 := mul_le_mul hS_sq_bd (show 1000000000 / 5 ≤ S_req ^ 2 / 5 by linarith only [hS_sq_huge])
        (by positivity) (sq_nonneg S_req)
      linarith only [hratio, hmul2, show S_req ^ 2 * (S_req ^ 2 / 5) = (S_req ^ 2) ^ 2 / 5 by ring]
    have hkr_big6 : (1000000 * (m : ℝ) / η ^ 2) ^ 2 ≤ (kr : ℝ) := by
      have hsq_le := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1000000 * (m : ℝ) / η ^ 2 by positivity) hS_ge_big 2
      have h25 : ((S_req ^ 2) ^ 2 / 5) ^ 2 ≤ (S_req ^ 2) ^ 4 / 24 := by
        rw [show ((S_req ^ 2) ^ 2 / 5) ^ 2 = (S_req ^ 2) ^ 4 / 25 by ring]
        exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
      linarith only [hsq_le, h25, hS4, hkr_ge_exp]
    have hll_le_rt : Real.log (Real.log (kr : ℝ)) ≤ Real.sqrt (kr : ℝ) := by
      have h2' := log_le_rpow_div_st (α := 1 / 2) (by norm_num) hkr_pos
      have hlog_rt : Real.log (kr : ℝ) ≤ 2 * Real.sqrt (kr : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        linarith only [h2', show (kr : ℝ) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) = 2 * (kr : ℝ) ^ (1 / 2 : ℝ) by ring]
      have hll_half : Real.log (Real.log (kr : ℝ)) ≤ Real.log (kr : ℝ) / 2 := by
        have hdiv := Real.log_le_sub_one_of_pos (show (0 : ℝ) < Real.log (kr : ℝ) / 2 by positivity)
        rw [Real.log_div hlogkr_pos.ne' (by norm_num)] at hdiv
        linarith only [hdiv, Real.log_two_lt_d9]
      linarith only [hll_half, hlog_rt]
    have hll_le_kr : Real.log (Real.log (kr : ℝ)) ≤ (kr : ℝ) / (1000000 * (m : ℝ) / η ^ 2) := by
      have hrt_ge : 1000000 * (m : ℝ) / η ^ 2 ≤ Real.sqrt (kr : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1000000 * (m : ℝ) / η ^ 2)]
        exact Real.sqrt_le_sqrt hkr_big6
      rw [le_div_iff₀ (by positivity)]
      have hsq_kr : Real.sqrt (kr : ℝ) * Real.sqrt (kr : ℝ) = (kr : ℝ) := Real.mul_self_sqrt hkr_pos.le
      nlinarith only [hll_le_rt, hrt_ge, hsq_kr, hll_pos]
    have hsq : |μ| ^ 2 ≤ (((η / 8) / 2) * (d : ℝ)) ^ 2 := by
      have h1 : |μ| ^ 2 ≤ 2 * ((kr : ℝ) / (m : ℝ)) * Real.log (Real.log (kr : ℝ)) := by
        have := pow_le_pow_left₀ (abs_nonneg μ) hμ_abs 2; rwa [Real.sq_sqrt (by positivity)] at this
      have h2 : 2 * ((kr : ℝ) / (m : ℝ)) * Real.log (Real.log (kr : ℝ)) ≤
          (η / 16) ^ 2 * ((kr : ℝ) / (2 * (m : ℝ))) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hll_le_kr (by positivity : (0 : ℝ) ≤ 2 * ((kr : ℝ) / (m : ℝ)))
        have hsimp : 2 * ((kr : ℝ) / (m : ℝ)) * ((kr : ℝ) / (1000000 * (m : ℝ) / η ^ 2)) =
            (2 / 1000000) * (η ^ 2 * ((kr : ℝ) / (m : ℝ)) ^ 2) := by field_simp [hm_pos.ne', hη0.ne']
        have hsimp2 : (η / 16) ^ 2 * ((kr : ℝ) / (2 * (m : ℝ))) ^ 2 =
            (1 / 1024) * (η ^ 2 * ((kr : ℝ) / (m : ℝ)) ^ 2) := by ring
        linarith only [hmul, hsimp, hsimp2, show (0 : ℝ) ≤ η ^ 2 * ((kr : ℝ) / (m : ℝ)) ^ 2 by positivity]
      have h3 : (η / 16) ^ 2 * ((kr : ℝ) / (2 * (m : ℝ))) ^ 2 ≤ (((η / 8) / 2) * (d : ℝ)) ^ 2 := by
        rw [show (η / 8) / 2 = η / 16 by ring, mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd_half 2) (by positivity)
      linarith only [h1, h2, h3]
    nlinarith only [hsq, abs_nonneg μ, show (0 : ℝ) ≤ ((η / 8) / 2) * (d : ℝ) by positivity]
  have hmd := ssrwProb_moderate_dev_lower_st hd1 (η := η / 8) (μ := μ) (by positivity)
    (by linarith only [hη16]) hμ_le_d
  have hwin_le : 2 * Real.sqrt (d : ℝ) ≤ ((ε₀ / 8) / (m : ℝ)) * ssrwStrassenScale kr := by
    have h1 : Real.sqrt (d : ℝ) ≤ Real.sqrt ((kr : ℝ) / (m : ℝ)) := Real.sqrt_le_sqrt hd_hi
    have h2 : 2 * Real.sqrt ((kr : ℝ) / (m : ℝ)) =
        (2 / Real.sqrt (2 * (m : ℝ) * Real.log (Real.log (kr : ℝ)))) * ssrwStrassenScale kr := by
      unfold ssrwStrassenScale
      rw [div_mul_eq_mul_div, mul_div_assoc, ← Real.sqrt_div (by positivity)]
      congr 2
      field_simp [hm_pos.ne', hll_pos.ne']
    have h3 : 2 / Real.sqrt (2 * (m : ℝ) * Real.log (Real.log (kr : ℝ))) ≤ (ε₀ / 8) / (m : ℝ) := by
      have h16m : 16 * (m : ℝ) / ε₀ ≤ Real.sqrt (Real.log (Real.log (kr : ℝ))) := by
        have h1' : 16 * (m : ℝ) / ε₀ ≤ 128 * (m : ℝ) / (ε₀ * η) := by
          rw [div_le_div_iff₀ hε₀_pos (by positivity)]
          have h128 : 16 * (m : ℝ) * (ε₀ * η) ≤ 128 * (m : ℝ) * ε₀ := by
            have hη1 : η ≤ 8 := by linarith only [hη16]
            have hme : 0 ≤ (m : ℝ) * ε₀ := by positivity
            nlinarith only [hη1, hme]
          exact h128
        linarith only [h1', hS_left, hrt_ll]
      have hrt_le : Real.sqrt (Real.log (Real.log (kr : ℝ))) ≤
          Real.sqrt (2 * (m : ℝ) * Real.log (Real.log (kr : ℝ))) := by
        refine Real.sqrt_le_sqrt ?_
        have hm1R : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
        nlinarith only [hm1R, hll_pos]
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) hm_pos]
      have hmul := mul_le_mul_of_nonneg_left (le_trans h16m hrt_le) (by positivity : (0 : ℝ) ≤ ε₀ / 8)
      have hsimp : ε₀ / 8 * (16 * (m : ℝ) / ε₀) = 2 * (m : ℝ) := by field_simp [hε₀_pos.ne']; ring
      linarith only [hmul, hsimp]
    calc 2 * Real.sqrt (d : ℝ) ≤ 2 * Real.sqrt ((kr : ℝ) / (m : ℝ)) := by linarith only [h1]
      _ = (2 / Real.sqrt (2 * (m : ℝ) * Real.log (Real.log (kr : ℝ)))) * ssrwStrassenScale kr := h2
      _ ≤ ((ε₀ / 8) / (m : ℝ)) * ssrwStrassenScale kr := mul_le_mul_of_nonneg_right h3 hsc_pos.le
  have hexp1 : (1 + η / 8) * μ ^ 2 / (2 * (d : ℝ)) ≤
      (1 + η / 4) * (1 - η) ^ 2 * (m : ℝ) * Δg ^ 2 * Real.log (Real.log (kr : ℝ)) := by
    have hμ_sq : μ ^ 2 = (1 - η) ^ 2 * Δg ^ 2 * (2 * (kr : ℝ) * Real.log (Real.log (kr : ℝ))) := by
      dsimp only [μ]; rw [mul_pow, mul_pow, hsc_sq]
    have hR_bound : (1 + η / 8) / (1 + η / 4) ≤ 1 - 2 / (R : ℝ) := by
      have h2R : 2 / (R : ℝ) ≤ η / 32 := by
        rw [div_le_div_iff₀ hR_pos (by norm_num)]
        have := (div_le_iff₀ hη0).mp hR64; linarith only [this]
      have hfrac : (1 + η / 8) / (1 + η / 4) ≤ 1 - η / 16 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith only [hη0, hη16]
      linarith only [h2R, hfrac, hη0]
    rw [hμ_sq, div_le_iff₀ (by positivity)]
    have h1 : (1 + η / 8) / (1 + η / 4) * ((kr : ℝ) / (m : ℝ)) ≤ (d : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right hR_bound (by positivity)) hd_lo
    have h2 : (1 + η / 8) * ((kr : ℝ) / (m : ℝ)) ≤ (1 + η / 4) * (d : ℝ) := by
      have h2a := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 + η / 4 by positivity)
      rw [← mul_assoc, mul_div_cancel₀ _ (show (1 + η / 4 : ℝ) ≠ 0 by positivity)] at h2a
      exact h2a
    have h3 : (1 + η / 8) * (kr : ℝ) ≤ (1 + η / 4) * (m : ℝ) * (d : ℝ) := by
      have h3a := mul_le_mul_of_nonneg_left h2 hm_pos.le
      rw [show (m : ℝ) * ((1 + η / 8) * ((kr : ℝ) / (m : ℝ))) = (1 + η / 8) * (kr : ℝ) by
        field_simp [hm_pos.ne']] at h3a
      linarith only [h3a]
    have hmul := mul_le_mul_of_nonneg_right h3
      (show (0 : ℝ) ≤ 2 * (1 - η) ^ 2 * Δg ^ 2 * Real.log (Real.log (kr : ℝ)) by positivity)
    linarith only [hmul]
  have hexp2 : 4 * |μ| / Real.sqrt (d : ℝ) ≤ (η / (8 * (m : ℝ))) * Real.log (Real.log (kr : ℝ)) := by
    have hrt_d : Real.sqrt ((kr : ℝ) / (2 * (m : ℝ))) ≤ Real.sqrt (d : ℝ) := Real.sqrt_le_sqrt hd_half
    have hquot : 4 * |μ| / Real.sqrt (d : ℝ) ≤ 8 * Real.sqrt (Real.log (Real.log (kr : ℝ))) := by
      have h1 : 4 * |μ| / Real.sqrt (d : ℝ) ≤
          4 * Real.sqrt (2 * ((kr : ℝ) / (m : ℝ)) * Real.log (Real.log (kr : ℝ))) /
            Real.sqrt ((kr : ℝ) / (2 * (m : ℝ))) :=
        div_le_div₀ (by positivity) (by linarith only [hμ_abs]) (Real.sqrt_pos.mpr (by positivity)) hrt_d
      have h2 : 4 * Real.sqrt (2 * ((kr : ℝ) / (m : ℝ)) * Real.log (Real.log (kr : ℝ))) /
            Real.sqrt ((kr : ℝ) / (2 * (m : ℝ))) =
          8 * Real.sqrt (Real.log (Real.log (kr : ℝ))) := by
        rw [mul_div_assoc, ← Real.sqrt_div (by positivity)]
        have hinside : 2 * ((kr : ℝ) / (m : ℝ)) * Real.log (Real.log (kr : ℝ)) /
            ((kr : ℝ) / (2 * (m : ℝ))) = 4 * Real.log (Real.log (kr : ℝ)) := by
          field_simp [hm_pos.ne', hkr_pos.ne']; ring
        rw [hinside, Real.sqrt_mul (by norm_num),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        ring
      linarith only [h1, h2]
    have hrt_ge : 64 * (m : ℝ) / η ≤ Real.sqrt (Real.log (Real.log (kr : ℝ))) := le_trans hS_right hrt_ll
    have h8_le : 8 ≤ (η / (8 * (m : ℝ))) * Real.sqrt (Real.log (Real.log (kr : ℝ))) := by
      have h1 := mul_le_mul_of_nonneg_left hrt_ge (by positivity : (0 : ℝ) ≤ η / (8 * (m : ℝ)))
      have h2 : η / (8 * (m : ℝ)) * (64 * (m : ℝ) / η) = 8 := by field_simp [hm_pos.ne', hη0.ne']; ring
      linarith only [h1, h2]
    have hmul := mul_le_mul_of_nonneg_right h8_le (Real.sqrt_nonneg (Real.log (Real.log (kr : ℝ))))
    rw [mul_assoc, Real.mul_self_sqrt hll_pos.le] at hmul
    linarith only [hquot, hmul]
  have hprob_mono : ssrwProb d (fun u => |(ssrwPos d u : ℝ) - μ| ≤ 2 * Real.sqrt (d : ℝ)) ≤
      ssrwProb d (fun u => |(ssrwPos d u : ℝ) / ssrwStrassenScale kr - (1 - η) * Δg| ≤ (ε₀ / 8) / (m : ℝ)) := by
    refine ssrwProb_mono d fun u hu => ?_
    rw [show (ssrwPos d u : ℝ) / ssrwStrassenScale kr - (1 - η) * Δg =
      ((ssrwPos d u : ℝ) - μ) / ssrwStrassenScale kr by dsimp only [μ]; field_simp [hsc_pos.ne'],
      abs_div, abs_of_pos hsc_pos, div_le_iff₀ hsc_pos]
    exact le_trans hu hwin_le
  calc (3 / 4 : ℝ) * Real.exp (-((1 + η / 4) * (1 - η) ^ 2 * (m : ℝ) * Δg ^ 2 *
          Real.log (Real.log (kr : ℝ)) + (η / (8 * (m : ℝ))) * Real.log (Real.log (kr : ℝ))))
      ≤ (3 / 4 : ℝ) * Real.exp (-((1 + η / 8) * μ ^ 2 / (2 * (d : ℝ)) + 4 * |μ| / Real.sqrt (d : ℝ))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hexp1, hexp2])) (by norm_num)
    _ ≤ ssrwProb d (fun u => |(ssrwPos d u : ℝ) - μ| ≤ 2 * Real.sqrt (d : ℝ)) := hmd
    _ ≤ ssrwProb d _ := hprob_mono

/-- Slice-level hit event on `(R^(r - 1), R^r]` for SSRW Strassen full cluster-set density. -/
private def ssrwHitSlice_st (g : ℝ → ℝ) (m R : ℕ) (ε₀ η : ℝ) (r : ℕ)
    (u : Fin (R ^ r - R ^ (r - 1)) → Bool) : Prop :=
  (∀ j < m,
    |((ssrwPos ((j + 1) * (R ^ r - R ^ (r - 1)) / m) u : ℝ) -
        (ssrwPos (j * (R ^ r - R ^ (r - 1)) / m) u : ℝ)) / ssrwStrassenScale (R ^ r) -
      (1 - η) * (g (((j + 1 : ℕ) : ℝ) / (m : ℝ)) - g ((j : ℝ) / (m : ℝ)))| ≤ (ε₀ / 8) / (m : ℝ)) ∧
  (∀ j < m, ∀ q, j * (R ^ r - R ^ (r - 1)) / m ≤ q → q ≤ (j + 1) * (R ^ r - R ^ (r - 1)) / m →
    |(ssrwPos q u : ℝ) - (ssrwPos (j * (R ^ r - R ^ (r - 1)) / m) u : ℝ)| /
      ssrwStrassenScale (R ^ r) ≤ ε₀ / 8)

/-- Per-super-geometric-block hit lower bound `c_hit * r^(-(1 - η)) ≤ ssrwProb (ssrwHitSlice_st r)`. -/
private theorem ssrw_lower_hitSlice_ge_st {g : ℝ → ℝ} (hg : InStrassenBall g)
    {m R r : ℕ} {ε₀ η S_req : ℝ} (hm1 : 1 ≤ m) (hR80 : 80 ≤ R) (hr8 : 8 ≤ r)
    (hε₀_pos : 0 < ε₀) (hε₀_le1 : ε₀ ≤ 1) (hη0 : 0 < η) (hη16 : η ≤ 1 / 16)
    (hm_ge : 20000 / ε₀ ^ 2 ≤ (m : ℝ)) (hR64 : 64 / η ≤ (R : ℝ))
    (hS_left : 128 * (m : ℝ) / (ε₀ * η) ≤ S_req) (hS_right : 64 * (m : ℝ) / η ≤ S_req)
    (hS16 : 16 ≤ S_req) (hR_le_2S : (R : ℝ) ≤ 2 * S_req)
    (hll_ge : S_req ^ 2 ≤ Real.log (Real.log ((R ^ r : ℕ) : ℝ)))
    (hlog_osc : 12 * (m : ℝ) / ((3 / 4 : ℝ) ^ m) + 4 ≤ Real.log ((R ^ r : ℕ) : ℝ)) :
    (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ m * (Real.log (R : ℝ)) ^ (-(1 - η)) * (r : ℝ) ^ (-(1 - η)) ≤
      ssrwProb (R ^ r - R ^ (r - 1)) (ssrwHitSlice_st g m R ε₀ η r) := by
  set kr := R ^ r
  set kprev := R ^ (r - 1)
  set L := kr - kprev
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have hkr_eq : kr = R * kprev := by dsimp only [kr, kprev]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hL_eq : L = (R - 1) * kprev := by dsimp only [L]; rw [hkr_eq, Nat.sub_mul, one_mul]
  have hkr16 : 16 ≤ kr := by
    have h1 : 80 ^ 1 ≤ R ^ r := le_trans (Nat.pow_le_pow_right (by norm_num) (show 1 ≤ r by omega))
      (Nat.pow_le_pow_left hR80 r)
    omega
  have hkr_pos : (0 : ℝ) < (kr : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogkr_eq : Real.log (kr : ℝ) = (r : ℝ) * Real.log (R : ℝ) := by dsimp only [kr]; rw [Nat.cast_pow, Real.log_pow]
  have hlogkr_pos : 0 < Real.log (kr : ℝ) := by
    rw [hlogkr_eq]; exact mul_pos (Nat.cast_pos.mpr (by omega)) hlogR_pos
  have hll_pos : 0 < Real.log (Real.log (kr : ℝ)) := log_log_pos_of_ge_16_st hkr16
  have hsc_pos : 0 < ssrwStrassenScale kr := ssrwStrassenScale_pos_st hkr16
  have hsc_sq : ssrwStrassenScale kr ^ 2 = 2 * (kr : ℝ) * Real.log (Real.log (kr : ℝ)) := by
    unfold ssrwStrassenScale; exact Real.sq_sqrt (by positivity)
  have hSreq_pos : 0 < S_req := by linarith only [hS16]
  let sb : ℕ → ℕ := fun j => j * L / m
  have hsb_mono : ∀ j < m, sb j ≤ sb (j + 1) := fun j _ =>
    Nat.div_le_div_right (Nat.mul_le_mul_right L (Nat.le_succ j))
  have hsbm : sb m = L := by dsimp only [sb]; exact Nat.mul_div_cancel_left L (by omega)
  have hkr_big : (4 * (m : ℝ) * (R : ℝ)) ^ 2 ≤ (kr : ℝ) := by
    have hlog_ge : Real.exp (S_req ^ 2) ≤ Real.log (kr : ℝ) := by
      have h := Real.exp_le_exp.mpr hll_ge; rwa [Real.exp_log hlogkr_pos] at h
    have hkr_ge_exp : Real.exp (S_req ^ 2) ≤ (kr : ℝ) := by
      linarith only [hlog_ge, Real.log_le_sub_one_of_pos hkr_pos]
    have hm_le : 4 * (m : ℝ) ≤ S_req / 2 := by
      have h64m : 64 * (m : ℝ) ≤ 64 * (m : ℝ) / η := by rw [le_div_iff₀ hη0]; nlinarith only [hm_pos, hη16]
      linarith only [hS_right, h64m, hm_pos]
    have h4mR : 4 * (m : ℝ) * (R : ℝ) ≤ S_req ^ 2 := by
      nlinarith only [hm_le, hR_le_2S, hm_pos, hR_pos, hSreq_pos]
    have hexp_sq : (S_req ^ 2) ^ 2 ≤ Real.exp (S_req ^ 2) := by
      have hsum4 := Real.sum_le_exp_of_nonneg (sq_nonneg S_req) 4
      simp [Finset.sum_range_succ, Nat.factorial] at hsum4
      have hx256 : (256 : ℝ) ≤ S_req ^ 2 := by nlinarith only [hS16]
      have hx3 : (S_req ^ 2) ^ 2 ≤ (S_req ^ 2) ^ 3 / 6 := by nlinarith only [hx256]
      nlinarith only [hsum4, hx3, sq_nonneg S_req]
    linarith only [pow_le_pow_left₀ (show (0 : ℝ) ≤ 4 * (m : ℝ) * (R : ℝ) by positivity) h4mR 2, hexp_sq, hkr_ge_exp]
  have hd_bounds : ∀ j : Fin m,
      1 ≤ sb (j.val + 1) - sb j.val ∧
      (1 - 2 / (R : ℝ)) * ((kr : ℝ) / (m : ℝ)) ≤ ((sb (j.val + 1) - sb j.val : ℕ) : ℝ) ∧
      ((sb (j.val + 1) - sb j.val : ℕ) : ℝ) ≤ (kr : ℝ) / (m : ℝ) := by
    intro j
    have hL_cast : (L : ℝ) = (1 - 1 / (R : ℝ)) * (kr : ℝ) := by
      have hkrR : (kr : ℝ) = (R : ℝ) * (kprev : ℝ) := by exact_mod_cast hkr_eq
      have hLR : (L : ℝ) = ((R : ℝ) - 1) * (kprev : ℝ) := by
        rw [hL_eq, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
      rw [hLR, hkrR]; field_simp [hR_pos.ne']
    have h1 : ((sb (j.val + 1) : ℕ) : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) * (L : ℝ) / (m : ℝ) := by
      dsimp only [sb]; rw [le_div_iff₀ hm_pos]; exact_mod_cast Nat.div_mul_le_self ((j.val + 1) * L) m
    have h1lo : ((j.val + 1 : ℕ) : ℝ) * (L : ℝ) / (m : ℝ) - 1 ≤ ((sb (j.val + 1) : ℕ) : ℝ) := by
      dsimp only [sb]
      have hdiv := Nat.div_add_mod ((j.val + 1) * L) m
      have hmod := Nat.mod_lt ((j.val + 1) * L) (show 0 < m by omega)
      have hlt : (j.val + 1) * L < m * ((j.val + 1) * L / m) + m := by omega
      have hltR : ((j.val + 1 : ℕ) : ℝ) * (L : ℝ) < (m : ℝ) * (((j.val + 1) * L / m : ℕ) : ℝ) + (m : ℝ) := by
        exact_mod_cast hlt
      rw [sub_le_iff_le_add, div_le_iff₀ hm_pos]; linarith only [hltR]
    have h2 : ((sb j.val : ℕ) : ℝ) ≤ (j.val : ℝ) * (L : ℝ) / (m : ℝ) := by
      dsimp only [sb]; rw [le_div_iff₀ hm_pos]; exact_mod_cast Nat.div_mul_le_self (j.val * L) m
    have h2lo : (j.val : ℝ) * (L : ℝ) / (m : ℝ) - 1 ≤ ((sb j.val : ℕ) : ℝ) := by
      dsimp only [sb]
      have hdiv := Nat.div_add_mod (j.val * L) m
      have hmod := Nat.mod_lt (j.val * L) (show 0 < m by omega)
      have hlt : j.val * L < m * (j.val * L / m) + m := by omega
      have hltR : (j.val : ℝ) * (L : ℝ) < (m : ℝ) * ((j.val * L / m : ℕ) : ℝ) + (m : ℝ) := by exact_mod_cast hlt
      rw [sub_le_iff_le_add, div_le_iff₀ hm_pos]; linarith only [hltR]
    have hgap : ((j.val + 1 : ℕ) : ℝ) * (L : ℝ) / (m : ℝ) - (j.val : ℝ) * (L : ℝ) / (m : ℝ) =
        (L : ℝ) / (m : ℝ) := by push_cast; ring
    have hmR1 : (1 : ℝ) ≤ (m : ℝ) * (R : ℝ) := by
      have hm1R : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
      have hR1 : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr (by omega)
      nlinarith only [hm1R, hR1]
    have h1_le_kr : (1 : ℝ) ≤ (kr : ℝ) / ((m : ℝ) * (R : ℝ)) := by
      rw [one_le_div (by positivity)]
      have h4 : 16 * ((m : ℝ) * (R : ℝ)) ^ 2 = (4 * (m : ℝ) * (R : ℝ)) ^ 2 := by ring
      nlinarith only [hkr_big, h4, hmR1]
    have hlo : (1 - 2 / (R : ℝ)) * ((kr : ℝ) / (m : ℝ)) ≤ ((sb (j.val + 1) - sb j.val : ℕ) : ℝ) := by
      rw [Nat.cast_sub (hsb_mono j.val j.isLt)]
      have h5 : (1 - 1 / (R : ℝ)) * (kr : ℝ) / (m : ℝ) - (1 - 2 / (R : ℝ)) * ((kr : ℝ) / (m : ℝ)) =
          (kr : ℝ) / ((m : ℝ) * (R : ℝ)) := by field_simp [hm_pos.ne', hR_pos.ne']; ring
      rw [hL_cast] at h1lo h2 hgap
      linarith only [h1lo, h2, hgap, h5, h1_le_kr]
    have hhi : ((sb (j.val + 1) - sb j.val : ℕ) : ℝ) ≤ (kr : ℝ) / (m : ℝ) := by
      rw [Nat.cast_sub (hsb_mono j.val j.isLt)]
      have h5 : (kr : ℝ) / (m : ℝ) - (1 - 1 / (R : ℝ)) * (kr : ℝ) / (m : ℝ) =
          (kr : ℝ) / ((m : ℝ) * (R : ℝ)) := by field_simp [hm_pos.ne', hR_pos.ne']; ring
      rw [hL_cast] at h1 h2lo hgap
      linarith only [h1, h2lo, hgap, h5, h1_le_kr]
    have h1d : 1 ≤ sb (j.val + 1) - sb j.val := by
      have hR80R : (80 : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr hR80
      have h12 : (1 / 2 : ℝ) ≤ 1 - 2 / (R : ℝ) := by
        have : 2 / (R : ℝ) ≤ 1 / 2 := (div_le_iff₀ hR_pos).mpr (by linarith only [hR80R])
        linarith only [this]
      have hkm : (2 : ℝ) ≤ (kr : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ hm_pos]
        have h4 : 16 * ((m : ℝ) * (R : ℝ)) ^ 2 = (4 * (m : ℝ) * (R : ℝ)) ^ 2 := by ring
        have hkr_ge : (m : ℝ) * (R : ℝ) ≤ (kr : ℝ) := by nlinarith only [hkr_big, h4, hmR1]
        nlinarith only [hkr_ge, hR80R, hm_pos]
      exact_mod_cast le_trans (by nlinarith only [h12, hkm] : (1 : ℝ) ≤ (1 - 2 / (R : ℝ)) * ((kr : ℝ) / (m : ℝ))) hlo
    exact ⟨h1d, hlo, hhi⟩
  -- Step A: `m` independent sub-block endpoint hits.
  let A : (j : ℕ) → (Fin (sb (j + 1) - sb j) → Bool) → Prop := fun j u =>
    if hj : j < m then
      |(ssrwPos (sb (j + 1) - sb j) u : ℝ) / ssrwStrassenScale kr -
        (1 - η) * (g (((j + 1 : ℕ) : ℝ) / (m : ℝ)) - g ((j : ℝ) / (m : ℝ)))| ≤ (ε₀ / 8) / (m : ℝ)
    else True
  have hA_all_ge : (3 / 4 : ℝ) ^ m * (Real.log (kr : ℝ)) ^ (-(1 - η)) ≤
      ssrwProb L (fun u => ∀ j < m,
        |((ssrwPos (sb (j + 1)) u : ℝ) - (ssrwPos (sb j) u : ℝ)) / ssrwStrassenScale kr -
          (1 - η) * (g (((j + 1 : ℕ) : ℝ) / (m : ℝ)) - g ((j : ℝ) / (m : ℝ)))| ≤ (ε₀ / 8) / (m : ℝ)) := by
    have hcongr : ssrwProb L (fun u => ∀ j < m,
          |((ssrwPos (sb (j + 1)) u : ℝ) - (ssrwPos (sb j) u : ℝ)) / ssrwStrassenScale kr -
            (1 - η) * (g (((j + 1 : ℕ) : ℝ) / (m : ℝ)) - g ((j : ℝ) / (m : ℝ)))| ≤ (ε₀ / 8) / (m : ℝ)) =
        ssrwProb L (fun u => ∀ (j : ℕ) (hj : j < m),
          A j (ssrwSlice_st (sb j) (sb (j + 1) - sb j) (by
            have h1 := mono_le_of_step_st hsb_mono (a := j + 1) (b := m) hj le_rfl
            have h2 := hsb_mono j hj; omega) u)) := by
      refine ssrwProb_congr L fun u => ?_
      constructor <;> intro h j hj
      · dsimp only [A]; simp only [hj, ↓reduceDIte]
        have hle_j : sb j + (sb (j + 1) - sb j) ≤ L := by
          have h1 := mono_le_of_step_st hsb_mono (a := j + 1) (b := m) hj le_rfl
          have h2 := hsb_mono j hj; omega
        have hp := ssrwPos_slice_st (N := L) (a := sb j) (d := sb (j + 1) - sb j)
          (k := sb (j + 1) - sb j) hle_j le_rfl u
        have hp' : ssrwPos (sb (j + 1)) u - ssrwPos (sb j) u =
            ssrwPos (sb (j + 1) - sb j) (ssrwSlice_st (sb j) (sb (j + 1) - sb j) hle_j u) := by
          simpa only [Nat.add_sub_of_le (hsb_mono j hj)] using hp
        rw [← hp', Int.cast_sub]; exact h j hj
      · have h1 := h j hj
        dsimp only [A] at h1; simp only [hj, ↓reduceDIte] at h1
        have hle_j : sb j + (sb (j + 1) - sb j) ≤ L := by
          have h1' := mono_le_of_step_st hsb_mono (a := j + 1) (b := m) hj le_rfl
          have h2' := hsb_mono j hj; omega
        have hp := ssrwPos_slice_st (N := L) (a := sb j) (d := sb (j + 1) - sb j)
          (k := sb (j + 1) - sb j) hle_j le_rfl u
        have hp' : ssrwPos (sb (j + 1)) u - ssrwPos (sb j) u =
            ssrwPos (sb (j + 1) - sb j) (ssrwSlice_st (sb j) (sb (j + 1) - sb j) hle_j u) := by
          simpa only [Nat.add_sub_of_le (hsb_mono j hj)] using hp
        rwa [← hp', Int.cast_sub] at h1
    rw [hcongr, ssrwProb_blocks_all_st m sb hsb_mono hsbm.le A, ← Fin.prod_univ_eq_prod_range]
    have hprod_le := finset_prod_le_prod_st (Finset.univ : Finset (Fin m))
      (fun j : Fin m => (3 / 4 : ℝ) * Real.exp (-((1 + η / 4) * (1 - η) ^ 2 * (m : ℝ) *
        (g (((j.val + 1 : ℕ) : ℝ) / (m : ℝ)) - g ((j.val : ℝ) / (m : ℝ))) ^ 2 *
        Real.log (Real.log (kr : ℝ)) + (η / (8 * (m : ℝ))) * Real.log (Real.log (kr : ℝ)))))
      (fun j : Fin m => ssrwProb (sb (j.val + 1) - sb j.val) (A j.val))
      (fun _ _ => by positivity) fun j _ => by
        have hAeq : ssrwProb (sb (j.val + 1) - sb j.val) (A j.val) =
            ssrwProb (sb (j.val + 1) - sb j.val) (fun u =>
              |(ssrwPos (sb (j.val + 1) - sb j.val) u : ℝ) / ssrwStrassenScale kr -
                (1 - η) * (g (((j.val + 1 : ℕ) : ℝ) / (m : ℝ)) - g ((j.val : ℝ) / (m : ℝ)))| ≤
                (ε₀ / 8) / (m : ℝ)) := by
          refine ssrwProb_congr _ fun u => by dsimp only [A]; simp only [j.isLt, ↓reduceDIte]
        rw [hAeq]
        exact ssrw_lower_subblock_hit_st hg hm1 hR80 hkr16 (hd_bounds j).1 hε₀_pos hε₀_le1 hη0 hη16
          hm_ge hR64 hS_left hS_right hS16 hll_ge (hd_bounds j).2.1 (hd_bounds j).2.2 j
    have hprod_eq : ∏ j : Fin m, ((3 / 4 : ℝ) * Real.exp (-((1 + η / 4) * (1 - η) ^ 2 * (m : ℝ) *
          (g (((j.val + 1 : ℕ) : ℝ) / (m : ℝ)) - g ((j.val : ℝ) / (m : ℝ))) ^ 2 *
          Real.log (Real.log (kr : ℝ)) + (η / (8 * (m : ℝ))) * Real.log (Real.log (kr : ℝ))))) =
        (3 / 4 : ℝ) ^ m * Real.exp (-(((1 + η / 4) * (1 - η) ^ 2 *
          gridEnergy m (fun j => g ((j : ℝ) / (m : ℝ))) + η / 8) * Real.log (Real.log (kr : ℝ)))) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum, Finset.sum_neg_distrib, Finset.sum_add_distrib]
      congr 2
      have hsum1 : ∑ j : Fin m, (1 + η / 4) * (1 - η) ^ 2 * (m : ℝ) *
          (g (((j.val + 1 : ℕ) : ℝ) / (m : ℝ)) - g ((j.val : ℝ) / (m : ℝ))) ^ 2 *
          Real.log (Real.log (kr : ℝ)) =
          (1 + η / 4) * (1 - η) ^ 2 * gridEnergy m (fun j => g ((j : ℝ) / (m : ℝ))) *
            Real.log (Real.log (kr : ℝ)) := by
        unfold gridEnergy
        rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hsum2 : ∑ _j : Fin m, (η / (8 * (m : ℝ))) * Real.log (Real.log (kr : ℝ)) =
          (η / 8) * Real.log (Real.log (kr : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hm_pos.ne']
      rw [hsum1, hsum2]; ring
    have hen_le1 := gridEnergy_of_strassenBall hm1 hg
    have hcoef : (1 + η / 4) * (1 - η) ^ 2 * gridEnergy m (fun j => g ((j : ℝ) / (m : ℝ))) + η / 8 ≤ 1 - η := by
      have h1 : (1 + η / 4) * (1 - η) ^ 2 * gridEnergy m (fun j => g ((j : ℝ) / (m : ℝ))) ≤
          (1 + η / 4) * (1 - η) ^ 2 := by
        have hnn : 0 ≤ (1 + η / 4) * (1 - η) ^ 2 := by positivity
        nlinarith only [hen_le1, hnn]
      have h2 : (1 - η) - ((1 + η / 4) * (1 - η) ^ 2 + η / 8) =
          η * (5 / 8 - (1 / 2) * η - (1 / 4) * η ^ 2) := by ring
      have hpos : 0 ≤ 5 / 8 - (1 / 2) * η - (1 / 4) * η ^ 2 := by nlinarith only [hη0, hη16]
      nlinarith only [h1, h2, hpos, hη0]
    have hexp_ge : (Real.log (kr : ℝ)) ^ (-(1 - η)) ≤
        Real.exp (-(((1 + η / 4) * (1 - η) ^ 2 *
          gridEnergy m (fun j => g ((j : ℝ) / (m : ℝ))) + η / 8) * Real.log (Real.log (kr : ℝ)))) := by
      rw [Real.rpow_def_of_pos hlogkr_pos]
      exact Real.exp_le_exp.mpr (by nlinarith only [hcoef, hll_pos])
    rw [hprod_eq] at hprod_le
    exact le_trans (mul_le_mul_of_nonneg_left hexp_ge (by positivity)) hprod_le
  -- Step B: Union bound on the `m` sub-block oscillations (`≤ 6 m * (log kr)^(-4)`).
  have hosc_bad : ssrwProb L (fun u => ∃ j < m, ∃ q, sb j ≤ q ∧ q ≤ sb (j + 1) ∧
        (ε₀ / 8) * ssrwStrassenScale kr < |(ssrwPos q u : ℝ) - (ssrwPos (sb j) u : ℝ)|) ≤
      6 * (m : ℝ) * (Real.log (kr : ℝ)) ^ (-(4 : ℝ)) := by
    have hcongr : ssrwProb L (fun u => ∃ j < m, ∃ q, sb j ≤ q ∧ q ≤ sb (j + 1) ∧
          (ε₀ / 8) * ssrwStrassenScale kr < |(ssrwPos q u : ℝ) - (ssrwPos (sb j) u : ℝ)|) =
        ssrwProb L (fun u => ∃ j ∈ Finset.range m, ∃ q, sb j ≤ q ∧ q ≤ sb (j + 1) ∧
          (ε₀ / 8) * ssrwStrassenScale kr < |(ssrwPos q u : ℝ) - (ssrwPos (sb j) u : ℝ)|) :=
      ssrwProb_congr L fun u => by simp [Finset.mem_range]
    rw [hcongr]
    calc ssrwProb L _ ≤ ∑ j ∈ Finset.range m, ssrwProb L (fun u => ∃ q, sb j ≤ q ∧ q ≤ sb (j + 1) ∧
            (ε₀ / 8) * ssrwStrassenScale kr < |(ssrwPos q u : ℝ) - (ssrwPos (sb j) u : ℝ)|) :=
          ssrwProb_union_finset_le_st L (Finset.range m) _
      _ ≤ ∑ _j ∈ Finset.range m, 6 * (Real.log (kr : ℝ)) ^ (-(4 : ℝ)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjm : j < m := Finset.mem_range.mp hj
          set d := sb (j + 1) - sb j
          have hd1 := (hd_bounds ⟨j, hjm⟩).1
          have hd_hi := (hd_bounds ⟨j, hjm⟩).2.2
          have hle_j : sb j + d ≤ L := by
            have h1 := mono_le_of_step_st hsb_mono (a := j + 1) (b := m) hjm le_rfl
            have h2 := hsb_mono j hjm; omega
          have hle1 : ssrwProb L (fun u => ∃ q, sb j ≤ q ∧ q ≤ sb (j + 1) ∧
                (ε₀ / 8) * ssrwStrassenScale kr < |(ssrwPos q u : ℝ) - (ssrwPos (sb j) u : ℝ)|) ≤
              ssrwProb d (fun v => ∃ q ≤ d, (ε₀ / 8) * ssrwStrassenScale kr ≤ |(ssrwPos q v : ℝ)|) := by
            have hs := ssrwProb_slice_eq_st (N := L) (a := sb j) (d := d) hle_j
              (fun v => ∃ q ≤ d, (ε₀ / 8) * ssrwStrassenScale kr ≤ |(ssrwPos q v : ℝ)|)
            rw [← hs]
            refine ssrwProb_mono L fun u hu => ?_
            rcases hu with ⟨q, hq1, hq2, hgt⟩
            refine ⟨q - sb j, by omega, ?_⟩
            have hp := ssrwPos_slice_st (N := L) (a := sb j) (d := d) (k := q - sb j) hle_j (by omega) u
            have hp' : ssrwPos q u - ssrwPos (sb j) u = ssrwPos (q - sb j) (ssrwSlice_st (sb j) d hle_j u) := by
              simpa only [Nat.add_sub_of_le hq1] using hp
            rw [← hp', Int.cast_sub]; exact hgt.le
          have hosc := ssrwProb_max_osc_le_st hd1 (Λ := (ε₀ / 8) * ssrwStrassenScale kr)
            (mul_nonneg (by positivity) hsc_pos.le)
          have hexp : -(((ε₀ / 8) * ssrwStrassenScale kr) ^ 2 / (18 * (d : ℝ))) ≤
              -(4 * Real.log (Real.log (kr : ℝ))) := by
            refine neg_le_neg ?_
            rw [mul_pow, hsc_sq, le_div_iff₀ (by positivity)]
            have h1 : 4 * Real.log (Real.log (kr : ℝ)) * (18 * (d : ℝ)) ≤
                4 * Real.log (Real.log (kr : ℝ)) * (18 * ((kr : ℝ) / (m : ℝ))) :=
              mul_le_mul_of_nonneg_left (by linarith only [hd_hi]) (by positivity)
            have h2 : 72 / (m : ℝ) ≤ (ε₀ / 8) ^ 2 * 2 := by
              rw [div_le_iff₀ hm_pos]
              have h3 : 20000 ≤ (m : ℝ) * ε₀ ^ 2 := (div_le_iff₀ (by positivity)).mp hm_ge
              have h4 : (ε₀ / 8) ^ 2 * 2 * (m : ℝ) = ((m : ℝ) * ε₀ ^ 2) / 32 := by ring
              linarith only [h3, h4]
            have h3 : 4 * Real.log (Real.log (kr : ℝ)) * (18 * ((kr : ℝ) / (m : ℝ))) =
                (72 / (m : ℝ)) * ((kr : ℝ) * Real.log (Real.log (kr : ℝ))) := by ring
            nlinarith only [h1, h2, h3, show (0 : ℝ) ≤ (kr : ℝ) * Real.log (Real.log (kr : ℝ)) by positivity]
          have hrpow : Real.exp (-(4 * Real.log (Real.log (kr : ℝ)))) = (Real.log (kr : ℝ)) ^ (-(4 : ℝ)) := by
            rw [Real.rpow_def_of_pos hlogkr_pos]; congr 1; ring
          exact le_trans hle1 (le_trans hosc (by rw [← hrpow]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)))
      _ = 6 * (m : ℝ) * (Real.log (kr : ℝ)) ^ (-(4 : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hosc_half : 6 * (m : ℝ) * (Real.log (kr : ℝ)) ^ (-(4 : ℝ)) ≤
      (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ m * (Real.log (kr : ℝ)) ^ (-(1 - η)) := by
    have hlog_ge1 : 1 ≤ Real.log (kr : ℝ) := by
      linarith only [hlog_osc, show (0 : ℝ) ≤ 12 * (m : ℝ) / (3 / 4 : ℝ) ^ m by positivity]
    have h12 : 12 * (m : ℝ) / (3 / 4 : ℝ) ^ m ≤ Real.log (kr : ℝ) := by linarith only [hlog_osc]
    have hpow_ge : Real.log (kr : ℝ) ≤ (Real.log (kr : ℝ)) ^ (3 + η) := by
      have h1 := Real.rpow_le_rpow_of_exponent_le hlog_ge1 (show (1 : ℝ) ≤ 3 + η by linarith only [hη0])
      rwa [Real.rpow_one] at h1
    have hmul : 6 * (m : ℝ) ≤ (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ m * (Real.log (kr : ℝ)) ^ (3 + η) := by
      have h1 := (div_le_iff₀ (show (0 : ℝ) < (3 / 4 : ℝ) ^ m by positivity)).mp h12
      nlinarith only [h1, hpow_ge, show (0 : ℝ) < (3 / 4 : ℝ) ^ m by positivity]
    have hsplit : (Real.log (kr : ℝ)) ^ (-(1 - η)) =
        (Real.log (kr : ℝ)) ^ (3 + η) * (Real.log (kr : ℝ)) ^ (-(4 : ℝ)) := by
      rw [← Real.rpow_add hlogkr_pos]; congr 1; ring
    rw [hsplit]
    nlinarith only [hmul, Real.rpow_nonneg hlogkr_pos.le (-(4 : ℝ))]
  have hdiff : ssrwProb L (fun u => ∀ j < m,
        |((ssrwPos (sb (j + 1)) u : ℝ) - (ssrwPos (sb j) u : ℝ)) / ssrwStrassenScale kr -
          (1 - η) * (g (((j + 1 : ℕ) : ℝ) / (m : ℝ)) - g ((j : ℝ) / (m : ℝ)))| ≤ (ε₀ / 8) / (m : ℝ)) ≤
      ssrwProb L (ssrwHitSlice_st g m R ε₀ η r) +
        ssrwProb L (fun u => ∃ j < m, ∃ q, sb j ≤ q ∧ q ≤ sb (j + 1) ∧
          (ε₀ / 8) * ssrwStrassenScale kr < |(ssrwPos q u : ℝ) - (ssrwPos (sb j) u : ℝ)|) := by
    calc ssrwProb L _ ≤ ssrwProb L (fun u => ssrwHitSlice_st g m R ε₀ η r u ∨
          (∃ j < m, ∃ q, sb j ≤ q ∧ q ≤ sb (j + 1) ∧
            (ε₀ / 8) * ssrwStrassenScale kr < |(ssrwPos q u : ℝ) - (ssrwPos (sb j) u : ℝ)|)) := by
          refine ssrwProb_mono L fun u hu => ?_
          by_cases hosc : ∃ j < m, ∃ q, sb j ≤ q ∧ q ≤ sb (j + 1) ∧
              (ε₀ / 8) * ssrwStrassenScale kr < |(ssrwPos q u : ℝ) - (ssrwPos (sb j) u : ℝ)|
          · exact Or.inr hosc
          · left; push Not at hosc
            exact ⟨hu, fun j hjm q hq1 hq2 => (div_le_iff₀ hsc_pos).mpr (hosc j hjm q hq1 hq2)⟩
      _ ≤ ssrwProb L (ssrwHitSlice_st g m R ε₀ η r) + ssrwProb L _ := ssrwProb_union_le L _ _
  have hlog_pow : (Real.log (kr : ℝ)) ^ (-(1 - η)) =
      (Real.log (R : ℝ)) ^ (-(1 - η)) * (r : ℝ) ^ (-(1 - η)) := by
    rw [hlogkr_eq, Real.mul_rpow (Nat.cast_nonneg r) hlogR_pos.le, mul_comm]
  rw [show (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ m * (Real.log (R : ℝ)) ^ (-(1 - η)) * (r : ℝ) ^ (-(1 - η)) =
    (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ m * ((Real.log (R : ℝ)) ^ (-(1 - η)) * (r : ℝ) ^ (-(1 - η))) by ring,
    ← hlog_pow]
  linarith only [hdiff, hA_all_ge, hosc_bad, hosc_half]

/-- Deterministic path-closeness transfer from a single `ssrwHitSlice_st` + small prefix. -/
private theorem ssrw_lower_det_step_st {g : ℝ → ℝ} (hg : InStrassenBall g)
    {N m R r : ℕ} {ε ε₀ η : ℝ} (w : Fin N → Bool)
    (hm1 : 1 ≤ m) (hR_ge_4m : 4 * m + 16 ≤ R) (hr1 : 1 ≤ r) (hkr_leN : R ^ r ≤ N)
    (hε₀_pos : 0 < ε₀) (hε₀_le : ε₀ ≤ ε) (hη0 : 0 < η) (hη_eq : η = ε₀ / 16) (hη16 : η ≤ 1 / 16)
    (hm_ge : 20000 / ε₀ ^ 2 ≤ (m : ℝ)) (h3_rtm : 3 / Real.sqrt (m : ℝ) ≤ ε₀ / 8)
    (hhit : ssrwHitSlice_st g m R ε₀ η r (ssrwSlice_st (R ^ (r - 1)) (R ^ r - R ^ (r - 1))
      (by have : R ^ (r - 1) ≤ R ^ r := Nat.pow_le_pow_right (by omega) (Nat.sub_le r 1); omega) w))
    (hpref : ∀ q ≤ R ^ (r - 1), |(ssrwPos q w : ℝ)| / ssrwStrassenScale (R ^ r) ≤ ε₀ / 8) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, |ssrwStrassenPath (finBitsExtend w) (R ^ r) t - g t| ≤ ε := by
  set kr := R ^ r
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkr16 : 16 ≤ kr := by
    have h1 : 16 ^ 1 ≤ R ^ r := le_trans (Nat.pow_le_pow_right (by norm_num) hr1)
      (Nat.pow_le_pow_left (by omega : 16 ≤ R) r)
    omega
  have hkr_pos : (0 : ℝ) < (kr : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsc_pos : 0 < ssrwStrassenScale kr := ssrwStrassenScale_pos_st hkr16
  have hprev_le : R ^ (r - 1) ≤ kr := Nat.pow_le_pow_right (by omega) (Nat.sub_le r 1)
  have hle_slice : R ^ (r - 1) + (kr - R ^ (r - 1)) ≤ N := by omega
  have h1_rtkr : 1 / Real.sqrt (kr : ℝ) ≤ ε₀ / 8 := by
    have hkr_big : (8 / ε₀) ^ 2 ≤ (kr : ℝ) := by
      have h1 : (8 / ε₀) ^ 2 ≤ (m : ℝ) := by
        rw [show (8 / ε₀) ^ 2 = 64 / ε₀ ^ 2 by ring]
        have h2 : (64 : ℝ) / ε₀ ^ 2 ≤ 20000 / ε₀ ^ 2 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
        linarith only [h2, hm_ge]
      have h2 : m ≤ kr := le_trans (by omega : m ≤ R)
        (le_trans (show R ≤ R ^ 1 by simp) (Nat.pow_le_pow_right (by omega) hr1))
      exact le_trans h1 (Nat.cast_le.mpr h2)
    have hrt : 8 / ε₀ ≤ Real.sqrt (kr : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 8 / ε₀)]; exact Real.sqrt_le_sqrt hkr_big
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hkr_pos)]
    have hmul := mul_le_mul_of_nonneg_left hrt (by positivity : (0 : ℝ) ≤ ε₀ / 8)
    have hsimp : ε₀ / 8 * (8 / ε₀) = 1 := by field_simp [hε₀_pos.ne']
    linarith only [hmul, hsimp]
  let idx : ℕ → ℕ := fun j => R ^ (r - 1) + j * (kr - R ^ (r - 1)) / m
  have hclose := path_close_to_target_of_block_hits_st hg
    (a := ssrwWalk (finBitsExtend w)) (sc := ssrwStrassenScale kr)
    (η := η) (ε₁ := ε₀ / 8) (ε₂ := ε₀ / 8) (ε₃ := ε₀ / 8)
    hsc_pos hη0.le (by linarith only [hη16]) (by positivity) (by positivity) (by positivity)
    hm1 (by omega : 1 ≤ kr) idx (by dsimp only [idx]; simpa using hprev_le)
    (by dsimp only [idx]; rw [Nat.mul_div_cancel_left _ (by omega)]; exact Nat.add_sub_of_le hprev_le)
    (fun j _ => Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ j))) _)
    (fun j hj => by
      dsimp only [idx]
      have hprev_eq : ((R ^ (r - 1) : ℕ) : ℝ) = (kr : ℝ) / (R : ℝ) := by
        have : kr = R * R ^ (r - 1) := by dsimp only [kr]; rw [← pow_succ', Nat.sub_add_cancel hr1]
        have hR' : (kr : ℝ) = (R : ℝ) * ((R ^ (r - 1) : ℕ) : ℝ) := by exact_mod_cast this
        rw [hR']; field_simp [hR_pos.ne']
      have hL_eq : ((kr - R ^ (r - 1) : ℕ) : ℝ) = (kr : ℝ) - (kr : ℝ) / (R : ℝ) := by
        rw [Nat.cast_sub hprev_le, hprev_eq]
      have hdiv_hi : ((j * (kr - R ^ (r - 1)) / m : ℕ) : ℝ) ≤
          (j : ℝ) * ((kr - R ^ (r - 1) : ℕ) : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ hm_pos]; exact_mod_cast Nat.div_mul_le_self _ m
      have hdiv_lo : (j : ℝ) * ((kr - R ^ (r - 1) : ℕ) : ℝ) / (m : ℝ) - 1 ≤
          ((j * (kr - R ^ (r - 1)) / m : ℕ) : ℝ) := by
        have hdiv := Nat.div_add_mod (j * (kr - R ^ (r - 1))) m
        have hmod := Nat.mod_lt (j * (kr - R ^ (r - 1))) (show 0 < m by omega)
        have hlt : j * (kr - R ^ (r - 1)) < m * (j * (kr - R ^ (r - 1)) / m) + m := by omega
        have hltR : (j : ℝ) * ((kr - R ^ (r - 1) : ℕ) : ℝ) <
            (m : ℝ) * ((j * (kr - R ^ (r - 1)) / m : ℕ) : ℝ) + (m : ℝ) := by exact_mod_cast hlt
        rw [sub_le_iff_le_add, div_le_iff₀ hm_pos]; linarith only [hltR]
      have h1R_le : 1 / (R : ℝ) ≤ 1 / (2 * (m : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show 2 * m ≤ R by omega))
      have h1kr_le : 1 / (kr : ℝ) ≤ 1 / (2 * (m : ℝ)) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        have : 2 * m ≤ kr := le_trans (by omega : 2 * m ≤ R)
          (le_trans (show R ≤ R ^ 1 by simp) (Nat.pow_le_pow_right (by omega) hr1))
        exact_mod_cast this
      have hj_le1 : (j : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (Nat.cast_le.mpr hj)
      rw [Nat.cast_add, add_div, hprev_eq, div_div_cancel_left₀ hkr_pos.ne', ← one_div]
      have h1m_pos : 0 < 1 / (m : ℝ) := by positivity
      have h12m : 1 / (2 * (m : ℝ)) = (1 / 2) * (1 / (m : ℝ)) := by ring
      have h2m : 2 / (m : ℝ) = 2 * (1 / (m : ℝ)) := by ring
      have hhi : 1 / (R : ℝ) + ((j * (kr - R ^ (r - 1)) / m : ℕ) : ℝ) / (kr : ℝ) - (j : ℝ) / (m : ℝ) ≤ 2 / (m : ℝ) := by
        have h1 := div_le_div_of_nonneg_right hdiv_hi hkr_pos.le
        rw [hL_eq] at h1
        have h2 : (j : ℝ) * ((kr : ℝ) - (kr : ℝ) / (R : ℝ)) / (m : ℝ) / (kr : ℝ) =
            (j : ℝ) / (m : ℝ) - (j : ℝ) / (m : ℝ) * (1 / (R : ℝ)) := by
          field_simp [hm_pos.ne', hkr_pos.ne', hR_pos.ne']
        rw [h2] at h1
        linarith only [h1, h1R_le, h1m_pos, h12m, h2m, show (0 : ℝ) ≤ (j : ℝ) / (m : ℝ) * (1 / (R : ℝ)) by positivity]
      have hlo : -(2 / (m : ℝ)) ≤ 1 / (R : ℝ) + ((j * (kr - R ^ (r - 1)) / m : ℕ) : ℝ) / (kr : ℝ) - (j : ℝ) / (m : ℝ) := by
        have h1 := div_le_div_of_nonneg_right hdiv_lo hkr_pos.le
        rw [sub_div, hL_eq] at h1
        have h2 : (j : ℝ) * ((kr : ℝ) - (kr : ℝ) / (R : ℝ)) / (m : ℝ) / (kr : ℝ) =
            (j : ℝ) / (m : ℝ) - (j : ℝ) / (m : ℝ) * (1 / (R : ℝ)) := by
          field_simp [hm_pos.ne', hkr_pos.ne', hR_pos.ne']
        rw [h2] at h1
        have h3 : (j : ℝ) / (m : ℝ) * (1 / (R : ℝ)) ≤ 1 / (R : ℝ) := by
          nlinarith only [hj_le1, show (0 : ℝ) < 1 / (R : ℝ) by positivity]
        linarith only [h1, h3, h1kr_le, h1m_pos, h12m, h2m, show (0 : ℝ) < 1 / (R : ℝ) by positivity]
      exact abs_le.mpr ⟨hlo, hhi⟩)
    (fun q hq => by
      dsimp only [idx] at hq; simp only [zero_mul, Nat.zero_div, add_zero] at hq
      rw [ssrwWalk_finBitsExtend w (le_trans hq (le_trans hprev_le hkr_leN))]; exact hpref q hq)
    (fun j hjm => by
      have h1 := hhit.1 j hjm
      have hmul_a : j * (kr - R ^ (r - 1)) / m ≤ kr - R ^ (r - 1) :=
        le_trans (Nat.div_le_div_right (Nat.mul_le_mul_right _ hjm.le)) (by rw [Nat.mul_div_cancel_left _ (by omega)])
      have hmul_b : (j + 1) * (kr - R ^ (r - 1)) / m ≤ kr - R ^ (r - 1) :=
        le_trans (Nat.div_le_div_right (Nat.mul_le_mul_right _ hjm)) (by rw [Nat.mul_div_cancel_left _ (by omega)])
      rw [ssrwWalk_finBitsExtend w (by dsimp only [idx]; omega),
        ssrwWalk_finBitsExtend w (by dsimp only [idx]; omega)]
      have hp1 := ssrwPos_slice_st (N := N) (a := R ^ (r - 1)) (d := kr - R ^ (r - 1))
        (k := j * (kr - R ^ (r - 1)) / m) hle_slice hmul_a w
      have hp2 := ssrwPos_slice_st (N := N) (a := R ^ (r - 1)) (d := kr - R ^ (r - 1))
        (k := (j + 1) * (kr - R ^ (r - 1)) / m) hle_slice hmul_b w
      have hdiff_eq : (ssrwPos (idx (j + 1)) w : ℝ) - (ssrwPos (idx j) w : ℝ) =
          (ssrwPos ((j + 1) * (kr - R ^ (r - 1)) / m) (ssrwSlice_st (R ^ (r - 1)) (kr - R ^ (r - 1)) hle_slice w) : ℝ) -
          (ssrwPos (j * (kr - R ^ (r - 1)) / m) (ssrwSlice_st (R ^ (r - 1)) (kr - R ^ (r - 1)) hle_slice w) : ℝ) := by
        dsimp only [idx]; rw [← hp1, ← hp2, Int.cast_sub, Int.cast_sub]; ring
      rw [hdiff_eq]; exact h1)
    (fun j hjm q hqlo hqhi => by
      have hmul_a : j * (kr - R ^ (r - 1)) / m ≤ kr - R ^ (r - 1) :=
        le_trans (Nat.div_le_div_right (Nat.mul_le_mul_right _ hjm.le)) (by rw [Nat.mul_div_cancel_left _ (by omega)])
      have hmul_b : (j + 1) * (kr - R ^ (r - 1)) / m ≤ kr - R ^ (r - 1) :=
        le_trans (Nat.div_le_div_right (Nat.mul_le_mul_right _ hjm)) (by rw [Nat.mul_div_cancel_left _ (by omega)])
      rw [ssrwWalk_finBitsExtend w (by dsimp only [idx] at hqhi; omega),
        ssrwWalk_finBitsExtend w (by dsimp only [idx]; omega)]
      have hq_ge_prev : R ^ (r - 1) ≤ q := le_trans (Nat.le_add_right _ _) hqlo
      have h1 := hhit.2 j hjm (q - R ^ (r - 1))
        (by dsimp only [idx, kr] at hqlo ⊢; omega) (by dsimp only [idx, kr] at hqhi ⊢; omega)
      have hp1 := ssrwPos_slice_st (N := N) (a := R ^ (r - 1)) (d := kr - R ^ (r - 1))
        (k := j * (kr - R ^ (r - 1)) / m) hle_slice hmul_a w
      have hpq := ssrwPos_slice_st (N := N) (a := R ^ (r - 1)) (d := kr - R ^ (r - 1))
        (k := q - R ^ (r - 1)) hle_slice (by dsimp only [idx] at hqhi; omega) w
      have hpq' : ssrwPos q w - ssrwPos (R ^ (r - 1)) w =
          ssrwPos (q - R ^ (r - 1)) (ssrwSlice_st (R ^ (r - 1)) (kr - R ^ (r - 1)) hle_slice w) := by
        simpa only [Nat.add_sub_of_le hq_ge_prev] using hpq
      have hdiff_eq : (ssrwPos q w : ℝ) - (ssrwPos (idx j) w : ℝ) =
          (ssrwPos (q - R ^ (r - 1)) (ssrwSlice_st (R ^ (r - 1)) (kr - R ^ (r - 1)) hle_slice w) : ℝ) -
          (ssrwPos (j * (kr - R ^ (r - 1)) / m) (ssrwSlice_st (R ^ (r - 1)) (kr - R ^ (r - 1)) hle_slice w) : ℝ) := by
        dsimp only [idx]; rw [← hp1, ← hpq', Int.cast_sub, Int.cast_sub]; ring
      rw [hdiff_eq]; exact h1)
  intro t ht
  unfold ssrwStrassenPath ssrwLinInterp
  have hcl := hclose t ht
  linarith only [hcl, hη_eq, h3_rtm, h1_rtkr, hε₀_le, hε₀_pos]

/-- **Theorem 2.2 (`ssrw_strassen_lower_quant`) — Quantitative SSRW Full Cluster-Set Density**:
for EVERY `g ∈ K_Strassen`, EVERY `ε > 0`, and EVERY `γ > 0`, there exists `H₀ ≥ 16` such that
for ALL `H ≥ H₀` and ALL `N` with `4 * Real.log (H : ℝ) ≤ Real.log (N : ℝ)`, with `ssrwProb N` at
least `1 - γ`, there exists `k ∈ [H, N]` whose rescaled path `ssrwStrassenPath w k` lies within
uniform `sup_{t ∈ [0, 1]}` distance `ε` of `g`! -/
theorem ssrw_strassen_lower_quant {g : ℝ → ℝ} (hg : InStrassenBall g) {ε γ : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) :
    ∃ H₀ : ℕ, 16 ≤ H₀ ∧ ∀ {H N : ℕ}, H₀ ≤ H → 4 * Real.log (H : ℝ) ≤ Real.log (N : ℝ) →
      1 - γ ≤ ssrwProb N (fun w =>
        ∃ k ∈ Finset.Icc H N,
          ∀ t ∈ Set.Icc (0 : ℝ) 1, |ssrwStrassenPath (finBitsExtend w) k t - g t| ≤ ε) := by
  set ε₀ : ℝ := min ε 1
  have hε₀_pos : 0 < ε₀ := lt_min hε one_pos
  have hε₀_le1 : ε₀ ≤ 1 := min_le_right ε 1
  have hε₀_le : ε₀ ≤ ε := min_le_left ε 1
  set η : ℝ := ε₀ / 16
  have hη0 : 0 < η := by positivity
  have hη16 : η ≤ 1 / 16 := by dsimp only [η]; linarith only [hε₀_le1]
  set m : ℕ := ⌈20000 / ε₀ ^ 2⌉₊ + 16
  have hm1 : 1 ≤ m := by dsimp only [m]; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ge : 20000 / ε₀ ^ 2 ≤ (m : ℝ) := by
    have h1 := Nat.le_ceil (20000 / ε₀ ^ 2); dsimp only [m]; push_cast; linarith only [h1]
  have h3_rtm : 3 / Real.sqrt (m : ℝ) ≤ ε₀ / 8 := by
    have hsq : (24 / ε₀) ^ 2 ≤ (m : ℝ) := by
      rw [show (24 / ε₀) ^ 2 = 576 / ε₀ ^ 2 by ring]
      have h1 : (576 : ℝ) / ε₀ ^ 2 ≤ 20000 / ε₀ ^ 2 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith only [h1, hm_ge]
    have hrt : 24 / ε₀ ≤ Real.sqrt (m : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 24 / ε₀)]; exact Real.sqrt_le_sqrt hsq
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hm_pos)]
    have hmul := mul_le_mul_of_nonneg_left hrt (by positivity : (0 : ℝ) ≤ ε₀ / 8)
    have hsimp : ε₀ / 8 * (24 / ε₀) = 3 := by field_simp [hε₀_pos.ne']; ring
    linarith only [hmul, hsimp]
  set R : ℕ := max (4 * m + 16) (⌈64 / η⌉₊ + 16)
  have hR_ge_4m : 4 * m + 16 ≤ R := le_max_left _ _
  have hR_ge_64 : ⌈64 / η⌉₊ + 16 ≤ R := le_max_right _ _
  have hR_ge80 : 80 ≤ R := by omega
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have hR64 : 64 / η ≤ (R : ℝ) := by
    have h1 := Nat.le_ceil (64 / η)
    have h2 : (⌈64 / η⌉₊ : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr (by omega)
    linarith only [h1, h2]
  set S_req : ℝ := max (128 * (m : ℝ) / (ε₀ * η)) (64 * (m : ℝ) / η) + 16
  have hS_left : 128 * (m : ℝ) / (ε₀ * η) ≤ S_req := by
    dsimp only [S_req]; linarith [le_max_left (128 * (m : ℝ) / (ε₀ * η)) (64 * (m : ℝ) / η)]
  have hS_right : 64 * (m : ℝ) / η ≤ S_req := by
    dsimp only [S_req]; linarith [le_max_right (128 * (m : ℝ) / (ε₀ * η)) (64 * (m : ℝ) / η)]
  have hS16 : 16 ≤ S_req := by
    dsimp only [S_req]; linarith [show 0 ≤ max (128 * (m : ℝ) / (ε₀ * η)) (64 * (m : ℝ) / η) by positivity]
  have hR_le_2S : (R : ℝ) ≤ 2 * S_req := by
    have h64m : 64 * (m : ℝ) ≤ 64 * (m : ℝ) / η := by rw [le_div_iff₀ hη0]; nlinarith only [hm_pos, hη16]
    have h1 : ((4 * m + 16 : ℕ) : ℝ) ≤ 2 * S_req := by push_cast; linarith only [hS_right, h64m, hS16, hm_pos]
    have h2 : ((⌈64 / η⌉₊ + 16 : ℕ) : ℝ) ≤ 2 * S_req := by
      have hceil : (⌈64 / η⌉₊ : ℝ) ≤ 64 / η + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have hm1R : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
      have h64 : 64 / η ≤ 64 * (m : ℝ) / η := div_le_div_of_nonneg_right (by nlinarith only [hm1R]) hη0.le
      have hS64 : 64 ≤ S_req := by
        have : 64 ≤ 64 * (m : ℝ) / η := by nlinarith only [h64m, hm1R]
        linarith only [this, hS_right]
      push_cast; linarith only [hS_right, hceil, h64, hS64]
    have hRmax : (R : ℝ) = max ((4 * m + 16 : ℕ) : ℝ) ((⌈64 / η⌉₊ + 16 : ℕ) : ℝ) := by
      dsimp only [R]; rw [Nat.cast_max]
    rw [hRmax]; exact max_le h1 h2
  set c_hit : ℝ := (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ m * (Real.log (R : ℝ)) ^ (-(1 - η))
  have hchit_pos : 0 < c_hit := by
    dsimp only [c_hit]; exact mul_pos (mul_pos (by norm_num) (by positivity)) (Real.rpow_pos_of_pos hlogR_pos _)
  set B_osc : ℝ := 12 * (m : ℝ) / ((3 / 4 : ℝ) ^ m) + 4
  set r_osc : ℕ := ⌈B_osc / Real.log (R : ℝ)⌉₊ + 4
  set r_pref : ℕ := ⌈12 / (γ * Real.log (R : ℝ) ^ 4)⌉₊ + 4
  set r_exp : ℕ := ⌈(4 * (Real.log (2 / γ) + 1) / c_hit) ^ (1 / η)⌉₊ + 4
  set r_size : ℕ := ⌈Real.exp (S_req ^ 2) / Real.log (R : ℝ)⌉₊ + 8
  set r_min : ℕ := max (max r_osc r_pref) (max r_exp r_size)
  have hrmin_ge8 : 8 ≤ r_min := by
    have : r_size ≤ r_min := le_trans (le_max_right _ _) (le_max_right _ _)
    dsimp only [r_size] at this; omega
  set H₀ : ℕ := R ^ (r_min + 2) + 16
  refine ⟨H₀, by dsimp only [H₀]; omega, fun {H N} hH hHN_log => ?_⟩
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hH_gt1 : 1 < (H : ℝ) := Nat.one_lt_cast.mpr (by omega)
  have hN_ge_H : H ≤ N := by
    have hlogH_pos : 0 < Real.log (H : ℝ) := Real.log_pos hH_gt1
    have hlog_le : Real.log (H : ℝ) ≤ Real.log (N : ℝ) := by linarith only [hHN_log, hlogH_pos]
    by_contra hlt; push Not at hlt
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · simp only [Nat.cast_zero, Real.log_zero] at hlog_le; linarith only [hlog_le, hlogH_pos]
    · linarith only [Real.log_lt_log (Nat.cast_pos.mpr hNpos) (Nat.cast_lt.mpr hlt), hlog_le]
  set r₀ : ℕ := ⌈Real.log (H : ℝ) / Real.log (R : ℝ)⌉₊ + 1
  set r₁ : ℕ := ⌊Real.log (N : ℝ) / Real.log (R : ℝ)⌋₊
  have hr0_ge : r_min + 2 ≤ r₀ := by
    have hpow : (R : ℝ) ^ (r_min + 2) ≤ (H : ℝ) := by
      exact_mod_cast le_trans (by dsimp only [H₀]; omega : R ^ (r_min + 2) ≤ H₀) hH
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    have hdiv : ((r_min + 2 : ℕ) : ℝ) ≤ Real.log (H : ℝ) / Real.log (R : ℝ) :=
      (le_div_iff₀ hlogR_pos).mpr hlog
    have hceil : (r_min + 2 : ℕ) ≤ ⌈Real.log (H : ℝ) / Real.log (R : ℝ)⌉₊ := by
      exact_mod_cast le_trans hdiv (Nat.le_ceil _)
    dsimp only [r₀]; omega
  have hR_r0_ge_H : H ≤ R ^ r₀ := by
    have h1 : Real.log (H : ℝ) ≤ (r₀ : ℝ) * Real.log (R : ℝ) := by
      have hfl := Nat.le_ceil (Real.log (H : ℝ) / Real.log (R : ℝ))
      have hle : Real.log (H : ℝ) / Real.log (R : ℝ) ≤ (r₀ : ℝ) := by dsimp only [r₀]; push_cast; linarith only [hfl]
      exact (div_le_iff₀ hlogR_pos).mp hle
    have h2 : (H : ℝ) ≤ (R : ℝ) ^ r₀ := by
      calc (H : ℝ) = Real.exp (Real.log (H : ℝ)) := (Real.exp_log hH_pos).symm
        _ ≤ Real.exp ((r₀ : ℝ) * Real.log (R : ℝ)) := Real.exp_le_exp.mpr h1
        _ = (R : ℝ) ^ r₀ := by rw [Real.exp_nat_mul, Real.exp_log hR_pos]
    exact_mod_cast h2
  have hR_r1_le_N : R ^ r₁ ≤ N := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
    have h1 : (r₁ : ℝ) * Real.log (R : ℝ) ≤ Real.log (N : ℝ) := by
      have hfl := Nat.floor_le (div_nonneg (Real.log_nonneg hN1) hlogR_pos.le)
      exact (le_div_iff₀ hlogR_pos).mp hfl
    have h2 : (R : ℝ) ^ r₁ ≤ (N : ℝ) := by
      calc (R : ℝ) ^ r₁ = Real.exp ((r₁ : ℝ) * Real.log (R : ℝ)) := by rw [Real.exp_nat_mul, Real.exp_log hR_pos]
        _ ≤ Real.exp (Real.log (N : ℝ)) := Real.exp_le_exp.mpr h1
        _ = (N : ℝ) := Real.exp_log hN_pos
    exact_mod_cast h2
  have hr1_ge_2r0 : 2 * r₀ ≤ r₁ := by
    have hdiv : 4 * (Real.log (H : ℝ) / Real.log (R : ℝ)) ≤ Real.log (N : ℝ) / Real.log (R : ℝ) := by
      rw [show 4 * (Real.log (H : ℝ) / Real.log (R : ℝ)) = (4 * Real.log (H : ℝ)) / Real.log (R : ℝ) by ring]
      exact div_le_div_of_nonneg_right hHN_log hlogR_pos.le
    have hr0_ub : (r₀ : ℝ) ≤ Real.log (H : ℝ) / Real.log (R : ℝ) + 2 := by
      have hceil := Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hH_gt1.le) hlogR_pos.le)
      dsimp only [r₀]; push_cast; linarith only [hceil]
    have hr1_lb : Real.log (N : ℝ) / Real.log (R : ℝ) - 1 < (r₁ : ℝ) := by
      dsimp only [r₁]; linarith only [Nat.lt_floor_add_one (Real.log (N : ℝ) / Real.log (R : ℝ))]
    have hr0_ge8 : (8 : ℝ) ≤ (r₀ : ℝ) :=
      Nat.cast_le.mpr (le_trans hrmin_ge8 (le_trans (Nat.le_add_right r_min 2) hr0_ge))
    exact_mod_cast (show 2 * (r₀ : ℝ) ≤ (r₁ : ℝ) by linarith only [hdiv, hr0_ub, hr1_lb, hr0_ge8])
  -- Independent miss bound across `r ∈ [r₀, r₁)`.
  set K := r₁ - r₀
  let ckpt : ℕ → ℕ := fun s => R ^ (r₀ - 1 + s)
  have hckpt_mono : ∀ s < K, ckpt s ≤ ckpt (s + 1) := fun s _ => Nat.pow_le_pow_right (by omega) (by omega)
  have hckpt_leN : ckpt K ≤ N := by
    dsimp only [ckpt, K]; rw [show r₀ - 1 + (r₁ - r₀) = r₁ - 1 by omega]
    exact le_trans (Nat.pow_le_pow_right (by omega) (Nat.sub_le r₁ 1)) hR_r1_le_N
  let missE : (s : ℕ) → (Fin (ckpt (s + 1) - ckpt s) → Bool) → Prop := fun s u =>
    ¬ ssrwHitSlice_st g m R ε₀ η (r₀ + s) (fun i => u ⟨i.val, by
      dsimp only [ckpt]
      rw [show r₀ - 1 + (s + 1) = r₀ + s by omega, show r₀ - 1 + s = r₀ + s - 1 by omega]; exact i.isLt⟩)
  have hmiss_prob : ssrwProb N (fun w => ∀ (s : ℕ) (hs : s < K),
        missE s (ssrwSlice_st (ckpt s) (ckpt (s + 1) - ckpt s) (by
          have h1 := mono_le_of_step_st hckpt_mono (a := s + 1) (b := K) hs le_rfl
          have h2 := hckpt_mono s hs; omega) w)) ≤ γ / 2 := by
    rw [ssrwProb_blocks_all_st K ckpt hckpt_mono hckpt_leN missE]
    have hfac : ∀ s ∈ Finset.range K,
        ssrwProb (ckpt (s + 1) - ckpt s) (missE s) ≤ Real.exp (-(c_hit * ((r₀ + s : ℕ) : ℝ) ^ (-(1 - η)))) := by
      intro s _
      have hlen_eq : ckpt (s + 1) - ckpt s = R ^ (r₀ + s) - R ^ (r₀ + s - 1) := by
        dsimp only [ckpt]; rw [show r₀ - 1 + (s + 1) = r₀ + s by omega, show r₀ - 1 + s = r₀ + s - 1 by omega]
      have hprob_eq : ssrwProb (ckpt (s + 1) - ckpt s) (missE s) =
          1 - ssrwProb (R ^ (r₀ + s) - R ^ (r₀ + s - 1)) (ssrwHitSlice_st g m R ε₀ η (r₀ + s)) := by
        rw [← ssrwProb_compl (R ^ (r₀ + s) - R ^ (r₀ + s - 1)) (ssrwHitSlice_st g m R ε₀ η (r₀ + s))]
        unfold ssrwProb
        congr 1
        · congr 1
          refine Finset.card_bij (fun u _ => fun i => u ⟨i.val, by rw [hlen_eq]; exact i.isLt⟩) ?_ ?_ ?_
          · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hu
          · intro u₁ _ u₂ _ heq; funext i
            simpa using congrFun heq ⟨i.val, by rw [← hlen_eq]; exact i.isLt⟩
          · intro v hv
            exact ⟨fun i => v ⟨i.val, by rw [← hlen_eq]; exact i.isLt⟩,
              by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact hv, rfl⟩
        · rw [hlen_eq]
      rw [hprob_eq]
      have hrs_ge : r_min ≤ r₀ + s := by omega
      have hll_r : S_req ^ 2 ≤ Real.log (Real.log (((R ^ (r₀ + s) : ℕ) : ℝ))) := by
        have hrs : r_size ≤ r₀ + s := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hrs_ge
        have h1 : Real.exp (S_req ^ 2) / Real.log (R : ℝ) ≤ ((r₀ + s : ℕ) : ℝ) := by
          have hfl := Nat.le_ceil (Real.exp (S_req ^ 2) / Real.log (R : ℝ))
          have h2 : (⌈Real.exp (S_req ^ 2) / Real.log (R : ℝ)⌉₊ : ℝ) ≤ ((r₀ + s : ℕ) : ℝ) :=
            Nat.cast_le.mpr (by omega)
          linarith only [hfl, h2]
        have h2 : Real.exp (S_req ^ 2) ≤ Real.log (((R ^ (r₀ + s) : ℕ) : ℝ)) := by
          rw [Nat.cast_pow, Real.log_pow]; exact (div_le_iff₀ hlogR_pos).mp h1
        have h3 := Real.log_le_log (Real.exp_pos _) h2
        rwa [Real.log_exp] at h3
      have hosc_r : B_osc ≤ Real.log (((R ^ (r₀ + s) : ℕ) : ℝ)) := by
        have hro : r_osc ≤ r₀ + s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hrs_ge
        have h1 : B_osc / Real.log (R : ℝ) ≤ ((r₀ + s : ℕ) : ℝ) := by
          have hfl := Nat.le_ceil (B_osc / Real.log (R : ℝ))
          have h2 : (⌈B_osc / Real.log (R : ℝ)⌉₊ : ℝ) ≤ ((r₀ + s : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          linarith only [hfl, h2]
        rw [Nat.cast_pow, Real.log_pow]; exact (div_le_iff₀ hlogR_pos).mp h1
      have hhit := ssrw_lower_hitSlice_ge_st hg hm1 hR_ge80 (by omega) hε₀_pos hε₀_le1 hη0 hη16
        hm_ge hR64 hS_left hS_right hS16 hR_le_2S hll_r hosc_r
      have hexp := Real.add_one_le_exp (-(c_hit * ((r₀ + s : ℕ) : ℝ) ^ (-(1 - η))))
      dsimp only [c_hit] at hexp ⊢
      linarith only [hhit, hexp]
    calc ∏ s ∈ Finset.range K, ssrwProb (ckpt (s + 1) - ckpt s) (missE s)
        ≤ ∏ s ∈ Finset.range K, Real.exp (-(c_hit * ((r₀ + s : ℕ) : ℝ) ^ (-(1 - η)))) :=
          finset_prod_le_prod_st (Finset.range K) _ _ (fun _ _ => ssrwProb_nonneg _ _) hfac
      _ = Real.exp (-∑ s ∈ Finset.range K, c_hit * ((r₀ + s : ℕ) : ℝ) ^ (-(1 - η))) := by
          rw [← Real.exp_sum, Finset.sum_neg_distrib]
      _ ≤ γ / 2 := by
          have hr1_pos : (0 : ℝ) < (r₁ : ℝ) := Nat.cast_pos.mpr (by omega)
          have hsum_ge : (c_hit / 2) * (r₁ : ℝ) ^ η ≤
              ∑ s ∈ Finset.range K, c_hit * ((r₀ + s : ℕ) : ℝ) ^ (-(1 - η)) := by
            have hterm : ∀ s ∈ Finset.range K,
                c_hit * (r₁ : ℝ) ^ (-(1 - η)) ≤ c_hit * ((r₀ + s : ℕ) : ℝ) ^ (-(1 - η)) := by
              intro s hs
              have hlt : r₀ + s < r₁ := by have := Finset.mem_range.mp hs; dsimp only [K] at this; omega
              refine mul_le_mul_of_nonneg_left ?_ hchit_pos.le
              have hrs_pos : (0 : ℝ) < ((r₀ + s : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
              rw [Real.rpow_neg hr1_pos.le, Real.rpow_neg hrs_pos.le]
              exact inv_anti₀ (Real.rpow_pos_of_pos hrs_pos _)
                (Real.rpow_le_rpow hrs_pos.le (Nat.cast_le.mpr hlt.le) (by linarith only [hη16]))
            have h1 := Finset.sum_le_sum hterm
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
            have hK_ge : (r₁ : ℝ) / 2 ≤ (K : ℝ) := by
              have : (r₁ : ℝ) ≤ 2 * (K : ℝ) := by dsimp only [K]; exact_mod_cast (show r₁ ≤ 2 * (r₁ - r₀) by omega)
              linarith only [this]
            have h2 : (r₁ : ℝ) / 2 * (c_hit * (r₁ : ℝ) ^ (-(1 - η))) = (c_hit / 2) * (r₁ : ℝ) ^ η := by
              have hrpow : (r₁ : ℝ) * (r₁ : ℝ) ^ (-(1 - η)) = (r₁ : ℝ) ^ η := by
                conv_lhs => arg 1; rw [← Real.rpow_one (r₁ : ℝ)]
                rw [← Real.rpow_add hr1_pos]; congr 1; ring
              calc (r₁ : ℝ) / 2 * (c_hit * (r₁ : ℝ) ^ (-(1 - η)))
                  = (c_hit / 2) * ((r₁ : ℝ) * (r₁ : ℝ) ^ (-(1 - η))) := by ring
                _ = (c_hit / 2) * (r₁ : ℝ) ^ η := by rw [hrpow]
            have h3 := mul_le_mul_of_nonneg_right hK_ge (show (0 : ℝ) ≤ c_hit * (r₁ : ℝ) ^ (-(1 - η)) by positivity)
            linarith only [h1, h2, h3]
          have hbig : Real.log (2 / γ) ≤ (c_hit / 2) * (r₁ : ℝ) ^ η := by
            have hr1_ge : r_exp ≤ r₁ := by
              have : r_exp ≤ r_min := le_trans (le_max_left _ _) (le_max_right _ _); omega
            have h1 : (4 * (Real.log (2 / γ) + 1) / c_hit) ^ (1 / η) ≤ (r₁ : ℝ) := by
              have hfl := Nat.le_ceil ((4 * (Real.log (2 / γ) + 1) / c_hit) ^ (1 / η))
              have h2 : (⌈(4 * (Real.log (2 / γ) + 1) / c_hit) ^ (1 / η)⌉₊ : ℝ) ≤ (r₁ : ℝ) := Nat.cast_le.mpr (by omega)
              linarith only [hfl, h2]
            by_cases hlog_pos : 0 ≤ Real.log (2 / γ) + 1
            · have h2 := Real.rpow_le_rpow (by positivity) h1 hη0.le
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hη0.ne', Real.rpow_one] at h2
              have h3 := (div_le_iff₀ hchit_pos).mp h2
              linarith only [h3, hlog_pos]
            · push Not at hlog_pos
              linarith only [hlog_pos, show (0 : ℝ) ≤ (c_hit / 2) * (r₁ : ℝ) ^ η by positivity]
          calc Real.exp (-∑ s ∈ Finset.range K, c_hit * ((r₀ + s : ℕ) : ℝ) ^ (-(1 - η)))
              ≤ Real.exp (-(Real.log (2 / γ))) := Real.exp_le_exp.mpr (by linarith only [hsum_ge, hbig])
            _ = γ / 2 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  -- Prefix failure union bound across `r ∈ Ico r₀ r₁` (`≤ γ / 2`).
  let prefBad : ℕ → (Fin N → Bool) → Prop := fun r w =>
    ∃ q ≤ R ^ (r - 1), (ε₀ / 8) * ssrwStrassenScale (R ^ r) < |(ssrwPos q w : ℝ)|
  have hpref_prob : ssrwProb N (fun w => ∃ r ∈ Finset.Ico r₀ r₁, prefBad r w) ≤ γ / 2 := by
    have hsingle : ∀ r ∈ Finset.Ico r₀ r₁, ssrwProb N (prefBad r) ≤
        6 * (Real.log (R : ℝ)) ^ (-(4 : ℝ)) * (r : ℝ) ^ (-(4 : ℝ)) := by
      intro r hr
      have hr_lo : r₀ ≤ r := (Finset.mem_Ico.mp hr).1
      have hr_hi : r < r₁ := (Finset.mem_Ico.mp hr).2
      have hkr16 : 16 ≤ R ^ r := by
        have h1 : 80 ^ 1 ≤ R ^ r := le_trans (Nat.pow_le_pow_right (by norm_num) (show 1 ≤ r by omega))
          (Nat.pow_le_pow_left hR_ge80 r)
        omega
      have hkprev_pos : 1 ≤ R ^ (r - 1) := Nat.one_le_pow _ _ (by omega)
      have hkprev_leN : R ^ (r - 1) ≤ N := le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hR_r1_le_N
      have hle1 : ssrwProb N (prefBad r) ≤
          ssrwProb (R ^ (r - 1)) (fun u => ∃ q ≤ R ^ (r - 1),
            (ε₀ / 8) * ssrwStrassenScale (R ^ r) ≤ |(ssrwPos q u : ℝ)|) := by
        have hs := ssrwProb_slice_eq_st (N := N) (a := 0) (d := R ^ (r - 1)) (by omega)
          (fun u => ∃ q ≤ R ^ (r - 1), (ε₀ / 8) * ssrwStrassenScale (R ^ r) ≤ |(ssrwPos q u : ℝ)|)
        rw [← hs]
        refine ssrwProb_mono N fun w hw => ?_
        rcases hw with ⟨q, hq, hgt⟩
        refine ⟨q, hq, ?_⟩
        have hp := ssrwPos_slice_st (N := N) (a := 0) (d := R ^ (r - 1)) (k := q) (by omega) hq w
        simp only [zero_add, ssrwPos_zero, sub_zero] at hp
        rw [← hp]; exact hgt.le
      have hosc := ssrwProb_max_osc_le_st hkprev_pos (Λ := (ε₀ / 8) * ssrwStrassenScale (R ^ r))
        (mul_nonneg (by positivity) (ssrwStrassenScale_pos_st hkr16).le)
      have hexp : -(((ε₀ / 8) * ssrwStrassenScale (R ^ r)) ^ 2 / (18 * ((R ^ (r - 1) : ℕ) : ℝ))) ≤
          -(4 * Real.log (Real.log ((R ^ r : ℕ) : ℝ))) := by
        refine neg_le_neg ?_
        have hsc_sq : ssrwStrassenScale (R ^ r) ^ 2 =
            2 * ((R ^ r : ℕ) : ℝ) * Real.log (Real.log ((R ^ r : ℕ) : ℝ)) := by
          unfold ssrwStrassenScale
          exact Real.sq_sqrt (mul_nonneg (by positivity) (log_log_pos_of_ge_16_st hkr16).le)
        have hkr_eq : ((R ^ r : ℕ) : ℝ) = (R : ℝ) * ((R ^ (r - 1) : ℕ) : ℝ) := by
          exact_mod_cast (show R ^ r = R * R ^ (r - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)])
        have hnn : 0 ≤ ((R ^ (r - 1) : ℕ) : ℝ) * Real.log (Real.log ((R ^ r : ℕ) : ℝ)) :=
          mul_nonneg (Nat.cast_nonneg _) (log_log_pos_of_ge_16_st hkr16).le
        rw [mul_pow, hsc_sq, hkr_eq, le_div_iff₀ (by positivity)]
        rw [hkr_eq] at hnn
        have hR_huge : 72 ≤ (ε₀ / 8) ^ 2 * 2 * (R : ℝ) := by
          have h1 : 4 * (m : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show 4 * m ≤ R by omega)
          have h2 : 20000 ≤ (m : ℝ) * ε₀ ^ 2 := (div_le_iff₀ (by positivity)).mp hm_ge
          have h3 : (ε₀ / 8) ^ 2 * 2 * (R : ℝ) ≥ ((m : ℝ) * ε₀ ^ 2) / 8 := by
            have : (ε₀ / 8) ^ 2 * 2 * (4 * (m : ℝ)) = ((m : ℝ) * ε₀ ^ 2) / 8 := by ring
            nlinarith only [h1, this, sq_nonneg (ε₀ / 8)]
          linarith only [h2, h3]
        nlinarith only [hR_huge, hnn]
      have hlogkr_pos : 0 < Real.log ((R ^ r : ℕ) : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
      have hrpow : Real.exp (-(4 * Real.log (Real.log ((R ^ r : ℕ) : ℝ)))) =
          (Real.log (R : ℝ)) ^ (-(4 : ℝ)) * (r : ℝ) ^ (-(4 : ℝ)) := by
        rw [show -(4 * Real.log (Real.log ((R ^ r : ℕ) : ℝ))) =
          Real.log (Real.log ((R ^ r : ℕ) : ℝ)) * (-(4 : ℝ)) by ring,
          ← Real.rpow_def_of_pos hlogkr_pos, Nat.cast_pow, Real.log_pow,
          Real.mul_rpow (Nat.cast_nonneg r) hlogR_pos.le, mul_comm]
      exact le_trans hle1 (le_trans hosc (by
        calc 6 * Real.exp _ ≤ 6 * Real.exp (-(4 * Real.log (Real.log ((R ^ r : ℕ) : ℝ)))) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)
          _ = 6 * (Real.log (R : ℝ)) ^ (-(4 : ℝ)) * (r : ℝ) ^ (-(4 : ℝ)) := by rw [hrpow]; ring))
    calc ssrwProb N (fun w => ∃ r ∈ Finset.Ico r₀ r₁, prefBad r w)
        ≤ ∑ r ∈ Finset.Ico r₀ r₁, ssrwProb N (prefBad r) := ssrwProb_union_finset_le_st N (Finset.Ico r₀ r₁) prefBad
      _ ≤ ∑ r ∈ Finset.Ico r₀ r₁, 6 * (Real.log (R : ℝ)) ^ (-(4 : ℝ)) * (r : ℝ) ^ (-(4 : ℝ)) := Finset.sum_le_sum hsingle
      _ = 6 * (Real.log (R : ℝ)) ^ (-(4 : ℝ)) * ∑ r ∈ Finset.Ico r₀ r₁, (r : ℝ) ^ (-(1 + 3 : ℝ)) := by
          rw [← Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun r _ => by norm_num
      _ ≤ 6 * (Real.log (R : ℝ)) ^ (-(4 : ℝ)) * (((r₀ : ℝ) - 1) ^ (-(3 : ℝ)) / 3) :=
          mul_le_mul_of_nonneg_left (sum_rpow_neg_one_add_le_st (by norm_num) (by omega)) (by positivity)
      _ ≤ γ / 2 := by
          have hr0_ge_pref : r_pref ≤ r₀ := by
            have : r_pref ≤ r_min := le_trans (le_max_right _ _) (le_max_left _ _); omega
          have hbase_ge1 : (1 : ℝ) ≤ (r₀ : ℝ) - 1 := by
            have : (8 : ℝ) ≤ (r₀ : ℝ) :=
              Nat.cast_le.mpr (le_trans hrmin_ge8 (le_trans (Nat.le_add_right r_min 2) hr0_ge))
            linarith only [this]
          have hpow3 : ((r₀ : ℝ) - 1) ^ (-(3 : ℝ)) ≤ ((r₀ : ℝ) - 1)⁻¹ := by
            rw [Real.rpow_neg (by linarith only [hbase_ge1])]
            refine inv_anti₀ (by linarith only [hbase_ge1]) ?_
            have h := Real.rpow_le_rpow_of_exponent_le hbase_ge1 (show (1 : ℝ) ≤ 3 by norm_num)
            rwa [Real.rpow_one] at h
          have hbase_ge : 12 / (γ * Real.log (R : ℝ) ^ 4) ≤ (r₀ : ℝ) - 1 := by
            have hfl := Nat.le_ceil (12 / (γ * Real.log (R : ℝ) ^ 4))
            have h2 : (⌈12 / (γ * Real.log (R : ℝ) ^ 4)⌉₊ : ℝ) + 4 ≤ (r₀ : ℝ) := by
              dsimp only [r_pref] at hr0_ge_pref; exact_mod_cast hr0_ge_pref
            linarith only [hfl, h2]
          have hinv : ((r₀ : ℝ) - 1)⁻¹ ≤ γ * Real.log (R : ℝ) ^ 4 / 12 := by
            rw [inv_le_comm₀ (by linarith only [hbase_ge1]) (by positivity), inv_div]; exact hbase_ge
          have hrpow4 : (Real.log (R : ℝ)) ^ (-(4 : ℝ)) = (Real.log (R : ℝ) ^ 4)⁻¹ := by
            rw [Real.rpow_neg hlogR_pos.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          rw [hrpow4]
          have h1 : 6 * (Real.log (R : ℝ) ^ 4)⁻¹ * (((r₀ : ℝ) - 1) ^ (-(3 : ℝ)) / 3) ≤
              6 * (Real.log (R : ℝ) ^ 4)⁻¹ * ((γ * Real.log (R : ℝ) ^ 4 / 12) / 3) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_trans hpow3 hinv) (by norm_num)) (by positivity)
          have h2 : 6 * (Real.log (R : ℝ) ^ 4)⁻¹ * ((γ * Real.log (R : ℝ) ^ 4 / 12) / 3) = γ / 6 := by
            field_simp [hlogR_pos.ne']; ring
          linarith only [h1, h2, hγ]
  have hdet : ∀ w : Fin N → Bool,
      ¬ ((∀ (s : ℕ) (hs : s < K), missE s (ssrwSlice_st (ckpt s) (ckpt (s + 1) - ckpt s) (by
            have h1 := mono_le_of_step_st hckpt_mono (a := s + 1) (b := K) hs le_rfl
            have h2 := hckpt_mono s hs; omega) w)) ∨
        (∃ r ∈ Finset.Ico r₀ r₁, prefBad r w)) →
      ∃ k ∈ Finset.Icc H N,
        ∀ t ∈ Set.Icc (0 : ℝ) 1, |ssrwStrassenPath (finBitsExtend w) k t - g t| ≤ ε := by
    intro w hgood
    push Not at hgood
    rcases hgood with ⟨⟨s, hs, hhit_s⟩, hno_pref⟩
    set r := r₀ + s
    have hr_mem : r ∈ Finset.Ico r₀ r₁ := by simp only [Finset.mem_Ico]; dsimp only [K] at hs; omega
    have hkr_mem : R ^ r ∈ Finset.Icc H N := by
      simp only [Finset.mem_Icc]
      exact ⟨le_trans hR_r0_ge_H (Nat.pow_le_pow_right (by omega) (by omega)),
        le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hR_r1_le_N⟩
    have hkr16 : 16 ≤ R ^ r := by
      have h1 : 80 ^ 1 ≤ R ^ r := le_trans (Nat.pow_le_pow_right (by norm_num) (show 1 ≤ r by omega))
        (Nat.pow_le_pow_left hR_ge80 r)
      omega
    have hhit : ssrwHitSlice_st g m R ε₀ η r (ssrwSlice_st (R ^ (r - 1)) (R ^ r - R ^ (r - 1))
        (by have : R ^ (r - 1) ≤ R ^ r := Nat.pow_le_pow_right (by omega) (Nat.sub_le r 1)
            have := (Finset.mem_Icc.mp hkr_mem).2; omega) w) := by
      dsimp only [missE] at hhit_s; push Not at hhit_s
      convert hhit_s using 1
      have hpow_eq : R ^ (r₀ - 1 + s) = R ^ (r - 1) := by congr 1; dsimp only [r]; omega
      funext i; simp only [ssrwSlice_st, ckpt]; congr 1; ext; dsimp; omega
    have hpref : ∀ q ≤ R ^ (r - 1), |(ssrwPos q w : ℝ)| / ssrwStrassenScale (R ^ r) ≤ ε₀ / 8 := by
      intro q hq
      rw [div_le_iff₀ (ssrwStrassenScale_pos_st hkr16)]
      have hnp := hno_pref r hr_mem; dsimp only [prefBad] at hnp; push Not at hnp
      exact hnp q hq
    exact ⟨R ^ r, hkr_mem, ssrw_lower_det_step_st hg w hm1 hR_ge_4m (by omega)
      (Finset.mem_Icc.mp hkr_mem).2 hε₀_pos hε₀_le hη0 rfl hη16 hm_ge h3_rtm hhit hpref⟩
  have hunion := ssrwProb_union_le N
    (fun w => ∀ (s : ℕ) (hs : s < K), missE s (ssrwSlice_st (ckpt s) (ckpt (s + 1) - ckpt s) (by
      have h1 := mono_le_of_step_st hckpt_mono (a := s + 1) (b := K) hs le_rfl
      have h2 := hckpt_mono s hs; omega) w))
    (fun w => ∃ r ∈ Finset.Ico r₀ r₁, prefBad r w)
  have hcompl := ssrwProb_compl N
    (fun w => (∀ (s : ℕ) (hs : s < K), missE s (ssrwSlice_st (ckpt s) (ckpt (s + 1) - ckpt s) (by
      have h1 := mono_le_of_step_st hckpt_mono (a := s + 1) (b := K) hs le_rfl
      have h2 := hckpt_mono s hs; omega) w)) ∨
      (∃ r ∈ Finset.Ico r₀ r₁, prefBad r w))
  have hmono := ssrwProb_mono N hdet
  linarith only [hunion, hmiss_prob, hpref_prob, hcompl, hmono]

/-- **Theorem 2.3 (`ssrw_strassen_lower`) — SSRW Functional Strassen LIL (Full Cluster-Set Density)**:
for EVERY `g ∈ K_Strassen`, EVERY `ε > 0`, and EVERY `γ > 0`, there exists `H₀ ≥ 16` such that
for EVERY `H ≥ H₀` there exists `N₀ ≥ H` such that for ALL `N ≥ N₀`, with `ssrwProb N` at least
`1 - γ`, there exists `k ∈ [H, N]` whose rescaled path `ssrwStrassenPath w k` is within `ε` of `g`
uniformly on `[0, 1]`! -/
theorem ssrw_strassen_lower {g : ℝ → ℝ} (hg : InStrassenBall g) {ε γ : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) :
    ∃ H₀ : ℕ, 16 ≤ H₀ ∧ ∀ {H : ℕ}, H₀ ≤ H → ∃ N₀ : ℕ, H ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N →
      1 - γ ≤ ssrwProb N (fun w =>
        ∃ k ∈ Finset.Icc H N,
          ∀ t ∈ Set.Icc (0 : ℝ) 1, |ssrwStrassenPath (finBitsExtend w) k t - g t| ≤ ε) := by
  obtain ⟨H₀, hH₀16, hquant⟩ := ssrw_strassen_lower_quant hg hε hγ
  refine ⟨H₀, hH₀16, fun {H} hH => ⟨H ^ 4, ?_, fun {N} hN => ?_⟩⟩
  · calc H = H ^ 1 := (pow_one H).symm
      _ ≤ H ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  · have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
    have h4 : 4 * Real.log (H : ℝ) ≤ Real.log (N : ℝ) := by
      have h1 : (H : ℝ) ^ 4 ≤ (N : ℝ) := by exact_mod_cast hN
      have h2 := Real.log_le_log (pow_pos hHpos 4) h1
      rw [Real.log_pow] at h2; push_cast at h2; exact h2
    exact hquant hH h4

/-- **Theorem 2.4 (`ssrw_strassen_functional_lil`) — Complete Two-Sided SSRW Strassen Functional LIL**:
combines Upper Cluster Inclusion into `K_Strassen` AND Full Cluster-Set Density of ANY `g ∈ K_Strassen`
simultaneously on `[H, N]` with probability `≥ 1 - γ`! -/
theorem ssrw_strassen_functional_lil {g : ℝ → ℝ} (hg : InStrassenBall g) {ε γ : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) :
    ∃ H₀ : ℕ, 16 ≤ H₀ ∧ ∀ {H N : ℕ}, H₀ ≤ H → 4 * Real.log (H : ℝ) ≤ Real.log (N : ℝ) →
      1 - γ ≤ ssrwProb N (fun w =>
        (∀ k ∈ Finset.Icc H N, ∃ h : ℝ → ℝ, InStrassenBall h ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1, |ssrwStrassenPath (finBitsExtend w) k t - h t| ≤ ε) ∧
        (∃ k ∈ Finset.Icc H N,
          ∀ t ∈ Set.Icc (0 : ℝ) 1, |ssrwStrassenPath (finBitsExtend w) k t - g t| ≤ ε)) := by
  obtain ⟨H₁, hH₁16, hup⟩ := ssrw_strassen_upper hε (show 0 < γ / 2 by positivity)
  obtain ⟨H₂, hH₂16, hlo⟩ := ssrw_strassen_lower_quant hg hε (show 0 < γ / 2 by positivity)
  refine ⟨max H₁ H₂, le_trans hH₁16 (le_max_left _ _), fun {H N} hH hHN => ?_⟩
  have hH1 : H₁ ≤ H := le_trans (le_max_left _ _) hH
  have hH2 : H₂ ≤ H := le_trans (le_max_right _ _) hH
  have hH16 : 16 ≤ H := le_trans hH₁16 hH1
  have hN_ge_H : H ≤ N := by
    have hlogH : 0 < Real.log (H : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
    have hle : Real.log (H : ℝ) ≤ Real.log (N : ℝ) := by linarith only [hHN, hlogH]
    by_contra hlt; push Not at hlt
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · simp only [Nat.cast_zero, Real.log_zero] at hle; linarith only [hle, hlogH]
    · linarith only [Real.log_lt_log (Nat.cast_pos.mpr hNpos) (Nat.cast_lt.mpr hlt), hle]
  have h1 := hup hH1 hN_ge_H
  have h2 := hlo hH2 hHN
  set P : (Fin N → Bool) → Prop := fun w =>
    ∀ k ∈ Finset.Icc H N, ∃ h : ℝ → ℝ, InStrassenBall h ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, |ssrwStrassenPath (finBitsExtend w) k t - h t| ≤ ε
  set Q : (Fin N → Bool) → Prop := fun w =>
    ∃ k ∈ Finset.Icc H N, ∀ t ∈ Set.Icc (0 : ℝ) 1, |ssrwStrassenPath (finBitsExtend w) k t - g t| ≤ ε
  have hcomplP := ssrwProb_compl N P
  have hcomplQ := ssrwProb_compl N Q
  have hcomplPQ := ssrwProb_compl N (fun w => P w ∧ Q w)
  have hbad : ssrwProb N (fun w => ¬ (P w ∧ Q w)) ≤ ssrwProb N (fun w => ¬ P w) + ssrwProb N (fun w => ¬ Q w) :=
    le_trans (ssrwProb_mono N fun w hw => by tauto) (ssrwProb_union_le N _ _)
  linarith only [h1, h2, hcomplP, hcomplQ, hcomplPQ, hbad]

end SSRWStrassenFunctionalLIL


/-!
## 3. Unconditional Strassen Functional LIL for All Three Collatz Maps (`4.82×` Past Terras)
-/

section CollatzStrassenFunctionalLIL

open scoped Classical

/-! ### 3a. Public Path Definitions, Exact `syrTupleLaw` Independence, & Negative-Binomial Moderate Deviations -/

/-- Rescaled polygonal Syracuse log-orbit Strassen path on `[0, 1]` at horizon `k`:
`t ↦ seqLinInterp (j ↦ syrDrift j n) (t * k) / syrLILScale k`. -/
noncomputable def syrStrassenPath (n k : ℕ) (t : ℝ) : ℝ :=
  seqLinInterp (fun j => syrDrift j n) (t * (k : ℝ)) / syrLILScale k

/-- Centered Compressed Collatz (`T^j`) log-orbit drift
`log(T^j(n)) - log n + j * (log(4/3) / 2)`. -/
noncomputable def compStrassenDrift (j n : ℕ) : ℝ :=
  Real.log (compIter j n : ℝ) - Real.log (n : ℝ) + (j : ℝ) * (Real.log (4 / 3 : ℝ) / 2)

/-- Compressed Collatz LIL scale `(log 3 / 2) * √(2 k log log k)`. -/
noncomputable def compStrassenScale (k : ℕ) : ℝ :=
  (Real.log 3 / 2) * Real.sqrt (2 * (k : ℝ) * Real.log (Real.log (k : ℝ)))

/-- Rescaled polygonal Compressed Collatz Strassen path on `[0, 1]` at horizon `k`. -/
noncomputable def compStrassenPath (n k : ℕ) (t : ℝ) : ℝ :=
  seqLinInterp (fun j => compStrassenDrift j n) (t * (k : ℝ)) / compStrassenScale k

/-- Centered Standard Collatz (`C^j`) log-orbit drift
`log(C^j(n)) - log n + j * (log(4/3) / 3)`. -/
noncomputable def collatzStrassenDrift (j n : ℕ) : ℝ :=
  Real.log (collatzIter j n : ℝ) - Real.log (n : ℝ) + (j : ℝ) * (Real.log (4 / 3 : ℝ) / 3)

/-- Standard Collatz LIL scale `(√2 log 6 / (3 √3)) * √(2 k log log k)`. -/
noncomputable def collatzStrassenScale (k : ℕ) : ℝ :=
  (Real.sqrt 2 * Real.log 6 / (3 * Real.sqrt 3)) *
    Real.sqrt (2 * (k : ℝ) * Real.log (Real.log (k : ℝ)))

/-- Rescaled polygonal Standard Collatz Strassen path on `[0, 1]` at horizon `k`. -/
noncomputable def collatzStrassenPath (n k : ℕ) (t : ℝ) : ℝ :=
  seqLinInterp (fun j => collatzStrassenDrift j n) (t * (k : ℝ)) / collatzStrassenScale k

private theorem log_two_pos_st : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
private theorem log_three_pos_st : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
private theorem log_six_pos_st : 0 < Real.log (6 : ℝ) := Real.log_pos (by norm_num)
private theorem log_four_thirds_pos_st : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)

private theorem walkLILScale_pos_st {k : ℕ} (hk : 16 ≤ k) : 0 < walkLILScale k := by
  unfold walkLILScale
  exact Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega)))
    (log_log_pos_of_ge_16_st hk))

private theorem walkLILScale_mono_st {i j : ℕ} (hi : 16 ≤ i) (hij : i ≤ j) :
    walkLILScale i ≤ walkLILScale j := by
  unfold walkLILScale
  refine Real.sqrt_le_sqrt ?_
  have hiR : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (i : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have hll_le : Real.log (Real.log (i : ℝ)) ≤ Real.log (Real.log (j : ℝ)) :=
    Real.log_le_log hlog_pos (Real.log_le_log hi_pos hiR)
  exact mul_le_mul (by linarith only [hiR]) hll_le (log_log_pos_of_ge_16_st hi).le (by positivity)

private theorem syrLILScale_pos_st {k : ℕ} (hk : 16 ≤ k) : 0 < syrLILScale k := by
  rw [syrLILScale_eq_log2_mul_walkLILScale]
  exact mul_pos log_two_pos_st (walkLILScale_pos_st hk)

private theorem compStrassenScale_pos_st {k : ℕ} (hk : 16 ≤ k) : 0 < compStrassenScale k := by
  unfold compStrassenScale
  exact mul_pos (div_pos log_three_pos_st (by norm_num))
    (Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega)))
      (log_log_pos_of_ge_16_st hk)))

private theorem collatzStrassenScale_pos_st {k : ℕ} (hk : 16 ≤ k) : 0 < collatzStrassenScale k := by
  unfold collatzStrassenScale
  have hcoef : 0 < Real.sqrt 2 * Real.log 6 / (3 * Real.sqrt 3) :=
    div_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) log_six_pos_st)
      (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))
  exact mul_pos hcoef
    (Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega)))
      (log_log_pos_of_ge_16_st hk)))

/-- Cartesian-box geometric probability on `(Fin m → Fin L)` for exact `syrTupleLaw` slice factorization. -/
private noncomputable def geomBoxProb_st (m L : ℕ) (P : List ℕ → Prop) : ℝ :=
  ∑ u ∈ (Finset.univ : Finset (Fin m → Fin L)).filter
      (fun u => P (List.ofFn (fun i : Fin m => (u i).val + 1))),
    (1 / 2 : ℝ) ^ (∑ i : Fin m, ((u i).val + 1))

private theorem geomBoxProb_nonneg_st (m L : ℕ) (P : List ℕ → Prop) :
    0 ≤ geomBoxProb_st m L P :=
  Finset.sum_nonneg fun _ _ => by positivity

private theorem geomBoxProb_true_st (m L : ℕ) :
    geomBoxProb_st m L (fun _ => True) = (1 - (1 / 2 : ℝ) ^ L) ^ m := by
  unfold geomBoxProb_st
  simp only [Finset.filter_true]
  have hterm : ∀ u : Fin m → Fin L,
      (1 / 2 : ℝ) ^ (∑ i : Fin m, ((u i).val + 1)) = ∏ i : Fin m, (1 / 2 : ℝ) ^ ((u i).val + 1) :=
    fun u => Finset.prod_pow_eq_pow_sum _ _ _ |>.symm
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (a : Fin L) => (1 / 2 : ℝ) ^ (a.val + 1))]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun k => (1 / 2 : ℝ) ^ (k + 1)) L]
  clear hterm
  induction L with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

private theorem geomBoxProb_add_compl_st (m L : ℕ) (P : List ℕ → Prop) :
    geomBoxProb_st m L P + geomBoxProb_st m L (fun u => ¬ P u) = (1 - (1 / 2 : ℝ) ^ L) ^ m := by
  rw [← geomBoxProb_true_st m L]
  unfold geomBoxProb_st
  rw [Finset.sum_filter_add_sum_filter_not]
  congr 1; ext u; simp

private theorem geomBoxProb_le_syrTupleLawTrunc_st {m : ℕ} (hm : 1 ≤ m) (L : ℕ) (P : List ℕ → Prop) :
    geomBoxProb_st m L P ≤ syrTupleLawTrunc m P (m * L + 1) := by
  unfold geomBoxProb_st syrTupleLawTrunc
  have hm0 : m ≠ 0 := by omega
  simp only [hm0, ↓reduceIte]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun u : Fin m → Fin L => ∑ i : Fin m, ((u i).val + 1))
    (t := Finset.range (m * L + 1)) (fun u _ => by
      rw [Finset.mem_range]
      have hle : ∑ i : Fin m, ((u i).val + 1) ≤ ∑ _i : Fin m, L :=
        Finset.sum_le_sum fun i _ => by omega
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
      omega)]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hS0 : S = 0
  · subst hS0
    have hemp : ((Finset.univ : Finset (Fin m → Fin L)).filter
        (fun u => P (List.ofFn (fun i : Fin m => (u i).val + 1)))).filter
        (fun u => ∑ i : Fin m, ((u i).val + 1) = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro u _ hsum
      have hge : 1 ≤ ∑ i : Fin m, ((u i).val + 1) := by
        have := Finset.single_le_sum (f := fun j : Fin m => (u j).val + 1)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin m))
        omega
      omega
    rw [hemp, Finset.sum_empty]
    exact Finset.sum_nonneg fun _ _ => by positivity
  · have hSpos : 0 < S := Nat.pos_of_ne_zero hS0
    have hwt : ∀ u ∈ ((Finset.univ : Finset (Fin m → Fin L)).filter
          (fun u => P (List.ofFn (fun i : Fin m => (u i).val + 1)))).filter
          (fun u => ∑ i : Fin m, ((u i).val + 1) = S),
        (1 / 2 : ℝ) ^ (∑ i : Fin m, ((u i).val + 1)) = (1 / 2 : ℝ) ^ S := by
      intro u hu; rw [(Finset.mem_filter.mp hu).2]
    rw [Finset.sum_congr rfl hwt, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
    refine Finset.card_le_card_of_injOn
      (fun u => fun i : Fin m =>
        if hlt : (u i).val < S then ⟨(u i).val, hlt⟩ else ⟨0, hSpos⟩) ?_ ?_
    · intro u hu
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      rcases hu with ⟨hP, hsum⟩
      have hlt_all : ∀ i : Fin m, (u i).val < S := by
        intro i
        have hle := Finset.single_le_sum (f := fun j : Fin m => (u j).val + 1)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      refine ⟨?_, ?_⟩
      · convert hsum using 2 with i
        simp only [hlt_all i, ↓reduceDIte]
      · convert hP using 1
        congr 1; funext i; simp only [hlt_all i, ↓reduceDIte]
    · intro u₁ hu₁ u₂ hu₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
      have hlt1 : ∀ i : Fin m, (u₁ i).val < S := fun i => by
        have hle := Finset.single_le_sum (f := fun j : Fin m => (u₁ j).val + 1)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      have hlt2 : ∀ i : Fin m, (u₂ i).val < S := fun i => by
        have hle := Finset.single_le_sum (f := fun j : Fin m => (u₂ j).val + 1)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      funext i; apply Fin.ext
      have h := congrArg Fin.val (congrFun heq i)
      simp only [hlt1 i, hlt2 i, ↓reduceDIte] at h
      exact h

private theorem syrTupleLawTrunc_le_geomBoxProb_st {m : ℕ} (hm : 1 ≤ m) (L : ℕ) (P : List ℕ → Prop) :
    syrTupleLawTrunc m P L ≤ geomBoxProb_st m L P := by
  unfold syrTupleLawTrunc geomBoxProb_st
  have hm0 : m ≠ 0 := by omega
  simp only [hm0, ↓reduceIte]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun u : Fin m → Fin L => ∑ i : Fin m, ((u i).val + 1))
    (t := Finset.range (m * L + 1)) (fun u _ => by
      rw [Finset.mem_range]
      have hle : ∑ i : Fin m, ((u i).val + 1) ≤ ∑ _i : Fin m, L :=
        Finset.sum_le_sum fun i _ => by omega
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
      omega)]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by nlinarith : L ≤ m * L + 1))
    (fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity))
  refine Finset.sum_le_sum fun S hS => ?_
  have hSL : S < L := Finset.mem_range.mp hS
  have hwt : ∀ u ∈ ((Finset.univ : Finset (Fin m → Fin L)).filter
        (fun u => P (List.ofFn (fun i : Fin m => (u i).val + 1)))).filter
        (fun u => ∑ i : Fin m, ((u i).val + 1) = S),
      (1 / 2 : ℝ) ^ (∑ i : Fin m, ((u i).val + 1)) = (1 / 2 : ℝ) ^ S := by
    intro u hu; rw [(Finset.mem_filter.mp hu).2]
  rw [Finset.sum_congr rfl hwt, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
  refine Finset.card_le_card_of_injOn
    (fun u => fun i : Fin m => ⟨(u i).val, lt_trans (u i).isLt hSL⟩) ?_ ?_
  · intro u hu
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨hu.2, hu.1⟩
  · intro u₁ _ u₂ _ heq
    funext i; apply Fin.ext
    simpa using congrArg Fin.val (congrFun heq i)

private theorem geomBoxProb_mono_L_st (m : ℕ) (P : List ℕ → Prop) {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) :
    geomBoxProb_st m L₁ P ≤ geomBoxProb_st m L₂ P := by
  unfold geomBoxProb_st
  set S₁ := (Finset.univ : Finset (Fin m → Fin L₁)).filter
    (fun u => P (List.ofFn (fun i : Fin m => (u i).val + 1)))
  set S₂ := (Finset.univ : Finset (Fin m → Fin L₂)).filter
    (fun u => P (List.ofFn (fun i : Fin m => (u i).val + 1)))
  let emb : (Fin m → Fin L₁) → (Fin m → Fin L₂) := fun u i => Fin.castLE hL (u i)
  have hemb_inj : Function.Injective emb := by
    intro u₁ u₂ h; funext i; exact Fin.castLE_injective hL (congrFun h i)
  have hemb_mem : ∀ u ∈ S₁, emb u ∈ S₂ := by
    intro u hu
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    simpa only [emb, Fin.val_castLE] using hu
  have hwt : ∀ u : Fin m → Fin L₁,
      (1 / 2 : ℝ) ^ (∑ i : Fin m, ((emb u i).val + 1)) =
      (1 / 2 : ℝ) ^ (∑ i : Fin m, ((u i).val + 1)) := by
    intro u; rfl
  have hsum_img : ∑ u ∈ S₁, (1 / 2 : ℝ) ^ (∑ i : Fin m, ((u i).val + 1)) =
      ∑ v ∈ S₁.image emb, (1 / 2 : ℝ) ^ (∑ i : Fin m, ((v i).val + 1)) := by
    rw [Finset.sum_image (fun u₁ _ u₂ _ h => hemb_inj h)]; rfl
  rw [hsum_img]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.image_subset_iff.mpr hemb_mem) (fun _ _ _ => by positivity)

private theorem syrTupleLaw_eq_sSup_geomBox_st {m : ℕ} (hm : 1 ≤ m) (P : List ℕ → Prop) :
    syrTupleLaw m P = sSup (Set.range (fun L => geomBoxProb_st m L P)) := by
  have hbdd_box : BddAbove (Set.range (fun L => geomBoxProb_st m L P)) :=
    ⟨1, by
      rintro _ ⟨L, rfl⟩
      have h1 : geomBoxProb_st m L P ≤ geomBoxProb_st m L (fun _ => True) := by
        unfold geomBoxProb_st
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun u _ => by simp) (fun _ _ _ => by positivity)
      rw [geomBoxProb_true_st] at h1
      have h2 : (1 - (1 / 2 : ℝ) ^ L) ^ m ≤ 1 :=
        pow_le_one₀ (by linarith only [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := L)])
          (by linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) L])
      linarith only [h1, h2]⟩
  have hbdd_tr : BddAbove (Set.range (syrTupleLawTrunc m P)) :=
    ⟨1, by
      rintro _ ⟨L, rfl⟩
      exact le_trans (syrTupleLawTrunc_le_geomBoxProb_st hm L P) (le_csSup hbdd_box ⟨L, rfl⟩) |>.trans
        (csSup_le (Set.range_nonempty _) (by
          rintro _ ⟨L', rfl⟩
          have h1 : geomBoxProb_st m L' P ≤ geomBoxProb_st m L' (fun _ => True) := by
            unfold geomBoxProb_st
            exact Finset.sum_le_sum_of_subset_of_nonneg (fun u _ => by simp) (fun _ _ _ => by positivity)
          rw [geomBoxProb_true_st] at h1
          have h2 : (1 - (1 / 2 : ℝ) ^ L') ^ m ≤ 1 :=
            pow_le_one₀ (by linarith only [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := L')])
              (by linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) L'])
          linarith only [h1, h2]))⟩
  apply le_antisymm
  · unfold syrTupleLaw
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨L, rfl⟩
    exact le_trans (syrTupleLawTrunc_le_geomBoxProb_st hm L P) (le_csSup hbdd_box ⟨L, rfl⟩)
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨L, rfl⟩
    exact le_trans (geomBoxProb_le_syrTupleLawTrunc_st hm L P) (le_csSup hbdd_tr ⟨m * L + 1, rfl⟩)

private theorem geomBoxProb_le_syrTupleLaw_st {m : ℕ} (hm : 1 ≤ m) (L : ℕ) (P : List ℕ → Prop) :
    geomBoxProb_st m L P ≤ syrTupleLaw m P := by
  rw [syrTupleLaw_eq_sSup_geomBox_st hm]
  refine le_csSup ⟨1, ?_⟩ ⟨L, rfl⟩
  rintro _ ⟨L', rfl⟩
  have h1 : geomBoxProb_st m L' P ≤ geomBoxProb_st m L' (fun _ => True) := by
    unfold geomBoxProb_st
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun u _ => by simp) (fun _ _ _ => by positivity)
  rw [geomBoxProb_true_st] at h1
  have h2 : (1 - (1 / 2 : ℝ) ^ L') ^ m ≤ 1 :=
    pow_le_one₀ (by linarith only [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := L')])
      (by linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) L'])
  linarith only [h1, h2]

private theorem geomBoxProb_exists_ge_sub_st {m : ℕ} (hm : 1 ≤ m) (P : List ℕ → Prop)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, syrTupleLaw m P - ε < geomBoxProb_st m L P := by
  rw [syrTupleLaw_eq_sSup_geomBox_st hm]
  obtain ⟨y, ⟨L, rfl⟩, hy⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _)
    (show sSup (Set.range (fun L => geomBoxProb_st m L P)) - ε <
      sSup (Set.range (fun L => geomBoxProb_st m L P)) by linarith only [hε])
  exact ⟨L, hy⟩

/-- Exact complement identity `syrTupleLaw m (¬ P) = 1 - syrTupleLaw m P` (`1 ≤ m`). -/
private theorem syrTupleLaw_compl_st {m : ℕ} (hm : 1 ≤ m) (P : List ℕ → Prop) :
    syrTupleLaw m (fun u => ¬ P u) = 1 - syrTupleLaw m P := by
  have hle : syrTupleLaw m P + syrTupleLaw m (fun u => ¬ P u) ≤ 1 := by
    by_contra hgt; push Not at hgt
    set ε := (syrTupleLaw m P + syrTupleLaw m (fun u => ¬ P u) - 1) / 3
    have hε : 0 < ε := by positivity
    obtain ⟨L₁, hL₁⟩ := geomBoxProb_exists_ge_sub_st hm P hε
    obtain ⟨L₂, hL₂⟩ := geomBoxProb_exists_ge_sub_st hm (fun u => ¬ P u) hε
    set L := max L₁ L₂
    have h1 := lt_of_lt_of_le hL₁ (geomBoxProb_mono_L_st m P (le_max_left L₁ L₂))
    have h2 := lt_of_lt_of_le hL₂ (geomBoxProb_mono_L_st m (fun u => ¬ P u) (le_max_right L₁ L₂))
    have hsum := geomBoxProb_add_compl_st m L P
    have hpow : (1 - (1 / 2 : ℝ) ^ L) ^ m ≤ 1 :=
      pow_le_one₀ (by linarith only [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := L)])
        (by linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) L])
    dsimp only [L] at hsum hpow; dsimp only [ε] at h1 h2
    linarith only [h1, h2, hsum, hpow, hgt]
  have hge : 1 ≤ syrTupleLaw m P + syrTupleLaw m (fun u => ¬ P u) := by
    by_contra hlt; push Not at hlt
    set δ := 1 - (syrTupleLaw m P + syrTupleLaw m (fun u => ¬ P u))
    have hδ : 0 < δ := by positivity
    set L : ℕ := ⌈(m : ℝ) / δ⌉₊ + 2
    have h2L : (m : ℝ) / δ < (2 : ℝ) ^ L := by
      have h1 : (m : ℝ) / δ ≤ (L : ℝ) := by
        have := Nat.le_ceil ((m : ℝ) / δ); dsimp only [L]; push_cast; linarith only [this]
      have h2 : (L : ℝ) < (2 : ℝ) ^ L := by exact_mod_cast Nat.lt_two_pow_self (n := L)
      linarith only [h1, h2]
    have hsmall : (m : ℝ) * (1 / 2 : ℝ) ^ L < δ := by
      rw [one_div_pow, mul_one_div, div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hδ).mp h2L
      linarith only [this]
    have hbern : 1 - (m : ℝ) * (1 / 2 : ℝ) ^ L ≤ (1 - (1 / 2 : ℝ) ^ L) ^ m := by
      have h1 := one_add_mul_le_pow (a := -((1 / 2 : ℝ) ^ L))
        (by linarith only [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := L)]) m
      rw [← sub_eq_add_neg] at h1
      linarith only [h1]
    have hsum := geomBoxProb_add_compl_st m L P
    have hP := geomBoxProb_le_syrTupleLaw_st hm L P
    have hnP := geomBoxProb_le_syrTupleLaw_st hm L (fun u => ¬ P u)
    linarith only [hsmall, hbern, hsum, hP, hnP]
  linarith only [hle, hge]

/-- Exact split factorization of `geomBoxProb_st` on `a + b`. -/
private theorem geomBoxProb_split_st (a b L : ℕ) (P Q : List ℕ → Prop) :
    geomBoxProb_st (a + b) L (fun u => P (u.take a) ∧ Q (u.drop a)) =
      geomBoxProb_st a L P * geomBoxProb_st b L Q := by
  unfold geomBoxProb_st
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  let e : (Fin (a + b) → Fin L) ≃ (Fin a → Fin L) × (Fin b → Fin L) :=
    { toFun := fun u => (fun i => u (Fin.castAdd b i), fun j => u (Fin.natAdd a j))
      invFun := fun p => Fin.append p.1 p.2
      left_inv := fun u => by
        funext k
        refine Fin.addCases (fun i => ?_) (fun j => ?_) k
        · exact Fin.append_left _ _ i
        · exact Fin.append_right _ _ j
      right_inv := fun p => by
        ext i
        · exact congrArg Fin.val (Fin.append_left p.1 p.2 i)
        · exact congrArg Fin.val (Fin.append_right p.1 p.2 i) }
  have hofFn : ∀ u : Fin (a + b) → Fin L,
      List.ofFn (fun k : Fin (a + b) => (u k).val + 1) =
        List.ofFn (fun i : Fin a => ((e u).1 i).val + 1) ++
        List.ofFn (fun j : Fin b => ((e u).2 j).val + 1) := by
    intro u
    apply List.ext_getElem
    · simp
    · intro n hn1 hn2
      simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
      split_ifs with hna
      · simp [e, Fin.castAdd]
      · simp only [e, Fin.natAdd]
        congr 1; congr 1; congr 1; apply Fin.ext; dsimp; omega
  refine Finset.sum_bij (fun u _ => e u) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rw [hofFn u, List.take_left' (by simp), List.drop_left' (by simp)] at hu
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hu
  · intro u₁ _ u₂ _ h; exact e.injective h
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hofFn (e.symm p), e.apply_symm_apply p, List.take_left' (by simp), List.drop_left' (by simp)]
    exact hp
  · intro u _
    rw [← pow_add]; congr 1
    exact Fin.sum_univ_add (fun k : Fin (a + b) => (u k).val + 1)

/-- Exact cast congruence for `geomBoxProb_st` when `m₁ = m₂`. -/
private theorem geomBoxProb_cast_st {m₁ m₂ : ℕ} (h : m₁ = m₂) (L : ℕ) (P : List ℕ → Prop) :
    geomBoxProb_st m₁ L P = geomBoxProb_st m₂ L P := by subst h; rfl

/-- Exact `K`-slice factorization of `geomBoxProb_st`. -/
private theorem geomBoxProb_slices_all_eq_st (L : ℕ) :
    ∀ (K m : ℕ) (t : ℕ → ℕ), (∀ s < K, t s ≤ t (s + 1)) → t K ≤ m →
      ∀ (A : ℕ → List ℕ → Prop),
        geomBoxProb_st m L (fun u => ∀ s < K, A s ((u.drop (t s)).take (t (s + 1) - t s))) =
          (1 - (1 / 2 : ℝ) ^ L) ^ (m - (t K - t 0)) *
            ∏ s ∈ Finset.range K, geomBoxProb_st (t (s + 1) - t s) L (A s)
  | 0, m, t, _, _, A => by
      simp only [Nat.sub_self, Nat.sub_zero, Finset.range_zero, Finset.prod_empty, mul_one]
      have hcongr : (fun u : List ℕ => ∀ s < 0, A s ((u.drop (t s)).take (t (s + 1) - t s))) =
          (fun _ => True) := by funext u; exact propext ⟨fun _ => trivial, fun _ s hs => by omega⟩
      rw [hcongr, geomBoxProb_true_st]
  | K + 1, m, t, hmono, hle, A => by
      have hK_le : t K ≤ t (K + 1) := hmono K (Nat.lt_succ_self K)
      have ht0_le_K : t 0 ≤ t K := mono_le_of_step_st (fun s hs => hmono s (Nat.lt_succ_of_lt hs))
        (a := 0) (b := K) (Nat.zero_le K) le_rfl
      have hsplit_m : m = t K + (m - t K) := by omega
      have hsplit_r : m - t K = (t (K + 1) - t K) + (m - t (K + 1)) := by omega
      have hcongr1 : geomBoxProb_st m L (fun u => ∀ s < K + 1, A s ((u.drop (t s)).take (t (s + 1) - t s))) =
          geomBoxProb_st (t K + (m - t K)) L
            (fun u => (∀ s < K, A s (((u.take (t K)).drop (t s)).take (t (s + 1) - t s))) ∧
              A K ((u.drop (t K)).take (t (K + 1) - t K))) := by
        rw [geomBoxProb_cast_st hsplit_m L]
        unfold geomBoxProb_st
        congr 1; ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h
          refine ⟨fun s hs => ?_, h K (Nat.lt_succ_self K)⟩
          have hs_le : t (s + 1) ≤ t K :=
            mono_le_of_step_st (fun r hr => hmono r (Nat.lt_succ_of_lt hr)) (a := s + 1) (b := K) hs le_rfl
          have hts : t s ≤ t (s + 1) := hmono s (Nat.lt_succ_of_lt hs)
          have htd : List.take (t (s + 1) - t s) (List.drop (t s)
                (List.take (t K) (List.ofFn (fun i : Fin (t K + (m - t K)) => (u i).val + 1)))) =
              List.take (t (s + 1) - t s) (List.drop (t s)
                (List.ofFn (fun i : Fin (t K + (m - t K)) => (u i).val + 1))) := by
            rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
          rw [htd]; exact h s (Nat.lt_succ_of_lt hs)
        · rintro ⟨h1, h2⟩ s hs
          rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hslt | rfl
          · have hs_le : t (s + 1) ≤ t K :=
              mono_le_of_step_st (fun r hr => hmono r (Nat.lt_succ_of_lt hr)) (a := s + 1) (b := K) hslt le_rfl
            have hts : t s ≤ t (s + 1) := hmono s (Nat.lt_succ_of_lt hslt)
            have htd : List.take (t (s + 1) - t s) (List.drop (t s)
                  (List.take (t K) (List.ofFn (fun i : Fin (t K + (m - t K)) => (u i).val + 1)))) =
                List.take (t (s + 1) - t s) (List.drop (t s)
                  (List.ofFn (fun i : Fin (t K + (m - t K)) => (u i).val + 1))) := by
              rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
            rw [← htd]; exact h1 s hslt
          · exact h2
      rw [hcongr1, geomBoxProb_split_st (t K) (m - t K) L
        (fun v => ∀ s < K, A s ((v.drop (t s)).take (t (s + 1) - t s)))
        (fun v => A K (v.take (t (K + 1) - t K)))]
      have hfac2 : geomBoxProb_st (m - t K) L (fun v => A K (v.take (t (K + 1) - t K))) =
          geomBoxProb_st (t (K + 1) - t K) L (A K) * (1 - (1 / 2 : ℝ) ^ L) ^ (m - t (K + 1)) := by
        rw [geomBoxProb_cast_st hsplit_r L]
        have htr : geomBoxProb_st ((t (K + 1) - t K) + (m - t (K + 1))) L
              (fun v => A K (v.take (t (K + 1) - t K))) =
            geomBoxProb_st ((t (K + 1) - t K) + (m - t (K + 1))) L
              (fun v => A K (v.take (t (K + 1) - t K)) ∧ True) := by
          unfold geomBoxProb_st; congr 1; ext v; simp
        rw [htr, geomBoxProb_split_st (t (K + 1) - t K) (m - t (K + 1)) L (A K) (fun _ => True),
          geomBoxProb_true_st]
      rw [hfac2, geomBoxProb_slices_all_eq_st L K (t K) t (fun s hs => hmono s (Nat.lt_succ_of_lt hs)) le_rfl A,
        Finset.prod_range_succ]
      have hexp_eq : (t K - (t K - t 0)) + (m - t (K + 1)) = m - (t (K + 1) - t 0) := by omega
      calc (1 - (1 / 2 : ℝ) ^ L) ^ (t K - (t K - t 0)) *
            (∏ s ∈ Finset.range K, geomBoxProb_st (t (s + 1) - t s) L (A s)) *
            (geomBoxProb_st (t (K + 1) - t K) L (A K) * (1 - (1 / 2 : ℝ) ^ L) ^ (m - t (K + 1)))
          = ((1 - (1 / 2 : ℝ) ^ L) ^ (t K - (t K - t 0)) * (1 - (1 / 2 : ℝ) ^ L) ^ (m - t (K + 1))) *
            ((∏ s ∈ Finset.range K, geomBoxProb_st (t (s + 1) - t s) L (A s)) *
              geomBoxProb_st (t (K + 1) - t K) L (A K)) := by ring
        _ = (1 - (1 / 2 : ℝ) ^ L) ^ (m - (t (K + 1) - t 0)) *
            ((∏ s ∈ Finset.range K, geomBoxProb_st (t (s + 1) - t s) L (A s)) *
              geomBoxProb_st (t (K + 1) - t K) L (A K)) := by rw [← pow_add, hexp_eq]

/-- **Exact `K`-Slice Independence Equality for `syrTupleLaw` (`syrTupleLaw_slices_all_eq_prod_st`)**:
for any strictly increasing checkpoints `t 0 < t 1 < ... < t K ≤ m` (`1 ≤ m`) and slice predicates
`A : ℕ → List ℕ → Prop`, the joint probability equals `∏ s < K, syrTupleLaw (t (s+1) - t s) (A s)`. -/
private theorem syrTupleLaw_slices_all_eq_prod_st {K m : ℕ} (hm : 1 ≤ m) {t : ℕ → ℕ}
    (ht_inc : ∀ s < K, t s < t (s + 1)) (ht_le : t K ≤ m) (A : ℕ → List ℕ → Prop) :
    syrTupleLaw m (fun u => ∀ s < K, A s ((u.drop (t s)).take (t (s + 1) - t s))) =
      ∏ s ∈ Finset.range K, syrTupleLaw (t (s + 1) - t s) (A s) := by
  have hmono : ∀ s < K, t s ≤ t (s + 1) := fun s hs => (ht_inc s hs).le
  apply le_antisymm
  · rw [syrTupleLaw_eq_sSup_geomBox_st hm]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨L, rfl⟩
    dsimp only
    rw [geomBoxProb_slices_all_eq_st L K m t hmono ht_le A]
    have hpow_le1 : (1 - (1 / 2 : ℝ) ^ L) ^ (m - (t K - t 0)) ≤ 1 :=
      pow_le_one₀ (by linarith only [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := L)])
        (by linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) L])
    have hprod_le : ∏ s ∈ Finset.range K, geomBoxProb_st (t (s + 1) - t s) L (A s) ≤
        ∏ s ∈ Finset.range K, syrTupleLaw (t (s + 1) - t s) (A s) :=
      finset_prod_le_prod_st (Finset.range K) _ _
        (fun s _ => geomBoxProb_nonneg_st _ _ _)
        (fun s hs => geomBoxProb_le_syrTupleLaw_st (by have := ht_inc s (Finset.mem_range.mp hs); omega) L (A s))
    have hnn : 0 ≤ ∏ s ∈ Finset.range K, geomBoxProb_st (t (s + 1) - t s) L (A s) :=
      Finset.prod_nonneg fun s _ => geomBoxProb_nonneg_st _ _ _
    nlinarith only [hpow_le1, hprod_le, hnn]
  · -- Lower bound via simultaneous choice of large `L` across all `s < K`.
    by_contra hlt; push Not at hlt
    set ε := (∏ s ∈ Finset.range K, syrTupleLaw (t (s + 1) - t s) (A s)) -
      syrTupleLaw m (fun u => ∀ s < K, A s ((u.drop (t s)).take (t (s + 1) - t s)))
    have hε : 0 < ε := by linarith only [hlt]
    set δ := ε / (2 * ((K : ℝ) + 1) + 2)
    have hδ : 0 < δ := by positivity
    -- For each `s < K`, choose `L_s` with `geomBoxProb_st (t (s+1) - t s) L_s (A s) > syrTupleLaw - δ`.
    have hex_L : ∀ s : Fin K, ∃ L : ℕ,
        syrTupleLaw (t (s.val + 1) - t s.val) (A s.val) - δ <
          geomBoxProb_st (t (s.val + 1) - t s.val) L (A s.val) := fun s =>
      geomBoxProb_exists_ge_sub_st (by have := ht_inc s.val s.isLt; omega) (A s.val) hδ
    choose fL hfL using hex_L
    set L_pow : ℕ := ⌈(m : ℝ) / δ⌉₊ + 2
    set L : ℕ := max L_pow ((Finset.univ : Finset (Fin K)).sup fL)
    have hbern : 1 - δ ≤ (1 - (1 / 2 : ℝ) ^ L) ^ (m - (t K - t 0)) := by
      have hLge : L_pow ≤ L := le_max_left _ _
      have h2L : (m : ℝ) / δ < (2 : ℝ) ^ L := by
        have h1 : (m : ℝ) / δ ≤ (L : ℝ) := by
          have := Nat.le_ceil ((m : ℝ) / δ)
          have hL' : (L_pow : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hLge
          dsimp only [L_pow] at hL'; push_cast at hL'; linarith only [this, hL']
        have h2 : (L : ℝ) < (2 : ℝ) ^ L := by exact_mod_cast Nat.lt_two_pow_self (n := L)
        linarith only [h1, h2]
      have hsmall : (m : ℝ) * (1 / 2 : ℝ) ^ L < δ := by
        rw [one_div_pow, mul_one_div, div_lt_iff₀ (by positivity)]
        linarith only [(div_lt_iff₀ hδ).mp h2L]
      have h1 := one_add_mul_le_pow (a := -((1 / 2 : ℝ) ^ L))
        (by linarith only [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := L)])
        (m - (t K - t 0))
      rw [← sub_eq_add_neg] at h1
      have hsub_le : ((m - (t K - t 0) : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
      have hmul := mul_le_mul_of_nonneg_right hsub_le (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) L)
      linarith only [h1, hmul, hsmall]
    -- Product perturbation lemma: `∏ a_s - ∏ b_s ≤ ∑ (a_s - b_s)` when `0 ≤ b_s ≤ a_s ≤ 1`.
    have hprod_diff : ∀ (n : ℕ) (a b : ℕ → ℝ),
        (∀ i < n, 0 ≤ b i ∧ b i ≤ a i ∧ a i ≤ 1) →
        (∏ i ∈ Finset.range n, a i) - (∏ i ∈ Finset.range n, b i) ≤
          ∑ i ∈ Finset.range n, (a i - b i) := by
      intro n a b hab
      induction n with
      | zero => simp
      | succ k ih =>
          rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ]
          have hih := ih (fun i hi => hab i (Nat.lt_succ_of_lt hi))
          have hk := hab k (Nat.lt_succ_self k)
          have hPa_le1 : ∏ i ∈ Finset.range k, a i ≤ 1 := by
            have h1 := finset_prod_le_prod_st (Finset.range k) a (fun _ => (1 : ℝ))
              (fun i hi => by have := hab i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)); linarith only [this.1, this.2.1])
              (fun i hi => (hab i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))).2.2)
            simpa only [Finset.prod_const_one] using h1
          have hPb_nn : 0 ≤ ∏ i ∈ Finset.range k, b i :=
            Finset.prod_nonneg fun i hi => (hab i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))).1
          have hP_le : ∏ i ∈ Finset.range k, b i ≤ ∏ i ∈ Finset.range k, a i :=
            finset_prod_le_prod_st (Finset.range k) b a
              (fun i hi => (hab i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))).1)
              (fun i hi => (hab i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))).2.1)
          nlinarith only [hih, hk.1, hk.2.1, hk.2.2, hPa_le1, hPb_nn, hP_le]
    have hdiff := hprod_diff K
      (fun s => syrTupleLaw (t (s + 1) - t s) (A s))
      (fun s => geomBoxProb_st (t (s + 1) - t s) L (A s))
      (fun s hs => ⟨geomBoxProb_nonneg_st _ _ _,
        geomBoxProb_le_syrTupleLaw_st (by have := ht_inc s hs; omega) L (A s),
        syrTupleLaw_le_one _ _⟩)
    have hsum_le : ∑ s ∈ Finset.range K,
        (syrTupleLaw (t (s + 1) - t s) (A s) - geomBoxProb_st (t (s + 1) - t s) L (A s)) ≤ (K : ℝ) * δ := by
      have hterm : ∀ s ∈ Finset.range K,
          syrTupleLaw (t (s + 1) - t s) (A s) - geomBoxProb_st (t (s + 1) - t s) L (A s) ≤ δ := by
        intro s hs
        have hslt : s < K := Finset.mem_range.mp hs
        have hfs : fL ⟨s, hslt⟩ ≤ L := le_trans (Finset.le_sup (f := fL) (Finset.mem_univ (⟨s, hslt⟩ : Fin K))) (le_max_right _ _)
        have h1 := lt_of_lt_of_le (hfL ⟨s, hslt⟩) (geomBoxProb_mono_L_st _ _ hfs)
        linarith only [h1]
      have h2 := Finset.sum_le_sum hterm
      rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    have hbox_le := geomBoxProb_le_syrTupleLaw_st hm L
      (fun u => ∀ s < K, A s ((u.drop (t s)).take (t (s + 1) - t s)))
    rw [geomBoxProb_slices_all_eq_st L K m t hmono ht_le A] at hbox_le
    have hP_le1 : ∏ s ∈ Finset.range K, geomBoxProb_st (t (s + 1) - t s) L (A s) ≤ 1 := by
      have h1 := finset_prod_le_prod_st (Finset.range K)
        (fun s => geomBoxProb_st (t (s + 1) - t s) L (A s)) (fun _ => (1 : ℝ))
        (fun s _ => geomBoxProb_nonneg_st _ _ _)
        (fun s hs => le_trans (geomBoxProb_le_syrTupleLaw_st (by have := ht_inc s (Finset.mem_range.mp hs); omega) L (A s))
          (syrTupleLaw_le_one _ _))
      simpa only [Finset.prod_const_one] using h1
    have hP_nn : 0 ≤ ∏ s ∈ Finset.range K, geomBoxProb_st (t (s + 1) - t s) L (A s) :=
      Finset.prod_nonneg fun s _ => geomBoxProb_nonneg_st _ _ _
    have hmul : (1 - δ) * ∏ s ∈ Finset.range K, geomBoxProb_st (t (s + 1) - t s) L (A s) ≤
        (1 - (1 / 2 : ℝ) ^ L) ^ (m - (t K - t 0)) *
          ∏ s ∈ Finset.range K, geomBoxProb_st (t (s + 1) - t s) L (A s) :=
      mul_le_mul_of_nonneg_right hbern hP_nn
    have hδ_small : ((K : ℝ) + 1) * δ < ε := by
      have hden_pos : 0 < 2 * ((K : ℝ) + 1) + 2 := by positivity
      have heq : ((K : ℝ) + 1) * δ = (((K : ℝ) + 1) / (2 * ((K : ℝ) + 1) + 2)) * ε := by
        dsimp only [δ]; ring
      rw [heq]
      have hfrac : ((K : ℝ) + 1) / (2 * ((K : ℝ) + 1) + 2) < 1 := by
        rw [div_lt_one hden_pos]; linarith only [Nat.cast_nonneg (α := ℝ) K]
      nlinarith only [hfrac, hε]
    nlinarith only [hbox_le, hmul, hP_le1, hP_nn, hdiff, hsum_le, hδ_small, hδ]

/-- Single-slice shift invariance for `syrTupleLaw`: `syrTupleLaw m (A ∘ slice a d) = syrTupleLaw d A`. -/
private theorem syrTupleLaw_slice_eq_st {m a d : ℕ} (hd : 1 ≤ d) (had : a + d ≤ m)
    (A : List ℕ → Prop) :
    syrTupleLaw m (fun u => A ((u.drop a).take d)) = syrTupleLaw d A := by
  let t : ℕ → ℕ := fun s => if s = 0 then a else a + d
  have h := syrTupleLaw_slices_all_eq_prod_st (K := 1) (m := m) (by omega) (t := t)
    (fun s hs => by rw [show s = 0 by omega]; simp only [t, ↓reduceIte, Nat.succ_ne_zero]; omega)
    (by simp only [t, one_ne_zero, ↓reduceIte]; exact had)
    (fun _ => A)
  simp only [Finset.prod_range_one, t, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel_left] at h
  have hcongr : syrTupleLaw m (fun u => ∀ s < 1, A ((u.drop (t s)).take (t (s + 1) - t s))) =
      syrTupleLaw m (fun u => A ((u.drop a).take d)) := by
    apply le_antisymm <;> refine syrTupleLaw_mono m fun u hu => ?_
    · simpa only [t, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel_left] using hu 0 Nat.zero_lt_one
    · intro s hs; rw [show s = 0 by omega]
      simpa only [t, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel_left] using hu
  simp only [t, Nat.succ_ne_zero, ↓reduceIte] at hcongr
  rw [← hcongr, h]

/-- Sum-marginal equality: `syrTupleLaw d (fun u => E u.sum) = syrSumLaw d E` (`1 ≤ d`). -/
private theorem syrTupleLaw_sum_eq_syrSumLaw_st {d : ℕ} (hd : 1 ≤ d) (E : ℕ → Prop) :
    syrTupleLaw d (fun u => E u.sum) = syrSumLaw d E := by
  unfold syrTupleLaw syrSumLaw
  congr 1; ext x; simp only [Set.mem_range]
  have htr : ∀ L : ℕ, syrTupleLawTrunc d (fun u => E u.sum) L = syrSumLawTrunc d E L := by
    intro L
    unfold syrTupleLawTrunc syrSumLawTrunc
    have hd0 : d ≠ 0 := by omega
    simp only [hd0, ↓reduceIte]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hofFn_sum : ∀ u : Fin d → Fin S, (List.ofFn (fun i : Fin d => (u i).val + 1)).sum =
        ∑ i : Fin d, ((u i).val + 1) := by
      intro u
      have h : ∀ (n : ℕ) (f : Fin n → ℕ), (List.ofFn f).sum = ∑ i : Fin n, f i := by
        intro n f; induction n with
        | zero => simp
        | succ k ih => rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]
      exact h d (fun i => (u i).val + 1)
    by_cases hES : E S
    · simp only [hES, ↓reduceIte]
      have hfilt : (Finset.univ : Finset (Fin d → Fin S)).filter
            (fun u => (∑ i : Fin d, ((u i).val + 1)) = S ∧ E (List.ofFn (fun i : Fin d => (u i).val + 1)).sum) =
          (Finset.univ : Finset (Fin d → Fin S)).filter
            (fun u => (∑ i : Fin d, ((u i).val + 1)) = S) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hofFn_sum u]
        exact ⟨fun h => h.1, fun h => ⟨h, by rwa [h]⟩⟩
      rw [hfilt, syrSumProb_eq_trunc hd (le_refl S)]
      refine Finset.sum_congr rfl fun u hu => ?_
      unfold geomTupleWeight; rw [(Finset.mem_filter.mp hu).2]
    · simp only [hES, ↓reduceIte]
      have hemp : (Finset.univ : Finset (Fin d → Fin S)).filter
            (fun u => (∑ i : Fin d, ((u i).val + 1)) = S ∧ E (List.ofFn (fun i : Fin d => (u i).val + 1)).sum) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro u _ h; rw [hofFn_sum u, h.1] at h; exact hES h.2
      rw [hemp, Finset.sum_empty]
  exact ⟨fun ⟨L, hL⟩ => ⟨L, by rwa [← htr L]⟩, fun ⟨L, hL⟩ => ⟨L, by rwa [htr L]⟩⟩

/-- Exact Pascal identity: `∑_{S ≤ M} syrSumProb d S = ∑_{k=d}^M C(M, k) * (1/2)^M` (`1 ≤ d`). -/
private theorem syrSumProb_range_eq_binom_tail_st {d : ℕ} (hd : 1 ≤ d) :
    ∀ M : ℕ, ∑ S ∈ Finset.range (M + 1), syrSumProb d S =
      ∑ k ∈ (Finset.range (M + 1)).filter (fun k => d ≤ k),
        ((Nat.choose M k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ M
  | 0 => by
      have hd0 : d ≠ 0 := by omega
      have hlt : 0 < d := by omega
      have hemp : (Finset.range (0 + 1)).filter (fun k => d ≤ k) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro k hk; simp only [Finset.mem_range] at hk; omega
      rw [hemp, Finset.sum_empty]
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, syrSumProb, hd0, hlt, ↓reduceIte]
  | M + 1 => by
      rw [Finset.sum_range_succ, syrSumProb_range_eq_binom_tail_st hd M]
      have hd0 : d ≠ 0 := by omega
      have hstep : syrSumProb d (M + 1) =
          ((Nat.choose M (d - 1) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (M + 1) := by
        unfold syrSumProb
        simp only [hd0, ↓reduceIte, Nat.add_sub_cancel]
        split_ifs with hlt
        · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
        · rfl
      rw [hstep]
      have hsplit_half : ∑ k ∈ (Finset.range (M + 1)).filter (fun k => d ≤ k),
            ((Nat.choose M k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ M =
          (∑ k ∈ (Finset.range (M + 1)).filter (fun k => d ≤ k),
            ((Nat.choose M k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (M + 1)) +
          (∑ k ∈ (Finset.range (M + 1)).filter (fun k => d ≤ k),
            ((Nat.choose M k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (M + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_succ]; ring
      rw [hsplit_half]
      -- Rewrite RHS using Pascal `C(M + 1, k) = C(M, k - 1) + C(M, k)` for `k ≥ d ≥ 1`.
      have hrhs : ∑ k ∈ (Finset.range (M + 2)).filter (fun k => d ≤ k),
            ((Nat.choose (M + 1) k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (M + 1) =
          (∑ k ∈ (Finset.range (M + 2)).filter (fun k => d ≤ k),
            ((Nat.choose M (k - 1) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (M + 1)) +
          (∑ k ∈ (Finset.range (M + 2)).filter (fun k => d ≤ k),
            ((Nat.choose M k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (M + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk1 : 1 ≤ k := le_trans hd (Finset.mem_filter.mp hk).2
        have hpas : Nat.choose (M + 1) k = Nat.choose M (k - 1) + Nat.choose M k := by
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          exact Nat.choose_succ_succ M j
        rw [hpas, Nat.cast_add]; ring
      rw [hrhs]
      -- Term 2: `k = M + 1` has `C(M, M + 1) = 0`.
      have hterm2 : ∑ k ∈ (Finset.range (M + 2)).filter (fun k => d ≤ k),
            ((Nat.choose M k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (M + 1) =
          ∑ k ∈ (Finset.range (M + 1)).filter (fun k => d ≤ k),
            ((Nat.choose M k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (M + 1) := by
        rw [Finset.range_add_one, Finset.filter_insert]
        split_ifs
        · rw [Finset.sum_insert (by simp), Nat.choose_eq_zero_of_lt (Nat.lt_succ_self M)]; simp
        · rfl
      -- Term 1: shift `k ↦ k - 1` matches `d - 1` plus `k ∈ [d, M]`.
      have hterm1 : ∑ k ∈ (Finset.range (M + 2)).filter (fun k => d ≤ k),
            ((Nat.choose M (k - 1) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (M + 1) =
          ((Nat.choose M (d - 1) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (M + 1) +
          ∑ k ∈ (Finset.range (M + 1)).filter (fun k => d ≤ k),
            ((Nat.choose M k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (M + 1) := by
        by_cases hdM : d ≤ M + 1
        · have hbij : ∑ k ∈ (Finset.range (M + 2)).filter (fun k => d ≤ k),
              ((Nat.choose M (k - 1) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (M + 1) =
            ∑ j ∈ (Finset.range (M + 1)).filter (fun j => d - 1 ≤ j),
              ((Nat.choose M j : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (M + 1) := by
            refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
            · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
            · intro k₁ hk₁ k₂ hk₂ heq
              simp only [Finset.mem_filter] at hk₁ hk₂; omega
            · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj
              exact ⟨j + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
            · intro k _; rfl
          rw [hbij]
          have hins : (Finset.range (M + 1)).filter (fun j => d - 1 ≤ j) =
              insert (d - 1) ((Finset.range (M + 1)).filter (fun j => d ≤ j)) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]; omega
          rw [hins, Finset.sum_insert (by simp only [Finset.mem_filter]; omega)]
        · have hemp1 : (Finset.range (M + 2)).filter (fun k => d ≤ k) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro k hk; simp only [Finset.mem_range] at hk; omega
          have hemp2 : (Finset.range (M + 1)).filter (fun k => d ≤ k) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro k hk; simp only [Finset.mem_range] at hk; omega
          rw [hemp1, hemp2, Finset.sum_empty, Finset.sum_empty,
            Nat.choose_eq_zero_of_lt (by omega)]; simp
      rw [hterm1, hterm2]; ring

/-- Number of `true` coordinates in a Boolean vector `Fin M → Bool`. -/
private def ssrwHeads_st {M : ℕ} (w : Fin M → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin M => w i = true)).card

private theorem ssrwPos_eq_two_heads_sub_st {M : ℕ} (w : Fin M → Bool) :
    (ssrwPos M w : ℝ) = 2 * (ssrwHeads_st w : ℝ) - (M : ℝ) := by
  have hsum : ∑ i : Fin M, (if w i = true then (1 : ℤ) else -1) =
      (2 : ℤ) * ((Finset.univ.filter (fun i : Fin M => w i = true)).card : ℤ) - (M : ℤ) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin M)))
      (p := fun i => w i = true) (f := fun i => if w i = true then (1 : ℤ) else -1)
    have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin M => w i = true),
        (if w i = true then (1 : ℤ) else -1) = ((Finset.univ.filter (fun i : Fin M => w i = true)).card : ℤ) := by
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ℤ)) (fun i hi => by simp only [(Finset.mem_filter.mp hi).2, ↓reduceIte]),
        Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin M => ¬ w i = true),
        (if w i = true then (1 : ℤ) else -1) = -((Finset.univ.filter (fun i : Fin M => ¬ w i = true)).card : ℤ) := by
      rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℤ)) (fun i hi => by
          split_ifs with h'
          · exact absurd h' (Finset.mem_filter.mp hi).2
          · rfl),
        Finset.sum_const, nsmul_eq_mul]; ring
    have hcard : (Finset.univ.filter (fun i : Fin M => w i = true)).card +
        (Finset.univ.filter (fun i : Fin M => ¬ w i = true)).card = M := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    have hcardZ : ((Finset.univ.filter (fun i : Fin M => w i = true)).card : ℤ) +
        ((Finset.univ.filter (fun i : Fin M => ¬ w i = true)).card : ℤ) = (M : ℤ) := by exact_mod_cast hcard
    linarith only [hsplit, h1, h2, hcardZ]
  have hpos_eq : ssrwPos M w = ∑ i : Fin M, (if w i = true then (1 : ℤ) else -1) := by
    unfold ssrwPos ssrwStep
    simp only [Fin.is_lt, Finset.filter_true]
  rw [hpos_eq, hsum]; unfold ssrwHeads_st; push_cast; ring

private theorem ssrwProb_heads_ge_eq_binom_tail_st (M d : ℕ) :
    ssrwProb M (fun w => d ≤ ssrwHeads_st w) =
      ∑ k ∈ (Finset.range (M + 1)).filter (fun k => d ≤ k),
        ((Nat.choose M k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ M := by
  unfold ssrwProb
  rw [← Finset.sum_mul, div_eq_mul_inv, ← one_div, one_div_pow]
  congr 1
  rw [← Nat.cast_sum]
  congr 1
  have hpart : (@Finset.filter (Fin M → Bool) (fun w => d ≤ ssrwHeads_st w)
        (fun a => Classical.propDecidable _) Finset.univ).card =
      ∑ k ∈ (Finset.range (M + 1)).filter (fun k => d ≤ k),
        ((Finset.univ : Finset (Fin M → Bool)).filter (fun w => ssrwHeads_st w = k)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · intro h
        refine ⟨ssrwHeads_st w, ⟨?_, h⟩, rfl⟩
        unfold ssrwHeads_st
        have hle : (Finset.univ.filter (fun i : Fin M => w i = true)).card ≤ (Finset.univ : Finset (Fin M)).card :=
          Finset.card_filter_le _ _
        rw [Finset.card_univ, Fintype.card_fin] at hle; omega
      · rintro ⟨k, ⟨_, hdk⟩, rfl⟩; exact hdk
    · intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro w hw1 hw2
      exact hne ((Finset.mem_filter.mp hw1).2.symm.trans (Finset.mem_filter.mp hw2).2)
  rw [hpart]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcard_k : ((Finset.univ : Finset (Fin M → Bool)).filter (fun w => ssrwHeads_st w = k)).card =
      ((Finset.univ : Finset (Fin M)).powersetCard k).card := by
    refine Finset.card_bij (fun w _ => Finset.univ.filter (fun i : Fin M => w i = true)) ?_ ?_ ?_
    · intro w hw
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hw).2⟩
    · intro w₁ _ w₂ _ heq
      funext i
      have hiff : w₁ i = true ↔ w₂ i = true := by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using Finset.ext_iff.mp heq i
      cases h1 : w₁ i <;> cases h2 : w₂ i <;> simp_all
    · intro s hs
      refine ⟨fun i => decide (i ∈ s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · unfold ssrwHeads_st
        have hfeq : Finset.univ.filter (fun i : Fin M => decide (i ∈ s) = true) = s := by
          ext i; simp
        rw [hfeq]; exact (Finset.mem_powersetCard.mp hs).2
      · ext i; simp
  rw [hcard_k, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private theorem ssrwHeads_not_st {Δ : ℕ} (w : Fin Δ → Bool) :
    ssrwHeads_st (fun i => !(w i)) = Δ - ssrwHeads_st w := by
  unfold ssrwHeads_st
  dsimp only
  have h1 : Finset.univ.filter (fun i : Fin Δ => (!w i) = true) =
      Finset.univ.filter (fun i : Fin Δ => ¬ (w i = true)) := by
    ext i; cases w i <;> simp
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin Δ)))
    (p := fun i => w i = true)
  rw [Finset.card_univ, Fintype.card_fin] at h2
  rw [h1]; omega

/-- Exact symmetry lower bound: `1 / 2 ≤ ssrwProb Δ (fun w => (Δ + 1) / 2 ≤ ssrwHeads_st w)`. -/
private theorem ssrwProb_heads_ge_half_st (Δ : ℕ) :
    (1 / 2 : ℝ) ≤ ssrwProb Δ (fun w => (Δ + 1) / 2 ≤ ssrwHeads_st w) := by
  have hflip : ssrwProb Δ (fun w => (Δ + 1) / 2 ≤ ssrwHeads_st w) =
      ssrwProb Δ (fun w => (Δ + 1) / 2 ≤ Δ - ssrwHeads_st w) := by
    unfold ssrwProb; congr 2
    refine Finset.card_bij (fun w _ => fun i => !(w i)) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rw [ssrwHeads_not_st w]
      have hle : ssrwHeads_st w ≤ Δ := by
        unfold ssrwHeads_st
        exact le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_univ, Fintype.card_fin])
      omega
    · intro w₁ _ w₂ _ h; funext i
      have hi := congrFun h i; cases h1 : w₁ i <;> cases h2 : w₂ i <;> simp_all
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine ⟨fun i => !(v i), ?_, by funext i; simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ssrwHeads_not_st v]
      exact hv
  have hunion : (1 : ℝ) ≤ ssrwProb Δ (fun w => (Δ + 1) / 2 ≤ ssrwHeads_st w) +
      ssrwProb Δ (fun w => (Δ + 1) / 2 ≤ Δ - ssrwHeads_st w) := by
    have hcov : ssrwProb Δ (fun _ => True) ≤ ssrwProb Δ (fun w => (Δ + 1) / 2 ≤ ssrwHeads_st w ∨
        (Δ + 1) / 2 ≤ Δ - ssrwHeads_st w) := by
      refine ssrwProb_mono Δ fun w _ => ?_
      have hle : ssrwHeads_st w ≤ Δ := by
        unfold ssrwHeads_st
        exact le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_univ, Fintype.card_fin])
      omega
    have htrue : ssrwProb Δ (fun _ => True) = 1 := by
      unfold ssrwProb; simp [Fintype.card_pi, Fintype.card_bool]
    linarith only [hcov, htrue, ssrwProb_union_le Δ (fun w => (Δ + 1) / 2 ≤ ssrwHeads_st w)
      (fun w => (Δ + 1) / 2 ≤ Δ - ssrwHeads_st w)]
  linarith only [hflip, hunion]

private theorem ssrwProb_cast_st {N₁ N₂ : ℕ} (h : N₁ = N₂)
    (P : (Fin N₁ → Bool) → Prop) (Q : (Fin N₂ → Bool) → Prop)
    (hPQ : ∀ u, P u ↔ Q (fun i => u (Fin.cast h.symm i))) :
    ssrwProb N₁ P = ssrwProb N₂ Q := by
  subst h; exact ssrwProb_congr _ hPQ

private theorem ssrwHeads_cast_st {N₁ N₂ : ℕ} (h : N₁ = N₂) (u : Fin N₁ → Bool) :
    ssrwHeads_st (fun i : Fin N₂ => u (Fin.cast h.symm i)) = ssrwHeads_st u := by
  subst h; rfl

/-- **Sharp Negative-Binomial Moderate-Deviation Lower Bound (`syrSumLaw_moderate_dev_lower_st`)**:
reduced in 40 lines to `ssrwProb_moderate_dev_lower_st` via the exact Pascal hitting-time identity! -/
private theorem syrSumLaw_moderate_dev_lower_st {d : ℕ} (hd : 16 ≤ d)
    {η μ δ : ℝ} (hη0 : 0 < η) (hη4 : η ≤ 1 / 4)
    (hδ : 32 * Real.sqrt (d : ℝ) ≤ δ)
    (hμδ : |μ| + δ ≤ (η / 16) * (d : ℝ)) :
    (3 / 8 : ℝ) * Real.exp (-((1 + η) * μ ^ 2 / (4 * (d : ℝ)) +
        8 * (|μ| + 4) / Real.sqrt (d : ℝ))) ≤
      syrSumLaw d (fun S => |(2 * (d : ℝ) - (S : ℝ)) - μ| ≤ δ) := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hrt_d_ge4 : (4 : ℝ) ≤ Real.sqrt (d : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
  have hδ_pos : 0 < δ := by linarith only [hδ, hrt_d_ge4]
  have hδ_ge128 : 128 ≤ δ := by linarith only [hδ, hrt_d_ge4]
  have hηd_ge : 128 ≤ (η / 16) * (d : ℝ) := by linarith only [hμδ, hδ_ge128, abs_nonneg μ]
  -- Choose `M₁ = ⌊2 d - μ - δ⌋₊ + 1` and `Δ = ⌊2 δ⌋₊ - 2`, so `(M₁, M₁ + Δ] ⊆ [2d - μ - δ, 2d - μ + δ]`.
  set M₁ : ℕ := ⌊2 * (d : ℝ) - μ - δ⌋₊ + 1
  set Δ : ℕ := ⌊2 * δ⌋₊ - 2
  have h2d_sub_nn : 0 ≤ 2 * (d : ℝ) - μ - δ := by
    have h1 := le_abs_self μ; nlinarith only [h1, hμδ, hη4, hd_pos]
  have hM₁_lo : 2 * (d : ℝ) - μ - δ < (M₁ : ℝ) := by
    dsimp only [M₁]; push_cast; exact Nat.lt_floor_add_one _
  have hM₁_hi : (M₁ : ℝ) ≤ 2 * (d : ℝ) - μ - δ + 1 := by
    dsimp only [M₁]; push_cast; linarith only [Nat.floor_le h2d_sub_nn]
  have hΔ_lo : 2 * δ - 3 < (Δ : ℝ) := by
    have h2δ_ge : 2 ≤ ⌊2 * δ⌋₊ := Nat.le_floor (by norm_num; linarith only [hδ_ge128])
    dsimp only [Δ]; rw [Nat.cast_sub h2δ_ge]
    have := Nat.lt_floor_add_one (2 * δ); push_cast; linarith only [this]
  have hΔ_hi : (Δ : ℝ) ≤ 2 * δ - 2 := by
    have h2δ_ge : 2 ≤ ⌊2 * δ⌋₊ := Nat.le_floor (by norm_num; linarith only [hδ_ge128])
    dsimp only [Δ]; rw [Nat.cast_sub h2δ_ge]
    have := Nat.floor_le (by linarith only [hδ_pos] : 0 ≤ 2 * δ); push_cast; linarith only [this]
  have hM₁_ge_d : (2 - η / 8) * (d : ℝ) ≤ (M₁ : ℝ) := by
    have := le_abs_self μ; nlinarith only [hM₁_lo, hμδ, this, hd_pos, hηd_ge]
  have hM₁_le_3d : (M₁ : ℝ) ≤ 3 * (d : ℝ) := by
    have h1 := neg_le_abs μ
    have hμ_le : |μ| ≤ (η / 16) * (d : ℝ) := by linarith only [hμδ, hδ_pos]
    nlinarith only [hM₁_hi, hμ_le, h1, hη4, hd_pos, hδ_ge128]
  have hM₁_pos : 1 ≤ M₁ := by omega
  have hΔ_pos : 1 ≤ Δ := by
    have : (1 : ℝ) < (Δ : ℝ) := by linarith only [hΔ_lo, hδ_ge128]
    exact_mod_cast this.le
  -- Step 1: `(M₁, M₁ + Δ] ⊆ {S | |(2d - S) - μ| ≤ δ}`, hence `syrSumLaw d (...) ≥ ssrwProb (M₁ + Δ) (d ≤ heads) - ssrwProb M₁ (d ≤ heads)`.
  have hsub_law : ssrwProb (M₁ + Δ) (fun w => d ≤ ssrwHeads_st w) -
        ssrwProb M₁ (fun w => d ≤ ssrwHeads_st w) ≤
      syrSumLaw d (fun S => |(2 * (d : ℝ) - (S : ℝ)) - μ| ≤ δ) := by
    rw [ssrwProb_heads_ge_eq_binom_tail_st, ssrwProb_heads_ge_eq_binom_tail_st,
      ← syrSumProb_range_eq_binom_tail_st hd1 (M₁ + Δ), ← syrSumProb_range_eq_binom_tail_st hd1 M₁]
    have hdiff_eq : (∑ S ∈ Finset.range (M₁ + Δ + 1), syrSumProb d S) -
          (∑ S ∈ Finset.range (M₁ + 1), syrSumProb d S) =
        syrSumLawTrunc d (fun S => M₁ < S ∧ S ≤ M₁ + Δ) (M₁ + Δ + 1) := by
      unfold syrSumLawTrunc
      set F := @Finset.filter ℕ (fun S => M₁ < S ∧ S ≤ M₁ + Δ) (fun a => Classical.propDecidable _)
        (Finset.range (M₁ + Δ + 1))
      have hpart : F ∪ Finset.range (M₁ + 1) = Finset.range (M₁ + Δ + 1) := by
        ext S; simp only [F, Finset.mem_union, Finset.mem_filter, Finset.mem_range]; omega
      have hdisj : Disjoint F (Finset.range (M₁ + 1)) := by
        rw [Finset.disjoint_left]; intro S h1 h2
        simp only [F, Finset.mem_filter, Finset.mem_range] at h1 h2; omega
      have hadd := Finset.sum_union hdisj (f := syrSumProb d)
      rw [hpart] at hadd; linarith only [hadd]
    rw [hdiff_eq]
    refine le_trans (syrSumLawTrunc_le_syrSumLaw d _ (M₁ + Δ + 1)) (syrSumLaw_mono d fun S hS => ?_)
    have hS_lo : (M₁ : ℝ) < (S : ℝ) := Nat.cast_lt.mpr hS.1
    have hS_hi : (S : ℝ) ≤ (M₁ : ℝ) + (Δ : ℝ) := by exact_mod_cast hS.2
    exact abs_le.mpr ⟨by linarith only [hS_hi, hM₁_hi, hΔ_hi], by linarith only [hS_lo, hM₁_lo]⟩
  -- Step 2: Express difference as slice intersection on `M₁ + Δ` and factor via `ssrwProb_blocks_all_st`!
  set r : ℕ := (Δ + 1) / 2
  have hfac_ge : ssrwProb M₁ (fun u => d - r ≤ ssrwHeads_st u ∧ ssrwHeads_st u < d) *
        ssrwProb Δ (fun v => r ≤ ssrwHeads_st v) ≤
      ssrwProb (M₁ + Δ) (fun w => d ≤ ssrwHeads_st w) -
        ssrwProb M₁ (fun w => d ≤ ssrwHeads_st w) := by
    have hslice_pref : ssrwProb M₁ (fun w => d ≤ ssrwHeads_st w) =
        ssrwProb (M₁ + Δ) (fun w => d ≤ ssrwHeads_st (ssrwSlice_st 0 M₁ (by omega) w)) :=
      (ssrwProb_slice_eq_st (N := M₁ + Δ) (a := 0) (d := M₁) (by omega) _).symm
    have hheads_split : ∀ w : Fin (M₁ + Δ) → Bool,
        ssrwHeads_st w = ssrwHeads_st (ssrwSlice_st 0 M₁ (by omega) w) +
          ssrwHeads_st (ssrwSlice_st M₁ Δ (by omega) w) := by
      intro w
      have hpos := ssrwPos_slice_st (N := M₁ + Δ) (a := M₁) (d := Δ) (k := Δ) le_rfl le_rfl w
      have hpos0 := ssrwPos_slice_st (N := M₁ + Δ) (a := 0) (d := M₁) (k := M₁) (by omega) le_rfl w
      simp only [zero_add, ssrwPos_zero, sub_zero] at hpos0
      have h1 := ssrwPos_eq_two_heads_sub_st w
      have h2 := ssrwPos_eq_two_heads_sub_st (ssrwSlice_st 0 M₁ (by omega) w)
      have h3 := ssrwPos_eq_two_heads_sub_st (ssrwSlice_st M₁ Δ (by omega) w)
      have heqR : (ssrwPos (M₁ + Δ) w : ℝ) =
          (ssrwPos M₁ (ssrwSlice_st 0 M₁ (by omega) w) : ℝ) +
          (ssrwPos Δ (ssrwSlice_st M₁ Δ (by omega) w) : ℝ) := by
        have : ssrwPos (M₁ + Δ) w = ssrwPos M₁ w + ssrwPos Δ (ssrwSlice_st M₁ Δ (by omega) w) := by omega
        rw [this, ← hpos0]; push_cast; ring
      rw [h1, h2, h3, Nat.cast_add] at heqR
      have hcast : ((ssrwHeads_st w : ℕ) : ℝ) =
          ((ssrwHeads_st (ssrwSlice_st 0 M₁ (by omega) w) +
            ssrwHeads_st (ssrwSlice_st M₁ Δ (by omega) w) : ℕ) : ℝ) := by
        push_cast; linarith only [heqR]
      exact_mod_cast hcast
    have hdiff_prob : ssrwProb (M₁ + Δ) (fun w =>
          ssrwHeads_st (ssrwSlice_st 0 M₁ (by omega) w) < d ∧ d ≤ ssrwHeads_st w) =
        ssrwProb (M₁ + Δ) (fun w => d ≤ ssrwHeads_st w) -
          ssrwProb (M₁ + Δ) (fun w => d ≤ ssrwHeads_st (ssrwSlice_st 0 M₁ (by omega) w)) := by
      unfold ssrwProb
      rw [← sub_div]
      congr 1
      set F1 := @Finset.filter (Fin (M₁ + Δ) → Bool)
        (fun w => ssrwHeads_st (ssrwSlice_st 0 M₁ (by omega) w) < d ∧ d ≤ ssrwHeads_st w)
        (fun a => Classical.propDecidable _) Finset.univ
      set F2 := @Finset.filter (Fin (M₁ + Δ) → Bool)
        (fun w => d ≤ ssrwHeads_st (ssrwSlice_st 0 M₁ (by omega) w))
        (fun a => Classical.propDecidable _) Finset.univ
      set F3 := @Finset.filter (Fin (M₁ + Δ) → Bool)
        (fun w => d ≤ ssrwHeads_st w) (fun a => Classical.propDecidable _) Finset.univ
      have hpart : F1 ∪ F2 = F3 := by
        ext w; simp only [F1, F2, F3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hheads_split w]; omega
      have hdisj : Disjoint F1 F2 := by
        rw [Finset.disjoint_left]; intro w h1 h2
        simp only [F1, F2, Finset.mem_filter] at h1 h2; omega
      have hadd := Finset.card_union_of_disjoint hdisj
      rw [hpart] at hadd
      have haddR : (F1.card : ℝ) + (F2.card : ℝ) = (F3.card : ℝ) := by exact_mod_cast hadd.symm
      linarith only [haddR]
    rw [hslice_pref, ← hdiff_prob]
    let ck : ℕ → ℕ := fun s => if s = 0 then 0 else if s = 1 then M₁ else M₁ + Δ
    let Pblk : (s : ℕ) → (Fin (ck (s + 1) - ck s) → Bool) → Prop := fun s u =>
      if s = 0 then (d - r ≤ ssrwHeads_st u ∧ ssrwHeads_st u < d) else (r ≤ ssrwHeads_st u)
    have hprod := ssrwProb_blocks_all_st (N := M₁ + Δ) 2 ck
      (fun s hs => by interval_cases s <;> simp [ck]) (by simp [ck]) Pblk
    rw [Finset.prod_range_succ, Finset.prod_range_one] at hprod
    have hck10 : ck (0 + 1) - ck 0 = M₁ := by simp [ck]
    have hck21 : ck (1 + 1) - ck 1 = Δ := by simp [ck]
    have hprod_eq : ssrwProb (ck (0 + 1) - ck 0) (Pblk 0) * ssrwProb (ck (1 + 1) - ck 1) (Pblk 1) =
        ssrwProb M₁ (fun u => d - r ≤ ssrwHeads_st u ∧ ssrwHeads_st u < d) *
          ssrwProb Δ (fun v => r ≤ ssrwHeads_st v) :=
      congrArg₂ (· * ·)
        (ssrwProb_cast_st hck10 (Pblk 0) (fun u => d - r ≤ ssrwHeads_st u ∧ ssrwHeads_st u < d) fun u => by
          simp only [Pblk, ↓reduceIte, ssrwHeads_cast_st hck10 u])
        (ssrwProb_cast_st hck21 (Pblk 1) (fun v => r ≤ ssrwHeads_st v) fun u => by
          simp only [Pblk, one_ne_zero, ↓reduceIte, ssrwHeads_cast_st hck21 u])
    rw [← hprod_eq, ← hprod]
    refine ssrwProb_mono (M₁ + Δ) fun w hw => ?_
    have h0 := hw 0 (by decide)
    have h1 := hw 1 (by decide)
    simp only [Pblk, ↓reduceIte, one_ne_zero] at h0 h1
    have h0_eq : ssrwHeads_st (ssrwSlice_st (ck 0) (ck (0 + 1) - ck 0) (by simp [ck]) w) =
        ssrwHeads_st (ssrwSlice_st 0 M₁ (by omega) w) := by
      have := ssrwHeads_cast_st hck10 (ssrwSlice_st (ck 0) (ck (0 + 1) - ck 0) (by simp [ck]) w)
      rw [← this]; congr 1
    have h1_eq : ssrwHeads_st (ssrwSlice_st (ck 1) (ck (1 + 1) - ck 1) (by simp [ck]) w) =
        ssrwHeads_st (ssrwSlice_st M₁ Δ (by omega) w) := by
      have := ssrwHeads_cast_st hck21 (ssrwSlice_st (ck 1) (ck (1 + 1) - ck 1) (by simp [ck]) w)
      rw [← this]; congr 1
    rw [h0_eq] at h0; rw [h1_eq] at h1
    rw [hheads_split w]
    exact ⟨h0.2, by omega⟩
  -- Step 3: Apply `ssrwProb_moderate_dev_lower_st` to the first factor and `ssrwProb_heads_ge_half_st` to the second!
  have hhalf := ssrwProb_heads_ge_half_st Δ
  have hr_lo : δ - 2 < (r : ℝ) := by
    have h1 : 2 * r ≥ Δ := by dsimp only [r]; omega
    have h1R : (Δ : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast h1
    linarith only [h1R, hΔ_lo]
  have hr_hi : (r : ℝ) ≤ δ := by
    have h1 : 2 * r ≤ Δ + 1 := by dsimp only [r]; omega
    have h1R : 2 * (r : ℝ) ≤ (Δ : ℝ) + 1 := by exact_mod_cast h1
    linarith only [h1R, hΔ_hi]
  have hr_le_d : r ≤ d := by
    have : (r : ℝ) ≤ (d : ℝ) := by nlinarith only [hr_hi, hμδ, abs_nonneg μ, hη4, hd_pos]
    exact_mod_cast this
  set μ' : ℝ := 2 * (d : ℝ) - (r : ℝ) - 1 - (M₁ : ℝ)
  set δ' : ℝ := (r : ℝ) - 2
  have hμ'_diff : |μ' - μ| ≤ 4 := by
    exact abs_le.mpr ⟨by linarith only [hr_hi, hM₁_hi], by linarith only [hr_lo, hM₁_lo]⟩
  have hM₁_rt_le : Real.sqrt (M₁ : ℝ) ≤ 2 * Real.sqrt (d : ℝ) := by
    calc Real.sqrt (M₁ : ℝ) ≤ Real.sqrt (4 * (d : ℝ)) := Real.sqrt_le_sqrt (by linarith only [hM₁_le_3d, hd_pos])
      _ = 2 * Real.sqrt (d : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt (4 : ℝ) = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hM₁_rt_ge : Real.sqrt (d : ℝ) ≤ Real.sqrt (M₁ : ℝ) :=
    Real.sqrt_le_sqrt (by nlinarith only [hM₁_ge_d, hη4, hd_pos])
  have hsub_A : ssrwProb M₁ (fun u => |(ssrwPos M₁ u : ℝ) - μ'| ≤ 2 * Real.sqrt (M₁ : ℝ)) ≤
      ssrwProb M₁ (fun u => d - r ≤ ssrwHeads_st u ∧ ssrwHeads_st u < d) := by
    refine ssrwProb_mono M₁ fun u hu => ?_
    have hle_δ' : |(ssrwPos M₁ u : ℝ) - μ'| ≤ δ' :=
      le_trans hu (by linarith only [hM₁_rt_le, hr_lo, hδ, hrt_d_ge4])
    rw [ssrwPos_eq_two_heads_sub_st u] at hle_δ'
    rcases abs_le.mp hle_δ' with ⟨hlo, hhi⟩
    have h1 : ((d - r : ℕ) : ℝ) ≤ (ssrwHeads_st u : ℝ) := by
      rw [Nat.cast_sub hr_le_d]; linarith only [hlo]
    have h2 : (ssrwHeads_st u : ℝ) < (d : ℝ) := by linarith only [hhi]
    exact ⟨Nat.cast_le.mp h1, Nat.cast_lt.mp h2⟩
  have hmod := ssrwProb_moderate_dev_lower_st (d := M₁) hM₁_pos (η := η / 2) (μ := μ')
    (by positivity) (by linarith only [hη4])
    (by
      have hμ'_abs : |μ'| ≤ |μ| + 4 := by
        have := abs_add_le μ (μ' - μ); rw [add_sub_cancel] at this; linarith only [this, hμ'_diff]
      have hM₁_ge_half : (7 / 4 : ℝ) * (d : ℝ) ≤ (M₁ : ℝ) := by nlinarith only [hM₁_ge_d, hη4, hd_pos]
      nlinarith only [hμ'_abs, hμδ, hδ_ge128, hM₁_ge_half, hη0])
  -- Step 4: Compare the exponent of `hmod` with the target exponent!
  have hexp_le : (1 + η / 2) * μ' ^ 2 / (2 * (M₁ : ℝ)) + 4 * |μ'| / Real.sqrt (M₁ : ℝ) ≤
      (1 + η) * μ ^ 2 / (4 * (d : ℝ)) + 8 * (|μ| + 4) / Real.sqrt (d : ℝ) := by
    have hμ'_abs : |μ'| ≤ |μ| + 4 := by
      have := abs_add_le μ (μ' - μ); rw [add_sub_cancel] at this; linarith only [this, hμ'_diff]
    have hM₁_posR : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁_pos
    have h1_ratio : (1 + η / 2) / (2 * (M₁ : ℝ)) ≤ (1 + η) / (4 * (d : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hcoef : (1 + η / 2) * 2 ≤ (1 + η) * (2 - η / 8) := by nlinarith only [hη0, hη4]
      nlinarith only [hcoef, hM₁_ge_d, hd_pos, hη0]
    have hsq_le : μ' ^ 2 ≤ μ ^ 2 + 8 * |μ| + 16 := by
      have h1 : μ' ^ 2 = |μ'| ^ 2 := (sq_abs μ').symm
      have h2 : |μ'| ^ 2 ≤ (|μ| + 4) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hμ'_abs 2
      have h3 : (|μ| + 4) ^ 2 = |μ| ^ 2 + 8 * |μ| + 16 := by ring
      rw [sq_abs] at h3; linarith only [h1, h2, h3]
    have hterm1 : (1 + η / 2) * μ' ^ 2 / (2 * (M₁ : ℝ)) ≤
        (1 + η) * μ ^ 2 / (4 * (d : ℝ)) + 4 * (|μ| + 4) / Real.sqrt (d : ℝ) := by
      have ha : (1 + η / 2) * μ' ^ 2 / (2 * (M₁ : ℝ)) = ((1 + η / 2) / (2 * (M₁ : ℝ))) * μ' ^ 2 := by ring
      rw [ha]
      have hb : ((1 + η / 2) / (2 * (M₁ : ℝ))) * μ' ^ 2 ≤
          ((1 + η) / (4 * (d : ℝ))) * (μ ^ 2 + 8 * |μ| + 16) :=
        mul_le_mul h1_ratio hsq_le (sq_nonneg _) (by positivity)
      have hc : ((1 + η) / (4 * (d : ℝ))) * (8 * |μ| + 16) ≤ 4 * (|μ| + 4) / Real.sqrt (d : ℝ) := by
        have hrt_le_d : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
          have : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
          nlinarith only [this, hrt_d_ge4]
        have hinv : 1 / (d : ℝ) ≤ 1 / Real.sqrt (d : ℝ) :=
          one_div_le_one_div_of_le (Real.sqrt_pos.mpr hd_pos) hrt_le_d
        have h1 : ((1 + η) / (4 * (d : ℝ))) * (8 * |μ| + 16) =
            (1 + η) * (2 * |μ| + 4) * (1 / (d : ℝ)) := by ring
        have h2 : 4 * (|μ| + 4) / Real.sqrt (d : ℝ) = (4 * |μ| + 16) * (1 / Real.sqrt (d : ℝ)) := by ring
        rw [h1, h2]
        exact mul_le_mul (by nlinarith only [hη4, abs_nonneg μ]) hinv (by positivity) (by positivity)
      have hd_eq : ((1 + η) / (4 * (d : ℝ))) * (μ ^ 2 + 8 * |μ| + 16) =
          (1 + η) * μ ^ 2 / (4 * (d : ℝ)) + ((1 + η) / (4 * (d : ℝ))) * (8 * |μ| + 16) := by ring
      linarith only [hb, hc, hd_eq]
    have hterm2 : 4 * |μ'| / Real.sqrt (M₁ : ℝ) ≤ 4 * (|μ| + 4) / Real.sqrt (d : ℝ) := by
      exact div_le_div₀ (by positivity) (by linarith only [hμ'_abs]) (Real.sqrt_pos.mpr hd_pos) hM₁_rt_ge
    linarith only [hterm1, hterm2,
      show 4 * (|μ| + 4) / Real.sqrt (d : ℝ) + 4 * (|μ| + 4) / Real.sqrt (d : ℝ) =
        8 * (|μ| + 4) / Real.sqrt (d : ℝ) by ring]
  have h1 : (3 / 4 : ℝ) * Real.exp (-((1 + η) * μ ^ 2 / (4 * (d : ℝ)) +
        8 * (|μ| + 4) / Real.sqrt (d : ℝ))) ≤
      ssrwProb M₁ (fun u => d - r ≤ ssrwHeads_st u ∧ ssrwHeads_st u < d) :=
    le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hexp_le)) (by norm_num))
      (le_trans hmod hsub_A)
  have h2 := mul_le_mul h1 hhalf (by norm_num) (ssrwProb_nonneg _ _)
  linarith only [h2, hfac_ge, hsub_law]

/-- **Syracuse Tuple Discrete-Energy Tail (`syrTupleLaw_gridEnergy_tail_st`)**:
for any `m ≥ 1`, `δ ∈ (0, 1]`, and `k ≥ 16` with `200000 * m * log log k / δ^2 ≤ k`,
`syrTupleLaw k (gridEnergy m (walk(sb j) / walkLILScale k) > 1 + δ) ≤ C(m, δ) * (log k)^{-(1 + δ/4)}`. -/
private theorem syrTupleLaw_gridEnergy_tail_st {m k : ℕ} (hm : 1 ≤ m) (hk : 16 ≤ k)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hkm : 200000 * (m : ℝ) * Real.log (Real.log (k : ℝ)) / δ ^ 2 ≤ (k : ℝ))
    (hk_big : 32 * (m : ℝ) / δ ≤ (k : ℝ)) :
    let sb : ℕ → ℕ := fun j => j * k / m
    let M : ℕ := ⌈24 * (m : ℝ) / δ⌉₊ + 2
    syrTupleLaw k (fun u => 1 + δ <
        gridEnergy m (fun j => (2 * ((sb j : ℕ) : ℝ) - ((u.take (sb j)).sum : ℝ)) / walkLILScale k)) ≤
      (m : ℝ) * (2 * Real.exp (-(2 * Real.log (Real.log (k : ℝ))))) +
      (2 * (M : ℝ)) ^ m * (Real.log (k : ℝ)) ^ (-(1 + δ / 4)) := by
  intro sb M
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have hll_pos : 0 < Real.log (Real.log (k : ℝ)) := log_log_pos_of_ge_16_st hk
  have hsc_pos : 0 < walkLILScale k := walkLILScale_pos_st hk
  have hsc_sq : walkLILScale k ^ 2 = 4 * (k : ℝ) * Real.log (Real.log (k : ℝ)) := by
    unfold walkLILScale; exact Real.sq_sqrt (by positivity)
  have hkd : 32 * (m : ℝ) ≤ (k : ℝ) * δ := (div_le_iff₀ hδ0).mp hk_big
  have hsb_inc : ∀ j < m, sb j < sb (j + 1) := by
    intro j _
    dsimp only [sb]
    have hkm2 : 2 * m ≤ k := by
      have : 2 * (m : ℝ) ≤ (k : ℝ) := by nlinarith only [hkd, hδ0, hδ1, hm_pos]
      exact_mod_cast this
    have hle : j * k + m ≤ (j + 1) * k := by nlinarith
    have h1 := Nat.div_le_div_right (c := m) hle
    rw [Nat.add_div_right _ (by omega)] at h1; omega
  have hsbm : sb m = k := by dsimp only [sb]; exact Nat.mul_div_cancel_left k (by omega)
  have hd_hi : ∀ j : Fin m, ((sb (j.val + 1) - sb j.val : ℕ) : ℝ) ≤ (k : ℝ) / (m : ℝ) + 1 := by
    intro j
    have hlt := hsb_inc j.val j.isLt
    rw [Nat.cast_sub hlt.le]
    have hhi : (sb (j.val + 1) : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) * (k : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]; exact_mod_cast Nat.div_mul_le_self ((j.val + 1) * k) m
    have hlo : (j.val : ℝ) * (k : ℝ) / (m : ℝ) - 1 < (sb j.val : ℝ) := by
      have hdiv := Nat.div_add_mod (j.val * k) m
      have hmod := Nat.mod_lt (j.val * k) (show 0 < m by omega)
      have h1 : j.val * k < m * (j.val * k / m) + m := by omega
      have h1R : (j.val : ℝ) * (k : ℝ) < (m : ℝ) * (sb j.val : ℝ) + (m : ℝ) := by exact_mod_cast h1
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hm_pos]; linarith only [h1R]
    have hsub : ((j.val + 1 : ℕ) : ℝ) * (k : ℝ) / (m : ℝ) - (j.val : ℝ) * (k : ℝ) / (m : ℝ) = (k : ℝ) / (m : ℝ) := by
      push_cast; ring
    linarith only [hhi, hlo, hsub]
  have hd_lo : ∀ j : Fin m, (k : ℝ) / (2 * (m : ℝ)) ≤ ((sb (j.val + 1) - sb j.val : ℕ) : ℝ) := by
    intro j
    have hlt := hsb_inc j.val j.isLt
    rw [Nat.cast_sub hlt.le]
    have hlo : ((j.val + 1 : ℕ) : ℝ) * (k : ℝ) / (m : ℝ) - 1 < (sb (j.val + 1) : ℝ) := by
      have hdiv := Nat.div_add_mod ((j.val + 1) * k) m
      have hmod := Nat.mod_lt ((j.val + 1) * k) (show 0 < m by omega)
      have h1 : (j.val + 1) * k < m * ((j.val + 1) * k / m) + m := by omega
      have h1R : ((j.val + 1 : ℕ) : ℝ) * (k : ℝ) < (m : ℝ) * (sb (j.val + 1) : ℝ) + (m : ℝ) := by exact_mod_cast h1
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hm_pos]; linarith only [h1R]
    have hhi : (sb j.val : ℝ) ≤ (j.val : ℝ) * (k : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]; exact_mod_cast Nat.div_mul_le_self (j.val * k) m
    have hsub : ((j.val + 1 : ℕ) : ℝ) * (k : ℝ) / (m : ℝ) - (j.val : ℝ) * (k : ℝ) / (m : ℝ) = (k : ℝ) / (m : ℝ) := by
      push_cast; ring
    have h2m : 1 ≤ (k : ℝ) / (2 * (m : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith only [hkd, hδ0, hδ1, hm_pos]
    have hhalf : (k : ℝ) / (m : ℝ) = 2 * ((k : ℝ) / (2 * (m : ℝ))) := by ring
    linarith only [hlo, hhi, hsub, h2m, hhalf]
  let Z : Fin m → List ℕ → ℝ := fun j u =>
    Real.sqrt (m : ℝ) *
      (2 * ((sb (j.val + 1) - sb j.val : ℕ) : ℝ) -
        (((u.drop (sb j.val)).take (sb (j.val + 1) - sb j.val)).sum : ℝ)) / walkLILScale k
  have hsum_Z : ∀ u : List ℕ,
      gridEnergy m (fun j => (2 * ((sb j : ℕ) : ℝ) - ((u.take (sb j)).sum : ℝ)) / walkLILScale k) =
        ∑ j : Fin m, (Z j u) ^ 2 := by
    intro u
    unfold gridEnergy
    rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hlt := hsb_inc j.val j.isLt
    have htake : (u.take (sb (j.val + 1))).sum =
        (u.take (sb j.val)).sum + ((u.drop (sb j.val)).take (sb (j.val + 1) - sb j.val)).sum := by
      have h1 : u.take (sb (j.val + 1)) = u.take (sb j.val) ++ (u.drop (sb j.val)).take (sb (j.val + 1) - sb j.val) := by
        rw [← List.take_add, Nat.add_sub_of_le hlt.le]
      rw [h1, List.sum_append]
    have hdiff : (2 * ((sb (j.val + 1) : ℕ) : ℝ) - ((u.take (sb (j.val + 1))).sum : ℝ)) -
        (2 * ((sb j.val : ℕ) : ℝ) - ((u.take (sb j.val)).sum : ℝ)) =
        2 * ((sb (j.val + 1) - sb j.val : ℕ) : ℝ) -
          (((u.drop (sb j.val)).take (sb (j.val + 1) - sb j.val)).sum : ℝ) := by
      rw [htake, Nat.cast_add, Nat.cast_sub hlt.le]; ring
    dsimp only [Z]
    rw [← sub_div, hdiff, mul_div_assoc, mul_pow, Real.sq_sqrt hm_pos.le]
  set η_s : ℝ := δ / 12
  have hηs0 : 0 < η_s := by positivity
  have hηs1 : η_s ≤ 1 := by dsimp only [η_s]; linarith only [hδ1]
  have hratio_d : ∀ j : Fin m,
      1 - δ / 6 ≤ (1 - η_s) * ((k : ℝ) / (m : ℝ)) / ((sb (j.val + 1) - sb j.val : ℕ) : ℝ) := by
    intro j
    have hd_pos_j : (0 : ℝ) < ((sb (j.val + 1) - sb j.val : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (by have := hsb_inc j.val j.isLt; omega)
    rw [le_div_iff₀ hd_pos_j]
    have h1 : (1 - δ / 6) * ((sb (j.val + 1) - sb j.val : ℕ) : ℝ) ≤ (1 - δ / 6) * ((k : ℝ) / (m : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (hd_hi j) (by linarith only [hδ1])
    have h2 : 1 ≤ (δ / 12) * ((k : ℝ) / (m : ℝ)) := by
      have h3 : (32 * (m : ℝ)) / (m : ℝ) ≤ ((k : ℝ) * δ) / (m : ℝ) :=
        div_le_div_of_nonneg_right hkd hm_pos.le
      rw [mul_div_cancel_right₀ _ hm_pos.ne'] at h3
      have h4 : ((k : ℝ) * δ) / (m : ℝ) = δ * ((k : ℝ) / (m : ℝ)) := by ring
      linarith only [h3, h4]
    dsimp only [η_s]; nlinarith only [h1, h2, hδ0, hδ1]
  have hx_bound : ∀ (j : Fin m) {b : ℝ}, 0 ≤ b → b ≤ 2 →
      b * walkLILScale k / Real.sqrt (m : ℝ) ≤
        min (1 / 4 : ℝ) (η_s / 4) * ((sb (j.val + 1) - sb j.val : ℕ) : ℝ) := by
    intro j b hb0 hb2
    have hmin : min (1 / 4 : ℝ) (η_s / 4) = η_s / 4 := min_eq_right (by dsimp only [η_s]; linarith only [hδ1])
    rw [hmin]
    have h1 : b * walkLILScale k / Real.sqrt (m : ℝ) ≤ 2 * walkLILScale k / Real.sqrt (m : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb2 hsc_pos.le) (Real.sqrt_nonneg _)
    have hsq : (2 * walkLILScale k / Real.sqrt (m : ℝ)) ^ 2 ≤
        ((η_s / 4) * ((k : ℝ) / (2 * (m : ℝ)))) ^ 2 := by
      rw [div_pow, mul_pow, hsc_sq, Real.sq_sqrt hm_pos.le]
      have hkm' : 200000 * (m : ℝ) * Real.log (Real.log (k : ℝ)) ≤ (k : ℝ) * δ ^ 2 :=
        (div_le_iff₀ (sq_pos_of_pos hδ0)).mp hkm
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkm' hk_pos.le) (sq_nonneg (m : ℝ))
      have hlhs : 2 ^ 2 * (4 * (k : ℝ) * Real.log (Real.log (k : ℝ))) / (m : ℝ) =
          (16 * (m : ℝ) * Real.log (Real.log (k : ℝ)) * (k : ℝ)) / (m : ℝ) ^ 2 := by
        field_simp [hm_pos.ne']; ring
      have hrhs : ((η_s / 4) * ((k : ℝ) / (2 * (m : ℝ)))) ^ 2 =
          (δ ^ 2 * (k : ℝ) * (k : ℝ)) / (9216 * (m : ℝ) ^ 2) := by dsimp only [η_s]; ring
      rw [hlhs, hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [hmul, show 0 ≤ (m : ℝ) * Real.log (Real.log (k : ℝ)) * (k : ℝ) * (m : ℝ) ^ 2 by positivity]
    have h2 : 2 * walkLILScale k / Real.sqrt (m : ℝ) ≤ (η_s / 4) * ((k : ℝ) / (2 * (m : ℝ))) := by
      have hnn1 : 0 ≤ 2 * walkLILScale k / Real.sqrt (m : ℝ) := by positivity
      have hnn2 : 0 ≤ (η_s / 4) * ((k : ℝ) / (2 * (m : ℝ))) := by positivity
      nlinarith only [hsq, hnn1, hnn2]
    exact le_trans (le_trans h1 h2) (mul_le_mul_of_nonneg_left (hd_lo j) (by positivity))
  have hsingle : ∀ (j : Fin m) {b : ℝ}, 0 ≤ b → b ≤ 2 →
      syrSumLaw (sb (j.val + 1) - sb j.val) (fun S =>
          b * walkLILScale k / Real.sqrt (m : ℝ) ≤ |2 * ((sb (j.val + 1) - sb j.val : ℕ) : ℝ) - (S : ℝ)|) ≤
        2 * Real.exp (-((1 - δ / 6) * Real.log (Real.log (k : ℝ)) * b ^ 2)) := by
    intro j b hb0 hb2
    have hd1 : 1 ≤ sb (j.val + 1) - sb j.val := by have := hsb_inc j.val j.isLt; omega
    have hd_pos_j : (0 : ℝ) < ((sb (j.val + 1) - sb j.val : ℕ) : ℝ) := Nat.cast_pos.mpr hd1
    have hsh := syrSumLaw_abs_sharp hηs0 hηs1 hd1 (by positivity) (hx_bound j hb0 hb2)
    refine le_trans hsh (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    have hexp_eq : -(1 - η_s) * (b * walkLILScale k / Real.sqrt (m : ℝ)) ^ 2 /
          (4 * ((sb (j.val + 1) - sb j.val : ℕ) : ℝ)) =
        -(((1 - η_s) * ((k : ℝ) / (m : ℝ)) / ((sb (j.val + 1) - sb j.val : ℕ) : ℝ)) *
          Real.log (Real.log (k : ℝ)) * b ^ 2) := by
      rw [div_pow, mul_pow, hsc_sq, Real.sq_sqrt hm_pos.le]
      field_simp [hm_pos.ne', hd_pos_j.ne']
    rw [hexp_eq]
    refine neg_le_neg ?_
    have hr := hratio_d j
    have hnn : 0 ≤ Real.log (Real.log (k : ℝ)) * b ^ 2 := by positivity
    nlinarith only [hr, hnn]
  -- Extreme single-block tail (`b = 2`):
  have h_ext : ∀ j : Fin m, syrTupleLaw k (fun u => 2 < |Z j u|) ≤
      2 * Real.exp (-(2 * Real.log (Real.log (k : ℝ)))) := by
    intro j
    have hd1 : 1 ≤ sb (j.val + 1) - sb j.val := by have := hsb_inc j.val j.isLt; omega
    have hle1 : syrTupleLaw k (fun u => 2 < |Z j u|) ≤
        syrSumLaw (sb (j.val + 1) - sb j.val) (fun S =>
          2 * walkLILScale k / Real.sqrt (m : ℝ) ≤ |2 * ((sb (j.val + 1) - sb j.val : ℕ) : ℝ) - (S : ℝ)|) := by
      rw [← syrTupleLaw_sum_eq_syrSumLaw_st hd1,
        ← syrTupleLaw_slice_eq_st (m := k) (a := sb j.val) (d := sb (j.val + 1) - sb j.val) hd1
          (by have := mono_le_of_step_st (fun r hr => (hsb_inc r hr).le) (a := j.val + 1) (b := m) j.isLt le_rfl; omega)]
      refine syrTupleLaw_mono k fun u hu => ?_
      dsimp only [Z] at hu
      rw [abs_div, abs_mul, abs_of_pos hsc_pos, abs_of_pos (Real.sqrt_pos.mpr hm_pos),
        lt_div_iff₀ hsc_pos] at hu
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hm_pos)]; linarith only [hu]
    refine le_trans hle1 (le_trans (hsingle j (by norm_num) le_rfl) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)))
    nlinarith only [hδ1, hll_pos]
  -- Joint Cartesian box bound via `syrTupleLaw_block_all_le_prod`:
  have h_box : ∀ b : Fin m → ℝ, (∀ j, 0 ≤ b j ∧ b j ≤ 2) →
      syrTupleLaw k (fun u => ∀ j : Fin m, b j ≤ |Z j u|) ≤
        ∏ j : Fin m, (2 * Real.exp (-((1 - δ / 6) * Real.log (Real.log (k : ℝ)) * (b j) ^ 2))) := by
    intro b hb
    let E : ℕ → ℕ → Prop := fun j S =>
      if hj : j < m then
        b ⟨j, hj⟩ * walkLILScale k / Real.sqrt (m : ℝ) ≤ |2 * ((sb (j + 1) - sb j : ℕ) : ℝ) - (S : ℝ)|
      else True
    have hle1 : syrTupleLaw k (fun u => ∀ j : Fin m, b j ≤ |Z j u|) ≤
        syrTupleLaw k (fun u => ∀ j < m, E j (((u.drop (sb j)).take (sb (j + 1) - sb j)).sum)) := by
      refine syrTupleLaw_mono k fun u hu j hj => ?_
      dsimp only [E]; simp only [hj, ↓reduceDIte]
      have h1 := hu ⟨j, hj⟩
      dsimp only [Z] at h1
      rw [abs_div, abs_mul, abs_of_pos hsc_pos, abs_of_pos (Real.sqrt_pos.mpr hm_pos),
        le_div_iff₀ hsc_pos] at h1
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hm_pos)]; linarith only [h1]
    have hprod := syrTupleLaw_block_all_le_prod (K := m) (m := k) (by omega) hsb_inc hsbm.le E
    rw [← Fin.prod_univ_eq_prod_range] at hprod
    refine le_trans (le_trans hle1 hprod) (finset_prod_le_prod_st Finset.univ _ _ (fun j _ => syrSumLaw_nonneg _ _) fun j _ => ?_)
    have hcongr : syrSumLaw (sb (j.val + 1) - sb j.val) (E j.val) =
        syrSumLaw (sb (j.val + 1) - sb j.val) (fun S =>
          b j * walkLILScale k / Real.sqrt (m : ℝ) ≤ |2 * ((sb (j.val + 1) - sb j.val : ℕ) : ℝ) - (S : ℝ)|) := by
      refine syrSumLaw_congr _ fun S => by dsimp only [E]; simp only [j.isLt, ↓reduceDIte]
    rw [hcongr]
    exact hsingle j (hb j).1 (hb j).2
  -- Invoke `abstract_cartesian_box_energy_tail_st`:
  have habs := abstract_cartesian_box_energy_tail_st (Ω := List ℕ) (P := syrTupleLaw k)
    (fun h => syrTupleLaw_mono k h)
    (fun s E => syrTupleLaw_exists_le_sum (by omega) s E)
    hm hδ0 (c_tail := (1 - δ / 6) * Real.log (Real.log (k : ℝ)))
    (mul_nonneg (by linarith only [hδ1]) hll_pos.le) Z h_ext h_box
  have hcongr : syrTupleLaw k (fun u => 1 + δ <
        gridEnergy m (fun j => (2 * ((sb j : ℕ) : ℝ) - ((u.take (sb j)).sum : ℝ)) / walkLILScale k)) =
      syrTupleLaw k (fun u => 1 + δ < ∑ j : Fin m, (Z j u) ^ 2) := by
    apply le_antisymm
    · refine syrTupleLaw_mono k fun u hu => by rwa [← hsum_Z u]
    · refine syrTupleLaw_mono k fun u hu => by rwa [hsum_Z u]
  rw [hcongr]
  refine le_trans habs (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  rw [Real.rpow_def_of_pos hlogk_pos]
  refine Real.exp_le_exp.mpr ?_
  have hcoef : 1 + δ / 4 ≤ (1 - δ / 6) * (1 + δ / 2) := by nlinarith only [hδ0, hδ1]
  nlinarith only [hcoef, hll_pos]




/-! ### 3b. Piece A (`syrTupleLaw` Upper & Lower Strassen LIL) & Piece B (`[m_base, ⌊c log X⌋₊]`) -/

/-- Centered Syracuse walk sequence `q ↦ 2 q - (u.take q).sum` on a valuation tuple `u : List ℕ`. -/
private noncomputable def syrWalkSeq_st (u : List ℕ) (q : ℕ) : ℝ :=
  2 * (q : ℝ) - ((u.take q).sum : ℝ)

private theorem syrWalkSeq_zero_st (u : List ℕ) : syrWalkSeq_st u 0 = 0 := by
  simp [syrWalkSeq_st]

private theorem syrWalkSeq_slice_st (u : List ℕ) {a d q : ℕ} (hq : q ≤ d) :
    syrWalkSeq_st u (a + q) - syrWalkSeq_st u a =
      syrWalkSeq_st ((u.drop a).take d) q := by
  unfold syrWalkSeq_st
  have htake : (u.take (a + q)).sum = (u.take a).sum + (((u.drop a).take d).take q).sum := by
    have h1 : u.take (a + q) = u.take a ++ (u.drop a).take q := List.take_add
    rw [h1, List.sum_append, List.take_take, Nat.min_eq_left hq]
  rw [htake, Nat.cast_add, Nat.cast_add]; ring

private theorem syrWalkSeq_take_st (u : List ℕ) {m' q : ℕ} (hq : q ≤ m') :
    syrWalkSeq_st (u.take m') q = syrWalkSeq_st u q := by
  unfold syrWalkSeq_st
  rw [List.take_take, Nat.min_eq_left hq]

private theorem walkLILScale_eq_sqrt2_ssrw_st (k : ℕ) :
    walkLILScale k = Real.sqrt 2 * ssrwStrassenScale k := by
  unfold walkLILScale ssrwStrassenScale
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1; ring

private theorem syr_upper_scale_ratio_st {kn k : ℕ} {θ : ℝ}
    (hkn100 : 100 ≤ kn) (hkn_le_k : kn ≤ k) (hθ0 : 0 < θ)
    (hk_le_rho : (k : ℝ) ≤ (1 + 2 * θ) * (kn : ℝ)) :
    walkLILScale k ≤ (1 + 2 * θ) * walkLILScale kn := by
  rw [walkLILScale_eq_sqrt2_ssrw_st, walkLILScale_eq_sqrt2_ssrw_st]
  have h := ssrw_upper_scale_ratio_st hkn100 hkn_le_k hθ0 hk_le_rho
  have hmul := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (2 : ℝ))
  linarith only [hmul]

/-- Single-interval oscillation tail for `syrTupleLaw` via `syrTupleLaw_max_dev_tail`. -/
private theorem syr_upper_osc_block_st {N kn m a b : ℕ} {ε₀ : ℝ}
    (hN1 : 1 ≤ N) (hkn16 : 16 ≤ kn) (hm1 : 1 ≤ m) (hab : a ≤ b) (hbN : b ≤ N)
    (hε₀ : 0 < ε₀) (hm_ge : 400000 / ε₀ ^ 2 ≤ (m : ℝ))
    (hkn_big : 1000000 * Real.log (Real.log (kn : ℝ)) / ε₀ ^ 2 ≤ (kn : ℝ))
    (hlen : ((b - a : ℕ) : ℝ) ≤ 2 * (kn : ℝ) / (m : ℝ)) :
    syrTupleLaw N (fun u => ∃ r, a ≤ r ∧ r ≤ b ∧
        (ε₀ / 32) * walkLILScale kn ≤ |syrWalkSeq_st u r - syrWalkSeq_st u a|) ≤
      12 * (Real.log (kn : ℝ)) ^ (-(2 : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hlogkn_pos : 0 < Real.log (kn : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  rcases Nat.eq_zero_or_pos (b - a) with h0 | hdpos
  · have heq : b = a := by omega
    rw [heq]
    have hle0 : syrTupleLaw N (fun u => ∃ r, a ≤ r ∧ r ≤ a ∧
          (ε₀ / 32) * walkLILScale kn ≤ |syrWalkSeq_st u r - syrWalkSeq_st u a|) ≤
        syrTupleLaw N (fun _ => False) := by
      refine syrTupleLaw_mono N fun u hu => ?_
      rcases hu with ⟨r, h1, h2, h3⟩
      have hra : r = a := by omega
      subst hra; simp only [sub_self, abs_zero] at h3
      have hpos : 0 < (ε₀ / 32) * walkLILScale kn := mul_pos (by positivity) (walkLILScale_pos_st hkn16)
      linarith only [h3, hpos]
    have hfalse : syrTupleLaw N (fun _ => False) = 0 := by
      rw [syrTupleLaw_eq_sSup_geomBox_st hN1]
      have h0box : ∀ L, geomBoxProb_st N L (fun _ => False) = 0 := fun L => by
        unfold geomBoxProb_st; simp
      simp [h0box]
    linarith only [hle0, hfalse, show (0 : ℝ) ≤ 12 * (Real.log (kn : ℝ)) ^ (-(2 : ℝ)) by positivity]
  · set d := b - a
    have hslice : syrTupleLaw N (fun u => ∃ r, a ≤ r ∧ r ≤ b ∧
          (ε₀ / 32) * walkLILScale kn ≤ |syrWalkSeq_st u r - syrWalkSeq_st u a|) =
        syrTupleLaw d (fun v => ∃ j ≤ d, (ε₀ / 32) * walkLILScale kn ≤ |2 * (j : ℝ) - ((v.take j).sum : ℝ)|) := by
      rw [← syrTupleLaw_slice_eq_st (m := N) (a := a) (d := d) hdpos (by omega)]
      apply le_antisymm <;> refine syrTupleLaw_mono N fun u hu => ?_
      · rcases hu with ⟨r, hra, hrb, hge⟩
        refine ⟨r - a, by omega, ?_⟩
        have hs := syrWalkSeq_slice_st u (a := a) (d := d) (q := r - a) (by omega)
        rw [Nat.add_sub_of_le hra] at hs
        unfold syrWalkSeq_st at hs; rw [← hs]; exact hge
      · rcases hu with ⟨j, hjd, hge⟩
        refine ⟨a + j, by omega, by omega, ?_⟩
        have hs := syrWalkSeq_slice_st u (a := a) (d := d) (q := j) hjd
        unfold syrWalkSeq_st at hs ⊢; rw [hs]; exact hge
    rw [hslice]
    set Λ : ℝ := (ε₀ / 32) * walkLILScale kn
    have hΛ_pos : 0 < Λ := mul_pos (by positivity) (walkLILScale_pos_st hkn16)
    have htail := syrTupleLaw_max_dev_tail hdpos hΛ_pos
    have hll := log_log_pos_of_ge_16_st hkn16
    have hsc_sq : walkLILScale kn ^ 2 = 4 * (kn : ℝ) * Real.log (Real.log (kn : ℝ)) := by
      unfold walkLILScale; exact Real.sq_sqrt (by positivity)
    have hmin_ge : 2 * Real.log (Real.log (kn : ℝ)) ≤ min (Λ ^ 2 / (108 * (d : ℝ))) (Λ / 18) := by
      refine le_min ?_ ?_
      · rw [le_div_iff₀ (by positivity)]
        dsimp only [Λ]; rw [mul_pow, hsc_sq]
        have h1 : 2 * Real.log (Real.log (kn : ℝ)) * (108 * (d : ℝ)) ≤
            2 * Real.log (Real.log (kn : ℝ)) * (108 * (2 * (kn : ℝ) / (m : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith only [hlen]) (by positivity)
        have h2 : 432 * (kn : ℝ) / (m : ℝ) ≤ (ε₀ / 32) ^ 2 * (4 * (kn : ℝ)) := by
          have h3 : (432 : ℝ) / (m : ℝ) ≤ (ε₀ / 32) ^ 2 * 4 := by
            rw [div_le_iff₀ hm_pos]
            have h4 : 400000 ≤ (m : ℝ) * ε₀ ^ 2 := by
              have := (div_le_iff₀ (sq_pos_of_pos hε₀)).mp hm_ge; linarith only [this]
            have h5 : (ε₀ / 32) ^ 2 * 4 * (m : ℝ) = ((m : ℝ) * ε₀ ^ 2) / 256 := by ring
            linarith only [h4, h5]
          have hkn_nn : (0 : ℝ) ≤ (kn : ℝ) := Nat.cast_nonneg _
          nlinarith only [h3, hkn_nn, show 432 * (kn : ℝ) / (m : ℝ) = (432 / (m : ℝ)) * (kn : ℝ) by ring]
        have h3 : 2 * Real.log (Real.log (kn : ℝ)) * (108 * (2 * (kn : ℝ) / (m : ℝ))) =
            Real.log (Real.log (kn : ℝ)) * (432 * (kn : ℝ) / (m : ℝ)) := by ring
        nlinarith only [h1, h2, h3, hll]
      · dsimp only [Λ]
        have hsq : (36 * Real.log (Real.log (kn : ℝ))) ^ 2 ≤ ((ε₀ / 32) * walkLILScale kn) ^ 2 := by
          rw [mul_pow, mul_pow, hsc_sq]
          have h1 : 1000000 * Real.log (Real.log (kn : ℝ)) ≤ (kn : ℝ) * ε₀ ^ 2 :=
            (div_le_iff₀ (sq_pos_of_pos hε₀)).mp hkn_big
          have hmul := mul_le_mul_of_nonneg_right h1 hll.le
          have h2 : (ε₀ / 32) ^ 2 * (4 * (kn : ℝ) * Real.log (Real.log (kn : ℝ))) =
              ((kn : ℝ) * ε₀ ^ 2 * Real.log (Real.log (kn : ℝ))) / 256 := by ring
          nlinarith only [hmul, h2, sq_nonneg (Real.log (Real.log (kn : ℝ)))]
        have hnn1 : 0 ≤ 36 * Real.log (Real.log (kn : ℝ)) := by positivity
        have hnn2 : 0 ≤ (ε₀ / 32) * walkLILScale kn := by positivity
        have hlin : 36 * Real.log (Real.log (kn : ℝ)) ≤ (ε₀ / 32) * walkLILScale kn := by
          nlinarith only [hsq, hnn1, hnn2]
        linarith only [hlin]
    have hrpow : Real.exp (-(2 * Real.log (Real.log (kn : ℝ)))) = (Real.log (kn : ℝ)) ^ (-(2 : ℝ)) := by
      rw [Real.rpow_def_of_pos hlogkn_pos]; congr 1; ring
    exact le_trans htail (by rw [← hrpow]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hmin_ge)) (by norm_num))

/-- Deterministic horizon-interpolation transfer for Syracuse walk upper inclusion. -/
private theorem syr_upper_det_step_st {kn k k_hi m : ℕ} {ε ε₀ δ θ : ℝ}
    (u : List ℕ) (hε₀_pos : 0 < ε₀) (hε₀_le1 : ε₀ ≤ 1) (hε₀_le : ε₀ ≤ ε)
    (hδ0 : 0 < δ) (hδ_eq : δ = ε₀ / 16) (hθ0 : 0 < θ) (hθ_eps : θ ≤ ε₀ / 64)
    (hθ_m : θ ≤ 1 / (4 * (m : ℝ))) (hm1 : 1 ≤ m) (hkn100 : 100 ≤ kn)
    (hkn_le_k : kn ≤ k) (hk_le_khi : k ≤ k_hi)
    (h2_rtm : 2 / Real.sqrt (m : ℝ) ≤ ε₀ / 32) (h2_rtkn : 2 / Real.sqrt (kn : ℝ) ≤ ε₀ / 32)
    (hk_le_rho : (k : ℝ) ≤ (1 + 2 * θ) * (kn : ℝ))
    (hnot_en : gridEnergy m (fun j => syrWalkSeq_st u (j * kn / m) / walkLILScale kn) ≤ 1 + δ)
    (hnot_osc : ∀ j < m, ∀ r, j * kn / m ≤ r → r ≤ (j + 1) * kn / m →
      |syrWalkSeq_st u r - syrWalkSeq_st u (j * kn / m)| / walkLILScale kn ≤ ε₀ / 32)
    (hnot_ext : ∀ r, kn ≤ r → r ≤ k_hi →
      |syrWalkSeq_st u r - syrWalkSeq_st u kn| / walkLILScale kn ≤ ε₀ / 32) :
    ∃ g : ℝ → ℝ, InStrassenBall g ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |seqLinInterp (syrWalkSeq_st u) (t * (k : ℝ)) / walkLILScale k - g t| ≤ ε := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hkn_pos : (0 : ℝ) < (kn : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkn16 : 16 ≤ kn := by omega
  have hθ_le1 : θ ≤ 1 / 64 := le_trans hθ_eps (by linarith only [hε₀_le1])
  have hsc_n_pos : 0 < walkLILScale kn := walkLILScale_pos_st hkn16
  have hsc_k_pos : 0 < walkLILScale k := walkLILScale_pos_st (by omega)
  have hsc_ratio := syr_upper_scale_ratio_st hkn100 hkn_le_k hθ0 hk_le_rho
  obtain ⟨g, hg, hg_kn⟩ := path_approx_of_energy_and_osc_st
    (a := syrWalkSeq_st u) (syrWalkSeq_zero_st u) hsc_n_pos hδ0 (by positivity)
    hm1 (by omega : 1 ≤ kn) (fun j => j * kn / m) (by simp) (Nat.mul_div_cancel_left _ (by omega))
    (fun j _ => Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ j)))
    (fun j _ => by
      have h1 : ((j * kn / m : ℕ) : ℝ) ≤ (j : ℝ) * (kn : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ hm_pos]; exact_mod_cast Nat.div_mul_le_self (j * kn) m
      have h2 : (j : ℝ) * (kn : ℝ) / (m : ℝ) - 1 ≤ ((j * kn / m : ℕ) : ℝ) := by
        have hdiv := Nat.div_add_mod (j * kn) m
        have hmod := Nat.mod_lt (j * kn) (show 0 < m by omega)
        have hlt : j * kn < m * (j * kn / m) + m := by omega
        have hltR : (j : ℝ) * (kn : ℝ) < (m : ℝ) * ((j * kn / m : ℕ) : ℝ) + (m : ℝ) := by exact_mod_cast hlt
        rw [sub_le_iff_le_add, div_le_iff₀ hm_pos]; linarith only [hltR]
      rw [abs_le]
      have hquot : (j : ℝ) * (kn : ℝ) / (m : ℝ) / (kn : ℝ) = (j : ℝ) / (m : ℝ) := by
        field_simp [hm_pos.ne', hkn_pos.ne']
      constructor
      · have hdiv2 := div_le_div_of_nonneg_right h2 hkn_pos.le
        rw [sub_div, hquot] at hdiv2; linarith only [hdiv2]
      · have hdiv1 := div_le_div_of_nonneg_right h1 hkn_pos.le
        rw [hquot] at hdiv1; linarith only [hdiv1, show (0 : ℝ) ≤ 1 / (kn : ℝ) by positivity])
    hnot_en hnot_osc
  have hsc_diff_gen : ∀ x : ℝ, |x / walkLILScale kn| ≤ 2 →
      |x / walkLILScale k - x / walkLILScale kn| ≤ 4 * θ := by
    intro x hx
    have hfac : x / walkLILScale k - x / walkLILScale kn =
        (x / walkLILScale kn) * (walkLILScale kn / walkLILScale k - 1) := by
      field_simp [hsc_n_pos.ne', hsc_k_pos.ne']
    rw [hfac, abs_mul]
    have hrat_le1 : walkLILScale kn / walkLILScale k ≤ 1 :=
      (div_le_one hsc_k_pos).mpr (walkLILScale_mono_st hkn16 hkn_le_k)
    have hrat_ge : 1 - 2 * θ ≤ walkLILScale kn / walkLILScale k := by
      rw [le_div_iff₀ hsc_k_pos]
      have h1 := mul_le_mul_of_nonneg_left hsc_ratio (show (0 : ℝ) ≤ 1 - 2 * θ by linarith only [hθ_le1])
      have h2 : (1 - 2 * θ) * (1 + 2 * θ) ≤ 1 := by nlinarith only [sq_nonneg θ]
      nlinarith only [h1, h2, hsc_n_pos]
    have habs_rat : |walkLILScale kn / walkLILScale k - 1| ≤ 2 * θ :=
      abs_le.mpr ⟨by linarith only [hrat_ge], by linarith only [hrat_le1, hθ0]⟩
    nlinarith only [hx, habs_rat, abs_nonneg (x / walkLILScale kn), hθ0]
  have hrt2θ : Real.sqrt (2 * θ) ≤ ε₀ / 16 := by
    calc Real.sqrt (2 * θ)
        ≤ Real.sqrt (1 / (m : ℝ)) := Real.sqrt_le_sqrt (by
            have : 2 * θ ≤ 2 * (1 / (4 * (m : ℝ))) := by linarith only [hθ_m]
            linarith only [this, show (0 : ℝ) < 1 / (m : ℝ) by positivity,
              show 2 * (1 / (4 * (m : ℝ))) = (1 / 2) * (1 / (m : ℝ)) by ring])
      _ = 1 / Real.sqrt (m : ℝ) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      _ ≤ ε₀ / 16 := by linarith only [h2_rtm, show 2 / Real.sqrt (m : ℝ) = 2 * (1 / Real.sqrt (m : ℝ)) by ring, hε₀_pos]
  have hpt_walk : ∀ q ≤ k, |syrWalkSeq_st u q / walkLILScale k - g ((q : ℝ) / (k : ℝ))| ≤ ε₀ / 2 := by
    intro q hqk
    have hq0' : 0 ≤ (q : ℝ) / (k : ℝ) := by positivity
    have hq1' : (q : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (Nat.cast_le.mpr hqk)
    by_cases hq_le : q ≤ kn
    · have hq0 : 0 ≤ (q : ℝ) / (kn : ℝ) := by positivity
      have hq1 : (q : ℝ) / (kn : ℝ) ≤ 1 := (div_le_one hkn_pos).mpr (Nat.cast_le.mpr hq_le)
      have hkn_eval := hg_kn ((q : ℝ) / (kn : ℝ)) ⟨hq0, hq1⟩
      rw [div_mul_cancel₀ _ hkn_pos.ne', seqLinInterp_nat] at hkn_eval
      have hkn_bd : |syrWalkSeq_st u q / walkLILScale kn - g ((q : ℝ) / (kn : ℝ))| ≤ 6 * ε₀ / 32 := by
        linarith only [hkn_eval, hδ_eq, h2_rtm, h2_rtkn]
      have hval_bd : |syrWalkSeq_st u q / walkLILScale kn| ≤ 2 := by
        have hg1 := hg.abs_le_one hq0 hq1
        have htri := abs_sub_le (syrWalkSeq_st u q / walkLILScale kn) (g ((q : ℝ) / (kn : ℝ))) 0
        rw [sub_zero, sub_zero] at htri
        linarith only [htri, hg1, hkn_bd, hε₀_le1]
      have hsc_diff := hsc_diff_gen (syrWalkSeq_st u q) hval_bd
      have harg_dist : |(q : ℝ) / (kn : ℝ) - (q : ℝ) / (k : ℝ)| ≤ 2 * θ := by
        have hge : (q : ℝ) / (k : ℝ) ≤ (q : ℝ) / (kn : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg q) hkn_pos (Nat.cast_le.mpr hkn_le_k)
        rw [abs_of_nonneg (sub_nonneg.mpr hge)]
        have hdiff : (q : ℝ) / (kn : ℝ) - (q : ℝ) / (k : ℝ) =
            ((q : ℝ) / (kn : ℝ)) * (((k : ℝ) - (kn : ℝ)) / (k : ℝ)) := by
          field_simp [hkn_pos.ne', hk_pos.ne']
        rw [hdiff]
        have hfrac : ((k : ℝ) - (kn : ℝ)) / (k : ℝ) ≤ 2 * θ := by
          rw [div_le_iff₀ hk_pos]
          have hk_ge_kn : (kn : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkn_le_k
          nlinarith only [hk_le_rho, hk_ge_kn, hθ0]
        have hfrac_nn : 0 ≤ ((k : ℝ) - (kn : ℝ)) / (k : ℝ) :=
          div_nonneg (by linarith only [Nat.cast_le (α := ℝ).mpr hkn_le_k]) hk_pos.le
        nlinarith only [hq1, hfrac, hfrac_nn, hq0]
      have hg_shift : |g ((q : ℝ) / (kn : ℝ)) - g ((q : ℝ) / (k : ℝ))| ≤ ε₀ / 16 :=
        le_trans (hg.holder_half hq0 hq1 hq0' hq1') (le_trans (Real.sqrt_le_sqrt harg_dist) hrt2θ)
      have htri1 := abs_sub_le (syrWalkSeq_st u q / walkLILScale k)
        (syrWalkSeq_st u q / walkLILScale kn) (g ((q : ℝ) / (kn : ℝ)))
      have htri2 := abs_sub_le (syrWalkSeq_st u q / walkLILScale k)
        (g ((q : ℝ) / (kn : ℝ))) (g ((q : ℝ) / (k : ℝ)))
      linarith only [htri1, htri2, hsc_diff, hkn_bd, hg_shift, hθ_eps, hε₀_pos]
    · push Not at hq_le
      have hext_q := hnot_ext q hq_le.le (le_trans hqk hk_le_khi)
      have hkn_eval := hg_kn 1 ⟨zero_le_one, le_rfl⟩
      rw [one_mul, seqLinInterp_nat] at hkn_eval
      have hkn_bd : |syrWalkSeq_st u kn / walkLILScale kn - g 1| ≤ 6 * ε₀ / 32 := by
        linarith only [hkn_eval, hδ_eq, h2_rtm, h2_rtkn]
      have hq_diff : |syrWalkSeq_st u q / walkLILScale k - syrWalkSeq_st u kn / walkLILScale k| ≤ ε₀ / 32 := by
        rw [← sub_div, abs_div, abs_of_pos hsc_k_pos]
        exact le_trans (div_le_div_of_nonneg_left (abs_nonneg _) hsc_n_pos (walkLILScale_mono_st hkn16 hkn_le_k)) hext_q
      have hval_bd : |syrWalkSeq_st u kn / walkLILScale kn| ≤ 2 := by
        have hg1 := hg.abs_le_one zero_le_one le_rfl
        have htri := abs_sub_le (syrWalkSeq_st u kn / walkLILScale kn) (g 1) 0
        rw [sub_zero, sub_zero] at htri
        linarith only [htri, hg1, hkn_bd, hε₀_le1]
      have hsc_diff := hsc_diff_gen (syrWalkSeq_st u kn) hval_bd
      have harg_dist : |(1 : ℝ) - (q : ℝ) / (k : ℝ)| ≤ 2 * θ := by
        rw [abs_of_nonneg (sub_nonneg.mpr hq1')]
        have h1 : (kn : ℝ) / (k : ℝ) ≤ (q : ℝ) / (k : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hq_le.le) hk_pos.le
        have h2 : 1 - (kn : ℝ) / (k : ℝ) = ((k : ℝ) - (kn : ℝ)) / (k : ℝ) := by field_simp [hk_pos.ne']
        have h3 : ((k : ℝ) - (kn : ℝ)) / (k : ℝ) ≤ 2 * θ := by
          rw [div_le_iff₀ hk_pos]
          have hk_ge_kn : (kn : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkn_le_k
          nlinarith only [hk_le_rho, hk_ge_kn, hθ0]
        linarith only [h1, h2, h3]
      have hg_shift : |g 1 - g ((q : ℝ) / (k : ℝ))| ≤ ε₀ / 16 :=
        le_trans (hg.holder_half zero_le_one le_rfl hq0' hq1') (le_trans (Real.sqrt_le_sqrt harg_dist) hrt2θ)
      have htri1 := abs_sub_le (syrWalkSeq_st u q / walkLILScale k)
        (syrWalkSeq_st u kn / walkLILScale k) (syrWalkSeq_st u kn / walkLILScale kn)
      have htri2 := abs_sub_le (syrWalkSeq_st u q / walkLILScale k)
        (syrWalkSeq_st u kn / walkLILScale kn) (g 1)
      have htri3 := abs_sub_le (syrWalkSeq_st u q / walkLILScale k) (g 1) (g ((q : ℝ) / (k : ℝ)))
      linarith only [htri1, htri2, htri3, hq_diff, hsc_diff, hkn_bd, hg_shift, hθ_eps, hε₀_pos]
  refine ⟨g, hg, fun t ht => ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · have h0 : seqLinInterp (syrWalkSeq_st u) (0 * (k : ℝ)) = 0 := by
      have hz := seqLinInterp_nat (syrWalkSeq_st u) 0
      rw [Nat.cast_zero, syrWalkSeq_zero_st] at hz
      rw [zero_mul, hz]
    rw [h0, zero_div, hg.1]
    simp only [sub_self, abs_zero]; linarith only [hε₀_pos, hε₀_le]
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt1
  · rw [one_mul, seqLinInterp_nat]
    have h1 := hpt_walk k le_rfl
    rw [div_self hk_pos.ne'] at h1
    linarith only [h1, hε₀_pos, hε₀_le]
  · set q := ⌊t * (k : ℝ)⌋₊
    have hq_lt_k : q < k := (Nat.floor_lt (mul_nonneg ht.1 hk_pos.le)).mpr (by nlinarith only [ht_lt1, hk_pos])
    have hq_le_k : q ≤ k := hq_lt_k.le
    have hq1_le_k : q + 1 ≤ k := hq_lt_k
    set α := t * (k : ℝ) - (q : ℝ)
    have hα0 : 0 ≤ α := sub_nonneg.mpr (Nat.floor_le (mul_nonneg ht.1 hk_pos.le))
    have hα1 : α ≤ 1 := by
      have := Nat.lt_floor_add_one (t * (k : ℝ))
      dsimp only [α, q]; linarith only [this]
    have hlin : seqLinInterp (syrWalkSeq_st u) (t * (k : ℝ)) / walkLILScale k =
        (1 - α) * (syrWalkSeq_st u q / walkLILScale k) + α * (syrWalkSeq_st u (q + 1) / walkLILScale k) := by
      unfold seqLinInterp
      have hnotle : ¬ (t * (k : ℝ) ≤ 0) := not_le.mpr (mul_pos ht_pos hk_pos)
      simp only [hnotle, ↓reduceIte]
      dsimp only [α, q]; ring
    have hq_bd := hpt_walk q hq_le_k
    have hq1_bd := hpt_walk (q + 1) hq1_le_k
    have h1_rtk : 1 / Real.sqrt (k : ℝ) ≤ ε₀ / 32 := by
      have hrt := Real.sqrt_le_sqrt (Nat.cast_le (α := ℝ).mpr hkn_le_k)
      have h1 : 1 / Real.sqrt (k : ℝ) ≤ 1 / Real.sqrt (kn : ℝ) :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr hkn_pos) hrt
      linarith only [h1, h2_rtkn, show 2 / Real.sqrt (kn : ℝ) = 2 * (1 / Real.sqrt (kn : ℝ)) by ring,
        show (0 : ℝ) < 1 / Real.sqrt (kn : ℝ) by positivity]
    have hdist0 : |(q : ℝ) / (k : ℝ) - t| ≤ 1 / (k : ℝ) := by
      have h1 : (q : ℝ) ≤ t * (k : ℝ) := Nat.floor_le (mul_nonneg ht.1 hk_pos.le)
      have h2 : t * (k : ℝ) < (q : ℝ) + 1 := Nat.lt_floor_add_one (t * (k : ℝ))
      rw [abs_le]; constructor
      · have h3 : t ≤ ((q : ℝ) + 1) / (k : ℝ) := (le_div_iff₀ hk_pos).mpr h2.le
        rw [add_div] at h3; linarith only [h3]
      · have h3 : (q : ℝ) / (k : ℝ) ≤ t := (div_le_iff₀ hk_pos).mpr h1
        linarith only [h3, show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity]
    have hdist1 : |((q + 1 : ℕ) : ℝ) / (k : ℝ) - t| ≤ 1 / (k : ℝ) := by
      have h1 : (q : ℝ) ≤ t * (k : ℝ) := Nat.floor_le (mul_nonneg ht.1 hk_pos.le)
      have h2 : t * (k : ℝ) < (q : ℝ) + 1 := Nat.lt_floor_add_one (t * (k : ℝ))
      rw [abs_le, Nat.cast_add, Nat.cast_one, add_div]; constructor
      · have h3 : t ≤ ((q : ℝ) + 1) / (k : ℝ) := (le_div_iff₀ hk_pos).mpr h2.le
        rw [add_div] at h3; linarith only [h3, show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity]
      · have h3 : (q : ℝ) / (k : ℝ) ≤ t := (div_le_iff₀ hk_pos).mpr h1
        linarith only [h3]
    have hg0 : |g ((q : ℝ) / (k : ℝ)) - g t| ≤ ε₀ / 32 := by
      have h := hg.holder_half (by positivity) ((div_le_one hk_pos).mpr (Nat.cast_le.mpr hq_le_k)) ht.1 ht.2
      have hrt : Real.sqrt (1 / (k : ℝ)) = 1 / Real.sqrt (k : ℝ) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      exact le_trans h (le_trans (Real.sqrt_le_sqrt hdist0) (by rw [hrt]; exact h1_rtk))
    have hg1 : |g (((q + 1 : ℕ) : ℝ) / (k : ℝ)) - g t| ≤ ε₀ / 32 := by
      have h := hg.holder_half (by positivity) ((div_le_one hk_pos).mpr (Nat.cast_le.mpr hq1_le_k)) ht.1 ht.2
      have hrt : Real.sqrt (1 / (k : ℝ)) = 1 / Real.sqrt (k : ℝ) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      exact le_trans h (le_trans (Real.sqrt_le_sqrt hdist1) (by rw [hrt]; exact h1_rtk))
    have ha0 : |syrWalkSeq_st u q / walkLILScale k - g t| ≤ ε₀ / 2 + ε₀ / 32 := by
      linarith only [abs_sub_le (syrWalkSeq_st u q / walkLILScale k) (g ((q : ℝ) / (k : ℝ))) (g t), hq_bd, hg0]
    have ha1 : |syrWalkSeq_st u (q + 1) / walkLILScale k - g t| ≤ ε₀ / 2 + ε₀ / 32 := by
      linarith only [abs_sub_le (syrWalkSeq_st u (q + 1) / walkLILScale k) (g (((q + 1 : ℕ) : ℝ) / (k : ℝ))) (g t), hq1_bd, hg1]
    rw [hlin, show (1 - α) * (syrWalkSeq_st u q / walkLILScale k) +
        α * (syrWalkSeq_st u (q + 1) / walkLILScale k) - g t =
        (1 - α) * (syrWalkSeq_st u q / walkLILScale k - g t) +
        α * (syrWalkSeq_st u (q + 1) / walkLILScale k - g t) by ring]
    have hconv : |(1 - α) * (syrWalkSeq_st u q / walkLILScale k - g t) +
          α * (syrWalkSeq_st u (q + 1) / walkLILScale k - g t)| ≤
        (1 - α) * |syrWalkSeq_st u q / walkLILScale k - g t| +
        α * |syrWalkSeq_st u (q + 1) / walkLILScale k - g t| := by
      calc _ ≤ |(1 - α) * (syrWalkSeq_st u q / walkLILScale k - g t)| +
              |α * (syrWalkSeq_st u (q + 1) / walkLILScale k - g t)| := abs_add_le _ _
        _ = (1 - α) * |syrWalkSeq_st u q / walkLILScale k - g t| +
            α * |syrWalkSeq_st u (q + 1) / walkLILScale k - g t| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith only [hα1]), abs_of_nonneg hα0]
    nlinarith only [hconv, ha0, ha1, hα0, hα1, hε₀_pos, hε₀_le]

/-- **Piece A Upper Strassen Inclusion on `syrTupleLaw` (`syrTupleLaw_strassen_upper_st`)**:
for every `ε > 0` and `γ > 0`, there exists `H₀ ≥ 16` such that for every `H₀ ≤ H ≤ N`,
`1 - γ ≤ syrTupleLaw N (∀ k ∈ Icc H N, ∃ g ∈ K_Strassen, sup_t |walkPath(u, k, t) - g t| ≤ ε)`. -/
private theorem syrTupleLaw_strassen_upper_st {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) :
    ∃ H₀ : ℕ, 16 ≤ H₀ ∧ ∀ {H N : ℕ}, H₀ ≤ H → H ≤ N →
      1 - γ ≤ syrTupleLaw N (fun u =>
        ∀ k ∈ Finset.Icc H N, ∃ g : ℝ → ℝ, InStrassenBall g ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1,
            |seqLinInterp (syrWalkSeq_st u) (t * (k : ℝ)) / walkLILScale k - g t| ≤ ε) := by
  set ε₀ : ℝ := min ε 1
  have hε₀_pos : 0 < ε₀ := lt_min hε one_pos
  have hε₀_le1 : ε₀ ≤ 1 := min_le_right ε 1
  have hε₀_le : ε₀ ≤ ε := min_le_left ε 1
  set δ : ℝ := ε₀ / 16
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by dsimp only [δ]; linarith only [hε₀_le1]
  set m : ℕ := ⌈400000 / ε₀ ^ 2⌉₊ + 16
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hm_ge : 400000 / ε₀ ^ 2 ≤ (m : ℝ) := by
    have := Nat.le_ceil (400000 / ε₀ ^ 2); dsimp only [m]; push_cast; linarith only [this]
  have h2_rtm : 2 / Real.sqrt (m : ℝ) ≤ ε₀ / 32 := by
    have hsq : (64 / ε₀) ^ 2 ≤ (m : ℝ) := by
      have : (64 / ε₀) ^ 2 = 4096 / ε₀ ^ 2 := by ring
      rw [this]
      have hle : (4096 : ℝ) / ε₀ ^ 2 ≤ 400000 / ε₀ ^ 2 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith only [hle, hm_ge]
    have hrt : 64 / ε₀ ≤ Real.sqrt (m : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 64 / ε₀)]; exact Real.sqrt_le_sqrt hsq
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hm_pos)]
    have hmul := mul_le_mul_of_nonneg_left hrt (by positivity : (0 : ℝ) ≤ ε₀ / 32)
    have hsimp : ε₀ / 32 * (64 / ε₀) = 2 := by field_simp [hε₀_pos.ne']; ring
    linarith only [hmul, hsimp]
  set θ : ℝ := min (ε₀ / 64) (1 / (4 * (m : ℝ)))
  have hθ0 : 0 < θ := lt_min (by positivity) (by positivity)
  have hθ_eps : θ ≤ ε₀ / 64 := min_le_left _ _
  have hθ_m : θ ≤ 1 / (4 * (m : ℝ)) := min_le_right _ _
  have hθ_le1 : θ ≤ 1 / 64 := le_trans hθ_eps (by linarith only [hε₀_le1])
  set ρ : ℝ := 1 + θ
  have hρ_gt1 : 1 < ρ := by linarith only [hθ0]
  have hlogρ_pos : 0 < Real.log ρ := Real.log_pos hρ_gt1
  set M : ℕ := ⌈24 * (m : ℝ) / δ⌉₊ + 2
  set C_tot : ℝ := 4 * ((2 * (M : ℝ)) ^ m + 14 * (m : ℝ) + 12) * (Real.log ρ) ^ (-(1 + δ / 4))
  have hCtot_pos : 0 < C_tot := by
    have h1 : 0 < 4 * ((2 * (M : ℝ)) ^ m + 14 * (m : ℝ) + 12) := by positivity
    exact mul_pos h1 (Real.rpow_pos_of_pos hlogρ_pos _)
  set n_tail : ℕ := ⌈(4 * C_tot / (δ * γ)) ^ (4 / δ)⌉₊ + 4
  set k_req : ℝ := max (max 100 ((64 / ε₀) ^ 2 + 16))
    (max (4 / θ + 4) (max (32 * (m : ℝ) / δ + 16)
      (max ((400000 * (m : ℝ) / δ ^ 2) ^ 2 + 16) ((2000000 / ε₀ ^ 2) ^ 2 + 16))))
  have hkreq_ge100 : (100 : ℝ) ≤ k_req := le_trans (le_max_left _ _) (le_max_left _ _)
  have hkreq_pos : 0 < k_req := by linarith only [hkreq_ge100]
  set n_min : ℕ := max (max 4 n_tail) (⌈Real.log (2 * k_req) / Real.log ρ⌉₊ + 4)
  set H₀ : ℕ := ⌈ρ ^ (n_min + 2)⌉₊ + 16
  refine ⟨H₀, by dsimp only [H₀]; omega, fun {H N} hH hHN => ?_⟩
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1 : 1 ≤ N := by omega
  set n₀ : ℕ := ⌊Real.log (H : ℝ) / Real.log ρ⌋₊
  set n₁ : ℕ := ⌈Real.log (N : ℝ) / Real.log ρ⌉₊ + 1
  have hn0_ge : n_min + 2 ≤ n₀ := by
    have hpow : ρ ^ (n_min + 2) ≤ (H : ℝ) := by
      have h1 : ρ ^ (n_min + 2) ≤ (H₀ : ℝ) := by
        have := Nat.le_ceil (ρ ^ (n_min + 2)); dsimp only [H₀]; push_cast; linarith only [this]
      exact le_trans h1 (Nat.cast_le.mpr hH)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    have hdiv : ((n_min + 2 : ℕ) : ℝ) ≤ Real.log (H : ℝ) / Real.log ρ := (le_div_iff₀ hlogρ_pos).mpr hlog
    exact (Nat.le_floor_iff (by positivity)).mpr hdiv
  have hn0_le_n1 : n₀ ≤ n₁ := by
    have hlog : Real.log (H : ℝ) / Real.log ρ ≤ Real.log (N : ℝ) / Real.log ρ :=
      div_le_div_of_nonneg_right (Real.log_le_log hH_pos (Nat.cast_le.mpr hHN)) hlogρ_pos.le
    have h1 : (n₀ : ℝ) ≤ Real.log (H : ℝ) / Real.log ρ :=
      Nat.floor_le (div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (by omega))) hlogρ_pos.le)
    have h2 : Real.log (N : ℝ) / Real.log ρ ≤ (n₁ : ℝ) := by
      have := Nat.le_ceil (Real.log (N : ℝ) / Real.log ρ); dsimp only [n₁]; push_cast; linarith only [this]
    exact Nat.cast_le.mp (le_trans h1 (le_trans hlog h2))
  let kn : ℕ → ℕ := fun n => ⌊ρ ^ n⌋₊
  let badN : ℕ → List ℕ → Prop := fun n u =>
    let k_lo := kn n
    let k_hi := min N (kn (n + 1))
    (1 + δ < gridEnergy m (fun j => syrWalkSeq_st u (j * k_lo / m) / walkLILScale k_lo)) ∨
    (∃ j ∈ Finset.range m, ∃ r, j * k_lo / m ≤ r ∧ r ≤ (j + 1) * k_lo / m ∧
      (ε₀ / 32) * walkLILScale k_lo ≤ |syrWalkSeq_st u r - syrWalkSeq_st u (j * k_lo / m)|) ∨
    (∃ r, k_lo ≤ r ∧ r ≤ k_hi ∧ (ε₀ / 32) * walkLILScale k_lo ≤ |syrWalkSeq_st u r - syrWalkSeq_st u k_lo|)
  have hkn_props : ∀ n : ℕ, n_min ≤ n →
      100 ≤ kn n ∧ k_req ≤ (kn n : ℝ) ∧
      ((kn (n + 1) : ℝ) ≤ (1 + 2 * θ) * (kn n : ℝ)) ∧
      ((kn (n + 1) - kn n : ℕ) : ℝ) ≤ 2 * (kn n : ℝ) / (m : ℝ) ∧
      ((n : ℝ) * Real.log ρ / 2 ≤ Real.log ((kn n : ℕ) : ℝ)) := by
    intro n hn
    have hρn_ge : 2 * k_req ≤ ρ ^ n := by
      have h1 : Real.log (2 * k_req) / Real.log ρ ≤ (n : ℝ) := by
        have hfl := Nat.le_ceil (Real.log (2 * k_req) / Real.log ρ)
        have h2 : (⌈Real.log (2 * k_req) / Real.log ρ⌉₊ : ℝ) ≤ (n : ℝ) :=
          Nat.cast_le.mpr (le_trans (by omega : _ ≤ ⌈Real.log (2 * k_req) / Real.log ρ⌉₊ + 4)
            (le_trans (le_max_right _ _) hn))
        linarith only [hfl, h2]
      have h2 := (div_le_iff₀ hlogρ_pos).mp h1
      calc 2 * k_req = Real.exp (Real.log (2 * k_req)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp ((n : ℝ) * Real.log ρ) := Real.exp_le_exp.mpr h2
        _ = ρ ^ n := by rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
    have hfl_lo : ρ ^ n - 1 < (kn n : ℝ) := by dsimp only [kn]; linarith only [Nat.lt_floor_add_one (ρ ^ n)]
    have hfl_hi : (kn n : ℝ) ≤ ρ ^ n := Nat.floor_le (by positivity)
    have hkn_ge_req : k_req ≤ (kn n : ℝ) := by linarith only [hρn_ge, hfl_lo, hkreq_ge100]
    have hkn100 : 100 ≤ kn n := by
      have : (100 : ℝ) ≤ (kn n : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hkn_ge_req
      exact_mod_cast this
    have h4θ_le : 4 / θ ≤ (kn n : ℝ) := by
      have : 4 / θ + 4 ≤ k_req := le_trans (le_max_left _ _) (le_max_right _ _)
      linarith only [this, hkn_ge_req]
    have hkn1_hi : (kn (n + 1) : ℝ) ≤ (1 + 2 * θ) * (kn n : ℝ) := by
      have h1 : (kn (n + 1) : ℝ) ≤ ρ * ρ ^ n := by
        dsimp only [kn]; rw [pow_succ']; exact Nat.floor_le (by positivity)
      have h2 : ρ * (kn n : ℝ) + ρ ≥ ρ * ρ ^ n := by nlinarith only [hfl_lo, hρ_gt1]
      have h3 : ρ ≤ θ * (kn n : ℝ) := by
        have := (div_le_iff₀ hθ0).mp h4θ_le; linarith only [this, hθ_le1]
      dsimp only [ρ] at h2 h3 ⊢; nlinarith only [h1, h2, h3]
    have hkn_mono : kn n ≤ kn (n + 1) := Nat.floor_mono (by rw [pow_succ']; nlinarith only [hρ_gt1, pow_nonneg (show 0 ≤ ρ by positivity) n])
    have hdiff_le : ((kn (n + 1) - kn n : ℕ) : ℝ) ≤ 2 * (kn n : ℝ) / (m : ℝ) := by
      rw [Nat.cast_sub hkn_mono]
      have h1 : 2 * θ * (kn n : ℝ) ≤ 2 * (kn n : ℝ) / (m : ℝ) := by
        have h2 : 2 * θ ≤ 2 / (m : ℝ) := by
          have : 2 * (1 / (4 * (m : ℝ))) = (1 / 2) * (1 / (m : ℝ)) := by ring
          have : 2 / (m : ℝ) = 2 * (1 / (m : ℝ)) := by ring
          linarith only [hθ_m, show (0 : ℝ) < 1 / (m : ℝ) by positivity, ‹2 * (1 / (4 * (m : ℝ))) = _›, ‹2 / (m : ℝ) = _›]
        have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (kn n))
        linarith only [h3, show 2 / (m : ℝ) * (kn n : ℝ) = 2 * (kn n : ℝ) / (m : ℝ) by ring]
      linarith only [hkn1_hi, h1]
    have hlog_ge : (n : ℝ) * Real.log ρ / 2 ≤ Real.log ((kn n : ℕ) : ℝ) := by
      have hhalf : ρ ^ n / 2 ≤ (kn n : ℝ) := by linarith only [hρn_ge, hfl_lo, hkreq_ge100]
      have h1 := Real.log_le_log (by positivity) hhalf
      rw [Real.log_div (by positivity) (by norm_num), Real.log_pow] at h1
      have hlog2 : Real.log 2 ≤ Real.log (2 * k_req) / 2 := by
        have h2k : (4 : ℝ) ≤ 2 * k_req := by
          have : (100 : ℝ) ≤ k_req := le_trans (le_max_left _ _) (le_max_left _ _)
          linarith only [this]
        have hlog4 := Real.log_le_log (by norm_num) h2k
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hlog4
        push_cast at hlog4; linarith only [hlog4]
      have hlog_n : Real.log (2 * k_req) ≤ (n : ℝ) * Real.log ρ := by
        have := Real.log_le_log (by positivity) hρn_ge; rwa [Real.log_pow] at this
      linarith only [h1, hlog2, hlog_n]
    exact ⟨hkn100, hkn_ge_req, hkn1_hi, hdiff_le, hlog_ge⟩
  -- Bound `syrTupleLaw N (badN n)` for each `n ∈ Ico n₀ n₁` with `kn n ≤ N`.
  have hbad_single : ∀ n ∈ Finset.Ico n₀ n₁, kn n ≤ N →
      syrTupleLaw N (badN n) ≤ C_tot * (n : ℝ) ^ (-(1 + δ / 4)) := by
    intro n hn hkn_leN
    have hn_ge : n_min ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
    obtain ⟨hkn100, hkn_req, _, hdiff_le, hlog_ge⟩ := hkn_props n hn_ge
    have hkn16 : 16 ≤ kn n := by omega
    have hkn_pos : (0 : ℝ) < (kn n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogkn_pos : 0 < Real.log (kn n : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
    have hll_pos : 0 < Real.log (Real.log (kn n : ℝ)) := log_log_pos_of_ge_16_st hkn16
    have hll_le_rt : Real.log (Real.log (kn n : ℝ)) ≤ Real.sqrt (kn n : ℝ) / 2 := by
      have h5 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hkn_pos)
      rw [Real.log_sqrt hkn_pos.le] at h5
      have hrt10 : (10 : ℝ) ≤ Real.sqrt (kn n : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]; exact Real.sqrt_le_sqrt (by exact_mod_cast hkn100)
      have hlog_le_2rt : Real.log (kn n : ℝ) ≤ 2 * Real.sqrt (kn n : ℝ) := by linarith only [h5]
      have hlog2rt : Real.log (2 * Real.sqrt (kn n : ℝ)) ≤ Real.sqrt (kn n : ℝ) / 2 := by
        set y := Real.sqrt (kn n : ℝ) / 2
        have hy5 : (5 : ℝ) ≤ y := by dsimp only [y]; linarith only [hrt10]
        have hexp := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ y by linarith only [hy5]) 4
        simp [Finset.sum_range_succ, Nat.factorial] at hexp
        have hy2 : 25 ≤ y ^ 2 := by nlinarith only [hy5]
        have hy3 : 25 * y ≤ y ^ 3 := by nlinarith only [hy2, hy5]
        have h4y : 2 * Real.sqrt (kn n : ℝ) ≤ Real.exp y := by
          have hsq_nn : 0 ≤ y ^ 2 / 2 := by positivity
          have heq : 2 * Real.sqrt (kn n : ℝ) = 4 * y := by dsimp only [y]; ring
          linarith only [hexp, hy3, hsq_nn, hy5, heq]
        have := Real.log_le_log (by positivity) h4y; rwa [Real.log_exp] at this
      exact le_trans (Real.log_le_log hlogkn_pos hlog_le_2rt) hlog2rt
    have hkm_cond : 200000 * (m : ℝ) * Real.log (Real.log (kn n : ℝ)) / δ ^ 2 ≤ (kn n : ℝ) := by
      have h1 : (400000 * (m : ℝ) / δ ^ 2) ^ 2 ≤ (kn n : ℝ) := by
        have hle : (400000 * (m : ℝ) / δ ^ 2) ^ 2 + 16 ≤ k_req :=
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
        linarith only [hle, hkn_req]
      have hrt : 400000 * (m : ℝ) / δ ^ 2 ≤ Real.sqrt (kn n : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 400000 * (m : ℝ) / δ ^ 2)]
        exact Real.sqrt_le_sqrt h1
      have hmul := mul_le_mul hrt hll_le_rt hll_pos.le (Real.sqrt_nonneg _)
      have hsq : Real.sqrt (kn n : ℝ) * (Real.sqrt (kn n : ℝ) / 2) = (kn n : ℝ) / 2 := by
        have := Real.mul_self_sqrt hkn_pos.le; linarith only [this, show Real.sqrt (kn n : ℝ) * (Real.sqrt (kn n : ℝ) / 2) =
          (Real.sqrt (kn n : ℝ) * Real.sqrt (kn n : ℝ)) / 2 by ring]
      have hlhs : 400000 * (m : ℝ) / δ ^ 2 * Real.log (Real.log (kn n : ℝ)) =
          2 * (200000 * (m : ℝ) * Real.log (Real.log (kn n : ℝ)) / δ ^ 2) := by ring
      linarith only [hmul, hsq, hlhs]
    have hkn_osc_cond : 1000000 * Real.log (Real.log (kn n : ℝ)) / ε₀ ^ 2 ≤ (kn n : ℝ) := by
      have h1 : (2000000 / ε₀ ^ 2) ^ 2 ≤ (kn n : ℝ) := by
        have hle : (2000000 / ε₀ ^ 2) ^ 2 + 16 ≤ k_req :=
          le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
        linarith only [hle, hkn_req]
      have hrt : 2000000 / ε₀ ^ 2 ≤ Real.sqrt (kn n : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2000000 / ε₀ ^ 2)]
        exact Real.sqrt_le_sqrt h1
      have hmul := mul_le_mul hrt hll_le_rt hll_pos.le (Real.sqrt_nonneg _)
      have hsq : Real.sqrt (kn n : ℝ) * (Real.sqrt (kn n : ℝ) / 2) = (kn n : ℝ) / 2 := by
        have := Real.mul_self_sqrt hkn_pos.le; linarith only [this, show Real.sqrt (kn n : ℝ) * (Real.sqrt (kn n : ℝ) / 2) =
          (Real.sqrt (kn n : ℝ) * Real.sqrt (kn n : ℝ)) / 2 by ring]
      have hlhs : 2000000 / ε₀ ^ 2 * Real.log (Real.log (kn n : ℝ)) =
          2 * (1000000 * Real.log (Real.log (kn n : ℝ)) / ε₀ ^ 2) := by ring
      linarith only [hmul, hsq, hlhs]
    have hk_big_cond : 32 * (m : ℝ) / δ ≤ (kn n : ℝ) := by
      have hle : 32 * (m : ℝ) / δ + 16 ≤ k_req :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      linarith only [hle, hkn_req]
    -- Piece 1: Discrete energy tail at `kn n` (lifted from `kn n` to `N` via `syrTupleLaw_take_le`):
    have hE1 : syrTupleLaw N (fun u => 1 + δ <
          gridEnergy m (fun j => syrWalkSeq_st u (j * kn n / m) / walkLILScale (kn n))) ≤
        (m : ℝ) * (2 * Real.exp (-(2 * Real.log (Real.log (kn n : ℝ))))) +
        (2 * (M : ℝ)) ^ m * (Real.log (kn n : ℝ)) ^ (-(1 + δ / 4)) := by
      have htake := syrTupleLaw_take_le (m' := kn n) (m := N) (by omega) hkn_leN
        (fun v => 1 + δ < gridEnergy m (fun j =>
          (2 * ((j * kn n / m : ℕ) : ℝ) - ((v.take (j * kn n / m)).sum : ℝ)) / walkLILScale (kn n)))
      have hle : syrTupleLaw N (fun u => 1 + δ <
            gridEnergy m (fun j => syrWalkSeq_st u (j * kn n / m) / walkLILScale (kn n))) ≤
          syrTupleLaw N (fun u => 1 + δ < gridEnergy m (fun j =>
            (2 * ((j * kn n / m : ℕ) : ℝ) - (((u.take (kn n)).take (j * kn n / m)).sum : ℝ)) / walkLILScale (kn n))) := by
        refine syrTupleLaw_mono N fun u hu => ?_
        convert hu using 1
        unfold gridEnergy; congr 1; refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j < m := Finset.mem_range.mp hj
        have h1 : j * kn n / m ≤ kn n := le_trans (Nat.div_le_div_right (Nat.mul_le_mul_right _ hjlt.le))
          (by rw [Nat.mul_div_cancel_left _ (by omega)])
        have h2 : (j + 1) * kn n / m ≤ kn n := le_trans (Nat.div_le_div_right (Nat.mul_le_mul_right _ hjlt))
          (by rw [Nat.mul_div_cancel_left _ (by omega)])
        unfold syrWalkSeq_st; dsimp only; rw [List.take_take, List.take_take, Nat.min_eq_left h1, Nat.min_eq_left h2]
      exact le_trans (le_trans hle htake)
        (syrTupleLaw_gridEnergy_tail_st hm1 hkn16 hδ0 hδ1 hkm_cond hk_big_cond)
    -- Piece 2: Intra-block oscillation union over `j < m`:
    have hE2 : syrTupleLaw N (fun u => ∃ j ∈ Finset.range m, ∃ r, j * kn n / m ≤ r ∧ r ≤ (j + 1) * kn n / m ∧
          (ε₀ / 32) * walkLILScale (kn n) ≤ |syrWalkSeq_st u r - syrWalkSeq_st u (j * kn n / m)|) ≤
        12 * (m : ℝ) * (Real.log (kn n : ℝ)) ^ (-(2 : ℝ)) := by
      refine le_trans (syrTupleLaw_exists_le_sum hN1 (Finset.range m) _) ?_
      have hterm : ∀ j ∈ Finset.range m,
          syrTupleLaw N (fun u => ∃ r, j * kn n / m ≤ r ∧ r ≤ (j + 1) * kn n / m ∧
            (ε₀ / 32) * walkLILScale (kn n) ≤ |syrWalkSeq_st u r - syrWalkSeq_st u (j * kn n / m)|) ≤
          12 * (Real.log (kn n : ℝ)) ^ (-(2 : ℝ)) := by
        intro j hj
        have hjlt : j < m := Finset.mem_range.mp hj
        have hab : j * kn n / m ≤ (j + 1) * kn n / m := Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ j))
        have hbN : (j + 1) * kn n / m ≤ N := le_trans
          (le_trans (Nat.div_le_div_right (Nat.mul_le_mul_right _ hjlt)) (by rw [Nat.mul_div_cancel_left _ (by omega)])) hkn_leN
        have hlen : ((((j + 1) * kn n / m - j * kn n / m : ℕ)) : ℝ) ≤ 2 * (kn n : ℝ) / (m : ℝ) := by
          rw [Nat.cast_sub hab]
          have hhi : (((j + 1) * kn n / m : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (kn n : ℝ) / (m : ℝ) := by
            rw [le_div_iff₀ hm_pos]; exact_mod_cast Nat.div_mul_le_self _ m
          have hlo : (j : ℝ) * (kn n : ℝ) / (m : ℝ) - 1 < ((j * kn n / m : ℕ) : ℝ) := by
            have hdiv := Nat.div_add_mod (j * kn n) m
            have hmod := Nat.mod_lt (j * kn n) (show 0 < m by omega)
            have h1 : j * kn n < m * (j * kn n / m) + m := by omega
            have h1R : (j : ℝ) * (kn n : ℝ) < (m : ℝ) * ((j * kn n / m : ℕ) : ℝ) + (m : ℝ) := by exact_mod_cast h1
            rw [sub_lt_iff_lt_add, div_lt_iff₀ hm_pos]; linarith only [h1R]
          have hsub : ((j + 1 : ℕ) : ℝ) * (kn n : ℝ) / (m : ℝ) - (j : ℝ) * (kn n : ℝ) / (m : ℝ) = (kn n : ℝ) / (m : ℝ) := by
            push_cast; ring
          have h1le : 1 ≤ (kn n : ℝ) / (m : ℝ) := by
            rw [le_div_iff₀ hm_pos]; have := (div_le_iff₀ hδ0).mp hk_big_cond; nlinarith only [this, hδ0, hδ1, hm_pos]
          linarith only [hhi, hlo, hsub, h1le,
            show 2 * (kn n : ℝ) / (m : ℝ) = (kn n : ℝ) / (m : ℝ) + (kn n : ℝ) / (m : ℝ) by ring]
        exact syr_upper_osc_block_st hN1 hkn16 hm1 hab hbN hε₀_pos hm_ge hkn_osc_cond hlen
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      linarith only [hsum, show (m : ℝ) * (12 * (Real.log (kn n : ℝ)) ^ (-(2 : ℝ))) =
        12 * (m : ℝ) * (Real.log (kn n : ℝ)) ^ (-(2 : ℝ)) by ring]
    -- Piece 3: Extension oscillation on `[kn n, min N (kn (n + 1))]`:
    have hE3 : syrTupleLaw N (fun u => ∃ r, kn n ≤ r ∧ r ≤ min N (kn (n + 1)) ∧
          (ε₀ / 32) * walkLILScale (kn n) ≤ |syrWalkSeq_st u r - syrWalkSeq_st u (kn n)|) ≤
        12 * (Real.log (kn n : ℝ)) ^ (-(2 : ℝ)) := by
      have hkn_mono : kn n ≤ kn (n + 1) := Nat.floor_mono (by rw [pow_succ']; nlinarith only [hρ_gt1, pow_nonneg (show 0 ≤ ρ by positivity) n])
      have hab : kn n ≤ min N (kn (n + 1)) := le_min hkn_leN hkn_mono
      have hlen : ((min N (kn (n + 1)) - kn n : ℕ) : ℝ) ≤ 2 * (kn n : ℝ) / (m : ℝ) :=
        le_trans (Nat.cast_le.mpr (Nat.sub_le_sub_right (min_le_right _ _) _)) hdiff_le
      exact syr_upper_osc_block_st hN1 hkn16 hm1 hab (min_le_left _ _) hε₀_pos hm_ge hkn_osc_cond hlen
    -- Combine pieces 1+2+3 via `syrTupleLaw_or_le_add` and convert `(log (kn n))` to `n * log ρ`:
    have hor1 := syrTupleLaw_or_le_add hN1
      (fun u => 1 + δ < gridEnergy m (fun j => syrWalkSeq_st u (j * kn n / m) / walkLILScale (kn n)))
      (fun u => (∃ j ∈ Finset.range m, ∃ r, j * kn n / m ≤ r ∧ r ≤ (j + 1) * kn n / m ∧
          (ε₀ / 32) * walkLILScale (kn n) ≤ |syrWalkSeq_st u r - syrWalkSeq_st u (j * kn n / m)|) ∨
        (∃ r, kn n ≤ r ∧ r ≤ min N (kn (n + 1)) ∧
          (ε₀ / 32) * walkLILScale (kn n) ≤ |syrWalkSeq_st u r - syrWalkSeq_st u (kn n)|))
    have hor2 := syrTupleLaw_or_le_add hN1
      (fun u => ∃ j ∈ Finset.range m, ∃ r, j * kn n / m ≤ r ∧ r ≤ (j + 1) * kn n / m ∧
          (ε₀ / 32) * walkLILScale (kn n) ≤ |syrWalkSeq_st u r - syrWalkSeq_st u (j * kn n / m)|)
      (fun u => ∃ r, kn n ≤ r ∧ r ≤ min N (kn (n + 1)) ∧
          (ε₀ / 32) * walkLILScale (kn n) ≤ |syrWalkSeq_st u r - syrWalkSeq_st u (kn n)|)
    have hlogkn_gt1 : 1 ≤ Real.log (kn n : ℝ) := by
      have h3 : Real.exp 1 ≤ (kn n : ℝ) := by linarith only [Real.exp_one_lt_d9, show (100 : ℝ) ≤ (kn n : ℝ) by exact_mod_cast hkn100]
      have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
    have hexp2 : Real.exp (-(2 * Real.log (Real.log (kn n : ℝ)))) = (Real.log (kn n : ℝ)) ^ (-(2 : ℝ)) := by
      rw [Real.rpow_def_of_pos hlogkn_pos]; congr 1; ring
    have hpow2_le : (Real.log (kn n : ℝ)) ^ (-(2 : ℝ)) ≤ (Real.log (kn n : ℝ)) ^ (-(1 + δ / 4)) :=
      Real.rpow_le_rpow_of_exponent_le hlogkn_gt1 (by linarith only [hδ1])
    have hlog_pow : (Real.log (kn n : ℝ)) ^ (-(1 + δ / 4)) ≤
        4 * (Real.log ρ) ^ (-(1 + δ / 4)) * (n : ℝ) ^ (-(1 + δ / 4)) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiv_pos : 0 < (n : ℝ) * Real.log ρ / 2 := by positivity
      have h1 : (Real.log (kn n : ℝ)) ^ (-(1 + δ / 4)) ≤ ((n : ℝ) * Real.log ρ / 2) ^ (-(1 + δ / 4)) := by
        rw [Real.rpow_neg hlogkn_pos.le, Real.rpow_neg hdiv_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hdiv_pos _)
          (Real.rpow_le_rpow hdiv_pos.le hlog_ge (by positivity))
      have h2 : ((n : ℝ) * Real.log ρ / 2) ^ (-(1 + δ / 4)) =
          (2 : ℝ) ^ (1 + δ / 4) * ((Real.log ρ) ^ (-(1 + δ / 4)) * (n : ℝ) ^ (-(1 + δ / 4))) := by
        rw [Real.div_rpow (by positivity) (by norm_num), Real.mul_rpow hn_pos.le hlogρ_pos.le,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]; ring
      have h2pow : (2 : ℝ) ^ (1 + δ / 4) ≤ 4 := by
        calc (2 : ℝ) ^ (1 + δ / 4) ≤ (2 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hδ1])
          _ = 4 := by norm_num
      have hnn : 0 ≤ (Real.log ρ) ^ (-(1 + δ / 4)) * (n : ℝ) ^ (-(1 + δ / 4)) := by positivity
      calc (Real.log (kn n : ℝ)) ^ (-(1 + δ / 4))
          ≤ (2 : ℝ) ^ (1 + δ / 4) * ((Real.log ρ) ^ (-(1 + δ / 4)) * (n : ℝ) ^ (-(1 + δ / 4))) := by linarith only [h1, h2]
        _ ≤ 4 * ((Real.log ρ) ^ (-(1 + δ / 4)) * (n : ℝ) ^ (-(1 + δ / 4))) :=
            mul_le_mul_of_nonneg_right h2pow hnn
        _ = 4 * (Real.log ρ) ^ (-(1 + δ / 4)) * (n : ℝ) ^ (-(1 + δ / 4)) := by ring
    have hsum_le : syrTupleLaw N (badN n) ≤
        ((2 * (M : ℝ)) ^ m + 14 * (m : ℝ) + 12) * (Real.log (kn n : ℝ)) ^ (-(1 + δ / 4)) := by
      have hcomb : syrTupleLaw N (badN n) ≤
          (m : ℝ) * (2 * (Real.log (kn n : ℝ)) ^ (-(2 : ℝ))) +
          (2 * (M : ℝ)) ^ m * (Real.log (kn n : ℝ)) ^ (-(1 + δ / 4)) +
          12 * (m : ℝ) * (Real.log (kn n : ℝ)) ^ (-(2 : ℝ)) +
          12 * (Real.log (kn n : ℝ)) ^ (-(2 : ℝ)) := by
        rw [hexp2] at hE1; linarith only [hor1, hor2, hE1, hE2, hE3]
      have hcoef_nn : 0 ≤ 14 * (m : ℝ) + 12 := by positivity
      have hup := mul_le_mul_of_nonneg_left hpow2_le hcoef_nn
      linarith only [hcomb, hup, show (m : ℝ) * (2 * (Real.log (kn n : ℝ)) ^ (-(2 : ℝ))) +
        12 * (m : ℝ) * (Real.log (kn n : ℝ)) ^ (-(2 : ℝ)) +
        12 * (Real.log (kn n : ℝ)) ^ (-(2 : ℝ)) =
        (14 * (m : ℝ) + 12) * (Real.log (kn n : ℝ)) ^ (-(2 : ℝ)) by ring]
    have hmul := mul_le_mul_of_nonneg_left hlog_pow (show (0 : ℝ) ≤ (2 * (M : ℝ)) ^ m + 14 * (m : ℝ) + 12 by positivity)
    dsimp only [C_tot]
    linarith only [hsum_le, hmul, show ((2 * (M : ℝ)) ^ m + 14 * (m : ℝ) + 12) *
      (4 * (Real.log ρ) ^ (-(1 + δ / 4)) * (n : ℝ) ^ (-(1 + δ / 4))) =
      4 * ((2 * (M : ℝ)) ^ m + 14 * (m : ℝ) + 12) * (Real.log ρ) ^ (-(1 + δ / 4)) *
        (n : ℝ) ^ (-(1 + δ / 4)) by ring]
  -- Sum over active horizons `S_act = (Ico n₀ n₁).filter (fun n => kn n ≤ N)`:
  set S_act := (Finset.Ico n₀ n₁).filter (fun n => kn n ≤ N)
  have hunion_le : syrTupleLaw N (fun u => ∃ n ∈ S_act, badN n u) ≤ γ := by
    refine le_trans (syrTupleLaw_exists_le_sum hN1 S_act badN) ?_
    have hle1 : ∑ n ∈ S_act, syrTupleLaw N (badN n) ≤
        ∑ n ∈ Finset.Ico n₀ n₁, C_tot * (n : ℝ) ^ (-(1 + δ / 4)) := by
      refine le_trans (Finset.sum_le_sum fun n hn => by
        rcases Finset.mem_filter.mp hn with ⟨hnI, hknN⟩
        exact hbad_single n hnI hknN) ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    have hsum_rpow : ∑ n ∈ Finset.Ico n₀ n₁, C_tot * (n : ℝ) ^ (-(1 + δ / 4)) ≤
        C_tot * (((n₀ : ℝ) - 1) ^ (-(δ / 4)) / (δ / 4)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_rpow_neg_one_add_le_st (by positivity) (by omega)) hCtot_pos.le
    have htail_le_γ : C_tot * (((n₀ : ℝ) - 1) ^ (-(δ / 4)) / (δ / 4)) ≤ γ := by
      have hn0_ge_tail : (n_tail : ℝ) ≤ (n₀ : ℝ) - 1 := by
        have h1 : n_tail ≤ n_min := le_trans (le_max_right _ _) (le_max_left _ _)
        have h2 : n_tail + 1 ≤ n₀ := by omega
        have h3 : (n_tail : ℝ) + 1 ≤ (n₀ : ℝ) := by exact_mod_cast h2
        linarith only [h3]
      have hpow_ge : (4 * C_tot / (δ * γ)) ^ (4 / δ) ≤ (n₀ : ℝ) - 1 := by
        have hfl := Nat.le_ceil ((4 * C_tot / (δ * γ)) ^ (4 / δ))
        have h2 : (⌈(4 * C_tot / (δ * γ)) ^ (4 / δ)⌉₊ : ℝ) ≤ (n_tail : ℝ) := by dsimp only [n_tail]; push_cast; linarith only []
        linarith only [hfl, h2, hn0_ge_tail]
      have hrpow := Real.rpow_le_rpow (by positivity) hpow_ge (show (0 : ℝ) ≤ δ / 4 by positivity)
      rw [← Real.rpow_mul (by positivity), show (4 / δ) * (δ / 4) = 1 by field_simp [hδ0.ne'], Real.rpow_one] at hrpow
      have hinv : ((n₀ : ℝ) - 1) ^ (-(δ / 4)) ≤ (δ * γ) / (4 * C_tot) := by
        rw [Real.rpow_neg (by linarith only [hpow_ge, show (0 : ℝ) ≤ (4 * C_tot / (δ * γ)) ^ (4 / δ) by positivity]),
          inv_le_comm₀ (Real.rpow_pos_of_pos (by linarith only [hn0_ge_tail, show (4 : ℝ) ≤ (n_tail : ℝ) by dsimp only [n_tail]; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) ⌈(4 * C_tot / (δ * γ)) ^ (4 / δ)⌉₊]]) _) (by positivity),
          inv_div]
        exact hrpow
      have h1 : C_tot * (((n₀ : ℝ) - 1) ^ (-(δ / 4)) / (δ / 4)) ≤
          C_tot * (((δ * γ) / (4 * C_tot)) / (δ / 4)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hinv (by positivity)) hCtot_pos.le
      have h2 : C_tot * (((δ * γ) / (4 * C_tot)) / (δ / 4)) = γ := by
        field_simp [hCtot_pos.ne', hδ0.ne']
      linarith only [h1, h2]
    exact le_trans hle1 (le_trans hsum_rpow htail_le_γ)
  -- Deterministic implication: `¬ (∃ n ∈ S_act, badN n u) → ∀ k ∈ Icc H N, ∃ g ∈ K_Strassen, ...`!
  have hdet : ∀ u : List ℕ, (¬ ∃ n ∈ S_act, badN n u) →
      ∀ k ∈ Finset.Icc H N, ∃ g : ℝ → ℝ, InStrassenBall g ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          |seqLinInterp (syrWalkSeq_st u) (t * (k : ℝ)) / walkLILScale k - g t| ≤ ε := by
    intro u hgood k hk
    have hkH : H ≤ k := (Finset.mem_Icc.mp hk).1
    have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    set n : ℕ := ⌊Real.log (k : ℝ) / Real.log ρ⌋₊
    have hn_lo : n₀ ≤ n := Nat.floor_mono (div_le_div_of_nonneg_right (Real.log_le_log hH_pos (Nat.cast_le.mpr hkH)) hlogρ_pos.le)
    have hn_hi : n < n₁ := by
      have h1 : (n : ℝ) ≤ Real.log (k : ℝ) / Real.log ρ :=
        Nat.floor_le (div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (by omega))) hlogρ_pos.le)
      have h2 : Real.log (k : ℝ) / Real.log ρ ≤ Real.log (N : ℝ) / Real.log ρ :=
        div_le_div_of_nonneg_right (Real.log_le_log hk_pos (Nat.cast_le.mpr hkN)) hlogρ_pos.le
      have h3 : Real.log (N : ℝ) / Real.log ρ < (n₁ : ℝ) := by
        have := Nat.le_ceil (Real.log (N : ℝ) / Real.log ρ); dsimp only [n₁]; push_cast; linarith only [this]
      exact Nat.cast_lt.mp (lt_of_le_of_lt (le_trans h1 h2) h3)
    have hkn_le_k : kn n ≤ k := by
      have h1 : (n : ℝ) * Real.log ρ ≤ Real.log (k : ℝ) :=
        (le_div_iff₀ hlogρ_pos).mp (Nat.floor_le (div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (by omega))) hlogρ_pos.le))
      have h2 : ρ ^ n ≤ (k : ℝ) := by
        calc ρ ^ n = Real.exp ((n : ℝ) * Real.log ρ) := by rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
          _ ≤ Real.exp (Real.log (k : ℝ)) := Real.exp_le_exp.mpr h1
          _ = (k : ℝ) := Real.exp_log hk_pos
      exact Nat.floor_le_of_le h2
    have hk_le_kn1 : k ≤ kn (n + 1) := by
      have h1 : Real.log (k : ℝ) < ((n + 1 : ℕ) : ℝ) * Real.log ρ := by
        have := Nat.lt_floor_add_one (Real.log (k : ℝ) / Real.log ρ)
        have h2 : Real.log (k : ℝ) / Real.log ρ < ((n + 1 : ℕ) : ℝ) := by push_cast; exact this
        exact (div_lt_iff₀ hlogρ_pos).mp h2
      have h2 : (k : ℝ) < ρ ^ (n + 1) := by
        calc (k : ℝ) = Real.exp (Real.log (k : ℝ)) := (Real.exp_log hk_pos).symm
          _ < Real.exp (((n + 1 : ℕ) : ℝ) * Real.log ρ) := Real.exp_lt_exp.mpr h1
          _ = ρ ^ (n + 1) := by rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
      exact (Nat.le_floor_iff (by positivity)).mpr h2.le
    have hn_act : n ∈ S_act := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hn_lo, hn_hi⟩, le_trans hkn_le_k hkN⟩
    have hnb : ¬ badN n u := fun hb => hgood ⟨n, hn_act, hb⟩
    dsimp only [badN] at hnb
    push Not at hnb
    obtain ⟨hkn100, hkn_req, hkn1_hi, _, _⟩ := hkn_props n (by omega)
    have h2_rtkn : 2 / Real.sqrt (kn n : ℝ) ≤ ε₀ / 32 := by
      have h1 : (64 / ε₀) ^ 2 ≤ (kn n : ℝ) := by
        have hle : (64 / ε₀) ^ 2 + 16 ≤ k_req := le_trans (le_max_right _ _) (le_max_left _ _)
        linarith only [hle, hkn_req]
      have hrt : 64 / ε₀ ≤ Real.sqrt (kn n : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 64 / ε₀)]; exact Real.sqrt_le_sqrt h1
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))]
      have hmul := mul_le_mul_of_nonneg_left hrt (by positivity : (0 : ℝ) ≤ ε₀ / 32)
      have hsimp : ε₀ / 32 * (64 / ε₀) = 2 := by field_simp [hε₀_pos.ne']; ring
      linarith only [hmul, hsimp]
    have hsc_pos : 0 < walkLILScale (kn n) := walkLILScale_pos_st (by omega)
    exact syr_upper_det_step_st u hε₀_pos hε₀_le1 hε₀_le hδ0 rfl hθ0 hθ_eps hθ_m hm1 hkn100
      hkn_le_k (le_min hkN hk_le_kn1) h2_rtm h2_rtkn
      (le_trans (Nat.cast_le.mpr hk_le_kn1) hkn1_hi)
      hnb.1
      (fun j hj r hr1 hr2 => (div_le_iff₀ hsc_pos).mpr (hnb.2.1 j (Finset.mem_range.mpr hj) r hr1 hr2).le)
      (fun r hr1 hr2 => (div_le_iff₀ hsc_pos).mpr (hnb.2.2 r hr1 hr2).le)
  have hcompl := syrTupleLaw_compl_st hN1 (fun u => ∃ n ∈ S_act, badN n u)
  have hmono := syrTupleLaw_mono N hdet
  linarith only [hunion_le, hcompl, hmono]

/-- Single sub-block negative-binomial moderate-deviation hit bound for Syracuse Strassen lower density. -/
private theorem syr_lower_subblock_hit_st {g : ℝ → ℝ} (hg : InStrassenBall g)
    {m R kr d : ℕ} {ε₀ η S_req : ℝ}
    (hm1 : 1 ≤ m) (hR80 : 80 ≤ R) (hkr16 : 16 ≤ kr) (hd16 : 16 ≤ d)
    (hε₀_pos : 0 < ε₀) (hε₀_le1 : ε₀ ≤ 1) (hη0 : 0 < η) (hη16 : η ≤ 1 / 16)
    (hR64 : 64 / η ≤ (R : ℝ))
    (hS_left : 512 * (m : ℝ) / (ε₀ * η) ≤ S_req)
    (hS_right : 512 * (m : ℝ) / η ≤ S_req)
    (hS16 : 16 ≤ S_req)
    (hll_ge : S_req ^ 2 ≤ Real.log (Real.log (kr : ℝ)))
    (hd_lo : (1 - 2 / (R : ℝ)) * ((kr : ℝ) / (m : ℝ)) ≤ (d : ℝ))
    (hd_hi : (d : ℝ) ≤ (kr : ℝ) / (m : ℝ))
    (j : Fin m) :
    (3 / 8 : ℝ) * Real.exp (-((1 + η / 4) * (1 - η) ^ 2 * (m : ℝ) *
        (g (((j.val + 1 : ℕ) : ℝ) / (m : ℝ)) - g ((j.val : ℝ) / (m : ℝ))) ^ 2 *
        Real.log (Real.log (kr : ℝ)) + (η / (8 * (m : ℝ))) * Real.log (Real.log (kr : ℝ)))) ≤
      syrSumLaw d (fun S =>
        |(2 * (d : ℝ) - (S : ℝ)) / walkLILScale kr -
          (1 - η) * (g (((j.val + 1 : ℕ) : ℝ) / (m : ℝ)) - g ((j.val : ℝ) / (m : ℝ)))| ≤
          (ε₀ / 8) / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkr_pos : (0 : ℝ) < (kr : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hll_pos : 0 < Real.log (Real.log (kr : ℝ)) := log_log_pos_of_ge_16_st hkr16
  have hsc_pos : 0 < walkLILScale kr := walkLILScale_pos_st hkr16
  have hsc_sq : walkLILScale kr ^ 2 = 4 * (kr : ℝ) * Real.log (Real.log (kr : ℝ)) := by
    unfold walkLILScale; exact Real.sq_sqrt (by positivity)
  have hrt_ll_ge : S_req ≤ Real.sqrt (Real.log (Real.log (kr : ℝ))) := by
    rw [← Real.sqrt_sq (by linarith only [hS16] : (0 : ℝ) ≤ S_req)]
    exact Real.sqrt_le_sqrt hll_ge
  set Δg : ℝ := g (((j.val + 1 : ℕ) : ℝ) / (m : ℝ)) - g ((j.val : ℝ) / (m : ℝ))
  have hΔg_le : |Δg| ≤ 1 / Real.sqrt (m : ℝ) := by
    have h0 : 0 ≤ (j.val : ℝ) / (m : ℝ) := by positivity
    have h1 : (j.val : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (Nat.cast_le.mpr j.isLt.le)
    have h0' : 0 ≤ ((j.val + 1 : ℕ) : ℝ) / (m : ℝ) := by positivity
    have h1' : ((j.val + 1 : ℕ) : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (Nat.cast_le.mpr j.isLt)
    have hh := hg.holder_half h0' h1' h0 h1
    have hdiff : ((j.val + 1 : ℕ) : ℝ) / (m : ℝ) - (j.val : ℝ) / (m : ℝ) = 1 / (m : ℝ) := by push_cast; ring
    rw [hdiff, abs_of_pos (by positivity : (0 : ℝ) < 1 / (m : ℝ)), Real.sqrt_div zero_le_one, Real.sqrt_one] at hh
    exact hh
  set μ : ℝ := (1 - η) * Δg * walkLILScale kr
  set δ_sub : ℝ := ((ε₀ / 8) / (m : ℝ)) * walkLILScale kr
  have h2R : 2 / (R : ℝ) ≤ η / 32 := by
    have h1 : 64 ≤ (R : ℝ) * η := (div_le_iff₀ hη0).mp hR64
    rw [div_le_div_iff₀ hR_pos (by norm_num)]
    linarith only [h1]
  have hd_half : (kr : ℝ) / (2 * (m : ℝ)) ≤ (d : ℝ) := by
    have h1 : 1 / 2 ≤ 1 - 2 / (R : ℝ) := by linarith only [h2R, hη16]
    have h2 : (1 / 2 : ℝ) * ((kr : ℝ) / (m : ℝ)) ≤ (1 - 2 / (R : ℝ)) * ((kr : ℝ) / (m : ℝ)) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith only [h2, hd_lo, show (1 / 2 : ℝ) * ((kr : ℝ) / (m : ℝ)) = (kr : ℝ) / (2 * (m : ℝ)) by ring]
  have hrt_d_ge : Real.sqrt ((kr : ℝ) / (m : ℝ)) / 2 ≤ Real.sqrt (d : ℝ) := by
    have h1 : (Real.sqrt ((kr : ℝ) / (m : ℝ)) / 2) ^ 2 ≤ (d : ℝ) := by
      rw [div_pow, Real.sq_sqrt (by positivity)]; linarith only [hd_half, show (kr : ℝ) / (m : ℝ) / 2 ^ 2 = (1 / 2) * ((kr : ℝ) / (2 * (m : ℝ))) by ring, show (0 : ℝ) ≤ (kr : ℝ) / (2 * (m : ℝ)) by positivity]
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Real.sqrt ((kr : ℝ) / (m : ℝ)) / 2)]
    exact Real.sqrt_le_sqrt h1
  have hrt_d_le : Real.sqrt (d : ℝ) ≤ Real.sqrt ((kr : ℝ) / (m : ℝ)) := Real.sqrt_le_sqrt hd_hi
  have hsc_eq : walkLILScale kr = 2 * Real.sqrt (m : ℝ) * Real.sqrt ((kr : ℝ) / (m : ℝ)) *
      Real.sqrt (Real.log (Real.log (kr : ℝ))) := by
    unfold walkLILScale
    rw [mul_assoc 2 (Real.sqrt (m : ℝ)), ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (m : ℝ)),
      mul_div_cancel₀ _ hm_pos.ne',
      show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), ← Real.sqrt_mul (by positivity)]
  have hδ_ge : 32 * Real.sqrt (d : ℝ) ≤ δ_sub := by
    have h1 : 256 * Real.sqrt (m : ℝ) / ε₀ ≤ Real.sqrt (Real.log (Real.log (kr : ℝ))) := by
      have hm_rt : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
        have hsq : (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
        have hm1R : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
        nlinarith only [hsq, hm1R, Real.sqrt_nonneg (m : ℝ)]
      have h2 : 256 * Real.sqrt (m : ℝ) / ε₀ ≤ 512 * (m : ℝ) / (ε₀ * η) := by
        rw [div_le_div_iff₀ hε₀_pos (by positivity)]
        have h3 : 256 * Real.sqrt (m : ℝ) * η ≤ 512 * (m : ℝ) := by
          nlinarith only [hm_rt, hη16, hm_pos, Real.sqrt_nonneg (m : ℝ)]
        have h4 := mul_le_mul_of_nonneg_right h3 hε₀_pos.le
        linarith only [h4, show 256 * Real.sqrt (m : ℝ) * (ε₀ * η) = 256 * Real.sqrt (m : ℝ) * η * ε₀ by ring]
      linarith only [h2, hS_left, hrt_ll_ge]
    have h2 : 128 * Real.sqrt (m : ℝ) / ε₀ * (ε₀ / (4 * Real.sqrt (m : ℝ))) = 32 := by
      field_simp [hε₀_pos.ne', (Real.sqrt_pos.mpr hm_pos).ne']; ring
    have h3 : 32 * Real.sqrt ((kr : ℝ) / (m : ℝ)) ≤ δ_sub := by
      dsimp only [δ_sub]; rw [hsc_eq]
      have hcoef : ((ε₀ / 8) / (m : ℝ)) * (2 * Real.sqrt (m : ℝ) * Real.sqrt ((kr : ℝ) / (m : ℝ)) *
            Real.sqrt (Real.log (Real.log (kr : ℝ)))) =
          (ε₀ / (4 * Real.sqrt (m : ℝ))) * Real.sqrt (Real.log (Real.log (kr : ℝ))) *
            Real.sqrt ((kr : ℝ) / (m : ℝ)) := by
        have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
        field_simp [(Real.sqrt_pos.mpr hm_pos).ne', hm_pos.ne']
        nlinarith only [hsq]
      rw [hcoef]
      have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ ε₀ / (4 * Real.sqrt (m : ℝ)) by positivity)
      have hsimp : ε₀ / (4 * Real.sqrt (m : ℝ)) * (256 * Real.sqrt (m : ℝ) / ε₀) = 64 := by
        field_simp [hε₀_pos.ne', (Real.sqrt_pos.mpr hm_pos).ne']; ring
      have hge32 : 32 ≤ ε₀ / (4 * Real.sqrt (m : ℝ)) * Real.sqrt (Real.log (Real.log (kr : ℝ))) := by
        linarith only [hmul, hsimp]
      exact mul_le_mul_of_nonneg_right hge32 (Real.sqrt_nonneg _)
    linarith only [h3, hrt_d_le]
  -- Bound `|μ| + δ_sub ≤ ((η / 8) / 16) * d`:
  have hμ_abs : |μ| ≤ 2 * Real.sqrt ((kr : ℝ) / (m : ℝ)) * Real.sqrt (Real.log (Real.log (kr : ℝ))) := by
    dsimp only [μ]; rw [abs_mul, abs_mul, abs_of_pos (by linarith only [hη16]), abs_of_pos hsc_pos, hsc_eq]
    have h1 : (1 - η) * |Δg| ≤ 1 / Real.sqrt (m : ℝ) := by
      have : (1 - η) * |Δg| ≤ 1 * |Δg| := mul_le_mul_of_nonneg_right (by linarith only [hη0]) (abs_nonneg _)
      linarith only [this, hΔg_le]
    have h2 : (1 / Real.sqrt (m : ℝ)) * (2 * Real.sqrt (m : ℝ) * Real.sqrt ((kr : ℝ) / (m : ℝ)) *
          Real.sqrt (Real.log (Real.log (kr : ℝ)))) =
        2 * Real.sqrt ((kr : ℝ) / (m : ℝ)) * Real.sqrt (Real.log (Real.log (kr : ℝ))) := by
      field_simp [(Real.sqrt_pos.mpr hm_pos).ne']
    have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt (m : ℝ) * Real.sqrt ((kr : ℝ) / (m : ℝ)) * Real.sqrt (Real.log (Real.log (kr : ℝ))))
    linarith only [hmul, h2]
  have hδ_le_μ : δ_sub ≤ Real.sqrt ((kr : ℝ) / (m : ℝ)) * Real.sqrt (Real.log (Real.log (kr : ℝ))) := by
    dsimp only [δ_sub]; rw [hsc_eq]
    have hm1R : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hm1)
    have hcoef : (ε₀ / 8) / (m : ℝ) * (2 * Real.sqrt (m : ℝ)) ≤ 1 := by
      have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
      rw [div_mul_eq_mul_div, div_le_one hm_pos]
      nlinarith only [hε₀_le1, hm1R, hsq]
    have hmul := mul_le_mul_of_nonneg_right hcoef (by positivity : (0 : ℝ) ≤ Real.sqrt ((kr : ℝ) / (m : ℝ)) * Real.sqrt (Real.log (Real.log (kr : ℝ))))
    linarith only [hmul, show (ε₀ / 8) / (m : ℝ) * (2 * Real.sqrt (m : ℝ) * Real.sqrt ((kr : ℝ) / (m : ℝ)) * Real.sqrt (Real.log (Real.log (kr : ℝ)))) =
      ((ε₀ / 8) / (m : ℝ) * (2 * Real.sqrt (m : ℝ))) * (Real.sqrt ((kr : ℝ) / (m : ℝ)) * Real.sqrt (Real.log (Real.log (kr : ℝ)))) by ring]
  have hlogkr_pos : 0 < Real.log (kr : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have hlogkr_ge_S2 : S_req ^ 2 ≤ Real.log (kr : ℝ) := by
    have h1 := Real.exp_le_exp.mpr hll_ge
    rw [Real.exp_log hlogkr_pos] at h1
    linarith only [h1, Real.add_one_le_exp (S_req ^ 2)]
  have hrt_kr_ge_log2 : (Real.log (kr : ℝ)) ^ 2 / 5 ≤ Real.sqrt (kr : ℝ) := by
    have hexp := Real.sum_le_exp_of_nonneg hlogkr_pos.le 5
    simp [Finset.sum_range_succ, Nat.factorial] at hexp
    rw [Real.exp_log hkr_pos] at hexp
    have h4 : (Real.log (kr : ℝ)) ^ 4 / 24 ≤ (kr : ℝ) := by
      have hnn : 0 ≤ 1 + Real.log (kr : ℝ) + (Real.log (kr : ℝ)) ^ 2 / 2 + (Real.log (kr : ℝ)) ^ 3 / 6 := by positivity
      linarith only [hexp, hnn]
    have hsq : ((Real.log (kr : ℝ)) ^ 2 / 5) ^ 2 ≤ (kr : ℝ) := by
      have : ((Real.log (kr : ℝ)) ^ 2 / 5) ^ 2 = (Real.log (kr : ℝ)) ^ 4 / 25 := by ring
      rw [this]; linarith only [h4, pow_nonneg hlogkr_pos.le 4]
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (Real.log (kr : ℝ)) ^ 2 / 5)]
    exact Real.sqrt_le_sqrt hsq
  have hμδ_le : |μ| + δ_sub ≤ ((η / 8) / 16) * (d : ℝ) := by
    have hm_rt : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
      have hsq : (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
      have hm1R : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
      nlinarith only [hsq, hm1R, Real.sqrt_nonneg (m : ℝ)]
    have hcoef_le : 768 / η * Real.sqrt (m : ℝ) ≤ Real.log (kr : ℝ) / 5 := by
      have h1 : 768 / η * Real.sqrt (m : ℝ) ≤ 2 * S_req := by
        have h2 : 768 / η * Real.sqrt (m : ℝ) ≤ 1024 * (m : ℝ) / η := by
          rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by nlinarith only [hm_rt, hm_pos]) hη0.le
        linarith only [h2, hS_right, show 1024 * (m : ℝ) / η = 2 * (512 * (m : ℝ) / η) by ring]
      have h2 : 2 * S_req ≤ S_req ^ 2 / 5 := by nlinarith only [hS16]
      linarith only [h1, h2, hlogkr_ge_S2]
    have hrt_ll_le : Real.sqrt (Real.log (Real.log (kr : ℝ))) ≤ Real.log (kr : ℝ) := by
      have h1 : Real.log (Real.log (kr : ℝ)) ≤ Real.log (kr : ℝ) :=
        Real.log_le_log hlogkr_pos (by linarith only [Real.log_le_sub_one_of_pos hkr_pos])
      have hlog1 : 1 ≤ Real.log (kr : ℝ) := by nlinarith only [hS16, hlogkr_ge_S2]
      have hsq : Real.log (Real.log (kr : ℝ)) ≤ (Real.log (kr : ℝ)) ^ 2 := by nlinarith only [h1, hlog1]
      exact le_trans (Real.sqrt_le_sqrt hsq) (by rw [Real.sqrt_sq hlogkr_pos.le])
    have hmul : 768 / η * Real.sqrt (m : ℝ) * Real.sqrt (Real.log (Real.log (kr : ℝ))) ≤ Real.sqrt (kr : ℝ) := by
      have h1 := mul_le_mul hcoef_le hrt_ll_le (Real.sqrt_nonneg _) (div_nonneg hlogkr_pos.le (by norm_num))
      have h2 : Real.log (kr : ℝ) / 5 * Real.log (kr : ℝ) = (Real.log (kr : ℝ)) ^ 2 / 5 := by ring
      linarith only [h1, h2, hrt_kr_ge_log2]
    have hdiv_m : 768 / η * Real.sqrt (Real.log (Real.log (kr : ℝ))) ≤ Real.sqrt ((kr : ℝ) / (m : ℝ)) := by
      rw [Real.sqrt_div hkr_pos.le, le_div_iff₀ (Real.sqrt_pos.mpr hm_pos)]
      linarith only [hmul, show 768 / η * Real.sqrt (Real.log (Real.log (kr : ℝ))) * Real.sqrt (m : ℝ) =
        768 / η * Real.sqrt (m : ℝ) * Real.sqrt (Real.log (Real.log (kr : ℝ))) by ring]
    have hmul2 := mul_le_mul_of_nonneg_right hdiv_m (Real.sqrt_nonneg ((kr : ℝ) / (m : ℝ)))
    rw [Real.mul_self_sqrt (by positivity)] at hmul2
    have hstep : 3 * Real.sqrt ((kr : ℝ) / (m : ℝ)) * Real.sqrt (Real.log (Real.log (kr : ℝ))) ≤
        (η / 256) * ((kr : ℝ) / (m : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hmul2 (show (0 : ℝ) ≤ η / 256 by positivity)
      have hlhs : η / 256 * (768 / η * Real.sqrt (Real.log (Real.log (kr : ℝ))) * Real.sqrt ((kr : ℝ) / (m : ℝ))) =
          3 * Real.sqrt ((kr : ℝ) / (m : ℝ)) * Real.sqrt (Real.log (Real.log (kr : ℝ))) := by
        field_simp [hη0.ne']; ring
      linarith only [h1, hlhs]
    have hstep2 : (η / 256) * ((kr : ℝ) / (m : ℝ)) ≤ ((η / 8) / 16) * (d : ℝ) := by
      have := mul_le_mul_of_nonneg_left hd_half (show (0 : ℝ) ≤ (η / 8) / 16 by positivity)
      linarith only [this, show ((η / 8) / 16) * ((kr : ℝ) / (2 * (m : ℝ))) = (η / 256) * ((kr : ℝ) / (m : ℝ)) by ring]
    linarith only [hμ_abs, hδ_le_μ, hstep, hstep2]
  -- Apply `syrSumLaw_moderate_dev_lower_st` with `η_sub = η / 8`:
  have hmod := syrSumLaw_moderate_dev_lower_st hd16 (η := η / 8) (μ := μ) (δ := δ_sub)
    (by positivity) (by linarith only [hη16]) hδ_ge hμδ_le
  have hcongr : syrSumLaw d (fun S => |(2 * (d : ℝ) - (S : ℝ)) - μ| ≤ δ_sub) =
      syrSumLaw d (fun S => |(2 * (d : ℝ) - (S : ℝ)) / walkLILScale kr - (1 - η) * Δg| ≤ (ε₀ / 8) / (m : ℝ)) := by
    refine syrSumLaw_congr d fun S => ?_
    dsimp only [μ, δ_sub]
    rw [show (2 * (d : ℝ) - (S : ℝ)) / walkLILScale kr - (1 - η) * Δg =
      ((2 * (d : ℝ) - (S : ℝ)) - (1 - η) * Δg * walkLILScale kr) / walkLILScale kr by field_simp [hsc_pos.ne'],
      abs_div, abs_of_pos hsc_pos, div_le_iff₀ hsc_pos]
  rw [← hcongr]
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (by norm_num)) hmod
  -- Bound `(1 + η/8) * μ^2 / (4 d) + 8 * (|μ| + 4) / √d`:
  have hterm1 : (1 + η / 8) * μ ^ 2 / (4 * (d : ℝ)) ≤
      (1 + η / 4) * (1 - η) ^ 2 * (m : ℝ) * Δg ^ 2 * Real.log (Real.log (kr : ℝ)) := by
    have hμ_sq : μ ^ 2 = (1 - η) ^ 2 * Δg ^ 2 * (4 * (kr : ℝ) * Real.log (Real.log (kr : ℝ))) := by
      dsimp only [μ]; rw [mul_pow, mul_pow, hsc_sq]
    rw [hμ_sq]
    have h1 : (1 + η / 8) / (1 - 2 / (R : ℝ)) ≤ 1 + η / 4 := by
      rw [div_le_iff₀ (by linarith only [h2R, hη16])]
      nlinarith only [h2R, hη0, hη16]
    have hratio : (1 + η / 8) * (kr : ℝ) / (d : ℝ) ≤ (1 + η / 4) * (m : ℝ) := by
      rw [div_le_iff₀ hd_pos]
      have h2 := mul_le_mul_of_nonneg_left hd_lo (show (0 : ℝ) ≤ 1 + η / 4 by positivity)
      have h3 : (1 + η / 8) * ((kr : ℝ) / (m : ℝ)) ≤ (1 + η / 4) * ((1 - 2 / (R : ℝ)) * ((kr : ℝ) / (m : ℝ))) := by
        have := (div_le_iff₀ (by linarith only [h2R, hη16])).mp h1
        have hmul := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ (kr : ℝ) / (m : ℝ) by positivity)
        linarith only [hmul, show (1 + η / 4) * (1 - 2 / (R : ℝ)) * ((kr : ℝ) / (m : ℝ)) =
          (1 + η / 4) * ((1 - 2 / (R : ℝ)) * ((kr : ℝ) / (m : ℝ))) by ring]
      have h4 : (1 + η / 8) * ((kr : ℝ) / (m : ℝ)) ≤ (1 + η / 4) * (d : ℝ) := le_trans h3 h2
      have h5 := mul_le_mul_of_nonneg_right h4 hm_pos.le
      rw [mul_assoc, div_mul_cancel₀ _ hm_pos.ne'] at h5
      linarith only [h5, show (1 + η / 4) * (d : ℝ) * (m : ℝ) = (1 + η / 4) * (m : ℝ) * (d : ℝ) by ring]
    have hfac_eq : (1 + η / 8) * ((1 - η) ^ 2 * Δg ^ 2 * (4 * (kr : ℝ) * Real.log (Real.log (kr : ℝ)))) / (4 * (d : ℝ)) =
        ((1 + η / 8) * (kr : ℝ) / (d : ℝ)) * ((1 - η) ^ 2 * Δg ^ 2 * Real.log (Real.log (kr : ℝ))) := by
      field_simp [hd_pos.ne']
    rw [hfac_eq]
    have hmul := mul_le_mul_of_nonneg_right hratio (show (0 : ℝ) ≤ (1 - η) ^ 2 * Δg ^ 2 * Real.log (Real.log (kr : ℝ)) by positivity)
    linarith only [hmul, show (1 + η / 4) * (m : ℝ) * ((1 - η) ^ 2 * Δg ^ 2 * Real.log (Real.log (kr : ℝ))) =
      (1 + η / 4) * (1 - η) ^ 2 * (m : ℝ) * Δg ^ 2 * Real.log (Real.log (kr : ℝ)) by ring]
  have hterm2 : 8 * (|μ| + 4) / Real.sqrt (d : ℝ) ≤ (η / (8 * (m : ℝ))) * Real.log (Real.log (kr : ℝ)) := by
    have hpart1 : 8 * |μ| / Real.sqrt (d : ℝ) ≤ 32 * Real.sqrt (Real.log (Real.log (kr : ℝ))) := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hd_pos)]
      have h1 := mul_le_mul_of_nonneg_left hrt_d_ge (show (0 : ℝ) ≤ 32 * Real.sqrt (Real.log (Real.log (kr : ℝ))) by positivity)
      linarith only [h1, hμ_abs, show 32 * Real.sqrt (Real.log (Real.log (kr : ℝ))) * (Real.sqrt ((kr : ℝ) / (m : ℝ)) / 2) =
        8 * (2 * Real.sqrt ((kr : ℝ) / (m : ℝ)) * Real.sqrt (Real.log (Real.log (kr : ℝ)))) by ring]
    have hpart2 : 32 / Real.sqrt (d : ℝ) ≤ 32 * Real.sqrt (Real.log (Real.log (kr : ℝ))) := by
      have hd_ge1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr (by omega))
      have hll_ge1 : (1 : ℝ) ≤ Real.sqrt (Real.log (Real.log (kr : ℝ))) := by linarith only [hS16, hrt_ll_ge]
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hd_pos)]
      nlinarith only [hd_ge1, hll_ge1]
    have hsum64 : 64 * Real.sqrt (Real.log (Real.log (kr : ℝ))) ≤ (η / (8 * (m : ℝ))) * Real.log (Real.log (kr : ℝ)) := by
      have h1 : 512 * (m : ℝ) / η ≤ Real.sqrt (Real.log (Real.log (kr : ℝ))) := le_trans hS_right hrt_ll_ge
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (η / (8 * (m : ℝ))) * Real.sqrt (Real.log (Real.log (kr : ℝ))) by positivity)
      have hlhs : (η / (8 * (m : ℝ))) * Real.sqrt (Real.log (Real.log (kr : ℝ))) * (512 * (m : ℝ) / η) =
          64 * Real.sqrt (Real.log (Real.log (kr : ℝ))) := by field_simp [hm_pos.ne', hη0.ne']; ring
      have hrhs : (η / (8 * (m : ℝ))) * Real.sqrt (Real.log (Real.log (kr : ℝ))) * Real.sqrt (Real.log (Real.log (kr : ℝ))) =
          (η / (8 * (m : ℝ))) * Real.log (Real.log (kr : ℝ)) := by
        rw [mul_assoc, Real.mul_self_sqrt hll_pos.le]
      linarith only [h2, hlhs, hrhs]
    have hsplit : 8 * (|μ| + 4) / Real.sqrt (d : ℝ) = 8 * |μ| / Real.sqrt (d : ℝ) + 32 / Real.sqrt (d : ℝ) := by ring
    linarith only [hsplit, hpart1, hpart2, hsum64]
  linarith only [hterm1, hterm2]

/-- Macro-block hit event on the Syracuse valuation slice of length `L = R^r - R^{r-1}`. -/
private def syrHitSlice_st (g : ℝ → ℝ) (m R : ℕ) (ε₀ η : ℝ) (r : ℕ) (u : List ℕ) : Prop :=
  let L := R ^ r - R ^ (r - 1)
  let sb : ℕ → ℕ := fun j => j * L / m
  (∀ j < m,
    |(syrWalkSeq_st u (sb (j + 1)) - syrWalkSeq_st u (sb j)) / walkLILScale (R ^ r) -
      (1 - η) * (g (((j + 1 : ℕ) : ℝ) / (m : ℝ)) - g ((j : ℝ) / (m : ℝ)))| ≤ (ε₀ / 8) / (m : ℝ)) ∧
  (∀ j < m, ∀ q, sb j ≤ q → q ≤ sb (j + 1) →
    |syrWalkSeq_st u q - syrWalkSeq_st u (sb j)| / walkLILScale (R ^ r) ≤ ε₀ / 8)

/-- Macro-block Syracuse hit probability lower bound:
`syrTupleLaw (R^r - R^{r-1}) (syrHitSlice_st g m R ε₀ η r) ≥ (1 / 2) * (3 / 8)^m * (log R)^{-(1-η)} * r^{-(1-η)}`. -/
private theorem syr_lower_hitSlice_ge_st {g : ℝ → ℝ} (hg : InStrassenBall g)
    {m R r : ℕ} {ε₀ η S_req : ℝ}
    (hm1 : 1 ≤ m) (hR80 : 80 ≤ R) (hr8 : 8 ≤ r)
    (hε₀_pos : 0 < ε₀) (hε₀_le1 : ε₀ ≤ 1) (hη0 : 0 < η) (hη16 : η ≤ 1 / 16)
    (hm_ge : 20000 / ε₀ ^ 2 ≤ (m : ℝ)) (hR64 : 64 / η ≤ (R : ℝ))
    (hS_left : 512 * (m : ℝ) / (ε₀ * η) ≤ S_req) (hS_right : 512 * (m : ℝ) / η ≤ S_req)
    (hS16 : 16 ≤ S_req) (hR_le_2S : (R : ℝ) ≤ 2 * S_req)
    (hll_ge : S_req ^ 2 ≤ Real.log (Real.log ((R ^ r : ℕ) : ℝ)))
    (hlog_osc : 24 * (m : ℝ) / ((3 / 8 : ℝ) ^ m) + 4 ≤ Real.log ((R ^ r : ℕ) : ℝ)) :
    (1 / 2 : ℝ) * (3 / 8 : ℝ) ^ m * (Real.log (R : ℝ)) ^ (-(1 - η)) * (r : ℝ) ^ (-(1 - η)) ≤
      syrTupleLaw (R ^ r - R ^ (r - 1)) (syrHitSlice_st g m R ε₀ η r) := by
  set kr := R ^ r
  set kprev := R ^ (r - 1)
  set L := kr - kprev
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have hkr_eq : kr = R * kprev := by dsimp only [kr, kprev]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hL_eq : L = (R - 1) * kprev := by
    dsimp only [L]; rw [hkr_eq, Nat.sub_mul, one_mul]
  have hkr16 : 16 ≤ kr := by
    have h1 : 80 ^ 1 ≤ R ^ r := le_trans (Nat.pow_le_pow_right (by norm_num) (show 1 ≤ r by omega))
      (Nat.pow_le_pow_left hR80 r)
    dsimp only [kr]; omega
  have hkr_pos : (0 : ℝ) < (kr : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogkr_eq : Real.log (kr : ℝ) = (r : ℝ) * Real.log (R : ℝ) := by
    dsimp only [kr]; rw [Nat.cast_pow, Real.log_pow]
  have hlogkr_pos : 0 < Real.log (kr : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have hll_pos : 0 < Real.log (Real.log (kr : ℝ)) := log_log_pos_of_ge_16_st hkr16
  have hsc_pos : 0 < walkLILScale kr := walkLILScale_pos_st hkr16
  have hsc_sq : walkLILScale kr ^ 2 = 4 * (kr : ℝ) * Real.log (Real.log (kr : ℝ)) := by
    unfold walkLILScale; exact Real.sq_sqrt (by positivity)
  have hSreq_pos : 0 < S_req := by linarith only [hS16]
  set sb : ℕ → ℕ := fun j => j * L / m
  have hsbm : sb m = L := by dsimp only [sb]; exact Nat.mul_div_cancel_left L (by omega)
  have hlogkr_ge_S2 : S_req ^ 2 ≤ Real.log (kr : ℝ) := by
    have h1 := Real.exp_le_exp.mpr hll_ge
    rw [Real.exp_log hlogkr_pos] at h1
    linarith only [h1, Real.add_one_le_exp (S_req ^ 2)]
  have hkr_big : (16 * (m : ℝ) * (R : ℝ)) ^ 2 ≤ (kr : ℝ) := by
    have h1 : 16 * (m : ℝ) * (R : ℝ) ≤ S_req ^ 2 := by
      have hm_le_S : (m : ℝ) ≤ S_req / 32 := by
        have h1' : 512 * (m : ℝ) ≤ S_req * η := (div_le_iff₀ hη0).mp hS_right
        nlinarith only [h1', hη16, hSreq_pos]
      nlinarith only [hm_le_S, hR_le_2S, hS16]
    have h2 : (S_req ^ 2) ^ 2 ≤ (kr : ℝ) := by
      have hexp := Real.sum_le_exp_of_nonneg hlogkr_pos.le 3
      simp [Finset.sum_range_succ, Nat.factorial] at hexp
      rw [Real.exp_log hkr_pos] at hexp
      have h3 : (Real.log (kr : ℝ)) ^ 2 ≤ (kr : ℝ) := by
        have h4 : (Real.log (kr : ℝ)) ^ 2 / 2 ≤ (kr : ℝ) := by linarith only [hexp, hlogkr_pos]
        -- Use degree 4: `exp y ≥ y^3 / 6 ≥ y^2` for `y ≥ 6`!
        have hexp4 := Real.sum_le_exp_of_nonneg hlogkr_pos.le 4
        simp [Finset.sum_range_succ, Nat.factorial] at hexp4
        rw [Real.exp_log hkr_pos] at hexp4
        have hy6 : (6 : ℝ) ≤ Real.log (kr : ℝ) := by nlinarith only [hS16, hlogkr_ge_S2]
        have hy3 : (Real.log (kr : ℝ)) ^ 2 ≤ (Real.log (kr : ℝ)) ^ 3 / 6 := by nlinarith only [hy6, sq_nonneg (Real.log (kr : ℝ))]
        have hnn : 0 ≤ 1 + Real.log (kr : ℝ) + (Real.log (kr : ℝ)) ^ 2 / 2 := by positivity
        linarith only [hexp4, hy3, hnn]
      nlinarith only [h3, hlogkr_ge_S2, sq_nonneg S_req]
    nlinarith only [h1, h2, show (0 : ℝ) ≤ 16 * (m : ℝ) * (R : ℝ) by positivity]
  have hd_bounds : ∀ j : Fin m,
      16 ≤ sb (j.val + 1) - sb j.val ∧
      (1 - 2 / (R : ℝ)) * ((kr : ℝ) / (m : ℝ)) ≤ ((sb (j.val + 1) - sb j.val : ℕ) : ℝ) ∧
      ((sb (j.val + 1) - sb j.val : ℕ) : ℝ) ≤ (kr : ℝ) / (m : ℝ) := by
    intro j
    have hL_R : (L : ℝ) = (1 - 1 / (R : ℝ)) * (kr : ℝ) := by
      have hkp : (kprev : ℝ) = (kr : ℝ) / (R : ℝ) := by
        have h1 : (kr : ℝ) = (R : ℝ) * (kprev : ℝ) := by exact_mod_cast hkr_eq
        rw [h1]; field_simp [hR_pos.ne']
      have hkple : kprev ≤ kr := by rw [hkr_eq]; exact Nat.le_mul_of_pos_left kprev (by omega)
      dsimp only [L]; rw [Nat.cast_sub hkple, hkp]; ring
    have hdiv_hi : ∀ q : ℕ, (sb q : ℝ) ≤ (q : ℝ) * (L : ℝ) / (m : ℝ) := fun q => by
      rw [le_div_iff₀ hm_pos]; exact_mod_cast Nat.div_mul_le_self (q * L) m
    have hdiv_lo : ∀ q : ℕ, (q : ℝ) * (L : ℝ) / (m : ℝ) - 1 < (sb q : ℝ) := fun q => by
      have hdiv := Nat.div_add_mod (q * L) m
      have hmod := Nat.mod_lt (q * L) (show 0 < m by omega)
      have hlt : q * L < m * (q * L / m) + m := by omega
      have hltR : (q : ℝ) * (L : ℝ) < (m : ℝ) * (sb q : ℝ) + (m : ℝ) := by exact_mod_cast hlt
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hm_pos]; linarith only [hltR]
    have hmono_j : sb j.val ≤ sb (j.val + 1) :=
      Nat.div_le_div_right (Nat.mul_le_mul_right L (Nat.le_succ j.val))
    have hsub_L : ((j.val + 1 : ℕ) : ℝ) * (L : ℝ) / (m : ℝ) - (j.val : ℝ) * (L : ℝ) / (m : ℝ) = (L : ℝ) / (m : ℝ) := by
      push_cast; ring
    have hLm_ge : 16 * (R : ℝ) ≤ (kr : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]
      have h1 : 16 * (m : ℝ) * (R : ℝ) ≤ (16 * (m : ℝ) * (R : ℝ)) ^ 2 := by
        have : (1 : ℝ) ≤ 16 * (m : ℝ) * (R : ℝ) := by
          have hm1R : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
          have hR1R : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr (by omega)
          nlinarith only [hm1R, hR1R]
        nlinarith only [this]
      linarith only [h1, hkr_big]
    have h1_le_krRm : 1 ≤ (1 / (R : ℝ)) * ((kr : ℝ) / (m : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hLm_ge (show (0 : ℝ) ≤ 1 / (R : ℝ) by positivity)
      have hsimp : (1 / (R : ℝ)) * (16 * (R : ℝ)) = 16 := by field_simp [hR_pos.ne']
      linarith only [h1, hsimp]
    have hlo : (1 - 2 / (R : ℝ)) * ((kr : ℝ) / (m : ℝ)) ≤ ((sb (j.val + 1) - sb j.val : ℕ) : ℝ) := by
      rw [Nat.cast_sub hmono_j]
      have h1 := hdiv_lo (j.val + 1); have h2 := hdiv_hi j.val
      have h3 : (L : ℝ) / (m : ℝ) = (1 - 1 / (R : ℝ)) * ((kr : ℝ) / (m : ℝ)) := by rw [hL_R]; ring
      linarith only [h1, h2, hsub_L, h3, h1_le_krRm,
        show (1 - 2 / (R : ℝ)) * ((kr : ℝ) / (m : ℝ)) =
          (1 - 1 / (R : ℝ)) * ((kr : ℝ) / (m : ℝ)) - (1 / (R : ℝ)) * ((kr : ℝ) / (m : ℝ)) by ring]
    have hhi : ((sb (j.val + 1) - sb j.val : ℕ) : ℝ) ≤ (kr : ℝ) / (m : ℝ) := by
      rw [Nat.cast_sub hmono_j]
      have h1 := hdiv_hi (j.val + 1); have h2 := hdiv_lo j.val
      have h3 : (L : ℝ) / (m : ℝ) = (1 - 1 / (R : ℝ)) * ((kr : ℝ) / (m : ℝ)) := by rw [hL_R]; ring
      linarith only [h1, h2, hsub_L, h3, h1_le_krRm,
        show (1 - 1 / (R : ℝ)) * ((kr : ℝ) / (m : ℝ)) =
          (kr : ℝ) / (m : ℝ) - (1 / (R : ℝ)) * ((kr : ℝ) / (m : ℝ)) by ring]
    have hd16 : 16 ≤ sb (j.val + 1) - sb j.val := by
      have hR80R : (80 : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr hR80
      have h2R_le : 2 / (R : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hR_pos (by norm_num)]; linarith only [hR80R]
      have h1 : 16 ≤ (1 - 2 / (R : ℝ)) * ((kr : ℝ) / (m : ℝ)) := by nlinarith only [h2R_le, hLm_ge, hR80R]
      exact Nat.cast_le.mp (le_trans h1 hlo)
    exact ⟨hd16, hlo, hhi⟩
  have hsb_inc : ∀ j < m, sb j < sb (j + 1) := fun j hj => by
    have h1 := (hd_bounds ⟨j, hj⟩).1; dsimp only at h1; omega
  have hL1 : 1 ≤ L := by
    have h0 := (hd_bounds ⟨0, by omega⟩).1; dsimp only at h0; simp only [Nat.zero_add] at h0
    have h1 := mono_le_of_step_st (fun j hj => (hsb_inc j hj).le) (a := 1) (b := m) hm1 le_rfl
    rw [hsbm] at h1; omega
  -- Step A: `m` independent sub-block endpoint hits via `syrTupleLaw_slices_all_eq_prod_st`.
  have hA_all_ge : (3 / 8 : ℝ) ^ m * (Real.log (kr : ℝ)) ^ (-(1 - η)) ≤
      syrTupleLaw L (fun u => ∀ j < m,
        |(syrWalkSeq_st u (sb (j + 1)) - syrWalkSeq_st u (sb j)) / walkLILScale kr -
          (1 - η) * (g (((j + 1 : ℕ) : ℝ) / (m : ℝ)) - g ((j : ℝ) / (m : ℝ)))| ≤ (ε₀ / 8) / (m : ℝ)) := by
    let A : ℕ → List ℕ → Prop := fun j v =>
      if hj : j < m then
        |(2 * ((sb (j + 1) - sb j : ℕ) : ℝ) - (v.sum : ℝ)) / walkLILScale kr -
          (1 - η) * (g (((j + 1 : ℕ) : ℝ) / (m : ℝ)) - g ((j : ℝ) / (m : ℝ)))| ≤ (ε₀ / 8) / (m : ℝ)
      else True
    have hcongr : syrTupleLaw L (fun u => ∀ j < m,
          |(syrWalkSeq_st u (sb (j + 1)) - syrWalkSeq_st u (sb j)) / walkLILScale kr -
            (1 - η) * (g (((j + 1 : ℕ) : ℝ) / (m : ℝ)) - g ((j : ℝ) / (m : ℝ)))| ≤ (ε₀ / 8) / (m : ℝ)) =
        syrTupleLaw L (fun u => ∀ j < m, A j ((u.drop (sb j)).take (sb (j + 1) - sb j))) := by
      apply le_antisymm <;> refine syrTupleLaw_mono L fun u hu j hj => ?_
      · dsimp only [A]; simp only [hj, ↓reduceDIte]
        have hs := syrWalkSeq_slice_st u (a := sb j) (d := sb (j + 1) - sb j) (q := sb (j + 1) - sb j) le_rfl
        rw [Nat.add_sub_of_le (hsb_inc j hj).le] at hs
        have htake_self : (((u.drop (sb j)).take (sb (j + 1) - sb j)).take (sb (j + 1) - sb j)).sum =
            ((u.drop (sb j)).take (sb (j + 1) - sb j)).sum := by rw [List.take_take, Nat.min_self]
        unfold syrWalkSeq_st at hs; rw [htake_self] at hs
        have := hu j hj; unfold syrWalkSeq_st at this; rwa [hs] at this
      · have h1 := hu j hj; dsimp only [A] at h1; simp only [hj, ↓reduceDIte] at h1
        have hs := syrWalkSeq_slice_st u (a := sb j) (d := sb (j + 1) - sb j) (q := sb (j + 1) - sb j) le_rfl
        rw [Nat.add_sub_of_le (hsb_inc j hj).le] at hs
        have htake_self : (((u.drop (sb j)).take (sb (j + 1) - sb j)).take (sb (j + 1) - sb j)).sum =
            ((u.drop (sb j)).take (sb (j + 1) - sb j)).sum := by rw [List.take_take, Nat.min_self]
        unfold syrWalkSeq_st at hs ⊢; rw [htake_self] at hs; rwa [hs]
    rw [hcongr, syrTupleLaw_slices_all_eq_prod_st hL1 hsb_inc hsbm.le A, ← Fin.prod_univ_eq_prod_range]
    have hprod_le := finset_prod_le_prod_st (Finset.univ : Finset (Fin m))
      (fun j : Fin m => (3 / 8 : ℝ) * Real.exp (-((1 + η / 4) * (1 - η) ^ 2 * (m : ℝ) *
        (g (((j.val + 1 : ℕ) : ℝ) / (m : ℝ)) - g ((j.val : ℝ) / (m : ℝ))) ^ 2 *
        Real.log (Real.log (kr : ℝ)) + (η / (8 * (m : ℝ))) * Real.log (Real.log (kr : ℝ)))))
      (fun j : Fin m => syrTupleLaw (sb (j.val + 1) - sb j.val) (A j.val))
      (fun _ _ => by positivity) fun j _ => by
        have hd1 : 1 ≤ sb (j.val + 1) - sb j.val := by have := (hd_bounds j).1; omega
        have hAeq : syrTupleLaw (sb (j.val + 1) - sb j.val) (A j.val) =
            syrSumLaw (sb (j.val + 1) - sb j.val) (fun S =>
              |(2 * ((sb (j.val + 1) - sb j.val : ℕ) : ℝ) - (S : ℝ)) / walkLILScale kr -
                (1 - η) * (g (((j.val + 1 : ℕ) : ℝ) / (m : ℝ)) - g ((j.val : ℝ) / (m : ℝ)))| ≤
                (ε₀ / 8) / (m : ℝ)) := by
          rw [← syrTupleLaw_sum_eq_syrSumLaw_st hd1]
          apply le_antisymm <;> refine syrTupleLaw_mono _ fun v hv => by
            dsimp only [A] at hv ⊢; simp only [j.isLt, ↓reduceDIte] at hv ⊢; exact hv
        rw [hAeq]
        exact syr_lower_subblock_hit_st hg hm1 hR80 hkr16 (hd_bounds j).1 hε₀_pos hε₀_le1 hη0 hη16
          hR64 hS_left hS_right hS16 hll_ge (hd_bounds j).2.1 (hd_bounds j).2.2 j
    have hprod_eq : ∏ j : Fin m, ((3 / 8 : ℝ) * Real.exp (-((1 + η / 4) * (1 - η) ^ 2 * (m : ℝ) *
          (g (((j.val + 1 : ℕ) : ℝ) / (m : ℝ)) - g ((j.val : ℝ) / (m : ℝ))) ^ 2 *
          Real.log (Real.log (kr : ℝ)) + (η / (8 * (m : ℝ))) * Real.log (Real.log (kr : ℝ))))) =
        (3 / 8 : ℝ) ^ m * Real.exp (-(((1 + η / 4) * (1 - η) ^ 2 *
          gridEnergy m (fun j => g ((j : ℝ) / (m : ℝ))) + η / 8) * Real.log (Real.log (kr : ℝ)))) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum, Finset.sum_neg_distrib, Finset.sum_add_distrib]
      congr 2
      have hsum1 : ∑ j : Fin m, (1 + η / 4) * (1 - η) ^ 2 * (m : ℝ) *
          (g (((j.val + 1 : ℕ) : ℝ) / (m : ℝ)) - g ((j.val : ℝ) / (m : ℝ))) ^ 2 *
          Real.log (Real.log (kr : ℝ)) =
          (1 + η / 4) * (1 - η) ^ 2 * gridEnergy m (fun j => g ((j : ℝ) / (m : ℝ))) *
            Real.log (Real.log (kr : ℝ)) := by
        unfold gridEnergy; rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hsum2 : ∑ _j : Fin m, (η / (8 * (m : ℝ))) * Real.log (Real.log (kr : ℝ)) =
          (η / 8) * Real.log (Real.log (kr : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hm_pos.ne']
      rw [hsum1, hsum2]; ring
    have hen_le1 := gridEnergy_of_strassenBall hm1 hg
    have hcoef : (1 + η / 4) * (1 - η) ^ 2 * gridEnergy m (fun j => g ((j : ℝ) / (m : ℝ))) + η / 8 ≤ 1 - η := by
      have h1 : (1 + η / 4) * (1 - η) ^ 2 * gridEnergy m (fun j => g ((j : ℝ) / (m : ℝ))) ≤
          (1 + η / 4) * (1 - η) ^ 2 := by
        have hnn : 0 ≤ (1 + η / 4) * (1 - η) ^ 2 := by positivity
        nlinarith only [hen_le1, hnn]
      have h2 : (1 - η) - ((1 + η / 4) * (1 - η) ^ 2 + η / 8) =
          η * (5 / 8 - (1 / 2) * η - (1 / 4) * η ^ 2) := by ring
      have hpos : 0 ≤ 5 / 8 - (1 / 2) * η - (1 / 4) * η ^ 2 := by nlinarith only [hη0, hη16]
      nlinarith only [h1, h2, hpos, hη0]
    have hexp_ge : (Real.log (kr : ℝ)) ^ (-(1 - η)) ≤
        Real.exp (-(((1 + η / 4) * (1 - η) ^ 2 *
          gridEnergy m (fun j => g ((j : ℝ) / (m : ℝ))) + η / 8) * Real.log (Real.log (kr : ℝ)))) := by
      rw [Real.rpow_def_of_pos hlogkr_pos]
      exact Real.exp_le_exp.mpr (by nlinarith only [hcoef, hll_pos])
    rw [hprod_eq] at hprod_le
    exact le_trans (mul_le_mul_of_nonneg_left hexp_ge (by positivity)) hprod_le
  -- Step B: Union bound on the `m` sub-block oscillations (`≤ 12 m * (log kr)^{-4}`).
  have hosc_bad : syrTupleLaw L (fun u => ∃ j < m, ∃ q, sb j ≤ q ∧ q ≤ sb (j + 1) ∧
        (ε₀ / 8) * walkLILScale kr < |syrWalkSeq_st u q - syrWalkSeq_st u (sb j)|) ≤
      12 * (m : ℝ) * (Real.log (kr : ℝ)) ^ (-(4 : ℝ)) := by
    have hle1 : syrTupleLaw L (fun u => ∃ j < m, ∃ q, sb j ≤ q ∧ q ≤ sb (j + 1) ∧
          (ε₀ / 8) * walkLILScale kr < |syrWalkSeq_st u q - syrWalkSeq_st u (sb j)|) ≤
        ∑ j ∈ Finset.range m, syrTupleLaw L (fun u => ∃ q, sb j ≤ q ∧ q ≤ sb (j + 1) ∧
          (ε₀ / 8) * walkLILScale kr ≤ |syrWalkSeq_st u q - syrWalkSeq_st u (sb j)|) := by
      refine le_trans (syrTupleLaw_mono L fun u hu => ?_) (syrTupleLaw_exists_le_sum hL1 (Finset.range m) _)
      rcases hu with ⟨j, hjm, q, hq1, hq2, hgt⟩
      exact ⟨j, Finset.mem_range.mpr hjm, q, hq1, hq2, hgt.le⟩
    have hterm : ∀ j ∈ Finset.range m,
        syrTupleLaw L (fun u => ∃ q, sb j ≤ q ∧ q ≤ sb (j + 1) ∧
          (ε₀ / 8) * walkLILScale kr ≤ |syrWalkSeq_st u q - syrWalkSeq_st u (sb j)|) ≤
        12 * (Real.log (kr : ℝ)) ^ (-(4 : ℝ)) := by
      intro j hj
      have hjm : j < m := Finset.mem_range.mp hj
      have hd16 : 16 ≤ sb (j + 1) - sb j := (hd_bounds ⟨j, hjm⟩).1
      have hd_hi : ((sb (j + 1) - sb j : ℕ) : ℝ) ≤ (kr : ℝ) / (m : ℝ) := (hd_bounds ⟨j, hjm⟩).2.2
      have hle_L : sb j + (sb (j + 1) - sb j) ≤ L := by
        have h1 := mono_le_of_step_st (fun r hr => (hsb_inc r hr).le) (a := j + 1) (b := m) hjm le_rfl
        have h2 := hsb_inc j hjm; omega
      have hslice : syrTupleLaw L (fun u => ∃ q, sb j ≤ q ∧ q ≤ sb (j + 1) ∧
            (ε₀ / 8) * walkLILScale kr ≤ |syrWalkSeq_st u q - syrWalkSeq_st u (sb j)|) =
          syrTupleLaw (sb (j + 1) - sb j) (fun v => ∃ q ≤ sb (j + 1) - sb j,
            (ε₀ / 8) * walkLILScale kr ≤ |2 * (q : ℝ) - ((v.take q).sum : ℝ)|) := by
        rw [← syrTupleLaw_slice_eq_st (m := L) (a := sb j) (d := sb (j + 1) - sb j) (by omega) hle_L]
        apply le_antisymm <;> refine syrTupleLaw_mono L fun u hu => ?_
        · rcases hu with ⟨q, hq1, hq2, hge⟩
          refine ⟨q - sb j, by omega, ?_⟩
          have hs := syrWalkSeq_slice_st u (a := sb j) (d := sb (j + 1) - sb j) (q := q - sb j) (by omega)
          rw [Nat.add_sub_of_le hq1] at hs; unfold syrWalkSeq_st at hs; rw [← hs]; exact hge
        · rcases hu with ⟨q, hq, hge⟩
          refine ⟨sb j + q, by omega, by omega, ?_⟩
          have hs := syrWalkSeq_slice_st u (a := sb j) (d := sb (j + 1) - sb j) (q := q) hq
          unfold syrWalkSeq_st at hs ⊢; rw [hs]; exact hge
      rw [hslice]
      set Λ : ℝ := (ε₀ / 8) * walkLILScale kr
      have htail := syrTupleLaw_max_dev_tail (by omega : 1 ≤ sb (j + 1) - sb j) (Λ := Λ)
        (mul_pos (by positivity) hsc_pos)
      have hmin_ge : 4 * Real.log (Real.log (kr : ℝ)) ≤
          min (Λ ^ 2 / (108 * ((sb (j + 1) - sb j : ℕ) : ℝ))) (Λ / 18) := by
        refine le_min ?_ ?_
        · rw [le_div_iff₀ (by positivity)]
          dsimp only [Λ]; rw [mul_pow, hsc_sq]
          have h1 : 4 * Real.log (Real.log (kr : ℝ)) * (108 * ((sb (j + 1) - sb j : ℕ) : ℝ)) ≤
              4 * Real.log (Real.log (kr : ℝ)) * (108 * ((kr : ℝ) / (m : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd_hi (by norm_num)) (by positivity)
          have h2 : 432 * (kr : ℝ) / (m : ℝ) ≤ (ε₀ / 8) ^ 2 * (4 * (kr : ℝ)) := by
            have h3 : (432 : ℝ) / (m : ℝ) ≤ (ε₀ / 8) ^ 2 * 4 := by
              rw [div_le_iff₀ hm_pos]
              have h4 : 20000 ≤ (m : ℝ) * ε₀ ^ 2 := by
                have := (div_le_iff₀ (sq_pos_of_pos hε₀_pos)).mp hm_ge; linarith only [this]
              have h5 : (ε₀ / 8) ^ 2 * 4 * (m : ℝ) = ((m : ℝ) * ε₀ ^ 2) / 16 := by ring
              linarith only [h4, h5]
            nlinarith only [h3, hkr_pos, show 432 * (kr : ℝ) / (m : ℝ) = (432 / (m : ℝ)) * (kr : ℝ) by ring]
          have h3 : 4 * Real.log (Real.log (kr : ℝ)) * (108 * ((kr : ℝ) / (m : ℝ))) =
              Real.log (Real.log (kr : ℝ)) * (432 * (kr : ℝ) / (m : ℝ)) := by ring
          nlinarith only [h1, h2, h3, hll_pos]
        · dsimp only [Λ]
          have hrt_kr_ge_log2 : (Real.log (kr : ℝ)) ^ 2 / 5 ≤ Real.sqrt (kr : ℝ) := by
            have hexp := Real.sum_le_exp_of_nonneg hlogkr_pos.le 5
            simp [Finset.sum_range_succ, Nat.factorial] at hexp
            rw [Real.exp_log hkr_pos] at hexp
            have hsq : ((Real.log (kr : ℝ)) ^ 2 / 5) ^ 2 ≤ (kr : ℝ) := by
              have hnn : 0 ≤ 1 + Real.log (kr : ℝ) + (Real.log (kr : ℝ)) ^ 2 / 2 + (Real.log (kr : ℝ)) ^ 3 / 6 := by positivity
              have h4 : (Real.log (kr : ℝ)) ^ 4 / 24 ≤ (kr : ℝ) := by linarith only [hexp, hnn]
              have : ((Real.log (kr : ℝ)) ^ 2 / 5) ^ 2 = (Real.log (kr : ℝ)) ^ 4 / 25 := by ring
              rw [this]; linarith only [h4, pow_nonneg hlogkr_pos.le 4]
            rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (Real.log (kr : ℝ)) ^ 2 / 5)]
            exact Real.sqrt_le_sqrt hsq
          have hrt_ll_le : Real.sqrt (Real.log (Real.log (kr : ℝ))) ≤ Real.log (kr : ℝ) := by
            have h1 : Real.log (Real.log (kr : ℝ)) ≤ Real.log (kr : ℝ) :=
              Real.log_le_log hlogkr_pos (by linarith only [Real.log_le_sub_one_of_pos hkr_pos])
            have hlog1 : 1 ≤ Real.log (kr : ℝ) := by nlinarith only [hS16, hlogkr_ge_S2]
            have hsq : Real.log (Real.log (kr : ℝ)) ≤ (Real.log (kr : ℝ)) ^ 2 := by nlinarith only [h1, hlog1]
            exact le_trans (Real.sqrt_le_sqrt hsq) (by rw [Real.sqrt_sq hlogkr_pos.le])
          have hwalk_eq : walkLILScale kr = 2 * Real.sqrt (kr : ℝ) * Real.sqrt (Real.log (Real.log (kr : ℝ))) := by
            unfold walkLILScale
            rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
              ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), ← Real.sqrt_mul (by positivity)]
          have hstep : 72 * Real.log (Real.log (kr : ℝ)) ≤ (ε₀ / 8) * walkLILScale kr := by
            rw [hwalk_eq]
            have h1 : 72 * Real.sqrt (Real.log (Real.log (kr : ℝ))) ≤ (ε₀ / 4) * Real.sqrt (kr : ℝ) := by
              have h2 : 288 / ε₀ * Real.sqrt (Real.log (Real.log (kr : ℝ))) ≤ (Real.log (kr : ℝ)) ^ 2 / 5 := by
                have h4 : 512 / ε₀ ≤ S_req := by
                  have h5 : 512 / ε₀ ≤ 512 * (m : ℝ) / (ε₀ * η) := by
                    rw [div_le_div_iff₀ hε₀_pos (by positivity)]
                    have hm1R : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
                    nlinarith only [hm1R, hη16, hε₀_pos]
                  linarith only [h5, hS_left]
                have h5 : 288 * 5 / ε₀ ≤ S_req ^ 2 := by
                  have : 288 * 5 / ε₀ ≤ 4 * (512 / ε₀) := by
                    rw [show 4 * (512 / ε₀) = 2048 / ε₀ by ring]
                    exact div_le_div_of_nonneg_right (by norm_num) hε₀_pos.le
                  nlinarith only [this, h4, hS16]
                have h6 : 288 / ε₀ ≤ Real.log (kr : ℝ) / 5 := by
                  linarith only [h5, hlogkr_ge_S2, show 288 * 5 / ε₀ = 5 * (288 / ε₀) by ring]
                have h7 := mul_le_mul h6 hrt_ll_le (Real.sqrt_nonneg _) (div_nonneg hlogkr_pos.le (by norm_num))
                linarith only [h7, show Real.log (kr : ℝ) / 5 * Real.log (kr : ℝ) = (Real.log (kr : ℝ)) ^ 2 / 5 by ring]
              have h8 := le_trans h2 hrt_kr_ge_log2
              have h9 := mul_le_mul_of_nonneg_left h8 (show (0 : ℝ) ≤ ε₀ / 4 by positivity)
              have hlhs : ε₀ / 4 * (288 / ε₀ * Real.sqrt (Real.log (Real.log (kr : ℝ)))) =
                  72 * Real.sqrt (Real.log (Real.log (kr : ℝ))) := by field_simp [hε₀_pos.ne']; ring
              linarith only [h9, hlhs]
            have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (Real.log (Real.log (kr : ℝ))))
            rw [mul_assoc, Real.mul_self_sqrt hll_pos.le] at h2
            linarith only [h2, show ε₀ / 4 * Real.sqrt (kr : ℝ) * Real.sqrt (Real.log (Real.log (kr : ℝ))) =
              ε₀ / 8 * (2 * Real.sqrt (kr : ℝ) * Real.sqrt (Real.log (Real.log (kr : ℝ)))) by ring]
          linarith only [hstep]
      have hrpow : Real.exp (-(4 * Real.log (Real.log (kr : ℝ)))) = (Real.log (kr : ℝ)) ^ (-(4 : ℝ)) := by
        rw [Real.rpow_def_of_pos hlogkr_pos]; congr 1; ring
      exact le_trans htail (by rw [← hrpow]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hmin_ge)) (by norm_num))
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    exact le_trans hle1 (by linarith only [hsum, show (m : ℝ) * (12 * (Real.log (kr : ℝ)) ^ (-(4 : ℝ))) =
      12 * (m : ℝ) * (Real.log (kr : ℝ)) ^ (-(4 : ℝ)) by ring])
  have hosc_half : 12 * (m : ℝ) * (Real.log (kr : ℝ)) ^ (-(4 : ℝ)) ≤
      (1 / 2 : ℝ) * (3 / 8 : ℝ) ^ m * (Real.log (kr : ℝ)) ^ (-(1 - η)) := by
    have hlog1 : 1 ≤ Real.log (kr : ℝ) := by
      have : (0 : ℝ) ≤ 24 * (m : ℝ) / (3 / 8 : ℝ) ^ m := by positivity
      linarith only [hlog_osc, this]
    have hpow_le : (Real.log (kr : ℝ)) ^ (-(4 : ℝ)) ≤
        (Real.log (kr : ℝ)) ^ (-(1 - η)) * (Real.log (kr : ℝ))⁻¹ := by
      have h1 : (Real.log (kr : ℝ)) ^ (-(1 - η)) * (Real.log (kr : ℝ))⁻¹ =
          (Real.log (kr : ℝ)) ^ (-(2 - η)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hlogkr_pos]; congr 1; ring
      rw [h1]; exact Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith only [hη0, hη16])
    have hinv_le : (Real.log (kr : ℝ))⁻¹ ≤ (1 / 2 : ℝ) * (3 / 8 : ℝ) ^ m / (12 * (m : ℝ)) := by
      rw [inv_le_comm₀ hlogkr_pos (by positivity), inv_div]
      have h1 : 12 * (m : ℝ) / ((1 / 2 : ℝ) * (3 / 8 : ℝ) ^ m) = 24 * (m : ℝ) / ((3 / 8 : ℝ) ^ m) := by ring
      linarith only [h1, hlog_osc]
    have h1 := mul_le_mul_of_nonneg_left hpow_le (show (0 : ℝ) ≤ 12 * (m : ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_le
      (Real.rpow_nonneg hlogkr_pos.le (-(1 - η)))) (show (0 : ℝ) ≤ 12 * (m : ℝ) by positivity)
    have hsimp : 12 * (m : ℝ) * ((Real.log (kr : ℝ)) ^ (-(1 - η)) * ((1 / 2 : ℝ) * (3 / 8 : ℝ) ^ m / (12 * (m : ℝ)))) =
        (1 / 2 : ℝ) * (3 / 8 : ℝ) ^ m * (Real.log (kr : ℝ)) ^ (-(1 - η)) := by
      field_simp [hm_pos.ne']
    linarith only [h1, h2, hsimp]
  have hdiff : syrTupleLaw L (fun u => ∀ j < m,
          |(syrWalkSeq_st u (sb (j + 1)) - syrWalkSeq_st u (sb j)) / walkLILScale kr -
            (1 - η) * (g (((j + 1 : ℕ) : ℝ) / (m : ℝ)) - g ((j : ℝ) / (m : ℝ)))| ≤ (ε₀ / 8) / (m : ℝ)) ≤
        syrTupleLaw L (syrHitSlice_st g m R ε₀ η r) +
        syrTupleLaw L (fun u => ∃ j < m, ∃ q, sb j ≤ q ∧ q ≤ sb (j + 1) ∧
          (ε₀ / 8) * walkLILScale kr < |syrWalkSeq_st u q - syrWalkSeq_st u (sb j)|) := by
    calc syrTupleLaw L _ ≤ syrTupleLaw L (fun u => syrHitSlice_st g m R ε₀ η r u ∨
          (∃ j < m, ∃ q, sb j ≤ q ∧ q ≤ sb (j + 1) ∧
            (ε₀ / 8) * walkLILScale kr < |syrWalkSeq_st u q - syrWalkSeq_st u (sb j)|)) := by
          refine syrTupleLaw_mono L fun u hu => ?_
          by_cases hosc : ∃ j < m, ∃ q, sb j ≤ q ∧ q ≤ sb (j + 1) ∧
              (ε₀ / 8) * walkLILScale kr < |syrWalkSeq_st u q - syrWalkSeq_st u (sb j)|
          · exact Or.inr hosc
          · left; push Not at hosc
            exact ⟨hu, fun j hjm q hq1 hq2 => (div_le_iff₀ hsc_pos).mpr (hosc j hjm q hq1 hq2)⟩
      _ ≤ syrTupleLaw L (syrHitSlice_st g m R ε₀ η r) + syrTupleLaw L _ := syrTupleLaw_or_le_add hL1 _ _
  have hlog_pow : (Real.log (kr : ℝ)) ^ (-(1 - η)) =
      (Real.log (R : ℝ)) ^ (-(1 - η)) * (r : ℝ) ^ (-(1 - η)) := by
    rw [hlogkr_eq, Real.mul_rpow (Nat.cast_nonneg r) hlogR_pos.le, mul_comm]
  rw [show (1 / 2 : ℝ) * (3 / 8 : ℝ) ^ m * (Real.log (R : ℝ)) ^ (-(1 - η)) * (r : ℝ) ^ (-(1 - η)) =
    (1 / 2 : ℝ) * (3 / 8 : ℝ) ^ m * ((Real.log (R : ℝ)) ^ (-(1 - η)) * (r : ℝ) ^ (-(1 - η))) by ring,
    ← hlog_pow]
  linarith only [hdiff, hA_all_ge, hosc_bad, hosc_half]

/-- Deterministic path-closeness transfer from `syrHitSlice_st` + small prefix. -/
private theorem syr_lower_det_step_st {g : ℝ → ℝ} (hg : InStrassenBall g)
    {m R r : ℕ} {ε ε₀ η : ℝ} (u : List ℕ)
    (hm1 : 1 ≤ m) (hR_ge_4m : 4 * m + 16 ≤ R) (hr1 : 1 ≤ r)
    (hε₀_pos : 0 < ε₀) (hε₀_le : ε₀ ≤ ε) (hη0 : 0 < η) (hη_eq : η = ε₀ / 16) (hη16 : η ≤ 1 / 16)
    (hm_ge : 20000 / ε₀ ^ 2 ≤ (m : ℝ)) (h3_rtm : 3 / Real.sqrt (m : ℝ) ≤ ε₀ / 8)
    (hhit : syrHitSlice_st g m R ε₀ η r ((u.drop (R ^ (r - 1))).take (R ^ r - R ^ (r - 1))))
    (hpref : ∀ q ≤ R ^ (r - 1), |syrWalkSeq_st u q| / walkLILScale (R ^ r) ≤ ε₀ / 8) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |seqLinInterp (syrWalkSeq_st u) (t * ((R ^ r : ℕ) : ℝ)) / walkLILScale (R ^ r) - g t| ≤ ε := by
  set kr := R ^ r
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkr16 : 16 ≤ kr := by
    have h1 : 16 ^ 1 ≤ R ^ r := le_trans (Nat.pow_le_pow_right (by norm_num) hr1)
      (Nat.pow_le_pow_left (by omega : 16 ≤ R) r)
    dsimp only [kr]; omega
  have hkr_pos : (0 : ℝ) < (kr : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsc_pos : 0 < walkLILScale kr := walkLILScale_pos_st hkr16
  have hprev_le : R ^ (r - 1) ≤ kr := Nat.pow_le_pow_right (by omega) (Nat.sub_le r 1)
  have h1_rtkr : 1 / Real.sqrt (kr : ℝ) ≤ ε₀ / 8 := by
    have hkr_big : (8 / ε₀) ^ 2 ≤ (kr : ℝ) := by
      have h1 : (8 / ε₀) ^ 2 ≤ (m : ℝ) := by
        rw [show (8 / ε₀) ^ 2 = 64 / ε₀ ^ 2 by ring]
        have h2 : (64 : ℝ) / ε₀ ^ 2 ≤ 20000 / ε₀ ^ 2 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
        linarith only [h2, hm_ge]
      have h2 : m ≤ kr := le_trans (by omega : m ≤ R)
        (le_trans (show R ≤ R ^ 1 by simp) (Nat.pow_le_pow_right (by omega) hr1))
      exact le_trans h1 (Nat.cast_le.mpr h2)
    have hrt : 8 / ε₀ ≤ Real.sqrt (kr : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 8 / ε₀)]; exact Real.sqrt_le_sqrt hkr_big
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hkr_pos)]
    have hmul := mul_le_mul_of_nonneg_left hrt (by positivity : (0 : ℝ) ≤ ε₀ / 8)
    have hsimp : ε₀ / 8 * (8 / ε₀) = 1 := by field_simp [hε₀_pos.ne']
    linarith only [hmul, hsimp]
  let idx : ℕ → ℕ := fun j => R ^ (r - 1) + j * (kr - R ^ (r - 1)) / m
  have hclose := path_close_to_target_of_block_hits_st hg
    (a := syrWalkSeq_st u) (sc := walkLILScale kr)
    (η := η) (ε₁ := ε₀ / 8) (ε₂ := ε₀ / 8) (ε₃ := ε₀ / 8)
    hsc_pos hη0.le (by linarith only [hη16]) (by positivity) (by positivity) (by positivity)
    hm1 (by omega : 1 ≤ kr) idx (by dsimp only [idx]; simpa using hprev_le)
    (by dsimp only [idx]; rw [Nat.mul_div_cancel_left _ (by omega)]; exact Nat.add_sub_of_le hprev_le)
    (fun j _ => Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ j))) _)
    (fun j hj => by
      dsimp only [idx]
      have hprev_eq : ((R ^ (r - 1) : ℕ) : ℝ) = (kr : ℝ) / (R : ℝ) := by
        have : kr = R * R ^ (r - 1) := by dsimp only [kr]; rw [← pow_succ', Nat.sub_add_cancel hr1]
        have hR' : (kr : ℝ) = (R : ℝ) * ((R ^ (r - 1) : ℕ) : ℝ) := by exact_mod_cast this
        rw [hR']; field_simp [hR_pos.ne']
      have hL_eq : ((kr - R ^ (r - 1) : ℕ) : ℝ) = (kr : ℝ) - (kr : ℝ) / (R : ℝ) := by
        rw [Nat.cast_sub hprev_le, hprev_eq]
      have hdiv_hi : ((j * (kr - R ^ (r - 1)) / m : ℕ) : ℝ) ≤
          (j : ℝ) * ((kr - R ^ (r - 1) : ℕ) : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ hm_pos]; exact_mod_cast Nat.div_mul_le_self _ m
      have hdiv_lo : (j : ℝ) * ((kr - R ^ (r - 1) : ℕ) : ℝ) / (m : ℝ) - 1 ≤
          ((j * (kr - R ^ (r - 1)) / m : ℕ) : ℝ) := by
        have hdiv := Nat.div_add_mod (j * (kr - R ^ (r - 1))) m
        have hmod := Nat.mod_lt (j * (kr - R ^ (r - 1))) (show 0 < m by omega)
        have hlt : j * (kr - R ^ (r - 1)) < m * (j * (kr - R ^ (r - 1)) / m) + m := by omega
        have hltR : (j : ℝ) * ((kr - R ^ (r - 1) : ℕ) : ℝ) <
            (m : ℝ) * ((j * (kr - R ^ (r - 1)) / m : ℕ) : ℝ) + (m : ℝ) := by exact_mod_cast hlt
        rw [sub_le_iff_le_add, div_le_iff₀ hm_pos]; linarith only [hltR]
      have h1R_le : 1 / (R : ℝ) ≤ 1 / (2 * (m : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show 2 * m ≤ R by omega))
      have h1kr_le : 1 / (kr : ℝ) ≤ 1 / (2 * (m : ℝ)) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        have : 2 * m ≤ kr := le_trans (by omega : 2 * m ≤ R)
          (le_trans (show R ≤ R ^ 1 by simp) (Nat.pow_le_pow_right (by omega) hr1))
        exact_mod_cast this
      have hj_le1 : (j : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (Nat.cast_le.mpr hj)
      rw [Nat.cast_add, add_div, hprev_eq, div_div_cancel_left₀ hkr_pos.ne', ← one_div]
      have h1m_pos : 0 < 1 / (m : ℝ) := by positivity
      have h12m : 1 / (2 * (m : ℝ)) = (1 / 2) * (1 / (m : ℝ)) := by ring
      have h2m : 2 / (m : ℝ) = 2 * (1 / (m : ℝ)) := by ring
      have hhi : 1 / (R : ℝ) + ((j * (kr - R ^ (r - 1)) / m : ℕ) : ℝ) / (kr : ℝ) - (j : ℝ) / (m : ℝ) ≤ 2 / (m : ℝ) := by
        have h1 := div_le_div_of_nonneg_right hdiv_hi hkr_pos.le
        rw [hL_eq] at h1
        have h2 : (j : ℝ) * ((kr : ℝ) - (kr : ℝ) / (R : ℝ)) / (m : ℝ) / (kr : ℝ) =
            (j : ℝ) / (m : ℝ) - (j : ℝ) / (m : ℝ) * (1 / (R : ℝ)) := by
          field_simp [hm_pos.ne', hkr_pos.ne', hR_pos.ne']
        rw [h2] at h1
        linarith only [h1, h1R_le, h1m_pos, h12m, h2m, show (0 : ℝ) ≤ (j : ℝ) / (m : ℝ) * (1 / (R : ℝ)) by positivity]
      have hlo : -(2 / (m : ℝ)) ≤ 1 / (R : ℝ) + ((j * (kr - R ^ (r - 1)) / m : ℕ) : ℝ) / (kr : ℝ) - (j : ℝ) / (m : ℝ) := by
        have h1 := div_le_div_of_nonneg_right hdiv_lo hkr_pos.le
        rw [sub_div, hL_eq] at h1
        have h2 : (j : ℝ) * ((kr : ℝ) - (kr : ℝ) / (R : ℝ)) / (m : ℝ) / (kr : ℝ) =
            (j : ℝ) / (m : ℝ) - (j : ℝ) / (m : ℝ) * (1 / (R : ℝ)) := by
          field_simp [hm_pos.ne', hkr_pos.ne', hR_pos.ne']
        rw [h2] at h1
        have h3 : (j : ℝ) / (m : ℝ) * (1 / (R : ℝ)) ≤ 1 / (R : ℝ) := by
          nlinarith only [hj_le1, show (0 : ℝ) < 1 / (R : ℝ) by positivity]
        linarith only [h1, h3, h1kr_le, h1m_pos, h12m, h2m, show (0 : ℝ) < 1 / (R : ℝ) by positivity]
      exact abs_le.mpr ⟨hlo, hhi⟩)
    (fun q hq => by dsimp only [idx] at hq; simp only [zero_mul, Nat.zero_div, add_zero] at hq; exact hpref q hq)
    (fun j hjm => by
      have h1 := hhit.1 j hjm
      have hmul_a : j * (kr - R ^ (r - 1)) / m ≤ kr - R ^ (r - 1) :=
        le_trans (Nat.div_le_div_right (Nat.mul_le_mul_right _ hjm.le)) (by rw [Nat.mul_div_cancel_left _ (by omega)])
      have hmul_b : (j + 1) * (kr - R ^ (r - 1)) / m ≤ kr - R ^ (r - 1) :=
        le_trans (Nat.div_le_div_right (Nat.mul_le_mul_right _ hjm)) (by rw [Nat.mul_div_cancel_left _ (by omega)])
      have hs1 := syrWalkSeq_slice_st u (a := R ^ (r - 1)) (d := kr - R ^ (r - 1)) (q := j * (kr - R ^ (r - 1)) / m) hmul_a
      have hs2 := syrWalkSeq_slice_st u (a := R ^ (r - 1)) (d := kr - R ^ (r - 1)) (q := (j + 1) * (kr - R ^ (r - 1)) / m) hmul_b
      have hdiff : syrWalkSeq_st u (idx (j + 1)) - syrWalkSeq_st u (idx j) =
          syrWalkSeq_st ((u.drop (R ^ (r - 1))).take (kr - R ^ (r - 1))) ((j + 1) * (kr - R ^ (r - 1)) / m) -
          syrWalkSeq_st ((u.drop (R ^ (r - 1))).take (kr - R ^ (r - 1))) (j * (kr - R ^ (r - 1)) / m) := by
        dsimp only [idx]; linarith only [hs1, hs2]
      rw [hdiff]; exact h1)
    (fun j hjm q hqlo hqhi => by
      have hmul_a : j * (kr - R ^ (r - 1)) / m ≤ kr - R ^ (r - 1) :=
        le_trans (Nat.div_le_div_right (Nat.mul_le_mul_right _ hjm.le)) (by rw [Nat.mul_div_cancel_left _ (by omega)])
      have hmul_b : (j + 1) * (kr - R ^ (r - 1)) / m ≤ kr - R ^ (r - 1) :=
        le_trans (Nat.div_le_div_right (Nat.mul_le_mul_right _ hjm)) (by rw [Nat.mul_div_cancel_left _ (by omega)])
      have hq_ge : R ^ (r - 1) ≤ q := le_trans (Nat.le_add_right _ _) hqlo
      have h1 := hhit.2 j hjm (q - R ^ (r - 1))
        (by dsimp only [idx, kr] at hqlo ⊢; omega) (by dsimp only [idx, kr] at hqhi ⊢; omega)
      have hs1 := syrWalkSeq_slice_st u (a := R ^ (r - 1)) (d := kr - R ^ (r - 1)) (q := j * (kr - R ^ (r - 1)) / m) hmul_a
      have hsq := syrWalkSeq_slice_st u (a := R ^ (r - 1)) (d := kr - R ^ (r - 1)) (q := q - R ^ (r - 1))
        (by dsimp only [idx, kr] at hqhi hmul_b ⊢; exact le_trans (by omega) hmul_b)
      rw [Nat.add_sub_of_le hq_ge] at hsq
      have hdiff : syrWalkSeq_st u q - syrWalkSeq_st u (idx j) =
          syrWalkSeq_st ((u.drop (R ^ (r - 1))).take (kr - R ^ (r - 1))) (q - R ^ (r - 1)) -
          syrWalkSeq_st ((u.drop (R ^ (r - 1))).take (kr - R ^ (r - 1))) (j * (kr - R ^ (r - 1)) / m) := by
        dsimp only [idx]; linarith only [hs1, hsq]
      rw [hdiff]; exact h1)
  intro t ht
  linarith only [hclose t ht, hη_eq, h3_rtm, h1_rtkr, hε₀_pos, hε₀_le]

/-- **Piece A Quantitative Cluster-Set Density on `syrTupleLaw` (`syrTupleLaw_strassen_lower_quant_st`)**:
for every `g ∈ K_Strassen`, `ε > 0`, `γ > 0`, there exists `H₀ ≥ 16` such that for EVERY `H₀ ≤ H`
and `N` with `3 * log H ≤ log N`,
`1 - γ ≤ syrTupleLaw N (∃ k ∈ Icc H N, sup_t |walkPath(u, k, t) - g t| ≤ ε)`! -/
private theorem syrTupleLaw_strassen_lower_quant_st {g : ℝ → ℝ} (hg : InStrassenBall g)
    {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) :
    ∃ H₀ : ℕ, 16 ≤ H₀ ∧ ∀ {H N : ℕ}, H₀ ≤ H → 3 * Real.log (H : ℝ) ≤ Real.log (N : ℝ) →
      1 - γ ≤ syrTupleLaw N (fun u =>
        ∃ k ∈ Finset.Icc H N, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          |seqLinInterp (syrWalkSeq_st u) (t * (k : ℝ)) / walkLILScale k - g t| ≤ ε) := by
  set ε₀ : ℝ := min ε 1
  have hε₀_pos : 0 < ε₀ := lt_min hε one_pos
  have hε₀_le1 : ε₀ ≤ 1 := min_le_right ε 1
  have hε₀_le : ε₀ ≤ ε := min_le_left ε 1
  set η : ℝ := ε₀ / 16
  have hη0 : 0 < η := by positivity
  have hη16 : η ≤ 1 / 16 := by dsimp only [η]; linarith only [hε₀_le1]
  set m : ℕ := ⌈20000 / ε₀ ^ 2⌉₊ + 16
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hm_ge : 20000 / ε₀ ^ 2 ≤ (m : ℝ) := by
    have := Nat.le_ceil (20000 / ε₀ ^ 2); dsimp only [m]; push_cast; linarith only [this]
  have h3_rtm : 3 / Real.sqrt (m : ℝ) ≤ ε₀ / 8 := by
    have hsq : (24 / ε₀) ^ 2 ≤ (m : ℝ) := by
      rw [show (24 / ε₀) ^ 2 = 576 / ε₀ ^ 2 by ring]
      have h1 : (576 : ℝ) / ε₀ ^ 2 ≤ 20000 / ε₀ ^ 2 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith only [h1, hm_ge]
    have hrt : 24 / ε₀ ≤ Real.sqrt (m : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 24 / ε₀)]; exact Real.sqrt_le_sqrt hsq
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hm_pos)]
    have hmul := mul_le_mul_of_nonneg_left hrt (by positivity : (0 : ℝ) ≤ ε₀ / 8)
    have hsimp : ε₀ / 8 * (24 / ε₀) = 3 := by field_simp [hε₀_pos.ne']; ring
    linarith only [hmul, hsimp]
  set R : ℕ := max (4 * m + 16) (⌈64 / η⌉₊ + 16)
  have hR_ge_4m : 4 * m + 16 ≤ R := le_max_left _ _
  have hR_ge80 : 80 ≤ R := by dsimp only [R, m]; omega
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have hR64 : 64 / η ≤ (R : ℝ) := by
    have h1 := Nat.le_ceil (64 / η)
    have h2 : (⌈64 / η⌉₊ : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr (le_trans (by omega : ⌈64 / η⌉₊ ≤ ⌈64 / η⌉₊ + 16) (le_max_right _ _))
    linarith only [h1, h2]
  set S_req : ℝ := max (512 * (m : ℝ) / (ε₀ * η)) (512 * (m : ℝ) / η) + 16
  have hS_left : 512 * (m : ℝ) / (ε₀ * η) ≤ S_req := by
    dsimp only [S_req]; linarith [le_max_left (512 * (m : ℝ) / (ε₀ * η)) (512 * (m : ℝ) / η)]
  have hS_right : 512 * (m : ℝ) / η ≤ S_req := by
    dsimp only [S_req]; linarith [le_max_right (512 * (m : ℝ) / (ε₀ * η)) (512 * (m : ℝ) / η)]
  have hS16 : 16 ≤ S_req := by
    dsimp only [S_req]; linarith [show 0 ≤ max (512 * (m : ℝ) / (ε₀ * η)) (512 * (m : ℝ) / η) by positivity]
  have hR_le_2S : (R : ℝ) ≤ 2 * S_req := by
    have h512m : 512 * (m : ℝ) ≤ 512 * (m : ℝ) / η := by rw [le_div_iff₀ hη0]; nlinarith only [hm_pos, hη16]
    have h1 : ((4 * m + 16 : ℕ) : ℝ) ≤ 2 * S_req := by push_cast; linarith only [hS_right, h512m, hS16, hm_pos]
    have h2 : ((⌈64 / η⌉₊ + 16 : ℕ) : ℝ) ≤ 2 * S_req := by
      have hceil : (⌈64 / η⌉₊ : ℝ) ≤ 64 / η + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have hm1R : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
      have h64 : 64 / η ≤ 512 * (m : ℝ) / η := div_le_div_of_nonneg_right (by nlinarith only [hm1R]) hη0.le
      have hS64 : 64 ≤ S_req := by
        have : 512 ≤ 512 * (m : ℝ) / η := by nlinarith only [h512m, hm1R]
        linarith only [this, hS_right]
      push_cast; linarith only [hS_right, hceil, h64, hS64]
    have hRmax : (R : ℝ) = max ((4 * m + 16 : ℕ) : ℝ) ((⌈64 / η⌉₊ + 16 : ℕ) : ℝ) := by
      dsimp only [R]; rw [Nat.cast_max]
    rw [hRmax]; exact max_le h1 h2
  set c_hit : ℝ := (1 / 2 : ℝ) * (3 / 8 : ℝ) ^ m * (Real.log (R : ℝ)) ^ (-(1 - η))
  have hchit_pos : 0 < c_hit := by
    dsimp only [c_hit]; exact mul_pos (mul_pos (by norm_num) (by positivity)) (Real.rpow_pos_of_pos hlogR_pos _)
  set B_osc : ℝ := 24 * (m : ℝ) / ((3 / 8 : ℝ) ^ m) + 4
  set r_osc : ℕ := ⌈B_osc / Real.log (R : ℝ)⌉₊ + 4
  set r_pref : ℕ := ⌈24 / (γ * Real.log (R : ℝ) ^ 4)⌉₊ + 4
  set r_exp : ℕ := ⌈(4 * (Real.log (2 / γ) + 1) / c_hit) ^ (1 / η)⌉₊ + 4
  set r_size : ℕ := ⌈Real.exp (S_req ^ 2) / Real.log (R : ℝ)⌉₊ + 8
  set r_min : ℕ := max (max r_osc r_pref) (max r_exp r_size)
  have hrmin_ge8 : 8 ≤ r_min := by
    have : r_size ≤ r_min := le_trans (le_max_right _ _) (le_max_right _ _)
    dsimp only [r_size] at this; omega
  set H₀ : ℕ := R ^ (r_min + 2) + 16
  refine ⟨H₀, by dsimp only [H₀]; omega, fun {H N} hH hHN_log => ?_⟩
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hH_gt1 : 1 < (H : ℝ) := Nat.one_lt_cast.mpr (by omega)
  have hN_ge_H : H ≤ N := by
    have hlogH_pos : 0 < Real.log (H : ℝ) := Real.log_pos hH_gt1
    have hlog_le : Real.log (H : ℝ) ≤ Real.log (N : ℝ) := by linarith only [hHN_log, hlogH_pos]
    by_contra hlt; push Not at hlt
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · simp only [Nat.cast_zero, Real.log_zero] at hlog_le; linarith only [hlog_le, hlogH_pos]
    · linarith only [Real.log_lt_log (Nat.cast_pos.mpr hNpos) (Nat.cast_lt.mpr hlt), hlog_le]
  have hN1 : 1 ≤ N := by omega
  set r₀ : ℕ := ⌈Real.log (H : ℝ) / Real.log (R : ℝ)⌉₊ + 1
  set r₁ : ℕ := ⌊Real.log (N : ℝ) / Real.log (R : ℝ)⌋₊
  have hr0_ge : r_min + 2 ≤ r₀ := by
    have hpow : (R : ℝ) ^ (r_min + 2) ≤ (H : ℝ) := by
      exact_mod_cast le_trans (by dsimp only [H₀]; omega : R ^ (r_min + 2) ≤ H₀) hH
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    have hdiv : ((r_min + 2 : ℕ) : ℝ) ≤ Real.log (H : ℝ) / Real.log (R : ℝ) := (le_div_iff₀ hlogR_pos).mpr hlog
    have hceil : (r_min + 2 : ℕ) ≤ ⌈Real.log (H : ℝ) / Real.log (R : ℝ)⌉₊ := by
      exact_mod_cast le_trans hdiv (Nat.le_ceil _)
    dsimp only [r₀]; omega
  have hr0_ge10 : 10 ≤ r₀ := by
    have := hrmin_ge8; have := hr0_ge; omega
  have hR_r0_ge_H : H ≤ R ^ r₀ := by
    have h1 : Real.log (H : ℝ) ≤ (r₀ : ℝ) * Real.log (R : ℝ) := by
      have hfl := Nat.le_ceil (Real.log (H : ℝ) / Real.log (R : ℝ))
      have hle : Real.log (H : ℝ) / Real.log (R : ℝ) ≤ (r₀ : ℝ) := by dsimp only [r₀]; push_cast; linarith only [hfl]
      exact (div_le_iff₀ hlogR_pos).mp hle
    have h2 : (H : ℝ) ≤ (R : ℝ) ^ r₀ := by
      calc (H : ℝ) = Real.exp (Real.log (H : ℝ)) := (Real.exp_log hH_pos).symm
        _ ≤ Real.exp ((r₀ : ℝ) * Real.log (R : ℝ)) := Real.exp_le_exp.mpr h1
        _ = (R : ℝ) ^ r₀ := by rw [Real.exp_nat_mul, Real.exp_log hR_pos]
    exact_mod_cast h2
  have hR_r1_le_N : R ^ r₁ ≤ N := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hN1R : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
    have h1 : (r₁ : ℝ) * Real.log (R : ℝ) ≤ Real.log (N : ℝ) := by
      have hfl := Nat.floor_le (div_nonneg (Real.log_nonneg hN1R) hlogR_pos.le)
      exact (le_div_iff₀ hlogR_pos).mp hfl
    have h2 : (R : ℝ) ^ r₁ ≤ (N : ℝ) := by
      calc (R : ℝ) ^ r₁ = Real.exp ((r₁ : ℝ) * Real.log (R : ℝ)) := by rw [Real.exp_nat_mul, Real.exp_log hR_pos]
        _ ≤ Real.exp (Real.log (N : ℝ)) := Real.exp_le_exp.mpr h1
        _ = (N : ℝ) := Real.exp_log hN_pos
    exact_mod_cast h2
  have hr1_ge_2r0 : 2 * r₀ ≤ r₁ := by
    have hdiv : 3 * (Real.log (H : ℝ) / Real.log (R : ℝ)) ≤ Real.log (N : ℝ) / Real.log (R : ℝ) := by
      rw [show 3 * (Real.log (H : ℝ) / Real.log (R : ℝ)) = (3 * Real.log (H : ℝ)) / Real.log (R : ℝ) by ring]
      exact div_le_div_of_nonneg_right hHN_log hlogR_pos.le
    have hr0_ub : (r₀ : ℝ) ≤ Real.log (H : ℝ) / Real.log (R : ℝ) + 2 := by
      have hceil := Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hH_gt1.le) hlogR_pos.le)
      dsimp only [r₀]; push_cast; linarith only [hceil]
    have hr1_lb : Real.log (N : ℝ) / Real.log (R : ℝ) - 1 < (r₁ : ℝ) := by
      dsimp only [r₁]; linarith only [Nat.lt_floor_add_one (Real.log (N : ℝ) / Real.log (R : ℝ))]
    have hr0_ge10R : (10 : ℝ) ≤ (r₀ : ℝ) := Nat.cast_le.mpr hr0_ge10
    exact_mod_cast (show 2 * (r₀ : ℝ) ≤ (r₁ : ℝ) by linarith only [hdiv, hr0_ub, hr1_lb, hr0_ge10R])
  -- Independent miss bound across `r ∈ [r₀, r₁)` via `syrTupleLaw_slices_all_eq_prod_st`.
  set K := r₁ - r₀
  let ckpt : ℕ → ℕ := fun s => R ^ (r₀ - 1 + s)
  have hckpt_inc : ∀ s < K, ckpt s < ckpt (s + 1) := fun s _ => by
    dsimp only [ckpt]; exact Nat.pow_lt_pow_right (by omega) (by omega)
  have hckpt_leN : ckpt K ≤ N := by
    dsimp only [ckpt, K]; rw [show r₀ - 1 + (r₁ - r₀) = r₁ - 1 by omega]
    exact le_trans (Nat.pow_le_pow_right (by omega) (Nat.sub_le r₁ 1)) hR_r1_le_N
  let missE : ℕ → List ℕ → Prop := fun s v => ¬ syrHitSlice_st g m R ε₀ η (r₀ + s) v
  have hmiss_prob : syrTupleLaw N (fun u => ∀ s < K, missE s ((u.drop (ckpt s)).take (ckpt (s + 1) - ckpt s))) ≤ γ / 2 := by
    rw [syrTupleLaw_slices_all_eq_prod_st hN1 hckpt_inc hckpt_leN missE]
    have hfac : ∀ s ∈ Finset.range K,
        syrTupleLaw (ckpt (s + 1) - ckpt s) (missE s) ≤ Real.exp (-(c_hit * ((r₀ + s : ℕ) : ℝ) ^ (-(1 - η)))) := by
      intro s _
      have hlen_eq : ckpt (s + 1) - ckpt s = R ^ (r₀ + s) - R ^ (r₀ + s - 1) := by
        dsimp only [ckpt]; rw [show r₀ - 1 + (s + 1) = r₀ + s by omega, show r₀ - 1 + s = r₀ + s - 1 by omega]
      have hlen_pos : 1 ≤ R ^ (r₀ + s) - R ^ (r₀ + s - 1) := by
        have := Nat.pow_lt_pow_right (a := R) (by omega) (show r₀ + s - 1 < r₀ + s by omega); omega
      rw [hlen_eq, syrTupleLaw_compl_st hlen_pos]
      have hrs_ge : r_min ≤ r₀ + s := by have := hr0_ge; omega
      have hll_r : S_req ^ 2 ≤ Real.log (Real.log ((R ^ (r₀ + s) : ℕ) : ℝ)) := by
        have hrs : r_size ≤ r₀ + s := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hrs_ge
        have h1 : Real.exp (S_req ^ 2) / Real.log (R : ℝ) ≤ ((r₀ + s : ℕ) : ℝ) := by
          have hfl := Nat.le_ceil (Real.exp (S_req ^ 2) / Real.log (R : ℝ))
          have h2 : (⌈Real.exp (S_req ^ 2) / Real.log (R : ℝ)⌉₊ : ℝ) ≤ ((r₀ + s : ℕ) : ℝ) :=
            Nat.cast_le.mpr (by dsimp only [r_size] at hrs; omega)
          linarith only [hfl, h2]
        have h2 : Real.exp (S_req ^ 2) ≤ Real.log ((R ^ (r₀ + s) : ℕ) : ℝ) := by
          rw [Nat.cast_pow, Real.log_pow]; exact (div_le_iff₀ hlogR_pos).mp h1
        have h3 := Real.log_le_log (Real.exp_pos _) h2; rwa [Real.log_exp] at h3
      have hosc_r : B_osc ≤ Real.log ((R ^ (r₀ + s) : ℕ) : ℝ) := by
        have hro : r_osc ≤ r₀ + s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hrs_ge
        have h1 : B_osc / Real.log (R : ℝ) ≤ ((r₀ + s : ℕ) : ℝ) := by
          have hfl := Nat.le_ceil (B_osc / Real.log (R : ℝ))
          have h2 : (⌈B_osc / Real.log (R : ℝ)⌉₊ : ℝ) ≤ ((r₀ + s : ℕ) : ℝ) :=
            Nat.cast_le.mpr (by dsimp only [r_osc] at hro; omega)
          linarith only [hfl, h2]
        rw [Nat.cast_pow, Real.log_pow]; exact (div_le_iff₀ hlogR_pos).mp h1
      have hhit := syr_lower_hitSlice_ge_st hg hm1 hR_ge80 (by omega) hε₀_pos hε₀_le1 hη0 hη16
        hm_ge hR64 hS_left hS_right hS16 hR_le_2S hll_r hosc_r
      have hexp := Real.add_one_le_exp (-(c_hit * ((r₀ + s : ℕ) : ℝ) ^ (-(1 - η))))
      dsimp only [c_hit] at hexp ⊢
      linarith only [hhit, hexp]
    calc ∏ s ∈ Finset.range K, syrTupleLaw (ckpt (s + 1) - ckpt s) (missE s)
        ≤ ∏ s ∈ Finset.range K, Real.exp (-(c_hit * ((r₀ + s : ℕ) : ℝ) ^ (-(1 - η)))) :=
          finset_prod_le_prod_st (Finset.range K) _ _ (fun _ _ => syrTupleLaw_nonneg _ _) hfac
      _ = Real.exp (-∑ s ∈ Finset.range K, c_hit * ((r₀ + s : ℕ) : ℝ) ^ (-(1 - η))) := by
          rw [← Real.exp_sum, Finset.sum_neg_distrib]
      _ ≤ γ / 2 := by
          have hr1_pos : (0 : ℝ) < (r₁ : ℝ) := Nat.cast_pos.mpr (by omega)
          have hsum_ge : (c_hit / 2) * (r₁ : ℝ) ^ η ≤
              ∑ s ∈ Finset.range K, c_hit * ((r₀ + s : ℕ) : ℝ) ^ (-(1 - η)) := by
            have hterm : ∀ s ∈ Finset.range K,
                c_hit * (r₁ : ℝ) ^ (-(1 - η)) ≤ c_hit * ((r₀ + s : ℕ) : ℝ) ^ (-(1 - η)) := by
              intro s hs
              have hlt : r₀ + s < r₁ := by have := Finset.mem_range.mp hs; dsimp only [K] at this; omega
              refine mul_le_mul_of_nonneg_left ?_ hchit_pos.le
              have hrs_pos : (0 : ℝ) < ((r₀ + s : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
              rw [Real.rpow_neg hr1_pos.le, Real.rpow_neg hrs_pos.le]
              exact inv_anti₀ (Real.rpow_pos_of_pos hrs_pos _)
                (Real.rpow_le_rpow hrs_pos.le (Nat.cast_le.mpr hlt.le) (by linarith only [hη16]))
            have h1 := Finset.sum_le_sum hterm
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
            have hK_ge : (r₁ : ℝ) / 2 ≤ (K : ℝ) := by
              have : (r₁ : ℝ) ≤ 2 * (K : ℝ) := by dsimp only [K]; exact_mod_cast (show r₁ ≤ 2 * (r₁ - r₀) by omega)
              linarith only [this]
            have h2 : (r₁ : ℝ) / 2 * (c_hit * (r₁ : ℝ) ^ (-(1 - η))) = (c_hit / 2) * (r₁ : ℝ) ^ η := by
              have hrpow : (r₁ : ℝ) * (r₁ : ℝ) ^ (-(1 - η)) = (r₁ : ℝ) ^ η := by
                conv_lhs => arg 1; rw [← Real.rpow_one (r₁ : ℝ)]
                rw [← Real.rpow_add hr1_pos]; congr 1; ring
              calc (r₁ : ℝ) / 2 * (c_hit * (r₁ : ℝ) ^ (-(1 - η)))
                  = (c_hit / 2) * ((r₁ : ℝ) * (r₁ : ℝ) ^ (-(1 - η))) := by ring
                _ = (c_hit / 2) * (r₁ : ℝ) ^ η := by rw [hrpow]
            have h3 := mul_le_mul_of_nonneg_right hK_ge (show (0 : ℝ) ≤ c_hit * (r₁ : ℝ) ^ (-(1 - η)) by positivity)
            linarith only [h1, h2, h3]
          have hbig : Real.log (2 / γ) ≤ (c_hit / 2) * (r₁ : ℝ) ^ η := by
            have hr1_ge : r_exp ≤ r₁ := by
              have : r_exp ≤ r_min := le_trans (le_max_left _ _) (le_max_right _ _)
              have := hr0_ge; omega
            have h1 : (4 * (Real.log (2 / γ) + 1) / c_hit) ^ (1 / η) ≤ (r₁ : ℝ) := by
              have hfl := Nat.le_ceil ((4 * (Real.log (2 / γ) + 1) / c_hit) ^ (1 / η))
              have h2 : (⌈(4 * (Real.log (2 / γ) + 1) / c_hit) ^ (1 / η)⌉₊ : ℝ) ≤ (r₁ : ℝ) :=
                Nat.cast_le.mpr (by dsimp only [r_exp] at hr1_ge; omega)
              linarith only [hfl, h2]
            by_cases hlog_pos : 0 ≤ Real.log (2 / γ) + 1
            · have h2 := Real.rpow_le_rpow (by positivity) h1 hη0.le
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hη0.ne', Real.rpow_one] at h2
              have h3 := (div_le_iff₀ hchit_pos).mp h2
              linarith only [h3, hlog_pos]
            · push Not at hlog_pos
              linarith only [hlog_pos, show (0 : ℝ) ≤ (c_hit / 2) * (r₁ : ℝ) ^ η by positivity]
          calc Real.exp (-∑ s ∈ Finset.range K, c_hit * ((r₀ + s : ℕ) : ℝ) ^ (-(1 - η)))
              ≤ Real.exp (-(Real.log (2 / γ))) := Real.exp_le_exp.mpr (by linarith only [hsum_ge, hbig])
            _ = γ / 2 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  -- Prefix failure union bound across `r ∈ Ico r₀ r₁` (`≤ γ / 2`) via `syrTupleLaw_max_dev_tail`.
  let prefBad : ℕ → List ℕ → Prop := fun r u =>
    ∃ q ≤ R ^ (r - 1), (ε₀ / 8) * walkLILScale (R ^ r) < |syrWalkSeq_st u q|
  have hpref_prob : syrTupleLaw N (fun u => ∃ r ∈ Finset.Ico r₀ r₁, prefBad r u) ≤ γ / 2 := by
    have hsingle : ∀ r ∈ Finset.Ico r₀ r₁, syrTupleLaw N (prefBad r) ≤
        12 * (Real.log (R : ℝ)) ^ (-(4 : ℝ)) * (r : ℝ) ^ (-(4 : ℝ)) := by
      intro r hr
      have hr_lo : r₀ ≤ r := (Finset.mem_Ico.mp hr).1
      have hr_hi : r < r₁ := (Finset.mem_Ico.mp hr).2
      have hkr16 : 16 ≤ R ^ r := by
        have h1 : 80 ^ 1 ≤ R ^ r := le_trans (Nat.pow_le_pow_right (by norm_num) (show 1 ≤ r by omega))
          (Nat.pow_le_pow_left hR_ge80 r)
        omega
      have hkprev_pos : 1 ≤ R ^ (r - 1) := Nat.one_le_pow _ _ (by omega)
      have hkprev_leN : R ^ (r - 1) ≤ N := le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hR_r1_le_N
      have hle1 : syrTupleLaw N (prefBad r) ≤
          syrTupleLaw (R ^ (r - 1)) (fun v => ∃ q ≤ R ^ (r - 1),
            (ε₀ / 8) * walkLILScale (R ^ r) ≤ |2 * (q : ℝ) - ((v.take q).sum : ℝ)|) := by
        rw [← syrTupleLaw_slice_eq_st (m := N) (a := 0) (d := R ^ (r - 1)) hkprev_pos (by omega)]
        refine syrTupleLaw_mono N fun u hu => ?_
        rcases hu with ⟨q, hq, hgt⟩
        refine ⟨q, hq, ?_⟩
        simp only [List.drop_zero, List.take_take, Nat.min_eq_left hq]
        exact hgt.le
      set Λ : ℝ := (ε₀ / 8) * walkLILScale (R ^ r)
      have hosc := syrTupleLaw_max_dev_tail hkprev_pos (Λ := Λ) (mul_pos (by positivity) (walkLILScale_pos_st hkr16))
      have hlogkr_pos : 0 < Real.log ((R ^ r : ℕ) : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
      have hll_pos : 0 < Real.log (Real.log ((R ^ r : ℕ) : ℝ)) := log_log_pos_of_ge_16_st hkr16
      have hsc_sq : walkLILScale (R ^ r) ^ 2 = 4 * ((R ^ r : ℕ) : ℝ) * Real.log (Real.log ((R ^ r : ℕ) : ℝ)) := by
        unfold walkLILScale; exact Real.sq_sqrt (by positivity)
      have hkr_eq : ((R ^ r : ℕ) : ℝ) = (R : ℝ) * ((R ^ (r - 1) : ℕ) : ℝ) := by
        exact_mod_cast (show R ^ r = R * R ^ (r - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)])
      have hmin_ge : 4 * Real.log (Real.log ((R ^ r : ℕ) : ℝ)) ≤
          min (Λ ^ 2 / (108 * ((R ^ (r - 1) : ℕ) : ℝ))) (Λ / 18) := by
        refine le_min ?_ ?_
        · dsimp only [Λ]; rw [mul_pow, hsc_sq, hkr_eq, le_div_iff₀ (by positivity)]
          have hR_huge : 432 ≤ (ε₀ / 8) ^ 2 * 4 * (R : ℝ) := by
            have h1 : 4 * (m : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show 4 * m ≤ R by omega)
            have h2 : 20000 ≤ (m : ℝ) * ε₀ ^ 2 := (div_le_iff₀ (by positivity)).mp hm_ge
            have h3 : (ε₀ / 8) ^ 2 * 4 * (R : ℝ) ≥ ((m : ℝ) * ε₀ ^ 2) / 4 := by
              have : (ε₀ / 8) ^ 2 * 4 * (4 * (m : ℝ)) = ((m : ℝ) * ε₀ ^ 2) / 4 := by ring
              nlinarith only [h1, this, sq_nonneg (ε₀ / 8)]
            linarith only [h2, h3]
          have hnn : 0 ≤ ((R ^ (r - 1) : ℕ) : ℝ) * Real.log (Real.log ((R ^ r : ℕ) : ℝ)) := by positivity
          rw [hkr_eq] at hnn
          nlinarith only [hR_huge, hnn]
        · -- `72 * log log (R^r) ≤ (ε₀ / 8) * walkLILScale (R^r)` from `r ≥ r_size`:
          have hlogkr_ge_S2 : S_req ^ 2 ≤ Real.log ((R ^ r : ℕ) : ℝ) := by
            have hrs : r_size ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
              (le_trans (le_trans (Nat.le_add_right r_min 2) hr0_ge) hr_lo)
            have h1 : Real.exp (S_req ^ 2) / Real.log (R : ℝ) ≤ (r : ℝ) := by
              have hfl := Nat.le_ceil (Real.exp (S_req ^ 2) / Real.log (R : ℝ))
              have h2 : (⌈Real.exp (S_req ^ 2) / Real.log (R : ℝ)⌉₊ : ℝ) ≤ (r : ℝ) :=
                Nat.cast_le.mpr (by dsimp only [r_size] at hrs; omega)
              linarith only [hfl, h2]
            have h2 : Real.exp (S_req ^ 2) ≤ Real.log ((R ^ r : ℕ) : ℝ) := by
              rw [Nat.cast_pow, Real.log_pow]; exact (div_le_iff₀ hlogR_pos).mp h1
            linarith only [h2, Real.add_one_le_exp (S_req ^ 2)]
          have hrt_kr : (Real.log ((R ^ r : ℕ) : ℝ)) ^ 2 / 5 ≤ Real.sqrt ((R ^ r : ℕ) : ℝ) := by
            set y := Real.log ((R ^ r : ℕ) : ℝ)
            have hexp := Real.sum_le_exp_of_nonneg (show 0 ≤ y from hlogkr_pos.le) 5
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
              pow_zero, pow_one, div_one, zero_add] at hexp
            have hexp_y : Real.exp y = ((R ^ r : ℕ) : ℝ) :=
              Real.exp_log (Nat.cast_pos.mpr (by omega : 0 < R ^ r))
            rw [hexp_y] at hexp
            have hsq : (y ^ 2 / 5) ^ 2 ≤ ((R ^ r : ℕ) : ℝ) := by
              have hnn : 0 ≤ 1 + y + y ^ 2 / 2 + y ^ 3 / 6 := by
                have hy0 : 0 ≤ y := hlogkr_pos.le; positivity
              have h4 : y ^ 4 / 24 ≤ ((R ^ r : ℕ) : ℝ) := by linarith only [hexp, hnn]
              have : (y ^ 2 / 5) ^ 2 = y ^ 4 / 25 := by ring
              rw [this]; linarith only [h4, pow_nonneg hlogkr_pos.le 4]
            rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ y ^ 2 / 5)]
            exact Real.sqrt_le_sqrt hsq
          have hrt_ll : Real.sqrt (Real.log (Real.log ((R ^ r : ℕ) : ℝ))) ≤ Real.log ((R ^ r : ℕ) : ℝ) := by
            have h1 : Real.log (Real.log ((R ^ r : ℕ) : ℝ)) ≤ Real.log ((R ^ r : ℕ) : ℝ) :=
              Real.log_le_log hlogkr_pos (by linarith only [Real.log_le_sub_one_of_pos (Nat.cast_pos (α := ℝ).mpr (by omega : 0 < R ^ r))])
            have hlog1 : 1 ≤ Real.log ((R ^ r : ℕ) : ℝ) := by nlinarith only [hS16, hlogkr_ge_S2]
            have hsq : Real.log (Real.log ((R ^ r : ℕ) : ℝ)) ≤ (Real.log ((R ^ r : ℕ) : ℝ)) ^ 2 := by
              nlinarith only [h1, hlog1]
            exact le_trans (Real.sqrt_le_sqrt hsq) (by rw [Real.sqrt_sq hlogkr_pos.le])
          have hwalk_eq : walkLILScale (R ^ r) =
              2 * Real.sqrt ((R ^ r : ℕ) : ℝ) * Real.sqrt (Real.log (Real.log ((R ^ r : ℕ) : ℝ))) := by
            unfold walkLILScale
            rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
              ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), ← Real.sqrt_mul (by positivity)]
          have h4 : 512 / ε₀ ≤ S_req := by
            have h5 : 512 / ε₀ ≤ 512 * (m : ℝ) / (ε₀ * η) := by
              rw [div_le_div_iff₀ hε₀_pos (by positivity)]
              have hm1R : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
              nlinarith only [hm1R, hη16, hε₀_pos]
            linarith only [h5, hS_left]
          have h6 : 288 / ε₀ ≤ Real.log ((R ^ r : ℕ) : ℝ) / 5 := by
            have : 288 * 5 / ε₀ ≤ 4 * (512 / ε₀) := by
              rw [show 4 * (512 / ε₀) = 2048 / ε₀ by ring]
              exact div_le_div_of_nonneg_right (by norm_num) hε₀_pos.le
            have h5 : 288 * 5 / ε₀ ≤ S_req ^ 2 := by nlinarith only [this, h4, hS16]
            linarith only [h5, hlogkr_ge_S2, show 288 * 5 / ε₀ = 5 * (288 / ε₀) by ring]
          have h7 : 288 / ε₀ * Real.sqrt (Real.log (Real.log ((R ^ r : ℕ) : ℝ))) ≤
              Real.sqrt ((R ^ r : ℕ) : ℝ) := by
            have ha := mul_le_mul h6 hrt_ll (Real.sqrt_nonneg _) (div_nonneg hlogkr_pos.le (by norm_num))
            have hb : Real.log ((R ^ r : ℕ) : ℝ) / 5 * Real.log ((R ^ r : ℕ) : ℝ) =
                (Real.log ((R ^ r : ℕ) : ℝ)) ^ 2 / 5 := by ring
            linarith only [ha, hb, hrt_kr]
          have h8 := mul_le_mul_of_nonneg_left h7 (show (0 : ℝ) ≤ ε₀ / 4 by positivity)
          have hlhs : ε₀ / 4 * (288 / ε₀ * Real.sqrt (Real.log (Real.log ((R ^ r : ℕ) : ℝ)))) =
              72 * Real.sqrt (Real.log (Real.log ((R ^ r : ℕ) : ℝ))) := by field_simp [hε₀_pos.ne']; ring
          have h9 := mul_le_mul_of_nonneg_right (show 72 * Real.sqrt (Real.log (Real.log ((R ^ r : ℕ) : ℝ))) ≤
              ε₀ / 4 * Real.sqrt ((R ^ r : ℕ) : ℝ) by linarith only [h8, hlhs])
            (Real.sqrt_nonneg (Real.log (Real.log ((R ^ r : ℕ) : ℝ))))
          rw [mul_assoc, Real.mul_self_sqrt hll_pos.le] at h9
          dsimp only [Λ]; rw [hwalk_eq]
          linarith only [h9, show ε₀ / 4 * Real.sqrt ((R ^ r : ℕ) : ℝ) * Real.sqrt (Real.log (Real.log ((R ^ r : ℕ) : ℝ))) =
            ε₀ / 8 * (2 * Real.sqrt ((R ^ r : ℕ) : ℝ) * Real.sqrt (Real.log (Real.log ((R ^ r : ℕ) : ℝ)))) by ring]
      have hrpow : Real.exp (-(4 * Real.log (Real.log ((R ^ r : ℕ) : ℝ)))) =
          (Real.log (R : ℝ)) ^ (-(4 : ℝ)) * (r : ℝ) ^ (-(4 : ℝ)) := by
        rw [show -(4 * Real.log (Real.log ((R ^ r : ℕ) : ℝ))) =
          Real.log (Real.log ((R ^ r : ℕ) : ℝ)) * (-(4 : ℝ)) by ring,
          ← Real.rpow_def_of_pos hlogkr_pos, Nat.cast_pow, Real.log_pow,
          Real.mul_rpow (Nat.cast_nonneg r) hlogR_pos.le, mul_comm]
      exact le_trans hle1 (le_trans hosc (by
        calc 12 * Real.exp _ ≤ 12 * Real.exp (-(4 * Real.log (Real.log ((R ^ r : ℕ) : ℝ)))) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hmin_ge)) (by norm_num)
          _ = 12 * (Real.log (R : ℝ)) ^ (-(4 : ℝ)) * (r : ℝ) ^ (-(4 : ℝ)) := by rw [hrpow]; ring))
    calc syrTupleLaw N (fun u => ∃ r ∈ Finset.Ico r₀ r₁, prefBad r u)
        ≤ ∑ r ∈ Finset.Ico r₀ r₁, syrTupleLaw N (prefBad r) := syrTupleLaw_exists_le_sum hN1 (Finset.Ico r₀ r₁) prefBad
      _ ≤ ∑ r ∈ Finset.Ico r₀ r₁, 12 * (Real.log (R : ℝ)) ^ (-(4 : ℝ)) * (r : ℝ) ^ (-(4 : ℝ)) := Finset.sum_le_sum hsingle
      _ = 12 * (Real.log (R : ℝ)) ^ (-(4 : ℝ)) * ∑ r ∈ Finset.Ico r₀ r₁, (r : ℝ) ^ (-(1 + 3 : ℝ)) := by
          rw [← Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun r _ => by norm_num
      _ ≤ 12 * (Real.log (R : ℝ)) ^ (-(4 : ℝ)) * (((r₀ : ℝ) - 1) ^ (-(3 : ℝ)) / 3) :=
          mul_le_mul_of_nonneg_left (sum_rpow_neg_one_add_le_st (by norm_num) (by omega)) (by positivity)
      _ ≤ γ / 2 := by
          have hr0_ge_pref : r_pref ≤ r₀ := by
            have : r_pref ≤ r_min := le_trans (le_max_right _ _) (le_max_left _ _); have := hr0_ge; omega
          have hbase_ge1 : (1 : ℝ) ≤ (r₀ : ℝ) - 1 := by
            have : (10 : ℝ) ≤ (r₀ : ℝ) := Nat.cast_le.mpr hr0_ge10; linarith only [this]
          have hpow3 : ((r₀ : ℝ) - 1) ^ (-(3 : ℝ)) ≤ ((r₀ : ℝ) - 1)⁻¹ := by
            rw [Real.rpow_neg (by linarith only [hbase_ge1])]
            refine inv_anti₀ (by linarith only [hbase_ge1]) ?_
            have h := Real.rpow_le_rpow_of_exponent_le hbase_ge1 (show (1 : ℝ) ≤ 3 by norm_num)
            rwa [Real.rpow_one] at h
          have hbase_ge : 24 / (γ * Real.log (R : ℝ) ^ 4) ≤ (r₀ : ℝ) - 1 := by
            have hfl := Nat.le_ceil (24 / (γ * Real.log (R : ℝ) ^ 4))
            have h2 : (⌈24 / (γ * Real.log (R : ℝ) ^ 4)⌉₊ : ℝ) + 4 ≤ (r₀ : ℝ) := by
              dsimp only [r_pref] at hr0_ge_pref; exact_mod_cast hr0_ge_pref
            linarith only [hfl, h2]
          have hinv : ((r₀ : ℝ) - 1)⁻¹ ≤ γ * Real.log (R : ℝ) ^ 4 / 24 := by
            rw [inv_le_comm₀ (by linarith only [hbase_ge1]) (by positivity), inv_div]; exact hbase_ge
          have hrpow4 : (Real.log (R : ℝ)) ^ (-(4 : ℝ)) = (Real.log (R : ℝ) ^ 4)⁻¹ := by
            rw [Real.rpow_neg hlogR_pos.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          rw [hrpow4]
          have h1 : 12 * (Real.log (R : ℝ) ^ 4)⁻¹ * (((r₀ : ℝ) - 1) ^ (-(3 : ℝ)) / 3) ≤
              12 * (Real.log (R : ℝ) ^ 4)⁻¹ * ((γ * Real.log (R : ℝ) ^ 4 / 24) / 3) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_trans hpow3 hinv) (by norm_num)) (by positivity)
          have h2 : 12 * (Real.log (R : ℝ) ^ 4)⁻¹ * ((γ * Real.log (R : ℝ) ^ 4 / 24) / 3) = γ / 6 := by
            field_simp [hlogR_pos.ne']; ring
          linarith only [h1, h2, hγ]
  have hdet : ∀ u : List ℕ,
      ¬ ((∀ s < K, missE s ((u.drop (ckpt s)).take (ckpt (s + 1) - ckpt s))) ∨
         (∃ r ∈ Finset.Ico r₀ r₁, prefBad r u)) →
      ∃ k ∈ Finset.Icc H N, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |seqLinInterp (syrWalkSeq_st u) (t * (k : ℝ)) / walkLILScale k - g t| ≤ ε := by
    intro u hgood
    push Not at hgood
    rcases hgood with ⟨⟨s, hs, hhit_s⟩, hno_pref⟩
    set r := r₀ + s
    have hr_mem : r ∈ Finset.Ico r₀ r₁ := by simp only [Finset.mem_Ico]; dsimp only [K] at hs; omega
    have hkr_mem : R ^ r ∈ Finset.Icc H N := by
      simp only [Finset.mem_Icc]
      exact ⟨le_trans hR_r0_ge_H (Nat.pow_le_pow_right (by omega) (by omega)),
        le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hR_r1_le_N⟩
    have hkr16 : 16 ≤ R ^ r := by
      have h1 : 80 ^ 1 ≤ R ^ r := le_trans (Nat.pow_le_pow_right (by norm_num) (show 1 ≤ r by omega))
        (Nat.pow_le_pow_left hR_ge80 r)
      omega
    have hhit : syrHitSlice_st g m R ε₀ η r ((u.drop (R ^ (r - 1))).take (R ^ r - R ^ (r - 1))) := by
      dsimp only [missE] at hhit_s; push Not at hhit_s
      have hpow1 : ckpt s = R ^ (r - 1) := by dsimp only [ckpt, r]; congr 1; omega
      have hpow2 : ckpt (s + 1) - ckpt s = R ^ r - R ^ (r - 1) := by
        dsimp only [ckpt, r]; rw [show r₀ - 1 + (s + 1) = r₀ + s by omega, show r₀ - 1 + s = r₀ + s - 1 by omega]
      rwa [hpow2, hpow1] at hhit_s
    have hpref : ∀ q ≤ R ^ (r - 1), |syrWalkSeq_st u q| / walkLILScale (R ^ r) ≤ ε₀ / 8 := by
      intro q hq
      rw [div_le_iff₀ (walkLILScale_pos_st hkr16)]
      have hnp := hno_pref r hr_mem; dsimp only [prefBad] at hnp; push Not at hnp
      exact hnp q hq
    exact ⟨R ^ r, hkr_mem, syr_lower_det_step_st hg u hm1 hR_ge_4m (by omega)
      hε₀_pos hε₀_le hη0 rfl hη16 hm_ge h3_rtm hhit hpref⟩
  have hunion := syrTupleLaw_or_le_add hN1
    (fun u => ∀ s < K, missE s ((u.drop (ckpt s)).take (ckpt (s + 1) - ckpt s)))
    (fun u => ∃ r ∈ Finset.Ico r₀ r₁, prefBad r u)
  have hcompl := syrTupleLaw_compl_st hN1
    (fun u => (∀ s < K, missE s ((u.drop (ckpt s)).take (ckpt (s + 1) - ckpt s))) ∨
      (∃ r ∈ Finset.Ico r₀ r₁, prefBad r u))
  have hmono := syrTupleLaw_mono N hdet
  linarith only [hmiss_prob, hpref_prob, hunion, hcompl, hmono]

/-! #### Piece B Upper (`[m_base, ⌊c log X⌋₊]`) via `collatz_donsker_tightness_walk` & `tv_donsker_fin_dim` -/

private theorem syrSumExp_mono_st (m : ℕ) {u v : ℕ → ℝ}
    (hv1 : ∀ S, v S ≤ 1) (huv : ∀ S, u S ≤ v S) :
    syrSumExp m u ≤ syrSumExp m v := by
  unfold syrSumExp
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨L, rfl⟩
  refine le_trans ?_ (syrSumExpTrunc_le_syrSumExp m hv1 L)
  exact Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (huv S) (syrSumProb_nonneg m S)

private theorem syrSumExp_min_add_le_st (m : ℕ) {u v : ℕ → ℝ}
    (hu1 : ∀ S, u S ≤ 1) (hv1 : ∀ S, v S ≤ 1) :
    syrSumExp m (fun S => min 1 (u S + v S)) ≤ syrSumExp m u + syrSumExp m v := by
  unfold syrSumExp
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨L, rfl⟩
  have h1 : syrSumExpTrunc m (fun S => min 1 (u S + v S)) L ≤
      syrSumExpTrunc m u L + syrSumExpTrunc m v L := by
    unfold syrSumExpTrunc
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun S _ => ?_
    have hm := mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ) (u S + v S)) (syrSumProb_nonneg m S)
    linarith only [hm, show syrSumProb m S * (u S + v S) = syrSumProb m S * u S + syrSumProb m S * v S by ring]
  exact le_trans h1 (add_le_add (syrSumExpTrunc_le_syrSumExp m hu1 L) (syrSumExpTrunc_le_syrSumExp m hv1 L))

private theorem syrProcessExp_mono_st : ∀ (ds : List ℕ) (f g : List ℕ → ℝ),
    (∀ xs, 0 ≤ f xs) → (∀ xs, g xs ≤ 1) → (∀ xs, f xs ≤ g xs) →
    syrProcessExp ds f ≤ syrProcessExp ds g
  | [], f, g, _, _, hfg => hfg []
  | d :: ds, f, g, hf0, hg1, hfg => by
      unfold syrProcessExp
      refine syrSumExp_mono_st d
        (fun s => (syrProcessExp_bounds ds (fun rest => g (s :: rest))
          (fun rest => ⟨le_trans (hf0 (s :: rest)) (hfg (s :: rest)), hg1 (s :: rest)⟩)).2)
        (fun s => syrProcessExp_mono_st ds (fun rest => f (s :: rest)) (fun rest => g (s :: rest))
          (fun rest => hf0 (s :: rest)) (fun rest => hg1 (s :: rest)) (fun rest => hfg (s :: rest)))

private theorem syrProcessExp_congr_len_st : ∀ (ds : List ℕ) (f g : List ℕ → ℝ),
    (∀ xs, xs.length = ds.length → f xs = g xs) →
    syrProcessExp ds f = syrProcessExp ds g
  | [], f, g, h => h [] rfl
  | d :: ds, f, g, h => by
      unfold syrProcessExp; congr 1; funext s
      exact syrProcessExp_congr_len_st ds (fun rest => f (s :: rest)) (fun rest => g (s :: rest))
        (fun rest hlen => h (s :: rest) (by simp [hlen]))

private theorem syrProcessExp_min_add_le_st : ∀ (ds : List ℕ) (f g : List ℕ → ℝ),
    (∀ xs, 0 ≤ f xs) → (∀ xs, f xs ≤ 1) → (∀ xs, 0 ≤ g xs) → (∀ xs, g xs ≤ 1) →
    syrProcessExp ds (fun xs => min 1 (f xs + g xs)) ≤ syrProcessExp ds f + syrProcessExp ds g
  | [], f, g, _, _, _, _ => min_le_right 1 (f [] + g [])
  | d :: ds, f, g, hf0, hf1, hg0, hg1 => by
      unfold syrProcessExp
      have hmin_le : ∀ s : ℕ,
          syrProcessExp ds (fun rest => min 1 (f (s :: rest) + g (s :: rest))) ≤
            min 1 (syrProcessExp ds (fun rest => f (s :: rest)) +
              syrProcessExp ds (fun rest => g (s :: rest))) := fun s =>
        le_min (syrProcessExp_bounds ds _ (fun rest =>
            ⟨le_min zero_le_one (add_nonneg (hf0 _) (hg0 _)), min_le_left 1 _⟩)).2
          (syrProcessExp_min_add_le_st ds (fun rest => f (s :: rest)) (fun rest => g (s :: rest))
            (fun rest => hf0 _) (fun rest => hf1 _) (fun rest => hg0 _) (fun rest => hg1 _))
      have h1 := syrSumExp_mono_st d (fun _ => min_le_left 1 _) hmin_le
      have h2 := syrSumExp_min_add_le_st d
        (fun s => (syrProcessExp_bounds ds (fun rest => f (s :: rest)) (fun rest => ⟨hf0 (s :: rest), hf1 (s :: rest)⟩)).2)
        (fun s => (syrProcessExp_bounds ds (fun rest => g (s :: rest)) (fun rest => ⟨hg0 (s :: rest), hg1 (s :: rest)⟩)).2)
      exact le_trans h1 h2

private theorem syrProcessLaw_mono_st (ds : List ℕ) {E F : List ℕ → Prop} (h : ∀ xs, E xs → F xs) :
    syrProcessLaw ds E ≤ syrProcessLaw ds F := by
  unfold syrProcessLaw
  exact syrProcessExp_mono_st ds _ _ (fun xs => by split_ifs <;> norm_num)
    (fun xs => by split_ifs <;> norm_num) (fun xs => by split_ifs with h1 h2 <;> [exact le_rfl; exact absurd (h xs h1) h2; norm_num; exact le_rfl])

private theorem syrProcessLaw_congr_len_st (ds : List ℕ) {E F : List ℕ → Prop}
    (h : ∀ xs, xs.length = ds.length → (E xs ↔ F xs)) :
    syrProcessLaw ds E = syrProcessLaw ds F := by
  unfold syrProcessLaw
  exact syrProcessExp_congr_len_st ds _ _ (fun xs hlen => by simp only [h xs hlen])

private theorem syrProcessLaw_union_le_st (ds : List ℕ) (E F : List ℕ → Prop) :
    syrProcessLaw ds (fun xs => E xs ∨ F xs) ≤ syrProcessLaw ds E + syrProcessLaw ds F := by
  unfold syrProcessLaw
  refine le_trans (syrProcessExp_mono_st ds _
    (fun xs => min 1 ((if E xs then (1 : ℝ) else 0) + (if F xs then (1 : ℝ) else 0)))
    (fun xs => by split_ifs <;> norm_num)
    (fun _ => min_le_left 1 _)
    (fun xs => by by_cases hE : E xs <;> by_cases hF : F xs <;> simp [hE, hF])) ?_
  exact syrProcessExp_min_add_le_st ds _ _
    (fun xs => by split_ifs <;> norm_num) (fun xs => by split_ifs <;> norm_num)
    (fun xs => by split_ifs <;> norm_num) (fun xs => by split_ifs <;> norm_num)

private theorem syrProcessLaw_exists_le_sum_st {ι : Type} [DecidableEq ι]
    (ds : List ℕ) (s : Finset ι) (E : ι → List ℕ → Prop) :
    syrProcessLaw ds (fun xs => ∃ i ∈ s, E i xs) ≤ ∑ i ∈ s, syrProcessLaw ds (E i) := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.notMem_empty, false_and, exists_false, Finset.sum_empty]
      have h0 : ∀ ls : List ℕ, syrProcessExp ls (fun _ => (0 : ℝ)) = 0 := by
        intro ls; induction ls with
        | nil => rfl
        | cons d ls ih =>
            unfold syrProcessExp
            have hfun : (fun _ : ℕ => syrProcessExp ls (fun _ => (0 : ℝ))) = fun _ => (0 : ℝ) := funext fun _ => ih
            rw [hfun, syrSumExp_const d le_rfl zero_le_one]
      unfold syrProcessLaw; simp only [↓reduceIte, h0 ds, le_rfl]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have h1 : syrProcessLaw ds (fun xs => ∃ i ∈ insert a s, E i xs) ≤
          syrProcessLaw ds (fun xs => E a xs ∨ ∃ i ∈ s, E i xs) := by
        refine syrProcessLaw_mono_st ds fun xs ⟨i, hi, hEi⟩ => ?_
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact Or.inl hEi
        · exact Or.inr ⟨i, his, hEi⟩
      exact le_trans h1 (le_trans (syrProcessLaw_union_le_st ds _ _) (add_le_add le_rfl ih))

private theorem list_getD_eq_getElem_st {α : Type*} (xs : List α) (i : ℕ) (d : α) (hi : i < xs.length) :
    xs.getD i d = xs[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem list_forall2_ofFn_iff_st {K : ℕ} (P : Fin K → ℕ → Prop) (xs : List ℕ) (hlen : xs.length = K) :
    List.Forall₂ (fun Q x => Q x) (List.ofFn P) xs ↔ ∀ j : Fin K, P j (xs.getD j.val 0) := by
  rw [List.forall₂_iff_get]
  simp only [List.length_ofFn, hlen, true_and]
  constructor
  · intro h j
    have hj : j.val < xs.length := by omega
    rw [list_getD_eq_getElem_st _ _ _ hj]
    simpa only [List.get_eq_getElem, List.getElem_ofFn] using h j.val j.isLt j.isLt
  · intro h i hi1 hi2
    have h1 := h ⟨i, by omega⟩
    rw [list_getD_eq_getElem_st _ _ _ (by omega)] at h1
    simpa only [List.get_eq_getElem, List.getElem_ofFn] using h1

/-- **Multi-Block Process Discrete-Energy Tail (`syrProcessLaw_gridEnergy_tail_st`)**:
for any `K ≥ 1`, `1 ≤ r ≤ K`, `ds : List ℕ` of length `K` with prefix sum `u_r := (ds.take r).sum ≥ 16`,
roughly uniform increment lengths `d_j ∈ [u_r / (2 r), u_r / r + 2]`, and `δ ∈ (0, 1]`,
`syrProcessLaw ds (gridEnergy r > 1 + δ) ≤ r * 2 exp(-2 log log u_r) + (2 M)^r (log u_r)^{-(1 + δ/4)}`. -/
private theorem syrProcessLaw_gridEnergy_tail_st {K r : ℕ} (hr1 : 1 ≤ r) (hrK : r ≤ K)
    (ds : List ℕ) (hds_len : ds.length = K)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hur16 : 16 ≤ (ds.take r).sum)
    (hd_bounds : ∀ j : Fin r,
      ((ds.take r).sum : ℝ) / (2 * (r : ℝ)) ≤ (ds.getD j.val 0 : ℝ) ∧
      (ds.getD j.val 0 : ℝ) ≤ ((ds.take r).sum : ℝ) / (r : ℝ) + 2)
    (hrm : 200000 * (r : ℝ) * Real.log (Real.log ((ds.take r).sum : ℝ)) / δ ^ 2 ≤ ((ds.take r).sum : ℝ))
    (hr_big : 64 * (r : ℝ) / δ ≤ ((ds.take r).sum : ℝ)) :
    let u_r : ℕ := (ds.take r).sum
    let M : ℕ := ⌈24 * (r : ℝ) / δ⌉₊ + 2
    syrProcessLaw ds (fun incs => 1 + δ <
        gridEnergy r (fun j => (2 * ((ds.take j).sum : ℝ) - ((incs.take j).sum : ℝ)) / walkLILScale u_r)) ≤
      (r : ℝ) * (2 * Real.exp (-(2 * Real.log (Real.log (u_r : ℝ))))) +
      (2 * (M : ℝ)) ^ r * (Real.log (u_r : ℝ)) ^ (-(1 + δ / 4)) := by
  intro u_r M
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hur_pos : (0 : ℝ) < (u_r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogur_pos : 0 < Real.log (u_r : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have hll_pos : 0 < Real.log (Real.log (u_r : ℝ)) := log_log_pos_of_ge_16_st hur16
  have hsc_pos : 0 < walkLILScale u_r := walkLILScale_pos_st hur16
  have hsc_sq : walkLILScale u_r ^ 2 = 4 * (u_r : ℝ) * Real.log (Real.log (u_r : ℝ)) := by
    unfold walkLILScale; exact Real.sq_sqrt (by positivity)
  have hrd : 64 * (r : ℝ) ≤ (u_r : ℝ) * δ := (div_le_iff₀ hδ0).mp hr_big
  have hd_pos_nat : ∀ j : Fin r, 1 ≤ ds.getD j.val 0 := fun j => by
    have h1 := (hd_bounds j).1
    have h2 : 1 ≤ (u_r : ℝ) / (2 * (r : ℝ)) := by rw [le_div_iff₀ (by positivity)]; nlinarith only [hrd, hδ0, hδ1, hr_pos]
    exact_mod_cast le_trans h2 h1
  let Z : Fin r → List ℕ → ℝ := fun j incs =>
    Real.sqrt (r : ℝ) * (2 * (ds.getD j.val 0 : ℝ) - (incs.getD j.val 0 : ℝ)) / walkLILScale u_r
  have htake_succ_sum : ∀ (xs : List ℕ) (j : ℕ), j < xs.length →
      (xs.take (j + 1)).sum = (xs.take j).sum + xs.getD j 0 := by
    intro xs j hj
    have h1 : xs.take (j + 1) = xs.take j ++ [xs[j]] := List.take_succ_eq_append_getElem hj
    rw [h1, List.sum_append, List.sum_singleton, list_getD_eq_getElem_st _ _ _ hj]
  have hsum_Z : ∀ incs : List ℕ, incs.length = K →
      gridEnergy r (fun j => (2 * ((ds.take j).sum : ℝ) - ((incs.take j).sum : ℝ)) / walkLILScale u_r) =
        ∑ j : Fin r, (Z j incs) ^ 2 := by
    intro incs hlen
    unfold gridEnergy
    rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hjK : j.val < K := lt_of_lt_of_le j.isLt hrK
    have h1 := htake_succ_sum ds j.val (by omega)
    have h2 := htake_succ_sum incs j.val (by omega)
    have hdiff : (2 * ((ds.take (j.val + 1)).sum : ℝ) - ((incs.take (j.val + 1)).sum : ℝ)) -
        (2 * ((ds.take j.val).sum : ℝ) - ((incs.take j.val).sum : ℝ)) =
        2 * (ds.getD j.val 0 : ℝ) - (incs.getD j.val 0 : ℝ) := by
      rw [h1, h2, Nat.cast_add, Nat.cast_add]; ring
    dsimp only [Z]
    rw [← sub_div, hdiff, mul_div_assoc, mul_pow, Real.sq_sqrt hr_pos.le]
  set η_s : ℝ := δ / 12
  have hηs0 : 0 < η_s := by positivity
  have hηs1 : η_s ≤ 1 := by dsimp only [η_s]; linarith only [hδ1]
  have hsingle : ∀ (j : Fin r) {b : ℝ}, 0 ≤ b → b ≤ 2 →
      syrSumLaw (ds.getD j.val 0) (fun S =>
          b * walkLILScale u_r / Real.sqrt (r : ℝ) ≤ |2 * (ds.getD j.val 0 : ℝ) - (S : ℝ)|) ≤
        2 * Real.exp (-((1 - δ / 6) * Real.log (Real.log (u_r : ℝ)) * b ^ 2)) := by
    intro j b hb0 hb2
    have hd1 := hd_pos_nat j
    have hd_pos_j : (0 : ℝ) < (ds.getD j.val 0 : ℝ) := Nat.cast_pos.mpr hd1
    have hx_hi : b * walkLILScale u_r / Real.sqrt (r : ℝ) ≤
        min (1 / 4 : ℝ) (η_s / 4) * (ds.getD j.val 0 : ℝ) := by
      have hmin : min (1 / 4 : ℝ) (η_s / 4) = η_s / 4 := min_eq_right (by dsimp only [η_s]; linarith only [hδ1])
      rw [hmin]
      have h1 : b * walkLILScale u_r / Real.sqrt (r : ℝ) ≤ 2 * walkLILScale u_r / Real.sqrt (r : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb2 hsc_pos.le) (Real.sqrt_nonneg _)
      have hsq : (2 * walkLILScale u_r / Real.sqrt (r : ℝ)) ^ 2 ≤
          ((η_s / 4) * ((u_r : ℝ) / (2 * (r : ℝ)))) ^ 2 := by
        rw [div_pow, mul_pow, hsc_sq, Real.sq_sqrt hr_pos.le]
        have hrm' : 200000 * (r : ℝ) * Real.log (Real.log (u_r : ℝ)) ≤ (u_r : ℝ) * δ ^ 2 :=
          (div_le_iff₀ (sq_pos_of_pos hδ0)).mp hrm
        have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrm' hur_pos.le) (sq_nonneg (r : ℝ))
        have hlhs : 2 ^ 2 * (4 * (u_r : ℝ) * Real.log (Real.log (u_r : ℝ))) / (r : ℝ) =
            (16 * (r : ℝ) * Real.log (Real.log (u_r : ℝ)) * (u_r : ℝ)) / (r : ℝ) ^ 2 := by
          field_simp [hr_pos.ne']; ring
        have hrhs : ((η_s / 4) * ((u_r : ℝ) / (2 * (r : ℝ)))) ^ 2 =
            (δ ^ 2 * (u_r : ℝ) * (u_r : ℝ)) / (9216 * (r : ℝ) ^ 2) := by dsimp only [η_s]; ring
        rw [hlhs, hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [hmul, show 0 ≤ (r : ℝ) * Real.log (Real.log (u_r : ℝ)) * (u_r : ℝ) * (r : ℝ) ^ 2 by positivity]
      have h2 : 2 * walkLILScale u_r / Real.sqrt (r : ℝ) ≤ (η_s / 4) * ((u_r : ℝ) / (2 * (r : ℝ))) := by
        have hnn1 : 0 ≤ 2 * walkLILScale u_r / Real.sqrt (r : ℝ) := by positivity
        have hnn2 : 0 ≤ (η_s / 4) * ((u_r : ℝ) / (2 * (r : ℝ))) := by positivity
        nlinarith only [hsq, hnn1, hnn2]
      exact le_trans (le_trans h1 h2) (mul_le_mul_of_nonneg_left (hd_bounds j).1 (by positivity))
    have hsh := syrSumLaw_abs_sharp hηs0 hηs1 hd1 (by positivity) hx_hi
    refine le_trans hsh (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    have hratio : 1 - δ / 6 ≤ (1 - η_s) * ((u_r : ℝ) / (r : ℝ)) / (ds.getD j.val 0 : ℝ) := by
      rw [le_div_iff₀ hd_pos_j]
      have h1 : (1 - δ / 6) * (ds.getD j.val 0 : ℝ) ≤ (1 - δ / 6) * ((u_r : ℝ) / (r : ℝ) + 2) :=
        mul_le_mul_of_nonneg_left (hd_bounds j).2 (by linarith only [hδ1])
      have h2 : 2 ≤ (δ / 12) * ((u_r : ℝ) / (r : ℝ)) := by
        have h3 : (64 * (r : ℝ)) / (r : ℝ) ≤ ((u_r : ℝ) * δ) / (r : ℝ) :=
          div_le_div_of_nonneg_right hrd hr_pos.le
        rw [mul_div_cancel_right₀ _ hr_pos.ne'] at h3
        have h4 : ((u_r : ℝ) * δ) / (r : ℝ) = δ * ((u_r : ℝ) / (r : ℝ)) := by ring
        linarith only [h3, h4]
      dsimp only [η_s]; nlinarith only [h1, h2, hδ0, hδ1]
    have hexp_eq : -(1 - η_s) * (b * walkLILScale u_r / Real.sqrt (r : ℝ)) ^ 2 / (4 * (ds.getD j.val 0 : ℝ)) =
        -(((1 - η_s) * ((u_r : ℝ) / (r : ℝ)) / (ds.getD j.val 0 : ℝ)) * Real.log (Real.log (u_r : ℝ)) * b ^ 2) := by
      rw [div_pow, mul_pow, hsc_sq, Real.sq_sqrt hr_pos.le]
      field_simp [hr_pos.ne', hd_pos_j.ne']
    rw [hexp_eq]
    refine neg_le_neg ?_
    have hnn : 0 ≤ Real.log (Real.log (u_r : ℝ)) * b ^ 2 := by positivity
    nlinarith only [hratio, hnn]
  -- Helper: evaluate `syrProcessLaw ds` on a `Fin r`-box via `syrProcessLaw_rect`.
  have hrect_box : ∀ (P : Fin r → ℕ → Prop),
      syrProcessLaw ds (fun incs => ∀ j : Fin r, P j (incs.getD j.val 0)) =
        ∏ j : Fin r, syrSumLaw (ds.getD j.val 0) (P j) := by
    intro P
    let Pfull : Fin K → ℕ → Prop := fun k S => if hk : k.val < r then P ⟨k.val, hk⟩ S else True
    have hcongr : syrProcessLaw ds (fun incs => ∀ j : Fin r, P j (incs.getD j.val 0)) =
        syrProcessLaw ds (fun incs => List.Forall₂ (fun Q x => Q x) (List.ofFn Pfull) incs) := by
      refine syrProcessLaw_congr_len_st ds fun incs hlen => ?_
      rw [list_forall2_ofFn_iff_st Pfull incs (by omega)]
      constructor
      · intro h k; dsimp only [Pfull]; split_ifs with hk; exact h ⟨k.val, hk⟩
      · intro h j; have h1 := h ⟨j.val, lt_of_lt_of_le j.isLt hrK⟩
        dsimp only [Pfull] at h1; simp only [j.isLt, ↓reduceDIte] at h1; exact h1
    rw [hcongr, syrProcessLaw_rect ds (List.ofFn Pfull) (by simp [hds_len])]
    have hzip : List.zipWith (fun d Q => syrSumLaw d Q) ds (List.ofFn Pfull) =
        List.ofFn (fun k : Fin K => syrSumLaw (ds.getD k.val 0) (Pfull k)) := by
      apply List.ext_getElem
      · simp [hds_len]
      · intro i hi1 hi2
        simp only [List.getElem_zipWith, List.getElem_ofFn]
        rw [list_getD_eq_getElem_st ds i 0 (by simp [hds_len] at hi1; omega)]
    rw [hzip, List.prod_ofFn]
    have hsplit : ∏ k : Fin K, syrSumLaw (ds.getD k.val 0) (Pfull k) =
        (∏ k ∈ (Finset.univ : Finset (Fin K)).filter (fun k => k.val < r), syrSumLaw (ds.getD k.val 0) (Pfull k)) *
        (∏ k ∈ (Finset.univ : Finset (Fin K)).filter (fun k => ¬ k.val < r), syrSumLaw (ds.getD k.val 0) (Pfull k)) :=
      (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin K => k.val < r) _).symm
    rw [hsplit]
    have htail1 : ∏ k ∈ (Finset.univ : Finset (Fin K)).filter (fun k => ¬ k.val < r),
        syrSumLaw (ds.getD k.val 0) (Pfull k) = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
      have hnot : ¬ k.val < r := (Finset.mem_filter.mp hk).2
      have hP : Pfull k = fun _ => True := funext fun S => by dsimp only [Pfull]; simp only [hnot, ↓reduceDIte]
      rw [hP, syrSumLaw_true]
    rw [htail1, mul_one]
    refine Finset.prod_bij (fun k hk => (⟨k.val, (Finset.mem_filter.mp hk).2⟩ : Fin r)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro k₁ _ k₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
    · intro j _; exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hrK⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
    · intro k hk
      have hlt : k.val < r := (Finset.mem_filter.mp hk).2
      have hP : Pfull k = P ⟨k.val, hlt⟩ := funext fun S => by dsimp only [Pfull]; simp only [hlt, ↓reduceDIte]
      rw [hP]
  have h_ext : ∀ j : Fin r, syrProcessLaw ds (fun incs => 2 < |Z j incs|) ≤
      2 * Real.exp (-(2 * Real.log (Real.log (u_r : ℝ)))) := by
    intro j
    let Pj : Fin r → ℕ → Prop := fun i S =>
      if i = j then 2 * walkLILScale u_r / Real.sqrt (r : ℝ) ≤ |2 * (ds.getD j.val 0 : ℝ) - (S : ℝ)| else True
    have hle1 : syrProcessLaw ds (fun incs => 2 < |Z j incs|) ≤
        syrProcessLaw ds (fun incs => ∀ i : Fin r, Pj i (incs.getD i.val 0)) := by
      refine syrProcessLaw_mono_st ds fun incs hu i => ?_
      dsimp only [Pj]; split_ifs with hij
      subst hij; dsimp only [Z] at hu
      rw [abs_div, abs_mul, abs_of_pos hsc_pos, abs_of_pos (Real.sqrt_pos.mpr hr_pos), lt_div_iff₀ hsc_pos] at hu
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hr_pos)]; linarith only [hu]
    rw [hrect_box Pj] at hle1
    have hprod_eq : ∏ i : Fin r, syrSumLaw (ds.getD i.val 0) (Pj i) =
        syrSumLaw (ds.getD j.val 0) (fun S =>
          2 * walkLILScale u_r / Real.sqrt (r : ℝ) ≤ |2 * (ds.getD j.val 0 : ℝ) - (S : ℝ)|) := by
      rw [Finset.prod_eq_single j]
      · congr 1; funext S; dsimp only [Pj]; simp only [↓reduceIte]
      · intro i _ hij; have hP : Pj i = fun _ => True := funext fun _ => by dsimp only [Pj]; simp only [hij, ↓reduceIte]
        rw [hP, syrSumLaw_true]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hprod_eq] at hle1
    exact le_trans hle1 (le_trans (hsingle j (by norm_num) le_rfl)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hδ1, hll_pos])) (by norm_num)))
  have h_box : ∀ b : Fin r → ℝ, (∀ j, 0 ≤ b j ∧ b j ≤ 2) →
      syrProcessLaw ds (fun incs => ∀ j : Fin r, b j ≤ |Z j incs|) ≤
        ∏ j : Fin r, (2 * Real.exp (-((1 - δ / 6) * Real.log (Real.log (u_r : ℝ)) * (b j) ^ 2))) := by
    intro b hb
    let Pb : Fin r → ℕ → Prop := fun j S =>
      b j * walkLILScale u_r / Real.sqrt (r : ℝ) ≤ |2 * (ds.getD j.val 0 : ℝ) - (S : ℝ)|
    have hle1 : syrProcessLaw ds (fun incs => ∀ j : Fin r, b j ≤ |Z j incs|) ≤
        syrProcessLaw ds (fun incs => ∀ j : Fin r, Pb j (incs.getD j.val 0)) := by
      refine syrProcessLaw_mono_st ds fun incs hu j => ?_
      have h1 := hu j; dsimp only [Z] at h1; dsimp only [Pb]
      rw [abs_div, abs_mul, abs_of_pos hsc_pos, abs_of_pos (Real.sqrt_pos.mpr hr_pos), le_div_iff₀ hsc_pos] at h1
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hr_pos)]; linarith only [h1]
    rw [hrect_box Pb] at hle1
    exact le_trans hle1 (finset_prod_le_prod_st Finset.univ _ _ (fun j _ => syrSumLaw_nonneg _ _)
      fun j _ => hsingle j (hb j).1 (hb j).2)
  have habs := abstract_cartesian_box_energy_tail_st (Ω := List ℕ) (P := syrProcessLaw ds)
    (fun h => syrProcessLaw_mono_st ds h) (fun s E => syrProcessLaw_exists_le_sum_st ds s E)
    hr1 hδ0 (c_tail := (1 - δ / 6) * Real.log (Real.log (u_r : ℝ)))
    (mul_nonneg (by linarith only [hδ1]) hll_pos.le) Z h_ext h_box
  have hcongr : syrProcessLaw ds (fun incs => 1 + δ <
        gridEnergy r (fun j => (2 * ((ds.take j).sum : ℝ) - ((incs.take j).sum : ℝ)) / walkLILScale u_r)) =
      syrProcessLaw ds (fun incs => 1 + δ < ∑ j : Fin r, (Z j incs) ^ 2) :=
    syrProcessLaw_congr_len_st ds fun incs hlen => by rw [hsum_Z incs (by omega)]
  rw [hcongr]
  refine le_trans habs (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  rw [Real.rpow_def_of_pos hlogur_pos]
  refine Real.exp_le_exp.mpr ?_
  have hcoef : 1 + δ / 4 ≤ (1 - δ / 6) * (1 + δ / 2) := by nlinarith only [hδ0, hδ1]
  nlinarith only [hcoef, hll_pos]

/-- Dyadic-shell union bound on `oddIcc X` for shell-indexed bad events `E : ℕ → ℕ → Prop`. -/
private theorem probOddIcc_shell_bad_le_st {X K_sh : ℕ} (hX1 : 1 ≤ X) {p : ℝ} (hp0 : 0 ≤ p)
    (E : ℕ → ℕ → Prop) (hsh : ∀ k < K_sh, probDyadicOddMod3 (X / 2 ^ k) 0 0 (E k) ≤ p) :
    probOddIcc X (fun N => N ≤ X / 2 ^ K_sh ∨ ∃ k < K_sh, N ∈ dyadicOddMod3 (X / 2 ^ k) 0 0 ∧ E k N) ≤
      p + ((oddIcc (X / 2 ^ K_sh)).card : ℝ) / ((oddIcc X).card : ℝ) := by
  have hmem_dyad : ∀ Y N, N ∈ dyadicOddMod3 Y 0 0 ↔ (Y / 2 < N ∧ N ≤ Y ∧ Odd N) := by
    intro Y N; unfold dyadicOddMod3; simp only [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨fun h => ⟨h.1.1, h.1.2, h.2.1⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2, Subsingleton.elim (α := ZMod 1) (N : ZMod 1) 0⟩⟩
  have hdiv_step : ∀ k, (X / 2 ^ k) / 2 = X / 2 ^ (k + 1) := fun k => by rw [Nat.div_div_eq_div_mul, pow_succ]
  have hpair : Set.PairwiseDisjoint (↑(Finset.range K_sh) : Set ℕ) (fun k => dyadicOddMod3 (X / 2 ^ k) 0 0) := by
    intro k₁ _ k₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro N h1 h2
    rw [hmem_dyad] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : X / 2 ^ k₂ ≤ X / 2 ^ (k₁ + 1) := by
        rw [show k₂ = (k₁ + 1) + (k₂ - (k₁ + 1)) by omega, pow_add, ← Nat.div_div_eq_div_mul]
        exact Nat.div_le_self _ _
      rw [← hdiv_step k₁] at hle; omega
    · have hle : X / 2 ^ k₁ ≤ X / 2 ^ (k₂ + 1) := by
        rw [show k₁ = (k₂ + 1) + (k₁ - (k₂ + 1)) by omega, pow_add, ← Nat.div_div_eq_div_mul]
        exact Nat.div_le_self _ _
      rw [← hdiv_step k₂] at hle; omega
  have hsub_union : (Finset.range K_sh).biUnion (fun k => dyadicOddMod3 (X / 2 ^ k) 0 0) ⊆ oddIcc X := by
    intro N hN; rcases Finset.mem_biUnion.mp hN with ⟨k, _, hNk⟩
    rw [hmem_dyad] at hNk
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_trans hNk.2.1 (Nat.div_le_self _ _)⟩, hNk.2.2⟩
  have hsum_card : ∑ k ∈ Finset.range K_sh, ((dyadicOddMod3 (X / 2 ^ k) 0 0).card : ℝ) ≤ ((oddIcc X).card : ℝ) := by
    have hnat : ∑ k ∈ Finset.range K_sh, (dyadicOddMod3 (X / 2 ^ k) 0 0).card ≤ (oddIcc X).card := by
      rw [← Finset.card_biUnion hpair]; exact Finset.card_le_card hsub_union
    exact_mod_cast hnat
  have hfilt_sub : (@Finset.filter ℕ (fun N => N ≤ X / 2 ^ K_sh ∨ ∃ k < K_sh, N ∈ dyadicOddMod3 (X / 2 ^ k) 0 0 ∧ E k N)
        (fun a => Classical.propDecidable _) (oddIcc X)) ⊆
      oddIcc (X / 2 ^ K_sh) ∪ (Finset.range K_sh).biUnion (fun k =>
        (@Finset.filter ℕ (E k) (fun a => Classical.propDecidable _) (dyadicOddMod3 (X / 2 ^ k) 0 0))) := by
    intro N hN
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range] at hN ⊢
    rcases hN with ⟨hNO, hle | ⟨k, hk, hNk, hEk⟩⟩
    · left; simp only [oddIcc, Finset.mem_filter, Finset.mem_Icc] at hNO ⊢; exact ⟨⟨hNO.1.1, hle⟩, hNO.2⟩
    · right; exact ⟨k, hk, hNk, hEk⟩
  have hcard_le : ((@Finset.filter ℕ (fun N => N ≤ X / 2 ^ K_sh ∨ ∃ k < K_sh, N ∈ dyadicOddMod3 (X / 2 ^ k) 0 0 ∧ E k N)
        (fun a => Classical.propDecidable _) (oddIcc X)).card : ℝ) ≤
      ((oddIcc (X / 2 ^ K_sh)).card : ℝ) + ∑ k ∈ Finset.range K_sh,
        (((@Finset.filter ℕ (E k) (fun a => Classical.propDecidable _) (dyadicOddMod3 (X / 2 ^ k) 0 0)).card : ℝ)) := by
    have hnat : (@Finset.filter ℕ (fun N => N ≤ X / 2 ^ K_sh ∨ ∃ k < K_sh, N ∈ dyadicOddMod3 (X / 2 ^ k) 0 0 ∧ E k N)
          (fun a => Classical.propDecidable _) (oddIcc X)).card ≤
        (oddIcc (X / 2 ^ K_sh)).card + ∑ k ∈ Finset.range K_sh,
          (@Finset.filter ℕ (E k) (fun a => Classical.propDecidable _) (dyadicOddMod3 (X / 2 ^ k) 0 0)).card :=
      le_trans (Finset.card_le_card hfilt_sub)
        (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_biUnion_le _))
    exact_mod_cast hnat
  have hsh_card : ∀ k ∈ Finset.range K_sh,
      (((@Finset.filter ℕ (E k) (fun a => Classical.propDecidable _) (dyadicOddMod3 (X / 2 ^ k) 0 0)).card : ℝ)) ≤
        p * ((dyadicOddMod3 (X / 2 ^ k) 0 0).card : ℝ) := by
    intro k hk
    have hklt : k < K_sh := Finset.mem_range.mp hk
    rcases Nat.eq_zero_or_pos (dyadicOddMod3 (X / 2 ^ k) 0 0).card with h0 | hpos
    · have hemp : dyadicOddMod3 (X / 2 ^ k) 0 0 = ∅ := Finset.card_eq_zero.mp h0
      simp [hemp]
    · have h1 := hsh k hklt; unfold probDyadicOddMod3 at h1
      exact (div_le_iff₀ (Nat.cast_pos.mpr hpos)).mp h1
  have htot : ((@Finset.filter ℕ (fun N => N ≤ X / 2 ^ K_sh ∨ ∃ k < K_sh, N ∈ dyadicOddMod3 (X / 2 ^ k) 0 0 ∧ E k N)
        (fun a => Classical.propDecidable _) (oddIcc X)).card : ℝ) ≤
      ((oddIcc (X / 2 ^ K_sh)).card : ℝ) + p * ((oddIcc X).card : ℝ) := by
    have h1 := Finset.sum_le_sum hsh_card
    rw [← Finset.mul_sum] at h1
    have h2 := mul_le_mul_of_nonneg_left hsum_card hp0
    linarith only [hcard_le, h1, h2]
  have hden_pos : (0 : ℝ) < ((oddIcc X).card : ℝ) := by rw [oddIcc_card_eq]; exact Nat.cast_pos.mpr (by omega)
  unfold probOddIcc
  rw [div_le_iff₀ hden_pos, add_mul, div_mul_cancel₀ _ hden_pos.ne']
  linarith only [htot]

/-- Deterministic path-approximation step for Piece B: given general checkpoints `cp 0 = 0 < ... < cp r ≤ k`
with `|cp j / cp r - j / r| ≤ 1 / cp r`, `gridEnergy r ≤ 1 + δ`, intra-block and extension oscillation `≤ ε₀ / 32`,
and `k ≤ (1 + 2 θ) * cp r`, produces `g ∈ K_Strassen` within `ε` of `seqLinInterp a (t * k) / walkLILScale k`. -/
private theorem syr_pieceB_det_step_st {a : ℕ → ℝ} (ha0 : a 0 = 0) {r k : ℕ} {ε ε₀ δ θ : ℝ}
    (cp : ℕ → ℕ) (hcp0 : cp 0 = 0) (hcp_mono : ∀ j < r, cp j ≤ cp (j + 1))
    (hcp_grid : ∀ j ≤ r, |(cp j : ℝ) / (cp r : ℝ) - (j : ℝ) / (r : ℝ)| ≤ 1 / (cp r : ℝ))
    (hε₀_pos : 0 < ε₀) (hε₀_le1 : ε₀ ≤ 1) (hε₀_le : ε₀ ≤ ε)
    (hδ0 : 0 < δ) (hδ_eq : δ = ε₀ / 16) (hθ0 : 0 < θ) (hθ_eps : θ ≤ ε₀ / 64)
    (hθ_sq : θ ≤ ε₀ ^ 2 / 512) (hr1 : 1 ≤ r) (hcpr100 : 100 ≤ cp r)
    (hcpr_le_k : cp r ≤ k)
    (h2_rtr : 2 / Real.sqrt (r : ℝ) ≤ ε₀ / 32) (h2_rtcpr : 2 / Real.sqrt (cp r : ℝ) ≤ ε₀ / 32)
    (hk_le_rho : (k : ℝ) ≤ (1 + 2 * θ) * (cp r : ℝ))
    (hnot_en : gridEnergy r (fun j => a (cp j) / walkLILScale (cp r)) ≤ 1 + δ)
    (hnot_osc : ∀ j < r, ∀ q, cp j ≤ q → q ≤ cp (j + 1) →
      |a q - a (cp j)| / walkLILScale (cp r) ≤ ε₀ / 32)
    (hnot_ext : ∀ q, cp r ≤ q → q ≤ k → |a q - a (cp r)| / walkLILScale (cp r) ≤ ε₀ / 32) :
    ∃ g : ℝ → ℝ, InStrassenBall g ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, |seqLinInterp a (t * (k : ℝ)) / walkLILScale k - g t| ≤ ε := by
  set kn := cp r
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hkn_pos : (0 : ℝ) < (kn : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkn16 : 16 ≤ kn := by omega
  have hθ_le1 : θ ≤ 1 / 64 := le_trans hθ_eps (by linarith only [hε₀_le1])
  have hsc_n_pos : 0 < walkLILScale kn := walkLILScale_pos_st hkn16
  have hsc_k_pos : 0 < walkLILScale k := walkLILScale_pos_st (by omega)
  have hsc_ratio := syr_upper_scale_ratio_st hcpr100 hcpr_le_k hθ0 hk_le_rho
  obtain ⟨g, hg, hg_kn⟩ := path_approx_of_energy_and_osc_st ha0 hsc_n_pos hδ0 (by positivity)
    hr1 (by omega : 1 ≤ kn) cp hcp0 rfl hcp_mono hcp_grid hnot_en hnot_osc
  have hsc_diff_gen : ∀ x : ℝ, |x / walkLILScale kn| ≤ 2 →
      |x / walkLILScale k - x / walkLILScale kn| ≤ 4 * θ := by
    intro x hx
    have hfac : x / walkLILScale k - x / walkLILScale kn =
        (x / walkLILScale kn) * (walkLILScale kn / walkLILScale k - 1) := by
      field_simp [hsc_n_pos.ne', hsc_k_pos.ne']
    rw [hfac, abs_mul]
    have hrat_le1 : walkLILScale kn / walkLILScale k ≤ 1 :=
      (div_le_one hsc_k_pos).mpr (walkLILScale_mono_st hkn16 hcpr_le_k)
    have hrat_ge : 1 - 2 * θ ≤ walkLILScale kn / walkLILScale k := by
      rw [le_div_iff₀ hsc_k_pos]
      have h1 := mul_le_mul_of_nonneg_left hsc_ratio (show (0 : ℝ) ≤ 1 - 2 * θ by linarith only [hθ_le1])
      have h2 : (1 - 2 * θ) * (1 + 2 * θ) ≤ 1 := by nlinarith only [sq_nonneg θ]
      nlinarith only [h1, h2, hsc_n_pos]
    have habs_rat : |walkLILScale kn / walkLILScale k - 1| ≤ 2 * θ :=
      abs_le.mpr ⟨by linarith only [hrat_ge], by linarith only [hrat_le1, hθ0]⟩
    nlinarith only [hx, habs_rat, abs_nonneg (x / walkLILScale kn), hθ0]
  have hrt2θ : Real.sqrt (2 * θ) ≤ ε₀ / 16 := by
    calc Real.sqrt (2 * θ)
        ≤ Real.sqrt ((ε₀ / 16) ^ 2) := Real.sqrt_le_sqrt (by linarith only [hθ_sq])
      _ = ε₀ / 16 := Real.sqrt_sq (by positivity)
  have hpt_walk : ∀ q ≤ k, |a q / walkLILScale k - g ((q : ℝ) / (k : ℝ))| ≤ ε₀ / 2 := by
    intro q hqk
    have hq0' : 0 ≤ (q : ℝ) / (k : ℝ) := by positivity
    have hq1' : (q : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (Nat.cast_le.mpr hqk)
    by_cases hq_le : q ≤ kn
    · have hq0 : 0 ≤ (q : ℝ) / (kn : ℝ) := by positivity
      have hq1 : (q : ℝ) / (kn : ℝ) ≤ 1 := (div_le_one hkn_pos).mpr (Nat.cast_le.mpr hq_le)
      have hkn_eval := hg_kn ((q : ℝ) / (kn : ℝ)) ⟨hq0, hq1⟩
      rw [div_mul_cancel₀ _ hkn_pos.ne', seqLinInterp_nat] at hkn_eval
      have hkn_bd : |a q / walkLILScale kn - g ((q : ℝ) / (kn : ℝ))| ≤ 6 * ε₀ / 32 := by
        linarith only [hkn_eval, hδ_eq, h2_rtr, h2_rtcpr]
      have hval_bd : |a q / walkLILScale kn| ≤ 2 := by
        have hg1 := hg.abs_le_one hq0 hq1
        have htri := abs_sub_le (a q / walkLILScale kn) (g ((q : ℝ) / (kn : ℝ))) 0
        rw [sub_zero, sub_zero] at htri; linarith only [htri, hg1, hkn_bd, hε₀_le1]
      have hsc_diff := hsc_diff_gen (a q) hval_bd
      have harg_dist : |(q : ℝ) / (kn : ℝ) - (q : ℝ) / (k : ℝ)| ≤ 2 * θ := by
        have hge : (q : ℝ) / (k : ℝ) ≤ (q : ℝ) / (kn : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg q) hkn_pos (Nat.cast_le.mpr hcpr_le_k)
        rw [abs_of_nonneg (sub_nonneg.mpr hge)]
        have hdiff : (q : ℝ) / (kn : ℝ) - (q : ℝ) / (k : ℝ) =
            ((q : ℝ) / (kn : ℝ)) * (((k : ℝ) - (kn : ℝ)) / (k : ℝ)) := by field_simp [hkn_pos.ne', hk_pos.ne']
        rw [hdiff]
        have hfrac : ((k : ℝ) - (kn : ℝ)) / (k : ℝ) ≤ 2 * θ := by
          rw [div_le_iff₀ hk_pos]; have : (kn : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hcpr_le_k
          nlinarith only [hk_le_rho, this, hθ0]
        have hfrac_nn : 0 ≤ ((k : ℝ) - (kn : ℝ)) / (k : ℝ) :=
          div_nonneg (by linarith only [Nat.cast_le (α := ℝ).mpr hcpr_le_k]) hk_pos.le
        nlinarith only [hq1, hfrac, hfrac_nn, hq0]
      have hg_shift : |g ((q : ℝ) / (kn : ℝ)) - g ((q : ℝ) / (k : ℝ))| ≤ ε₀ / 16 :=
        le_trans (hg.holder_half hq0 hq1 hq0' hq1') (le_trans (Real.sqrt_le_sqrt harg_dist) hrt2θ)
      have htri1 := abs_sub_le (a q / walkLILScale k) (a q / walkLILScale kn) (g ((q : ℝ) / (kn : ℝ)))
      have htri2 := abs_sub_le (a q / walkLILScale k) (g ((q : ℝ) / (kn : ℝ))) (g ((q : ℝ) / (k : ℝ)))
      linarith only [htri1, htri2, hsc_diff, hkn_bd, hg_shift, hθ_eps, hε₀_pos]
    · push Not at hq_le
      have hext_q := hnot_ext q hq_le.le hqk
      have hkn_eval := hg_kn 1 ⟨zero_le_one, le_rfl⟩
      rw [one_mul, seqLinInterp_nat] at hkn_eval
      have hkn_bd : |a kn / walkLILScale kn - g 1| ≤ 6 * ε₀ / 32 := by
        linarith only [hkn_eval, hδ_eq, h2_rtr, h2_rtcpr]
      have hq_diff : |a q / walkLILScale k - a kn / walkLILScale k| ≤ ε₀ / 32 := by
        rw [← sub_div, abs_div, abs_of_pos hsc_k_pos]
        exact le_trans (div_le_div_of_nonneg_left (abs_nonneg _) hsc_n_pos (walkLILScale_mono_st hkn16 hcpr_le_k)) hext_q
      have hval_bd : |a kn / walkLILScale kn| ≤ 2 := by
        have hg1 := hg.abs_le_one zero_le_one le_rfl
        have htri := abs_sub_le (a kn / walkLILScale kn) (g 1) 0
        rw [sub_zero, sub_zero] at htri; linarith only [htri, hg1, hkn_bd, hε₀_le1]
      have hsc_diff := hsc_diff_gen (a kn) hval_bd
      have harg_dist : |(1 : ℝ) - (q : ℝ) / (k : ℝ)| ≤ 2 * θ := by
        rw [abs_of_nonneg (sub_nonneg.mpr hq1')]
        have h1 : (kn : ℝ) / (k : ℝ) ≤ (q : ℝ) / (k : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hq_le.le) hk_pos.le
        have h2 : 1 - (kn : ℝ) / (k : ℝ) = ((k : ℝ) - (kn : ℝ)) / (k : ℝ) := by field_simp [hk_pos.ne']
        have h3 : ((k : ℝ) - (kn : ℝ)) / (k : ℝ) ≤ 2 * θ := by
          rw [div_le_iff₀ hk_pos]; have : (kn : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hcpr_le_k
          nlinarith only [hk_le_rho, this, hθ0]
        linarith only [h1, h2, h3]
      have hg_shift : |g 1 - g ((q : ℝ) / (k : ℝ))| ≤ ε₀ / 16 :=
        le_trans (hg.holder_half zero_le_one le_rfl hq0' hq1') (le_trans (Real.sqrt_le_sqrt harg_dist) hrt2θ)
      have htri1 := abs_sub_le (a q / walkLILScale k) (a kn / walkLILScale k) (a kn / walkLILScale kn)
      have htri2 := abs_sub_le (a q / walkLILScale k) (a kn / walkLILScale kn) (g 1)
      have htri3 := abs_sub_le (a q / walkLILScale k) (g 1) (g ((q : ℝ) / (k : ℝ)))
      linarith only [htri1, htri2, htri3, hq_diff, hsc_diff, hkn_bd, hg_shift, hθ_eps, hε₀_pos]
  refine ⟨g, hg, fun t ht => ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · have h0 : seqLinInterp a (0 * (k : ℝ)) = 0 := by
      have hz := seqLinInterp_nat a 0
      rw [Nat.cast_zero, ha0] at hz
      rw [zero_mul, hz]
    rw [h0, zero_div, hg.1]; simp only [sub_self, abs_zero]; linarith only [hε₀_pos, hε₀_le]
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt1
  · rw [one_mul, seqLinInterp_nat]
    have h1 := hpt_walk k le_rfl; rw [div_self hk_pos.ne'] at h1; linarith only [h1, hε₀_pos, hε₀_le]
  · set q := ⌊t * (k : ℝ)⌋₊
    have hq_lt_k : q < k := (Nat.floor_lt (mul_nonneg ht.1 hk_pos.le)).mpr (by nlinarith only [ht_lt1, hk_pos])
    set α := t * (k : ℝ) - (q : ℝ)
    have hα0 : 0 ≤ α := sub_nonneg.mpr (Nat.floor_le (mul_nonneg ht.1 hk_pos.le))
    have hα1 : α ≤ 1 := by have := Nat.lt_floor_add_one (t * (k : ℝ)); dsimp only [α, q]; linarith only [this]
    have hlin : seqLinInterp a (t * (k : ℝ)) / walkLILScale k =
        (1 - α) * (a q / walkLILScale k) + α * (a (q + 1) / walkLILScale k) := by
      unfold seqLinInterp
      have hnotle : ¬ (t * (k : ℝ) ≤ 0) := not_le.mpr (mul_pos ht_pos hk_pos)
      simp only [hnotle, ↓reduceIte]; dsimp only [α, q]; ring
    have h1_rtk : 1 / Real.sqrt (k : ℝ) ≤ ε₀ / 32 := by
      have h1 : 1 / Real.sqrt (k : ℝ) ≤ 1 / Real.sqrt (kn : ℝ) :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr hkn_pos) (Real.sqrt_le_sqrt (Nat.cast_le.mpr hcpr_le_k))
      linarith only [h1, h2_rtcpr, show 2 / Real.sqrt (kn : ℝ) = 2 * (1 / Real.sqrt (kn : ℝ)) by ring,
        show (0 : ℝ) < 1 / Real.sqrt (kn : ℝ) by positivity]
    have hdist0 : |(q : ℝ) / (k : ℝ) - t| ≤ 1 / (k : ℝ) := by
      have h1 : (q : ℝ) ≤ t * (k : ℝ) := Nat.floor_le (mul_nonneg ht.1 hk_pos.le)
      have h2 : t * (k : ℝ) < (q : ℝ) + 1 := Nat.lt_floor_add_one (t * (k : ℝ))
      rw [abs_le]; constructor
      · have h3 := (le_div_iff₀ hk_pos).mpr h2.le; rw [add_div] at h3; linarith only [h3]
      · have h3 := (div_le_iff₀ hk_pos).mpr h1; linarith only [h3, show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity]
    have hdist1 : |((q + 1 : ℕ) : ℝ) / (k : ℝ) - t| ≤ 1 / (k : ℝ) := by
      have h1 : (q : ℝ) ≤ t * (k : ℝ) := Nat.floor_le (mul_nonneg ht.1 hk_pos.le)
      have h2 : t * (k : ℝ) < (q : ℝ) + 1 := Nat.lt_floor_add_one (t * (k : ℝ))
      rw [abs_le, Nat.cast_add, Nat.cast_one, add_div]; constructor
      · have h3 := (le_div_iff₀ hk_pos).mpr h2.le; rw [add_div] at h3; linarith only [h3, show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity]
      · have h3 := (div_le_iff₀ hk_pos).mpr h1; linarith only [h3]
    have hg0 : |g ((q : ℝ) / (k : ℝ)) - g t| ≤ ε₀ / 32 := by
      have h := hg.holder_half (by positivity) ((div_le_one hk_pos).mpr (Nat.cast_le.mpr hq_lt_k.le)) ht.1 ht.2
      rw [show 1 / Real.sqrt (k : ℝ) = Real.sqrt (1 / (k : ℝ)) by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]] at h1_rtk
      exact le_trans h (le_trans (Real.sqrt_le_sqrt hdist0) h1_rtk)
    have hg1 : |g (((q + 1 : ℕ) : ℝ) / (k : ℝ)) - g t| ≤ ε₀ / 32 := by
      have h := hg.holder_half (by positivity) ((div_le_one hk_pos).mpr (Nat.cast_le.mpr hq_lt_k)) ht.1 ht.2
      rw [show 1 / Real.sqrt (k : ℝ) = Real.sqrt (1 / (k : ℝ)) by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]] at h1_rtk
      exact le_trans h (le_trans (Real.sqrt_le_sqrt hdist1) h1_rtk)
    have ha0' : |a q / walkLILScale k - g t| ≤ ε₀ / 2 + ε₀ / 32 := by
      linarith only [abs_sub_le (a q / walkLILScale k) (g ((q : ℝ) / (k : ℝ))) (g t), hpt_walk q hq_lt_k.le, hg0]
    have ha1' : |a (q + 1) / walkLILScale k - g t| ≤ ε₀ / 2 + ε₀ / 32 := by
      linarith only [abs_sub_le (a (q + 1) / walkLILScale k) (g (((q + 1 : ℕ) : ℝ) / (k : ℝ))) (g t), hpt_walk (q + 1) hq_lt_k, hg1]
    rw [hlin, show (1 - α) * (a q / walkLILScale k) + α * (a (q + 1) / walkLILScale k) - g t =
        (1 - α) * (a q / walkLILScale k - g t) + α * (a (q + 1) / walkLILScale k - g t) by ring]
    have hconv : |(1 - α) * (a q / walkLILScale k - g t) + α * (a (q + 1) / walkLILScale k - g t)| ≤
        (1 - α) * |a q / walkLILScale k - g t| + α * |a (q + 1) / walkLILScale k - g t| := by
      calc _ ≤ |(1 - α) * (a q / walkLILScale k - g t)| + |α * (a (q + 1) / walkLILScale k - g t)| := abs_add_le _ _
        _ = (1 - α) * |a q / walkLILScale k - g t| + α * |a (q + 1) / walkLILScale k - g t| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith only [hα1]), abs_of_nonneg hα0]
    nlinarith only [hconv, ha0', ha1', hα0, hα1, hε₀_pos, hε₀_le]

private theorem listPrefixSumsAcc_getD_st (acc : ℕ) (xs : List ℕ) (i : ℕ) (hi : i < xs.length) :
    (listPrefixSumsAcc acc xs).getD i 0 = acc + (xs.take (i + 1)).sum := by
  induction xs generalizing acc i with
  | nil => simp at hi
  | cons x xs ih =>
      cases i with
      | zero => simp [listPrefixSumsAcc]
      | succ i =>
          simp only [listPrefixSumsAcc, List.getD_cons_succ, List.take_succ_cons, List.sum_cons]
          rw [ih (acc + x) i (by simpa using hi)]; omega

private theorem listPrefixSums_getD_eq_take_sum_st (xs : List ℕ) (i : ℕ) (hi : i < xs.length) :
    (listPrefixSums xs).getD i 0 = (xs.take (i + 1)).sum := by
  simpa [listPrefixSums] using listPrefixSumsAcc_getD_st 0 xs i hi

private theorem donskerIncrements_len_st {K : ℕ} (t : Fin K → ℝ) (Y : ℕ) :
    (donskerIncrements t Y).length = K := by
  simp [donskerIncrements]

private theorem donskerIncrements_getD_st {K : ℕ} (t : Fin K → ℝ) (Y : ℕ) (j : ℕ) (hj : j < K) :
    (donskerIncrements t Y).getD j 0 =
      if j = 0 then ⌊t ⟨0, by omega⟩ * Real.log (Y : ℝ)⌋₊
      else ⌊t ⟨j, hj⟩ * Real.log (Y : ℝ)⌋₊ - ⌊t ⟨j - 1, by omega⟩ * Real.log (Y : ℝ)⌋₊ := by
  have hj' : j < (donskerIncrements t Y).length := by rw [donskerIncrements_len_st]; exact hj
  rw [list_getD_eq_getElem_st _ _ _ hj']
  simp only [donskerIncrements, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
  by_cases h0 : j = 0
  · subst h0; simp
  · simp [h0]

private theorem donskerIncrements_take_sum_st {K : ℕ} (t : Fin K → ℝ) (hmono : StrictMono t)
    (Y : ℕ) (hlogY : 0 ≤ Real.log (Y : ℝ)) (j : ℕ) (hj : j ≤ K) :
    ((donskerIncrements t Y).take j).sum =
      if h : j = 0 then 0 else ⌊t ⟨j - 1, by omega⟩ * Real.log (Y : ℝ)⌋₊ := by
  induction j with
  | zero => simp
  | succ j ih =>
      have hjK : j < (donskerIncrements t Y).length := by rw [donskerIncrements_len_st]; omega
      rw [List.take_succ_eq_append_getElem hjK, List.sum_append, List.sum_singleton, ih (by omega)]
      have hget : (donskerIncrements t Y)[j] = (donskerIncrements t Y).getD j 0 :=
        (list_getD_eq_getElem_st _ _ _ hjK).symm
      rw [hget, donskerIncrements_getD_st t Y j (by omega)]
      by_cases h0 : j = 0
      · subst h0; simp
      · simp only [h0, ↓reduceDIte, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
        have hle : ⌊t ⟨j - 1, by omega⟩ * Real.log (Y : ℝ)⌋₊ ≤ ⌊t ⟨j, by omega⟩ * Real.log (Y : ℝ)⌋₊ :=
          Nat.floor_mono (mul_le_mul_of_nonneg_right
            (hmono.monotone (show (⟨j - 1, by omega⟩ : Fin K) ≤ ⟨j, by omega⟩ by change j - 1 ≤ j; omega)) hlogY)
        omega

private theorem exists_dyadic_shell_st {X K_sh N : ℕ} (hN_le : N ≤ X)
    (hN_gt : X / 2 ^ K_sh < N) (hodd : Odd N) :
    ∃ k_sh < K_sh, N ∈ dyadicOddMod3 (X / 2 ^ k_sh) 0 0 := by
  induction K_sh with
  | zero => simp at hN_gt; omega
  | succ m ih =>
      by_cases hgt : X / 2 ^ m < N
      · rcases ih hgt with ⟨k, hk, hmem⟩
        exact ⟨k, by omega, hmem⟩
      · refine ⟨m, by omega, ?_⟩
        unfold dyadicOddMod3
        have hdiv : (X / 2 ^ m) / 2 = X / 2 ^ (m + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
        simp only [Finset.mem_filter, Finset.mem_Ioc]
        exact ⟨⟨by omega, by omega⟩, hodd, Subsingleton.elim (α := ZMod 1) (N : ZMod 1) 0⟩

private theorem probOddIcc_or_le_add_st (X : ℕ) (P Q : ℕ → Prop) :
    probOddIcc X (fun N => P N ∨ Q N) ≤ probOddIcc X P + probOddIcc X Q := by
  unfold probOddIcc
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : (@Finset.filter ℕ (fun N => P N ∨ Q N) (fun a => Classical.propDecidable _) (oddIcc X)) ⊆
      (@Finset.filter ℕ P (fun a => Classical.propDecidable _) (oddIcc X)) ∪
      (@Finset.filter ℕ Q (fun a => Classical.propDecidable _) (oddIcc X)) := by
    intro N hN
    simp only [Finset.mem_filter, Finset.mem_union] at hN ⊢
    rcases hN with ⟨hNO, hP | hQ⟩
    · exact Or.inl ⟨hNO, hP⟩
    · exact Or.inr ⟨hNO, hQ⟩
  exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

/-- **Dyadic-shell multi-block energy bound for Piece B (`syr_pieceB_shell_energy_le_st`)**:
combines `tv_donsker_fin_dim`, `syrProcessLaw_gridEnergy_tail_st`, and `probOddIcc_shell_bad_le_st`. -/
private theorem syr_pieceB_shell_energy_le_st {K m_min X : ℕ} {c δ γ K_tv : ℝ}
    (hK1 : 1 ≤ K) (hm1 : 1 ≤ m_min) (hmK : m_min ≤ K) (hc0 : 0 < c) (hc4 : c < 4)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hγ : 0 < γ) (hKtv_pos : 0 < K_tv)
    (hX16 : 16 ≤ X)
    (htv_zero : ∀ {Y : ℕ}, 2 ≤ Y → ∀ E : List ℕ → Prop,
      |probDyadicOddMod3 Y 0 0
          (fun N => E ((List.finRange K).map (fun j =>
            (syracuseVals ⌊((((j.val + 1 : ℕ) : ℝ) / (K : ℝ)) * c) * Real.log (Y : ℝ)⌋₊ N).sum))) -
        syrProcessLaw (donskerIncrements (fun j : Fin K => (((j.val + 1 : ℕ) : ℝ) / (K : ℝ)) * c) Y)
          (fun incs => E (listPrefixSums incs))| ≤
        K_tv * (Real.log (Y : ℝ)) ^ (-((2 : ℕ) : ℝ)))
    (hL_2000 : 2000 ≤ Real.log (X : ℝ))
    (hL_poly : (1000000 * (K : ℝ) / (c * δ ^ 2)) ^ 2 ≤ Real.log (X : ℝ))
    (hL_tv : (16 * K_tv + 64) / (γ / 4) ≤ Real.log (X : ℝ))
    (hL_exp : (32 * ((K : ℝ) * (2 * (K : ℝ) + (2 * ((⌈24 * (K : ℝ) / δ⌉₊ + 2 : ℕ) : ℝ)) ^ K))) / γ ≤
      Real.log (Real.log (X : ℝ))) :
    let L : ℝ := Real.log (X : ℝ)
    let K_sh : ℕ := ⌊2 * Real.log L / Real.log 2⌋₊ + 1
    probOddIcc X (fun N =>
      N ≤ X / 2 ^ K_sh ∨
      ∃ k_sh < K_sh, N ∈ dyadicOddMod3 (X / 2 ^ k_sh) 0 0 ∧
        ∃ r ∈ Finset.Icc m_min K,
          let cp : ℕ → ℕ := fun j =>
            if j = 0 then 0 else ⌊((j : ℝ) / (K : ℝ)) * c * Real.log ((X / 2 ^ k_sh : ℕ) : ℝ)⌋₊
          1 + δ < gridEnergy r (fun j =>
            (2 * (cp j : ℝ) - ((syracuseVals (cp j) N).sum : ℝ)) / walkLILScale (cp r))) ≤ γ / 2 := by
  intro L K_sh
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hL_pos : 0 < L := by linarith only [hL_2000]
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith only [hL_2000])
  have hlogL_ge1 : 1 ≤ Real.log L := by
    have h1 : Real.exp 1 < L := by linarith only [Real.exp_one_lt_d9, hL_2000]
    have h2 := Real.log_lt_log (Real.exp_pos 1) h1; rw [Real.log_exp] at h2; linarith only [h2]
  have hlogL_le_rt : Real.log L ≤ Real.sqrt L := by
    have h1 := log_le_rpow_div_st (α := 1 / 4) (by norm_num) hL_pos
    have hrt4 : (4 : ℝ) ≤ L ^ (1 / 4 : ℝ) := by
      have h4 : (4 : ℝ) ^ (4 : ℕ) ≤ L := by norm_num; linarith only [hL_2000]
      have hp := Real.rpow_le_rpow (by norm_num) h4 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
    have hsq : L ^ (1 / 4 : ℝ) * L ^ (1 / 4 : ℝ) = Real.sqrt L := by
      rw [← Real.rpow_add hL_pos, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    have h4 : 4 * L ^ (1 / 4 : ℝ) ≤ Real.sqrt L := by nlinarith only [hrt4, hsq, Real.rpow_nonneg hL_pos.le (1 / 4 : ℝ)]
    linarith only [h1, h4, show L ^ (1 / 4 : ℝ) / (1 / 4) = 4 * L ^ (1 / 4 : ℝ) by ring]
  have hrtL_ge : 1000000 * (K : ℝ) / (c * δ ^ 2) ≤ Real.sqrt L := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1000000 * (K : ℝ) / (c * δ ^ 2))]
    exact Real.sqrt_le_sqrt hL_poly
  have h2Ksh_ge : L ^ 2 ≤ (2 : ℝ) ^ K_sh := by
    have hfl := Nat.lt_floor_add_one (2 * Real.log L / Real.log 2)
    have h1 : 2 * Real.log L / Real.log 2 ≤ (K_sh : ℝ) := by dsimp only [K_sh]; push_cast; linarith only [hfl]
    have h2 : 2 * Real.log L ≤ (K_sh : ℝ) * Real.log 2 := (div_le_iff₀ log_two_pos_st).mp h1
    calc L ^ 2 = Real.exp (2 * Real.log L) := by
            rw [show (2 : ℝ) * Real.log L = ((2 : ℕ) : ℝ) * Real.log L by norm_num, Real.exp_nat_mul, Real.exp_log hL_pos]
      _ ≤ Real.exp ((K_sh : ℝ) * Real.log 2) := Real.exp_le_exp.mpr h2
      _ = (2 : ℝ) ^ K_sh := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  let tgrid : Fin K → ℝ := fun j => (((j.val + 1 : ℕ) : ℝ) / (K : ℝ)) * c
  have ht_mono : StrictMono tgrid := fun i j hij => by
    dsimp only [tgrid]
    exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (Nat.cast_lt.mpr (by omega)) hK_pos) hc0
  set M_K : ℕ := ⌈24 * (K : ℝ) / δ⌉₊ + 2
  set C_en : ℝ := (K : ℝ) * (2 * (K : ℝ) + (2 * (M_K : ℝ)) ^ K)
  have hCen_pos : 0 < C_en := by positivity
  -- Single-shell bound: for every `k_sh < K_sh`, bad energy probability on shell `k_sh` is `≤ γ / 4`.
  have hshell : ∀ k_sh < K_sh,
      probDyadicOddMod3 (X / 2 ^ k_sh) 0 0 (fun N =>
        ∃ r ∈ Finset.Icc m_min K,
          let cp : ℕ → ℕ := fun j =>
            if j = 0 then 0 else ⌊((j : ℝ) / (K : ℝ)) * c * Real.log ((X / 2 ^ k_sh : ℕ) : ℝ)⌋₊
          1 + δ < gridEnergy r (fun j =>
            (2 * (cp j : ℝ) - ((syracuseVals (cp j) N).sum : ℝ)) / walkLILScale (cp r))) ≤ γ / 4 := by
    intro k_sh hk_sh
    set Y : ℕ := X / 2 ^ k_sh
    have h2k_le : (2 : ℝ) ^ k_sh ≤ L ^ 2 := by
      have hk_le : (k_sh : ℝ) ≤ 2 * Real.log L / Real.log 2 :=
        le_trans (Nat.cast_le.mpr (by dsimp only [K_sh] at hk_sh; omega))
          (Nat.floor_le (div_nonneg (by positivity) log_two_pos_st.le))
      have h1 : (k_sh : ℝ) * Real.log 2 ≤ 2 * Real.log L := (le_div_iff₀ log_two_pos_st).mp hk_le
      calc (2 : ℝ) ^ k_sh = Real.exp ((k_sh : ℝ) * Real.log 2) := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
        _ ≤ Real.exp (2 * Real.log L) := Real.exp_le_exp.mpr h1
        _ = L ^ 2 := by
            rw [show (2 : ℝ) * Real.log L = ((2 : ℕ) : ℝ) * Real.log L by norm_num, Real.exp_nat_mul, Real.exp_log hL_pos]
    have hX_ge_2L2 : 2 * L ^ 2 ≤ (X : ℝ) := by
      have hlog_bd : Real.log (2 * L ^ 2) ≤ L := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast
        have hrtL_le : Real.sqrt L ≤ L / 40 := by
          have : (40 : ℝ) ≤ Real.sqrt L := by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 40)]; exact Real.sqrt_le_sqrt (by norm_num; linarith only [hL_2000])
          nlinarith only [this, Real.sq_sqrt hL_pos.le]
        linarith only [Real.log_two_lt_d9, hlogL_le_rt, hrtL_le, hL_2000]
      have h1 := Real.exp_le_exp.mpr hlog_bd
      rwa [Real.exp_log (by positivity), Real.exp_log (Nat.cast_pos.mpr (by omega))] at h1
    have hY_ge : (X : ℝ) / (2 * (2 : ℝ) ^ k_sh) ≤ (Y : ℝ) := by
      have hdiv : (X : ℝ) / (2 : ℝ) ^ k_sh - 1 ≤ (Y : ℝ) := by
        have hnat : X < (Y + 1) * 2 ^ k_sh := by
          dsimp only [Y]; rw [add_mul, one_mul]; exact Nat.lt_div_mul_add (by positivity)
        have hR : (X : ℝ) < ((Y : ℝ) + 1) * (2 : ℝ) ^ k_sh := by exact_mod_cast hnat
        have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k_sh)).mpr hR
        linarith only [h2]
      have hge2 : 2 ≤ (X : ℝ) / (2 : ℝ) ^ k_sh := by
        rw [le_div_iff₀ (by positivity)]; nlinarith only [h2k_le, hX_ge_2L2]
      have hhalf : (X : ℝ) / (2 * (2 : ℝ) ^ k_sh) = ((X : ℝ) / (2 : ℝ) ^ k_sh) / 2 := by ring
      linarith only [hdiv, hge2, hhalf]
    have hY_pos : (0 : ℝ) < (Y : ℝ) := lt_of_lt_of_le (by positivity) hY_ge
    set L_Y : ℝ := Real.log (Y : ℝ)
    have hLY_ge_sub : L - 3 * Real.log L ≤ L_Y := by
      have h1 := Real.log_le_log (by positivity) hY_ge
      rw [Real.log_div (Nat.cast_ne_zero.mpr (by omega)) (by positivity),
          Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
      have hlog2k : (k_sh : ℝ) * Real.log 2 ≤ 2 * Real.log L := by
        have := Real.log_le_log (by positivity) h2k_le; rwa [Real.log_pow, Real.log_pow] at this
      have hlog2_le : Real.log 2 ≤ Real.log L := by linarith only [Real.log_two_lt_d9, hlogL_ge1]
      dsimp only [L_Y, L]; linarith only [h1, hlog2k, hlog2_le]
    have hLY_half : L / 2 ≤ L_Y := by
      have hrtL_le : Real.sqrt L ≤ L / 40 := by
        have : (40 : ℝ) ≤ Real.sqrt L := by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 40)]; exact Real.sqrt_le_sqrt (by norm_num; linarith only [hL_2000])
        nlinarith only [this, Real.sq_sqrt hL_pos.le]
      linarith only [hLY_ge_sub, hlogL_le_rt, hrtL_le, hL_2000]
    have hLY_le : L_Y ≤ L :=
      Real.log_le_log hY_pos (Nat.cast_le.mpr (Nat.div_le_self X _))
    have hY2 : 2 ≤ Y := by
      by_contra hlt; push Not at hlt
      have hY1 : (Y : ℝ) ≤ 1 := by exact_mod_cast (by omega : Y ≤ 1)
      have hlog0 : L_Y ≤ 0 := Real.log_nonpos hY_pos.le hY1
      linarith only [hLY_half, hL_2000, hlog0]
    set cp : ℕ → ℕ := fun j => if j = 0 then 0 else ⌊((j : ℝ) / (K : ℝ)) * c * L_Y⌋₊
    let valAt : List ℕ → ℕ → ℕ := fun ps j => if j = 0 then 0 else ps.getD (j - 1) 0
    let E_Y : List ℕ → Prop := fun ps =>
      ∃ r ∈ Finset.Icc m_min K,
        1 + δ < gridEnergy r (fun j => (2 * (cp j : ℝ) - (valAt ps j : ℝ)) / walkLILScale (cp r))
    have htv_Y := htv_zero hY2 E_Y
    have hprob_eq : probDyadicOddMod3 Y 0 0 (fun N =>
          ∃ r ∈ Finset.Icc m_min K,
            1 + δ < gridEnergy r (fun j => (2 * (cp j : ℝ) - ((syracuseVals (cp j) N).sum : ℝ)) / walkLILScale (cp r))) =
        probDyadicOddMod3 Y 0 0 (fun N =>
          E_Y ((List.finRange K).map (fun j => (syracuseVals ⌊tgrid j * L_Y⌋₊ N).sum))) := by
      congr 1; funext N; dsimp only [E_Y]; refine propext (exists_congr fun r => and_congr_right fun hr => ?_)
      have hrK : r ≤ K := (Finset.mem_Icc.mp hr).2
      have hval_eq : ∀ q ≤ r, (syracuseVals (cp q) N).sum =
          valAt ((List.finRange K).map (fun i => (syracuseVals ⌊tgrid i * L_Y⌋₊ N).sum)) q := by
        intro q hqr
        cases q with
        | zero => simp [cp, valAt, syracuseVals]
        | succ q =>
            have hqK : q < ((List.finRange K).map (fun i => (syracuseVals ⌊tgrid i * L_Y⌋₊ N).sum)).length := by
              simp; omega
            dsimp only [valAt, cp]
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            rw [list_getD_eq_getElem_st _ _ _ hqK, List.getElem_map, List.getElem_finRange]
            rfl
      have hge_eq : gridEnergy r (fun j => (2 * (cp j : ℝ) - ((syracuseVals (cp j) N).sum : ℝ)) / walkLILScale (cp r)) =
          gridEnergy r (fun j => (2 * (cp j : ℝ) -
            (valAt ((List.finRange K).map (fun i => (syracuseVals ⌊tgrid i * L_Y⌋₊ N).sum)) j : ℝ)) / walkLILScale (cp r)) := by
        unfold gridEnergy; congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjr : j < r := Finset.mem_range.mp hj
        dsimp only
        rw [hval_eq j (by omega), hval_eq (j + 1) (by omega)]
      rw [hge_eq]
    set ds := donskerIncrements tgrid Y
    have hds_len : ds.length = K := donskerIncrements_len_st tgrid Y
    have hds_take : ∀ j ≤ K, (ds.take j).sum = cp j := by
      intro j hj
      rw [donskerIncrements_take_sum_st tgrid ht_mono Y (by linarith only [hLY_half, hL_2000]) j hj]
      dsimp only [cp, tgrid]
      split_ifs with h0
      · rfl
      · congr 1; simp only [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]; rfl
    have hproc_eq : syrProcessLaw ds (fun incs => E_Y (listPrefixSums incs)) =
        syrProcessLaw ds (fun incs =>
          ∃ r ∈ Finset.Icc m_min K,
            1 + δ < gridEnergy r (fun j =>
              (2 * ((ds.take j).sum : ℝ) - ((incs.take j).sum : ℝ)) / walkLILScale ((ds.take r).sum))) := by
      refine syrProcessLaw_congr_len_st ds fun incs hlen => ?_
      dsimp only [E_Y]; refine exists_congr fun r => and_congr_right fun hr => ?_
      have hrK : r ≤ K := (Finset.mem_Icc.mp hr).2
      have hval_eq : ∀ q ≤ r, valAt (listPrefixSums incs) q = (incs.take q).sum := by
        intro q hqr
        cases q with
        | zero => simp [valAt]
        | succ q =>
            dsimp only [valAt]; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            exact listPrefixSums_getD_eq_take_sum_st incs q (by omega)
      have hge_eq : gridEnergy r (fun j => (2 * (cp j : ℝ) - (valAt (listPrefixSums incs) j : ℝ)) / walkLILScale (cp r)) =
          gridEnergy r (fun j => (2 * ((ds.take j).sum : ℝ) - ((incs.take j).sum : ℝ)) / walkLILScale ((ds.take r).sum)) := by
        unfold gridEnergy; congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjr : j < r := Finset.mem_range.mp hj
        dsimp only
        rw [hds_take r hrK, hds_take j (by omega), hds_take (j + 1) (by omega),
          hval_eq j (by omega), hval_eq (j + 1) (by omega)]
      rw [hge_eq]
    have hproc_le : syrProcessLaw ds (fun incs => E_Y (listPrefixSums incs)) ≤ 2 * C_en / Real.log L := by
      rw [hproc_eq]
      have hunion := syrProcessLaw_exists_le_sum_st ds (Finset.Icc m_min K) (fun r incs =>
        1 + δ < gridEnergy r (fun j =>
          (2 * ((ds.take j).sum : ℝ) - ((incs.take j).sum : ℝ)) / walkLILScale ((ds.take r).sum)))
      refine le_trans hunion ?_
      have hterm : ∀ r ∈ Finset.Icc m_min K,
          syrProcessLaw ds (fun incs =>
            1 + δ < gridEnergy r (fun j =>
              (2 * ((ds.take j).sum : ℝ) - ((incs.take j).sum : ℝ)) / walkLILScale ((ds.take r).sum))) ≤
            (4 * (K : ℝ) + 2 * (2 * (M_K : ℝ)) ^ K) / Real.log L := by
        intro r hr
        have hr1 : 1 ≤ r := le_trans hm1 (Finset.mem_Icc.mp hr).1
        have hrK : r ≤ K := (Finset.mem_Icc.mp hr).2
        have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
        set u_r : ℕ := (ds.take r).sum
        have hur_eq : u_r = ⌊((r : ℝ) / (K : ℝ)) * c * L_Y⌋₊ := by
          dsimp only [u_r]; rw [hds_take r hrK]; dsimp only [cp]; simp [show r ≠ 0 by omega]
        set A : ℝ := c * L_Y / (K : ℝ)
        have hA_ge : 500000 / δ ^ 2 * Real.sqrt L ≤ A := by
          have h1 : 1000000 * (K : ℝ) ≤ Real.sqrt L * (c * δ ^ 2) :=
            (div_le_iff₀ (by positivity)).mp hrtL_ge
          have h2 : 500000 * (K : ℝ) * Real.sqrt L ≤ c * δ ^ 2 * L_Y := by
            have h3 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg L)
            have h3' : 1000000 * (K : ℝ) * Real.sqrt L ≤ c * δ ^ 2 * L := by
              have hsq : Real.sqrt L * (Real.sqrt L * (c * δ ^ 2)) = c * δ ^ 2 * L := by
                rw [← mul_assoc, Real.mul_self_sqrt hL_pos.le]; ring
              linarith only [h3, hsq, show Real.sqrt L * (1000000 * (K : ℝ)) = 1000000 * (K : ℝ) * Real.sqrt L by ring]
            have hhalf := mul_le_mul_of_nonneg_left hLY_half (by positivity : (0 : ℝ) ≤ c * δ ^ 2)
            linarith only [h3', hhalf, show c * δ ^ 2 * (L / 2) = (c * δ ^ 2 * L) / 2 by ring]
          dsimp only [A]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hK_pos]
          nlinarith only [h2]
        have hA_ge4 : 4 ≤ A := by
          have h1 : 1 ≤ Real.sqrt L := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hL_2000])
          have h2 : 500000 ≤ 500000 / δ ^ 2 := by
            rw [le_div_iff₀ (sq_pos_of_pos hδ0)]; nlinarith only [hδ0, hδ1]
          nlinarith only [hA_ge, h1, h2]
        have hur_lo_A : (r : ℝ) * A - 1 ≤ (u_r : ℝ) := by
          rw [hur_eq, show ((r : ℝ) / (K : ℝ)) * c * L_Y = (r : ℝ) * A by dsimp only [A]; ring]
          linarith only [Nat.lt_floor_add_one ((r : ℝ) * A)]
        have hur_hi_A : (u_r : ℝ) ≤ (r : ℝ) * A := by
          rw [hur_eq, show ((r : ℝ) / (K : ℝ)) * c * L_Y = (r : ℝ) * A by dsimp only [A]; ring]
          exact Nat.floor_le (by positivity)
        have hur_lo_half : (r : ℝ) * A / 2 ≤ (u_r : ℝ) := by
          have : (2 : ℝ) ≤ (r : ℝ) * A / 2 := by nlinarith only [hA_ge4, show (1 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr1]
          linarith only [hur_lo_A, this]
        have hur16 : 16 ≤ u_r := by
          have h1 : (16 : ℝ) ≤ (u_r : ℝ) := by
            have h2 : 16 ≤ 500000 / δ ^ 2 * Real.sqrt L / 2 := by
              have hrt : (1 : ℝ) ≤ Real.sqrt L := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hL_2000])
              have hd : 1 ≤ 1 / δ ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos hδ0)]; nlinarith only [hδ0, hδ1]
              nlinarith only [hrt, hd, show 500000 / δ ^ 2 = 500000 * (1 / δ ^ 2) by ring]
            have h3 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
            nlinarith only [hur_lo_half, hA_ge, h2, h3]
          exact Nat.cast_le.mp h1
        have hd_bounds : ∀ j : Fin r,
            (u_r : ℝ) / (2 * (r : ℝ)) ≤ (ds.getD j.val 0 : ℝ) ∧
            (ds.getD j.val 0 : ℝ) ≤ (u_r : ℝ) / (r : ℝ) + 2 := by
          intro j
          have hdj : (ds.getD j.val 0 : ℝ) = (cp (j.val + 1) : ℝ) - (cp j.val : ℝ) := by
            rw [donskerIncrements_getD_st tgrid Y j.val (lt_of_lt_of_le j.isLt hrK)]
            by_cases h0 : j.val = 0
            · simp only [h0, ↓reduceIte, cp, Nat.zero_add, Nat.one_ne_zero, Nat.cast_zero, sub_zero, tgrid]
              simp; rfl
            · simp only [h0, ↓reduceIte, cp, Nat.succ_ne_zero, tgrid]
              have hle : ⌊((((j.val - 1 + 1 : ℕ) : ℝ) / (K : ℝ)) * c) * L_Y⌋₊ ≤
                  ⌊((((j.val + 1 : ℕ) : ℝ) / (K : ℝ)) * c) * L_Y⌋₊ :=
                Nat.floor_mono (by
                  have h1 : (j.val - 1 + 1 : ℕ) ≤ j.val + 1 := by omega
                  have h2 : ((j.val - 1 + 1 : ℕ) : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) := Nat.cast_le.mpr h1
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h2 hK_pos.le) hc0.le)
                    (by linarith only [hLY_half, hL_2000]))
              rw [Nat.cast_sub hle, Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
          have hcp_lo : ∀ q : ℕ, (q : ℝ) * A - 1 ≤ (cp q : ℝ) := fun q => by
            dsimp only [cp]; split_ifs with hq
            · subst hq; simp
            · rw [show ((q : ℝ) / (K : ℝ)) * c * L_Y = (q : ℝ) * A by dsimp only [A]; ring]
              linarith only [Nat.lt_floor_add_one ((q : ℝ) * A)]
          have hcp_hi : ∀ q : ℕ, (cp q : ℝ) ≤ (q : ℝ) * A := fun q => by
            dsimp only [cp]; split_ifs with hq
            · subst hq; simp
            · rw [show ((q : ℝ) / (K : ℝ)) * c * L_Y = (q : ℝ) * A by dsimp only [A]; ring]
              exact Nat.floor_le (by positivity)
          have hdj_lo : A - 1 ≤ (ds.getD j.val 0 : ℝ) := by
            rw [hdj]; have h1 := hcp_lo (j.val + 1); have h2 := hcp_hi j.val; push_cast at h1; linarith only [h1, h2]
          have hdj_hi : (ds.getD j.val 0 : ℝ) ≤ A + 1 := by
            rw [hdj]; have h1 := hcp_hi (j.val + 1); have h2 := hcp_lo j.val; push_cast at h1; linarith only [h1, h2]
          have hur_div_hi : (u_r : ℝ) / (r : ℝ) ≤ A := (div_le_iff₀ hr_pos).mpr (by linarith only [hur_hi_A])
          have hur_div_lo : A - 1 / (r : ℝ) ≤ (u_r : ℝ) / (r : ℝ) := by
            rw [le_div_iff₀ hr_pos]; field_simp [hr_pos.ne']; linarith only [hur_lo_A]
          have h1r : 1 / (r : ℝ) ≤ 1 := (div_le_one hr_pos).mpr (by exact_mod_cast hr1)
          constructor
          · have hhalf : (u_r : ℝ) / (2 * (r : ℝ)) = ((u_r : ℝ) / (r : ℝ)) / 2 := by ring
            linarith only [hdj_lo, hur_div_hi, hA_ge4, hhalf]
          · linarith only [hdj_hi, hur_div_lo, h1r]
        have hur_le_4L : (u_r : ℝ) ≤ 4 * L := by
          have hrK_R : (r : ℝ) / (K : ℝ) ≤ 1 := (div_le_one hK_pos).mpr (Nat.cast_le.mpr hrK)
          have h1 : (r : ℝ) * A ≤ c * L := by
            dsimp only [A]; rw [show (r : ℝ) * (c * L_Y / (K : ℝ)) = ((r : ℝ) / (K : ℝ)) * (c * L_Y) by ring]
            exact le_trans (mul_le_of_le_one_left (by positivity) hrK_R) (mul_le_mul_of_nonneg_left hLY_le hc0.le)
          nlinarith only [hur_hi_A, h1, hc4, hL_pos]
        have hll_ur_le : Real.log (Real.log (u_r : ℝ)) ≤ Real.sqrt L := by
          have h1 : Real.log (u_r : ℝ) ≤ 2 * Real.log L := by
            have h4le : (4 : ℝ) ≤ L := by linarith only [hL_2000]
            have h2 := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hur_le_4L
            rw [Real.log_mul (by norm_num) hL_pos.ne'] at h2
            linarith only [h2, Real.log_le_log (by norm_num) h4le]
          have hlogur_pos : 0 < Real.log (u_r : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
          have h2 : Real.log (Real.log (u_r : ℝ)) ≤ Real.log (2 * Real.log L) :=
            Real.log_le_log hlogur_pos h1
          have h3 : Real.log (2 * Real.log L) ≤ 2 * Real.log L / 2 := by
            have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < Real.log L)
            rw [Real.log_mul (by norm_num) hlogL_pos.ne']
            linarith only [h, Real.log_two_lt_d9]
          linarith only [h2, h3, hlogL_le_rt]
        have hrm : 200000 * (r : ℝ) * Real.log (Real.log (u_r : ℝ)) / δ ^ 2 ≤ (u_r : ℝ) := by
          have h1 : 200000 * (r : ℝ) * Real.log (Real.log (u_r : ℝ)) / δ ^ 2 ≤ (r : ℝ) * (250000 / δ ^ 2 * Real.sqrt L) := by
            rw [div_le_iff₀ (sq_pos_of_pos hδ0)]
            have hrhs : (r : ℝ) * (250000 / δ ^ 2 * Real.sqrt L) * δ ^ 2 = 250000 * (r : ℝ) * Real.sqrt L := by
              field_simp [hδ0.ne']
            rw [hrhs]; nlinarith only [hll_ur_le, hr_pos, Real.sqrt_nonneg L]
          have hhalf : 250000 / δ ^ 2 * Real.sqrt L = (500000 / δ ^ 2 * Real.sqrt L) / 2 := by ring
          nlinarith only [h1, hA_ge, hur_lo_half, hr_pos, hhalf]
        have hr_big : 64 * (r : ℝ) / δ ≤ (u_r : ℝ) := by
          have h1 : 64 / δ ≤ 250000 / δ ^ 2 * Real.sqrt L := by
            have hrt : (1 : ℝ) ≤ Real.sqrt L := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hL_2000])
            have h2 : 64 / δ ≤ 64 / δ ^ 2 := by
              rw [div_le_div_iff₀ hδ0 (sq_pos_of_pos hδ0)]; nlinarith only [hδ0, hδ1]
            have h3 : 64 / δ ^ 2 ≤ 250000 / δ ^ 2 := by
              rw [div_le_div_iff₀ (sq_pos_of_pos hδ0) (sq_pos_of_pos hδ0)]; nlinarith only [sq_pos_of_pos hδ0]
            nlinarith only [h2, h3, hrt, show (0 : ℝ) < 250000 / δ ^ 2 by positivity]
          have hhalf : 250000 / δ ^ 2 * Real.sqrt L = (500000 / δ ^ 2 * Real.sqrt L) / 2 := by ring
          have h2 : 64 * (r : ℝ) / δ = (r : ℝ) * (64 / δ) := by ring
          rw [h2]; nlinarith only [h1, hA_ge, hur_lo_half, hr_pos, hhalf]
        have htail := syrProcessLaw_gridEnergy_tail_st hr1 hrK ds hds_len hδ0 hδ1 hur16 hd_bounds hrm hr_big
        have hur_ge_rtL : Real.sqrt L ≤ (u_r : ℝ) := by
          have h1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
          have h2 : 1 ≤ 250000 / δ ^ 2 := by
            rw [le_div_iff₀ (sq_pos_of_pos hδ0)]; nlinarith only [hδ0, hδ1]
          have hhalf : 250000 / δ ^ 2 * Real.sqrt L = (500000 / δ ^ 2 * Real.sqrt L) / 2 := by ring
          have h3 : Real.sqrt L ≤ 250000 / δ ^ 2 * Real.sqrt L := by nlinarith only [h2, Real.sqrt_nonneg L]
          nlinarith only [hur_lo_half, hA_ge, h1, h3, hhalf, Real.sqrt_nonneg L]
        have hlogur_ge : Real.log L / 2 ≤ Real.log (u_r : ℝ) := by
          have h1 := Real.log_le_log (Real.sqrt_pos.mpr hL_pos) hur_ge_rtL
          rwa [Real.log_sqrt hL_pos.le] at h1
        have hlogur_ge1 : 1 ≤ Real.log (u_r : ℝ) := by
          have h2 : (2 : ℝ) ≤ Real.log L := by
            have h : Real.exp 2 < L := by
              have he : Real.exp 1 < 3 := by linarith only [Real.exp_one_lt_d9]
              have hsq : Real.exp 2 < 9 := by rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith only [he, Real.exp_pos 1]
              linarith only [hsq, hL_2000]
            have := Real.log_lt_log (Real.exp_pos 2) h; rw [Real.log_exp] at this; linarith only [this]
          linarith only [hlogur_ge, h2]
        have hlogur_pos : 0 < Real.log (u_r : ℝ) := by linarith only [hlogur_ge1]
        have hexp_le : Real.exp (-(2 * Real.log (Real.log (u_r : ℝ)))) ≤ 2 / Real.log L := by
          have h1 : Real.exp (-(2 * Real.log (Real.log (u_r : ℝ)))) = (Real.log (u_r : ℝ)) ^ (-(2 : ℝ)) := by
            rw [Real.rpow_def_of_pos hlogur_pos]; congr 1; ring
          have h2 : (Real.log (u_r : ℝ)) ^ (-(2 : ℝ)) ≤ (Real.log (u_r : ℝ)) ^ (-(1 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hlogur_ge1 (by norm_num)
          rw [h1]; refine le_trans h2 ?_
          rw [Real.rpow_neg_one, inv_eq_one_div]
          have hinv := one_div_le_one_div_of_le (by positivity) hlogur_ge
          linarith only [hinv, show 1 / (Real.log L / 2) = 2 / Real.log L by ring]
        have hrpow_le : (Real.log (u_r : ℝ)) ^ (-(1 + δ / 4)) ≤ 2 / Real.log L := by
          have h1 : (Real.log (u_r : ℝ)) ^ (-(1 + δ / 4)) ≤ (Real.log (u_r : ℝ)) ^ (-(1 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hlogur_ge1 (by linarith only [hδ0])
          refine le_trans h1 ?_
          rw [Real.rpow_neg_one, inv_eq_one_div]
          have hinv := one_div_le_one_div_of_le (by positivity) hlogur_ge
          linarith only [hinv, show 1 / (Real.log L / 2) = 2 / Real.log L by ring]
        have hM_le : ((⌈24 * (r : ℝ) / δ⌉₊ + 2 : ℕ) : ℝ) ≤ (M_K : ℝ) := by
          have h1 : ⌈24 * (r : ℝ) / δ⌉₊ ≤ ⌈24 * (K : ℝ) / δ⌉₊ :=
            Nat.ceil_mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hrK) (by norm_num)) hδ0.le)
          dsimp only [M_K]; exact_mod_cast Nat.add_le_add_right h1 2
        have hpowM : (2 * ((⌈24 * (r : ℝ) / δ⌉₊ + 2 : ℕ) : ℝ)) ^ r ≤ (2 * (M_K : ℝ)) ^ K := by
          have h1 : (2 * ((⌈24 * (r : ℝ) / δ⌉₊ + 2 : ℕ) : ℝ)) ^ r ≤ (2 * (M_K : ℝ)) ^ r :=
            pow_le_pow_left₀ (by positivity) (by linarith only [hM_le]) r
          have h2 : (2 * (M_K : ℝ)) ^ r ≤ (2 * (M_K : ℝ)) ^ K :=
            pow_le_pow_right₀ (by dsimp only [M_K]; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) ⌈24 * (K : ℝ) / δ⌉₊]) hrK
          exact le_trans h1 h2
        have h1 : (r : ℝ) * (2 * Real.exp (-(2 * Real.log (Real.log (u_r : ℝ))))) ≤ 4 * (K : ℝ) / Real.log L := by
          have ha : (r : ℝ) * (2 * Real.exp (-(2 * Real.log (Real.log (u_r : ℝ))))) ≤ (K : ℝ) * (2 * (2 / Real.log L)) :=
            mul_le_mul (Nat.cast_le.mpr hrK) (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) (by positivity) hK_pos.le
          linarith only [ha, show (K : ℝ) * (2 * (2 / Real.log L)) = 4 * (K : ℝ) / Real.log L by ring]
        have h2 : (2 * ((⌈24 * (r : ℝ) / δ⌉₊ + 2 : ℕ) : ℝ)) ^ r * (Real.log (u_r : ℝ)) ^ (-(1 + δ / 4)) ≤
            2 * (2 * (M_K : ℝ)) ^ K / Real.log L := by
          have hb := mul_le_mul hpowM hrpow_le (by positivity) (by positivity)
          linarith only [hb, show (2 * (M_K : ℝ)) ^ K * (2 / Real.log L) = 2 * (2 * (M_K : ℝ)) ^ K / Real.log L by ring]
        dsimp only [u_r] at h1 h2
        linarith only [htail, h1, h2, show 4 * (K : ℝ) / Real.log L + 2 * (2 * (M_K : ℝ)) ^ K / Real.log L =
          (4 * (K : ℝ) + 2 * (2 * (M_K : ℝ)) ^ K) / Real.log L by ring]
      refine le_trans (Finset.sum_le_sum hterm) ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_le : ((Finset.Icc m_min K).card : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast (show (Finset.Icc m_min K).card ≤ K by rw [Nat.card_Icc]; omega)
      have h1 := mul_le_mul_of_nonneg_right hcard_le (by positivity : (0 : ℝ) ≤ (4 * (K : ℝ) + 2 * (2 * (M_K : ℝ)) ^ K) / Real.log L)
      linarith only [h1, show (K : ℝ) * ((4 * (K : ℝ) + 2 * (2 * (M_K : ℝ)) ^ K) / Real.log L) = 2 * C_en / Real.log L by dsimp only [C_en]; ring]
    have htv_err : K_tv * L_Y ^ (-((2 : ℕ) : ℝ)) ≤ 4 * K_tv / L := by
      have h1 : L_Y ^ (-((2 : ℕ) : ℝ)) = 1 / L_Y ^ 2 := by
        rw [Real.rpow_neg (by linarith only [hLY_half, hL_2000]), Real.rpow_natCast, inv_eq_one_div]
      rw [h1]
      have hsq : L ^ 2 / 4 ≤ L_Y ^ 2 := by nlinarith only [hLY_half, hL_pos]
      have h2 : 1 / L_Y ^ 2 ≤ 4 / L ^ 2 := by
        have h3 := one_div_le_one_div_of_le (by positivity) hsq
        linarith only [h3, show 1 / (L ^ 2 / 4) = 4 / L ^ 2 by ring]
      have h3 : 4 / L ^ 2 ≤ 4 / L := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hL_pos) hL_pos]; nlinarith only [hL_2000]
      have h4 := mul_le_mul_of_nonneg_left (le_trans h2 h3) hKtv_pos.le
      linarith only [h4, show K_tv * (4 / L) = 4 * K_tv / L by ring]
    have h1 : 2 * C_en / Real.log L ≤ γ / 8 := by
      rw [div_le_iff₀ hlogL_pos]
      have h2 := (div_le_iff₀ hγ).mp hL_exp
      dsimp only [C_en, M_K, L] at h2 hCen_pos ⊢; linarith only [h2, hCen_pos]
    have h2 : 4 * K_tv / L ≤ γ / 8 := by
      rw [div_le_iff₀ hL_pos]
      have h3 := (div_le_iff₀ (by positivity : (0 : ℝ) < γ / 4)).mp hL_tv
      dsimp only [L] at h3 ⊢; linarith only [h3, hKtv_pos, hγ]
    rw [hprob_eq]
    have hle_tv := (abs_le.mp htv_Y).2
    linarith only [hle_tv, hproc_le, htv_err, h1, h2]
  have hsh_tot := probOddIcc_shell_bad_le_st (by omega : 1 ≤ X) (by positivity : (0 : ℝ) ≤ γ / 4)
    (fun k_sh N => ∃ r ∈ Finset.Icc m_min K,
      let cp : ℕ → ℕ := fun j =>
        if j = 0 then 0 else ⌊((j : ℝ) / (K : ℝ)) * c * Real.log ((X / 2 ^ k_sh : ℕ) : ℝ)⌋₊
      1 + δ < gridEnergy r (fun j =>
        (2 * (cp j : ℝ) - ((syracuseVals (cp j) N).sum : ℝ)) / walkLILScale (cp r))) hshell
  have htail_le : ((oddIcc (X / 2 ^ K_sh)).card : ℝ) / ((oddIcc X).card : ℝ) ≤ γ / 4 := by
    rw [oddIcc_card_eq, oddIcc_card_eq]
    have hnum_le : (((X / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ) ≤ (X : ℝ) / L ^ 2 + 1 := by
      have h1 : (X / 2 ^ K_sh + 1) / 2 ≤ X / 2 ^ K_sh + 1 := Nat.div_le_self _ 2
      have h2 : ((X / 2 ^ K_sh : ℕ) : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ K_sh := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self X (2 ^ K_sh)
      have h3 : (X : ℝ) / (2 : ℝ) ^ K_sh ≤ (X : ℝ) / L ^ 2 :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg X) (sq_pos_of_pos hL_pos) h2Ksh_ge
      have h1R : (((X / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ) ≤ ((X / 2 ^ K_sh : ℕ) : ℝ) + 1 := by exact_mod_cast h1
      linarith only [h1R, h2, h3]
    have hden_ge : (X : ℝ) / 2 ≤ (((X + 1) / 2 : ℕ) : ℝ) := by
      have h1 : X ≤ 2 * ((X + 1) / 2) := by omega
      have h1R : (X : ℝ) ≤ 2 * (((X + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h1
      linarith only [h1R]
    have hden_pos : (0 : ℝ) < (((X + 1) / 2 : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hden_ge
    rw [div_le_iff₀ hden_pos]
    have hL_ge_X : L ≤ (X : ℝ) := by
      have h := Real.add_one_le_exp L; rw [Real.exp_log (Nat.cast_pos.mpr (by omega))] at h; linarith only [h]
    have h1 : (X : ℝ) / L ^ 2 + 1 ≤ (2 / L) * (X : ℝ) := by
      have ha : (X : ℝ) / L ^ 2 ≤ (X : ℝ) / L :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg X) hL_pos (by nlinarith only [hL_2000])
      have hb : (1 : ℝ) ≤ (X : ℝ) / L := (one_le_div hL_pos).mpr hL_ge_X
      linarith only [ha, hb, show (2 / L) * (X : ℝ) = 2 * ((X : ℝ) / L) by ring]
    have h2 : 4 / L ≤ γ / 4 := by
      rw [div_le_iff₀ hL_pos]
      have h3 := (div_le_iff₀ (by positivity : (0 : ℝ) < γ / 4)).mp hL_tv
      dsimp only [L] at h3 ⊢; linarith only [h3, hKtv_pos, hγ]
    have hfac : (2 / L) * (X : ℝ) = (4 / L) * ((X : ℝ) / 2) := by ring
    nlinarith only [hnum_le, hden_ge, h1, h2, hfac, show (0 : ℝ) < (X : ℝ) by positivity, hγ]
  linarith only [hsh_tot, htail_le]

/-- Deterministic bridge for Piece B: on any `N ∈ oddIcc X` avoiding `BadTight` and `BadShellEn`,
every `k ∈ Finset.Icc ⌊c₀ * L⌋₊ ⌊c * L⌋₊` has `g ∈ K_Strassen` within `ε` of the rescaled walk. -/
private theorem syr_pieceB_upper_det_bridge_st {c ε ε₀ δ c₀ θ_B : ℝ}
    {m_min K_ti K X : ℕ} (hc0 : 0 < c) (hc4 : c < 4)
    (hε₀_pos : 0 < ε₀) (hε₀_le1 : ε₀ ≤ 1) (hε₀_le : ε₀ ≤ ε)
    (hδ0 : 0 < δ) (hδ_eq : δ = ε₀ / 16) (hδ1 : δ ≤ 1)
    (hc₀_eq : c₀ = 1 / (6 * Real.log (2 : ℝ)))
    (hθB0 : 0 < θ_B) (hθB_eps : θ_B ≤ ε₀ / 64) (hθB_sq : θ_B ≤ ε₀ ^ 2 / 512)
    (hm_min1 : 1 ≤ m_min) (hm_min_ge : 40000 / ε₀ ^ 2 ≤ (m_min : ℝ))
    (hm_min_le_K : m_min ≤ K) (_hKti1 : 1 ≤ K_ti) (hK16 : 16 ≤ K) (hK_eq : K = 2 * K_ti)
    (hK_mmin : 8 * (m_min : ℝ) * (c / c₀) ≤ (K : ℝ))
    (hK_θ : 16 * c / (θ_B * c₀) ≤ (K : ℝ))
    (hX16 : 16 ≤ X)
    (hL_2000 : 2000 ≤ Real.log (X : ℝ))
    (hL_1 : 1000000 * (K : ℝ) / (c * δ ^ 2) ≤ Real.sqrt (Real.log (X : ℝ)))
    (hL_2 : 64 * (K : ℝ) / (θ_B * c) ≤ Real.sqrt (Real.log (X : ℝ)))
    (hL_3 : 64 * (K : ℝ) / c₀ ≤ Real.sqrt (Real.log (X : ℝ)))
    (hL_4 : 16 / c₀ ≤ Real.sqrt (Real.log (X : ℝ)))
    (hL_5 : 200000 / (ε₀ ^ 2 * c₀) ≤ Real.sqrt (Real.log (X : ℝ)))
    {N : ℕ} (hNO : N ∈ oddIcc X)
    (hnotTight : ¬ ∃ i j : ℕ, i ≤ ⌊c * Real.log (X : ℝ)⌋₊ ∧ j ≤ ⌊c * Real.log (X : ℝ)⌋₊ ∧
      Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ ⌊(c / (K_ti : ℝ)) * Real.log (X : ℝ)⌋₊ ∧
      (ε₀ / 64) * Real.sqrt (c₀ * Real.log (Real.log (Real.log (X : ℝ)))) ≤
        |(2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) / Real.sqrt (2 * Real.log (X : ℝ)) -
         (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) / Real.sqrt (2 * Real.log (X : ℝ))|)
    (hnotShell : ¬ (N ≤ X / 2 ^ (⌊2 * Real.log (Real.log (X : ℝ)) / Real.log 2⌋₊ + 1) ∨
      ∃ k_sh < ⌊2 * Real.log (Real.log (X : ℝ)) / Real.log 2⌋₊ + 1,
        N ∈ dyadicOddMod3 (X / 2 ^ k_sh) 0 0 ∧
        ∃ r ∈ Finset.Icc m_min K,
          let cp : ℕ → ℕ := fun j =>
            if j = 0 then 0 else ⌊((j : ℝ) / (K : ℝ)) * c * Real.log ((X / 2 ^ k_sh : ℕ) : ℝ)⌋₊
          1 + δ < gridEnergy r (fun j =>
            (2 * (cp j : ℝ) - ((syracuseVals (cp j) N).sum : ℝ)) / walkLILScale (cp r))))
    {k : ℕ} (hk_mem : k ∈ Finset.Icc ⌊(1 / 6 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊ ⌊c * Real.log (X : ℝ)⌋₊) :
    ∃ g : ℝ → ℝ, InStrassenBall g ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |seqLinInterp (fun j => 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) (t * (k : ℝ)) /
          walkLILScale k - g t| ≤ ε := by
  set L : ℝ := Real.log (X : ℝ)
  set K_sh : ℕ := ⌊2 * Real.log L / Real.log 2⌋₊ + 1
  set η_ti : ℝ := (ε₀ / 64) * Real.sqrt (c₀ * Real.log (Real.log L))
  have hc₀_pos : 0 < c₀ := by rw [hc₀_eq]; positivity
  have hK1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hm_min_pos : (0 : ℝ) < (m_min : ℝ) := Nat.cast_pos.mpr hm_min1
  have hL_pos : 0 < L := by linarith only [hL_2000]
  have hrtL_le_L : Real.sqrt L ≤ L := by
    have h1 : (1 : ℝ) ≤ Real.sqrt L := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hL_2000])
    nlinarith only [h1, Real.sq_sqrt hL_pos.le]
  have hlogL_ge4 : 4 ≤ Real.log L := by
    have h1 : Real.exp 4 < L := by
      have he : Real.exp 1 < 3 := by linarith only [Real.exp_one_lt_d9]
      have h4 : Real.exp 4 < 81 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        calc Real.exp 1 ^ 4 < 3 ^ 4 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by decide)
          _ = 81 := by norm_num
      linarith only [h4, hL_2000]
    have h2 := Real.log_lt_log (Real.exp_pos 4) h1; rw [Real.log_exp] at h2; exact h2.le
  have hlogL_pos : 0 < Real.log L := by linarith only [hlogL_ge4]
  have hll_ge_2log2 : 2 * Real.log 2 ≤ Real.log (Real.log L) := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hlogL_ge4
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow] at h1; push_cast at h1; exact h1
  have hlogL_le_rt : Real.log L ≤ Real.sqrt L := by
    have h1 := log_le_rpow_div_st (α := 1 / 4) (by norm_num) hL_pos
    have h4 : (4 : ℝ) ≤ L ^ (1 / 4 : ℝ) := by
      have hp := Real.rpow_le_rpow (by norm_num) (show (4 : ℝ) ^ (4 : ℕ) ≤ L by norm_num; linarith only [hL_2000])
        (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
    have hsq : L ^ (1 / 4 : ℝ) * L ^ (1 / 4 : ℝ) = Real.sqrt L := by
      rw [← Real.rpow_add hL_pos, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    have h4' : 4 * L ^ (1 / 4 : ℝ) ≤ Real.sqrt L := by nlinarith only [h4, hsq, Real.rpow_nonneg hL_pos.le (1 / 4 : ℝ)]
    linarith only [h1, h4', show L ^ (1 / 4 : ℝ) / (1 / 4) = 4 * L ^ (1 / 4 : ℝ) by ring]
  have hN_le : N ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hNO).1).2
  have hN_odd : Odd N := (Finset.mem_filter.mp hNO).2
  have hN_gt : X / 2 ^ K_sh < N := by
    have : ¬ (N ≤ X / 2 ^ K_sh) := fun h => hnotShell (Or.inl h)
    omega
  obtain ⟨k_sh, hk_sh, hN_sh⟩ := exists_dyadic_shell_st hN_le hN_gt hN_odd
  set Y : ℕ := X / 2 ^ k_sh
  set L_Y : ℝ := Real.log (Y : ℝ)
  have h2k_le : (2 : ℝ) ^ k_sh ≤ L ^ 2 := by
    have hk_le : (k_sh : ℝ) ≤ 2 * Real.log L / Real.log 2 :=
      le_trans (Nat.cast_le.mpr (by dsimp only [K_sh] at hk_sh; omega))
        (Nat.floor_le (div_nonneg (by positivity) log_two_pos_st.le))
    have h1 : (k_sh : ℝ) * Real.log 2 ≤ 2 * Real.log L := (le_div_iff₀ log_two_pos_st).mp hk_le
    calc (2 : ℝ) ^ k_sh = Real.exp ((k_sh : ℝ) * Real.log 2) := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      _ ≤ Real.exp (2 * Real.log L) := Real.exp_le_exp.mpr h1
      _ = L ^ 2 := by
          rw [show (2 : ℝ) * Real.log L = ((2 : ℕ) : ℝ) * Real.log L by norm_num, Real.exp_nat_mul, Real.exp_log hL_pos]
  have hY_ge : (X : ℝ) / (2 * (2 : ℝ) ^ k_sh) ≤ (Y : ℝ) := by
    have hX_ge : 2 * L ^ 2 ≤ (X : ℝ) := by
      have hlog_bd : Real.log (2 * L ^ 2) ≤ L := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast
        have hrtL_le : Real.sqrt L ≤ L / 40 := by
          have : (40 : ℝ) ≤ Real.sqrt L := by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 40)]; exact Real.sqrt_le_sqrt (by norm_num; linarith only [hL_2000])
          nlinarith only [this, Real.sq_sqrt hL_pos.le]
        linarith only [Real.log_two_lt_d9, hlogL_le_rt, hrtL_le, hL_2000]
      have h1 := Real.exp_le_exp.mpr hlog_bd
      rwa [Real.exp_log (by positivity), Real.exp_log (Nat.cast_pos.mpr (by omega))] at h1
    have hdiv : (X : ℝ) / (2 : ℝ) ^ k_sh - 1 ≤ (Y : ℝ) := by
      have hnat : X < (Y + 1) * 2 ^ k_sh := by
        dsimp only [Y]; rw [add_mul, one_mul]; exact Nat.lt_div_mul_add (by positivity)
      have hR : (X : ℝ) < ((Y : ℝ) + 1) * (2 : ℝ) ^ k_sh := by exact_mod_cast hnat
      linarith only [(div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k_sh)).mpr hR]
    have hge2 : 2 ≤ (X : ℝ) / (2 : ℝ) ^ k_sh := by
      rw [le_div_iff₀ (by positivity)]; nlinarith only [h2k_le, hX_ge]
    linarith only [hdiv, hge2, show (X : ℝ) / (2 * (2 : ℝ) ^ k_sh) = ((X : ℝ) / (2 : ℝ) ^ k_sh) / 2 by ring]
  have hY_pos : (0 : ℝ) < (Y : ℝ) := lt_of_lt_of_le (by positivity) hY_ge
  have hLY_ge_sub : L - 3 * Real.log L ≤ L_Y := by
    have h1 := Real.log_le_log (by positivity) hY_ge
    rw [Real.log_div (Nat.cast_ne_zero.mpr (by omega)) (by positivity),
        Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    have hlog2k : (k_sh : ℝ) * Real.log 2 ≤ 2 * Real.log L := by
      have := Real.log_le_log (by positivity) h2k_le; rwa [Real.log_pow, Real.log_pow] at this
    have hlog2_le : Real.log 2 ≤ Real.log L := by linarith only [Real.log_two_lt_d9, hlogL_ge4]
    dsimp only [L_Y, L]; linarith only [h1, hlog2k, hlog2_le]
  have hLY_half : L / 2 ≤ L_Y := by
    have hrtL_le : Real.sqrt L ≤ L / 40 := by
      have : (40 : ℝ) ≤ Real.sqrt L := by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 40)]; exact Real.sqrt_le_sqrt (by norm_num; linarith only [hL_2000])
      nlinarith only [this, Real.sq_sqrt hL_pos.le]
    linarith only [hLY_ge_sub, hlogL_le_rt, hrtL_le, hL_2000]
  have hLY_le : L_Y ≤ L := Real.log_le_log hY_pos (Nat.cast_le.mpr (Nat.div_le_self X _))
  set cp : ℕ → ℕ := fun j => if j = 0 then 0 else ⌊((j : ℝ) / (K : ℝ)) * c * L_Y⌋₊
  set A : ℝ := c * L_Y / (K : ℝ)
  have hcp_eq : ∀ j : ℕ, cp j = ⌊(j : ℝ) * A⌋₊ := fun j => by
    dsimp only [cp, A]; split_ifs with hj
    · subst hj; simp
    · congr 1; ring
  have hk_lo : c₀ * L / 2 ≤ (k : ℝ) := by
    have h1 : ⌊c₀ * L⌋₊ ≤ k := by
      have := (Finset.mem_Icc.mp hk_mem).1
      rwa [show (1 / 6 : ℝ) * L / Real.log 2 = c₀ * L by rw [hc₀_eq]; ring] at this
    have h2 : c₀ * L - 1 ≤ (k : ℝ) := by linarith only [Nat.lt_floor_add_one (c₀ * L), Nat.cast_le (α := ℝ).mpr h1]
    have h3 : 2 ≤ c₀ * L := by
      have := (div_le_iff₀ hc₀_pos).mp (le_trans hL_4 hrtL_le_L); linarith only [this]
    linarith only [h2, h3]
  have hk_hi : k ≤ ⌊c * L⌋₊ := (Finset.mem_Icc.mp hk_mem).2
  have hcp_mmin_le : cp m_min ≤ k := by
    have h1 : (cp m_min : ℝ) ≤ c₀ * L / 8 := by
      rw [hcp_eq]; refine le_trans (Nat.floor_le (by positivity)) ?_
      have h2 : (m_min : ℝ) * A ≤ (m_min : ℝ) * (c * L / (K : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLY_le hc0.le) hK_pos.le) hm_min_pos.le
      have h3 : 8 * (m_min : ℝ) * c ≤ (K : ℝ) * c₀ := by
        have := (div_le_iff₀ hc₀_pos).mp (show 8 * (m_min : ℝ) * c / c₀ ≤ (K : ℝ) by linarith only [hK_mmin, show 8 * (m_min : ℝ) * (c / c₀) = 8 * (m_min : ℝ) * c / c₀ by ring])
        linarith only [this]
      have h4 : (m_min : ℝ) * (c * L / (K : ℝ)) ≤ c₀ * L / 8 := by
        rw [mul_div_assoc', div_le_div_iff₀ hK_pos (by norm_num)]
        nlinarith only [h3, hL_pos]
      exact le_trans h2 h4
    exact Nat.cast_le.mp (le_trans h1 (by linarith only [hk_lo, show (0 : ℝ) < c₀ * L by positivity]))
  let S_k : Finset ℕ := (Finset.Icc m_min K).filter (fun r => cp r ≤ k)
  have hSk_ne : S_k.Nonempty := ⟨m_min, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hm_min_le_K⟩, hcp_mmin_le⟩⟩
  set r : ℕ := S_k.max' hSk_ne
  have hr_mem : r ∈ Finset.Icc m_min K := (Finset.mem_filter.mp (Finset.max'_mem S_k hSk_ne)).1
  have hr_mmin : m_min ≤ r := (Finset.mem_Icc.mp hr_mem).1
  have hrK : r ≤ K := (Finset.mem_Icc.mp hr_mem).2
  have hr1 : 1 ≤ r := le_trans hm_min1 hr_mmin
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hcpr_le_k : cp r ≤ k := (Finset.mem_filter.mp (Finset.max'_mem S_k hSk_ne)).2
  have hgap_step : (k : ℝ) - (cp r : ℝ) ≤ (c / (K : ℝ)) * L + 2 := by
    by_cases hr_lt : r < K
    · have hnot : ¬ (cp (r + 1) ≤ k) := fun h => by
        have hmem : r + 1 ∈ S_k := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h⟩
        have := Finset.le_max' S_k (r + 1) hmem; omega
      have hk_lt : (k : ℝ) ≤ (cp (r + 1) : ℝ) := Nat.cast_le.mpr (by omega)
      have h1 : (cp (r + 1) : ℝ) ≤ ((r : ℝ) + 1) * A := by
        rw [hcp_eq]; push_cast; exact Nat.floor_le (by positivity)
      have h2 : (r : ℝ) * A - 1 ≤ (cp r : ℝ) := by
        rw [hcp_eq]; linarith only [Nat.lt_floor_add_one ((r : ℝ) * A)]
      have hA_le : A ≤ (c / (K : ℝ)) * L := by
        dsimp only [A]; rw [show (c / (K : ℝ)) * L = c * L / (K : ℝ) by ring]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLY_le hc0.le) hK_pos.le
      linarith only [hk_lt, h1, h2, hA_le]
    · have hr_eq : r = K := by omega
      rw [hr_eq]
      have hk_cL : (k : ℝ) ≤ c * L := le_trans (Nat.cast_le.mpr hk_hi) (Nat.floor_le (by positivity))
      have hcpK_ge : c * L_Y - 1 ≤ (cp K : ℝ) := by
        rw [hcp_eq, show (K : ℝ) * A = c * L_Y by dsimp only [A]; field_simp [hK_pos.ne']]
        linarith only [Nat.lt_floor_add_one (c * L_Y)]
      have h3log : 3 * c * Real.log L ≤ (c / (K : ℝ)) * L := by
        have h1 : 3 * (K : ℝ) ≤ Real.sqrt L := by
          have hc₀_lt1 : c₀ ≤ 1 := by rw [hc₀_eq, div_le_one (by positivity)]; linarith only [Real.log_two_gt_d9]
          have hb : 64 * (K : ℝ) ≤ 64 * (K : ℝ) / c₀ := by rw [le_div_iff₀ hc₀_pos]; nlinarith only [hc₀_lt1, hK_pos]
          linarith only [hL_3, hb, hK_pos]
        have h2 : 3 * Real.log L ≤ L / (K : ℝ) := by
          rw [le_div_iff₀ hK_pos]
          have h3 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg L)
          rw [Real.mul_self_sqrt hL_pos.le] at h3
          nlinarith only [h3, hlogL_le_rt, hK_pos]
        have h3 := mul_le_mul_of_nonneg_left h2 hc0.le
        linarith only [h3, show c * (L / (K : ℝ)) = (c / (K : ℝ)) * L by ring]
      nlinarith only [hk_cL, hcpK_ge, hLY_ge_sub, h3log, hc0]
  have hcpr_ge_quarter : c₀ * L / 4 ≤ (cp r : ℝ) := by
    have h1 : (c / (K : ℝ)) * L ≤ θ_B * c₀ * L / 16 := by
      have ha := (div_le_iff₀ (by positivity : 0 < θ_B * c₀)).mp hK_θ
      have hb := mul_le_mul_of_nonneg_right ha hL_pos.le
      rw [div_mul_eq_mul_div, div_le_iff₀ hK_pos]; nlinarith only [hb]
    have h2 : 2 ≤ c₀ * L / 8 := by
      have hb := (div_le_iff₀ hc₀_pos).mp (le_trans hL_4 hrtL_le_L); linarith only [hb]
    have hθ1 : θ_B ≤ 1 := le_trans hθB_eps (by linarith only [hε₀_le1])
    nlinarith only [hk_lo, hgap_step, h1, h2, hθ1, hc₀_pos, hL_pos]
  have hcpr100 : 100 ≤ cp r := by
    have h1 : (100 : ℝ) ≤ c₀ * L / 4 := by
      have hc₀_ge : (1 / 5 : ℝ) ≤ c₀ := by
        rw [hc₀_eq, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith only [Real.log_two_lt_d9]
      nlinarith only [hc₀_ge, hL_2000]
    exact Nat.cast_le.mp (le_trans h1 hcpr_ge_quarter)
  have hscale_ge : Real.sqrt (2 * L) * η_ti ≤ (ε₀ / 32) * walkLILScale (cp r) := by
    have hcpr_ge_rtL : Real.sqrt L ≤ (cp r : ℝ) := by
      have hb := (div_le_iff₀ hc₀_pos).mp hL_4
      have hc := mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg L)
      rw [show Real.sqrt L * c₀ * Real.sqrt L = c₀ * (Real.sqrt L * Real.sqrt L) by ring,
        Real.mul_self_sqrt hL_pos.le] at hc
      nlinarith only [hc, hcpr_ge_quarter, Real.sqrt_nonneg L]
    have hlog_cpr : Real.log L / 2 ≤ Real.log (cp r : ℝ) := by
      have h1 := Real.log_le_log (Real.sqrt_pos.mpr hL_pos) hcpr_ge_rtL
      rwa [Real.log_sqrt hL_pos.le] at h1
    have hll_cpr : Real.log (Real.log L) / 2 ≤ Real.log (Real.log (cp r : ℝ)) := by
      have h1 := Real.log_le_log (by positivity) hlog_cpr
      rw [Real.log_div hlogL_pos.ne' (by norm_num)] at h1
      linarith only [h1, hll_ge_2log2]
    have hll_pos : 0 < Real.log (Real.log L) := by linarith only [hll_ge_2log2, log_two_pos_st]
    have hsq : (Real.sqrt (2 * L) * η_ti) ^ 2 ≤ ((ε₀ / 32) * walkLILScale (cp r)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), mul_pow]
      have hsc_sq : walkLILScale (cp r) ^ 2 = 4 * (cp r : ℝ) * Real.log (Real.log (cp r : ℝ)) := by
        unfold walkLILScale; exact Real.sq_sqrt (by have := log_log_pos_of_ge_16_st (by omega : 16 ≤ cp r); positivity)
      rw [hsc_sq]
      have hprod : c₀ * L * Real.log (Real.log L) / 2 ≤ 4 * (cp r : ℝ) * Real.log (Real.log (cp r : ℝ)) := by
        have ha : c₀ * L ≤ 4 * (cp r : ℝ) := by linarith only [hcpr_ge_quarter]
        have hb := mul_le_mul ha hll_cpr (by positivity) (by positivity)
        linarith only [hb]
      have hfac : 2 * L * ((ε₀ / 64) ^ 2 * (c₀ * Real.log (Real.log L))) =
          (ε₀ / 32) ^ 2 * (c₀ * L * Real.log (Real.log L) / 2) := by ring
      rw [hfac]; exact mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
    have hnn1 : 0 ≤ Real.sqrt (2 * L) * η_ti := by positivity
    have hnn2 : 0 ≤ (ε₀ / 32) * walkLILScale (cp r) := mul_nonneg (by positivity) (walkLILScale_pos_st (by omega)).le
    nlinarith only [hsq, hnn1, hnn2]
  have hstep_tight : (c / (K : ℝ)) * L + 2 ≤ (⌊(c / (K_ti : ℝ)) * L⌋₊ : ℝ) := by
    have h1 : (c / (K_ti : ℝ)) * L - 1 ≤ (⌊(c / (K_ti : ℝ)) * L⌋₊ : ℝ) := by
      linarith only [Nat.lt_floor_add_one ((c / (K_ti : ℝ)) * L)]
    have h2 : (c / (K_ti : ℝ)) * L = 2 * ((c / (K : ℝ)) * L) := by
      have hKR : (K : ℝ) = 2 * (K_ti : ℝ) := by exact_mod_cast hK_eq
      rw [hKR]; ring
    have h3 : 3 ≤ (c / (K : ℝ)) * L := by
      have hb : 1000000 * (K : ℝ) ≤ L * (c * δ ^ 2) := (div_le_iff₀ (by positivity)).mp (le_trans hL_1 hrtL_le_L)
      have hδsq : δ ^ 2 ≤ 1 := by nlinarith only [hδ0, hδ1]
      have hc1' : 3 * (K : ℝ) ≤ c * L := by nlinarith only [hb, hδsq, hc0, hL_pos, hK_pos]
      rw [div_mul_eq_mul_div, le_div_iff₀ hK_pos]; linarith only [hc1']
    linarith only [h1, h2, h3]
  have hosc_gen : ∀ q₁ q₂ : ℕ, q₁ ≤ ⌊c * L⌋₊ → q₂ ≤ ⌊c * L⌋₊ →
      Int.natAbs ((q₁ : ℤ) - (q₂ : ℤ)) ≤ ⌊(c / (K_ti : ℝ)) * L⌋₊ →
      |(2 * (q₁ : ℝ) - ((syracuseVals q₁ N).sum : ℝ)) - (2 * (q₂ : ℝ) - ((syracuseVals q₂ N).sum : ℝ))| /
        walkLILScale (cp r) ≤ ε₀ / 32 := by
    intro q₁ q₂ hq1 hq2 hdiff
    have hlt : |(2 * (q₁ : ℝ) - ((syracuseVals q₁ N).sum : ℝ)) / Real.sqrt (2 * L) -
        (2 * (q₂ : ℝ) - ((syracuseVals q₂ N).sum : ℝ)) / Real.sqrt (2 * L)| < η_ti := by
      by_contra hge; push Not at hge
      exact hnotTight ⟨q₁, q₂, hq1, hq2, hdiff, hge⟩
    rw [← sub_div, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
      div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))] at hlt
    rw [div_le_iff₀ (walkLILScale_pos_st (by omega))]
    nlinarith only [hlt, hscale_ge]
  have hcp_grid : ∀ j ≤ r, |(cp j : ℝ) / (cp r : ℝ) - (j : ℝ) / (r : ℝ)| ≤ 1 / (cp r : ℝ) := by
    intro j hj
    have hcpr_pos : (0 : ℝ) < (cp r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hjr_le1 : (j : ℝ) / (r : ℝ) ≤ 1 := (div_le_one hr_pos).mpr (Nat.cast_le.mpr hj)
    have hj_lo : (j : ℝ) * A - 1 ≤ (cp j : ℝ) := by rw [hcp_eq]; linarith only [Nat.lt_floor_add_one ((j : ℝ) * A)]
    have hj_hi : (cp j : ℝ) ≤ (j : ℝ) * A := by rw [hcp_eq]; exact Nat.floor_le (by positivity)
    have hr_lo : (r : ℝ) * A - 1 ≤ (cp r : ℝ) := by rw [hcp_eq]; linarith only [Nat.lt_floor_add_one ((r : ℝ) * A)]
    have hr_hi : (cp r : ℝ) ≤ (r : ℝ) * A := by rw [hcp_eq]; exact Nat.floor_le (by positivity)
    rw [abs_le]; constructor
    · rw [show -(1 / (cp r : ℝ)) = (-1) / (cp r : ℝ) by ring, le_sub_iff_add_le,
        show (-1) / (cp r : ℝ) + (j : ℝ) / (r : ℝ) = ((j : ℝ) / (r : ℝ) * (cp r : ℝ) - 1) / (cp r : ℝ) by
          field_simp [hcpr_pos.ne', hr_pos.ne']; ring]
      refine div_le_div_of_nonneg_right ?_ hcpr_pos.le
      have h1 : (j : ℝ) / (r : ℝ) * (cp r : ℝ) ≤ (j : ℝ) * A := by
        have := mul_le_mul_of_nonneg_left hr_hi (by positivity : (0 : ℝ) ≤ (j : ℝ) / (r : ℝ))
        rwa [show (j : ℝ) / (r : ℝ) * ((r : ℝ) * A) = (j : ℝ) * A by field_simp [hr_pos.ne']] at this
      linarith only [h1, hj_lo]
    · rw [sub_le_iff_le_add,
        show 1 / (cp r : ℝ) + (j : ℝ) / (r : ℝ) = ((j : ℝ) / (r : ℝ) * (cp r : ℝ) + 1) / (cp r : ℝ) by
          field_simp [hcpr_pos.ne', hr_pos.ne']; ring]
      refine div_le_div_of_nonneg_right ?_ hcpr_pos.le
      have h1 : (j : ℝ) * A - (j : ℝ) / (r : ℝ) ≤ (j : ℝ) / (r : ℝ) * (cp r : ℝ) := by
        have := mul_le_mul_of_nonneg_left hr_lo (by positivity : (0 : ℝ) ≤ (j : ℝ) / (r : ℝ))
        rwa [mul_sub, mul_one, show (j : ℝ) / (r : ℝ) * ((r : ℝ) * A) = (j : ℝ) * A by field_simp [hr_pos.ne']] at this
      linarith only [h1, hj_hi, hjr_le1]
  have hnot_en : gridEnergy r (fun j => (2 * (cp j : ℝ) - ((syracuseVals (cp j) N).sum : ℝ)) / walkLILScale (cp r)) ≤ 1 + δ := by
    by_contra hgt; push Not at hgt
    exact hnotShell (Or.inr ⟨k_sh, hk_sh, hN_sh, r, hr_mem, hgt⟩)
  have hcp_mono : ∀ j < r, cp j ≤ cp (j + 1) := fun j _ => by
    rw [hcp_eq, hcp_eq]; exact Nat.floor_mono (by push_cast; nlinarith only [show (0 : ℝ) ≤ A by positivity])
  have h2_rtr : 2 / Real.sqrt (r : ℝ) ≤ ε₀ / 32 := by
    have h1 : 40000 / ε₀ ^ 2 ≤ (r : ℝ) := le_trans hm_min_ge (Nat.cast_le.mpr hr_mmin)
    have h2 : 200 / ε₀ ≤ Real.sqrt (r : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 200 / ε₀)]
      exact Real.sqrt_le_sqrt (by rw [div_pow]; norm_num; exact h1)
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hr_pos)]
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ ε₀ / 32)
    linarith only [h3, show ε₀ / 32 * (200 / ε₀) = 200 / 32 by field_simp [hε₀_pos.ne']]
  have h2_rtcpr : 2 / Real.sqrt (cp r : ℝ) ≤ ε₀ / 32 := by
    have h1 : 40000 / ε₀ ^ 2 ≤ (cp r : ℝ) := by
      have hb : 200000 / ε₀ ^ 2 ≤ c₀ * L := by
        have := (div_le_iff₀ (by positivity : 0 < ε₀ ^ 2 * c₀)).mp (le_trans hL_5 hrtL_le_L)
        rw [div_le_iff₀ (sq_pos_of_pos hε₀_pos)]; linarith only [this]
      have hfac : 40000 / ε₀ ^ 2 = (200000 / ε₀ ^ 2) / 5 := by ring
      linarith only [hb, hcpr_ge_quarter, hfac, show (0 : ℝ) < 200000 / ε₀ ^ 2 by positivity]
    have h2 : 200 / ε₀ ≤ Real.sqrt (cp r : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 200 / ε₀)]
      exact Real.sqrt_le_sqrt (by rw [div_pow]; norm_num; exact h1)
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))]
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ ε₀ / 32)
    linarith only [h3, show ε₀ / 32 * (200 / ε₀) = 200 / 32 by field_simp [hε₀_pos.ne']]
  have hk_le_rho : (k : ℝ) ≤ (1 + 2 * θ_B) * (cp r : ℝ) := by
    have h1 : (c / (K : ℝ)) * L ≤ θ_B * c₀ * L / 16 := by
      have ha := (div_le_iff₀ (by positivity : 0 < θ_B * c₀)).mp hK_θ
      have hb := mul_le_mul_of_nonneg_right ha hL_pos.le
      rw [div_mul_eq_mul_div, div_le_iff₀ hK_pos]; nlinarith only [hb]
    have h2 : 2 ≤ θ_B * c₀ * L / 4 := by
      have hb : 8 ≤ θ_B * c₀ * L := by
        have h1' : 1024 ≤ θ_B * c * L := by
          have := (div_le_iff₀ (by positivity : 0 < θ_B * c)).mp (le_trans hL_2 hrtL_le_L)
          have hK16R : (16 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK16
          nlinarith only [this, hK16R]
        have hc₀_ge : (1 / 5 : ℝ) ≤ c₀ := by
          rw [hc₀_eq, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith only [Real.log_two_lt_d9]
        have hc_le : c ≤ 20 * c₀ := by linarith only [hc4, hc₀_ge]
        have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le hθB0.le) hL_pos.le
        linarith only [h1', hmul, show θ_B * (20 * c₀) * L = 20 * (θ_B * c₀ * L) by ring]
      linarith only [hb]
    nlinarith only [hgap_step, h1, h2, hcpr_ge_quarter, hθB0]
  have hnot_osc : ∀ j < r, ∀ q, cp j ≤ q → q ≤ cp (j + 1) →
      |(2 * (q : ℝ) - ((syracuseVals q N).sum : ℝ)) - (2 * (cp j : ℝ) - ((syracuseVals (cp j) N).sum : ℝ))| /
        walkLILScale (cp r) ≤ ε₀ / 32 := by
    intro j hj q hqlo hqhi
    have hcp_le_k : ∀ s ≤ r, cp s ≤ k := fun s hs => by
      refine le_trans ?_ hcpr_le_k
      rw [hcp_eq, hcp_eq]; exact Nat.floor_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity))
    have hdiff_le : Int.natAbs ((q : ℤ) - (cp j : ℤ)) ≤ ⌊(c / (K_ti : ℝ)) * L⌋₊ := by
      have hnat : Int.natAbs ((q : ℤ) - (cp j : ℤ)) = q - cp j := by omega
      rw [hnat]
      have h1 : ((q - cp j : ℕ) : ℝ) ≤ (c / (K : ℝ)) * L + 1 := by
        have ha : (q : ℝ) ≤ ((j : ℝ) + 1) * A :=
          le_trans (Nat.cast_le.mpr hqhi) (by rw [hcp_eq]; push_cast; exact Nat.floor_le (by positivity))
        have hb : (j : ℝ) * A - 1 ≤ (cp j : ℝ) := by rw [hcp_eq]; linarith only [Nat.lt_floor_add_one ((j : ℝ) * A)]
        have hc : A ≤ (c / (K : ℝ)) * L := by
          dsimp only [A]; rw [show (c / (K : ℝ)) * L = c * L / (K : ℝ) by ring]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLY_le hc0.le) hK_pos.le
        rw [Nat.cast_sub hqlo]; linarith only [ha, hb, hc]
      exact Nat.cast_le.mp (le_trans h1 (by linarith only [hstep_tight]))
    exact hosc_gen q (cp j) (le_trans hqhi (le_trans (hcp_le_k (j + 1) (by omega)) hk_hi))
      (le_trans (hcp_le_k j (by omega)) hk_hi) hdiff_le
  have hnot_ext : ∀ q, cp r ≤ q → q ≤ k →
      |(2 * (q : ℝ) - ((syracuseVals q N).sum : ℝ)) - (2 * (cp r : ℝ) - ((syracuseVals (cp r) N).sum : ℝ))| /
        walkLILScale (cp r) ≤ ε₀ / 32 := by
    intro q hqlo hqhi
    have hdiff_le : Int.natAbs ((q : ℤ) - (cp r : ℤ)) ≤ ⌊(c / (K_ti : ℝ)) * L⌋₊ := by
      have hnat : Int.natAbs ((q : ℤ) - (cp r : ℤ)) = q - cp r := by omega
      rw [hnat]
      have h1 : ((q - cp r : ℕ) : ℝ) ≤ (c / (K : ℝ)) * L + 2 := by
        rw [Nat.cast_sub hqlo]; linarith only [Nat.cast_le (α := ℝ).mpr hqhi, hgap_step]
      exact Nat.cast_le.mp (le_trans h1 hstep_tight)
    exact hosc_gen q (cp r) (le_trans hqhi hk_hi) (le_trans hcpr_le_k hk_hi) hdiff_le
  exact syr_pieceB_det_step_st (a := fun j => 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ))
    (by simp [syracuseVals]) cp rfl hcp_mono hcp_grid hε₀_pos hε₀_le1 hε₀_le hδ0 hδ_eq
    hθB0 hθB_eps hθB_sq hr1 hcpr100 hcpr_le_k h2_rtr h2_rtcpr hk_le_rho hnot_en hnot_osc hnot_ext

/-- **Piece B Upper Strassen Inclusion on `oddIcc X` (`[m_base, ⌊c log X⌋₊]`, `4.82×` Past Terras)**:
combining `collatz_donsker_tightness_walk`, `syr_pieceB_shell_energy_le_st`, and `syr_pieceB_upper_det_bridge_st`! -/
private theorem syr_pieceB_upper_odd_Icc_st {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1 / Real.log (4 / 3 : ℝ)) {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) :
    ∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ {X : ℕ}, X₀ ≤ X →
      probOddIcc X (fun N =>
        ∃ k ∈ Finset.Icc ⌊(1 / 6 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊ ⌊c * Real.log (X : ℝ)⌋₊,
          ¬ ∃ g : ℝ → ℝ, InStrassenBall g ∧
            ∀ t ∈ Set.Icc (0 : ℝ) 1,
              |seqLinInterp (fun j => 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) (t * (k : ℝ)) /
                walkLILScale k - g t| ≤ ε) ≤ γ := by
  have hc4 : c < 4 := by
    have hlog43 : (1 / 4 : ℝ) < Real.log (4 / 3 : ℝ) := by
      have h1 : Real.exp (1 / 4 : ℝ) < 4 / 3 := by
        have hsq : Real.exp (1 / 4 : ℝ) ^ (4 : ℕ) < (4 / 3 : ℝ) ^ (4 : ℕ) := by
          rw [← Real.exp_nat_mul]; norm_num; linarith only [Real.exp_one_lt_d9]
        by_contra hge; push Not at hge
        exact not_lt_of_ge (pow_le_pow_left₀ (by norm_num) hge 4) hsq
      have h2 := Real.log_lt_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
    have hinv : 1 / Real.log (4 / 3 : ℝ) < 4 := by
      rw [div_lt_iff₀ (by linarith only [hlog43])]; linarith only [hlog43]
    linarith only [hc1, hinv]
  obtain ⟨ε₀, hε₀_def⟩ : ∃ x : ℝ, x = min ε 1 := ⟨_, rfl⟩
  have hε₀_pos : 0 < ε₀ := hε₀_def ▸ lt_min hε one_pos
  have hε₀_le1 : ε₀ ≤ 1 := hε₀_def ▸ min_le_right ε 1
  have hε₀_le : ε₀ ≤ ε := hε₀_def ▸ min_le_left ε 1
  obtain ⟨δ, hδ_def⟩ : ∃ x : ℝ, x = ε₀ / 16 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ_def]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδ_def]; linarith only [hε₀_le1]
  obtain ⟨c₀, hc₀_def⟩ : ∃ x : ℝ, x = 1 / (6 * Real.log (2 : ℝ)) := ⟨_, rfl⟩
  have hc₀_pos : 0 < c₀ := by rw [hc₀_def]; positivity
  obtain ⟨m_min, hm_min_def⟩ : ∃ x : ℕ, x = ⌈40000 / ε₀ ^ 2⌉₊ + 16 := ⟨_, rfl⟩
  have hm_min1 : 1 ≤ m_min := by omega
  have hm_min_pos : (0 : ℝ) < (m_min : ℝ) := Nat.cast_pos.mpr hm_min1
  have hm_min_ge : 40000 / ε₀ ^ 2 ≤ (m_min : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by omega))
  obtain ⟨θ_B, hθB_def⟩ : ∃ x : ℝ, x = min (ε₀ / 64) (ε₀ ^ 2 / 512) := ⟨_, rfl⟩
  have hθB0 : 0 < θ_B := hθB_def ▸ lt_min (by positivity) (by positivity)
  have hθB_eps : θ_B ≤ ε₀ / 64 := hθB_def ▸ min_le_left _ _
  have hθB_sq : θ_B ≤ ε₀ ^ 2 / 512 := hθB_def ▸ min_le_right _ _
  obtain ⟨K_ti, hKti_def⟩ : ∃ x : ℕ, x = max (⌈25 * c * Real.log 2 / (1 - c * Real.log (4 / 3 : ℝ))⌉₊ + 2)
    (max (⌈10000000 * c / (ε₀ ^ 2 * c₀)⌉₊ + 16)
      (max (4 * m_min * (⌈c / c₀⌉₊ + 2) + 16) (⌈8 * c / (θ_B * c₀)⌉₊ + 16))) := ⟨_, rfl⟩
  obtain ⟨K, hK_def⟩ : ∃ x : ℕ, x = 2 * K_ti := ⟨_, rfl⟩
  have hKti16 : 16 ≤ K_ti := by rw [hKti_def]; omega
  have hKti1 : 1 ≤ K_ti := by omega
  have hK16 : 16 ≤ K := by omega
  have hK1 : 1 ≤ K := by omega
  have hm_min_le_K : m_min ≤ K := by
    have h1 : 4 * m_min * (⌈c / c₀⌉₊ + 2) + 16 ≤ K_ti := by
      rw [hKti_def]; exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have h2 : 1 ≤ ⌈c / c₀⌉₊ + 2 := by omega
    nlinarith only [h1, h2, hK_def]
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hKti_pos : (0 : ℝ) < (K_ti : ℝ) := Nat.cast_pos.mpr hKti1
  have hKti_tight : ⌈25 * c * Real.log 2 / (1 - c * Real.log (4 / 3 : ℝ))⌉₊ + 2 ≤ K_ti := by
    rw [hKti_def]; exact le_max_left _ _
  have hKti_exp : 10000000 * c / (ε₀ ^ 2 * c₀) ≤ (K_ti : ℝ) := by
    have h1 := Nat.le_ceil (10000000 * c / (ε₀ ^ 2 * c₀))
    have h2 : ⌈10000000 * c / (ε₀ ^ 2 * c₀)⌉₊ ≤ K_ti := by
      rw [hKti_def]; exact le_trans (by omega : _ ≤ ⌈10000000 * c / (ε₀ ^ 2 * c₀)⌉₊ + 16) (le_trans (le_max_left _ _) (le_max_right _ _))
    linarith only [h1, Nat.cast_le (α := ℝ).mpr h2]
  have hK_mmin : 8 * (m_min : ℝ) * (c / c₀) ≤ (K : ℝ) := by
    have h1 : c / c₀ ≤ ((⌈c / c₀⌉₊ + 2 : ℕ) : ℝ) := by
      have := Nat.le_ceil (c / c₀); push_cast; linarith only [this]
    have h2 : 4 * m_min * (⌈c / c₀⌉₊ + 2) ≤ K_ti := by
      rw [hKti_def]; exact le_trans (by omega : _ ≤ 4 * m_min * (⌈c / c₀⌉₊ + 2) + 16)
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have h2R : 8 * (m_min : ℝ) * ((⌈c / c₀⌉₊ + 2 : ℕ) : ℝ) ≤ (K : ℝ) := by
      have : 8 * m_min * (⌈c / c₀⌉₊ + 2) ≤ K := by linarith only [h2, hK_def]
      exact_mod_cast this
    nlinarith only [h1, h2R, hm_min_pos]
  have hK_θ : 16 * c / (θ_B * c₀) ≤ (K : ℝ) := by
    have h1 := Nat.le_ceil (8 * c / (θ_B * c₀))
    have h2 : ⌈8 * c / (θ_B * c₀)⌉₊ ≤ K_ti := by
      rw [hKti_def]; exact le_trans (by omega : _ ≤ ⌈8 * c / (θ_B * c₀)⌉₊ + 16)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have h2R : 2 * (⌈8 * c / (θ_B * c₀)⌉₊ : ℝ) ≤ (K : ℝ) := by
      have : 2 * ⌈8 * c / (θ_B * c₀)⌉₊ ≤ K := by omega
      exact_mod_cast this
    linarith only [h1, h2R, show 2 * (8 * c / (θ_B * c₀)) = 16 * c / (θ_B * c₀) by ring]
  let tgrid : Fin K → ℝ := fun j => (((j.val + 1 : ℕ) : ℝ) / (K : ℝ)) * c
  have ht_mono : StrictMono tgrid := fun i j hij => by
    dsimp only [tgrid]
    exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (Nat.cast_lt.mpr (by omega)) hK_pos) hc0
  have ht0 : 0 < tgrid ⟨0, hK1⟩ := by dsimp only [tgrid]; positivity
  have htlast : tgrid ⟨K - 1, by omega⟩ < 1 / Real.log (4 / 3 : ℝ) := by
    dsimp only [tgrid]
    have h1 : ((K - 1 + 1 : ℕ) : ℝ) / (K : ℝ) = 1 := by rw [Nat.sub_add_cancel hK1, div_self hK_pos.ne']
    rw [h1, one_mul]; exact hc1
  obtain ⟨C_ti, hCti_pos, htight⟩ := collatz_donsker_tightness_walk hc0 hc1 2 (by decide)
  obtain ⟨c_tv, K_tv, hctv_pos, hKtv_pos, htv⟩ := tv_donsker_fin_dim hK1 2 (by decide) tgrid ht_mono ht0 htlast
  obtain ⟨C_en, hCen_def⟩ : ∃ x : ℝ, x = (K : ℝ) * (2 * (K : ℝ) + (2 * ((⌈24 * (K : ℝ) / δ⌉₊ + 2 : ℕ) : ℝ)) ^ K) := ⟨_, rfl⟩
  have hCen_nonneg : 0 ≤ C_en := by rw [hCen_def]; positivity
  obtain ⟨P_big, hPbig_def⟩ : ∃ x : ℝ, x = 1000000 * (K : ℝ) / (c * δ ^ 2) + 64 * (K : ℝ) / (θ_B * c) +
    64 * (K : ℝ) / c₀ + 16 / c₀ + 200000 / (ε₀ ^ 2 * c₀) := ⟨_, rfl⟩
  have hPbig_pos : 0 < P_big := by rw [hPbig_def]; positivity
  obtain ⟨L₀, hL₀_def⟩ : ∃ x : ℝ, x = max (max 2000 ((12 * (K_ti : ℝ) + C_ti * (K_ti : ℝ) + 16 * K_tv + 64) / (γ / 4) + 16))
    (max (P_big ^ 4 + 16) (Real.exp ((48 * (K_ti : ℝ) + 32 * C_en) / γ + 16) + 16)) := ⟨_, rfl⟩
  set X₀ : ℕ := max 16 (⌈Real.exp L₀⌉₊ + 2)
  refine ⟨X₀, le_max_left _ _, fun {X} hX => ?_⟩
  have hX16 : 16 ≤ X := le_trans (le_max_left _ _) hX
  set L : ℝ := Real.log (X : ℝ)
  have hL_ge : L₀ ≤ L := by
    have h1 : Real.exp L₀ ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by have : ⌈Real.exp L₀⌉₊ + 2 ≤ X := le_trans (le_max_right _ _) hX; omega))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hL_2000 : 2000 ≤ L := by
    have h : 2000 ≤ L₀ := hL₀_def ▸ le_trans (le_max_left _ _) (le_max_left _ _)
    exact le_trans h hL_ge
  have hL_pos : 0 < L := by linarith only [hL_2000]
  have hL_lin : (12 * (K_ti : ℝ) + C_ti * (K_ti : ℝ) + 16 * K_tv + 64) / (γ / 4) ≤ L := by
    have h : (12 * (K_ti : ℝ) + C_ti * (K_ti : ℝ) + 16 * K_tv + 64) / (γ / 4) + 16 ≤ L₀ :=
      hL₀_def ▸ le_trans (le_max_right _ _) (le_max_left _ _)
    linarith only [h, hL_ge]
  have hL_p4 : P_big ^ 4 ≤ L := by
    have h : P_big ^ 4 + 16 ≤ L₀ := hL₀_def ▸ le_trans (le_max_left _ _) (le_max_right _ _)
    linarith only [h, hL_ge]
  have hL_exp_ge : (48 * (K_ti : ℝ) + 32 * C_en) / γ ≤ Real.log L := by
    have h1 : Real.exp ((48 * (K_ti : ℝ) + 32 * C_en) / γ + 16) ≤ L := by
      have h : Real.exp ((48 * (K_ti : ℝ) + 32 * C_en) / γ + 16) + 16 ≤ L₀ :=
        hL₀_def ▸ le_trans (le_max_right _ _) (le_max_right _ _)
      linarith only [h, hL_ge]
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rw [Real.log_exp] at h2; linarith only [h2]
  have hlogL_ge4 : 4 ≤ Real.log L := by
    have h1 : Real.exp 4 < L := by
      have he : Real.exp 1 < 3 := by linarith only [Real.exp_one_lt_d9]
      have h4 : Real.exp 4 < 81 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        calc Real.exp 1 ^ 4 < 3 ^ 4 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by decide)
          _ = 81 := by norm_num
      linarith only [h4, hL_2000]
    have h2 := Real.log_lt_log (Real.exp_pos 4) h1; rw [Real.log_exp] at h2; exact h2.le
  have hlogL_pos : 0 < Real.log L := by linarith only [hlogL_ge4]
  have hll_ge1 : 1 ≤ Real.log (Real.log L) := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hlogL_ge4
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow] at h1; push_cast at h1
    linarith only [h1, Real.log_two_gt_d9]
  have hL_rt4 : P_big ≤ L ^ (1 / 4 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hL_p4 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hPbig_pos.le,
      show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h
  have hL_rt2 : P_big ^ 2 ≤ Real.sqrt L := by
    have h := Real.sqrt_le_sqrt hL_p4
    rwa [show P_big ^ 4 = (P_big ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg P_big)] at h
  have hPbig_ge1 : 1 ≤ P_big := by
    have h1 : 1 ≤ 200000 / (ε₀ ^ 2 * c₀) := by
      have hc₀1 : c₀ ≤ 1 := by rw [hc₀_def, div_le_one (by positivity)]; linarith only [Real.log_two_gt_d9]
      rw [le_div_iff₀ (by positivity)]; nlinarith only [hε₀_pos, hε₀_le1, hc₀_pos, hc₀1]
    rw [hPbig_def]; linarith only [h1, show (0 : ℝ) < 1000000 * (K : ℝ) / (c * δ ^ 2) +
      64 * (K : ℝ) / (θ_B * c) + 64 * (K : ℝ) / c₀ + 16 / c₀ by positivity]
  have hL_rt : P_big ≤ Real.sqrt L := le_trans (by nlinarith only [hPbig_ge1]) hL_rt2
  have hrtL_le_L : Real.sqrt L ≤ L := by
    have h1 : (1 : ℝ) ≤ Real.sqrt L := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hL_2000])
    nlinarith only [h1, Real.sq_sqrt hL_pos.le]
  have hlogL_le_4rt4 : Real.log L ≤ 4 * L ^ (1 / 4 : ℝ) := by
    have h1 := log_le_rpow_div_st (α := 1 / 4) (by norm_num) hL_pos
    linarith only [h1, show L ^ (1 / 4 : ℝ) / (1 / 4) = 4 * L ^ (1 / 4 : ℝ) by ring]
  -- 1. Tightness bad event `BadTight` (`probOddIcc X BadTight ≤ γ / 2`):
  set η_ti : ℝ := (ε₀ / 64) * Real.sqrt (c₀ * Real.log (Real.log L))
  have hηti_pos : 0 < η_ti := by positivity
  let BadTight : ℕ → Prop := fun N =>
    ∃ i j : ℕ, i ≤ ⌊c * L⌋₊ ∧ j ≤ ⌊c * L⌋₊ ∧
      Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ ⌊(c / (K_ti : ℝ)) * L⌋₊ ∧
      η_ti ≤ |(2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) / Real.sqrt (2 * L) -
              (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) / Real.sqrt (2 * L)|
  have hBadTight_le : probOddIcc X BadTight ≤ γ / 2 := by
    have h1 := htight (by omega : 2 ≤ X) hKti_tight hηti_pos
    have hmin_ge : 2 * Real.log (Real.log L) ≤
        min (η_ti ^ 2 * (K_ti : ℝ) / (972 * c)) (η_ti * Real.sqrt L / 54) := by
      refine le_min ?_ ?_
      · dsimp only [η_ti]; rw [mul_pow, Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)]
        have hK' : 10000000 * c ≤ (K_ti : ℝ) * (ε₀ ^ 2 * c₀) := (div_le_iff₀ (by positivity)).mp hKti_exp
        have hmul := mul_le_mul_of_nonneg_right hK' (by linarith only [hll_ge1] : 0 ≤ Real.log (Real.log L))
        have hlhs : (ε₀ / 64) ^ 2 * (c₀ * Real.log (Real.log L)) * (K_ti : ℝ) =
            (K_ti : ℝ) * (ε₀ ^ 2 * c₀) * Real.log (Real.log L) / 4096 := by ring
        linarith only [hmul, hlhs, show (0 : ℝ) ≤ c * Real.log (Real.log L) by positivity]
      · dsimp only [η_ti]
        rw [Real.sqrt_mul hc₀_pos.le, le_div_iff₀ (by norm_num)]
        have hrt_ll1 : 1 ≤ Real.sqrt (Real.log (Real.log L)) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hll_ge1
        have hll_le_4rt4 : Real.log (Real.log L) ≤ 4 * L ^ (1 / 4 : ℝ) :=
          le_trans (by linarith only [Real.log_le_sub_one_of_pos hlogL_pos]) hlogL_le_4rt4
        have hcoef : 432 * 64 / (ε₀ * Real.sqrt c₀) ≤ L ^ (1 / 4 : ℝ) := by
          have hc₀_lt1 : c₀ ≤ 1 := by rw [hc₀_def, div_le_one (by positivity)]; linarith only [Real.log_two_gt_d9]
          have hrtc₀ : c₀ ≤ Real.sqrt c₀ := by
            calc c₀ = Real.sqrt (c₀ ^ 2) := (Real.sqrt_sq hc₀_pos.le).symm
              _ ≤ Real.sqrt c₀ := Real.sqrt_le_sqrt (by nlinarith only [hc₀_pos, hc₀_lt1])
          have hden : ε₀ ^ 2 * c₀ ≤ ε₀ * Real.sqrt c₀ :=
            mul_le_mul (by nlinarith only [hε₀_pos, hε₀_le1]) hrtc₀ hc₀_pos.le hε₀_pos.le
          have hinv := one_div_le_one_div_of_le (by positivity) hden
          have h2 : 432 * 64 / (ε₀ * Real.sqrt c₀) ≤ 200000 / (ε₀ ^ 2 * c₀) := by
            calc 432 * 64 / (ε₀ * Real.sqrt c₀) = (432 * 64) * (1 / (ε₀ * Real.sqrt c₀)) := by ring
              _ ≤ 200000 * (1 / (ε₀ ^ 2 * c₀)) := mul_le_mul (by norm_num) hinv (by positivity) (by norm_num)
              _ = 200000 / (ε₀ ^ 2 * c₀) := by ring
          have h3 : 200000 / (ε₀ ^ 2 * c₀) ≤ P_big := by
            rw [hPbig_def]; linarith only [show (0 : ℝ) < 1000000 * (K : ℝ) / (c * δ ^ 2) +
              64 * (K : ℝ) / (θ_B * c) + 64 * (K : ℝ) / c₀ + 16 / c₀ by positivity]
          exact le_trans (le_trans h2 h3) hL_rt4
        have hsq4 : L ^ (1 / 4 : ℝ) * L ^ (1 / 4 : ℝ) = Real.sqrt L := by
          rw [← Real.rpow_add hL_pos, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
        have hmul1 : 432 * 64 * L ^ (1 / 4 : ℝ) ≤ (ε₀ * Real.sqrt c₀) * Real.sqrt L := by
          have ha := (div_le_iff₀ (by positivity : 0 < ε₀ * Real.sqrt c₀)).mp hcoef
          have hb := mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hL_pos.le (1 / 4 : ℝ))
          rw [show L ^ (1 / 4 : ℝ) * (ε₀ * Real.sqrt c₀) * L ^ (1 / 4 : ℝ) =
            (ε₀ * Real.sqrt c₀) * (L ^ (1 / 4 : ℝ) * L ^ (1 / 4 : ℝ)) by ring, hsq4] at hb
          exact hb
        have hmul2 : 108 * Real.log (Real.log L) ≤ (ε₀ / 64 * Real.sqrt c₀) * Real.sqrt L := by
          linarith only [hll_le_4rt4, hmul1]
        have hmul3 : (ε₀ / 64 * Real.sqrt c₀) * Real.sqrt L ≤
            ε₀ / 64 * (Real.sqrt c₀ * Real.sqrt (Real.log (Real.log L))) * Real.sqrt L := by
          nlinarith only [hrt_ll1, show (0 : ℝ) < ε₀ / 64 * Real.sqrt c₀ * Real.sqrt L by positivity]
        linarith only [hmul2, hmul3]
    have hexp_le : 12 * (K_ti : ℝ) * Real.exp (-min (η_ti ^ 2 * (K_ti : ℝ) / (972 * c)) (η_ti * Real.sqrt L / 54)) ≤ γ / 4 := by
      have ha : Real.exp (-min (η_ti ^ 2 * (K_ti : ℝ) / (972 * c)) (η_ti * Real.sqrt L / 54)) ≤
          Real.exp (-(2 * Real.log (Real.log L))) := Real.exp_le_exp.mpr (neg_le_neg hmin_ge)
      have hb : Real.exp (-(2 * Real.log (Real.log L))) ≤ 1 / Real.log L := by
        rw [show -(2 * Real.log (Real.log L)) = Real.log (Real.log L) * (-(2 : ℝ)) by ring,
          ← Real.rpow_def_of_pos hlogL_pos]
        exact le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogL_ge4]) (show (-(2 : ℝ)) ≤ -(1 : ℝ) by norm_num))
          (by rw [Real.rpow_neg_one, inv_eq_one_div])
      have hc : 12 * (K_ti : ℝ) / Real.log L ≤ γ / 4 := by
        rw [div_le_iff₀ hlogL_pos]
        have h2 := (div_le_iff₀ hγ).mp hL_exp_ge
        linarith only [h2, hCen_nonneg]
      have hd := mul_le_mul_of_nonneg_left (le_trans ha hb) (by positivity : (0 : ℝ) ≤ 12 * (K_ti : ℝ))
      linarith only [hd, hc, show 12 * (K_ti : ℝ) * (1 / Real.log L) = 12 * (K_ti : ℝ) / Real.log L by ring]
    have hpoly_le : C_ti * (K_ti : ℝ) * L ^ (-((2 : ℕ) : ℝ)) ≤ γ / 4 := by
      have h2 : L ^ (-((2 : ℕ) : ℝ)) ≤ 1 / L := by
        exact le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_2000]) (show (-((2 : ℕ) : ℝ)) ≤ -(1 : ℝ) by norm_num))
          (by rw [Real.rpow_neg_one, inv_eq_one_div])
      have h3 : C_ti * (K_ti : ℝ) / L ≤ γ / 4 := by
        rw [div_le_iff₀ hL_pos]
        have hlo' := (div_le_iff₀ (by positivity : (0 : ℝ) < γ / 4)).mp hL_lin
        linarith only [hlo', hKti_pos, hKtv_pos]
      have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ C_ti * (K_ti : ℝ))
      linarith only [h4, h3, show C_ti * (K_ti : ℝ) * (1 / L) = C_ti * (K_ti : ℝ) / L by ring]
    linarith only [h1, hexp_le, hpoly_le]
  -- 2. Dyadic-shell multi-block energy bad event `BadShellEn` (`probOddIcc X BadShellEn ≤ γ / 2`):
  set K_sh : ℕ := ⌊2 * Real.log L / Real.log 2⌋₊ + 1
  let BadShellEn : ℕ → Prop := fun N =>
    N ≤ X / 2 ^ K_sh ∨
    ∃ k_sh < K_sh, N ∈ dyadicOddMod3 (X / 2 ^ k_sh) 0 0 ∧
      ∃ r ∈ Finset.Icc m_min K,
        let cp : ℕ → ℕ := fun j =>
          if j = 0 then 0 else ⌊((j : ℝ) / (K : ℝ)) * c * Real.log ((X / 2 ^ k_sh : ℕ) : ℝ)⌋₊
        1 + δ < gridEnergy r (fun j =>
          (2 * (cp j : ℝ) - ((syracuseVals (cp j) N).sum : ℝ)) / walkLILScale (cp r))
  have hBadShell_le : probOddIcc X BadShellEn ≤ γ / 2 := by
    have hL_poly_en : (1000000 * (K : ℝ) / (c * δ ^ 2)) ^ 2 ≤ L := by
      have h1 : 1000000 * (K : ℝ) / (c * δ ^ 2) ≤ P_big := by
        rw [hPbig_def]; linarith only [show (0 : ℝ) < 64 * (K : ℝ) / (θ_B * c) +
          64 * (K : ℝ) / c₀ + 16 / c₀ + 200000 / (ε₀ ^ 2 * c₀) by positivity]
      exact le_trans (pow_le_pow_left₀ (by positivity) h1 2) (le_trans hL_rt2 hrtL_le_L)
    have hL_tv_en : (16 * K_tv + 64) / (γ / 4) ≤ L := by
      have hsub : (16 * K_tv + 64) / (γ / 4) ≤ (12 * (K_ti : ℝ) + C_ti * (K_ti : ℝ) + 16 * K_tv + 64) / (γ / 4) :=
        div_le_div_of_nonneg_right (by linarith only [show (0 : ℝ) ≤ 12 * (K_ti : ℝ) + C_ti * (K_ti : ℝ) by positivity])
          (by positivity)
      exact le_trans hsub hL_lin
    have hL_exp_en : (32 * ((K : ℝ) * (2 * (K : ℝ) + (2 * ((⌈24 * (K : ℝ) / δ⌉₊ + 2 : ℕ) : ℝ)) ^ K))) / γ ≤ Real.log L := by
      rw [← hCen_def]
      exact le_trans (div_le_div_of_nonneg_right (by linarith only [show (0 : ℝ) ≤ 48 * (K_ti : ℝ) by positivity]) hγ.le) hL_exp_ge
    exact syr_pieceB_shell_energy_le_st hK1 hm_min1 hm_min_le_K hc0 hc4 hδ0 hδ1 hγ hKtv_pos hX16
      (fun {Y} hY2 E => htv hY2 (Nat.zero_le _) 0 E)
      hL_2000 hL_poly_en hL_tv_en hL_exp_en
  -- 3. Combine via `syr_pieceB_upper_det_bridge_st`:
  have hmono : probOddIcc X (fun N =>
        ∃ k ∈ Finset.Icc ⌊(1 / 6 : ℝ) * L / Real.log 2⌋₊ ⌊c * L⌋₊,
          ¬ ∃ g : ℝ → ℝ, InStrassenBall g ∧
            ∀ t ∈ Set.Icc (0 : ℝ) 1,
              |seqLinInterp (fun j => 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) (t * (k : ℝ)) /
                walkLILScale k - g t| ≤ ε) ≤
      probOddIcc X (fun N => BadTight N ∨ BadShellEn N) := by
    refine probOddIcc_mono X fun N hNO hbad => ?_
    by_contra hgood; push Not at hgood
    rcases hgood with ⟨hnotTight, hnotShell⟩
    rcases hbad with ⟨k, hk_mem, hnot_ex⟩
    have hL1 : 1000000 * (K : ℝ) / (c * δ ^ 2) ≤ Real.sqrt L :=
      le_trans (by rw [hPbig_def]; linarith only [show (0 : ℝ) < 64 * (K : ℝ) / (θ_B * c) +
        64 * (K : ℝ) / c₀ + 16 / c₀ + 200000 / (ε₀ ^ 2 * c₀) by positivity]) hL_rt
    have hL2 : 64 * (K : ℝ) / (θ_B * c) ≤ Real.sqrt L :=
      le_trans (by rw [hPbig_def]; linarith only [show (0 : ℝ) < 1000000 * (K : ℝ) / (c * δ ^ 2) +
        64 * (K : ℝ) / c₀ + 16 / c₀ + 200000 / (ε₀ ^ 2 * c₀) by positivity]) hL_rt
    have hL3 : 64 * (K : ℝ) / c₀ ≤ Real.sqrt L :=
      le_trans (by rw [hPbig_def]; linarith only [show (0 : ℝ) < 1000000 * (K : ℝ) / (c * δ ^ 2) +
        64 * (K : ℝ) / (θ_B * c) + 16 / c₀ + 200000 / (ε₀ ^ 2 * c₀) by positivity]) hL_rt
    have hL4 : 16 / c₀ ≤ Real.sqrt L :=
      le_trans (by rw [hPbig_def]; linarith only [show (0 : ℝ) < 1000000 * (K : ℝ) / (c * δ ^ 2) +
        64 * (K : ℝ) / (θ_B * c) + 64 * (K : ℝ) / c₀ + 200000 / (ε₀ ^ 2 * c₀) by positivity]) hL_rt
    have hL5 : 200000 / (ε₀ ^ 2 * c₀) ≤ Real.sqrt L :=
      le_trans (by rw [hPbig_def]; linarith only [show (0 : ℝ) < 1000000 * (K : ℝ) / (c * δ ^ 2) +
        64 * (K : ℝ) / (θ_B * c) + 64 * (K : ℝ) / c₀ + 16 / c₀ by positivity]) hL_rt
    exact hnot_ex (syr_pieceB_upper_det_bridge_st hc0 hc4 hε₀_pos hε₀_le1 hε₀_le hδ0 hδ_def hδ1 hc₀_def
      hθB0 hθB_eps hθB_sq hm_min1 hm_min_ge hm_min_le_K hKti1 hK16 hK_def hK_mmin hK_θ hX16
      hL_2000 hL1 hL2 hL3 hL4 hL5 hNO hnotTight hnotShell hk_mem)
  exact le_trans hmono (le_trans (probOddIcc_or_le_add_st X BadTight BadShellEn)
    (by linarith only [hBadTight_le, hBadShell_le]))

/-! ### 3c. Unconditional Functional Strassen LIL on `oddIcc X` for All Three Maps (`S^k`, `T^k`, `C^k`) -/

private theorem probOddIcc_compl_st {X : ℕ} (hX : 1 ≤ X) (P : ℕ → Prop) :
    probOddIcc X (fun N => ¬ P N) = 1 - probOddIcc X P := by
  unfold probOddIcc
  have hden_pos : (0 : ℝ) < ((oddIcc X).card : ℝ) := by rw [oddIcc_card_eq]; exact Nat.cast_pos.mpr (by omega)
  have hdisj : Disjoint (@Finset.filter ℕ P (fun a => Classical.propDecidable _) (oddIcc X))
      (@Finset.filter ℕ (fun N => ¬ P N) (fun a => Classical.propDecidable _) (oddIcc X)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => by
      simp only [Finset.mem_filter] at h1 h2; exact h2.2 h1.2
  have hunion : (@Finset.filter ℕ P (fun a => Classical.propDecidable _) (oddIcc X)) ∪
      (@Finset.filter ℕ (fun N => ¬ P N) (fun a => Classical.propDecidable _) (oddIcc X)) = oddIcc X := by
    ext a; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim And.left And.left,
      fun ha => (em (P a)).elim (fun hp => Or.inl ⟨ha, hp⟩) (fun hnp => Or.inr ⟨ha, hnp⟩)⟩
  have hnat : (@Finset.filter ℕ (fun N => ¬ P N) (fun a => Classical.propDecidable _) (oddIcc X)).card +
      (@Finset.filter ℕ P (fun a => Classical.propDecidable _) (oddIcc X)).card = (oddIcc X).card := by
    rw [add_comm, ← Finset.card_union_of_disjoint hdisj, hunion]
  have hadd : ((@Finset.filter ℕ (fun N => ¬ P N) (fun a => Classical.propDecidable _) (oddIcc X)).card : ℝ) +
      ((@Finset.filter ℕ P (fun a => Classical.propDecidable _) (oddIcc X)).card : ℝ) = ((oddIcc X).card : ℝ) := by
    exact_mod_cast hnat
  rw [eq_sub_iff_add_eq, ← add_div, hadd, div_self hden_pos.ne']

private theorem tendsto_probOddIcc_one_of_bad_le_st (P : ℕ → ℕ → Prop)
    (hbad : ∀ {γ : ℝ}, 0 < γ → ∃ X₀ : ℕ, ∀ {X : ℕ}, X₀ ≤ X → probOddIcc X (fun N => ¬ P X N) ≤ γ) :
    Filter.Tendsto (fun X => probOddIcc X (P X)) Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨X₀, hX₀⟩ := hbad (show 0 < ε / 2 by positivity)
  refine ⟨max X₀ 1, fun X hX => ?_⟩
  have h1 : probOddIcc X (P X) ≤ 1 := probOddIcc_le_one X (P X)
  have h2 : probOddIcc X (fun N => ¬ P X N) ≤ ε / 2 := hX₀ (le_trans (le_max_left _ _) hX)
  rw [probOddIcc_compl_st (le_trans (le_max_right _ _) hX)] at h2
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith only [h1, h2, hε]

private theorem probOddIcc_and_tendsto_one_st {P Q : ℕ → ℕ → Prop}
    (hP : Filter.Tendsto (fun X => probOddIcc X (P X)) Filter.atTop (nhds 1))
    (hQ : Filter.Tendsto (fun X => probOddIcc X (Q X)) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun X => probOddIcc X (fun N => P X N ∧ Q X N)) Filter.atTop (nhds 1) := by
  refine tendsto_probOddIcc_one_of_bad_le_st (fun X N => P X N ∧ Q X N) fun {γ} hγ => ?_
  obtain ⟨X₁, hX₁⟩ := Metric.tendsto_atTop.mp hP (γ / 2) (by positivity)
  obtain ⟨X₂, hX₂⟩ := Metric.tendsto_atTop.mp hQ (γ / 2) (by positivity)
  refine ⟨max (max X₁ X₂) 1, fun {X} hX => ?_⟩
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
  have hmono : probOddIcc X (fun N => ¬ (P X N ∧ Q X N)) ≤
      probOddIcc X (fun N => ¬ P X N ∨ ¬ Q X N) :=
    probOddIcc_mono X fun N _ h => not_and_or.mp h
  have hP' : probOddIcc X (fun N => ¬ P X N) ≤ γ / 2 := by
    rw [probOddIcc_compl_st hX1]
    have := abs_lt.mp (by simpa only [Real.dist_eq] using hX₁ X (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX))
    linarith only [this.1]
  have hQ' : probOddIcc X (fun N => ¬ Q X N) ≤ γ / 2 := by
    rw [probOddIcc_compl_st hX1]
    have := abs_lt.mp (by simpa only [Real.dist_eq] using hX₂ X (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX))
    linarith only [this.1]
  exact le_trans hmono (le_trans (probOddIcc_or_le_add_st X _ _) (by linarith only [hP', hQ']))

private theorem syrDrift_sub_walk_nonneg_st {j N : ℕ} (hodd : Odd N) :
    0 ≤ syrDrift j N - (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) * Real.log 2 := by
  rw [syrDrift_of_odd hodd, log_syracuseIter_eq hodd]
  have h43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  have hdiff : Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2 +
      ∑ i ∈ Finset.range j, Real.log (1 + 1 / (3 * (syracuseIter i N : ℝ))) -
      Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ) -
      (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) * Real.log 2 =
      ∑ i ∈ Finset.range j, Real.log (1 + 1 / (3 * (syracuseIter i N : ℝ))) := by
    rw [h43]; ring
  rw [hdiff]
  refine Finset.sum_nonneg fun i _ => Real.log_nonneg ?_
  have hnn : 0 ≤ 1 / (3 * (syracuseIter i N : ℝ)) := by positivity
  linarith only [hnn]

private theorem syrStrassenPath_sub_walk_le_st {N k : ℕ} (hodd : Odd N) (hk16 : 16 ≤ k)
    {e_max : ℝ} (_he0 : 0 ≤ e_max)
    (he : ∀ j ≤ k, Real.log (syracuseIter j N : ℝ) -
      (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2) ≤ e_max)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |syrStrassenPath N k t -
      seqLinInterp (fun j => 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) (t * (k : ℝ)) / walkLILScale k| ≤
      e_max / syrLILScale k := by
  unfold syrStrassenPath
  have hsc_pos : 0 < syrLILScale k := syrLILScale_pos_st hk16
  have hscale : syrLILScale k = Real.log 2 * walkLILScale k := syrLILScale_eq_log2_mul_walkLILScale k
  have hlin_mul : seqLinInterp (fun j => (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) * Real.log 2) (t * (k : ℝ)) =
      seqLinInterp (fun j => 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) (t * (k : ℝ)) * Real.log 2 := by
    unfold seqLinInterp
    split_ifs with h0
    · ring
    · ring
  have hfrac : seqLinInterp (fun j => 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) (t * (k : ℝ)) / walkLILScale k =
      seqLinInterp (fun j => (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) * Real.log 2) (t * (k : ℝ)) / syrLILScale k := by
    rw [hlin_mul, hscale]; field_simp [log_two_pos_st.ne', (walkLILScale_pos_st hk16).ne']
  rw [hfrac, ← sub_div, abs_div, abs_of_pos hsc_pos]
  refine div_le_div_of_nonneg_right ?_ hsc_pos.le
  have hpt_bd : ∀ j ≤ k, |syrDrift j N - (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) * Real.log 2| ≤ e_max := by
    intro j hj
    have hnn := syrDrift_sub_walk_nonneg_st (j := j) hodd
    rw [abs_of_nonneg hnn, syrDrift_of_odd hodd]
    have h43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast; ring
    have h1 := he j hj
    rw [h43]; linarith only [h1]
  have hsub_lin : seqLinInterp (fun j => syrDrift j N) (t * (k : ℝ)) -
      seqLinInterp (fun j => (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) * Real.log 2) (t * (k : ℝ)) =
      seqLinInterp (fun j => syrDrift j N - (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) * Real.log 2) (t * (k : ℝ)) := by
    unfold seqLinInterp; split_ifs <;> ring
  rw [hsub_lin]
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · rw [one_mul, seqLinInterp_nat]; exact hpt_bd k le_rfl
  · have hx0 : 0 ≤ t * (k : ℝ) := mul_nonneg ht.1 (Nat.cast_nonneg k)
    have hfl : ⌊t * (k : ℝ)⌋₊ < k := (Nat.floor_lt hx0).mpr (by
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      nlinarith only [ht1, hk_pos])
    have h1 := seqLinInterp_sub_abs_le
      (fun j => syrDrift j N - (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) * Real.log 2) hx0 0
    simp only [sub_zero] at h1
    exact le_trans h1 (max_le (hpt_bd _ hfl.le) (hpt_bd _ hfl))

/-- **Walk Upper Strassen Inclusion on `oddIcc X` (`[⌊(1/4) (log X)^(1/4)⌋₊, ⌊c log X⌋₊]`)**:
combines Piece A (`tv_tuple_base_odd_Icc` + `syrTupleLaw_strassen_upper_st`) and Piece B (`syr_pieceB_upper_odd_Icc_st`). -/
private theorem syr_walk_strassen_upper_odd_Icc_st {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1 / Real.log (4 / 3 : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun X => probOddIcc X (fun N =>
      ∀ k ∈ Finset.Icc ⌊(1 / 4 : ℝ) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (X : ℝ)⌋₊,
        ∃ g : ℝ → ℝ, InStrassenBall g ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1,
            |seqLinInterp (fun j => 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) (t * (k : ℝ)) /
              walkLILScale k - g t| ≤ ε))
      Filter.atTop (nhds 1) := by
  refine tendsto_probOddIcc_one_of_bad_le_st _ fun {γ} hγ => ?_
  obtain ⟨M₀, hM₀16, hA⟩ := syrTupleLaw_strassen_upper_st hε (show 0 < γ / 4 by positivity)
  obtain ⟨X_B, hXB16, hB⟩ := syr_pieceB_upper_odd_Icc_st hc0 hc1 hε (show 0 < γ / 2 by positivity)
  set c_min : ℝ := min c ((1 / 6 : ℝ) / Real.log 2)
  have hcmin_pos : 0 < c_min := lt_min hc0 (by positivity)
  set L₀ : ℝ := max (max 1000 ((4 * ((M₀ : ℝ) + 2)) ^ 4 + 16))
    (max ((16 / c_min) ^ 4 + 16) (max (200 * Real.log (272 / γ + 2) + 16) (32 / γ + 16)))
  set X₀ : ℕ := max X_B (⌈Real.exp L₀⌉₊ + 2)
  refine ⟨X₀, fun {X} hX => ?_⟩
  set L : ℝ := Real.log (X : ℝ)
  have hL_ge : L₀ ≤ L := by
    have h1 : Real.exp L₀ ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by have : ⌈Real.exp L₀⌉₊ + 2 ≤ X := le_trans (le_max_right _ _) hX; omega))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hL_1000 : 1000 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL_ge
  have hL_pos : 0 < L := by linarith only [hL_1000]
  set H : ℕ := ⌊(1 / 4 : ℝ) * L ^ (1 / 4 : ℝ)⌋₊
  set m_base : ℕ := ⌊(1 / 6 : ℝ) * L / Real.log 2⌋₊
  set m_top : ℕ := min ⌊c * L⌋₊ m_base
  have hH_ge_M0 : M₀ ≤ H := by
    have h1 : (4 * ((M₀ : ℝ) + 2)) ^ (4 : ℕ) ≤ L := by
      have h : (4 * ((M₀ : ℝ) + 2)) ^ (4 : ℕ) + 16 ≤ L₀ := le_trans (le_max_right _ _) (le_max_left _ _)
      linarith only [h, hL_ge]
    have h2 : 4 * ((M₀ : ℝ) + 2) ≤ L ^ (1 / 4 : ℝ) := by
      have hp := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
    exact Nat.le_floor (by linarith only [h2])
  have hH_le_mtop : H ≤ m_top := by
    have h1 : (16 / c_min) ^ (4 : ℕ) ≤ L := by
      have h : (16 / c_min) ^ (4 : ℕ) + 16 ≤ L₀ := le_trans (le_max_left _ _) (le_max_right _ _)
      linarith only [h, hL_ge]
    have h2 : 16 / c_min ≤ L ^ (1 / 4 : ℝ) := by
      have hp := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
    have hL4_pos : 0 < L ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hL_pos _
    have hL4_ge1 : 1 ≤ L ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith only [hL_1000]) (by norm_num)
    have hL4_4 : (L ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = L := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
    have h3 : (1 / 4 : ℝ) * L ^ (1 / 4 : ℝ) ≤ c_min * L - 1 := by
      have ha : 16 ≤ L ^ (1 / 4 : ℝ) * c_min := (div_le_iff₀ hcmin_pos).mp h2
      have hb : L ^ (1 / 4 : ℝ) ≤ (L ^ (1 / 4 : ℝ)) ^ (3 : ℕ) := by
        have hsq : (1 : ℝ) ≤ (L ^ (1 / 4 : ℝ)) ^ (2 : ℕ) := by nlinarith only [hL4_ge1]
        have h3' : (L ^ (1 / 4 : ℝ)) ^ (3 : ℕ) = L ^ (1 / 4 : ℝ) * (L ^ (1 / 4 : ℝ)) ^ (2 : ℕ) := by ring
        nlinarith only [hsq, h3', hL4_pos]
      have hc : L ^ (1 / 4 : ℝ) * (L ^ (1 / 4 : ℝ)) ^ (3 : ℕ) = L := by rw [← pow_succ', hL4_4]
      have hd : 16 * L ^ (1 / 4 : ℝ) ≤ c_min * L := by
        have hmul := mul_le_mul_of_nonneg_right ha (by positivity : (0 : ℝ) ≤ (L ^ (1 / 4 : ℝ)) ^ (3 : ℕ))
        have hfac : L ^ (1 / 4 : ℝ) * c_min * (L ^ (1 / 4 : ℝ)) ^ (3 : ℕ) = c_min * (L ^ (1 / 4 : ℝ) * (L ^ (1 / 4 : ℝ)) ^ (3 : ℕ)) := by ring
        rw [hfac, hc] at hmul
        have h16 := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 16)
        linarith only [hmul, h16]
      linarith only [hd, hL4_ge1]
    have hH_le_c : H ≤ ⌊c * L⌋₊ := by
      refine Nat.floor_mono ?_
      have hc_ge : c_min * L ≤ c * L := mul_le_mul_of_nonneg_right (min_le_left _ _) hL_pos.le
      linarith only [h3, hc_ge]
    have hH_le_b : H ≤ m_base := by
      refine Nat.floor_mono ?_
      have hb_ge : c_min * L ≤ (1 / 6 : ℝ) * L / Real.log 2 := by
        have := mul_le_mul_of_nonneg_right (min_le_right c ((1 / 6 : ℝ) / Real.log 2)) hL_pos.le
        linarith only [this, show ((1 / 6 : ℝ) / Real.log 2) * L = (1 / 6 : ℝ) * L / Real.log 2 by ring]
      linarith only [h3, hb_ge]
    exact le_min hH_le_c hH_le_b
  let GoodA : List ℕ → Prop := fun u =>
    ∀ k ∈ Finset.Icc H m_top,
      ∃ g : ℝ → ℝ, InStrassenBall g ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, |seqLinInterp (syrWalkSeq_st u) (t * (k : ℝ)) / walkLILScale k - g t| ≤ ε
  let BadA : List ℕ → Prop := fun u => ¬ GoodA u
  have hPA_le : probOddIcc X (fun N => BadA (syracuseVals m_top N)) ≤ γ / 2 := by
    have htv := tv_tuple_base_odd_Icc (m := m_top) hL_1000 (min_le_right _ _) BadA
    have hlaw : syrTupleLaw m_top BadA ≤ γ / 4 := by
      have h1 := hA hH_ge_M0 hH_le_mtop
      have hcompl := syrTupleLaw_compl_st (by omega : 1 ≤ m_top) GoodA
      change syrTupleLaw m_top (fun u => ¬ GoodA u) ≤ γ / 4
      linarith only [h1, hcompl]
    have hX_err : 34 * Real.exp (-(9 / 1000 : ℝ) * L) + 4 / L ≤ γ / 4 := by
      have h1 : 200 * Real.log (272 / γ + 2) ≤ L := by
        have h : 200 * Real.log (272 / γ + 2) + 16 ≤ L₀ :=
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        linarith only [h, hL_ge]
      have h2 : Real.log (272 / γ + 2) ≤ (9 / 1000 : ℝ) * L := by linarith only [h1, Real.log_nonneg (show (1 : ℝ) ≤ 272 / γ + 2 by linarith only [show (0 : ℝ) < 272 / γ by positivity])]
      have hexp : 34 * Real.exp (-(9 / 1000 : ℝ) * L) ≤ γ / 8 := by
        have ha : Real.exp (-(9 / 1000 : ℝ) * L) ≤ Real.exp (-Real.log (272 / γ + 2)) :=
          Real.exp_le_exp.mpr (by linarith only [h2])
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_eq_one_div] at ha
        have hb : 34 * (1 / (272 / γ + 2)) ≤ γ / 8 := by
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          have : (272 / γ) * (γ / 8) = 34 := by field_simp [hγ.ne']; norm_num
          nlinarith only [this, hγ]
        exact le_trans (mul_le_mul_of_nonneg_left ha (by norm_num)) hb
      have hlin : 4 / L ≤ γ / 8 := by
        have h : 32 / γ + 16 ≤ L₀ := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        have h32 : 32 / γ ≤ L := by linarith only [h, hL_ge]
        rw [div_le_iff₀ hL_pos]; have := (div_le_iff₀ hγ).mp h32; linarith only [this]
      linarith only [hexp, hlin]
    linarith only [(abs_le.mp htv).2, hlaw, hX_err]
  have hPB_le := hB (le_trans (le_max_left _ _) hX)
  have hmono : probOddIcc X (fun N => ¬ ∀ k ∈ Finset.Icc H ⌊c * L⌋₊,
        ∃ g : ℝ → ℝ, InStrassenBall g ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1,
            |seqLinInterp (fun j => 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) (t * (k : ℝ)) /
              walkLILScale k - g t| ≤ ε) ≤
      probOddIcc X (fun N => BadA (syracuseVals m_top N) ∨
        ∃ k ∈ Finset.Icc m_base ⌊c * L⌋₊,
          ¬ ∃ g : ℝ → ℝ, InStrassenBall g ∧
            ∀ t ∈ Set.Icc (0 : ℝ) 1,
              |seqLinInterp (fun j => 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) (t * (k : ℝ)) /
                walkLILScale k - g t| ≤ ε) := by
    refine probOddIcc_mono X fun N _ hbad => ?_
    obtain ⟨k, hk_not⟩ := Classical.not_forall.mp hbad
    obtain ⟨hk, hnot⟩ := Classical.not_imp.mp hk_not
    have hk_lo : H ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_hi : k ≤ ⌊c * L⌋₊ := (Finset.mem_Icc.mp hk).2
    by_cases hkm : k ≤ m_top
    · left; intro hgood
      obtain ⟨g, hg, hgt⟩ := hgood k (Finset.mem_Icc.mpr ⟨hk_lo, hkm⟩)
      refine hnot ⟨g, hg, fun t ht => ?_⟩
      have hseq_eq : seqLinInterp (fun j => 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) (t * (k : ℝ)) =
          seqLinInterp (syrWalkSeq_st (syracuseVals m_top N)) (t * (k : ℝ)) := by
        have hpt : ∀ q ≤ k, 2 * (q : ℝ) - ((syracuseVals q N).sum : ℝ) = syrWalkSeq_st (syracuseVals m_top N) q := by
          intro q hqk; unfold syrWalkSeq_st
          have htake : (syracuseVals m_top N).take q = syracuseVals q N := by
            have hadd := syracuseVals_add q (m_top - q) N
            rw [show q + (m_top - q) = m_top by omega] at hadd
            rw [hadd, List.take_left' (syracuseVals_length q N)]
          rw [htake]
        unfold seqLinInterp
        split_ifs with h0
        · dsimp only; rw [hpt 0 (Nat.zero_le k)]
        · have ht_pos : 0 < t * (k : ℝ) := lt_of_not_ge h0
          rcases eq_or_lt_of_le ht.2 with rfl | ht1
          · dsimp only; rw [one_mul, Nat.floor_natCast, sub_self, zero_mul, add_zero, hpt k le_rfl]; ring
          · have hfl : ⌊t * (k : ℝ)⌋₊ < k := (Nat.floor_lt ht_pos.le).mpr (by
              have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
              nlinarith only [ht1, hk_pos])
            dsimp only; rw [hpt _ hfl.le, hpt _ hfl]
      rw [hseq_eq]; exact hgt t ht
    · right; exact ⟨k, Finset.mem_Icc.mpr ⟨by dsimp only [m_top] at hkm; omega, hk_hi⟩, hnot⟩
  exact le_trans hmono (le_trans (probOddIcc_or_le_add_st X _ _) (by linarith only [hPA_le, hPB_le]))

/-- **Walk Lower Strassen Density on `oddIcc X` (`[⌊(log X)^(1/4)⌋₊ + d, ⌊c log X⌋₊]`)**:
directly from `tv_tuple_base_odd_Icc` + `syrTupleLaw_strassen_lower_quant_st`! -/
private theorem syr_walk_strassen_lower_odd_Icc_st {g : ℝ → ℝ} (hg : InStrassenBall g)
    {c : ℝ} (hc0 : 0 < c) {ε : ℝ} (hε : 0 < ε) (d : ℕ) :
    Filter.Tendsto (fun X => probOddIcc X (fun N =>
      ∃ k ∈ Finset.Icc (⌊(Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ + d) ⌊c * Real.log (X : ℝ)⌋₊,
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          |seqLinInterp (fun j => 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) (t * (k : ℝ)) /
            walkLILScale k - g t| ≤ ε))
      Filter.atTop (nhds 1) := by
  refine tendsto_probOddIcc_one_of_bad_le_st _ fun {γ} hγ => ?_
  obtain ⟨M₀, hM₀16, hlow⟩ := syrTupleLaw_strassen_lower_quant_st hg hε (show 0 < γ / 2 by positivity)
  set c_min : ℝ := min c ((1 / 6 : ℝ) / Real.log 2)
  have hcmin_pos : 0 < c_min := lt_min hc0 (by positivity)
  set L₀ : ℝ := max (max 1000 (((M₀ : ℝ) + (d : ℝ) + 4) ^ 4 + 16))
    (max ((16 / c_min) ^ 4 + 16) (max (200 * Real.log (272 / γ + 2) + 16) (32 / γ + 16)))
  set X₀ : ℕ := max 16 (⌈Real.exp L₀⌉₊ + 2)
  refine ⟨X₀, fun {X} hX => ?_⟩
  set L : ℝ := Real.log (X : ℝ)
  have hX16 : 16 ≤ X := le_trans (le_max_left _ _) hX
  have hL_ge : L₀ ≤ L := by
    have h1 : Real.exp L₀ ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by have : ⌈Real.exp L₀⌉₊ + 2 ≤ X := le_trans (le_max_right _ _) hX; omega))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hL_1000 : 1000 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL_ge
  have hL_pos : 0 < L := by linarith only [hL_1000]
  set H : ℕ := ⌊L ^ (1 / 4 : ℝ)⌋₊ + d
  set m_base : ℕ := ⌊(1 / 6 : ℝ) * L / Real.log 2⌋₊
  set m_top : ℕ := min ⌊c * L⌋₊ m_base
  have hL4_ge : (M₀ : ℝ) + (d : ℝ) + 4 ≤ L ^ (1 / 4 : ℝ) := by
    have h1 : ((M₀ : ℝ) + (d : ℝ) + 4) ^ (4 : ℕ) ≤ L := by
      have h : ((M₀ : ℝ) + (d : ℝ) + 4) ^ (4 : ℕ) + 16 ≤ L₀ := le_trans (le_max_right _ _) (le_max_left _ _)
      linarith only [h, hL_ge]
    have hp := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
  have hH_ge_M0 : M₀ ≤ H := by
    have hfl : L ^ (1 / 4 : ℝ) - 1 ≤ (⌊L ^ (1 / 4 : ℝ)⌋₊ : ℝ) := by linarith only [Nat.lt_floor_add_one (L ^ (1 / 4 : ℝ))]
    have h1 : (M₀ : ℝ) ≤ (H : ℝ) := by dsimp only [H]; push_cast; linarith only [hL4_ge, hfl]
    exact Nat.cast_le.mp h1
  have hH_le_2L4 : (H : ℝ) ≤ 2 * L ^ (1 / 4 : ℝ) := by
    have hfl : (⌊L ^ (1 / 4 : ℝ)⌋₊ : ℝ) ≤ L ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
    dsimp only [H]; push_cast; linarith only [hfl, hL4_ge, show (0 : ℝ) ≤ (M₀ : ℝ) by positivity]
  have hL4_16c : 16 / c_min ≤ L ^ (1 / 4 : ℝ) := by
    have h1 : (16 / c_min) ^ (4 : ℕ) ≤ L := by
      have h : (16 / c_min) ^ (4 : ℕ) + 16 ≤ L₀ := le_trans (le_max_left _ _) (le_max_right _ _)
      linarith only [h, hL_ge]
    have hp := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
  have h16_cminL : 16 ≤ c_min * L := by
    have hL4_le_L : L ^ (1 / 4 : ℝ) ≤ L := by
      have h := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_1000] : (1 : ℝ) ≤ L) (by norm_num : (1 / 4 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at h
    have := (div_le_iff₀ hcmin_pos).mp (le_trans hL4_16c hL4_le_L); linarith only [this]
  have hmtop_ge : c_min * L / 2 ≤ (m_top : ℝ) := by
    have hA : c_min * L / 2 ≤ (⌊c * L⌋₊ : ℝ) := by
      have ha : c_min * L ≤ c * L := mul_le_mul_of_nonneg_right (min_le_left _ _) hL_pos.le
      linarith only [Nat.lt_floor_add_one (c * L), ha, h16_cminL]
    have hB : c_min * L / 2 ≤ (m_base : ℝ) := by
      have hb : c_min * L ≤ (1 / 6 : ℝ) * L / Real.log 2 := by
        have := mul_le_mul_of_nonneg_right (min_le_right c ((1 / 6 : ℝ) / Real.log 2)) hL_pos.le
        linarith only [this, show ((1 / 6 : ℝ) / Real.log 2) * L = (1 / 6 : ℝ) * L / Real.log 2 by ring]
      linarith only [Nat.lt_floor_add_one ((1 / 6 : ℝ) * L / Real.log 2), hb, h16_cminL]
    dsimp only [m_top]; rw [Nat.cast_min]; exact le_min hA hB
  have h3log : 3 * Real.log (H : ℝ) ≤ Real.log (m_top : ℝ) := by
    have hH3 : (H : ℝ) ^ (3 : ℕ) ≤ (m_top : ℝ) := by
      have h1 : (H : ℝ) ^ (3 : ℕ) ≤ 8 * L ^ (3 / 4 : ℝ) := by
        have hcube := pow_le_pow_left₀ (Nat.cast_nonneg H) hH_le_2L4 3
        rw [mul_pow, show (L ^ (1 / 4 : ℝ)) ^ (3 : ℕ) = (L ^ (1 / 4 : ℝ)) ^ ((3 : ℕ) : ℝ) by rw [Real.rpow_natCast],
          ← Real.rpow_mul hL_pos.le] at hcube
        norm_num at hcube; exact hcube
      have h3 : 16 ≤ L ^ (1 / 4 : ℝ) * c_min := (div_le_iff₀ hcmin_pos).mp hL4_16c
      have hmul := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hL_pos.le (3 / 4 : ℝ))
      rw [mul_right_comm, ← Real.rpow_add hL_pos, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one] at hmul
      linarith only [h1, hmul, hmtop_ge]
    have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog := Real.log_le_log (pow_pos hH_pos 3) hH3
    rw [Real.log_pow] at hlog; push_cast at hlog; exact hlog
  have hmtop1 : 1 ≤ m_top := by
    have h1 : (1 : ℝ) ≤ (m_top : ℝ) := by linarith only [hmtop_ge, h16_cminL]
    exact_mod_cast h1
  let GoodLow : List ℕ → Prop := fun u =>
    ∃ k ∈ Finset.Icc H m_top,
      ∀ t ∈ Set.Icc (0 : ℝ) 1, |seqLinInterp (syrWalkSeq_st u) (t * (k : ℝ)) / walkLILScale k - g t| ≤ ε
  let BadLow : List ℕ → Prop := fun u => ¬ GoodLow u
  have hlaw : syrTupleLaw m_top BadLow ≤ γ / 2 := by
    have h1 := hlow hH_ge_M0 h3log
    have hcompl := syrTupleLaw_compl_st hmtop1 GoodLow
    change syrTupleLaw m_top (fun u => ¬ GoodLow u) ≤ γ / 2
    linarith only [h1, hcompl]
  have htv := tv_tuple_base_odd_Icc (m := m_top) hL_1000 (min_le_right _ _) BadLow
  have hX_err : 34 * Real.exp (-(9 / 1000 : ℝ) * L) + 4 / L ≤ γ / 2 := by
    have h1 : 200 * Real.log (272 / γ + 2) ≤ L := by
      have h : 200 * Real.log (272 / γ + 2) + 16 ≤ L₀ :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      linarith only [h, hL_ge]
    have h2 : Real.log (272 / γ + 2) ≤ (9 / 1000 : ℝ) * L := by linarith only [h1, Real.log_nonneg (show (1 : ℝ) ≤ 272 / γ + 2 by linarith only [show (0 : ℝ) < 272 / γ by positivity])]
    have hexp : 34 * Real.exp (-(9 / 1000 : ℝ) * L) ≤ γ / 8 := by
      have ha : Real.exp (-(9 / 1000 : ℝ) * L) ≤ Real.exp (-Real.log (272 / γ + 2)) :=
        Real.exp_le_exp.mpr (by linarith only [h2])
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_eq_one_div] at ha
      have hb : 34 * (1 / (272 / γ + 2)) ≤ γ / 8 := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        have : (272 / γ) * (γ / 8) = 34 := by field_simp [hγ.ne']; norm_num
        nlinarith only [this, hγ]
      exact le_trans (mul_le_mul_of_nonneg_left ha (by norm_num)) hb
    have hlin : 4 / L ≤ γ / 8 := by
      have h : 32 / γ + 16 ≤ L₀ := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      have h32 : 32 / γ ≤ L := by linarith only [h, hL_ge]
      rw [div_le_iff₀ hL_pos]; have := (div_le_iff₀ hγ).mp h32; linarith only [this]
    linarith only [hexp, hlin, hγ]
  have hmono : probOddIcc X (fun N => ¬ ∃ k ∈ Finset.Icc H ⌊c * L⌋₊,
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          |seqLinInterp (fun j => 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) (t * (k : ℝ)) /
            walkLILScale k - g t| ≤ ε) ≤
      probOddIcc X (fun N => BadLow (syracuseVals m_top N)) := by
    refine probOddIcc_mono X fun N _ hnot hex => hnot ?_
    rcases hex with ⟨k, hk, hgt⟩
    have hk_lo : H ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_hi : k ≤ m_top := (Finset.mem_Icc.mp hk).2
    refine ⟨k, Finset.mem_Icc.mpr ⟨hk_lo, le_trans hk_hi (min_le_left _ _)⟩, fun t ht => ?_⟩
    have hseq_eq : seqLinInterp (fun j => 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) (t * (k : ℝ)) =
        seqLinInterp (syrWalkSeq_st (syracuseVals m_top N)) (t * (k : ℝ)) := by
      have hpt : ∀ q ≤ k, 2 * (q : ℝ) - ((syracuseVals q N).sum : ℝ) = syrWalkSeq_st (syracuseVals m_top N) q := by
        intro q hqk; unfold syrWalkSeq_st
        have htake : (syracuseVals m_top N).take q = syracuseVals q N := by
          have hadd := syracuseVals_add q (m_top - q) N
          rw [show q + (m_top - q) = m_top by omega] at hadd
          rw [hadd, List.take_left' (syracuseVals_length q N)]
        rw [htake]
      unfold seqLinInterp
      split_ifs with h0
      · dsimp only; rw [hpt 0 (Nat.zero_le k)]
      · have ht_pos : 0 < t * (k : ℝ) := lt_of_not_ge h0
        rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · dsimp only; rw [one_mul, Nat.floor_natCast, sub_self, zero_mul, add_zero, hpt k le_rfl]; ring
        · have hfl : ⌊t * (k : ℝ)⌋₊ < k := (Nat.floor_lt ht_pos.le).mpr (by
            have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
            nlinarith only [ht1, hk_pos])
          dsimp only; rw [hpt _ hfl.le, hpt _ hfl]
    rw [hseq_eq]; exact hgt t ht
  exact le_trans hmono (by linarith only [(abs_le.mp htv).2, hlaw, hX_err])

/-- Log-orbit linearization event on `oddIcc X` with probability tending to `1`. -/
private theorem probOddIcc_log_orbit_le_one_tendsto_st {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1 / Real.log (4 / 3 : ℝ)) :
    Filter.Tendsto (fun X => probOddIcc X (fun N =>
      ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
        Real.log (syracuseIter j N : ℝ) -
          (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2) ≤ 1))
      Filter.atTop (nhds 1) := by
  refine tendsto_probOddIcc_one_of_bad_le_st _ fun {γ} hγ => ?_
  obtain ⟨K_lo, hKlo_pos, hlo⟩ := probOddIcc_log_orbit_approx 1 le_rfl hc0 hc1
  set X₀ : ℕ := max 16 (⌈Real.exp (K_lo / γ + 16)⌉₊ + 2)
  refine ⟨X₀, fun {X} hX => ?_⟩
  have hX2 : 2 ≤ X := by have : 16 ≤ X := le_trans (le_max_left _ _) hX; omega
  have hL_ge : K_lo / γ + 16 ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp (K_lo / γ + 16) ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by have : ⌈Real.exp (K_lo / γ + 16)⌉₊ + 2 ≤ X := le_trans (le_max_right _ _) hX; omega))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hmono : probOddIcc X (fun N => ¬ ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
        Real.log (syracuseIter j N : ℝ) -
          (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2) ≤ 1) ≤
      probOddIcc X (fun N => ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
        (X : ℝ) ^ (-((1 - c * Real.log (4 / 3 : ℝ)) / 4)) <
          Real.log (syracuseIter j N : ℝ) -
            (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) := by
    refine probOddIcc_mono X fun N _ hnot => ?_
    push Not at hnot
    rcases hnot with ⟨j, hj, hgt⟩
    refine ⟨j, hj, lt_of_le_of_lt ?_ hgt⟩
    have hexp_neg : -((1 - c * Real.log (4 / 3 : ℝ)) / 4) ≤ 0 := by
      have : c * Real.log (4 / 3 : ℝ) < 1 := (lt_div_iff₀ log_four_thirds_pos_st).mp hc1
      linarith only [this]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ X)) hexp_neg
  have hbd := hlo hX2 (le_rfl : ⌊c * Real.log (X : ℝ)⌋₊ ≤ ⌊c * Real.log (X : ℝ)⌋₊)
  refine le_trans hmono (le_trans hbd ?_)
  rw [Nat.cast_one, Real.rpow_neg_one, inv_eq_one_div, mul_one_div,
    div_le_iff₀ (by linarith only [hL_ge, show (0 : ℝ) < K_lo / γ by positivity])]
  have h1 := (div_le_iff₀ hγ).mp (by linarith only [hL_ge] : K_lo / γ ≤ Real.log (X : ℝ))
  linarith only [h1]

/-- Parameterized Syracuse Upper Strassen Inclusion on `oddIcc X` with lower cutoff `⌊r_lo * (log X)^(1/4)⌋₊`. -/
private theorem syracuse_strassen_upper_odd_Icc_rlo_st {r_lo c : ℝ} (hrlo : 7 / 8 ≤ r_lo) (_hrlo1 : r_lo ≤ 1)
    (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun X => probOddIcc X (fun N =>
      ∀ k ∈ Finset.Icc ⌊r_lo * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (X : ℝ)⌋₊,
        ∃ g : ℝ → ℝ, InStrassenBall g ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1, |syrStrassenPath N k t - g t| ≤ ε))
      Filter.atTop (nhds 1) := by
  have hcomb := probOddIcc_and_tendsto_one_st
    (syr_walk_strassen_upper_odd_Icc_st hc0 hc1 (show 0 < ε / 2 by positivity))
    (probOddIcc_log_orbit_le_one_tendsto_st hc0 hc1)
  refine tendsto_probOddIcc_one_of_bad_le_st _ fun {γ} hγ => ?_
  obtain ⟨X₁, hX₁⟩ := Metric.tendsto_atTop.mp hcomb (γ / 2) (by positivity)
  set j_min : ℕ := max 16 (⌈(2 / (ε * Real.log 2)) ^ 2 / (4 * Real.log (Real.log (16 : ℝ)))⌉₊ + 1)
  set X₀ : ℕ := max (max X₁ 16) (⌈Real.exp ((2 * (j_min : ℝ) + 4) ^ 4 + 16)⌉₊ + 2)
  refine ⟨X₀, fun {X} hX => ?_⟩
  have hX16 : 16 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hL_ge : (2 * (j_min : ℝ) + 4) ^ (4 : ℕ) + 16 ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp ((2 * (j_min : ℝ) + 4) ^ (4 : ℕ) + 16) ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by have : ⌈Real.exp ((2 * (j_min : ℝ) + 4) ^ (4 : ℕ) + 16)⌉₊ + 2 ≤ X := le_trans (le_max_right _ _) hX; omega))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hH_ge : j_min ≤ ⌊r_lo * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ := by
    have hp := Real.rpow_le_rpow (by positivity) (show (2 * (j_min : ℝ) + 4) ^ (4 : ℕ) ≤ Real.log (X : ℝ) by linarith only [hL_ge]) (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
    have hmul : (7 / 8 : ℝ) * (2 * (j_min : ℝ) + 4) ≤ r_lo * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) :=
      mul_le_mul hrlo hp (by positivity) (by linarith only [hrlo])
    exact Nat.le_floor (by linarith only [hmul, Nat.cast_nonneg (α := ℝ) j_min])
  have hmono : probOddIcc X (fun N => ¬ ∀ k ∈ Finset.Icc ⌊r_lo * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (X : ℝ)⌋₊,
        ∃ g : ℝ → ℝ, InStrassenBall g ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, |syrStrassenPath N k t - g t| ≤ ε) ≤
      probOddIcc X (fun N => ¬ ((∀ k ∈ Finset.Icc ⌊(1 / 4 : ℝ) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (X : ℝ)⌋₊,
          ∃ g : ℝ → ℝ, InStrassenBall g ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
            |seqLinInterp (fun j => 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) (t * (k : ℝ)) / walkLILScale k - g t| ≤ ε / 2) ∧
        (∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
          Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2) ≤ 1))) := by
    refine probOddIcc_mono X fun N hNO hbad ⟨hwalk, hlin⟩ => hbad fun k hk => ?_
    have hk_lo : ⌊r_lo * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_hi : k ≤ ⌊c * Real.log (X : ℝ)⌋₊ := (Finset.mem_Icc.mp hk).2
    have hq_le : ⌊(1 / 4 : ℝ) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ≤ ⌊r_lo * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ := by
      have hnn := Real.rpow_nonneg (show (0 : ℝ) ≤ Real.log (X : ℝ) by linarith only [hL_ge, show (0 : ℝ) ≤ (2 * (j_min : ℝ) + 4) ^ (4 : ℕ) by positivity]) (1 / 4 : ℝ)
      exact Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith only [hrlo]) hnn)
    obtain ⟨g, hg, hgt⟩ := hwalk k (Finset.mem_Icc.mpr ⟨le_trans hq_le hk_lo, hk_hi⟩)
    have hk_jmin : j_min ≤ k := le_trans hH_ge hk_lo
    have hk16 : 16 ≤ k := le_trans (le_max_left _ _) hk_jmin
    have h1_sc : 1 / syrLILScale k ≤ ε / 2 := by
      have hsc_pos := syrLILScale_pos_st hk16
      rw [div_le_iff₀ hsc_pos, syrLILScale_eq_log2_mul_walkLILScale]
      have hll16 : 0 < Real.log (Real.log (16 : ℝ)) := by
        simpa only [Nat.cast_ofNat] using log_log_pos_of_ge_16_st (by decide : 16 ≤ 16)
      have hll_k : Real.log (Real.log (16 : ℝ)) ≤ Real.log (Real.log (k : ℝ)) :=
        Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) (by exact_mod_cast hk16))
      have hk_ge : (2 / (ε * Real.log 2)) ^ 2 / (4 * Real.log (Real.log (16 : ℝ))) ≤ (k : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by have : ⌈(2 / (ε * Real.log 2)) ^ 2 / (4 * Real.log (Real.log (16 : ℝ)))⌉₊ + 1 ≤ j_min := le_max_right _ _; omega))
      have hsq : (2 / (ε * Real.log 2)) ^ 2 ≤ walkLILScale k ^ 2 := by
        unfold walkLILScale; rw [Real.sq_sqrt (by have := log_log_pos_of_ge_16_st hk16; positivity)]
        have h1 := (div_le_iff₀ (by positivity : 0 < 4 * Real.log (Real.log (16 : ℝ)))).mp hk_ge
        have h2 : (k : ℝ) * (4 * Real.log (Real.log (16 : ℝ))) ≤ 4 * (k : ℝ) * Real.log (Real.log (k : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hll_k (by positivity : (0 : ℝ) ≤ 4 * (k : ℝ))
          linarith only [this, show (k : ℝ) * (4 * Real.log (Real.log (16 : ℝ))) = 4 * (k : ℝ) * Real.log (Real.log (16 : ℝ)) by ring]
        exact le_trans h1 h2
      have hrt : 2 / (ε * Real.log 2) ≤ walkLILScale k := by
        have hnn1 : 0 ≤ 2 / (ε * Real.log 2) := by positivity
        have hnn2 : 0 ≤ walkLILScale k := (walkLILScale_pos_st hk16).le
        nlinarith only [hsq, hnn1, hnn2]
      have h2 := (div_le_iff₀ (mul_pos hε log_two_pos_st)).mp hrt
      linarith only [h2]
    refine ⟨g, hg, fun t ht => ?_⟩
    have hdiff := syrStrassenPath_sub_walk_le_st (Finset.mem_filter.mp hNO).2 hk16 zero_le_one
      (fun j hj => hlin j (le_trans hj hk_hi)) ht
    have htri := abs_sub_le (syrStrassenPath N k t)
      (seqLinInterp (fun j => 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) (t * (k : ℝ)) / walkLILScale k) (g t)
    linarith only [htri, hdiff, hgt t ht, h1_sc]
  have hbad_le : probOddIcc X (fun N => ¬ ((∀ k ∈ Finset.Icc ⌊(1 / 4 : ℝ) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (X : ℝ)⌋₊,
        ∃ g : ℝ → ℝ, InStrassenBall g ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
          |seqLinInterp (fun j => 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) (t * (k : ℝ)) / walkLILScale k - g t| ≤ ε / 2) ∧
      (∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
        Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2) ≤ 1))) ≤ γ := by
    rw [probOddIcc_compl_st (by omega : 1 ≤ X)]
    have h1 := abs_lt.mp (by simpa only [Real.dist_eq] using hX₁ X (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX))
    linarith only [h1.1, hγ]
  exact le_trans hmono hbad_le

/-- **Syracuse Upper Strassen Inclusion on `oddIcc X` (`[⌊(log X)^(1/4)⌋₊, ⌊c log X⌋₊]`)**. -/
theorem syracuse_strassen_upper_odd_Icc {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1 / Real.log (4 / 3 : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun X => probOddIcc X (fun N =>
      ∀ k ∈ Finset.Icc ⌊(Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (X : ℝ)⌋₊,
        ∃ g : ℝ → ℝ, InStrassenBall g ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1, |syrStrassenPath N k t - g t| ≤ ε))
      Filter.atTop (nhds 1) := by
  simpa only [one_mul] using syracuse_strassen_upper_odd_Icc_rlo_st (r_lo := 1) (by norm_num) le_rfl hc0 hc1 hε

/-- **Syracuse Lower Strassen Density on `oddIcc X` (`[⌊(log X)^(1/4)⌋₊ + d, ⌊c log X⌋₊]`)**. -/
theorem syracuse_strassen_lower_odd_Icc {g : ℝ → ℝ} (hg : InStrassenBall g)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ)) {ε : ℝ} (hε : 0 < ε) (d : ℕ) :
    Filter.Tendsto (fun X => probOddIcc X (fun N =>
      ∃ k ∈ Finset.Icc (⌊(Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ + d) ⌊c * Real.log (X : ℝ)⌋₊,
        ∀ t ∈ Set.Icc (0 : ℝ) 1, |syrStrassenPath N k t - g t| ≤ ε))
      Filter.atTop (nhds 1) := by
  have hcomb := probOddIcc_and_tendsto_one_st
    (syr_walk_strassen_lower_odd_Icc_st hg hc0 (show 0 < ε / 2 by positivity) d)
    (probOddIcc_log_orbit_le_one_tendsto_st hc0 hc1)
  refine tendsto_probOddIcc_one_of_bad_le_st _ fun {γ} hγ => ?_
  obtain ⟨X₁, hX₁⟩ := Metric.tendsto_atTop.mp hcomb (γ / 2) (by positivity)
  set j_min : ℕ := max 16 (⌈(2 / (ε * Real.log 2)) ^ 2 / (4 * Real.log (Real.log (16 : ℝ)))⌉₊ + 1)
  set X₀ : ℕ := max (max X₁ 16) (⌈Real.exp (((j_min : ℝ) + 4) ^ 4 + 16)⌉₊ + 2)
  refine ⟨X₀, fun {X} hX => ?_⟩
  have hX16 : 16 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hL_ge : ((j_min : ℝ) + 4) ^ (4 : ℕ) + 16 ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp (((j_min : ℝ) + 4) ^ (4 : ℕ) + 16) ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by have : ⌈Real.exp (((j_min : ℝ) + 4) ^ (4 : ℕ) + 16)⌉₊ + 2 ≤ X := le_trans (le_max_right _ _) hX; omega))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hH_ge : j_min ≤ ⌊(Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ := by
    have hp := Real.rpow_le_rpow (by positivity) (show ((j_min : ℝ) + 4) ^ (4 : ℕ) ≤ Real.log (X : ℝ) by linarith only [hL_ge]) (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
    exact Nat.le_floor (by linarith only [hp])
  have hmono : probOddIcc X (fun N => ¬ ∃ k ∈ Finset.Icc (⌊(Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ + d) ⌊c * Real.log (X : ℝ)⌋₊,
        ∀ t ∈ Set.Icc (0 : ℝ) 1, |syrStrassenPath N k t - g t| ≤ ε) ≤
      probOddIcc X (fun N => ¬ ((∃ k ∈ Finset.Icc (⌊(Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ + d) ⌊c * Real.log (X : ℝ)⌋₊,
          ∀ t ∈ Set.Icc (0 : ℝ) 1,
            |seqLinInterp (fun j => 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) (t * (k : ℝ)) / walkLILScale k - g t| ≤ ε / 2) ∧
        (∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
          Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2) ≤ 1))) := by
    refine probOddIcc_mono X fun N hNO hbad ⟨⟨k, hk, hgt⟩, hlin⟩ => hbad ⟨k, hk, fun t ht => ?_⟩
    have hk_lo : ⌊(Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ + d ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_hi : k ≤ ⌊c * Real.log (X : ℝ)⌋₊ := (Finset.mem_Icc.mp hk).2
    have hk_jmin : j_min ≤ k := by omega
    have hk16 : 16 ≤ k := le_trans (le_max_left _ _) hk_jmin
    have h1_sc : 1 / syrLILScale k ≤ ε / 2 := by
      have hsc_pos := syrLILScale_pos_st hk16
      rw [div_le_iff₀ hsc_pos, syrLILScale_eq_log2_mul_walkLILScale]
      have hll16 : 0 < Real.log (Real.log (16 : ℝ)) := by
        simpa only [Nat.cast_ofNat] using log_log_pos_of_ge_16_st (by decide : 16 ≤ 16)
      have hll_k : Real.log (Real.log (16 : ℝ)) ≤ Real.log (Real.log (k : ℝ)) :=
        Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) (by exact_mod_cast hk16))
      have hk_ge : (2 / (ε * Real.log 2)) ^ 2 / (4 * Real.log (Real.log (16 : ℝ))) ≤ (k : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by have : ⌈(2 / (ε * Real.log 2)) ^ 2 / (4 * Real.log (Real.log (16 : ℝ)))⌉₊ + 1 ≤ j_min := le_max_right _ _; omega))
      have hsq : (2 / (ε * Real.log 2)) ^ 2 ≤ walkLILScale k ^ 2 := by
        unfold walkLILScale; rw [Real.sq_sqrt (by have := log_log_pos_of_ge_16_st hk16; positivity)]
        have h1 := (div_le_iff₀ (by positivity : 0 < 4 * Real.log (Real.log (16 : ℝ)))).mp hk_ge
        have h2 : (k : ℝ) * (4 * Real.log (Real.log (16 : ℝ))) ≤ 4 * (k : ℝ) * Real.log (Real.log (k : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hll_k (by positivity : (0 : ℝ) ≤ 4 * (k : ℝ))
          linarith only [this, show (k : ℝ) * (4 * Real.log (Real.log (16 : ℝ))) = 4 * (k : ℝ) * Real.log (Real.log (16 : ℝ)) by ring]
        exact le_trans h1 h2
      have hrt : 2 / (ε * Real.log 2) ≤ walkLILScale k := by
        have hnn1 : 0 ≤ 2 / (ε * Real.log 2) := by positivity
        have hnn2 : 0 ≤ walkLILScale k := (walkLILScale_pos_st hk16).le
        nlinarith only [hsq, hnn1, hnn2]
      have h2 := (div_le_iff₀ (mul_pos hε log_two_pos_st)).mp hrt
      linarith only [h2]
    have hdiff := syrStrassenPath_sub_walk_le_st (Finset.mem_filter.mp hNO).2 hk16 zero_le_one
      (fun j hj => hlin j (le_trans hj hk_hi)) ht
    have htri := abs_sub_le (syrStrassenPath N k t)
      (seqLinInterp (fun j => 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) (t * (k : ℝ)) / walkLILScale k) (g t)
    linarith only [htri, hdiff, hgt t ht, h1_sc]
  have hbad_le : probOddIcc X (fun N => ¬ ((∃ k ∈ Finset.Icc (⌊(Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ + d) ⌊c * Real.log (X : ℝ)⌋₊,
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          |seqLinInterp (fun j => 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) (t * (k : ℝ)) / walkLILScale k - g t| ≤ ε / 2) ∧
      (∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
        Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2) ≤ 1))) ≤ γ := by
    rw [probOddIcc_compl_st (by omega : 1 ≤ X)]
    have h1 := abs_lt.mp (by simpa only [Real.dist_eq] using hX₁ X (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX))
    linarith only [h1.1, hγ]
  exact le_trans hmono hbad_le

/-- **Combined Unconditional Syracuse Functional Strassen LIL on `oddIcc X` (`4.82×` Past Terras)**. -/
theorem syracuse_strassen_odd_Icc {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun X => probOddIcc X (fun N =>
      ∀ k ∈ Finset.Icc ⌊(Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (X : ℝ)⌋₊,
        ∃ g : ℝ → ℝ, InStrassenBall g ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, |syrStrassenPath N k t - g t| ≤ ε))
      Filter.atTop (nhds 1) ∧
    ∀ {g : ℝ → ℝ}, InStrassenBall g →
      Filter.Tendsto (fun X => probOddIcc X (fun N =>
        ∃ k ∈ Finset.Icc ⌊(Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (X : ℝ)⌋₊,
          ∀ t ∈ Set.Icc (0 : ℝ) 1, |syrStrassenPath N k t - g t| ≤ ε))
        Filter.atTop (nhds 1) :=
  ⟨syracuse_strassen_upper_odd_Icc hc0 hc1 hε, fun hg => by
    simpa only [add_zero] using syracuse_strassen_lower_odd_Icc hg hc0 hc1 hε 0⟩

/-! #### Deterministic Time-Change Bridge to Compressed `T^k` (`α = 2`) & Standard `C^k` (`α = 3`) -/

private theorem one_le_syracuseVal_of_odd_st {m : ℕ} (hm : Odd m) : 1 ≤ syracuseVal m := by
  by_contra h0
  have hv0 : syracuseVal m = 0 := by omega
  have hfac := syracuseVal_mul_syracuseStep m
  rw [hv0, pow_zero, one_mul] at hfac
  have hodd_step : syracuseStep m % 2 = 1 := stripTwos_mod_two (by omega)
  rcases hm with ⟨k, rfl⟩
  omega

private theorem compIter_two_pow_mul_exact_st (v M : ℕ) {t : ℕ} (ht : t ≤ v) :
    compIter t (2 ^ v * M) = 2 ^ (v - t) * M := by
  induction v generalizing t with
  | zero =>
      have : t = 0 := by omega
      subst this; simp [compIter_zero]
  | succ v ih =>
      cases t with
      | zero => simp [compIter_zero]
      | succ t =>
          have hstep : compStep (2 * (2 ^ v * M)) = 2 ^ v * M := by
            unfold compStep; simp [Nat.mul_mod_right]
          rw [compIter_succ, pow_succ', mul_assoc, hstep, ih (by omega)]
          congr 2; omega

private theorem collatzIter_two_pow_mul_exact_st (v M : ℕ) {t : ℕ} (ht : t ≤ v) :
    collatzIter t (2 ^ v * M) = 2 ^ (v - t) * M := by
  induction v generalizing t with
  | zero =>
      have : t = 0 := by omega
      subst this; simp [collatzIter_zero]
  | succ v ih =>
      cases t with
      | zero => simp [collatzIter_zero]
      | succ t =>
          have hstep : collatzStep (2 * (2 ^ v * M)) = 2 ^ v * M := by
            unfold collatzStep; simp [Nat.mul_mod_right]
          rw [collatzIter_succ, pow_succ', mul_assoc, hstep, ih (by omega)]
          congr 2; omega

private theorem compIter_between_syracuse_st {N : ℕ} (hodd : Odd N) (j : ℕ) {d : ℕ}
    (hd1 : 1 ≤ d) (hdv : d ≤ syracuseVal (syracuseIter j N)) :
    compIter ((syracuseVals j N).sum + d) N =
      2 ^ (syracuseVal (syracuseIter j N) - d) * syracuseIter (j + 1) N := by
  have hodd_mod : N % 2 = 1 := Nat.odd_iff.mp hodd
  have hj_odd : Odd (syracuseIter j N) := syracuseIter_odd hodd j
  have hj_mod : syracuseIter j N % 2 = 1 := Nat.odd_iff.mp hj_odd
  rw [add_comm, compIter_add, compIter_syracuseVals_eq hodd_mod j]
  have hd_eq : (d - 1) + 1 = d := by omega
  rw [← hd_eq, compIter_succ]
  have hstep : compStep (syracuseIter j N) = 2 ^ (syracuseVal (syracuseIter j N) - 1) * syracuseIter (j + 1) N := by
    rw [syracuseIter_succ']
    have hfac := syracuseVal_mul_syracuseStep (syracuseIter j N)
    have hv1 : 1 ≤ syracuseVal (syracuseIter j N) := one_le_syracuseVal_of_odd_st hj_odd
    have hpow : 2 ^ syracuseVal (syracuseIter j N) = 2 * 2 ^ (syracuseVal (syracuseIter j N) - 1) := by
      conv_lhs => rw [show syracuseVal (syracuseIter j N) = (syracuseVal (syracuseIter j N) - 1) + 1 by omega, pow_succ']
    unfold compStep; simp only [hj_mod, one_ne_zero, ↓reduceIte]
    rw [← hfac, hpow, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
  rw [hstep, compIter_two_pow_mul_exact_st _ _ (by omega)]
  congr 2; omega

private theorem collatzIter_between_syracuse_st {N : ℕ} (hodd : Odd N) (j : ℕ) {d : ℕ}
    (hd1 : 1 ≤ d) (hdv : d ≤ 1 + syracuseVal (syracuseIter j N)) :
    collatzIter (j + (syracuseVals j N).sum + d) N =
      2 ^ (1 + syracuseVal (syracuseIter j N) - d) * syracuseIter (j + 1) N := by
  have hodd_mod : N % 2 = 1 := Nat.odd_iff.mp hodd
  have hj_odd : Odd (syracuseIter j N) := syracuseIter_odd hodd j
  have hj_mod : syracuseIter j N % 2 = 1 := Nat.odd_iff.mp hj_odd
  rw [add_comm, collatzIter_add, collatzIter_syracuseVals_eq hodd_mod j]
  have hd_eq : (d - 1) + 1 = d := by omega
  rw [← hd_eq, collatzIter_succ]
  have hstep : collatzStep (syracuseIter j N) = 2 ^ syracuseVal (syracuseIter j N) * syracuseIter (j + 1) N := by
    rw [syracuseIter_succ']
    unfold collatzStep; simp only [hj_mod, one_ne_zero, ↓reduceIte]
    exact (syracuseVal_mul_syracuseStep (syracuseIter j N)).symm
  rw [hstep, collatzIter_two_pow_mul_exact_st _ _ (by omega)]
  congr 2; omega

/-- Helper: locate the unique step `j ∈ [1, j_hi]` with `τ (j - 1) < r ≤ τ j` for strictly increasing `τ` with `τ 0 = 0`. -/
private theorem exists_clock_step_st (τ : ℕ → ℕ) (h0 : τ 0 = 0)
    {j_hi r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ τ j_hi) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ j_hi ∧ τ (j - 1) < r ∧ r ≤ τ j := by
  induction j_hi with
  | zero => rw [h0] at hr; omega
  | succ m ih =>
      by_cases hle : r ≤ τ m
      · rcases ih hle with ⟨j, hj1, hjm, hlt, hjr⟩
        exact ⟨j, hj1, by omega, hlt, hjr⟩
      · exact ⟨m + 1, by omega, le_rfl, by simp only [Nat.add_sub_cancel]; omega, hr⟩

/-- **Abstract Deterministic Time-Change Path Transfer (`timeChange_strassen_det_st`)**:
handles BOTH Compressed `T^k` (`α = 2`, `C_map = log 3 / 2`) and Standard `C^k` (`α = 3`, `C_map = log 6 / 3`)
in ONE unified 110-line theorem! -/
private theorem timeChange_strassen_det_st {α : ℕ} (hα2 : 2 ≤ α) (hα3 : α ≤ 3)
    {C_map : ℝ} (hC_pos : 0 < C_map) (hC_ge : 1 / 2 ≤ C_map)
    {W drift : ℕ → ℝ} {τ : ℕ → ℕ} {g : ℝ → ℝ} (hg : InStrassenBall g)
    {j_hi k : ℕ} {ε ε₁ : ℝ}
    (hε₁_pos : 0 < ε₁) (hε₁_le : ε₁ ≤ 1 / 16) (hε_ge : 16 * ε₁ ≤ ε)
    (hj_big : 1000000 ≤ j_hi) (hk_big : 1000000 ≤ k)
    (_hW0 : W 0 = 0) (hd0 : drift 0 = 0) (hτ0 : τ 0 = 0)
    (_hτ_inc : ∀ j, τ j < τ (j + 1))
    (hτ_dev : ∀ j ≤ j_hi, |(τ j : ℝ) - (α : ℝ) * (j : ℝ)| = |W j|)
    (hτ_jump : ∀ j < j_hi, ((τ (j + 1) - τ j : ℕ) : ℝ) ≤ 3 + |W (j + 1) - W j|)
    (hdrift_step : ∀ j, 1 ≤ j → j ≤ j_hi → ∀ r, τ (j - 1) < r → r ≤ τ j →
      |drift r - (C_map * W j + C_map * ((τ j - r : ℕ) : ℝ))| ≤ 1)
    (hwalk : ∀ u ∈ Set.Icc (0 : ℝ) 1, |seqLinInterp W (u * (j_hi : ℝ)) / walkLILScale j_hi - g u| ≤ ε₁)
    (hk_le_τ : k ≤ τ j_hi)
    (hk_close : |(α : ℝ) * (j_hi : ℝ) - (k : ℝ)| ≤ 12 * walkLILScale j_hi + 32)
    (hratio_small : walkLILScale j_hi / (j_hi : ℝ) ≤ ε₁ ^ 2 / 256)
    (hinv_rt : 1 / Real.sqrt (j_hi : ℝ) ≤ ε₁ / 16)
    (hinv_rtk : 1 / Real.sqrt (k : ℝ) ≤ ε₁ / 16)
    (hinv_sc : 1 / walkLILScale j_hi ≤ ε₁ / 16)
    (hinv_log : 1 / Real.log (j_hi : ℝ) ≤ ε₁ / 2) :
    let sc_k : ℝ := C_map * Real.sqrt ((4 / (α : ℝ)) * (k : ℝ) * Real.log (Real.log (k : ℝ)))
    ∀ t ∈ Set.Icc (0 : ℝ) 1, |seqLinInterp drift (t * (k : ℝ)) / sc_k - g t| ≤ ε := by
  intro sc_k
  have hα_pos : (0 : ℝ) < (α : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_pos : (0 : ℝ) < (j_hi : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj16 : 16 ≤ j_hi := by omega
  have hk16 : 16 ≤ k := by omega
  have hsc_j_pos : 0 < walkLILScale j_hi := walkLILScale_pos_st hj16
  have hsc_j_ge1 : 1 ≤ walkLILScale j_hi := by
    have := (div_le_iff₀ hsc_j_pos).mp hinv_sc; nlinarith only [this, hε₁_le, hsc_j_pos]
  set sk_w : ℝ := Real.sqrt ((4 / (α : ℝ)) * (k : ℝ) * Real.log (Real.log (k : ℝ)))
  have hll_k_pos : 0 < Real.log (Real.log (k : ℝ)) := log_log_pos_of_ge_16_st hk16
  have hll_j_pos : 0 < Real.log (Real.log (j_hi : ℝ)) := log_log_pos_of_ge_16_st hj16
  have hskw_pos : 0 < sk_w := Real.sqrt_pos.mpr (by positivity)
  have hsc_k_pos : 0 < sc_k := mul_pos hC_pos hskw_pos
  have hαR_le3 : (α : ℝ) ≤ 3 := by exact_mod_cast hα3
  have hαR_ge2 : (2 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα2
  have hW_pt : ∀ j ≤ j_hi, |W j / walkLILScale j_hi - g ((j : ℝ) / (j_hi : ℝ))| ≤ ε₁ := fun j hj => by
    have h1 := hwalk ((j : ℝ) / (j_hi : ℝ)) ⟨by positivity, (div_le_one hj_pos).mpr (Nat.cast_le.mpr hj)⟩
    rwa [div_mul_cancel₀ _ hj_pos.ne', seqLinInterp_nat] at h1
  have hW_bd : ∀ j ≤ j_hi, |W j| ≤ 2 * walkLILScale j_hi := fun j hj => by
    have h1 := hW_pt j hj
    have hg1 := hg.abs_le_one (by positivity) ((div_le_one hj_pos).mpr (Nat.cast_le.mpr hj))
    have h2 : |W j / walkLILScale j_hi| ≤ 2 := by
      have htri := abs_sub_le (W j / walkLILScale j_hi) (g ((j : ℝ) / (j_hi : ℝ))) 0
      rw [sub_zero, sub_zero] at htri; linarith only [htri, hg1, h1, hε₁_le]
    rw [abs_div, abs_of_pos hsc_j_pos, div_le_iff₀ hsc_j_pos] at h2; exact h2
  have hαj_k_rel : |(α : ℝ) * (j_hi : ℝ) - (k : ℝ)| / (j_hi : ℝ) ≤ ε₁ ^ 2 / 4 := by
    have h32 : (32 : ℝ) / (j_hi : ℝ) ≤ ε₁ ^ 2 / 8 := by
      have h1' : 32 / (j_hi : ℝ) ≤ 32 * (walkLILScale j_hi / (j_hi : ℝ)) := by
        rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by linarith only [hsc_j_ge1]) hj_pos.le
      nlinarith only [h1', hratio_small]
    calc |(α : ℝ) * (j_hi : ℝ) - (k : ℝ)| / (j_hi : ℝ)
        ≤ (12 * walkLILScale j_hi + 32) / (j_hi : ℝ) := div_le_div_of_nonneg_right hk_close hj_pos.le
      _ = 12 * (walkLILScale j_hi / (j_hi : ℝ)) + 32 / (j_hi : ℝ) := by ring
      _ ≤ 12 * (ε₁ ^ 2 / 256) + ε₁ ^ 2 / 8 := by linarith only [hratio_small, h32]
      _ ≤ ε₁ ^ 2 / 4 := by nlinarith only [sq_nonneg ε₁]
  have hk_ge_j : (j_hi : ℝ) ≤ (k : ℝ) := by
    have h1 := (div_le_iff₀ hj_pos).mp hαj_k_rel
    have h2 := (abs_le.mp h1).2
    have h3 : ε₁ ^ 2 / 4 ≤ 1 := by nlinarith only [hε₁_pos, hε₁_le]
    nlinarith only [h2, h3, hαR_ge2, hj_pos]
  have hk_le_4j : (k : ℝ) ≤ 4 * (j_hi : ℝ) := by
    have h1 := (div_le_iff₀ hj_pos).mp hαj_k_rel
    have h2 := (abs_le.mp h1).1
    have h3 : ε₁ ^ 2 / 4 ≤ 1 := by nlinarith only [hε₁_pos, hε₁_le]
    nlinarith only [h2, h3, hαR_le3, hj_pos]
  have hlogj_ge10 : 10 ≤ Real.log (j_hi : ℝ) := by
    have h1 : Real.exp 10 < (j_hi : ℝ) := by
      have he : Real.exp 1 < 3 := by linarith only [Real.exp_one_lt_d9]
      have h10 : Real.exp 10 < 60000 := by
        rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        calc Real.exp 1 ^ 10 < 3 ^ 10 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by decide)
          _ < 60000 := by norm_num
      have hjR : (1000000 : ℝ) ≤ (j_hi : ℝ) := by exact_mod_cast hj_big
      linarith only [h10, hjR]
    have h2 := Real.log_lt_log (Real.exp_pos 10) h1; rw [Real.log_exp] at h2; exact h2.le
  have hlogk_ge10 : 10 ≤ Real.log (k : ℝ) :=
    le_trans hlogj_ge10 (Real.log_le_log hj_pos hk_ge_j)
  have hll_ratio : |Real.log (Real.log (k : ℝ)) / Real.log (Real.log (j_hi : ℝ)) - 1| ≤ ε₁ / 2 := by
    have h1 : Real.log (Real.log (j_hi : ℝ)) ≤ Real.log (Real.log (k : ℝ)) :=
      Real.log_le_log (by linarith only [hlogj_ge10]) (Real.log_le_log hj_pos hk_ge_j)
    have h2 : Real.log (Real.log (k : ℝ)) ≤ Real.log (Real.log (j_hi : ℝ)) + Real.log 4 / Real.log (j_hi : ℝ) := by
      have ha : Real.log (k : ℝ) ≤ Real.log (j_hi : ℝ) + Real.log 4 := by
        have := Real.log_le_log hk_pos hk_le_4j; rwa [Real.log_mul (by norm_num) hj_pos.ne', add_comm] at this
      have hb : Real.log (Real.log (k : ℝ)) - Real.log (Real.log (j_hi : ℝ)) =
          Real.log (Real.log (k : ℝ) / Real.log (j_hi : ℝ)) :=
        (Real.log_div (by linarith only [hlogk_ge10]) (by linarith only [hlogj_ge10])).symm
      have hc : Real.log (Real.log (k : ℝ) / Real.log (j_hi : ℝ)) ≤ Real.log (k : ℝ) / Real.log (j_hi : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (by linarith only [hlogk_ge10]) (by linarith only [hlogj_ge10]))
      have hd : Real.log (k : ℝ) / Real.log (j_hi : ℝ) - 1 ≤ Real.log 4 / Real.log (j_hi : ℝ) := by
        rw [show Real.log (k : ℝ) / Real.log (j_hi : ℝ) - 1 = (Real.log (k : ℝ) - Real.log (j_hi : ℝ)) / Real.log (j_hi : ℝ) by
          field_simp [show Real.log (j_hi : ℝ) ≠ 0 by linarith only [hlogj_ge10]]]
        exact div_le_div_of_nonneg_right (by linarith only [ha]) (by linarith only [hlogj_ge10])
      linarith only [hb, hc, hd]
    have hlog4_le : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith only [Real.log_two_lt_d9]
    have hllj_ge2 : 2 ≤ Real.log (Real.log (j_hi : ℝ)) := by
      have h := Real.log_le_log (Real.exp_pos 2) (show Real.exp 2 ≤ Real.log (j_hi : ℝ) by
        have he : Real.exp 1 < 3 := by linarith only [Real.exp_one_lt_d9]
        have hsq : Real.exp 2 < 9 := by rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith only [he, Real.exp_pos 1]
        linarith only [hsq, hlogj_ge10])
      rwa [Real.log_exp] at h
    rw [abs_le]; constructor
    · have : 1 ≤ Real.log (Real.log (k : ℝ)) / Real.log (Real.log (j_hi : ℝ)) := (one_le_div hll_j_pos).mpr h1
      linarith only [this, hε₁_pos]
    · rw [sub_le_iff_le_add, div_le_iff₀ hll_j_pos]
      have h3 : Real.log 4 / Real.log (j_hi : ℝ) ≤ 2 * (ε₁ / 2) := by
        have := mul_le_mul hlog4_le hinv_log (by positivity) (by norm_num)
        linarith only [this, show Real.log 4 * (1 / Real.log (j_hi : ℝ)) = Real.log 4 / Real.log (j_hi : ℝ) by ring]
      nlinarith only [h2, h3, hllj_ge2, hε₁_pos]
  have hsk_rat : |sk_w / walkLILScale j_hi - 1| ≤ ε₁ := by
    have hk_rat : |(k : ℝ) / ((α : ℝ) * (j_hi : ℝ)) - 1| ≤ ε₁ / 4 := by
      have h1 : (k : ℝ) / ((α : ℝ) * (j_hi : ℝ)) - 1 = -(((α : ℝ) * (j_hi : ℝ) - (k : ℝ)) / (j_hi : ℝ)) / (α : ℝ) := by
        field_simp [hα_pos.ne', hj_pos.ne']; ring
      rw [h1, abs_div, abs_neg, abs_div, abs_of_pos hα_pos, abs_of_pos hj_pos, div_le_iff₀ hα_pos]
      have h2 : ε₁ ^ 2 / 4 ≤ ε₁ / 2 := by nlinarith only [hε₁_pos, hε₁_le]
      have h3 : |(α : ℝ) * (j_hi : ℝ) - (k : ℝ)| / (j_hi : ℝ) ≤ ε₁ / 2 := le_trans hαj_k_rel h2
      nlinarith only [h3, hαR_ge2, hε₁_pos]
    have hsq_eq : (sk_w / walkLILScale j_hi) ^ 2 =
        ((k : ℝ) / ((α : ℝ) * (j_hi : ℝ))) * (Real.log (Real.log (k : ℝ)) / Real.log (Real.log (j_hi : ℝ))) := by
      rw [div_pow]; dsimp only [sk_w]; unfold walkLILScale
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [hα_pos.ne', hj_pos.ne', hll_j_pos.ne']
    have hsq_bd : |(sk_w / walkLILScale j_hi) ^ 2 - 1| ≤ ε₁ := by
      rw [hsq_eq]
      have ha := abs_le.mp hk_rat
      have hb := abs_le.mp hll_ratio
      rw [abs_le]; constructor
      · have h1 := mul_le_mul (show 1 - ε₁ / 4 ≤ (k : ℝ) / ((α : ℝ) * (j_hi : ℝ)) by linarith only [ha.1])
          (show 1 - ε₁ / 2 ≤ Real.log (Real.log (k : ℝ)) / Real.log (Real.log (j_hi : ℝ)) by linarith only [hb.1])
          (by linarith only [hε₁_le]) (by positivity)
        nlinarith only [h1, hε₁_pos, hε₁_le]
      · have h1 := mul_le_mul (show (k : ℝ) / ((α : ℝ) * (j_hi : ℝ)) ≤ 1 + ε₁ / 4 by linarith only [ha.2])
          (show Real.log (Real.log (k : ℝ)) / Real.log (Real.log (j_hi : ℝ)) ≤ 1 + ε₁ / 2 by linarith only [hb.2])
          (by positivity) (by linarith only [hε₁_pos])
        nlinarith only [h1, hε₁_pos, hε₁_le]
    have hpos : 0 ≤ sk_w / walkLILScale j_hi := div_nonneg hskw_pos.le hsc_j_pos.le
    have hfac : |(sk_w / walkLILScale j_hi) ^ 2 - 1| = |sk_w / walkLILScale j_hi - 1| * (sk_w / walkLILScale j_hi + 1) := by
      rw [show (sk_w / walkLILScale j_hi) ^ 2 - 1 = (sk_w / walkLILScale j_hi - 1) * (sk_w / walkLILScale j_hi + 1) by ring,
        abs_mul, abs_of_pos (show 0 < sk_w / walkLILScale j_hi + 1 by linarith only [hpos])]
    rw [hfac] at hsq_bd
    nlinarith only [hsq_bd, hpos, abs_nonneg (sk_w / walkLILScale j_hi - 1)]
  have hsc_inv_le2 : walkLILScale j_hi / sk_w ≤ 2 := by
    have h1 : 1 / 2 ≤ sk_w / walkLILScale j_hi := by linarith only [(abs_le.mp hsk_rat).1, hε₁_le]
    rw [div_le_iff₀ hskw_pos]; have h2 := (le_div_iff₀ hsc_j_pos).mp h1; linarith only [h2]
  have hsc_inv_diff : |walkLILScale j_hi / sk_w - 1| ≤ 2 * ε₁ := by
    have h1 : walkLILScale j_hi / sk_w - 1 = -(sk_w / walkLILScale j_hi - 1) * (walkLILScale j_hi / sk_w) := by
      field_simp [hskw_pos.ne', hsc_j_pos.ne']; ring
    rw [h1, abs_mul, abs_neg, abs_of_pos (div_pos hsc_j_pos hskw_pos)]
    nlinarith only [hsk_rat, hsc_inv_le2, abs_nonneg (sk_w / walkLILScale j_hi - 1), div_pos hsc_j_pos hskw_pos]
  -- Pointwise integer bound: for EVERY `r ≤ k`, `|drift r / sc_k - g (r / k)| ≤ 14 * ε₁`.
  have hpt : ∀ r ≤ k, |drift r / sc_k - g ((r : ℝ) / (k : ℝ))| ≤ 14 * ε₁ := by
    intro r hrk
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · rw [hd0, zero_div, Nat.cast_zero, zero_div, hg.1, sub_self, abs_zero]; linarith only [hε₁_pos]
    · obtain ⟨j, hj1, hjj, hτ_lo, hτ_hi⟩ := exists_clock_step_st τ hτ0 hr_pos (le_trans hrk hk_le_τ)
      have hj0 : 0 ≤ (j : ℝ) / (j_hi : ℝ) := by positivity
      have hj1' : (j : ℝ) / (j_hi : ℝ) ≤ 1 := (div_le_one hj_pos).mpr (Nat.cast_le.mpr hjj)
      have hr0 : 0 ≤ (r : ℝ) / (k : ℝ) := by positivity
      have hr1' : (r : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (Nat.cast_le.mpr hrk)
      -- 1. Linearization error `|drift r / sc_k - (W j / sk_w + (τ j - r) / sk_w)| ≤ ε₁ / 4`:
      have hlin_err : |drift r / sc_k - (W j / sk_w + ((τ j - r : ℕ) : ℝ) / sk_w)| ≤ ε₁ / 4 := by
        have h1 := hdrift_step j hj1 hjj r hτ_lo hτ_hi
        have hsc_eq' : sc_k = C_map * sk_w := rfl
        have hfac : drift r / sc_k - (W j / sk_w + ((τ j - r : ℕ) : ℝ) / sk_w) =
            (drift r - (C_map * W j + C_map * ((τ j - r : ℕ) : ℝ))) / sc_k := by
          rw [hsc_eq']; field_simp [hC_pos.ne', hskw_pos.ne']
        rw [hfac, abs_div, abs_of_pos hsc_k_pos]
        have hsc_le : 1 / sc_k ≤ 4 / walkLILScale j_hi := by
          rw [hsc_eq']
          have hlo : walkLILScale j_hi / 4 ≤ C_map * sk_w := by
            have hsk_lo : walkLILScale j_hi / 2 ≤ sk_w := by
              have := (div_le_iff₀ hskw_pos).mp hsc_inv_le2; linarith only [this]
            nlinarith only [hC_ge, hsk_lo, hsc_j_pos]
          have hinv := one_div_le_one_div_of_le (by positivity) hlo
          linarith only [hinv, show 1 / (walkLILScale j_hi / 4) = 4 / walkLILScale j_hi by ring]
        calc |drift r - (C_map * W j + C_map * ((τ j - r : ℕ) : ℝ))| / sc_k
            ≤ 1 / sc_k := div_le_div_of_nonneg_right h1 hsc_k_pos.le
          _ ≤ 4 / walkLILScale j_hi := hsc_le
          _ ≤ ε₁ / 4 := by linarith only [hinv_sc, show 4 / walkLILScale j_hi = 4 * (1 / walkLILScale j_hi) by ring]
      -- 2. Single-step jump bound `(τ j - r) / walkLILScale j_hi ≤ 3 * ε₁`:
      have hjump_j : ((τ j - r : ℕ) : ℝ) / walkLILScale j_hi ≤ 3 * ε₁ := by
        have hle_step : ((τ j - r : ℕ) : ℝ) ≤ ((τ j - τ (j - 1) : ℕ) : ℝ) := by
          exact_mod_cast (show τ j - r ≤ τ j - τ (j - 1) by omega)
        have hstep_bd := hτ_jump (j - 1) (by omega)
        rw [Nat.sub_add_cancel hj1] at hstep_bd
        have hWdiff : |W j - W (j - 1)| / walkLILScale j_hi ≤ 2 * ε₁ + ε₁ / 16 := by
          have ha := hW_pt j hjj
          have hb := hW_pt (j - 1) (by omega)
          have harg : |(j : ℝ) / (j_hi : ℝ) - ((j - 1 : ℕ) : ℝ) / (j_hi : ℝ)| ≤ 1 / (j_hi : ℝ) := by
            rw [← sub_div, Nat.cast_sub hj1, Nat.cast_one, show (j : ℝ) - ((j : ℝ) - 1) = 1 by ring, abs_of_pos (by positivity)]
          have hg_step : |g ((j : ℝ) / (j_hi : ℝ)) - g (((j - 1 : ℕ) : ℝ) / (j_hi : ℝ))| ≤ ε₁ / 16 := by
            have hh := hg.holder_half hj0 hj1' (show (0 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) / (j_hi : ℝ) by positivity)
              ((div_le_one hj_pos).mpr (Nat.cast_le.mpr (by omega)))
            refine le_trans hh (le_trans (Real.sqrt_le_sqrt harg) ?_)
            rw [Real.sqrt_div zero_le_one, Real.sqrt_one]; exact hinv_rt
          rw [← abs_of_pos hsc_j_pos, ← abs_div, sub_div]
          have htri1 := abs_sub_le (W j / walkLILScale j_hi) (g ((j : ℝ) / (j_hi : ℝ))) (g (((j - 1 : ℕ) : ℝ) / (j_hi : ℝ)))
          have htri2 := abs_sub_le (W j / walkLILScale j_hi) (g (((j - 1 : ℕ) : ℝ) / (j_hi : ℝ))) (W (j - 1) / walkLILScale j_hi)
          rw [abs_sub_comm (g (((j - 1 : ℕ) : ℝ) / (j_hi : ℝ))) (W (j - 1) / walkLILScale j_hi)] at htri2
          linarith only [htri1, htri2, ha, hb, hg_step]
        have h1 : ((τ j - r : ℕ) : ℝ) / walkLILScale j_hi ≤ 3 / walkLILScale j_hi + |W j - W (j - 1)| / walkLILScale j_hi := by
          rw [← add_div]; exact div_le_div_of_nonneg_right (le_trans hle_step hstep_bd) hsc_j_pos.le
        linarith only [h1, hWdiff, hinv_sc, show 3 / walkLILScale j_hi = 3 * (1 / walkLILScale j_hi) by ring, hε₁_pos]
      have hjump_sk : ((τ j - r : ℕ) : ℝ) / sk_w ≤ 6 * ε₁ := by
        have h1 : ((τ j - r : ℕ) : ℝ) / sk_w = (((τ j - r : ℕ) : ℝ) / walkLILScale j_hi) * (walkLILScale j_hi / sk_w) := by
          field_simp [hskw_pos.ne', hsc_j_pos.ne']
        rw [h1]; nlinarith only [hjump_j, hsc_inv_le2, show (0 : ℝ) ≤ ((τ j - r : ℕ) : ℝ) / walkLILScale j_hi by positivity]
      -- 3. Scale diff `|W j / sk_w - W j / walkLILScale j_hi| ≤ 4 * ε₁`:
      have hsc_diff : |W j / sk_w - W j / walkLILScale j_hi| ≤ 4 * ε₁ := by
        have h1 : W j / sk_w - W j / walkLILScale j_hi = (W j / walkLILScale j_hi) * (walkLILScale j_hi / sk_w - 1) := by
          field_simp [hskw_pos.ne', hsc_j_pos.ne']
        rw [h1, abs_mul]
        have h2 : |W j / walkLILScale j_hi| ≤ 2 := by
          rw [abs_div, abs_of_pos hsc_j_pos, div_le_iff₀ hsc_j_pos]; exact hW_bd j hjj
        nlinarith only [h2, hsc_inv_diff, abs_nonneg (W j / walkLILScale j_hi), hε₁_pos]
      -- 4. Time-change shift `|g (j / j_hi) - g (r / k)| ≤ ε₁ / 2`:
      have hg_shift : |g ((j : ℝ) / (j_hi : ℝ)) - g ((r : ℝ) / (k : ℝ))| ≤ ε₁ / 2 := by
        have hnum : |(r : ℝ) - (j : ℝ) / (j_hi : ℝ) * (k : ℝ)| ≤ 50 * walkLILScale j_hi := by
          have hid : (r : ℝ) - (j : ℝ) / (j_hi : ℝ) * (k : ℝ) =
              -((τ j - r : ℕ) : ℝ) + ((τ j : ℝ) - (α : ℝ) * (j : ℝ)) + ((j : ℝ) / (j_hi : ℝ)) * ((α : ℝ) * (j_hi : ℝ) - (k : ℝ)) := by
            rw [Nat.cast_sub hτ_hi]; field_simp [hj_pos.ne']; ring
          rw [hid]
          have h1 : |-((τ j - r : ℕ) : ℝ)| ≤ walkLILScale j_hi := by
            rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
            have := (div_le_iff₀ hsc_j_pos).mp hjump_j
            nlinarith only [this, hε₁_le, hsc_j_pos]
          have h2 : |(τ j : ℝ) - (α : ℝ) * (j : ℝ)| ≤ 2 * walkLILScale j_hi := by
            rw [hτ_dev j hjj]; exact hW_bd j hjj
          have h3 : |((j : ℝ) / (j_hi : ℝ)) * ((α : ℝ) * (j_hi : ℝ) - (k : ℝ))| ≤ 44 * walkLILScale j_hi := by
            rw [abs_mul, abs_of_nonneg hj0]
            have ha := mul_le_mul hj1' hk_close (abs_nonneg _) zero_le_one
            linarith only [ha, hsc_j_ge1]
          have htri1 := abs_add_le (-((τ j - r : ℕ) : ℝ) + ((τ j : ℝ) - (α : ℝ) * (j : ℝ))) (((j : ℝ) / (j_hi : ℝ)) * ((α : ℝ) * (j_hi : ℝ) - (k : ℝ)))
          have htri2 := abs_add_le (-((τ j - r : ℕ) : ℝ)) ((τ j : ℝ) - (α : ℝ) * (j : ℝ))
          linarith only [htri1, htri2, h1, h2, h3, hsc_j_pos]
        have hdist : |(j : ℝ) / (j_hi : ℝ) - (r : ℝ) / (k : ℝ)| ≤ (ε₁ / 2) ^ 2 := by
          rw [abs_sub_comm]
          have hfac : (r : ℝ) / (k : ℝ) - (j : ℝ) / (j_hi : ℝ) = ((r : ℝ) - (j : ℝ) / (j_hi : ℝ) * (k : ℝ)) / (k : ℝ) := by
            field_simp [hk_pos.ne']
          rw [hfac, abs_div, abs_of_pos hk_pos]
          calc |(r : ℝ) - (j : ℝ) / (j_hi : ℝ) * (k : ℝ)| / (k : ℝ)
              ≤ (50 * walkLILScale j_hi) / (j_hi : ℝ) :=
                le_trans (div_le_div_of_nonneg_right hnum hk_pos.le)
                  (div_le_div_of_nonneg_left (by positivity) hj_pos hk_ge_j)
            _ = 50 * (walkLILScale j_hi / (j_hi : ℝ)) := by ring
            _ ≤ 50 * (ε₁ ^ 2 / 256) := mul_le_mul_of_nonneg_left hratio_small (by norm_num)
            _ ≤ (ε₁ / 2) ^ 2 := by nlinarith only [sq_nonneg ε₁]
        calc |g ((j : ℝ) / (j_hi : ℝ)) - g ((r : ℝ) / (k : ℝ))|
            ≤ Real.sqrt |(j : ℝ) / (j_hi : ℝ) - (r : ℝ) / (k : ℝ)| := hg.holder_half hj0 hj1' hr0 hr1'
          _ ≤ Real.sqrt ((ε₁ / 2) ^ 2) := Real.sqrt_le_sqrt hdist
          _ = ε₁ / 2 := Real.sqrt_sq (by positivity)
      have htri1 := abs_sub_le (drift r / sc_k) (W j / sk_w + ((τ j - r : ℕ) : ℝ) / sk_w) (W j / sk_w)
      have htri2 := abs_sub_le (drift r / sc_k) (W j / sk_w) (W j / walkLILScale j_hi)
      have htri3 := abs_sub_le (drift r / sc_k) (W j / walkLILScale j_hi) (g ((j : ℝ) / (j_hi : ℝ)))
      have htri4 := abs_sub_le (drift r / sc_k) (g ((j : ℝ) / (j_hi : ℝ))) (g ((r : ℝ) / (k : ℝ)))
      have hjp : |W j / sk_w + ((τ j - r : ℕ) : ℝ) / sk_w - W j / sk_w| ≤ 6 * ε₁ := by
        rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]; exact hjump_sk
      linarith only [htri1, htri2, htri3, htri4, hlin_err, hjp, hsc_diff, hW_pt j hjj, hg_shift, hε₁_pos]
  -- Interpolate from integer points `r ≤ k` to arbitrary `t ∈ [0, 1]`:
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · have hz := seqLinInterp_nat drift 0
    rw [Nat.cast_zero, hd0] at hz
    rw [zero_mul, hz, zero_div, hg.1, sub_self, abs_zero]; linarith only [hε₁_pos, hε_ge]
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt1
  · rw [one_mul, seqLinInterp_nat]
    have h1 := hpt k le_rfl; rw [div_self hk_pos.ne'] at h1; linarith only [h1, hε₁_pos, hε_ge]
  · set q := ⌊t * (k : ℝ)⌋₊
    have hq_lt_k : q < k := (Nat.floor_lt (mul_nonneg ht.1 hk_pos.le)).mpr (by nlinarith only [ht_lt1, hk_pos])
    set αt := t * (k : ℝ) - (q : ℝ)
    have hα0 : 0 ≤ αt := sub_nonneg.mpr (Nat.floor_le (mul_nonneg ht.1 hk_pos.le))
    have hα1 : αt ≤ 1 := by have := Nat.lt_floor_add_one (t * (k : ℝ)); dsimp only [αt, q]; linarith only [this]
    have hlin : seqLinInterp drift (t * (k : ℝ)) / sc_k =
        (1 - αt) * (drift q / sc_k) + αt * (drift (q + 1) / sc_k) := by
      unfold seqLinInterp
      have hnotle : ¬ (t * (k : ℝ) ≤ 0) := not_le.mpr (mul_pos ht_pos hk_pos)
      simp only [hnotle, ↓reduceIte]; dsimp only [αt, q]; ring
    have hdist0 : |(q : ℝ) / (k : ℝ) - t| ≤ 1 / (k : ℝ) := by
      have h1 : (q : ℝ) ≤ t * (k : ℝ) := Nat.floor_le (mul_nonneg ht.1 hk_pos.le)
      have h2 : t * (k : ℝ) < (q : ℝ) + 1 := Nat.lt_floor_add_one (t * (k : ℝ))
      rw [abs_le]; constructor
      · have h3 := (le_div_iff₀ hk_pos).mpr h2.le; rw [add_div] at h3; linarith only [h3]
      · have h3 := (div_le_iff₀ hk_pos).mpr h1; linarith only [h3, show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity]
    have hdist1 : |((q + 1 : ℕ) : ℝ) / (k : ℝ) - t| ≤ 1 / (k : ℝ) := by
      have h1 : (q : ℝ) ≤ t * (k : ℝ) := Nat.floor_le (mul_nonneg ht.1 hk_pos.le)
      have h2 : t * (k : ℝ) < (q : ℝ) + 1 := Nat.lt_floor_add_one (t * (k : ℝ))
      rw [abs_le, Nat.cast_add, Nat.cast_one, add_div]; constructor
      · have h3 := (le_div_iff₀ hk_pos).mpr h2.le; rw [add_div] at h3; linarith only [h3, show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity]
      · have h3 := (div_le_iff₀ hk_pos).mpr h1; linarith only [h3]
    have hg0 : |g ((q : ℝ) / (k : ℝ)) - g t| ≤ ε₁ / 16 := by
      have h := hg.holder_half (by positivity) ((div_le_one hk_pos).mpr (Nat.cast_le.mpr hq_lt_k.le)) ht.1 ht.2
      rw [show 1 / Real.sqrt (k : ℝ) = Real.sqrt (1 / (k : ℝ)) by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]] at hinv_rtk
      exact le_trans h (le_trans (Real.sqrt_le_sqrt hdist0) hinv_rtk)
    have hg1 : |g (((q + 1 : ℕ) : ℝ) / (k : ℝ)) - g t| ≤ ε₁ / 16 := by
      have h := hg.holder_half (by positivity) ((div_le_one hk_pos).mpr (Nat.cast_le.mpr hq_lt_k)) ht.1 ht.2
      rw [show 1 / Real.sqrt (k : ℝ) = Real.sqrt (1 / (k : ℝ)) by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]] at hinv_rtk
      exact le_trans h (le_trans (Real.sqrt_le_sqrt hdist1) hinv_rtk)
    have ha0' : |drift q / sc_k - g t| ≤ 15 * ε₁ := by
      linarith only [abs_sub_le (drift q / sc_k) (g ((q : ℝ) / (k : ℝ))) (g t), hpt q hq_lt_k.le, hg0, hε₁_pos]
    have ha1' : |drift (q + 1) / sc_k - g t| ≤ 15 * ε₁ := by
      linarith only [abs_sub_le (drift (q + 1) / sc_k) (g (((q + 1 : ℕ) : ℝ) / (k : ℝ))) (g t), hpt (q + 1) hq_lt_k, hg1, hε₁_pos]
    rw [hlin, show (1 - αt) * (drift q / sc_k) + αt * (drift (q + 1) / sc_k) - g t =
        (1 - αt) * (drift q / sc_k - g t) + αt * (drift (q + 1) / sc_k - g t) by ring]
    have hconv : |(1 - αt) * (drift q / sc_k - g t) + αt * (drift (q + 1) / sc_k - g t)| ≤
        (1 - αt) * |drift q / sc_k - g t| + αt * |drift (q + 1) / sc_k - g t| := by
      calc _ ≤ |(1 - αt) * (drift q / sc_k - g t)| + |αt * (drift (q + 1) / sc_k - g t)| := abs_add_le _ _
        _ = (1 - αt) * |drift q / sc_k - g t| + αt * |drift (q + 1) / sc_k - g t| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith only [hα1]), abs_of_nonneg hα0]
    nlinarith only [hconv, ha0', ha1', hα0, hα1, hε₁_pos, hε_ge]

/-- Concrete specialization of `timeChange_strassen_det_st` to Compressed Collatz `T^k` (`α = 2`). -/
private theorem comp_strassen_of_syr_det_st {N j_hi k : ℕ} (hodd : Odd N)
    {g : ℝ → ℝ} (hg : InStrassenBall g) {ε ε₁ : ℝ}
    (hε₁_pos : 0 < ε₁) (hε₁_le : ε₁ ≤ 1 / 16) (hε_ge : 16 * ε₁ ≤ ε)
    (hj_big : 1000000 ≤ j_hi) (hk_big : 1000000 ≤ k)
    (hlin : ∀ j ≤ j_hi, Real.log (syracuseIter j N : ℝ) -
      (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2) ≤ 1)
    (hwalk : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |seqLinInterp (fun j => 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) (u * (j_hi : ℝ)) /
        walkLILScale j_hi - g u| ≤ ε₁)
    (hk_le_τ : k ≤ (syracuseVals j_hi N).sum)
    (hk_close : |2 * (j_hi : ℝ) - (k : ℝ)| ≤ 12 * walkLILScale j_hi + 32)
    (hratio_small : walkLILScale j_hi / (j_hi : ℝ) ≤ ε₁ ^ 2 / 256)
    (hinv_rt : 1 / Real.sqrt (j_hi : ℝ) ≤ ε₁ / 16)
    (hinv_rtk : 1 / Real.sqrt (k : ℝ) ≤ ε₁ / 16)
    (hinv_sc : 1 / walkLILScale j_hi ≤ ε₁ / 16)
    (hinv_log : 1 / Real.log (j_hi : ℝ) ≤ ε₁ / 2) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, |compStrassenPath N k t - g t| ≤ ε := by
  have hC_ge : (1 / 2 : ℝ) ≤ Real.log 3 / 2 := by
    have h3 : Real.exp 1 < 3 := by linarith only [Real.exp_one_lt_d9]
    have hlog3 : 1 < Real.log 3 := by have := Real.log_lt_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
    linarith only [hlog3]
  have hsc_eq : compStrassenScale k =
      (Real.log 3 / 2) * Real.sqrt ((4 / ((2 : ℕ) : ℝ)) * (k : ℝ) * Real.log (Real.log (k : ℝ))) := by
    unfold compStrassenScale; congr 2; norm_num
  have hτ_inc : ∀ j, (syracuseVals j N).sum < (syracuseVals (j + 1) N).sum := fun j => by
    rw [syracuseVals_sum_succ]
    have hj_odd : Odd (syracuseIter j N) := syracuseIter_odd hodd j
    have hv1 : 1 ≤ syracuseVal (syracuseIter j N) := one_le_syracuseVal_of_odd_st hj_odd
    omega
  have hτ_dev : ∀ j ≤ j_hi, |((syracuseVals j N).sum : ℝ) - ((2 : ℕ) : ℝ) * (j : ℝ)| =
      |2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)| := fun j _ => by
    rw [Nat.cast_ofNat, abs_sub_comm]
  have hτ_jump : ∀ j < j_hi, (((syracuseVals (j + 1) N).sum - (syracuseVals j N).sum : ℕ) : ℝ) ≤
      3 + |(2 * ((j + 1 : ℕ) : ℝ) - ((syracuseVals (j + 1) N).sum : ℝ)) -
           (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ))| := fun j _ => by
    have hle : (syracuseVals j N).sum ≤ (syracuseVals (j + 1) N).sum := (hτ_inc j).le
    rw [Nat.cast_sub hle]
    have h1 := le_abs_self (-((2 * ((j + 1 : ℕ) : ℝ) - ((syracuseVals (j + 1) N).sum : ℝ)) -
        (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ))))
    rw [abs_neg] at h1; rw [Nat.cast_add, Nat.cast_one] at h1 ⊢; linarith only [h1]
  have hdrift_step : ∀ j, 1 ≤ j → j ≤ j_hi → ∀ r, (syracuseVals (j - 1) N).sum < r → r ≤ (syracuseVals j N).sum →
      |compStrassenDrift r N - ((Real.log 3 / 2) * (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) +
        (Real.log 3 / 2) * (((syracuseVals j N).sum - r : ℕ) : ℝ))| ≤ 1 := by
    intro j hj1 hjj r hrlo hrhi
    set d : ℕ := r - (syracuseVals (j - 1) N).sum
    have hr_eq : r = (syracuseVals (j - 1) N).sum + d := by omega
    have hsum_j : (syracuseVals j N).sum = (syracuseVals (j - 1) N).sum + syracuseVal (syracuseIter (j - 1) N) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, syracuseVals_sum_succ]
    have hiter : compIter r N = 2 ^ ((syracuseVals j N).sum - r) * syracuseIter j N := by
      have h1 := compIter_between_syracuse_st hodd (j - 1) (d := d) (by omega) (by omega)
      rw [Nat.sub_add_cancel hj1] at h1
      rw [hr_eq, h1]; congr 2; omega
    have hsyr_pos : (0 : ℝ) < (syracuseIter j N : ℝ) := by
      have := syracuseIter_odd hodd j; rcases this with ⟨m, hm⟩; exact Nat.cast_pos.mpr (by omega)
    have hlog_comp : Real.log (compIter r N : ℝ) =
        (((syracuseVals j N).sum - r : ℕ) : ℝ) * Real.log 2 + Real.log (syracuseIter j N : ℝ) := by
      rw [hiter, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by positivity) hsyr_pos.ne', Real.log_pow]
    have h43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast; ring
    have hdiff_eq : compStrassenDrift r N - ((Real.log 3 / 2) * (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) +
          (Real.log 3 / 2) * (((syracuseVals j N).sum - r : ℕ) : ℝ)) =
        Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2) := by
      unfold compStrassenDrift
      rw [hlog_comp, Nat.cast_sub hrhi, h43]; ring
    rw [hdiff_eq]
    have hnn : 0 ≤ Real.log (syracuseIter j N : ℝ) -
        (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2) := by
      have h := syrDrift_sub_walk_nonneg_st (j := j) hodd
      rw [syrDrift_of_odd hodd, h43] at h; linarith only [h]
    rw [abs_of_nonneg hnn]; exact hlin j hjj
  have hmain := timeChange_strassen_det_st (α := 2) le_rfl (by omega) (by positivity) hC_ge hg
    hε₁_pos hε₁_le hε_ge hj_big hk_big (by simp [syracuseVals]) (by simp [compStrassenDrift, compIter_zero])
    (by simp [syracuseVals]) hτ_inc hτ_dev hτ_jump hdrift_step hwalk hk_le_τ
    (by simpa only [Nat.cast_ofNat] using hk_close) hratio_small hinv_rt hinv_rtk hinv_sc hinv_log
  intro t ht
  unfold compStrassenPath; rw [hsc_eq]; exact hmain t ht

/-- Concrete specialization of `timeChange_strassen_det_st` to Standard Collatz `C^k` (`α = 3`). -/
private theorem collatz_strassen_of_syr_det_st {N j_hi k : ℕ} (hodd : Odd N)
    {g : ℝ → ℝ} (hg : InStrassenBall g) {ε ε₁ : ℝ}
    (hε₁_pos : 0 < ε₁) (hε₁_le : ε₁ ≤ 1 / 16) (hε_ge : 16 * ε₁ ≤ ε)
    (hj_big : 1000000 ≤ j_hi) (hk_big : 1000000 ≤ k)
    (hlin : ∀ j ≤ j_hi, Real.log (syracuseIter j N : ℝ) -
      (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2) ≤ 1)
    (hwalk : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |seqLinInterp (fun j => 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) (u * (j_hi : ℝ)) /
        walkLILScale j_hi - g u| ≤ ε₁)
    (hk_le_τ : k ≤ j_hi + (syracuseVals j_hi N).sum)
    (hk_close : |3 * (j_hi : ℝ) - (k : ℝ)| ≤ 12 * walkLILScale j_hi + 32)
    (hratio_small : walkLILScale j_hi / (j_hi : ℝ) ≤ ε₁ ^ 2 / 256)
    (hinv_rt : 1 / Real.sqrt (j_hi : ℝ) ≤ ε₁ / 16)
    (hinv_rtk : 1 / Real.sqrt (k : ℝ) ≤ ε₁ / 16)
    (hinv_sc : 1 / walkLILScale j_hi ≤ ε₁ / 16)
    (hinv_log : 1 / Real.log (j_hi : ℝ) ≤ ε₁ / 2) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, |collatzStrassenPath N k t - g t| ≤ ε := by
  have hC_ge : (1 / 2 : ℝ) ≤ Real.log 6 / 3 := by
    have h6 : Real.exp (3 / 2 : ℝ) < 6 := by
      have he : Real.exp 1 < 3 := by linarith only [Real.exp_one_lt_d9]
      have hsq : Real.exp (3 / 2 : ℝ) ^ (2 : ℕ) < 36 := by
        rw [← Real.exp_nat_mul]; norm_num
        have h3 : Real.exp 3 < 27 := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          calc Real.exp 1 ^ 3 < 3 ^ 3 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by decide)
            _ = 27 := by norm_num
        linarith only [h3]
      by_contra hge; push Not at hge
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6) hge 2; norm_num at this; linarith only [this, hsq]
    have hlog6 : 3 / 2 < Real.log 6 := by have := Real.log_lt_log (Real.exp_pos _) h6; rwa [Real.log_exp] at this
    linarith only [hlog6]
  have hsc_eq : collatzStrassenScale k =
      (Real.log 6 / 3) * Real.sqrt ((4 / ((3 : ℕ) : ℝ)) * (k : ℝ) * Real.log (Real.log (k : ℝ))) := by
    unfold collatzStrassenScale
    have h1 : Real.sqrt 2 / Real.sqrt 3 = Real.sqrt (2 / 3) := (Real.sqrt_div (by norm_num) 3).symm
    have h2 : Real.sqrt (2 / 3) * Real.sqrt (2 * (k : ℝ) * Real.log (Real.log (k : ℝ))) =
        Real.sqrt ((4 / ((3 : ℕ) : ℝ)) * (k : ℝ) * Real.log (Real.log (k : ℝ))) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 3)]
      congr 1; push_cast; ring
    calc Real.sqrt 2 * Real.log 6 / (3 * Real.sqrt 3) * Real.sqrt (2 * (k : ℝ) * Real.log (Real.log (k : ℝ)))
        = (Real.log 6 / 3) * ((Real.sqrt 2 / Real.sqrt 3) * Real.sqrt (2 * (k : ℝ) * Real.log (Real.log (k : ℝ)))) := by ring
      _ = (Real.log 6 / 3) * Real.sqrt ((4 / ((3 : ℕ) : ℝ)) * (k : ℝ) * Real.log (Real.log (k : ℝ))) := by rw [h1, h2]
  have hτ_inc : ∀ j, j + (syracuseVals j N).sum < (j + 1) + (syracuseVals (j + 1) N).sum := fun j => by
    rw [syracuseVals_sum_succ]; omega
  have hτ_dev : ∀ j ≤ j_hi, |((j + (syracuseVals j N).sum : ℕ) : ℝ) - ((3 : ℕ) : ℝ) * (j : ℝ)| =
      |2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)| := fun j _ => by
    rw [Nat.cast_add, Nat.cast_ofNat,
      show (j : ℝ) + ((syracuseVals j N).sum : ℝ) - 3 * (j : ℝ) = -(2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) by ring, abs_neg]
  have hτ_jump : ∀ j < j_hi, ((((j + 1) + (syracuseVals (j + 1) N).sum - (j + (syracuseVals j N).sum) : ℕ) : ℝ)) ≤
      3 + |(2 * ((j + 1 : ℕ) : ℝ) - ((syracuseVals (j + 1) N).sum : ℝ)) -
           (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ))| := fun j _ => by
    have hle : j + (syracuseVals j N).sum ≤ (j + 1) + (syracuseVals (j + 1) N).sum := (hτ_inc j).le
    rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    have h1 := le_abs_self (-((2 * ((j + 1 : ℕ) : ℝ) - ((syracuseVals (j + 1) N).sum : ℝ)) -
        (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ))))
    rw [abs_neg, Nat.cast_add, Nat.cast_one] at h1; linarith only [h1]
  have hdrift_step : ∀ j, 1 ≤ j → j ≤ j_hi →
      ∀ r, (j - 1) + (syracuseVals (j - 1) N).sum < r → r ≤ j + (syracuseVals j N).sum →
      |collatzStrassenDrift r N - ((Real.log 6 / 3) * (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) +
        (Real.log 6 / 3) * (((j + (syracuseVals j N).sum - r : ℕ) : ℝ)))| ≤ 1 := by
    intro j hj1 hjj r hrlo hrhi
    set d : ℕ := r - ((j - 1) + (syracuseVals (j - 1) N).sum)
    have hr_eq : r = (j - 1) + (syracuseVals (j - 1) N).sum + d := by omega
    have hsum_j : (syracuseVals j N).sum = (syracuseVals (j - 1) N).sum + syracuseVal (syracuseIter (j - 1) N) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, syracuseVals_sum_succ]
    have hiter : collatzIter r N = 2 ^ (j + (syracuseVals j N).sum - r) * syracuseIter j N := by
      have h1 := collatzIter_between_syracuse_st hodd (j - 1) (d := d) (by omega) (by omega)
      rw [Nat.sub_add_cancel hj1] at h1
      rw [hr_eq, h1]; congr 2; omega
    have hsyr_pos : (0 : ℝ) < (syracuseIter j N : ℝ) := by
      have := syracuseIter_odd hodd j; rcases this with ⟨m, hm⟩; exact Nat.cast_pos.mpr (by omega)
    have hlog_col : Real.log (collatzIter r N : ℝ) =
        (((j + (syracuseVals j N).sum - r : ℕ) : ℝ)) * Real.log 2 + Real.log (syracuseIter j N : ℝ) := by
      rw [hiter, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by positivity) hsyr_pos.ne', Real.log_pow]
    have h43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast; ring
    have h6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have hdiff_eq : collatzStrassenDrift r N - ((Real.log 6 / 3) * (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) +
          (Real.log 6 / 3) * (((j + (syracuseVals j N).sum - r : ℕ) : ℝ))) =
        Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2) := by
      unfold collatzStrassenDrift
      rw [hlog_col, Nat.cast_sub hrhi, Nat.cast_add, h43, h6]; ring
    rw [hdiff_eq]
    have hnn : 0 ≤ Real.log (syracuseIter j N : ℝ) -
        (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2) := by
      have h := syrDrift_sub_walk_nonneg_st (j := j) hodd
      rw [syrDrift_of_odd hodd, h43] at h; linarith only [h]
    rw [abs_of_nonneg hnn]; exact hlin j hjj
  have hmain := timeChange_strassen_det_st (α := 3) (by omega) le_rfl (by positivity) hC_ge hg
    hε₁_pos hε₁_le hε_ge hj_big hk_big (by simp [syracuseVals]) (by simp [collatzStrassenDrift, collatzIter_zero])
    (by simp [syracuseVals]) hτ_inc hτ_dev hτ_jump hdrift_step hwalk hk_le_τ
    (by simpa only [Nat.cast_ofNat] using hk_close) hratio_small hinv_rt hinv_rtk hinv_sc hinv_log
  intro t ht
  unfold collatzStrassenPath; rw [hsc_eq]; exact hmain t ht

/-- Helper: universal asymptotic threshold `J_thr ε₁` such that for all `j ≥ J_thr ε₁`,
all 5 smallness hypotheses of `timeChange_strassen_det_st` hold simultaneously! -/
private theorem exists_timeChange_threshold_st {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ J₀ : ℕ, 20000000 ≤ J₀ ∧ ∀ {j : ℕ}, J₀ ≤ j →
      walkLILScale j / (j : ℝ) ≤ ε₁ ^ 2 / 256 ∧
      1 / Real.sqrt (j : ℝ) ≤ ε₁ / 16 ∧
      1 / walkLILScale j ≤ ε₁ / 16 ∧
      1 / Real.log (j : ℝ) ≤ ε₁ / 2 ∧
      2 * walkLILScale j + 8 ≤ (j : ℝ) / 8 ∧
      ∀ {k : ℕ}, j ≤ k → k ≤ 3 * j → walkLILScale k ≤ (5 / 2 : ℝ) * walkLILScale j := by
  set J₀ : ℕ := max 20000000 (max (⌈(1024 / ε₁ ^ 2) ^ (4 : ℕ)⌉₊ + 16) (⌈Real.exp (2 / ε₁)⌉₊ + 16))
  refine ⟨J₀, le_max_left _ _, fun {j} hj => ?_⟩
  have hj_20m : 20000000 ≤ j := le_trans (le_max_left _ _) hj
  have hj_big : 1000000 ≤ j := by omega
  have hj16 : 16 ≤ j := by omega
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsc_pos : 0 < walkLILScale j := walkLILScale_pos_st hj16
  have hj_rt4 : 1024 / ε₁ ^ 2 ≤ (j : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (1024 / ε₁ ^ 2) ^ (4 : ℕ) ≤ (j : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by have : ⌈(1024 / ε₁ ^ 2) ^ (4 : ℕ)⌉₊ + 16 ≤ j := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hj; omega))
    have hp := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
  have hj_rt4_64 : (64 : ℝ) ≤ (j : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (64 : ℝ) ^ (4 : ℕ) ≤ (j : ℝ) := by norm_num; exact_mod_cast (by omega : 16777216 ≤ j)
    have hp := Real.rpow_le_rpow (by norm_num) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
  have hll_le_rt : Real.log (Real.log (j : ℝ)) ≤ Real.sqrt (j : ℝ) := by
    have h1 := log_le_rpow_div_st (α := 1 / 4) (by norm_num) hj_pos
    have hsq : (j : ℝ) ^ (1 / 4 : ℝ) * (j : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (j : ℝ) := by
      rw [← Real.rpow_add hj_pos, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    have hlog_le : Real.log (j : ℝ) ≤ Real.sqrt (j : ℝ) := by
      have : 4 * (j : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt (j : ℝ) := by nlinarith only [hj_rt4_64, hsq, Real.rpow_nonneg hj_pos.le (1 / 4 : ℝ)]
      linarith only [h1, this, show (j : ℝ) ^ (1 / 4 : ℝ) / (1 / 4) = 4 * (j : ℝ) ^ (1 / 4 : ℝ) by ring]
    have hll_le_log : Real.log (Real.log (j : ℝ)) ≤ Real.log (j : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (Real.log_pos (Nat.one_lt_cast.mpr (by omega : 1 < j)))
      linarith only [h]
    exact le_trans hll_le_log hlog_le
  have hsc_le_2j34 : walkLILScale j ≤ 2 * (j : ℝ) ^ (3 / 4 : ℝ) := by
    unfold walkLILScale
    have h1 : 4 * (j : ℝ) * Real.log (Real.log (j : ℝ)) ≤ (2 * (j : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
      rw [mul_pow, show ((j : ℝ) ^ (3 / 4 : ℝ)) ^ (2 : ℕ) = ((j : ℝ) ^ (3 / 4 : ℝ)) ^ ((2 : ℕ) : ℝ) by rw [Real.rpow_natCast],
        ← Real.rpow_mul hj_pos.le, show (3 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add hj_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
      nlinarith only [hll_le_rt, hj_pos]
    calc Real.sqrt (4 * (j : ℝ) * Real.log (Real.log (j : ℝ)))
        ≤ Real.sqrt ((2 * (j : ℝ) ^ (3 / 4 : ℝ)) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 2 * (j : ℝ) ^ (3 / 4 : ℝ) := Real.sqrt_sq (by positivity)
  have hdiv_34 : (2 * (j : ℝ) ^ (3 / 4 : ℝ)) / (j : ℝ) = 2 / (j : ℝ) ^ (1 / 4 : ℝ) := by
    have hmul : (j : ℝ) ^ (3 / 4 : ℝ) * (j : ℝ) ^ (1 / 4 : ℝ) = (j : ℝ) := by
      rw [← Real.rpow_add hj_pos]; norm_num
    field_simp [hj_pos.ne', (Real.rpow_pos_of_pos hj_pos (1 / 4 : ℝ)).ne']; linarith only [hmul]
  have hrat : walkLILScale j / (j : ℝ) ≤ ε₁ ^ 2 / 256 := by
    calc walkLILScale j / (j : ℝ)
        ≤ (2 * (j : ℝ) ^ (3 / 4 : ℝ)) / (j : ℝ) := div_le_div_of_nonneg_right hsc_le_2j34 hj_pos.le
      _ = 2 / (j : ℝ) ^ (1 / 4 : ℝ) := hdiv_34
      _ ≤ 2 / (1024 / ε₁ ^ 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hj_rt4
      _ ≤ ε₁ ^ 2 / 256 := by
          have : 2 / (1024 / ε₁ ^ 2) = ε₁ ^ 2 / 512 := by field_simp [hε₁.ne']; ring
          linarith only [this, sq_nonneg ε₁]
  have hrtj : 1 / Real.sqrt (j : ℝ) ≤ ε₁ / 16 := by
    have hsq : (16 / ε₁) ^ (2 : ℕ) ≤ (j : ℝ) := by
      have h1 : (1024 / ε₁ ^ 2) ^ (4 : ℕ) ≤ (j : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by have : ⌈(1024 / ε₁ ^ 2) ^ (4 : ℕ)⌉₊ + 16 ≤ j := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hj; omega))
      by_cases h4 : 4 ≤ ε₁
      · have hle4 : 16 / ε₁ ≤ 4 := by rw [div_le_iff₀ hε₁]; linarith only [h4]
        have hsq4 : (16 / ε₁) ^ 2 ≤ 16 := by nlinarith only [hle4, show (0 : ℝ) ≤ 16 / ε₁ by positivity]
        have hjR : (1000000 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_big
        linarith only [hsq4, hjR]
      · push Not at h4
        have hgt4 : 4 ≤ 1024 / ε₁ ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos hε₁)]; nlinarith only [h4, hε₁]
        have h16 : 16 / ε₁ ≤ 1024 / ε₁ ^ 2 := by rw [div_le_div_iff₀ hε₁ (sq_pos_of_pos hε₁)]; nlinarith only [h4, hε₁]
        have hsq1 : (16 / ε₁) ^ 2 ≤ (1024 / ε₁ ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h16 2
        have hsq2 : (1024 / ε₁ ^ 2) ^ 2 ≤ (1024 / ε₁ ^ 2) ^ (4 : ℕ) := by
          have : (1 : ℝ) ≤ (1024 / ε₁ ^ 2) ^ 2 := by nlinarith only [hgt4]
          have hpow : (1024 / ε₁ ^ 2) ^ (4 : ℕ) = (1024 / ε₁ ^ 2) ^ 2 * (1024 / ε₁ ^ 2) ^ 2 := by ring
          nlinarith only [this, hpow, sq_nonneg (1024 / ε₁ ^ 2)]
        exact le_trans (le_trans hsq1 hsq2) h1
    have hrt : 16 / ε₁ ≤ Real.sqrt (j : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 16 / ε₁)]; exact Real.sqrt_le_sqrt hsq
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hj_pos)]
    have h1 := (div_le_iff₀ hε₁).mp hrt; linarith only [h1]
  have hlog10 : 10 ≤ Real.log (j : ℝ) := by
    have he : Real.exp 1 < 3 := by linarith only [Real.exp_one_lt_d9]
    have h10 : Real.exp 10 < 60000 := by
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      calc Real.exp 1 ^ 10 < 3 ^ 10 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by decide)
        _ < 60000 := by norm_num
    have hjR : (1000000 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_big
    have := Real.log_lt_log (Real.exp_pos 10) (by linarith only [h10, hjR]); rw [Real.log_exp] at this; exact this.le
  have hinv_sc : 1 / walkLILScale j ≤ ε₁ / 16 := by
    have hsc_ge_rt : Real.sqrt (j : ℝ) ≤ walkLILScale j := by
      unfold walkLILScale
      have hll_ge1 : 1 ≤ Real.log (Real.log (j : ℝ)) := by
        have h := Real.log_le_log (Real.exp_pos 1) (by linarith only [Real.exp_one_lt_d9, hlog10] : Real.exp 1 ≤ Real.log (j : ℝ))
        rwa [Real.log_exp] at h
      exact Real.sqrt_le_sqrt (by nlinarith only [hll_ge1, hj_pos])
    exact le_trans (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hj_pos) hsc_ge_rt) hrtj
  have hinv_log : 1 / Real.log (j : ℝ) ≤ ε₁ / 2 := by
    have h1 : Real.exp (2 / ε₁) ≤ (j : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by have : ⌈Real.exp (2 / ε₁)⌉₊ + 16 ≤ j := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hj; omega))
    have h2 : 2 / ε₁ ≤ Real.log (j : ℝ) := by have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
    rw [div_le_iff₀ (Real.log_pos (Nat.one_lt_cast.mpr (by omega : 1 < j)))]
    have h3 := (div_le_iff₀ hε₁).mp h2; linarith only [h3]
  have hsmall : 2 * walkLILScale j + 8 ≤ (j : ℝ) / 8 := by
    have h1 : walkLILScale j / (j : ℝ) ≤ 1 / 32 := by
      calc walkLILScale j / (j : ℝ)
          ≤ (2 * (j : ℝ) ^ (3 / 4 : ℝ)) / (j : ℝ) := div_le_div_of_nonneg_right hsc_le_2j34 hj_pos.le
        _ = 2 / (j : ℝ) ^ (1 / 4 : ℝ) := hdiv_34
        _ ≤ 2 / 64 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hj_rt4_64
        _ = 1 / 32 := by norm_num
    have h2 : walkLILScale j ≤ (j : ℝ) / 32 := by
      have := (div_le_iff₀ hj_pos).mp h1; linarith only [this]
    have hjR : (1000000 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_big
    linarith only [h2, hjR]
  have hscale3 : ∀ {k : ℕ}, j ≤ k → k ≤ 3 * j → walkLILScale k ≤ (5 / 2 : ℝ) * walkLILScale j := by
    intro k hjk hk3j
    have hll_j_pos : 0 < Real.log (Real.log (j : ℝ)) := log_log_pos_of_ge_16_st hj16
    have hll_k_le : Real.log (Real.log (k : ℝ)) ≤ 2 * Real.log (Real.log (j : ℝ)) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlogk : Real.log (k : ℝ) ≤ Real.log (j : ℝ) ^ (2 : ℕ) := by
        have h1 : (k : ℝ) ≤ (j : ℝ) * (j : ℝ) := by
          have hkR : (k : ℝ) ≤ 3 * (j : ℝ) := by exact_mod_cast hk3j
          have hj3 : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 3 ≤ j)
          nlinarith only [hkR, hj3, hj_pos]
        have h2 := Real.log_le_log hk_pos h1
        rw [Real.log_mul hj_pos.ne' hj_pos.ne'] at h2
        nlinarith only [h2, hlog10]
      have h3 := Real.log_le_log (Real.log_pos (Nat.one_lt_cast.mpr (by omega : 1 < k))) hlogk
      rw [Real.log_pow] at h3; push_cast at h3; exact h3
    have hsq : walkLILScale k ^ 2 ≤ ((5 / 2 : ℝ) * walkLILScale j) ^ 2 := by
      rw [mul_pow]; unfold walkLILScale
      rw [Real.sq_sqrt (by have := log_log_pos_of_ge_16_st (by omega : 16 ≤ k); positivity),
        Real.sq_sqrt (by positivity)]
      have hkR : (k : ℝ) ≤ 3 * (j : ℝ) := by exact_mod_cast hk3j
      have hmul := mul_le_mul (by linarith only [hkR] : 4 * (k : ℝ) ≤ 12 * (j : ℝ)) hll_k_le
        (log_log_pos_of_ge_16_st (by omega : 16 ≤ k)).le (by positivity)
      nlinarith only [hmul, hj_pos, hll_j_pos]
    have hnn1 : 0 ≤ walkLILScale k := (walkLILScale_pos_st (by omega)).le
    have hnn2 : 0 ≤ (5 / 2 : ℝ) * walkLILScale j := mul_nonneg (by norm_num) hsc_pos.le
    nlinarith only [hsq, hnn1, hnn2]
  exact ⟨hrat, hrtj, hinv_sc, hinv_log, hsmall, hscale3⟩

/-- Parameterized Compressed Collatz (`T^k`) Upper Strassen Inclusion on `oddIcc X` with lower cutoff `⌊r_lo * (log X)^(1/4)⌋₊`. -/
private theorem compressed_strassen_upper_odd_Icc_rlo_st {r_lo c : ℝ} (hrlo : 7 / 8 ≤ r_lo) (_hrlo1 : r_lo ≤ 1)
    (hc0 : 0 < c) (hc1 : c < 2 / Real.log (4 / 3 : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun X => probOddIcc X (fun N =>
      ∀ k ∈ Finset.Icc ⌊r_lo * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (X : ℝ)⌋₊,
        ∃ g : ℝ → ℝ, InStrassenBall g ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1, |compStrassenPath N k t - g t| ≤ ε))
      Filter.atTop (nhds 1) := by
  set c_S : ℝ := (c / 2 + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hcS0 : 0 < c_S := by dsimp only [c_S]; have := div_pos one_pos log_four_thirds_pos_st; linarith only [hc0, this]
  have hcS1 : c_S < 1 / Real.log (4 / 3 : ℝ) := by
    dsimp only [c_S]
    linarith only [hc1, show (2 : ℝ) / Real.log (4 / 3 : ℝ) = 2 * (1 / Real.log (4 / 3 : ℝ)) by ring]
  have hgap : 0 < c_S - c / 2 := by
    dsimp only [c_S]
    linarith only [hc1, show (2 : ℝ) / Real.log (4 / 3 : ℝ) = 2 * (1 / Real.log (4 / 3 : ℝ)) by ring]
  set ε₁ : ℝ := min (ε / 16) (1 / 16)
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (by norm_num)
  have hε₁_le : ε₁ ≤ 1 / 16 := min_le_right _ _
  have hε_ge : 16 * ε₁ ≤ ε := by have := min_le_left (ε / 16) (1 / 16); linarith only [this]
  obtain ⟨J₀, hJ₀_big, hJ₀⟩ := exists_timeChange_threshold_st hε₁_pos
  have hcomb := probOddIcc_and_tendsto_one_st
    (syr_walk_strassen_upper_odd_Icc_st hcS0 hcS1 hε₁_pos)
    (probOddIcc_log_orbit_le_one_tendsto_st hcS0 hcS1)
  refine tendsto_probOddIcc_one_of_bad_le_st _ fun {γ} hγ => ?_
  obtain ⟨X₁, hX₁⟩ := Metric.tendsto_atTop.mp hcomb (γ / 2) (by positivity)
  set L₀ : ℝ := max (max 1000 ((8 * ((J₀ : ℝ) + 4)) ^ (4 : ℕ) + 16))
    (((16 * (c ^ (3 / 4 : ℝ) + 1) / (c_S - c / 2)) ^ (4 : ℕ)) + 16)
  set X₀ : ℕ := max (max X₁ 16) (⌈Real.exp L₀⌉₊ + 2)
  refine ⟨X₀, fun {X} hX => ?_⟩
  have hX16 : 16 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  set L : ℝ := Real.log (X : ℝ)
  have hL_ge : L₀ ≤ L := by
    have h1 : Real.exp L₀ ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by have : ⌈Real.exp L₀⌉₊ + 2 ≤ X := le_trans (le_max_right _ _) hX; omega))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hL_1000 : 1000 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL_ge
  have hL_pos : 0 < L := by linarith only [hL_1000]
  have hL4_8J : 8 * ((J₀ : ℝ) + 4) ≤ L ^ (1 / 4 : ℝ) := by
    have h1 : (8 * ((J₀ : ℝ) + 4)) ^ (4 : ℕ) ≤ L := by
      have h : (8 * ((J₀ : ℝ) + 4)) ^ (4 : ℕ) + 16 ≤ L₀ := le_trans (le_max_right _ _) (le_max_left _ _)
      linarith only [h, hL_ge]
    have hp := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
  have hH_ge : 4 * J₀ + 4 ≤ ⌊r_lo * L ^ (1 / 4 : ℝ)⌋₊ := by
    have hmul : (7 / 8 : ℝ) * (8 * ((J₀ : ℝ) + 4)) ≤ r_lo * L ^ (1 / 4 : ℝ) :=
      mul_le_mul hrlo hL4_8J (by positivity) (by linarith only [hrlo])
    exact Nat.le_floor (by push_cast; linarith only [hmul, Nat.cast_nonneg (α := ℝ) J₀])
  have hmono : probOddIcc X (fun N => ¬ ∀ k ∈ Finset.Icc ⌊r_lo * L ^ (1 / 4 : ℝ)⌋₊ ⌊c * L⌋₊,
        ∃ g : ℝ → ℝ, InStrassenBall g ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, |compStrassenPath N k t - g t| ≤ ε) ≤
      probOddIcc X (fun N => ¬ ((∀ j ∈ Finset.Icc ⌊(1 / 4 : ℝ) * L ^ (1 / 4 : ℝ)⌋₊ ⌊c_S * L⌋₊,
          ∃ g : ℝ → ℝ, InStrassenBall g ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
            |seqLinInterp (fun i => 2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) (t * (j : ℝ)) / walkLILScale j - g t| ≤ ε₁) ∧
        (∀ j ≤ ⌊c_S * L⌋₊,
          Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2) ≤ 1))) := by
    refine probOddIcc_mono X fun N hNO hbad ⟨hwalk, hlin⟩ => hbad fun k hk => ?_
    have hk_lo : ⌊r_lo * L ^ (1 / 4 : ℝ)⌋₊ ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_hi : k ≤ ⌊c * L⌋₊ := (Finset.mem_Icc.mp hk).2
    have hk_J0 : J₀ ≤ k := by omega
    set j_hi : ℕ := k / 2 + ⌈2 * walkLILScale k⌉₊ + 8
    have hj_J0 : J₀ ≤ j_hi := by dsimp only [j_hi]; omega
    have hj_lo : ⌊(1 / 4 : ℝ) * L ^ (1 / 4 : ℝ)⌋₊ ≤ j_hi := by
      have h1 : ⌊(1 / 4 : ℝ) * L ^ (1 / 4 : ℝ)⌋₊ ≤ ⌊r_lo * L ^ (1 / 4 : ℝ)⌋₊ / 2 := by
        have ha : (⌊(1 / 4 : ℝ) * L ^ (1 / 4 : ℝ)⌋₊ : ℝ) ≤ (1 / 4 : ℝ) * L ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
        have hb : r_lo * L ^ (1 / 4 : ℝ) - 1 ≤ (⌊r_lo * L ^ (1 / 4 : ℝ)⌋₊ : ℝ) := by
          linarith only [Nat.lt_floor_add_one (r_lo * L ^ (1 / 4 : ℝ))]
        have h16 : (16 : ℝ) ≤ L ^ (1 / 4 : ℝ) := by
          have : (16 : ℝ) ≤ 8 * ((J₀ : ℝ) + 4) := by linarith only [Nat.cast_nonneg (α := ℝ) J₀]
          linarith only [this, hL4_8J]
        have hrL : (7 / 8 : ℝ) * L ^ (1 / 4 : ℝ) ≤ r_lo * L ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hrlo (by positivity)
        have hnat : 2 * ⌊(1 / 4 : ℝ) * L ^ (1 / 4 : ℝ)⌋₊ + 1 ≤ ⌊r_lo * L ^ (1 / 4 : ℝ)⌋₊ := by
          have : ((2 * ⌊(1 / 4 : ℝ) * L ^ (1 / 4 : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ (⌊r_lo * L ^ (1 / 4 : ℝ)⌋₊ : ℝ) := by
            push_cast; linarith only [ha, hb, h16, hrL]
          exact_mod_cast this
        omega
      dsimp only [j_hi]; omega
    have hth_k := hJ₀ hk_J0
    have hth_j := hJ₀ hj_J0
    have hj_le_k : j_hi ≤ k := by
      have h1 : (⌈2 * walkLILScale k⌉₊ : ℝ) ≤ 2 * walkLILScale k + 1 := (Nat.ceil_lt_add_one (by have := walkLILScale_pos_st (by omega : 16 ≤ k); positivity)).le
      have h2 : (j_hi : ℝ) ≤ (k : ℝ) / 2 + (k : ℝ) / 8 + 1 := by
        dsimp only [j_hi]; push_cast
        have hdiv : ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) / 2 := by
          have : ((k / 2 : ℕ) : ℝ) * 2 ≤ (k : ℝ) := by exact_mod_cast Nat.div_mul_le_self k 2
          linarith only [this]
        linarith only [hdiv, h1, hth_k.2.2.2.2.1]
      have hkR : (1000000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1000000 ≤ k)
      exact (Nat.cast_le (α := ℝ)).mp (by linarith only [h2, hkR])
    have hj_hi : j_hi ≤ ⌊c_S * L⌋₊ := by
      have hsc_k_le : walkLILScale k ≤ 2 * (k : ℝ) ^ (3 / 4 : ℝ) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have h1 := log_le_rpow_div_st (α := 1 / 4) (by norm_num) hk_pos
        have h4 : (4 : ℝ) ≤ (k : ℝ) ^ (1 / 4 : ℝ) := by
          have hp := Real.rpow_le_rpow (by norm_num) (show (4 : ℝ) ^ (4 : ℕ) ≤ (k : ℝ) by norm_num; exact_mod_cast (by omega : 256 ≤ k)) (show (0 : ℝ) ≤ 1 / 4 by norm_num)
          rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
        have hsq : (k : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (k : ℝ) := by
          rw [← Real.rpow_add hk_pos, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
        have hll : Real.log (Real.log (k : ℝ)) ≤ Real.sqrt (k : ℝ) := by
          have ha : Real.log (Real.log (k : ℝ)) ≤ Real.log (k : ℝ) := by
            linarith only [Real.log_le_sub_one_of_pos (Real.log_pos (Nat.one_lt_cast.mpr (by omega : 1 < k)))]
          have hb : 4 * (k : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt (k : ℝ) := by nlinarith only [h4, hsq, Real.rpow_nonneg hk_pos.le (1 / 4 : ℝ)]
          linarith only [ha, h1, hb, show (k : ℝ) ^ (1 / 4 : ℝ) / (1 / 4) = 4 * (k : ℝ) ^ (1 / 4 : ℝ) by ring]
        unfold walkLILScale
        have hsq2 : 4 * (k : ℝ) * Real.log (Real.log (k : ℝ)) ≤ (2 * (k : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
          rw [mul_pow, show ((k : ℝ) ^ (3 / 4 : ℝ)) ^ (2 : ℕ) = ((k : ℝ) ^ (3 / 4 : ℝ)) ^ ((2 : ℕ) : ℝ) by rw [Real.rpow_natCast],
            ← Real.rpow_mul hk_pos.le, show (3 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 + 1 / 2 by norm_num,
            Real.rpow_add hk_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
          nlinarith only [hll, hk_pos]
        calc Real.sqrt (4 * (k : ℝ) * Real.log (Real.log (k : ℝ)))
            ≤ Real.sqrt ((2 * (k : ℝ) ^ (3 / 4 : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq2
          _ = 2 * (k : ℝ) ^ (3 / 4 : ℝ) := Real.sqrt_sq (by positivity)
      have hk_cL : (k : ℝ) ≤ c * L := le_trans (Nat.cast_le.mpr hk_hi) (Nat.floor_le (by positivity))
      have hk34 : (k : ℝ) ^ (3 / 4 : ℝ) ≤ c ^ (3 / 4 : ℝ) * L ^ (3 / 4 : ℝ) := by
        rw [← Real.mul_rpow hc0.le hL_pos.le]
        exact Real.rpow_le_rpow (Nat.cast_nonneg k) hk_cL (by norm_num)
      have hL4_ge : 16 * (c ^ (3 / 4 : ℝ) + 1) / (c_S - c / 2) ≤ L ^ (1 / 4 : ℝ) := by
        have h1 : (16 * (c ^ (3 / 4 : ℝ) + 1) / (c_S - c / 2)) ^ (4 : ℕ) ≤ L := by
          have h : (16 * (c ^ (3 / 4 : ℝ) + 1) / (c_S - c / 2)) ^ (4 : ℕ) + 16 ≤ L₀ := le_max_right _ _
          linarith only [h, hL_ge]
        have hp := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
        rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
      have hrem : 4 * c ^ (3 / 4 : ℝ) * L ^ (3 / 4 : ℝ) + 10 ≤ (c_S - c / 2) * L := by
        have h1 := (div_le_iff₀ hgap).mp hL4_ge
        have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hL_pos.le (3 / 4 : ℝ))
        have hrhs : L ^ (1 / 4 : ℝ) * (c_S - c / 2) * L ^ (3 / 4 : ℝ) = (c_S - c / 2) * L := by
          rw [mul_right_comm, ← Real.rpow_add hL_pos, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one, mul_comm]
        rw [hrhs] at hmul
        have hL34_ge1 : 1 ≤ L ^ (3 / 4 : ℝ) := Real.one_le_rpow (by linarith only [hL_1000]) (by norm_num)
        nlinarith only [hmul, hL34_ge1, show (0 : ℝ) ≤ c ^ (3 / 4 : ℝ) by positivity]
      have hj_le_R : (j_hi : ℝ) ≤ c_S * L - 1 := by
        have h1 : (⌈2 * walkLILScale k⌉₊ : ℝ) ≤ 2 * walkLILScale k + 1 := (Nat.ceil_lt_add_one (by have := walkLILScale_pos_st (by omega : 16 ≤ k); positivity)).le
        have hdiv : ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) / 2 := by
          have : ((k / 2 : ℕ) : ℝ) * 2 ≤ (k : ℝ) := by exact_mod_cast Nat.div_mul_le_self k 2
          linarith only [this]
        dsimp only [j_hi]; push_cast; linarith only [hdiv, h1, hsc_k_le, hk_cL, hk34, hrem]
      exact Nat.le_floor (by linarith only [hj_le_R])
    obtain ⟨g, hg, hgt⟩ := hwalk j_hi (Finset.mem_Icc.mpr ⟨hj_lo, hj_hi⟩)
    have hsc_mono : walkLILScale j_hi ≤ walkLILScale k := walkLILScale_mono_st (by omega) hj_le_k
    have hW_jhi : |2 * (j_hi : ℝ) - ((syracuseVals j_hi N).sum : ℝ)| ≤ 2 * walkLILScale j_hi := by
      have h1 := hgt 1 ⟨zero_le_one, le_rfl⟩
      rw [one_mul, seqLinInterp_nat] at h1
      have hg1 := hg.abs_le_one zero_le_one le_rfl
      have htri := abs_sub_le ((2 * (j_hi : ℝ) - ((syracuseVals j_hi N).sum : ℝ)) / walkLILScale j_hi) (g 1) 0
      rw [sub_zero, sub_zero] at htri
      have h2 : |(2 * (j_hi : ℝ) - ((syracuseVals j_hi N).sum : ℝ)) / walkLILScale j_hi| ≤ 2 := by linarith only [htri, hg1, h1, hε₁_le]
      rw [abs_div, abs_of_pos (walkLILScale_pos_st (by omega)), div_le_iff₀ (walkLILScale_pos_st (by omega))] at h2
      exact h2
    have hk_le_τ : k ≤ (syracuseVals j_hi N).sum := by
      have h1 : (k : ℝ) + 2 * walkLILScale j_hi ≤ 2 * (j_hi : ℝ) := by
        have hceil : 2 * walkLILScale k ≤ (⌈2 * walkLILScale k⌉₊ : ℝ) := Nat.le_ceil _
        have hdiv : (k : ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : k ≤ 2 * (k / 2) + 1)
        dsimp only [j_hi]; push_cast; linarith only [hceil, hdiv, hsc_mono, walkLILScale_pos_st (by omega : 16 ≤ j_hi)]
      have h2 := (abs_le.mp hW_jhi).2
      exact (Nat.cast_le (α := ℝ)).mp (by linarith only [h1, h2])
    have hk_close : |2 * (j_hi : ℝ) - (k : ℝ)| ≤ 12 * walkLILScale j_hi + 32 := by
      have hsc_k_j : walkLILScale k ≤ (5 / 2 : ℝ) * walkLILScale j_hi :=
        hth_j.2.2.2.2.2 hj_le_k (by dsimp only [j_hi]; omega)
      have hceil_le : (⌈2 * walkLILScale k⌉₊ : ℝ) ≤ 2 * walkLILScale k + 1 :=
        (Nat.ceil_lt_add_one (by have := walkLILScale_pos_st (by omega : 16 ≤ k); positivity)).le
      have hdiv_le : 2 * ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 * (k / 2) ≤ k)
      have hdiv_ge : (k : ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : k ≤ 2 * (k / 2) + 1)
      rw [abs_le]; constructor
      · dsimp only [j_hi]; push_cast; linarith only [hdiv_ge, show (0 : ℝ) ≤ (⌈2 * walkLILScale k⌉₊ : ℝ) by positivity, walkLILScale_pos_st (by omega : 16 ≤ j_hi)]
      · dsimp only [j_hi]; push_cast; linarith only [hdiv_le, hceil_le, hsc_k_j, walkLILScale_pos_st (by omega : 16 ≤ j_hi)]
    exact ⟨g, hg, comp_strassen_of_syr_det_st (Finset.mem_filter.mp hNO).2 hg hε₁_pos hε₁_le hε_ge
      (by omega) (by omega) (fun j hj => hlin j (le_trans hj hj_hi)) hgt hk_le_τ hk_close
      hth_j.1 hth_j.2.1 hth_k.2.1 hth_j.2.2.1 hth_j.2.2.2.1⟩
  have hbad_le : probOddIcc X (fun N => ¬ ((∀ j ∈ Finset.Icc ⌊(1 / 4 : ℝ) * L ^ (1 / 4 : ℝ)⌋₊ ⌊c_S * L⌋₊,
        ∃ g : ℝ → ℝ, InStrassenBall g ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
          |seqLinInterp (fun i => 2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) (t * (j : ℝ)) / walkLILScale j - g t| ≤ ε₁) ∧
      (∀ j ≤ ⌊c_S * L⌋₊,
        Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2) ≤ 1))) ≤ γ := by
    rw [probOddIcc_compl_st (by omega : 1 ≤ X)]
    have h1 := abs_lt.mp (by simpa only [Real.dist_eq] using hX₁ X (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX))
    linarith only [h1.1, hγ]
  exact le_trans hmono hbad_le

/-- **Compressed Collatz (`T^k`) Upper Strassen Inclusion on `oddIcc X` (`0 < c < 2 / log(4/3)`, `4.82×` Past Terras)**. -/
theorem compressed_strassen_upper_odd_Icc {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 2 / Real.log (4 / 3 : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun X => probOddIcc X (fun N =>
      ∀ k ∈ Finset.Icc ⌊(Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (X : ℝ)⌋₊,
        ∃ g : ℝ → ℝ, InStrassenBall g ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1, |compStrassenPath N k t - g t| ≤ ε))
      Filter.atTop (nhds 1) := by
  simpa only [one_mul] using compressed_strassen_upper_odd_Icc_rlo_st (r_lo := 1) (by norm_num) le_rfl hc0 hc1 hε

/-- **Compressed Collatz (`T^k`) Lower Strassen Density on `oddIcc X` (`0 < c < 2 / log(4/3)`)**. -/
theorem compressed_strassen_lower_odd_Icc {g : ℝ → ℝ} (hg : InStrassenBall g)
    {c : ℝ} (hc0 : 0 < c) {ε : ℝ} (hε : 0 < ε) (d : ℕ) :
    Filter.Tendsto (fun X => probOddIcc X (fun N =>
      ∃ k ∈ Finset.Icc (⌊(Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ + d) ⌊c * Real.log (X : ℝ)⌋₊,
        ∀ t ∈ Set.Icc (0 : ℝ) 1, |compStrassenPath N k t - g t| ≤ ε))
      Filter.atTop (nhds 1) := by
  set c_S : ℝ := min (c / 4) (1 / (2 * Real.log (4 / 3 : ℝ)))
  have hcS0 : 0 < c_S := lt_min (by positivity) (by have := log_four_thirds_pos_st; positivity)
  have hcS1 : c_S < 1 / Real.log (4 / 3 : ℝ) := by
    have h1 : c_S ≤ 1 / (2 * Real.log (4 / 3 : ℝ)) := min_le_right _ _
    have h2 : 1 / (2 * Real.log (4 / 3 : ℝ)) < 1 / Real.log (4 / 3 : ℝ) := by
      have := log_four_thirds_pos_st
      rw [div_lt_div_iff₀ (by positivity) this]; linarith only [this]
    exact lt_of_le_of_lt h1 h2
  set ε₁ : ℝ := min (ε / 16) (1 / 16)
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (by norm_num)
  have hε₁_le : ε₁ ≤ 1 / 16 := min_le_right _ _
  have hε_ge : 16 * ε₁ ≤ ε := by have := min_le_left (ε / 16) (1 / 16); linarith only [this]
  obtain ⟨J₀, hJ₀_big, hJ₀⟩ := exists_timeChange_threshold_st hε₁_pos
  have hcomb := probOddIcc_and_tendsto_one_st
    (syr_walk_strassen_lower_odd_Icc_st hg hcS0 hε₁_pos (d + 64))
    (probOddIcc_log_orbit_le_one_tendsto_st hcS0 hcS1)
  refine tendsto_probOddIcc_one_of_bad_le_st _ fun {γ} hγ => ?_
  obtain ⟨X₁, hX₁⟩ := Metric.tendsto_atTop.mp hcomb (γ / 2) (by positivity)
  set L₀ : ℝ := max (max 1000 (((J₀ : ℝ) + 4) ^ (4 : ℕ) + 16)) (4 / c + 16)
  set X₀ : ℕ := max (max X₁ 16) (⌈Real.exp L₀⌉₊ + 2)
  refine ⟨X₀, fun {X} hX => ?_⟩
  have hX16 : 16 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  set L : ℝ := Real.log (X : ℝ)
  have hL_ge : L₀ ≤ L := by
    have h1 : Real.exp L₀ ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by have : ⌈Real.exp L₀⌉₊ + 2 ≤ X := le_trans (le_max_right _ _) hX; omega))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hL_pos : 0 < L := by have : 1000 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL_ge; linarith only [this]
  have hH_ge : J₀ ≤ ⌊L ^ (1 / 4 : ℝ)⌋₊ := by
    have h1 : ((J₀ : ℝ) + 4) ^ (4 : ℕ) ≤ L := by
      have h : ((J₀ : ℝ) + 4) ^ (4 : ℕ) + 16 ≤ L₀ := le_trans (le_max_right _ _) (le_max_left _ _)
      linarith only [h, hL_ge]
    have hp := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
    exact Nat.le_floor (by linarith only [hp])
  have hmono : probOddIcc X (fun N => ¬ ∃ k ∈ Finset.Icc (⌊L ^ (1 / 4 : ℝ)⌋₊ + d) ⌊c * L⌋₊,
        ∀ t ∈ Set.Icc (0 : ℝ) 1, |compStrassenPath N k t - g t| ≤ ε) ≤
      probOddIcc X (fun N => ¬ ((∃ j ∈ Finset.Icc (⌊L ^ (1 / 4 : ℝ)⌋₊ + (d + 64)) ⌊c_S * L⌋₊,
          ∀ t ∈ Set.Icc (0 : ℝ) 1,
            |seqLinInterp (fun i => 2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) (t * (j : ℝ)) / walkLILScale j - g t| ≤ ε₁) ∧
        (∀ j ≤ ⌊c_S * L⌋₊,
          Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2) ≤ 1))) := by
    refine probOddIcc_mono X fun N hNO hbad ⟨⟨j_hi, hj_mem, hgt⟩, hlin⟩ => hbad ?_
    have hj_lo : ⌊L ^ (1 / 4 : ℝ)⌋₊ + (d + 64) ≤ j_hi := (Finset.mem_Icc.mp hj_mem).1
    have hj_hi : j_hi ≤ ⌊c_S * L⌋₊ := (Finset.mem_Icc.mp hj_mem).2
    have hj_J0 : J₀ ≤ j_hi := by omega
    have hth_j := hJ₀ hj_J0
    set k : ℕ := 2 * j_hi - (⌈2 * walkLILScale j_hi⌉₊ + 4)
    have hsub_le : ⌈2 * walkLILScale j_hi⌉₊ + 4 ≤ j_hi := by
      have h1 : (⌈2 * walkLILScale j_hi⌉₊ : ℝ) ≤ 2 * walkLILScale j_hi + 1 :=
        (Nat.ceil_lt_add_one (by have := walkLILScale_pos_st (by omega : 16 ≤ j_hi); positivity)).le
      have h2 : ((⌈2 * walkLILScale j_hi⌉₊ + 4 : ℕ) : ℝ) ≤ (j_hi : ℝ) := by
        push_cast; linarith only [h1, hth_j.2.2.2.2.1, Nat.cast_nonneg (α := ℝ) j_hi]
      exact_mod_cast h2
    have hk_ge_j : j_hi ≤ k := by dsimp only [k]; omega
    have hk_J0 : J₀ ≤ k := le_trans hj_J0 hk_ge_j
    have hth_k := hJ₀ hk_J0
    have hk_hi : k ≤ ⌊c * L⌋₊ := by
      have h1 : (k : ℝ) ≤ 2 * (j_hi : ℝ) := by exact_mod_cast (by dsimp only [k]; omega : k ≤ 2 * j_hi)
      have h2 : (j_hi : ℝ) ≤ c_S * L := le_trans (Nat.cast_le.mpr hj_hi) (Nat.floor_le (by positivity))
      have h3 : 2 * (c_S * L) ≤ c * L / 2 := by
        have := mul_le_mul_of_nonneg_right (min_le_left (c / 4) (1 / (2 * Real.log (4 / 3 : ℝ)))) hL_pos.le
        linarith only [this]
      have h4 : 2 ≤ c * L / 2 := by
        have ha : 4 / c ≤ L := by have : 4 / c + 16 ≤ L₀ := le_max_right _ _; linarith only [this, hL_ge]
        have := (div_le_iff₀ hc0).mp ha; linarith only [this]
      exact Nat.le_floor (by linarith only [h1, h2, h3, h4])
    have hW_jhi : |2 * (j_hi : ℝ) - ((syracuseVals j_hi N).sum : ℝ)| ≤ 2 * walkLILScale j_hi := by
      have h1 := hgt 1 ⟨zero_le_one, le_rfl⟩
      rw [one_mul, seqLinInterp_nat] at h1
      have hg1 := hg.abs_le_one zero_le_one le_rfl
      have htri := abs_sub_le ((2 * (j_hi : ℝ) - ((syracuseVals j_hi N).sum : ℝ)) / walkLILScale j_hi) (g 1) 0
      rw [sub_zero, sub_zero] at htri
      have h2 : |(2 * (j_hi : ℝ) - ((syracuseVals j_hi N).sum : ℝ)) / walkLILScale j_hi| ≤ 2 := by linarith only [htri, hg1, h1, hε₁_le]
      rw [abs_div, abs_of_pos (walkLILScale_pos_st (by omega)), div_le_iff₀ (walkLILScale_pos_st (by omega))] at h2
      exact h2
    have hk_le_τ : k ≤ (syracuseVals j_hi N).sum := by
      have h1 : (k : ℝ) ≤ 2 * (j_hi : ℝ) - 2 * walkLILScale j_hi := by
        have hceil : 2 * walkLILScale j_hi ≤ (⌈2 * walkLILScale j_hi⌉₊ : ℝ) := Nat.le_ceil _
        have hsub : (k : ℝ) = 2 * (j_hi : ℝ) - ((⌈2 * walkLILScale j_hi⌉₊ + 4 : ℕ) : ℝ) := by
          dsimp only [k]; rw [Nat.cast_sub (by omega : ⌈2 * walkLILScale j_hi⌉₊ + 4 ≤ 2 * j_hi)]; push_cast; ring
        push_cast at hsub; linarith only [hsub, hceil]
      have h2 := (abs_le.mp hW_jhi).2
      exact (Nat.cast_le (α := ℝ)).mp (by linarith only [h1, h2])
    have hk_close : |2 * (j_hi : ℝ) - (k : ℝ)| ≤ 12 * walkLILScale j_hi + 32 := by
      have hsub : 2 * (j_hi : ℝ) - (k : ℝ) = ((⌈2 * walkLILScale j_hi⌉₊ + 4 : ℕ) : ℝ) := by
        dsimp only [k]; rw [Nat.cast_sub (by omega : ⌈2 * walkLILScale j_hi⌉₊ + 4 ≤ 2 * j_hi)]; push_cast; ring
      rw [hsub, abs_of_nonneg (Nat.cast_nonneg _)]
      have hceil_le : (⌈2 * walkLILScale j_hi⌉₊ : ℝ) ≤ 2 * walkLILScale j_hi + 1 :=
        (Nat.ceil_lt_add_one (by have := walkLILScale_pos_st (by omega : 16 ≤ j_hi); positivity)).le
      push_cast; linarith only [hceil_le, walkLILScale_pos_st (by omega : 16 ≤ j_hi)]
    refine ⟨k, Finset.mem_Icc.mpr ⟨by omega, hk_hi⟩, ?_⟩
    exact comp_strassen_of_syr_det_st (Finset.mem_filter.mp hNO).2 hg hε₁_pos hε₁_le hε_ge
      (by omega) (by omega) (fun j hj => hlin j (le_trans hj hj_hi)) hgt hk_le_τ hk_close
      hth_j.1 hth_j.2.1 hth_k.2.1 hth_j.2.2.1 hth_j.2.2.2.1
  have hbad_le : probOddIcc X (fun N => ¬ ((∃ j ∈ Finset.Icc (⌊L ^ (1 / 4 : ℝ)⌋₊ + (d + 64)) ⌊c_S * L⌋₊,
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          |seqLinInterp (fun i => 2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) (t * (j : ℝ)) / walkLILScale j - g t| ≤ ε₁) ∧
      (∀ j ≤ ⌊c_S * L⌋₊,
        Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2) ≤ 1))) ≤ γ := by
    rw [probOddIcc_compl_st (by omega : 1 ≤ X)]
    have h1 := abs_lt.mp (by simpa only [Real.dist_eq] using hX₁ X (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX))
    linarith only [h1.1, hγ]
  exact le_trans hmono hbad_le

/-- **Combined Compressed Collatz (`T^k`) Functional Strassen LIL on `oddIcc X` (`4.82×` Past Terras)**. -/
theorem compressed_strassen_odd_Icc {c : ℝ} (hc0 : 0 < c) (hc1 : c < 2 / Real.log (4 / 3 : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun X => probOddIcc X (fun N =>
      ∀ k ∈ Finset.Icc ⌊(Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (X : ℝ)⌋₊,
        ∃ g : ℝ → ℝ, InStrassenBall g ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, |compStrassenPath N k t - g t| ≤ ε))
      Filter.atTop (nhds 1) ∧
    ∀ {g : ℝ → ℝ}, InStrassenBall g →
      Filter.Tendsto (fun X => probOddIcc X (fun N =>
        ∃ k ∈ Finset.Icc ⌊(Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (X : ℝ)⌋₊,
          ∀ t ∈ Set.Icc (0 : ℝ) 1, |compStrassenPath N k t - g t| ≤ ε))
        Filter.atTop (nhds 1) :=
  ⟨compressed_strassen_upper_odd_Icc hc0 hc1 hε, fun hg => by
    simpa only [add_zero] using compressed_strassen_lower_odd_Icc hg hc0 hε 0⟩

/-- Parameterized Standard Collatz (`C^k`) Upper Strassen Inclusion on `oddIcc X` with lower cutoff `⌊r_lo * (log X)^(1/4)⌋₊`. -/
private theorem standard_strassen_upper_odd_Icc_rlo_st {r_lo c : ℝ} (hrlo : 7 / 8 ≤ r_lo) (_hrlo1 : r_lo ≤ 1)
    (hc0 : 0 < c) (hc1 : c < 3 / Real.log (4 / 3 : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun X => probOddIcc X (fun N =>
      ∀ k ∈ Finset.Icc ⌊r_lo * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (X : ℝ)⌋₊,
        ∃ g : ℝ → ℝ, InStrassenBall g ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1, |collatzStrassenPath N k t - g t| ≤ ε))
      Filter.atTop (nhds 1) := by
  set c_S : ℝ := (c / 3 + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hcS0 : 0 < c_S := by dsimp only [c_S]; have := div_pos one_pos log_four_thirds_pos_st; linarith only [hc0, this]
  have hcS1 : c_S < 1 / Real.log (4 / 3 : ℝ) := by
    dsimp only [c_S]
    linarith only [hc1, show (3 : ℝ) / Real.log (4 / 3 : ℝ) = 3 * (1 / Real.log (4 / 3 : ℝ)) by ring]
  have hgap : 0 < c_S - c / 3 := by
    dsimp only [c_S]
    linarith only [hc1, show (3 : ℝ) / Real.log (4 / 3 : ℝ) = 3 * (1 / Real.log (4 / 3 : ℝ)) by ring]
  set ε₁ : ℝ := min (ε / 16) (1 / 16)
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (by norm_num)
  have hε₁_le : ε₁ ≤ 1 / 16 := min_le_right _ _
  have hε_ge : 16 * ε₁ ≤ ε := by have := min_le_left (ε / 16) (1 / 16); linarith only [this]
  obtain ⟨J₀, hJ₀_big, hJ₀⟩ := exists_timeChange_threshold_st hε₁_pos
  have hcomb := probOddIcc_and_tendsto_one_st
    (syr_walk_strassen_upper_odd_Icc_st hcS0 hcS1 hε₁_pos)
    (probOddIcc_log_orbit_le_one_tendsto_st hcS0 hcS1)
  refine tendsto_probOddIcc_one_of_bad_le_st _ fun {γ} hγ => ?_
  obtain ⟨X₁, hX₁⟩ := Metric.tendsto_atTop.mp hcomb (γ / 2) (by positivity)
  set L₀ : ℝ := max (max 1000 ((8 * ((J₀ : ℝ) + 4)) ^ (4 : ℕ) + 16))
    (((16 * (c ^ (3 / 4 : ℝ) + 1) / (c_S - c / 3)) ^ (4 : ℕ)) + 16)
  set X₀ : ℕ := max (max X₁ 16) (⌈Real.exp L₀⌉₊ + 2)
  refine ⟨X₀, fun {X} hX => ?_⟩
  have hX16 : 16 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  set L : ℝ := Real.log (X : ℝ)
  have hL_ge : L₀ ≤ L := by
    have h1 : Real.exp L₀ ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by have : ⌈Real.exp L₀⌉₊ + 2 ≤ X := le_trans (le_max_right _ _) hX; omega))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hL_1000 : 1000 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL_ge
  have hL_pos : 0 < L := by linarith only [hL_1000]
  have hL4_8J : 8 * ((J₀ : ℝ) + 4) ≤ L ^ (1 / 4 : ℝ) := by
    have h1 : (8 * ((J₀ : ℝ) + 4)) ^ (4 : ℕ) ≤ L := by
      have h : (8 * ((J₀ : ℝ) + 4)) ^ (4 : ℕ) + 16 ≤ L₀ := le_trans (le_max_right _ _) (le_max_left _ _)
      linarith only [h, hL_ge]
    have hp := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
  have hH_ge : 4 * J₀ + 4 ≤ ⌊r_lo * L ^ (1 / 4 : ℝ)⌋₊ := by
    have hmul : (7 / 8 : ℝ) * (8 * ((J₀ : ℝ) + 4)) ≤ r_lo * L ^ (1 / 4 : ℝ) :=
      mul_le_mul hrlo hL4_8J (by positivity) (by linarith only [hrlo])
    exact Nat.le_floor (by push_cast; linarith only [hmul, Nat.cast_nonneg (α := ℝ) J₀])
  have hmono : probOddIcc X (fun N => ¬ ∀ k ∈ Finset.Icc ⌊r_lo * L ^ (1 / 4 : ℝ)⌋₊ ⌊c * L⌋₊,
        ∃ g : ℝ → ℝ, InStrassenBall g ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, |collatzStrassenPath N k t - g t| ≤ ε) ≤
      probOddIcc X (fun N => ¬ ((∀ j ∈ Finset.Icc ⌊(1 / 4 : ℝ) * L ^ (1 / 4 : ℝ)⌋₊ ⌊c_S * L⌋₊,
          ∃ g : ℝ → ℝ, InStrassenBall g ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
            |seqLinInterp (fun i => 2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) (t * (j : ℝ)) / walkLILScale j - g t| ≤ ε₁) ∧
        (∀ j ≤ ⌊c_S * L⌋₊,
          Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2) ≤ 1))) := by
    refine probOddIcc_mono X fun N hNO hbad ⟨hwalk, hlin⟩ => hbad fun k hk => ?_
    have hk_lo : ⌊r_lo * L ^ (1 / 4 : ℝ)⌋₊ ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_hi : k ≤ ⌊c * L⌋₊ := (Finset.mem_Icc.mp hk).2
    have hk_J0 : J₀ ≤ k := by omega
    set j_hi : ℕ := k / 3 + ⌈walkLILScale k⌉₊ + 8
    have hj_J0 : J₀ ≤ j_hi := by dsimp only [j_hi]; omega
    have hj_lo : ⌊(1 / 4 : ℝ) * L ^ (1 / 4 : ℝ)⌋₊ ≤ j_hi := by
      have h1 : ⌊(1 / 4 : ℝ) * L ^ (1 / 4 : ℝ)⌋₊ ≤ ⌊r_lo * L ^ (1 / 4 : ℝ)⌋₊ / 3 := by
        have ha : (⌊(1 / 4 : ℝ) * L ^ (1 / 4 : ℝ)⌋₊ : ℝ) ≤ (1 / 4 : ℝ) * L ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
        have hb : r_lo * L ^ (1 / 4 : ℝ) - 1 ≤ (⌊r_lo * L ^ (1 / 4 : ℝ)⌋₊ : ℝ) := by
          linarith only [Nat.lt_floor_add_one (r_lo * L ^ (1 / 4 : ℝ))]
        have h32 : (32 : ℝ) ≤ L ^ (1 / 4 : ℝ) := by
          have : (32 : ℝ) ≤ 8 * ((J₀ : ℝ) + 4) := by linarith only [Nat.cast_nonneg (α := ℝ) J₀]
          linarith only [this, hL4_8J]
        have hrL : (7 / 8 : ℝ) * L ^ (1 / 4 : ℝ) ≤ r_lo * L ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hrlo (by positivity)
        have hnat : 3 * ⌊(1 / 4 : ℝ) * L ^ (1 / 4 : ℝ)⌋₊ + 2 ≤ ⌊r_lo * L ^ (1 / 4 : ℝ)⌋₊ := by
          have : ((3 * ⌊(1 / 4 : ℝ) * L ^ (1 / 4 : ℝ)⌋₊ + 2 : ℕ) : ℝ) ≤ (⌊r_lo * L ^ (1 / 4 : ℝ)⌋₊ : ℝ) := by
            push_cast; linarith only [ha, hb, h32, hrL]
          exact_mod_cast this
        omega
      dsimp only [j_hi]; omega
    have hth_k := hJ₀ hk_J0
    have hth_j := hJ₀ hj_J0
    have hj_le_k : j_hi ≤ k := by
      have h1 : (⌈walkLILScale k⌉₊ : ℝ) ≤ walkLILScale k + 1 := (Nat.ceil_lt_add_one (walkLILScale_pos_st (by omega : 16 ≤ k)).le).le
      have h2 : (j_hi : ℝ) ≤ (k : ℝ) / 3 + (k : ℝ) / 8 + 9 := by
        dsimp only [j_hi]; push_cast
        have hdiv : ((k / 3 : ℕ) : ℝ) ≤ (k : ℝ) / 3 := by
          have : ((k / 3 : ℕ) : ℝ) * 3 ≤ (k : ℝ) := by exact_mod_cast Nat.div_mul_le_self k 3
          linarith only [this]
        linarith only [hdiv, h1, hth_k.2.2.2.2.1, walkLILScale_pos_st (by omega : 16 ≤ k)]
      have hkR : (1000000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1000000 ≤ k)
      exact (Nat.cast_le (α := ℝ)).mp (by linarith only [h2, hkR])
    have hj_hi : j_hi ≤ ⌊c_S * L⌋₊ := by
      have hsc_k_le : walkLILScale k ≤ 2 * (k : ℝ) ^ (3 / 4 : ℝ) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have h1 := log_le_rpow_div_st (α := 1 / 4) (by norm_num) hk_pos
        have h4 : (4 : ℝ) ≤ (k : ℝ) ^ (1 / 4 : ℝ) := by
          have hp := Real.rpow_le_rpow (by norm_num) (show (4 : ℝ) ^ (4 : ℕ) ≤ (k : ℝ) by norm_num; exact_mod_cast (by omega : 256 ≤ k)) (show (0 : ℝ) ≤ 1 / 4 by norm_num)
          rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
        have hsq : (k : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (k : ℝ) := by
          rw [← Real.rpow_add hk_pos, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
        have hll : Real.log (Real.log (k : ℝ)) ≤ Real.sqrt (k : ℝ) := by
          have ha : Real.log (Real.log (k : ℝ)) ≤ Real.log (k : ℝ) := by
            linarith only [Real.log_le_sub_one_of_pos (Real.log_pos (Nat.one_lt_cast.mpr (by omega : 1 < k)))]
          have hb : 4 * (k : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt (k : ℝ) := by nlinarith only [h4, hsq, Real.rpow_nonneg hk_pos.le (1 / 4 : ℝ)]
          linarith only [ha, h1, hb, show (k : ℝ) ^ (1 / 4 : ℝ) / (1 / 4) = 4 * (k : ℝ) ^ (1 / 4 : ℝ) by ring]
        unfold walkLILScale
        have hsq2 : 4 * (k : ℝ) * Real.log (Real.log (k : ℝ)) ≤ (2 * (k : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
          rw [mul_pow, show ((k : ℝ) ^ (3 / 4 : ℝ)) ^ (2 : ℕ) = ((k : ℝ) ^ (3 / 4 : ℝ)) ^ ((2 : ℕ) : ℝ) by rw [Real.rpow_natCast],
            ← Real.rpow_mul hk_pos.le, show (3 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 + 1 / 2 by norm_num,
            Real.rpow_add hk_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
          nlinarith only [hll, hk_pos]
        calc Real.sqrt (4 * (k : ℝ) * Real.log (Real.log (k : ℝ)))
            ≤ Real.sqrt ((2 * (k : ℝ) ^ (3 / 4 : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq2
          _ = 2 * (k : ℝ) ^ (3 / 4 : ℝ) := Real.sqrt_sq (by positivity)
      have hk_cL : (k : ℝ) ≤ c * L := le_trans (Nat.cast_le.mpr hk_hi) (Nat.floor_le (by positivity))
      have hk34 : (k : ℝ) ^ (3 / 4 : ℝ) ≤ c ^ (3 / 4 : ℝ) * L ^ (3 / 4 : ℝ) := by
        rw [← Real.mul_rpow hc0.le hL_pos.le]
        exact Real.rpow_le_rpow (Nat.cast_nonneg k) hk_cL (by norm_num)
      have hL4_ge : 16 * (c ^ (3 / 4 : ℝ) + 1) / (c_S - c / 3) ≤ L ^ (1 / 4 : ℝ) := by
        have h1 : (16 * (c ^ (3 / 4 : ℝ) + 1) / (c_S - c / 3)) ^ (4 : ℕ) ≤ L := by
          have h : (16 * (c ^ (3 / 4 : ℝ) + 1) / (c_S - c / 3)) ^ (4 : ℕ) + 16 ≤ L₀ := le_max_right _ _
          linarith only [h, hL_ge]
        have hp := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
        rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
      have hrem : 2 * c ^ (3 / 4 : ℝ) * L ^ (3 / 4 : ℝ) + 10 ≤ (c_S - c / 3) * L := by
        have h1 := (div_le_iff₀ hgap).mp hL4_ge
        have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hL_pos.le (3 / 4 : ℝ))
        have hrhs : L ^ (1 / 4 : ℝ) * (c_S - c / 3) * L ^ (3 / 4 : ℝ) = (c_S - c / 3) * L := by
          rw [mul_right_comm, ← Real.rpow_add hL_pos, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one, mul_comm]
        rw [hrhs] at hmul
        have hL34_ge1 : 1 ≤ L ^ (3 / 4 : ℝ) := Real.one_le_rpow (by linarith only [hL_1000]) (by norm_num)
        nlinarith only [hmul, hL34_ge1, show (0 : ℝ) ≤ c ^ (3 / 4 : ℝ) by positivity]
      have hj_le_R : (j_hi : ℝ) ≤ c_S * L - 1 := by
        have h1 : (⌈walkLILScale k⌉₊ : ℝ) ≤ walkLILScale k + 1 := (Nat.ceil_lt_add_one (walkLILScale_pos_st (by omega : 16 ≤ k)).le).le
        have hdiv : ((k / 3 : ℕ) : ℝ) ≤ (k : ℝ) / 3 := by
          have : ((k / 3 : ℕ) : ℝ) * 3 ≤ (k : ℝ) := by exact_mod_cast Nat.div_mul_le_self k 3
          linarith only [this]
        dsimp only [j_hi]; push_cast; linarith only [hdiv, h1, hsc_k_le, hk_cL, hk34, hrem]
      exact Nat.le_floor (by linarith only [hj_le_R])
    obtain ⟨g, hg, hgt⟩ := hwalk j_hi (Finset.mem_Icc.mpr ⟨hj_lo, hj_hi⟩)
    have hsc_mono : walkLILScale j_hi ≤ walkLILScale k := walkLILScale_mono_st (by omega) hj_le_k
    have hW_jhi : |2 * (j_hi : ℝ) - ((syracuseVals j_hi N).sum : ℝ)| ≤ 2 * walkLILScale j_hi := by
      have h1 := hgt 1 ⟨zero_le_one, le_rfl⟩
      rw [one_mul, seqLinInterp_nat] at h1
      have hg1 := hg.abs_le_one zero_le_one le_rfl
      have htri := abs_sub_le ((2 * (j_hi : ℝ) - ((syracuseVals j_hi N).sum : ℝ)) / walkLILScale j_hi) (g 1) 0
      rw [sub_zero, sub_zero] at htri
      have h2 : |(2 * (j_hi : ℝ) - ((syracuseVals j_hi N).sum : ℝ)) / walkLILScale j_hi| ≤ 2 := by linarith only [htri, hg1, h1, hε₁_le]
      rw [abs_div, abs_of_pos (walkLILScale_pos_st (by omega)), div_le_iff₀ (walkLILScale_pos_st (by omega))] at h2
      exact h2
    have hk_le_τ : k ≤ j_hi + (syracuseVals j_hi N).sum := by
      have h1 : (k : ℝ) + 2 * walkLILScale j_hi ≤ 3 * (j_hi : ℝ) := by
        have hceil : walkLILScale k ≤ (⌈walkLILScale k⌉₊ : ℝ) := Nat.le_ceil _
        have hdiv : (k : ℝ) ≤ 3 * ((k / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast (by omega : k ≤ 3 * (k / 3) + 2)
        dsimp only [j_hi]; push_cast; linarith only [hceil, hdiv, hsc_mono, walkLILScale_pos_st (by omega : 16 ≤ j_hi)]
      have h2 := (abs_le.mp hW_jhi).2
      exact (Nat.cast_le (α := ℝ)).mp (by rw [Nat.cast_add]; linarith only [h1, h2])
    have hk_close : |3 * (j_hi : ℝ) - (k : ℝ)| ≤ 12 * walkLILScale j_hi + 32 := by
      have hsc_k_j : walkLILScale k ≤ (5 / 2 : ℝ) * walkLILScale j_hi :=
        hth_j.2.2.2.2.2 hj_le_k (by dsimp only [j_hi]; omega)
      have hceil_le : (⌈walkLILScale k⌉₊ : ℝ) ≤ walkLILScale k + 1 :=
        (Nat.ceil_lt_add_one (walkLILScale_pos_st (by omega : 16 ≤ k)).le).le
      have hdiv_le : 3 * ((k / 3 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 3 * (k / 3) ≤ k)
      have hdiv_ge : (k : ℝ) ≤ 3 * ((k / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast (by omega : k ≤ 3 * (k / 3) + 2)
      rw [abs_le]; constructor
      · dsimp only [j_hi]; push_cast; linarith only [hdiv_ge, show (0 : ℝ) ≤ (⌈walkLILScale k⌉₊ : ℝ) by positivity, walkLILScale_pos_st (by omega : 16 ≤ j_hi)]
      · dsimp only [j_hi]; push_cast; linarith only [hdiv_le, hceil_le, hsc_k_j, walkLILScale_pos_st (by omega : 16 ≤ j_hi)]
    exact ⟨g, hg, collatz_strassen_of_syr_det_st (Finset.mem_filter.mp hNO).2 hg hε₁_pos hε₁_le hε_ge
      (by omega) (by omega) (fun j hj => hlin j (le_trans hj hj_hi)) hgt hk_le_τ hk_close
      hth_j.1 hth_j.2.1 hth_k.2.1 hth_j.2.2.1 hth_j.2.2.2.1⟩
  have hbad_le : probOddIcc X (fun N => ¬ ((∀ j ∈ Finset.Icc ⌊(1 / 4 : ℝ) * L ^ (1 / 4 : ℝ)⌋₊ ⌊c_S * L⌋₊,
        ∃ g : ℝ → ℝ, InStrassenBall g ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
          |seqLinInterp (fun i => 2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) (t * (j : ℝ)) / walkLILScale j - g t| ≤ ε₁) ∧
      (∀ j ≤ ⌊c_S * L⌋₊,
        Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2) ≤ 1))) ≤ γ := by
    rw [probOddIcc_compl_st (by omega : 1 ≤ X)]
    have h1 := abs_lt.mp (by simpa only [Real.dist_eq] using hX₁ X (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX))
    linarith only [h1.1, hγ]
  exact le_trans hmono hbad_le

/-- **Standard Collatz (`C^k`) Upper Strassen Inclusion on `oddIcc X` (`0 < c < 3 / log(4/3)`, `4.82×` Past Terras)**. -/
theorem standard_strassen_upper_odd_Icc {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 3 / Real.log (4 / 3 : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun X => probOddIcc X (fun N =>
      ∀ k ∈ Finset.Icc ⌊(Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (X : ℝ)⌋₊,
        ∃ g : ℝ → ℝ, InStrassenBall g ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1, |collatzStrassenPath N k t - g t| ≤ ε))
      Filter.atTop (nhds 1) := by
  simpa only [one_mul] using standard_strassen_upper_odd_Icc_rlo_st (r_lo := 1) (by norm_num) le_rfl hc0 hc1 hε

/-- **Standard Collatz (`C^k`) Lower Strassen Density on `oddIcc X` (`0 < c < 3 / log(4/3)`)**. -/
theorem standard_strassen_lower_odd_Icc {g : ℝ → ℝ} (hg : InStrassenBall g)
    {c : ℝ} (hc0 : 0 < c) {ε : ℝ} (hε : 0 < ε) (d : ℕ) :
    Filter.Tendsto (fun X => probOddIcc X (fun N =>
      ∃ k ∈ Finset.Icc (⌊(Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ + d) ⌊c * Real.log (X : ℝ)⌋₊,
        ∀ t ∈ Set.Icc (0 : ℝ) 1, |collatzStrassenPath N k t - g t| ≤ ε))
      Filter.atTop (nhds 1) := by
  set c_S : ℝ := min (c / 6) (1 / (2 * Real.log (4 / 3 : ℝ)))
  have hcS0 : 0 < c_S := lt_min (by positivity) (by have := log_four_thirds_pos_st; positivity)
  have hcS1 : c_S < 1 / Real.log (4 / 3 : ℝ) := by
    have h1 : c_S ≤ 1 / (2 * Real.log (4 / 3 : ℝ)) := min_le_right _ _
    have h2 : 1 / (2 * Real.log (4 / 3 : ℝ)) < 1 / Real.log (4 / 3 : ℝ) := by
      have := log_four_thirds_pos_st
      rw [div_lt_div_iff₀ (by positivity) this]; linarith only [this]
    exact lt_of_le_of_lt h1 h2
  set ε₁ : ℝ := min (ε / 16) (1 / 16)
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (by norm_num)
  have hε₁_le : ε₁ ≤ 1 / 16 := min_le_right _ _
  have hε_ge : 16 * ε₁ ≤ ε := by have := min_le_left (ε / 16) (1 / 16); linarith only [this]
  obtain ⟨J₀, hJ₀_big, hJ₀⟩ := exists_timeChange_threshold_st hε₁_pos
  have hcomb := probOddIcc_and_tendsto_one_st
    (syr_walk_strassen_lower_odd_Icc_st hg hcS0 hε₁_pos (d + 64))
    (probOddIcc_log_orbit_le_one_tendsto_st hcS0 hcS1)
  refine tendsto_probOddIcc_one_of_bad_le_st _ fun {γ} hγ => ?_
  obtain ⟨X₁, hX₁⟩ := Metric.tendsto_atTop.mp hcomb (γ / 2) (by positivity)
  set L₀ : ℝ := max (max 1000 (((J₀ : ℝ) + 4) ^ (4 : ℕ) + 16)) (4 / c + 16)
  set X₀ : ℕ := max (max X₁ 16) (⌈Real.exp L₀⌉₊ + 2)
  refine ⟨X₀, fun {X} hX => ?_⟩
  have hX16 : 16 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  set L : ℝ := Real.log (X : ℝ)
  have hL_ge : L₀ ≤ L := by
    have h1 : Real.exp L₀ ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by have : ⌈Real.exp L₀⌉₊ + 2 ≤ X := le_trans (le_max_right _ _) hX; omega))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hL_pos : 0 < L := by have : 1000 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL_ge; linarith only [this]
  have hH_ge : J₀ ≤ ⌊L ^ (1 / 4 : ℝ)⌋₊ := by
    have h1 : ((J₀ : ℝ) + 4) ^ (4 : ℕ) ≤ L := by
      have h : ((J₀ : ℝ) + 4) ^ (4 : ℕ) + 16 ≤ L₀ := le_trans (le_max_right _ _) (le_max_left _ _)
      linarith only [h, hL_ge]
    have hp := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
    exact Nat.le_floor (by linarith only [hp])
  have hmono : probOddIcc X (fun N => ¬ ∃ k ∈ Finset.Icc (⌊L ^ (1 / 4 : ℝ)⌋₊ + d) ⌊c * L⌋₊,
        ∀ t ∈ Set.Icc (0 : ℝ) 1, |collatzStrassenPath N k t - g t| ≤ ε) ≤
      probOddIcc X (fun N => ¬ ((∃ j ∈ Finset.Icc (⌊L ^ (1 / 4 : ℝ)⌋₊ + (d + 64)) ⌊c_S * L⌋₊,
          ∀ t ∈ Set.Icc (0 : ℝ) 1,
            |seqLinInterp (fun i => 2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) (t * (j : ℝ)) / walkLILScale j - g t| ≤ ε₁) ∧
        (∀ j ≤ ⌊c_S * L⌋₊,
          Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2) ≤ 1))) := by
    refine probOddIcc_mono X fun N hNO hbad ⟨⟨j_hi, hj_mem, hgt⟩, hlin⟩ => hbad ?_
    have hj_lo : ⌊L ^ (1 / 4 : ℝ)⌋₊ + (d + 64) ≤ j_hi := (Finset.mem_Icc.mp hj_mem).1
    have hj_hi : j_hi ≤ ⌊c_S * L⌋₊ := (Finset.mem_Icc.mp hj_mem).2
    have hj_J0 : J₀ ≤ j_hi := by omega
    have hth_j := hJ₀ hj_J0
    set k : ℕ := 3 * j_hi - (⌈2 * walkLILScale j_hi⌉₊ + 4)
    have hsub_le : ⌈2 * walkLILScale j_hi⌉₊ + 4 ≤ j_hi := by
      have h1 : (⌈2 * walkLILScale j_hi⌉₊ : ℝ) ≤ 2 * walkLILScale j_hi + 1 :=
        (Nat.ceil_lt_add_one (by have := walkLILScale_pos_st (by omega : 16 ≤ j_hi); positivity)).le
      have h2 : ((⌈2 * walkLILScale j_hi⌉₊ + 4 : ℕ) : ℝ) ≤ (j_hi : ℝ) := by
        push_cast; linarith only [h1, hth_j.2.2.2.2.1, Nat.cast_nonneg (α := ℝ) j_hi]
      exact_mod_cast h2
    have hk_ge_j : j_hi ≤ k := by dsimp only [k]; omega
    have hk_J0 : J₀ ≤ k := le_trans hj_J0 hk_ge_j
    have hth_k := hJ₀ hk_J0
    have hk_hi : k ≤ ⌊c * L⌋₊ := by
      have h1 : (k : ℝ) ≤ 3 * (j_hi : ℝ) := by exact_mod_cast (by dsimp only [k]; omega : k ≤ 3 * j_hi)
      have h2 : (j_hi : ℝ) ≤ c_S * L := le_trans (Nat.cast_le.mpr hj_hi) (Nat.floor_le (by positivity))
      have h3 : 3 * (c_S * L) ≤ c * L / 2 := by
        have := mul_le_mul_of_nonneg_right (min_le_left (c / 6) (1 / (2 * Real.log (4 / 3 : ℝ)))) hL_pos.le
        linarith only [this]
      have h4 : 2 ≤ c * L / 2 := by
        have ha : 4 / c ≤ L := by have : 4 / c + 16 ≤ L₀ := le_max_right _ _; linarith only [this, hL_ge]
        have := (div_le_iff₀ hc0).mp ha; linarith only [this]
      exact Nat.le_floor (by linarith only [h1, h2, h3, h4])
    have hW_jhi : |2 * (j_hi : ℝ) - ((syracuseVals j_hi N).sum : ℝ)| ≤ 2 * walkLILScale j_hi := by
      have h1 := hgt 1 ⟨zero_le_one, le_rfl⟩
      rw [one_mul, seqLinInterp_nat] at h1
      have hg1 := hg.abs_le_one zero_le_one le_rfl
      have htri := abs_sub_le ((2 * (j_hi : ℝ) - ((syracuseVals j_hi N).sum : ℝ)) / walkLILScale j_hi) (g 1) 0
      rw [sub_zero, sub_zero] at htri
      have h2 : |(2 * (j_hi : ℝ) - ((syracuseVals j_hi N).sum : ℝ)) / walkLILScale j_hi| ≤ 2 := by linarith only [htri, hg1, h1, hε₁_le]
      rw [abs_div, abs_of_pos (walkLILScale_pos_st (by omega)), div_le_iff₀ (walkLILScale_pos_st (by omega))] at h2
      exact h2
    have hk_le_τ : k ≤ j_hi + (syracuseVals j_hi N).sum := by
      have h1 : (k : ℝ) ≤ 3 * (j_hi : ℝ) - 2 * walkLILScale j_hi := by
        have hceil : 2 * walkLILScale j_hi ≤ (⌈2 * walkLILScale j_hi⌉₊ : ℝ) := Nat.le_ceil _
        have hsub : (k : ℝ) = 3 * (j_hi : ℝ) - ((⌈2 * walkLILScale j_hi⌉₊ + 4 : ℕ) : ℝ) := by
          dsimp only [k]; rw [Nat.cast_sub (by omega : ⌈2 * walkLILScale j_hi⌉₊ + 4 ≤ 3 * j_hi)]; push_cast; ring
        push_cast at hsub; linarith only [hsub, hceil]
      have h2 := (abs_le.mp hW_jhi).2
      exact (Nat.cast_le (α := ℝ)).mp (by rw [Nat.cast_add]; linarith only [h1, h2])
    have hk_close : |3 * (j_hi : ℝ) - (k : ℝ)| ≤ 12 * walkLILScale j_hi + 32 := by
      have hsub : 3 * (j_hi : ℝ) - (k : ℝ) = ((⌈2 * walkLILScale j_hi⌉₊ + 4 : ℕ) : ℝ) := by
        dsimp only [k]; rw [Nat.cast_sub (by omega : ⌈2 * walkLILScale j_hi⌉₊ + 4 ≤ 3 * j_hi)]; push_cast; ring
      rw [hsub, abs_of_nonneg (Nat.cast_nonneg _)]
      have hceil_le : (⌈2 * walkLILScale j_hi⌉₊ : ℝ) ≤ 2 * walkLILScale j_hi + 1 :=
        (Nat.ceil_lt_add_one (by have := walkLILScale_pos_st (by omega : 16 ≤ j_hi); positivity)).le
      push_cast; linarith only [hceil_le, walkLILScale_pos_st (by omega : 16 ≤ j_hi)]
    refine ⟨k, Finset.mem_Icc.mpr ⟨by omega, hk_hi⟩, ?_⟩
    exact collatz_strassen_of_syr_det_st (Finset.mem_filter.mp hNO).2 hg hε₁_pos hε₁_le hε_ge
      (by omega) (by omega) (fun j hj => hlin j (le_trans hj hj_hi)) hgt hk_le_τ hk_close
      hth_j.1 hth_j.2.1 hth_k.2.1 hth_j.2.2.1 hth_j.2.2.2.1
  have hbad_le : probOddIcc X (fun N => ¬ ((∃ j ∈ Finset.Icc (⌊L ^ (1 / 4 : ℝ)⌋₊ + (d + 64)) ⌊c_S * L⌋₊,
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          |seqLinInterp (fun i => 2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) (t * (j : ℝ)) / walkLILScale j - g t| ≤ ε₁) ∧
      (∀ j ≤ ⌊c_S * L⌋₊,
        Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2) ≤ 1))) ≤ γ := by
    rw [probOddIcc_compl_st (by omega : 1 ≤ X)]
    have h1 := abs_lt.mp (by simpa only [Real.dist_eq] using hX₁ X (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX))
    linarith only [h1.1, hγ]
  exact le_trans hmono hbad_le

/-- **Combined Standard Collatz (`C^k`) Functional Strassen LIL on `oddIcc X` (`4.82×` Past Terras)**. -/
theorem standard_strassen_odd_Icc {c : ℝ} (hc0 : 0 < c) (hc1 : c < 3 / Real.log (4 / 3 : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun X => probOddIcc X (fun N =>
      ∀ k ∈ Finset.Icc ⌊(Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (X : ℝ)⌋₊,
        ∃ g : ℝ → ℝ, InStrassenBall g ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, |collatzStrassenPath N k t - g t| ≤ ε))
      Filter.atTop (nhds 1) ∧
    ∀ {g : ℝ → ℝ}, InStrassenBall g →
      Filter.Tendsto (fun X => probOddIcc X (fun N =>
        ∃ k ∈ Finset.Icc ⌊(Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (X : ℝ)⌋₊,
          ∀ t ∈ Set.Icc (0 : ℝ) 1, |collatzStrassenPath N k t - g t| ≤ ε))
        Filter.atTop (nhds 1) :=
  ⟨standard_strassen_upper_odd_Icc hc0 hc1 hε, fun hg => by
    simpa only [add_zero] using standard_strassen_lower_odd_Icc hg hc0 hε 0⟩

/-! ### 3d. Unified `2^v`-Shell Lift to `HasNatDensityOne` & `probIcc X → 1` for All Three Collatz Maps -/

/-- Abstract `2^v`-shell density lift: if for every `K₂` there is a good odd-integer event `G`
with `probOddIcc X G → 1` and threshold `m_thr` such that `G m` implies `P (2^v * m)` for all
`v < K₂` and odd `m ≥ m_thr`, then `P` has natural density `1` on ALL `ℕ`! -/
private theorem hasNatDensityOne_of_oddIcc_shells_st (P : ℕ → Prop)
    (h_shell : ∀ K₂ : ℕ, ∃ (G : ℕ → Prop) (m_thr : ℕ),
      Filter.Tendsto (fun X => probOddIcc X G) Filter.atTop (nhds 1) ∧
      ∀ v < K₂, ∀ m, Odd m → m_thr ≤ m → G m → P (2 ^ v * m)) :
    HasNatDensityOne P := by
  intro M hM
  have hM1 : 1 ≤ M := by omega
  set K₂ : ℕ := 2 * M + 1
  have h2K₂ : 2 * M ≤ 2 ^ K₂ := by have hlt : K₂ < 2 ^ K₂ := Nat.lt_two_pow_self; omega
  set δ : ℝ := 1 / (4 * (M : ℝ))
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨G, m_thr, hG, hdet⟩ := h_shell K₂
  obtain ⟨Y₀, hY₀⟩ := Metric.tendsto_atTop.mp hG δ hδ_pos
  set X₀ : ℕ := max (2 ^ K₂ * max Y₀ 2) (8 * M * K₂ * (m_thr + 2) + 8 * M)
  refine ⟨X₀, fun X hX => ?_⟩
  have hsub_tot : (Finset.Icc 1 X).filter (fun n => ¬ P n) ⊆
      ((Finset.Icc 1 X).filter (fun n => K₂ ≤ twoVal n)) ∪
      (Finset.range K₂).biUnion (fun v =>
        ((oddIcc (X / 2 ^ v)).filter (fun m => ¬ P (2 ^ v * m))).image (fun m => 2 ^ v * m)) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn1, hnX⟩, hnotP⟩
    by_cases hv : K₂ ≤ twoVal n
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hnX⟩, hv⟩)
    · push Not at hv
      apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨twoVal n, Finset.mem_range.mpr hv,
        Finset.mem_image.mpr ⟨stripTwos n, ?_, twoVal_mul_stripTwos n⟩⟩
      simp only [Finset.mem_filter, oddIcc, Finset.mem_Icc]
      refine ⟨⟨⟨stripTwos_pos (by omega), ?_⟩, Nat.odd_iff.mpr (stripTwos_mod_two (by omega))⟩, ?_⟩
      · rw [Nat.le_div_iff_mul_le (by positivity), Nat.mul_comm, twoVal_mul_stripTwos n]; exact hnX
      · rwa [twoVal_mul_stripTwos n]
  have htail_card : ((Finset.Icc 1 X).filter (fun n => K₂ ≤ twoVal n)).card ≤ X / 2 ^ K₂ := by
    have hcardIcc : (Finset.Icc 1 (X / 2 ^ K₂)).card = X / 2 ^ K₂ := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    rw [← hcardIcc]
    refine Finset.card_le_card_of_injOn (fun n => n / 2 ^ K₂) ?_ ?_
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      have hdvd : 2 ^ K₂ ∣ n := by
        rw [← twoVal_mul_stripTwos n]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hn.2) _
      rcases hdvd with ⟨q, hq⟩
      have hq_pos : 1 ≤ q := by
        by_contra h0
        have hq0 : q = 0 := by omega
        rw [hq0, mul_zero] at hq
        have hn1 := hn.1.1
        omega
      have hdiv : n / 2 ^ K₂ = q := by rw [hq, Nat.mul_div_cancel_left _ (by positivity)]
      rw [hdiv]; exact ⟨hq_pos, by rw [Nat.le_div_iff_mul_le (by positivity), mul_comm, ← hq]; exact hn.1.2⟩
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
      have hd1 : 2 ^ K₂ ∣ n₁ := by rw [← twoVal_mul_stripTwos n₁]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hn₁.2) _
      have hd2 : 2 ^ K₂ ∣ n₂ := by rw [← twoVal_mul_stripTwos n₂]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hn₂.2) _
      have h1 := Nat.mul_div_cancel' hd1; have h2 := Nat.mul_div_cancel' hd2
      dsimp only at heq; rw [← h1, ← h2, heq]
  have hshell_card : ∀ v ∈ Finset.range K₂,
      (((oddIcc (X / 2 ^ v)).filter (fun m => ¬ P (2 ^ v * m))).card : ℝ) ≤
        (m_thr : ℝ) + δ * ((oddIcc (X / 2 ^ v)).card : ℝ) := by
    intro v hv
    have hvlt : v < K₂ := Finset.mem_range.mp hv
    set Yv : ℕ := X / 2 ^ v
    have hYv_ge0 : Y₀ ≤ Yv := by
      have h2v : 2 ^ v ≤ 2 ^ K₂ := Nat.pow_le_pow_right (by decide) hvlt.le
      have hmul : 2 ^ v * Y₀ ≤ X :=
        le_trans (Nat.mul_le_mul h2v (le_max_left _ _)) (le_trans (le_max_left _ _) hX)
      exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm]; exact hmul)
    have hYv_pos : 1 ≤ Yv := by
      have h2v : 2 ^ v ≤ 2 ^ K₂ := Nat.pow_le_pow_right (by decide) hvlt.le
      have hmul : 2 ^ v * 2 ≤ X :=
        le_trans (Nat.mul_le_mul h2v (le_max_right _ _)) (le_trans (le_max_left _ _) hX)
      have : 2 ≤ Yv := (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm]; exact hmul)
      omega
    have hsub_v : (oddIcc Yv).filter (fun m => ¬ P (2 ^ v * m)) ⊆
        Finset.range m_thr ∪ (@Finset.filter ℕ (fun m => ¬ G m) (fun a => Classical.propDecidable _) (oddIcc Yv)) := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmI, hnotP⟩
      by_cases hsm : m < m_thr
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr hsm)
      · push Not at hsm
        exact Finset.mem_union_right _ (by
          simp only [Finset.mem_filter]
          exact ⟨hmI, fun hGm => hnotP (hdet v hvlt m (Finset.mem_filter.mp hmI).2 hsm hGm)⟩)
    have hcard_v : ((oddIcc Yv).filter (fun m => ¬ P (2 ^ v * m))).card ≤
        m_thr + (@Finset.filter ℕ (fun m => ¬ G m) (fun a => Classical.propDecidable _) (oddIcc Yv)).card := by
      calc _ ≤ (Finset.range m_thr).card +
              (@Finset.filter ℕ (fun m => ¬ G m) (fun a => Classical.propDecidable _) (oddIcc Yv)).card :=
            le_trans (Finset.card_le_card hsub_v) (Finset.card_union_le _ _)
        _ = m_thr + (@Finset.filter ℕ (fun m => ¬ G m) (fun a => Classical.propDecidable _) (oddIcc Yv)).card := by
            rw [Finset.card_range]
    have hden_pos : (0 : ℝ) < ((oddIcc Yv).card : ℝ) := by rw [oddIcc_card_eq]; exact Nat.cast_pos.mpr (by omega)
    have hG_bd : ((@Finset.filter ℕ (fun m => ¬ G m) (fun a => Classical.propDecidable _) (oddIcc Yv)).card : ℝ) ≤
        δ * ((oddIcc Yv).card : ℝ) := by
      have h := hY₀ Yv hYv_ge0
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith only [probOddIcc_le_one Yv G]),
          ← probOddIcc_compl_st hYv_pos G] at h
      unfold probOddIcc at h
      exact le_of_lt ((div_lt_iff₀ hden_pos).mp h)
    have hcardR : (((oddIcc Yv).filter (fun m => ¬ P (2 ^ v * m))).card : ℝ) ≤
        (m_thr : ℝ) + ((@Finset.filter ℕ (fun m => ¬ G m) (fun a => Classical.propDecidable _) (oddIcc Yv)).card : ℝ) := by
      exact_mod_cast hcard_v
    linarith only [hcardR, hG_bd]
  have hcard_tot : (((Finset.Icc 1 X).filter (fun n => ¬ P n)).card : ℝ) ≤
      (X : ℝ) / (2 : ℝ) ^ K₂ + (K₂ : ℝ) * (m_thr : ℝ) +
      δ * ∑ v ∈ Finset.range K₂, ((oddIcc (X / 2 ^ v)).card : ℝ) := by
    have hnat1 : ((Finset.Icc 1 X).filter (fun n => ¬ P n)).card ≤
        X / 2 ^ K₂ + ∑ v ∈ Finset.range K₂, ((oddIcc (X / 2 ^ v)).filter (fun m => ¬ P (2 ^ v * m))).card := by
      calc _ ≤ ((Finset.Icc 1 X).filter (fun n => K₂ ≤ twoVal n)).card +
              ((Finset.range K₂).biUnion (fun v =>
                ((oddIcc (X / 2 ^ v)).filter (fun m => ¬ P (2 ^ v * m))).image (fun m => 2 ^ v * m))).card :=
            le_trans (Finset.card_le_card hsub_tot) (Finset.card_union_le _ _)
        _ ≤ X / 2 ^ K₂ + ∑ v ∈ Finset.range K₂,
              (((oddIcc (X / 2 ^ v)).filter (fun m => ¬ P (2 ^ v * m))).image (fun m => 2 ^ v * m)).card :=
            Nat.add_le_add htail_card Finset.card_biUnion_le
        _ ≤ X / 2 ^ K₂ + ∑ v ∈ Finset.range K₂, ((oddIcc (X / 2 ^ v)).filter (fun m => ¬ P (2 ^ v * m))).card :=
            Nat.add_le_add_left (Finset.sum_le_sum fun _ _ => Finset.card_image_le) _
    have hR1 : (((Finset.Icc 1 X).filter (fun n => ¬ P n)).card : ℝ) ≤
        ((X / 2 ^ K₂ : ℕ) : ℝ) + ∑ v ∈ Finset.range K₂, (((oddIcc (X / 2 ^ v)).filter (fun m => ¬ P (2 ^ v * m))).card : ℝ) := by
      exact_mod_cast hnat1
    have hdiv_le : ((X / 2 ^ K₂ : ℕ) : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ K₂ := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self X (2 ^ K₂)
    have hsum_sh : ∑ v ∈ Finset.range K₂, (((oddIcc (X / 2 ^ v)).filter (fun m => ¬ P (2 ^ v * m))).card : ℝ) ≤
        (K₂ : ℝ) * (m_thr : ℝ) + δ * ∑ v ∈ Finset.range K₂, ((oddIcc (X / 2 ^ v)).card : ℝ) := by
      calc _ ≤ ∑ v ∈ Finset.range K₂, ((m_thr : ℝ) + δ * ((oddIcc (X / 2 ^ v)).card : ℝ)) :=
            Finset.sum_le_sum hshell_card
        _ = (K₂ : ℝ) * (m_thr : ℝ) + δ * ∑ v ∈ Finset.range K₂, ((oddIcc (X / 2 ^ v)).card : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
    linarith only [hR1, hdiv_le, hsum_sh]
  have hodd_sum : ∑ v ∈ Finset.range K₂, ((oddIcc (X / 2 ^ v)).card : ℝ) ≤ (X : ℝ) + (K₂ : ℝ) := by
    have hterm : ∀ v ∈ Finset.range K₂, ((oddIcc (X / 2 ^ v)).card : ℝ) ≤ (X : ℝ) * (1 / 2 : ℝ) ^ (v + 1) + 1 := by
      intro v _
      rw [oddIcc_card_eq]
      have h1 : (((X / 2 ^ v + 1) / 2 : ℕ) : ℝ) ≤ ((X / 2 ^ v : ℕ) : ℝ) / 2 + 1 := by
        have hR : 2 * (((X / 2 ^ v + 1) / 2 : ℕ) : ℝ) ≤ ((X / 2 ^ v : ℕ) : ℝ) + 1 := by exact_mod_cast Nat.mul_div_le (X / 2 ^ v + 1) 2
        linarith only [hR]
      have h2 : ((X / 2 ^ v : ℕ) : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ v := by
        rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self X (2 ^ v)
      have h3 : (X : ℝ) / (2 : ℝ) ^ v / 2 = (X : ℝ) * (1 / 2 : ℝ) ^ (v + 1) := by rw [pow_succ, one_div_pow]; ring
      linarith only [h1, h2, h3]
    have hgeom : ∑ v ∈ Finset.range K₂, (1 / 2 : ℝ) ^ (v + 1) ≤ 1 := by
      have hsum : ∑ v ∈ Finset.range K₂, (1 / 2 : ℝ) ^ (v + 1) = 1 - (1 / 2 : ℝ) ^ K₂ := by
        induction K₂ with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
      linarith only [hsum, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) K₂]
    calc ∑ v ∈ Finset.range K₂, ((oddIcc (X / 2 ^ v)).card : ℝ)
        ≤ ∑ v ∈ Finset.range K₂, ((X : ℝ) * (1 / 2 : ℝ) ^ (v + 1) + 1) := Finset.sum_le_sum hterm
      _ = (X : ℝ) * (∑ v ∈ Finset.range K₂, (1 / 2 : ℝ) ^ (v + 1)) + (K₂ : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      _ ≤ (X : ℝ) * 1 + (K₂ : ℝ) := add_le_add (mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg X)) le_rfl
      _ = (X : ℝ) + (K₂ : ℝ) := by rw [mul_one]
  have h1 : (M : ℝ) * ((X : ℝ) / (2 : ℝ) ^ K₂) ≤ (X : ℝ) / 2 := by
    have h2K₂R : 2 * (M : ℝ) ≤ (2 : ℝ) ^ K₂ := by exact_mod_cast h2K₂
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left h2K₂R (Nat.cast_nonneg X)]
  have h2 : (M : ℝ) * (δ * ((X : ℝ) + (K₂ : ℝ))) = (X : ℝ) / 4 + (K₂ : ℝ) / 4 := by
    dsimp only [δ]; field_simp [hM_pos.ne']
  have h3 : (M : ℝ) * ((K₂ : ℝ) * (m_thr : ℝ)) + (K₂ : ℝ) / 4 ≤ (X : ℝ) / 4 := by
    have hX_big : 8 * M * K₂ * (m_thr + 2) ≤ X := le_trans (Nat.le_add_right _ _) (le_trans (le_max_right _ _) hX)
    have hR : 8 * (M : ℝ) * (K₂ : ℝ) * ((m_thr : ℝ) + 2) ≤ (X : ℝ) := by exact_mod_cast hX_big
    have hMK : (K₂ : ℝ) ≤ (M : ℝ) * (K₂ : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg K₂) (by exact_mod_cast hM1)
    linarith only [hR, hMK, show 8 * (M : ℝ) * (K₂ : ℝ) * ((m_thr : ℝ) + 2) =
      8 * ((M : ℝ) * ((K₂ : ℝ) * (m_thr : ℝ))) + 16 * ((M : ℝ) * (K₂ : ℝ)) by ring]
  have hfinal_R : (M : ℝ) * (((Finset.Icc 1 X).filter (fun n => ¬ P n)).card : ℝ) ≤ (X : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hcard_tot hM_pos.le
    have hmul2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hodd_sum hδ_pos.le) hM_pos.le
    linarith only [hmul, hmul2, h1, h2, h3]
  have hfinal_N : M * ((Finset.Icc 1 X).filter (fun n => ¬ P n)).card ≤ X := by
    rw [← Nat.cast_mul] at hfinal_R
    exact_mod_cast hfinal_R
  convert hfinal_N

/-- Tail fraction of small integers `m ≤ X / 2^K_w` inside `oddIcc X`. -/
private theorem probOddIcc_le_div_two_pow_st {X : ℕ} (hX : 1 ≤ X) (K_w : ℕ) :
    probOddIcc X (fun m => m ≤ X / 2 ^ K_w) ≤ 2 / (2 : ℝ) ^ K_w + 2 / (X : ℝ) := by
  unfold probOddIcc
  have hsub : (@Finset.filter ℕ (fun m => m ≤ X / 2 ^ K_w) (fun a => Classical.propDecidable _) (oddIcc X)) ⊆
      oddIcc (X / 2 ^ K_w) := by
    intro m hm
    simp only [Finset.mem_filter] at hm
    rcases hm with ⟨hmO, hmle⟩
    rcases Finset.mem_filter.mp hmO with ⟨hmI, hmodd⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hmI).1, hmle⟩, hmodd⟩
  have hnum : ((@Finset.filter ℕ (fun m => m ≤ X / 2 ^ K_w) (fun a => Classical.propDecidable _) (oddIcc X)).card : ℝ) ≤
      (X : ℝ) / (2 : ℝ) ^ K_w + 1 := by
    have h1 : (@Finset.filter ℕ (fun m => m ≤ X / 2 ^ K_w) (fun a => Classical.propDecidable _) (oddIcc X)).card ≤
        X / 2 ^ K_w + 1 := by
      have h2 := Finset.card_le_card hsub
      rw [oddIcc_card_eq] at h2
      exact le_trans h2 (Nat.div_le_self _ 2)
    have hR : ((@Finset.filter ℕ (fun m => m ≤ X / 2 ^ K_w) (fun a => Classical.propDecidable _) (oddIcc X)).card : ℝ) ≤
        ((X / 2 ^ K_w : ℕ) : ℝ) + 1 := by exact_mod_cast h1
    have hdiv : ((X / 2 ^ K_w : ℕ) : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ K_w := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self X (2 ^ K_w)
    linarith only [hR, hdiv]
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden : (X : ℝ) / 2 ≤ ((oddIcc X).card : ℝ) := by
    rw [oddIcc_card_eq]
    have hnat : X ≤ 2 * ((X + 1) / 2) := by omega
    have hR : (X : ℝ) ≤ 2 * (((X + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith only [hR]
  have hden_pos : (0 : ℝ) < ((oddIcc X).card : ℝ) := by linarith only [hden, hXpos]
  calc ((@Finset.filter ℕ (fun m => m ≤ X / 2 ^ K_w) (fun a => Classical.propDecidable _) (oddIcc X)).card : ℝ) / ((oddIcc X).card : ℝ)
      ≤ ((X : ℝ) / (2 : ℝ) ^ K_w + 1) / ((X : ℝ) / 2) :=
        le_trans (div_le_div_of_nonneg_right hnum hden_pos.le)
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
    _ = 2 / (2 : ℝ) ^ K_w + 2 / (X : ℝ) := by field_simp [hXpos.ne']

/-- Generic `X`-window to self-window transfer for UPPER Strassen events on `oddIcc X`. -/
private theorem oddIcc_upper_selfWindow_of_Xwindow_st (Q : ℕ → ℕ → Prop) {c : ℝ} (hc0 : 0 < c)
    (hX_lim : Filter.Tendsto (fun X => probOddIcc X (fun m =>
      ∀ k ∈ Finset.Icc ⌊(7 / 8 : ℝ) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (X : ℝ)⌋₊, Q m k))
      Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun X => probOddIcc X (fun m =>
      ∀ k ∈ Finset.Icc ⌊(Real.log (m : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (m : ℝ)⌋₊, Q m k))
      Filter.atTop (nhds 1) := by
  refine tendsto_probOddIcc_one_of_bad_le_st _ fun {γ} hγ => ?_
  obtain ⟨X₁, hX₁⟩ := Metric.tendsto_atTop.mp hX_lim (γ / 2) (by positivity)
  set K_w : ℕ := ⌈8 / γ⌉₊ + 2
  set X₀ : ℕ := max (max X₁ (⌈8 / γ⌉₊ + 16)) (⌈Real.exp (3 * (K_w : ℝ) * Real.log 2 + 16)⌉₊ + 2)
  refine ⟨X₀, fun {X} hX => ?_⟩
  have hX16 : 16 ≤ X := by have : ⌈8 / γ⌉₊ + 16 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX; omega
  have hL_ge : 3 * (K_w : ℝ) * Real.log 2 + 16 ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp (3 * (K_w : ℝ) * Real.log 2 + 16) ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by have : ⌈Real.exp (3 * (K_w : ℝ) * Real.log 2 + 16)⌉₊ + 2 ≤ X := le_trans (le_max_right _ _) hX; omega))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hL_pos : 0 < Real.log (X : ℝ) := by linarith only [hL_ge, show (0 : ℝ) ≤ 3 * (K_w : ℝ) * Real.log 2 by positivity]
  have hmono : probOddIcc X (fun m => ¬ ∀ k ∈ Finset.Icc ⌊(Real.log (m : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (m : ℝ)⌋₊, Q m k) ≤
      probOddIcc X (fun m => m ≤ X / 2 ^ K_w ∨
        ¬ ∀ k ∈ Finset.Icc ⌊(7 / 8 : ℝ) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (X : ℝ)⌋₊, Q m k) := by
    refine probOddIcc_mono X fun m hmO hbad => ?_
    by_cases hsm : m ≤ X / 2 ^ K_w
    · exact Or.inl hsm
    · push Not at hsm
      right; intro hgood; apply hbad; intro k hk
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmO).1).1
      have hmX : m ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmO).1).2
      have hX_lt : X < 2 ^ K_w * m := by
        have hdiv := Nat.div_add_mod X (2 ^ K_w)
        have hmod : X % 2 ^ K_w < 2 ^ K_w := Nat.mod_lt X (by positivity)
        have hmul : 2 ^ K_w * (X / 2 ^ K_w + 1) ≤ 2 ^ K_w * m := Nat.mul_le_mul_left _ (by omega)
        linarith only [hdiv, hmod, hmul, show 2 ^ K_w * (X / 2 ^ K_w + 1) = 2 ^ K_w * (X / 2 ^ K_w) + 2 ^ K_w by ring]
      have hlog_m_ge : (2 / 3 : ℝ) * Real.log (X : ℝ) ≤ Real.log (m : ℝ) := by
        have hR : (X : ℝ) ≤ ((2 ^ K_w * m : ℕ) : ℝ) := by exact_mod_cast hX_lt.le
        have h1 := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hR
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (by omega)),
          Real.log_pow] at h1
        linarith only [h1, hL_ge]
      have hlo : ⌊(7 / 8 : ℝ) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ≤ ⌊(Real.log (m : ℝ)) ^ (1 / 4 : ℝ)⌋₊ := by
        refine Nat.floor_mono ?_
        have hpow4 : ((7 / 8 : ℝ) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) ≤ Real.log (m : ℝ) := by
          rw [mul_pow, show (Real.log (X : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = (Real.log (X : ℝ) ^ (1 / 4 : ℝ)) ^ ((4 : ℕ) : ℝ) by rw [Real.rpow_natCast],
            ← Real.rpow_mul hL_pos.le, show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
          have h78 : (7 / 8 : ℝ) ^ (4 : ℕ) ≤ 2 / 3 := by norm_num
          nlinarith only [h78, hlog_m_ge, hL_pos]
        have hp := Real.rpow_le_rpow (by positivity) hpow4 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
        rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
      have hhi : ⌊c * Real.log (m : ℝ)⌋₊ ≤ ⌊c * Real.log (X : ℝ)⌋₊ :=
        Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hmX)) hc0.le)
      exact hgood k (Finset.mem_Icc.mpr ⟨le_trans hlo (Finset.mem_Icc.mp hk).1, le_trans (Finset.mem_Icc.mp hk).2 hhi⟩)
  have hsm_le : probOddIcc X (fun m => m ≤ X / 2 ^ K_w) ≤ γ / 2 := by
    have h1 := probOddIcc_le_div_two_pow_st (by omega : 1 ≤ X) K_w
    have h2K : 8 / γ ≤ (2 : ℝ) ^ K_w := by
      have ha : 8 / γ ≤ (K_w : ℝ) := le_trans (Nat.le_ceil _) (by dsimp only [K_w]; push_cast; linarith)
      have hb : (K_w : ℝ) ≤ (2 : ℝ) ^ K_w := by exact_mod_cast (Nat.lt_two_pow_self (n := K_w)).le
      exact le_trans ha hb
    have hterm1 : 2 / (2 : ℝ) ^ K_w ≤ γ / 4 := by
      rw [div_le_iff₀ (by positivity)]; have := (div_le_iff₀ hγ).mp h2K; linarith only [this]
    have hX_ge : 8 / γ ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by have : ⌈8 / γ⌉₊ + 16 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX; omega))
    have hterm2 : 2 / (X : ℝ) ≤ γ / 4 := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]; have := (div_le_iff₀ hγ).mp hX_ge; linarith only [this]
    linarith only [h1, hterm1, hterm2]
  have hgood_le : probOddIcc X (fun m => ¬ ∀ k ∈ Finset.Icc ⌊(7 / 8 : ℝ) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (X : ℝ)⌋₊, Q m k) ≤ γ / 2 := by
    rw [probOddIcc_compl_st (by omega : 1 ≤ X)]
    have h1 := abs_lt.mp (by simpa only [Real.dist_eq] using hX₁ X (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX))
    linarith only [h1.1]
  exact le_trans hmono (le_trans (probOddIcc_or_le_add_st X _ _) (by linarith only [hsm_le, hgood_le]))

/-- Generic `X`-window to self-window transfer for LOWER Strassen events on `oddIcc X`. -/
private theorem oddIcc_lower_selfWindow_of_Xwindow_st (Q : ℕ → ℕ → Prop) {c : ℝ} (hc0 : 0 < c) (d : ℕ)
    (hX_lim : Filter.Tendsto (fun X => probOddIcc X (fun m =>
      ∃ k ∈ Finset.Icc (⌊(Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ + d) ⌊((2 / 3 : ℝ) * c) * Real.log (X : ℝ)⌋₊, Q m k))
      Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun X => probOddIcc X (fun m =>
      ∃ k ∈ Finset.Icc (⌊(Real.log (m : ℝ)) ^ (1 / 4 : ℝ)⌋₊ + d) ⌊c * Real.log (m : ℝ)⌋₊, Q m k))
      Filter.atTop (nhds 1) := by
  refine tendsto_probOddIcc_one_of_bad_le_st _ fun {γ} hγ => ?_
  obtain ⟨X₁, hX₁⟩ := Metric.tendsto_atTop.mp hX_lim (γ / 2) (by positivity)
  set K_w : ℕ := ⌈8 / γ⌉₊ + 2
  set X₀ : ℕ := max (max X₁ (⌈8 / γ⌉₊ + 16)) (⌈Real.exp (3 * (K_w : ℝ) * Real.log 2 + 16)⌉₊ + 2)
  refine ⟨X₀, fun {X} hX => ?_⟩
  have hX16 : 16 ≤ X := by have : ⌈8 / γ⌉₊ + 16 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX; omega
  have hL_ge : 3 * (K_w : ℝ) * Real.log 2 + 16 ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp (3 * (K_w : ℝ) * Real.log 2 + 16) ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by have : ⌈Real.exp (3 * (K_w : ℝ) * Real.log 2 + 16)⌉₊ + 2 ≤ X := le_trans (le_max_right _ _) hX; omega))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hmono : probOddIcc X (fun m => ¬ ∃ k ∈ Finset.Icc (⌊(Real.log (m : ℝ)) ^ (1 / 4 : ℝ)⌋₊ + d) ⌊c * Real.log (m : ℝ)⌋₊, Q m k) ≤
      probOddIcc X (fun m => m ≤ X / 2 ^ K_w ∨
        ¬ ∃ k ∈ Finset.Icc (⌊(Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ + d) ⌊((2 / 3 : ℝ) * c) * Real.log (X : ℝ)⌋₊, Q m k) := by
    refine probOddIcc_mono X fun m hmO hbad => ?_
    by_cases hsm : m ≤ X / 2 ^ K_w
    · exact Or.inl hsm
    · push Not at hsm
      right; rintro ⟨k, hk, hQk⟩; apply hbad
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmO).1).1
      have hmX : m ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmO).1).2
      have hX_lt : X < 2 ^ K_w * m := by
        have hdiv := Nat.div_add_mod X (2 ^ K_w)
        have hmod : X % 2 ^ K_w < 2 ^ K_w := Nat.mod_lt X (by positivity)
        have hmul : 2 ^ K_w * (X / 2 ^ K_w + 1) ≤ 2 ^ K_w * m := Nat.mul_le_mul_left _ (by omega)
        linarith only [hdiv, hmod, hmul, show 2 ^ K_w * (X / 2 ^ K_w + 1) = 2 ^ K_w * (X / 2 ^ K_w) + 2 ^ K_w by ring]
      have hlog_m_ge : (2 / 3 : ℝ) * Real.log (X : ℝ) ≤ Real.log (m : ℝ) := by
        have hR : (X : ℝ) ≤ ((2 ^ K_w * m : ℕ) : ℝ) := by exact_mod_cast hX_lt.le
        have h1 := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hR
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (by omega)),
          Real.log_pow] at h1
        linarith only [h1, hL_ge]
      have hlo : ⌊(Real.log (m : ℝ)) ^ (1 / 4 : ℝ)⌋₊ + d ≤ ⌊(Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ + d :=
        Nat.add_le_add_right (Nat.floor_mono (Real.rpow_le_rpow (Real.log_nonneg (Nat.one_le_cast.mpr hm1))
          (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hmX)) (by norm_num))) d
      have hhi : ⌊((2 / 3 : ℝ) * c) * Real.log (X : ℝ)⌋₊ ≤ ⌊c * Real.log (m : ℝ)⌋₊ :=
        Nat.floor_mono (by nlinarith only [hlog_m_ge, hc0])
      exact ⟨k, Finset.mem_Icc.mpr ⟨le_trans hlo (Finset.mem_Icc.mp hk).1, le_trans (Finset.mem_Icc.mp hk).2 hhi⟩, hQk⟩
  have hsm_le : probOddIcc X (fun m => m ≤ X / 2 ^ K_w) ≤ γ / 2 := by
    have h1 := probOddIcc_le_div_two_pow_st (by omega : 1 ≤ X) K_w
    have h2K : 8 / γ ≤ (2 : ℝ) ^ K_w := by
      have ha : 8 / γ ≤ (K_w : ℝ) := le_trans (Nat.le_ceil _) (by dsimp only [K_w]; push_cast; linarith)
      have hb : (K_w : ℝ) ≤ (2 : ℝ) ^ K_w := by exact_mod_cast (Nat.lt_two_pow_self (n := K_w)).le
      exact le_trans ha hb
    have hterm1 : 2 / (2 : ℝ) ^ K_w ≤ γ / 4 := by
      rw [div_le_iff₀ (by positivity)]; have := (div_le_iff₀ hγ).mp h2K; linarith only [this]
    have hX_ge : 8 / γ ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by have : ⌈8 / γ⌉₊ + 16 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX; omega))
    have hterm2 : 2 / (X : ℝ) ≤ γ / 4 := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]; have := (div_le_iff₀ hγ).mp hX_ge; linarith only [this]
    linarith only [h1, hterm1, hterm2]
  have hgood_le : probOddIcc X (fun m => ¬ ∃ k ∈ Finset.Icc (⌊(Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ + d) ⌊((2 / 3 : ℝ) * c) * Real.log (X : ℝ)⌋₊, Q m k) ≤ γ / 2 := by
    rw [probOddIcc_compl_st (by omega : 1 ≤ X)]
    have h1 := abs_lt.mp (by simpa only [Real.dist_eq] using hX₁ X (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX))
    linarith only [h1.1]
  exact le_trans hmono (le_trans (probOddIcc_or_le_add_st X _ _) (by linarith only [hsm_le, hgood_le]))

/-- Unified `seqLinInterp` shift stability lemma: handles `2^v * m` shifts for ALL THREE Collatz maps! -/
private theorem path_shift_close_of_strassenBall_st {a b : ℕ → ℝ} {g : ℝ → ℝ} (hg : InStrassenBall g)
    {v k : ℕ} {C_sh sc ε : ℝ} (_hC : 0 ≤ C_sh) (hsc : 0 < sc) (hε : 0 < ε) (_hvk : v < k) (hk1 : 1 ≤ k)
    (hlt : ∀ j < v, |a j| ≤ C_sh)
    (hge : ∀ j ≥ v, |a j - b (j - v)| ≤ C_sh)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, |seqLinInterp b (t * (k : ℝ)) / sc - g t| ≤ ε / 2)
    (herr : C_sh / sc + Real.sqrt (((v + 1 : ℕ) : ℝ) / (k : ℝ)) + 1 / Real.sqrt (k : ℝ) ≤ ε / 2) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, |seqLinInterp a (t * (k : ℝ)) / sc - g t| ≤ ε := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpt : ∀ j ≤ k, |a j / sc - g ((j : ℝ) / (k : ℝ))| ≤
      ε / 2 + C_sh / sc + Real.sqrt (((v + 1 : ℕ) : ℝ) / (k : ℝ)) := by
    intro j hjk
    have hj0 : 0 ≤ (j : ℝ) / (k : ℝ) := by positivity
    have hj1 : (j : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (Nat.cast_le.mpr hjk)
    by_cases hjv : j < v
    · have ha : |a j / sc| ≤ C_sh / sc := by
        rw [abs_div, abs_of_pos hsc]; exact div_le_div_of_nonneg_right (hlt j hjv) hsc.le
      have hg_bd : |g ((j : ℝ) / (k : ℝ))| ≤ Real.sqrt (((v + 1 : ℕ) : ℝ) / (k : ℝ)) := by
        have h1 := hg.holder_half hj0 hj1 le_rfl zero_le_one
        rw [hg.1, sub_zero, sub_zero, abs_of_nonneg hj0] at h1
        have h2 : (j : ℝ) / (k : ℝ) ≤ ((v + 1 : ℕ) : ℝ) / (k : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast (by omega : j ≤ v + 1)) hk_pos.le
        exact le_trans h1 (Real.sqrt_le_sqrt h2)
      have htri := abs_sub_le (a j / sc) 0 (g ((j : ℝ) / (k : ℝ)))
      rw [sub_zero, zero_sub, abs_neg] at htri
      linarith only [htri, ha, hg_bd, hε]
    · push Not at hjv
      have hdiff : |a j / sc - b (j - v) / sc| ≤ C_sh / sc := by
        rw [← sub_div, abs_div, abs_of_pos hsc]; exact div_le_div_of_nonneg_right (hge j hjv) hsc.le
      have hjb0 : 0 ≤ ((j - v : ℕ) : ℝ) / (k : ℝ) := by positivity
      have hjb1 : ((j - v : ℕ) : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (Nat.cast_le.mpr (by omega))
      have hb_pt : |b (j - v) / sc - g (((j - v : ℕ) : ℝ) / (k : ℝ))| ≤ ε / 2 := by
        have h := hb (((j - v : ℕ) : ℝ) / (k : ℝ)) ⟨hjb0, hjb1⟩
        rwa [div_mul_cancel₀ _ hk_pos.ne', seqLinInterp_nat] at h
      have hg_sh : |g (((j - v : ℕ) : ℝ) / (k : ℝ)) - g ((j : ℝ) / (k : ℝ))| ≤
          Real.sqrt (((v + 1 : ℕ) : ℝ) / (k : ℝ)) := by
        have h1 := hg.holder_half hjb0 hjb1 hj0 hj1
        have harg : |((j - v : ℕ) : ℝ) / (k : ℝ) - (j : ℝ) / (k : ℝ)| ≤ ((v + 1 : ℕ) : ℝ) / (k : ℝ) := by
          rw [← sub_div, Nat.cast_sub hjv, show (j : ℝ) - (v : ℝ) - (j : ℝ) = -(v : ℝ) by ring,
            abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg v), abs_of_pos hk_pos]
          exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : v ≤ v + 1)) hk_pos.le
        exact le_trans h1 (Real.sqrt_le_sqrt harg)
      have htri1 := abs_sub_le (a j / sc) (b (j - v) / sc) (g (((j - v : ℕ) : ℝ) / (k : ℝ)))
      have htri2 := abs_sub_le (a j / sc) (g (((j - v : ℕ) : ℝ) / (k : ℝ))) (g ((j : ℝ) / (k : ℝ)))
      linarith only [htri1, htri2, hdiff, hb_pt, hg_sh]
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · have hz := seqLinInterp_nat a 0; rw [Nat.cast_zero] at hz
    rw [zero_mul, hz]
    have h0 := hpt 0 (Nat.zero_le k); rw [Nat.cast_zero, zero_div] at h0
    linarith only [h0, herr, show (0 : ℝ) ≤ 1 / Real.sqrt (k : ℝ) by positivity]
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt1
  · rw [one_mul, seqLinInterp_nat]
    have hk' := hpt k le_rfl; rw [div_self hk_pos.ne'] at hk'
    linarith only [hk', herr, show (0 : ℝ) ≤ 1 / Real.sqrt (k : ℝ) by positivity]
  · set q := ⌊t * (k : ℝ)⌋₊
    have hq_lt_k : q < k := (Nat.floor_lt (mul_nonneg ht.1 hk_pos.le)).mpr (by nlinarith only [ht_lt1, hk_pos])
    set αt := t * (k : ℝ) - (q : ℝ)
    have hα0 : 0 ≤ αt := sub_nonneg.mpr (Nat.floor_le (mul_nonneg ht.1 hk_pos.le))
    have hα1 : αt ≤ 1 := by have := Nat.lt_floor_add_one (t * (k : ℝ)); dsimp only [αt, q]; linarith only [this]
    have hlin : seqLinInterp a (t * (k : ℝ)) / sc = (1 - αt) * (a q / sc) + αt * (a (q + 1) / sc) := by
      unfold seqLinInterp
      have hnotle : ¬ (t * (k : ℝ) ≤ 0) := not_le.mpr (mul_pos ht_pos hk_pos)
      simp only [hnotle, ↓reduceIte]; dsimp only [αt, q]; ring
    have hdist0 : |(q : ℝ) / (k : ℝ) - t| ≤ 1 / (k : ℝ) := by
      have h1 : (q : ℝ) ≤ t * (k : ℝ) := Nat.floor_le (mul_nonneg ht.1 hk_pos.le)
      have h2 : t * (k : ℝ) < (q : ℝ) + 1 := Nat.lt_floor_add_one (t * (k : ℝ))
      rw [abs_le]; constructor
      · have h3 := (le_div_iff₀ hk_pos).mpr h2.le; rw [add_div] at h3; linarith only [h3]
      · have h3 := (div_le_iff₀ hk_pos).mpr h1; linarith only [h3, show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity]
    have hdist1 : |((q + 1 : ℕ) : ℝ) / (k : ℝ) - t| ≤ 1 / (k : ℝ) := by
      have h1 : (q : ℝ) ≤ t * (k : ℝ) := Nat.floor_le (mul_nonneg ht.1 hk_pos.le)
      have h2 : t * (k : ℝ) < (q : ℝ) + 1 := Nat.lt_floor_add_one (t * (k : ℝ))
      rw [abs_le, Nat.cast_add, Nat.cast_one, add_div]; constructor
      · have h3 := (le_div_iff₀ hk_pos).mpr h2.le; rw [add_div] at h3; linarith only [h3, show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity]
      · have h3 := (div_le_iff₀ hk_pos).mpr h1; linarith only [h3]
    have hg0 : |g ((q : ℝ) / (k : ℝ)) - g t| ≤ 1 / Real.sqrt (k : ℝ) := by
      have h := hg.holder_half (by positivity) ((div_le_one hk_pos).mpr (Nat.cast_le.mpr hq_lt_k.le)) ht.1 ht.2
      calc _ ≤ Real.sqrt (1 / (k : ℝ)) := le_trans h (Real.sqrt_le_sqrt hdist0)
        _ = 1 / Real.sqrt (k : ℝ) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hg1 : |g (((q + 1 : ℕ) : ℝ) / (k : ℝ)) - g t| ≤ 1 / Real.sqrt (k : ℝ) := by
      have h := hg.holder_half (by positivity) ((div_le_one hk_pos).mpr (Nat.cast_le.mpr hq_lt_k)) ht.1 ht.2
      calc _ ≤ Real.sqrt (1 / (k : ℝ)) := le_trans h (Real.sqrt_le_sqrt hdist1)
        _ = 1 / Real.sqrt (k : ℝ) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    have ha0 : |a q / sc - g t| ≤ ε := by
      linarith only [abs_sub_le (a q / sc) (g ((q : ℝ) / (k : ℝ))) (g t), hpt q hq_lt_k.le, hg0, herr]
    have ha1 : |a (q + 1) / sc - g t| ≤ ε := by
      linarith only [abs_sub_le (a (q + 1) / sc) (g (((q + 1 : ℕ) : ℝ) / (k : ℝ))) (g t), hpt (q + 1) hq_lt_k, hg1, herr]
    rw [hlin, show (1 - αt) * (a q / sc) + αt * (a (q + 1) / sc) - g t =
        (1 - αt) * (a q / sc - g t) + αt * (a (q + 1) / sc - g t) by ring]
    have hconv : |(1 - αt) * (a q / sc - g t) + αt * (a (q + 1) / sc - g t)| ≤
        (1 - αt) * |a q / sc - g t| + αt * |a (q + 1) / sc - g t| := by
      calc _ ≤ |(1 - αt) * (a q / sc - g t)| + |αt * (a (q + 1) / sc - g t)| := abs_add_le _ _
        _ = (1 - αt) * |a q / sc - g t| + αt * |a (q + 1) / sc - g t| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith only [hα1]), abs_of_nonneg hα0]
    nlinarith only [hconv, ha0, ha1, hα0, hα1]

/-- Helper: `stripTwos (2^v * m) = m` for odd `m`. -/
private theorem stripTwos_two_pow_mul_st {m : ℕ} (hm : Odd m) (v : ℕ) : stripTwos (2 ^ v * m) = m := by
  have hm_mod : m % 2 = 1 := Nat.odd_iff.mp hm
  have hm_pos : 0 < m := by rcases hm with ⟨r, rfl⟩; omega
  induction v with
  | zero => simp [stripTwos_odd_self hm_mod]
  | succ k ih =>
      have hne : 2 ^ (k + 1) * m ≠ 0 := by positivity
      have hev : (2 ^ (k + 1) * m) % 2 = 0 := by rw [pow_succ, mul_assoc, mul_left_comm]; exact Nat.mul_mod_right 2 _
      rw [stripTwos_even hne hev, show 2 ^ (k + 1) * m / 2 = 2 ^ k * m by
        rw [pow_succ, mul_assoc, mul_left_comm, Nat.mul_div_cancel_left _ (by norm_num)]]
      exact ih

/-- Helper: `0 < compIter j m` and `0 < collatzIter j m` whenever `1 ≤ m`. -/
private theorem compIter_pos_st {m : ℕ} (hm : 1 ≤ m) (j : ℕ) : 1 ≤ compIter j m := by
  induction j with
  | zero => simpa only [compIter_zero] using hm
  | succ k ih =>
      rw [compIter_succ']
      unfold compStep; split_ifs with hev <;> omega

private theorem collatzIter_pos_st {m : ℕ} (hm : 1 ≤ m) (j : ℕ) : 1 ≤ collatzIter j m := by
  induction j with
  | zero => simpa only [collatzIter_zero] using hm
  | succ k ih =>
      rw [collatzIter_succ']
      unfold collatzStep; split_ifs with hev <;> omega

private theorem log_four_thirds_le_one_st : Real.log (4 / 3 : ℝ) ≤ 1 := by
  have h1 : (4 / 3 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have h2 := Real.log_le_log (by norm_num) h1; rwa [Real.log_exp] at h2

/-- Shift bounds on `2^v * m` for Syracuse (`S^k`), Compressed (`T^k`), and Standard (`C^k`) drifts. -/
private theorem syrDrift_two_pow_mul_st {m : ℕ} (hm : Odd m) (v : ℕ) :
    (∀ j < 0, |syrDrift j (2 ^ v * m)| ≤ 2 * (v : ℝ)) ∧
    (∀ j ≥ 0, |syrDrift j (2 ^ v * m) - syrDrift (j - 0) m| ≤ 2 * (v : ℝ)) := by
  refine ⟨fun _ h => by omega, fun j _ => ?_⟩
  have hm_pos : 0 < m := by rcases hm with ⟨r, rfl⟩; omega
  have hlog_eq : Real.log ((2 ^ v * m : ℕ) : ℝ) = (v : ℝ) * Real.log 2 + Real.log (m : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (by omega)), Real.log_pow]
  have hdiff : syrDrift j (2 ^ v * m) - syrDrift (j - 0) m = -((v : ℝ) * Real.log 2) := by
    unfold syrDrift; rw [Nat.sub_zero, stripTwos_two_pow_mul_st hm v, stripTwos_odd_self (Nat.odd_iff.mp hm), hlog_eq]; ring
  rw [hdiff, abs_neg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg v) log_two_pos_st.le)]
  have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  nlinarith only [hlog2, Nat.cast_nonneg (α := ℝ) v]

private theorem compStrassenDrift_two_pow_mul_st {m : ℕ} (hm : Odd m) (v : ℕ) :
    (∀ j < v, |compStrassenDrift j (2 ^ v * m)| ≤ 2 * (v : ℝ)) ∧
    (∀ j ≥ v, |compStrassenDrift j (2 ^ v * m) - compStrassenDrift (j - v) m| ≤ 2 * (v : ℝ)) := by
  have hm_pos : 0 < m := by rcases hm with ⟨r, rfl⟩; omega
  have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have hlog43 : Real.log (4 / 3 : ℝ) ≤ 1 := log_four_thirds_le_one_st
  have hlog_n : Real.log ((2 ^ v * m : ℕ) : ℝ) = (v : ℝ) * Real.log 2 + Real.log (m : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (by omega)), Real.log_pow]
  constructor
  · intro j hjv
    have hit := compIter_two_pow_mul_exact_st v m (t := j) hjv.le
    have hlog_it : Real.log (compIter j (2 ^ v * m) : ℝ) = ((v - j : ℕ) : ℝ) * Real.log 2 + Real.log (m : ℝ) := by
      rw [hit, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (by omega)), Real.log_pow]
    have hval : compStrassenDrift j (2 ^ v * m) = -((j : ℝ) * Real.log 2) + (j : ℝ) * (Real.log (4 / 3 : ℝ) / 2) := by
      unfold compStrassenDrift; rw [hlog_it, hlog_n, Nat.cast_sub hjv.le]; ring
    rw [hval]
    have hj_le : (j : ℝ) ≤ (v : ℝ) := Nat.cast_le.mpr hjv.le
    have htri := abs_add_le (-((j : ℝ) * Real.log 2)) ((j : ℝ) * (Real.log (4 / 3 : ℝ) / 2))
    rw [abs_neg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg j) log_two_pos_st.le),
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg j) (div_nonneg log_four_thirds_pos_st.le (by norm_num)))] at htri
    nlinarith only [htri, hj_le, hlog2, hlog43, log_two_pos_st, log_four_thirds_pos_st, Nat.cast_nonneg (α := ℝ) j]
  · intro j hjv
    have hit : compIter j (2 ^ v * m) = compIter (j - v) m := by
      conv_lhs => rw [show j = (j - v) + v by omega]
      rw [compIter_add, compIter_two_pow_mul_exact_st v m (t := v) le_rfl, Nat.sub_self, pow_zero, one_mul]
    have hdiff : compStrassenDrift j (2 ^ v * m) - compStrassenDrift (j - v) m =
        -((v : ℝ) * Real.log 2) + (v : ℝ) * (Real.log (4 / 3 : ℝ) / 2) := by
      unfold compStrassenDrift; rw [hit, hlog_n, Nat.cast_sub hjv]; ring
    rw [hdiff]
    have htri := abs_add_le (-((v : ℝ) * Real.log 2)) ((v : ℝ) * (Real.log (4 / 3 : ℝ) / 2))
    rw [abs_neg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg v) log_two_pos_st.le),
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg v) (div_nonneg log_four_thirds_pos_st.le (by norm_num)))] at htri
    nlinarith only [htri, hlog2, hlog43, log_two_pos_st, log_four_thirds_pos_st, Nat.cast_nonneg (α := ℝ) v]

private theorem collatzStrassenDrift_two_pow_mul_st {m : ℕ} (hm : Odd m) (v : ℕ) :
    (∀ j < v, |collatzStrassenDrift j (2 ^ v * m)| ≤ 2 * (v : ℝ)) ∧
    (∀ j ≥ v, |collatzStrassenDrift j (2 ^ v * m) - collatzStrassenDrift (j - v) m| ≤ 2 * (v : ℝ)) := by
  have hm_pos : 0 < m := by rcases hm with ⟨r, rfl⟩; omega
  have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have hlog43 : Real.log (4 / 3 : ℝ) ≤ 1 := log_four_thirds_le_one_st
  have hlog_n : Real.log ((2 ^ v * m : ℕ) : ℝ) = (v : ℝ) * Real.log 2 + Real.log (m : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (by omega)), Real.log_pow]
  constructor
  · intro j hjv
    have hit := collatzIter_two_pow_mul_exact_st v m (t := j) hjv.le
    have hlog_it : Real.log (collatzIter j (2 ^ v * m) : ℝ) = ((v - j : ℕ) : ℝ) * Real.log 2 + Real.log (m : ℝ) := by
      rw [hit, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (by omega)), Real.log_pow]
    have hval : collatzStrassenDrift j (2 ^ v * m) = -((j : ℝ) * Real.log 2) + (j : ℝ) * (Real.log (4 / 3 : ℝ) / 3) := by
      unfold collatzStrassenDrift; rw [hlog_it, hlog_n, Nat.cast_sub hjv.le]; ring
    rw [hval]
    have hj_le : (j : ℝ) ≤ (v : ℝ) := Nat.cast_le.mpr hjv.le
    have htri := abs_add_le (-((j : ℝ) * Real.log 2)) ((j : ℝ) * (Real.log (4 / 3 : ℝ) / 3))
    rw [abs_neg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg j) log_two_pos_st.le),
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg j) (div_nonneg log_four_thirds_pos_st.le (by norm_num)))] at htri
    nlinarith only [htri, hj_le, hlog2, hlog43, log_two_pos_st, log_four_thirds_pos_st, Nat.cast_nonneg (α := ℝ) j]
  · intro j hjv
    have hit : collatzIter j (2 ^ v * m) = collatzIter (j - v) m := by
      conv_lhs => rw [show j = (j - v) + v by omega]
      rw [collatzIter_add, collatzIter_two_pow_mul_exact_st v m (t := v) le_rfl, Nat.sub_self, pow_zero, one_mul]
    have hdiff : collatzStrassenDrift j (2 ^ v * m) - collatzStrassenDrift (j - v) m =
        -((v : ℝ) * Real.log 2) + (v : ℝ) * (Real.log (4 / 3 : ℝ) / 3) := by
      unfold collatzStrassenDrift; rw [hit, hlog_n, Nat.cast_sub hjv]; ring
    rw [hdiff]
    have htri := abs_add_le (-((v : ℝ) * Real.log 2)) ((v : ℝ) * (Real.log (4 / 3 : ℝ) / 3))
    rw [abs_neg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg v) log_two_pos_st.le),
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg v) (div_nonneg log_four_thirds_pos_st.le (by norm_num)))] at htri
    nlinarith only [htri, hlog2, hlog43, log_two_pos_st, log_four_thirds_pos_st, Nat.cast_nonneg (α := ℝ) v]

/-- Generic `2^v`-shell upper Strassen lift to `HasNatDensityOne` on ALL `ℕ`! -/
private theorem strassen_upper_natDensityOne_of_shift_st
    (drift : ℕ → ℕ → ℝ) (scale : ℕ → ℝ) (v_shift : ℕ → ℕ)
    {c c_hi C_sc ε : ℝ} (hc0 : 0 < c) (hchi : c < c_hi) (hCsc : 0 < C_sc) (hε : 0 < ε)
    (hv_le : ∀ v, v_shift v ≤ v)
    (hscale : ∀ k : ℕ, 16 ≤ k → C_sc * Real.sqrt (k : ℝ) ≤ scale k)
    (hshift : ∀ v m, Odd m →
      (∀ j < v_shift v, |drift j (2 ^ v * m)| ≤ 2 * (v : ℝ)) ∧
      (∀ j ≥ v_shift v, |drift j (2 ^ v * m) - drift (j - v_shift v) m| ≤ 2 * (v : ℝ)))
    (hodd : Filter.Tendsto (fun X => probOddIcc X (fun m =>
      ∀ k ∈ Finset.Icc ⌊(Real.log (m : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c_hi * Real.log (m : ℝ)⌋₊,
        ∃ g : ℝ → ℝ, InStrassenBall g ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1, |seqLinInterp (fun j => drift j m) (t * (k : ℝ)) / scale k - g t| ≤ ε / 2))
      Filter.atTop (nhds 1)) :
    HasNatDensityOne (fun n : ℕ =>
      ∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
        ∃ g : ℝ → ℝ, InStrassenBall g ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1, |seqLinInterp (fun j => drift j n) (t * (k : ℝ)) / scale k - g t| ≤ ε) := by
  refine hasNatDensityOne_of_oddIcc_shells_st _ fun K₂ => ?_
  set j_req : ℕ := max (max 16 (K₂ + 1)) (⌈((8 * (K₂ : ℝ) / C_sc + 8 * Real.sqrt ((K₂ : ℝ) + 1) + 8) / ε) ^ (2 : ℕ)⌉₊ + 1)
  set L_thr : ℝ := max ((j_req : ℝ) ^ (4 : ℕ) + 16) (c * (K₂ : ℝ) * Real.log 2 / (c_hi - c) + 16)
  set m_thr : ℕ := max 16 (⌈Real.exp L_thr⌉₊ + 2)
  refine ⟨_, m_thr, hodd, fun v hv m hm_odd hm_ge hGm k hk => ?_⟩
  have hm_pos : 0 < m := by rcases hm_odd with ⟨r, rfl⟩; omega
  have hlogm_ge : L_thr ≤ Real.log (m : ℝ) := by
    have h1 : Real.exp L_thr ≤ (m : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by have : ⌈Real.exp L_thr⌉₊ + 2 ≤ m := le_trans (le_max_right _ _) hm_ge; omega))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hlogm_pos : 0 < Real.log (m : ℝ) := by
    have : (j_req : ℝ) ^ (4 : ℕ) + 16 ≤ L_thr := le_max_left _ _
    linarith only [this, hlogm_ge, show (0 : ℝ) ≤ (j_req : ℝ) ^ (4 : ℕ) by positivity]
  have hlog_eq : Real.log ((2 ^ v * m : ℕ) : ℝ) = (v : ℝ) * Real.log 2 + Real.log (m : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (by omega)), Real.log_pow]
  have hjreq_le_am : j_req ≤ ⌊(Real.log (m : ℝ)) ^ (1 / 4 : ℝ)⌋₊ := by
    have h1 : (j_req : ℝ) ^ (4 : ℕ) ≤ Real.log (m : ℝ) := by linarith only [le_max_left ((j_req : ℝ) ^ (4 : ℕ) + 16) (c * (K₂ : ℝ) * Real.log 2 / (c_hi - c) + 16), hlogm_ge]
    have hp := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
    exact Nat.le_floor hp
  have ham_le_an : ⌊(Real.log (m : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ≤ ⌊(Real.log ((2 ^ v * m : ℕ) : ℝ)) ^ (1 / 4 : ℝ)⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow hlogm_pos.le (by rw [hlog_eq]; linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) v) log_two_pos_st.le]) (by norm_num))
  have hbn_le_bhi : ⌊c * Real.log ((2 ^ v * m : ℕ) : ℝ)⌋₊ ≤ ⌊c_hi * Real.log (m : ℝ)⌋₊ := by
    refine Nat.floor_mono ?_; rw [hlog_eq]
    have h1 : c * (K₂ : ℝ) * Real.log 2 / (c_hi - c) ≤ Real.log (m : ℝ) := by
      linarith only [le_max_right ((j_req : ℝ) ^ (4 : ℕ) + 16) (c * (K₂ : ℝ) * Real.log 2 / (c_hi - c) + 16), hlogm_ge]
    have h2 := (div_le_iff₀ (show 0 < c_hi - c by linarith only [hchi])).mp h1
    have h3 : c * ((v : ℝ) * Real.log 2) ≤ c * (K₂ : ℝ) * Real.log 2 := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv.le) log_two_pos_st.le) hc0.le
      linarith only [this]
    linarith only [h2, h3]
  have hk_lo : ⌊(Real.log (m : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ≤ k := le_trans ham_le_an (Finset.mem_Icc.mp hk).1
  have hk_hi : k ≤ ⌊c_hi * Real.log (m : ℝ)⌋₊ := le_trans (Finset.mem_Icc.mp hk).2 hbn_le_bhi
  obtain ⟨g, hg, hgt⟩ := hGm k (Finset.mem_Icc.mpr ⟨hk_lo, hk_hi⟩)
  have hk_jreq : j_req ≤ k := le_trans hjreq_le_am hk_lo
  have hk16 : 16 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk_jreq
  have hvk : v_shift v < k := by
    have : K₂ + 1 ≤ j_req := le_trans (le_max_right _ _) (le_max_left _ _)
    have := hv_le v; omega
  have hrtk_ge : (8 * (K₂ : ℝ) / C_sc + 8 * Real.sqrt ((K₂ : ℝ) + 1) + 8) / ε ≤ Real.sqrt (k : ℝ) := by
    have hsq : ((8 * (K₂ : ℝ) / C_sc + 8 * Real.sqrt ((K₂ : ℝ) + 1) + 8) / ε) ^ (2 : ℕ) ≤ (k : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by have : ⌈((8 * (K₂ : ℝ) / C_sc + 8 * Real.sqrt ((K₂ : ℝ) + 1) + 8) / ε) ^ (2 : ℕ)⌉₊ + 1 ≤ j_req := le_max_right _ _; omega))
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (8 * (K₂ : ℝ) / C_sc + 8 * Real.sqrt ((K₂ : ℝ) + 1) + 8) / ε)]
    exact Real.sqrt_le_sqrt hsq
  have hrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hsc_pos : 0 < scale k := lt_of_lt_of_le (mul_pos hCsc hrtk_pos) (hscale k hk16)
  have herr : 2 * (v : ℝ) / scale k + Real.sqrt (((v_shift v + 1 : ℕ) : ℝ) / (k : ℝ)) + 1 / Real.sqrt (k : ℝ) ≤ ε / 2 := by
    have htot := (div_le_iff₀ hε).mp hrtk_ge
    have h1 : 2 * (v : ℝ) / scale k ≤ ε / 4 := by
      have ha : 2 * (v : ℝ) / scale k ≤ 2 * (K₂ : ℝ) / (C_sc * Real.sqrt (k : ℝ)) :=
        le_trans (div_le_div_of_nonneg_right (by linarith only [Nat.cast_le (α := ℝ).mpr hv.le]) hsc_pos.le)
          (div_le_div_of_nonneg_left (by positivity) (mul_pos hCsc hrtk_pos) (hscale k hk16))
      have hb : 2 * (K₂ : ℝ) / (C_sc * Real.sqrt (k : ℝ)) ≤ ε / 4 := by
        rw [div_le_iff₀ (mul_pos hCsc hrtk_pos)]
        have hmul := (div_le_iff₀ hCsc).mp (show 8 * (K₂ : ℝ) / C_sc ≤ Real.sqrt (k : ℝ) * ε by linarith only [htot, Real.sqrt_nonneg ((K₂ : ℝ) + 1)])
        linarith only [hmul]
      exact le_trans ha hb
    have h2 : Real.sqrt (((v_shift v + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ ε / 8 := by
      rw [Real.sqrt_div (Nat.cast_nonneg _), div_le_iff₀ hrtk_pos]
      have ha : Real.sqrt ((v_shift v + 1 : ℕ) : ℝ) ≤ Real.sqrt ((K₂ : ℝ) + 1) :=
        Real.sqrt_le_sqrt (by have := hv_le v; push_cast; linarith only [Nat.cast_le (α := ℝ).mpr (show v_shift v ≤ K₂ by omega)])
      linarith only [ha, htot, show (0 : ℝ) ≤ 8 * (K₂ : ℝ) / C_sc by positivity]
    have h3 : 1 / Real.sqrt (k : ℝ) ≤ ε / 8 := by
      rw [div_le_iff₀ hrtk_pos]
      linarith only [htot, show (0 : ℝ) ≤ 8 * (K₂ : ℝ) / C_sc by positivity, Real.sqrt_nonneg ((K₂ : ℝ) + 1)]
    linarith only [h1, h2, h3]
  have hsh := hshift v m hm_odd
  exact ⟨g, hg, path_shift_close_of_strassenBall_st hg (by positivity) hsc_pos hε hvk (by omega) hsh.1 hsh.2 hgt herr⟩

/-- Generic `2^v`-shell lower Strassen lift to `HasNatDensityOne` on ALL `ℕ`! -/
private theorem strassen_lower_natDensityOne_of_shift_st
    (drift : ℕ → ℕ → ℝ) (scale : ℕ → ℝ) (v_shift : ℕ → ℕ)
    {g : ℝ → ℝ} (hg : InStrassenBall g)
    {c C_sc ε : ℝ} (hc0 : 0 < c) (hCsc : 0 < C_sc) (hε : 0 < ε)
    (hv_le : ∀ v, v_shift v ≤ v)
    (hscale : ∀ k : ℕ, 16 ≤ k → C_sc * Real.sqrt (k : ℝ) ≤ scale k)
    (hshift : ∀ v m, Odd m →
      (∀ j < v_shift v, |drift j (2 ^ v * m)| ≤ 2 * (v : ℝ)) ∧
      (∀ j ≥ v_shift v, |drift j (2 ^ v * m) - drift (j - v_shift v) m| ≤ 2 * (v : ℝ)))
    (hodd : Filter.Tendsto (fun X => probOddIcc X (fun m =>
      ∃ k ∈ Finset.Icc (⌊(Real.log (m : ℝ)) ^ (1 / 4 : ℝ)⌋₊ + 1) ⌊c * Real.log (m : ℝ)⌋₊,
        ∀ t ∈ Set.Icc (0 : ℝ) 1, |seqLinInterp (fun j => drift j m) (t * (k : ℝ)) / scale k - g t| ≤ ε / 2))
      Filter.atTop (nhds 1)) :
    HasNatDensityOne (fun n : ℕ =>
      ∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
        ∀ t ∈ Set.Icc (0 : ℝ) 1, |seqLinInterp (fun j => drift j n) (t * (k : ℝ)) / scale k - g t| ≤ ε) := by
  refine hasNatDensityOne_of_oddIcc_shells_st _ fun K₂ => ?_
  set j_req : ℕ := max (max 16 (K₂ + 1)) (⌈((8 * (K₂ : ℝ) / C_sc + 8 * Real.sqrt ((K₂ : ℝ) + 1) + 8) / ε) ^ (2 : ℕ)⌉₊ + 1)
  set L_thr : ℝ := max ((j_req : ℝ) ^ (4 : ℕ) + 16) (((K₂ : ℝ) * Real.log 2) ^ (4 : ℕ) + 16)
  set m_thr : ℕ := max 16 (⌈Real.exp L_thr⌉₊ + 2)
  refine ⟨_, m_thr, hodd, fun v hv m hm_odd hm_ge ⟨k, hk, hgt⟩ => ?_⟩
  have hm_pos : 0 < m := by rcases hm_odd with ⟨r, rfl⟩; omega
  have hlogm_ge : L_thr ≤ Real.log (m : ℝ) := by
    have h1 : Real.exp L_thr ≤ (m : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by have : ⌈Real.exp L_thr⌉₊ + 2 ≤ m := le_trans (le_max_right _ _) hm_ge; omega))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hlogm_pos : 0 < Real.log (m : ℝ) := by
    have : (j_req : ℝ) ^ (4 : ℕ) + 16 ≤ L_thr := le_max_left _ _
    linarith only [this, hlogm_ge, show (0 : ℝ) ≤ (j_req : ℝ) ^ (4 : ℕ) by positivity]
  have hlog_eq : Real.log ((2 ^ v * m : ℕ) : ℝ) = (v : ℝ) * Real.log 2 + Real.log (m : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (by omega)), Real.log_pow]
  have hjreq_le_am : j_req ≤ ⌊(Real.log (m : ℝ)) ^ (1 / 4 : ℝ)⌋₊ := by
    have h1 : (j_req : ℝ) ^ (4 : ℕ) ≤ Real.log (m : ℝ) := by linarith only [le_max_left ((j_req : ℝ) ^ (4 : ℕ) + 16) (((K₂ : ℝ) * Real.log 2) ^ (4 : ℕ) + 16), hlogm_ge]
    have hp := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
    exact Nat.le_floor hp
  have han_le_am1 : ⌊(Real.log ((2 ^ v * m : ℕ) : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ≤ ⌊(Real.log (m : ℝ)) ^ (1 / 4 : ℝ)⌋₊ + 1 := by
    set qm : ℝ := (Real.log (m : ℝ)) ^ (1 / 4 : ℝ)
    have hqm_pos : 0 < qm := Real.rpow_pos_of_pos hlogm_pos _
    have hqm4 : qm ^ (4 : ℕ) = Real.log (m : ℝ) := by
      dsimp only [qm]; rw [← Real.rpow_natCast, ← Real.rpow_mul hlogm_pos.le]; norm_num
    have hqm_ge : (K₂ : ℝ) * Real.log 2 ≤ qm := by
      have h1 : ((K₂ : ℝ) * Real.log 2) ^ (4 : ℕ) ≤ Real.log (m : ℝ) := by
        linarith only [le_max_right ((j_req : ℝ) ^ (4 : ℕ) + 16) (((K₂ : ℝ) * Real.log 2) ^ (4 : ℕ) + 16), hlogm_ge]
      have hp := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
    have hlog_le_p4 : Real.log ((2 ^ v * m : ℕ) : ℝ) ≤ (qm + 1) ^ (4 : ℕ) := by
      rw [hlog_eq]
      have hv_le' : (v : ℝ) * Real.log 2 ≤ (K₂ : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv.le) log_two_pos_st.le
      have hexp : (qm + 1) ^ (4 : ℕ) = qm ^ (4 : ℕ) + 4 * qm ^ 3 + 6 * qm ^ 2 + 4 * qm + 1 := by ring
      have hnn3 : 0 ≤ 4 * qm ^ 3 + 6 * qm ^ 2 := by positivity
      linarith only [hv_le', hqm_ge, hqm4, hexp, hnn3, hqm_pos]
    have hp := Real.rpow_le_rpow (by rw [hlog_eq]; positivity) hlog_le_p4 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
    have hlt : (Real.log ((2 ^ v * m : ℕ) : ℝ)) ^ (1 / 4 : ℝ) < ((⌊qm⌋₊ + 1 + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]; linarith only [hp, Nat.lt_floor_add_one qm]
    have hlt_nat : ⌊(Real.log ((2 ^ v * m : ℕ) : ℝ)) ^ (1 / 4 : ℝ)⌋₊ < ⌊qm⌋₊ + 1 + 1 :=
      (Nat.floor_lt (Real.rpow_nonneg (by rw [hlog_eq]; positivity) _)).mpr hlt
    omega
  have hbm_le_bn : ⌊c * Real.log (m : ℝ)⌋₊ ≤ ⌊c * Real.log ((2 ^ v * m : ℕ) : ℝ)⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left (by rw [hlog_eq]; linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) v) log_two_pos_st.le]) hc0.le)
  have hk_in : k ∈ Finset.Icc ⌊(Real.log ((2 ^ v * m : ℕ) : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log ((2 ^ v * m : ℕ) : ℝ)⌋₊ :=
    Finset.mem_Icc.mpr ⟨le_trans han_le_am1 (Finset.mem_Icc.mp hk).1, le_trans (Finset.mem_Icc.mp hk).2 hbm_le_bn⟩
  have hk_jreq : j_req ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
  have hk16 : 16 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk_jreq
  have hvk : v_shift v < k := by
    have : K₂ + 1 ≤ j_req := le_trans (le_max_right _ _) (le_max_left _ _)
    have := hv_le v; omega
  have hrtk_ge : (8 * (K₂ : ℝ) / C_sc + 8 * Real.sqrt ((K₂ : ℝ) + 1) + 8) / ε ≤ Real.sqrt (k : ℝ) := by
    have hsq : ((8 * (K₂ : ℝ) / C_sc + 8 * Real.sqrt ((K₂ : ℝ) + 1) + 8) / ε) ^ (2 : ℕ) ≤ (k : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by have : ⌈((8 * (K₂ : ℝ) / C_sc + 8 * Real.sqrt ((K₂ : ℝ) + 1) + 8) / ε) ^ (2 : ℕ)⌉₊ + 1 ≤ j_req := le_max_right _ _; omega))
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (8 * (K₂ : ℝ) / C_sc + 8 * Real.sqrt ((K₂ : ℝ) + 1) + 8) / ε)]
    exact Real.sqrt_le_sqrt hsq
  have hrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hsc_pos : 0 < scale k := lt_of_lt_of_le (mul_pos hCsc hrtk_pos) (hscale k hk16)
  have herr : 2 * (v : ℝ) / scale k + Real.sqrt (((v_shift v + 1 : ℕ) : ℝ) / (k : ℝ)) + 1 / Real.sqrt (k : ℝ) ≤ ε / 2 := by
    have htot := (div_le_iff₀ hε).mp hrtk_ge
    have h1 : 2 * (v : ℝ) / scale k ≤ ε / 4 := by
      have ha : 2 * (v : ℝ) / scale k ≤ 2 * (K₂ : ℝ) / (C_sc * Real.sqrt (k : ℝ)) :=
        le_trans (div_le_div_of_nonneg_right (by linarith only [Nat.cast_le (α := ℝ).mpr hv.le]) hsc_pos.le)
          (div_le_div_of_nonneg_left (by positivity) (mul_pos hCsc hrtk_pos) (hscale k hk16))
      have hb : 2 * (K₂ : ℝ) / (C_sc * Real.sqrt (k : ℝ)) ≤ ε / 4 := by
        rw [div_le_iff₀ (mul_pos hCsc hrtk_pos)]
        have hmul := (div_le_iff₀ hCsc).mp (show 8 * (K₂ : ℝ) / C_sc ≤ Real.sqrt (k : ℝ) * ε by linarith only [htot, Real.sqrt_nonneg ((K₂ : ℝ) + 1)])
        linarith only [hmul]
      exact le_trans ha hb
    have h2 : Real.sqrt (((v_shift v + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ ε / 8 := by
      rw [Real.sqrt_div (Nat.cast_nonneg _), div_le_iff₀ hrtk_pos]
      have ha : Real.sqrt ((v_shift v + 1 : ℕ) : ℝ) ≤ Real.sqrt ((K₂ : ℝ) + 1) :=
        Real.sqrt_le_sqrt (by have := hv_le v; push_cast; linarith only [Nat.cast_le (α := ℝ).mpr (show v_shift v ≤ K₂ by omega)])
      linarith only [ha, htot, show (0 : ℝ) ≤ 8 * (K₂ : ℝ) / C_sc by positivity]
    have h3 : 1 / Real.sqrt (k : ℝ) ≤ ε / 8 := by
      rw [div_le_iff₀ hrtk_pos]
      linarith only [htot, show (0 : ℝ) ≤ 8 * (K₂ : ℝ) / C_sc by positivity, Real.sqrt_nonneg ((K₂ : ℝ) + 1)]
    linarith only [h1, h2, h3]
  have hsh := hshift v m hm_odd
  exact ⟨k, hk_in, path_shift_close_of_strassenBall_st hg (by positivity) hsc_pos hε hvk (by omega) hsh.1 hsh.2 hgt herr⟩

/-- Elementary `√k` lower bounds for all three Strassen scales (`k ≥ 16`). -/
private theorem syrLILScale_ge_const_sqrt_st :
    ∃ C_sc > 0, ∀ k : ℕ, 16 ≤ k → C_sc * Real.sqrt (k : ℝ) ≤ syrLILScale k := by
  have hll16 : 0 < Real.log (Real.log (16 : ℝ)) := by
    simpa only [Nat.cast_ofNat] using log_log_pos_of_ge_16_st (by decide : 16 ≤ 16)
  refine ⟨Real.log 2 * Real.sqrt (4 * Real.log (Real.log (16 : ℝ))), by positivity, fun k hk => ?_⟩
  rw [syrLILScale_eq_log2_mul_walkLILScale]; unfold walkLILScale
  have hll : Real.log (Real.log (16 : ℝ)) ≤ Real.log (Real.log (k : ℝ)) :=
    Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) (by exact_mod_cast hk))
  rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) log_two_pos_st.le
  have := mul_le_mul_of_nonneg_left hll (by positivity : (0 : ℝ) ≤ 4 * (k : ℝ))
  linarith only [this, show 4 * Real.log (Real.log (16 : ℝ)) * (k : ℝ) = 4 * (k : ℝ) * Real.log (Real.log (16 : ℝ)) by ring]

private theorem compStrassenScale_ge_const_sqrt_st :
    ∃ C_sc > 0, ∀ k : ℕ, 16 ≤ k → C_sc * Real.sqrt (k : ℝ) ≤ compStrassenScale k := by
  have hll16 : 0 < Real.log (Real.log (16 : ℝ)) := by
    simpa only [Nat.cast_ofNat] using log_log_pos_of_ge_16_st (by decide : 16 ≤ 16)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨(Real.log 3 / 2) * Real.sqrt (2 * Real.log (Real.log (16 : ℝ))), by positivity, fun k hk => ?_⟩
  unfold compStrassenScale
  have hll : Real.log (Real.log (16 : ℝ)) ≤ Real.log (Real.log (k : ℝ)) :=
    Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) (by exact_mod_cast hk))
  rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
  have := mul_le_mul_of_nonneg_left hll (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))
  linarith only [this, show 2 * Real.log (Real.log (16 : ℝ)) * (k : ℝ) = 2 * (k : ℝ) * Real.log (Real.log (16 : ℝ)) by ring]

private theorem collatzStrassenScale_ge_const_sqrt_st :
    ∃ C_sc > 0, ∀ k : ℕ, 16 ≤ k → C_sc * Real.sqrt (k : ℝ) ≤ collatzStrassenScale k := by
  have hll16 : 0 < Real.log (Real.log (16 : ℝ)) := by
    simpa only [Nat.cast_ofNat] using log_log_pos_of_ge_16_st (by decide : 16 ≤ 16)
  have hlog6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  refine ⟨(Real.sqrt 2 * Real.log 6 / (3 * Real.sqrt 3)) * Real.sqrt (2 * Real.log (Real.log (16 : ℝ))), by positivity, fun k hk => ?_⟩
  unfold collatzStrassenScale
  have hll : Real.log (Real.log (16 : ℝ)) ≤ Real.log (Real.log (k : ℝ)) :=
    Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) (by exact_mod_cast hk))
  rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
  have := mul_le_mul_of_nonneg_left hll (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))
  linarith only [this, show 2 * Real.log (Real.log (16 : ℝ)) * (k : ℝ) = 2 * (k : ℝ) * Real.log (Real.log (16 : ℝ)) by ring]

/-- **Syracuse (`S^k`) Upper Functional Strassen LIL in Natural Density `1` on ALL `ℕ` (`4.82×` Past Terras)**. -/
theorem syracuse_strassen_upper_natDensityOne {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1 / Real.log (4 / 3 : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    HasNatDensityOne (fun n : ℕ =>
      ∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
        ∃ g : ℝ → ℝ, InStrassenBall g ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, |syrStrassenPath n k t - g t| ≤ ε) := by
  set c_hi : ℝ := (c + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hchi0 : 0 < c_hi := by dsimp only [c_hi]; have := div_pos one_pos log_four_thirds_pos_st; linarith only [hc0, this]
  have hchi1 : c_hi < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c_hi]; linarith only [hc1]
  have hc_lt : c < c_hi := by dsimp only [c_hi]; linarith only [hc1]
  obtain ⟨C_sc, hCsc, hsc⟩ := syrLILScale_ge_const_sqrt_st
  have hodd := oddIcc_upper_selfWindow_of_Xwindow_st
    (fun m k => ∃ g : ℝ → ℝ, InStrassenBall g ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, |syrStrassenPath m k t - g t| ≤ ε / 2)
    hchi0 (syracuse_strassen_upper_odd_Icc_rlo_st (r_lo := 7 / 8) le_rfl (by norm_num) hchi0 hchi1 (by positivity))
  exact strassen_upper_natDensityOne_of_shift_st syrDrift syrLILScale (fun _ => 0) hc0 hc_lt hCsc hε
    (fun _ => Nat.zero_le _) hsc (fun v _ hm => syrDrift_two_pow_mul_st hm v) hodd

/-- **Syracuse (`S^k`) Lower Functional Strassen LIL in Natural Density `1` on ALL `ℕ` (`4.82×` Past Terras)**. -/
theorem syracuse_strassen_lower_natDensityOne {g : ℝ → ℝ} (hg : InStrassenBall g)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    HasNatDensityOne (fun n : ℕ =>
      ∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
        ∀ t ∈ Set.Icc (0 : ℝ) 1, |syrStrassenPath n k t - g t| ≤ ε) := by
  obtain ⟨C_sc, hCsc, hsc⟩ := syrLILScale_ge_const_sqrt_st
  have hc23_0 : 0 < (2 / 3 : ℝ) * c := by positivity
  have hc23_1 : (2 / 3 : ℝ) * c < 1 / Real.log (4 / 3 : ℝ) := by linarith only [hc0, hc1]
  have hodd := oddIcc_lower_selfWindow_of_Xwindow_st
    (fun m k => ∀ t ∈ Set.Icc (0 : ℝ) 1, |syrStrassenPath m k t - g t| ≤ ε / 2)
    hc0 1 (syracuse_strassen_lower_odd_Icc hg hc23_0 hc23_1 (by positivity) 1)
  exact strassen_lower_natDensityOne_of_shift_st syrDrift syrLILScale (fun _ => 0) hg hc0 hCsc hε
    (fun _ => Nat.zero_le _) hsc (fun v _ hm => syrDrift_two_pow_mul_st hm v) hodd

/-- **Combined Syracuse (`S^k`) Functional Strassen LIL on `[1, X]` (`probIcc X → 1`, `4.82×` Past Terras)**. -/
theorem syracuse_strassen_Icc {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun X => probIcc X (fun n =>
      ∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
        ∃ g : ℝ → ℝ, InStrassenBall g ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, |syrStrassenPath n k t - g t| ≤ ε))
      Filter.atTop (nhds 1) ∧
    ∀ {g : ℝ → ℝ}, InStrassenBall g →
      Filter.Tendsto (fun X => probIcc X (fun n =>
        ∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
          ∀ t ∈ Set.Icc (0 : ℝ) 1, |syrStrassenPath n k t - g t| ≤ ε))
        Filter.atTop (nhds 1) := by
  refine ⟨?_, fun hg => ?_⟩
  · have h := (hasNatDensityOne_iff_tendsto_one _).mp (syracuse_strassen_upper_natDensityOne hc0 hc1 hε)
    refine h.congr fun X => ?_; unfold probIcc; congr 2
  · have h := (hasNatDensityOne_iff_tendsto_one _).mp (syracuse_strassen_lower_natDensityOne hg hc0 hc1 hε)
    refine h.congr fun X => ?_; unfold probIcc; congr 2

/-- **Compressed Collatz (`T^k`) Upper Functional Strassen LIL in Natural Density `1` on ALL `ℕ` (`4.82×` Past Terras)**. -/
theorem compressed_strassen_upper_natDensityOne {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 2 / Real.log (4 / 3 : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    HasNatDensityOne (fun n : ℕ =>
      ∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
        ∃ g : ℝ → ℝ, InStrassenBall g ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, |compStrassenPath n k t - g t| ≤ ε) := by
  set c_hi : ℝ := (c + 2 / Real.log (4 / 3 : ℝ)) / 2
  have hchi0 : 0 < c_hi := by dsimp only [c_hi]; have := div_pos (by norm_num : (0 : ℝ) < 2) log_four_thirds_pos_st; linarith only [hc0, this]
  have hchi1 : c_hi < 2 / Real.log (4 / 3 : ℝ) := by dsimp only [c_hi]; linarith only [hc1]
  have hc_lt : c < c_hi := by dsimp only [c_hi]; linarith only [hc1]
  obtain ⟨C_sc, hCsc, hsc⟩ := compStrassenScale_ge_const_sqrt_st
  have hodd := oddIcc_upper_selfWindow_of_Xwindow_st
    (fun m k => ∃ g : ℝ → ℝ, InStrassenBall g ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, |compStrassenPath m k t - g t| ≤ ε / 2)
    hchi0 (compressed_strassen_upper_odd_Icc_rlo_st (r_lo := 7 / 8) le_rfl (by norm_num) hchi0 hchi1 (by positivity))
  exact strassen_upper_natDensityOne_of_shift_st compStrassenDrift compStrassenScale id hc0 hc_lt hCsc hε
    (fun _ => le_rfl) hsc (fun v _ hm => compStrassenDrift_two_pow_mul_st hm v) hodd

/-- **Compressed Collatz (`T^k`) Lower Functional Strassen LIL in Natural Density `1` on ALL `ℕ`**. -/
theorem compressed_strassen_lower_natDensityOne {g : ℝ → ℝ} (hg : InStrassenBall g)
    {c : ℝ} (hc0 : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    HasNatDensityOne (fun n : ℕ =>
      ∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
        ∀ t ∈ Set.Icc (0 : ℝ) 1, |compStrassenPath n k t - g t| ≤ ε) := by
  obtain ⟨C_sc, hCsc, hsc⟩ := compStrassenScale_ge_const_sqrt_st
  have hodd := oddIcc_lower_selfWindow_of_Xwindow_st
    (fun m k => ∀ t ∈ Set.Icc (0 : ℝ) 1, |compStrassenPath m k t - g t| ≤ ε / 2)
    hc0 1 (compressed_strassen_lower_odd_Icc hg (show 0 < (2 / 3 : ℝ) * c by positivity) (by positivity) 1)
  exact strassen_lower_natDensityOne_of_shift_st compStrassenDrift compStrassenScale id hg hc0 hCsc hε
    (fun _ => le_rfl) hsc (fun v _ hm => compStrassenDrift_two_pow_mul_st hm v) hodd

/-- **Combined Compressed Collatz (`T^k`) Functional Strassen LIL on `[1, X]` (`probIcc X → 1`, `4.82×` Past Terras)**. -/
theorem compressed_strassen_Icc {c : ℝ} (hc0 : 0 < c) (hc1 : c < 2 / Real.log (4 / 3 : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun X => probIcc X (fun n =>
      ∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
        ∃ g : ℝ → ℝ, InStrassenBall g ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, |compStrassenPath n k t - g t| ≤ ε))
      Filter.atTop (nhds 1) ∧
    ∀ {g : ℝ → ℝ}, InStrassenBall g →
      Filter.Tendsto (fun X => probIcc X (fun n =>
        ∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
          ∀ t ∈ Set.Icc (0 : ℝ) 1, |compStrassenPath n k t - g t| ≤ ε))
        Filter.atTop (nhds 1) := by
  refine ⟨?_, fun hg => ?_⟩
  · have h := (hasNatDensityOne_iff_tendsto_one _).mp (compressed_strassen_upper_natDensityOne hc0 hc1 hε)
    refine h.congr fun X => ?_; unfold probIcc; congr 2
  · have h := (hasNatDensityOne_iff_tendsto_one _).mp (compressed_strassen_lower_natDensityOne hg hc0 hε)
    refine h.congr fun X => ?_; unfold probIcc; congr 2

/-- **Standard Collatz (`C^k`) Upper Functional Strassen LIL in Natural Density `1` on ALL `ℕ` (`4.82×` Past Terras)**. -/
theorem standard_strassen_upper_natDensityOne {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 3 / Real.log (4 / 3 : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    HasNatDensityOne (fun n : ℕ =>
      ∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
        ∃ g : ℝ → ℝ, InStrassenBall g ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, |collatzStrassenPath n k t - g t| ≤ ε) := by
  set c_hi : ℝ := (c + 3 / Real.log (4 / 3 : ℝ)) / 2
  have hchi0 : 0 < c_hi := by dsimp only [c_hi]; have := div_pos (by norm_num : (0 : ℝ) < 3) log_four_thirds_pos_st; linarith only [hc0, this]
  have hchi1 : c_hi < 3 / Real.log (4 / 3 : ℝ) := by dsimp only [c_hi]; linarith only [hc1]
  have hc_lt : c < c_hi := by dsimp only [c_hi]; linarith only [hc1]
  obtain ⟨C_sc, hCsc, hsc⟩ := collatzStrassenScale_ge_const_sqrt_st
  have hodd := oddIcc_upper_selfWindow_of_Xwindow_st
    (fun m k => ∃ g : ℝ → ℝ, InStrassenBall g ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, |collatzStrassenPath m k t - g t| ≤ ε / 2)
    hchi0 (standard_strassen_upper_odd_Icc_rlo_st (r_lo := 7 / 8) le_rfl (by norm_num) hchi0 hchi1 (by positivity))
  exact strassen_upper_natDensityOne_of_shift_st collatzStrassenDrift collatzStrassenScale id hc0 hc_lt hCsc hε
    (fun _ => le_rfl) hsc (fun v _ hm => collatzStrassenDrift_two_pow_mul_st hm v) hodd

/-- **Standard Collatz (`C^k`) Lower Functional Strassen LIL in Natural Density `1` on ALL `ℕ`**. -/
theorem standard_strassen_lower_natDensityOne {g : ℝ → ℝ} (hg : InStrassenBall g)
    {c : ℝ} (hc0 : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    HasNatDensityOne (fun n : ℕ =>
      ∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
        ∀ t ∈ Set.Icc (0 : ℝ) 1, |collatzStrassenPath n k t - g t| ≤ ε) := by
  obtain ⟨C_sc, hCsc, hsc⟩ := collatzStrassenScale_ge_const_sqrt_st
  have hodd := oddIcc_lower_selfWindow_of_Xwindow_st
    (fun m k => ∀ t ∈ Set.Icc (0 : ℝ) 1, |collatzStrassenPath m k t - g t| ≤ ε / 2)
    hc0 1 (standard_strassen_lower_odd_Icc hg (show 0 < (2 / 3 : ℝ) * c by positivity) (by positivity) 1)
  exact strassen_lower_natDensityOne_of_shift_st collatzStrassenDrift collatzStrassenScale id hg hc0 hCsc hε
    (fun _ => le_rfl) hsc (fun v _ hm => collatzStrassenDrift_two_pow_mul_st hm v) hodd

/-- **Combined Standard Collatz (`C^k`) Functional Strassen LIL on `[1, X]` (`probIcc X → 1`, `4.82×` Past Terras)**. -/
theorem standard_strassen_Icc {c : ℝ} (hc0 : 0 < c) (hc1 : c < 3 / Real.log (4 / 3 : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun X => probIcc X (fun n =>
      ∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
        ∃ g : ℝ → ℝ, InStrassenBall g ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, |collatzStrassenPath n k t - g t| ≤ ε))
      Filter.atTop (nhds 1) ∧
    ∀ {g : ℝ → ℝ}, InStrassenBall g →
      Filter.Tendsto (fun X => probIcc X (fun n =>
        ∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
          ∀ t ∈ Set.Icc (0 : ℝ) 1, |collatzStrassenPath n k t - g t| ≤ ε))
        Filter.atTop (nhds 1) := by
  refine ⟨?_, fun hg => ?_⟩
  · have h := (hasNatDensityOne_iff_tendsto_one _).mp (standard_strassen_upper_natDensityOne hc0 hc1 hε)
    refine h.congr fun X => ?_; unfold probIcc; congr 2
  · have h := (hasNatDensityOne_iff_tendsto_one _).mp (standard_strassen_lower_natDensityOne hg hc0 hε)
    refine h.congr fun X => ?_; unfold probIcc; congr 2

end CollatzStrassenFunctionalLIL

/-! ## §4. Concrete Strassen Area LIL (`± 1 / √3`), Two-Time Ellipse, and Master Theorem -/

section StrassenCorollariesAndMaster

/-- Exact Cesàro time-average area `(1 / k) ∑_{j=1}^k syrStrassenPath n k (j / k)` of the Syracuse Strassen path. -/
noncomputable def syrCesaroArea (n k : ℕ) : ℝ :=
  (1 / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 k, syrStrassenPath n k ((j : ℝ) / (k : ℝ))

/-- Exact Cesàro time-average area `(1 / k) ∑_{j=1}^k compStrassenPath n k (j / k)` of the Compressed Collatz Strassen path. -/
noncomputable def compCesaroArea (n k : ℕ) : ℝ :=
  (1 / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 k, compStrassenPath n k ((j : ℝ) / (k : ℝ))

/-- Exact Cesàro time-average area `(1 / k) ∑_{j=1}^k collatzStrassenPath n k (j / k)` of the Standard Collatz Strassen path. -/
noncomputable def collatzCesaroArea (n k : ℕ) : ℝ :=
  (1 / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 k, collatzStrassenPath n k ((j : ℝ) / (k : ℝ))

/-- **Strassen Two-Time Ellipse**: `2 x^2 + 2 (y - x)^2 ≤ 1`, the exact two-time projection of `K_Strassen`
onto `(g(1/2), g(1))`. -/
def InTwoTimeEllipse (x y : ℝ) : Prop :=
  2 * x ^ 2 + 2 * (y - x) ^ 2 ≤ 1

private theorem neg_mem_strassenBall_st {g : ℝ → ℝ} (hg : InStrassenBall g) :
    InStrassenBall (fun t => -g t) := by
  refine ⟨by dsimp only; rw [hg.1, neg_zero], fun m t ht => ?_⟩
  have h := hg.2 m t ht
  unfold strassenPartitionEnergy at h ⊢
  have heq : ∑ i : Fin m, (-g (t i.succ) - -g (t i.castSucc)) ^ 2 / (t i.succ - t i.castSucc) =
      ∑ i : Fin m, (g (t i.succ) - g (t i.castSucc)) ^ 2 / (t i.succ - t i.castSucc) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [heq]; exact h

private theorem hasNatDensityOne_mono_st {P Q : ℕ → Prop} (hP : HasNatDensityOne P)
    (himp : ∀ n, P n → Q n) : HasNatDensityOne Q := by
  intro M hM
  obtain ⟨X₀, hX₀⟩ := hP M hM
  refine ⟨X₀, fun X hX => ?_⟩
  have hsub : (@Finset.filter ℕ (fun n => ¬ Q n) (fun a => Classical.propDecidable _) (Finset.Icc 1 X)) ⊆
      (@Finset.filter ℕ (fun n => ¬ P n) (fun a => Classical.propDecidable _) (Finset.Icc 1 X)) := by
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, fun hPn => hn.2 (himp n hPn)⟩
  have hle : M * ((@Finset.filter ℕ (fun n => ¬ Q n) (fun a => Classical.propDecidable _) (Finset.Icc 1 X)).card) ≤ X :=
    le_trans (Nat.mul_le_mul_left M (Finset.card_le_card hsub)) (by convert hX₀ X hX)
  convert hle

private theorem hasNatDensityOne_and_st {P Q : ℕ → Prop}
    (hP : HasNatDensityOne P) (hQ : HasNatDensityOne Q) :
    HasNatDensityOne (fun n => P n ∧ Q n) := by
  intro M hM
  obtain ⟨X₁, hX₁⟩ := hP (2 * M) (by omega)
  obtain ⟨X₂, hX₂⟩ := hQ (2 * M) (by omega)
  refine ⟨max X₁ X₂, fun X hX => ?_⟩
  have hsub : (@Finset.filter ℕ (fun n => ¬ (P n ∧ Q n)) (fun a => Classical.propDecidable _) (Finset.Icc 1 X)) ⊆
      (@Finset.filter ℕ (fun n => ¬ P n) (fun a => Classical.propDecidable _) (Finset.Icc 1 X)) ∪
      (@Finset.filter ℕ (fun n => ¬ Q n) (fun a => Classical.propDecidable _) (Finset.Icc 1 X)) := by
    intro n hn
    simp only [Finset.mem_union, Finset.mem_filter] at hn ⊢
    rcases not_and_or.mp hn.2 with h1 | h2
    · exact Or.inl ⟨hn.1, h1⟩
    · exact Or.inr ⟨hn.1, h2⟩
  have hcard := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have h1 : 2 * M * (@Finset.filter ℕ (fun n => ¬ P n) (fun a => Classical.propDecidable _) (Finset.Icc 1 X)).card ≤ X := by
    convert hX₁ X (le_trans (le_max_left _ _) hX)
  have h2 : 2 * M * (@Finset.filter ℕ (fun n => ¬ Q n) (fun a => Classical.propDecidable _) (Finset.Icc 1 X)).card ≤ X := by
    convert hX₂ X (le_trans (le_max_right _ _) hX)
  have hmul : 2 * M * (@Finset.filter ℕ (fun n => ¬ (P n ∧ Q n)) (fun a => Classical.propDecidable _) (Finset.Icc 1 X)).card ≤ 2 * X := by
    have ha := Nat.mul_le_mul_left (2 * M) hcard
    rw [Nat.mul_add] at ha; omega
  have hle : M * (@Finset.filter ℕ (fun n => ¬ (P n ∧ Q n)) (fun a => Classical.propDecidable _) (Finset.Icc 1 X)).card ≤ X := by
    rw [mul_assoc] at hmul; omega
  convert hle

private theorem hasNatDensityOne_ge_st (N₀ : ℕ) : HasNatDensityOne (fun n => N₀ ≤ n) := by
  intro M hM
  refine ⟨M * N₀, fun X hX => ?_⟩
  have hsub : (@Finset.filter ℕ (fun n => ¬ (N₀ ≤ n)) (fun a => Classical.propDecidable _) (Finset.Icc 1 X)) ⊆
      Finset.range N₀ := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢; omega
  have hcard : (@Finset.filter ℕ (fun n => ¬ (N₀ ≤ n)) (fun a => Classical.propDecidable _) (Finset.Icc 1 X)).card ≤ N₀ := by
    simpa only [Finset.card_range] using Finset.card_le_card hsub
  have hle : M * (@Finset.filter ℕ (fun n => ¬ (N₀ ≤ n)) (fun a => Classical.propDecidable _) (Finset.Icc 1 X)).card ≤ X :=
    le_trans (Nat.mul_le_mul_left M hcard) hX
  convert hle

private theorem riemannSum_sub_abs_le_st {k : ℕ} (hk : 1 ≤ k) {f g : ℝ → ℝ} {δ : ℝ}
    (hδ : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t - g t| ≤ δ) :
    |(1 / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 k, f ((j : ℝ) / (k : ℝ)) -
      (1 / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 k, g ((j : ℝ) / (k : ℝ))| ≤ δ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (k : ℝ))]
  have hsum : |∑ j ∈ Finset.Icc 1 k, (f ((j : ℝ) / (k : ℝ)) - g ((j : ℝ) / (k : ℝ)))| ≤
      ∑ _j ∈ Finset.Icc 1 k, δ :=
    le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j hj => by
      have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
      exact hδ _ ⟨by positivity, (div_le_one hk_pos).mpr (Nat.cast_le.mpr hjk)⟩)
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum
  calc (1 / (k : ℝ)) * |∑ j ∈ Finset.Icc 1 k, (f ((j : ℝ) / (k : ℝ)) - g ((j : ℝ) / (k : ℝ)))|
      ≤ (1 / (k : ℝ)) * ((k : ℝ) * δ) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = δ := by field_simp [hk_pos.ne']

/-- Abstract Strassen Area LIL (`± 1 / √3`) transfer from Functional Strassen LIL in `HasNatDensityOne`. -/
private theorem strassen_area_lil_of_functional_st (path : ℕ → ℕ → ℝ → ℝ) {c ε : ℝ} (hε : 0 < ε)
    (hup : HasNatDensityOne (fun n : ℕ =>
      ∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
        ∃ g : ℝ → ℝ, InStrassenBall g ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, |path n k t - g t| ≤ ε / 2))
    (hlo : ∀ {g : ℝ → ℝ}, InStrassenBall g →
      HasNatDensityOne (fun n : ℕ =>
        ∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
          ∀ t ∈ Set.Icc (0 : ℝ) 1, |path n k t - g t| ≤ ε / 2)) :
    HasNatDensityOne (fun n : ℕ =>
      (∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
        |(1 / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 k, path n k ((j : ℝ) / (k : ℝ))| ≤ 1 / Real.sqrt 3 + ε) ∧
      (∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
        |(1 / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 k, path n k ((j : ℝ) / (k : ℝ)) - 1 / Real.sqrt 3| ≤ ε) ∧
      (∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
        |(1 / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 k, path n k ((j : ℝ) / (k : ℝ)) + 1 / Real.sqrt 3| ≤ ε)) := by
  set K₀ : ℕ := ⌈2 / ε⌉₊ + 2
  set N₀ : ℕ := ⌈Real.exp (((K₀ : ℝ) + 2) ^ (4 : ℕ) + 16)⌉₊ + 2
  have hcomb := hasNatDensityOne_and_st
    (hasNatDensityOne_and_st (hasNatDensityOne_ge_st N₀) hup)
    (hasNatDensityOne_and_st (hlo strassenAreaMaxFn_mem_strassenBall)
      (hlo (neg_mem_strassenBall_st strassenAreaMaxFn_mem_strassenBall)))
  refine hasNatDensityOne_mono_st hcomb fun n ⟨⟨hn_ge, hup_n⟩, ⟨⟨k₁, hk₁, hgt₁⟩, ⟨k₂, hk₂, hgt₂⟩⟩⟩ => ?_
  have hlo_ge : K₀ ≤ ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ := by
    have h1 : Real.exp (((K₀ : ℝ) + 2) ^ (4 : ℕ) + 16) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by dsimp only [N₀] at hn_ge; omega))
    have hL : ((K₀ : ℝ) + 2) ^ (4 : ℕ) ≤ Real.log (n : ℝ) := by
      have h2 := Real.log_le_log (Real.exp_pos _) h1; rw [Real.log_exp] at h2; linarith only [h2]
    have hp := Real.rpow_le_rpow (by positivity) hL (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
    exact Nat.le_floor (by linarith only [hp])
  have hinv_le : ∀ {k : ℕ}, ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ≤ k → 1 ≤ k ∧ 1 / (k : ℝ) ≤ ε / 2 := fun {k} hk => by
    have hkK : K₀ ≤ k := le_trans hlo_ge hk
    have hk1 : 1 ≤ k := by dsimp only [K₀] at hkK; omega
    have hge : 2 / ε ≤ (k : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by dsimp only [K₀] at hkK; omega))
    refine ⟨hk1, ?_⟩
    rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]; have := (div_le_iff₀ hε).mp hge; linarith only [this]
  refine ⟨fun k hk => ?_, ⟨k₁, hk₁, ?_⟩, ⟨k₂, hk₂, ?_⟩⟩
  · obtain ⟨g, hg, hgt⟩ := hup_n k hk
    obtain ⟨hk1, hinv⟩ := hinv_le (Finset.mem_Icc.mp hk).1
    have hdiff := riemannSum_sub_abs_le_st hk1 hgt
    have hg_bd := strassen_riemannSum_abs_le hg hk1
    have htri := abs_sub_le ((1 / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 k, path n k ((j : ℝ) / (k : ℝ)))
      ((1 / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 k, g ((j : ℝ) / (k : ℝ))) 0
    rw [sub_zero, sub_zero] at htri
    linarith only [htri, hdiff, hg_bd, hinv]
  · obtain ⟨hk1, hinv⟩ := hinv_le (Finset.mem_Icc.mp hk₁).1
    have hdiff := riemannSum_sub_abs_le_st hk1 hgt₁
    have hmax := strassenAreaMaxFn_riemannSum_approx hk1
    have htri := abs_sub_le ((1 / (k₁ : ℝ)) * ∑ j ∈ Finset.Icc 1 k₁, path n k₁ ((j : ℝ) / (k₁ : ℝ)))
      ((1 / (k₁ : ℝ)) * ∑ j ∈ Finset.Icc 1 k₁, strassenAreaMaxFn ((j : ℝ) / (k₁ : ℝ))) (1 / Real.sqrt 3)
    linarith only [htri, hdiff, hmax, hinv]
  · obtain ⟨hk1, hinv⟩ := hinv_le (Finset.mem_Icc.mp hk₂).1
    have hdiff := riemannSum_sub_abs_le_st hk1 hgt₂
    have hneg_sum : (1 / (k₂ : ℝ)) * ∑ j ∈ Finset.Icc 1 k₂, (-strassenAreaMaxFn ((j : ℝ) / (k₂ : ℝ))) =
        -((1 / (k₂ : ℝ)) * ∑ j ∈ Finset.Icc 1 k₂, strassenAreaMaxFn ((j : ℝ) / (k₂ : ℝ))) := by
      rw [Finset.sum_neg_distrib, mul_neg]
    rw [hneg_sum] at hdiff
    have hmax := strassenAreaMaxFn_riemannSum_approx hk1
    have hmax_neg : |-((1 / (k₂ : ℝ)) * ∑ j ∈ Finset.Icc 1 k₂, strassenAreaMaxFn ((j : ℝ) / (k₂ : ℝ))) -
        (-(1 / Real.sqrt 3))| ≤ 1 / (k₂ : ℝ) := by
      rw [show -((1 / (k₂ : ℝ)) * ∑ j ∈ Finset.Icc 1 k₂, strassenAreaMaxFn ((j : ℝ) / (k₂ : ℝ))) -
          (-(1 / Real.sqrt 3)) =
          -((1 / (k₂ : ℝ)) * ∑ j ∈ Finset.Icc 1 k₂, strassenAreaMaxFn ((j : ℝ) / (k₂ : ℝ)) - 1 / Real.sqrt 3) by ring,
        abs_neg]
      exact hmax
    have htri := abs_sub_le ((1 / (k₂ : ℝ)) * ∑ j ∈ Finset.Icc 1 k₂, path n k₂ ((j : ℝ) / (k₂ : ℝ)))
      (-((1 / (k₂ : ℝ)) * ∑ j ∈ Finset.Icc 1 k₂, strassenAreaMaxFn ((j : ℝ) / (k₂ : ℝ)))) (-(1 / Real.sqrt 3))
    rw [sub_neg_eq_add] at htri
    linarith only [htri, hdiff, hmax_neg, hinv]

/-- Abstract Two-Time Strassen Ellipse (`2 x^2 + 2 (y - x)^2 ≤ 1`) transfer from Functional Strassen LIL. -/
private theorem strassen_ellipse_of_functional_st (path : ℕ → ℕ → ℝ → ℝ) {c ε : ℝ}
    (hup : HasNatDensityOne (fun n : ℕ =>
      ∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
        ∃ g : ℝ → ℝ, InStrassenBall g ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, |path n k t - g t| ≤ ε))
    (hlo : ∀ {g : ℝ → ℝ}, InStrassenBall g →
      HasNatDensityOne (fun n : ℕ =>
        ∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
          ∀ t ∈ Set.Icc (0 : ℝ) 1, |path n k t - g t| ≤ ε)) :
    HasNatDensityOne (fun n : ℕ =>
      ∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
        ∃ x y : ℝ, InTwoTimeEllipse x y ∧ |path n k (1 / 2 : ℝ) - x| ≤ ε ∧ |path n k 1 - y| ≤ ε) ∧
    ∀ {x y : ℝ}, InTwoTimeEllipse x y →
      HasNatDensityOne (fun n : ℕ =>
        ∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
          |path n k (1 / 2 : ℝ) - x| ≤ ε ∧ |path n k 1 - y| ≤ ε) := by
  refine ⟨hasNatDensityOne_mono_st hup fun n h k hk => ?_, fun {x y} hxy => ?_⟩
  · obtain ⟨g, hg, hgt⟩ := h k hk
    exact ⟨g (1 / 2 : ℝ), g 1, twoTimeEllipse_of_strassenBall hg,
      hgt (1 / 2 : ℝ) ⟨by norm_num, by norm_num⟩, hgt 1 ⟨zero_le_one, le_rfl⟩⟩
  · obtain ⟨g, hg, hg_half, hg_one⟩ := exists_strassenBall_of_twoTimeEllipse hxy
    refine hasNatDensityOne_mono_st (hlo hg) fun n ⟨k, hk, hgt⟩ => ⟨k, hk, ?_, ?_⟩
    · rw [← hg_half]; exact hgt (1 / 2 : ℝ) ⟨by norm_num, by norm_num⟩
    · rw [← hg_one]; exact hgt 1 ⟨zero_le_one, le_rfl⟩

/-- **Syracuse (`S^k`) Concrete Strassen Cesàro Area LIL (`± 1 / √3`) in Natural Density `1` on ALL `ℕ`**. -/
theorem syracuse_strassen_area_lil_natDensityOne {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1 / Real.log (4 / 3 : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    HasNatDensityOne (fun n : ℕ =>
      (∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
        |syrCesaroArea n k| ≤ 1 / Real.sqrt 3 + ε) ∧
      (∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
        |syrCesaroArea n k - 1 / Real.sqrt 3| ≤ ε) ∧
      (∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
        |syrCesaroArea n k + 1 / Real.sqrt 3| ≤ ε)) :=
  strassen_area_lil_of_functional_st syrStrassenPath hε
    (syracuse_strassen_upper_natDensityOne hc0 hc1 (by positivity))
    (fun hg => syracuse_strassen_lower_natDensityOne hg hc0 hc1 (by positivity))

/-- **Compressed Collatz (`T^k`) Concrete Strassen Cesàro Area LIL (`± 1 / √3`) in Natural Density `1` on ALL `ℕ`**. -/
theorem compressed_strassen_area_lil_natDensityOne {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 2 / Real.log (4 / 3 : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    HasNatDensityOne (fun n : ℕ =>
      (∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
        |compCesaroArea n k| ≤ 1 / Real.sqrt 3 + ε) ∧
      (∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
        |compCesaroArea n k - 1 / Real.sqrt 3| ≤ ε) ∧
      (∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
        |compCesaroArea n k + 1 / Real.sqrt 3| ≤ ε)) :=
  strassen_area_lil_of_functional_st compStrassenPath hε
    (compressed_strassen_upper_natDensityOne hc0 hc1 (by positivity))
    (fun hg => compressed_strassen_lower_natDensityOne hg hc0 (by positivity))

/-- **Standard Collatz (`C^k`) Concrete Strassen Cesàro Area LIL (`± 1 / √3`) in Natural Density `1` on ALL `ℕ`**. -/
theorem standard_strassen_area_lil_natDensityOne {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 3 / Real.log (4 / 3 : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    HasNatDensityOne (fun n : ℕ =>
      (∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
        |collatzCesaroArea n k| ≤ 1 / Real.sqrt 3 + ε) ∧
      (∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
        |collatzCesaroArea n k - 1 / Real.sqrt 3| ≤ ε) ∧
      (∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
        |collatzCesaroArea n k + 1 / Real.sqrt 3| ≤ ε)) :=
  strassen_area_lil_of_functional_st collatzStrassenPath hε
    (standard_strassen_upper_natDensityOne hc0 hc1 (by positivity))
    (fun hg => standard_strassen_lower_natDensityOne hg hc0 (by positivity))

/-- **Combined All-Three-Maps Collatz Strassen Cesàro Area LIL (`± 1 / √3`) in Natural Density `1` on ALL `ℕ`**. -/
theorem collatz_strassen_area_lil_natDensityOne {ε : ℝ} (hε : 0 < ε) :
    (∀ {c : ℝ}, 0 < c → c < 1 / Real.log (4 / 3 : ℝ) →
      HasNatDensityOne (fun n : ℕ =>
        (∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
          |syrCesaroArea n k| ≤ 1 / Real.sqrt 3 + ε) ∧
        (∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
          |syrCesaroArea n k - 1 / Real.sqrt 3| ≤ ε) ∧
        (∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
          |syrCesaroArea n k + 1 / Real.sqrt 3| ≤ ε))) ∧
    (∀ {c : ℝ}, 0 < c → c < 2 / Real.log (4 / 3 : ℝ) →
      HasNatDensityOne (fun n : ℕ =>
        (∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
          |compCesaroArea n k| ≤ 1 / Real.sqrt 3 + ε) ∧
        (∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
          |compCesaroArea n k - 1 / Real.sqrt 3| ≤ ε) ∧
        (∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
          |compCesaroArea n k + 1 / Real.sqrt 3| ≤ ε))) ∧
    (∀ {c : ℝ}, 0 < c → c < 3 / Real.log (4 / 3 : ℝ) →
      HasNatDensityOne (fun n : ℕ =>
        (∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
          |collatzCesaroArea n k| ≤ 1 / Real.sqrt 3 + ε) ∧
        (∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
          |collatzCesaroArea n k - 1 / Real.sqrt 3| ≤ ε) ∧
        (∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
          |collatzCesaroArea n k + 1 / Real.sqrt 3| ≤ ε))) :=
  ⟨fun hc0 hc1 => syracuse_strassen_area_lil_natDensityOne hc0 hc1 hε,
   fun hc0 hc1 => compressed_strassen_area_lil_natDensityOne hc0 hc1 hε,
   fun hc0 hc1 => standard_strassen_area_lil_natDensityOne hc0 hc1 hε⟩

/-- **Syracuse (`S^k`) Exact Two-Time Strassen Ellipse (`2 x^2 + 2 (y - x)^2 ≤ 1`) in Natural Density `1`**. -/
theorem syracuse_strassen_ellipse_natDensityOne {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1 / Real.log (4 / 3 : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    HasNatDensityOne (fun n : ℕ =>
      ∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
        ∃ x y : ℝ, InTwoTimeEllipse x y ∧
          |syrStrassenPath n k (1 / 2 : ℝ) - x| ≤ ε ∧ |syrStrassenPath n k 1 - y| ≤ ε) ∧
    ∀ {x y : ℝ}, InTwoTimeEllipse x y →
      HasNatDensityOne (fun n : ℕ =>
        ∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
          |syrStrassenPath n k (1 / 2 : ℝ) - x| ≤ ε ∧ |syrStrassenPath n k 1 - y| ≤ ε) :=
  strassen_ellipse_of_functional_st syrStrassenPath
    (syracuse_strassen_upper_natDensityOne hc0 hc1 hε)
    (fun hg => syracuse_strassen_lower_natDensityOne hg hc0 hc1 hε)

/-- **Compressed Collatz (`T^k`) Exact Two-Time Strassen Ellipse (`2 x^2 + 2 (y - x)^2 ≤ 1`) in Natural Density `1`**. -/
theorem compressed_strassen_ellipse_natDensityOne {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 2 / Real.log (4 / 3 : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    HasNatDensityOne (fun n : ℕ =>
      ∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
        ∃ x y : ℝ, InTwoTimeEllipse x y ∧
          |compStrassenPath n k (1 / 2 : ℝ) - x| ≤ ε ∧ |compStrassenPath n k 1 - y| ≤ ε) ∧
    ∀ {x y : ℝ}, InTwoTimeEllipse x y →
      HasNatDensityOne (fun n : ℕ =>
        ∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
          |compStrassenPath n k (1 / 2 : ℝ) - x| ≤ ε ∧ |compStrassenPath n k 1 - y| ≤ ε) :=
  strassen_ellipse_of_functional_st compStrassenPath
    (compressed_strassen_upper_natDensityOne hc0 hc1 hε)
    (fun hg => compressed_strassen_lower_natDensityOne hg hc0 hε)

/-- **Standard Collatz (`C^k`) Exact Two-Time Strassen Ellipse (`2 x^2 + 2 (y - x)^2 ≤ 1`) in Natural Density `1`**. -/
theorem standard_strassen_ellipse_natDensityOne {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 3 / Real.log (4 / 3 : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    HasNatDensityOne (fun n : ℕ =>
      ∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
        ∃ x y : ℝ, InTwoTimeEllipse x y ∧
          |collatzStrassenPath n k (1 / 2 : ℝ) - x| ≤ ε ∧ |collatzStrassenPath n k 1 - y| ≤ ε) ∧
    ∀ {x y : ℝ}, InTwoTimeEllipse x y →
      HasNatDensityOne (fun n : ℕ =>
        ∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
          |collatzStrassenPath n k (1 / 2 : ℝ) - x| ≤ ε ∧ |collatzStrassenPath n k 1 - y| ≤ ε) :=
  strassen_ellipse_of_functional_st collatzStrassenPath
    (standard_strassen_upper_natDensityOne hc0 hc1 hε)
    (fun hg => standard_strassen_lower_natDensityOne hg hc0 hε)

/-- **Combined All-Three-Maps Two-Time Strassen Ellipse (`2 x^2 + 2 (y - x)^2 ≤ 1`) in Natural Density `1`**. -/
theorem collatz_strassen_ellipse_natDensityOne {ε : ℝ} (hε : 0 < ε) :
    (∀ {c : ℝ}, 0 < c → c < 1 / Real.log (4 / 3 : ℝ) →
      HasNatDensityOne (fun n : ℕ =>
        ∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
          ∃ x y : ℝ, InTwoTimeEllipse x y ∧
            |syrStrassenPath n k (1 / 2 : ℝ) - x| ≤ ε ∧ |syrStrassenPath n k 1 - y| ≤ ε) ∧
      ∀ {x y : ℝ}, InTwoTimeEllipse x y →
        HasNatDensityOne (fun n : ℕ =>
          ∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
            |syrStrassenPath n k (1 / 2 : ℝ) - x| ≤ ε ∧ |syrStrassenPath n k 1 - y| ≤ ε)) ∧
    (∀ {c : ℝ}, 0 < c → c < 2 / Real.log (4 / 3 : ℝ) →
      HasNatDensityOne (fun n : ℕ =>
        ∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
          ∃ x y : ℝ, InTwoTimeEllipse x y ∧
            |compStrassenPath n k (1 / 2 : ℝ) - x| ≤ ε ∧ |compStrassenPath n k 1 - y| ≤ ε) ∧
      ∀ {x y : ℝ}, InTwoTimeEllipse x y →
        HasNatDensityOne (fun n : ℕ =>
          ∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
            |compStrassenPath n k (1 / 2 : ℝ) - x| ≤ ε ∧ |compStrassenPath n k 1 - y| ≤ ε)) ∧
    (∀ {c : ℝ}, 0 < c → c < 3 / Real.log (4 / 3 : ℝ) →
      HasNatDensityOne (fun n : ℕ =>
        ∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
          ∃ x y : ℝ, InTwoTimeEllipse x y ∧
            |collatzStrassenPath n k (1 / 2 : ℝ) - x| ≤ ε ∧ |collatzStrassenPath n k 1 - y| ≤ ε) ∧
      ∀ {x y : ℝ}, InTwoTimeEllipse x y →
        HasNatDensityOne (fun n : ℕ =>
          ∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
            |collatzStrassenPath n k (1 / 2 : ℝ) - x| ≤ ε ∧ |collatzStrassenPath n k 1 - y| ≤ ε)) :=
  ⟨fun hc0 hc1 => syracuse_strassen_ellipse_natDensityOne hc0 hc1 hε,
   fun hc0 hc1 => compressed_strassen_ellipse_natDensityOne hc0 hc1 hε,
   fun hc0 hc1 => standard_strassen_ellipse_natDensityOne hc0 hc1 hε⟩

/-- **Master Capstone Theorem (`collatz_strassen_functional_lil_master`)**:
Unconditional **Strassen's (1964) Functional Law of the Iterated Logarithm** for **SSRW** and ALL THREE
Collatz dynamical systems (**Syracuse `S^k`**, **Compressed `T^k`**, **Standard `C^k`**) across the
full `4.82×`-past-Terras horizon on `[1, X]` (`probIcc X → 1`) and in natural density `1`
(`HasNatDensityOne`) on ALL `ℕ`, together with the concrete **Strassen Cesàro Area LIL (`± 1 / √3`)**
and the exact **Two-Time Strassen Ellipse (`2 x^2 + 2 (y - x)^2 ≤ 1`)**! -/
theorem collatz_strassen_functional_lil_master {ε : ℝ} (hε : 0 < ε) :
    -- 1. SSRW Functional Strassen LIL (Upper Cluster Inclusion + Full Cluster-Set Density):
    (∀ {δ : ℝ}, 0 < δ → ∃ M₀ : ℕ, 16 ≤ M₀ ∧ ∀ {H N : ℕ}, M₀ ≤ H → H ≤ N →
      1 - δ ≤ ssrwProb N (fun ω =>
        ∀ k ∈ Finset.Icc H N, ∃ g : ℝ → ℝ, InStrassenBall g ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1, |ssrwStrassenPath (finBitsExtend ω) k t - g t| ≤ ε)) ∧
    (∀ {g : ℝ → ℝ}, InStrassenBall g → ∀ {δ : ℝ}, 0 < δ → ∃ M₀ : ℕ, 16 ≤ M₀ ∧ ∀ {H N : ℕ},
      M₀ ≤ H → 4 * Real.log (H : ℝ) ≤ Real.log (N : ℝ) →
      1 - δ ≤ ssrwProb N (fun ω =>
        ∃ k ∈ Finset.Icc H N, ∀ t ∈ Set.Icc (0 : ℝ) 1, |ssrwStrassenPath (finBitsExtend ω) k t - g t| ≤ ε)) ∧
    -- 2. Syracuse (`S^k`, `0 < c < 1 / log(4/3)`) Functional Strassen LIL (`HasNatDensityOne` & `probIcc X → 1`):
    (∀ {c : ℝ}, 0 < c → c < 1 / Real.log (4 / 3 : ℝ) →
      HasNatDensityOne (fun n : ℕ =>
        ∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
          ∃ g : ℝ → ℝ, InStrassenBall g ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, |syrStrassenPath n k t - g t| ≤ ε) ∧
      (∀ {g : ℝ → ℝ}, InStrassenBall g →
        HasNatDensityOne (fun n : ℕ =>
          ∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
            ∀ t ∈ Set.Icc (0 : ℝ) 1, |syrStrassenPath n k t - g t| ≤ ε)) ∧
      Filter.Tendsto (fun X => probIcc X (fun n =>
        ∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
          ∃ g : ℝ → ℝ, InStrassenBall g ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, |syrStrassenPath n k t - g t| ≤ ε))
        Filter.atTop (nhds 1) ∧
      ∀ {g : ℝ → ℝ}, InStrassenBall g →
        Filter.Tendsto (fun X => probIcc X (fun n =>
          ∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
            ∀ t ∈ Set.Icc (0 : ℝ) 1, |syrStrassenPath n k t - g t| ≤ ε))
          Filter.atTop (nhds 1)) ∧
    -- 3. Compressed Collatz (`T^k`, `0 < c < 2 / log(4/3)`) Functional Strassen LIL (`HasNatDensityOne` & `probIcc X → 1`):
    (∀ {c : ℝ}, 0 < c → c < 2 / Real.log (4 / 3 : ℝ) →
      HasNatDensityOne (fun n : ℕ =>
        ∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
          ∃ g : ℝ → ℝ, InStrassenBall g ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, |compStrassenPath n k t - g t| ≤ ε) ∧
      (∀ {g : ℝ → ℝ}, InStrassenBall g →
        HasNatDensityOne (fun n : ℕ =>
          ∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
            ∀ t ∈ Set.Icc (0 : ℝ) 1, |compStrassenPath n k t - g t| ≤ ε)) ∧
      Filter.Tendsto (fun X => probIcc X (fun n =>
        ∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
          ∃ g : ℝ → ℝ, InStrassenBall g ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, |compStrassenPath n k t - g t| ≤ ε))
        Filter.atTop (nhds 1) ∧
      ∀ {g : ℝ → ℝ}, InStrassenBall g →
        Filter.Tendsto (fun X => probIcc X (fun n =>
          ∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
            ∀ t ∈ Set.Icc (0 : ℝ) 1, |compStrassenPath n k t - g t| ≤ ε))
          Filter.atTop (nhds 1)) ∧
    -- 4. Standard Collatz (`C^k`, `0 < c < 3 / log(4/3)`) Functional Strassen LIL (`HasNatDensityOne` & `probIcc X → 1`):
    (∀ {c : ℝ}, 0 < c → c < 3 / Real.log (4 / 3 : ℝ) →
      HasNatDensityOne (fun n : ℕ =>
        ∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
          ∃ g : ℝ → ℝ, InStrassenBall g ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, |collatzStrassenPath n k t - g t| ≤ ε) ∧
      (∀ {g : ℝ → ℝ}, InStrassenBall g →
        HasNatDensityOne (fun n : ℕ =>
          ∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
            ∀ t ∈ Set.Icc (0 : ℝ) 1, |collatzStrassenPath n k t - g t| ≤ ε)) ∧
      Filter.Tendsto (fun X => probIcc X (fun n =>
        ∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
          ∃ g : ℝ → ℝ, InStrassenBall g ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, |collatzStrassenPath n k t - g t| ≤ ε))
        Filter.atTop (nhds 1) ∧
      ∀ {g : ℝ → ℝ}, InStrassenBall g →
        Filter.Tendsto (fun X => probIcc X (fun n =>
          ∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
            ∀ t ∈ Set.Icc (0 : ℝ) 1, |collatzStrassenPath n k t - g t| ≤ ε))
          Filter.atTop (nhds 1)) ∧
    -- 5. Concrete Strassen Area LIL (`± 1 / √3`) for ALL THREE Collatz maps in `HasNatDensityOne`:
    ((∀ {c : ℝ}, 0 < c → c < 1 / Real.log (4 / 3 : ℝ) →
        HasNatDensityOne (fun n : ℕ =>
          (∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
            |syrCesaroArea n k| ≤ 1 / Real.sqrt 3 + ε) ∧
          (∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
            |syrCesaroArea n k - 1 / Real.sqrt 3| ≤ ε) ∧
          (∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
            |syrCesaroArea n k + 1 / Real.sqrt 3| ≤ ε))) ∧
      (∀ {c : ℝ}, 0 < c → c < 2 / Real.log (4 / 3 : ℝ) →
        HasNatDensityOne (fun n : ℕ =>
          (∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
            |compCesaroArea n k| ≤ 1 / Real.sqrt 3 + ε) ∧
          (∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
            |compCesaroArea n k - 1 / Real.sqrt 3| ≤ ε) ∧
          (∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
            |compCesaroArea n k + 1 / Real.sqrt 3| ≤ ε))) ∧
      (∀ {c : ℝ}, 0 < c → c < 3 / Real.log (4 / 3 : ℝ) →
        HasNatDensityOne (fun n : ℕ =>
          (∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
            |collatzCesaroArea n k| ≤ 1 / Real.sqrt 3 + ε) ∧
          (∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
            |collatzCesaroArea n k - 1 / Real.sqrt 3| ≤ ε) ∧
          (∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
            |collatzCesaroArea n k + 1 / Real.sqrt 3| ≤ ε)))) ∧
    -- 6. Exact Two-Time Strassen Ellipse (`2 x^2 + 2 (y - x)^2 ≤ 1`) for ALL THREE Collatz maps in `HasNatDensityOne`:
    ((∀ {c : ℝ}, 0 < c → c < 1 / Real.log (4 / 3 : ℝ) →
        HasNatDensityOne (fun n : ℕ =>
          ∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
            ∃ x y : ℝ, InTwoTimeEllipse x y ∧
              |syrStrassenPath n k (1 / 2 : ℝ) - x| ≤ ε ∧ |syrStrassenPath n k 1 - y| ≤ ε) ∧
        ∀ {x y : ℝ}, InTwoTimeEllipse x y →
          HasNatDensityOne (fun n : ℕ =>
            ∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
              |syrStrassenPath n k (1 / 2 : ℝ) - x| ≤ ε ∧ |syrStrassenPath n k 1 - y| ≤ ε)) ∧
      (∀ {c : ℝ}, 0 < c → c < 2 / Real.log (4 / 3 : ℝ) →
        HasNatDensityOne (fun n : ℕ =>
          ∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
            ∃ x y : ℝ, InTwoTimeEllipse x y ∧
              |compStrassenPath n k (1 / 2 : ℝ) - x| ≤ ε ∧ |compStrassenPath n k 1 - y| ≤ ε) ∧
        ∀ {x y : ℝ}, InTwoTimeEllipse x y →
          HasNatDensityOne (fun n : ℕ =>
            ∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
              |compStrassenPath n k (1 / 2 : ℝ) - x| ≤ ε ∧ |compStrassenPath n k 1 - y| ≤ ε)) ∧
      (∀ {c : ℝ}, 0 < c → c < 3 / Real.log (4 / 3 : ℝ) →
        HasNatDensityOne (fun n : ℕ =>
          ∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
            ∃ x y : ℝ, InTwoTimeEllipse x y ∧
              |collatzStrassenPath n k (1 / 2 : ℝ) - x| ≤ ε ∧ |collatzStrassenPath n k 1 - y| ≤ ε) ∧
        ∀ {x y : ℝ}, InTwoTimeEllipse x y →
          HasNatDensityOne (fun n : ℕ =>
            ∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
              |collatzStrassenPath n k (1 / 2 : ℝ) - x| ≤ ε ∧ |collatzStrassenPath n k 1 - y| ≤ ε))) := by
  refine ⟨fun hδ => ssrw_strassen_upper hε hδ, fun {_} hg {_} hδ => ssrw_strassen_lower_quant hg hε hδ,
    fun hc0 hc1 => ⟨syracuse_strassen_upper_natDensityOne hc0 hc1 hε,
      fun hg => syracuse_strassen_lower_natDensityOne hg hc0 hc1 hε,
      (syracuse_strassen_Icc hc0 hc1 hε).1, fun hg => (syracuse_strassen_Icc hc0 hc1 hε).2 hg⟩,
    fun hc0 hc1 => ⟨compressed_strassen_upper_natDensityOne hc0 hc1 hε,
      fun hg => compressed_strassen_lower_natDensityOne hg hc0 hε,
      (compressed_strassen_Icc hc0 hc1 hε).1, fun hg => (compressed_strassen_Icc hc0 hc1 hε).2 hg⟩,
    fun hc0 hc1 => ⟨standard_strassen_upper_natDensityOne hc0 hc1 hε,
      fun hg => standard_strassen_lower_natDensityOne hg hc0 hε,
      (standard_strassen_Icc hc0 hc1 hε).1, fun hg => (standard_strassen_Icc hc0 hc1 hε).2 hg⟩,
    collatz_strassen_area_lil_natDensityOne hε,
    collatz_strassen_ellipse_natDensityOne hε⟩

end StrassenCorollariesAndMaster




