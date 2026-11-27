module

public import Collatz.KrasikovTaoDuality
public import Collatz.TaoWeakL2Pushforward

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complete Exact `L^p(ℤ_3)` Regularity Phase-Transition Classification of Tao's Syracuse Measure (`p_c = 2`)

This standalone module proves the complete, 100%-unconditional `L^p(ℤ_3)` regularity trichotomy
of Tao's normalized Syracuse densities `taoDensity k` (`h_k` on `Fin (3 ^ (k - 1))`) across ALL
`p ≥ 1`, together with the general-`λ` supercritical curve `R_λ(p)` for `taoNormDensityLam`,
using strictly standard Lean foundations (`{propext, Classical.choice, Quot.sound}`) and pure
finite-sum elementary analysis:

1. **§1 Subcritical Regime (`1 ≤ p < 2`)**:
   - `taoDensity_L2_poly_bound`: bridges `TaoWeakL2Pushforward.syrMeasure_L2_poly_bound` into
     `taoHaarAvg (fun i => (taoDensity k i) ^ 2) ≤ 396 * (k : ℝ) ^ 4` for all `k ≥ 1`.
   - Pure finite-sum Young, Hölder-interpolation, and Minkowski inequalities.
   - `taoDensity_Lp_cauchy_superpoly`: for every `1 ≤ p < 2` and `B : ℕ`, superpolynomial
     `L^p`-Cauchy convergence `‖h_n - lift h_m‖_{L^p} ≤ C * m^(-B)` (and `p`-th power version).
   - `taoDensity_Lp_uniform_bound`: for every `1 ≤ p < 2`, `∃ C > 0, ∀ k ≥ 1, E[h_k^p] ≤ C`.
2. **§2 Critical Boundary (`p = 2`) — Unconditional `Ω(k)` Divergence (`syrMeasure ∉ L^2(ℤ_3)`)**:
   - `taoCross2` and exact algebraic `L^2` identity `taoDensity_L2_recurrence_exact`:
     `(15 / 16) * (E[h_k^2] - E[h_{k-1}^2]) = (1 / 2) * taoCross2 hk`.
   - `taoCross2_pos_lower`: unconditional positive floor `∃ c₀ > 0, ∀ k ≥ 2, c₀ ≤ taoCross2 hk`
     via `L^{3/2}` uniform bound + Paley–Zygmund + Cauchy–Schwarz `U_0`-recurrence +
     `taoDensity_recurrence`.
   - `taoDensity_L2_linear_lower`, `taoDensity_L2_tendsto_atTop`, and two-sided
     `taoDensity_L2_two_sided_poly` (`1 + c₁ * (k - 1) ≤ E[h_k^2] ≤ 396 * k^4`).
3. **§3 Supercritical Regime (`p > 2`) — Exact Exponential Blowup**:
   - `taoDensity_Lp_exp_blowup`: for every `p > 2` and `k ≥ 1`,
     `(3^(p - 1) / (2^p - 1))^(k - 1) ≤ taoHaarAvg (fun i => (taoDensity k i)^p)` with base `> 1`,
     and `taoDensity_Lp_tendsto_atTop`.
4. **§4 Master `↔` Exact `L^p` Characterization & General-`λ` Supercritical Curve `R_λ(p)`**:
   - `taoDensity_Lp_bounded_iff`: for EVERY `p ≥ 1`,
     `(∃ C : ℝ, ∀ k ≥ 1, taoHaarAvg (fun i => (taoDensity k i)^p) ≤ C) ↔ p < 2`.
   - `taoLpGrowthRate lam p := 3^(p - 1) * (lam - 1)^p / (lam^p - 1)` and
     `taoNormDensityLam_Lp_exp_blowup` for `1 < lam ≤ 2`, `p ≥ 1`, plus exact subcriticality
     `taoLpGrowthRate_two_lt_one` (`1 < lam < 2`) and `taoLpGrowthRate_le_three_halves_lt_one`
     (`1 < lam ≤ 3/2, p > 1`).
-/

@[expose] public section

open scoped BigOperators

/-!
## §0. Finite-Sum Haar-Average, Lift, Branch-Operator, & Elementary `L^p` Inequalities
-/

section ElementaryLpTools

private theorem three_pow_pos_lp (n : ℕ) : 0 < 3 ^ n :=
  Nat.pow_pos (by decide)

private theorem three_pow_real_pos_lp (n : ℕ) : (0 : ℝ) < ((3 ^ n : ℕ) : ℝ) :=
  Nat.cast_pos.mpr (three_pow_pos_lp n)

private theorem taoHaarAvg_nonneg {n : ℕ} {f : Fin (3 ^ n) → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ taoHaarAvg f := by
  unfold taoHaarAvg
  have hpos := three_pow_real_pos_lp n
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun i _ => hf i))

private theorem taoHaarAvg_mono {n : ℕ} {f g : Fin (3 ^ n) → ℝ} (hfg : ∀ i, f i ≤ g i) :
    taoHaarAvg f ≤ taoHaarAvg g := by
  unfold taoHaarAvg
  have hpos := three_pow_real_pos_lp n
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hfg i)) (by positivity)

private theorem taoHaarAvg_add {n : ℕ} (f g : Fin (3 ^ n) → ℝ) :
    taoHaarAvg (fun i => f i + g i) = taoHaarAvg f + taoHaarAvg g := by
  unfold taoHaarAvg
  rw [Finset.sum_add_distrib, mul_add]

private theorem taoHaarAvg_const_mul {n : ℕ} (c : ℝ) (f : Fin (3 ^ n) → ℝ) :
    taoHaarAvg (fun i => c * f i) = c * taoHaarAvg f := by
  unfold taoHaarAvg
  rw [← Finset.mul_sum]
  ring

private theorem taoHaarAvg_const {n : ℕ} (c : ℝ) :
    taoHaarAvg (fun _ : Fin (3 ^ n) => c) = c := by
  unfold taoHaarAvg
  have hne : ((3 ^ n : ℕ) : ℝ) ≠ 0 := ne_of_gt (three_pow_real_pos_lp n)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hne]

private theorem taoHaarAvg_comp_equiv {n : ℕ} (e : Fin (3 ^ n) ≃ Fin (3 ^ n))
    (f : Fin (3 ^ n) → ℝ) :
    taoHaarAvg (fun i => f (e i)) = taoHaarAvg f := by
  unfold taoHaarAvg
  congr 1
  exact Equiv.sum_comp e f

private theorem taoHaarAvg_comp_next4 {k : ℕ} (hk : 1 ≤ k) (f : Fin (3 ^ (k - 1)) → ℝ) :
    taoHaarAvg (fun i => f (taoNext4 k i)) = taoHaarAvg f :=
  taoHaarAvg_comp_equiv (taoNext4Equiv hk) f

/-- Exact Haar-average invariance under `3`-adic lifting `taoLift`. -/
theorem taoHaarAvg_taoLift {m n : ℕ} (hmn : m ≤ n) (f : Fin (3 ^ m) → ℝ) :
    taoHaarAvg (taoLift hmn f) = taoHaarAvg f := by
  have hpow : 3 ^ m * 3 ^ (n - m) = 3 ^ n := by
    rw [← pow_add]; congr 1; omega
  let e : Fin (3 ^ m) × Fin (3 ^ (n - m)) ≃ Fin (3 ^ n) :=
    { toFun := fun p => ⟨p.1.val + p.2.val * 3 ^ m, by
        have h1 := p.1.isLt
        have h2 := p.2.isLt
        have hmul : p.2.val * 3 ^ m + 3 ^ m ≤ 3 ^ (n - m) * 3 ^ m := by
          have : p.2.val + 1 ≤ 3 ^ (n - m) := h2
          nlinarith
        have hpow' : 3 ^ (n - m) * 3 ^ m = 3 ^ n := by rw [mul_comm, hpow]
        omega⟩
      invFun := fun i =>
        (⟨i.val % 3 ^ m, Nat.mod_lt _ (three_pow_pos_lp m)⟩,
         ⟨i.val / 3 ^ m, by
           have hi : i.val < 3 ^ m * 3 ^ (n - m) := hpow.symm ▸ i.isLt
           exact Nat.div_lt_of_lt_mul hi⟩)
      left_inv := fun p => by
        ext
        · dsimp only
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.1.isLt]
        · dsimp only
          rw [Nat.add_mul_div_right _ _ (three_pow_pos_lp m), Nat.div_eq_of_lt p.1.isLt, zero_add]
      right_inv := fun i => by
        ext
        dsimp only
        have := Nat.mod_add_div i.val (3 ^ m)
        linarith }
  unfold taoHaarAvg taoLift
  rw [← Equiv.sum_comp e]
  have hsum :
      (∑ p : Fin (3 ^ m) × Fin (3 ^ (n - m)),
          f ⟨(e p).val % 3 ^ m, Nat.mod_lt _ (three_pow_pos_lp m)⟩) =
        ((3 ^ (n - m) : ℕ) : ℝ) * ∑ r : Fin (3 ^ m), f r := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ r : Fin (3 ^ m),
        (∑ q : Fin (3 ^ (n - m)),
            f ⟨(e (r, q)).val % 3 ^ m, Nat.mod_lt _ (three_pow_pos_lp m)⟩) =
          ((3 ^ (n - m) : ℕ) : ℝ) * f r := by
      intro r
      have hterm : ∀ q : Fin (3 ^ (n - m)),
          f ⟨(e (r, q)).val % 3 ^ m, Nat.mod_lt _ (three_pow_pos_lp m)⟩ = f r := by
        intro q
        congr 1; ext
        change (r.val + q.val * 3 ^ m) % 3 ^ m = r.val
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [hinner, ← Finset.mul_sum]
  rw [hsum]
  have hpowR : ((3 ^ n : ℕ) : ℝ) = ((3 ^ m : ℕ) : ℝ) * ((3 ^ (n - m) : ℕ) : ℝ) := by
    exact_mod_cast hpow.symm
  have h1 : ((3 ^ m : ℕ) : ℝ) ≠ 0 := ne_of_gt (three_pow_real_pos_lp m)
  have h2 : ((3 ^ (n - m) : ℕ) : ℝ) ≠ 0 := ne_of_gt (three_pow_real_pos_lp (n - m))
  rw [hpowR]
  field_simp [h1, h2]

/-- Exact `L^p` Haar-average identity for any weighted branch operator
`i ↦ [i % 3 = 0] c₀ f(r₁ i) + [i % 3 = 2] c₂ f(r₃ i)` on `Fin (3 ^ (k - 1))`. -/
private theorem taoHaarAvg_weightedBranch_rpow {k : ℕ} (hk : 2 ≤ k)
    {c₀ c₂ p : ℝ} (hc₀ : 0 ≤ c₀) (hc₂ : 0 ≤ c₂) (hp : 0 < p)
    {f : Fin (3 ^ (k - 2)) → ℝ} (hf : ∀ r, 0 ≤ f r) :
    taoHaarAvg (fun i : Fin (3 ^ (k - 1)) =>
      ((if i.val % 3 = 0 then c₀ * f ⟨r1 k i.val, r1_lt k i.val⟩ else 0) +
       (if i.val % 3 = 2 then c₂ * f ⟨r3 k i.val, r3_lt k i.val⟩ else 0)) ^ p) =
      ((c₀ ^ p + c₂ ^ p) / 3) * taoHaarAvg (fun r : Fin (3 ^ (k - 2)) => (f r) ^ p) := by
  have hpow : 3 * 3 ^ (k - 2) = 3 ^ (k - 1) := by
    have : (k - 2) + 1 = k - 1 := by omega
    rw [← this, pow_succ']
  let e : Fin (3 ^ (k - 2)) × Fin 3 ≃ Fin (3 ^ (k - 1)) :=
    { toFun := fun q => ⟨3 * q.1.val + q.2.val, by
        have h1 := q.1.isLt; have h2 := q.2.isLt; omega⟩
      invFun := fun i =>
        (⟨i.val / 3, by have hi := i.isLt; omega⟩, ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun q => by
        ext
        · dsimp only; have := q.2.isLt; omega
        · dsimp only; have := q.2.isLt; omega
      right_inv := fun i => by
        ext; dsimp only; omega }
  unfold taoHaarAvg
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hinner : ∀ q : Fin (3 ^ (k - 2)),
      (∑ s : Fin 3,
          ((if (e (q, s)).val % 3 = 0 then c₀ * f ⟨r1 k (e (q, s)).val, r1_lt k _⟩ else 0) +
           (if (e (q, s)).val % 3 = 2 then c₂ * f ⟨r3 k (e (q, s)).val, r3_lt k _⟩ else 0)) ^ p) =
        c₀ ^ p * (f (taoR1Equiv k q)) ^ p + c₂ ^ p * (f (taoR3Equiv k q)) ^ p := by
    intro q
    rw [Fin.sum_univ_three]
    have hm0 : (3 * q.val + 0) % 3 = 0 := by omega
    have hm1 : (3 * q.val + 1) % 3 = 1 := by omega
    have hm2 : (3 * q.val + 2) % 3 = 2 := by omega
    have he0 : (e (q, 0)).val = 3 * q.val + 0 := rfl
    have he1 : (e (q, 1)).val = 3 * q.val + 1 := rfl
    have he2 : (e (q, 2)).val = 3 * q.val + 2 := rfl
    rw [he0, he1, he2, hm0, hm1, hm2]
    have h02 : (0 : ℕ) ≠ 2 := by decide
    have h10 : (1 : ℕ) ≠ 0 := by decide
    have h12 : (1 : ℕ) ≠ 2 := by decide
    have h20 : (2 : ℕ) ≠ 0 := by decide
    simp only [↓reduceIte, h02, h10, h12, h20, add_zero, zero_add]
    rw [Real.zero_rpow (ne_of_gt hp), add_zero]
    rw [Real.mul_rpow hc₀ (hf _), Real.mul_rpow hc₂ (hf _)]
    rfl
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Equiv.sum_comp (taoR1Equiv k) (fun r => (f r) ^ p),
      Equiv.sum_comp (taoR3Equiv k) (fun r => (f r) ^ p)]
  have hpowR : ((3 ^ (k - 1) : ℕ) : ℝ) = 3 * ((3 ^ (k - 2) : ℕ) : ℝ) := by
    exact_mod_cast hpow.symm
  have hne : ((3 ^ (k - 2) : ℕ) : ℝ) ≠ 0 := ne_of_gt (three_pow_real_pos_lp (k - 2))
  rw [hpowR]
  field_simp [hne]

/-- Elementary Young's inequality: `a ^ θ * b ^ (1 - θ) ≤ θ * a + (1 - θ) * b` for `a, b ≥ 0`,
`0 < θ < 1`. Proved in 10 lines from `Real.log_le_sub_one_of_pos`. -/
private theorem young_ineq_lp {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    a ^ θ * b ^ (1 - θ) ≤ θ * a + (1 - θ) * b := by
  by_cases ha0 : a = 0
  · subst ha0
    rw [Real.zero_rpow (ne_of_gt hθ0), zero_mul, mul_zero, zero_add]
    exact mul_nonneg (by linarith) hb
  by_cases hb0 : b = 0
  · subst hb0
    rw [Real.zero_rpow (by linarith), mul_zero, mul_zero, add_zero]
    exact mul_nonneg (le_of_lt hθ0) ha
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  set M := θ * a + (1 - θ) * b
  have hM_pos : 0 < M := by positivity
  have h1 : Real.log (a / M) ≤ a / M - 1 := Real.log_le_sub_one_of_pos (div_pos ha_pos hM_pos)
  have h2 : Real.log (b / M) ≤ b / M - 1 := Real.log_le_sub_one_of_pos (div_pos hb_pos hM_pos)
  have hcomb : θ * Real.log (a / M) + (1 - θ) * Real.log (b / M) ≤ 0 := by
    have hsum : θ * (a / M - 1) + (1 - θ) * (b / M - 1) = (θ * a + (1 - θ) * b) / M - 1 := by
      ring
    have hzero : (θ * a + (1 - θ) * b) / M - 1 = 0 := by
      dsimp only [M]; rw [div_self (ne_of_gt hM_pos), sub_self]
    have hm1 := mul_le_mul_of_nonneg_left h1 (le_of_lt hθ0)
    have hm2 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - θ)
    linarith
  have hexp := Real.exp_le_exp.mpr hcomb
  rw [Real.exp_zero, Real.exp_add, mul_comm θ, mul_comm (1 - θ),
      ← Real.rpow_def_of_pos (div_pos ha_pos hM_pos),
      ← Real.rpow_def_of_pos (div_pos hb_pos hM_pos)] at hexp
  rw [Real.div_rpow ha (le_of_lt hM_pos), Real.div_rpow hb (le_of_lt hM_pos)] at hexp
  have hM_mul : M ^ θ * M ^ (1 - θ) = M := by
    rw [← Real.rpow_add hM_pos]; simp
  have hfrac : a ^ θ / M ^ θ * (b ^ (1 - θ) / M ^ (1 - θ)) = a ^ θ * b ^ (1 - θ) / M := by
    rw [div_mul_div_comm, hM_mul]
  rw [hfrac, div_le_one hM_pos] at hexp
  exact hexp

/-- Strict Young's inequality when `a ≠ b`: `a ^ θ * b ^ (1 - θ) < θ * a + (1 - θ) * b`. -/
private theorem young_ineq_strict_lp {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    a ^ θ * b ^ (1 - θ) < θ * a + (1 - θ) * b := by
  set M := θ * a + (1 - θ) * b
  have hM_pos : 0 < M := by positivity
  have ha_ne : a / M ≠ 1 := by
    intro h
    have hEq : a = M := (div_eq_one_iff_eq (ne_of_gt hM_pos)).mp h
    dsimp only [M] at hEq
    have : (1 - θ) * (a - b) = 0 := by linarith
    have : a - b = 0 := (mul_eq_zero.mp this).resolve_left (by linarith)
    exact hne (by linarith)
  have h1 : Real.log (a / M) < a / M - 1 := Real.log_lt_sub_one_of_pos (div_pos ha hM_pos) ha_ne
  have h2 : Real.log (b / M) ≤ b / M - 1 := Real.log_le_sub_one_of_pos (div_pos hb hM_pos)
  have hcomb : θ * Real.log (a / M) + (1 - θ) * Real.log (b / M) < 0 := by
    have hsum : θ * (a / M - 1) + (1 - θ) * (b / M - 1) = (θ * a + (1 - θ) * b) / M - 1 := by
      ring
    have hzero : (θ * a + (1 - θ) * b) / M - 1 = 0 := by
      dsimp only [M]; rw [div_self (ne_of_gt hM_pos), sub_self]
    have hm1 := mul_lt_mul_of_pos_left h1 hθ0
    have hm2 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - θ)
    linarith
  have hexp := Real.exp_lt_exp.mpr hcomb
  rw [Real.exp_zero, Real.exp_add, mul_comm θ, mul_comm (1 - θ),
      ← Real.rpow_def_of_pos (div_pos ha hM_pos),
      ← Real.rpow_def_of_pos (div_pos hb hM_pos)] at hexp
  rw [Real.div_rpow (le_of_lt ha) (le_of_lt hM_pos),
      Real.div_rpow (le_of_lt hb) (le_of_lt hM_pos)] at hexp
  have hM_mul : M ^ θ * M ^ (1 - θ) = M := by
    rw [← Real.rpow_add hM_pos]; simp
  have hfrac : a ^ θ / M ^ θ * (b ^ (1 - θ) / M ^ (1 - θ)) = a ^ θ * b ^ (1 - θ) / M := by
    rw [div_mul_div_comm, hM_mul]
  rw [hfrac, div_lt_one hM_pos] at hexp
  exact hexp

/-- Finite-sum Hölder inequality on `Fin (3 ^ n)` for any `θ ∈ (0, 1)`:
`avg (u^θ * v^(1 - θ)) ≤ (avg u)^θ * (avg v)^(1 - θ)`. -/
theorem taoHaarAvg_holder {n : ℕ} {u v : Fin (3 ^ n) → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    taoHaarAvg (fun i => (u i) ^ θ * (v i) ^ (1 - θ)) ≤
      (taoHaarAvg u) ^ θ * (taoHaarAvg v) ^ (1 - θ) := by
  set A := taoHaarAvg u
  set B := taoHaarAvg v
  have hA0 : 0 ≤ A := taoHaarAvg_nonneg hu
  have hB0 : 0 ≤ B := taoHaarAvg_nonneg hv
  by_cases hA : A = 0
  · have hu0 : ∀ i, u i = 0 := by
      have hsum0 : ∑ i : Fin (3 ^ n), u i = 0 := by
        unfold A taoHaarAvg at hA
        have hpos := three_pow_real_pos_lp n
        have hne : (1 / ((3 ^ n : ℕ) : ℝ)) ≠ 0 := by positivity
        exact (mul_eq_zero.mp hA).resolve_left hne
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hu j)).mp hsum0 i (Finset.mem_univ i)
    have hlhs : taoHaarAvg (fun i => (u i) ^ θ * (v i) ^ (1 - θ)) = 0 := by
      unfold taoHaarAvg
      simp [hu0, Real.zero_rpow (ne_of_gt hθ0)]
    rw [hlhs, hA, Real.zero_rpow (ne_of_gt hθ0), zero_mul]
  by_cases hB : B = 0
  · have hv0 : ∀ i, v i = 0 := by
      have hsum0 : ∑ i : Fin (3 ^ n), v i = 0 := by
        unfold B taoHaarAvg at hB
        have hpos := three_pow_real_pos_lp n
        have hne : (1 / ((3 ^ n : ℕ) : ℝ)) ≠ 0 := by positivity
        exact (mul_eq_zero.mp hB).resolve_left hne
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hv j)).mp hsum0 i (Finset.mem_univ i)
    have hlhs : taoHaarAvg (fun i => (u i) ^ θ * (v i) ^ (1 - θ)) = 0 := by
      unfold taoHaarAvg
      simp [hv0, Real.zero_rpow (by linarith : 1 - θ ≠ 0)]
    rw [hlhs, hB, Real.zero_rpow (by linarith : 1 - θ ≠ 0), mul_zero]
  have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
  have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB)
  have hpt : ∀ i : Fin (3 ^ n),
      (u i / A) ^ θ * (v i / B) ^ (1 - θ) ≤ θ * (u i / A) + (1 - θ) * (v i / B) :=
    fun i => young_ineq_lp (div_nonneg (hu i) (le_of_lt hApos))
      (div_nonneg (hv i) (le_of_lt hBpos)) hθ0 hθ1
  have havg := taoHaarAvg_mono hpt
  rw [taoHaarAvg_add] at havg
  have h1 : taoHaarAvg (fun i => θ * (u i / A)) = θ := by
    have : (fun i => θ * (u i / A)) = (fun i => (θ / A) * u i) := by funext i; ring
    rw [this, taoHaarAvg_const_mul]
    have hAne : taoHaarAvg u ≠ 0 := ne_of_gt hApos
    dsimp only [A]; field_simp [hAne]
  have h2 : taoHaarAvg (fun i => (1 - θ) * (v i / B)) = 1 - θ := by
    have : (fun i => (1 - θ) * (v i / B)) = (fun i => ((1 - θ) / B) * v i) := by funext i; ring
    rw [this, taoHaarAvg_const_mul]
    have hBne : taoHaarAvg v ≠ 0 := ne_of_gt hBpos
    dsimp only [B]; field_simp [hBne]
  rw [h1, h2] at havg
  have hlhs :
      taoHaarAvg (fun i => (u i / A) ^ θ * (v i / B) ^ (1 - θ)) =
        (A ^ θ * B ^ (1 - θ))⁻¹ * taoHaarAvg (fun i => (u i) ^ θ * (v i) ^ (1 - θ)) := by
    rw [← taoHaarAvg_const_mul]
    congr 1; funext i
    rw [Real.div_rpow (hu i) (le_of_lt hApos), Real.div_rpow (hv i) (le_of_lt hBpos)]
    ring
  rw [hlhs] at havg
  have hAB_pos : 0 < A ^ θ * B ^ (1 - θ) := mul_pos (Real.rpow_pos_of_pos hApos θ)
    (Real.rpow_pos_of_pos hBpos (1 - θ))
  have hmul := mul_le_mul_of_nonneg_left havg (le_of_lt hAB_pos)
  rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hAB_pos), one_mul] at hmul
  linarith

/-- Finite-sum `L^1`–`L^2` Hölder interpolation for `1 < p < 2`:
`taoHaarAvg (|f|^p) ≤ (taoHaarAvg |f|)^(2 - p) * (taoHaarAvg (f^2))^(p - 1)`. -/
theorem taoHaarAvg_rpow_le_L1_L2 {n : ℕ} (f : Fin (3 ^ n) → ℝ) {p : ℝ}
    (hp1 : 1 < p) (hp2 : p < 2) :
    taoHaarAvg (fun i => |f i| ^ p) ≤
      (taoHaarAvg (fun i => |f i|)) ^ (2 - p) *
        (taoHaarAvg (fun i => (f i) ^ 2)) ^ (p - 1) := by
  have hhold := taoHaarAvg_holder (u := fun i => |f i|) (v := fun i => (f i) ^ 2)
    (fun i => abs_nonneg _) (fun i => sq_nonneg _) (by linarith : 0 < 2 - p)
    (by linarith : 2 - p < 1)
  have hexp_eq : 1 - (2 - p) = p - 1 := by ring
  rw [hexp_eq] at hhold
  have hpt : (fun i => |f i| ^ (2 - p) * ((f i) ^ 2) ^ (p - 1)) = (fun i => |f i| ^ p) := by
    funext i
    rw [← sq_abs (f i), ← Real.rpow_natCast |f i| 2, ← Real.rpow_mul (abs_nonneg _)]
    by_cases h0 : |f i| = 0
    · rw [h0, Real.zero_rpow (by linarith : 2 - p ≠ 0), zero_mul,
          Real.zero_rpow (by linarith : p ≠ 0)]
    · rw [← Real.rpow_add (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0))]
      congr 1; push_cast; ring
  rwa [hpt] at hhold

/-- Finite-sum Minkowski triangle inequality on `Fin (3 ^ n)` for all `1 ≤ p`:
`(taoHaarAvg ((f + g)^p))^(1/p) ≤ (taoHaarAvg (f^p))^(1/p) + (taoHaarAvg (g^p))^(1/p)`. -/
theorem taoHaarAvg_minkowski {n : ℕ} {f g : Fin (3 ^ n) → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) {p : ℝ} (hp : 1 ≤ p) :
    (taoHaarAvg (fun i => (f i + g i) ^ p)) ^ (1 / p) ≤
      (taoHaarAvg (fun i => (f i) ^ p)) ^ (1 / p) +
        (taoHaarAvg (fun i => (g i) ^ p)) ^ (1 / p) := by
  have hp_pos : 0 < p := by linarith
  set A := (taoHaarAvg (fun i => (f i) ^ p)) ^ (1 / p)
  set B := (taoHaarAvg (fun i => (g i) ^ p)) ^ (1 / p)
  have hA0 : 0 ≤ A := Real.rpow_nonneg (taoHaarAvg_nonneg (fun i => Real.rpow_nonneg (hf i) p)) _
  have hB0 : 0 ≤ B := Real.rpow_nonneg (taoHaarAvg_nonneg (fun i => Real.rpow_nonneg (hg i) p)) _
  by_cases hA : A = 0
  · have hf0 : ∀ i, f i = 0 := by
      have hAp : taoHaarAvg (fun i => (f i) ^ p) = 0 := by
        have h1 : A ^ p = 0 := by rw [hA, Real.zero_rpow (ne_of_gt hp_pos)]
        dsimp only [A] at h1
        rw [← Real.rpow_mul (taoHaarAvg_nonneg (fun i => Real.rpow_nonneg (hf i) p)),
            one_div_mul_cancel (ne_of_gt hp_pos), Real.rpow_one] at h1
        exact h1
      have hsum0 : ∑ i : Fin (3 ^ n), (f i) ^ p = 0 := by
        unfold taoHaarAvg at hAp
        have hpos := three_pow_real_pos_lp n
        exact (mul_eq_zero.mp hAp).resolve_left (by positivity)
      intro i
      have hi0 : (f i) ^ p = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Real.rpow_nonneg (hf j) p)).mp hsum0 i
          (Finset.mem_univ i)
      by_contra hne
      have hpos : 0 < f i := lt_of_le_of_ne (hf i) (Ne.symm hne)
      exact ne_of_gt (Real.rpow_pos_of_pos hpos p) hi0
    simp only [hf0, zero_add, hA]
    exact le_refl _
  by_cases hB : B = 0
  · have hg0 : ∀ i, g i = 0 := by
      have hBp : taoHaarAvg (fun i => (g i) ^ p) = 0 := by
        have h1 : B ^ p = 0 := by rw [hB, Real.zero_rpow (ne_of_gt hp_pos)]
        dsimp only [B] at h1
        rw [← Real.rpow_mul (taoHaarAvg_nonneg (fun i => Real.rpow_nonneg (hg i) p)),
            one_div_mul_cancel (ne_of_gt hp_pos), Real.rpow_one] at h1
        exact h1
      have hsum0 : ∑ i : Fin (3 ^ n), (g i) ^ p = 0 := by
        unfold taoHaarAvg at hBp
        have hpos := three_pow_real_pos_lp n
        exact (mul_eq_zero.mp hBp).resolve_left (by positivity)
      intro i
      have hi0 : (g i) ^ p = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Real.rpow_nonneg (hg j) p)).mp hsum0 i
          (Finset.mem_univ i)
      by_contra hne
      have hpos : 0 < g i := lt_of_le_of_ne (hg i) (Ne.symm hne)
      exact ne_of_gt (Real.rpow_pos_of_pos hpos p) hi0
    simp only [hg0, add_zero, hB]
    exact le_refl _
  have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
  have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB)
  have hAp : taoHaarAvg (fun i => (f i) ^ p) = A ^ p := by
    dsimp only [A]
    rw [← Real.rpow_mul (taoHaarAvg_nonneg (fun i => Real.rpow_nonneg (hf i) p)),
        one_div_mul_cancel (ne_of_gt hp_pos), Real.rpow_one]
  have hBp : taoHaarAvg (fun i => (g i) ^ p) = B ^ p := by
    dsimp only [B]
    rw [← Real.rpow_mul (taoHaarAvg_nonneg (fun i => Real.rpow_nonneg (hg i) p)),
        one_div_mul_cancel (ne_of_gt hp_pos), Real.rpow_one]
  have hrpow_conv : ∀ {x y t : ℝ}, 0 ≤ x → 0 ≤ y → 0 ≤ t → t ≤ 1 →
      (t * x + (1 - t) * y) ^ p ≤ t * x ^ p + (1 - t) * y ^ p := by
    intro x y t hx hy ht0 ht1
    rcases eq_or_lt_of_le hp with rfl | hp1
    · simp
    · set S := t * x ^ p + (1 - t) * y ^ p
      have hS0 : 0 ≤ S := add_nonneg (mul_nonneg ht0 (Real.rpow_nonneg hx p))
        (mul_nonneg (by linarith) (Real.rpow_nonneg hy p))
      by_cases hS : S = 0
      · have htx0 : t * x ^ p = 0 := by
          have := mul_nonneg ht0 (Real.rpow_nonneg hx p)
          have := mul_nonneg (by linarith : 0 ≤ 1 - t) (Real.rpow_nonneg hy p)
          linarith
        have hty0 : (1 - t) * y ^ p = 0 := by linarith
        have htx : t * x = 0 := by
          rcases mul_eq_zero.mp htx0 with ht | hxp
          · rw [ht, zero_mul]
          · have hx0 : x = 0 := by
              by_contra hne
              exact ne_of_gt (Real.rpow_pos_of_pos (lt_of_le_of_ne hx (Ne.symm hne)) p) hxp
            rw [hx0, mul_zero]
        have hty : (1 - t) * y = 0 := by
          rcases mul_eq_zero.mp hty0 with ht | hyp
          · rw [ht, zero_mul]
          · have hy0 : y = 0 := by
              by_contra hne
              exact ne_of_gt (Real.rpow_pos_of_pos (lt_of_le_of_ne hy (Ne.symm hne)) p) hyp
            rw [hy0, mul_zero]
        rw [htx, hty, add_zero, hS, Real.zero_rpow (ne_of_gt hp_pos)]
      · have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hS)
        have hS1p_pos : 0 < S ^ (1 / p) := Real.rpow_pos_of_pos hSpos _
        have hlin : ∀ u : ℝ, 0 ≤ u → u ≤ (1 / p) * u ^ p + (1 - 1 / p) := by
          intro u hu
          have hy := young_ineq_lp (a := u ^ p) (b := 1) (θ := 1 / p)
            (Real.rpow_nonneg hu p) zero_le_one (by positivity)
            (by rw [div_lt_one hp_pos]; exact hp1)
          rw [← Real.rpow_mul hu, mul_one_div_cancel (ne_of_gt hp_pos), Real.rpow_one,
              Real.one_rpow, mul_one, mul_one] at hy
          exact hy
        have hux := hlin (x / S ^ (1 / p)) (div_nonneg hx (le_of_lt hS1p_pos))
        have huy := hlin (y / S ^ (1 / p)) (div_nonneg hy (le_of_lt hS1p_pos))
        have hSp_eq : (S ^ (1 / p)) ^ p = S := by
          rw [← Real.rpow_mul (le_of_lt hSpos), one_div_mul_cancel (ne_of_gt hp_pos), Real.rpow_one]
        rw [Real.div_rpow hx (le_of_lt hS1p_pos), hSp_eq] at hux
        rw [Real.div_rpow hy (le_of_lt hS1p_pos), hSp_eq] at huy
        have hcomb : (t * x + (1 - t) * y) / S ^ (1 / p) ≤ 1 := by
          have h1 := mul_le_mul_of_nonneg_left hux ht0
          have h2 := mul_le_mul_of_nonneg_left huy (by linarith : 0 ≤ 1 - t)
          have hsum : t * (x / S ^ (1 / p)) + (1 - t) * (y / S ^ (1 / p)) ≤
              (1 / p) * (S / S) + (1 - 1 / p) := by
            have hSdef :
                t * ((1 / p) * (x ^ p / S) + (1 - 1 / p)) +
                  (1 - t) * ((1 / p) * (y ^ p / S) + (1 - 1 / p)) =
                  (1 / p) * (S / S) + (1 - 1 / p) := by
              dsimp only [S]; ring
            linarith
          rw [div_self (ne_of_gt hSpos), mul_one] at hsum
          have hlhs : (t * x + (1 - t) * y) / S ^ (1 / p) =
              t * (x / S ^ (1 / p)) + (1 - t) * (y / S ^ (1 / p)) := by ring
          linarith
        have hleS : t * x + (1 - t) * y ≤ S ^ (1 / p) := by
          have := (div_le_one hS1p_pos).mp hcomb
          exact this
        have hpow := Real.rpow_le_rpow
          (add_nonneg (mul_nonneg ht0 hx) (mul_nonneg (by linarith) hy)) hleS (le_of_lt hp_pos)
        rwa [hSp_eq] at hpow
  set θ := A / (A + B)
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by
    dsimp only [θ]; rw [div_le_one (by linarith)]; linarith
  have hpt : ∀ i : Fin (3 ^ n),
      ((f i + g i) / (A + B)) ^ p ≤ θ * (f i / A) ^ p + (1 - θ) * (g i / B) ^ p := by
    intro i
    have hsplit : (f i + g i) / (A + B) = θ * (f i / A) + (1 - θ) * (g i / B) := by
      dsimp only [θ]; field_simp [ne_of_gt hApos, ne_of_gt hBpos, ne_of_gt (add_pos hApos hBpos)]; ring
    rw [hsplit]
    exact hrpow_conv (div_nonneg (hf i) (le_of_lt hApos))
      (div_nonneg (hg i) (le_of_lt hBpos)) hθ0 hθ1
  have havg := taoHaarAvg_mono hpt
  rw [taoHaarAvg_add, taoHaarAvg_const_mul, taoHaarAvg_const_mul] at havg
  have h1 : taoHaarAvg (fun i => (f i / A) ^ p) = 1 := by
    have heq : (fun i => (f i / A) ^ p) = (fun i => (A ^ p)⁻¹ * (f i) ^ p) := by
      funext i; rw [Real.div_rpow (hf i) (le_of_lt hApos), div_eq_inv_mul]
    rw [heq, taoHaarAvg_const_mul, hAp, inv_mul_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos hApos p))]
  have h2 : taoHaarAvg (fun i => (g i / B) ^ p) = 1 := by
    have heq : (fun i => (g i / B) ^ p) = (fun i => (B ^ p)⁻¹ * (g i) ^ p) := by
      funext i; rw [Real.div_rpow (hg i) (le_of_lt hBpos), div_eq_inv_mul]
    rw [heq, taoHaarAvg_const_mul, hBp, inv_mul_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos hBpos p))]
  rw [h1, h2] at havg
  have hlhs :
      taoHaarAvg (fun i => ((f i + g i) / (A + B)) ^ p) =
        ((A + B) ^ p)⁻¹ * taoHaarAvg (fun i => (f i + g i) ^ p) := by
    rw [← taoHaarAvg_const_mul]
    congr 1; funext i
    rw [Real.div_rpow (add_nonneg (hf i) (hg i)) (by linarith), div_eq_inv_mul]
  rw [hlhs] at havg
  have hABp : 0 < (A + B) ^ p := Real.rpow_pos_of_pos (add_pos hApos hBpos) p
  have hle_p : taoHaarAvg (fun i => (f i + g i) ^ p) ≤ (A + B) ^ p := by
    have hmul := mul_le_mul_of_nonneg_left havg (le_of_lt hABp)
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hABp), one_mul] at hmul
    linarith
  have hrpow := Real.rpow_le_rpow
    (taoHaarAvg_nonneg (fun i => Real.rpow_nonneg (add_nonneg (hf i) (hg i)) p))
    hle_p (by positivity : (0 : ℝ) ≤ 1 / p)
  rwa [← Real.rpow_mul (by linarith : 0 ≤ A + B),
      mul_one_div_cancel (ne_of_gt hp_pos), Real.rpow_one] at hrpow

/-- Elementary superadditivity `(a + b) ^ p ≥ a ^ p + b ^ p` for `a, b ≥ 0` and `p ≥ 1`. -/
private theorem rpow_add_ge_add_rpow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    a ^ p + b ^ p ≤ (a + b) ^ p := by
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0; subst hb0
    simp [Real.zero_rpow (by linarith : p ≠ 0)]
  have hab_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
  have hle1 : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → t ^ p ≤ t := by
    intro t ht0 ht1
    by_cases h0 : t = 0
    · subst h0; rw [Real.zero_rpow (by linarith : p ≠ 0)]
    · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
      calc
        t ^ p ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge htpos ht1 hp
        _ = t := Real.rpow_one t
  have h1 : (a / (a + b)) ^ p ≤ a / (a + b) :=
    hle1 (div_nonneg ha (le_of_lt hab_pos)) ((div_le_one hab_pos).mpr (by linarith))
  have h2 : (b / (a + b)) ^ p ≤ b / (a + b) :=
    hle1 (div_nonneg hb (le_of_lt hab_pos)) ((div_le_one hab_pos).mpr (by linarith))
  have hsum : (a / (a + b)) ^ p + (b / (a + b)) ^ p ≤ 1 := by
    have : a / (a + b) + b / (a + b) = 1 := by
      rw [← add_div, div_self (ne_of_gt hab_pos)]
    linarith
  rw [Real.div_rpow ha (le_of_lt hab_pos), Real.div_rpow hb (le_of_lt hab_pos),
      ← add_div, div_le_one (Real.rpow_pos_of_pos hab_pos p)] at hsum
  exact hsum

end ElementaryLpTools

/-!
## §1. Subcritical Regime (`1 ≤ p < 2`): Uniform `L^p` Boundedness & Superpolynomial `L^p`-Cauchy Convergence
-/

section SubcriticalLp

/-- **Polynomial `L²` Upper Bound for `taoDensity` (`E[h_k^2] ≤ 396 * k^4`)**:
direct bridge from `TaoWeakL2Pushforward.syrMeasure_L2_poly_bound` (`(3/4) * 528 = 396`). -/
theorem taoDensity_L2_poly_bound {k : ℕ} (hk : 1 ≤ k) :
    taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => (taoDensity k i) ^ 2) ≤ 396 * (k : ℝ) ^ 4 := by
  have hpow : 3 * 3 ^ (k - 1) = 3 ^ k := by
    calc
      3 * 3 ^ (k - 1) = 3 ^ ((k - 1) + 1) := (pow_succ' 3 (k - 1)).symm
      _ = 3 ^ k := by congr 1; omega
  let emb : Fin (3 ^ (k - 1)) → ZMod (3 ^ k) := fun i => ((3 * i.val + 2 : ℕ) : ZMod (3 ^ k))
  have hemb_inj : Function.Injective emb := by
    intro i₁ i₂ heq
    have hv := congrArg ZMod.val heq
    dsimp only [emb] at hv
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by have := i₁.isLt; omega),
      Nat.mod_eq_of_lt (by have := i₂.isLt; omega)] at hv
    exact Fin.ext (by omega)
  have hsum_le :
      ∑ i : Fin (3 ^ (k - 1)), (syrMeasure k (emb i)) ^ 2 ≤
        ∑ Z : ZMod (3 ^ k), (syrMeasure k Z) ^ 2 := by
    rw [← Finset.sum_image (f := fun Z : ZMod (3 ^ k) => (syrMeasure k Z) ^ 2)
      (fun a _ b _ h => hemb_inj h)]
    exact Finset.sum_le_univ_sum_of_nonneg (fun Z => sq_nonneg _)
  have hrewrite :
      taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => (taoDensity k i) ^ 2) =
        (3 / 4 : ℝ) * (((3 ^ k : ℕ) : ℝ) * ∑ i : Fin (3 ^ (k - 1)), (syrMeasure k (emb i)) ^ 2) := by
    unfold taoHaarAvg taoDensity
    have hterm : ∀ i : Fin (3 ^ (k - 1)),
        ((3 / 2 : ℝ) * ((3 ^ (k - 1) : ℕ) : ℝ) * syrMeasure k ((3 * i.val + 2 : ℕ) : ZMod (3 ^ k))) ^ 2 =
          ((9 / 4 : ℝ) * ((3 ^ (k - 1) : ℕ) : ℝ) ^ 2) * (syrMeasure k (emb i)) ^ 2 := by
      intro i; dsimp only [emb]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hpowR : ((3 ^ k : ℕ) : ℝ) = 3 * ((3 ^ (k - 1) : ℕ) : ℝ) := by
      exact_mod_cast hpow.symm
    have hne : ((3 ^ (k - 1) : ℕ) : ℝ) ≠ 0 := ne_of_gt (three_pow_real_pos_lp (k - 1))
    rw [hpowR]
    field_simp [hne]
    ring
  rw [hrewrite]
  have hQ := syrMeasure_L2_poly_bound hk
  have h3k_nn : (0 : ℝ) ≤ ((3 ^ k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hle1 : ((3 ^ k : ℕ) : ℝ) * ∑ i : Fin (3 ^ (k - 1)), (syrMeasure k (emb i)) ^ 2 ≤
      528 * (k : ℝ) ^ 4 :=
    le_trans (mul_le_mul_of_nonneg_left hsum_le h3k_nn) hQ
  linarith

/-- Elementary telescoping sum bound: `∑ j ∈ Finset.Ico m n, (j : ℝ)^(-(B + 2 : ℝ)) ≤ m^(-B)`
for all `2 ≤ m ≤ n` and `B : ℕ`. -/
private theorem sum_rpow_neg_add_two_le {B m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    ∑ j ∈ Finset.Ico m n, (j : ℝ) ^ (-((B + 2 : ℕ) : ℝ)) ≤ (m : ℝ) ^ (-(B : ℤ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hterm : ∀ j ∈ Finset.Ico m n,
      (j : ℝ) ^ (-((B + 2 : ℕ) : ℝ)) ≤
        (m : ℝ) ^ (-(B : ℤ)) * (1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ)) := by
    intro j hj
    have hjm : m ≤ j := (Finset.mem_Ico.mp hj).1
    have hj2 : 2 ≤ j := le_trans hm hjm
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    have hj1_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < j - 1 by omega)
    have hsplit : (j : ℝ) ^ (-((B + 2 : ℕ) : ℝ)) =
        (j : ℝ) ^ (-(B : ℤ)) * ((j : ℝ) ^ (2 : ℕ))⁻¹ := by
      have hexp : (-((B + 2 : ℕ) : ℝ)) = (((-(B : ℤ) : ℤ) : ℝ)) + (-2 : ℝ) := by
        push_cast; ring
      rw [hexp, Real.rpow_add hj_pos, Real.rpow_intCast, Real.rpow_neg (le_of_lt hj_pos),
          Real.rpow_two]
    have hB_le : (j : ℝ) ^ (-(B : ℤ)) ≤ (m : ℝ) ^ (-(B : ℤ)) := by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (pow_pos hm_pos B)
        (pow_le_pow_left₀ (le_of_lt hm_pos) (Nat.cast_le.mpr hjm) B)
    have hsq_le : ((j : ℝ) ^ (2 : ℕ))⁻¹ ≤ 1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ) := by
      have hdiff : 1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ) =
          1 / (((j - 1 : ℕ) : ℝ) * (j : ℝ)) := by
        have hsub : (j : ℝ) - ((j - 1 : ℕ) : ℝ) = 1 := by
          have : (j - 1 : ℕ) + 1 = j := by omega
          have hR : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast this
          linarith
        field_simp [ne_of_gt hj1_pos, ne_of_gt hj_pos]
        linarith
      rw [hdiff, one_div]
      apply inv_anti₀ (mul_pos hj1_pos hj_pos)
      have hj1_le : ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (Nat.sub_le j 1)
      nlinarith
    rw [hsplit]
    exact mul_le_mul hB_le hsq_le (by positivity) (by positivity)
  have htele :
      ∑ j ∈ Finset.Ico m n, (1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ)) ≤ 1 := by
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk]
      have hsum_eq :
          ∀ r : ℕ, m ≤ r →
            ∑ j ∈ Finset.Ico m r, (1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ)) =
              1 / ((m - 1 : ℕ) : ℝ) - 1 / ((r - 1 : ℕ) : ℝ) := by
        intro r hmr
        induction r, hmr using Nat.le_induction with
        | base => simp
        | succ s hs ihs =>
          rw [Finset.sum_Ico_succ_top hs, ihs]
          have hs1 : (s - 1 : ℕ) + 1 = s := by omega
          have hs_eq : ((s + 1 - 1 : ℕ) : ℝ) = (s : ℝ) := by
            have : s + 1 - 1 = s := by omega
            rw [this]
          have hs_sub : (s : ℝ) = ((s : ℕ) : ℝ) := rfl
          rw [hs_eq]
          ring
      have hfin := hsum_eq (k + 1) (by omega)
      rw [Finset.sum_Ico_succ_top hk] at hfin
      rw [hfin]
      have hm1_ge1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m - 1 by omega)
      have hinv1 : 1 / ((m - 1 : ℕ) : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hm1_ge1
      have hinv2 : 0 ≤ 1 / ((k + 1 - 1 : ℕ) : ℝ) := by positivity
      linarith
  calc
    ∑ j ∈ Finset.Ico m n, (j : ℝ) ^ (-((B + 2 : ℕ) : ℝ))
        ≤ ∑ j ∈ Finset.Ico m n, (m : ℝ) ^ (-(B : ℤ)) * (1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ)) :=
          Finset.sum_le_sum hterm
    _ = (m : ℝ) ^ (-(B : ℤ)) * ∑ j ∈ Finset.Ico m n, (1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ)) := by
          rw [← Finset.mul_sum]
    _ ≤ (m : ℝ) ^ (-(B : ℤ)) * 1 := mul_le_mul_of_nonneg_left htele (by positivity)
    _ = (m : ℝ) ^ (-(B : ℤ)) := mul_one _

/-- **Theorem 1.1 (Subcritical `1 ≤ p < 2` Superpolynomial `L^p`-Cauchy Convergence)**:
for EVERY `1 ≤ p < 2` and EVERY `B : ℕ`, there exists `C > 0` such that for all `2 ≤ m ≤ n`,
`(taoHaarAvg |h_n - lift h_m|^p)^(1/p) ≤ C * m^(-B)`. -/
theorem taoDensity_Lp_cauchy_superpoly {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 2 ≤ m → ∀ hmn : m ≤ n,
      (taoHaarAvg (fun i : Fin (3 ^ (n - 1)) =>
        |taoDensity n i - taoLift (by omega : m - 1 ≤ n - 1) (taoDensity m) i| ^ p)) ^ (1 / p) ≤
        C * (m : ℝ) ^ (-(B : ℤ)) := by
  have hp_pos : 0 < p := by linarith
  rcases eq_or_lt_of_le hp1 with rfl | hp1_lt
  · -- Case `p = 1`: directly from `taoDensity_l1_cauchy_superpoly`!
    obtain ⟨C, hC, hbd⟩ := taoDensity_l1_cauchy_superpoly B
    refine ⟨C, hC, fun m n hm hmn => ?_⟩
    simp only [Real.rpow_one, div_one]
    have h := hbd m n (by omega) hmn
    have hexp : (-(B : ℝ)) = (((-(B : ℤ) : ℤ) : ℝ)) := by push_cast; rfl
    rw [hexp, Real.rpow_intCast] at h
    exact h
  · -- Case `1 < p < 2`: Hölder interpolation on one-step differences + Minkowski telescoping!
    have h2mp : 0 < 2 - p := by linarith
    obtain ⟨A, hA⟩ := exists_nat_gt ((p * ((B + 2 : ℕ) : ℝ) + 4 * (p - 1)) / (2 - p))
    obtain ⟨C₁, hC₁_pos, hL1⟩ := taoDensity_l1_cauchy_superpoly A
    set C_step : ℝ := (C₁ ^ (2 - p) * (13464 : ℝ) ^ (p - 1)) ^ (1 / p)
    have hC_step_pos : 0 < C_step := by positivity
    -- One-step L^p bound: ‖h_{j+1} - lift h_j‖_{L^p} ≤ C_step * j^(-(B + 2)) for all j ≥ 1.
    have hone_step : ∀ j : ℕ, 1 ≤ j →
        (taoHaarAvg (fun i : Fin (3 ^ j) =>
          |taoDensity (j + 1) i - taoLift (by omega : j - 1 ≤ j) (taoDensity j) i| ^ p)) ^ (1 / p) ≤
          C_step * (j : ℝ) ^ (-((B + 2 : ℕ) : ℝ)) := by
      intro j hj
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
      have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
      let d : Fin (3 ^ j) → ℝ := fun i =>
        taoDensity (j + 1) i - taoLift (by omega : j - 1 ≤ j) (taoDensity j) i
      have hhold := taoHaarAvg_rpow_le_L1_L2 d hp1_lt hp2
      have hd1 : taoHaarAvg (fun i => |d i|) ≤ C₁ * (j : ℝ) ^ (-(A : ℝ)) :=
        hL1 j (j + 1) hj (by omega)
      have hd2 : taoHaarAvg (fun i => (d i) ^ 2) ≤ 13464 * (j : ℝ) ^ 4 := by
        have hsq : ∀ i : Fin (3 ^ j), (d i) ^ 2 ≤
            2 * (taoDensity (j + 1) i) ^ 2 +
              2 * (taoLift (by omega : j - 1 ≤ j) (taoDensity j) i) ^ 2 := by
          intro i
          dsimp only [d]
          nlinarith [sq_nonneg (taoDensity (j + 1) i + taoLift (by omega : j - 1 ≤ j) (taoDensity j) i)]
        have havg := taoHaarAvg_mono hsq
        rw [taoHaarAvg_add, taoHaarAvg_const_mul, taoHaarAvg_const_mul] at havg
        have hlift_sq :
            taoHaarAvg (fun i : Fin (3 ^ j) => (taoLift (by omega : j - 1 ≤ j) (taoDensity j) i) ^ 2) =
              taoHaarAvg (fun r : Fin (3 ^ (j - 1)) => (taoDensity j r) ^ 2) :=
          taoHaarAvg_taoLift (by omega : j - 1 ≤ j) (fun r => (taoDensity j r) ^ 2)
        rw [hlift_sq] at havg
        have hL2a : taoHaarAvg (fun i : Fin (3 ^ j) => (taoDensity (j + 1) i) ^ 2) ≤
            396 * ((j + 1 : ℕ) : ℝ) ^ 4 := taoDensity_L2_poly_bound (k := j + 1) (by omega)
        have hL2b : taoHaarAvg (fun r : Fin (3 ^ (j - 1)) => (taoDensity j r) ^ 2) ≤
            396 * (j : ℝ) ^ 4 := taoDensity_L2_poly_bound hj
        have hj1_le : ((j + 1 : ℕ) : ℝ) ^ 4 ≤ 16 * (j : ℝ) ^ 4 := by
          have : ((j + 1 : ℕ) : ℝ) ≤ 2 * (j : ℝ) := by push_cast; linarith
          calc
            ((j + 1 : ℕ) : ℝ) ^ 4 ≤ (2 * (j : ℝ)) ^ 4 :=
              pow_le_pow_left₀ (by positivity) this 4
            _ = 16 * (j : ℝ) ^ 4 := by ring
        linarith
      have hcomb_p : taoHaarAvg (fun i => |d i| ^ p) ≤
          (C₁ ^ (2 - p) * (13464 : ℝ) ^ (p - 1)) * (j : ℝ) ^ (4 * (p - 1) - (A : ℝ) * (2 - p)) := by
        have h1 := Real.rpow_le_rpow (taoHaarAvg_nonneg (fun _ => abs_nonneg _)) hd1 (le_of_lt h2mp)
        have h2 := Real.rpow_le_rpow (taoHaarAvg_nonneg (fun _ => sq_nonneg _)) hd2
          (by linarith : 0 ≤ p - 1)
        rw [Real.mul_rpow (le_of_lt hC₁_pos) (by positivity),
            ← Real.rpow_mul (le_of_lt hj_pos)] at h1
        rw [Real.mul_rpow (by norm_num) (by positivity),
            ← Real.rpow_natCast (j : ℝ) 4, ← Real.rpow_mul (le_of_lt hj_pos)] at h2
        have hmul := mul_le_mul h1 h2
          (Real.rpow_nonneg (taoHaarAvg_nonneg (fun _ => sq_nonneg _)) _)
          (mul_nonneg (Real.rpow_nonneg (le_of_lt hC₁_pos) _)
            (Real.rpow_nonneg (le_of_lt hj_pos) _))
        have hmerge :
            (C₁ ^ (2 - p) * (j : ℝ) ^ (-(A : ℝ) * (2 - p))) *
              ((13464 : ℝ) ^ (p - 1) * (j : ℝ) ^ (((4 : ℕ) : ℝ) * (p - 1))) =
              (C₁ ^ (2 - p) * (13464 : ℝ) ^ (p - 1)) *
                (j : ℝ) ^ (4 * (p - 1) - (A : ℝ) * (2 - p)) := by
          have hpow : (j : ℝ) ^ (-(A : ℝ) * (2 - p)) * (j : ℝ) ^ (((4 : ℕ) : ℝ) * (p - 1)) =
              (j : ℝ) ^ (4 * (p - 1) - (A : ℝ) * (2 - p)) := by
            rw [← Real.rpow_add hj_pos]; congr 1; push_cast; ring
          calc
            _ = (C₁ ^ (2 - p) * (13464 : ℝ) ^ (p - 1)) *
                  ((j : ℝ) ^ (-(A : ℝ) * (2 - p)) * (j : ℝ) ^ (((4 : ℕ) : ℝ) * (p - 1))) := by ring
            _ = _ := by rw [hpow]
        linarith
      have hrpow := Real.rpow_le_rpow
        (taoHaarAvg_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) p))
        hcomb_p (by positivity : (0 : ℝ) ≤ 1 / p)
      rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (le_of_lt hj_pos)] at hrpow
      have hexp_le : (4 * (p - 1) - (A : ℝ) * (2 - p)) * (1 / p) ≤ -((B + 2 : ℕ) : ℝ) := by
        have hA' : p * ((B + 2 : ℕ) : ℝ) + 4 * (p - 1) < (A : ℝ) * (2 - p) :=
          (div_lt_iff₀ h2mp).mp hA
        rw [mul_one_div, div_le_iff₀ hp_pos]
        linarith
      have hpow_le : (j : ℝ) ^ ((4 * (p - 1) - (A : ℝ) * (2 - p)) * (1 / p)) ≤
          (j : ℝ) ^ (-((B + 2 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hj_ge1 hexp_le
      exact le_trans hrpow (mul_le_mul_of_nonneg_left hpow_le (le_of_lt hC_step_pos))
    -- Minkowski telescoping from `m` to `n`!
    refine ⟨C_step, hC_step_pos, fun m n hm hmn => ?_⟩
    have htele_sum :
        (taoHaarAvg (fun i : Fin (3 ^ (n - 1)) =>
          |taoDensity n i - taoLift (by omega : m - 1 ≤ n - 1) (taoDensity m) i| ^ p)) ^ (1 / p) ≤
          ∑ j ∈ Finset.Ico m n, C_step * (j : ℝ) ^ (-((B + 2 : ℕ) : ℝ)) := by
      induction n, hmn using Nat.le_induction with
      | base =>
        have hzero : ∀ i : Fin (3 ^ (m - 1)),
            |taoDensity m i - taoLift (le_refl (m - 1)) (taoDensity m) i| ^ p = 0 := by
          intro i
          have hlift : taoLift (le_refl (m - 1)) (taoDensity m) i = taoDensity m i := by
            unfold taoLift
            congr 1; ext; exact Nat.mod_eq_of_lt i.isLt
          rw [hlift, sub_self, abs_zero, Real.zero_rpow (ne_of_gt hp_pos)]
        have havg0 : taoHaarAvg (fun i : Fin (3 ^ (m - 1)) =>
            |taoDensity m i - taoLift (le_refl (m - 1)) (taoDensity m) i| ^ p) = 0 := by
          simp [taoHaarAvg, hzero]
        rw [havg0, Real.zero_rpow (by positivity : (1 : ℝ) / p ≠ 0)]
        simp
      | succ k hk ih =>
        rw [Finset.sum_Ico_succ_top hk]
        have hk1 : 1 ≤ k := by omega
        -- Triangle inequality: |h_{k+1} - lift h_m| ≤ |h_{k+1} - lift h_k| + |lift (h_k - lift h_m)|
        let f₁ : Fin (3 ^ k) → ℝ := fun i =>
          |taoDensity (k + 1) i - taoLift (by omega : k - 1 ≤ k) (taoDensity k) i|
        let f₂ : Fin (3 ^ k) → ℝ := fun i =>
          |taoLift (by omega : k - 1 ≤ k) (taoDensity k) i -
            taoLift (by omega : m - 1 ≤ k) (taoDensity m) i|
        have htri : ∀ i : Fin (3 ^ k),
            |taoDensity (k + 1) i - taoLift (by omega : m - 1 ≤ k) (taoDensity m) i| ^ p ≤
              (f₁ i + f₂ i) ^ p := by
          intro i
          apply Real.rpow_le_rpow (abs_nonneg _) _ (le_of_lt hp_pos)
          dsimp only [f₁, f₂]
          have := abs_add_le (taoDensity (k + 1) i - taoLift (by omega : k - 1 ≤ k) (taoDensity k) i)
            (taoLift (by omega : k - 1 ≤ k) (taoDensity k) i -
              taoLift (by omega : m - 1 ≤ k) (taoDensity m) i)
          simpa [sub_add_sub_cancel] using this
        have hstep1 :
            (taoHaarAvg (fun i : Fin (3 ^ k) =>
              |taoDensity (k + 1) i - taoLift (by omega : m - 1 ≤ k) (taoDensity m) i| ^ p)) ^ (1 / p) ≤
              (taoHaarAvg (fun i => (f₁ i) ^ p)) ^ (1 / p) +
                (taoHaarAvg (fun i => (f₂ i) ^ p)) ^ (1 / p) := by
          have hmon := Real.rpow_le_rpow
            (taoHaarAvg_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) p))
            (taoHaarAvg_mono htri) (by positivity : (0 : ℝ) ≤ 1 / p)
          exact le_trans hmon (taoHaarAvg_minkowski (fun _ => abs_nonneg _) (fun _ => abs_nonneg _) hp1)
        have hf₂_eq :
            taoHaarAvg (fun i : Fin (3 ^ k) => (f₂ i) ^ p) =
              taoHaarAvg (fun r : Fin (3 ^ (k - 1)) =>
                |taoDensity k r - taoLift (by omega : m - 1 ≤ k - 1) (taoDensity m) r| ^ p) := by
          have hl : (fun i : Fin (3 ^ k) => (f₂ i) ^ p) =
              taoLift (by omega : k - 1 ≤ k) (fun r : Fin (3 ^ (k - 1)) =>
                |taoDensity k r - taoLift (by omega : m - 1 ≤ k - 1) (taoDensity m) r| ^ p) := by
            funext i
            have hmod :
                taoLift (by omega : m - 1 ≤ k) (taoDensity m) i =
                  taoLift (by omega : m - 1 ≤ k - 1) (taoDensity m)
                    ⟨i.val % 3 ^ (k - 1), Nat.mod_lt _ (three_pow_pos_lp (k - 1))⟩ := by
              unfold taoLift
              congr 1; ext
              exact (Nat.mod_mod_of_dvd i.val (Nat.pow_dvd_pow 3 (by omega : m - 1 ≤ k - 1))).symm
            dsimp only [f₂, taoLift]
            congr 1; congr 1
            have hmod' :
                taoDensity m ⟨i.val % 3 ^ (m - 1), Nat.mod_lt _ (three_pow_pos_lp (m - 1))⟩ =
                  taoDensity m ⟨(i.val % 3 ^ (k - 1)) % 3 ^ (m - 1), Nat.mod_lt _ (three_pow_pos_lp (m - 1))⟩ := hmod
            rw [hmod']
          rw [hl, taoHaarAvg_taoLift]
        have hf₁_bd := hone_step k hk1
        dsimp only [f₁] at hstep1
        rw [hf₂_eq] at hstep1
        calc
          (taoHaarAvg (fun i : Fin (3 ^ k) =>
              |taoDensity (k + 1) i - taoLift (by omega : m - 1 ≤ k) (taoDensity m) i| ^ p)) ^ (1 / p)
              ≤ (taoHaarAvg (fun i : Fin (3 ^ k) =>
                  |taoDensity (k + 1) i - taoLift (by omega : k - 1 ≤ k) (taoDensity k) i| ^ p)) ^ (1 / p) +
                (taoHaarAvg (fun r : Fin (3 ^ (k - 1)) =>
                  |taoDensity k r - taoLift (by omega : m - 1 ≤ k - 1) (taoDensity m) r| ^ p)) ^ (1 / p) :=
                hstep1
          _ ≤ C_step * (k : ℝ) ^ (-((B + 2 : ℕ) : ℝ)) +
                ∑ j ∈ Finset.Ico m k, C_step * (j : ℝ) ^ (-((B + 2 : ℕ) : ℝ)) :=
                add_le_add hf₁_bd ih
          _ = (∑ j ∈ Finset.Ico m k, C_step * (j : ℝ) ^ (-((B + 2 : ℕ) : ℝ))) +
                C_step * (k : ℝ) ^ (-((B + 2 : ℕ) : ℝ)) := add_comm _ _
    calc
      _ ≤ ∑ j ∈ Finset.Ico m n, C_step * (j : ℝ) ^ (-((B + 2 : ℕ) : ℝ)) := htele_sum
      _ = C_step * ∑ j ∈ Finset.Ico m n, (j : ℝ) ^ (-((B + 2 : ℕ) : ℝ)) := by rw [← Finset.mul_sum]
      _ ≤ C_step * (m : ℝ) ^ (-(B : ℤ)) :=
        mul_le_mul_of_nonneg_left (sum_rpow_neg_add_two_le hm hmn) (le_of_lt hC_step_pos)

/-- `p`-th power version of `taoDensity_Lp_cauchy_superpoly`. -/
theorem taoDensity_Lp_cauchy_rpow_superpoly {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 2 ≤ m → ∀ hmn : m ≤ n,
      taoHaarAvg (fun i : Fin (3 ^ (n - 1)) =>
        |taoDensity n i - taoLift (by omega : m - 1 ≤ n - 1) (taoDensity m) i| ^ p) ≤
        C * (m : ℝ) ^ (-(B : ℤ)) := by
  have hp_pos : 0 < p := by linarith
  obtain ⟨C₀, hC₀, hbd⟩ := taoDensity_Lp_cauchy_superpoly hp1 hp2 B
  refine ⟨C₀ ^ p, Real.rpow_pos_of_pos hC₀ p, fun m n hm hmn => ?_⟩
  have h1 := hbd m n hm hmn
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hpow := Real.rpow_le_rpow
    (Real.rpow_nonneg (taoHaarAvg_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) p)) _)
    h1 (le_of_lt hp_pos)
  rw [← Real.rpow_mul (taoHaarAvg_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) p)),
      one_div_mul_cancel (ne_of_gt hp_pos), Real.rpow_one,
      Real.mul_rpow (le_of_lt hC₀) (by positivity)] at hpow
  have hmp : ((m : ℝ) ^ (-(B : ℤ))) ^ p ≤ (m : ℝ) ^ (-(B : ℤ)) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul (le_of_lt hm_pos)]
    apply Real.rpow_le_rpow_of_exponent_le hm_ge1
    have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
    push_cast; nlinarith
  exact le_trans hpow (mul_le_mul_of_nonneg_left hmp (le_of_lt (Real.rpow_pos_of_pos hC₀ p)))

/-- **Theorem 1.2 (Subcritical `1 ≤ p < 2` Uniform `L^p` Boundedness)**:
for EVERY `1 ≤ p < 2`, Tao's Syracuse densities `taoDensity k` are uniformly bounded in `L^p(ℤ_3)`! -/
theorem taoDensity_Lp_uniform_bound {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => (taoDensity k i) ^ p) ≤ C := by
  have hp_pos : 0 < p := by linarith
  obtain ⟨C₀, hC₀, hbd⟩ := taoDensity_Lp_cauchy_superpoly hp1 hp2 0
  set N₂ : ℝ := (taoHaarAvg (fun i : Fin (3 ^ (2 - 1)) => (taoDensity 2 i) ^ p)) ^ (1 / p)
  have hN₂_nn : 0 ≤ N₂ := Real.rpow_nonneg
    (taoHaarAvg_nonneg (fun i => Real.rpow_nonneg (taoDensity_nonneg 2 i) p)) _
  set C := max 1 ((C₀ + N₂) ^ p)
  have hC_pos : 0 < C := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun k hk => ?_⟩
  by_cases hk1 : k = 1
  · subst hk1
    have h1 : taoHaarAvg (fun i : Fin (3 ^ (1 - 1)) => (taoDensity 1 i) ^ p) = 1 := by
      have hpt : (fun i : Fin (3 ^ (1 - 1)) => (taoDensity 1 i) ^ p) = fun _ => 1 := by
        funext i; rw [taoDensity_one i, Real.one_rpow]
      rw [hpt, taoHaarAvg_const]
    rw [h1]
    exact le_max_left _ _
  · have hk2 : 2 ≤ k := by omega
    have hpt : ∀ i : Fin (3 ^ (k - 1)),
        (taoDensity k i) ^ p ≤
          (|taoDensity k i - taoLift (by omega : 2 - 1 ≤ k - 1) (taoDensity 2) i| +
            taoLift (by omega : 2 - 1 ≤ k - 1) (taoDensity 2) i) ^ p := by
      intro i
      apply Real.rpow_le_rpow (taoDensity_nonneg k i) _ (le_of_lt hp_pos)
      have := le_abs_self (taoDensity k i - taoLift (by omega : 2 - 1 ≤ k - 1) (taoDensity 2) i)
      linarith
    have hmink := le_trans
      (Real.rpow_le_rpow (taoHaarAvg_nonneg (fun i => Real.rpow_nonneg (taoDensity_nonneg k i) p))
        (taoHaarAvg_mono hpt) (by positivity : (0 : ℝ) ≤ 1 / p))
      (taoHaarAvg_minkowski
        (f := fun i => |taoDensity k i - taoLift (by omega : 2 - 1 ≤ k - 1) (taoDensity 2) i|)
        (g := taoLift (by omega : 2 - 1 ≤ k - 1) (taoDensity 2))
        (fun _ => abs_nonneg _)
        (fun i => taoDensity_nonneg 2 _) hp1)
    have hlift2 :
        taoHaarAvg (fun i : Fin (3 ^ (k - 1)) =>
          (taoLift (by omega : 2 - 1 ≤ k - 1) (taoDensity 2) i) ^ p) =
          taoHaarAvg (fun r : Fin (3 ^ (2 - 1)) => (taoDensity 2 r) ^ p) :=
      taoHaarAvg_taoLift (by omega : 2 - 1 ≤ k - 1) (fun r => (taoDensity 2 r) ^ p)
    rw [hlift2] at hmink
    have hdiff := hbd 2 k le_rfl hk2
    simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one] at hdiff
    have hnorm_le :
        (taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => (taoDensity k i) ^ p)) ^ (1 / p) ≤ C₀ + N₂ := by
      dsimp only [N₂]; linarith
    have hrpow := Real.rpow_le_rpow
      (Real.rpow_nonneg (taoHaarAvg_nonneg (fun i => Real.rpow_nonneg (taoDensity_nonneg k i) p)) _)
      hnorm_le (le_of_lt hp_pos)
    rw [← Real.rpow_mul (taoHaarAvg_nonneg (fun i => Real.rpow_nonneg (taoDensity_nonneg k i) p)),
        one_div_mul_cancel (ne_of_gt hp_pos), Real.rpow_one] at hrpow
    exact le_trans hrpow (le_max_right _ _)

end SubcriticalLp


/-!
## §2. Critical Regime (`p = 2`): Exact `L²` Recurrence & Unconditional Linear Blowup
-/

section CriticalL2

/-- Helper: Haar average is invariant under index-type casting `Fin (3 ^ a) → Fin (3 ^ b)` when `a = b`. -/
private theorem taoHaarAvg_fin_cast {a b : ℕ} (hab : a = b) (f : Fin (3 ^ b) → ℝ) :
    taoHaarAvg (fun r : Fin (3 ^ a) => f ⟨r.val, hab ▸ r.isLt⟩) = taoHaarAvg f := by
  subst hab
  rfl

/-- Haar average invariance under arbitrary iterates of `taoNext4 k`. -/
theorem taoHaarAvg_comp_taoNext4_iterate {k : ℕ} (hk : 1 ≤ k) (r : ℕ)
    (f : Fin (3 ^ (k - 1)) → ℝ) :
    taoHaarAvg (fun i => f (((taoNext4 k)^[r]) i)) = taoHaarAvg f := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hstep : (fun i => f (((taoNext4 k)^[r + 1]) i)) =
        (fun i => (fun j => f (((taoNext4 k)^[r]) j)) (taoNext4 k i)) := by
      funext i
      rw [Function.iterate_succ_apply]
    rw [hstep, taoHaarAvg_comp_next4 hk (fun j => f (((taoNext4 k)^[r]) j)), ih]

/-- Finite-sum Cauchy–Schwarz / Jensen lower bound: `(taoHaarAvg f)^2 ≤ taoHaarAvg (f^2)`. -/
theorem sq_taoHaarAvg_le {n : ℕ} (f : Fin (3 ^ n) → ℝ) :
    (taoHaarAvg f) ^ 2 ≤ taoHaarAvg (fun i => (f i) ^ 2) := by
  set μ := taoHaarAvg f
  have hnn : 0 ≤ taoHaarAvg (fun i => (f i - μ) ^ 2) :=
    taoHaarAvg_nonneg (fun i => sq_nonneg _)
  have hexp :
      taoHaarAvg (fun i => (f i - μ) ^ 2) =
        taoHaarAvg (fun i => (f i) ^ 2) - μ ^ 2 := by
    have hpt : (fun i => (f i - μ) ^ 2) =
        (fun i => (f i) ^ 2 + ((-2 * μ) * f i + μ ^ 2)) := by
      funext i; ring
    rw [hpt, taoHaarAvg_add, taoHaarAvg_add, taoHaarAvg_const_mul, taoHaarAvg_const]
    dsimp only [μ]
    ring
  linarith

/-- Exact `L²` cross-correlation term
`taoCross2 hk = taoHaarAvg (fun i => h_k(U_0 i) * (B h_{k-1})(i))`
driving the unconditional linear growth of `E[h_k^2]`. -/
noncomputable def taoCross2 {k : ℕ} (hk : 2 ≤ k) : ℝ :=
  taoHaarAvg (fun i : Fin (3 ^ (k - 1)) =>
    taoDensity k (taoNext4 k i) *
      taoBranchOp hk (fun r => taoDensity (k - 1) ⟨r.val, by
        have := r.isLt; rw [show k - 1 - 1 = k - 2 by omega]; exact this⟩) i)

/-- **Theorem 2.1 (Exact Algebraic `L²` Recurrence Identity)**:
for every `k ≥ 2`,
`(15 / 16) * (E[h_k^2] - E[h_{k-1}^2]) = (1 / 2) * taoCross2 hk`. -/
theorem taoDensity_L2_recurrence_exact {k : ℕ} (hk : 2 ≤ k) :
    (15 / 16 : ℝ) *
        (taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => (taoDensity k i) ^ 2) -
          taoHaarAvg (fun r : Fin (3 ^ (k - 1 - 1)) => (taoDensity (k - 1) r) ^ 2)) =
      (1 / 2 : ℝ) * taoCross2 hk := by
  let fprev : Fin (3 ^ (k - 2)) → ℝ := fun r =>
    taoDensity (k - 1) ⟨r.val, by
      have := r.isLt; rw [show k - 1 - 1 = k - 2 by omega]; exact this⟩
  let g : Fin (3 ^ (k - 1)) → ℝ := taoBranchOp hk fprev
  have hsq : ∀ i : Fin (3 ^ (k - 1)),
      (taoDensity k i) ^ 2 =
        (1 / 16 : ℝ) * (taoDensity k (taoNext4 k i)) ^ 2 +
          ((1 / 2 : ℝ) * (taoDensity k (taoNext4 k i) * g i) + (g i) ^ 2) := by
    intro i
    have hrec := taoDensity_recurrence hk i
    change taoDensity k i = (1 / 4 : ℝ) * taoDensity k (taoNext4 k i) + g i at hrec
    rw [hrec]; ring
  have havg :
      taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => (taoDensity k i) ^ 2) =
        (1 / 16 : ℝ) * taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => (taoDensity k (taoNext4 k i)) ^ 2) +
          ((1 / 2 : ℝ) * taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => taoDensity k (taoNext4 k i) * g i) +
            taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => (g i) ^ 2)) := by
    have hfun : (fun i : Fin (3 ^ (k - 1)) => (taoDensity k i) ^ 2) =
        (fun i => (1 / 16 : ℝ) * (taoDensity k (taoNext4 k i)) ^ 2 +
          ((1 / 2 : ℝ) * (taoDensity k (taoNext4 k i) * g i) + (g i) ^ 2)) := funext hsq
    rw [hfun, taoHaarAvg_add, taoHaarAvg_add, taoHaarAvg_const_mul, taoHaarAvg_const_mul]
  have hU :
      taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => (taoDensity k (taoNext4 k i)) ^ 2) =
        taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => (taoDensity k i) ^ 2) :=
    taoHaarAvg_comp_next4 (by omega : 1 ≤ k) (fun i => (taoDensity k i) ^ 2)
  have hg2 :
      taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => (g i) ^ 2) =
        (15 / 16 : ℝ) * taoHaarAvg (fun r : Fin (3 ^ (k - 1 - 1)) => (taoDensity (k - 1) r) ^ 2) := by
    have hbr := taoHaarAvg_weightedBranch_rpow hk
      (c₀ := (3 / 4 : ℝ)) (c₂ := (3 / 2 : ℝ)) (p := 2)
      (by norm_num) (by norm_num) (by norm_num) (f := fprev) (fun r => taoDensity_nonneg (k - 1) _)
    have hcoef : (((3 / 4 : ℝ) ^ (2 : ℝ) + (3 / 2 : ℝ) ^ (2 : ℝ)) / 3) = (15 / 16 : ℝ) := by
      rw [Real.rpow_two, Real.rpow_two]; norm_num
    rw [hcoef] at hbr
    have hcast :
        taoHaarAvg (fun r : Fin (3 ^ (k - 2)) => (fprev r) ^ (2 : ℝ)) =
          taoHaarAvg (fun r : Fin (3 ^ (k - 1 - 1)) => (taoDensity (k - 1) r) ^ 2) := by
      have hsq_eq : (fun r : Fin (3 ^ (k - 2)) => (fprev r) ^ (2 : ℝ)) =
          (fun r : Fin (3 ^ (k - 2)) => (taoDensity (k - 1) ⟨r.val, by
            have := r.isLt; rw [show k - 1 - 1 = k - 2 by omega]; exact this⟩) ^ 2) := by
        funext r; rw [Real.rpow_two]
      rw [hsq_eq]
      exact taoHaarAvg_fin_cast (show k - 2 = k - 1 - 1 by omega)
        (fun r : Fin (3 ^ (k - 1 - 1)) => (taoDensity (k - 1) r) ^ 2)
    have hgl : (fun i : Fin (3 ^ (k - 1)) => (g i) ^ 2) =
        (fun i : Fin (3 ^ (k - 1)) =>
          ((if i.val % 3 = 0 then (3 / 4 : ℝ) * fprev ⟨r1 k i.val, r1_lt k i.val⟩ else 0) +
           (if i.val % 3 = 2 then (3 / 2 : ℝ) * fprev ⟨r3 k i.val, r3_lt k i.val⟩ else 0)) ^ (2 : ℝ)) := by
      funext i; rw [Real.rpow_two]; rfl
    rw [hgl, hbr, hcast]
  have hcross : taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => taoDensity k (taoNext4 k i) * g i) =
      taoCross2 hk := rfl
  rw [hU, hg2, hcross] at havg
  linarith

/-- Pointwise resolvent lower bound along `U_0`-orbits:
`(1 / 4)^t * (B h_{k-1})(U_0^t j) ≤ h_k(j)` for all `k ≥ 2`, `t : ℕ`, `j : Fin (3 ^ (k - 1))`. -/
private theorem taoDensity_ge_quarter_pow_branch {k : ℕ} (hk : 2 ≤ k) (t : ℕ)
    (j : Fin (3 ^ (k - 1))) :
    (1 / 4 : ℝ) ^ t *
      taoBranchOp hk (fun r => taoDensity (k - 1) ⟨r.val, by
        have := r.isLt; rw [show k - 1 - 1 = k - 2 by omega]; exact this⟩)
        (((taoNext4 k)^[t]) j) ≤
      taoDensity k j := by
  let g : Fin (3 ^ (k - 1)) → ℝ := taoBranchOp hk (fun r => taoDensity (k - 1) ⟨r.val, by
    have := r.isLt; rw [show k - 1 - 1 = k - 2 by omega]; exact this⟩)
  have hg_nn : ∀ x : Fin (3 ^ (k - 1)), 0 ≤ g x := by
    intro x
    unfold g taoBranchOp
    apply add_nonneg
    · split_ifs
      · exact mul_nonneg (by norm_num) (taoDensity_nonneg (k - 1) _)
      · exact le_refl 0
    · split_ifs
      · exact mul_nonneg (by norm_num) (taoDensity_nonneg (k - 1) _)
      · exact le_refl 0
  change (1 / 4 : ℝ) ^ t * g (((taoNext4 k)^[t]) j) ≤ taoDensity k j
  induction t generalizing j with
  | zero =>
    simp only [pow_zero, one_mul, Function.iterate_zero, id_eq]
    have hrec := taoDensity_recurrence hk j
    change taoDensity k j = (1 / 4 : ℝ) * taoDensity k (taoNext4 k j) + g j at hrec
    have hnn : 0 ≤ (1 / 4 : ℝ) * taoDensity k (taoNext4 k j) :=
      mul_nonneg (by norm_num) (taoDensity_nonneg k _)
    linarith
  | succ t ih =>
    have hrec := taoDensity_recurrence hk j
    change taoDensity k j = (1 / 4 : ℝ) * taoDensity k (taoNext4 k j) + g j at hrec
    have h1 := ih (taoNext4 k j)
    rw [← Function.iterate_succ_apply (taoNext4 k) t j] at h1
    have h2 : (1 / 4 : ℝ) ^ (t + 1) * g (((taoNext4 k)^[t + 1]) j) =
        (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ t * g (((taoNext4 k)^[t + 1]) j)) := by ring
    have h3 : (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ t * g (((taoNext4 k)^[t + 1]) j)) ≤
        (1 / 4 : ℝ) * taoDensity k (taoNext4 k j) :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    have hgj := hg_nn j
    linarith

/-- **Finite Cauchy–Schwarz `U_0`-Recurrence Lemma**:
if `ind : Fin (3 ^ (k - 1)) → ℝ` takes values in `{0, 1}` with Haar average `≥ c_B > 0`, and
`R ≥ 2` satisfies `2 / c_B ≤ R`, then there exists `1 ≤ d < R` with
`c_B ^ 2 / 2 ≤ taoHaarAvg (fun i => ind i * ind ((U_0^[d]) i))`. -/
private theorem exists_taoNext4_recurrence_corr {k : ℕ} (hk : 1 ≤ k)
    (ind : Fin (3 ^ (k - 1)) → ℝ) (hind01 : ∀ i, ind i = 0 ∨ ind i = 1)
    {c_B : ℝ} (hcB_pos : 0 < c_B) (havg : c_B ≤ taoHaarAvg ind)
    {R : ℕ} (hR2 : 2 ≤ R) (hRcB : 2 / c_B ≤ (R : ℝ)) :
    ∃ d : ℕ, 1 ≤ d ∧ d < R ∧
      c_B ^ 2 / 2 ≤ taoHaarAvg (fun i => ind i * ind (((taoNext4 k)^[d]) i)) := by
  by_contra hnone
  push Not at hnone
  set pS := taoHaarAvg ind
  have hpS_pos : 0 < pS := lt_of_lt_of_le hcB_pos havg
  let W : Fin (3 ^ (k - 1)) → ℝ := fun i =>
    ∑ r ∈ Finset.range R, ind (((taoNext4 k)^[r]) i)
  have hW_avg : taoHaarAvg W = (R : ℝ) * pS := by
    have hsum : ∀ (S : Finset ℕ) (F : ℕ → Fin (3 ^ (k - 1)) → ℝ),
        taoHaarAvg (fun i => ∑ r ∈ S, F r i) = ∑ r ∈ S, taoHaarAvg (F r) := by
      intro S F
      unfold taoHaarAvg
      rw [Finset.sum_comm, Finset.mul_sum]
    rw [hsum (Finset.range R) (fun r i => ind (((taoNext4 k)^[r]) i))]
    have hterm : ∀ r ∈ Finset.range R,
        taoHaarAvg (fun i => ind (((taoNext4 k)^[r]) i)) = pS :=
      fun r _ => taoHaarAvg_comp_taoNext4_iterate hk r ind
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hW_sq_eq :
      taoHaarAvg (fun i => (W i) ^ 2) =
        ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R,
          taoHaarAvg (fun i => ind (((taoNext4 k)^[r]) i) * ind (((taoNext4 k)^[s]) i)) := by
    have hsum_avg : ∀ (S : Finset ℕ) (F : ℕ → Fin (3 ^ (k - 1)) → ℝ),
        taoHaarAvg (fun i => ∑ r ∈ S, F r i) = ∑ r ∈ S, taoHaarAvg (F r) := by
      intro S F; unfold taoHaarAvg; rw [Finset.sum_comm, Finset.mul_sum]
    have hpt : (fun i => (W i) ^ 2) =
        (fun i => ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R,
          ind (((taoNext4 k)^[r]) i) * ind (((taoNext4 k)^[s]) i)) := by
      funext i
      dsimp only [W]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Finset.mul_sum]
    rw [hpt, hsum_avg]
    refine Finset.sum_congr rfl (fun r _ => hsum_avg _ _)
  have hpair_le : ∀ r ∈ Finset.range R, ∀ s ∈ Finset.range R,
      taoHaarAvg (fun i => ind (((taoNext4 k)^[r]) i) * ind (((taoNext4 k)^[s]) i)) ≤
        if r = s then pS else c_B ^ 2 / 2 := by
    intro r hr s hs
    have hrR : r < R := Finset.mem_range.mp hr
    have hsR : s < R := Finset.mem_range.mp hs
    by_cases hrs : r = s
    · subst hrs
      simp only [↓reduceIte]
      have hidem : (fun i => ind (((taoNext4 k)^[r]) i) * ind (((taoNext4 k)^[r]) i)) =
          (fun i => ind (((taoNext4 k)^[r]) i)) := by
        funext i
        rcases hind01 (((taoNext4 k)^[r]) i) with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [hidem, taoHaarAvg_comp_taoNext4_iterate hk r ind]
    · simp only [hrs, ↓reduceIte]
      rcases lt_or_gt_of_ne hrs with hlt | hgt
      · set d := s - r
        have hd1 : 1 ≤ d := by omega
        have hdR : d < R := by omega
        have hsd : r + d = s := by omega
        have hshift :
            (fun i => ind (((taoNext4 k)^[r]) i) * ind (((taoNext4 k)^[s]) i)) =
              (fun i => (fun j => ind j * ind (((taoNext4 k)^[d]) j)) (((taoNext4 k)^[r]) i)) := by
          funext i
          dsimp only
          rw [← hsd, add_comm r d, Function.iterate_add_apply]
        rw [hshift, taoHaarAvg_comp_taoNext4_iterate hk r (fun j => ind j * ind (((taoNext4 k)^[d]) j))]
        exact le_of_lt (hnone d hd1 hdR)
      · set d := r - s
        have hd1 : 1 ≤ d := by omega
        have hdR : d < R := by omega
        have hrd : s + d = r := by omega
        have hshift :
            (fun i => ind (((taoNext4 k)^[r]) i) * ind (((taoNext4 k)^[s]) i)) =
              (fun i => (fun j => ind j * ind (((taoNext4 k)^[d]) j)) (((taoNext4 k)^[s]) i)) := by
          funext i
          dsimp only
          rw [← hrd, add_comm s d, Function.iterate_add_apply, mul_comm]
        rw [hshift, taoHaarAvg_comp_taoNext4_iterate hk s (fun j => ind j * ind (((taoNext4 k)^[d]) j))]
        exact le_of_lt (hnone d hd1 hdR)
  have hW_sq_ub :
      taoHaarAvg (fun i => (W i) ^ 2) ≤
        (R : ℝ) * pS + ((R : ℝ) ^ 2 - (R : ℝ)) * (c_B ^ 2 / 2) := by
    rw [hW_sq_eq]
    have hle := Finset.sum_le_sum (fun r hr => Finset.sum_le_sum (fun s hs => hpair_le r hr s hs))
    have hcalc :
        ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R, (if r = s then pS else c_B ^ 2 / 2) =
          (R : ℝ) * pS + ((R : ℝ) ^ 2 - (R : ℝ)) * (c_B ^ 2 / 2) := by
      have hinner : ∀ r ∈ Finset.range R,
          ∑ s ∈ Finset.range R, (if r = s then pS else c_B ^ 2 / 2) =
            pS + ((R : ℝ) - 1) * (c_B ^ 2 / 2) := by
        intro r hr
        have hsplit : ∀ s ∈ Finset.range R,
            (if r = s then pS else c_B ^ 2 / 2) =
              (c_B ^ 2 / 2) + (if r = s then pS - c_B ^ 2 / 2 else 0) := by
          intro s _; split_ifs <;> ring
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            Finset.sum_ite_eq (Finset.range R) r (fun _ => pS - c_B ^ 2 / 2)]
        simp only [hr, ↓reduceIte]
        ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    linarith
  have hcs := sq_taoHaarAvg_le W
  rw [hW_avg] at hcs
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hRpS_ge2 : 2 ≤ (R : ℝ) * pS := by
    have h2le : 2 ≤ (R : ℝ) * c_B := (div_le_iff₀ hcB_pos).mp hRcB
    exact le_trans h2le (mul_le_mul_of_nonneg_left havg (le_of_lt hR_pos))
  have hRpS_sq_ge : (R : ℝ) * pS + (R : ℝ) ^ 2 * (c_B ^ 2 / 2) ≤ ((R : ℝ) * pS) ^ 2 := by
    have h1 : (R : ℝ) * pS + ((R : ℝ) * pS) ^ 2 / 2 ≤ ((R : ℝ) * pS) ^ 2 := by nlinarith
    have h2 : (R : ℝ) ^ 2 * (c_B ^ 2 / 2) ≤ ((R : ℝ) * pS) ^ 2 / 2 := by
      have hsq : c_B ^ 2 ≤ pS ^ 2 := sq_le_sq' (by linarith) havg
      have hRsq : (0 : ℝ) ≤ (R : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    linarith
  have hR_cB_pos : 0 < (R : ℝ) * (c_B ^ 2 / 2) := by positivity
  linarith

/-- **Theorem 2.2 (Unconditional Uniform Positive Floor for `taoCross2`)**:
there exists `c₀ > 0` such that `c₀ ≤ taoCross2 hk` for ALL `k ≥ 2`.
Proved completely unconditionally via `L^{3/2}` uniform boundedness (§1) → Paley–Zygmund lower
bound on `{B h_{k-1} ≥ 1/4}` → finite Cauchy–Schwarz `U_0`-recurrence → resolvent positivity. -/
theorem taoCross2_pos_lower :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (k : ℕ) (hk : 2 ≤ k), c₀ ≤ taoCross2 hk := by
  -- Step 1: Uniform L^{3/2} bound from §1.
  obtain ⟨M, hM_pos, hM_bd⟩ := taoDensity_Lp_uniform_bound (p := (3 / 2 : ℝ)) (by norm_num) (by norm_num)
  set c_B : ℝ := 1 / (8 * M ^ 2)
  have hcB_pos : 0 < c_B := by positivity
  obtain ⟨R₀, hR₀⟩ := exists_nat_gt (2 / c_B)
  set R : ℕ := max 2 R₀
  have hR2 : 2 ≤ R := le_max_left 2 R₀
  have hRcB : 2 / c_B ≤ (R : ℝ) := le_trans (le_of_lt hR₀) (Nat.cast_le.mpr (le_max_right 2 R₀))
  set c₀ : ℝ := (1 / 4 : ℝ) ^ (R + 2) * (c_B ^ 2 / 2)
  have hc₀_pos : 0 < c₀ := by positivity
  refine ⟨c₀, hc₀_pos, fun k hk => ?_⟩
  let fprev : Fin (3 ^ (k - 2)) → ℝ := fun r =>
    taoDensity (k - 1) ⟨r.val, by
      have := r.isLt; rw [show k - 1 - 1 = k - 2 by omega]; exact this⟩
  let g : Fin (3 ^ (k - 1)) → ℝ := taoBranchOp hk fprev
  have hg_nn : ∀ i : Fin (3 ^ (k - 1)), 0 ≤ g i := by
    intro i; unfold g taoBranchOp
    apply add_nonneg
    · split_ifs
      · exact mul_nonneg (by norm_num) (taoDensity_nonneg (k - 1) _)
      · exact le_refl 0
    · split_ifs
      · exact mul_nonneg (by norm_num) (taoDensity_nonneg (k - 1) _)
      · exact le_refl 0
  -- Step 2: E[g] = 3/4 and E[g^(3/2)] ≤ M.
  have hg_mean : taoHaarAvg g = 3 / 4 := by
    have hbr := taoHaarAvg_weightedBranch_rpow hk
      (c₀ := (3 / 4 : ℝ)) (c₂ := (3 / 2 : ℝ)) (p := 1)
      (by norm_num) (by norm_num) one_pos (f := fprev) (fun r => taoDensity_nonneg (k - 1) _)
    simp only [Real.rpow_one] at hbr
    have hcoef : ((3 / 4 : ℝ) + 3 / 2) / 3 = 3 / 4 := by norm_num
    rw [hcoef] at hbr
    have hcast : taoHaarAvg fprev = taoHaarAvg (taoDensity (k - 1)) :=
      taoHaarAvg_fin_cast (show k - 2 = k - 1 - 1 by omega) (taoDensity (k - 1))
    have hone := taoDensity_avg_eq_one (by omega : 1 ≤ k - 1)
    change taoHaarAvg g = (3 / 4 : ℝ) * taoHaarAvg fprev at hbr
    rw [hbr, hcast, hone, mul_one]
  have hg_L32 : taoHaarAvg (fun i => (g i) ^ (3 / 2 : ℝ)) ≤ M := by
    have hbr := taoHaarAvg_weightedBranch_rpow hk
      (c₀ := (3 / 4 : ℝ)) (c₂ := (3 / 2 : ℝ)) (p := (3 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (f := fprev) (fun r => taoDensity_nonneg (k - 1) _)
    change taoHaarAvg (fun i => (g i) ^ (3 / 2 : ℝ)) =
      (((3 / 4 : ℝ) ^ (3 / 2 : ℝ) + (3 / 2 : ℝ) ^ (3 / 2 : ℝ)) / 3) *
        taoHaarAvg (fun r => (fprev r) ^ (3 / 2 : ℝ)) at hbr
    have h34_le : (3 / 4 : ℝ) ^ (3 / 2 : ℝ) ≤ 1 := by
      have := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 1)
        (by norm_num : (0 : ℝ) ≤ 3 / 2)
      rwa [Real.one_rpow] at this
    have h32_le : (3 / 2 : ℝ) ^ (3 / 2 : ℝ) ≤ 2 := by
      have hsq : ((3 / 2 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2),
            show (3 / 2 : ℝ) * 2 = (3 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_two]
        norm_num
      have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (Real.rpow_nonneg (by norm_num) _) _)
        hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_mul (Real.rpow_nonneg (by norm_num) _),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hroot
      norm_num at hroot
      exact hroot
    have hcoef_le : (((3 / 4 : ℝ) ^ (3 / 2 : ℝ) + (3 / 2 : ℝ) ^ (3 / 2 : ℝ)) / 3) ≤ 1 := by linarith
    have hcast :
        taoHaarAvg (fun r : Fin (3 ^ (k - 2)) => (fprev r) ^ (3 / 2 : ℝ)) =
          taoHaarAvg (fun r : Fin (3 ^ (k - 1 - 1)) => (taoDensity (k - 1) r) ^ (3 / 2 : ℝ)) :=
      taoHaarAvg_fin_cast (show k - 2 = k - 1 - 1 by omega)
        (fun r => (taoDensity (k - 1) r) ^ (3 / 2 : ℝ))
    have hprev_bd := hM_bd (k - 1) (by omega)
    have hnn_f : 0 ≤ taoHaarAvg (fun r => (fprev r) ^ (3 / 2 : ℝ)) :=
      taoHaarAvg_nonneg (fun r => Real.rpow_nonneg (taoDensity_nonneg (k - 1) _) _)
    rw [hbr]
    calc
      (((3 / 4 : ℝ) ^ (3 / 2 : ℝ) + (3 / 2 : ℝ) ^ (3 / 2 : ℝ)) / 3) *
          taoHaarAvg (fun r => (fprev r) ^ (3 / 2 : ℝ))
          ≤ 1 * taoHaarAvg (fun r => (fprev r) ^ (3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right hcoef_le hnn_f
      _ = taoHaarAvg (fun r : Fin (3 ^ (k - 1 - 1)) => (taoDensity (k - 1) r) ^ (3 / 2 : ℝ)) := by
            rw [one_mul, hcast]
      _ ≤ M := hprev_bd
  -- Step 3: Paley–Zygmund lower bound on `S = {i | 1/4 ≤ g i}`.
  let ind : Fin (3 ^ (k - 1)) → ℝ := fun i => if (1 / 4 : ℝ) ≤ g i then 1 else 0
  have hind01 : ∀ i, ind i = 0 ∨ ind i = 1 := by
    intro i; dsimp only [ind]; split_ifs <;> simp
  have hind_nn : ∀ i, 0 ≤ ind i := fun i => by rcases hind01 i with h | h <;> linarith
  have hge_half : (1 / 2 : ℝ) ≤ taoHaarAvg (fun i => g i * ind i) := by
    have hpt : ∀ i : Fin (3 ^ (k - 1)), g i ≤ (1 / 4 : ℝ) + g i * ind i := by
      intro i; dsimp only [ind]; split_ifs with h
      · linarith
      · linarith
    have havg := taoHaarAvg_mono hpt
    rw [taoHaarAvg_add, taoHaarAvg_const, hg_mean] at havg
    linarith
  have hholder := taoHaarAvg_holder
    (u := fun i => (g i) ^ (3 / 2 : ℝ)) (v := ind)
    (fun i => Real.rpow_nonneg (hg_nn i) _) hind_nn
    (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)
  have hprod_eq :
      (fun i : Fin (3 ^ (k - 1)) => ((g i) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) * (ind i) ^ (1 - (2 / 3 : ℝ))) =
        (fun i => g i * ind i) := by
    funext i
    rw [← Real.rpow_mul (hg_nn i), show (3 / 2 : ℝ) * (2 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
    rcases hind01 i with h0 | h1
    · rw [h0, Real.zero_rpow (by norm_num : 1 - (2 / 3 : ℝ) ≠ 0)]
    · rw [h1, Real.one_rpow]
  rw [hprod_eq] at hholder
  have hpS_ge_cB : c_B ≤ taoHaarAvg ind := by
    have hle1 : (1 / 2 : ℝ) ≤ M ^ (2 / 3 : ℝ) * (taoHaarAvg ind) ^ (1 / 3 : ℝ) := by
      have hMpow := Real.rpow_le_rpow
        (taoHaarAvg_nonneg (fun i => Real.rpow_nonneg (hg_nn i) _))
        hg_L32 (by norm_num : (0 : ℝ) ≤ 2 / 3)
      have hmul := mul_le_mul_of_nonneg_right hMpow
        (Real.rpow_nonneg (taoHaarAvg_nonneg hind_nn) (1 / 3 : ℝ))
      have h13 : (1 : ℝ) - 2 / 3 = 1 / 3 := by norm_num
      rw [h13] at hholder
      exact le_trans hge_half (le_trans hholder hmul)
    have hcube := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hle1 (by norm_num : (0 : ℝ) ≤ 3)
    rw [Real.mul_rpow (Real.rpow_nonneg (le_of_lt hM_pos) _)
          (Real.rpow_nonneg (taoHaarAvg_nonneg hind_nn) _),
        ← Real.rpow_mul (le_of_lt hM_pos),
        ← Real.rpow_mul (taoHaarAvg_nonneg hind_nn),
        show (2 / 3 : ℝ) * 3 = (2 : ℕ) by norm_num,
        show (1 / 3 : ℝ) * 3 = 1 by norm_num,
        Real.rpow_natCast, Real.rpow_one] at hcube
    have h18 : (1 / 2 : ℝ) ^ (3 : ℝ) = 1 / 8 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    rw [h18] at hcube
    dsimp only [c_B]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * M ^ 2)]
    linarith
  -- Step 4: Finite Cauchy–Schwarz U_0-recurrence yields `1 ≤ d < R` with E[ind · ind ∘ U_0^d] ≥ c_B^2 / 2.
  obtain ⟨d, hd1, hdR, hcorr⟩ :=
    exists_taoNext4_recurrence_corr (by omega : 1 ≤ k) ind hind01 hcB_pos hpS_ge_cB hR2 hRcB
  -- Step 5: Resolvent positivity turns E[ind · ind ∘ U_0^d] into a lower bound on `taoCross2 hk`!
  have hpt_cross : ∀ i : Fin (3 ^ (k - 1)),
      (1 / 4 : ℝ) ^ (R + 2) * (ind i * ind (((taoNext4 k)^[d]) i)) ≤
        taoDensity k (taoNext4 k i) * g i := by
    intro i
    have hres := taoDensity_ge_quarter_pow_branch hk (d - 1) (taoNext4 k i)
    change (1 / 4 : ℝ) ^ (d - 1) * g (((taoNext4 k)^[d - 1]) (taoNext4 k i)) ≤
      taoDensity k (taoNext4 k i) at hres
    have hiter : ((taoNext4 k)^[d - 1]) (taoNext4 k i) = ((taoNext4 k)^[d]) i := by
      rw [← Function.iterate_succ_apply (taoNext4 k) (d - 1) i, show (d - 1).succ = d by omega]
    rw [hiter] at hres
    have hpow_le : (1 / 4 : ℝ) ^ R ≤ (1 / 4 : ℝ) ^ (d - 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : d - 1 ≤ R)
    have hind_le : ∀ x : Fin (3 ^ (k - 1)), (1 / 4 : ℝ) * ind x ≤ g x := by
      intro x; dsimp only [ind]; split_ifs with h
      · linarith
      · linarith [hg_nn x]
    have h1 : (1 / 4 : ℝ) ^ R * ((1 / 4 : ℝ) * ind (((taoNext4 k)^[d]) i)) ≤
        taoDensity k (taoNext4 k i) := by
      calc
        (1 / 4 : ℝ) ^ R * ((1 / 4 : ℝ) * ind (((taoNext4 k)^[d]) i))
            ≤ (1 / 4 : ℝ) ^ R * g (((taoNext4 k)^[d]) i) :=
              mul_le_mul_of_nonneg_left (hind_le _) (by positivity)
        _ ≤ (1 / 4 : ℝ) ^ (d - 1) * g (((taoNext4 k)^[d]) i) :=
              mul_le_mul_of_nonneg_right hpow_le (hg_nn _)
        _ ≤ taoDensity k (taoNext4 k i) := hres
    have h2 : (1 / 4 : ℝ) * ind i ≤ g i := hind_le i
    have hmul := mul_le_mul h1 h2
      (mul_nonneg (by norm_num) (hind_nn i))
      (taoDensity_nonneg k (taoNext4 k i))
    have hring :
        (1 / 4 : ℝ) ^ (R + 2) * (ind i * ind (((taoNext4 k)^[d]) i)) =
          ((1 / 4 : ℝ) ^ R * ((1 / 4 : ℝ) * ind (((taoNext4 k)^[d]) i))) * ((1 / 4 : ℝ) * ind i) := by
      ring
    linarith
  have havg_cross := taoHaarAvg_mono hpt_cross
  rw [taoHaarAvg_const_mul] at havg_cross
  have hfin : c₀ ≤ (1 / 4 : ℝ) ^ (R + 2) *
      taoHaarAvg (fun i => ind i * ind (((taoNext4 k)^[d]) i)) :=
    mul_le_mul_of_nonneg_left hcorr (by positivity)
  exact le_trans hfin havg_cross

/-- **Theorem 2.3 (Unconditional Linear `L²` Lower Bound)**:
there exists `c₁ > 0` such that `1 + c₁ * (k - 1) ≤ E[h_k^2]` for all `k ≥ 1`. -/
theorem taoDensity_L2_linear_lower :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ k : ℕ, 1 ≤ k →
      1 + c₁ * ((k - 1 : ℕ) : ℝ) ≤
        taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => (taoDensity k i) ^ 2) := by
  obtain ⟨c₀, hc₀_pos, hcross⟩ := taoCross2_pos_lower
  refine ⟨(8 / 15 : ℝ) * c₀, by positivity, fun k hk => ?_⟩
  induction k, hk using Nat.le_induction with
  | base =>
    have h1 : taoHaarAvg (fun i : Fin (3 ^ (1 - 1)) => (taoDensity 1 i) ^ 2) = 1 := by
      have hpt : (fun i : Fin (3 ^ (1 - 1)) => (taoDensity 1 i) ^ 2) = fun _ => 1 := by
        funext i; rw [taoDensity_one i]; norm_num
      rw [hpt, taoHaarAvg_const]
    rw [h1]; norm_num
  | succ m hm ih =>
    have hrec := taoDensity_L2_recurrence_exact (k := m + 1) (by omega)
    have hc := hcross (m + 1) (by omega)
    have hstep :
        taoHaarAvg (fun r : Fin (3 ^ (m - 1)) => (taoDensity m r) ^ 2) + (8 / 15 : ℝ) * c₀ ≤
          taoHaarAvg (fun i : Fin (3 ^ m) => (taoDensity (m + 1) i) ^ 2) := by
      have hrec' :
          (15 / 16 : ℝ) *
            (taoHaarAvg (fun i : Fin (3 ^ m) => (taoDensity (m + 1) i) ^ 2) -
              taoHaarAvg (fun r : Fin (3 ^ (m - 1)) => (taoDensity m r) ^ 2)) =
            (1 / 2 : ℝ) * taoCross2 (by omega : 2 ≤ m + 1) := hrec
      linarith
    have hcast : ((m + 1 - 1 : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
      have : m + 1 - 1 = (m - 1) + 1 := by omega
      exact_mod_cast this
    rw [hcast]
    have hgoal :
        1 + (8 / 15 : ℝ) * c₀ * (((m - 1 : ℕ) : ℝ) + 1) ≤
          taoHaarAvg (fun i : Fin (3 ^ m) => (taoDensity (m + 1) i) ^ 2) := by
      linarith
    exact hgoal

/-- **Theorem 2.4 (Unconditional `L²` Divergence)**:
`taoHaarAvg (fun i => (taoDensity k i)^2) → +∞` as `k → ∞` (unconditionally disproving `h_∞ ∈ L²(ℤ_3)`). -/
theorem taoDensity_L2_tendsto_atTop :
    Filter.Tendsto
      (fun k : ℕ => taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => (taoDensity k i) ^ 2))
      Filter.atTop Filter.atTop := by
  obtain ⟨c₁, hc₁_pos, hlb⟩ := taoDensity_L2_linear_lower
  rw [Filter.tendsto_atTop_atTop]
  intro B
  obtain ⟨N, hN⟩ := exists_nat_gt ((B - 1) / c₁)
  refine ⟨N + 1, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := by omega
  have h1 := hlb k hk1
  have hNk : (N : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show N ≤ k - 1 by omega)
  have hB : B < 1 + c₁ * (N : ℝ) := by
    have := (div_lt_iff₀ hc₁_pos).mp hN
    linarith
  have hmul : c₁ * (N : ℝ) ≤ c₁ * ((k - 1 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hNk (le_of_lt hc₁_pos)
  linarith

/-- **Theorem 2.5 (Unconditional Two-Sided Polynomial Growth at the Critical Exponent `p = 2`)**:
`1 + c₁ * (k - 1) ≤ E[h_k^2] ≤ 396 * k^4` for all `k ≥ 1`. -/
theorem taoDensity_L2_two_sided_poly :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ k : ℕ, 1 ≤ k →
      1 + c₁ * ((k - 1 : ℕ) : ℝ) ≤
        taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => (taoDensity k i) ^ 2) ∧
      taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => (taoDensity k i) ^ 2) ≤
        396 * (k : ℝ) ^ 4 := by
  obtain ⟨c₁, hc₁_pos, hlb⟩ := taoDensity_L2_linear_lower
  exact ⟨c₁, hc₁_pos, fun k hk => ⟨hlb k hk, taoDensity_L2_poly_bound hk⟩⟩

end CriticalL2


/-!
## §3. Supercritical Regime (`p > 2`) & General-`λ` Supercritical Growth Rate `R_λ(p)`
-/

section SupercriticalAndGeneralLam

/-- Exact supercritical `L^p` growth rate for the normalized `λ`-deformed Syracuse density:
`R_λ(p) = 3^(p - 1) * (λ - 1)^p / (λ^p - 1)`.
At `λ = 2`, `R_2(p) = 3^(p - 1) / (2^p - 1)` satisfies `R_2(1) = R_2(2) = 1`, `R_2(p) < 1` for
`1 < p < 2`, and `R_2(p) > 1` for all `p > 2`. -/
noncomputable def taoLpGrowthRate (lam p : ℝ) : ℝ :=
  (3 : ℝ) ^ (p - 1) * (lam - 1) ^ p / (lam ^ p - 1)

/-- Strict Young's inequality: `x ^ t < t * x + (1 - t)` for `x > 0`, `x ≠ 1`, `0 < t < 1`. -/
private theorem strict_young_one_lp {x t : ℝ} (hx_pos : 0 < x) (hx_ne1 : x ≠ 1)
    (ht0 : 0 < t) (ht1 : t < 1) :
    x ^ t < t * x + (1 - t) := by
  set M := t * x + (1 - t)
  have hM_pos : 0 < M := by
    have : 0 < t * x := mul_pos ht0 hx_pos
    linarith
  have hxM_ne1 : x / M ≠ 1 := by
    intro heq
    have hxM : x = M := (div_eq_one_iff_eq (ne_of_gt hM_pos)).mp heq
    have hdiff : (1 - t) * (x - 1) = 0 := by dsimp only [M] at hxM; linarith
    rcases mul_eq_zero.mp hdiff with h1t | hx1
    · linarith
    · exact hx_ne1 (by linarith)
  have hlog1 : Real.log (x / M) < x / M - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos hx_pos hM_pos) hxM_ne1
  have hlog2 : Real.log (1 / M) ≤ 1 / M - 1 :=
    Real.log_le_sub_one_of_pos (div_pos one_pos hM_pos)
  have hcomb : t * Real.log (x / M) + (1 - t) * Real.log (1 / M) < 0 := by
    have h1 := mul_lt_mul_of_pos_left hlog1 ht0
    have h2 := mul_le_mul_of_nonneg_left hlog2 (by linarith : 0 ≤ 1 - t)
    have hsum_eq : t * (x / M - 1) + (1 - t) * (1 / M - 1) = M / M - 1 := by
      dsimp only [M]; ring
    rw [div_self (ne_of_gt hM_pos), sub_self] at hsum_eq
    linarith
  have hlog_lhs : Real.log (x ^ t / M) = t * Real.log (x / M) + (1 - t) * Real.log (1 / M) := by
    rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hx_pos t)) (ne_of_gt hM_pos),
        Real.log_rpow hx_pos,
        Real.log_div (ne_of_gt hx_pos) (ne_of_gt hM_pos),
        Real.log_div one_ne_zero (ne_of_gt hM_pos), Real.log_one, zero_sub]
    ring
  rw [← hlog_lhs] at hcomb
  have hexp := Real.exp_lt_exp.mpr hcomb
  rw [Real.exp_log (div_pos (Real.rpow_pos_of_pos hx_pos t) hM_pos), Real.exp_zero] at hexp
  exact (div_lt_one hM_pos).mp hexp

/-- Formula specialization at `λ = 2`: `taoLpGrowthRate 2 p = 3^(p - 1) / (2^p - 1)`. -/
theorem taoLpGrowthRate_two_eq (p : ℝ) :
    taoLpGrowthRate 2 p = (3 : ℝ) ^ (p - 1) / ((2 : ℝ) ^ p - 1) := by
  unfold taoLpGrowthRate
  norm_num

/-- Boundary value `R_2(1) = 1`. -/
theorem taoLpGrowthRate_two_at_one : taoLpGrowthRate 2 1 = 1 := by
  rw [taoLpGrowthRate_two_eq]
  norm_num

/-- Boundary value `R_2(2) = 1`. -/
theorem taoLpGrowthRate_two_at_two : taoLpGrowthRate 2 2 = 1 := by
  rw [taoLpGrowthRate_two_eq]
  norm_num

/-- **Supercritical Base `> 1`**: for every `p > 2`, `1 < taoLpGrowthRate 2 p`
(equivalently `2^p - 1 < 3^(p - 1)`). Zero-calculus proof via `2^4 < 3^3` and Young's inequality! -/
theorem one_lt_taoLpGrowthRate_two_of_gt_two {p : ℝ} (hp : 2 < p) :
    1 < taoLpGrowthRate 2 p := by
  rw [taoLpGrowthRate_two_eq]
  have hden_pos : 0 < (2 : ℝ) ^ p - 1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) (by linarith)
    linarith
  rw [one_lt_div hden_pos]
  set δ := p - 2
  have hδ_pos : 0 < δ := by linarith
  -- Since 2^4 = 16 < 27 = 3^3, 2 < 3^(3/4), so 2^δ < (3^δ)^(3/4) ≤ (3/4) * 3^δ + 1/4.
  have h2_lt : (2 : ℝ) < (3 : ℝ) ^ (3 / 4 : ℝ) := by
    have hpow4 : (2 : ℝ) ^ (4 : ℝ) < ((3 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
          show (3 / 4 : ℝ) * 4 = ((3 : ℕ) : ℝ) by norm_num,
          show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, Real.rpow_natCast]
      norm_num
    have hroot := Real.rpow_lt_rpow (Real.rpow_nonneg (by norm_num) _) hpow4
      (by norm_num : (0 : ℝ) < 1 / 4)
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_mul (Real.rpow_nonneg (by norm_num) _)] at hroot
    norm_num at hroot
    exact hroot
  have h2δ_lt : (2 : ℝ) ^ δ < ((3 : ℝ) ^ δ) ^ (3 / 4 : ℝ) := by
    have h := Real.rpow_lt_rpow (by norm_num) h2_lt hδ_pos
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)] at h
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), mul_comm δ (3 / 4 : ℝ)]
    exact h
  have hyoung := young_ineq_lp (a := (3 : ℝ) ^ δ) (b := 1) (θ := 3 / 4)
    (Real.rpow_nonneg (by norm_num) _) zero_le_one (by norm_num) (by norm_num)
  rw [Real.one_rpow, mul_one, mul_one] at hyoung
  have h4 : 4 * (2 : ℝ) ^ δ < 3 * (3 : ℝ) ^ δ + 1 := by linarith
  have h2p : 4 * (2 : ℝ) ^ δ = (2 : ℝ) ^ p := by
    calc
      4 * (2 : ℝ) ^ δ = (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ δ := by
        rw [Real.rpow_two]; norm_num
      _ = (2 : ℝ) ^ (2 + δ) := (Real.rpow_add (by norm_num) 2 δ).symm
      _ = (2 : ℝ) ^ p := by congr 1; dsimp only [δ]; ring
  have h3p : 3 * (3 : ℝ) ^ δ = (3 : ℝ) ^ (p - 1) := by
    calc
      3 * (3 : ℝ) ^ δ = (3 : ℝ) ^ (1 : ℝ) * (3 : ℝ) ^ δ := by rw [Real.rpow_one]
      _ = (3 : ℝ) ^ (1 + δ) := (Real.rpow_add (by norm_num) 1 δ).symm
      _ = (3 : ℝ) ^ (p - 1) := by congr 1; dsimp only [δ]; ring
  linarith

/-- **Subcritical Base `< 1`**: for every `1 < p < 2`, `taoLpGrowthRate 2 p < 1`
(confirming that the one-step superadditive lower bound cannot force blowup below `p_c = 2`). -/
theorem taoLpGrowthRate_two_lt_one_of_lt_two {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    taoLpGrowthRate 2 p < 1 := by
  rw [taoLpGrowthRate_two_eq]
  have hden_pos : 0 < (2 : ℝ) ^ p - 1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) (by linarith)
    linarith
  rw [div_lt_one hden_pos]
  set t := p - 1
  have ht0 : 0 < t := by linarith
  have ht1 : t < 1 := by linarith
  have h1 := strict_young_one_lp (x := 3 / 2) (by norm_num) (by norm_num) ht0 ht1
  have h2 := strict_young_one_lp (x := 1 / 2) (by norm_num) (by norm_num) ht0 ht1
  have hsum : (3 / 2 : ℝ) ^ t + (1 / 2 : ℝ) ^ t < 2 := by linarith
  have h2t_pos : 0 < (2 : ℝ) ^ t := Real.rpow_pos_of_pos (by norm_num) t
  have hmul := mul_lt_mul_of_pos_right hsum h2t_pos
  rw [add_mul, ← Real.mul_rpow (by norm_num) (by norm_num),
      ← Real.mul_rpow (by norm_num) (by norm_num)] at hmul
  have h32 : (3 / 2 : ℝ) * 2 = 3 := by norm_num
  have h12 : (1 / 2 : ℝ) * 2 = 1 := by norm_num
  rw [h32, h12, Real.one_rpow] at hmul
  have h2p : 2 * (2 : ℝ) ^ t = (2 : ℝ) ^ p := by
    calc
      2 * (2 : ℝ) ^ t = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ t := by rw [Real.rpow_one]
      _ = (2 : ℝ) ^ (1 + t) := (Real.rpow_add (by norm_num) 1 t).symm
      _ = (2 : ℝ) ^ p := by congr 1; dsimp only [t]; ring
  linarith

/-- Exact normalized recurrence for `taoNormDensityLam lam k` (`1 < lam`, `2 ≤ k`):
`h̃_k(i) = λ^(-2) * h̃_k(U_0 i) + [i%3=0] (3(λ-1)/λ^2) h̃_{k-1}(r_1 i) + [i%3=2] (3(λ-1)/λ) h̃_{k-1}(r_3 i)`. -/
theorem taoNormDensityLam_recurrence {lam : ℝ} (hlam : 1 < lam) {k : ℕ} (hk : 2 ≤ k)
    (i : Fin (3 ^ (k - 1))) :
    taoNormDensityLam lam k i =
      lam ^ (-2 : ℝ) * taoNormDensityLam lam k (taoNext4 k i) +
        ((if i.val % 3 = 0 then
            (3 * (lam - 1) / lam ^ 2) *
              taoNormDensityLam lam (k - 1) ⟨r1 k i.val, by
                have := r1_lt k i.val; rw [show k - 1 - 1 = k - 2 by omega]; exact this⟩
          else 0) +
         (if i.val % 3 = 2 then
            (3 * (lam - 1) / lam) *
              taoNormDensityLam lam (k - 1) ⟨r3 k i.val, by
                have := r3_lt k i.val; rw [show k - 1 - 1 = k - 2 by omega]; exact this⟩
          else 0)) := by
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
  have hfac_pos : 0 < taoHaarFactor lam := by
    unfold taoHaarFactor
    exact div_pos (Real.rpow_pos_of_pos hlam_pos _) (by linarith)
  have hfac_ne : taoHaarFactor lam ≠ 0 := ne_of_gt hfac_pos
  have hpow_fac : (taoHaarFactor lam) ^ (k - 1) =
      taoHaarFactor lam * (taoHaarFactor lam) ^ (k - 1 - 1) := by
    calc
      (taoHaarFactor lam) ^ (k - 1) = (taoHaarFactor lam) ^ ((k - 1 - 1) + 1) := by
        congr 1; omega
      _ = taoHaarFactor lam * (taoHaarFactor lam) ^ (k - 1 - 1) := pow_succ' _ _
  have hc0 :
      lam ^ (Real.log 3 / Real.log 2 - 2) / taoHaarFactor lam = 3 * (lam - 1) / lam ^ 2 := by
    unfold taoHaarFactor
    rw [Real.rpow_sub hlam_pos, Real.rpow_two]
    have hlog_ne : lam ^ (Real.log 3 / Real.log 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hlam_pos _)
    have h3l_ne : 3 * (lam - 1) ≠ 0 := by linarith
    field_simp [hlog_ne, h3l_ne, hlam_ne]
  have hc2 :
      lam ^ (Real.log 3 / Real.log 2 - 1) / taoHaarFactor lam = 3 * (lam - 1) / lam := by
    unfold taoHaarFactor
    rw [Real.rpow_sub hlam_pos, Real.rpow_one]
    have hlog_ne : lam ^ (Real.log 3 / Real.log 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hlam_pos _)
    have h3l_ne : 3 * (lam - 1) ≠ 0 := by linarith
    field_simp [hlog_ne, h3l_ne, hlam_ne]
  unfold taoNormDensityLam
  rw [taoDensityLam_recurrence hlam hk i]
  unfold taoBranchOpLam
  rw [add_div, add_div, mul_div_assoc]
  congr 1
  congr 1
  · split_ifs
    · rw [hpow_fac, ← div_div, mul_div_assoc, mul_div_left_comm, hc0]
      dsimp only; ring
    · simp
  · split_ifs
    · rw [hpow_fac, ← div_div, mul_div_assoc, mul_div_left_comm, hc2]
      dsimp only; ring
    · simp

/-- **Theorem 3.1 (Universal General-`λ` Supercritical `L^p` Exponential Lower Bound)**:
for ALL `1 < lam`, ALL `1 ≤ p`, and ALL `k ≥ 1`,
`(taoLpGrowthRate lam p) ^ (k - 1) ≤ taoHaarAvg (fun i => (taoNormDensityLam lam k i) ^ p)`. -/
theorem taoNormDensityLam_Lp_exp_blowup {lam p : ℝ} (hlam : 1 < lam) (hp : 1 ≤ p)
    {k : ℕ} (hk : 1 ≤ k) :
    (taoLpGrowthRate lam p) ^ (k - 1) ≤
      taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => (taoNormDensityLam lam k i) ^ p) := by
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam
  have hp_pos : 0 < p := by linarith
  have hR_pos : 0 < taoLpGrowthRate lam p := by
    unfold taoLpGrowthRate
    have hnum : 0 < (3 : ℝ) ^ (p - 1) * (lam - 1) ^ p :=
      mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by linarith) _)
    have hden : 0 < lam ^ p - 1 := by
      have := Real.one_lt_rpow hlam hp_pos
      linarith
    exact div_pos hnum hden
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, pow_zero]
    have h1 : taoHaarAvg (fun i : Fin (3 ^ 0) => (taoNormDensityLam lam 1 i) ^ p) = 1 := by
      have hpt : (fun i : Fin (3 ^ 0) => (taoNormDensityLam lam 1 i) ^ p) = fun _ => 1 := by
        funext i
        unfold taoNormDensityLam taoDensityLam
        simp only [Nat.sub_self, pow_zero, div_one, Real.one_rpow]
      rw [hpt, taoHaarAvg_const]
    rw [h1]
  | succ m hm ih =>
    have hm2 : 2 ≤ m + 1 := by omega
    set c₀ := 3 * (lam - 1) / lam ^ 2
    set c₂ := 3 * (lam - 1) / lam
    have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
    have hc₂_pos : 0 < c₂ := by dsimp only [c₂]; positivity
    let fprev : Fin (3 ^ (m + 1 - 2)) → ℝ := fun r =>
      taoNormDensityLam lam m ⟨r.val, by
        have := r.isLt; rw [show m - 1 = m + 1 - 2 by omega]; exact this⟩
    let g : Fin (3 ^ m) → ℝ := fun i =>
      (if i.val % 3 = 0 then c₀ * fprev ⟨r1 (m + 1) i.val, r1_lt (m + 1) i.val⟩ else 0) +
      (if i.val % 3 = 2 then c₂ * fprev ⟨r3 (m + 1) i.val, r3_lt (m + 1) i.val⟩ else 0)
    have hfprev_nn : ∀ r, 0 ≤ fprev r := fun r => le_of_lt (taoNormDensityLam_pos hlam hm _)
    have hg_nn : ∀ i : Fin (3 ^ m), 0 ≤ g i := by
      intro i; dsimp only [g]
      apply add_nonneg
      · split_ifs
        · exact mul_nonneg (le_of_lt hc₀_pos) (hfprev_nn _)
        · exact le_refl 0
      · split_ifs
        · exact mul_nonneg (le_of_lt hc₂_pos) (hfprev_nn _)
        · exact le_refl 0
    -- Pointwise superadditivity `(a + b)^p ≥ a^p + b^p` applied to `taoNormDensityLam_recurrence`.
    have hpt : ∀ i : Fin (3 ^ m),
        lam ^ (-2 * p) * (taoNormDensityLam lam (m + 1) (taoNext4 (m + 1) i)) ^ p + (g i) ^ p ≤
          (taoNormDensityLam lam (m + 1) i) ^ p := by
      intro i
      have hrec := taoNormDensityLam_recurrence hlam hm2 i
      change taoNormDensityLam lam (m + 1) i =
        lam ^ (-2 : ℝ) * taoNormDensityLam lam (m + 1) (taoNext4 (m + 1) i) + g i at hrec
      rw [hrec]
      have h1 := rpow_add_ge_add_rpow
        (mul_nonneg (Real.rpow_nonneg (le_of_lt hlam_pos) (-2 : ℝ))
          (le_of_lt (taoNormDensityLam_pos hlam (by omega : 1 ≤ m + 1) (taoNext4 (m + 1) i))))
        (hg_nn i) hp
      rw [Real.mul_rpow (Real.rpow_nonneg (le_of_lt hlam_pos) (-2 : ℝ))
            (le_of_lt (taoNormDensityLam_pos hlam (by omega : 1 ≤ m + 1) (taoNext4 (m + 1) i))),
          ← Real.rpow_mul (le_of_lt hlam_pos)] at h1
      exact h1
    have havg := taoHaarAvg_mono hpt
    have hU :
        taoHaarAvg (fun i : Fin (3 ^ m) =>
            (taoNormDensityLam lam (m + 1) (taoNext4 (m + 1) i)) ^ p) =
          taoHaarAvg (fun i : Fin (3 ^ m) => (taoNormDensityLam lam (m + 1) i) ^ p) :=
      taoHaarAvg_comp_next4 (by omega : 1 ≤ m + 1) (fun i => (taoNormDensityLam lam (m + 1) i) ^ p)
    rw [taoHaarAvg_add, taoHaarAvg_const_mul, hU] at havg
    have hg_avg :
        taoHaarAvg (fun i : Fin (3 ^ m) => (g i) ^ p) =
          ((c₀ ^ p + c₂ ^ p) / 3) *
            taoHaarAvg (fun r : Fin (3 ^ (m - 1)) => (taoNormDensityLam lam m r) ^ p) := by
      have hbr := taoHaarAvg_weightedBranch_rpow hm2 (le_of_lt hc₀_pos) (le_of_lt hc₂_pos) hp_pos hfprev_nn
      have hcast :
          taoHaarAvg (fun r : Fin (3 ^ (m + 1 - 2)) => (fprev r) ^ p) =
            taoHaarAvg (fun r : Fin (3 ^ (m - 1)) => (taoNormDensityLam lam m r) ^ p) :=
        taoHaarAvg_fin_cast (show m + 1 - 2 = m - 1 by omega)
          (fun r => (taoNormDensityLam lam m r) ^ p)
      change taoHaarAvg (fun i : Fin (3 ^ m) => (g i) ^ p) =
        ((c₀ ^ p + c₂ ^ p) / 3) * taoHaarAvg (fun r : Fin (3 ^ (m + 1 - 2)) => (fprev r) ^ p) at hbr
      rw [hbr, hcast]
    rw [hg_avg] at havg
    -- Exact ratio identity: `((c₀^p + c₂^p) / 3) / (1 - lam^(-2*p)) = taoLpGrowthRate lam p`!
    have h1m_pos : 0 < 1 - lam ^ (-2 * p) := by
      have hlt : lam ^ (-2 * p) < 1 := by
        rw [show (-2 * p : ℝ) = -(2 * p) by ring, Real.rpow_neg (le_of_lt hlam_pos)]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hlam (by linarith))
      linarith
    have hratio : ((c₀ ^ p + c₂ ^ p) / 3) / (1 - lam ^ (-2 * p)) = taoLpGrowthRate lam p := by
      have hlp_pos : 0 < lam ^ p := Real.rpow_pos_of_pos hlam_pos p
      have hlp_ne : lam ^ p ≠ 0 := ne_of_gt hlp_pos
      have hlp_gt1 : 1 < lam ^ p := Real.one_lt_rpow hlam hp_pos
      have hl2p : (lam ^ (2 : ℕ)) ^ p = (lam ^ p) ^ 2 := by
        rw [← Real.rpow_natCast lam 2, ← Real.rpow_mul (le_of_lt hlam_pos),
            ← Real.rpow_natCast (lam ^ p) 2, ← Real.rpow_mul (le_of_lt hlam_pos)]
        congr 1; push_cast; ring
      have hc0p : c₀ ^ p = (3 : ℝ) ^ p * (lam - 1) ^ p / (lam ^ p) ^ 2 := by
        dsimp only [c₀]
        rw [Real.div_rpow (by linarith) (sq_nonneg lam),
            Real.mul_rpow (by norm_num) (by linarith), hl2p]
      have hc2p : c₂ ^ p = (3 : ℝ) ^ p * (lam - 1) ^ p / lam ^ p := by
        dsimp only [c₂]
        rw [Real.div_rpow (by linarith) (le_of_lt hlam_pos),
            Real.mul_rpow (by norm_num) (by linarith)]
      have hneg2p : lam ^ (-2 * p) = ((lam ^ p) ^ 2)⁻¹ := by
        rw [show (-2 * p : ℝ) = -(p * 2) by ring, Real.rpow_neg (le_of_lt hlam_pos),
            Real.rpow_mul (le_of_lt hlam_pos), Real.rpow_two]
      have h3p : (3 : ℝ) ^ p = 3 * (3 : ℝ) ^ (p - 1) := by
        calc
          (3 : ℝ) ^ p = (3 : ℝ) ^ (1 + (p - 1)) := by congr 1; ring
          _ = (3 : ℝ) ^ (1 : ℝ) * (3 : ℝ) ^ (p - 1) := Real.rpow_add (by norm_num) 1 (p - 1)
          _ = 3 * (3 : ℝ) ^ (p - 1) := by rw [Real.rpow_one]
      unfold taoLpGrowthRate
      rw [hc0p, hc2p, hneg2p, h3p]
      have hden1 : lam ^ p - 1 ≠ 0 := by linarith
      have hden2 : (lam ^ p) ^ 2 - 1 ≠ 0 := by
        have : (lam ^ p) ^ 2 - 1 = (lam ^ p - 1) * (lam ^ p + 1) := by ring
        rw [this]; exact mul_ne_zero hden1 (by linarith)
      field_simp [hlp_ne, hden1, hden2]
      ring
    have hstep_le :
        taoLpGrowthRate lam p *
            taoHaarAvg (fun r : Fin (3 ^ (m - 1)) => (taoNormDensityLam lam m r) ^ p) ≤
          taoHaarAvg (fun i : Fin (3 ^ m) => (taoNormDensityLam lam (m + 1) i) ^ p) := by
      rw [← hratio, div_mul_eq_mul_div, div_le_iff₀ h1m_pos]
      linarith
    have hpow_step : (taoLpGrowthRate lam p) ^ (m + 1 - 1) =
        taoLpGrowthRate lam p * (taoLpGrowthRate lam p) ^ (m - 1) := by
      calc
        (taoLpGrowthRate lam p) ^ (m + 1 - 1) = (taoLpGrowthRate lam p) ^ ((m - 1) + 1) := by
          congr 1; omega
        _ = taoLpGrowthRate lam p * (taoLpGrowthRate lam p) ^ (m - 1) := pow_succ' _ _
    rw [hpow_step]
    exact le_trans (mul_le_mul_of_nonneg_left ih (le_of_lt hR_pos)) hstep_le

/-- **Theorem 3.2 (Supercritical `L^p` Exponential Blowup at `λ = 2`)**:
for ALL `1 ≤ p` and ALL `k ≥ 1`,
`(3^(p - 1) / (2^p - 1)) ^ (k - 1) ≤ taoHaarAvg (fun i => (taoDensity k i) ^ p)`.
When `p > 2`, the base `3^(p - 1) / (2^p - 1)` is strictly greater than `1`! -/
theorem taoDensity_Lp_exp_blowup {p : ℝ} (hp : 1 ≤ p) {k : ℕ} (hk : 1 ≤ k) :
    ((3 : ℝ) ^ (p - 1) / ((2 : ℝ) ^ p - 1)) ^ (k - 1) ≤
      taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => (taoDensity k i) ^ p) := by
  have h := taoNormDensityLam_Lp_exp_blowup (lam := 2) (by norm_num) hp hk
  rw [taoLpGrowthRate_two_eq, taoNormDensityLam_two_eq_taoDensity hk] at h
  exact h

/-- **Theorem 3.3 (General-`λ` Exponential Divergence whenever `R_λ(p) > 1`)**:
whenever `1 < lam`, `1 ≤ p`, and `1 < taoLpGrowthRate lam p`, the `L^p` moments of
`taoNormDensityLam lam k` tend to `+∞` exponentially fast as `k → ∞`. -/
theorem taoNormDensityLam_Lp_tendsto_atTop {lam p : ℝ} (hlam : 1 < lam) (hp : 1 ≤ p)
    (hR : 1 < taoLpGrowthRate lam p) :
    Filter.Tendsto
      (fun k : ℕ => taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => (taoNormDensityLam lam k i) ^ p))
      Filter.atTop Filter.atTop := by
  have hpow : Filter.Tendsto (fun k : ℕ => (taoLpGrowthRate lam p) ^ (k - 1))
      Filter.atTop Filter.atTop := by
    have h1 := tendsto_pow_atTop_atTop_of_one_lt hR
    have hsub : Filter.Tendsto (fun k : ℕ => k - 1) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b; exact ⟨b + 1, fun a ha => by omega⟩
    exact h1.comp hsub
  exact Filter.tendsto_atTop_mono' Filter.atTop
    (Filter.eventually_atTop.mpr ⟨1, fun k hk => taoNormDensityLam_Lp_exp_blowup hlam hp hk⟩)
    hpow

/-- **Theorem 3.4 (Supercritical `L^p` Divergence at `λ = 2`, `p > 2`)**:
for every `p > 2`, `taoHaarAvg (fun i => (taoDensity k i)^p) → +∞` exponentially fast! -/
theorem taoDensity_Lp_tendsto_atTop {p : ℝ} (hp : 2 < p) :
    Filter.Tendsto
      (fun k : ℕ => taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => (taoDensity k i) ^ p))
      Filter.atTop Filter.atTop := by
  have h := taoNormDensityLam_Lp_tendsto_atTop (lam := 2) (by norm_num) (by linarith)
    (one_lt_taoLpGrowthRate_two_of_gt_two hp)
  refine Filter.tendsto_atTop_mono' Filter.atTop
    (Filter.eventually_atTop.mpr ⟨1, fun k hk => ?_⟩) h
  rw [taoNormDensityLam_two_eq_taoDensity hk]

end SupercriticalAndGeneralLam

/-!
## §4. Master `↔` Characterization (`p_c = 2`) & General-`λ` Phase Curve `R_λ(p)`
-/

section MasterPhaseTransition

/-- **MASTER THEOREM 4.1 (Complete `L^p` Regularity Characterization of Tao's Syracuse Measure)**:
for every `p ≥ 1`, the `L^p(ℤ_3)` moments of Tao's Syracuse densities `taoDensity k` are
uniformly bounded across all `k ≥ 1` **IF AND ONLY IF** `p < 2`!
Zero unproved hypotheses, zero gaps, exact sharp critical exponent `p_c = 2`. -/
theorem taoDensity_Lp_bounded_iff {p : ℝ} (hp : 1 ≤ p) :
    (∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
      taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => (taoDensity k i) ^ p) ≤ C) ↔ p < 2 := by
  constructor
  · intro ⟨C, hC⟩
    by_contra hge
    have hp2 : 2 ≤ p := not_lt.mp hge
    rcases eq_or_lt_of_le hp2 with rfl | hp_gt2
    · -- Critical `p = 2`: contradicts `taoDensity_L2_tendsto_atTop`!
      have ht := (Filter.tendsto_atTop_atTop.mp taoDensity_L2_tendsto_atTop) (C + 1)
      obtain ⟨N, hN⟩ := ht
      let k := max 1 N
      have h1 := hN k (le_max_right 1 N)
      have h2 := hC k (le_max_left 1 N)
      have hsq :
          taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => (taoDensity k i) ^ (2 : ℝ)) =
            taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => (taoDensity k i) ^ 2) := by
        congr 1; funext i; exact Real.rpow_two _
      rw [hsq] at h2
      linarith
    · -- Supercritical `p > 2`: contradicts `taoDensity_Lp_tendsto_atTop`!
      have ht := (Filter.tendsto_atTop_atTop.mp (taoDensity_Lp_tendsto_atTop hp_gt2)) (C + 1)
      obtain ⟨N, hN⟩ := ht
      let k := max 1 N
      have h1 := hN k (le_max_right 1 N)
      have h2 := hC k (le_max_left 1 N)
      linarith
  · intro hp2
    obtain ⟨C, _, hC⟩ := taoDensity_Lp_uniform_bound hp hp2
    exact ⟨C, hC⟩

/-- **MASTER THEOREM 4.2 (Complete Three-Regime Quantitative Trichotomy at `p_c = 2`)**:
packages all three sharp quantitative regimes into one headline statement:
1. Subcritical (`1 ≤ p < 2`): uniform `L^p` boundedness AND superpolynomial `L^p`-Cauchy convergence;
2. Critical (`p = 2`): unconditional two-sided polynomial growth `1 + c₁ (k - 1) ≤ E[h_k^2] ≤ 396 k^4`;
3. Supercritical (`p > 2`): explicit exponential blowup `(3^(p-1)/(2^p-1))^(k-1) ≤ E[h_k^p]` with base `> 1`. -/
theorem taoDensity_Lp_trichotomy :
    (∀ p : ℝ, 1 ≤ p → p < 2 →
      (∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
        taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => (taoDensity k i) ^ p) ≤ C) ∧
      (∀ B : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 2 ≤ m → ∀ hmn : m ≤ n,
        (taoHaarAvg (fun i : Fin (3 ^ (n - 1)) =>
          |taoDensity n i - taoLift (by omega : m - 1 ≤ n - 1) (taoDensity m) i| ^ p)) ^ (1 / p) ≤
          C * (m : ℝ) ^ (-(B : ℤ)))) ∧
    (∃ c₁ : ℝ, 0 < c₁ ∧ ∀ k : ℕ, 1 ≤ k →
      1 + c₁ * ((k - 1 : ℕ) : ℝ) ≤
        taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => (taoDensity k i) ^ 2) ∧
      taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => (taoDensity k i) ^ 2) ≤ 396 * (k : ℝ) ^ 4) ∧
    (∀ p : ℝ, 2 < p →
      1 < (3 : ℝ) ^ (p - 1) / ((2 : ℝ) ^ p - 1) ∧
      ∀ k : ℕ, 1 ≤ k →
        ((3 : ℝ) ^ (p - 1) / ((2 : ℝ) ^ p - 1)) ^ (k - 1) ≤
          taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => (taoDensity k i) ^ p)) := by
  refine ⟨fun p hp1 hp2 => ⟨taoDensity_Lp_uniform_bound hp1 hp2,
      fun B => taoDensity_Lp_cauchy_superpoly hp1 hp2 B⟩,
    taoDensity_L2_two_sided_poly,
    fun p hp => ⟨?_, fun k hk => taoDensity_Lp_exp_blowup (by linarith) hk⟩⟩
  have h := one_lt_taoLpGrowthRate_two_of_gt_two hp
  rwa [taoLpGrowthRate_two_eq] at h

/-- General-`λ` exact formula at `p = 2`: `R_λ(2) = 3 * (λ - 1) / (λ + 1)` for all `λ > 1`. -/
theorem taoLpGrowthRate_at_two_eq {lam : ℝ} (hlam : 1 < lam) :
    taoLpGrowthRate lam 2 = 3 * (lam - 1) / (lam + 1) := by
  unfold taoLpGrowthRate
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, Real.rpow_two]
  have h1 : lam - 1 ≠ 0 := by linarith
  have h2 : lam + 1 ≠ 0 := by linarith
  have h3 : lam ^ 2 - 1 = (lam - 1) * (lam + 1) := by ring
  rw [h3]
  field_simp [h1, h2]

/-- **Sub-`2` Contraction at `p = 2`**: for every `1 < lam < 2`,
`R_λ(2) = 3 * (lam - 1) / (lam + 1) < 1` (confirming why `λ < 2` breaks the `L²` criticality!). -/
theorem taoLpGrowthRate_two_lt_one {lam : ℝ} (hlam1 : 1 < lam) (hlam2 : lam < 2) :
    taoLpGrowthRate lam 2 < 1 := by
  rw [taoLpGrowthRate_at_two_eq hlam1, div_lt_one (by linarith)]
  linarith

/-- **Sub-`3/2` Universal Contraction**: for every `1 < lam ≤ 3 / 2` and every `p > 1`,
`taoLpGrowthRate lam p < 1` (the superadditive lower bound NEVER blows up for `λ ≤ 3/2`!). -/
theorem taoLpGrowthRate_le_three_halves_lt_one {lam p : ℝ}
    (hlam1 : 1 < lam) (hlam32 : lam ≤ 3 / 2) (hp : 1 < p) :
    taoLpGrowthRate lam p < 1 := by
  unfold taoLpGrowthRate
  have hden_pos : 0 < lam ^ p - 1 := by
    have := Real.one_lt_rpow hlam1 (by linarith : 0 < p)
    linarith
  rw [div_lt_one hden_pos]
  have h3le : 3 * (lam - 1) ≤ lam := by linarith
  have h3pos : 0 < 3 * (lam - 1) := by linarith
  have hpow_le : (3 * (lam - 1)) ^ (p - 1) ≤ lam ^ (p - 1) :=
    Real.rpow_le_rpow (le_of_lt h3pos) h3le (by linarith)
  have hmul_le : (3 * (lam - 1)) ^ (p - 1) * (lam - 1) ≤ lam ^ (p - 1) * (lam - 1) :=
    mul_le_mul_of_nonneg_right hpow_le (by linarith)
  have hlhs : (3 * (lam - 1)) ^ (p - 1) * (lam - 1) = (3 : ℝ) ^ (p - 1) * (lam - 1) ^ p := by
    rw [Real.mul_rpow (by norm_num) (by linarith), mul_assoc]
    congr 1
    calc
      (lam - 1) ^ (p - 1) * (lam - 1) = (lam - 1) ^ (p - 1) * (lam - 1) ^ (1 : ℝ) := by
        rw [Real.rpow_one]
      _ = (lam - 1) ^ ((p - 1) + 1) := (Real.rpow_add (by linarith) (p - 1) 1).symm
      _ = (lam - 1) ^ p := by congr 1; ring
  have hrhs : lam ^ (p - 1) * (lam - 1) = lam ^ p - lam ^ (p - 1) := by
    have hlp : lam ^ (p - 1) * lam = lam ^ p := by
      calc
        lam ^ (p - 1) * lam = lam ^ (p - 1) * lam ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = lam ^ ((p - 1) + 1) := (Real.rpow_add (by linarith) (p - 1) 1).symm
        _ = lam ^ p := by congr 1; ring
    linarith
  have h1lt : 1 < lam ^ (p - 1) := Real.one_lt_rpow hlam1 (by linarith)
  linarith

/-- **Sharp `λ_c = 3/2` Supercritical Onset**: for EVERY `lam > 3 / 2`, there exists `p₀ > 1`
such that for all `p ≥ p₀`, `1 < taoLpGrowthRate lam p` (and hence `taoNormDensityLam lam k`
blows up exponentially in `L^p(ℤ_3)`!). -/
theorem taoLpGrowthRate_gt_three_halves_eventually_gt_one {lam : ℝ} (hlam : 3 / 2 < lam) :
    ∃ p₀ : ℝ, 1 < p₀ ∧ ∀ p : ℝ, p₀ ≤ p → 1 < taoLpGrowthRate lam p := by
  have hlam1 : 1 < lam := by linarith
  have hlam_pos : 0 < lam := by linarith
  set q := 3 * (lam - 1) / lam
  have hq_gt1 : 1 < q := by
    dsimp only [q]
    rw [one_lt_div hlam_pos]
    linarith
  have hlogq_pos : 0 < Real.log q := Real.log_pos hq_gt1
  set p₀ := max 2 (Real.log 3 / Real.log q + 1)
  refine ⟨p₀, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _), fun p hp => ?_⟩
  have hp_gt1 : 1 < p := lt_of_lt_of_le (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _)) hp
  have hp_gt_ratio : Real.log 3 / Real.log q < p := by
    have : Real.log 3 / Real.log q + 1 ≤ p := le_trans (le_max_right _ _) hp
    linarith
  have h3_lt_qp : 3 < q ^ p := by
    have hlog : Real.log 3 < p * Real.log q := by
      have := (div_lt_iff₀ hlogq_pos).mp hp_gt_ratio
      linarith
    have hexp := Real.exp_lt_exp.mpr hlog
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 3), mul_comm p (Real.log q),
        ← Real.rpow_def_of_pos (lt_trans zero_lt_one hq_gt1)] at hexp
    exact hexp
  have hden_pos : 0 < lam ^ p - 1 := by
    have := Real.one_lt_rpow hlam1 (by linarith : 0 < p)
    linarith
  unfold taoLpGrowthRate
  rw [one_lt_div hden_pos]
  have hqp_eq : q ^ p = (3 : ℝ) ^ p * (lam - 1) ^ p / lam ^ p := by
    dsimp only [q]
    rw [Real.div_rpow (by linarith) (le_of_lt hlam_pos),
        Real.mul_rpow (by norm_num) (by linarith)]
  have h3p : (3 : ℝ) ^ p = 3 * (3 : ℝ) ^ (p - 1) := by
    calc
      (3 : ℝ) ^ p = (3 : ℝ) ^ (1 + (p - 1)) := by congr 1; ring
      _ = (3 : ℝ) ^ (1 : ℝ) * (3 : ℝ) ^ (p - 1) := Real.rpow_add (by norm_num) 1 (p - 1)
      _ = 3 * (3 : ℝ) ^ (p - 1) := by rw [Real.rpow_one]
  rw [hqp_eq, h3p] at h3_lt_qp
  have hlp_pos : 0 < lam ^ p := Real.rpow_pos_of_pos hlam_pos p
  have hmul := (lt_div_iff₀ hlp_pos).mp h3_lt_qp
  linarith

/-- Explicit supercritical blowup criterion for general `λ > 1` and `p ≥ 1`:
whenever `λ^p - 1 < 3^(p - 1) * (λ - 1)^p`, the normalized `λ`-deformed Syracuse density
`taoNormDensityLam lam k` diverges exponentially in `L^p(ℤ_3)`. -/
theorem taoNormDensityLam_Lp_exp_blowup_of_supercritical {lam p : ℝ}
    (hlam : 1 < lam) (hp : 1 ≤ p)
    (hsuper : lam ^ p - 1 < (3 : ℝ) ^ (p - 1) * (lam - 1) ^ p) :
    1 < taoLpGrowthRate lam p ∧
      Filter.Tendsto
        (fun k : ℕ => taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => (taoNormDensityLam lam k i) ^ p))
        Filter.atTop Filter.atTop := by
  have hden_pos : 0 < lam ^ p - 1 := by
    have := Real.one_lt_rpow hlam (by linarith : 0 < p)
    linarith
  have hR : 1 < taoLpGrowthRate lam p := by
    unfold taoLpGrowthRate
    exact (one_lt_div hden_pos).mpr hsuper
  exact ⟨hR, taoNormDensityLam_Lp_tendsto_atTop hlam hp hR⟩

end MasterPhaseTransition
