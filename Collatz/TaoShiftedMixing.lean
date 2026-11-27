module

public import Collatz.TaoProp117Theta
public import Collatz.TaoProp114
public import Collatz.TaoSumCondMixing
public import Collatz.TaoWeakL2Pushforward
public import Collatz.TaoSection2

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shifted Fine-Scale `3`-Adic Mixing & `3^{m₀}`-Conditioned Dyadic Pushforward

This module establishes the shifted `3`-adic mixing engine powering the multi-block
Total-Variation i.i.d. coupling and Lagarias–Weiss (1992) Gaussian Central Limit Theorem
(`research/collatz_clt_blueprint.md`, §§2–4):

1. **Shifted `θ`-Tilted Characteristic Function (`syrCharThetaLifted`)**:
   - Pure finite-sum definition `Φ(d, s; θ, ξ)` on `ZMod (3 ^ s)` for arbitrary step count `d`
     and modulus exponent `s` (pure finite sums over `Finset`, zero infinite series).
   - Exact period-multiple scaling, `3^v` frequency reduction, 1-step & 2-step functional
     equations, and `θ`-invariant two-step cosine contraction for all `2 ≤ d`, `2 ≤ s`.
2. **Floored Uniform Abstract Proposition 1.17 (`tao_prop_117_uniform_floor`)**:
   - Generalizes `TaoProp117Theta.tao_prop_117_uniform_abstract` with a floor parameter `m_floor`
     so the two-step cosine contraction is only required for `m ≥ m_floor + 2`, yielding
     `G m ξ ≤ C_A * ((m_floor + 1) / m)^A` uniformly for all `m_floor`, `m ≥ 1`, `3 ∤ ξ`.
   - Corollary `tao_prop_117_lifted` and high-frequency bound `syrCharThetaLifted_high_freq_bound`.
3. **Lifted Sum-Conditioned Weight `syrSumWeightLifted` & Discrete Fourier Inversion**:
   - Exact finite sums on `ZMod (3 ^ N)` with projection `projPush3` down to `syrSumWeight`,
     and roots-of-unity DFT inversion `norm_dft3_syrSumWeightLifted_le`.
4. **Top-`m₀` Sum-Conditioned Superpolynomial Mixing & Two-Tier Telescoping**:
   - `osc3_syrSumWeightLifted_superpoly`, `sum_osc3_syrSumWeightLifted_superpoly`, and
     `sum_osc3_two_tier_superpoly` (both coupled and decoupled `m₁` versions).
5. **Exact Two-Sided `3^{m₀}`-Conditioned Dyadic Pushforward (`syr_pushforward_dyadicOddMod3_two_sided`)**:
   - Exact bijection on `dyadicOddMod3 X m₀ Z₀` (`|#I_odd - X/(4·3^{m₀})| ≤ 1`), constant shift
     `syrShiftMod3`, boundary-strip bound, and factor-`1` convex-combination expansion.
-/

@[expose] public section

open scoped Classical

/-!
## 1. Shifted `θ`-Tilted Finite-Sum Characteristic Function (`syrCharThetaLifted`)
-/

/-- Pure finite-sum `θ`-tilted `3`-adic Syracuse characteristic function with `d` steps modulo
`3 ^ s`, using the exact multiplicative period `syrPeriod s = 2 * 3 ^ (s - 1)`. -/
noncomputable def syrCharThetaLifted (d s : ℕ) (θ : ℝ) (ξ : ZMod (3 ^ s)) : ℂ :=
  if d = 0 then 1
  else
    ((1 - (tiltZ θ / 2) ^ syrPeriod s) ^ d)⁻¹ *
      ∑ t : Fin d → Fin (syrPeriod s),
        (tiltZ θ / 2) ^ (∑ j : Fin d, ((t j).val + 1)) * e3 s (ξ * syrPrefixMod s t)

section ShiftedTiltChar

private theorem syrPeriod_ge_two_sm (s : ℕ) : 2 ≤ syrPeriod s := by
  unfold syrPeriod
  have h1 : 1 ≤ 3 ^ (s - 1) := Nat.one_le_pow _ _ (by decide)
  omega

private theorem syrPeriod_pos_sm (s : ℕ) : 0 < syrPeriod s := by
  have := syrPeriod_ge_two_sm s; omega

private theorem syrPeriod_succ_eq_sm {s : ℕ} (hs : 2 ≤ s) :
    syrPeriod s = 3 * syrPeriod (s - 1) := by
  unfold syrPeriod
  have hpow : 3 ^ (s - 1) = 3 * 3 ^ (s - 1 - 1) := by
    conv_lhs => rw [show s - 1 = (s - 1 - 1) + 1 by omega]
    rw [pow_succ']
  rw [hpow]; ring

private theorem syrPeriod_sub_mul_three_pow {v s : ℕ} (hvs : v < s) :
    syrPeriod s = 3 ^ v * syrPeriod (s - v) := by
  unfold syrPeriod
  have hsub : s - 1 = v + (s - v - 1) := by omega
  rw [hsub, pow_add]; ring

private theorem norm_one_sub_tiltZ_div_two_pow_ge_sm {P : ℕ} (θ : ℝ) :
    1 - (1 / 2 : ℝ) ^ P ≤ ‖(1 : ℂ) - (tiltZ θ / 2) ^ P‖ := by
  have htri := norm_sub_norm_le (1 : ℂ) ((tiltZ θ / 2) ^ P)
  rw [norm_one, norm_pow, norm_tiltZ_div_two] at htri
  exact htri

private theorem geom_sum_fin_complex_sm (N : ℕ) {w : ℂ} (hw : w ≠ 1) :
    ∑ a : Fin N, w ^ a.val = (1 - w ^ N) / (1 - w) := by
  have h1 : (1 - w) * ∑ a : Fin N, w ^ a.val = 1 - w ^ N := by
    rw [Fin.sum_univ_eq_sum_range (fun a => w ^ a) N]
    have h := geom_sum_mul w N
    have hneg : (1 - w) * ∑ i ∈ Finset.range N, w ^ i =
        -((∑ i ∈ Finset.range N, w ^ i) * (w - 1)) := by ring
    rw [hneg, h]; ring
  have hne : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
  exact eq_div_of_mul_eq hne (by rw [mul_comm]; exact h1)

private theorem inv2_pow_add_mul_syrPeriod_sm (s a c : ℕ) :
    inv2ModThreePow s ^ (a + c * syrPeriod s) = inv2ModThreePow s ^ a := by
  rw [pow_add, mul_comm c, pow_mul, inv2ModThreePow_pow_syrPeriod_eq_one s, one_pow, mul_one]

theorem syrCharThetaLifted_zero_steps (s : ℕ) (θ : ℝ) (ξ : ZMod (3 ^ s)) :
    syrCharThetaLifted 0 s θ ξ = 1 := by
  simp [syrCharThetaLifted]

theorem syrCharThetaLifted_self (d : ℕ) (θ : ℝ) (ξ : ZMod (3 ^ d)) :
    syrCharThetaLifted d d θ ξ = syrCharTheta d θ ξ := by
  unfold syrCharThetaLifted syrCharTheta
  rfl

/-- Uniform unit bound `‖syrCharThetaLifted d s θ ξ‖ ≤ 1` for all `d, s, θ, ξ`. -/
theorem norm_syrCharThetaLifted_le_one (d s : ℕ) (θ : ℝ) (ξ : ZMod (3 ^ s)) :
    ‖syrCharThetaLifted d s θ ξ‖ ≤ 1 := by
  by_cases hd0 : d = 0
  · subst hd0; simp [syrCharThetaLifted]
  · unfold syrCharThetaLifted
    simp only [hd0, ↓reduceIte, norm_mul, norm_inv, norm_pow]
    have hsum_le :
        ‖∑ t : Fin d → Fin (syrPeriod s),
            (tiltZ θ / 2) ^ (∑ j : Fin d, ((t j).val + 1)) * e3 s (ξ * syrPrefixMod s t)‖ ≤
          (1 - (1 / 2 : ℝ) ^ syrPeriod s) ^ d := by
      calc
        ‖∑ t : Fin d → Fin (syrPeriod s),
            (tiltZ θ / 2) ^ (∑ j : Fin d, ((t j).val + 1)) * e3 s (ξ * syrPrefixMod s t)‖
            ≤ ∑ t : Fin d → Fin (syrPeriod s),
                ‖(tiltZ θ / 2) ^ (∑ j : Fin d, ((t j).val + 1)) * e3 s (ξ * syrPrefixMod s t)‖ :=
              norm_sum_le _ _
        _ = ∑ t : Fin d → Fin (syrPeriod s), geomTupleWeight t := by
              apply Finset.sum_congr rfl; intro t _
              rw [norm_mul, norm_pow, norm_tiltZ_div_two, e3_norm, mul_one]
              rfl
        _ = (1 - (1 / 2 : ℝ) ^ syrPeriod s) ^ d := sum_geomTupleWeight d (syrPeriod s)
    have hbase_pos : 0 < 1 - (1 / 2 : ℝ) ^ syrPeriod s := by
      have : (1 / 2 : ℝ) ^ syrPeriod s < 1 :=
        pow_lt_one₀ (by norm_num) (by norm_num) (ne_of_gt (syrPeriod_pos_sm s))
      linarith
    have hden_ge : (1 - (1 / 2 : ℝ) ^ syrPeriod s) ^ d ≤
        ‖(1 : ℂ) - (tiltZ θ / 2) ^ syrPeriod s‖ ^ d :=
      pow_le_pow_left₀ (le_of_lt hbase_pos) (norm_one_sub_tiltZ_div_two_pow_ge_sm θ) d
    have hden_pos : 0 < ‖(1 : ℂ) - (tiltZ θ / 2) ^ syrPeriod s‖ ^ d :=
      lt_of_lt_of_le (pow_pos hbase_pos d) hden_ge
    rw [inv_mul_le_iff₀ hden_pos, mul_one]
    exact le_trans hsum_le hden_ge

/-- Exact period-multiple scaling identity for `syrCharThetaLifted`: summing over
`Fin d → Fin (Q * syrPeriod s)` equals `(1 - (z / 2)^(Q * syrPeriod s))^d * syrCharThetaLifted d s θ ξ`. -/
theorem syrCharThetaLifted_period_scale {d s Q : ℕ} (hd : 1 ≤ d) (hQ : 1 ≤ Q) (θ : ℝ)
    (ξ : ZMod (3 ^ s)) :
    ∑ t : Fin d → Fin (Q * syrPeriod s),
        (tiltZ θ / 2) ^ (∑ j : Fin d, ((t j).val + 1)) * e3 s (ξ * syrPrefixMod s t) =
      (1 - (tiltZ θ / 2) ^ (Q * syrPeriod s)) ^ d * syrCharThetaLifted d s θ ξ := by
  set P := syrPeriod s
  have hP_pos : 0 < P := syrPeriod_pos_sm s
  have hQ_pos : 0 < Q := by omega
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
      syrPrefixMod s (eTuple.symm (q, r)) = syrPrefixMod s r := by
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
    exact inv2_pow_add_mul_syrPeriod_sm s _ _
  have hsum_split :
      ∑ t : Fin d → Fin (Q * P),
          (tiltZ θ / 2) ^ (∑ j : Fin d, ((t j).val + 1)) * e3 s (ξ * syrPrefixMod s t) =
        (∑ q : Fin d → Fin Q, ((tiltZ θ / 2) ^ P) ^ (∑ j : Fin d, (q j).val)) *
          ∑ r : Fin d → Fin P,
            (tiltZ θ / 2) ^ (∑ j : Fin d, ((r j).val + 1)) * e3 s (ξ * syrPrefixMod s r) := by
    rw [← Equiv.sum_comp eTuple.symm, Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro q _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r _
    rw [hsyr_eq q r]
    have hexp :
        ∑ j : Fin d, ((eTuple.symm (q, r) j).val + 1) =
          P * (∑ j : Fin d, (q j).val) + ∑ j : Fin d, ((r j).val + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      dsimp only [eTuple, eCoord, Equiv.coe_fn_symm_mk]
      ring
    rw [hexp, pow_add, pow_mul, mul_assoc]
  have hq_sum :
      ∑ q : Fin d → Fin Q, ((tiltZ θ / 2) ^ P) ^ (∑ j : Fin d, (q j).val) =
        ((1 - (tiltZ θ / 2) ^ (Q * P)) / (1 - (tiltZ θ / 2) ^ P)) ^ d := by
    have hprod :
        ∑ q : Fin d → Fin Q, ((tiltZ θ / 2) ^ P) ^ (∑ j : Fin d, (q j).val) =
          ∏ _j : Fin d, ∑ a : Fin Q, ((tiltZ θ / 2) ^ P) ^ a.val := by
      rw [Fintype.prod_sum]
      apply Finset.sum_congr rfl; intro q _
      rw [Finset.prod_pow_eq_pow_sum]
    rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    have hw_ne : (tiltZ θ / 2) ^ P ≠ 1 := by
      intro h
      have := one_sub_tiltZ_div_two_pow_ne_zero hP_pos θ
      exact this (by linear_combination -h)
    rw [geom_sum_fin_complex_sm Q hw_ne, ← pow_mul, mul_comm P Q]
  rw [hsum_split, hq_sum]
  unfold syrCharThetaLifted
  simp only [show d ≠ 0 by omega, ↓reduceIte]
  rw [div_pow, div_eq_mul_inv, mul_assoc]

/-- Exact `3^v`-frequency reduction for `syrCharThetaLifted`: for `v < s`,
`Φ(d, s; θ, 3^v * ξ) = Φ(d, s - v; θ, proj_{s-v} ξ)`. -/
theorem syrCharThetaLifted_three_pow_mul {v d s : ℕ} (hvs : v < s) (θ : ℝ) (ξ : ZMod (3 ^ s)) :
    syrCharThetaLifted d s θ ((3 : ZMod (3 ^ s)) ^ v * ξ) =
      syrCharThetaLifted d (s - v) θ (projThreePow (s - v) s (Nat.sub_le s v) ξ) := by
  by_cases hd0 : d = 0
  · subst hd0; simp [syrCharThetaLifted]
  · have hd : 1 ≤ d := by omega
    have hP_eq : syrPeriod s = 3 ^ v * syrPeriod (s - v) := syrPeriod_sub_mul_three_pow hvs
    have h3v_pos : 1 ≤ 3 ^ v := Nat.one_le_pow v 3 (by decide)
    unfold syrCharThetaLifted
    simp only [hd0, ↓reduceIte]
    have hrew :
        ∑ t : Fin d → Fin (syrPeriod s),
            (tiltZ θ / 2) ^ (∑ j : Fin d, ((t j).val + 1)) *
              e3 s ((3 : ZMod (3 ^ s)) ^ v * ξ * syrPrefixMod s t) =
          ∑ t : Fin d → Fin (3 ^ v * syrPeriod (s - v)),
            (tiltZ θ / 2) ^ (∑ j : Fin d, ((t j).val + 1)) *
              e3 (s - v) (projThreePow (s - v) s (Nat.sub_le s v) ξ * syrPrefixMod (s - v) t) := by
      let eP : (Fin d → Fin (syrPeriod s)) ≃ (Fin d → Fin (3 ^ v * syrPeriod (s - v))) :=
        Equiv.piCongrRight (fun _ => finCongr hP_eq)
      refine Fintype.sum_equiv eP _ _ (fun t => ?_)
      congr 1
      have harg : (3 : ZMod (3 ^ s)) ^ v * ξ * syrPrefixMod s t =
          (3 : ZMod (3 ^ s)) ^ v * (ξ * syrPrefixMod s t) := by ring
      rw [harg, e3_three_pow_mul (le_of_lt hvs), map_mul, projThreePow_syrPrefixMod]
      rfl
    rw [hrew, syrCharThetaLifted_period_scale hd h3v_pos θ _, ← hP_eq]
    have hne : (1 - (tiltZ θ / 2) ^ syrPeriod s) ^ d ≠ 0 :=
      pow_ne_zero d (one_sub_tiltZ_div_two_pow_ne_zero (syrPeriod_pos_sm s) θ)
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    unfold syrCharThetaLifted
    simp only [hd0, ↓reduceIte]

/-- Exact one-step functional equation for `syrCharThetaLifted` for all `1 ≤ d`, `1 ≤ s`. -/
theorem syrCharThetaLifted_two_mul {d s : ℕ} (hd : 1 ≤ d) (hs : 1 ≤ s) (θ : ℝ)
    (ξ : ZMod (3 ^ s)) :
    syrCharThetaLifted d s θ (2 * ξ) =
      (tiltZ θ / 2) * syrCharThetaLifted d s θ ξ +
        (tiltZ θ / 2) * e3 s ξ *
          syrCharThetaLifted (d - 1) (s - 1) θ (projThreePow (s - 1) s (Nat.sub_le s 1) ξ) := by
  set P := syrPeriod s
  have hP_pos : 0 < P := syrPeriod_pos_sm s
  have hP_ge2 : 2 ≤ P := syrPeriod_ge_two_sm s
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
      syrPrefixMod s (eHead.symm (a, u)) =
        inv2ModThreePow s ^ (a.val + 1) * (1 + 3 * syrPrefixMod s u) := by
    intro a u
    unfold syrPrefixMod
    have hd_eq : d = (d - 1) + 1 := by omega
    have hsum_cast :
        ∑ r : Fin d, (3 : ZMod (3 ^ s)) ^ r.val *
            inv2ModThreePow s ^ tupleSliceSum (eHead.symm (a, u)) 0 (r.val + 1) =
          ∑ r : Fin ((d - 1) + 1), (3 : ZMod (3 ^ s)) ^ r.val *
            inv2ModThreePow s ^ tupleSliceSum (eHead.symm (a, u)) 0 (r.val + 1) :=
      Fintype.sum_equiv (finCongr hd_eq) _ _ (fun _ => rfl)
    rw [hsum_cast, Fin.sum_univ_succ]
    have hslice0 : tupleSliceSum (eHead.symm (a, u)) 0 1 = a.val + 1 := by
      unfold tupleSliceSum
      have hf : Finset.univ.filter (fun i : Fin d => 0 ≤ i.val ∧ i.val < 1) = {⟨0, by omega⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hf, Finset.sum_singleton]
      dsimp only [eHead]; simp
    have hslice_succ : ∀ r : Fin (d - 1),
        tupleSliceSum (eHead.symm (a, u)) 0 (r.val + 1 + 1) =
          (a.val + 1) + tupleSliceSum u 0 (r.val + 1) := by
      intro r
      unfold tupleSliceSum
      have hf : Finset.univ.filter (fun i : Fin d => 0 ≤ i.val ∧ i.val < r.val + 1 + 1) =
          insert ⟨0, by omega⟩
            (Finset.univ.filter (fun i : Fin d => 1 ≤ i.val ∧ i.val < r.val + 1 + 1)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hf, Finset.sum_insert (by simp)]
      congr 1
      refine Finset.sum_bij
        (fun (i : Fin d) _ => (⟨i.val - 1, by have := i.isLt; have := r.isLt; omega⟩ : Fin (d - 1)))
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
    apply Finset.sum_congr rfl; intro r _
    rw [hslice_succ r, pow_add, pow_succ']; ring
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
  let R : ZMod (3 ^ s) → ℂ := fun η =>
    ∑ u : Fin (d - 1) → Fin P,
      (tiltZ θ / 2) ^ (∑ j : Fin (d - 1), ((u j).val + 1)) * e3 s (3 * η * syrPrefixMod s u)
  let G : ZMod (3 ^ s) → ℂ := fun η => e3 s η * R η
  let S : ZMod (3 ^ s) → ℂ := fun η =>
    ∑ t : Fin d → Fin P, (tiltZ θ / 2) ^ (∑ j : Fin d, ((t j).val + 1)) * e3 s (η * syrPrefixMod s t)
  have hS_eq : ∀ η : ZMod (3 ^ s),
      S η = ∑ a : Fin P, (tiltZ θ / 2) ^ (a.val + 1) * G (η * inv2ModThreePow s ^ (a.val + 1)) := by
    intro η
    dsimp only [S]
    rw [← Equiv.sum_comp eHead.symm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a _
    dsimp only [G, R]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u _
    rw [hsyr_head a u, hexp_head a u, pow_add]
    have harg : η * (inv2ModThreePow s ^ (a.val + 1) * (1 + 3 * syrPrefixMod s u)) =
        η * inv2ModThreePow s ^ (a.val + 1) + 3 * (η * inv2ModThreePow s ^ (a.val + 1)) * syrPrefixMod s u := by
      ring
    rw [harg, e3_add]; ring
  have hdiff : S (2 * ξ) - (tiltZ θ / 2) * S ξ =
      (tiltZ θ / 2) * (1 - (tiltZ θ / 2) ^ P) * G ξ := by
    rw [hS_eq (2 * ξ), hS_eq ξ, Finset.mul_sum]
    have hP_eq : P = (P - 1) + 1 := by omega
    have hL :
        ∑ a : Fin P, (tiltZ θ / 2) ^ (a.val + 1) * G (2 * ξ * inv2ModThreePow s ^ (a.val + 1)) =
          (tiltZ θ / 2) * G ξ +
            ∑ r : Fin (P - 1),
              (tiltZ θ / 2) ^ (r.val + 2) * G (ξ * inv2ModThreePow s ^ (r.val + 1)) := by
      have hcast :
          ∑ a : Fin P, (tiltZ θ / 2) ^ (a.val + 1) * G (2 * ξ * inv2ModThreePow s ^ (a.val + 1)) =
            ∑ a : Fin ((P - 1) + 1),
              (tiltZ θ / 2) ^ (a.val + 1) * G (2 * ξ * inv2ModThreePow s ^ (a.val + 1)) :=
        Fintype.sum_equiv (finCongr hP_eq) _ _ (fun _ => rfl)
      rw [hcast, Fin.sum_univ_succ]
      congr 1
      · simp only [Fin.val_zero, zero_add, pow_one]
        have h2i : (2 : ZMod (3 ^ s)) * ξ * inv2ModThreePow s = ξ := by
          calc (2 : ZMod (3 ^ s)) * ξ * inv2ModThreePow s
              = (2 * inv2ModThreePow s) * ξ := by ring
            _ = ξ := by rw [two_mul_inv2ModThreePow, one_mul]
        rw [h2i]
      · apply Finset.sum_congr rfl; intro r _
        simp only [Fin.val_succ]
        have h2i : (2 : ZMod (3 ^ s)) * ξ * inv2ModThreePow s ^ (r.val + 1 + 1) =
            ξ * inv2ModThreePow s ^ (r.val + 1) := by
          rw [pow_succ']
          calc (2 : ZMod (3 ^ s)) * ξ * (inv2ModThreePow s * inv2ModThreePow s ^ (r.val + 1))
              = (2 * inv2ModThreePow s) * (ξ * inv2ModThreePow s ^ (r.val + 1)) := by ring
            _ = ξ * inv2ModThreePow s ^ (r.val + 1) := by rw [two_mul_inv2ModThreePow, one_mul]
        rw [h2i]
    have hR :
        ∑ a : Fin P, (tiltZ θ / 2) * ((tiltZ θ / 2) ^ (a.val + 1) * G (ξ * inv2ModThreePow s ^ (a.val + 1))) =
          (∑ r : Fin (P - 1),
              (tiltZ θ / 2) ^ (r.val + 2) * G (ξ * inv2ModThreePow s ^ (r.val + 1))) +
            (tiltZ θ / 2) * (tiltZ θ / 2) ^ P * G ξ := by
      have hcast :
          ∑ a : Fin P, (tiltZ θ / 2) * ((tiltZ θ / 2) ^ (a.val + 1) * G (ξ * inv2ModThreePow s ^ (a.val + 1))) =
            ∑ a : Fin ((P - 1) + 1),
              (tiltZ θ / 2) * ((tiltZ θ / 2) ^ (a.val + 1) * G (ξ * inv2ModThreePow s ^ (a.val + 1))) :=
        Fintype.sum_equiv (finCongr hP_eq) _ _ (fun _ => rfl)
      rw [hcast, Fin.sum_univ_castSucc]
      congr 1
      · apply Finset.sum_congr rfl; intro r _
        simp only [Fin.val_castSucc]; rw [← mul_assoc, ← pow_succ']
      · simp only [Fin.val_last, show P - 1 + 1 = P by omega]
        rw [inv2ModThreePow_pow_syrPeriod_eq_one s, mul_one, mul_assoc]
    rw [hL, hR]; ring
  have hR_eval : R ξ = (1 - (tiltZ θ / 2) ^ P) ^ (d - 1) *
      syrCharThetaLifted (d - 1) (s - 1) θ (projThreePow (s - 1) s (Nat.sub_le s 1) ξ) := by
    by_cases hd1 : d = 1
    · subst hd1
      simp only [Nat.sub_self, pow_zero, one_mul, syrCharThetaLifted_zero_steps]
      dsimp only [R]
      have : (Finset.univ : Finset (Fin 0 → Fin P)) = {Fin.elim0} := by
        ext u; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext i; exact Fin.elim0 i
      rw [this, Finset.sum_singleton]
      simp [syrPrefixMod, e3_zero]
    · have hd2 : 1 ≤ d - 1 := by omega
      by_cases hs1 : s = 1
      · subst hs1
        have hP10 : P = 1 * syrPeriod 0 := by dsimp only [P]; unfold syrPeriod; norm_num
        dsimp only [R]
        have hrew :
            ∑ u : Fin (d - 1) → Fin P,
                (tiltZ θ / 2) ^ (∑ j : Fin (d - 1), ((u j).val + 1)) * e3 1 (3 * ξ * syrPrefixMod 1 u) =
              ∑ u : Fin (d - 1) → Fin (1 * syrPeriod 0),
                (tiltZ θ / 2) ^ (∑ j : Fin (d - 1), ((u j).val + 1)) *
                  e3 0 (projThreePow 0 1 (Nat.sub_le 1 1) ξ * syrPrefixMod 0 u) := by
          let eP : (Fin (d - 1) → Fin P) ≃ (Fin (d - 1) → Fin (1 * syrPeriod 0)) :=
            Equiv.piCongrRight (fun _ => finCongr hP10)
          refine Fintype.sum_equiv eP _ _ (fun u => ?_)
          congr 1
          have h31 : 3 * ξ * syrPrefixMod 1 u = (3 : ZMod (3 ^ 1)) ^ 1 * (ξ * syrPrefixMod 1 u) := by ring
          rw [h31, e3_three_pow_mul (le_rfl : 1 ≤ 1), map_mul, projThreePow_syrPrefixMod]
          rfl
        rw [hrew, syrCharThetaLifted_period_scale hd2 le_rfl θ _, ← hP10]
      · have hs2 : 2 ≤ s := by omega
        have hP_eq : P = 3 * syrPeriod (s - 1) := syrPeriod_succ_eq_sm hs2
        dsimp only [R]
        have hrew :
            ∑ u : Fin (d - 1) → Fin P,
                (tiltZ θ / 2) ^ (∑ j : Fin (d - 1), ((u j).val + 1)) * e3 s (3 * ξ * syrPrefixMod s u) =
              ∑ u : Fin (d - 1) → Fin (3 * syrPeriod (s - 1)),
                (tiltZ θ / 2) ^ (∑ j : Fin (d - 1), ((u j).val + 1)) *
                  e3 (s - 1) (projThreePow (s - 1) s (Nat.sub_le s 1) ξ * syrPrefixMod (s - 1) u) := by
          let eP : (Fin (d - 1) → Fin P) ≃ (Fin (d - 1) → Fin (3 * syrPeriod (s - 1))) :=
            Equiv.piCongrRight (fun _ => finCongr hP_eq)
          refine Fintype.sum_equiv eP _ _ (fun u => ?_)
          congr 1
          have h31 : 3 * ξ * syrPrefixMod s u = (3 : ZMod (3 ^ s)) ^ 1 * (ξ * syrPrefixMod s u) := by ring
          rw [h31, e3_three_pow_mul hs, map_mul, projThreePow_syrPrefixMod]
          rfl
        rw [hrew, syrCharThetaLifted_period_scale hd2 (by decide : 1 ≤ 3) θ _, ← hP_eq]
  have hF_eq : ∀ η : ZMod (3 ^ s),
      syrCharThetaLifted d s θ η = ((1 - (tiltZ θ / 2) ^ P) ^ d)⁻¹ * S η := by
    intro η; unfold syrCharThetaLifted; simp only [show d ≠ 0 by omega, ↓reduceIte]; rfl
  rw [hF_eq (2 * ξ), hF_eq ξ]
  have hden_ne : (1 : ℂ) - (tiltZ θ / 2) ^ P ≠ 0 :=
    one_sub_tiltZ_div_two_pow_ne_zero hP_pos θ
  have hpow_d : (1 - (tiltZ θ / 2) ^ P) ^ d =
      (1 - (tiltZ θ / 2) ^ P) * (1 - (tiltZ θ / 2) ^ P) ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega]
    rw [pow_succ']
  have hpow_ne : (1 - (tiltZ θ / 2) ^ P) ^ (d - 1) ≠ 0 := pow_ne_zero _ hden_ne
  have hS2 : S (2 * ξ) = (tiltZ θ / 2) * S ξ +
      (tiltZ θ / 2) * (1 - (tiltZ θ / 2) ^ P) * (e3 s ξ * R ξ) := by
    dsimp only [G] at hdiff; linear_combination hdiff
  rw [hS2, hR_eval, hpow_d]
  field_simp [hden_ne, hpow_ne]

/-- Exact `z^2`-factored two-step functional equation for `syrCharThetaLifted` (`2 ≤ d`, `2 ≤ s`). -/
theorem syrCharThetaLifted_four_mul {d s : ℕ} (hd : 2 ≤ d) (hs : 2 ≤ s) (θ : ℝ)
    (ξ : ZMod (3 ^ s)) :
    syrCharThetaLifted d s θ (4 * ξ) =
      (tiltZ θ / 2) ^ 2 *
        (syrCharThetaLifted d s θ ξ +
          (e3 s ξ + e3 s (2 * ξ)) *
            syrCharThetaLifted (d - 1) (s - 1) θ (projThreePow (s - 1) s (Nat.sub_le s 1) ξ) +
          e3 s (2 * ξ) * e3 (s - 1) (projThreePow (s - 1) s (Nat.sub_le s 1) ξ) *
            syrCharThetaLifted (d - 2) (s - 2) θ (projThreePow (s - 2) s (Nat.sub_le s 2) ξ)) := by
  have hd1 : 1 ≤ d := by omega
  have hs1 : 1 ≤ s := by omega
  have hd_sub1 : 1 ≤ d - 1 := by omega
  have hs_sub1 : 1 ≤ s - 1 := by omega
  have h4 : (4 : ZMod (3 ^ s)) * ξ = 2 * (2 * ξ) := by ring
  rw [h4, syrCharThetaLifted_two_mul hd1 hs1 θ (2 * ξ), syrCharThetaLifted_two_mul hd1 hs1 θ ξ,
    map_mul, map_ofNat]
  rw [syrCharThetaLifted_two_mul hd_sub1 hs_sub1 θ (projThreePow (s - 1) s (Nat.sub_le s 1) ξ)]
  rw [projThreePow_trans]
  have hcast : ∀ (d₁ d₂ s₁ s₂ : ℕ) (hd_eq : d₁ = d₂) (hs_eq : s₁ = s₂) (ha : s₁ ≤ s) (hb : s₂ ≤ s),
      syrCharThetaLifted d₁ s₁ θ (projThreePow s₁ s ha ξ) =
        syrCharThetaLifted d₂ s₂ θ (projThreePow s₂ s hb ξ) := by
    rintro d₁ _ s₁ _ rfl rfl _ _; rfl
  rw [hcast (d - 1 - 1) (d - 2) (s - 1 - 1) (s - 2) (by omega) (by omega)
    (le_trans (Nat.sub_le (s - 1) 1) (Nat.sub_le s 1)) (Nat.sub_le s 2)]
  ring

/-- `θ`-invariant two-step cosine contraction for `syrCharThetaLifted` (`2 ≤ d`, `2 ≤ s`). -/
theorem norm_syrCharThetaLifted_four_mul_le {d s : ℕ} (hd : 2 ≤ d) (hs : 2 ≤ s) (θ : ℝ)
    (ξ : ZMod (3 ^ s)) :
    ‖syrCharThetaLifted d s θ (4 * ξ)‖ ≤
      (1 / 4 : ℝ) * ‖syrCharThetaLifted d s θ ξ‖ +
        (1 / 2 : ℝ) * |Real.cos (Real.pi * (ξ.val : ℝ) / ((3 ^ s : ℕ) : ℝ))| *
          ‖syrCharThetaLifted (d - 1) (s - 1) θ (projThreePow (s - 1) s (Nat.sub_le s 1) ξ)‖ +
        (1 / 4 : ℝ) *
          ‖syrCharThetaLifted (d - 2) (s - 2) θ (projThreePow (s - 2) s (Nat.sub_le s 2) ξ)‖ := by
  rw [syrCharThetaLifted_four_mul hd hs θ ξ, norm_mul, norm_pow, norm_tiltZ_div_two]
  have htri1 := norm_add_le
    (syrCharThetaLifted d s θ ξ +
      (e3 s ξ + e3 s (2 * ξ)) *
        syrCharThetaLifted (d - 1) (s - 1) θ (projThreePow (s - 1) s (Nat.sub_le s 1) ξ))
    (e3 s (2 * ξ) * e3 (s - 1) (projThreePow (s - 1) s (Nat.sub_le s 1) ξ) *
      syrCharThetaLifted (d - 2) (s - 2) θ (projThreePow (s - 2) s (Nat.sub_le s 2) ξ))
  have htri2 := norm_add_le
    (syrCharThetaLifted d s θ ξ)
    ((e3 s ξ + e3 s (2 * ξ)) *
      syrCharThetaLifted (d - 1) (s - 1) θ (projThreePow (s - 1) s (Nat.sub_le s 1) ξ))
  have hmid :
      ‖(e3 s ξ + e3 s (2 * ξ)) *
          syrCharThetaLifted (d - 1) (s - 1) θ (projThreePow (s - 1) s (Nat.sub_le s 1) ξ)‖ =
        2 * |Real.cos (Real.pi * (ξ.val : ℝ) / ((3 ^ s : ℕ) : ℝ))| *
          ‖syrCharThetaLifted (d - 1) (s - 1) θ (projThreePow (s - 1) s (Nat.sub_le s 1) ξ)‖ := by
    rw [norm_mul, norm_add_e3_two_mul]
  have htail :
      ‖e3 s (2 * ξ) * e3 (s - 1) (projThreePow (s - 1) s (Nat.sub_le s 1) ξ) *
          syrCharThetaLifted (d - 2) (s - 2) θ (projThreePow (s - 2) s (Nat.sub_le s 2) ξ)‖ =
        ‖syrCharThetaLifted (d - 2) (s - 2) θ (projThreePow (s - 2) s (Nat.sub_le s 2) ξ)‖ := by
    rw [norm_mul, norm_mul, e3_norm, e3_norm, one_mul, one_mul]
  have hcomb :
      ‖syrCharThetaLifted d s θ ξ +
          (e3 s ξ + e3 s (2 * ξ)) *
            syrCharThetaLifted (d - 1) (s - 1) θ (projThreePow (s - 1) s (Nat.sub_le s 1) ξ) +
          e3 s (2 * ξ) * e3 (s - 1) (projThreePow (s - 1) s (Nat.sub_le s 1) ξ) *
            syrCharThetaLifted (d - 2) (s - 2) θ (projThreePow (s - 2) s (Nat.sub_le s 2) ξ)‖ ≤
        ‖syrCharThetaLifted d s θ ξ‖ +
          2 * |Real.cos (Real.pi * (ξ.val : ℝ) / ((3 ^ s : ℕ) : ℝ))| *
            ‖syrCharThetaLifted (d - 1) (s - 1) θ (projThreePow (s - 1) s (Nat.sub_le s 1) ξ)‖ +
          ‖syrCharThetaLifted (d - 2) (s - 2) θ (projThreePow (s - 2) s (Nat.sub_le s 2) ξ)‖ := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ 2)
  linarith

end ShiftedTiltChar

/-!
## 2. Floored Uniform Abstract Proposition 1.17 (`tao_prop_117_uniform_floor`)
-/

section FlooredProp117

private noncomputable def maxPrimFloor (G : (m : ℕ) → ZMod (3 ^ m) → ℝ) (m : ℕ) : ℝ :=
  if h : (Finset.univ.filter (fun ξ : ZMod (3 ^ m) => ¬ ((3 : ZMod (3 ^ m)) ∣ ξ))).Nonempty then
    (Finset.univ.filter (fun ξ : ZMod (3 ^ m) => ¬ ((3 : ZMod (3 ^ m)) ∣ ξ))).sup' h (fun ξ => G m ξ)
  else 0

private noncomputable def weightedMaxFloor (G : (m : ℕ) → ZMod (3 ^ m) → ℝ)
    (m_floor A : ℕ) : ℕ → ℝ
  | 0 => max 1 (((m_floor + 1 : ℕ) : ℝ) ^ A)
  | m + 1 => max (weightedMaxFloor G m_floor A m) (((m + 1 : ℕ) : ℝ) ^ A * maxPrimFloor G (m + 1))

private noncomputable def valDropFloor (m_floor : ℕ) (G : (m : ℕ) → ZMod (3 ^ m) → ℝ)
    (m : ℕ) (ξ₀ : ZMod (3 ^ m)) (t k : ℕ) : ℝ :=
  if m - k ≤ m_floor + 1 then 1 else G (m - k) (freqDrop m ξ₀ t k)

private def isWhiteDropFloor (m_floor m : ℕ) (ξ₀ : ZMod (3 ^ m)) (t k : ℕ) : Prop :=
  m_floor + 2 ≤ m - k ∧ isWhiteDrop m ξ₀ t k

private noncomputable def pathCostFloor (m_floor m : ℕ) (ξ₀ : ZMod (3 ^ m)) (t₀ k₀ : ℕ) {P : ℕ}
    (s : Fin P → Fin 3) : ℝ :=
  ∏ j : Fin P,
    if isWhiteDropFloor m_floor m ξ₀ (t₀ + j.val) (k₀ + prefixDrop s j.val) ∧ (s j).val = 1 then
      Real.cos (Real.pi / 20)
    else 1

private theorem le_maxPrimFloor {G : (m : ℕ) → ZMod (3 ^ m) → ℝ} {m : ℕ} {ξ : ZMod (3 ^ m)}
    (hξ : ¬ ((3 : ZMod (3 ^ m)) ∣ ξ)) : G m ξ ≤ maxPrimFloor G m := by
  have hmem : ξ ∈ Finset.univ.filter (fun η : ZMod (3 ^ m) => ¬ ((3 : ZMod (3 ^ m)) ∣ η)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ ξ, hξ⟩
  have hne : (Finset.univ.filter (fun η : ZMod (3 ^ m) => ¬ ((3 : ZMod (3 ^ m)) ∣ η))).Nonempty :=
    ⟨ξ, hmem⟩
  unfold maxPrimFloor
  rw [dite_eq_left hne]
  exact Finset.le_sup' (fun η => G m η) hmem

private theorem maxPrimFloor_le_iff {G : (m : ℕ) → ZMod (3 ^ m) → ℝ} {m : ℕ} {B : ℝ}
    (hB : 0 ≤ B) :
    maxPrimFloor G m ≤ B ↔ ∀ ξ : ZMod (3 ^ m), ¬ ((3 : ZMod (3 ^ m)) ∣ ξ) → G m ξ ≤ B := by
  unfold maxPrimFloor
  split_ifs with hne
  · rw [Finset.sup'_le_iff]
    constructor
    · intro h ξ hξ; exact h ξ (Finset.mem_filter.mpr ⟨Finset.mem_univ ξ, hξ⟩)
    · intro h ξ hξ; exact h ξ (Finset.mem_filter.mp hξ).2
  · constructor
    · intro _ ξ hξ
      exact absurd ⟨ξ, Finset.mem_filter.mpr ⟨Finset.mem_univ ξ, hξ⟩⟩ hne
    · intro _; exact hB

private theorem maxPrimFloor_le_one {G : (m : ℕ) → ZMod (3 ^ m) → ℝ}
    (hG_le1 : ∀ m ξ, G m ξ ≤ 1) (m : ℕ) : maxPrimFloor G m ≤ 1 :=
  (maxPrimFloor_le_iff (by norm_num)).mpr (fun ξ _ => hG_le1 m ξ)

private theorem weightedMaxFloor_ge_base (G : (m : ℕ) → ZMod (3 ^ m) → ℝ) (m_floor A m : ℕ) :
    max 1 (((m_floor + 1 : ℕ) : ℝ) ^ A) ≤ weightedMaxFloor G m_floor A m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact le_trans ih (le_max_left _ _)

private theorem weightedMaxFloor_ge_one (G : (m : ℕ) → ZMod (3 ^ m) → ℝ) (m_floor A m : ℕ) :
    1 ≤ weightedMaxFloor G m_floor A m :=
  le_trans (le_max_left _ _) (weightedMaxFloor_ge_base G m_floor A m)

private theorem weightedMaxFloor_pos (G : (m : ℕ) → ZMod (3 ^ m) → ℝ) (m_floor A m : ℕ) :
    0 < weightedMaxFloor G m_floor A m :=
  lt_of_lt_of_le zero_lt_one (weightedMaxFloor_ge_one G m_floor A m)

private theorem weightedMaxFloor_mono (G : (m : ℕ) → ZMod (3 ^ m) → ℝ) (m_floor A : ℕ)
    {r m : ℕ} (h : r ≤ m) :
    weightedMaxFloor G m_floor A r ≤ weightedMaxFloor G m_floor A m := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (le_max_left _ _)

private theorem pow_mul_maxPrimFloor_le_weightedMaxFloor (G : (m : ℕ) → ZMod (3 ^ m) → ℝ)
    (m_floor A : ℕ) {r m : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) :
    (r : ℝ) ^ A * maxPrimFloor G r ≤ weightedMaxFloor G m_floor A m := by
  have h1 : (r : ℝ) ^ A * maxPrimFloor G r ≤ weightedMaxFloor G m_floor A r := by
    cases r with
    | zero => omega
    | succ r' => exact le_max_right _ _
  exact le_trans h1 (weightedMaxFloor_mono G m_floor A hrm)

private theorem weightedMaxFloor_le_of_step_lt {G : (m : ℕ) → ZMod (3 ^ m) → ℝ}
    {m_floor A m₀ : ℕ}
    (hstep : ∀ m : ℕ, m₀ < m → (m : ℝ) ^ A * maxPrimFloor G m < weightedMaxFloor G m_floor A m) :
    ∀ m : ℕ, weightedMaxFloor G m_floor A m ≤ weightedMaxFloor G m_floor A m₀ := by
  intro m
  by_cases hle : m ≤ m₀
  · exact weightedMaxFloor_mono G m_floor A hle
  · push Not at hle
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk : k ≤ m₀
      · have hk_eq : k = m₀ := by omega
        subst hk_eq
        have hlt := hstep (k + 1) (Nat.lt_succ_self k)
        change ((k + 1 : ℕ) : ℝ) ^ A * maxPrimFloor G (k + 1) <
            max (weightedMaxFloor G m_floor A k) (((k + 1 : ℕ) : ℝ) ^ A * maxPrimFloor G (k + 1)) at hlt
        have hle' : ((k + 1 : ℕ) : ℝ) ^ A * maxPrimFloor G (k + 1) ≤ weightedMaxFloor G m_floor A k := by
          by_contra hgt; push Not at hgt
          rw [max_eq_right (le_of_lt hgt)] at hlt
          exact lt_irrefl _ hlt
        exact max_le le_rfl hle'
      · push Not at hk
        have ih' := ih hk
        have hlt := hstep (k + 1) (by omega)
        change ((k + 1 : ℕ) : ℝ) ^ A * maxPrimFloor G (k + 1) <
            max (weightedMaxFloor G m_floor A k) (((k + 1 : ℕ) : ℝ) ^ A * maxPrimFloor G (k + 1)) at hlt
        have hle' : ((k + 1 : ℕ) : ℝ) ^ A * maxPrimFloor G (k + 1) ≤ weightedMaxFloor G m_floor A k := by
          by_contra hgt; push Not at hgt
          rw [max_eq_right (le_of_lt hgt)] at hlt
          exact lt_irrefl _ hlt
        exact le_trans (max_le le_rfl hle') ih'

private theorem weightedMaxFloor_le_pow {G : (m : ℕ) → ZMod (3 ^ m) → ℝ}
    (hG_le1 : ∀ m ξ, G m ξ ≤ 1) (m_floor A m : ℕ) (hm : m_floor + 1 ≤ m) :
    weightedMaxFloor G m_floor A m ≤ max 1 ((m : ℝ) ^ A) := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : m_floor + 1 ≤ k
    · have ih' := ih hk
      have h1 : weightedMaxFloor G m_floor A k ≤ max 1 (((k + 1 : ℕ) : ℝ) ^ A) := by
        refine le_trans ih' (max_le_max_left 1 ?_)
        exact pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast Nat.le_succ k) A
      have h2 : ((k + 1 : ℕ) : ℝ) ^ A * maxPrimFloor G (k + 1) ≤ max 1 (((k + 1 : ℕ) : ℝ) ^ A) := by
        have hle := mul_le_mul_of_nonneg_left (maxPrimFloor_le_one hG_le1 (k + 1))
          (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ A)
        rw [mul_one] at hle
        exact le_trans hle (le_max_right _ _)
      exact max_le h1 h2
    · have hkeq : k + 1 = m_floor + 1 := by omega
      have hle_base : ∀ r : ℕ, r ≤ k → weightedMaxFloor G m_floor A r ≤ max 1 (((k + 1 : ℕ) : ℝ) ^ A) := by
        intro r hr
        induction r with
        | zero =>
          change max 1 (((m_floor + 1 : ℕ) : ℝ) ^ A) ≤ max 1 (((k + 1 : ℕ) : ℝ) ^ A)
          rw [hkeq]
        | succ r' ihr =>
          have h1 := ihr (by omega)
          have h2 : ((r' + 1 : ℕ) : ℝ) ^ A * maxPrimFloor G (r' + 1) ≤
              max 1 (((k + 1 : ℕ) : ℝ) ^ A) := by
            have hle := mul_le_mul_of_nonneg_left (maxPrimFloor_le_one hG_le1 (r' + 1))
              (by positivity : (0 : ℝ) ≤ ((r' + 1 : ℕ) : ℝ) ^ A)
            rw [mul_one] at hle
            have hpow : ((r' + 1 : ℕ) : ℝ) ^ A ≤ ((k + 1 : ℕ) : ℝ) ^ A :=
              pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : r' + 1 ≤ k + 1)) A
            exact le_trans (le_trans hle hpow) (le_max_right _ _)
          exact max_le h1 h2
      have h1 := hle_base k le_rfl
      have h2 : ((k + 1 : ℕ) : ℝ) ^ A * maxPrimFloor G (k + 1) ≤ max 1 (((k + 1 : ℕ) : ℝ) ^ A) := by
        have hle := mul_le_mul_of_nonneg_left (maxPrimFloor_le_one hG_le1 (k + 1))
          (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ A)
        rw [mul_one] at hle
        exact le_trans hle (le_max_right _ _)
      exact max_le h1 h2

private theorem valDropFloor_nonneg {m_floor : ℕ} {G : (m : ℕ) → ZMod (3 ^ m) → ℝ}
    (hG_nn : ∀ m ξ, 0 ≤ G m ξ) (m : ℕ) (ξ₀ : ZMod (3 ^ m)) (t k : ℕ) :
    0 ≤ valDropFloor m_floor G m ξ₀ t k := by
  unfold valDropFloor; split_ifs
  · norm_num
  · exact hG_nn _ _

private theorem valDropFloor_le_one {m_floor : ℕ} {G : (m : ℕ) → ZMod (3 ^ m) → ℝ}
    (hG_le1 : ∀ m ξ, G m ξ ≤ 1) (m : ℕ) (ξ₀ : ZMod (3 ^ m)) (t k : ℕ) :
    valDropFloor m_floor G m ξ₀ t k ≤ 1 := by
  unfold valDropFloor; split_ifs
  · exact le_rfl
  · exact hG_le1 _ _

private theorem cos_pi_div_20_pos_sm : 0 < Real.cos (Real.pi / 20) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith [Real.pi_pos]

private theorem abs_cos_le_of_not_isSmallAngle_sm {m : ℕ} (_hm : 1 ≤ m) {η : ZMod (3 ^ m)}
    (hnot : ¬ isSmallAngle m η) :
    |Real.cos (Real.pi * (η.val : ℝ) / ((3 ^ m : ℕ) : ℝ))| ≤ Real.cos (Real.pi / 20) := by
  have hM_pos : (0 : ℝ) < ((3 ^ m : ℕ) : ℝ) := by positivity
  have hM_nat : 0 < 3 ^ m := Nat.pow_pos (by decide)
  have hne : NeZero (3 ^ m) := ⟨by omega⟩
  have hlt : η.val < 3 ^ m := ZMod.val_lt η
  have hlo_nat : (3 ^ m : ℕ) ≤ 20 * η.val := by
    by_contra hgt; push Not at hgt
    apply hnot
    refine ⟨(η.val : ℤ), by simp, ?_⟩
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast hgt
  have hhi_nat : (3 ^ m : ℕ) ≤ 20 * (3 ^ m - η.val) := by
    by_contra hgt; push Not at hgt
    apply hnot
    refine ⟨-((3 ^ m - η.val : ℕ) : ℤ), ?_, ?_⟩
    · have hcast : ((((η.val : ℕ) : ℤ) : ZMod (3 ^ m))) = η := by simp
      have hzero : (((3 ^ m : ℕ) : ℤ) : ZMod (3 ^ m)) = 0 := by
        rw [Int.cast_natCast, ZMod.natCast_self]
      have hsub : -((3 ^ m - η.val : ℕ) : ℤ) = (η.val : ℤ) - ((3 ^ m : ℕ) : ℤ) := by
        have hle : η.val ≤ 3 ^ m := le_of_lt hlt
        omega
      rw [hsub, Int.cast_sub, hcast, hzero, sub_zero]
    · rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]
      exact_mod_cast hgt
  set θ : ℝ := Real.pi * (η.val : ℝ) / ((3 ^ m : ℕ) : ℝ)
  have hθ_lo : Real.pi / 20 ≤ θ := by
    dsimp only [θ]
    rw [div_le_div_iff₀ (by norm_num) hM_pos]
    have hR : ((3 ^ m : ℕ) : ℝ) ≤ 20 * (η.val : ℝ) := by exact_mod_cast hlo_nat
    nlinarith [Real.pi_pos]
  have hθ_hi : θ ≤ 19 * Real.pi / 20 := by
    dsimp only [θ]
    rw [div_le_div_iff₀ hM_pos (by norm_num)]
    have hR : ((3 ^ m : ℕ) : ℝ) ≤ 20 * (((3 ^ m : ℕ) : ℝ) - (η.val : ℝ)) := by
      have hcast : ((3 ^ m : ℕ) : ℝ) ≤ 20 * ((3 ^ m - η.val : ℕ) : ℝ) := by exact_mod_cast hhi_nat
      rwa [Nat.cast_sub (le_of_lt hlt)] at hcast
    nlinarith [Real.pi_pos]
  have hcos_le : Real.cos θ ≤ Real.cos (Real.pi / 20) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ_lo
  have hcos_ge : -Real.cos (Real.pi / 20) ≤ Real.cos θ := by
    have hpi : Real.cos (19 * Real.pi / 20) = -Real.cos (Real.pi / 20) := by
      rw [show (19 * Real.pi / 20 : ℝ) = Real.pi - Real.pi / 20 by ring, Real.cos_pi_sub]
    rw [← hpi]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ_hi
  exact abs_le.mpr ⟨hcos_ge, hcos_le⟩

private theorem valDropFloor_step_le {m_floor : ℕ} {G : (m : ℕ) → ZMod (3 ^ m) → ℝ}
    (hG_nn : ∀ m ξ, 0 ≤ G m ξ) (hG_le1 : ∀ m ξ, G m ξ ≤ 1)
    (hG_step : ∀ m, m_floor + 2 ≤ m → ∀ η : ZMod (3 ^ m),
      G m (4 * η) ≤
        (1 / 4 : ℝ) * G m η +
        (1 / 2 : ℝ) * |Real.cos (Real.pi * (η.val : ℝ) / ((3 ^ m : ℕ) : ℝ))| *
          G (m - 1) (projThreePow (m - 1) m (Nat.sub_le m 1) η) +
        (1 / 4 : ℝ) * G (m - 2) (projThreePow (m - 2) m (Nat.sub_le m 2) η))
    (m : ℕ) (ξ₀ : ZMod (3 ^ m)) (t k : ℕ) :
    valDropFloor m_floor G m ξ₀ t k ≤
      (1 / 4 : ℝ) * valDropFloor m_floor G m ξ₀ (t + 1) k +
      (1 / 2 : ℝ) *
        (if isWhiteDropFloor m_floor m ξ₀ t k then Real.cos (Real.pi / 20) else 1) *
        valDropFloor m_floor G m ξ₀ (t + 1) (k + 1) +
      (1 / 4 : ℝ) * valDropFloor m_floor G m ξ₀ (t + 1) (k + 2) := by
  by_cases hbd : m - k ≤ m_floor + 1
  · have hbd1 : m - (k + 1) ≤ m_floor + 1 := by omega
    have hbd2 : m - (k + 2) ≤ m_floor + 1 := by omega
    have hnw : ¬ isWhiteDropFloor m_floor m ξ₀ t k := fun hw => by have := hw.1; omega
    unfold valDropFloor
    simp only [hbd, hbd1, hbd2, hnw, ↓reduceIte]
    norm_num
  · have hge2 : m_floor + 2 ≤ m - k := by omega
    have hlhs_eq : valDropFloor m_floor G m ξ₀ t k = G (m - k) (freqDrop m ξ₀ t k) := by
      unfold valDropFloor; simp [hbd]
    rw [hlhs_eq]
    set η : ZMod (3 ^ (m - k)) := freqDrop m ξ₀ (t + 1) k
    have h4η : 4 * η = freqDrop m ξ₀ t k := freqDrop_four_mul m ξ₀ t k
    have hexp := hG_step (m - k) hge2 η
    rw [h4η] at hexp
    have h0 : G (m - k) η ≤ valDropFloor m_floor G m ξ₀ (t + 1) k := by
      unfold valDropFloor; simp [hbd, η]
    have hG_congr : ∀ {a b : ℕ} (hab : a = b) (x : ZMod (3 ^ a)) (y : ZMod (3 ^ b)),
        (ZMod.castHom (Nat.pow_dvd_pow 3 (le_of_eq hab.symm)) (ZMod (3 ^ b)) x = y) →
        G a x = G b y := by
      rintro a _ rfl x y hxy; simp at hxy; rw [hxy]
    have h1 : G (m - k - 1) (projThreePow (m - k - 1) (m - k) (Nat.sub_le (m - k) 1) η) ≤
        valDropFloor m_floor G m ξ₀ (t + 1) (k + 1) := by
      have heq1 : G (m - k - 1) (projThreePow (m - k - 1) (m - k) (Nat.sub_le (m - k) 1) η) =
          G (m - (k + 1)) (freqDrop m ξ₀ (t + 1) (k + 1)) := by
        apply hG_congr (by omega : m - k - 1 = m - (k + 1))
        unfold projThreePow η
        rw [← RingHom.comp_apply, ZMod.castHom_comp]
        exact freqDrop_castHom ξ₀ (Nat.le_succ k)
      rw [heq1]
      unfold valDropFloor; split_ifs
      · exact hG_le1 _ _
      · exact le_rfl
    have h2 : G (m - k - 2) (projThreePow (m - k - 2) (m - k) (Nat.sub_le (m - k) 2) η) ≤
        valDropFloor m_floor G m ξ₀ (t + 1) (k + 2) := by
      have heq2 : G (m - k - 2) (projThreePow (m - k - 2) (m - k) (Nat.sub_le (m - k) 2) η) =
          G (m - (k + 2)) (freqDrop m ξ₀ (t + 1) (k + 2)) := by
        apply hG_congr (by omega : m - k - 2 = m - (k + 2))
        unfold projThreePow η
        rw [← RingHom.comp_apply, ZMod.castHom_comp]
        exact freqDrop_castHom ξ₀ (by omega : k ≤ k + 2)
      rw [heq2]
      unfold valDropFloor; split_ifs
      · exact hG_le1 _ _
      · exact le_rfl
    have hcos : |Real.cos (Real.pi * (η.val : ℝ) / ((3 ^ (m - k) : ℕ) : ℝ))| ≤
        if isWhiteDropFloor m_floor m ξ₀ t k then Real.cos (Real.pi / 20) else 1 := by
      split_ifs with hw
      · exact abs_cos_le_of_not_isSmallAngle_sm (by omega) hw.2.2
      · exact Real.abs_cos_le_one _
    have hcos_nn : 0 ≤ if isWhiteDropFloor m_floor m ξ₀ t k then Real.cos (Real.pi / 20) else 1 := by
      split_ifs
      · exact le_of_lt cos_pi_div_20_pos_sm
      · norm_num
    have hmid :
        |Real.cos (Real.pi * (η.val : ℝ) / ((3 ^ (m - k) : ℕ) : ℝ))| *
          G (m - k - 1) (projThreePow (m - k - 1) (m - k) (Nat.sub_le (m - k) 1) η) ≤
        (if isWhiteDropFloor m_floor m ξ₀ t k then Real.cos (Real.pi / 20) else 1) *
          valDropFloor m_floor G m ξ₀ (t + 1) (k + 1) :=
      mul_le_mul hcos h1 (hG_nn _ _) hcos_nn
    linarith

private theorem valDropFloor_le_binom_sum {m_floor : ℕ} {G : (m : ℕ) → ZMod (3 ^ m) → ℝ}
    (hG_nn : ∀ m ξ, 0 ≤ G m ξ) (hG_le1 : ∀ m ξ, G m ξ ≤ 1)
    (hG_step : ∀ m, m_floor + 2 ≤ m → ∀ η : ZMod (3 ^ m),
      G m (4 * η) ≤
        (1 / 4 : ℝ) * G m η +
        (1 / 2 : ℝ) * |Real.cos (Real.pi * (η.val : ℝ) / ((3 ^ m : ℕ) : ℝ))| *
          G (m - 1) (projThreePow (m - 1) m (Nat.sub_le m 1) η) +
        (1 / 4 : ℝ) * G (m - 2) (projThreePow (m - 2) m (Nat.sub_le m 2) η))
    (m : ℕ) (ξ₀ : ZMod (3 ^ m)) (t₀ k₀ T : ℕ) :
    valDropFloor m_floor G m ξ₀ t₀ k₀ ≤
      ∑ k ∈ Finset.range (2 * T + 1), binomProb T k * valDropFloor m_floor G m ξ₀ (t₀ + T) (k₀ + k) := by
  induction T with
  | zero => simp [binomProb]
  | succ T ih =>
    have hplain : ∀ t k,
        valDropFloor m_floor G m ξ₀ t k ≤
          (1 / 4 : ℝ) * valDropFloor m_floor G m ξ₀ (t + 1) k +
          (1 / 2 : ℝ) * valDropFloor m_floor G m ξ₀ (t + 1) (k + 1) +
          (1 / 4 : ℝ) * valDropFloor m_floor G m ξ₀ (t + 1) (k + 2) := by
      intro t k
      have hst := valDropFloor_step_le hG_nn hG_le1 hG_step m ξ₀ t k
      have hif : (if isWhiteDropFloor m_floor m ξ₀ t k then Real.cos (Real.pi / 20) else 1) ≤ 1 := by
        split_ifs
        · exact Real.cos_le_one _
        · exact le_rfl
      have hmid := mul_le_mul_of_nonneg_right hif
        (valDropFloor_nonneg (m_floor := m_floor) hG_nn m ξ₀ (t + 1) (k + 1))
      linarith
    refine le_trans ih ?_
    have hstep_sum :
        ∑ k ∈ Finset.range (2 * T + 1), binomProb T k * valDropFloor m_floor G m ξ₀ (t₀ + T) (k₀ + k) ≤
          ∑ k ∈ Finset.range (2 * T + 1), binomProb T k *
            ((1 / 4 : ℝ) * valDropFloor m_floor G m ξ₀ (t₀ + (T + 1)) (k₀ + k) +
             (1 / 2 : ℝ) * valDropFloor m_floor G m ξ₀ (t₀ + (T + 1)) (k₀ + (k + 1)) +
             (1 / 4 : ℝ) * valDropFloor m_floor G m ξ₀ (t₀ + (T + 1)) (k₀ + (k + 2))) := by
      apply Finset.sum_le_sum; intro k _
      apply mul_le_mul_of_nonneg_left _ (binomProb_nonneg T k)
      have h := hplain (t₀ + T) (k₀ + k)
      simpa [Nat.add_assoc] using h
    refine le_trans hstep_sum ?_
    rw [sum_binomProb_succ T (fun k => valDropFloor m_floor G m ξ₀ (t₀ + (T + 1)) (k₀ + k))]

private theorem pathCostFloor_cons (m_floor m : ℕ) (ξ₀ : ZMod (3 ^ m)) (t₀ k₀ : ℕ) {P : ℕ}
    (a : Fin 3) (s : Fin P → Fin 3) :
    pathCostFloor m_floor m ξ₀ t₀ k₀ (Fin.cons a s) =
      (if isWhiteDropFloor m_floor m ξ₀ t₀ k₀ ∧ a.val = 1 then Real.cos (Real.pi / 20) else 1) *
        pathCostFloor m_floor m ξ₀ (t₀ + 1) (k₀ + a.val) s := by
  unfold pathCostFloor
  rw [Fin.prod_univ_succ]
  congr 1
  · simp [prefixDrop_cons_zero]
  · apply Finset.prod_congr rfl; intro j _
    simp only [Fin.val_succ, Fin.cons_succ, prefixDrop_cons_succ]
    have ht : t₀ + (j.val + 1) = t₀ + 1 + j.val := by omega
    have hk : k₀ + (a.val + prefixDrop s j.val) = k₀ + a.val + prefixDrop s j.val := by omega
    rw [ht, hk]

private theorem pathCostFloor_le_one (m_floor m : ℕ) (ξ₀ : ZMod (3 ^ m)) (t₀ k₀ : ℕ) {P : ℕ}
    (s : Fin P → Fin 3) : pathCostFloor m_floor m ξ₀ t₀ k₀ s ≤ 1 := by
  induction P generalizing t₀ k₀ with
  | zero => simp [pathCostFloor]
  | succ P ih =>
    have hsplit : s = Fin.cons (s 0) (fun i => s i.succ) := (Fin.cons_self_tail s).symm
    rw [hsplit, pathCostFloor_cons]
    have h1 : (if isWhiteDropFloor m_floor m ξ₀ t₀ k₀ ∧ (s 0).val = 1 then Real.cos (Real.pi / 20) else 1) ≤ 1 := by
      split_ifs
      · exact Real.cos_le_one _
      · exact le_rfl
    have h1_nn : 0 ≤ (if isWhiteDropFloor m_floor m ξ₀ t₀ k₀ ∧ (s 0).val = 1 then Real.cos (Real.pi / 20) else 1) := by
      split_ifs
      · exact le_of_lt cos_pi_div_20_pos_sm
      · norm_num
    have h2 := ih (t₀ + 1) (k₀ + (s 0).val) (fun i => s i.succ)
    have h2_nn : 0 ≤ pathCostFloor m_floor m ξ₀ (t₀ + 1) (k₀ + (s 0).val) (fun i => s i.succ) := by
      unfold pathCostFloor
      exact Finset.prod_nonneg (fun j _ => by
        split_ifs
        · exact le_of_lt cos_pi_div_20_pos_sm
        · norm_num)
    calc _ ≤ 1 * 1 := mul_le_mul h1 h2 h2_nn zero_le_one
      _ = 1 := one_mul 1

private theorem pathCostFloor_nonneg (m_floor m : ℕ) (ξ₀ : ZMod (3 ^ m)) (t₀ k₀ : ℕ) {P : ℕ}
    (s : Fin P → Fin 3) : 0 ≤ pathCostFloor m_floor m ξ₀ t₀ k₀ s := by
  unfold pathCostFloor
  refine Finset.prod_nonneg (fun j _ => ?_)
  split_ifs
  · exact le_of_lt cos_pi_div_20_pos_sm
  · norm_num

private theorem valDropFloor_le_walk_sum {m_floor : ℕ} {G : (m : ℕ) → ZMod (3 ^ m) → ℝ}
    (hG_nn : ∀ m ξ, 0 ≤ G m ξ) (hG_le1 : ∀ m ξ, G m ξ ≤ 1)
    (hG_step : ∀ m, m_floor + 2 ≤ m → ∀ η : ZMod (3 ^ m),
      G m (4 * η) ≤
        (1 / 4 : ℝ) * G m η +
        (1 / 2 : ℝ) * |Real.cos (Real.pi * (η.val : ℝ) / ((3 ^ m : ℕ) : ℝ))| *
          G (m - 1) (projThreePow (m - 1) m (Nat.sub_le m 1) η) +
        (1 / 4 : ℝ) * G (m - 2) (projThreePow (m - 2) m (Nat.sub_le m 2) η))
    (m : ℕ) (ξ₀ : ZMod (3 ^ m)) (P : ℕ) :
    ∀ t₀ k₀ : ℕ,
      valDropFloor m_floor G m ξ₀ t₀ k₀ ≤
        ∑ s : Fin P → Fin 3,
          pathWeight s * pathCostFloor m_floor m ξ₀ t₀ k₀ s *
            valDropFloor m_floor G m ξ₀ (t₀ + P) (k₀ + prefixDrop s P) := by
  induction P with
  | zero =>
    intro t₀ k₀
    have hcard : (Finset.univ : Finset (Fin 0 → Fin 3)) = {Fin.elim0} := by
      ext s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext i; exact Fin.elim0 i
    rw [hcard, Finset.sum_singleton]
    simp [pathWeight, pathCostFloor, prefixDrop_zero]
  | succ P ih =>
    intro t₀ k₀
    have hstep := valDropFloor_step_le hG_nn hG_le1 hG_step m ξ₀ t₀ k₀
    have ih0 := ih (t₀ + 1) k₀
    have ih1 := ih (t₀ + 1) (k₀ + 1)
    have ih2 := ih (t₀ + 1) (k₀ + 2)
    have hcos_nn : 0 ≤ (if isWhiteDropFloor m_floor m ξ₀ t₀ k₀ then Real.cos (Real.pi / 20) else 1) := by
      split_ifs
      · exact le_of_lt cos_pi_div_20_pos_sm
      · norm_num
    have hcomb :
        valDropFloor m_floor G m ξ₀ t₀ k₀ ≤
          (1 / 4 : ℝ) *
            (∑ s : Fin P → Fin 3, pathWeight s * pathCostFloor m_floor m ξ₀ (t₀ + 1) k₀ s *
              valDropFloor m_floor G m ξ₀ (t₀ + 1 + P) (k₀ + prefixDrop s P)) +
          (1 / 2 : ℝ) *
            (if isWhiteDropFloor m_floor m ξ₀ t₀ k₀ then Real.cos (Real.pi / 20) else 1) *
            (∑ s : Fin P → Fin 3, pathWeight s * pathCostFloor m_floor m ξ₀ (t₀ + 1) (k₀ + 1) s *
              valDropFloor m_floor G m ξ₀ (t₀ + 1 + P) (k₀ + 1 + prefixDrop s P)) +
          (1 / 4 : ℝ) *
            (∑ s : Fin P → Fin 3, pathWeight s * pathCostFloor m_floor m ξ₀ (t₀ + 1) (k₀ + 2) s *
              valDropFloor m_floor G m ξ₀ (t₀ + 1 + P) (k₀ + 2 + prefixDrop s P)) := by
      have h0 := mul_le_mul_of_nonneg_left ih0 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have h1 := mul_le_mul_of_nonneg_left ih1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hcos_nn)
      have h2 := mul_le_mul_of_nonneg_left ih2 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      linarith
    refine le_trans hcomb (le_of_eq ?_)
    symm
    rw [sum_walk_succ]
    have hbranch : ∀ a : Fin 3,
        ∑ s : Fin P → Fin 3,
            pathWeight (Fin.cons a s) * pathCostFloor m_floor m ξ₀ t₀ k₀ (Fin.cons a s) *
              valDropFloor m_floor G m ξ₀ (t₀ + (P + 1)) (k₀ + prefixDrop (Fin.cons a s) (P + 1)) =
          stepWeight a *
            (if isWhiteDropFloor m_floor m ξ₀ t₀ k₀ ∧ a.val = 1 then Real.cos (Real.pi / 20) else 1) *
            ∑ s : Fin P → Fin 3,
              pathWeight s * pathCostFloor m_floor m ξ₀ (t₀ + 1) (k₀ + a.val) s *
                valDropFloor m_floor G m ξ₀ (t₀ + 1 + P) (k₀ + a.val + prefixDrop s P) := by
      intro a
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro s _
      rw [pathWeight_cons, pathCostFloor_cons, prefixDrop_cons_succ]
      have ht : t₀ + (P + 1) = t₀ + 1 + P := by omega
      have hk : k₀ + (a.val + prefixDrop s P) = k₀ + a.val + prefixDrop s P := by omega
      rw [ht, hk]; ring
    rw [hbranch 0, hbranch 1, hbranch 2]
    simp only [stepWeight, Fin.val_zero, Fin.val_one, Fin.val_two, show ¬ ((0 : ℕ) = 1) by decide,
      show ¬ ((2 : ℕ) = 1) by decide, and_false, and_true, ↓reduceIte, add_zero, mul_one]

private theorem valDropFloor_le_weightedMax {m_floor : ℕ} {G : (m : ℕ) → ZMod (3 ^ m) → ℝ}
    {A m : ℕ} {ξ₀ : ZMod (3 ^ m)} (hξ : ¬ ((3 : ZMod (3 ^ m)) ∣ ξ₀)) (t k : ℕ) :
    ((max (m - k) 1 : ℕ) : ℝ) ^ A * valDropFloor m_floor G m ξ₀ t k ≤
      weightedMaxFloor G m_floor A m := by
  by_cases hbd : m - k ≤ m_floor + 1
  · unfold valDropFloor
    simp only [hbd, ↓reduceIte, mul_one]
    have hmax_le : max (m - k) 1 ≤ m_floor + 1 := max_le hbd (by omega)
    have hpow : ((max (m - k) 1 : ℕ) : ℝ) ^ A ≤ ((m_floor + 1 : ℕ) : ℝ) ^ A :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hmax_le) A
    exact le_trans hpow (le_trans (le_max_right _ _) (weightedMaxFloor_ge_base G m_floor A m))
  · have hmax : max (m - k) 1 = m - k := max_eq_left (by omega)
    unfold valDropFloor
    simp only [hbd, ↓reduceIte, hmax]
    have hprim : ¬ ((3 : ZMod (3 ^ (m - k))) ∣ freqDrop m ξ₀ t k) :=
      not_three_dvd_freqDrop hξ (by omega)
    have hle1 : G (m - k) (freqDrop m ξ₀ t k) ≤ maxPrimFloor G (m - k) := le_maxPrimFloor hprim
    have hle2 : ((m - k : ℕ) : ℝ) ^ A * G (m - k) (freqDrop m ξ₀ t k) ≤
        ((m - k : ℕ) : ℝ) ^ A * maxPrimFloor G (m - k) :=
      mul_le_mul_of_nonneg_left hle1 (by positivity)
    exact le_trans hle2 (pow_mul_maxPrimFloor_le_weightedMaxFloor G m_floor A (by omega) (Nat.sub_le m k))

private theorem bernoulli_height_ratio_sm {A K m s : ℕ} (hK : 1 ≤ K) (hm : 1 ≤ m)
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

private theorem pow_mul_valDropFloor_le_of_drop_le {m_floor : ℕ} {G : (m : ℕ) → ZMod (3 ^ m) → ℝ}
    (hG_nn : ∀ m ξ, 0 ≤ G m ξ) {A K m s : ℕ} {ξ₀ : ZMod (3 ^ m)}
    (hξ : ¬ ((3 : ZMod (3 ^ m)) ∣ ξ₀)) (hK : 2 ≤ K) (hA : 1 ≤ A) (hm : 1 ≤ m)
    (hbound : K * A * s ≤ m) {t k : ℕ} (hk : k ≤ s) :
    (1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDropFloor m_floor G m ξ₀ t k) ≤
      weightedMaxFloor G m_floor A m := by
  have hKA : 2 ≤ K * A := by nlinarith
  have hs_lt : s < m := by nlinarith
  have hbern := bernoulli_height_ratio_sm (by omega : 1 ≤ K) hm hbound
  have hratio_le : (((m - s : ℕ) : ℝ) / (m : ℝ)) ^ A ≤
      (((max (m - k) 1 : ℕ) : ℝ) / (m : ℝ)) ^ A := by
    apply pow_le_pow_left₀ (by positivity)
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hnat : m - s ≤ max (m - k) 1 := le_trans (by omega : m - s ≤ m - k) (le_max_left _ _)
    exact_mod_cast hnat
  have h1 : 1 - 1 / (K : ℝ) ≤ (((max (m - k) 1 : ℕ) : ℝ) / (m : ℝ)) ^ A :=
    le_trans hbern hratio_le
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hval_nn : 0 ≤ (m : ℝ) ^ A * valDropFloor m_floor G m ξ₀ t k :=
    mul_nonneg (by positivity) (valDropFloor_nonneg hG_nn m ξ₀ t k)
  calc
    (1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDropFloor m_floor G m ξ₀ t k)
        ≤ ((((max (m - k) 1 : ℕ) : ℝ) / (m : ℝ)) ^ A) * ((m : ℝ) ^ A * valDropFloor m_floor G m ξ₀ t k) :=
          mul_le_mul_of_nonneg_right h1 hval_nn
    _ = ((max (m - k) 1 : ℕ) : ℝ) ^ A * valDropFloor m_floor G m ξ₀ t k := by
          rw [div_pow]
          have hmA : (m : ℝ) ^ A ≠ 0 := by positivity
          field_simp
    _ ≤ weightedMaxFloor G m_floor A m := valDropFloor_le_weightedMax hξ t k

private theorem case1_white_contraction_floor {m_floor : ℕ} {G : (m : ℕ) → ZMod (3 ^ m) → ℝ}
    (hG_nn : ∀ m ξ, 0 ≤ G m ξ) (hG_le1 : ∀ m ξ, G m ξ ≤ 1)
    (hG_step : ∀ m, m_floor + 2 ≤ m → ∀ η : ZMod (3 ^ m),
      G m (4 * η) ≤
        (1 / 4 : ℝ) * G m η +
        (1 / 2 : ℝ) * |Real.cos (Real.pi * (η.val : ℝ) / ((3 ^ m : ℕ) : ℝ))| *
          G (m - 1) (projThreePow (m - 1) m (Nat.sub_le m 1) η) +
        (1 / 4 : ℝ) * G (m - 2) (projThreePow (m - 2) m (Nat.sub_le m 2) η))
    {A K m : ℕ} {ξ₀ : ZMod (3 ^ m)}
    (hξ : ¬ ((3 : ZMod (3 ^ m)) ∣ ξ₀)) (hA : 1 ≤ A) (hK : 4 ≤ K)
    (hK_delta : 1 / (K : ℝ) < (1 - gamma20) / 4)
    (hm : K * A * 2 ≤ m) (hm_fl : m_floor + 2 ≤ m) (hwhite : isWhiteDrop m ξ₀ 0 0) :
    (m : ℝ) ^ A * valDropFloor m_floor G m ξ₀ 0 0 ≤
      (1 - (1 - gamma20) / 8) * weightedMaxFloor G m_floor A m := by
  have hKA : 4 ≤ K * A := by nlinarith
  have hm1 : 1 ≤ m := by nlinarith
  have hwf : isWhiteDropFloor m_floor m ξ₀ 0 0 := ⟨by omega, hwhite⟩
  have hstep := valDropFloor_step_le hG_nn hG_le1 hG_step m ξ₀ 0 0
  simp only [hwf, ↓reduceIte, zero_add] at hstep
  have hKpos : (0 : ℝ) < 1 - 1 / (K : ℝ) := by
    have : (1 : ℝ) / (K : ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith
    linarith
  have hb0 := pow_mul_valDropFloor_le_of_drop_le (m_floor := m_floor) hG_nn hξ (by omega) hA hm1 hm
    (t := 1) (k := 0) (by omega)
  have hb1 := pow_mul_valDropFloor_le_of_drop_le (m_floor := m_floor) hG_nn hξ (by omega) hA hm1 hm
    (t := 1) (k := 1) (by omega)
  have hb2 := pow_mul_valDropFloor_le_of_drop_le (m_floor := m_floor) hG_nn hξ (by omega) hA hm1 hm
    (t := 1) (k := 2) (by omega)
  have hmul : (1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDropFloor m_floor G m ξ₀ 0 0) ≤
      gamma20 * weightedMaxFloor G m_floor A m := by
    have hcos_nn : 0 ≤ Real.cos (Real.pi / 20) := le_of_lt cos_pi_div_20_pos_sm
    have hscale :
        (1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDropFloor m_floor G m ξ₀ 0 0) ≤
          (1 / 4 : ℝ) * ((1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDropFloor m_floor G m ξ₀ 1 0)) +
            (1 / 2 : ℝ) * Real.cos (Real.pi / 20) *
              ((1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDropFloor m_floor G m ξ₀ 1 1)) +
            (1 / 4 : ℝ) * ((1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDropFloor m_floor G m ξ₀ 1 2)) := by
      have hmA_nn : 0 ≤ (1 - 1 / (K : ℝ)) * (m : ℝ) ^ A := mul_nonneg (le_of_lt hKpos) (by positivity)
      have := mul_le_mul_of_nonneg_left hstep hmA_nn
      linarith
    have hmid := mul_le_mul_of_nonneg_left hb1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hcos_nn)
    unfold gamma20; linarith
  have hδ0 : 0 < 1 - gamma20 := sub_pos.mpr gamma20_lt_one
  have hδ1 : 1 - gamma20 < 1 := by linarith [gamma20_pos]
  have hcomp : gamma20 ≤ (1 - 1 / (K : ℝ)) * (1 - (1 - gamma20) / 8) := by nlinarith
  have hM_nn : 0 ≤ weightedMaxFloor G m_floor A m := le_of_lt (weightedMaxFloor_pos G m_floor A m)
  have hfinal : (1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDropFloor m_floor G m ξ₀ 0 0) ≤
      (1 - 1 / (K : ℝ)) * ((1 - (1 - gamma20) / 8) * weightedMaxFloor G m_floor A m) := by
    calc (1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDropFloor m_floor G m ξ₀ 0 0)
        ≤ gamma20 * weightedMaxFloor G m_floor A m := hmul
      _ ≤ ((1 - 1 / (K : ℝ)) * (1 - (1 - gamma20) / 8)) * weightedMaxFloor G m_floor A m :=
          mul_le_mul_of_nonneg_right hcomp hM_nn
      _ = (1 - 1 / (K : ℝ)) * ((1 - (1 - gamma20) / 8) * weightedMaxFloor G m_floor A m) := by ring
  exact le_of_mul_le_mul_left hfinal hKpos

private theorem case2_small_black_contraction_floor {m_floor : ℕ} {G : (m : ℕ) → ZMod (3 ^ m) → ℝ}
    (hG_nn : ∀ m ξ, 0 ≤ G m ξ) (hG_le1 : ∀ m ξ, G m ξ ≤ 1)
    (hG_step : ∀ m, m_floor + 2 ≤ m → ∀ η : ZMod (3 ^ m),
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
    (hnd : ¬ ((4 : ℤ) ∣ w₀))
    (hm_short : K * A * (2 * d + 4) ≤ m) (hm_fl : 20 * (m_floor + 3) ≤ m) :
    (m : ℝ) ^ A * valDropFloor m_floor G m ξ₀ 0 0 ≤
      (1 - (1 - gamma20) / 8) * weightedMaxFloor G m_floor A m := by
  have hKA : 4 ≤ K * A := by nlinarith
  have hm1 : 1 ≤ m := by nlinarith
  have hKpos : (0 : ℝ) < 1 - 1 / (K : ℝ) := by
    have : (1 : ℝ) / (K : ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith
    linarith
  have hunroll := valDropFloor_le_binom_sum hG_nn hG_le1 hG_step m ξ₀ 0 0 (d + 1)
  simp only [zero_add] at hunroll
  have hterm_all : ∀ k ∈ Finset.range (2 * (d + 1) + 1),
      (1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDropFloor m_floor G m ξ₀ (d + 1) k) ≤
        weightedMaxFloor G m_floor A m := by
    intro k hk
    have hk_le : k ≤ 2 * d + 4 := by rw [Finset.mem_range] at hk; omega
    exact pow_mul_valDropFloor_le_of_drop_le hG_nn hξ (by omega) hA hm1 hm_short hk_le
  have hterm_white : ∀ k ∈ Finset.range (d + 2),
      (1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDropFloor m_floor G m ξ₀ (d + 1) k) ≤
        gamma20 * weightedMaxFloor G m_floor A m := by
    intro k hk
    have hk_le : k ≤ d + 1 := by rw [Finset.mem_range] at hk; omega
    have hm_sub : m_floor + 2 ≤ m - k := by
      have : 4 * (2 * d + 4) ≤ m := by nlinarith
      omega
    have hw : isWhiteDrop m ξ₀ (d + 1) k := exit_white_of_drop_le hu0 hsmall0 hnd hk_le (by omega)
    have hwf : isWhiteDropFloor m_floor m ξ₀ (d + 1) k := ⟨hm_sub, hw⟩
    have hst := valDropFloor_step_le hG_nn hG_le1 hG_step m ξ₀ (d + 1) k
    simp only [hwf, ↓reduceIte] at hst
    have hb0 := pow_mul_valDropFloor_le_of_drop_le (m_floor := m_floor) hG_nn hξ (by omega) hA hm1 hm_short
      (t := d + 2) (k := k) (by omega)
    have hb1 := pow_mul_valDropFloor_le_of_drop_le (m_floor := m_floor) hG_nn hξ (by omega) hA hm1 hm_short
      (t := d + 2) (k := k + 1) (by omega)
    have hb2 := pow_mul_valDropFloor_le_of_drop_le (m_floor := m_floor) hG_nn hξ (by omega) hA hm1 hm_short
      (t := d + 2) (k := k + 2) (by omega)
    have hcos_nn : 0 ≤ Real.cos (Real.pi / 20) := le_of_lt cos_pi_div_20_pos_sm
    have hmA_nn : 0 ≤ (1 - 1 / (K : ℝ)) * (m : ℝ) ^ A := mul_nonneg (le_of_lt hKpos) (by positivity)
    have hscale := mul_le_mul_of_nonneg_left hst hmA_nn
    have hmid := mul_le_mul_of_nonneg_left hb1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hcos_nn)
    unfold gamma20; linarith
  have hM_nn : 0 ≤ weightedMaxFloor G m_floor A m := le_of_lt (weightedMaxFloor_pos G m_floor A m)
  have hsplit := (Finset.sum_range_add_sum_Ico
    (fun k => binomProb (d + 1) k * ((1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDropFloor m_floor G m ξ₀ (d + 1) k)))
    (by omega : d + 2 ≤ 2 * (d + 1) + 1)).symm
  have hleft :
      ∑ k ∈ Finset.range (d + 2),
          binomProb (d + 1) k * ((1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDropFloor m_floor G m ξ₀ (d + 1) k)) ≤
        (∑ k ∈ Finset.range (d + 2), binomProb (d + 1) k) * (gamma20 * weightedMaxFloor G m_floor A m) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left (hterm_white k hk) (binomProb_nonneg _ _))
  have hright :
      ∑ k ∈ Finset.Ico (d + 2) (2 * (d + 1) + 1),
          binomProb (d + 1) k * ((1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDropFloor m_floor G m ξ₀ (d + 1) k)) ≤
        (∑ k ∈ Finset.Ico (d + 2) (2 * (d + 1) + 1), binomProb (d + 1) k) * weightedMaxFloor G m_floor A m := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun k hk =>
      mul_le_mul_of_nonneg_left (hterm_all k (Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2))
        (binomProb_nonneg _ _))
  set p := ∑ k ∈ Finset.range (d + 2), binomProb (d + 1) k
  have hp_ge : (1 / 2 : ℝ) ≤ p := binomProb_half_ge (d + 1)
  have hsum1 : p + ∑ k ∈ Finset.Ico (d + 2) (2 * (d + 1) + 1), binomProb (d + 1) k = 1 := by
    have := (Finset.sum_range_add_sum_Ico (fun k => binomProb (d + 1) k)
      (by omega : d + 2 ≤ 2 * (d + 1) + 1)).symm
    rw [sum_binomProb_eq_one] at this; exact this.symm
  have hcomb : (1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDropFloor m_floor G m ξ₀ 0 0) ≤
      ((1 + gamma20) / 2) * weightedMaxFloor G m_floor A m := by
    have h1 : (1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDropFloor m_floor G m ξ₀ 0 0) ≤
        ∑ k ∈ Finset.range (2 * (d + 1) + 1),
          binomProb (d + 1) k * ((1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDropFloor m_floor G m ξ₀ (d + 1) k)) := by
      have hmA_nn : 0 ≤ (1 - 1 / (K : ℝ)) * (m : ℝ) ^ A := mul_nonneg (le_of_lt hKpos) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hunroll hmA_nn
      rw [Finset.mul_sum] at hmul
      calc (1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDropFloor m_floor G m ξ₀ 0 0)
          = (1 - 1 / (K : ℝ)) * (m : ℝ) ^ A * valDropFloor m_floor G m ξ₀ 0 0 := by ring
        _ ≤ ∑ k ∈ Finset.range (2 * (d + 1) + 1),
              (1 - 1 / (K : ℝ)) * (m : ℝ) ^ A * (binomProb (d + 1) k * valDropFloor m_floor G m ξ₀ (d + 1) k) := hmul
        _ = _ := by apply Finset.sum_congr rfl; intro k _; ring
    have hδ0 : 0 < 1 - gamma20 := sub_pos.mpr gamma20_lt_one
    have hlin : p * gamma20 + (1 - p) ≤ (1 + gamma20) / 2 := by nlinarith
    have h2 : p * (gamma20 * weightedMaxFloor G m_floor A m) +
        (∑ k ∈ Finset.Ico (d + 2) (2 * (d + 1) + 1), binomProb (d + 1) k) * weightedMaxFloor G m_floor A m ≤
        ((1 + gamma20) / 2) * weightedMaxFloor G m_floor A m := by
      have hq : ∑ k ∈ Finset.Ico (d + 2) (2 * (d + 1) + 1), binomProb (d + 1) k = 1 - p := by linarith
      rw [hq]
      nlinarith
    linarith
  have hδ0 : 0 < 1 - gamma20 := sub_pos.mpr gamma20_lt_one
  have hδ1 : 1 - gamma20 < 1 := by linarith [gamma20_pos]
  have hcomp : (1 + gamma20) / 2 ≤ (1 - 1 / (K : ℝ)) * (1 - (1 - gamma20) / 8) := by nlinarith
  have hfinal : (1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDropFloor m_floor G m ξ₀ 0 0) ≤
      (1 - 1 / (K : ℝ)) * ((1 - (1 - gamma20) / 8) * weightedMaxFloor G m_floor A m) := by
    calc (1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDropFloor m_floor G m ξ₀ 0 0)
        ≤ ((1 + gamma20) / 2) * weightedMaxFloor G m_floor A m := hcomb
      _ ≤ ((1 - 1 / (K : ℝ)) * (1 - (1 - gamma20) / 8)) * weightedMaxFloor G m_floor A m :=
          mul_le_mul_of_nonneg_right hcomp hM_nn
      _ = (1 - 1 / (K : ℝ)) * ((1 - (1 - gamma20) / 8) * weightedMaxFloor G m_floor A m) := by ring
  exact le_of_mul_le_mul_left hfinal hKpos

private theorem pathCostFloor_eq_pathCost_of_lt_tail {m_floor m t₀ k₀ P : ℕ}
    {ξ₀ : ZMod (3 ^ m)} {s : Fin P → Fin 3}
    (hm_fl : 20 * (m_floor + 3) ≤ m) (hnt : k₀ + prefixDrop s P < 19 * m / 20) :
    pathCostFloor m_floor m ξ₀ t₀ k₀ s = pathCost m ξ₀ t₀ k₀ s := by
  unfold pathCostFloor pathCost
  apply Finset.prod_congr rfl; intro j _
  have hmono : prefixDrop s j.val ≤ prefixDrop s P := prefixDrop_mono s (le_of_lt j.isLt)
  have hge : m_floor + 2 ≤ m - (k₀ + prefixDrop s j.val) := by omega
  have hiff : isWhiteDropFloor m_floor m ξ₀ (t₀ + j.val) (k₀ + prefixDrop s j.val) ↔
      isWhiteDrop m ξ₀ (t₀ + j.val) (k₀ + prefixDrop s j.val) :=
    ⟨fun h => h.2, fun h => ⟨hge, h⟩⟩
  simp only [hiff]

private theorem case3_martingale_split_floor {m_floor : ℕ} {G : (m : ℕ) → ZMod (3 ^ m) → ℝ}
    (hG_nn : ∀ m ξ, 0 ≤ G m ξ) (hG_le1 : ∀ m ξ, G m ξ ≤ 1)
    (hG_step : ∀ m, m_floor + 2 ≤ m → ∀ η : ZMod (3 ^ m),
      G m (4 * η) ≤
        (1 / 4 : ℝ) * G m η +
        (1 / 2 : ℝ) * |Real.cos (Real.pi * (η.val : ℝ) / ((3 ^ m : ℕ) : ℝ))| *
          G (m - 1) (projThreePow (m - 1) m (Nat.sub_le m 1) η) +
        (1 / 4 : ℝ) * G (m - 2) (projThreePow (m - 2) m (Nat.sub_le m 2) η))
    {A L m d P : ℕ} {ξ₀ : ZMod (3 ^ m)}
    (hξ : ¬ ((3 : ZMod (3 ^ m)) ∣ ξ₀)) (hm_fl : 20 * (m_floor + 3) ≤ m) :
    (m : ℝ) ^ A * valDropFloor m_floor G m ξ₀ 0 0 ≤
      ((m : ℝ) ^ A * badProb (d + 1 + P) (19 * m / 20) +
        (20 : ℝ) ^ A * gamma20 ^ L +
        (20 : ℝ) ^ A *
          ∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k *
            ∑ s ∈ Finset.univ.filter (fun s : Fin P → Fin 3 =>
              k + prefixDrop s P < 19 * m / 20 ∧ whiteCount m ξ₀ (d + 1) k s < L),
              pathWeight s) *
        weightedMaxFloor G m_floor A m := by
  let g_tail : ℕ := 19 * m / 20
  have hunroll1 := valDropFloor_le_binom_sum hG_nn hG_le1 hG_step m ξ₀ 0 0 (d + 1)
  simp only [zero_add] at hunroll1
  have hunroll2 :
      valDropFloor m_floor G m ξ₀ 0 0 ≤
        ∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k *
          (∑ s : Fin P → Fin 3,
            pathWeight s * pathCostFloor m_floor m ξ₀ (d + 1) k s *
              valDropFloor m_floor G m ξ₀ (d + 1 + P) (k + prefixDrop s P)) := by
    refine le_trans hunroll1 (Finset.sum_le_sum fun k _ => ?_)
    exact mul_le_mul_of_nonneg_left
      (valDropFloor_le_walk_sum hG_nn hG_le1 hG_step m ξ₀ P (d + 1) k) (binomProb_nonneg _ _)
  let T_k : ℕ → ℝ := fun k =>
    ∑ s ∈ Finset.univ.filter (fun s : Fin P → Fin 3 => g_tail ≤ k + prefixDrop s P), pathWeight s
  let W_k : ℕ → ℝ := fun k =>
    ∑ s ∈ Finset.univ.filter (fun s : Fin P → Fin 3 =>
      k + prefixDrop s P < g_tail ∧ whiteCount m ξ₀ (d + 1) k s < L), pathWeight s
  have hsplit_inner : ∀ k ∈ Finset.range (2 * (d + 1) + 1),
      (m : ℝ) ^ A *
          ∑ s : Fin P → Fin 3,
            pathWeight s * pathCostFloor m_floor m ξ₀ (d + 1) k s *
              valDropFloor m_floor G m ξ₀ (d + 1 + P) (k + prefixDrop s P) ≤
        ((m : ℝ) ^ A * T_k k + (20 : ℝ) ^ A * (gamma20 ^ L + W_k k)) *
          weightedMaxFloor G m_floor A m := by
    intro k _
    let Q := Finset.univ.filter (fun s : Fin P → Fin 3 => k + prefixDrop s P < g_tail)
    let Q_tail := Finset.univ.filter (fun s : Fin P → Fin 3 => ¬ k + prefixDrop s P < g_tail)
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin P → Fin 3))
      (fun s => k + prefixDrop s P < g_tail)
      (fun s => pathWeight s * pathCostFloor m_floor m ξ₀ (d + 1) k s *
        valDropFloor m_floor G m ξ₀ (d + 1 + P) (k + prefixDrop s P))).symm
    have htail_le :
        (m : ℝ) ^ A * ∑ s ∈ Q_tail,
            pathWeight s * pathCostFloor m_floor m ξ₀ (d + 1) k s *
              valDropFloor m_floor G m ξ₀ (d + 1 + P) (k + prefixDrop s P) ≤
          (m : ℝ) ^ A * T_k k * weightedMaxFloor G m_floor A m := by
      have hterm : ∀ s ∈ Q_tail,
          pathWeight s * pathCostFloor m_floor m ξ₀ (d + 1) k s *
            valDropFloor m_floor G m ξ₀ (d + 1 + P) (k + prefixDrop s P) ≤ pathWeight s := by
        intro s _
        have h1 : pathCostFloor m_floor m ξ₀ (d + 1) k s *
            valDropFloor m_floor G m ξ₀ (d + 1 + P) (k + prefixDrop s P) ≤ 1 := by
          calc pathCostFloor m_floor m ξ₀ (d + 1) k s *
                valDropFloor m_floor G m ξ₀ (d + 1 + P) (k + prefixDrop s P)
              ≤ 1 * 1 := mul_le_mul (pathCostFloor_le_one _ _ _ _ _ _)
                (valDropFloor_le_one hG_le1 _ _ _ _) (valDropFloor_nonneg hG_nn _ _ _ _) zero_le_one
            _ = 1 := one_mul 1
        calc pathWeight s * pathCostFloor m_floor m ξ₀ (d + 1) k s *
              valDropFloor m_floor G m ξ₀ (d + 1 + P) (k + prefixDrop s P)
            = pathWeight s * (pathCostFloor m_floor m ξ₀ (d + 1) k s *
                valDropFloor m_floor G m ξ₀ (d + 1 + P) (k + prefixDrop s P)) := by ring
          _ ≤ pathWeight s * 1 := mul_le_mul_of_nonneg_left h1 (pathWeight_nonneg s)
          _ = pathWeight s := mul_one _
      have hsum_le : ∑ s ∈ Q_tail,
          pathWeight s * pathCostFloor m_floor m ξ₀ (d + 1) k s *
            valDropFloor m_floor G m ξ₀ (d + 1 + P) (k + prefixDrop s P) ≤ T_k k := by
        refine le_trans (Finset.sum_le_sum hterm) (le_of_eq ?_)
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext s; simp only [Q_tail, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      have hM1 : (1 : ℝ) ≤ weightedMaxFloor G m_floor A m := weightedMaxFloor_ge_one G m_floor A m
      have hTk_nn : 0 ≤ T_k k := Finset.sum_nonneg (fun s _ => pathWeight_nonneg s)
      calc (m : ℝ) ^ A * ∑ s ∈ Q_tail,
            pathWeight s * pathCostFloor m_floor m ξ₀ (d + 1) k s *
              valDropFloor m_floor G m ξ₀ (d + 1 + P) (k + prefixDrop s P)
          ≤ (m : ℝ) ^ A * T_k k := mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (m : ℝ) ^ A * T_k k * 1 := (mul_one _).symm
        _ ≤ (m : ℝ) ^ A * T_k k * weightedMaxFloor G m_floor A m :=
              mul_le_mul_of_nonneg_left hM1 (mul_nonneg (by positivity) hTk_nn)
    have hmain_le :
        (m : ℝ) ^ A * ∑ s ∈ Q,
            pathWeight s * pathCostFloor m_floor m ξ₀ (d + 1) k s *
              valDropFloor m_floor G m ξ₀ (d + 1 + P) (k + prefixDrop s P) ≤
          (20 : ℝ) ^ A * (gamma20 ^ L + W_k k) * weightedMaxFloor G m_floor A m := by
      have hterm : ∀ s ∈ Q,
          (m : ℝ) ^ A * (pathWeight s * pathCostFloor m_floor m ξ₀ (d + 1) k s *
            valDropFloor m_floor G m ξ₀ (d + 1 + P) (k + prefixDrop s P)) ≤
          (20 : ℝ) ^ A * (pathWeight s * pathCost m ξ₀ (d + 1) k s) *
            weightedMaxFloor G m_floor A m := by
        intro s hs
        have hlt : k + prefixDrop s P < g_tail := (Finset.mem_filter.mp hs).2
        have hpc_eq : pathCostFloor m_floor m ξ₀ (d + 1) k s = pathCost m ξ₀ (d + 1) k s :=
          pathCostFloor_eq_pathCost_of_lt_tail hm_fl hlt
        rw [hpc_eq]
        have hrem : m ≤ 20 * max (m - (k + prefixDrop s P)) 1 := by
          have : m - (k + prefixDrop s P) ≤ max (m - (k + prefixDrop s P)) 1 := le_max_left _ _
          dsimp only [g_tail] at hlt; omega
        have hpow_le : (m : ℝ) ^ A ≤ (20 : ℝ) ^ A * ((max (m - (k + prefixDrop s P)) 1 : ℕ) : ℝ) ^ A := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (Nat.cast_nonneg m) (by exact_mod_cast hrem) A
        have hval_bd := valDropFloor_le_weightedMax (m_floor := m_floor) (G := G) (A := A)
          hξ (d + 1 + P) (k + prefixDrop s P)
        have hpw_nn : 0 ≤ pathWeight s * pathCost m ξ₀ (d + 1) k s :=
          mul_nonneg (pathWeight_nonneg s) (pathCost_nonneg m ξ₀ (d + 1) k s)
        have hv_nn : 0 ≤ valDropFloor m_floor G m ξ₀ (d + 1 + P) (k + prefixDrop s P) :=
          valDropFloor_nonneg hG_nn _ _ _ _
        calc (m : ℝ) ^ A * (pathWeight s * pathCost m ξ₀ (d + 1) k s *
                valDropFloor m_floor G m ξ₀ (d + 1 + P) (k + prefixDrop s P))
            = (pathWeight s * pathCost m ξ₀ (d + 1) k s) *
                ((m : ℝ) ^ A * valDropFloor m_floor G m ξ₀ (d + 1 + P) (k + prefixDrop s P)) := by ring
          _ ≤ (pathWeight s * pathCost m ξ₀ (d + 1) k s) *
                ((20 : ℝ) ^ A * (((max (m - (k + prefixDrop s P)) 1 : ℕ) : ℝ) ^ A *
                  valDropFloor m_floor G m ξ₀ (d + 1 + P) (k + prefixDrop s P))) := by
                apply mul_le_mul_of_nonneg_left _ hpw_nn
                calc (m : ℝ) ^ A * valDropFloor m_floor G m ξ₀ (d + 1 + P) (k + prefixDrop s P)
                    ≤ ((20 : ℝ) ^ A * ((max (m - (k + prefixDrop s P)) 1 : ℕ) : ℝ) ^ A) *
                        valDropFloor m_floor G m ξ₀ (d + 1 + P) (k + prefixDrop s P) :=
                          mul_le_mul_of_nonneg_right hpow_le hv_nn
                  _ = _ := by ring
          _ ≤ (pathWeight s * pathCost m ξ₀ (d + 1) k s) *
                ((20 : ℝ) ^ A * weightedMaxFloor G m_floor A m) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hval_bd (by positivity)) hpw_nn
          _ = (20 : ℝ) ^ A * (pathWeight s * pathCost m ξ₀ (d + 1) k s) *
                weightedMaxFloor G m_floor A m := by ring
      have hsum_Q :
          (m : ℝ) ^ A * ∑ s ∈ Q,
              pathWeight s * pathCostFloor m_floor m ξ₀ (d + 1) k s *
                valDropFloor m_floor G m ξ₀ (d + 1 + P) (k + prefixDrop s P) ≤
            (20 : ℝ) ^ A * (∑ s ∈ Q, pathWeight s * pathCost m ξ₀ (d + 1) k s) *
              weightedMaxFloor G m_floor A m := by
        rw [Finset.mul_sum]
        refine le_trans (Finset.sum_le_sum hterm) (le_of_eq ?_)
        rw [Finset.mul_sum, Finset.sum_mul]
      have hmart : ∑ s ∈ Q, pathWeight s * pathCost m ξ₀ (d + 1) k s ≤ gamma20 ^ L + W_k k := by
        have hraw := sum_pathCost_le_gamma_pow_add m ξ₀ (d + 1) k L (P := P)
          (fun s => k + prefixDrop s P < g_tail)
        convert hraw using 1
        · exact Finset.sum_congr (by ext s; simp [Q]) (fun _ _ => rfl)
        · congr 1
          exact Finset.sum_congr (by ext s; simp) (fun _ _ => rfl)
      exact le_trans hsum_Q
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmart (by positivity))
          (le_of_lt (weightedMaxFloor_pos G m_floor A m)))
    rw [hpart, mul_add]
    linarith
  have htail_id :
      ∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k * T_k k =
        badProb (d + 1 + P) g_tail := by
    have h1 := sum_binom_pathWeight_totalDrop (d + 1) P P le_rfl
      (fun r => if g_tail ≤ r then (1 : ℝ) else 0)
    have h2 : ∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k * T_k k =
        ∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k *
          ∑ s : Fin P → Fin 3, pathWeight s * (if g_tail ≤ k + prefixDrop s P then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl; intro k _
      congr 1; dsimp only [T_k]; rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro s _; split_ifs <;> ring
    rw [h2, h1, ← sum_binomProb_tail_eq_badProb, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro r _; split_ifs <;> ring
  have hsum_step :
      (m : ℝ) ^ A * valDropFloor m_floor G m ξ₀ 0 0 ≤
        ∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k *
          (((m : ℝ) ^ A * T_k k + (20 : ℝ) ^ A * (gamma20 ^ L + W_k k)) *
            weightedMaxFloor G m_floor A m) := by
    calc (m : ℝ) ^ A * valDropFloor m_floor G m ξ₀ 0 0
        ≤ (m : ℝ) ^ A *
            ∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k *
              (∑ s : Fin P → Fin 3,
                pathWeight s * pathCostFloor m_floor m ξ₀ (d + 1) k s *
                  valDropFloor m_floor G m ξ₀ (d + 1 + P) (k + prefixDrop s P)) :=
          mul_le_mul_of_nonneg_left hunroll2 (by positivity)
      _ = ∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k *
            ((m : ℝ) ^ A * ∑ s : Fin P → Fin 3,
              pathWeight s * pathCostFloor m_floor m ξ₀ (d + 1) k s *
                valDropFloor m_floor G m ξ₀ (d + 1 + P) (k + prefixDrop s P)) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
      _ ≤ _ := Finset.sum_le_sum (fun k hk =>
          mul_le_mul_of_nonneg_left (hsplit_inner k hk) (binomProb_nonneg _ _))
  have hsum_eq :
      ∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k *
          (((m : ℝ) ^ A * T_k k + (20 : ℝ) ^ A * (gamma20 ^ L + W_k k)) *
            weightedMaxFloor G m_floor A m) =
        ((m : ℝ) ^ A * (∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k * T_k k) +
          (20 : ℝ) ^ A * gamma20 ^ L *
            (∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k) +
          (20 : ℝ) ^ A *
            (∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k * W_k k)) *
          weightedMaxFloor G m_floor A m := by
    have hrew : ∀ k, binomProb (d + 1) k *
        (((m : ℝ) ^ A * T_k k + (20 : ℝ) ^ A * (gamma20 ^ L + W_k k)) *
          weightedMaxFloor G m_floor A m) =
        ((m : ℝ) ^ A * weightedMaxFloor G m_floor A m) * (binomProb (d + 1) k * T_k k) +
          ((20 : ℝ) ^ A * gamma20 ^ L * weightedMaxFloor G m_floor A m) * binomProb (d + 1) k +
          ((20 : ℝ) ^ A * weightedMaxFloor G m_floor A m) * (binomProb (d + 1) k * W_k k) := by
      intro k; ring
    simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  rw [hsum_eq, htail_id, sum_binomProb_eq_one, mul_one] at hsum_step
  exact hsum_step

private theorem case3Start_mono_sm (A L : ℕ) {i j : ℕ} (h : i ≤ j) :
    case3Start A L i ≤ case3Start A L j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (Nat.le_add_right _ _)

private theorem exists_deepBlack_of_whiteCount_lt_sm {A L m d k : ℕ} {ξ₀ : ZMod (3 ^ m)}
    (s : Fin (case3Start A L L) → Fin 3) (hbd : k + prefixDrop s (case3Start A L L) + 2 ≤ m)
    (hcnt : whiteCount m ξ₀ (d + 1) k s < L) :
    ∃ i < L, isDeepBlack m ξ₀ (d + 1 + case3Start A L i) (case3Width A L i - 1)
      (k + prefixDrop s (case3Start A L i)) := by
  by_contra hnone; push Not at hnone
  have hex : ∀ i : Fin L, ∃ p : Fin (case3Start A L L),
      case3Start A L i.val ≤ p.val ∧ p.val < case3Start A L (i.val + 1) ∧
        isWhiteDrop m ξ₀ (d + 1 + p.val) (k + prefixDrop s p.val) := by
    intro i; by_contra hno; push Not at hno
    have haW : case3Start A L i.val + case3Width A L i.val ≤ case3Start A L L := by
      change case3Start A L (i.val + 1) ≤ case3Start A L L
      exact case3Start_mono_sm A L (by omega)
    have hW1 : 1 ≤ case3Width A L i.val := by unfold case3Width; omega
    have hdb := black_run_rigidity (d + 1) k s hbd hW1 haW (fun j hj => by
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
      have := case3Start_mono_sm A L (by omega : i₁.val + 1 ≤ i₂.val); omega
    · have := hf_hi i₂; have := hf_lo i₁
      have := case3Start_mono_sm A L (by omega : i₂.val + 1 ≤ i₁.val); omega
  have hcard : L ≤ whiteCount m ξ₀ (d + 1) k s := by
    unfold whiteCount
    have hsub : Finset.univ.image f ⊆
        Finset.univ.filter (fun p : Fin (case3Start A L L) =>
          isWhiteDrop m ξ₀ (d + 1 + p.val) (k + prefixDrop s p.val)) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_w i⟩
    calc L = (Finset.univ : Finset (Fin L)).card := by simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ _ := Finset.card_le_card hsub
  omega

private theorem case3_union_bound_sm {A L m d : ℕ} {ξ₀ : ZMod (3 ^ m)} :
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
      rcases exists_deepBlack_of_whiteCount_lt_sm s hbd_s hcond.2 with ⟨i, hiL, hdb⟩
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
      (case3Start_mono_sm A L (le_of_lt hi))
      (fun r => if isDeepBlack m ξ₀ (d + 1 + case3Start A L i) (case3Width A L i - 1) r then (1 : ℝ) else 0)
  exact le_trans hstep1 (le_of_eq (hstep2.trans hstep3))

private theorem case3_per_interval_bound_sm {A L m d i : ℕ} {ξ₀ : ZMod (3 ^ m)} {w₀ : ℤ}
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
  have hai_le_P : ai ≤ P := case3Start_mono_sm A L (le_of_lt hi)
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

private theorem exists_case3_large_black_threshold_floor (A K : ℕ) (hA : 1 ≤ A) (hK : 4 ≤ K) :
    ∃ M₃ : ℕ,
      ∀ (m_floor : ℕ) (G : (m : ℕ) → ZMod (3 ^ m) → ℝ),
        (∀ m ξ, 0 ≤ G m ξ) → (∀ m ξ, G m ξ ≤ 1) →
        (∀ m, m_floor + 2 ≤ m → ∀ η : ZMod (3 ^ m),
          G m (4 * η) ≤
            (1 / 4 : ℝ) * G m η +
            (1 / 2 : ℝ) * |Real.cos (Real.pi * (η.val : ℝ) / ((3 ^ m : ℕ) : ℝ))| *
              G (m - 1) (projThreePow (m - 1) m (Nat.sub_le m 1) η) +
            (1 / 4 : ℝ) * G (m - 2) (projThreePow (m - 2) m (Nat.sub_le m 2) η)) →
        ∀ m : ℕ, M₃ ≤ m → 20 * (m_floor + 3) ≤ m →
          ∀ (ξ₀ : ZMod (3 ^ m)), ¬ ((3 : ZMod (3 ^ m)) ∣ ξ₀) →
            ∀ (d : ℕ) (w₀ : ℤ),
              ((4 : ℤ) ^ d * w₀ : ZMod (3 ^ m)) = freqDrop m ξ₀ 1 0 →
              20 * |(4 : ℤ) ^ d * w₀| < ((3 ^ m : ℕ) : ℤ) →
              ¬ ((4 : ℤ) ∣ w₀) →
              m < K * A * (2 * d + 4) →
              (m : ℝ) ^ A * valDropFloor m_floor G m ξ₀ 0 0 ≤
                (1 / 2 : ℝ) * weightedMaxFloor G m_floor A m := by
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
  refine ⟨M₃, fun m_floor G hG_nn hG_le1 hG_step m hm hm_fl ξ₀ hξ d w₀ hu0 hsmall0 hnd hlarge => ?_⟩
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
          mul_le_mul_of_nonneg_left case3_union_bound_sm (by positivity)
      _ = ∑ i ∈ Finset.range L,
            (20 : ℝ) ^ A *
              ∑ r ∈ Finset.range (2 * (d + 1 + case3Start A L i) + 1),
                binomProb (d + 1 + case3Start A L i) r *
                  (if isDeepBlack m ξ₀ (d + 1 + case3Start A L i) (case3Width A L i - 1) r then
                    (1 : ℝ) else 0) := by rw [Finset.mul_sum]
      _ ≤ ∑ _i ∈ Finset.range L, ((1 / 10 + 1 / 32 + 1 / 10 : ℝ) / (L : ℝ)) :=
          Finset.sum_le_sum (fun i hi =>
            case3_per_interval_bound_sm hL1 (Finset.mem_range.mp hi) hu0 hsmall0 hnd
              hd_9P h93_bd hd_sqrt)
      _ = (L : ℝ) * ((1 / 10 + 1 / 32 + 1 / 10 : ℝ) / (L : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = 1 / 10 + 1 / 32 + 1 / 10 := by
          have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp
  have hmart := case3_martingale_split_floor hG_nn hG_le1 hG_step (A := A) (L := L) (d := d) (P := P) hξ hm_fl
  have htot :
      (m : ℝ) ^ A * badProb (d + 1 + P) (19 * m / 20) +
        (20 : ℝ) ^ A * gamma20 ^ L +
        (20 : ℝ) ^ A *
          ∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k *
            ∑ s ∈ Finset.univ.filter (fun s : Fin P → Fin 3 =>
              k + prefixDrop s P < 19 * m / 20 ∧ whiteCount m ξ₀ (d + 1) k s < L),
              pathWeight s ≤ 1 / 2 := by linarith
  exact le_trans hmart (mul_le_mul_of_nonneg_right htot (le_of_lt (weightedMaxFloor_pos G m_floor A m)))

/-- **Floored Uniform Abstract Proposition 1.17**: for every `A : ℕ`, there exists a universal
constant `C > 0` such that **every** floor `m_floor : ℕ` and **every** family
`G : (m : ℕ) → ZMod (3 ^ m) → ℝ` with `0 ≤ G ≤ 1` satisfying the two-step cosine contraction
for all `m ≥ m_floor + 2` obeys `G m ξ ≤ C * ((m_floor + 1) / m)^A` for all `m ≥ 1`, `3 ∤ ξ`. -/
theorem tao_prop_117_uniform_floor (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m_floor : ℕ) (G : (m : ℕ) → ZMod (3 ^ m) → ℝ),
        (∀ m ξ, 0 ≤ G m ξ) → (∀ m ξ, G m ξ ≤ 1) →
        (∀ m, m_floor + 2 ≤ m → ∀ η : ZMod (3 ^ m),
          G m (4 * η) ≤
            (1 / 4 : ℝ) * G m η +
            (1 / 2 : ℝ) * |Real.cos (Real.pi * (η.val : ℝ) / ((3 ^ m : ℕ) : ℝ))| *
              G (m - 1) (projThreePow (m - 1) m (Nat.sub_le m 1) η) +
            (1 / 4 : ℝ) * G (m - 2) (projThreePow (m - 2) m (Nat.sub_le m 2) η)) →
        ∀ m : ℕ, 1 ≤ m → ∀ ξ : ZMod (3 ^ m), ¬ ((3 : ZMod (3 ^ m)) ∣ ξ) →
          G m ξ ≤ C * (((m_floor + 1 : ℕ) : ℝ) / (m : ℝ)) ^ A := by
  by_cases hA0 : A = 0
  · subst hA0
    refine ⟨1, zero_lt_one, fun _ G _ hG_le1 _ m _ ξ _ => ?_⟩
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
    rcases exists_case3_large_black_threshold_floor A K hA hK4 with ⟨M₃, hM₃⟩
    let C_base : ℕ := 60 + K * A * 2 + M₃
    refine ⟨((C_base : ℝ) ^ A), by positivity, fun m_floor G hG_nn hG_le1 hG_step => ?_⟩
    let m₀ : ℕ := max (max (20 * (m_floor + 3)) (K * A * 2)) M₃
    have hm₀_fl : m_floor + 1 ≤ m₀ := by
      have : 20 * (m_floor + 3) ≤ m₀ := le_trans (le_max_left _ _) (le_max_left _ _)
      omega
    have hm₀_le : m₀ ≤ C_base * (m_floor + 1) := by
      have h1 : 20 * (m_floor + 3) ≤ C_base * (m_floor + 1) := by
        calc 20 * (m_floor + 3) ≤ 60 * (m_floor + 1) := by omega
          _ ≤ C_base * (m_floor + 1) := Nat.mul_le_mul_right _ (by dsimp only [C_base]; omega)
      have h2 : K * A * 2 ≤ C_base * (m_floor + 1) := by
        calc K * A * 2 = (K * A * 2) * 1 := (Nat.mul_one _).symm
          _ ≤ C_base * (m_floor + 1) := Nat.mul_le_mul (by dsimp only [C_base]; omega) (by omega)
      have h3 : M₃ ≤ C_base * (m_floor + 1) := by
        calc M₃ = M₃ * 1 := (Nat.mul_one _).symm
          _ ≤ C_base * (m_floor + 1) := Nat.mul_le_mul (by dsimp only [C_base]; omega) (by omega)
      exact max_le (max_le h1 h2) h3
    have hstep_lt : ∀ m : ℕ, m₀ < m →
        (m : ℝ) ^ A * maxPrimFloor G m < weightedMaxFloor G m_floor A m := by
      intro m hm
      have hm_fl : 20 * (m_floor + 3) ≤ m := by
        have : 20 * (m_floor + 3) ≤ m₀ := le_trans (le_max_left _ _) (le_max_left _ _)
        omega
      have hm_c1 : K * A * 2 ≤ m := by
        have : K * A * 2 ≤ m₀ := le_trans (le_max_right _ _) (le_max_left _ _)
        omega
      have hm_c3 : M₃ ≤ m := by
        have : M₃ ≤ m₀ := le_max_right _ _
        omega
      have hm_pos : (0 : ℝ) < (m : ℝ) ^ A := pow_pos (Nat.cast_pos.mpr (by omega)) A
      have hbound_all : ∀ ξ : ZMod (3 ^ m), ¬ ((3 : ZMod (3 ^ m)) ∣ ξ) →
          G m ξ ≤ ((1 - (1 - gamma20) / 8) * weightedMaxFloor G m_floor A m) / (m : ℝ) ^ A := by
        intro ξ hξ
        rw [le_div_iff₀ hm_pos, mul_comm]
        have hval_eq : valDropFloor m_floor G m ξ 0 0 = G m ξ := by
          unfold valDropFloor
          simp only [Nat.sub_zero, show ¬ m ≤ m_floor + 1 by omega, ↓reduceIte, freqDrop_zero_zero]
        rw [← hval_eq]
        by_cases hwhite : isWhiteDrop m ξ 0 0
        · exact case1_white_contraction_floor hG_nn hG_le1 hG_step hξ hA hK4 hK_delta
            hm_c1 (by omega) hwhite
        · have hsm : isSmallAngle m (freqDrop m ξ 1 0) := by
            by_contra hnsm; exact hwhite ⟨by omega, hnsm⟩
          rcases hsm with ⟨u₀, hu₀_eq, hu₀_small⟩
          have hu₀_ne : u₀ ≠ 0 := black_witness_ne_zero (by omega) hξ hu₀_eq
          rcases exists_pow_four_mul_not_dvd hu₀_ne with ⟨d, w₀, rfl, hnd⟩
          have hu₀_cast : ((4 : ℤ) ^ d * w₀ : ZMod (3 ^ m)) = freqDrop m ξ 1 0 := by
            simpa using hu₀_eq
          by_cases hshort : K * A * (2 * d + 4) ≤ m
          · exact case2_small_black_contraction_floor hG_nn hG_le1 hG_step hξ hA hK4 hK_delta
              hu₀_cast hu₀_small hnd hshort hm_fl
          · have h3 := hM₃ m_floor G hG_nn hG_le1 hG_step m hm_c3 hm_fl ξ hξ d w₀
              hu₀_cast hu₀_small hnd (by omega)
            have hhalf : (1 / 2 : ℝ) ≤ 1 - (1 - gamma20) / 8 := by linarith [gamma20_pos]
            exact le_trans h3 (mul_le_mul_of_nonneg_right hhalf
              (le_of_lt (weightedMaxFloor_pos G m_floor A m)))
      have hmax_le : maxPrimFloor G m ≤
          ((1 - (1 - gamma20) / 8) * weightedMaxFloor G m_floor A m) / (m : ℝ) ^ A :=
        (maxPrimFloor_le_iff (by
          have h1 : 0 ≤ 1 - (1 - gamma20) / 8 := by linarith [gamma20_pos]
          have h2 : 0 ≤ weightedMaxFloor G m_floor A m := le_of_lt (weightedMaxFloor_pos G m_floor A m)
          positivity)).mpr hbound_all
      have hmul_le : (m : ℝ) ^ A * maxPrimFloor G m ≤
          (1 - (1 - gamma20) / 8) * weightedMaxFloor G m_floor A m := by
        have := (le_div_iff₀ hm_pos).mp hmax_le; linarith
      have hM_pos : 0 < weightedMaxFloor G m_floor A m := weightedMaxFloor_pos G m_floor A m
      nlinarith
    have hglobal := weightedMaxFloor_le_of_step_lt hstep_lt
    intro m hm ξ hξ
    have hm₀_ge1 : (1 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ m₀)
    have hnorm_le : (m : ℝ) ^ A * G m ξ ≤ ((C_base : ℝ) * ((m_floor + 1 : ℕ) : ℝ)) ^ A := by
      calc (m : ℝ) ^ A * G m ξ
          ≤ (m : ℝ) ^ A * maxPrimFloor G m := mul_le_mul_of_nonneg_left (le_maxPrimFloor hξ) (by positivity)
        _ ≤ weightedMaxFloor G m_floor A m := pow_mul_maxPrimFloor_le_weightedMaxFloor G m_floor A hm le_rfl
        _ ≤ weightedMaxFloor G m_floor A m₀ := hglobal m
        _ ≤ max 1 ((m₀ : ℝ) ^ A) := weightedMaxFloor_le_pow hG_le1 m_floor A m₀ hm₀_fl
        _ = (m₀ : ℝ) ^ A := max_eq_right (one_le_pow₀ hm₀_ge1)
        _ ≤ ((C_base : ℝ) * ((m_floor + 1 : ℕ) : ℝ)) ^ A := by
            apply pow_le_pow_left₀ (Nat.cast_nonneg m₀) _ A
            exact_mod_cast hm₀_le
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hm_pos A), mul_comm, ← mul_pow]
    exact hnorm_le

/-- **Shifted `θ`-Tilted Superpolynomial Fourier Decay (`tao_prop_117_lifted`)**:
for every `B : ℕ`, there exists a universal `C > 0` such that for ALL `m₀ : ℕ`, `d ≥ 1`, `θ : ℝ`,
and primitive `ξ : ZMod (3 ^ (d + m₀))` (`¬ (3 ∣ ξ)`),
`‖syrCharThetaLifted d (d + m₀) θ ξ‖ ≤ C * ((m₀ + 1) / (d + m₀)) ^ B`. -/
theorem tao_prop_117_lifted (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m₀ d : ℕ), 1 ≤ d → ∀ (θ : ℝ) (ξ : ZMod (3 ^ (d + m₀))),
        ¬ ((3 : ZMod (3 ^ (d + m₀))) ∣ ξ) →
        ‖syrCharThetaLifted d (d + m₀) θ ξ‖ ≤
          C * (((m₀ + 1 : ℕ) : ℝ) / ((d + m₀ : ℕ) : ℝ)) ^ B := by
  obtain ⟨C, hC_pos, hC⟩ := tao_prop_117_uniform_floor B
  refine ⟨C, hC_pos, fun m₀ d hd θ ξ hξ => ?_⟩
  let G : (s : ℕ) → ZMod (3 ^ s) → ℝ := fun s η =>
    if s ≤ m₀ then 1 else ‖syrCharThetaLifted (s - m₀) s θ η‖
  have hG_nn : ∀ s η, 0 ≤ G s η := by
    intro s η; dsimp only [G]; split_ifs
    · norm_num
    · exact norm_nonneg _
  have hG_le1 : ∀ s η, G s η ≤ 1 := by
    intro s η; dsimp only [G]; split_ifs
    · exact le_rfl
    · exact norm_syrCharThetaLifted_le_one _ _ _ _
  have hG_step : ∀ s, m₀ + 2 ≤ s → ∀ η : ZMod (3 ^ s),
      G s (4 * η) ≤
        (1 / 4 : ℝ) * G s η +
        (1 / 2 : ℝ) * |Real.cos (Real.pi * (η.val : ℝ) / ((3 ^ s : ℕ) : ℝ))| *
          G (s - 1) (projThreePow (s - 1) s (Nat.sub_le s 1) η) +
        (1 / 4 : ℝ) * G (s - 2) (projThreePow (s - 2) s (Nat.sub_le s 2) η) := by
    intro s hs η
    have hs_gt : ¬ s ≤ m₀ := by omega
    have hs1_gt : ¬ s - 1 ≤ m₀ := by omega
    have hfour := norm_syrCharThetaLifted_four_mul_le (d := s - m₀) (s := s) (by omega) (by omega) θ η
    dsimp only [G]
    simp only [hs_gt, hs1_gt, ↓reduceIte]
    have hsub1 : s - m₀ - 1 = s - 1 - m₀ := by omega
    have hsub2 : s - m₀ - 2 = s - 2 - m₀ := by omega
    rw [hsub1, hsub2] at hfour
    by_cases hs2 : s - 2 ≤ m₀
    · simp only [hs2, ↓reduceIte]
      have hle2 : ‖syrCharThetaLifted (s - 2 - m₀) (s - 2) θ (projThreePow (s - 2) s (Nat.sub_le s 2) η)‖ ≤ 1 :=
        norm_syrCharThetaLifted_le_one _ _ _ _
      linarith
    · simp only [hs2, ↓reduceIte]
      exact hfour
  have hbd := hC m₀ G hG_nn hG_le1 hG_step (d + m₀) (by omega) ξ hξ
  have hG_eq : G (d + m₀) ξ = ‖syrCharThetaLifted d (d + m₀) θ ξ‖ := by
    dsimp only [G]
    simp only [show ¬ d + m₀ ≤ m₀ by omega, ↓reduceIte, Nat.add_sub_cancel]
  rwa [hG_eq] at hbd

/-- **Uniform High-Frequency Bound for `syrCharThetaLifted`**: for every `B : ℕ`, there exists
`C > 0` such that for ALL `m₀ : ℕ`, `d ≥ 1`, `θ : ℝ`, and ANY `η : ZMod (3 ^ (d + m₀))` with
`¬ (3 ^ m₀ ∣ η)`, `‖syrCharThetaLifted d (d + m₀) θ η‖ ≤ C * ((m₀ + 1) / d) ^ B`. -/
theorem syrCharThetaLifted_high_freq_bound (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m₀ d : ℕ), 1 ≤ d → ∀ (θ : ℝ) (η : ZMod (3 ^ (d + m₀))),
        ¬ ((3 : ZMod (3 ^ (d + m₀))) ^ m₀ ∣ η) →
        ‖syrCharThetaLifted d (d + m₀) θ η‖ ≤
          C * (((m₀ + 1 : ℕ) : ℝ) / (d : ℝ)) ^ B := by
  obtain ⟨C, hC_pos, hC⟩ := tao_prop_117_lifted B
  refine ⟨C, hC_pos, fun m₀ d hd θ η hndvd => ?_⟩
  have hη_ne : η ≠ 0 := by
    intro h0; subst h0; exact hndvd (dvd_zero _)
  -- Extract exact `3`-adic valuation `v < m₀` of `η.val`.
  have hη_pos : 0 < η.val := Nat.pos_of_ne_zero (fun hv => hη_ne ((ZMod.val_eq_zero η).mp hv))
  let v : ℕ := Nat.factorization η.val 3
  have h3v_dvd : 3 ^ v ∣ η.val := Nat.ordProj_dvd η.val 3
  have hv_lt : v < m₀ := by
    by_contra hge; push Not at hge
    apply hndvd
    have h3m_dvd : 3 ^ m₀ ∣ η.val := dvd_trans (Nat.pow_dvd_pow 3 hge) h3v_dvd
    rcases h3m_dvd with ⟨q, hq⟩
    refine ⟨(q : ZMod (3 ^ (d + m₀))), ?_⟩
    have hc : ((η.val : ℕ) : ZMod (3 ^ (d + m₀))) = η := ZMod.natCast_zmod_val η
    rw [← hc, hq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rcases h3v_dvd with ⟨u, hu⟩
  have hu_ndvd : ¬ (3 ∣ u) := by
    intro h3u
    have hpow_dvd : 3 ^ (v + 1) ∣ η.val := by
      rcases h3u with ⟨w, rfl⟩
      exact ⟨w, by rw [hu, pow_succ]; ring⟩
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mp hpow_dvd
    dsimp only [v] at hle; omega
  have hη_eq : η = (3 : ZMod (3 ^ (d + m₀))) ^ v * (u : ZMod (3 ^ (d + m₀))) := by
    have hc : ((η.val : ℕ) : ZMod (3 ^ (d + m₀))) = η := ZMod.natCast_zmod_val η
    rw [← hc, hu, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hη_eq, syrCharThetaLifted_three_pow_mul (by omega : v < d + m₀)]
  set m₀' : ℕ := m₀ - v
  have hsub_eq : d + m₀ - v = d + m₀' := by omega
  let ξ' : ZMod (3 ^ (d + m₀')) := (u : ZMod (3 ^ (d + m₀')))
  have hproj_eq :
      syrCharThetaLifted d (d + m₀ - v) θ
          (projThreePow (d + m₀ - v) (d + m₀) (Nat.sub_le (d + m₀) v) (u : ZMod (3 ^ (d + m₀)))) =
        syrCharThetaLifted d (d + m₀') θ ξ' := by
    have hcast : ∀ (s₁ s₂ : ℕ) (hs : s₁ = s₂) (h1 : s₁ ≤ d + m₀),
        syrCharThetaLifted d s₁ θ (projThreePow s₁ (d + m₀) h1 (u : ZMod (3 ^ (d + m₀)))) =
          syrCharThetaLifted d s₂ θ (u : ZMod (3 ^ s₂)) := by
      rintro s₁ _ rfl h1
      rw [map_natCast]
    exact hcast (d + m₀ - v) (d + m₀') hsub_eq (Nat.sub_le (d + m₀) v)
  rw [hproj_eq]
  have hξ'_prim : ¬ ((3 : ZMod (3 ^ (d + m₀'))) ∣ ξ') := by
    rw [not_three_dvd_iff (by omega : 1 ≤ d + m₀')]
    intro h3dvd
    have h3mod : 3 ∣ 3 ^ (d + m₀') := dvd_pow_self 3 (by omega)
    have hmod_eq : ξ'.val % 3 = u % 3 := by
      dsimp only [ξ']
      rw [ZMod.val_natCast, Nat.mod_mod_of_dvd u h3mod]
    have h3u : 3 ∣ u := Nat.dvd_of_mod_eq_zero (by rw [← hmod_eq]; exact Nat.mod_eq_zero_of_dvd h3dvd)
    exact hu_ndvd h3u
  have hbd := hC m₀' d hd θ ξ' hξ'_prim
  refine le_trans hbd (mul_le_mul_of_nonneg_left ?_ (le_of_lt hC_pos))
  apply pow_le_pow_left₀ (by positivity) _ B
  have hnum : ((m₀' + 1 : ℕ) : ℝ) ≤ ((m₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m₀' + 1 ≤ m₀ + 1)
  have hden : (d : ℝ) ≤ ((d + m₀' : ℕ) : ℝ) := by exact_mod_cast (by omega : d ≤ d + m₀')
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdm_pos : (0 : ℝ) < ((d + m₀' : ℕ) : ℝ) := lt_of_lt_of_le hd_pos hden
  exact le_trans (div_le_div_of_nonneg_right hnum (le_of_lt hdm_pos))
    (div_le_div_of_nonneg_left (by positivity) hd_pos hden)

end FlooredProp117

/-!
## 3. Lifted Sum-Conditioned Weight `syrSumWeightLifted` & Discrete Fourier Inversion
-/

/-- Unnormalized lifted `3`-adic Syracuse weight on `ZMod (3 ^ N)` for `n` steps summing to `S`. -/
noncomputable def syrSumWeightLifted (n N S : ℕ) (Y : ZMod (3 ^ N)) : ℝ :=
  if n = 0 then (if S = 0 then (if Y = 0 then 1 else 0) else 0)
  else
    ∑ _u ∈ Finset.univ.filter (fun u : Fin n → Fin S =>
        (∑ i : Fin n, ((u i).val + 1)) = S ∧ syrPrefixMod N u = Y),
      (1 / 2 : ℝ) ^ S

section LiftedSumWeight

theorem syrSumWeightLifted_nonneg (n N S : ℕ) (Y : ZMod (3 ^ N)) :
    0 ≤ syrSumWeightLifted n N S Y := by
  unfold syrSumWeightLifted
  split_ifs
  · norm_num
  · norm_num
  · norm_num
  · exact Finset.sum_nonneg (fun _ _ => by positivity)

theorem syrSumWeightLifted_self {n : ℕ} (hn : 1 ≤ n) (S : ℕ) (Y : ZMod (3 ^ n)) :
    syrSumWeightLifted n n S Y = syrSumWeight n S Y := by
  unfold syrSumWeightLifted syrSumWeight
  simp only [show n ≠ 0 by omega, ↓reduceIte]

theorem syrSumWeightLifted_eq_trunc {n N S P : ℕ} (hn : 1 ≤ n) (hSP : S ≤ P) (Y : ZMod (3 ^ N)) :
    syrSumWeightLifted n N S Y =
      ∑ u ∈ Finset.univ.filter (fun u : Fin n → Fin P =>
          (∑ i : Fin n, ((u i).val + 1)) = S ∧ syrPrefixMod N u = Y),
        geomTupleWeight u := by
  unfold syrSumWeightLifted
  simp only [show n ≠ 0 by omega, ↓reduceIte]
  refine Finset.sum_bij (fun (u : Fin n → Fin S) _ (i : Fin n) => ⟨(u i).val, lt_of_lt_of_le (u i).isLt hSP⟩)
    ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨hu.1, by simpa [syrPrefixMod, tupleSliceSum] using hu.2⟩
  · intro u₁ _ u₂ _ heq
    funext i
    have hi := congrArg Fin.val (congrFun heq i)
    exact Fin.ext hi
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have hlt : ∀ i : Fin n, (v i).val < S := by
      intro i
      have hle : (v i).val + 1 ≤ ∑ j : Fin n, ((v j).val + 1) :=
        Finset.single_le_sum (f := fun j : Fin n => (v j).val + 1) (fun _ _ => by omega) (Finset.mem_univ i)
      omega
    refine ⟨fun i => ⟨(v i).val, hlt i⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hv.1, by simpa [syrPrefixMod, tupleSliceSum] using hv.2⟩
    · funext i; exact Fin.ext rfl
  · intro u hu
    have hsum := (Finset.mem_filter.mp hu).2.1
    unfold geomTupleWeight
    simp only [hsum]

theorem sum_syrSumWeightLifted_eq_syrSumProb {n : ℕ} (hn : 1 ≤ n) (N S : ℕ) :
    ∑ Y : ZMod (3 ^ N), syrSumWeightLifted n N S Y = syrSumProb n S := by
  unfold syrSumWeightLifted
  simp only [show n ≠ 0 by omega, ↓reduceIte]
  have hfib :
      ∑ Y : ZMod (3 ^ N),
        ∑ _u ∈ Finset.univ.filter (fun u : Fin n → Fin S =>
            (∑ i : Fin n, ((u i).val + 1)) = S ∧ syrPrefixMod N u = Y),
          (1 / 2 : ℝ) ^ S =
      ∑ _u ∈ Finset.univ.filter (fun u : Fin n → Fin S =>
          (∑ i : Fin n, ((u i).val + 1)) = S),
        (1 / 2 : ℝ) ^ S := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod (3 ^ N))))
      (g := syrPrefixMod N) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl; intro Y _
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hfib, Finset.sum_const, nsmul_eq_mul, card_pos_tuples_sum_eq S n S le_rfl]
  unfold syrSumProb
  simp only [show n ≠ 0 by omega, ↓reduceIte]
  split_ifs
  · simp
  · rfl

theorem projPush3_syrSumWeightLifted {n k N : ℕ} (hn : 1 ≤ n) (h : k ≤ N) (S : ℕ)
    (Z : ZMod (3 ^ k)) :
    projPush3 k N h (syrSumWeightLifted n N S) Z = syrSumWeightLifted n k S Z := by
  unfold projPush3 syrSumWeightLifted
  simp only [show n ≠ 0 by omega, ↓reduceIte]
  have hfib :
      ∑ Y ∈ Finset.univ.filter (fun Y : ZMod (3 ^ N) => projThreePow k N h Y = Z),
        ∑ _u ∈ Finset.univ.filter (fun u : Fin n → Fin S =>
            (∑ i : Fin n, ((u i).val + 1)) = S ∧ syrPrefixMod N u = Y),
          (1 / 2 : ℝ) ^ S =
      ∑ _u ∈ Finset.univ.filter (fun u : Fin n → Fin S =>
          (∑ i : Fin n, ((u i).val + 1)) = S ∧ projThreePow k N h (syrPrefixMod N u) = Z),
        (1 / 2 : ℝ) ^ S := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter (fun u : Fin n → Fin S =>
          (∑ i : Fin n, ((u i).val + 1)) = S ∧ projThreePow k N h (syrPrefixMod N u) = Z))
      (t := Finset.univ.filter (fun Y : ZMod (3 ^ N) => projThreePow k N h Y = Z))
      (g := syrPrefixMod N)
      (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.2⟩)]
    apply Finset.sum_congr rfl; intro Y hY
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    have hYZ := (Finset.mem_filter.mp hY).2
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨⟨h.1, by rw [h.2, hYZ]⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [hfib]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, projThreePow_syrPrefixMod]

theorem projPush3_syrSumWeightLifted_base {n m₀ : ℕ} (hn : 1 ≤ n) (S : ℕ) :
    projPush3 n (n + m₀) (Nat.le_add_right n m₀) (syrSumWeightLifted n (n + m₀) S) =
      syrSumWeight n S := by
  funext Z
  rw [projPush3_syrSumWeightLifted hn (Nat.le_add_right n m₀) S Z, syrSumWeightLifted_self hn]

private theorem roots_of_unity_orthog_sm {K a b : ℕ} (ha : a < K) (hb : b < K) :
    ((K : ℂ))⁻¹ *
      ∑ j : Fin K,
        Complex.exp (2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (j.val : ℂ) / (K : ℂ)) =
      if a = b then 1 else 0 := by
  have hK_pos : 0 < K := by omega
  have hKne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hab : a = b
  · subst hab
    simp only [sub_self, Int.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ↓reduceIte]
    exact inv_mul_cancel₀ hKne
  · simp only [hab, ↓reduceIte]
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) / (K : ℂ))
    have hsum_pow :
        ∑ j : Fin K,
            Complex.exp (2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (j.val : ℂ) / (K : ℂ)) =
          ∑ j ∈ Finset.range K, ζ ^ j := by
      rw [Fin.sum_univ_eq_sum_range (fun j =>
        Complex.exp (2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (j : ℂ) / (K : ℂ))) K]
      apply Finset.sum_congr rfl; intro j _
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      congr 1; ring
    rw [hsum_pow]
    have hζ_pow : ζ ^ K = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have harg : (K : ℂ) * (2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) / (K : ℂ)) =
          (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hKne]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I ((a : ℤ) - (b : ℤ))
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨m, hm⟩
      have h2pi_ne : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
        exact_mod_cast ne_of_gt Real.pi_pos
      have hmul : (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) = (m : ℂ) * (K : ℂ) := by
        have h1' : (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) / (K : ℂ) = (m : ℂ) := by
          apply mul_left_cancel₀ h2pi_ne
          have hl : 2 * (Real.pi : ℂ) * Complex.I * ((((a : ℤ) - (b : ℤ) : ℤ) : ℂ) / (K : ℂ)) =
              2 * (Real.pi : ℂ) * Complex.I * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) / (K : ℂ) := by ring
          rw [hl, hm]; ring
        exact (div_eq_iff hKne).mp h1'
      have hint : (a : ℤ) - (b : ℤ) = m * (K : ℤ) := by exact_mod_cast hmul
      have hab_ne : (a : ℤ) - (b : ℤ) ≠ 0 := by omega
      have hlt_K : |(a : ℤ) - (b : ℤ)| < (K : ℤ) := by rw [abs_lt]; omega
      have hm_ne : m ≠ 0 := by intro hm0; rw [hm0, zero_mul] at hint; exact hab_ne hint
      have hge_K : (K : ℤ) ≤ |m * (K : ℤ)| := by
        rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < (K : ℤ))]
        have hm1 : 1 ≤ |m| := Int.one_le_abs hm_ne
        nlinarith
      rw [← hint] at hge_K; omega
    have hgeom := geom_sum_mul ζ K
    have h0 : (∑ j ∈ Finset.range K, ζ ^ j) * (ζ - 1) = 0 := by rw [hgeom, hζ_pow, sub_self]
    have hsum0 : ∑ j ∈ Finset.range K, ζ ^ j = 0 :=
      (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hζ_ne1)
    rw [hsum0, mul_zero]

/-- **Pure Finite Discrete Fourier Inversion for `syrSumWeightLifted`**: for `d ≥ 1`, `N : ℕ`,
`S' : ℕ`, `η : ZMod (3 ^ N)`, and `B ≥ 0`, if `‖syrCharThetaLifted d N θ η‖ ≤ B` for all `θ : ℝ`,
then `‖dft3 N (syrSumWeightLifted d N S') η‖ ≤ 2 * B`. -/
theorem norm_dft3_syrSumWeightLifted_le {d : ℕ} (hd : 1 ≤ d) (N S' : ℕ) (η : ZMod (3 ^ N))
    {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ θ : ℝ, ‖syrCharThetaLifted d N θ η‖ ≤ B) :
    ‖dft3 N (fun Y => (syrSumWeightLifted d N S' Y : ℂ)) η‖ ≤ 2 * B := by
  by_cases hlt : S' < d
  · have hzero : ∀ Y : ZMod (3 ^ N), syrSumWeightLifted d N S' Y = 0 := by
      intro Y
      unfold syrSumWeightLifted
      simp only [show d ≠ 0 by omega, ↓reduceIte]
      apply Finset.sum_eq_zero; intro u hu
      have hsum := (Finset.mem_filter.mp hu).2.1
      have hge : d ≤ ∑ i : Fin d, ((u i).val + 1) := by
        calc d = ∑ _i : Fin d, 1 := by simp
          _ ≤ ∑ i : Fin d, ((u i).val + 1) := Finset.sum_le_sum (fun _ _ => by omega)
      omega
    have hdft0 : dft3 N (fun Y => (syrSumWeightLifted d N S' Y : ℂ)) η = 0 := by
      unfold dft3
      apply Finset.sum_eq_zero; intro Y _
      dsimp only
      rw [hzero Y, Complex.ofReal_zero, zero_mul]
    rw [hdft0, norm_zero]
    linarith
  · push Not at hlt
    let Q := S'
    have hQ : 1 ≤ Q := by omega
    let P := syrPeriod N
    have hP_ge2 : 2 ≤ P := syrPeriod_ge_two_sm N
    let M := Q * P
    have hS'_le_M : S' ≤ M := Nat.le_mul_of_pos_right S' (by omega)
    have h2d_le_M : 2 * d ≤ M := by dsimp only [M, Q]; nlinarith
    let K := d * M + 1
    have hK_pos : 0 < K := by dsimp only [K]; omega
    have hS'_lt_K : S' < K := by dsimp only [K]; nlinarith
    have hdft_eq :
        dft3 N (fun Y => (syrSumWeightLifted d N S' Y : ℂ)) η =
          ∑ v ∈ Finset.univ.filter (fun v : Fin d → Fin M => (∑ i : Fin d, ((v i).val + 1)) = S'),
            (geomTupleWeight v : ℂ) * e3 N (η * syrPrefixMod N v) := by
      unfold dft3
      have hpush : ∀ Y : ZMod (3 ^ N),
          (syrSumWeightLifted d N S' Y : ℂ) * e3 N (η * Y) =
            ∑ v ∈ Finset.univ.filter (fun v : Fin d → Fin M =>
                (∑ i : Fin d, ((v i).val + 1)) = S' ∧ syrPrefixMod N v = Y),
              (geomTupleWeight v : ℂ) * e3 N (η * syrPrefixMod N v) := by
        intro Y
        rw [syrSumWeightLifted_eq_trunc hd hS'_le_M Y, Complex.ofReal_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro v hv
        rw [(Finset.mem_filter.mp hv).2.2]
      simp_rw [hpush]
      rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod (3 ^ N))))
        (g := syrPrefixMod N) (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl; intro Y _
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hinv_id :
        dft3 N (fun Y => (syrSumWeightLifted d N S' Y : ℂ)) η =
          ((K : ℂ))⁻¹ *
            ∑ j : Fin K,
              Complex.exp (-2 * Real.pi * Complex.I * (S' : ℂ) * (j.val : ℂ) / (K : ℂ)) *
                (1 - (tiltZ ((j.val : ℝ) / (K : ℝ)) / 2) ^ M) ^ d *
                syrCharThetaLifted d N ((j.val : ℝ) / (K : ℝ)) η := by
      rw [hdft_eq, Finset.sum_filter]
      have hv_lt : ∀ v : Fin d → Fin M, (∑ i : Fin d, ((v i).val + 1)) < K := by
        intro v
        have hle : ∑ i : Fin d, ((v i).val + 1) ≤ d * M := by
          calc ∑ i : Fin d, ((v i).val + 1) ≤ ∑ _i : Fin d, M :=
                Finset.sum_le_sum (fun i _ => (v i).isLt)
            _ = d * M := by simp
        dsimp only [K]; omega
      have horth : ∀ v : Fin d → Fin M,
          (if (∑ i : Fin d, ((v i).val + 1)) = S' then
              (geomTupleWeight v : ℂ) * e3 N (η * syrPrefixMod N v)
            else 0) =
          ((K : ℂ))⁻¹ *
            ∑ j : Fin K,
              Complex.exp (-2 * Real.pi * Complex.I * (S' : ℂ) * (j.val : ℂ) / (K : ℂ)) *
                ((tiltZ ((j.val : ℝ) / (K : ℝ)) / 2) ^ (∑ i : Fin d, ((v i).val + 1)) *
                  e3 N (η * syrPrefixMod N v)) := by
        intro v
        have ho := roots_of_unity_orthog_sm (hv_lt v) hS'_lt_K
        have hite :
            (if (∑ i : Fin d, ((v i).val + 1)) = S' then
                (geomTupleWeight v : ℂ) * e3 N (η * syrPrefixMod N v)
              else 0) =
            (if (∑ i : Fin d, ((v i).val + 1)) = S' then (1 : ℂ) else 0) *
              ((geomTupleWeight v : ℂ) * e3 N (η * syrPrefixMod N v)) := by
          split_ifs <;> simp
        rw [hite, ← ho, mul_assoc, Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl; intro j _
        have hexp_split :
            Complex.exp
              (2 * Real.pi * Complex.I *
                ((((∑ i : Fin d, ((v i).val + 1) : ℕ) : ℤ) - (S' : ℤ) : ℤ) : ℂ) * (j.val : ℂ) / (K : ℂ)) =
            Complex.exp (-2 * Real.pi * Complex.I * (S' : ℂ) * (j.val : ℂ) / (K : ℂ)) *
              (tiltZ ((j.val : ℝ) / (K : ℝ))) ^ (∑ i : Fin d, ((v i).val + 1)) := by
          unfold tiltZ
          rw [← Complex.exp_nat_mul, ← Complex.exp_add]
          congr 1; push_cast; ring
        rw [hexp_split]
        unfold geomTupleWeight
        push_cast
        rw [div_pow, div_pow, one_pow]
        ring
      simp_rw [horth]
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl; intro j _
      rw [← Finset.mul_sum, syrCharThetaLifted_period_scale hd hQ ((j.val : ℝ) / (K : ℝ)) η]
      ring
    have hpow_le2 : ∀ θ : ℝ, ‖(1 - (tiltZ θ / 2) ^ M) ^ d‖ ≤ 2 := by
      intro θ
      rw [norm_pow]
      have hstep : ‖(1 : ℂ) - (tiltZ θ / 2) ^ M‖ ≤ 1 + 1 / (2 * (d : ℝ)) := by
        have h1 : ‖(1 : ℂ) - (tiltZ θ / 2) ^ M‖ ≤ ‖(1 : ℂ)‖ + ‖(tiltZ θ / 2) ^ M‖ := norm_sub_le _ _
        rw [norm_one, norm_pow, norm_tiltZ_div_two] at h1
        have h2M : 2 * (d : ℝ) ≤ (2 : ℝ) ^ M := by
          have hnat : 2 * d ≤ 2 ^ M := le_trans h2d_le_M (le_of_lt Nat.lt_two_pow_self)
          exact_mod_cast hnat
        have hinv : (1 / 2 : ℝ) ^ M ≤ 1 / (2 * (d : ℝ)) := by
          rw [one_div_pow]
          exact one_div_le_one_div_of_le (by positivity) h2M
        linarith
      have hexp : (1 + 1 / (2 * (d : ℝ))) ^ d ≤ Real.exp (1 / 2 : ℝ) := by
        calc (1 + 1 / (2 * (d : ℝ))) ^ d ≤ (Real.exp (1 / (2 * (d : ℝ)))) ^ d :=
              pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (2 * (d : ℝ)))]) d
          _ = Real.exp ((d : ℝ) * (1 / (2 * (d : ℝ)))) := (Real.exp_nat_mul _ d).symm
          _ = Real.exp (1 / 2 : ℝ) := by
              congr 1
              have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              field_simp [hdne]
      have hexp2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 := by
          rw [← Real.exp_nat_mul]
          have h1 : (2 : ℕ) * (1 / 2 : ℝ) = 1 := by norm_num
          rw [h1]
          linarith [Real.exp_one_lt_d9]
        have hnn : 0 ≤ Real.exp (1 / 2 : ℝ) := le_of_lt (Real.exp_pos _)
        nlinarith
      exact le_trans (pow_le_pow_left₀ (norm_nonneg _) hstep d) (le_trans hexp hexp2)
    rw [hinv_id, norm_mul, norm_inv, Complex.norm_natCast]
    have hsum_le :
        ‖∑ j : Fin K,
            Complex.exp (-2 * Real.pi * Complex.I * (S' : ℂ) * (j.val : ℂ) / (K : ℂ)) *
              (1 - (tiltZ ((j.val : ℝ) / (K : ℝ)) / 2) ^ M) ^ d *
              syrCharThetaLifted d N ((j.val : ℝ) / (K : ℝ)) η‖ ≤
          (K : ℝ) * (2 * B) := by
      refine le_trans (norm_sum_le _ _) ?_
      calc
        ∑ j : Fin K,
            ‖Complex.exp (-2 * Real.pi * Complex.I * (S' : ℂ) * (j.val : ℂ) / (K : ℂ)) *
              (1 - (tiltZ ((j.val : ℝ) / (K : ℝ)) / 2) ^ M) ^ d *
              syrCharThetaLifted d N ((j.val : ℝ) / (K : ℝ)) η‖
            ≤ ∑ _j : Fin K, (2 * B) := by
              apply Finset.sum_le_sum; intro j _
              rw [norm_mul, norm_mul]
              have hexp1 :
                  ‖Complex.exp (-2 * Real.pi * Complex.I * (S' : ℂ) * (j.val : ℂ) / (K : ℂ))‖ = 1 := by
                have harg : -2 * (Real.pi : ℂ) * Complex.I * (S' : ℂ) * (j.val : ℂ) / (K : ℂ) =
                    ↑(-2 * Real.pi * (S' : ℝ) * (j.val : ℝ) / (K : ℝ)) * Complex.I := by
                  push_cast; ring
                rw [harg, Complex.norm_exp_ofReal_mul_I]
              rw [hexp1, one_mul]
              exact mul_le_mul (hpow_le2 _) (hF _) (norm_nonneg _) (by norm_num)
        _ = (K : ℝ) * (2 * B) := by simp
    have hK_posR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    calc ((K : ℝ))⁻¹ *
            ‖∑ j : Fin K,
                Complex.exp (-2 * Real.pi * Complex.I * (S' : ℂ) * (j.val : ℂ) / (K : ℂ)) *
                  (1 - (tiltZ ((j.val : ℝ) / (K : ℝ)) / 2) ^ M) ^ d *
                  syrCharThetaLifted d N ((j.val : ℝ) / (K : ℝ)) η‖
        ≤ ((K : ℝ))⁻¹ * ((K : ℝ) * (2 * B)) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (le_of_lt hK_posR))
      _ = 2 * B := by field_simp [ne_of_gt hK_posR]

end LiftedSumWeight

/-!
## 4. Top-`m₀` Sum-Conditioned Superpolynomial Mixing & Two-Tier Telescoping
-/

section LiftedSumCondMixing

private theorem log_le_sqrt_div_sm (C : ℝ) (hC : 0 < C) :
    ∃ N₀ : ℕ, 1000000 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      C * Real.log (2 * (n : ℝ)) ≤ (n : ℝ) / 100 ∧
      C * Real.sqrt ((n : ℝ) * Real.log (2 * (n : ℝ))) ≤ (n : ℝ) / 100 := by
  let M : ℕ := max 1000000 (⌈(400 * C + 4) ^ 4⌉₊ + 1)
  refine ⟨M, le_max_left _ _, fun n hn => ?_⟩
  have hn100 : 1000000 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hquarter : 400 * C + 4 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hM_le : ((400 * C + 4) ^ 4) ≤ (n : ℝ) := by
      have h1 : ⌈(400 * C + 4) ^ 4⌉₊ ≤ n := le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hn)
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have h4 : ((400 * C + 4) ^ 4) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hM_le (by norm_num)
    have hlhs : ((400 * C + 4) ^ 4) ^ (1 / 4 : ℝ) = 400 * C + 4 := by
      rw [← Real.rpow_natCast (400 * C + 4) 4, ← Real.rpow_mul (by positivity)]
      norm_num
    rwa [hlhs] at h4
  have hpow4 : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (n : ℝ) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul (le_of_lt hn_pos)]
    norm_num
  have hlog_le : Real.log (2 * (n : ℝ)) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) * 2 := by
    have h1 : (1 / 4 : ℝ) * Real.log (2 * (n : ℝ)) ≤ Real.exp ((1 / 4 : ℝ) * Real.log (2 * (n : ℝ))) := by
      linarith [Real.add_one_le_exp ((1 / 4 : ℝ) * Real.log (2 * (n : ℝ)))]
    have h2 : Real.exp ((1 / 4 : ℝ) * Real.log (2 * (n : ℝ))) = (2 * (n : ℝ)) ^ (1 / 4 : ℝ) := by
      rw [Real.rpow_def_of_pos h2n_pos, mul_comm]
    have h2r : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    rw [h2, Real.mul_rpow (by norm_num) (le_of_lt hn_pos)] at h1
    nlinarith [Real.rpow_nonneg (le_of_lt hn_pos) (1 / 4 : ℝ)]
  have hq_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have hlog_le_sq : Real.log (2 * (n : ℝ)) ≤ 8 * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by nlinarith
  constructor
  · have h1 : C * Real.log (2 * (n : ℝ)) ≤ 8 * C * (n : ℝ) ^ (1 / 4 : ℝ) := by nlinarith
    have h2 : 800 * C * (n : ℝ) ^ (1 / 4 : ℝ) ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by
      have hq2 : 1 ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := one_le_pow₀ hq_ge1
      have hq3 : (n : ℝ) ^ (1 / 4 : ℝ) ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 3 := by nlinarith
      nlinarith
    linarith
  · have hrt : Real.sqrt ((n : ℝ) * Real.log (2 * (n : ℝ))) ≤ 3 * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 3 := by
      set q : ℝ := (n : ℝ) ^ (1 / 4 : ℝ)
      have hprod : (n : ℝ) * Real.log (2 * (n : ℝ)) ≤ (3 * q ^ 3) ^ 2 := by
        calc (n : ℝ) * Real.log (2 * (n : ℝ))
            ≤ (n : ℝ) * (8 * q ^ 2) := mul_le_mul_of_nonneg_left hlog_le_sq (le_of_lt hn_pos)
          _ = q ^ 4 * (8 * q ^ 2) := by rw [← hpow4]
          _ = 8 * q ^ 6 := by ring
          _ ≤ 9 * q ^ 6 := by nlinarith [show 0 ≤ q ^ 6 by positivity]
          _ = (3 * q ^ 3) ^ 2 := by ring
      calc Real.sqrt ((n : ℝ) * Real.log (2 * (n : ℝ)))
          ≤ Real.sqrt ((3 * q ^ 3) ^ 2) := Real.sqrt_le_sqrt hprod
        _ = 3 * q ^ 3 := Real.sqrt_sq (by positivity)
    have h2 : 300 * C * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 3 ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by
      have hpos3 : 0 ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 3 := by positivity
      nlinarith
    nlinarith

private theorem sum_biUnion_le_nonneg_sm {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hui := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hinter : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg (fun b _ => hf b)
    linarith

private theorem goodEvent_compl_weight_le_lifted {A C_A n₀ N P : ℕ}
    (hCA_12 : 12 * (A + 4) ≤ C_A) (hn100 : 100 ≤ n₀) (hnN : n₀ ≤ N) :
    ∑ t ∈ Finset.univ.filter (fun t : Fin n₀ → Fin P =>
        ¬ ∀ i j : ℕ, i < j → j ≤ n₀ →
            |((tupleSliceSum t i j : ℕ) : ℝ) - 2 * ((j - i : ℕ) : ℝ)| ≤
              (C_A : ℝ) * (Real.sqrt (((j - i : ℕ) : ℝ) * Real.log (N : ℝ)) + Real.log (N : ℝ))),
      geomTupleWeight t ≤ 4 * (n₀ : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_le : Real.log (n₀ : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log hn_pos (by exact_mod_cast hnN)
  have hsub_log :
      Finset.univ.filter (fun t : Fin n₀ → Fin P =>
          ¬ ∀ i j : ℕ, i < j → j ≤ n₀ →
              |((tupleSliceSum t i j : ℕ) : ℝ) - 2 * ((j - i : ℕ) : ℝ)| ≤
                (C_A : ℝ) * (Real.sqrt (((j - i : ℕ) : ℝ) * Real.log (N : ℝ)) + Real.log (N : ℝ))) ⊆
      Finset.univ.filter (fun t : Fin n₀ → Fin P =>
          ¬ ∀ i j : ℕ, i < j → j ≤ n₀ →
              |((tupleSliceSum t i j : ℕ) : ℝ) - 2 * ((j - i : ℕ) : ℝ)| ≤
                (C_A : ℝ) * (Real.sqrt (((j - i : ℕ) : ℝ) * Real.log (n₀ : ℝ)) + Real.log (n₀ : ℝ))) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    intro hall; apply ht; intro i j hij hjn
    have h1 := hall i j hij hjn
    have hsq : Real.sqrt (((j - i : ℕ) : ℝ) * Real.log (n₀ : ℝ)) ≤
        Real.sqrt (((j - i : ℕ) : ℝ) * Real.log (N : ℝ)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _))
    have hCA_nn : 0 ≤ (C_A : ℝ) := Nat.cast_nonneg C_A
    nlinarith
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_log (fun _ _ _ => geomTupleWeight_nonneg _)) ?_
  have hlogn_ge4 : (4 : ℝ) ≤ Real.log (n₀ : ℝ) := log_nat_ge_four hn100
  have hlogn_pos : 0 < Real.log (n₀ : ℝ) := by linarith
  let pairs := ((Finset.range n₀) ×ˢ (Finset.range (n₀ + 1))).filter (fun p => p.1 < p.2)
  have hsub :
      Finset.univ.filter (fun t : Fin n₀ → Fin P =>
          ¬ ∀ i j : ℕ, i < j → j ≤ n₀ →
              |((tupleSliceSum t i j : ℕ) : ℝ) - 2 * ((j - i : ℕ) : ℝ)| ≤
                (C_A : ℝ) * (Real.sqrt (((j - i : ℕ) : ℝ) * Real.log (n₀ : ℝ)) + Real.log (n₀ : ℝ))) ⊆
        pairs.biUnion (fun p =>
          Finset.univ.filter (fun t : Fin n₀ → Fin P =>
            (C_A : ℝ) * (Real.sqrt (((p.2 - p.1 : ℕ) : ℝ) * Real.log (n₀ : ℝ)) + Real.log (n₀ : ℝ)) ≤
              |((tupleSliceSum t p.1 p.2 : ℕ) : ℝ) - 2 * ((p.2 - p.1 : ℕ) : ℝ)|)) := by
    intro t ht
    have hne := (Finset.mem_filter.mp ht).2
    simp only [not_forall, not_le] at hne
    rcases hne with ⟨i, j, hij, hjn, hgt⟩
    rw [Finset.mem_biUnion]
    refine ⟨(i, j), ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt hgt⟩⟩
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  have hpair_bound : ∀ p ∈ pairs,
      ∑ t ∈ Finset.univ.filter (fun t : Fin n₀ → Fin P =>
          (C_A : ℝ) * (Real.sqrt (((p.2 - p.1 : ℕ) : ℝ) * Real.log (n₀ : ℝ)) + Real.log (n₀ : ℝ)) ≤
            |((tupleSliceSum t p.1 p.2 : ℕ) : ℝ) - 2 * ((p.2 - p.1 : ℕ) : ℝ)|),
        geomTupleWeight t ≤ 4 * (n₀ : ℝ) ^ (-((A + 4 : ℕ) : ℝ)) := by
    intro p hp
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    have hp_lt : p.1 < p.2 := hp.2
    have hp_le : p.2 ≤ n₀ := by omega
    set d : ℕ := p.2 - p.1
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    set lam : ℝ := (C_A : ℝ) * (Real.sqrt ((d : ℝ) * Real.log (n₀ : ℝ)) + Real.log (n₀ : ℝ))
    have hlam_nn : 0 ≤ lam := by positivity
    refine le_trans (geomTrunc_slice_chernoff (n := n₀) (P := P) hp_lt hp_le hlam_nn) ?_
    have hCA_R : (12 * ((A + 4 : ℕ) : ℝ)) ≤ (C_A : ℝ) := by exact_mod_cast hCA_12
    have hCA_ge1 : (1 : ℝ) ≤ (C_A : ℝ) := by exact_mod_cast (by omega : 1 ≤ C_A)
    have hpow_exp : (n₀ : ℝ) ^ (-((A + 4 : ℕ) : ℝ)) = Real.exp (-((A + 4 : ℕ) : ℝ) * Real.log (n₀ : ℝ)) := by
      rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
    have he1 : Real.exp (-(lam ^ 2 / (12 * (d : ℝ)))) ≤ (n₀ : ℝ) ^ (-((A + 4 : ℕ) : ℝ)) := by
      rw [hpow_exp]; apply Real.exp_le_exp.mpr
      have hlam_sq : ((C_A : ℝ) ^ 2) * ((d : ℝ) * Real.log (n₀ : ℝ)) ≤ lam ^ 2 := by
        have hge : (C_A : ℝ) * Real.sqrt ((d : ℝ) * Real.log (n₀ : ℝ)) ≤ lam := by
          dsimp only [lam]; nlinarith
        have h1 := pow_le_pow_left₀ (by positivity) hge 2
        have h2 : ((C_A : ℝ) * Real.sqrt ((d : ℝ) * Real.log (n₀ : ℝ))) ^ 2 =
            ((C_A : ℝ) ^ 2) * ((d : ℝ) * Real.log (n₀ : ℝ)) := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
        linarith
      have hdiv_ge : ((A + 4 : ℕ) : ℝ) * Real.log (n₀ : ℝ) ≤ lam ^ 2 / (12 * (d : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : 12 * ((A + 4 : ℕ) : ℝ) ≤ (C_A : ℝ) ^ 2 := by nlinarith
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (d : ℝ) * Real.log (n₀ : ℝ))
        linarith
      linarith
    have he2 : Real.exp (-(lam / 6)) ≤ (n₀ : ℝ) ^ (-((A + 4 : ℕ) : ℝ)) := by
      rw [hpow_exp]; apply Real.exp_le_exp.mpr
      have hlam_ge : (C_A : ℝ) * Real.log (n₀ : ℝ) ≤ lam := by
        dsimp only [lam]; nlinarith [Real.sqrt_nonneg ((d : ℝ) * Real.log (n₀ : ℝ))]
      have hdiv_ge : ((A + 4 : ℕ) : ℝ) * Real.log (n₀ : ℝ) ≤ lam / 6 := by nlinarith
      linarith
    linarith
  have hcard_le : pairs.card ≤ n₀ * n₀ := by
    have hinj : pairs.card ≤ ((Finset.range n₀) ×ˢ (Finset.range n₀)).card := by
      refine Finset.card_le_card_of_injOn (fun p => (p.1, p.2 - 1)) ?_ ?_
      · intro p hp
        simp only [pairs, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
        omega
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [pairs, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        dsimp only at h1 h2
        exact Prod.ext h1 (by omega)
    simpa [Finset.card_product, Finset.card_range] using hinj
  calc
    ∑ t ∈ Finset.univ.filter (fun t : Fin n₀ → Fin P =>
        ¬ ∀ i j : ℕ, i < j → j ≤ n₀ →
            |((tupleSliceSum t i j : ℕ) : ℝ) - 2 * ((j - i : ℕ) : ℝ)| ≤
              (C_A : ℝ) * (Real.sqrt (((j - i : ℕ) : ℝ) * Real.log (n₀ : ℝ)) + Real.log (n₀ : ℝ))),
      geomTupleWeight t
        ≤ ∑ t ∈ pairs.biUnion (fun p =>
            Finset.univ.filter (fun t : Fin n₀ → Fin P =>
              (C_A : ℝ) * (Real.sqrt (((p.2 - p.1 : ℕ) : ℝ) * Real.log (n₀ : ℝ)) + Real.log (n₀ : ℝ)) ≤
                |((tupleSliceSum t p.1 p.2 : ℕ) : ℝ) - 2 * ((p.2 - p.1 : ℕ) : ℝ)|)),
          geomTupleWeight t :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => geomTupleWeight_nonneg _)
    _ ≤ ∑ p ∈ pairs,
          ∑ t ∈ Finset.univ.filter (fun t : Fin n₀ → Fin P =>
            (C_A : ℝ) * (Real.sqrt (((p.2 - p.1 : ℕ) : ℝ) * Real.log (n₀ : ℝ)) + Real.log (n₀ : ℝ)) ≤
              |((tupleSliceSum t p.1 p.2 : ℕ) : ℝ) - 2 * ((p.2 - p.1 : ℕ) : ℝ)|),
            geomTupleWeight t := sum_biUnion_le_nonneg_sm pairs _ _ (fun _ => geomTupleWeight_nonneg _)
    _ ≤ ∑ _p ∈ pairs, (4 * (n₀ : ℝ) ^ (-((A + 4 : ℕ) : ℝ))) := Finset.sum_le_sum hpair_bound
    _ = (pairs.card : ℝ) * (4 * (n₀ : ℝ) ^ (-((A + 4 : ℕ) : ℝ))) := by simp
    _ ≤ ((n₀ * n₀ : ℕ) : ℝ) * (4 * (n₀ : ℝ) ^ (-((A + 4 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
    _ = 4 * (n₀ : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by
          have hsq : ((n₀ * n₀ : ℕ) : ℝ) = (n₀ : ℝ) ^ (2 : ℝ) := by
            push_cast; rw [← sq, Real.rpow_two]
          rw [hsq]
          calc (n₀ : ℝ) ^ (2 : ℝ) * (4 * (n₀ : ℝ) ^ (-((A + 4 : ℕ) : ℝ)))
              = 4 * ((n₀ : ℝ) ^ (2 : ℝ) * (n₀ : ℝ) ^ (-((A + 4 : ℕ) : ℝ))) := by ring
            _ = 4 * (n₀ : ℝ) ^ ((2 : ℝ) + -((A + 4 : ℕ) : ℝ)) := by rw [← Real.rpow_add hn_pos]
            _ = 4 * (n₀ : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by congr 2; push_cast; ring

/-- Prefix–suffix DFT factorization for lifted `n₀`-tuples mod `3^{n₀ + m₀}` split at `k + 1`. -/
private theorem prefix_suffix_dft3_factor_lifted {n₀ m₀ k l S : ℕ}
    (hk : k + 1 < n₀) (hlS : l ≤ S)
    (P_pre : (Fin (k + 1) → Fin S) → Prop)
    (hl_fix : ∀ t_pre : Fin (k + 1) → Fin S, P_pre t_pre → tupleSliceSum t_pre 0 (k + 1) = l)
    (ξ : ZMod (3 ^ (n₀ + m₀))) :
    dft3 (n₀ + m₀) (fun Y =>
      (((∑ t ∈ Finset.univ.filter (fun t : Fin n₀ → Fin S =>
          (∑ i : Fin n₀, ((t i).val + 1)) = S ∧
          syrPrefixMod (n₀ + m₀) t = Y ∧ P_pre (fun i => t ⟨i.val, by omega⟩)),
        geomTupleWeight t) : ℝ) : ℂ)) ξ =
      dft3 (n₀ + m₀) (fun Y =>
        (((∑ t_pre ∈ Finset.univ.filter (fun t_pre : Fin (k + 1) → Fin S =>
            syrPrefixMod (n₀ + m₀) t_pre = Y ∧ P_pre t_pre),
          geomTupleWeight t_pre) : ℝ) : ℂ)) ξ *
        dft3 (n₀ - (k + 1) + m₀) (fun Z => (syrSumWeightLifted (n₀ - (k + 1)) (n₀ - (k + 1) + m₀) (S - l) Z : ℂ))
          (projThreePow (n₀ - (k + 1) + m₀) (n₀ + m₀) (by omega) (ξ * inv2ModThreePow (n₀ + m₀) ^ l)) := by
  let N := n₀ + m₀
  let d := n₀ - (k + 1)
  let g : ZMod (3 ^ N) → ℝ := fun Y =>
    ∑ t ∈ Finset.univ.filter (fun t : Fin n₀ → Fin S =>
        (∑ i : Fin n₀, ((t i).val + 1)) = S ∧
        syrPrefixMod N t = Y ∧ P_pre (fun i => t ⟨i.val, by omega⟩)),
      geomTupleWeight t
  let g_pre : ZMod (3 ^ N) → ℝ := fun Y =>
    ∑ t_pre ∈ Finset.univ.filter (fun t_pre : Fin (k + 1) → Fin S =>
        syrPrefixMod N t_pre = Y ∧ P_pre t_pre),
      geomTupleWeight t_pre
  change dft3 N (fun Y => (g Y : ℂ)) ξ =
    dft3 N (fun Y => (g_pre Y : ℂ)) ξ *
      dft3 (d + m₀) (fun Z => (syrSumWeightLifted d (d + m₀) (S - l) Z : ℂ))
        (projThreePow (d + m₀) N (by omega) (ξ * inv2ModThreePow N ^ l))
  have hd_pos : 1 ≤ d := by omega
  have hdm_eq : d + m₀ = N - (k + 1) := by dsimp only [d, N]; omega
  have hdm_le : d + m₀ ≤ N := by dsimp only [d, N]; omega
  have hdft_g :
      dft3 N (fun Y => (g Y : ℂ)) ξ =
        ∑ t ∈ Finset.univ.filter (fun t : Fin n₀ → Fin S =>
            (∑ i : Fin n₀, ((t i).val + 1)) = S ∧ P_pre (fun i => t ⟨i.val, by omega⟩)),
          (geomTupleWeight t : ℂ) * e3 N (ξ * syrPrefixMod N t) := by
    unfold dft3
    have hpush : ∀ Y : ZMod (3 ^ N),
        (g Y : ℂ) * e3 N (ξ * Y) =
          ∑ t ∈ Finset.univ.filter (fun t : Fin n₀ → Fin S =>
              (∑ i : Fin n₀, ((t i).val + 1)) = S ∧
              syrPrefixMod N t = Y ∧ P_pre (fun i => t ⟨i.val, by omega⟩)),
            (geomTupleWeight t : ℂ) * e3 N (ξ * syrPrefixMod N t) := by
      intro Y; dsimp only [g]; rw [Complex.ofReal_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro t ht; rw [(Finset.mem_filter.mp ht).2.2.1]
    simp_rw [hpush]
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod (3 ^ N))))
      (g := syrPrefixMod N) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl; intro Y _
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have hdft_pre :
      dft3 N (fun Y => (g_pre Y : ℂ)) ξ =
        ∑ t_pre ∈ Finset.univ.filter P_pre,
          (geomTupleWeight t_pre : ℂ) * e3 N (ξ * syrPrefixMod N t_pre) := by
    unfold dft3
    have hpush : ∀ Y : ZMod (3 ^ N),
        (g_pre Y : ℂ) * e3 N (ξ * Y) =
          ∑ t_pre ∈ Finset.univ.filter (fun t_pre : Fin (k + 1) → Fin S =>
              syrPrefixMod N t_pre = Y ∧ P_pre t_pre),
            (geomTupleWeight t_pre : ℂ) * e3 N (ξ * syrPrefixMod N t_pre) := by
      intro Y; dsimp only [g_pre]; rw [Complex.ofReal_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro t_pre ht; rw [(Finset.mem_filter.mp ht).2.1]
    simp_rw [hpush]
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod (3 ^ N))))
      (g := syrPrefixMod N) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl; intro Y _
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext t_pre; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  let e_split : (Fin n₀ → Fin S) ≃ (Fin (k + 1) → Fin S) × (Fin d → Fin S) :=
    { toFun := fun t => (fun i => t ⟨i.val, by omega⟩, fun j => t ⟨(k + 1) + j.val, by omega⟩)
      invFun := fun p r =>
        if h : r.val < k + 1 then p.1 ⟨r.val, h⟩ else p.2 ⟨r.val - (k + 1), by omega⟩
      left_inv := fun t => by
        funext r; dsimp only; split_ifs with h
        · congr 1
        · congr 1; ext; dsimp only; omega
      right_inv := fun ⟨p1, p2⟩ => by
        ext i
        · dsimp only; simp [i.isLt]
        · dsimp only
          have hnot : ¬ (k + 1 + i.val < k + 1) := by omega
          simp only [hnot, ↓reduceDIte]
          exact congrArg (fun j => (p2 j).val) (Fin.ext (Nat.add_sub_cancel_left (k + 1) i.val)) }
  have hsum_split : ∀ t : Fin n₀ → Fin S,
      (∑ i : Fin n₀, ((t i).val + 1)) =
        (∑ i : Fin (k + 1), (((e_split t).1 i).val + 1)) +
          (∑ j : Fin d, (((e_split t).2 j).val + 1)) := by
    intro t
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n₀))
      (fun r => r.val < k + 1) (fun r => (t r).val + 1)).symm
    rw [hpart]; congr 1
    · symm
      refine Finset.sum_bij (fun (i : Fin (k + 1)) _ => (⟨i.val, by omega⟩ : Fin n₀)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
      · intro a _ b _ hab; exact Fin.ext (congrArg (Fin.val : Fin n₀ → ℕ) hab)
      · intro r hr; exact ⟨⟨r.val, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · symm
      refine Finset.sum_bij (fun (j : Fin d) _ => (⟨(k + 1) + j.val, by omega⟩ : Fin n₀)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
      · intro a _ b _ hab
        have hv := congrArg (Fin.val : Fin n₀ → ℕ) hab; dsimp only at hv; exact Fin.ext (by omega)
      · intro r hr
        have hge : k + 1 ≤ r.val := Nat.le_of_not_lt (Finset.mem_filter.mp hr).2
        exact ⟨⟨r.val - (k + 1), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
  have hwt_split : ∀ t : Fin n₀ → Fin S,
      geomTupleWeight t = geomTupleWeight (e_split t).1 * geomTupleWeight (e_split t).2 := by
    intro t; unfold geomTupleWeight; rw [hsum_split t, pow_add]
  have hpre_slice : ∀ (t : Fin n₀ → Fin S) (s : ℕ), s ≤ k + 1 →
      tupleSliceSum t 0 s = tupleSliceSum (e_split t).1 0 s := by
    intro t s hs; unfold tupleSliceSum; symm
    refine Finset.sum_bij (fun (i : Fin (k + 1)) _ => (⟨i.val, by omega⟩ : Fin n₀)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
    · intro a _ b _ hab; exact Fin.ext (congrArg (Fin.val : Fin n₀ → ℕ) hab)
    · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact ⟨⟨r.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩, Fin.ext rfl⟩
  have hsuf_slice : ∀ (t : Fin n₀ → Fin S) (s : ℕ), s ≤ d →
      tupleSliceSum t (k + 1) ((k + 1) + s) = tupleSliceSum (e_split t).2 0 s := by
    intro t s hs; unfold tupleSliceSum; symm
    refine Finset.sum_bij (fun (j : Fin d) _ => (⟨(k + 1) + j.val, by omega⟩ : Fin n₀)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
    · intro a _ b _ hab
      have hv := congrArg (Fin.val : Fin n₀ → ℕ) hab; dsimp only at hv; exact Fin.ext (by omega)
    · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact ⟨⟨r.val - (k + 1), by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
        Fin.ext (by dsimp only; omega)⟩
  have hsyr_split : ∀ t : Fin n₀ → Fin S, P_pre (e_split t).1 →
      syrPrefixMod N t =
        syrPrefixMod N (e_split t).1 +
          (3 : ZMod (3 ^ N)) ^ (k + 1) * inv2ModThreePow N ^ l * syrPrefixMod N (e_split t).2 := by
    intro t hP
    have hl_t : tupleSliceSum t 0 (k + 1) = l := by
      rw [hpre_slice t (k + 1) le_rfl]; exact hl_fix (e_split t).1 hP
    unfold syrPrefixMod
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n₀))
      (fun r => r.val < k + 1)
      (fun r => (3 : ZMod (3 ^ N)) ^ r.val * inv2ModThreePow N ^ tupleSliceSum t 0 (r.val + 1))).symm
    rw [hpart]; congr 1
    · symm
      refine Finset.sum_bij (fun (i : Fin (k + 1)) _ => (⟨i.val, by omega⟩ : Fin n₀)) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
      · intro a _ b _ hab; exact Fin.ext (congrArg (Fin.val : Fin n₀ → ℕ) hab)
      · intro r hr; exact ⟨⟨r.val, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro i _; dsimp only; rw [hpre_slice t (i.val + 1) (Nat.succ_le_of_lt i.isLt)]
    · rw [Finset.mul_sum]; symm
      refine Finset.sum_bij (fun (j : Fin d) _ => (⟨(k + 1) + j.val, by omega⟩ : Fin n₀)) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
      · intro a _ b _ hab
        have hv := congrArg (Fin.val : Fin n₀ → ℕ) hab; dsimp only at hv; exact Fin.ext (by omega)
      · intro r hr
        have hge : k + 1 ≤ r.val := Nat.le_of_not_lt (Finset.mem_filter.mp hr).2
        exact ⟨⟨r.val - (k + 1), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
      · intro j _; dsimp only
        have hadd :
            tupleSliceSum t 0 ((k + 1) + j.val + 1) =
              l + tupleSliceSum (e_split t).2 0 (j.val + 1) := by
          have h1 := tupleSliceSum_add t (i := 0) (j := k + 1) (k := (k + 1) + (j.val + 1))
            (Nat.zero_le _) (by omega)
          have h2 : (k + 1) + j.val + 1 = (k + 1) + (j.val + 1) := by omega
          rw [h2, ← h1, hl_t, hsuf_slice t (j.val + 1) (Nat.succ_le_of_lt j.isLt)]
        rw [hadd, pow_add (3 : ZMod (3 ^ N)), pow_add (inv2ModThreePow N)]; ring
  let η : ZMod (3 ^ (d + m₀)) := projThreePow (d + m₀) N hdm_le (ξ * inv2ModThreePow N ^ l)
  have hdft_suf :
      dft3 (d + m₀) (fun Z => (syrSumWeightLifted d (d + m₀) (S - l) Z : ℂ)) η =
        ∑ t_suf ∈ Finset.univ.filter (fun t_suf : Fin d → Fin S =>
            (∑ j : Fin d, ((t_suf j).val + 1)) = S - l),
          (geomTupleWeight t_suf : ℂ) * e3 (d + m₀) (η * syrPrefixMod (d + m₀) t_suf) := by
    unfold dft3
    have hpush : ∀ Z : ZMod (3 ^ (d + m₀)),
        (syrSumWeightLifted d (d + m₀) (S - l) Z : ℂ) * e3 (d + m₀) (η * Z) =
          ∑ t_suf ∈ Finset.univ.filter (fun t_suf : Fin d → Fin S =>
              (∑ j : Fin d, ((t_suf j).val + 1)) = S - l ∧ syrPrefixMod (d + m₀) t_suf = Z),
            (geomTupleWeight t_suf : ℂ) * e3 (d + m₀) (η * syrPrefixMod (d + m₀) t_suf) := by
      intro Z
      rw [syrSumWeightLifted_eq_trunc hd_pos (Nat.sub_le S l) Z, Complex.ofReal_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro t_suf ht
      rw [(Finset.mem_filter.mp ht).2.2]
    simp_rw [hpush]
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod (3 ^ (d + m₀)))))
      (g := syrPrefixMod (d + m₀)) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl; intro Z _
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext t_suf; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change dft3 N (fun Y => (g Y : ℂ)) ξ =
    dft3 N (fun Y => (g_pre Y : ℂ)) ξ *
      dft3 (d + m₀) (fun Z => (syrSumWeightLifted d (d + m₀) (S - l) Z : ℂ)) η
  rw [hdft_g, hdft_pre, hdft_suf, Finset.sum_filter]
  have hreidx :=
    Fintype.sum_equiv e_split
      (fun t =>
        if (∑ i : Fin n₀, ((t i).val + 1)) = S ∧ P_pre (e_split t).1 then
          (geomTupleWeight t : ℂ) * e3 N (ξ * syrPrefixMod N t)
        else 0)
      (fun p =>
        (if P_pre p.1 then (geomTupleWeight p.1 : ℂ) * e3 N (ξ * syrPrefixMod N p.1) else 0) *
        (if (∑ j : Fin d, ((p.2 j).val + 1)) = S - l then
            (geomTupleWeight p.2 : ℂ) * e3 (d + m₀) (η * syrPrefixMod (d + m₀) p.2)
          else 0))
      (fun t => by
        by_cases hP : P_pre (e_split t).1
        · have hl1 : ∑ i : Fin (k + 1), (((e_split t).1 i).val + 1) = l := by
            rw [← tupleSliceSum_zero_self]; exact hl_fix (e_split t).1 hP
          have hiff : (∑ i : Fin n₀, ((t i).val + 1)) = S ↔
              (∑ j : Fin d, (((e_split t).2 j).val + 1)) = S - l := by
            rw [hsum_split t, hl1]; omega
          by_cases hS : (∑ i : Fin n₀, ((t i).val + 1)) = S
          · have hS' := hiff.mp hS
            simp only [hP, hS, hS', and_self, ↓reduceIte]
            rw [hwt_split t, hsyr_split t hP, mul_add, e3_add]
            push_cast
            have hchar :
                e3 N (ξ * ((3 : ZMod (3 ^ N)) ^ (k + 1) * inv2ModThreePow N ^ l * syrPrefixMod N (e_split t).2)) =
                  e3 (d + m₀) (η * syrPrefixMod (d + m₀) (e_split t).2) := by
              have hre :
                  ξ * ((3 : ZMod (3 ^ N)) ^ (k + 1) * inv2ModThreePow N ^ l * syrPrefixMod N (e_split t).2) =
                    (3 : ZMod (3 ^ N)) ^ (k + 1) * (ξ * inv2ModThreePow N ^ l * syrPrefixMod N (e_split t).2) := by
                ring
              rw [hre, e3_three_pow_mul (by omega : k + 1 ≤ N)]
              have hcast_e3 : ∀ (a b : ℕ) (hab : a = b) (ha : a ≤ N) (hb : b ≤ N) (x : ZMod (3 ^ N)),
                  e3 a (projThreePow a N ha x) = e3 b (projThreePow b N hb x) := by
                rintro a _ rfl _ _ _; rfl
              rw [hcast_e3 (N - (k + 1)) (d + m₀) hdm_eq.symm (Nat.sub_le N (k + 1)) hdm_le,
                map_mul, projThreePow_syrPrefixMod]
            rw [hchar]; ring
          · have hS' : ¬ ((∑ j : Fin d, (((e_split t).2 j).val + 1)) = S - l) := mt hiff.mpr hS
            simp only [hP, hS, hS', false_and, ↓reduceIte, mul_zero]
        · simp only [hP, and_false, ↓reduceIte, zero_mul])
  change (∑ t : Fin n₀ → Fin S,
      if (∑ i : Fin n₀, ((t i).val + 1)) = S ∧ P_pre (e_split t).1 then
        (geomTupleWeight t : ℂ) * e3 N (ξ * syrPrefixMod N t)
      else 0) = _
  rw [hreidx, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_filter]

/-- Single `(k, l)` slice oscillation bound for `syrSumWeightLifted n₀ (n₀ + m₀) S`. -/
private theorem single_kl_osc3_lifted_le
    {A C_A B n₀ m₀ k l S : ℕ} {C' : ℝ}
    (hC'_pos : 0 < C') (hCA_30 : 30 ≤ C_A) (hB_eq : B = 3 * C_A ^ 2 + 2 * (A + 3))
    (hn100 : 100 ≤ n₀) (hm₀_le : m₀ ≤ n₀) (hm₀_sq : m₀ ^ 2 ≤ 100 * n₀)
    (hk_lt : k + 1 < n₀) (hd_ge : n₀ ≤ 10 * (n₀ - (k + 1)))
    (hhf : ∀ (θ : ℝ) (η : ZMod (3 ^ (n₀ - (k + 1) + m₀))),
        ¬ ((3 : ZMod (3 ^ (n₀ - (k + 1) + m₀))) ^ m₀ ∣ η) →
        ‖syrCharThetaLifted (n₀ - (k + 1)) (n₀ - (k + 1) + m₀) θ η‖ ≤
          C' * (((m₀ + 1 : ℕ) : ℝ) / ((n₀ - (k + 1) : ℕ) : ℝ)) ^ B) :
    let N := n₀ + m₀
    let T : ℝ := (N : ℝ) * (Real.log 3 / Real.log 2) - 3 * ((C_A : ℝ) ^ 2) * Real.log (N : ℝ)
    let goodPre : (Fin (k + 1) → Fin S) → Prop := fun t_pre =>
      (∀ i j : ℕ, i < j → j ≤ k + 1 →
        |((tupleSliceSum t_pre i j : ℕ) : ℝ) - 2 * ((j - i : ℕ) : ℝ)| ≤
          (C_A : ℝ) * (Real.sqrt (((j - i : ℕ) : ℝ) * Real.log (N : ℝ)) + Real.log (N : ℝ))) ∧
      ((tupleSliceSum t_pre 0 k : ℕ) : ℝ) ≤ T ∧
      T < ((tupleSliceSum t_pre 0 (k + 1) : ℕ) : ℝ) ∧
      tupleSliceSum t_pre 0 (k + 1) = l
    let g_kl : ZMod (3 ^ N) → ℝ := fun Y =>
      ∑ t ∈ Finset.univ.filter (fun t : Fin n₀ → Fin S =>
          (∑ i : Fin n₀, ((t i).val + 1)) = S ∧
          syrPrefixMod N t = Y ∧ goodPre (fun i => t ⟨i.val, by omega⟩)),
        geomTupleWeight t
    osc3 n₀ N (Nat.le_add_right n₀ m₀) g_kl ≤
      (2 * C' * (110 : ℝ) ^ B * (2 : ℝ) ^ (2 * C_A ^ 2)) * (n₀ : ℝ) ^ (-((A + 3 : ℕ) : ℝ)) := by
  intro N T goodPre g_kl
  have hn_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN100 : 100 ≤ N := by dsimp only [N]; omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_le_2n : (N : ℝ) ≤ 2 * (n₀ : ℝ) := by exact_mod_cast (show N ≤ 2 * n₀ by dsimp only [N]; omega)
  have hlogN_ge4 : (4 : ℝ) ≤ Real.log (N : ℝ) := log_nat_ge_four hN100
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  by_cases hne_l : ∃ t : Fin n₀ → Fin S,
      (∑ i : Fin n₀, ((t i).val + 1)) = S ∧ goodPre (fun i => t ⟨i.val, by omega⟩)
  · rcases hne_l with ⟨t_full, ht_sum, ht₀⟩
    set t₀ : Fin (k + 1) → Fin S := fun i => t_full ⟨i.val, by omega⟩
    have hlS : l ≤ S := by
      have hsub : tupleSliceSum t₀ 0 (k + 1) ≤ ∑ i : Fin n₀, ((t_full i).val + 1) := by
        rw [← tupleSliceSum_zero_self t_full]
        have hpre : tupleSliceSum t₀ 0 (k + 1) = tupleSliceSum t_full 0 (k + 1) := by
          unfold tupleSliceSum
          refine Finset.sum_bij (fun (i : Fin (k + 1)) _ => (⟨i.val, by omega⟩ : Fin n₀)) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
          · intro a _ b _ hab; exact Fin.ext (congrArg (Fin.val : Fin n₀ → ℕ) hab)
          · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
            exact ⟨⟨r.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩, Fin.ext rfl⟩
        rw [hpre]; unfold tupleSliceSum
        apply Finset.sum_le_sum_of_subset
        intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; omega
      calc l = tupleSliceSum t₀ 0 (k + 1) := ht₀.2.2.2.symm
        _ ≤ ∑ i : Fin n₀, ((t_full i).val + 1) := hsub
        _ = S := ht_sum
    have hl_ub : (l : ℝ) ≤
        (N : ℝ) * (Real.log 3 / Real.log 2) - (29 / 10 : ℝ) * ((C_A : ℝ) ^ 2) * Real.log (N : ℝ) := by
      have hstep_good := ht₀.1 k (k + 1) (Nat.lt_succ_self k) le_rfl
      simp only [Nat.add_sub_cancel_left] at hstep_good
      have hhi := (abs_le.mp hstep_good).2
      have hadd := (tupleSliceSum_add t₀ (Nat.zero_le k) (Nat.le_succ k)).symm
      have hsq : Real.sqrt (1 * Real.log (N : ℝ)) ≤ Real.log (N : ℝ) := by
        rw [one_mul]
        calc Real.sqrt (Real.log (N : ℝ)) ≤ Real.sqrt ((Real.log (N : ℝ)) ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith only [hlogN_ge4])
          _ = Real.log (N : ℝ) := Real.sqrt_sq (le_of_lt hlogN_pos)
      have hCA_R : (30 : ℝ) ≤ (C_A : ℝ) := by exact_mod_cast hCA_30
      have hstep_le : ((tupleSliceSum t₀ k (k + 1) : ℕ) : ℝ) ≤ 2 + 2 * (C_A : ℝ) * Real.log (N : ℝ) := by
        push_cast at hhi hsq; nlinarith only [hhi, hsq, hCA_R]
      have hstep_small : (2 : ℝ) + 2 * (C_A : ℝ) * Real.log (N : ℝ) ≤
          (1 / 10 : ℝ) * ((C_A : ℝ) ^ 2) * Real.log (N : ℝ) := by
        have h1 : (2 : ℝ) ≤ (C_A : ℝ) * Real.log (N : ℝ) := by nlinarith only [hCA_R, hlogN_ge4]
        have h2 : 3 * (C_A : ℝ) ≤ (1 / 10 : ℝ) * ((C_A : ℝ) ^ 2) := by nlinarith only [hCA_R]
        nlinarith only [h1, h2, hlogN_pos]
      have hcast_add : ((l : ℕ) : ℝ) =
          ((tupleSliceSum t₀ 0 k : ℕ) : ℝ) + ((tupleSliceSum t₀ k (k + 1) : ℕ) : ℝ) := by
        rw [← ht₀.2.2.2]; exact_mod_cast hadd
      linarith [ht₀.2.1]
    have hl_lb : T < (l : ℝ) := by rw [← ht₀.2.2.2]; exact ht₀.2.2.1
    let g_pre : ZMod (3 ^ N) → ℝ := fun Y =>
      ∑ t_pre ∈ Finset.univ.filter (fun t_pre : Fin (k + 1) → Fin S =>
          syrPrefixMod N t_pre = Y ∧ goodPre t_pre),
        geomTupleWeight t_pre
    have hm₀_ratio :
        (((m₀ + 1 : ℕ) : ℝ) / ((n₀ - (k + 1) : ℕ) : ℝ)) ≤ 110 * (n₀ : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hm₀_rt : (m₀ : ℝ) ≤ 10 * Real.sqrt (n₀ : ℝ) := by
        have hsq : (m₀ : ℝ) ^ 2 ≤ (10 * Real.sqrt (n₀ : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (le_of_lt hn_pos)]
          have : ((m₀ ^ 2 : ℕ) : ℝ) ≤ ((100 * n₀ : ℕ) : ℝ) := by exact_mod_cast hm₀_sq
          push_cast at this; linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) m₀, Real.sqrt_nonneg (n₀ : ℝ)]
      have hrt_ge10 : (10 : ℝ) ≤ Real.sqrt (n₀ : ℝ) := by
        have h100 : (10 : ℝ) ^ 2 ≤ (n₀ : ℝ) := by exact_mod_cast hn100
        have := Real.sqrt_le_sqrt h100
        rwa [Real.sqrt_sq (by norm_num)] at this
      have hm1_le : ((m₀ + 1 : ℕ) : ℝ) ≤ 11 * Real.sqrt (n₀ : ℝ) := by push_cast; linarith
      have hd_pos : (0 : ℝ) < ((n₀ - (k + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hd_geR : (n₀ : ℝ) / 10 ≤ ((n₀ - (k + 1) : ℕ) : ℝ) := by
        have : (n₀ : ℝ) ≤ 10 * ((n₀ - (k + 1) : ℕ) : ℝ) := by exact_mod_cast hd_ge
        linarith
      have hinv_rt : Real.sqrt (n₀ : ℝ) / (n₀ : ℝ) = (n₀ : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_neg (le_of_lt hn_pos)]
        have h1 : (n₀ : ℝ) = (n₀ : ℝ) ^ (1 / 2 : ℝ) * (n₀ : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have hpos_half : (0 : ℝ) < (n₀ : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hn_pos _
        conv_lhs => arg 2; rw [h1]
        field_simp [ne_of_gt hpos_half]
      calc ((m₀ + 1 : ℕ) : ℝ) / ((n₀ - (k + 1) : ℕ) : ℝ)
          ≤ (11 * Real.sqrt (n₀ : ℝ)) / ((n₀ : ℝ) / 10) :=
            div_le_div₀ (by positivity) hm1_le (by positivity) hd_geR
        _ = 110 * (Real.sqrt (n₀ : ℝ) / (n₀ : ℝ)) := by ring
        _ = 110 * (n₀ : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [hinv_rt]
    have hpow_ratio :
        (((m₀ + 1 : ℕ) : ℝ) / ((n₀ - (k + 1) : ℕ) : ℝ)) ^ B ≤
          (110 : ℝ) ^ B * (n₀ : ℝ) ^ (-(B : ℝ) / 2) := by
      have h1 := pow_le_pow_left₀ (by positivity) hm₀_ratio B
      rw [mul_pow, ← Real.rpow_natCast ((n₀ : ℝ) ^ (-(1 / 2 : ℝ))) B,
        ← Real.rpow_mul (le_of_lt hn_pos)] at h1
      have hexp : -(1 / 2 : ℝ) * (B : ℝ) = -(B : ℝ) / 2 := by ring
      rwa [hexp] at h1
    have hsq_osc :
        (osc3 n₀ N (Nat.le_add_right n₀ m₀) g_kl) ^ 2 ≤
          (2 * C' * (110 : ℝ) ^ B * (n₀ : ℝ) ^ (-(B : ℝ) / 2)) ^ 2 *
            (((3 ^ N : ℕ) : ℝ) * ∑ Y : ZMod (3 ^ N), (g_pre Y) ^ 2) := by
      refine le_trans (osc3_sq_le_high_freq_dft3 (Nat.le_add_right n₀ m₀) g_kl) ?_
      have hsub_N : N - n₀ = m₀ := by dsimp only [N]; omega
      have hterm_le :
          ∀ ξ ∈ Finset.univ.filter (fun ξ : ZMod (3 ^ N) => ¬ ((3 : ZMod (3 ^ N)) ^ (N - n₀) ∣ ξ)),
            ‖dft3 N (fun Y => (g_kl Y : ℂ)) ξ‖ ^ 2 ≤
              (2 * C' * (110 : ℝ) ^ B * (n₀ : ℝ) ^ (-(B : ℝ) / 2)) ^ 2 *
                ‖dft3 N (fun Y => (g_pre Y : ℂ)) ξ‖ ^ 2 := by
        intro ξ hξ
        have hndvd_raw : ¬ ((3 : ZMod (3 ^ N)) ^ (N - n₀) ∣ ξ) := (Finset.mem_filter.mp hξ).2
        have hndvd_m₀ : ¬ ((3 : ZMod (3 ^ N)) ^ m₀ ∣ ξ) := by rwa [hsub_N] at hndvd_raw
        set d := n₀ - (k + 1)
        set η : ZMod (3 ^ (d + m₀)) := projThreePow (d + m₀) N (by dsimp only [d, N]; omega)
          (ξ * inv2ModThreePow N ^ l)
        have hη_ndvd : ¬ ((3 : ZMod (3 ^ (d + m₀))) ^ m₀ ∣ η) := by
          intro hdvd
          apply hndvd_m₀
          rw [three_pow_dvd_iff_projThreePow_eq_zero (by dsimp only [N]; omega)]
          rw [three_pow_dvd_iff_projThreePow_eq_zero (by omega : m₀ ≤ d + m₀)] at hdvd
          have htrans : projThreePow m₀ N (by dsimp only [N]; omega) (ξ * inv2ModThreePow N ^ l) = 0 := by
            dsimp only [η] at hdvd
            rwa [projThreePow_trans] at hdvd
          rw [map_mul, map_pow, projThreePow_inv2] at htrans
          have hmul2 := congrArg (fun z => z * (2 : ZMod (3 ^ m₀)) ^ l) htrans
          simp only [zero_mul] at hmul2
          have hcancel : inv2ModThreePow m₀ ^ l * (2 : ZMod (3 ^ m₀)) ^ l = 1 := by
            rw [← mul_pow, mul_comm, two_mul_inv2ModThreePow, one_pow]
          rw [mul_assoc, hcancel, mul_one] at hmul2
          exact hmul2
        have hfac := prefix_suffix_dft3_factor_lifted (n₀ := n₀) (m₀ := m₀) hk_lt hlS goodPre
          (fun _ h => h.2.2.2) ξ
        have hfac' :
            dft3 N (fun Y => (g_kl Y : ℂ)) ξ =
              dft3 N (fun Y => (g_pre Y : ℂ)) ξ *
                dft3 (d + m₀) (fun Z => (syrSumWeightLifted d (d + m₀) (S - l) Z : ℂ)) η := by
          dsimp only [g_kl, g_pre, η]
          convert hfac using 2
          · ext Y; congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext t; simp [N]
          · congr 1; ext Y; congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext t_pre; simp [N]
        rw [hfac', norm_mul]
        have hsuf_le :
            ‖dft3 (d + m₀) (fun Z => (syrSumWeightLifted d (d + m₀) (S - l) Z : ℂ)) η‖ ≤
              2 * C' * (110 : ℝ) ^ B * (n₀ : ℝ) ^ (-(B : ℝ) / 2) := by
          have hinv := norm_dft3_syrSumWeightLifted_le (by omega : 1 ≤ d) (d + m₀) (S - l) η
            (by positivity) (fun θ => hhf θ η hη_ndvd)
          refine le_trans hinv ?_
          have := mul_le_mul_of_nonneg_left hpow_ratio (by positivity : (0 : ℝ) ≤ 2 * C')
          linarith
        have hnorm_le :
            ‖dft3 N (fun Y => (g_pre Y : ℂ)) ξ‖ *
              ‖dft3 (d + m₀) (fun Z => (syrSumWeightLifted d (d + m₀) (S - l) Z : ℂ)) η‖ ≤
            (2 * C' * (110 : ℝ) ^ B * (n₀ : ℝ) ^ (-(B : ℝ) / 2)) *
              ‖dft3 N (fun Y => (g_pre Y : ℂ)) ξ‖ := by
          have := mul_le_mul_of_nonneg_left hsuf_le (norm_nonneg (dft3 N (fun Y => (g_pre Y : ℂ)) ξ))
          linarith
        exact le_trans (pow_le_pow_left₀ (by positivity) hnorm_le 2) (le_of_eq (mul_pow _ _ 2))
      calc
        ∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod (3 ^ N) => ¬ ((3 : ZMod (3 ^ N)) ^ (N - n₀) ∣ ξ)),
            ‖dft3 N (fun Y => (g_kl Y : ℂ)) ξ‖ ^ 2
            ≤ ∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod (3 ^ N) => ¬ ((3 : ZMod (3 ^ N)) ^ (N - n₀) ∣ ξ)),
                (2 * C' * (110 : ℝ) ^ B * (n₀ : ℝ) ^ (-(B : ℝ) / 2)) ^ 2 *
                  ‖dft3 N (fun Y => (g_pre Y : ℂ)) ξ‖ ^ 2 := Finset.sum_le_sum hterm_le
        _ ≤ ∑ ξ : ZMod (3 ^ N),
              (2 * C' * (110 : ℝ) ^ B * (n₀ : ℝ) ^ (-(B : ℝ) / 2)) ^ 2 *
                ‖dft3 N (fun Y => (g_pre Y : ℂ)) ξ‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
        _ = (2 * C' * (110 : ℝ) ^ B * (n₀ : ℝ) ^ (-(B : ℝ) / 2)) ^ 2 *
              ∑ ξ : ZMod (3 ^ N), ‖dft3 N (fun Y => (g_pre Y : ℂ)) ξ‖ ^ 2 := by rw [← Finset.mul_sum]
        _ = (2 * C' * (110 : ℝ) ^ B * (n₀ : ℝ) ^ (-(B : ℝ) / 2)) ^ 2 *
              (((3 ^ N : ℕ) : ℝ) * ∑ Y : ZMod (3 ^ N), (g_pre Y) ^ 2) := by
              rw [dft3_plancherel]; congr 2
              apply Finset.sum_congr rfl; intro Y _
              rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hg_pre_le : ∀ Y : ZMod (3 ^ N), g_pre Y ≤ (1 / 2 : ℝ) ^ l := by
      intro Y
      let S_Y := Finset.univ.filter (fun t_pre : Fin (k + 1) → Fin S =>
          syrPrefixMod N t_pre = Y ∧ goodPre t_pre)
      have hcard1 : S_Y.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro t₁ ht₁ t₂ ht₂
        have h1 := (Finset.mem_filter.mp ht₁).2
        have h2 := (Finset.mem_filter.mp ht₂).2
        have hg_of : ∀ t_pre : Fin (k + 1) → Fin S, goodPre t_pre →
            ∀ r : Fin (k + 1),
              2 * ((r.val + 1 : ℕ) : ℝ) -
                (C_A : ℝ) * (Real.sqrt (((r.val + 1 : ℕ) : ℝ) * Real.log (N : ℝ)) + Real.log (N : ℝ)) ≤
              ((tupleSliceSum t_pre 0 (r.val + 1) : ℕ) : ℝ) := by
          intro t_pre hgp r
          have hr := hgp.1 0 (r.val + 1) (by omega) (Nat.succ_le_of_lt r.isLt)
          simp only [Nat.sub_zero] at hr
          linarith [(abs_le.mp hr).1]
        exact syrPrefixMod_inj_of_good (by omega : 4 ≤ C_A) hN100
          h1.2.2.2.2 h2.2.2.2.2 hl_ub (hg_of t₁ h1.2) (hg_of t₂ h2.2) (h1.1.trans h2.1.symm)
      have hwt_eq : ∀ t_pre ∈ S_Y, geomTupleWeight t_pre = (1 / 2 : ℝ) ^ l := by
        intro t_pre ht; unfold geomTupleWeight
        rw [← tupleSliceSum_zero_self t_pre, (Finset.mem_filter.mp ht).2.2.2.2.2]
      change ∑ t_pre ∈ S_Y, geomTupleWeight t_pre ≤ (1 / 2 : ℝ) ^ l
      rw [Finset.sum_congr rfl hwt_eq, Finset.sum_const, nsmul_eq_mul]
      have hcR : (S_Y.card : ℝ) ≤ 1 := by exact_mod_cast hcard1
      have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ l := by positivity
      nlinarith only [hcR, hpow_nn]
    have hg_pre_sum_le1 : ∑ Y : ZMod (3 ^ N), g_pre Y ≤ 1 := by
      dsimp only [g_pre]
      have hfib :
          ∑ Y : ZMod (3 ^ N),
            ∑ t_pre ∈ Finset.univ.filter (fun t_pre : Fin (k + 1) → Fin S =>
                syrPrefixMod N t_pre = Y ∧ goodPre t_pre),
              geomTupleWeight t_pre =
          ∑ t_pre ∈ Finset.univ.filter goodPre, geomTupleWeight t_pre := by
        rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod (3 ^ N))))
          (g := syrPrefixMod N) (fun _ _ => Finset.mem_univ _)]
        apply Finset.sum_congr rfl; intro Y _
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext t_pre; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [hfib]
      calc ∑ t_pre ∈ Finset.univ.filter goodPre, geomTupleWeight t_pre
          ≤ ∑ t_pre : Fin (k + 1) → Fin S, geomTupleWeight t_pre :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => geomTupleWeight_nonneg _)
        _ = (1 - (1 / 2 : ℝ) ^ S) ^ (k + 1) := sum_geomTupleWeight (k + 1) S
        _ ≤ 1 := pow_le_one₀
            (by linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := S)])
            (by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ S by positivity])
    have hcoll :
        ((3 ^ N : ℕ) : ℝ) * ∑ Y : ZMod (3 ^ N), (g_pre Y) ^ 2 ≤
          ((2 : ℝ) ^ (2 * C_A ^ 2)) ^ 2 * (n₀ : ℝ) ^ ((3 * C_A ^ 2 : ℕ) : ℝ) := by
      have hsum_sq : ∑ Y : ZMod (3 ^ N), (g_pre Y) ^ 2 ≤ (1 / 2 : ℝ) ^ l := by
        calc ∑ Y : ZMod (3 ^ N), (g_pre Y) ^ 2
            ≤ ∑ Y : ZMod (3 ^ N), (1 / 2 : ℝ) ^ l * g_pre Y := by
              apply Finset.sum_le_sum; intro Y _
              have hnn : 0 ≤ g_pre Y := Finset.sum_nonneg (fun _ _ => geomTupleWeight_nonneg _)
              rw [sq]; exact mul_le_mul_of_nonneg_right (hg_pre_le Y) hnn
          _ = (1 / 2 : ℝ) ^ l * ∑ Y : ZMod (3 ^ N), g_pre Y := by rw [← Finset.mul_sum]
          _ ≤ (1 / 2 : ℝ) ^ l * 1 := mul_le_mul_of_nonneg_left hg_pre_sum_le1 (by positivity)
          _ = (1 / 2 : ℝ) ^ l := mul_one _
      have h3N_2l : ((3 ^ N : ℕ) : ℝ) * (1 / 2 : ℝ) ^ l ≤ (N : ℝ) ^ ((3 * C_A ^ 2 : ℕ) : ℝ) := by
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hlog2_lt1 : Real.log 2 < 1 := lt_trans log_two_lt_070 (by norm_num)
        have hlhs : ((3 ^ N : ℕ) : ℝ) * (1 / 2 : ℝ) ^ l =
            Real.exp ((N : ℝ) * Real.log 3 - (l : ℝ) * Real.log 2) := by
          push_cast
          rw [one_div_pow, mul_one_div, Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
            Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
        have hrhs : (N : ℝ) ^ ((3 * C_A ^ 2 : ℕ) : ℝ) =
            Real.exp (((3 * C_A ^ 2 : ℕ) : ℝ) * Real.log (N : ℝ)) := by
          rw [Real.rpow_def_of_pos hN_pos, mul_comm]
        rw [hlhs, hrhs]; apply Real.exp_le_exp.mpr
        have hT_mul :
            (N : ℝ) * Real.log 3 - 3 * ((C_A : ℝ) ^ 2) * Real.log (N : ℝ) * Real.log 2 <
              (l : ℝ) * Real.log 2 := by
          have h1 := mul_lt_mul_of_pos_right hl_lb hlog2_pos
          have hdiv : (N : ℝ) * (Real.log 3 / Real.log 2) * Real.log 2 = (N : ℝ) * Real.log 3 := by
            field_simp [ne_of_gt hlog2_pos]
          dsimp only [T] at h1; linarith
        have hnn_3CA : 0 ≤ 3 * ((C_A : ℝ) ^ 2) * Real.log (N : ℝ) := by positivity
        push_cast; nlinarith only [hT_mul, hlog2_lt1, hnn_3CA]
      have hN_pow : (N : ℝ) ^ ((3 * C_A ^ 2 : ℕ) : ℝ) ≤
          ((2 : ℝ) ^ (2 * C_A ^ 2)) ^ 2 * (n₀ : ℝ) ^ ((3 * C_A ^ 2 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast, Real.rpow_natCast]
        calc (N : ℝ) ^ (3 * C_A ^ 2)
            ≤ (2 * (n₀ : ℝ)) ^ (3 * C_A ^ 2) := pow_le_pow_left₀ (le_of_lt hN_pos) hN_le_2n _
          _ = (2 : ℝ) ^ (3 * C_A ^ 2) * (n₀ : ℝ) ^ (3 * C_A ^ 2) := mul_pow _ _ _
          _ ≤ ((2 : ℝ) ^ (2 * C_A ^ 2)) ^ 2 * (n₀ : ℝ) ^ (3 * C_A ^ 2) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              rw [← pow_mul]
              exact pow_le_pow_right₀ (by norm_num) (by omega)
      exact le_trans (mul_le_mul_of_nonneg_left hsum_sq (by positivity)) (le_trans h3N_2l hN_pow)
    have hsq_final :
        (osc3 n₀ N (Nat.le_add_right n₀ m₀) g_kl) ^ 2 ≤
          ((2 * C' * (110 : ℝ) ^ B * (2 : ℝ) ^ (2 * C_A ^ 2)) * (n₀ : ℝ) ^ (-((A + 3 : ℕ) : ℝ))) ^ 2 := by
      refine le_trans hsq_osc ?_
      refine le_trans (mul_le_mul_of_nonneg_left hcoll (sq_nonneg _)) ?_
      have hpow_comb :
          ((n₀ : ℝ) ^ (-(B : ℝ) / 2)) ^ 2 * (n₀ : ℝ) ^ ((3 * C_A ^ 2 : ℕ) : ℝ) =
            ((n₀ : ℝ) ^ (-((A + 3 : ℕ) : ℝ))) ^ 2 := by
        have h1 : ((n₀ : ℝ) ^ (-(B : ℝ) / 2)) ^ 2 = (n₀ : ℝ) ^ (-(B : ℝ)) := by
          rw [← Real.rpow_natCast ((n₀ : ℝ) ^ (-(B : ℝ) / 2)) 2, ← Real.rpow_mul (le_of_lt hn_pos)]
          congr 1; push_cast; ring
        have h2 : ((n₀ : ℝ) ^ (-((A + 3 : ℕ) : ℝ))) ^ 2 = (n₀ : ℝ) ^ (-2 * ((A + 3 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast ((n₀ : ℝ) ^ (-((A + 3 : ℕ) : ℝ))) 2, ← Real.rpow_mul (le_of_lt hn_pos)]
          congr 1; push_cast; ring
        rw [h1, h2, ← Real.rpow_add hn_pos]
        congr 1; rw [hB_eq]; push_cast; ring
      have hrw :
          (2 * C' * (110 : ℝ) ^ B * (n₀ : ℝ) ^ (-(B : ℝ) / 2)) ^ 2 *
              (((2 : ℝ) ^ (2 * C_A ^ 2)) ^ 2 * (n₀ : ℝ) ^ ((3 * C_A ^ 2 : ℕ) : ℝ)) =
            (2 * C' * (110 : ℝ) ^ B * (2 : ℝ) ^ (2 * C_A ^ 2)) ^ 2 *
              (((n₀ : ℝ) ^ (-(B : ℝ) / 2)) ^ 2 * (n₀ : ℝ) ^ ((3 * C_A ^ 2 : ℕ) : ℝ)) := by ring
      rw [hrw, hpow_comb, ← mul_pow]
    have hnn_l : 0 ≤ osc3 n₀ N (Nat.le_add_right n₀ m₀) g_kl := osc3_nonneg _ _
    have hnn_r : 0 ≤ (2 * C' * (110 : ℝ) ^ B * (2 : ℝ) ^ (2 * C_A ^ 2)) *
        (n₀ : ℝ) ^ (-((A + 3 : ℕ) : ℝ)) := by positivity
    nlinarith only [hsq_final, hnn_l, hnn_r]
  · push Not at hne_l
    have hg0 : g_kl = fun _ => 0 := by
      funext Y; dsimp only [g_kl]
      apply Finset.sum_eq_zero; intro t ht
      have h := (Finset.mem_filter.mp ht).2
      exact absurd h.2.2 (hne_l t h.1)
    rw [hg0]
    have h0 : osc3 n₀ N (Nat.le_add_right n₀ m₀) (fun _ => (0 : ℝ)) = 0 := by simp [osc3, avg3]
    rw [h0]; positivity

/-- **Uniform-in-`S` Top-`m₀` Lifted Oscillation Bound (`osc3_syrSumWeightLifted_superpoly`)**:
for every `A : ℕ`, there exists `C > 0` such that for all `n₀ ≥ 1`, `m₀ ^ 2 ≤ 100 * n₀`, and ALL
`S : ℕ`, `osc3 n₀ (n₀ + m₀) _ (syrSumWeightLifted n₀ (n₀ + m₀) S) ≤ C * n₀ ^ (-A)`. -/
theorem osc3_syrSumWeightLifted_superpoly (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ n₀ m₀ S : ℕ, 1 ≤ n₀ → m₀ ^ 2 ≤ 100 * n₀ →
        osc3 n₀ (n₀ + m₀) (Nat.le_add_right n₀ m₀) (syrSumWeightLifted n₀ (n₀ + m₀) S) ≤
          C * (n₀ : ℝ) ^ (-(A : ℝ)) := by
  let C_A : ℕ := max 30 (12 * (A + 4))
  have hCA_30 : 30 ≤ C_A := le_max_left _ _
  have hCA_12 : 12 * (A + 4) ≤ C_A := le_max_right _ _
  let B : ℕ := 3 * C_A ^ 2 + 2 * (A + 3)
  obtain ⟨C', hC'_pos, hhf⟩ := syrCharThetaLifted_high_freq_bound B
  obtain ⟨N₀, hN₀_1M, hN₀_bound⟩ := log_le_sqrt_div_sm (3 * ((C_A : ℝ) ^ 2) + (C_A : ℝ) + 4) (by positivity)
  let C_small : ℝ := 2 * ((N₀ : ℝ) ^ A)
  let C_slice : ℝ := 2 * C' * (110 : ℝ) ^ B * (2 : ℝ) ^ (2 * C_A ^ 2)
  let C_big : ℝ := 16 + 4 * C_slice
  refine ⟨max C_small C_big + 1, by positivity, fun n₀ m₀ S hn₁ hm₀_sq => ?_⟩
  have hn_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₁
  by_cases hsmall : n₀ < N₀
  · have hosc2 : osc3 n₀ (n₀ + m₀) (Nat.le_add_right n₀ m₀) (syrSumWeightLifted n₀ (n₀ + m₀) S) ≤ 2 := by
      refine le_trans (osc3_le_two_mul_l1 (Nat.le_add_right n₀ m₀) _) ?_
      have hsum : ∑ Y : ZMod (3 ^ (n₀ + m₀)), |syrSumWeightLifted n₀ (n₀ + m₀) S Y| = syrSumProb n₀ S := by
        have habs : ∑ Y : ZMod (3 ^ (n₀ + m₀)), |syrSumWeightLifted n₀ (n₀ + m₀) S Y| =
            ∑ Y : ZMod (3 ^ (n₀ + m₀)), syrSumWeightLifted n₀ (n₀ + m₀) S Y :=
          Finset.sum_congr rfl (fun Y _ => abs_of_nonneg (syrSumWeightLifted_nonneg _ _ _ _))
        rw [habs, sum_syrSumWeightLifted_eq_syrSumProb hn₁]
      rw [hsum]; linarith [syrSumProb_le_one n₀ S]
    have hn_le : (n₀ : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast le_of_lt hsmall
    have hpow : (n₀ : ℝ) ^ A ≤ (N₀ : ℝ) ^ A := pow_le_pow_left₀ (le_of_lt hn_pos) hn_le A
    have hmul : (n₀ : ℝ) ^ (-(A : ℝ)) * (n₀ : ℝ) ^ A = 1 := by
      rw [← Real.rpow_natCast (n₀ : ℝ) A, ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero]
    have h2_le : (2 : ℝ) ≤ C_small * (n₀ : ℝ) ^ (-(A : ℝ)) := by
      dsimp only [C_small]
      have h1 : 2 * (n₀ : ℝ) ^ A ≤ 2 * (N₀ : ℝ) ^ A := by linarith
      have h2' := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.rpow_pos_of_pos hn_pos (-(A : ℝ))))
      calc (2 : ℝ) = 2 * ((n₀ : ℝ) ^ (-(A : ℝ)) * (n₀ : ℝ) ^ A) := by rw [hmul, mul_one]
        _ = 2 * (n₀ : ℝ) ^ A * (n₀ : ℝ) ^ (-(A : ℝ)) := by ring
        _ ≤ 2 * (N₀ : ℝ) ^ A * (n₀ : ℝ) ^ (-(A : ℝ)) := h2'
    have hle_max : C_small ≤ max C_small C_big + 1 := by linarith [le_max_left C_small C_big]
    exact le_trans hosc2 (le_trans h2_le
      (mul_le_mul_of_nonneg_right hle_max (le_of_lt (Real.rpow_pos_of_pos hn_pos _))))
  · push Not at hsmall
    have hn1M : 1000000 ≤ n₀ := le_trans hN₀_1M hsmall
    have hn100 : 100 ≤ n₀ := by omega
    have hm₀_le_n100 : 100 * m₀ ≤ n₀ := by nlinarith
    have hm₀_le : m₀ ≤ n₀ := by omega
    set N : ℕ := n₀ + m₀
    have hN_le_2n : (N : ℝ) ≤ 2 * (n₀ : ℝ) := by exact_mod_cast (show N ≤ 2 * n₀ by dsimp only [N]; omega)
    have hN_le_101 : (N : ℝ) ≤ (101 / 100 : ℝ) * (n₀ : ℝ) := by
      have : 100 * N ≤ 101 * n₀ := by dsimp only [N]; omega
      have hR : (100 : ℝ) * (N : ℝ) ≤ 101 * (n₀ : ℝ) := by exact_mod_cast this
      linarith
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by dsimp only [N]; omega)
    have hlogN_le_log2n : Real.log (N : ℝ) ≤ Real.log (2 * (n₀ : ℝ)) :=
      Real.log_le_log hN_pos hN_le_2n
    have hlogN_ge4 : (4 : ℝ) ≤ Real.log (N : ℝ) := log_nat_ge_four (by dsimp only [N]; omega)
    have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
    have hgrowth := hN₀_bound n₀ hsmall
    let W_fun : ZMod (3 ^ N) → ℝ := fun Y =>
      ∑ t ∈ Finset.univ.filter (fun t : Fin n₀ → Fin S =>
          (∑ i : Fin n₀, ((t i).val + 1)) = S ∧ syrPrefixMod N t = Y),
        geomTupleWeight t
    have hW_eq : syrSumWeightLifted n₀ N S = W_fun :=
      funext (fun Y => syrSumWeightLifted_eq_trunc hn₁ le_rfl Y)
    rw [hW_eq]
    let goodSlice (t : Fin n₀ → Fin S) (i j : ℕ) : Prop :=
      |((tupleSliceSum t i j : ℕ) : ℝ) - 2 * ((j - i : ℕ) : ℝ)| ≤
        (C_A : ℝ) * (Real.sqrt (((j - i : ℕ) : ℝ) * Real.log (N : ℝ)) + Real.log (N : ℝ))
    let E (t : Fin n₀ → Fin S) : Prop :=
      ∀ i j : ℕ, i < j → j ≤ n₀ → goodSlice t i j
    have hnotE_bound :
        ∑ t ∈ Finset.univ.filter (fun t : Fin n₀ → Fin S =>
            (∑ i : Fin n₀, ((t i).val + 1)) = S ∧ ¬ E t),
          geomTupleWeight t ≤ 4 * (n₀ : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => geomTupleWeight_nonneg _))
        (goodEvent_compl_weight_le_lifted hCA_12 hn100 (Nat.le_add_right n₀ m₀))
      intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact ht.2
    let T : ℝ := (N : ℝ) * (Real.log 3 / Real.log 2) - 3 * ((C_A : ℝ) ^ 2) * Real.log (N : ℝ)
    let Kmax : ℕ := 17 * n₀ / 20
    have hCA_le_comb : (C_A : ℝ) ≤ 3 * ((C_A : ℝ) ^ 2) + (C_A : ℝ) + 4 := by
      linarith [show (0 : ℝ) ≤ 3 * ((C_A : ℝ) ^ 2) + 4 by positivity]
    have h3CA_le_comb : 3 * ((C_A : ℝ) ^ 2) ≤ 3 * ((C_A : ℝ) ^ 2) + (C_A : ℝ) + 4 := by
      linarith [show (0 : ℝ) ≤ (C_A : ℝ) + 4 by positivity]
    have h3CA_log : 3 * ((C_A : ℝ) ^ 2) * Real.log (N : ℝ) ≤ (n₀ : ℝ) / 100 :=
      le_trans (mul_le_mul_of_nonneg_left hlogN_le_log2n (by positivity))
        (le_trans (mul_le_mul_of_nonneg_right h3CA_le_comb (le_of_lt (lt_of_lt_of_le hlogN_pos hlogN_le_log2n)))
          hgrowth.1)
    have hCA_log : (C_A : ℝ) * Real.log (N : ℝ) ≤ (n₀ : ℝ) / 100 :=
      le_trans (mul_le_mul_of_nonneg_left hlogN_le_log2n (by positivity))
        (le_trans (mul_le_mul_of_nonneg_right hCA_le_comb (le_of_lt (lt_of_lt_of_le hlogN_pos hlogN_le_log2n)))
          hgrowth.1)
    have hCA_sqrt : (C_A : ℝ) * Real.sqrt ((n₀ : ℝ) * Real.log (N : ℝ)) ≤ (n₀ : ℝ) / 100 :=
      le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlogN_le_log2n (le_of_lt hn_pos)))
          (by positivity))
        (le_trans (mul_le_mul_of_nonneg_right hCA_le_comb (Real.sqrt_nonneg _)) hgrowth.2)
    have hT_pos : (0 : ℝ) < T := by
      have h32 := log_three_div_log_two_gt
      have hNge : (n₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.le_add_right n₀ m₀)
      dsimp only [T]; nlinarith
    have hT_lt : T < (162 / 100 : ℝ) * (n₀ : ℝ) := by
      have h85 := mul_lt_mul_of_pos_left log_three_div_log_two_lt hN_pos
      have hnn : 0 ≤ 3 * ((C_A : ℝ) ^ 2) * Real.log (N : ℝ) := by positivity
      dsimp only [T]; nlinarith
    let B_k (k : ℕ) (t : Fin n₀ → Fin S) : Prop :=
      ((tupleSliceSum t 0 k : ℕ) : ℝ) ≤ T ∧ T < ((tupleSliceSum t 0 (k + 1) : ℕ) : ℝ)
    have hBk_disj : ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → ∀ t : Fin n₀ → Fin S, ¬ (B_k k₁ t ∧ B_k k₂ t) := by
      intro k₁ k₂ hne t ⟨h1, h2⟩
      have hmono : ∀ a b : ℕ, a ≤ b → tupleSliceSum t 0 a ≤ tupleSliceSum t 0 b := by
        intro a b hab; unfold tupleSliceSum
        apply Finset.sum_le_sum_of_subset
        intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ((tupleSliceSum t 0 (k₁ + 1) : ℕ) : ℝ) ≤ ((tupleSliceSum t 0 k₂ : ℕ) : ℝ) := by
          exact_mod_cast hmono (k₁ + 1) k₂ (by omega)
        linarith [h1.2, h2.1]
      · have hle : ((tupleSliceSum t 0 (k₂ + 1) : ℕ) : ℝ) ≤ ((tupleSliceSum t 0 k₁ : ℕ) : ℝ) := by
          exact_mod_cast hmono (k₂ + 1) k₁ (by omega)
        linarith [h2.2, h1.1]
    have hE_has_k : ∀ t : Fin n₀ → Fin S, E t → ∃ k ∈ Finset.range (Kmax + 1), B_k k t := by
      intro t hEt
      have hTn : T < ((tupleSliceSum t 0 n₀ : ℕ) : ℝ) := by
        have hgn := hEt 0 n₀ (by omega) le_rfl
        simp only [goodSlice, Nat.sub_zero] at hgn
        linarith [(abs_le.mp hgn).1]
      have hex : ∃ j : ℕ, T < ((tupleSliceSum t 0 j : ℕ) : ℝ) := ⟨n₀, hTn⟩
      let j₀ := Nat.find hex
      have hj₀_spec : T < ((tupleSliceSum t 0 j₀ : ℕ) : ℝ) := Nat.find_spec hex
      have hj₀_pos : 1 ≤ j₀ := by
        by_contra h0; have hj0 : j₀ = 0 := by omega
        rw [hj0, tupleSliceSum_zero_zero] at hj₀_spec
        simp only [Nat.cast_zero] at hj₀_spec; linarith
      let k := j₀ - 1
      have hk_succ : k + 1 = j₀ := Nat.sub_add_cancel hj₀_pos
      have hk_leT : ((tupleSliceSum t 0 k : ℕ) : ℝ) ≤ T := by
        have hnot := Nat.find_min hex (show k < j₀ by omega); linarith
      have hk_le_n : k ≤ n₀ := by have hle_j0 : j₀ ≤ n₀ := Nat.find_min' hex hTn; omega
      have hk_le_Kmax : k ≤ Kmax := by
        by_cases hk0 : k = 0
        · omega
        · have hgk := hEt 0 k (by omega) hk_le_n
          simp only [goodSlice, Nat.sub_zero] at hgk
          have hlo := (abs_le.mp hgk).1
          have hsq_k : Real.sqrt ((k : ℝ) * Real.log (N : ℝ)) ≤ Real.sqrt ((n₀ : ℝ) * Real.log (N : ℝ)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast hk_le_n) (le_of_lt hlogN_pos))
          have hsq_le : (C_A : ℝ) * Real.sqrt ((k : ℝ) * Real.log (N : ℝ)) ≤ (n₀ : ℝ) / 100 :=
            le_trans (mul_le_mul_of_nonneg_left hsq_k (Nat.cast_nonneg C_A)) hCA_sqrt
          have h2k : 2 * (k : ℝ) ≤ (17 / 10 : ℝ) * (n₀ : ℝ) := by linarith
          have h20k : 20 * k ≤ 17 * n₀ := by
            have hR : (20 * k : ℝ) ≤ (17 * n₀ : ℝ) := by linarith
            exact_mod_cast hR
          dsimp only [Kmax]; omega
      refine ⟨k, Finset.mem_range.mpr (by omega), hk_leT, ?_⟩
      rwa [hk_succ]
    let E_k (k : ℕ) (t : Fin n₀ → Fin S) : Prop :=
      ∀ i j : ℕ, i < j → j ≤ k + 1 → goodSlice t i j
    let μ_EkBk (k : ℕ) (Y : ZMod (3 ^ N)) : ℝ :=
      ∑ t ∈ Finset.univ.filter (fun t : Fin n₀ → Fin S =>
          (∑ i : Fin n₀, ((t i).val + 1)) = S ∧ syrPrefixMod N t = Y ∧ E_k k t ∧ B_k k t),
        geomTupleWeight t
    let μ_notE (Y : ZMod (3 ^ N)) : ℝ :=
      ∑ t ∈ Finset.univ.filter (fun t : Fin n₀ → Fin S =>
          (∑ i : Fin n₀, ((t i).val + 1)) = S ∧ syrPrefixMod N t = Y ∧ ¬ E t),
        geomTupleWeight t
    let μ_diff (Y : ZMod (3 ^ N)) : ℝ :=
      ∑ k ∈ Finset.range (Kmax + 1),
        ∑ t ∈ Finset.univ.filter (fun t : Fin n₀ → Fin S =>
            (∑ i : Fin n₀, ((t i).val + 1)) = S ∧ syrPrefixMod N t = Y ∧ E_k k t ∧ ¬ E t ∧ B_k k t),
          geomTupleWeight t
    have hW_decomp : ∀ Y : ZMod (3 ^ N),
        W_fun Y = (∑ k ∈ Finset.range (Kmax + 1), μ_EkBk k Y) + μ_notE Y - μ_diff Y := by
      intro Y
      have hE_split :
          W_fun Y =
            (∑ t ∈ Finset.univ.filter (fun t : Fin n₀ → Fin S =>
                (∑ i : Fin n₀, ((t i).val + 1)) = S ∧ syrPrefixMod N t = Y ∧ E t),
              geomTupleWeight t) + μ_notE Y := by
        dsimp only [W_fun, μ_notE]
        have hpart := (Finset.sum_filter_add_sum_filter_not
          (Finset.univ.filter (fun t : Fin n₀ → Fin S =>
              (∑ i : Fin n₀, ((t i).val + 1)) = S ∧ syrPrefixMod N t = Y))
          E geomTupleWeight).symm
        rw [hpart]; congr 1
        · refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        · refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      have hE_union :
          (∑ t ∈ Finset.univ.filter (fun t : Fin n₀ → Fin S =>
              (∑ i : Fin n₀, ((t i).val + 1)) = S ∧ syrPrefixMod N t = Y ∧ E t),
            geomTupleWeight t) =
          ∑ k ∈ Finset.range (Kmax + 1),
            ∑ t ∈ Finset.univ.filter (fun t : Fin n₀ → Fin S =>
                (∑ i : Fin n₀, ((t i).val + 1)) = S ∧ syrPrefixMod N t = Y ∧ E t ∧ B_k k t),
              geomTupleWeight t := by
        have hdisj : Set.PairwiseDisjoint (↑(Finset.range (Kmax + 1)) : Set ℕ)
            (fun k => Finset.univ.filter (fun t : Fin n₀ → Fin S =>
              (∑ i : Fin n₀, ((t i).val + 1)) = S ∧ syrPrefixMod N t = Y ∧ E t ∧ B_k k t)) := by
          intro k₁ _ k₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro t ht₁ ht₂
          exact hBk_disj k₁ k₂ hne t ⟨(Finset.mem_filter.mp ht₁).2.2.2.2, (Finset.mem_filter.mp ht₂).2.2.2.2⟩
        rw [← Finset.sum_biUnion hdisj]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        constructor
        · rintro ⟨hS, hmod, hEt⟩
          rcases hE_has_k t hEt with ⟨k, hk, hBk⟩
          exact ⟨k, hk, hS, hmod, hEt, hBk⟩
        · rintro ⟨_, _, hS, hmod, hEt, _⟩; exact ⟨hS, hmod, hEt⟩
      have hEk_split : ∀ k ∈ Finset.range (Kmax + 1),
          μ_EkBk k Y =
            (∑ t ∈ Finset.univ.filter (fun t : Fin n₀ → Fin S =>
                (∑ i : Fin n₀, ((t i).val + 1)) = S ∧ syrPrefixMod N t = Y ∧ E t ∧ B_k k t),
              geomTupleWeight t) +
            (∑ t ∈ Finset.univ.filter (fun t : Fin n₀ → Fin S =>
                (∑ i : Fin n₀, ((t i).val + 1)) = S ∧ syrPrefixMod N t = Y ∧ E_k k t ∧ ¬ E t ∧ B_k k t),
              geomTupleWeight t) := by
        intro k hk
        have hk_le : k + 1 ≤ n₀ := by
          have := Finset.mem_range.mp hk; dsimp only [Kmax] at this; omega
        dsimp only [μ_EkBk]
        have hpart := (Finset.sum_filter_add_sum_filter_not
          (Finset.univ.filter (fun t : Fin n₀ → Fin S =>
              (∑ i : Fin n₀, ((t i).val + 1)) = S ∧ syrPrefixMod N t = Y ∧ E_k k t ∧ B_k k t))
          E geomTupleWeight).symm
        rw [hpart]; congr 1
        · refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨hS, hmod, _, hBk⟩, hEt⟩; exact ⟨hS, hmod, hEt, hBk⟩
          · rintro ⟨hS, hmod, hEt, hBk⟩
            exact ⟨⟨hS, hmod, fun i j hij hjk => hEt i j hij (le_trans hjk hk_le), hBk⟩, hEt⟩
        · refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      have hsum_Ek := Finset.sum_congr rfl hEk_split
      rw [Finset.sum_add_distrib] at hsum_Ek
      dsimp only [μ_diff]
      linarith [hE_split, hE_union, hsum_Ek]
    have hosc_decomp :
        osc3 n₀ N (Nat.le_add_right n₀ m₀) W_fun ≤
          (∑ k ∈ Finset.range (Kmax + 1), osc3 n₀ N (Nat.le_add_right n₀ m₀) (μ_EkBk k)) +
          osc3 n₀ N (Nat.le_add_right n₀ m₀) μ_notE +
          osc3 n₀ N (Nat.le_add_right n₀ m₀) μ_diff := by
      have hfn : W_fun = (fun Y => (∑ k ∈ Finset.range (Kmax + 1), μ_EkBk k Y) + μ_notE Y) - μ_diff := by
        funext Y; exact hW_decomp Y
      rw [hfn]
      have h1 := osc3_sub_le (Nat.le_add_right n₀ m₀)
        (fun Y => (∑ k ∈ Finset.range (Kmax + 1), μ_EkBk k Y) + μ_notE Y) μ_diff
      have h2 := osc3_add_le (Nat.le_add_right n₀ m₀)
        (fun Y => ∑ k ∈ Finset.range (Kmax + 1), μ_EkBk k Y) μ_notE
      have h3 := osc3_sum_le (Finset.range (Kmax + 1)) (Nat.le_add_right n₀ m₀) μ_EkBk
      exact le_trans h1 (add_le_add (le_trans h2 (add_le_add h3 le_rfl)) le_rfl)
    have hosc_notE : osc3 n₀ N (Nat.le_add_right n₀ m₀) μ_notE ≤ 8 * (n₀ : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by
      refine le_trans (osc3_le_two_mul_l1 _ μ_notE) ?_
      have habs : ∑ Y : ZMod (3 ^ N), |μ_notE Y| =
          ∑ t ∈ Finset.univ.filter (fun t : Fin n₀ → Fin S =>
              (∑ i : Fin n₀, ((t i).val + 1)) = S ∧ ¬ E t), geomTupleWeight t := by
        have hnn : ∀ Y, |μ_notE Y| = μ_notE Y :=
          fun Y => abs_of_nonneg (Finset.sum_nonneg (fun _ _ => geomTupleWeight_nonneg _))
        simp_rw [hnn]; dsimp only [μ_notE]
        rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod (3 ^ N))))
          (g := syrPrefixMod N) (fun _ _ => Finset.mem_univ _)]
        apply Finset.sum_congr rfl; intro Y _
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [habs]; linarith [hnotE_bound]
    have hosc_diff : osc3 n₀ N (Nat.le_add_right n₀ m₀) μ_diff ≤ 8 * (n₀ : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by
      refine le_trans (osc3_le_two_mul_l1 _ μ_diff) ?_
      have habs : ∑ Y : ZMod (3 ^ N), |μ_diff Y| ≤
          ∑ t ∈ Finset.univ.filter (fun t : Fin n₀ → Fin S =>
              (∑ i : Fin n₀, ((t i).val + 1)) = S ∧ ¬ E t), geomTupleWeight t := by
        have hnn : ∀ Y, |μ_diff Y| = μ_diff Y := fun Y =>
          abs_of_nonneg (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => geomTupleWeight_nonneg _)))
        simp_rw [hnn]; dsimp only [μ_diff]
        rw [Finset.sum_comm]
        have hfib_k : ∀ k ∈ Finset.range (Kmax + 1),
            ∑ Y : ZMod (3 ^ N),
              ∑ t ∈ Finset.univ.filter (fun t : Fin n₀ → Fin S =>
                  (∑ i : Fin n₀, ((t i).val + 1)) = S ∧ syrPrefixMod N t = Y ∧ E_k k t ∧ ¬ E t ∧ B_k k t),
                geomTupleWeight t =
            ∑ t ∈ Finset.univ.filter (fun t : Fin n₀ → Fin S =>
                (∑ i : Fin n₀, ((t i).val + 1)) = S ∧ E_k k t ∧ ¬ E t ∧ B_k k t),
              geomTupleWeight t := by
          intro k _
          rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod (3 ^ N))))
            (g := syrPrefixMod N) (fun _ _ => Finset.mem_univ _)]
          apply Finset.sum_congr rfl; intro Y _
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        rw [Finset.sum_congr rfl hfib_k]
        have hdisj : Set.PairwiseDisjoint (↑(Finset.range (Kmax + 1)) : Set ℕ)
            (fun k => Finset.univ.filter (fun t : Fin n₀ → Fin S =>
              (∑ i : Fin n₀, ((t i).val + 1)) = S ∧ E_k k t ∧ ¬ E t ∧ B_k k t)) := by
          intro k₁ _ k₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro t ht₁ ht₂
          exact hBk_disj k₁ k₂ hne t ⟨(Finset.mem_filter.mp ht₁).2.2.2.2, (Finset.mem_filter.mp ht₂).2.2.2.2⟩
        rw [← Finset.sum_biUnion hdisj]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => geomTupleWeight_nonneg _)
        intro t ht
        rcases Finset.mem_biUnion.mp ht with ⟨_, _, htk⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htk ⊢
        exact ⟨htk.1, htk.2.2.1⟩
      linarith [hnotE_bound]
    have hosc_Ek :
        ∑ k ∈ Finset.range (Kmax + 1), osc3 n₀ N (Nat.le_add_right n₀ m₀) (μ_EkBk k) ≤
          4 * C_slice * (n₀ : ℝ) ^ (-(A : ℝ)) := by
      let Lmax : ℕ := 2 * n₀
      have hper_k : ∀ k ∈ Finset.range (Kmax + 1),
          osc3 n₀ N (Nat.le_add_right n₀ m₀) (μ_EkBk k) ≤
            (Lmax : ℝ) * (C_slice * (n₀ : ℝ) ^ (-((A + 3 : ℕ) : ℝ))) := by
        intro k hk
        have hk_le : k ≤ Kmax := by have := Finset.mem_range.mp hk; omega
        have hk_lt : k + 1 < n₀ := by dsimp only [Kmax] at hk_le; omega
        have hd_ge : n₀ ≤ 10 * (n₀ - (k + 1)) := by dsimp only [Kmax] at hk_le; omega
        let goodPre (l : ℕ) : (Fin (k + 1) → Fin S) → Prop := fun t_pre =>
          (∀ i j : ℕ, i < j → j ≤ k + 1 →
            |((tupleSliceSum t_pre i j : ℕ) : ℝ) - 2 * ((j - i : ℕ) : ℝ)| ≤
              (C_A : ℝ) * (Real.sqrt (((j - i : ℕ) : ℝ) * Real.log (N : ℝ)) + Real.log (N : ℝ))) ∧
          ((tupleSliceSum t_pre 0 k : ℕ) : ℝ) ≤ T ∧
          T < ((tupleSliceSum t_pre 0 (k + 1) : ℕ) : ℝ) ∧
          tupleSliceSum t_pre 0 (k + 1) = l
        let g_kl (l : ℕ) : ZMod (3 ^ N) → ℝ := fun Y =>
          ∑ t ∈ Finset.univ.filter (fun t : Fin n₀ → Fin S =>
              (∑ i : Fin n₀, ((t i).val + 1)) = S ∧
              syrPrefixMod N t = Y ∧ goodPre l (fun i => t ⟨i.val, by omega⟩)),
            geomTupleWeight t
        have hμ_eq_sum : μ_EkBk k = fun Y => ∑ l ∈ Finset.range Lmax, g_kl l Y := by
          funext Y; dsimp only [μ_EkBk, g_kl]
          have hslice_pre : ∀ (t : Fin n₀ → Fin S) (i j : ℕ), i ≤ j → j ≤ k + 1 →
              tupleSliceSum (fun r : Fin (k + 1) => t ⟨r.val, by omega⟩) i j = tupleSliceSum t i j := by
            intro t i j hij hjk; unfold tupleSliceSum
            refine Finset.sum_bij (fun (r : Fin (k + 1)) _ => (⟨r.val, by omega⟩ : Fin n₀)) ?_ ?_ ?_ (fun _ _ => rfl)
            · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; omega
            · intro a _ b _ hab; exact Fin.ext (congrArg (Fin.val : Fin n₀ → ℕ) hab)
            · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
              exact ⟨⟨r.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩, Fin.ext rfl⟩
          have hdisj : Set.PairwiseDisjoint (↑(Finset.range Lmax) : Set ℕ)
              (fun l => Finset.univ.filter (fun t : Fin n₀ → Fin S =>
                (∑ i : Fin n₀, ((t i).val + 1)) = S ∧
                syrPrefixMod N t = Y ∧ goodPre l (fun i => t ⟨i.val, by omega⟩))) := by
            intro l₁ _ l₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro t ht₁ ht₂
            have h1 := (Finset.mem_filter.mp ht₁).2.2.2.2.2.2
            have h2 := (Finset.mem_filter.mp ht₂).2.2.2.2.2.2
            exact hne (h1.symm.trans h2)
          rw [← Finset.sum_biUnion hdisj]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
          constructor
          · rintro ⟨hS, hmod, hEk, hBk⟩
            let l := tupleSliceSum t 0 (k + 1)
            have hl_lt : l < Lmax := by
              have hstep := hEk k (k + 1) (Nat.lt_succ_self k) le_rfl
              simp only [goodSlice, Nat.add_sub_cancel_left] at hstep
              have hhi := (abs_le.mp hstep).2
              have hadd := tupleSliceSum_add t (Nat.zero_le k) (Nat.le_succ k)
              have hsq : Real.sqrt (1 * Real.log (N : ℝ)) ≤ Real.log (N : ℝ) := by
                rw [one_mul]
                calc Real.sqrt (Real.log (N : ℝ)) ≤ Real.sqrt ((Real.log (N : ℝ)) ^ 2) :=
                      Real.sqrt_le_sqrt (by nlinarith only [hlogN_ge4])
                  _ = Real.log (N : ℝ) := Real.sqrt_sq (le_of_lt hlogN_pos)
              have hstep_le : ((tupleSliceSum t k (k + 1) : ℕ) : ℝ) ≤ 2 + 2 * (C_A : ℝ) * Real.log (N : ℝ) := by
                push_cast at hhi hsq; nlinarith only [hhi, hsq]
              have hl_cast : (l : ℝ) = ((tupleSliceSum t 0 k : ℕ) : ℝ) + ((tupleSliceSum t k (k + 1) : ℕ) : ℝ) := by
                dsimp only [l]; exact_mod_cast hadd.symm
              have hl_R : (l : ℝ) < (Lmax : ℝ) := by
                dsimp only [Lmax]; push_cast
                have h2_le : (2 : ℝ) ≤ (n₀ : ℝ) / 100 := by
                  have : (200 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast (by omega : 200 ≤ n₀)
                  linarith
                linarith [hBk.1, hT_lt, hCA_log, hstep_le, hl_cast]
              exact_mod_cast hl_R
            refine ⟨l, hl_lt, hS, hmod, ?_, ?_, ?_, ?_⟩
            · intro i j hij hjk
              have := hEk i j hij hjk; dsimp only [goodSlice] at this
              rwa [hslice_pre t i j (le_of_lt hij) hjk]
            · rw [hslice_pre t 0 k (Nat.zero_le k) (Nat.le_succ k)]; exact hBk.1
            · rw [hslice_pre t 0 (k + 1) (Nat.zero_le _) le_rfl]; exact hBk.2
            · exact hslice_pre t 0 (k + 1) (Nat.zero_le _) le_rfl
          · rintro ⟨l, _, hS, hmod, hgp⟩
            refine ⟨hS, hmod, ?_, ?_, ?_⟩
            · intro i j hij hjk
              have := hgp.1 i j hij hjk; dsimp only [goodSlice]
              rwa [← hslice_pre t i j (le_of_lt hij) hjk]
            · rw [← hslice_pre t 0 k (Nat.zero_le k) (Nat.le_succ k)]; exact hgp.2.1
            · rw [← hslice_pre t 0 (k + 1) (Nat.zero_le _) le_rfl]; exact hgp.2.2.1
        rw [hμ_eq_sum]
        refine le_trans (osc3_sum_le (Finset.range Lmax) (Nat.le_add_right n₀ m₀) g_kl) ?_
        calc ∑ l ∈ Finset.range Lmax, osc3 n₀ N (Nat.le_add_right n₀ m₀) (g_kl l)
            ≤ ∑ _l ∈ Finset.range Lmax, (C_slice * (n₀ : ℝ) ^ (-((A + 3 : ℕ) : ℝ))) := by
              apply Finset.sum_le_sum; intro l _
              exact single_kl_osc3_lifted_le hC'_pos hCA_30 rfl hn100 hm₀_le hm₀_sq hk_lt hd_ge
                (fun θ η hndvd => hhf m₀ (n₀ - (k + 1)) (by omega) θ η hndvd)
          _ = (Lmax : ℝ) * (C_slice * (n₀ : ℝ) ^ (-((A + 3 : ℕ) : ℝ))) := by simp
      calc ∑ k ∈ Finset.range (Kmax + 1), osc3 n₀ N (Nat.le_add_right n₀ m₀) (μ_EkBk k)
          ≤ ∑ _k ∈ Finset.range (Kmax + 1), ((Lmax : ℝ) * (C_slice * (n₀ : ℝ) ^ (-((A + 3 : ℕ) : ℝ)))) :=
            Finset.sum_le_sum hper_k
        _ = ((Kmax + 1 : ℕ) : ℝ) * ((Lmax : ℝ) * (C_slice * (n₀ : ℝ) ^ (-((A + 3 : ℕ) : ℝ)))) := by simp
        _ ≤ (2 * (n₀ : ℝ)) * ((2 * (n₀ : ℝ)) * (C_slice * (n₀ : ℝ) ^ (-((A + 3 : ℕ) : ℝ)))) := by
            have hK1 : ((Kmax + 1 : ℕ) : ℝ) ≤ 2 * (n₀ : ℝ) := by
              exact_mod_cast (show Kmax + 1 ≤ 2 * n₀ by dsimp only [Kmax]; omega)
            have hL2 : (Lmax : ℝ) = 2 * (n₀ : ℝ) := by dsimp only [Lmax]; push_cast; ring
            rw [hL2]
            exact mul_le_mul_of_nonneg_right hK1 (by positivity)
        _ = 4 * C_slice * ((n₀ : ℝ) ^ (2 : ℝ) * (n₀ : ℝ) ^ (-((A + 3 : ℕ) : ℝ))) := by
            rw [Real.rpow_two]; ring
        _ = 4 * C_slice * (n₀ : ℝ) ^ (-((A + 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_add hn_pos]; congr 2; push_cast; ring
        _ ≤ 4 * C_slice * (n₀ : ℝ) ^ (-(A : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn₁)
            push_cast; linarith
    have hpow_le : (n₀ : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) ≤ (n₀ : ℝ) ^ (-(A : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn₁)
      push_cast; linarith
    have hle_big : C_big ≤ max C_small C_big + 1 := by linarith [le_max_right C_small C_big]
    have htot :
        osc3 n₀ N (Nat.le_add_right n₀ m₀) W_fun ≤ C_big * (n₀ : ℝ) ^ (-(A : ℝ)) := by
      dsimp only [C_big]
      linarith [hosc_decomp, hosc_notE, hosc_diff, hosc_Ek, hpow_le]
    exact le_trans htot (mul_le_mul_of_nonneg_right hle_big (by positivity))

private theorem pow_sixteen_div_27_le_rpow_neg_sm (A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ((16 / 27 : ℝ) ^ n) ≤ C * (n : ℝ) ^ (-(A : ℝ)) := by
  set c : ℝ := Real.log (27 / 16 : ℝ)
  have hc_pos : 0 < c := Real.log_pos (by norm_num)
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA
  refine ⟨((A : ℝ) / c) ^ A, by positivity, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hstep : (c / (A : ℝ)) * (n : ℝ) ≤ Real.exp ((c / (A : ℝ)) * (n : ℝ)) := by
    linarith [Real.add_one_le_exp ((c / (A : ℝ)) * (n : ℝ))]
  have hpow : ((c / (A : ℝ)) * (n : ℝ)) ^ A ≤ (Real.exp ((c / (A : ℝ)) * (n : ℝ))) ^ A :=
    pow_le_pow_left₀ (by positivity) hstep A
  have hexp_eq : (Real.exp ((c / (A : ℝ)) * (n : ℝ))) ^ A = (27 / 16 : ℝ) ^ n := by
    rw [← Real.exp_nat_mul]
    have harg : (A : ℝ) * ((c / (A : ℝ)) * (n : ℝ)) = (n : ℝ) * c := by field_simp [ne_of_gt hA_pos]
    rw [harg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [hexp_eq, mul_pow] at hpow
  have hinv_eq : (16 / 27 : ℝ) ^ n = ((27 / 16 : ℝ) ^ n)⁻¹ := by rw [← inv_pow, inv_div]
  have hrpow_eq : (n : ℝ) ^ (-(A : ℝ)) = ((n : ℝ) ^ A)⁻¹ := by
    rw [Real.rpow_neg (le_of_lt hn_pos), Real.rpow_natCast]
  rw [hinv_eq, hrpow_eq]
  have hinv_le : ((27 / 16 : ℝ) ^ n)⁻¹ ≤ ((c / (A : ℝ)) ^ A * (n : ℝ) ^ A)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr hpow
  have hrhs_eq : ((c / (A : ℝ)) ^ A * (n : ℝ) ^ A)⁻¹ = ((A : ℝ) / c) ^ A * ((n : ℝ) ^ A)⁻¹ := by
    rw [mul_inv, ← inv_pow, inv_div]
  rwa [hrhs_eq] at hinv_le

/-- **Total Summed Top-`m₀` Lifted Superpolynomial Mixing (`sum_osc3_syrSumWeightLifted_superpoly`)**:
for every `A : ℕ`, there exists `C > 0` such that for all `n₀ ≥ 1`, `m₀ ^ 2 ≤ 100 * n₀`, and ALL
`L : ℕ`, `∑ S ∈ Finset.range L, osc3 n₀ (n₀ + m₀) _ (syrSumWeightLifted n₀ (n₀ + m₀) S) ≤ C * n₀ ^ (-A)`. -/
theorem sum_osc3_syrSumWeightLifted_superpoly (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ n₀ m₀ L : ℕ, 1 ≤ n₀ → m₀ ^ 2 ≤ 100 * n₀ →
        ∑ S ∈ Finset.range L,
          osc3 n₀ (n₀ + m₀) (Nat.le_add_right n₀ m₀) (syrSumWeightLifted n₀ (n₀ + m₀) S) ≤
          C * (n₀ : ℝ) ^ (-(A : ℝ)) := by
  obtain ⟨C₁, hC₁_pos, hosc₁⟩ := osc3_syrSumWeightLifted_superpoly (A + 1)
  obtain ⟨C₂, hC₂_pos, htail⟩ := pow_sixteen_div_27_le_rpow_neg_sm (A + 1) (by omega)
  refine ⟨5 * C₁ + 2 * C₂, by positivity, fun n₀ m₀ L hn₁ hm₀_sq => ?_⟩
  have hn_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₁
  have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.range L) (fun S => S ≤ 4 * n₀)
    (fun S => osc3 n₀ (n₀ + m₀) (Nat.le_add_right n₀ m₀) (syrSumWeightLifted n₀ (n₀ + m₀) S))).symm
  rw [hpart]
  have hlo :
      ∑ S ∈ (Finset.range L).filter (fun S => S ≤ 4 * n₀),
          osc3 n₀ (n₀ + m₀) (Nat.le_add_right n₀ m₀) (syrSumWeightLifted n₀ (n₀ + m₀) S) ≤
        5 * C₁ * (n₀ : ℝ) ^ (-(A : ℝ)) := by
    have hsub : (Finset.range L).filter (fun S => S ≤ 4 * n₀) ⊆ Finset.range (4 * n₀ + 1) := by
      intro S hS; rw [Finset.mem_range]; have := (Finset.mem_filter.mp hS).2; omega
    calc
      ∑ S ∈ (Finset.range L).filter (fun S => S ≤ 4 * n₀),
          osc3 n₀ (n₀ + m₀) (Nat.le_add_right n₀ m₀) (syrSumWeightLifted n₀ (n₀ + m₀) S)
          ≤ ∑ S ∈ Finset.range (4 * n₀ + 1),
              osc3 n₀ (n₀ + m₀) (Nat.le_add_right n₀ m₀) (syrSumWeightLifted n₀ (n₀ + m₀) S) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => osc3_nonneg _ _)
      _ ≤ ∑ _S ∈ Finset.range (4 * n₀ + 1), (C₁ * (n₀ : ℝ) ^ (-((A + 1 : ℕ) : ℝ))) :=
            Finset.sum_le_sum (fun S _ => hosc₁ n₀ m₀ S hn₁ hm₀_sq)
      _ = ((4 * n₀ + 1 : ℕ) : ℝ) * (C₁ * (n₀ : ℝ) ^ (-((A + 1 : ℕ) : ℝ))) := by simp
      _ ≤ (5 * (n₀ : ℝ)) * (C₁ * (n₀ : ℝ) ^ (-((A + 1 : ℕ) : ℝ))) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast (show 4 * n₀ + 1 ≤ 5 * n₀ by omega)
      _ = 5 * C₁ * ((n₀ : ℝ) ^ (1 : ℝ) * (n₀ : ℝ) ^ (-((A + 1 : ℕ) : ℝ))) := by
            rw [Real.rpow_one]; ring
      _ = 5 * C₁ * (n₀ : ℝ) ^ (-(A : ℝ)) := by
            rw [← Real.rpow_add hn_pos]; congr 2; push_cast; ring
  have hhi :
      ∑ S ∈ (Finset.range L).filter (fun S => ¬ S ≤ 4 * n₀),
          osc3 n₀ (n₀ + m₀) (Nat.le_add_right n₀ m₀) (syrSumWeightLifted n₀ (n₀ + m₀) S) ≤
        2 * C₂ * (n₀ : ℝ) ^ (-(A : ℝ)) := by
    have hterm : ∀ S ∈ (Finset.range L).filter (fun S => ¬ S ≤ 4 * n₀),
        osc3 n₀ (n₀ + m₀) (Nat.le_add_right n₀ m₀) (syrSumWeightLifted n₀ (n₀ + m₀) S) ≤
          2 * syrSumProb n₀ S := by
      intro S _
      refine le_trans (osc3_le_two_mul_l1 _ _) ?_
      have habs : ∑ Y : ZMod (3 ^ (n₀ + m₀)), |syrSumWeightLifted n₀ (n₀ + m₀) S Y| = syrSumProb n₀ S := by
        rw [← sum_syrSumWeightLifted_eq_syrSumProb hn₁]
        exact Finset.sum_congr rfl (fun Y _ => abs_of_nonneg (syrSumWeightLifted_nonneg _ _ _ _))
      rw [habs]
    have hsum_le :
        ∑ S ∈ (Finset.range L).filter (fun S => ¬ S ≤ 4 * n₀),
            osc3 n₀ (n₀ + m₀) (Nat.le_add_right n₀ m₀) (syrSumWeightLifted n₀ (n₀ + m₀) S) ≤
          2 * ∑ S ∈ (Finset.range L).filter (fun S => 4 * n₀ < S), syrSumProb n₀ S := by
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum hterm) (le_of_eq ?_)
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext S; simp only [Finset.mem_filter, not_le]
    have htail_bd : ∑ S ∈ (Finset.range L).filter (fun S => 4 * n₀ < S), syrSumProb n₀ S ≤
        (16 / 27 : ℝ) ^ n₀ := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => syrSumProb_nonneg _ _))
        (syrSumProb_tail_four_mul hn₁ L)
      intro S hS
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hS ⊢
      omega
    have hpow_le : (n₀ : ℝ) ^ (-((A + 1 : ℕ) : ℝ)) ≤ (n₀ : ℝ) ^ (-(A : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn₁)
      push_cast; linarith
    calc _ ≤ 2 * ((16 / 27 : ℝ) ^ n₀) := le_trans hsum_le (mul_le_mul_of_nonneg_left htail_bd (by norm_num))
      _ ≤ 2 * (C₂ * (n₀ : ℝ) ^ (-((A + 1 : ℕ) : ℝ))) := mul_le_mul_of_nonneg_left (htail n₀ hn₁) (by norm_num)
      _ ≤ 2 * (C₂ * (n₀ : ℝ) ^ (-(A : ℝ))) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hpow_le (le_of_lt hC₂_pos)) (by norm_num)
      _ = 2 * C₂ * (n₀ : ℝ) ^ (-(A : ℝ)) := by ring
  linarith

/-- **Decoupled Two-Tier Superpolynomial Mixing (`sum_osc3_two_tier_decoupled`)**:
telescopes `m₁ ≤ n₀ ≤ n₀ + m₀` directly using `sum_osc3_syrSumWeightLifted_superpoly` (top `m₀`
trits) and `TaoWeakL2Pushforward.sum_osc3_syrSumWeight_superpoly` (bottom `n₀ - m₁` trits). -/
theorem sum_osc3_two_tier_decoupled (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ n₀ m₀ m₁ L : ℕ, 1 ≤ m₁ → (hm₁n : m₁ ≤ n₀) → m₀ ^ 2 ≤ 100 * n₀ →
        ∑ S ∈ Finset.range L,
          osc3 m₁ (n₀ + m₀) (le_trans hm₁n (Nat.le_add_right n₀ m₀)) (syrSumWeightLifted n₀ (n₀ + m₀) S) ≤
          C * ((n₀ : ℝ) ^ (-(A : ℝ)) + (m₁ : ℝ) ^ (-(A : ℝ))) := by
  obtain ⟨C₁, hC₁_pos, htop⟩ := sum_osc3_syrSumWeightLifted_superpoly A
  obtain ⟨C₂, hC₂_pos, hbot⟩ := sum_osc3_syrSumWeight_superpoly A
  refine ⟨max C₁ C₂, by positivity, fun n₀ m₀ m₁ L hm₁ hm₁n hm₀_sq => ?_⟩
  have hn₁ : 1 ≤ n₀ := le_trans hm₁ hm₁n
  have htel : ∀ S ∈ Finset.range L,
      osc3 m₁ (n₀ + m₀) (le_trans hm₁n (Nat.le_add_right n₀ m₀)) (syrSumWeightLifted n₀ (n₀ + m₀) S) ≤
        osc3 n₀ (n₀ + m₀) (Nat.le_add_right n₀ m₀) (syrSumWeightLifted n₀ (n₀ + m₀) S) +
        osc3 m₁ n₀ hm₁n (syrSumWeight n₀ S) := by
    intro S _
    have h1 := osc3_telescope_general hm₁n (Nat.le_add_right n₀ m₀) (syrSumWeightLifted n₀ (n₀ + m₀) S)
    rwa [projPush3_syrSumWeightLifted_base hn₁ S] at h1
  calc
    ∑ S ∈ Finset.range L,
        osc3 m₁ (n₀ + m₀) (le_trans hm₁n (Nat.le_add_right n₀ m₀)) (syrSumWeightLifted n₀ (n₀ + m₀) S)
        ≤ (∑ S ∈ Finset.range L,
            osc3 n₀ (n₀ + m₀) (Nat.le_add_right n₀ m₀) (syrSumWeightLifted n₀ (n₀ + m₀) S)) +
          (∑ S ∈ Finset.range L, osc3 m₁ n₀ hm₁n (syrSumWeight n₀ S)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum htel
    _ ≤ C₁ * (n₀ : ℝ) ^ (-(A : ℝ)) + C₂ * (m₁ : ℝ) ^ (-(A : ℝ)) :=
          add_le_add (htop n₀ m₀ L hn₁ hm₀_sq) (hbot m₁ n₀ L hm₁ hm₁n)
    _ ≤ max C₁ C₂ * (n₀ : ℝ) ^ (-(A : ℝ)) + max C₁ C₂ * (m₁ : ℝ) ^ (-(A : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    _ = max C₁ C₂ * ((n₀ : ℝ) ^ (-(A : ℝ)) + (m₁ : ℝ) ^ (-(A : ℝ))) := by ring

/-- **Coupled Geometric-Mean Two-Tier Superpolynomial Mixing (`sum_osc3_two_tier_superpoly`)**:
for every `A : ℕ`, whenever `m₀ ^ 2 ≤ 100 * n₀` and `n₀ ≤ 100 * m₁ ^ 2` (`m₀, m₁ ≍ √n₀`),
`∑ S < L, osc3 m₁ (n₀ + m₀) (syrSumWeightLifted n₀ (n₀ + m₀) S) ≤ C * n₀ ^ (-A)`. -/
theorem sum_osc3_two_tier_superpoly (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ n₀ m₀ m₁ L : ℕ, 1 ≤ m₁ → (hm₁n : m₁ ≤ n₀) → m₀ ^ 2 ≤ 100 * n₀ → n₀ ≤ 100 * m₁ ^ 2 →
        ∑ S ∈ Finset.range L,
          osc3 m₁ (n₀ + m₀) (le_trans hm₁n (Nat.le_add_right n₀ m₀)) (syrSumWeightLifted n₀ (n₀ + m₀) S) ≤
          C * (n₀ : ℝ) ^ (-(A : ℝ)) := by
  obtain ⟨C, hC_pos, hdec⟩ := sum_osc3_two_tier_decoupled (2 * A)
  refine ⟨C * (1 + (100 : ℝ) ^ A), by positivity, fun n₀ m₀ m₁ L hm₁ hm₁n hm₀_sq hm₁_sq => ?_⟩
  have hn₁ : 1 ≤ n₀ := le_trans hm₁ hm₁n
  have hn_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₁
  have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr hm₁
  have h1 := hdec n₀ m₀ m₁ L hm₁ hm₁n hm₀_sq
  have hn_pow : (n₀ : ℝ) ^ (-((2 * A : ℕ) : ℝ)) ≤ (n₀ : ℝ) ^ (-(A : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn₁)
    push_cast; linarith
  have hm₁_pow : (m₁ : ℝ) ^ (-((2 * A : ℕ) : ℝ)) ≤ (100 : ℝ) ^ A * (n₀ : ℝ) ^ (-(A : ℝ)) := by
    have hsq_ge : (n₀ : ℝ) / 100 ≤ (m₁ : ℝ) ^ 2 := by
      have : (n₀ : ℝ) ≤ 100 * (m₁ : ℝ) ^ 2 := by
        have hcast : (n₀ : ℝ) ≤ ((100 * m₁ ^ 2 : ℕ) : ℝ) := by exact_mod_cast hm₁_sq
        push_cast at hcast; linarith
      linarith
    have hpow_m : (m₁ : ℝ) ^ (-((2 * A : ℕ) : ℝ)) = ((m₁ : ℝ) ^ 2) ^ (-(A : ℝ)) := by
      rw [← Real.rpow_natCast (m₁ : ℝ) 2, ← Real.rpow_mul (le_of_lt hm₁_pos)]
      congr 1; push_cast; ring
    rw [hpow_m]
    have hle : ((m₁ : ℝ) ^ 2) ^ (-(A : ℝ)) ≤ ((n₀ : ℝ) / 100) ^ (-(A : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hsq_ge (by linarith [Nat.cast_nonneg (α := ℝ) A])
    have hdiv_eq : ((n₀ : ℝ) / 100) ^ (-(A : ℝ)) = (100 : ℝ) ^ A * (n₀ : ℝ) ^ (-(A : ℝ)) := by
      rw [Real.div_rpow (le_of_lt hn_pos) (by norm_num),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 100), Real.rpow_natCast, div_inv_eq_mul, mul_comm]
    rwa [hdiv_eq] at hle
  calc
    ∑ S ∈ Finset.range L,
        osc3 m₁ (n₀ + m₀) (le_trans hm₁n (Nat.le_add_right n₀ m₀)) (syrSumWeightLifted n₀ (n₀ + m₀) S)
        ≤ C * ((n₀ : ℝ) ^ (-((2 * A : ℕ) : ℝ)) + (m₁ : ℝ) ^ (-((2 * A : ℕ) : ℝ))) := h1
    _ ≤ C * ((n₀ : ℝ) ^ (-(A : ℝ)) + (100 : ℝ) ^ A * (n₀ : ℝ) ^ (-(A : ℝ))) :=
          mul_le_mul_of_nonneg_left (add_le_add hn_pow hm₁_pow) (le_of_lt hC_pos)
    _ = C * (1 + (100 : ℝ) ^ A) * (n₀ : ℝ) ^ (-(A : ℝ)) := by ring

end LiftedSumCondMixing


/-!
## 5. `3^{m₀}`-Conditioned Dyadic Pushforward & Direct `2`-Adic CRT Counting
-/

section ConditionedDyadicPushforward

open scoped Classical

/-- Dyadic odd interval conditioned on a residue class modulo `3 ^ m₀`:
`I_odd(X; Z₀, m₀) = {N ∈ (X / 2, X] | Odd N ∧ (N : ZMod (3 ^ m₀)) = Z₀}`. -/
def dyadicOddMod3 (X m₀ : ℕ) (Z₀ : ZMod (3 ^ m₀)) : Finset ℕ :=
  (Finset.Ioc (X / 2) X).filter (fun N => Odd N ∧ (N : ZMod (3 ^ m₀)) = Z₀)

/-- Uniform probability on `dyadicOddMod3 X m₀ Z₀`. -/
noncomputable def probDyadicOddMod3 (X m₀ : ℕ) (Z₀ : ZMod (3 ^ m₀)) (E : ℕ → Prop) : ℝ :=
  (((dyadicOddMod3 X m₀ Z₀).filter E).card : ℝ) / ((dyadicOddMod3 X m₀ Z₀).card : ℝ)

theorem dyadicOddMod3_zero (X : ℕ) (Z₀ : ZMod (3 ^ 0)) :
    dyadicOddMod3 X 0 Z₀ = dyadicOdd X := by
  ext N
  simp only [dyadicOddMod3, dyadicOdd, Finset.mem_filter]
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
  rw [← ZMod.natCast_zmod_val Z₀]
  exact (ZMod.natCast_eq_natCast_iff' N Z₀.val (3 ^ 0)).mpr (by simp only [pow_zero, Nat.mod_one])

theorem probDyadicOddMod3_nonneg (X m₀ : ℕ) (Z₀ : ZMod (3 ^ m₀)) (E : ℕ → Prop) :
    0 ≤ probDyadicOddMod3 X m₀ Z₀ E := by
  unfold probDyadicOddMod3
  positivity

theorem probDyadicOddMod3_le_one (X m₀ : ℕ) (Z₀ : ZMod (3 ^ m₀)) (E : ℕ → Prop) :
    probDyadicOddMod3 X m₀ Z₀ E ≤ 1 := by
  unfold probDyadicOddMod3
  by_cases h0 : (dyadicOddMod3 X m₀ Z₀).card = 0
  · rw [h0]; simp
  · have hpos : (0 : ℝ) < ((dyadicOddMod3 X m₀ Z₀).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [div_le_one hpos]
    exact_mod_cast Finset.card_filter_le (dyadicOddMod3 X m₀ Z₀) E

theorem probDyadicOddMod3_mono (X m₀ : ℕ) (Z₀ : ZMod (3 ^ m₀)) {E F : ℕ → Prop}
    (hEF : ∀ N ∈ dyadicOddMod3 X m₀ Z₀, E N → F N) :
    probDyadicOddMod3 X m₀ Z₀ E ≤ probDyadicOddMod3 X m₀ Z₀ F := by
  unfold probDyadicOddMod3
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hsub : (dyadicOddMod3 X m₀ Z₀).filter E ⊆ (dyadicOddMod3 X m₀ Z₀).filter F := by
    intro N hN
    simp only [Finset.mem_filter] at hN ⊢
    exact ⟨hN.1, hEF N hN.1 hN.2⟩
  exact_mod_cast Finset.card_le_card hsub

theorem probDyadicOddMod3_congr (X m₀ : ℕ) (Z₀ : ZMod (3 ^ m₀)) {E F : ℕ → Prop}
    (hEF : ∀ N ∈ dyadicOddMod3 X m₀ Z₀, E N ↔ F N) :
    probDyadicOddMod3 X m₀ Z₀ E = probDyadicOddMod3 X m₀ Z₀ F := by
  unfold probDyadicOddMod3
  congr 1; congr 1; congr 1
  ext N
  simp only [Finset.mem_filter]
  exact ⟨fun h => ⟨h.1, (hEF N h.1).mp h.2⟩, fun h => ⟨h.1, (hEF N h.1).mpr h.2⟩⟩

theorem probDyadicOddMod3_true {X m₀ : ℕ} {Z₀ : ZMod (3 ^ m₀)}
    (hne : 0 < (dyadicOddMod3 X m₀ Z₀).card) :
    probDyadicOddMod3 X m₀ Z₀ (fun _ => True) = 1 := by
  unfold probDyadicOddMod3
  rw [div_eq_one_iff_eq (Nat.cast_ne_zero.mpr (by omega))]
  congr 1; congr 1; ext N; simp

theorem probDyadicOddMod3_add_compl {X m₀ : ℕ} {Z₀ : ZMod (3 ^ m₀)}
    (hne : 0 < (dyadicOddMod3 X m₀ Z₀).card) (E : ℕ → Prop) :
    probDyadicOddMod3 X m₀ Z₀ E + probDyadicOddMod3 X m₀ Z₀ (fun N => ¬ E N) = 1 := by
  unfold probDyadicOddMod3
  rw [← add_div, div_eq_one_iff_eq (Nat.cast_ne_zero.mpr (by omega))]
  have hadd := Finset.card_filter_add_card_filter_not (s := dyadicOddMod3 X m₀ Z₀) (p := E)
  have hcast : (((dyadicOddMod3 X m₀ Z₀).filter E).card : ℝ) +
      (((dyadicOddMod3 X m₀ Z₀).filter (fun N => ¬ E N)).card : ℝ) =
      ((dyadicOddMod3 X m₀ Z₀).card : ℝ) := by
    exact_mod_cast hadd
  convert hcast using 2
  congr 1; congr 1; ext N; simp

/-- **Explicit CRT for `(2^k, 3^m)`**: using `inv2ModThreePow m`, every pair of residues
`(r₂ mod 2^k, Z₀ mod 3^m)` combines uniquely into a single residue `r < 2^k * 3^m`. -/
theorem exists_unique_mod_two_pow_mul_three_pow (k m : ℕ) {r₂ : ℕ} (hr₂ : r₂ < 2 ^ k)
    (Z₀ : ZMod (3 ^ m)) :
    ∃ r < 2 ^ k * 3 ^ m,
      ∀ N : ℕ, (N % 2 ^ k = r₂ ∧ (N : ZMod (3 ^ m)) = Z₀) ↔ N % (2 ^ k * 3 ^ m) = r := by
  have : NeZero (3 ^ m) := ⟨Nat.ne_of_gt (by positivity)⟩
  let t : ZMod (3 ^ m) := (Z₀ - (r₂ : ZMod (3 ^ m))) * inv2ModThreePow m ^ k
  let r : ℕ := r₂ + 2 ^ k * t.val
  have ht_lt : t.val < 3 ^ m := ZMod.val_lt t
  have hr_lt : r < 2 ^ k * 3 ^ m := by
    have hmul : 2 ^ k * (t.val + 1) ≤ 2 ^ k * 3 ^ m := Nat.mul_le_mul_left (2 ^ k) ht_lt
    dsimp only [r]
    nlinarith
  have hr_mod2 : r % 2 ^ k = r₂ := by
    dsimp only [r]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr₂]
  have hcancel : (2 : ZMod (3 ^ m)) ^ k * inv2ModThreePow m ^ k = 1 := by
    rw [← mul_pow, two_mul_inv2ModThreePow, one_pow]
  have hr_mod3 : (r : ZMod (3 ^ m)) = Z₀ := by
    dsimp only [r]
    push_cast
    rw [ZMod.natCast_zmod_val]
    dsimp only [t]
    calc
      (r₂ : ZMod (3 ^ m)) + (2 : ZMod (3 ^ m)) ^ k * ((Z₀ - (r₂ : ZMod (3 ^ m))) * inv2ModThreePow m ^ k)
          = (r₂ : ZMod (3 ^ m)) + ((2 : ZMod (3 ^ m)) ^ k * inv2ModThreePow m ^ k) * (Z₀ - (r₂ : ZMod (3 ^ m))) := by
              ring
      _ = (r₂ : ZMod (3 ^ m)) + 1 * (Z₀ - (r₂ : ZMod (3 ^ m))) := by rw [hcancel]
      _ = Z₀ := by ring
  refine ⟨r, hr_lt, fun N => ?_⟩
  constructor
  · rintro ⟨hN2, hN3⟩
    set x := N % (2 ^ k * 3 ^ m)
    have hx_lt : x < 2 ^ k * 3 ^ m := Nat.mod_lt N (by positivity)
    have hx2 : x % 2 ^ k = r₂ := by
      rw [← hN2]; exact Nat.mod_mul_right_mod N (2 ^ k) (3 ^ m)
    have hx3 : (x : ZMod (3 ^ m)) = Z₀ := by
      have hm : x % 3 ^ m = N % 3 ^ m := Nat.mod_mul_left_mod N (2 ^ k) (3 ^ m)
      have hcast : (x : ZMod (3 ^ m)) = (N : ZMod (3 ^ m)) :=
        (ZMod.natCast_eq_natCast_iff' x N (3 ^ m)).mpr hm
      rw [hcast, hN3]
    set q := x / 2 ^ k
    have hx_eq : x = r₂ + 2 ^ k * q := by
      have hdm := Nat.div_add_mod x (2 ^ k)
      rw [hx2] at hdm
      dsimp only [q]; linarith
    have hq_lt : q < 3 ^ m := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)]
      linarith
    have hq_mod : (q : ZMod (3 ^ m)) = t := by
      have hcast : ((r₂ + 2 ^ k * q : ℕ) : ZMod (3 ^ m)) = Z₀ := by
        rw [← hx_eq]; exact hx3
      push_cast at hcast
      have hsub : (2 : ZMod (3 ^ m)) ^ k * (q : ZMod (3 ^ m)) = Z₀ - (r₂ : ZMod (3 ^ m)) :=
        eq_sub_of_add_eq' hcast
      dsimp only [t]
      calc
        (q : ZMod (3 ^ m)) = 1 * (q : ZMod (3 ^ m)) := (one_mul _).symm
        _ = ((2 : ZMod (3 ^ m)) ^ k * inv2ModThreePow m ^ k) * (q : ZMod (3 ^ m)) := by rw [hcancel]
        _ = ((2 : ZMod (3 ^ m)) ^ k * (q : ZMod (3 ^ m))) * inv2ModThreePow m ^ k := by ring
        _ = (Z₀ - (r₂ : ZMod (3 ^ m))) * inv2ModThreePow m ^ k := by rw [hsub]
    have hq_eq : q = t.val := by
      have hv := congrArg ZMod.val hq_mod
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hq_lt] at hv
      exact hv
    rw [hx_eq, hq_eq]
  · intro hN
    refine ⟨?_, ?_⟩
    · rw [← Nat.mod_mul_right_mod N (2 ^ k) (3 ^ m), hN, hr_mod2]
    · have hm : N % 3 ^ m = r % 3 ^ m := by
        rw [← Nat.mod_mul_left_mod N (2 ^ k) (3 ^ m), hN]
      rw [(ZMod.natCast_eq_natCast_iff' N r (3 ^ m)).mpr hm, hr_mod3]

private theorem card_Ioc_mod_ge_nat_sm {a b d r : ℕ} (hd : 0 < d) (hr : r < d) (hab : a ≤ b) :
    (b - a) / d ≤ ((Finset.Ioc a b).filter (fun n => n % d = r)).card := by
  let off : ℕ := (r + d - (a + 1) % d) % d
  have hoff_lt : off < d := Nat.mod_lt _ hd
  rw [← Finset.card_range ((b - a) / d)]
  refine Finset.card_le_card_of_injOn (fun j => a + j * d + 1 + off) ?_ ?_
  · intro j hj
    rw [Finset.mem_coe, Finset.mem_range] at hj
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc]
    have hjd : (j + 1) * d ≤ b - a :=
      le_trans (Nat.mul_le_mul_right d hj) (Nat.div_mul_le_self (b - a) d)
    have hstep_le : a + j * d + 1 + off ≤ a + (j + 1) * d := by nlinarith
    dsimp only
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hmod_add : (a + j * d + 1 + off) % d = ((a + 1) % d + off) % d := by
      rw [show a + j * d + 1 + off = (a + 1) + off + j * d by ring,
        Nat.add_mul_mod_self_right, Nat.add_mod, Nat.mod_eq_of_lt hoff_lt]
    rw [hmod_add]
    have hlt_a1 : (a + 1) % d < d := Nat.mod_lt _ hd
    have hmod2 : ((a + 1) % d + off) % d = ((a + 1) % d + (r + d - (a + 1) % d)) % d := by
      dsimp only [off]
      rw [Nat.add_mod, Nat.mod_mod (r + d - (a + 1) % d) d, ← Nat.add_mod]
    rw [hmod2, show (a + 1) % d + (r + d - (a + 1) % d) = r + d by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  · intro j₁ _ j₂ _ heq
    dsimp only at heq
    exact Nat.eq_of_mul_eq_mul_right hd (by omega : j₁ * d = j₂ * d)

private theorem card_Ioc_mod_le_nat_sm {a b d r : ℕ} (hd : 0 < d) (hab : a < b) :
    ((Finset.Ioc a b).filter (fun n => n % d = r)).card ≤ (b - a - 1) / d + 1 := by
  rw [← Finset.card_range ((b - a - 1) / d + 1)]
  refine Finset.card_le_card_of_injOn (fun n => (n - (a + 1)) / d) ?_ ?_
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hn
    rw [Finset.mem_coe, Finset.mem_range]
    dsimp only
    have hle : (n - (a + 1)) / d ≤ (b - a - 1) / d := Nat.div_le_div_right (by omega)
    omega
  · intro n₁ hn₁ n₂ hn₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hn₁ hn₂
    dsimp only at heq
    have h1 := Nat.div_add_mod (n₁ - (a + 1)) d
    have h2 := Nat.div_add_mod (n₂ - (a + 1)) d
    have hlt1 := Nat.mod_lt (n₁ - (a + 1)) hd
    have hlt2 := Nat.mod_lt (n₂ - (a + 1)) hd
    have hmod_eq : (n₁ - (a + 1)) % d = (n₂ - (a + 1)) % d := by
      have hm1 : ((n₁ - (a + 1)) % d + (a + 1) % d) % d = n₁ % d := by
        rw [← Nat.add_mod, Nat.sub_add_cancel (by omega)]
      have hm2 : ((n₂ - (a + 1)) % d + (a + 1) % d) % d = n₂ % d := by
        rw [← Nat.add_mod, Nat.sub_add_cancel (by omega)]
      have hsame : ((n₁ - (a + 1)) % d + (a + 1) % d) % d =
          ((n₂ - (a + 1)) % d + (a + 1) % d) % d := by rw [hm1, hm2, hn₁.2, hn₂.2]
      have ha_lt := Nat.mod_lt (a + 1) hd
      set u1 := (n₁ - (a + 1)) % d
      set u2 := (n₂ - (a + 1)) % d
      set v := (a + 1) % d
      by_cases hc1 : u1 + v < d <;> by_cases hc2 : u2 + v < d
      · rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at hsame; omega
      · have h2m : (u2 + v) % d = u2 + v - d := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [Nat.mod_eq_of_lt hc1, h2m] at hsame; omega
      · have h1m : (u1 + v) % d = u1 + v - d := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h1m, Nat.mod_eq_of_lt hc2] at hsame; omega
      · have h1m : (u1 + v) % d = u1 + v - d := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have h2m : (u2 + v) % d = u2 + v - d := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h1m, h2m] at hsame; omega
    have hdiff : n₁ - (a + 1) = n₂ - (a + 1) := by rw [← h1, ← h2, heq, hmod_eq]
    omega

/-- In an interval `(a, b]` of length `b - a ≤ d`, every residue class `mod d` occurs at most once. -/
private theorem card_Ioc_mod_le_one_of_le {a b d r : ℕ} (hd : 0 < d) (hba : b - a ≤ d) :
    ((Finset.Ioc a b).filter (fun n => n % d = r)).card ≤ 1 := by
  by_cases hlt : a < b
  · have h := card_Ioc_mod_le_nat_sm (r := r) hd hlt
    have hdiv : (b - a - 1) / d = 0 := Nat.div_eq_of_lt (by omega)
    omega
  · have hempty : Finset.Ioc a b = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hempty, Finset.filter_empty, Finset.card_empty]
    omega

/-- Sharp `≤ 1` approximation for residue classes modulo `2 * q` (`q ≥ 1`) in `(X / 2, X]`:
`|#({N ∈ (X / 2, X] | N % (2 * q) = r}) - X / (4 * q)| ≤ 1`. -/
private theorem card_Ioc_dyadic_mod_two_mul_approx {X q r : ℕ} (hq : 1 ≤ q) (hr : r < 2 * q) :
    |(((Finset.Ioc (X / 2) X).filter (fun N => N % (2 * q) = r)).card : ℝ) -
        (X : ℝ) / (4 * (q : ℝ))| ≤ 1 := by
  have hd : 0 < 2 * q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  by_cases hX0 : X = 0
  · subst hX0; simp
  · have hlt : X / 2 < X := by omega
    have hlo_nat := card_Ioc_mod_ge_nat_sm (a := X / 2) (b := X) hd hr (Nat.div_le_self X 2)
    have hhi_nat := card_Ioc_mod_le_nat_sm (a := X / 2) (b := X) (r := r) hd hlt
    set c := ((Finset.Ioc (X / 2) X).filter (fun N => N % (2 * q) = r)).card
    -- Check `4 * q * c ≤ X + 4 * q` and `X ≤ 4 * q * (c + 1)` directly in `ℕ`!
    have hupper_nat : 4 * q * c ≤ X + 4 * q := by
      have h1 : 2 * q * ((X - X / 2 - 1) / (2 * q)) ≤ X - X / 2 - 1 := by
        rw [mul_comm]; exact Nat.div_mul_le_self _ _
      have h2 : 2 * q * c ≤ 2 * q * ((X - X / 2 - 1) / (2 * q) + 1) :=
        Nat.mul_le_mul_left (2 * q) hhi_nat
      have h3 : 2 * q * c ≤ X - X / 2 - 1 + 2 * q := by nlinarith
      have h4 : 2 * (X - X / 2 - 1) ≤ X := by omega
      nlinarith
    have hlower_nat : X ≤ 4 * q * c + 4 * q := by
      have h1 := Nat.div_add_mod (X - X / 2) (2 * q)
      have h2 := Nat.mod_lt (X - X / 2) hd
      have hmul := Nat.mul_le_mul_left (2 * q) hlo_nat
      have h3 : X - X / 2 ≤ 2 * q * c + (2 * q - 1) := by omega
      have h4 : X ≤ 2 * (X - X / 2) := by omega
      nlinarith
    have huR : (4 * (q : ℝ)) * (c : ℝ) ≤ (X : ℝ) + 4 * (q : ℝ) := by
      have hcast : ((4 * q * c : ℕ) : ℝ) ≤ ((X + 4 * q : ℕ) : ℝ) := by exact_mod_cast hupper_nat
      push_cast at hcast; linarith
    have hlR : (X : ℝ) ≤ (4 * (q : ℝ)) * (c : ℝ) + 4 * (q : ℝ) := by
      have hcast : ((X : ℕ) : ℝ) ≤ ((4 * q * c + 4 * q : ℕ) : ℝ) := by exact_mod_cast hlower_nat
      push_cast at hcast; linarith
    rw [abs_le]
    have h4q : (0 : ℝ) < 4 * (q : ℝ) := by positivity
    constructor
    · have : (X : ℝ) / (4 * (q : ℝ)) ≤ (c : ℝ) + 1 := (div_le_iff₀ h4q).mpr (by linarith)
      linarith
    · have : (c : ℝ) - 1 ≤ (X : ℝ) / (4 * (q : ℝ)) := (le_div_iff₀ h4q).mpr (by linarith)
      linarith

/-- **Exact Sharp Cardinality of `dyadicOddMod3 X m₀ Z₀`**:
for ALL `X m₀ : ℕ` and ALL `Z₀ : ZMod (3 ^ m₀)`,
`|#I_odd(X; Z₀, m₀) - X / (4 * 3^{m₀})| ≤ 1`. -/
theorem card_dyadicOddMod3_approx (X m₀ : ℕ) (Z₀ : ZMod (3 ^ m₀)) :
    |((dyadicOddMod3 X m₀ Z₀).card : ℝ) - (X : ℝ) / (4 * ((3 ^ m₀ : ℕ) : ℝ))| ≤ 1 := by
  obtain ⟨r, hr_lt, hr_iff⟩ := exists_unique_mod_two_pow_mul_three_pow 1 m₀ (r₂ := 1) (by decide) Z₀
  simp only [pow_one] at hr_lt hr_iff
  have hflt : dyadicOddMod3 X m₀ Z₀ =
      (Finset.Ioc (X / 2) X).filter (fun N => N % (2 * 3 ^ m₀) = r) := by
    ext N
    simp only [dyadicOddMod3, Finset.mem_filter, Nat.odd_iff]
    exact ⟨fun h => ⟨h.1, (hr_iff N).mp h.2⟩, fun h => ⟨h.1, (hr_iff N).mpr h.2⟩⟩
  rw [hflt]
  exact card_Ioc_dyadic_mod_two_mul_approx (Nat.one_le_pow m₀ 3 (by decide)) hr_lt

theorem card_dyadicOddMod3_pos {X m₀ : ℕ} (hX : 8 * 3 ^ m₀ ≤ X) (Z₀ : ZMod (3 ^ m₀)) :
    0 < (dyadicOddMod3 X m₀ Z₀).card := by
  have happ := card_dyadicOddMod3_approx X m₀ Z₀
  have hlo := (abs_le.mp happ).1
  have hM : (2 : ℝ) ≤ (X : ℝ) / (4 * ((3 ^ m₀ : ℕ) : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hcast : 8 * ((3 ^ m₀ : ℕ) : ℝ) ≤ (X : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ).mpr hX)
    linarith
  have hc_pos : (0 : ℝ) < ((dyadicOddMod3 X m₀ Z₀).card : ℝ) := by linarith
  exact Nat.cast_pos.mp hc_pos

private theorem list_sum_ofFn_eq_sum_sm {n : ℕ} (f : Fin n → ℕ) :
    (List.ofFn f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

private theorem card_tuples_sum_eq_syrSumProb_sm {n S : ℕ} (hn : 1 ≤ n) :
    (((Finset.univ : Finset (Fin n → Fin S)).filter
        (fun u => (∑ i : Fin n, ((u i).val + 1)) = S)).card : ℝ) =
      ((2 ^ S : ℕ) : ℝ) * syrSumProb n S := by
  have hsum := sum_syrSumWeightLifted_eq_syrSumProb hn n S
  unfold syrSumWeightLifted at hsum
  have hn0 : n ≠ 0 := by omega
  simp only [hn0, ↓reduceIte] at hsum
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin n → Fin S)).filter
        (fun u => (∑ i : Fin n, ((u i).val + 1)) = S))
    (t := (Finset.univ : Finset (ZMod (3 ^ n))))
    (g := syrPrefixMod n)
    (f := fun _ : Fin n → Fin S => (1 / 2 : ℝ) ^ S)
    (fun _ _ => Finset.mem_univ _)
  have htot :
      ∑ _u ∈ (Finset.univ : Finset (Fin n → Fin S)).filter
          (fun u => (∑ i : Fin n, ((u i).val + 1)) = S),
        (1 / 2 : ℝ) ^ S = syrSumProb n S := by
    rw [← hsum, ← hfib]
    apply Finset.sum_congr rfl; intro Y _
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h2S : ((2 ^ S : ℕ) : ℝ) = (2 : ℝ) ^ S := by push_cast; rfl
  rw [Finset.sum_const, nsmul_eq_mul, one_div, inv_pow, ← h2S] at htot
  have h2pos : (0 : ℝ) < ((2 ^ S : ℕ) : ℝ) := by positivity
  calc
    (((Finset.univ : Finset (Fin n → Fin S)).filter
        (fun u => (∑ i : Fin n, ((u i).val + 1)) = S)).card : ℝ)
        = ((2 ^ S : ℕ) : ℝ) *
            ((((Finset.univ : Finset (Fin n → Fin S)).filter
              (fun u => (∑ i : Fin n, ((u i).val + 1)) = S)).card : ℝ) * ((2 ^ S : ℕ) : ℝ)⁻¹) := by
            field_simp [ne_of_gt h2pos]
    _ = ((2 ^ S : ℕ) : ℝ) * syrSumProb n S := by rw [htot]

private theorem list_getElem_le_sum_sm {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l[i] ≤ l.sum := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.getElem_cons_succ, List.sum_cons]
      have h := ih (by simp at hi; omega)
      omega

/-- **Direct `2`-Adic CRT Count on `dyadicOddMod3 X m₀ Z₀`**:
for EVERY `n₀ ≥ 1`, `S₀ m₀ X : ℕ`, and `Z₀ : ZMod (3 ^ m₀)`,
`|#({N ∈ I_odd(X; Z₀, m₀) | S_{n₀}(N) = S₀}) - (X / (4 * 3^{m₀})) * p_{n₀, S₀}| ≤ 2^{S₀} * p_{n₀, S₀}`. -/
theorem card_dyadicOddMod3_syrSum_approx {n₀ : ℕ} (hn₀ : 1 ≤ n₀) (S₀ m₀ X : ℕ)
    (Z₀ : ZMod (3 ^ m₀)) :
    |(((dyadicOddMod3 X m₀ Z₀).filter (fun N => (syracuseVals n₀ N).sum = S₀)).card : ℝ) -
        ((X : ℝ) / (4 * ((3 ^ m₀ : ℕ) : ℝ))) * syrSumProb n₀ S₀| ≤
      ((2 ^ S₀ : ℕ) : ℝ) * syrSumProb n₀ S₀ := by
  by_cases hSlt : S₀ < n₀
  · have hp0 : syrSumProb n₀ S₀ = 0 := by
      unfold syrSumProb
      have hne : n₀ ≠ 0 := by omega
      simp [hne, hSlt]
    have hempty : (dyadicOddMod3 X m₀ Z₀).filter (fun N => (syracuseVals n₀ N).sum = S₀) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro N hN hsum
      have hodd : Odd N := (Finset.mem_filter.mp hN).2.1
      have hpos := syracuseVals_pos_of_odd (k := n₀) hodd
      have hge : (syracuseVals n₀ N).length ≤ (syracuseVals n₀ N).sum := by
        have hlen : ∀ l : List ℕ, (∀ a ∈ l, 1 ≤ a) → l.length ≤ l.sum := by
          intro l; induction l with
          | nil => intro _; simp
          | cons a r ih =>
            intro hp; simp only [List.length_cons, List.sum_cons]
            have := hp a (by simp); have := ih (fun b hb => hp b (by simp [hb])); omega
        exact hlen _ hpos
      rw [syracuseVals_length] at hge; omega
    rw [hempty, Finset.card_empty, Nat.cast_zero, hp0]; simp
  · have hSn : n₀ ≤ S₀ := by omega
    have hS1 : 1 ≤ S₀ := by omega
    let U : Finset (Fin n₀ → Fin S₀) :=
      Finset.univ.filter (fun u => (∑ i : Fin n₀, ((u i).val + 1)) = S₀)
    let asOf : (Fin n₀ → Fin S₀) → List ℕ := fun u => List.ofFn (fun i : Fin n₀ => (u i).val + 1)
    have hdisj : Set.PairwiseDisjoint (U : Set (Fin n₀ → Fin S₀))
        (fun u => (dyadicOddMod3 X m₀ Z₀).filter (fun N => syracuseVals n₀ N = asOf u)) := by
      intro u₁ _ u₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro N h1 h2
      have hlist : asOf u₁ = asOf u₂ :=
        (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
      apply hne; funext i
      have hget := congrArg (fun l => l[i.val]?) hlist
      simp only [asOf, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq, Fin.eta] at hget
      exact Fin.ext (by omega)
    have hbiU :
        U.biUnion (fun u => (dyadicOddMod3 X m₀ Z₀).filter (fun N => syracuseVals n₀ N = asOf u)) =
          (dyadicOddMod3 X m₀ Z₀).filter (fun N => (syracuseVals n₀ N).sum = S₀) := by
      ext N
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨u, hu, hN, hvals⟩
        refine ⟨hN, ?_⟩
        rw [hvals]; dsimp only [asOf]; rw [list_sum_ofFn_eq_sum_sm]
        exact (Finset.mem_filter.mp hu).2
      · rintro ⟨hN, hsum⟩
        have hodd : Odd N := (Finset.mem_filter.mp hN).2.1
        set as := syracuseVals n₀ N
        have hlen : as.length = n₀ := syracuseVals_length n₀ N
        have hpos := syracuseVals_pos_of_odd (k := n₀) hodd
        let u : Fin n₀ → Fin S₀ := fun i =>
          ⟨as[i.val]'(by rw [hlen]; exact i.isLt) - 1, by
            have h1 := hpos _ (List.getElem_mem (by rw [hlen]; exact i.isLt))
            have h2 := list_getElem_le_sum_sm (by rw [hlen]; exact i.isLt)
            omega⟩
        have has_eq : asOf u = as := by
          refine List.ext_getElem ?_ ?_
          · rw [List.length_ofFn, hlen]
          · intro i hi1 hi2
            rw [List.getElem_ofFn]
            dsimp only [u]
            have h1 := hpos _ (List.getElem_mem hi2)
            omega
        have hu_mem : u ∈ U := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [← list_sum_ofFn_eq_sum_sm]; change (asOf u).sum = S₀; rw [has_eq, hsum]
        exact ⟨u, hu_mem, hN, has_eq.symm⟩
    have hcard_sum :
        (((dyadicOddMod3 X m₀ Z₀).filter (fun N => (syracuseVals n₀ N).sum = S₀)).card : ℝ) =
          ∑ u ∈ U, (((dyadicOddMod3 X m₀ Z₀).filter (fun N => syracuseVals n₀ N = asOf u)).card : ℝ) := by
      rw [← hbiU, Finset.card_biUnion hdisj, Nat.cast_sum]
    have hu_approx : ∀ u ∈ U,
        |(((dyadicOddMod3 X m₀ Z₀).filter (fun N => syracuseVals n₀ N = asOf u)).card : ℝ) -
            (X : ℝ) / (4 * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ))| ≤ 1 := by
      intro u hu
      have hsum_as : (asOf u).sum = S₀ := by
        dsimp only [asOf]; rw [list_sum_ofFn_eq_sum_sm]; exact (Finset.mem_filter.mp hu).2
      have hlen_as : (asOf u).length = n₀ := List.length_ofFn
      have hpos_as : ∀ a ∈ asOf u, 1 ≤ a := by
        intro a ha; rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩; omega
      obtain ⟨r₂, hr₂_lt, _, hr₂_iff⟩ := exists_unique_mod_of_syracuseVals (asOf u) hpos_as
      rw [hsum_as] at hr₂_lt hr₂_iff; rw [hlen_as] at hr₂_iff
      obtain ⟨r, hr_lt, hr_iff⟩ := exists_unique_mod_two_pow_mul_three_pow (1 + S₀) m₀ hr₂_lt Z₀
      have hq_eq : 2 ^ (1 + S₀) * 3 ^ m₀ = 2 * (2 ^ S₀ * 3 ^ m₀) := by rw [pow_add, pow_one]; ring
      rw [hq_eq] at hr_lt hr_iff
      have hflt : (dyadicOddMod3 X m₀ Z₀).filter (fun N => syracuseVals n₀ N = asOf u) =
          (Finset.Ioc (X / 2) X).filter (fun N => N % (2 * (2 ^ S₀ * 3 ^ m₀)) = r) := by
        ext N
        simp only [dyadicOddMod3, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hI, hodd, hZ⟩, hvals⟩
          exact ⟨hI, (hr_iff N).mp ⟨(hr₂_iff N).mp ⟨hodd, hvals⟩, hZ⟩⟩
        · rintro ⟨hI, hmod⟩
          rcases (hr_iff N).mpr hmod with ⟨h2, hZ⟩
          rcases (hr₂_iff N).mpr h2 with ⟨hodd, hvals⟩
          exact ⟨⟨hI, hodd, hZ⟩, hvals⟩
      rw [hflt]
      have h1 := card_Ioc_dyadic_mod_two_mul_approx (X := X) (q := 2 ^ S₀ * 3 ^ m₀) (r := r)
        (Nat.mul_pos (Nat.two_pow_pos S₀) (by positivity)) hr_lt
      have hden : 4 * ((2 ^ S₀ * 3 ^ m₀ : ℕ) : ℝ) =
          4 * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) := by push_cast; ring
      rwa [hden] at h1
    have hU_card : (U.card : ℝ) = ((2 ^ S₀ : ℕ) : ℝ) * syrSumProb n₀ S₀ :=
      card_tuples_sum_eq_syrSumProb_sm hn₀
    have hmain_eq :
        ((X : ℝ) / (4 * ((3 ^ m₀ : ℕ) : ℝ))) * syrSumProb n₀ S₀ =
          ∑ _u ∈ U, (X : ℝ) / (4 * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul, hU_card]
      have h2pos : (0 : ℝ) < ((2 ^ S₀ : ℕ) : ℝ) := by positivity
      have h3pos : (0 : ℝ) < ((3 ^ m₀ : ℕ) : ℝ) := by positivity
      field_simp [ne_of_gt h2pos, ne_of_gt h3pos]
    rw [hcard_sum, hmain_eq, ← Finset.sum_sub_distrib]
    calc
      |∑ u ∈ U, ((((dyadicOddMod3 X m₀ Z₀).filter (fun N => syracuseVals n₀ N = asOf u)).card : ℝ) -
          (X : ℝ) / (4 * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ)))|
          ≤ ∑ u ∈ U, |(((dyadicOddMod3 X m₀ Z₀).filter (fun N => syracuseVals n₀ N = asOf u)).card : ℝ) -
              (X : ℝ) / (4 * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u ∈ U, (1 : ℝ) := Finset.sum_le_sum hu_approx
      _ = (U.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = ((2 ^ S₀ : ℕ) : ℝ) * syrSumProb n₀ S₀ := hU_card

/-- Direct `2`-adic CRT probability bound on `dyadicOddMod3 X m₀ Z₀` (valid for ALL `S₀ : ℕ`
whenever `8 * 3 ^ m₀ ≤ X`). -/
theorem probDyadicOddMod3_syrSum_approx {n₀ m₀ X : ℕ} (hn₀ : 1 ≤ n₀) (hX : 8 * 3 ^ m₀ ≤ X)
    (Z₀ : ZMod (3 ^ m₀)) (S₀ : ℕ) :
    |probDyadicOddMod3 X m₀ Z₀ (fun N => (syracuseVals n₀ N).sum = S₀) - syrSumProb n₀ S₀| ≤
      16 * syrSumProb n₀ S₀ * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) / (X : ℝ) := by
  set D : ℝ := ((dyadicOddMod3 X m₀ Z₀).card : ℝ)
  set M : ℝ := (X : ℝ) / (4 * ((3 ^ m₀ : ℕ) : ℝ))
  set C : ℝ := (((dyadicOddMod3 X m₀ Z₀).filter (fun N => (syracuseVals n₀ N).sum = S₀)).card : ℝ)
  set p : ℝ := syrSumProb n₀ S₀
  have hp_nn : 0 ≤ p := syrSumProb_nonneg n₀ S₀
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by have : 1 ≤ 3 ^ m₀ := Nat.one_le_pow m₀ 3 (by decide); omega)
  have h3_pos : (0 : ℝ) < ((3 ^ m₀ : ℕ) : ℝ) := by positivity
  have hM_ge2 : 2 ≤ M := by
    dsimp only [M]; rw [le_div_iff₀ (by positivity)]
    have hcast : 8 * ((3 ^ m₀ : ℕ) : ℝ) ≤ (X : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ).mpr hX)
    linarith
  have hDM : |D - M| ≤ 1 := card_dyadicOddMod3_approx X m₀ Z₀
  have hD_ge : M / 2 ≤ D := by linarith [(abs_le.mp hDM).1]
  have hD_pos : 0 < D := by linarith
  have hCM : |C - M * p| ≤ ((2 ^ S₀ : ℕ) : ℝ) * p := card_dyadicOddMod3_syrSum_approx hn₀ S₀ m₀ X Z₀
  have hdiff_eq : C / D - p = ((C - M * p) + p * (M - D)) / D := by
    field_simp [ne_of_gt hD_pos]; ring
  have h2S_ge1 : (1 : ℝ) ≤ ((2 ^ S₀ : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have hprob_eq : probDyadicOddMod3 X m₀ Z₀ (fun N => (syracuseVals n₀ N).sum = S₀) = C / D := by
    unfold probDyadicOddMod3; dsimp only [C, D]
    congr 3; ext N; simp
  rw [hprob_eq, hdiff_eq, abs_div, abs_of_pos hD_pos]
  have hnum : |(C - M * p) + p * (M - D)| ≤ 2 * ((2 ^ S₀ : ℕ) : ℝ) * p := by
    calc
      |(C - M * p) + p * (M - D)|
          ≤ |C - M * p| + |p * (M - D)| := abs_add_le _ _
      _ = |C - M * p| + p * |D - M| := by rw [abs_mul, abs_of_nonneg hp_nn, abs_sub_comm M D]
      _ ≤ ((2 ^ S₀ : ℕ) : ℝ) * p + p * 1 :=
            add_le_add hCM (mul_le_mul_of_nonneg_left hDM hp_nn)
      _ ≤ ((2 ^ S₀ : ℕ) : ℝ) * p + ((2 ^ S₀ : ℕ) : ℝ) * p := by
            have : p * 1 ≤ ((2 ^ S₀ : ℕ) : ℝ) * p := by nlinarith
            linarith
      _ = 2 * ((2 ^ S₀ : ℕ) : ℝ) * p := by ring
  have hinv : 1 / D ≤ 8 * ((3 ^ m₀ : ℕ) : ℝ) / (X : ℝ) := by
    have hM2 : M / 2 = (X : ℝ) / (8 * ((3 ^ m₀ : ℕ) : ℝ)) := by dsimp only [M]; ring
    rw [hM2] at hD_ge
    rw [div_le_div_iff₀ hD_pos hX_pos]
    have := mul_le_mul_of_nonneg_right hD_ge (by positivity : (0 : ℝ) ≤ 8 * ((3 ^ m₀ : ℕ) : ℝ))
    have hcancel : (X : ℝ) / (8 * ((3 ^ m₀ : ℕ) : ℝ)) * (8 * ((3 ^ m₀ : ℕ) : ℝ)) = (X : ℝ) :=
      div_mul_cancel₀ _ (by positivity)
    linarith
  calc
    |(C - M * p) + p * (M - D)| / D
        ≤ (2 * ((2 ^ S₀ : ℕ) : ℝ) * p) / D := div_le_div_of_nonneg_right hnum (le_of_lt hD_pos)
    _ = (2 * ((2 ^ S₀ : ℕ) : ℝ) * p) * (1 / D) := by ring
    _ ≤ (2 * ((2 ^ S₀ : ℕ) : ℝ) * p) * (8 * ((3 ^ m₀ : ℕ) : ℝ) / (X : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = 16 * p * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) / (X : ℝ) := by ring

/-- Constant `3`-adic shift `Δ(n₀, m₀, S₀, Z₀) = 2^(-S₀) * 3^{n₀} * Z₀.val ∈ ZMod (3^(n₀ + m₀))`. -/
def syrShiftMod3 (n₀ m₀ S₀ : ℕ) (Z₀ : ZMod (3 ^ m₀)) : ZMod (3 ^ (n₀ + m₀)) :=
  inv2ModThreePow (n₀ + m₀) ^ S₀ * (3 : ZMod (3 ^ (n₀ + m₀))) ^ n₀ * (Z₀.val : ZMod (3 ^ (n₀ + m₀)))

theorem projThreePow_syrShiftMod3_eq_zero {n₀ m₀ m₁ : ℕ} (hm₁n : m₁ ≤ n₀) (S₀ : ℕ)
    (Z₀ : ZMod (3 ^ m₀)) :
    projThreePow m₁ (n₀ + m₀) (le_trans hm₁n (Nat.le_add_right n₀ m₀))
      (syrShiftMod3 n₀ m₀ S₀ Z₀) = 0 := by
  unfold syrShiftMod3
  rw [map_mul, map_mul, map_pow, map_pow]
  have h3zero : (projThreePow m₁ (n₀ + m₀) (le_trans hm₁n (Nat.le_add_right n₀ m₀))
      (3 : ZMod (3 ^ (n₀ + m₀)))) ^ n₀ = 0 := by
    rw [map_ofNat]
    have hsplit : n₀ = m₁ + (n₀ - m₁) := by omega
    rw [hsplit, pow_add]
    have h0 : (3 : ZMod (3 ^ m₁)) ^ m₁ = 0 := by
      have h := ZMod.natCast_self (3 ^ m₁)
      rwa [Nat.cast_pow, Nat.cast_ofNat] at h
    rw [h0, zero_mul]
  rw [h3zero, mul_zero, zero_mul]

/-- Exact congruence for `syrAffineConst` modulo `3 ^ N` for ANY `N : ℕ` (generalizing `n = N`). -/
theorem syrAffineConst_mod_three_pow_lifted (N : ℕ) {n₀ P : ℕ} (u : Fin n₀ → Fin P) :
    ((syrAffineConst (List.ofFn (fun i : Fin n₀ => (u i.rev).val + 1)) : ℕ) : ZMod (3 ^ N)) =
      (2 : ZMod (3 ^ N)) ^ (∑ i : Fin n₀, ((u i).val + 1)) * syrPrefixMod N u := by
  rw [syrAffineConst_mod_three_pow N, ← syrPrefixMod_eq_syrWalkMod_rev N u]
  congr 2
  rw [list_sum_ofFn_eq_sum_sm]
  exact Equiv.sum_comp (Fin.revPerm (n := n₀)) (fun i : Fin n₀ => (u i).val + 1)

theorem avg3_translate {m n : ℕ} (h : m ≤ n) (f : ZMod (3 ^ n) → ℝ) (c Y : ZMod (3 ^ n)) :
    avg3 m n h (fun Z => f (Z - c)) Y = avg3 m n h f (Y - c) := by
  unfold avg3
  congr 1
  refine Finset.sum_bij (fun Z _ => Z - c) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro Z hZ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hZ ⊢
    rw [map_sub, map_sub, hZ]
  · intro Z₁ _ Z₂ _ heq; exact sub_left_injective heq
  · intro W hW
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW
    refine ⟨W + c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_right W c⟩
    rw [map_add, hW, map_sub, sub_add_cancel]

/-- Translation invariance of `osc3` on `ZMod (3 ^ n)`. -/
theorem osc3_translate {m n : ℕ} (h : m ≤ n) (f : ZMod (3 ^ n) → ℝ) (c : ZMod (3 ^ n)) :
    osc3 m n h (fun Y => f (Y - c)) = osc3 m n h f := by
  unfold osc3
  simp_rw [avg3_translate h f c]
  exact Fintype.sum_equiv (Equiv.subRight c) _ _ (fun _ => rfl)

theorem avg3_syrSumWeightLifted_translate {n₀ m₀ m₁ : ℕ} (hm₁ : 1 ≤ m₁) (hm₁n : m₁ ≤ n₀)
    (S₀ : ℕ) (Z₀ : ZMod (3 ^ m₀)) (Y : ZMod (3 ^ (n₀ + m₀))) :
    avg3 m₁ (n₀ + m₀) (le_trans hm₁n (Nat.le_add_right n₀ m₀))
        (fun Z => syrSumWeightLifted n₀ (n₀ + m₀) S₀ (Z - syrShiftMod3 n₀ m₀ S₀ Z₀)) Y =
      (((3 ^ (n₀ + m₀ - m₁) : ℕ) : ℝ))⁻¹ *
        projPush3 m₁ n₀ hm₁n (syrSumWeight n₀ S₀)
          (projThreePow m₁ (n₀ + m₀) (le_trans hm₁n (Nat.le_add_right n₀ m₀)) Y) := by
  have hm₁N : m₁ ≤ n₀ + m₀ := le_trans hm₁n (Nat.le_add_right n₀ m₀)
  have hn₀ : 1 ≤ n₀ := le_trans hm₁ hm₁n
  rw [avg3_translate hm₁N _ (syrShiftMod3 n₀ m₀ S₀ Z₀) Y]
  unfold avg3
  congr 1
  rw [map_sub, projThreePow_syrShiftMod3_eq_zero hm₁n S₀ Z₀, sub_zero]
  change projPush3 m₁ (n₀ + m₀) hm₁N (syrSumWeightLifted n₀ (n₀ + m₀) S₀) (projThreePow m₁ (n₀ + m₀) hm₁N Y) = _
  have hself : syrSumWeight n₀ S₀ = syrSumWeightLifted n₀ n₀ S₀ :=
    funext fun Z => (syrSumWeightLifted_self hn₀ S₀ Z).symm
  rw [projPush3_syrSumWeightLifted hn₀ hm₁N S₀, hself, projPush3_syrSumWeightLifted hn₀ hm₁n S₀]

/-- Exact equivalence between the real dyadic interval `(Y / 2, Y]` on `ℕ` and `Finset.Ioc (⌊Y⌋₊ / 2) ⌊Y⌋₊`. -/
theorem mem_Ioc_floor_half_iff {Y : ℝ} (hY : 0 ≤ Y) (M : ℕ) :
    (Y / 2 < (M : ℝ) ∧ (M : ℝ) ≤ Y) ↔ M ∈ Finset.Ioc (⌊Y⌋₊ / 2) ⌊Y⌋₊ := by
  rw [Finset.mem_Ioc]
  constructor
  · rintro ⟨hlo, hhi⟩
    refine ⟨?_, Nat.le_floor hhi⟩
    have hfl : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le hY
    have hhalf : ((⌊Y⌋₊ / 2 : ℕ) : ℝ) ≤ (⌊Y⌋₊ : ℝ) / 2 := by
      have hnat : 2 * (⌊Y⌋₊ / 2) ≤ ⌊Y⌋₊ := by omega
      have hcast : 2 * ((⌊Y⌋₊ / 2 : ℕ) : ℝ) ≤ (⌊Y⌋₊ : ℝ) := by exact_mod_cast hnat
      linarith
    have hlt : ((⌊Y⌋₊ / 2 : ℕ) : ℝ) < (M : ℝ) := by linarith
    exact_mod_cast hlt
  · rintro ⟨hlo, hhi⟩
    refine ⟨?_, le_trans (Nat.cast_le.mpr hhi) (Nat.floor_le hY)⟩
    have h2M : ⌊Y⌋₊ + 1 ≤ 2 * M := by omega
    have h2MR : (⌊Y⌋₊ : ℝ) + 1 ≤ 2 * (M : ℝ) := by exact_mod_cast h2M
    have hlt : Y < (⌊Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Y
    linarith

private theorem three_pow_mod_two_sm (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

/-- **Lemma 2.1 (1)**: injective upper-bound pushforward into `I_out(Y_S) ∩ E_out`. -/
private theorem syr_pushforward_card_le_out
    {n₀ m₀ S₀ X : ℕ} (hn₀ : 1 ≤ n₀) (hSn : n₀ ≤ S₀) (hX_pos_nat : 1 ≤ X)
    (Z₀ : ZMod (3 ^ m₀)) (E_out : ℕ → Prop) :
    let N_mod := n₀ + m₀
    let YS := targetScale n₀ S₀ X
    let Y_nat := ⌊YS⌋₊
    let Δ := syrShiftMod3 n₀ m₀ S₀ Z₀
    ((dyadicOddMod3 X m₀ Z₀).filter (fun N => (syracuseVals n₀ N).sum = S₀ ∧ E_out (syracuseIter n₀ N))).card ≤
      ((((Finset.Ioc (Y_nat / 2) (Y_nat + 3 ^ n₀)).filter Odd).filter E_out).sigma (fun M =>
        Finset.univ.filter (fun u : Fin n₀ → Fin S₀ =>
          (∑ i : Fin n₀, ((u i).val + 1)) = S₀ ∧ syrPrefixMod N_mod u = (M : ZMod (3 ^ N_mod)) - Δ))).card := by
  intro N_mod YS Y_nat Δ
  have hS1 : 1 ≤ S₀ := by omega
  have h2S_pos : (0 : ℝ) < ((2 ^ S₀ : ℕ) : ℝ) := by positivity
  have h3n_pos : (0 : ℝ) < ((3 ^ n₀ : ℕ) : ℝ) := by positivity
  have hYS_pos : 0 < YS := by dsimp only [YS]; unfold targetScale; positivity
  let fiberU : ℕ → Finset (Fin n₀ → Fin S₀) := fun M =>
    Finset.univ.filter (fun u : Fin n₀ → Fin S₀ =>
      (∑ i : Fin n₀, ((u i).val + 1)) = S₀ ∧ syrPrefixMod N_mod u = (M : ZMod (3 ^ N_mod)) - Δ)
  let I_out : Finset ℕ := (Finset.Ioc (Y_nat / 2) (Y_nat + 3 ^ n₀)).filter Odd
  let A_set : Finset ℕ := (dyadicOddMod3 X m₀ Z₀).filter
    (fun N => (syracuseVals n₀ N).sum = S₀ ∧ E_out (syracuseIter n₀ N))
  let mapN : ℕ → Σ _M : ℕ, (Fin n₀ → Fin S₀) := fun N =>
    ⟨syracuseIter n₀ N, fun i : Fin n₀ =>
      if h : (syracuseVals n₀ N)[i.rev.val]?.getD 1 - 1 < S₀ then
        ⟨(syracuseVals n₀ N)[i.rev.val]?.getD 1 - 1, h⟩
      else ⟨0, by omega⟩⟩
  refine Finset.card_le_card_of_injOn mapN ?_ ?_
  · intro N hN
    simp only [Finset.mem_coe, Finset.mem_filter] at hN
    rcases hN with ⟨hN_dyad, hsumN, hEM⟩
    have hN_Ioc := (Finset.mem_filter.mp hN_dyad).1
    have hN_odd : Odd N := (Finset.mem_filter.mp hN_dyad).2.1
    have hN_Z0 : (N : ZMod (3 ^ m₀)) = Z₀ := (Finset.mem_filter.mp hN_dyad).2.2
    have hN_lo : X / 2 < N := (Finset.mem_Ioc.mp hN_Ioc).1
    have hN_hi : N ≤ X := (Finset.mem_Ioc.mp hN_Ioc).2
    set M := syracuseIter n₀ N
    set as := syracuseVals n₀ N
    have hModd : Odd M := syracuseIter_odd hN_odd n₀
    have haff := syracuseIter_affine_eq n₀ N
    rw [hsumN] at haff
    have haffR : ((2 ^ S₀ : ℕ) : ℝ) * (M : ℝ) =
        ((3 ^ n₀ : ℕ) : ℝ) * (N : ℝ) + (syrAffineConst as : ℝ) := by exact_mod_cast haff
    have hN_gt_half : (X : ℝ) / 2 < (N : ℝ) := by
      have : X < 2 * N := by omega
      have hR : (X : ℝ) < 2 * (N : ℝ) := by exact_mod_cast this
      linarith
    have hM_loR : YS / 2 < (M : ℝ) := by
      have hc_nn : (0 : ℝ) ≤ (syrAffineConst as : ℝ) := Nat.cast_nonneg _
      have hmul : ((2 ^ S₀ : ℕ) : ℝ) * (YS / 2) = ((3 ^ n₀ : ℕ) : ℝ) * ((X : ℝ) / 2) := by
        dsimp only [YS]; unfold targetScale; field_simp [ne_of_gt h2S_pos]
      nlinarith
    have hM_lo : Y_nat / 2 < M := by
      have hfl : (Y_nat : ℝ) ≤ YS := Nat.floor_le (le_of_lt hYS_pos)
      have h2 : ((Y_nat / 2 : ℕ) : ℝ) ≤ (Y_nat : ℝ) / 2 := by
        have : 2 * (Y_nat / 2) ≤ Y_nat := by omega
        have hR : 2 * ((Y_nat / 2 : ℕ) : ℝ) ≤ (Y_nat : ℝ) := by exact_mod_cast this
        linarith
      have : ((Y_nat / 2 : ℕ) : ℝ) < (M : ℝ) := by linarith
      exact_mod_cast this
    have hM_hi : M ≤ Y_nat + 3 ^ n₀ := by
      have hc_lt : syrAffineConst as < 3 ^ n₀ * 2 ^ S₀ := by
        have h := syrAffineConst_lt as; rwa [syracuseVals_length, hsumN] at h
      have hc_ltR : (syrAffineConst as : ℝ) < ((3 ^ n₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) := by
        exact_mod_cast hc_lt
      have hNR : (N : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hN_hi
      have hmul : ((2 ^ S₀ : ℕ) : ℝ) * (YS + ((3 ^ n₀ : ℕ) : ℝ)) =
          ((3 ^ n₀ : ℕ) : ℝ) * (X : ℝ) + ((3 ^ n₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) := by
        dsimp only [YS]; unfold targetScale; field_simp [ne_of_gt h2S_pos]
      have hM_ltR : (M : ℝ) < YS + ((3 ^ n₀ : ℕ) : ℝ) := by nlinarith
      have hYS_lt : YS < (Y_nat : ℝ) + 1 := Nat.lt_floor_add_one YS
      have hM_lt2 : (M : ℝ) < ((Y_nat + 3 ^ n₀ : ℕ) : ℝ) + 1 := by rw [Nat.cast_add]; linarith
      have hM_lt_nat : M < Y_nat + 3 ^ n₀ + 1 := by exact_mod_cast hM_lt2
      omega
    set u := (mapN N).2
    have hlen_as : as.length = n₀ := syracuseVals_length n₀ N
    have hpos_as : ∀ a ∈ as, 1 ≤ a := syracuseVals_pos_of_odd hN_odd
    have hu_val : ∀ i : Fin n₀, (u i).val + 1 = as[i.rev.val]'(by rw [hlen_as]; exact i.rev.isLt) := by
      intro i
      have hi : i.rev.val < as.length := by rw [hlen_as]; exact i.rev.isLt
      have hgetD : (as[i.rev.val]?).getD 1 = as[i.rev.val]'hi := by
        rw [List.getElem?_eq_getElem hi]; rfl
      have ha_ge1 : 1 ≤ as[i.rev.val]'hi := hpos_as _ (List.getElem_mem hi)
      have ha_leS : as[i.rev.val]'hi ≤ S₀ := by rw [← hsumN]; exact list_getElem_le_sum_sm hi
      have hltS : (as[i.rev.val]?).getD 1 - 1 < S₀ := by rw [hgetD]; omega
      dsimp only [u, mapN]
      change (if h : (as[i.rev.val]?).getD 1 - 1 < S₀ then
        (⟨(as[i.rev.val]?).getD 1 - 1, h⟩ : Fin S₀) else ⟨0, by omega⟩).val + 1 = as[i.rev.val]'hi
      simp only [hltS, ↓reduceDIte]; rw [hgetD]; omega
    have hlist_rev : List.ofFn (fun i : Fin n₀ => (u i.rev).val + 1) = as := by
      refine List.ext_getElem ?_ ?_
      · rw [List.length_ofFn, hlen_as]
      · intro i hi1 hi2
        rw [List.getElem_ofFn]
        have h := hu_val (⟨i, by rw [List.length_ofFn] at hi1; exact hi1⟩ : Fin n₀).rev
        simpa only [Fin.rev_rev] using h
    have hu_sum : (∑ i : Fin n₀, ((u i).val + 1)) = S₀ := by
      have hrev_sum : (∑ i : Fin n₀, ((u i).val + 1)) = ∑ i : Fin n₀, ((u i.rev).val + 1) :=
        (Equiv.sum_comp Fin.revPerm (fun i : Fin n₀ => (u i).val + 1)).symm
      rw [hrev_sum, ← list_sum_ofFn_eq_sum_sm, hlist_rev, hsumN]
    have hu_mod : syrPrefixMod N_mod u = (M : ZMod (3 ^ N_mod)) - Δ := by
      have h3N_N : ((3 ^ n₀ * N : ℕ) : ZMod (3 ^ N_mod)) =
          (3 : ZMod (3 ^ N_mod)) ^ n₀ * (Z₀.val : ZMod (3 ^ N_mod)) := by
        have hNmod : N % 3 ^ m₀ = Z₀.val := by
          have hv := congrArg ZMod.val hN_Z0; rwa [ZMod.val_natCast] at hv
        have hdiv := Nat.div_add_mod N (3 ^ m₀)
        rw [hNmod] at hdiv
        have hmul : 3 ^ n₀ * N = 3 ^ N_mod * (N / 3 ^ m₀) + 3 ^ n₀ * Z₀.val := by
          have hpow : 3 ^ N_mod = 3 ^ n₀ * 3 ^ m₀ := by dsimp only [N_mod]; rw [pow_add]
          calc
            3 ^ n₀ * N = 3 ^ n₀ * (3 ^ m₀ * (N / 3 ^ m₀) + Z₀.val) := by rw [hdiv]
            _ = (3 ^ n₀ * 3 ^ m₀) * (N / 3 ^ m₀) + 3 ^ n₀ * Z₀.val := by ring
            _ = 3 ^ N_mod * (N / 3 ^ m₀) + 3 ^ n₀ * Z₀.val := by rw [← hpow]
        rw [hmul, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
        push_cast; rfl
      have hcast : (((2 ^ S₀ * M : ℕ) : ZMod (3 ^ N_mod))) =
          (((3 ^ n₀ * N + syrAffineConst as : ℕ) : ZMod (3 ^ N_mod))) := by rw [haff]
      rw [Nat.cast_add, h3N_N, ← hlist_rev, syrAffineConst_mod_three_pow_lifted N_mod u, hu_sum] at hcast
      push_cast at hcast
      have hcancel : inv2ModThreePow N_mod ^ S₀ * (2 : ZMod (3 ^ N_mod)) ^ S₀ = 1 := by
        rw [← mul_pow, mul_comm, two_mul_inv2ModThreePow, one_pow]
      have hmul := congrArg (fun z : ZMod (3 ^ N_mod) => inv2ModThreePow N_mod ^ S₀ * z) hcast
      dsimp only [Δ, syrShiftMod3]
      calc
        syrPrefixMod N_mod u
            = 1 * syrPrefixMod N_mod u := (one_mul _).symm
        _ = (inv2ModThreePow N_mod ^ S₀ * (2 : ZMod (3 ^ N_mod)) ^ S₀) * syrPrefixMod N_mod u := by
              rw [hcancel]
        _ = inv2ModThreePow N_mod ^ S₀ * ((3 : ZMod (3 ^ N_mod)) ^ n₀ * (Z₀.val : ZMod (3 ^ N_mod)) +
              (2 : ZMod (3 ^ N_mod)) ^ S₀ * syrPrefixMod N_mod u) -
            inv2ModThreePow N_mod ^ S₀ * (3 : ZMod (3 ^ N_mod)) ^ n₀ * (Z₀.val : ZMod (3 ^ N_mod)) := by
              ring
        _ = inv2ModThreePow N_mod ^ S₀ * ((2 : ZMod (3 ^ N_mod)) ^ S₀ * (M : ZMod (3 ^ N_mod))) -
            inv2ModThreePow N_mod ^ S₀ * (3 : ZMod (3 ^ N_mod)) ^ n₀ * (Z₀.val : ZMod (3 ^ N_mod)) := by
              rw [← hmul]
        _ = (inv2ModThreePow N_mod ^ S₀ * (2 : ZMod (3 ^ N_mod)) ^ S₀) * (M : ZMod (3 ^ N_mod)) -
            inv2ModThreePow N_mod ^ S₀ * (3 : ZMod (3 ^ N_mod)) ^ n₀ * (Z₀.val : ZMod (3 ^ N_mod)) := by
              ring
        _ = (M : ZMod (3 ^ N_mod)) -
            inv2ModThreePow N_mod ^ S₀ * (3 : ZMod (3 ^ N_mod)) ^ n₀ * (Z₀.val : ZMod (3 ^ N_mod)) := by
              rw [hcancel, one_mul]
    rw [Finset.mem_coe, Finset.mem_sigma]
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hM_lo, hM_hi⟩, hModd⟩, hEM⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_sum, hu_mod⟩⟩
  · intro N₁ hN₁ N₂ hN₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter] at hN₁ hN₂
    have hM_eq : syracuseIter n₀ N₁ = syracuseIter n₀ N₂ := congrArg Sigma.fst heq
    have hu_eq : (mapN N₁).2 = (mapN N₂).2 := eq_of_heq (Sigma.ext_iff.mp heq).2
    have hvals_eq : syracuseVals n₀ N₁ = syracuseVals n₀ N₂ := by
      refine List.ext_getElem (by rw [syracuseVals_length, syracuseVals_length]) ?_
      intro i hi1 hi2
      have hi_lt : i < n₀ := by rwa [syracuseVals_length] at hi1
      let idx : Fin n₀ := (⟨i, hi_lt⟩ : Fin n₀).rev
      have h1 := congrArg (fun f : Fin n₀ → Fin S₀ => (f idx).val) hu_eq
      have hv1 : ((mapN N₁).2 idx).val + 1 = (syracuseVals n₀ N₁)[i]'hi1 := by
        have hgetD : ((syracuseVals n₀ N₁)[i]?).getD 1 = (syracuseVals n₀ N₁)[i]'hi1 := by
          rw [List.getElem?_eq_getElem hi1]; rfl
        have hpos1 := syracuseVals_pos_of_odd (k := n₀) (Finset.mem_filter.mp hN₁.1).2.1 _ (List.getElem_mem hi1)
        have hle1 : (syracuseVals n₀ N₁)[i]'hi1 ≤ S₀ := by
          rw [← hN₁.2.1]; exact list_getElem_le_sum_sm hi1
        dsimp only [mapN, idx]; simp only [Fin.rev_rev]
        have hltS : ((syracuseVals n₀ N₁)[i]?).getD 1 - 1 < S₀ := by rw [hgetD]; omega
        change (if h : ((syracuseVals n₀ N₁)[i]?).getD 1 - 1 < S₀ then
          (⟨((syracuseVals n₀ N₁)[i]?).getD 1 - 1, h⟩ : Fin S₀) else ⟨0, by omega⟩).val + 1 = _
        simp only [hltS, ↓reduceDIte]; rw [hgetD]; omega
      have hv2 : ((mapN N₂).2 idx).val + 1 = (syracuseVals n₀ N₂)[i]'hi2 := by
        have hgetD : ((syracuseVals n₀ N₂)[i]?).getD 1 = (syracuseVals n₀ N₂)[i]'hi2 := by
          rw [List.getElem?_eq_getElem hi2]; rfl
        have hpos2 := syracuseVals_pos_of_odd (k := n₀) (Finset.mem_filter.mp hN₂.1).2.1 _ (List.getElem_mem hi2)
        have hle2 : (syracuseVals n₀ N₂)[i]'hi2 ≤ S₀ := by
          rw [← hN₂.2.1]; exact list_getElem_le_sum_sm hi2
        dsimp only [mapN, idx]; simp only [Fin.rev_rev]
        have hltS : ((syracuseVals n₀ N₂)[i]?).getD 1 - 1 < S₀ := by rw [hgetD]; omega
        change (if h : ((syracuseVals n₀ N₂)[i]?).getD 1 - 1 < S₀ then
          (⟨((syracuseVals n₀ N₂)[i]?).getD 1 - 1, h⟩ : Fin S₀) else ⟨0, by omega⟩).val + 1 = _
        simp only [hltS, ↓reduceDIte]; rw [hgetD]; omega
      omega
    have ha1 := syracuseIter_affine_eq n₀ N₁
    have ha2 := syracuseIter_affine_eq n₀ N₂
    rw [hM_eq, hvals_eq] at ha1
    have h3eq : 3 ^ n₀ * N₁ = 3 ^ n₀ * N₂ := by omega
    exact Nat.eq_of_mul_eq_mul_left (by positivity) h3eq

/-- **Lemma 2.1 (2)**: injective lower-bound pullback from `I_in(Y_S) ∩ E_out`. -/
private theorem syr_pushforward_card_ge_in
    {n₀ m₀ S₀ X : ℕ} (hn₀ : 1 ≤ n₀) (hSn : n₀ ≤ S₀) (hX_pos_nat : 1 ≤ X)
    (Z₀ : ZMod (3 ^ m₀)) (E_out : ℕ → Prop) :
    let N_mod := n₀ + m₀
    let YS := targetScale n₀ S₀ X
    let Y_nat := ⌊YS⌋₊
    let Δ := syrShiftMod3 n₀ m₀ S₀ Z₀
    (((((Finset.Ioc (Y_nat / 2) Y_nat).filter Odd).filter (fun M : ℕ => YS / 2 + ((3 ^ n₀ : ℕ) : ℝ) < (M : ℝ))).filter E_out).sigma (fun M =>
        Finset.univ.filter (fun u : Fin n₀ → Fin S₀ =>
          (∑ i : Fin n₀, ((u i).val + 1)) = S₀ ∧ syrPrefixMod N_mod u = (M : ZMod (3 ^ N_mod)) - Δ))).card ≤
      ((dyadicOddMod3 X m₀ Z₀).filter (fun N => (syracuseVals n₀ N).sum = S₀ ∧ E_out (syracuseIter n₀ N))).card := by
  intro N_mod YS Y_nat Δ
  have hS1 : 1 ≤ S₀ := by omega
  have h2S_pos : (0 : ℝ) < ((2 ^ S₀ : ℕ) : ℝ) := by positivity
  have h3n_pos : (0 : ℝ) < ((3 ^ n₀ : ℕ) : ℝ) := by positivity
  have hYS_pos : 0 < YS := by dsimp only [YS]; unfold targetScale; positivity
  let fiberU : ℕ → Finset (Fin n₀ → Fin S₀) := fun M =>
    Finset.univ.filter (fun u : Fin n₀ → Fin S₀ =>
      (∑ i : Fin n₀, ((u i).val + 1)) = S₀ ∧ syrPrefixMod N_mod u = (M : ZMod (3 ^ N_mod)) - Δ)
  let I_mid : Finset ℕ := (Finset.Ioc (Y_nat / 2) Y_nat).filter Odd
  let I_in : Finset ℕ := I_mid.filter (fun M => YS / 2 + ((3 ^ n₀ : ℕ) : ℝ) < (M : ℝ))
  let A_set : Finset ℕ := (dyadicOddMod3 X m₀ Z₀).filter
    (fun N => (syracuseVals n₀ N).sum = S₀ ∧ E_out (syracuseIter n₀ N))
  let invMap : (Σ _M : ℕ, (Fin n₀ → Fin S₀)) → ℕ := fun p =>
    (2 ^ S₀ * p.1 - syrAffineConst (List.ofFn (fun i : Fin n₀ => (p.2 i.rev).val + 1))) / 3 ^ n₀
  have hinv_props : ∀ (M : ℕ) (u : Fin n₀ → Fin S₀),
      (⟨M, u⟩ : Σ _M : ℕ, (Fin n₀ → Fin S₀)) ∈ (I_in.filter E_out).sigma fiberU →
      invMap ⟨M, u⟩ ∈ A_set ∧
        syracuseIter n₀ (invMap ⟨M, u⟩) = M ∧
        syracuseVals n₀ (invMap ⟨M, u⟩) = List.ofFn (fun i : Fin n₀ => (u i.rev).val + 1) := by
    intro M u hmem
    rw [Finset.mem_sigma] at hmem
    rcases hmem with ⟨hM, hu⟩
    simp only [I_in, I_mid, fiberU, Finset.mem_filter] at hM hu
    rcases hM with ⟨⟨⟨hM_Ioc, hM_odd⟩, hM_in⟩, hEM⟩
    rcases hu with ⟨_, hu_sum, hu_mod⟩
    set as : List ℕ := List.ofFn (fun i : Fin n₀ => (u i.rev).val + 1)
    have hlen_as : as.length = n₀ := List.length_ofFn
    have hsum_as : as.sum = S₀ := by
      dsimp only [as]; rw [list_sum_ofFn_eq_sum_sm]
      change ∑ i : Fin n₀, ((u (Fin.revPerm i)).val + 1) = S₀
      rw [Equiv.sum_comp Fin.revPerm (fun i : Fin n₀ => (u i).val + 1), hu_sum]
    have hpos_as : ∀ a ∈ as, 1 ≤ a := by
      intro a ha; rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩; omega
    have hne_as : as ≠ [] := by
      intro hnil; have := congrArg List.length hnil; rw [hlen_as] at this; simp at this; omega
    have haff_lt : syrAffineConst as < 3 ^ n₀ * 2 ^ S₀ := by
      have h := syrAffineConst_lt as; rwa [hlen_as, hsum_as] at h
    have haff_odd : syrAffineConst as % 2 = 1 := syrAffineConst_odd hne_as hpos_as
    have hM_le_YS : (M : ℝ) ≤ YS := le_trans (Nat.cast_le.mpr (Finset.mem_Ioc.mp hM_Ioc).2) (Nat.floor_le (le_of_lt hYS_pos))
    have hmul_lo : 3 ^ n₀ * (X / 2) + syrAffineConst as < 2 ^ S₀ * M := by
      have haff_ltR : (syrAffineConst as : ℝ) < ((3 ^ n₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) := by exact_mod_cast haff_lt
      have hX2_le : ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) / 2 := by
        have : 2 * (X / 2) ≤ X := by omega
        have hR : 2 * ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast this
        linarith
      have hmul : ((2 ^ S₀ : ℕ) : ℝ) * (YS / 2 + ((3 ^ n₀ : ℕ) : ℝ)) =
          ((3 ^ n₀ : ℕ) : ℝ) * ((X : ℝ) / 2) + ((3 ^ n₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) := by
        dsimp only [YS]; unfold targetScale; field_simp [ne_of_gt h2S_pos]
      have hR : ((3 ^ n₀ : ℕ) : ℝ) * ((X / 2 : ℕ) : ℝ) + (syrAffineConst as : ℝ) <
          ((2 ^ S₀ : ℕ) : ℝ) * (M : ℝ) := by nlinarith
      have hcast : ((3 ^ n₀ * (X / 2) + syrAffineConst as : ℕ) : ℝ) < ((2 ^ S₀ * M : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]; linarith
      exact_mod_cast hcast
    have hmul_hi : 2 ^ S₀ * M ≤ 3 ^ n₀ * X := by
      have hmul : ((2 ^ S₀ : ℕ) : ℝ) * YS = ((3 ^ n₀ : ℕ) : ℝ) * (X : ℝ) := by
        dsimp only [YS]; unfold targetScale; field_simp [ne_of_gt h2S_pos]
      have hR : ((2 ^ S₀ : ℕ) : ℝ) * (M : ℝ) ≤ ((3 ^ n₀ : ℕ) : ℝ) * (X : ℝ) := by nlinarith
      have hcast : ((2 ^ S₀ * M : ℕ) : ℝ) ≤ ((3 ^ n₀ * X : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_mul]; linarith
      exact_mod_cast hcast
    set D := 2 ^ S₀ * M - syrAffineConst as
    have hD_add : D + syrAffineConst as = 2 ^ S₀ * M := Nat.sub_add_cancel (by omega)
    have hD_mod : (D : ZMod (3 ^ N_mod)) = ((3 ^ n₀ * Z₀.val : ℕ) : ZMod (3 ^ N_mod)) := by
      have haff_mod := syrAffineConst_mod_three_pow_lifted N_mod u
      rw [hu_sum, hu_mod] at haff_mod
      have hcancel : (2 : ZMod (3 ^ N_mod)) ^ S₀ * inv2ModThreePow N_mod ^ S₀ = 1 := by
        rw [← mul_pow, two_mul_inv2ModThreePow, one_pow]
      have h2Δ : (2 : ZMod (3 ^ N_mod)) ^ S₀ * Δ =
          (3 : ZMod (3 ^ N_mod)) ^ n₀ * (Z₀.val : ZMod (3 ^ N_mod)) := by
        dsimp only [Δ, syrShiftMod3]
        calc
          (2 : ZMod (3 ^ N_mod)) ^ S₀ * (inv2ModThreePow N_mod ^ S₀ * (3 : ZMod (3 ^ N_mod)) ^ n₀ *
              (Z₀.val : ZMod (3 ^ N_mod)))
              = ((2 : ZMod (3 ^ N_mod)) ^ S₀ * inv2ModThreePow N_mod ^ S₀) *
                  ((3 : ZMod (3 ^ N_mod)) ^ n₀ * (Z₀.val : ZMod (3 ^ N_mod))) := by ring
          _ = (3 : ZMod (3 ^ N_mod)) ^ n₀ * (Z₀.val : ZMod (3 ^ N_mod)) := by rw [hcancel, one_mul]
      have hcast_sum : ((D + syrAffineConst as : ℕ) : ZMod (3 ^ N_mod)) =
          ((2 ^ S₀ * M : ℕ) : ZMod (3 ^ N_mod)) := by rw [hD_add]
      rw [Nat.cast_add, haff_mod, mul_sub, h2Δ] at hcast_sum
      push_cast at hcast_sum ⊢
      linear_combination hcast_sum
    have : NeZero (3 ^ m₀) := ⟨Nat.ne_of_gt (by positivity)⟩
    have hZ0_lt : Z₀.val < 3 ^ m₀ := ZMod.val_lt Z₀
    have hprod_lt : 3 ^ n₀ * Z₀.val < 3 ^ N_mod := by
      have : 3 ^ N_mod = 3 ^ n₀ * 3 ^ m₀ := by dsimp only [N_mod]; rw [pow_add]
      rw [this]; exact Nat.mul_lt_mul_of_pos_left hZ0_lt (by positivity)
    have hD_rem : D % 3 ^ N_mod = 3 ^ n₀ * Z₀.val := by
      have h := (ZMod.natCast_eq_natCast_iff' D (3 ^ n₀ * Z₀.val) (3 ^ N_mod)).mp hD_mod
      rwa [Nat.mod_eq_of_lt hprod_lt] at h
    set q := D / 3 ^ N_mod
    have hD_eq : D = 3 ^ n₀ * (3 ^ m₀ * q + Z₀.val) := by
      have hdiv := Nat.div_add_mod D (3 ^ N_mod)
      rw [hD_rem] at hdiv
      have hpow : 3 ^ N_mod = 3 ^ n₀ * 3 ^ m₀ := by dsimp only [N_mod]; rw [pow_add]
      calc
        D = 3 ^ N_mod * q + 3 ^ n₀ * Z₀.val := hdiv.symm
        _ = (3 ^ n₀ * 3 ^ m₀) * q + 3 ^ n₀ * Z₀.val := by rw [hpow]
        _ = 3 ^ n₀ * (3 ^ m₀ * q + Z₀.val) := by ring
    set N := 3 ^ m₀ * q + Z₀.val
    have hinv_eq : invMap ⟨M, u⟩ = N := by
      dsimp only [invMap]
      change D / 3 ^ n₀ = N
      rw [hD_eq, Nat.mul_div_cancel_left N (by positivity)]
    have haff_N : 2 ^ S₀ * M = 3 ^ n₀ * N + syrAffineConst as := by omega
    have hN_lo : X / 2 < N := by
      have : 3 ^ n₀ * (X / 2) < 3 ^ n₀ * N := by omega
      exact Nat.lt_of_mul_lt_mul_left this
    have hN_hi : N ≤ X := by
      have : 3 ^ n₀ * N ≤ 3 ^ n₀ * X := by omega
      exact Nat.le_of_mul_le_mul_left this (by positivity)
    have hN_Z0 : (N : ZMod (3 ^ m₀)) = Z₀ := by
      dsimp only [N]
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]
    have hN_odd : Odd N := by
      have h2_ev : (2 ^ S₀ * M) % 2 = 0 := by
        rcases dvd_pow_self 2 (by omega : S₀ ≠ 0) with ⟨t, ht⟩
        rw [ht, mul_assoc]; exact Nat.mul_mod_right 2 _
      have h3_odd : 3 ^ n₀ % 2 = 1 := three_pow_mod_two_sm n₀
      have hm : (3 ^ n₀ * N + syrAffineConst as) % 2 = 0 := by rw [← haff_N]; exact h2_ev
      rw [Nat.add_mod, Nat.mul_mod, h3_odd, haff_odd] at hm
      exact Nat.odd_iff.mpr (by omega)
    have hsyr := (syracuseVals_eq_iff_affine hN_odd hM_odd as hpos_as).mpr (by rwa [hlen_as, hsum_as])
    rw [hlen_as] at hsyr
    rw [hinv_eq]
    refine ⟨?_, hsyr.2, hsyr.1⟩
    simp only [A_set, dyadicOddMod3, Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨⟨hN_lo, hN_hi⟩, hN_odd, hN_Z0⟩, by rw [hsyr.1, hsum_as], by rw [hsyr.2]; exact hEM⟩
  refine Finset.card_le_card_of_injOn invMap ?_ ?_
  · intro p hp
    rcases p with ⟨M, u⟩
    exact Finset.mem_coe.mpr (hinv_props M u (Finset.mem_coe.mp hp)).1
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases p₁ with ⟨M₁, u₁⟩; rcases p₂ with ⟨M₂, u₂⟩
    have h1 := hinv_props M₁ u₁ (Finset.mem_coe.mp hp₁)
    have h2 := hinv_props M₂ u₂ (Finset.mem_coe.mp hp₂)
    rw [heq] at h1
    have hMeq : M₁ = M₂ := h1.2.1.symm.trans h2.2.1
    have hlist : List.ofFn (fun i : Fin n₀ => (u₁ i.rev).val + 1) =
        List.ofFn (fun i : Fin n₀ => (u₂ i.rev).val + 1) := h1.2.2.symm.trans h2.2.2
    have hueq : u₁ = u₂ := by
      funext i
      have hget := congrArg (fun l => l[i.rev.val]?) hlist
      simp only [List.getElem?_ofFn, i.rev.isLt, ↓reduceDIte, Option.some.injEq, Fin.eta, Fin.rev_rev] at hget
      exact Fin.ext (by omega)
    subst hMeq; subst hueq; rfl

/-- **Lemma 2.2 (`syr_pushforward_dyadicOddMod3_two_sided`) — Exact Two-Sided `3^{m₀}`-Conditioned
Dyadic Pushforward**:
For every `1 ≤ m₁ ≤ n₀`, every `m₀ S₀ X : ℕ` with `8 * 3 ^ m₀ * 2 ^ S₀ ≤ X`, every input
residue `Z₀ : ZMod (3 ^ m₀)`, and EVERY output predicate `E_out : ℕ → Prop`,
pushing forward `probDyadicOddMod3 X m₀ Z₀` by `n₀` Syracuse steps with total valuation sum `S₀`
agrees TWO-SIDED with the `Z₀`-independent convex combination
`∑ Z₁, projPush3 m₁ n₀ hm₁n (syrSumWeight n₀ S₀) Z₁ * probDyadicOddMod3 ⌊Y_S⌋₊ m₁ Z₁ E_out`
up to `2 * osc3 m₁ (n₀ + m₀) (syrSumWeightLifted n₀ (n₀ + m₀) S₀) + 48 * p_{n₀, S₀} * 3^{m₀} * 2^{S₀} / X`. -/
theorem syr_pushforward_dyadicOddMod3_two_sided
    {n₀ m₀ m₁ S₀ X : ℕ} (hm₁ : 1 ≤ m₁) (hm₁n : m₁ ≤ n₀)
    (hX : 8 * 3 ^ m₀ * 2 ^ S₀ ≤ X)
    (Z₀ : ZMod (3 ^ m₀)) (E_out : ℕ → Prop) :
    |probDyadicOddMod3 X m₀ Z₀
        (fun N => (syracuseVals n₀ N).sum = S₀ ∧ E_out (syracuseIter n₀ N)) -
      ∑ Z₁ : ZMod (3 ^ m₁),
        projPush3 m₁ n₀ hm₁n (syrSumWeight n₀ S₀) Z₁ *
          probDyadicOddMod3 ⌊targetScale n₀ S₀ X⌋₊ m₁ Z₁ E_out| ≤
      2 * osc3 m₁ (n₀ + m₀) (le_trans hm₁n (Nat.le_add_right n₀ m₀))
            (syrSumWeightLifted n₀ (n₀ + m₀) S₀) +
      48 * syrSumProb n₀ S₀ * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) / (X : ℝ) := by
  have hn₀ : 1 ≤ n₀ := le_trans hm₁ hm₁n
  have hm₁N : m₁ ≤ n₀ + m₀ := le_trans hm₁n (Nat.le_add_right n₀ m₀)
  have hX_pos_nat : 1 ≤ X := by
    have h1 : 1 ≤ 3 ^ m₀ := Nat.one_le_pow m₀ 3 (by decide)
    have h2 : 1 ≤ 2 ^ S₀ := Nat.one_le_two_pow
    nlinarith
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX_pos_nat
  -- Edge case `S₀ < n₀`: both LHS terms are identically `0`.
  by_cases hSlt : S₀ < n₀
  · have hprob_zero : probDyadicOddMod3 X m₀ Z₀
        (fun N => (syracuseVals n₀ N).sum = S₀ ∧ E_out (syracuseIter n₀ N)) = 0 := by
      unfold probDyadicOddMod3
      rw [div_eq_zero_iff]; left
      rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro N hN
      simp only [Finset.mem_filter] at hN
      rcases hN with ⟨hN_d, hsum, _⟩
      have hodd : Odd N := (Finset.mem_filter.mp hN_d).2.1
      have hpos := syracuseVals_pos_of_odd (k := n₀) hodd
      have hge : (syracuseVals n₀ N).length ≤ (syracuseVals n₀ N).sum := by
        have hlen : ∀ l : List ℕ, (∀ a ∈ l, 1 ≤ a) → l.length ≤ l.sum := by
          intro l; induction l with
          | nil => intro _; simp
          | cons a r ih =>
            intro hp; simp only [List.length_cons, List.sum_cons]
            have := hp a (by simp); have := ih (fun b hb => hp b (by simp [hb])); omega
        exact hlen _ hpos
      rw [syracuseVals_length] at hge; omega
    have hW_zero : ∀ Z : ZMod (3 ^ n₀), syrSumWeight n₀ S₀ Z = 0 := by
      intro Z
      have hnn := syrSumWeight_nonneg n₀ S₀ Z
      have hsum := sum_syrSumWeight_eq_syrSumProb n₀ S₀
      have hp0 : syrSumProb n₀ S₀ = 0 := by
        unfold syrSumProb
        have hne : n₀ ≠ 0 := by omega
        simp [hne, hSlt]
      rw [hp0] at hsum
      have hle : syrSumWeight n₀ S₀ Z ≤ ∑ Y : ZMod (3 ^ n₀), syrSumWeight n₀ S₀ Y :=
        Finset.single_le_sum (fun Y _ => syrSumWeight_nonneg n₀ S₀ Y) (Finset.mem_univ Z)
      linarith
    have hsum_zero : ∑ Z₁ : ZMod (3 ^ m₁),
        projPush3 m₁ n₀ hm₁n (syrSumWeight n₀ S₀) Z₁ *
          probDyadicOddMod3 ⌊targetScale n₀ S₀ X⌋₊ m₁ Z₁ E_out = 0 := by
      apply Finset.sum_eq_zero; intro Z₁ _
      unfold projPush3
      simp [hW_zero]
    rw [hprob_zero, hsum_zero, sub_zero, abs_zero]
    have hosc_nn := osc3_nonneg hm₁N (syrSumWeightLifted n₀ (n₀ + m₀) S₀)
    have hp_nn := syrSumProb_nonneg n₀ S₀
    positivity
  · have hSn : n₀ ≤ S₀ := by omega
    have hS1 : 1 ≤ S₀ := by omega
    set N_mod : ℕ := n₀ + m₀
    set YS : ℝ := targetScale n₀ S₀ X
    set Y_nat : ℕ := ⌊YS⌋₊
    set p : ℝ := syrSumProb n₀ S₀
    set W : ZMod (3 ^ N_mod) → ℝ := syrSumWeightLifted n₀ N_mod S₀
    set Δ : ZMod (3 ^ N_mod) := syrShiftMod3 n₀ m₀ S₀ Z₀
    set W_sh : ZMod (3 ^ N_mod) → ℝ := fun Y => W (Y - Δ)
    have hp_nn : 0 ≤ p := syrSumProb_nonneg n₀ S₀
    have h2S_pos : (0 : ℝ) < ((2 ^ S₀ : ℕ) : ℝ) := by positivity
    have h3n_pos : (0 : ℝ) < ((3 ^ n₀ : ℕ) : ℝ) := by positivity
    have h3m_pos : (0 : ℝ) < ((3 ^ m₀ : ℕ) : ℝ) := by positivity
    have h3N_pos : (0 : ℝ) < ((3 ^ N_mod : ℕ) : ℝ) := by positivity
    have hYS_pos : 0 < YS := by dsimp only [YS]; unfold targetScale; positivity
    have hYS_ge : 8 * ((3 ^ N_mod : ℕ) : ℝ) ≤ YS := by
      dsimp only [YS]; unfold targetScale
      rw [div_mul_eq_mul_div, le_div_iff₀ h2S_pos]
      have hcast : 8 * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) ≤ (X : ℝ) := by
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ).mpr hX)
      have hpow : ((3 ^ N_mod : ℕ) : ℝ) = ((3 ^ n₀ : ℕ) : ℝ) * ((3 ^ m₀ : ℕ) : ℝ) := by
        dsimp only [N_mod]; rw [pow_add, Nat.cast_mul]
      rw [hpow]; nlinarith
    have hYnat_ge : 8 * 3 ^ N_mod ≤ Y_nat := by
      apply Nat.le_floor
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hYS_ge
    -- Fundamental scale ratios: `M_X = X / (4 * 3^m₀)` and `2^S₀ * (YS / (4 * 3^N_mod)) = M_X`.
    set D_X : ℝ := ((dyadicOddMod3 X m₀ Z₀).card : ℝ)
    set M_X : ℝ := (X : ℝ) / (4 * ((3 ^ m₀ : ℕ) : ℝ))
    have hX_8m : 8 * 3 ^ m₀ ≤ X := le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos S₀)) hX
    have hMX_ge2 : 2 ≤ M_X := by
      dsimp only [M_X]; rw [le_div_iff₀ (by positivity)]
      have hcast : 8 * ((3 ^ m₀ : ℕ) : ℝ) ≤ (X : ℝ) := by
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ).mpr hX_8m)
      linarith
    have hDX_approx : |D_X - M_X| ≤ 1 := card_dyadicOddMod3_approx X m₀ Z₀
    have hDX_ge : M_X / 2 ≤ D_X := by linarith [(abs_le.mp hDX_approx).1]
    have hDX_pos : 0 < D_X := by linarith
    have hMX_pos : 0 < M_X := by linarith
    have hscale_id : ((2 ^ S₀ : ℕ) : ℝ) / M_X = 4 * ((3 ^ N_mod : ℕ) : ℝ) / YS := by
      dsimp only [M_X, YS, N_mod]; unfold targetScale
      rw [pow_add, Nat.cast_mul]
      field_simp [ne_of_gt h2S_pos, ne_of_gt h3n_pos, ne_of_gt h3m_pos, ne_of_gt hX_pos]
    -- Fiber over `M : ℕ`: `u : Fin n₀ → Fin S₀` with sum `S₀` and `syrPrefixMod N_mod u = M - Δ`.
    let fiberU : ℕ → Finset (Fin n₀ → Fin S₀) := fun M =>
      Finset.univ.filter (fun u : Fin n₀ → Fin S₀ =>
        (∑ i : Fin n₀, ((u i).val + 1)) = S₀ ∧ syrPrefixMod N_mod u = (M : ZMod (3 ^ N_mod)) - Δ)
    have hfiber_card : ∀ M : ℕ, ((fiberU M).card : ℝ) = ((2 ^ S₀ : ℕ) : ℝ) * W_sh (M : ZMod (3 ^ N_mod)) := by
      intro M
      dsimp only [W_sh, W, syrSumWeightLifted]
      have hn0 : n₀ ≠ 0 := by omega
      simp only [hn0, ↓reduceIte, Finset.sum_const, nsmul_eq_mul]
      have h2S_eq : ((2 ^ S₀ : ℕ) : ℝ) = (2 : ℝ) ^ S₀ := by push_cast; rfl
      change ((fiberU M).card : ℝ) = ((2 ^ S₀ : ℕ) : ℝ) * (((fiberU M).card : ℝ) * (1 / 2 : ℝ) ^ S₀)
      rw [one_div, inv_pow, ← h2S_eq]
      field_simp [ne_of_gt h2S_pos]
    -- Define the three `M`-intervals: `I_in ⊆ I_mid ⊆ I_out`.
    let I_mid : Finset ℕ := (Finset.Ioc (Y_nat / 2) Y_nat).filter Odd
    let I_in : Finset ℕ := I_mid.filter (fun M => YS / 2 + ((3 ^ n₀ : ℕ) : ℝ) < (M : ℝ))
    let I_out : Finset ℕ := (Finset.Ioc (Y_nat / 2) (Y_nat + 3 ^ n₀)).filter Odd
    let A_set : Finset ℕ := (dyadicOddMod3 X m₀ Z₀).filter
      (fun N => (syracuseVals n₀ N).sum = S₀ ∧ E_out (syracuseIter n₀ N))
    -- Lemma 2.1 (1) & (2): two-sided exact inclusion via `syr_pushforward_card_le_out` & `syr_pushforward_card_ge_in`.
    have hcard_le_out : A_set.card ≤ ((I_out.filter E_out).sigma fiberU).card :=
      syr_pushforward_card_le_out hn₀ hSn hX_pos_nat Z₀ E_out
    have hcard_ge_in : ((I_in.filter E_out).sigma fiberU).card ≤ A_set.card :=
      syr_pushforward_card_ge_in hn₀ hSn hX_pos_nat Z₀ E_out
    -- Convert sigma cardinalities to sums of `2 ^ S₀ * W_sh M`.
    set T_mid : ℝ := ∑ M ∈ I_mid.filter E_out, ((fiberU M).card : ℝ)
    have hT_mid_eq : T_mid = ((2 ^ S₀ : ℕ) : ℝ) * ∑ M ∈ I_mid.filter E_out, W_sh (M : ZMod (3 ^ N_mod)) := by
      dsimp only [T_mid]; simp_rw [hfiber_card, ← Finset.mul_sum]
    have hsum_strip : ∀ a b : ℕ, b - a ≤ 2 * 3 ^ N_mod →
        ∑ M ∈ (Finset.Ioc a b).filter Odd, ((fiberU M).card : ℝ) ≤ ((2 ^ S₀ : ℕ) : ℝ) * p := by
      intro a b hba
      simp_rw [hfiber_card, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod (3 ^ N_mod))))
        (g := fun M : ℕ => (M : ZMod (3 ^ N_mod))) (fun _ _ => Finset.mem_univ _)]
      have hterm_Y : ∀ Y : ZMod (3 ^ N_mod),
          ∑ M ∈ ((Finset.Ioc a b).filter Odd).filter (fun M : ℕ => (M : ZMod (3 ^ N_mod)) = Y),
            W_sh (M : ZMod (3 ^ N_mod)) ≤ W_sh Y := by
        intro Y
        have hconst : ∀ M ∈ ((Finset.Ioc a b).filter Odd).filter (fun M : ℕ => (M : ZMod (3 ^ N_mod)) = Y),
            W_sh (M : ZMod (3 ^ N_mod)) = W_sh Y := fun M hM => by rw [(Finset.mem_filter.mp hM).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        obtain ⟨r, hr_lt, hr_iff⟩ := exists_unique_mod_two_pow_mul_three_pow 1 N_mod (r₂ := 1) (by decide) Y
        simp only [pow_one] at hr_lt hr_iff
        have hflt : ((Finset.Ioc a b).filter Odd).filter (fun M : ℕ => (M : ZMod (3 ^ N_mod)) = Y) =
            (Finset.Ioc a b).filter (fun M => M % (2 * 3 ^ N_mod) = r) := by
          ext M; simp only [Finset.mem_filter, Nat.odd_iff]
          exact ⟨fun h => ⟨h.1.1, (hr_iff M).mp ⟨h.1.2, h.2⟩⟩,
            fun h => ⟨⟨h.1, ((hr_iff M).mpr h.2).1⟩, ((hr_iff M).mpr h.2).2⟩⟩
        rw [hflt]
        have hc1 : (((Finset.Ioc a b).filter (fun M => M % (2 * 3 ^ N_mod) = r)).card : ℝ) ≤ 1 := by
          exact_mod_cast card_Ioc_mod_le_one_of_le (r := r) (by positivity) hba
        have hWnn : 0 ≤ W_sh Y := syrSumWeightLifted_nonneg n₀ N_mod S₀ (Y - Δ)
        nlinarith
      calc
        ∑ Y : ZMod (3 ^ N_mod),
            ∑ M ∈ ((Finset.Ioc a b).filter Odd).filter (fun M : ℕ => (M : ZMod (3 ^ N_mod)) = Y),
              W_sh (M : ZMod (3 ^ N_mod))
            ≤ ∑ Y : ZMod (3 ^ N_mod), W_sh Y := Finset.sum_le_sum fun Y _ => hterm_Y Y
        _ = ∑ Y : ZMod (3 ^ N_mod), W Y :=
              Fintype.sum_equiv (Equiv.subRight Δ) _ _ (fun _ => rfl)
        _ = p := sum_syrSumWeightLifted_eq_syrSumProb hn₀ N_mod S₀
    -- Bound `|(A_set.card : ℝ) - T_mid| ≤ 2 ^ S₀ * p`.
    have hA_diff_T : |(A_set.card : ℝ) - T_mid| ≤ ((2 ^ S₀ : ℕ) : ℝ) * p := by
      have hhi : (A_set.card : ℝ) ≤ T_mid + ((2 ^ S₀ : ℕ) : ℝ) * p := by
        have h1 : (A_set.card : ℝ) ≤ ∑ M ∈ I_out.filter E_out, ((fiberU M).card : ℝ) := by
          rw [Finset.card_sigma] at hcard_le_out
          have hcast : (A_set.card : ℝ) ≤ ((∑ M ∈ I_out.filter E_out, (fiberU M).card : ℕ) : ℝ) := by
            exact_mod_cast hcard_le_out
          rwa [Nat.cast_sum] at hcast
        have hsub : I_out.filter E_out ⊆ I_mid.filter E_out ∪ (Finset.Ioc Y_nat (Y_nat + 3 ^ n₀)).filter Odd := by
          intro M hM
          simp only [I_out, I_mid, Finset.mem_filter, Finset.mem_union, Finset.mem_Ioc] at hM ⊢
          by_cases hMY : M ≤ Y_nat
          · exact Or.inl ⟨⟨⟨hM.1.1.1, hMY⟩, hM.1.2⟩, hM.2⟩
          · exact Or.inr ⟨⟨by omega, hM.1.1.2⟩, hM.1.2⟩
        have h2 : ∑ M ∈ I_out.filter E_out, ((fiberU M).card : ℝ) ≤
            T_mid + ∑ M ∈ (Finset.Ioc Y_nat (Y_nat + 3 ^ n₀)).filter Odd, ((fiberU M).card : ℝ) := by
          have hu := Finset.sum_union_inter (s₁ := I_mid.filter E_out)
            (s₂ := (Finset.Ioc Y_nat (Y_nat + 3 ^ n₀)).filter Odd) (f := fun M => ((fiberU M).card : ℝ))
          have hi_nn : 0 ≤ ∑ M ∈ (I_mid.filter E_out) ∩ (Finset.Ioc Y_nat (Y_nat + 3 ^ n₀)).filter Odd,
              ((fiberU M).card : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun M => ((fiberU M).card : ℝ)) (fun _ _ _ => Nat.cast_nonneg _)
          dsimp only [T_mid]; linarith
        have h3 := hsum_strip Y_nat (Y_nat + 3 ^ n₀) (by
          have : 3 ^ n₀ ≤ 3 ^ N_mod := Nat.pow_le_pow_right (by decide) (Nat.le_add_right n₀ m₀)
          omega)
        linarith
      have hlo : T_mid - ((2 ^ S₀ : ℕ) : ℝ) * p ≤ (A_set.card : ℝ) := by
        have h1 : ∑ M ∈ I_in.filter E_out, ((fiberU M).card : ℝ) ≤ (A_set.card : ℝ) := by
          rw [Finset.card_sigma] at hcard_ge_in
          have hcast : ((∑ M ∈ I_in.filter E_out, (fiberU M).card : ℕ) : ℝ) ≤ (A_set.card : ℝ) := by
            exact_mod_cast hcard_ge_in
          rwa [Nat.cast_sum] at hcast
        have hsub : I_mid.filter E_out ⊆ I_in.filter E_out ∪ (Finset.Ioc (Y_nat / 2) (Y_nat / 2 + 3 ^ n₀ + 1)).filter Odd := by
          intro M hM
          simp only [I_in, I_mid, Finset.mem_filter, Finset.mem_union, Finset.mem_Ioc] at hM ⊢
          by_cases hgt : YS / 2 + ((3 ^ n₀ : ℕ) : ℝ) < (M : ℝ)
          · exact Or.inl ⟨⟨hM.1, hgt⟩, hM.2⟩
          · right
            refine ⟨⟨hM.1.1.1, ?_⟩, hM.1.2⟩
            have hle : (M : ℝ) ≤ YS / 2 + ((3 ^ n₀ : ℕ) : ℝ) := not_lt.mp hgt
            have hYS_lt : YS < (Y_nat : ℝ) + 1 := Nat.lt_floor_add_one YS
            have hY_le : (Y_nat : ℝ) ≤ 2 * ((Y_nat / 2 : ℕ) : ℝ) + 1 := by
              have : Y_nat ≤ 2 * (Y_nat / 2) + 1 := by omega
              exact_mod_cast this
            have hM_lt : (M : ℝ) < ((Y_nat / 2 + 3 ^ n₀ + 1 : ℕ) : ℝ) + 1 := by
              rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]; linarith
            have hM_lt_nat : M < Y_nat / 2 + 3 ^ n₀ + 1 + 1 := by exact_mod_cast hM_lt
            omega
        have h2 : T_mid ≤ ∑ M ∈ I_in.filter E_out, ((fiberU M).card : ℝ) +
            ∑ M ∈ (Finset.Ioc (Y_nat / 2) (Y_nat / 2 + 3 ^ n₀ + 1)).filter Odd, ((fiberU M).card : ℝ) := by
          have hu := Finset.sum_union_inter (s₁ := I_in.filter E_out)
            (s₂ := (Finset.Ioc (Y_nat / 2) (Y_nat / 2 + 3 ^ n₀ + 1)).filter Odd) (f := fun M => ((fiberU M).card : ℝ))
          have hi_nn : 0 ≤ ∑ M ∈ (I_in.filter E_out) ∩ (Finset.Ioc (Y_nat / 2) (Y_nat / 2 + 3 ^ n₀ + 1)).filter Odd,
              ((fiberU M).card : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun M => ((fiberU M).card : ℝ)) (fun _ _ _ => Nat.cast_nonneg _)
          dsimp only [T_mid]; linarith
        have h3 := hsum_strip (Y_nat / 2) (Y_nat / 2 + 3 ^ n₀ + 1) (by
          have h3p : 1 ≤ 3 ^ n₀ := Nat.one_le_pow n₀ 3 (by decide)
          have h3le : 3 ^ n₀ ≤ 3 ^ N_mod := Nat.pow_le_pow_right (by decide) (Nat.le_add_right n₀ m₀)
          omega)
        linarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    -- Upper bound on fiber count `|I_mid ∩ {≡ Y mod 3^N_mod}| ≤ (3 / 2) * YS / (4 * 3^N_mod)`.
    have hImid_fiber_le : ∀ Y : ZMod (3 ^ N_mod),
        ((I_mid.filter (fun M : ℕ => (M : ZMod (3 ^ N_mod)) = Y)).card : ℝ) ≤
          (3 / 2 : ℝ) * (YS / (4 * ((3 ^ N_mod : ℕ) : ℝ))) := by
      intro Y
      have hflt : I_mid.filter (fun M : ℕ => (M : ZMod (3 ^ N_mod)) = Y) = dyadicOddMod3 Y_nat N_mod Y := by
        ext M; simp only [I_mid, dyadicOddMod3, Finset.mem_filter]; tauto
      rw [hflt]
      have happ := (abs_le.mp (card_dyadicOddMod3_approx Y_nat N_mod Y)).2
      have hYle : (Y_nat : ℝ) ≤ YS := Nat.floor_le (le_of_lt hYS_pos)
      have hYS_div : (2 : ℝ) ≤ YS / (4 * ((3 ^ N_mod : ℕ) : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have hdiv_le : (Y_nat : ℝ) / (4 * ((3 ^ N_mod : ℕ) : ℝ)) ≤ YS / (4 * ((3 ^ N_mod : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_right hYle (by positivity)
      linarith
    -- Upper bound `T_mid / M_X ≤ (3 / 2) * p`.
    have hTmid_div_le : T_mid / M_X ≤ (3 / 2 : ℝ) * p := by
      rw [hT_mid_eq, mul_div_right_comm, hscale_id]
      have hle_all : ∑ M ∈ I_mid.filter E_out, W_sh (M : ZMod (3 ^ N_mod)) ≤
          ∑ M ∈ I_mid, W_sh (M : ZMod (3 ^ N_mod)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun M _ _ => syrSumWeightLifted_nonneg n₀ N_mod S₀ _)
      have hfib : ∑ M ∈ I_mid, W_sh (M : ZMod (3 ^ N_mod)) =
          ∑ Y : ZMod (3 ^ N_mod),
            ((I_mid.filter (fun M : ℕ => (M : ZMod (3 ^ N_mod)) = Y)).card : ℝ) * W_sh Y := by
        rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod (3 ^ N_mod))))
          (g := fun M : ℕ => (M : ZMod (3 ^ N_mod))) (fun _ _ => Finset.mem_univ _)]
        apply Finset.sum_congr rfl; intro Y _
        have hc : ∀ M ∈ I_mid.filter (fun M : ℕ => (M : ZMod (3 ^ N_mod)) = Y),
            W_sh (M : ZMod (3 ^ N_mod)) = W_sh Y := fun M hM => by rw [(Finset.mem_filter.mp hM).2]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
      have hsum_bound : ∑ M ∈ I_mid, W_sh (M : ZMod (3 ^ N_mod)) ≤
          (3 / 2 : ℝ) * (YS / (4 * ((3 ^ N_mod : ℕ) : ℝ))) * p := by
        rw [hfib]
        calc
          ∑ Y : ZMod (3 ^ N_mod),
              ((I_mid.filter (fun M : ℕ => (M : ZMod (3 ^ N_mod)) = Y)).card : ℝ) * W_sh Y
              ≤ ∑ Y : ZMod (3 ^ N_mod),
                  ((3 / 2 : ℝ) * (YS / (4 * ((3 ^ N_mod : ℕ) : ℝ)))) * W_sh Y :=
                Finset.sum_le_sum fun Y _ =>
                  mul_le_mul_of_nonneg_right (hImid_fiber_le Y) (syrSumWeightLifted_nonneg n₀ N_mod S₀ _)
          _ = (3 / 2 : ℝ) * (YS / (4 * ((3 ^ N_mod : ℕ) : ℝ))) * ∑ Y : ZMod (3 ^ N_mod), W_sh Y := by
                rw [← Finset.mul_sum]
          _ = (3 / 2 : ℝ) * (YS / (4 * ((3 ^ N_mod : ℕ) : ℝ))) * p := by
                congr 1
                exact (Fintype.sum_equiv (Equiv.subRight Δ) _ _ (fun _ => rfl)).trans
                  (sum_syrSumWeightLifted_eq_syrSumProb hn₀ N_mod S₀)
      have hpref_nn : 0 ≤ 4 * ((3 ^ N_mod : ℕ) : ℝ) / YS := by positivity
      calc
        4 * ((3 ^ N_mod : ℕ) : ℝ) / YS * ∑ M ∈ I_mid.filter E_out, W_sh (M : ZMod (3 ^ N_mod))
            ≤ 4 * ((3 ^ N_mod : ℕ) : ℝ) / YS *
                ((3 / 2 : ℝ) * (YS / (4 * ((3 ^ N_mod : ℕ) : ℝ))) * p) :=
              mul_le_mul_of_nonneg_left (le_trans hle_all hsum_bound) hpref_nn
        _ = (3 / 2 : ℝ) * p := by field_simp [ne_of_gt hYS_pos, ne_of_gt h3N_pos]
    -- Step 1: Bound `|A_set.card / D_X - T_mid / M_X| ≤ 20 * p * 3^m₀ * 2^S₀ / X`.
    have hstep1 : |(A_set.card : ℝ) / D_X - T_mid / M_X| ≤
        20 * p * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) / (X : ℝ) := by
      have hid : (A_set.card : ℝ) / D_X - T_mid / M_X =
          ((A_set.card : ℝ) - T_mid) / D_X + (T_mid / M_X) * (M_X - D_X) / D_X := by
        field_simp [ne_of_gt hDX_pos, ne_of_gt hMX_pos]; ring
      have hTmid_nn : 0 ≤ T_mid / M_X :=
        div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (le_of_lt hMX_pos)
      have hinvDX : 1 / D_X ≤ 8 * ((3 ^ m₀ : ℕ) : ℝ) / (X : ℝ) := by
        have hM2 : M_X / 2 = (X : ℝ) / (8 * ((3 ^ m₀ : ℕ) : ℝ)) := by dsimp only [M_X]; ring
        rw [hM2] at hDX_ge
        rw [div_le_div_iff₀ hDX_pos hX_pos]
        have := mul_le_mul_of_nonneg_right hDX_ge (by positivity : (0 : ℝ) ≤ 8 * ((3 ^ m₀ : ℕ) : ℝ))
        have hc : (X : ℝ) / (8 * ((3 ^ m₀ : ℕ) : ℝ)) * (8 * ((3 ^ m₀ : ℕ) : ℝ)) = (X : ℝ) :=
          div_mul_cancel₀ _ (by positivity)
        linarith
      have h2S_ge1 : (1 : ℝ) ≤ ((2 ^ S₀ : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      rw [hid]
      calc
        |((A_set.card : ℝ) - T_mid) / D_X + (T_mid / M_X) * (M_X - D_X) / D_X|
            ≤ |((A_set.card : ℝ) - T_mid) / D_X| + |(T_mid / M_X) * (M_X - D_X) / D_X| := abs_add_le _ _
        _ = |(A_set.card : ℝ) - T_mid| * (1 / D_X) + (T_mid / M_X) * |D_X - M_X| * (1 / D_X) := by
              rw [abs_div, abs_div, abs_of_pos hDX_pos, abs_mul, abs_of_nonneg hTmid_nn, abs_sub_comm M_X D_X]
              ring
        _ ≤ (((2 ^ S₀ : ℕ) : ℝ) * p) * (8 * ((3 ^ m₀ : ℕ) : ℝ) / (X : ℝ)) +
              ((3 / 2 : ℝ) * p) * 1 * (8 * ((3 ^ m₀ : ℕ) : ℝ) / (X : ℝ)) := by
              refine add_le_add ?_ ?_
              · exact mul_le_mul hA_diff_T hinvDX (by positivity) (by positivity)
              · have h1 : (T_mid / M_X) * |D_X - M_X| ≤ ((3 / 2 : ℝ) * p) * 1 :=
                  mul_le_mul hTmid_div_le hDX_approx (abs_nonneg _) (by positivity)
                exact mul_le_mul h1 hinvDX (by positivity) (by positivity)
        _ ≤ 8 * p * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) / (X : ℝ) +
              12 * p * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) / (X : ℝ) := by
              refine add_le_add (le_of_eq (by ring)) ?_
              have h12 : ((3 / 2 : ℝ) * p) * 1 * (8 * ((3 ^ m₀ : ℕ) : ℝ) / (X : ℝ)) =
                  (12 * p * ((3 ^ m₀ : ℕ) : ℝ) / (X : ℝ)) * 1 := by ring
              rw [h12, show 12 * p * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) / (X : ℝ) =
                  (12 * p * ((3 ^ m₀ : ℕ) : ℝ) / (X : ℝ)) * ((2 ^ S₀ : ℕ) : ℝ) by ring]
              exact mul_le_mul_of_nonneg_left h2S_ge1 (by positivity)
        _ = 20 * p * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) / (X : ℝ) := by ring
    -- Step 2: Split `T_mid / M_X` into `avg3` main term + `osc3` remainder.
    set mainAvg : ℝ := ((2 ^ S₀ : ℕ) : ℝ) / M_X *
      ∑ M ∈ I_mid.filter E_out, avg3 m₁ N_mod hm₁N W_sh (M : ZMod (3 ^ N_mod))
    have hstep2 : |T_mid / M_X - mainAvg| ≤ 2 * osc3 m₁ N_mod hm₁N W := by
      have hsub : T_mid / M_X - mainAvg =
          ((2 ^ S₀ : ℕ) : ℝ) / M_X *
            ∑ M ∈ I_mid.filter E_out, (W_sh (M : ZMod (3 ^ N_mod)) - avg3 m₁ N_mod hm₁N W_sh (M : ZMod (3 ^ N_mod))) := by
        dsimp only [mainAvg]; rw [hT_mid_eq, mul_div_right_comm, ← mul_sub, Finset.sum_sub_distrib]
      rw [hsub, abs_mul, abs_of_nonneg (by positivity), hscale_id]
      have habs_sum :
          |∑ M ∈ I_mid.filter E_out, (W_sh (M : ZMod (3 ^ N_mod)) - avg3 m₁ N_mod hm₁N W_sh (M : ZMod (3 ^ N_mod)))| ≤
            ∑ M ∈ I_mid, |W_sh (M : ZMod (3 ^ N_mod)) - avg3 m₁ N_mod hm₁N W_sh (M : ZMod (3 ^ N_mod))| :=
        le_trans (Finset.abs_sum_le_sum_abs _ _)
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _))
      have hfib_osc :
          ∑ M ∈ I_mid, |W_sh (M : ZMod (3 ^ N_mod)) - avg3 m₁ N_mod hm₁N W_sh (M : ZMod (3 ^ N_mod))| =
          ∑ Y : ZMod (3 ^ N_mod),
            ((I_mid.filter (fun M : ℕ => (M : ZMod (3 ^ N_mod)) = Y)).card : ℝ) * |W_sh Y - avg3 m₁ N_mod hm₁N W_sh Y| := by
        rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod (3 ^ N_mod))))
          (g := fun M : ℕ => (M : ZMod (3 ^ N_mod))) (fun _ _ => Finset.mem_univ _)]
        apply Finset.sum_congr rfl; intro Y _
        have hc : ∀ M ∈ I_mid.filter (fun M : ℕ => (M : ZMod (3 ^ N_mod)) = Y),
            |W_sh (M : ZMod (3 ^ N_mod)) - avg3 m₁ N_mod hm₁N W_sh (M : ZMod (3 ^ N_mod))| =
            |W_sh Y - avg3 m₁ N_mod hm₁N W_sh Y| := fun M hM => by rw [(Finset.mem_filter.mp hM).2]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
      have hbound_osc :
          ∑ M ∈ I_mid, |W_sh (M : ZMod (3 ^ N_mod)) - avg3 m₁ N_mod hm₁N W_sh (M : ZMod (3 ^ N_mod))| ≤
            (3 / 2 : ℝ) * (YS / (4 * ((3 ^ N_mod : ℕ) : ℝ))) * osc3 m₁ N_mod hm₁N W := by
        rw [hfib_osc]
        calc
          ∑ Y : ZMod (3 ^ N_mod),
              ((I_mid.filter (fun M : ℕ => (M : ZMod (3 ^ N_mod)) = Y)).card : ℝ) *
                |W_sh Y - avg3 m₁ N_mod hm₁N W_sh Y|
              ≤ ∑ Y : ZMod (3 ^ N_mod),
                  ((3 / 2 : ℝ) * (YS / (4 * ((3 ^ N_mod : ℕ) : ℝ)))) *
                    |W_sh Y - avg3 m₁ N_mod hm₁N W_sh Y| :=
                Finset.sum_le_sum fun Y _ => mul_le_mul_of_nonneg_right (hImid_fiber_le Y) (abs_nonneg _)
          _ = (3 / 2 : ℝ) * (YS / (4 * ((3 ^ N_mod : ℕ) : ℝ))) * osc3 m₁ N_mod hm₁N W_sh := by
                rw [← Finset.mul_sum]; rfl
          _ = (3 / 2 : ℝ) * (YS / (4 * ((3 ^ N_mod : ℕ) : ℝ))) * osc3 m₁ N_mod hm₁N W := by
                rw [osc3_translate hm₁N W Δ]
      have hosc_nn := osc3_nonneg hm₁N W
      calc
        4 * ((3 ^ N_mod : ℕ) : ℝ) / YS *
            |∑ M ∈ I_mid.filter E_out, (W_sh (M : ZMod (3 ^ N_mod)) - avg3 m₁ N_mod hm₁N W_sh (M : ZMod (3 ^ N_mod)))|
            ≤ 4 * ((3 ^ N_mod : ℕ) : ℝ) / YS *
                ((3 / 2 : ℝ) * (YS / (4 * ((3 ^ N_mod : ℕ) : ℝ))) * osc3 m₁ N_mod hm₁N W) :=
              mul_le_mul_of_nonneg_left (le_trans habs_sum hbound_osc) (by positivity)
        _ = (3 / 2 : ℝ) * osc3 m₁ N_mod hm₁N W := by field_simp [ne_of_gt hYS_pos, ne_of_gt h3N_pos]
        _ ≤ 2 * osc3 m₁ N_mod hm₁N W := by linarith
    -- Step 3: Compare `mainAvg` against `∑ Z₁, q(Z₁) * probDyadicOddMod3 Y_nat m₁ Z₁ E_out`.
    set q : ZMod (3 ^ m₁) → ℝ := projPush3 m₁ n₀ hm₁n (syrSumWeight n₀ S₀)
    have hq_nn : ∀ Z₁ : ZMod (3 ^ m₁), 0 ≤ q Z₁ := fun Z₁ =>
      Finset.sum_nonneg fun _ _ => syrSumWeight_nonneg n₀ S₀ _
    have hq_sum : ∑ Z₁ : ZMod (3 ^ m₁), q Z₁ = p := by
      dsimp only [q]; unfold projPush3
      rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := projThreePow m₁ n₀ hm₁n) (f := syrSumWeight n₀ S₀) (fun _ _ => Finset.mem_univ _)]
      exact sum_syrSumWeight_eq_syrSumProb n₀ S₀
    have hmainAvg_eq :
        mainAvg = ∑ Z₁ : ZMod (3 ^ m₁), q Z₁ *
          ((((dyadicOddMod3 Y_nat m₁ Z₁).filter E_out).card : ℝ) / (YS / (4 * ((3 ^ m₁ : ℕ) : ℝ)))) := by
      dsimp only [mainAvg]
      rw [hscale_id]
      have hrew : ∀ M : ℕ, avg3 m₁ N_mod hm₁N W_sh (M : ZMod (3 ^ N_mod)) =
          (((3 ^ (N_mod - m₁) : ℕ) : ℝ))⁻¹ * q (M : ZMod (3 ^ m₁)) := by
        intro M
        have h1 := avg3_syrSumWeightLifted_translate hm₁ hm₁n S₀ Z₀ (M : ZMod (3 ^ N_mod))
        have hproj : projThreePow m₁ N_mod hm₁N (M : ZMod (3 ^ N_mod)) = (M : ZMod (3 ^ m₁)) :=
          map_natCast (projThreePow m₁ N_mod hm₁N) M
        rwa [hproj] at h1
      simp_rw [hrew, ← Finset.mul_sum]
      have hfib :
          ∑ M ∈ I_mid.filter E_out, q (M : ZMod (3 ^ m₁)) =
            ∑ Z₁ : ZMod (3 ^ m₁), q Z₁ * (((dyadicOddMod3 Y_nat m₁ Z₁).filter E_out).card : ℝ) := by
        rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod (3 ^ m₁))))
          (g := fun M : ℕ => (M : ZMod (3 ^ m₁))) (fun _ _ => Finset.mem_univ _)]
        apply Finset.sum_congr rfl; intro Z₁ _
        have hflt : (I_mid.filter E_out).filter (fun M : ℕ => (M : ZMod (3 ^ m₁)) = Z₁) =
            (dyadicOddMod3 Y_nat m₁ Z₁).filter E_out := by
          ext M; simp only [I_mid, dyadicOddMod3, Finset.mem_filter]; tauto
        rw [hflt]
        have hc : ∀ M ∈ (dyadicOddMod3 Y_nat m₁ Z₁).filter E_out,
            q (M : ZMod (3 ^ m₁)) = q Z₁ := fun M hM => by
          rw [(Finset.mem_filter.mp (Finset.mem_filter.mp hM).1).2.2]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hfib, ← mul_assoc, Finset.mul_sum]
      have h3split : ((3 ^ N_mod : ℕ) : ℝ) = ((3 ^ m₁ : ℕ) : ℝ) * ((3 ^ (N_mod - m₁) : ℕ) : ℝ) := by
        have hpow : 3 ^ N_mod = 3 ^ m₁ * 3 ^ (N_mod - m₁) := by
          rw [← pow_add, Nat.add_sub_of_le hm₁N]
        rw [hpow, Nat.cast_mul]
      have h3m1_pos : (0 : ℝ) < ((3 ^ m₁ : ℕ) : ℝ) := by positivity
      have h3sub_pos : (0 : ℝ) < ((3 ^ (N_mod - m₁) : ℕ) : ℝ) := by positivity
      apply Finset.sum_congr rfl; intro Z₁ _
      rw [h3split]
      field_simp [ne_of_gt hYS_pos, ne_of_gt h3m1_pos, ne_of_gt h3sub_pos]
    have hstep3 :
        |mainAvg - ∑ Z₁ : ZMod (3 ^ m₁), q Z₁ * probDyadicOddMod3 Y_nat m₁ Z₁ E_out| ≤
          5 * p * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) / (X : ℝ) := by
      rw [hmainAvg_eq, ← Finset.sum_sub_distrib]
      have hterm : ∀ Z₁ : ZMod (3 ^ m₁),
          |q Z₁ * ((((dyadicOddMod3 Y_nat m₁ Z₁).filter E_out).card : ℝ) / (YS / (4 * ((3 ^ m₁ : ℕ) : ℝ)))) -
            q Z₁ * probDyadicOddMod3 Y_nat m₁ Z₁ E_out| ≤
          q Z₁ * (5 * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) / (X : ℝ)) := by
        intro Z₁
        rw [← mul_sub, abs_mul, abs_of_nonneg (hq_nn Z₁)]
        apply mul_le_mul_of_nonneg_left _ (hq_nn Z₁)
        set D1 : ℝ := ((dyadicOddMod3 Y_nat m₁ Z₁).card : ℝ)
        set M1 : ℝ := YS / (4 * ((3 ^ m₁ : ℕ) : ℝ))
        set K1 : ℝ := (((dyadicOddMod3 Y_nat m₁ Z₁).filter E_out).card : ℝ)
        have hYnat_8m1 : 8 * 3 ^ m₁ ≤ Y_nat :=
          le_trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by decide) hm₁N)) hYnat_ge
        have hD1_pos : 0 < D1 := Nat.cast_pos.mpr (card_dyadicOddMod3_pos hYnat_8m1 Z₁)
        have hM1_pos : 0 < M1 := by dsimp only [M1]; positivity
        have hdiff_D1M1 : |D1 - M1| ≤ 5 / 4 := by
          have h1 := card_dyadicOddMod3_approx Y_nat m₁ Z₁
          have h2 : |((Y_nat : ℝ) / (4 * ((3 ^ m₁ : ℕ) : ℝ))) - M1| ≤ 1 / 4 := by
            dsimp only [M1]
            rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * ((3 ^ m₁ : ℕ) : ℝ))]
            have hY_lo : (Y_nat : ℝ) ≤ YS := Nat.floor_le (le_of_lt hYS_pos)
            have hY_hi : YS < (Y_nat : ℝ) + 1 := Nat.lt_floor_add_one YS
            have habs : |(Y_nat : ℝ) - YS| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
            have h3m1_ge1 : (1 : ℝ) ≤ ((3 ^ m₁ : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow m₁ 3 (by decide)
            rw [div_le_iff₀ (by positivity)]
            linarith
          calc
            |D1 - M1| = |(D1 - (Y_nat : ℝ) / (4 * ((3 ^ m₁ : ℕ) : ℝ))) +
                ((Y_nat : ℝ) / (4 * ((3 ^ m₁ : ℕ) : ℝ)) - M1)| := by ring_nf
            _ ≤ |D1 - (Y_nat : ℝ) / (4 * ((3 ^ m₁ : ℕ) : ℝ))| +
                |(Y_nat : ℝ) / (4 * ((3 ^ m₁ : ℕ) : ℝ)) - M1| := abs_add_le _ _
            _ ≤ 1 + 1 / 4 := add_le_add h1 h2
            _ = 5 / 4 := by norm_num
        have hK1_le : K1 / D1 ≤ 1 := probDyadicOddMod3_le_one Y_nat m₁ Z₁ E_out
        have hK1_nn : 0 ≤ K1 / D1 := probDyadicOddMod3_nonneg Y_nat m₁ Z₁ E_out
        have hid : K1 / M1 - K1 / D1 = (K1 / D1) * (D1 - M1) / M1 := by
          field_simp [ne_of_gt hD1_pos, ne_of_gt hM1_pos]
        change |K1 / M1 - K1 / D1| ≤ 5 * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) / (X : ℝ)
        rw [hid, abs_div, abs_of_pos hM1_pos, abs_mul, abs_of_nonneg hK1_nn]
        have h3m1_le_3n : ((3 ^ m₁ : ℕ) : ℝ) ≤ ((3 ^ n₀ : ℕ) : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_right (by decide) hm₁n
        have h3m0_ge1 : (1 : ℝ) ≤ ((3 ^ m₀ : ℕ) : ℝ) := by
          exact_mod_cast Nat.one_le_pow m₀ 3 (by decide)
        calc
          (K1 / D1) * |D1 - M1| / M1
              ≤ (1 * (5 / 4)) / M1 :=
                div_le_div_of_nonneg_right (mul_le_mul hK1_le hdiff_D1M1 (abs_nonneg _) (by norm_num)) (le_of_lt hM1_pos)
          _ = 5 * ((3 ^ m₁ : ℕ) : ℝ) / YS := by
                dsimp only [M1]
                have h3m1_pos : (0 : ℝ) < ((3 ^ m₁ : ℕ) : ℝ) := by positivity
                field_simp [ne_of_gt hYS_pos, ne_of_gt h3m1_pos]
          _ = 5 * (((3 ^ m₁ : ℕ) : ℝ) / ((3 ^ n₀ : ℕ) : ℝ)) * ((2 ^ S₀ : ℕ) : ℝ) / (X : ℝ) := by
                dsimp only [YS]; unfold targetScale
                field_simp [ne_of_gt h2S_pos, ne_of_gt h3n_pos, ne_of_gt hX_pos]
          _ ≤ 5 * 1 * ((2 ^ S₀ : ℕ) : ℝ) / (X : ℝ) := by
                have hrat : ((3 ^ m₁ : ℕ) : ℝ) / ((3 ^ n₀ : ℕ) : ℝ) ≤ 1 := (div_le_one h3n_pos).mpr h3m1_le_3n
                have hnn : 0 ≤ 5 * ((2 ^ S₀ : ℕ) : ℝ) / (X : ℝ) := by positivity
                have h1 : 5 * (((3 ^ m₁ : ℕ) : ℝ) / ((3 ^ n₀ : ℕ) : ℝ)) * ((2 ^ S₀ : ℕ) : ℝ) / (X : ℝ) =
                    (((3 ^ m₁ : ℕ) : ℝ) / ((3 ^ n₀ : ℕ) : ℝ)) * (5 * ((2 ^ S₀ : ℕ) : ℝ) / (X : ℝ)) := by ring
                rw [h1]
                calc
                  (((3 ^ m₁ : ℕ) : ℝ) / ((3 ^ n₀ : ℕ) : ℝ)) * (5 * ((2 ^ S₀ : ℕ) : ℝ) / (X : ℝ))
                      ≤ 1 * (5 * ((2 ^ S₀ : ℕ) : ℝ) / (X : ℝ)) := mul_le_mul_of_nonneg_right hrat hnn
                  _ = 5 * 1 * ((2 ^ S₀ : ℕ) : ℝ) / (X : ℝ) := by ring
          _ ≤ 5 * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) / (X : ℝ) := by
                have hnn : 0 ≤ 5 * ((2 ^ S₀ : ℕ) : ℝ) / (X : ℝ) := by positivity
                calc
                  5 * 1 * ((2 ^ S₀ : ℕ) : ℝ) / (X : ℝ) = 1 * (5 * ((2 ^ S₀ : ℕ) : ℝ) / (X : ℝ)) := by ring
                  _ ≤ ((3 ^ m₀ : ℕ) : ℝ) * (5 * ((2 ^ S₀ : ℕ) : ℝ) / (X : ℝ)) :=
                        mul_le_mul_of_nonneg_right h3m0_ge1 hnn
                  _ = 5 * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) / (X : ℝ) := by ring
      calc
        |∑ Z₁ : ZMod (3 ^ m₁),
            (q Z₁ * ((((dyadicOddMod3 Y_nat m₁ Z₁).filter E_out).card : ℝ) / (YS / (4 * ((3 ^ m₁ : ℕ) : ℝ)))) -
              q Z₁ * probDyadicOddMod3 Y_nat m₁ Z₁ E_out)|
            ≤ ∑ Z₁ : ZMod (3 ^ m₁),
                |q Z₁ * ((((dyadicOddMod3 Y_nat m₁ Z₁).filter E_out).card : ℝ) / (YS / (4 * ((3 ^ m₁ : ℕ) : ℝ)))) -
                  q Z₁ * probDyadicOddMod3 Y_nat m₁ Z₁ E_out| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ Z₁ : ZMod (3 ^ m₁), q Z₁ * (5 * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) / (X : ℝ)) :=
              Finset.sum_le_sum fun Z₁ _ => hterm Z₁
        _ = (∑ Z₁ : ZMod (3 ^ m₁), q Z₁) * (5 * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) / (X : ℝ)) := by
              rw [← Finset.sum_mul]
        _ = 5 * p * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) / (X : ℝ) := by rw [hq_sum]; ring
    -- Combine Steps 1, 2, 3 (`20 + 5 = 25 ≤ 48`!).
    have hprob_A : probDyadicOddMod3 X m₀ Z₀
        (fun N => (syracuseVals n₀ N).sum = S₀ ∧ E_out (syracuseIter n₀ N)) = (A_set.card : ℝ) / D_X := by
      unfold probDyadicOddMod3; dsimp only [A_set, D_X]; congr 3; ext N; simp
    rw [hprob_A]
    have htri :
        |(A_set.card : ℝ) / D_X - ∑ Z₁ : ZMod (3 ^ m₁), q Z₁ * probDyadicOddMod3 Y_nat m₁ Z₁ E_out| ≤
          |(A_set.card : ℝ) / D_X - T_mid / M_X| + |T_mid / M_X - mainAvg| +
          |mainAvg - ∑ Z₁ : ZMod (3 ^ m₁), q Z₁ * probDyadicOddMod3 Y_nat m₁ Z₁ E_out| := by
      have h1 := abs_sub_le ((A_set.card : ℝ) / D_X) (T_mid / M_X)
        (∑ Z₁ : ZMod (3 ^ m₁), q Z₁ * probDyadicOddMod3 Y_nat m₁ Z₁ E_out)
      have h2 := abs_sub_le (T_mid / M_X) mainAvg
        (∑ Z₁ : ZMod (3 ^ m₁), q Z₁ * probDyadicOddMod3 Y_nat m₁ Z₁ E_out)
      linarith
    have hosc_eq : osc3 m₁ N_mod hm₁N W =
        osc3 m₁ (n₀ + m₀) (le_trans hm₁n (Nat.le_add_right n₀ m₀)) W := rfl
    rw [hosc_eq] at hstep2
    have h25 : 20 * p * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) / (X : ℝ) +
        5 * p * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) / (X : ℝ) ≤
        48 * p * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) / (X : ℝ) := by
      have hrem : 0 ≤ 23 * (p * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) / (X : ℝ)) := by positivity
      have heq : 48 * p * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) / (X : ℝ) -
          (20 * p * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) / (X : ℝ) +
            5 * p * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) / (X : ℝ)) =
          23 * (p * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) / (X : ℝ)) := by ring
      linarith
    linarith

end ConditionedDyadicPushforward
