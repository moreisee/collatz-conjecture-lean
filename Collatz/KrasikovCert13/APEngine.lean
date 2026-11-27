module

public import Collatz.KrasikovLagarias
public import Collatz.UniversalBasin
public import Collatz.MonksSufficiency

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Certificate Soundness for `piStarNoThree` on Cycle-Free Roots

This helper module provides the reusable high-speed `wTree` soundness entry point
`piStarNoThree_lower_bound_cycleFree_of_cert_wtree` for any `KrasikovCert`, lifting
structural `checkZipMin3` + `checkSubW` certificates to uniform sharp lower bounds
`(c_min / (4 * c_max)) * (X / a)^(g_num / g_den) ≤ piStarNoThree a X`
for every cycle-free root `a ≥ 5` with `a % 3^k = 3 * i + 2` and every `X ≥ a`.
-/

@[expose] public section

section NoThreeCertEngine

open scoped Classical

private theorem three_mul_pow_sub_one_ap {k : ℕ} (hk : 1 ≤ k) :
    3 * 3 ^ (k - 1) = 3 ^ k := by
  cases k with
  | zero => omega
  | succ m => simp [pow_succ']

private theorem three_mul_pow_sub_two_ap {k : ℕ} (hk : 2 ≤ k) :
    3 * 3 ^ (k - 2) = 3 ^ (k - 1) := by
  have hk1 : 1 ≤ k - 1 := by omega
  have h := three_mul_pow_sub_one_ap hk1
  rwa [show k - 1 - 1 = k - 2 by omega] at h

private theorem phiKCycleFreeNoThree_attained_ap {k i : ℕ} (hk : 2 ≤ k) (hi : i < 3 ^ (k - 1)) (y : ℝ) :
    ∃ a ∈ cycleFreeClass k i, piStarNoThree a ((2 : ℝ) ^ y * (a : ℝ)) = phiKCycleFreeNoThree k i y := by
  have hne : ((fun a : ℕ => piStarNoThree a ((2 : ℝ) ^ y * (a : ℝ))) '' cycleFreeClass k i).Nonempty :=
    (cycleFreeClass_nonempty hk hi).image _
  rcases Nat.sInf_mem hne with ⟨a, ha, haeq⟩
  exact ⟨a, ha, haeq⟩

private theorem phiKCycleFreeNoThree_le_ap {k i a : ℕ} (ha : a ∈ cycleFreeClass k i) (y : ℝ) :
    phiKCycleFreeNoThree k i y ≤ piStarNoThree a ((2 : ℝ) ^ y * (a : ℝ)) :=
  Nat.sInf_le ⟨a, ha, rfl⟩

private theorem phiKCycleFreeNoThree_pos_ap {k i : ℕ} (hk : 2 ≤ k) (hi : i < 3 ^ (k - 1))
    {y : ℝ} (hy : 0 ≤ y) :
    1 ≤ phiKCycleFreeNoThree k i y := by
  rcases phiKCycleFreeNoThree_attained_ap hk hi y with ⟨a, ⟨ha5, hamod, _⟩, haeq⟩
  rw [← haeq]
  have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ y := Real.one_le_rpow (by norm_num) hy
  have hle : (a : ℝ) ≤ (2 : ℝ) ^ y * (a : ℝ) := by
    calc (a : ℝ) = 1 * (a : ℝ) := (one_mul _).symm
      _ ≤ (2 : ℝ) ^ y * (a : ℝ) := mul_le_mul_of_nonneg_right h2ge1 (Nat.cast_nonneg a)
  have ha3 : a % 3 ≠ 0 := by
    have hdvd : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
    rw [← Nat.mod_mod_of_dvd a hdvd, hamod]; omega
  have hmem : a ∈ piStarNoThreeSet a ((2 : ℝ) ^ y * (a : ℝ)) := by
    rw [piStarNoThreeSet, Finset.mem_filter]
    refine ⟨?_, ha3⟩
    unfold piStarSet
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, Nat.le_floor hle⟩, 0, rfl, fun u hu => ?_⟩
    have hu0 : u = 0 := by omega
    subst hu0; simpa using hle
  exact Finset.card_pos.mpr ⟨a, hmem⟩

private theorem ap_piStarSet_subset_of_compIter {a b s : ℕ} {x' x : ℝ}
    (hstep : compIter s b = a) (hxx : x' ≤ x)
    (hprefix : ∀ t ≤ s, (compIter t b : ℝ) ≤ x) :
    piStarSet b x' ⊆ piStarSet a x := by
  intro n hn
  unfold piStarSet at hn ⊢
  rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
  rcases hn with ⟨⟨h1, hfl⟩, j, hj, hle⟩
  refine ⟨⟨h1, le_trans hfl (Nat.floor_mono hxx)⟩, s + j, by rw [compIter_add, hj, hstep], fun u hu => ?_⟩
  by_cases huj : u ≤ j
  · exact le_trans (hle u huj) hxx
  · have hsub : u - j + j = u := by omega
    rw [← hsub, compIter_add, hj]
    exact hprefix (u - j) (by omega)

private theorem phiKCycleFreeNoThree_diff_ineq_D2_ap {k i : ℕ} (hk : 2 ≤ k) (hi : i < 3 ^ (k - 1))
    {y : ℝ} (hy : 2 ≤ y) :
    phiKCycleFreeNoThree k (next4 k i) (y - 2) ≤ phiKCycleFreeNoThree k i y := by
  rcases phiKCycleFreeNoThree_attained_ap hk hi y with ⟨a, ⟨ha5, hamod, hcf⟩, haeq⟩
  rw [← haeq]
  let b0 : ℕ := 4 * a
  have hcomp2 : compIter 2 b0 = a := by
    dsimp only [b0]
    rw [compIter_succ, compIter_succ, compIter_zero,
      compStep_even (n := 4 * a) (by omega),
      show 4 * a / 2 = 2 * a by omega,
      compStep_even (n := 2 * a) (by omega)]
    omega
  have hb0_mem : b0 ∈ cycleFreeClass k (next4 k i) := by
    have hpow1 : 3 * 3 ^ (k - 1) = 3 ^ k := three_mul_pow_sub_one_ap (by omega)
    refine ⟨by omega, ?_, cycleFree_of_compIter hcomp2 hcf⟩
    dsimp only [b0]
    rw [Nat.mul_mod, hamod, ← Nat.mod_eq_of_lt (by omega : 3 * i + 2 < 3 ^ k), ← Nat.mul_mod,
      three_mul_next4_add_two (by omega)]
  have h2eq : (2 : ℝ) ^ (y - 2) * (b0 : ℝ) = (2 : ℝ) ^ y * (a : ℝ) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    dsimp only [b0]; push_cast; norm_num; ring
  have h4le : (4 : ℝ) ≤ (2 : ℝ) ^ y := by
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ y := Real.rpow_le_rpow_of_exponent_le (by norm_num) hy
  have hsub : piStarSet b0 ((2 : ℝ) ^ (y - 2) * (b0 : ℝ)) ⊆ piStarSet a ((2 : ℝ) ^ y * (a : ℝ)) := by
    apply ap_piStarSet_subset_of_compIter hcomp2 (le_of_eq h2eq)
    intro t ht
    have hcases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · dsimp only [compIter_zero, b0]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [compIter_succ, compIter_zero, compStep_even (by dsimp only [b0]; omega),
        show b0 / 2 = 2 * a by dsimp only [b0]; omega]
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [hcomp2]; nlinarith [Nat.cast_nonneg (α := ℝ) a]
  exact le_trans (phiKCycleFreeNoThree_le_ap hb0_mem (y - 2))
    (Finset.card_le_card (Finset.filter_subset_filter _ hsub))

private theorem phiKCycleFreeNoThree_diff_ineq_D1_ap {k i : ℕ} (hk : 2 ≤ k) (hi : i < 3 ^ (k - 1))
    (hi3 : i % 3 = 0) {y : ℝ} (hy : 2 ≤ y) :
    ∃ j < 3,
      phiKCycleFreeNoThree k (next4 k i) (y - 2) +
        phiKCycleFreeNoThree k (r1 k i + j * 3 ^ (k - 2)) (y + Real.log 3 / Real.log 2 - 2) ≤
        phiKCycleFreeNoThree k i y := by
  have hk1 : 1 ≤ k := by omega
  have hpow1 : 3 * 3 ^ (k - 1) = 3 ^ k := three_mul_pow_sub_one_ap hk1
  have hpow2 : 3 * 3 ^ (k - 2) = 3 ^ (k - 1) := three_mul_pow_sub_two_ap hk
  rcases phiKCycleFreeNoThree_attained_ap hk hi y with ⟨a, ⟨ha5, hamod, hcf⟩, haeq⟩
  rw [← haeq]
  have ha9 : a % 9 = 2 := by
    have h9dvd : 9 ∣ 3 ^ k := ⟨3 ^ (k - 2), by omega⟩
    rw [← Nat.mod_mod_of_dvd a h9dvd, hamod]; omega
  let b0 : ℕ := 4 * a
  let b1 : ℕ := (4 * a - 2) / 3
  have hb1_eq : 3 * b1 = 4 * a - 2 := by dsimp only [b1]; omega
  have hb1_ge5 : 5 ≤ b1 := by omega
  have hb1_even : b1 % 2 = 0 := by omega
  have hb1_half_odd : (b1 / 2) % 2 = 1 := by omega
  have hcomp_b0 : compIter 2 b0 = a := by
    dsimp only [b0]
    rw [compIter_succ, compIter_succ, compIter_zero,
      compStep_even (n := 4 * a) (by omega),
      show 4 * a / 2 = 2 * a by omega,
      compStep_even (n := 2 * a) (by omega)]
    omega
  have hcomp_b1 : compIter 2 b1 = a := by
    rw [compIter_succ, compIter_succ, compIter_zero,
      compStep_even hb1_even, compStep_odd hb1_half_odd]
    omega
  have hb0_mem : b0 ∈ cycleFreeClass k (next4 k i) := by
    refine ⟨by omega, ?_, cycleFree_of_compIter hcomp_b0 hcf⟩
    dsimp only [b0]
    rw [Nat.mul_mod, hamod, ← Nat.mod_eq_of_lt (by omega : 3 * i + 2 < 3 ^ k), ← Nat.mul_mod,
      three_mul_next4_add_two hk1]
  have hb1_mod_prev : b1 % 3 ^ (k - 1) = 3 * r1 k i + 2 := by
    let qa := a / 3 ^ k
    have ha_div : a = 3 ^ k * qa + (3 * i + 2) := by
      simpa [qa, hamod] using (Nat.div_add_mod a (3 ^ k)).symm
    let qi := i / 3
    have hi_eq : i = 3 * qi := by omega
    have hb1_form : b1 = 3 ^ (k - 1) * (4 * qa) + (3 * (4 * qi) + 2) := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
      have h4a : 4 * a = 3 * (3 ^ (k - 1) * (4 * qa) + (3 * (4 * qi) + 2)) + 2 := by
        calc 4 * a = 4 * (3 ^ k * qa + (3 * (3 * qi) + 2)) := by rw [ha_div, hi_eq]
          _ = 4 * ((3 * 3 ^ (k - 1)) * qa + (3 * (3 * qi) + 2)) := by rw [hpow1]
          _ = 3 * (3 ^ (k - 1) * (4 * qa) + (3 * (4 * qi) + 2)) + 2 := by ring
      omega
    let q4 := (4 * qi) / 3 ^ (k - 2)
    have h4div : 4 * qi = 3 ^ (k - 2) * q4 + r1 k i := by
      simpa [r1, qi, q4] using (Nat.div_add_mod (4 * qi) (3 ^ (k - 2))).symm
    have hb1_full : b1 = 3 ^ (k - 1) * (4 * qa + q4) + (3 * r1 k i + 2) := by
      calc b1 = 3 ^ (k - 1) * (4 * qa) + (3 * (3 ^ (k - 2) * q4 + r1 k i) + 2) := by
                rw [hb1_form, h4div]
        _ = 3 ^ (k - 1) * (4 * qa) + (3 * 3 ^ (k - 2)) * q4 + (3 * r1 k i + 2) := by ring
        _ = 3 ^ (k - 1) * (4 * qa) + 3 ^ (k - 1) * q4 + (3 * r1 k i + 2) := by rw [hpow2]
        _ = 3 ^ (k - 1) * (4 * qa + q4) + (3 * r1 k i + 2) := by ring
    have hlt_r : 3 * r1 k i + 2 < 3 ^ (k - 1) := by have := r1_lt k i; omega
    rw [hb1_full, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_r]
  let j := (b1 % 3 ^ k) / 3 ^ (k - 1)
  have hj_lt : j < 3 := by
    have hlt := Nat.mod_lt b1 (Nat.pow_pos (by decide : 0 < 3) (n := k))
    exact Nat.div_lt_of_lt_mul (by omega)
  have hb1_mod_k : b1 % 3 ^ k = 3 * (r1 k i + j * 3 ^ (k - 2)) + 2 := by
    have hdvd : 3 ^ (k - 1) ∣ 3 ^ k := ⟨3, by omega⟩
    have hdm := (Nat.div_add_mod (b1 % 3 ^ k) (3 ^ (k - 1))).symm
    rw [Nat.mod_mod_of_dvd b1 hdvd, hb1_mod_prev] at hdm
    calc b1 % 3 ^ k = 3 ^ (k - 1) * j + (3 * r1 k i + 2) := hdm
      _ = (3 * 3 ^ (k - 2)) * j + (3 * r1 k i + 2) := by rw [hpow2]
      _ = 3 * (r1 k i + j * 3 ^ (k - 2)) + 2 := by ring
  have hb1_mem : b1 ∈ cycleFreeClass k (r1 k i + j * 3 ^ (k - 2)) :=
    ⟨hb1_ge5, hb1_mod_k, cycleFree_of_compIter hcomp_b1 hcf⟩
  have h4le : (4 : ℝ) ≤ (2 : ℝ) ^ y := by
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ y := Real.rpow_le_rpow_of_exponent_le (by norm_num) hy
  have h2eq0 : (2 : ℝ) ^ (y - 2) * (b0 : ℝ) = (2 : ℝ) ^ y * (a : ℝ) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    dsimp only [b0]; push_cast; norm_num; ring
  have h2α : (2 : ℝ) ^ (Real.log 3 / Real.log 2) = 3 := by
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_div_cancel₀ _ (ne_of_gt hlog2), Real.exp_log (by norm_num)]
  have h2le1 : (2 : ℝ) ^ (y + Real.log 3 / Real.log 2 - 2) * (b1 : ℝ) ≤ (2 : ℝ) ^ y * (a : ℝ) := by
    have hpow_rew : (2 : ℝ) ^ (y + Real.log 3 / Real.log 2 - 2) = (2 : ℝ) ^ y * (3 / 4) := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_add (by norm_num : (0 : ℝ) < 2), h2α]
      norm_num; ring
    have hb1R : (3 : ℝ) * (b1 : ℝ) = 4 * (a : ℝ) - 2 := by
      have : 3 * b1 + 2 = 4 * a := by omega
      have hR : ((3 * b1 + 2 : ℕ) : ℝ) = ((4 * a : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hR; linarith
    rw [hpow_rew]
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ y := by positivity
    nlinarith
  have hsub0 : piStarSet b0 ((2 : ℝ) ^ (y - 2) * (b0 : ℝ)) ⊆ piStarSet a ((2 : ℝ) ^ y * (a : ℝ)) := by
    apply ap_piStarSet_subset_of_compIter hcomp_b0 (le_of_eq h2eq0)
    intro t ht
    have hcases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · dsimp only [compIter_zero, b0]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [compIter_succ, compIter_zero, compStep_even (by dsimp only [b0]; omega),
        show b0 / 2 = 2 * a by dsimp only [b0]; omega]
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [hcomp_b0]; nlinarith [Nat.cast_nonneg (α := ℝ) a]
  have hsub1 : piStarSet b1 ((2 : ℝ) ^ (y + Real.log 3 / Real.log 2 - 2) * (b1 : ℝ)) ⊆
      piStarSet a ((2 : ℝ) ^ y * (a : ℝ)) := by
    apply ap_piStarSet_subset_of_compIter hcomp_b1 h2le1
    intro t ht
    have hcases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · dsimp only [compIter_zero]
      have : (b1 : ℝ) ≤ 4 * (a : ℝ) := by exact_mod_cast (by omega : b1 ≤ 4 * a)
      nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [compIter_succ, compIter_zero, compStep_even hb1_even]
      have : ((b1 / 2 : ℕ) : ℝ) ≤ 4 * (a : ℝ) := by exact_mod_cast (by omega : b1 / 2 ≤ 4 * a)
      nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [hcomp_b1]; nlinarith [Nat.cast_nonneg (α := ℝ) a]
  have hdisj : Disjoint (piStarSet b0 ((2 : ℝ) ^ (y - 2) * (b0 : ℝ)))
      (piStarSet b1 ((2 : ℝ) ^ (y + Real.log 3 / Real.log 2 - 2) * (b1 : ℝ))) := by
    rw [Finset.disjoint_left]
    intro n hn0 hn1
    unfold piStarSet at hn0 hn1
    rcases (Finset.mem_filter.mp hn0).2 with ⟨j0, hj0, _⟩
    rcases (Finset.mem_filter.mp hn1).2 with ⟨j1, hj1, _⟩
    rcases lt_trichotomy j0 j1 with hlt | rfl | hgt
    · have hd : j1 - j0 = 1 ∨ 2 ≤ j1 - j0 := by omega
      have hstep : compIter (j1 - j0) b0 = b1 := by
        rw [← hj0, ← compIter_add, Nat.sub_add_cancel hlt.le, hj1]
      rcases hd with hd1 | hd2
      · rw [hd1, compIter_succ, compIter_zero, compStep_even (by dsimp only [b0]; omega)] at hstep
        dsimp only [b0] at hstep; omega
      · have hsplit : j1 - j0 = (j1 - j0 - 2) + 2 := by omega
        rw [hsplit, compIter_add, hcomp_b0] at hstep
        have hcyc : compIter (j1 - j0) a = a := by
          rw [show j1 - j0 = 2 + (j1 - j0 - 2) by omega, compIter_add, hstep, hcomp_b1]
        exact hcf (j1 - j0) (by omega) hcyc
    · rw [hj0] at hj1; dsimp only [b0] at hj1; omega
    · have hd : j0 - j1 = 1 ∨ 2 ≤ j0 - j1 := by omega
      have hstep : compIter (j0 - j1) b1 = b0 := by
        rw [← hj1, ← compIter_add, Nat.sub_add_cancel hgt.le, hj0]
      rcases hd with hd1 | hd2
      · rw [hd1, compIter_succ, compIter_zero, compStep_even hb1_even] at hstep
        dsimp only [b0] at hstep; omega
      · have hsplit : j0 - j1 = (j0 - j1 - 2) + 2 := by omega
        rw [hsplit, compIter_add, hcomp_b1] at hstep
        have hcyc : compIter (j0 - j1) a = a := by
          rw [show j0 - j1 = 2 + (j0 - j1 - 2) by omega, compIter_add, hstep, hcomp_b0]
        exact hcf (j0 - j1) (by omega) hcyc
  refine ⟨j, hj_lt, ?_⟩
  have hcard_sum :
      piStarNoThree b0 ((2 : ℝ) ^ (y - 2) * (b0 : ℝ)) +
        piStarNoThree b1 ((2 : ℝ) ^ (y + Real.log 3 / Real.log 2 - 2) * (b1 : ℝ)) ≤
      piStarNoThree a ((2 : ℝ) ^ y * (a : ℝ)) := by
    unfold piStarNoThree piStarNoThreeSet
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
    exact Finset.card_le_card
      (Finset.union_subset (Finset.filter_subset_filter _ hsub0) (Finset.filter_subset_filter _ hsub1))
  have h1 := phiKCycleFreeNoThree_le_ap hb0_mem (y - 2)
  have h2 := phiKCycleFreeNoThree_le_ap hb1_mem (y + Real.log 3 / Real.log 2 - 2)
  omega

private theorem phiKCycleFreeNoThree_diff_ineq_D3_ap {k i : ℕ} (hk : 2 ≤ k) (hi : i < 3 ^ (k - 1))
    (hi3 : i % 3 = 2) {y : ℝ} (hy : 2 ≤ y) :
    ∃ j < 3,
      phiKCycleFreeNoThree k (next4 k i) (y - 2) +
        phiKCycleFreeNoThree k (r3 k i + j * 3 ^ (k - 2)) (y + Real.log 3 / Real.log 2 - 1) ≤
        phiKCycleFreeNoThree k i y := by
  have hk1 : 1 ≤ k := by omega
  have hpow1 : 3 * 3 ^ (k - 1) = 3 ^ k := three_mul_pow_sub_one_ap hk1
  have hpow2 : 3 * 3 ^ (k - 2) = 3 ^ (k - 1) := three_mul_pow_sub_two_ap hk
  rcases phiKCycleFreeNoThree_attained_ap hk hi y with ⟨a, ⟨ha5, hamod, hcf⟩, haeq⟩
  rw [← haeq]
  have ha9 : a % 9 = 8 := by
    have h9dvd : 9 ∣ 3 ^ k := ⟨3 ^ (k - 2), by omega⟩
    rw [← Nat.mod_mod_of_dvd a h9dvd, hamod]; omega
  let b0 : ℕ := 4 * a
  let b3 : ℕ := (2 * a - 1) / 3
  have hb3_eq : 3 * b3 = 2 * a - 1 := by dsimp only [b3]; omega
  have hb3_ge5 : 5 ≤ b3 := by omega
  have hb3_odd : b3 % 2 = 1 := by omega
  have hcomp_b0 : compIter 2 b0 = a := by
    dsimp only [b0]
    rw [compIter_succ, compIter_succ, compIter_zero,
      compStep_even (n := 4 * a) (by omega),
      show 4 * a / 2 = 2 * a by omega,
      compStep_even (n := 2 * a) (by omega)]
    omega
  have hcomp_b3 : compIter 1 b3 = a := by
    rw [compIter_succ, compIter_zero, compStep_odd hb3_odd]; omega
  have hb0_mem : b0 ∈ cycleFreeClass k (next4 k i) := by
    refine ⟨by omega, ?_, cycleFree_of_compIter hcomp_b0 hcf⟩
    dsimp only [b0]
    rw [Nat.mul_mod, hamod, ← Nat.mod_eq_of_lt (by omega : 3 * i + 2 < 3 ^ k), ← Nat.mul_mod,
      three_mul_next4_add_two hk1]
  have hb3_mod_prev : b3 % 3 ^ (k - 1) = 3 * r3 k i + 2 := by
    let qa := a / 3 ^ k
    have ha_div : a = 3 ^ k * qa + (3 * i + 2) := by
      simpa [qa, hamod] using (Nat.div_add_mod a (3 ^ k)).symm
    let qi := i / 3
    have hi_eq : i = 3 * qi + 2 := by omega
    have hb3_form : b3 = 3 ^ (k - 1) * (2 * qa) + (3 * (2 * qi + 1) + 2) := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
      have h2a : 2 * a = 3 * (3 ^ (k - 1) * (2 * qa) + (3 * (2 * qi + 1) + 2)) + 1 := by
        calc 2 * a = 2 * (3 ^ k * qa + (3 * (3 * qi + 2) + 2)) := by rw [ha_div, hi_eq]
          _ = 2 * ((3 * 3 ^ (k - 1)) * qa + (3 * (3 * qi + 2) + 2)) := by rw [hpow1]
          _ = 3 * (3 ^ (k - 1) * (2 * qa) + (3 * (2 * qi + 1) + 2)) + 1 := by ring
      omega
    let q2 := (2 * qi + 1) / 3 ^ (k - 2)
    have h2div : 2 * qi + 1 = 3 ^ (k - 2) * q2 + r3 k i := by
      simpa [r3, qi, q2] using (Nat.div_add_mod (2 * qi + 1) (3 ^ (k - 2))).symm
    have hb3_full : b3 = 3 ^ (k - 1) * (2 * qa + q2) + (3 * r3 k i + 2) := by
      calc b3 = 3 ^ (k - 1) * (2 * qa) + (3 * (3 ^ (k - 2) * q2 + r3 k i) + 2) := by
                rw [hb3_form, h2div]
        _ = 3 ^ (k - 1) * (2 * qa) + (3 * 3 ^ (k - 2)) * q2 + (3 * r3 k i + 2) := by ring
        _ = 3 ^ (k - 1) * (2 * qa) + 3 ^ (k - 1) * q2 + (3 * r3 k i + 2) := by rw [hpow2]
        _ = 3 ^ (k - 1) * (2 * qa + q2) + (3 * r3 k i + 2) := by ring
    have hlt_r : 3 * r3 k i + 2 < 3 ^ (k - 1) := by have := r3_lt k i; omega
    rw [hb3_full, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_r]
  let j := (b3 % 3 ^ k) / 3 ^ (k - 1)
  have hj_lt : j < 3 := by
    have hlt := Nat.mod_lt b3 (Nat.pow_pos (by decide : 0 < 3) (n := k))
    exact Nat.div_lt_of_lt_mul (by omega)
  have hb3_mod_k : b3 % 3 ^ k = 3 * (r3 k i + j * 3 ^ (k - 2)) + 2 := by
    have hdvd : 3 ^ (k - 1) ∣ 3 ^ k := ⟨3, by omega⟩
    have hdm := (Nat.div_add_mod (b3 % 3 ^ k) (3 ^ (k - 1))).symm
    rw [Nat.mod_mod_of_dvd b3 hdvd, hb3_mod_prev] at hdm
    calc b3 % 3 ^ k = 3 ^ (k - 1) * j + (3 * r3 k i + 2) := hdm
      _ = (3 * 3 ^ (k - 2)) * j + (3 * r3 k i + 2) := by rw [hpow2]
      _ = 3 * (r3 k i + j * 3 ^ (k - 2)) + 2 := by ring
  have hb3_mem : b3 ∈ cycleFreeClass k (r3 k i + j * 3 ^ (k - 2)) :=
    ⟨hb3_ge5, hb3_mod_k, cycleFree_of_compIter hcomp_b3 hcf⟩
  have h4le : (4 : ℝ) ≤ (2 : ℝ) ^ y := by
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ y := Real.rpow_le_rpow_of_exponent_le (by norm_num) hy
  have h2eq0 : (2 : ℝ) ^ (y - 2) * (b0 : ℝ) = (2 : ℝ) ^ y * (a : ℝ) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    dsimp only [b0]; push_cast; norm_num; ring
  have h2α : (2 : ℝ) ^ (Real.log 3 / Real.log 2) = 3 := by
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_div_cancel₀ _ (ne_of_gt hlog2), Real.exp_log (by norm_num)]
  have h2le3 : (2 : ℝ) ^ (y + Real.log 3 / Real.log 2 - 1) * (b3 : ℝ) ≤ (2 : ℝ) ^ y * (a : ℝ) := by
    have hpow_rew : (2 : ℝ) ^ (y + Real.log 3 / Real.log 2 - 1) = (2 : ℝ) ^ y * (3 / 2) := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_add (by norm_num : (0 : ℝ) < 2), h2α]
      norm_num; ring
    have hb3R : (3 : ℝ) * (b3 : ℝ) = 2 * (a : ℝ) - 1 := by
      have : 3 * b3 + 1 = 2 * a := by omega
      have hR : ((3 * b3 + 1 : ℕ) : ℝ) = ((2 * a : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hR; linarith
    rw [hpow_rew]
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ y := by positivity
    nlinarith
  have hsub0 : piStarSet b0 ((2 : ℝ) ^ (y - 2) * (b0 : ℝ)) ⊆ piStarSet a ((2 : ℝ) ^ y * (a : ℝ)) := by
    apply ap_piStarSet_subset_of_compIter hcomp_b0 (le_of_eq h2eq0)
    intro t ht
    have hcases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · dsimp only [compIter_zero, b0]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [compIter_succ, compIter_zero, compStep_even (by dsimp only [b0]; omega),
        show b0 / 2 = 2 * a by dsimp only [b0]; omega]
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [hcomp_b0]; nlinarith [Nat.cast_nonneg (α := ℝ) a]
  have hsub3 : piStarSet b3 ((2 : ℝ) ^ (y + Real.log 3 / Real.log 2 - 1) * (b3 : ℝ)) ⊆
      piStarSet a ((2 : ℝ) ^ y * (a : ℝ)) := by
    apply ap_piStarSet_subset_of_compIter hcomp_b3 h2le3
    intro t ht
    have hcases : t = 0 ∨ t = 1 := by omega
    rcases hcases with rfl | rfl
    · dsimp only [compIter_zero]
      have : (b3 : ℝ) ≤ 4 * (a : ℝ) := by exact_mod_cast (by omega : b3 ≤ 4 * a)
      nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [hcomp_b3]; nlinarith [Nat.cast_nonneg (α := ℝ) a]
  have hdisj : Disjoint (piStarSet b0 ((2 : ℝ) ^ (y - 2) * (b0 : ℝ)))
      (piStarSet b3 ((2 : ℝ) ^ (y + Real.log 3 / Real.log 2 - 1) * (b3 : ℝ))) := by
    rw [Finset.disjoint_left]
    intro n hn0 hn3
    unfold piStarSet at hn0 hn3
    rcases (Finset.mem_filter.mp hn0).2 with ⟨j0, hj0, _⟩
    rcases (Finset.mem_filter.mp hn3).2 with ⟨j3, hj3, _⟩
    rcases lt_trichotomy j0 j3 with hlt | rfl | hgt
    · have hd : j3 - j0 = 1 ∨ 2 ≤ j3 - j0 := by omega
      have hstep : compIter (j3 - j0) b0 = b3 := by
        rw [← hj0, ← compIter_add, Nat.sub_add_cancel hlt.le, hj3]
      rcases hd with hd1 | hd2
      · rw [hd1, compIter_succ, compIter_zero, compStep_even (by dsimp only [b0]; omega)] at hstep
        dsimp only [b0] at hstep; omega
      · have hsplit : j3 - j0 = (j3 - j0 - 2) + 2 := by omega
        rw [hsplit, compIter_add, hcomp_b0] at hstep
        have hcyc : compIter (j3 - j0 - 1) a = a := by
          rw [show j3 - j0 - 1 = 1 + (j3 - j0 - 2) by omega, compIter_add, hstep, hcomp_b3]
        exact hcf (j3 - j0 - 1) (by omega) hcyc
    · rw [hj0] at hj3; dsimp only [b0] at hj3; omega
    · have hstep : compIter (j0 - j3) b3 = b0 := by
        rw [← hj3, ← compIter_add, Nat.sub_add_cancel hgt.le, hj0]
      have hsplit : j0 - j3 = (j0 - j3 - 1) + 1 := by omega
      rw [hsplit, compIter_add, hcomp_b3] at hstep
      have hcyc : compIter (j0 - j3 + 1) a = a := by
        rw [show j0 - j3 + 1 = 2 + (j0 - j3 - 1) by omega, compIter_add, hstep, hcomp_b0]
      exact hcf (j0 - j3 + 1) (by omega) hcyc
  refine ⟨j, hj_lt, ?_⟩
  have hcard_sum :
      piStarNoThree b0 ((2 : ℝ) ^ (y - 2) * (b0 : ℝ)) +
        piStarNoThree b3 ((2 : ℝ) ^ (y + Real.log 3 / Real.log 2 - 1) * (b3 : ℝ)) ≤
      piStarNoThree a ((2 : ℝ) ^ y * (a : ℝ)) := by
    unfold piStarNoThree piStarNoThreeSet
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
    exact Finset.card_le_card
      (Finset.union_subset (Finset.filter_subset_filter _ hsub0) (Finset.filter_subset_filter _ hsub3))
  have h1 := phiKCycleFreeNoThree_le_ap hb0_mem (y - 2)
  have h2 := phiKCycleFreeNoThree_le_ap hb3_mem (y + Real.log 3 / Real.log 2 - 1)
  omega

private theorem krasikov_lagarias_cycleFreeNoThree_thm21_ap {k : ℕ} (hk : 2 ≤ k)
    {lam C_max : ℝ} (hlam1 : 1 ≤ lam) (hlam2 : lam ≤ 2) (hC_pos : 0 < C_max)
    (c : Fin (3 ^ (k - 1)) → ℝ) (hc_le : ∀ i, c i ≤ C_max)
    (hineq : ∀ i : Fin (3 ^ (k - 1)),
      c i ≤
        lam ^ (-2 : ℝ) * c ⟨next4 k i.val, next4_lt k i.val⟩ +
        (if i.val % 3 = 0 then
          lam ^ (Real.log 3 / Real.log 2 - 2) * liftMin3 hk c ⟨r1 k i.val, r1_lt k i.val⟩
        else 0) +
        (if i.val % 3 = 2 then
          lam ^ (Real.log 3 / Real.log 2 - 1) * liftMin3 hk c ⟨r3 k i.val, r3_lt k i.val⟩
        else 0)) :
    ∀ (i : Fin (3 ^ (k - 1))) (y : ℝ), 0 ≤ y →
      (1 / (4 * C_max)) * c i * lam ^ y ≤ (phiKCycleFreeNoThree k i.val y : ℝ) := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
  have hpow2 : 3 * 3 ^ (k - 2) = 3 ^ (k - 1) := three_mul_pow_sub_two_ap hk
  let Δ : ℝ := 1 / (4 * C_max)
  have hΔ_pos : 0 < Δ := by positivity
  have hobs : ∀ (i' : Fin (3 ^ (k - 1))) (y' : ℝ), 0 ≤ y' →
      (phiKCycleFreeNoThree k i'.val y' : ℝ) < Δ * c i' * lam ^ y' → 2 < y' := by
    intro i' y' hy' hlt
    by_contra hle2
    push Not at hle2
    have hlam_y : lam ^ y' ≤ 4 := by
      calc lam ^ y' ≤ lam ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hlam1 hle2
        _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow hlam_pos.le hlam2 (by norm_num)
        _ = 4 := by norm_num
    have hbound : Δ * c i' * lam ^ y' ≤ 1 := by
      have h1 : Δ * c i' ≤ 1 / 4 := by
        dsimp only [Δ]; rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [hc_le i']
      have hlam_nn : 0 ≤ lam ^ y' := Real.rpow_nonneg hlam_pos.le y'
      calc Δ * c i' * lam ^ y' ≤ (1 / 4) * lam ^ y' := mul_le_mul_of_nonneg_right h1 hlam_nn
        _ ≤ (1 / 4) * 4 := by linarith
        _ = 1 := by norm_num
    have hphi1 : (1 : ℝ) ≤ (phiKCycleFreeNoThree k i'.val y' : ℝ) := by
      exact_mod_cast phiKCycleFreeNoThree_pos_ap hk i'.isLt hy'
    linarith
  have hα_gt1 : (1 : ℝ) < Real.log 3 / Real.log 2 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [one_lt_div hlog2]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  suffices hstrong : ∀ N : ℕ, ∀ (i : Fin (3 ^ (k - 1))) (y : ℝ), 0 ≤ y →
      phiKCycleFreeNoThree k i.val y = N → Δ * c i * lam ^ y ≤ (phiKCycleFreeNoThree k i.val y : ℝ) by
    intro i y hy
    exact hstrong (phiKCycleFreeNoThree k i.val y) i y hy rfl
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    have hno_branch : ∀ (i' : Fin (3 ^ (k - 1))) (y' : ℝ), 0 ≤ y' →
        phiKCycleFreeNoThree k i'.val y' ≤ N → (i'.val % 3 = 0 ∨ i'.val % 3 = 2) →
        ¬ ((phiKCycleFreeNoThree k i'.val y' : ℝ) < Δ * c i' * lam ^ y') := by
      intro i' y' hy' hleN hmod hlt
      have hy2 : 2 < y' := hobs i' y' hy' hlt
      rcases hmod with hm0 | hm2
      · rcases phiKCycleFreeNoThree_diff_ineq_D1_ap hk i'.isLt hm0 hy2.le with ⟨j, hj, hD1⟩
        have hj2 : j * 3 ^ (k - 2) ≤ 2 * 3 ^ (k - 2) := Nat.mul_le_mul_right _ (by omega)
        let i0 : Fin (3 ^ (k - 1)) := ⟨next4 k i'.val, next4_lt k i'.val⟩
        let i1 : Fin (3 ^ (k - 1)) := ⟨r1 k i'.val + j * 3 ^ (k - 2), by have := r1_lt k i'.val; omega⟩
        have hpos0 : 1 ≤ phiKCycleFreeNoThree k i0.val (y' - 2) :=
          phiKCycleFreeNoThree_pos_ap hk i0.isLt (by linarith)
        have hpos1 : 1 ≤ phiKCycleFreeNoThree k i1.val (y' + Real.log 3 / Real.log 2 - 2) :=
          phiKCycleFreeNoThree_pos_ap hk i1.isLt (by linarith)
        have hD1' : phiKCycleFreeNoThree k i0.val (y' - 2) +
            phiKCycleFreeNoThree k i1.val (y' + Real.log 3 / Real.log 2 - 2) ≤
            phiKCycleFreeNoThree k i'.val y' := hD1
        have hih0 := ih (phiKCycleFreeNoThree k i0.val (y' - 2)) (by omega) i0 (y' - 2) (by linarith) rfl
        have hih1 := ih (phiKCycleFreeNoThree k i1.val (y' + Real.log 3 / Real.log 2 - 2)) (by omega)
          i1 (y' + Real.log 3 / Real.log 2 - 2) (by linarith) rfl
        have hlift_le : liftMin3 hk c ⟨r1 k i'.val, r1_lt k i'.val⟩ ≤ c i1 :=
          liftMin3_le hk c ⟨r1 k i'.val, r1_lt k i'.val⟩ ⟨j, hj⟩
        have hD1R : (phiKCycleFreeNoThree k i0.val (y' - 2) : ℝ) +
            (phiKCycleFreeNoThree k i1.val (y' + Real.log 3 / Real.log 2 - 2) : ℝ) ≤
            (phiKCycleFreeNoThree k i'.val y' : ℝ) := by exact_mod_cast hD1
        have hpow_m2 : lam ^ (y' - 2) = lam ^ (-2 : ℝ) * lam ^ y' := by
          rw [← Real.rpow_add hlam_pos]; congr 1; ring
        have hpow_a2 : lam ^ (y' + Real.log 3 / Real.log 2 - 2) =
            lam ^ (Real.log 3 / Real.log 2 - 2) * lam ^ y' := by
          rw [← Real.rpow_add hlam_pos]; congr 1; ring
        have hi_ineq := hineq i'
        simp only [hm0, ↓reduceIte, show ¬ (0 = 2) by decide, add_zero] at hi_ineq
        have hcomb : Δ * c i' * lam ^ y' ≤
            Δ * c i0 * lam ^ (y' - 2) + Δ * c i1 * lam ^ (y' + Real.log 3 / Real.log 2 - 2) := by
          rw [hpow_m2, hpow_a2]
          have hlam_a2_nn : 0 ≤ lam ^ (Real.log 3 / Real.log 2 - 2) := Real.rpow_nonneg hlam_pos.le _
          have hlam_y_nn : 0 ≤ lam ^ y' := Real.rpow_nonneg hlam_pos.le _
          have hstep1 : Δ * c i' ≤
              Δ * (lam ^ (-2 : ℝ) * c i0 + lam ^ (Real.log 3 / Real.log 2 - 2) * c i1) := by
            apply mul_le_mul_of_nonneg_left _ hΔ_pos.le
            have hstep_lift := mul_le_mul_of_nonneg_left hlift_le hlam_a2_nn
            linarith
          have hstep2 := mul_le_mul_of_nonneg_right hstep1 hlam_y_nn
          linarith
        linarith
      · rcases phiKCycleFreeNoThree_diff_ineq_D3_ap hk i'.isLt hm2 hy2.le with ⟨j, hj, hD3⟩
        have hj2 : j * 3 ^ (k - 2) ≤ 2 * 3 ^ (k - 2) := Nat.mul_le_mul_right _ (by omega)
        let i0 : Fin (3 ^ (k - 1)) := ⟨next4 k i'.val, next4_lt k i'.val⟩
        let i3 : Fin (3 ^ (k - 1)) := ⟨r3 k i'.val + j * 3 ^ (k - 2), by have := r3_lt k i'.val; omega⟩
        have hpos0 : 1 ≤ phiKCycleFreeNoThree k i0.val (y' - 2) :=
          phiKCycleFreeNoThree_pos_ap hk i0.isLt (by linarith)
        have hpos3 : 1 ≤ phiKCycleFreeNoThree k i3.val (y' + Real.log 3 / Real.log 2 - 1) :=
          phiKCycleFreeNoThree_pos_ap hk i3.isLt (by linarith)
        have hD3' : phiKCycleFreeNoThree k i0.val (y' - 2) +
            phiKCycleFreeNoThree k i3.val (y' + Real.log 3 / Real.log 2 - 1) ≤
            phiKCycleFreeNoThree k i'.val y' := hD3
        have hih0 := ih (phiKCycleFreeNoThree k i0.val (y' - 2)) (by omega) i0 (y' - 2) (by linarith) rfl
        have hih3 := ih (phiKCycleFreeNoThree k i3.val (y' + Real.log 3 / Real.log 2 - 1)) (by omega)
          i3 (y' + Real.log 3 / Real.log 2 - 1) (by linarith) rfl
        have hlift_le : liftMin3 hk c ⟨r3 k i'.val, r3_lt k i'.val⟩ ≤ c i3 :=
          liftMin3_le hk c ⟨r3 k i'.val, r3_lt k i'.val⟩ ⟨j, hj⟩
        have hD3R : (phiKCycleFreeNoThree k i0.val (y' - 2) : ℝ) +
            (phiKCycleFreeNoThree k i3.val (y' + Real.log 3 / Real.log 2 - 1) : ℝ) ≤
            (phiKCycleFreeNoThree k i'.val y' : ℝ) := by exact_mod_cast hD3
        have hpow_m2 : lam ^ (y' - 2) = lam ^ (-2 : ℝ) * lam ^ y' := by
          rw [← Real.rpow_add hlam_pos]; congr 1; ring
        have hpow_a1 : lam ^ (y' + Real.log 3 / Real.log 2 - 1) =
            lam ^ (Real.log 3 / Real.log 2 - 1) * lam ^ y' := by
          rw [← Real.rpow_add hlam_pos]; congr 1; ring
        have hi_ineq := hineq i'
        simp only [hm2, ↓reduceIte, show ¬ (2 = 0) by decide, add_zero] at hi_ineq
        have hcomb : Δ * c i' * lam ^ y' ≤
            Δ * c i0 * lam ^ (y' - 2) + Δ * c i3 * lam ^ (y' + Real.log 3 / Real.log 2 - 1) := by
          rw [hpow_m2, hpow_a1]
          have hlam_a1_nn : 0 ≤ lam ^ (Real.log 3 / Real.log 2 - 1) := Real.rpow_nonneg hlam_pos.le _
          have hlam_y_nn : 0 ≤ lam ^ y' := Real.rpow_nonneg hlam_pos.le _
          have hstep1 : Δ * c i' ≤
              Δ * (lam ^ (-2 : ℝ) * c i0 + lam ^ (Real.log 3 / Real.log 2 - 1) * c i3) := by
            apply mul_le_mul_of_nonneg_left _ hΔ_pos.le
            have hstep_lift := mul_le_mul_of_nonneg_left hlift_le hlam_a1_nn
            linarith
          have hstep2 := mul_le_mul_of_nonneg_right hstep1 hlam_y_nn
          linarith
        linarith
    intro i y hy hN
    by_contra hlt
    push Not at hlt
    have hmod : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
    rcases hmod with hm0 | hm1 | hm2
    · exact hno_branch i y hy (le_of_eq hN) (Or.inl hm0) hlt
    · have hy2 : 2 < y := hobs i y hy hlt
      let i1 : Fin (3 ^ (k - 1)) := ⟨next4 k i.val, next4_lt k i.val⟩
      have hD2 : phiKCycleFreeNoThree k i1.val (y - 2) ≤ phiKCycleFreeNoThree k i.val y :=
        phiKCycleFreeNoThree_diff_ineq_D2_ap hk i.isLt hy2.le
      have hD2R : (phiKCycleFreeNoThree k i1.val (y - 2) : ℝ) ≤ (phiKCycleFreeNoThree k i.val y : ℝ) := by
        exact_mod_cast hD2
      have hi_ineq := hineq i
      simp only [hm1, show ¬ (1 = 0) by decide, show ¬ (1 = 2) by decide, ↓reduceIte, add_zero] at hi_ineq
      have hpow_m2 : lam ^ (y - 2) = lam ^ (-2 : ℝ) * lam ^ y := by
        rw [← Real.rpow_add hlam_pos]; congr 1; ring
      have hlam_y_nn : 0 ≤ lam ^ y := Real.rpow_nonneg hlam_pos.le y
      have hstep : Δ * c i * lam ^ y ≤ Δ * c i1 * lam ^ (y - 2) := by
        rw [hpow_m2]
        have h1 := mul_le_mul_of_nonneg_left hi_ineq hΔ_pos.le
        have h2 := mul_le_mul_of_nonneg_right h1 hlam_y_nn
        linarith
      have hi1_mod : i1.val % 3 = 0 := next4_mod_three_of_mod_three_eq_one hk hm1
      exact hno_branch i1 (y - 2) (by linarith) (by omega) (Or.inl hi1_mod)
        (lt_of_le_of_lt hD2R (lt_of_lt_of_le hlt hstep))
    · exact hno_branch i y hy (le_of_eq hN) (Or.inr hm2) hlt

private theorem ap_cert_param_rpow_bounds (cert : KrasikovCert)
    (hparams : cert.checkParams = true) :
    2 ≤ cert.k ∧ 0 < cert.q_lam ∧ cert.q_lam < cert.p_lam ∧ cert.p_lam ≤ 2 * cert.q_lam ∧
    0 < cert.q_a ∧ cert.q_a < cert.p_a ∧ cert.p_a < 2 * cert.q_a ∧ 2 ^ cert.p_a ≤ 3 ^ cert.q_a ∧
    0 < cert.g_den ∧ 0 < cert.W_lhs ∧ 1 ≤ cert.c_min ∧ cert.c_min ≤ cert.c_max ∧
    (2 : ℝ) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) ≤ (cert.p_lam : ℝ) / (cert.q_lam : ℝ) ∧
    (cert.W_4 : ℝ) / (cert.W_lhs : ℝ) ≤ ((cert.p_lam : ℝ) / (cert.q_lam : ℝ)) ^ (-2 : ℝ) ∧
    (cert.W_34 : ℝ) / (cert.W_lhs : ℝ) ≤
      ((cert.p_lam : ℝ) / (cert.q_lam : ℝ)) ^ (-(((2 * cert.q_a - cert.p_a : ℕ) : ℝ) / (cert.q_a : ℝ))) ∧
    (cert.W_32 : ℝ) / (cert.W_lhs : ℝ) ≤
      ((cert.p_lam : ℝ) / (cert.q_lam : ℝ)) ^ (((cert.p_a - cert.q_a : ℕ) : ℝ) / (cert.q_a : ℝ)) := by
  unfold KrasikovCert.checkParams at hparams
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hparams
  rcases hparams with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk, hq_lam⟩, hlam_gt⟩, hlam_le2⟩, hq_a⟩, hqp_a⟩, hp2q_a⟩, h23⟩,
      hg_den⟩, hW_lhs⟩, hc_min⟩, hc_minmax⟩, hγ_pow⟩, hW4_pow⟩, hW34_pow⟩, hW32_pow⟩
  have hql_pos : (0 : ℝ) < (cert.q_lam : ℝ) := Nat.cast_pos.mpr hq_lam
  have hpl_pos : (0 : ℝ) < (cert.p_lam : ℝ) := Nat.cast_pos.mpr (lt_trans hq_lam hlam_gt)
  have hqa_pos : (0 : ℝ) < (cert.q_a : ℝ) := Nat.cast_pos.mpr hq_a
  have hgd_pos : (0 : ℝ) < (cert.g_den : ℝ) := Nat.cast_pos.mpr hg_den
  have hWl_pos : (0 : ℝ) < (cert.W_lhs : ℝ) := Nat.cast_pos.mpr hW_lhs
  let lam : ℝ := (cert.p_lam : ℝ) / (cert.q_lam : ℝ)
  have hlam_pos : 0 < lam := div_pos hpl_pos hql_pos
  have hγ_bound : (2 : ℝ) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) ≤ lam := by
    have hpow : ((2 : ℝ) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ))) ^ cert.g_den ≤ lam ^ cert.g_den := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
        div_mul_cancel₀ _ (ne_of_gt hgd_pos), Real.rpow_natCast]
      dsimp only [lam]
      rw [div_pow, le_div_iff₀ (pow_pos hql_pos _)]
      exact_mod_cast hγ_pow
    have hle := Real.rpow_le_rpow (by positivity) hpow (by positivity : (0 : ℝ) ≤ 1 / (cert.g_den : ℝ))
    rw [← Real.rpow_natCast _ cert.g_den, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (ne_of_gt hgd_pos), Real.rpow_one,
      ← Real.rpow_natCast lam cert.g_den, ← Real.rpow_mul hlam_pos.le,
      mul_one_div_cancel (ne_of_gt hgd_pos), Real.rpow_one] at hle
    exact hle
  have hW4_bound : (cert.W_4 : ℝ) / (cert.W_lhs : ℝ) ≤ lam ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hlam_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    dsimp only [lam]
    rw [div_pow, inv_div, div_le_div_iff₀ hWl_pos (pow_pos hpl_pos 2), mul_comm ((cert.q_lam : ℝ) ^ 2)]
    exact_mod_cast hW4_pow
  have hW34_bound : (cert.W_34 : ℝ) / (cert.W_lhs : ℝ) ≤
      lam ^ (-(((2 * cert.q_a - cert.p_a : ℕ) : ℝ) / (cert.q_a : ℝ))) := by
    have hpow : ((cert.W_34 : ℝ) / (cert.W_lhs : ℝ)) ^ cert.q_a ≤
        (lam ^ (-(((2 * cert.q_a - cert.p_a : ℕ) : ℝ) / (cert.q_a : ℝ)))) ^ cert.q_a := by
      rw [div_pow, ← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul hlam_pos.le,
        show -(((2 * cert.q_a - cert.p_a : ℕ) : ℝ) / (cert.q_a : ℝ)) * (cert.q_a : ℝ) =
          -((2 * cert.q_a - cert.p_a : ℕ) : ℝ) by field_simp [ne_of_gt hqa_pos],
        Real.rpow_neg hlam_pos.le, Real.rpow_natCast]
      dsimp only [lam]
      rw [div_pow, inv_div, div_le_div_iff₀ (pow_pos hWl_pos _) (pow_pos hpl_pos _)]
      rw [mul_comm ((cert.q_lam : ℝ) ^ _)]
      exact_mod_cast hW34_pow
    have hle := Real.rpow_le_rpow (by positivity) hpow (by positivity : (0 : ℝ) ≤ 1 / (cert.q_a : ℝ))
    rw [← Real.rpow_natCast _ cert.q_a, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (ne_of_gt hqa_pos), Real.rpow_one,
      ← Real.rpow_natCast (lam ^ _) cert.q_a, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (ne_of_gt hqa_pos), Real.rpow_one] at hle
    exact hle
  have hW32_bound : (cert.W_32 : ℝ) / (cert.W_lhs : ℝ) ≤
      lam ^ (((cert.p_a - cert.q_a : ℕ) : ℝ) / (cert.q_a : ℝ)) := by
    have hpow : ((cert.W_32 : ℝ) / (cert.W_lhs : ℝ)) ^ cert.q_a ≤
        (lam ^ (((cert.p_a - cert.q_a : ℕ) : ℝ) / (cert.q_a : ℝ))) ^ cert.q_a := by
      rw [div_pow, ← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul hlam_pos.le,
        div_mul_cancel₀ _ (ne_of_gt hqa_pos), Real.rpow_natCast]
      dsimp only [lam]
      rw [div_pow, div_le_div_iff₀ (pow_pos hWl_pos _) (pow_pos hql_pos _)]
      rw [mul_comm ((cert.p_lam : ℝ) ^ _)]
      exact_mod_cast hW32_pow
    have hle := Real.rpow_le_rpow (by positivity) hpow (by positivity : (0 : ℝ) ≤ 1 / (cert.q_a : ℝ))
    rw [← Real.rpow_natCast _ cert.q_a, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (ne_of_gt hqa_pos), Real.rpow_one,
      ← Real.rpow_natCast (lam ^ _) cert.q_a, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (ne_of_gt hqa_pos), Real.rpow_one] at hle
    exact hle
  exact ⟨hk, hq_lam, hlam_gt, hlam_le2, hq_a, hqp_a, hp2q_a, h23, hg_den, hW_lhs,
    hc_min, hc_minmax, hγ_bound, hW4_bound, hW34_bound, hW32_bound⟩

private theorem ap_cert_checkIdx_extract (cert : KrasikovCert)
    (hk : 2 ≤ cert.k) (hc_min : 1 ≤ cert.c_min)
    (hidx : ∀ i < 3 ^ (cert.k - 1), checkIdx cert i = true) :
    (∃ t0 t1 t2, cert.cTree = TriTree.node t0 t1 t2) ∧
    (∀ i : Fin (3 ^ (cert.k - 1)),
      cert.c_min ≤ TriTree.get (cert.k - 1) cert.cTree i.val ∧
      TriTree.get (cert.k - 1) cert.cTree i.val ≤ cert.c_max ∧
      TriTree.get (cert.k - 1) cert.cTree i.val * cert.W_lhs + 1 ≤
        TriTree.get (cert.k - 1) cert.cTree (next4 cert.k i.val) * cert.W_4 +
        (if i.val % 3 = 0 then
          TriTree.min3 (cert.k - 1) cert.cTree (r1 cert.k i.val) * cert.W_34
        else 0) +
        (if i.val % 3 = 2 then
          TriTree.min3 (cert.k - 1) cert.cTree (r3 cert.k i.val) * cert.W_32
        else 0)) := by
  have h3k1_pos : 0 < 3 ^ (cert.k - 1) := Nat.pow_pos (by decide)
  have hnode : ∃ t0 t1 t2, cert.cTree = TriTree.node t0 t1 t2 := by
    have h0 := hidx 0 h3k1_pos
    dsimp only [checkIdx] at h0
    cases htree : cert.cTree with
    | leaf v =>
      have hd_eq : cert.k - 1 = (cert.k - 2) + 1 := by omega
      rw [htree, hd_eq, TriTree.get_succ_leaf] at h0
      have hble : Nat.ble cert.c_min 0 = false := by
        cases hb : Nat.ble cert.c_min 0 with
        | true => have := Nat.ble_eq.mp hb; omega
        | false => rfl
      rw [hble] at h0; cases h0
    | node t0 t1 t2 => exact ⟨t0, t1, t2, rfl⟩
  refine ⟨hnode, fun i => ?_⟩
  have hi := hidx i.val i.isLt
  dsimp only [checkIdx] at hi
  cases hlo : Nat.ble cert.c_min (TriTree.get (cert.k - 1) cert.cTree i.val) with
  | false => rw [hlo] at hi; cases hi
  | true =>
    cases hhi : Nat.ble (TriTree.get (cert.k - 1) cert.cTree i.val) cert.c_max with
    | false => rw [hlo, hhi] at hi; cases hi
    | true =>
      rw [hlo, hhi] at hi
      have hc1 : cert.c_min ≤ TriTree.get (cert.k - 1) cert.cTree i.val := Nat.ble_eq.mp hlo
      have hc2 : TriTree.get (cert.k - 1) cert.cTree i.val ≤ cert.c_max := Nat.ble_eq.mp hhi
      have hlt : TriTree.get (cert.k - 1) cert.cTree i.val * cert.W_lhs <
          (match i.val % 3 with
          | 0 => TriTree.get (cert.k - 1) cert.cTree (next4 cert.k i.val) * cert.W_4 +
                 TriTree.min3 (cert.k - 1) cert.cTree (r1 cert.k i.val) * cert.W_34
          | 2 => TriTree.get (cert.k - 1) cert.cTree (next4 cert.k i.val) * cert.W_4 +
                 TriTree.min3 (cert.k - 1) cert.cTree (r3 cert.k i.val) * cert.W_32
          | _ => TriTree.get (cert.k - 1) cert.cTree (next4 cert.k i.val) * cert.W_4) :=
        Nat.blt_eq.mp hi
      refine ⟨hc1, hc2, ?_⟩
      have hmod : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
      rcases hmod with hm | hm | hm
      · rw [hm] at hlt
        simp only [hm, ↓reduceIte, show ¬ (0 = 2) by decide, add_zero]
        exact Nat.succ_le_of_lt hlt
      · rw [hm] at hlt
        simp only [hm, ↓reduceIte, show ¬ (1 = 0) by decide, show ¬ (1 = 2) by decide, add_zero]
        exact Nat.succ_le_of_lt hlt
      · rw [hm] at hlt
        simp only [hm, ↓reduceIte, show ¬ (2 = 0) by decide, add_zero]
        exact Nat.succ_le_of_lt hlt

private theorem piStarNoThree_lower_bound_cycleFree_of_cert_forall_ap (cert : KrasikovCert)
    (hparams : cert.checkParams = true)
    (hidx : ∀ i < 3 ^ (cert.k - 1), checkIdx cert i = true) :
    ∀ (i : ℕ) (_ : i < 3 ^ (cert.k - 1)) (a : ℕ),
      5 ≤ a → a % 3 ^ cert.k = 3 * i + 2 → CycleFree a →
      ∀ X : ℝ, (a : ℝ) ≤ X →
        (cert.c_min : ℝ) / (4 * (cert.c_max : ℝ)) *
          (X / (a : ℝ)) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) ≤
          (piStarNoThree a X : ℝ) := by
  rcases ap_cert_param_rpow_bounds cert hparams with
    ⟨hk, hq_lam, hlam_gt, hlam_le2, hq_a, hqp_a, hp2q_a, h23, hg_den, hW_lhs,
      hc_min, hc_minmax, hγ_bound, hW4_bound, hW34_bound, hW32_bound⟩
  rcases ap_cert_checkIdx_extract cert hk hc_min hidx with ⟨⟨t0, t1, t2, htree⟩, hall⟩
  have hWl_pos : (0 : ℝ) < (cert.W_lhs : ℝ) := Nat.cast_pos.mpr hW_lhs
  have hC_pos : (0 : ℝ) < (cert.c_max : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqa_pos : (0 : ℝ) < (cert.q_a : ℝ) := Nat.cast_pos.mpr hq_a
  let lam : ℝ := (cert.p_lam : ℝ) / (cert.q_lam : ℝ)
  have hlam1 : (1 : ℝ) < lam := by
    dsimp only [lam]; rw [one_lt_div (Nat.cast_pos.mpr hq_lam)]; exact_mod_cast hlam_gt
  have hlam2 : lam ≤ 2 := by
    dsimp only [lam]; rw [div_le_iff₀ (Nat.cast_pos.mpr hq_lam)]; exact_mod_cast hlam_le2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpa_le_α : (cert.p_a : ℝ) / (cert.q_a : ℝ) ≤ Real.log 3 / Real.log 2 := by
    have h23R : (2 : ℝ) ^ cert.p_a ≤ (3 : ℝ) ^ cert.q_a := by exact_mod_cast h23
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ cert.p_a) h23R
    rw [Real.log_pow, Real.log_pow] at hlog
    rw [div_le_div_iff₀ hqa_pos hlog2_pos]
    linarith
  have hW34_α : (cert.W_34 : ℝ) / (cert.W_lhs : ℝ) ≤ lam ^ (Real.log 3 / Real.log 2 - 2) := by
    refine le_trans hW34_bound (Real.rpow_le_rpow_of_exponent_le hlam1.le ?_)
    have hsub : ((2 * cert.q_a - cert.p_a : ℕ) : ℝ) = 2 * (cert.q_a : ℝ) - (cert.p_a : ℝ) := by
      rw [Nat.cast_sub hp2q_a.le]; push_cast; ring
    rw [hsub, sub_div, mul_div_cancel_right₀ _ (ne_of_gt hqa_pos)]
    linarith
  have hW32_α : (cert.W_32 : ℝ) / (cert.W_lhs : ℝ) ≤ lam ^ (Real.log 3 / Real.log 2 - 1) := by
    refine le_trans hW32_bound (Real.rpow_le_rpow_of_exponent_le hlam1.le ?_)
    have hsub : ((cert.p_a - cert.q_a : ℕ) : ℝ) = (cert.p_a : ℝ) - (cert.q_a : ℝ) := by
      rw [Nat.cast_sub hqp_a.le]
    rw [hsub, sub_div, div_self (ne_of_gt hqa_pos)]
    linarith
  let cR (i : Fin (3 ^ (cert.k - 1))) : ℝ := (TriTree.get (cert.k - 1) cert.cTree i.val : ℝ)
  have hmin3_eq : ∀ r : Fin (3 ^ (cert.k - 2)),
      (TriTree.min3 (cert.k - 1) cert.cTree r.val : ℝ) = liftMin3 hk cR r := by
    intro r
    have hd_eq : cert.k - 1 = (cert.k - 2) + 1 := by omega
    have hnat : TriTree.min3 (cert.k - 1) cert.cTree r.val =
        min (TriTree.get (cert.k - 1) cert.cTree r.val)
          (min (TriTree.get (cert.k - 1) cert.cTree (r.val + 3 ^ (cert.k - 2)))
               (TriTree.get (cert.k - 1) cert.cTree (r.val + 2 * 3 ^ (cert.k - 2)))) := by
      rw [htree, hd_eq]
      exact TriTree.min3_eq_min_get (cert.k - 2) t0 t1 t2 r.isLt
    rw [hnat]; unfold liftMin3; dsimp only [cR]; simp only [Nat.cast_min]
  have hineq : ∀ i : Fin (3 ^ (cert.k - 1)),
      cR i ≤
        lam ^ (-2 : ℝ) * cR ⟨next4 cert.k i.val, next4_lt cert.k i.val⟩ +
        (if i.val % 3 = 0 then
          lam ^ (Real.log 3 / Real.log 2 - 2) * liftMin3 hk cR ⟨r1 cert.k i.val, r1_lt cert.k i.val⟩
        else 0) +
        (if i.val % 3 = 2 then
          lam ^ (Real.log 3 / Real.log 2 - 1) * liftMin3 hk cR ⟨r3 cert.k i.val, r3_lt cert.k i.val⟩
        else 0) := by
    intro i
    have hnat := (hall i).2.2
    have hR0 : ((TriTree.get (cert.k - 1) cert.cTree i.val * cert.W_lhs + 1 : ℕ) : ℝ) ≤
        ((TriTree.get (cert.k - 1) cert.cTree (next4 cert.k i.val) * cert.W_4 +
          (if i.val % 3 = 0 then TriTree.min3 (cert.k - 1) cert.cTree (r1 cert.k i.val) * cert.W_34 else 0) +
          (if i.val % 3 = 2 then TriTree.min3 (cert.k - 1) cert.cTree (r3 cert.k i.val) * cert.W_32 else 0) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    push_cast at hR0
    have h1 := hmin3_eq ⟨r1 cert.k i.val, r1_lt cert.k i.val⟩
    have h3 := hmin3_eq ⟨r3 cert.k i.val, r3_lt cert.k i.val⟩
    have hR : cR i * (cert.W_lhs : ℝ) ≤
        cR ⟨next4 cert.k i.val, next4_lt cert.k i.val⟩ * (cert.W_4 : ℝ) +
        (if i.val % 3 = 0 then liftMin3 hk cR ⟨r1 cert.k i.val, r1_lt cert.k i.val⟩ * (cert.W_34 : ℝ) else 0) +
        (if i.val % 3 = 2 then liftMin3 hk cR ⟨r3 cert.k i.val, r3_lt cert.k i.val⟩ * (cert.W_32 : ℝ) else 0) := by
      dsimp only [cR]
      split_ifs at hR0 ⊢
      · omega
      · rw [← h1]; linarith
      · rw [← h3]; linarith
      · linarith
    have hdiv := div_le_div_of_nonneg_right hR hWl_pos.le
    rw [mul_div_cancel_right₀ _ (ne_of_gt hWl_pos), add_div, add_div] at hdiv
    have ht1 : cR ⟨next4 cert.k i.val, next4_lt cert.k i.val⟩ * (cert.W_4 : ℝ) / (cert.W_lhs : ℝ) ≤
        lam ^ (-2 : ℝ) * cR ⟨next4 cert.k i.val, next4_lt cert.k i.val⟩ := by
      rw [mul_div_assoc, mul_comm]
      exact mul_le_mul_of_nonneg_right hW4_bound (Nat.cast_nonneg _)
    have ht2 : (if i.val % 3 = 0 then liftMin3 hk cR ⟨r1 cert.k i.val, r1_lt cert.k i.val⟩ * (cert.W_34 : ℝ) else 0) /
        (cert.W_lhs : ℝ) ≤
        (if i.val % 3 = 0 then lam ^ (Real.log 3 / Real.log 2 - 2) * liftMin3 hk cR ⟨r1 cert.k i.val, r1_lt cert.k i.val⟩ else 0) := by
      split_ifs
      · rw [mul_div_assoc, mul_comm]
        exact mul_le_mul_of_nonneg_right hW34_α (liftMin3_nonneg hk (fun _ => Nat.cast_nonneg _) _)
      · rw [zero_div]
    have ht3 : (if i.val % 3 = 2 then liftMin3 hk cR ⟨r3 cert.k i.val, r3_lt cert.k i.val⟩ * (cert.W_32 : ℝ) else 0) /
        (cert.W_lhs : ℝ) ≤
        (if i.val % 3 = 2 then lam ^ (Real.log 3 / Real.log 2 - 1) * liftMin3 hk cR ⟨r3 cert.k i.val, r3_lt cert.k i.val⟩ else 0) := by
      split_ifs
      · rw [mul_div_assoc, mul_comm]
        exact mul_le_mul_of_nonneg_right hW32_α (liftMin3_nonneg hk (fun _ => Nat.cast_nonneg _) _)
      · rw [zero_div]
    linarith
  have hthm21 := krasikov_lagarias_cycleFreeNoThree_thm21_ap hk hlam1.le hlam2 hC_pos cR
    (fun i => Nat.cast_le.mpr (hall i).2.1) hineq
  intro i hi a ha5 hamod hcf X haX
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio_ge1 : (1 : ℝ) ≤ X / (a : ℝ) := (one_le_div ha_pos).mpr haX
  let y : ℝ := Real.log (X / (a : ℝ)) / Real.log 2
  have hy_nn : 0 ≤ y := div_nonneg (Real.log_nonneg hratio_ge1) hlog2_pos.le
  have h2y : (2 : ℝ) ^ y * (a : ℝ) = X := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_div_cancel₀ _ (ne_of_gt hlog2_pos), Real.exp_log (lt_of_lt_of_le zero_lt_one hratio_ge1),
      div_mul_cancel₀ _ (ne_of_gt ha_pos)]
  have hγ_le_lam : (cert.g_num : ℝ) / (cert.g_den : ℝ) ≤ Real.log lam / Real.log 2 := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hγ_bound
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h1
    exact (le_div_iff₀ hlog2_pos).mpr h1
  have hpow_le : (X / (a : ℝ)) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) ≤ lam ^ y := by
    have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam1
    have hXa_pos : 0 < X / (a : ℝ) := lt_of_lt_of_le zero_lt_one hratio_ge1
    have hlam_y_eq : lam ^ y = (X / (a : ℝ)) ^ (Real.log lam / Real.log 2) := by
      rw [Real.rpow_def_of_pos hlam_pos, Real.rpow_def_of_pos hXa_pos]
      dsimp only [y]; congr 1; ring
    rw [hlam_y_eq]
    exact Real.rpow_le_rpow_of_exponent_le hratio_ge1 hγ_le_lam
  have hphi_le : (phiKCycleFreeNoThree cert.k i y : ℝ) ≤ (piStarNoThree a X : ℝ) := by
    have hnat := phiKCycleFreeNoThree_le_ap (k := cert.k) (i := i) ⟨ha5, hamod, hcf⟩ y
    rw [h2y] at hnat
    exact_mod_cast hnat
  have hphi_lb := hthm21 ⟨i, hi⟩ y hy_nn
  have hc_ge : (cert.c_min : ℝ) ≤ cR ⟨i, hi⟩ := Nat.cast_le.mpr (hall ⟨i, hi⟩).1
  have hfac_le : (cert.c_min : ℝ) / (4 * (cert.c_max : ℝ)) ≤
      (1 : ℝ) / (4 * (cert.c_max : ℝ)) * cR ⟨i, hi⟩ := by
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hc_ge (by positivity)
  have hrpow_nn : 0 ≤ (X / (a : ℝ)) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) := by positivity
  have h1 := mul_le_mul_of_nonneg_right hfac_le hrpow_nn
  have h2 := mul_le_mul_of_nonneg_left hpow_le (by positivity : 0 ≤ (1 : ℝ) / (4 * (cert.c_max : ℝ)) * cR ⟨i, hi⟩)
  exact le_trans h1 (le_trans h2 (le_trans hphi_lb hphi_le))

/-- **High-Speed `wTree` Certificate Soundness for `piStarNoThree` on Cycle-Free Roots**:
any valid `KrasikovCert` with `checkZipMin3` and `checkSubW` proofs yields the uniform sharp
power-law lower bound `(c_min / (4 * c_max)) * (X / a)^(g_num / g_den) ≤ piStarNoThree a X`
for every cycle-free root `a ≥ 5` with `a % 3^k = 3 * i + 2` and every `X ≥ a`. -/
theorem piStarNoThree_lower_bound_cycleFree_of_cert_wtree (cert : KrasikovCert)
    (t0 t1 t2 cTree wTree : TriTree)
    (hcTree : cert.cTree = cTree)
    (htree : cTree = TriTree.node t0 t1 t2)
    (hparams : cert.checkParams = true)
    (hzip : TriTree.checkZipMin3 (cert.k - 2) t0 t1 t2 wTree = true)
    (hsub : checkSubW (3 ^ (cert.k - 1)) (3 ^ (cert.k - 2))
      (3 ^ (cert.k - 2)) (3 ^ (cert.k - 3))
      cert.W_4 cert.W_34 cert.W_32 cert.W_lhs cert.c_min cert.c_max
      cTree wTree (cert.k - 1) (cert.k - 2)
      (cert.k - 1) (3 ^ (cert.k - 2)) 0 cTree = true) :
    ∀ (i : ℕ) (_ : i < 3 ^ (cert.k - 1)) (a : ℕ),
      5 ≤ a → a % 3 ^ cert.k = 3 * i + 2 → CycleFree a →
      ∀ X : ℝ, (a : ℝ) ≤ X →
        (cert.c_min : ℝ) / (4 * (cert.c_max : ℝ)) *
          (X / (a : ℝ)) ^ ((cert.g_num : ℝ) / (cert.g_den : ℝ)) ≤
          (piStarNoThree a X : ℝ) := by
  have hk : 2 ≤ cert.k := (ap_cert_param_rpow_bounds cert hparams).1
  exact piStarNoThree_lower_bound_cycleFree_of_cert_forall_ap cert hparams
    (checkIdx_forall_of_checkSubW cert hk t0 t1 t2 cTree wTree hcTree htree hzip hsub)

end NoThreeCertEngine

end
